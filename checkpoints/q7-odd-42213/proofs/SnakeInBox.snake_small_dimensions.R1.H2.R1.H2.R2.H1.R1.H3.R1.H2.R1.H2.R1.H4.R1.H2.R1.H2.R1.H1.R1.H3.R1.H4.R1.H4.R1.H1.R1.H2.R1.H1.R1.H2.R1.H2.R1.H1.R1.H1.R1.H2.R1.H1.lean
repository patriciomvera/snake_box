import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2703233 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416572945) (lf 50583239802948) (lf 3227955)) (node (lf 1171471) (lf 35738222026781) (lf 69825364451415) (lf 117658213859356)) (node (lf 10404369013426366930962) (lf 55531042054213) (lf 62129722662957) (lf 10404369013426366930962)) (node (lf 22542538801160) (lf 7315628109) (lf 974935) (lf 22542538801160))) (node (node (lf 10000343173) (lf 132504104607889) (lf 999917878962077846) (lf 3293511)) (node (lf 5570224147) (lf 1564735) (lf 53332690051153) (lf 1490998)) (node (lf 106113677893777) (lf 1630279) (lf 69826438094895) (lf 106113677893777)) (node (lf 1532079) (lf 7449862223) (lf 572022031244836926) (lf 1532079))) (node (node (lf 4765048839) (lf 32988905898004) (lf 14832853147) (lf 3277149)) (node (lf 46732801122309) (lf 8523341871) (lf 59380406698020) (lf 139652204838996)) (node (lf 99517413531813) (lf 127008023109831) (lf 62129856716849) (lf 99517413531813)) (node (lf 15906349229) (lf 62127843418185) (lf 3227907) (lf 15906349229))) (node (node (lf 4899086345) (lf 101717107974313) (lf 121510733455517) (lf 3187075)) (node (lf 5838921751) (lf 141300197744829) (lf 1071984270166769830) (lf 5838921751)) (node (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 1007735) (lf 10847144907794660253702)) (node (lf 16040468655) (lf 132506252353737) (lf 3227941) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 91880723694654925561987088) (lf 14832804037) (lf 3277117)) (node (lf 216182128902242312) (lf 35738221912093) (lf 8523604055) (lf 116559507521576)) (node (lf 1286173) (lf 55531042021381) (lf 132507057823949) (lf 1286173)) (node (lf 6789194545579406164104) (lf 14027432077) (lf 8523800631) (lf 6789194545579406164104))) (node (node (lf 13221601413) (lf 3557187603) (lf 123709622509781) (lf 3244363)) (node (lf 1220629) (lf 35738356211759) (lf 9445746397716005191888) (lf 117660629778496)) (node (lf 105563922071696) (lf 47833655336967) (lf 140203907735783) (lf 105563922071696)) (node (lf 4094042157) (lf 14027448463) (lf 1153061708313116862) (lf 4094042157))) (node (node (lf 13355786375) (lf 279253416822489110) (lf 53332555817045) (lf 3178861)) (node (lf 99516339626117) (lf 140200686117047) (lf 1892455) (lf 1753174)) (node (lf 99517413499013) (lf 1035945575462789254) (lf 62129789599792) (lf 99517413499013)) (node (lf 4228259887) (lf 53331750363153) (lf 3326211) (lf 4228259887))) (node (node (lf 92918464454791) (lf 101717040857256) (lf 121510330736797) (lf 109960827043856)) (node (lf 5838659591) (lf 141300197728441) (lf 128108608659625) (lf 5838659591)) (node (lf 127005875314855) (lf 745551) (lf 1007699) (lf 127005875314855)) (node (lf 16040583343) (lf 8855446076609906966728) (lf 3227943) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 52232641372183) (lf 3178821)) (node (lf 7674566190327676371080) (lf 106115557187765) (lf 123710025162959) (lf 1474612)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 130307430383788) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 8523833435) (lf 8560118009301034123400))) (node (node (lf 1105927) (lf 11289668611578937106450) (lf 119311374647496) (lf 3178833)) (node (lf 46732801122323) (lf 69823350956079) (lf 9445746397715736690848) (lf 131954281152576)) (node (lf 55528357437477) (lf 12027664488512367419398) (lf 140203773452495) (lf 55528357437477)) (node (lf 7315234853) (lf 16040714383) (lf 141304358772929) (lf 7315234853))) (node (node (lf 1122313) (lf 531458844581478422) (lf 53332555767837) (lf 3309933)) (node (lf 188435) (lf 1581121) (lf 531485236082262054) (lf 1867876)) (node (lf 30239724216359) (lf 43985364631620) (lf 141303419314385) (lf 30239724216359)) (node (lf 3154436111) (lf 101553901350691461298487312) (lf 3326221) (lf 3154436111))) (node (node (lf 110512261111941) (lf 8254890043) (lf 69825498701915) (lf 126453501706256)) (node (lf 118209782145159) (lf 7121298999747529801888) (lf 132506789388489) (lf 118209782145159)) (node (lf 819750800968704134) (lf 1794255) (lf 679987) (lf 819750800968704134)) (node (lf 62125695688745) (lf 6107619411) (lf 3195179) (lf 62125695688745)))) (node (node (node (lf 1409392645) (lf 132504104607917) (lf 531472590289027094) (lf 3342661)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 140202699579599) (lf 123157516910646)) (node (lf 34086605471758) (lf 117111478853765) (lf 69826572574799) (lf 34086605471758)) (node (lf 483375) (lf 7449747535) (lf 572024230805094494) (lf 483375))) (node (node (lf 4764803079) (lf 33538661720085) (lf 8255152219) (lf 3342673)) (node (lf 3556941829) (lf 8523341883) (lf 59930162520101) (lf 1638472)) (node (lf 55528894341157) (lf 127007486189767) (lf 1080995317645164718) (lf 55528894341157)) (node (lf 15906250925) (lf 62127843434569) (lf 141303352131776) (lf 15906250925))) (node (node (lf 1140924421) (lf 104465954168982) (lf 12839352759550854397980) (lf 3244399)) (node (lf 450583) (lf 4362584124) (lf 130857454854342) (lf 1966192)) (node (lf 56627600613383) (lf 128106595147973) (lf 9445818464107210014896) (lf 56627600613383)) (node (lf 4058562945784431820814) (lf 123709085556937) (lf 3277083) (lf 4058562945784431820814))) (node (node (lf 86321394720901) (lf 12819325083) (lf 6510338135) (lf 98966515908636)) (node (lf 180244) (lf 9445602264933327044768) (lf 1080992019110232232) (lf 180244)) (node (lf 26940786663461) (lf 7315529805) (lf 1745077) (lf 26940786663461)) (node (lf 26941055115281) (lf 51132995625029) (lf 3326251) (lf 26941055115281))))) (node (node (node (node (lf 155653) (lf 62126769446953) (lf 50583239802900) (lf 3309875)) (node (lf 1140973575) (lf 33539064504349) (lf 6376087639) (lf 123155772080156)) (node (lf 120407060603027) (lf 46734143692805) (lf 62129722466349) (lf 120407060603027)) (node (lf 26391030841352) (lf 6241755149) (lf 974903) (lf 26391030841352))) (node (node (lf 11074084997) (lf 8855234388183685070992) (lf 122060287959190) (lf 3342663)) (node (lf 10134659219) (lf 35738356244535) (lf 6510329948) (lf 139650191573046)) (node (lf 123705863938193) (lf 47834058006599) (lf 13503521126143398363182) (lf 123705863938193)) (node (lf 12483674284) (lf 6375989263) (lf 140754603065566) (lf 12483674284))) (node (node (lf 9597689991) (lf 846777897163456660) (lf 14967070875) (lf 3293533)) (node (lf 83418980840616371454885892) (lf 106115691405495) (lf 55531914428452) (lf 125358687682646)) (node (lf 95119098552453) (lf 127008023044231) (lf 62129722499121) (lf 95119098552453)) (node (lf 15906218125) (lf 62128917192781) (lf 3252619) (lf 15906218125))) (node (node (lf 40134926016521) (lf 106115288719529) (lf 123709890928845) (lf 3219847)) (node (lf 3691175955) (lf 106115691389105) (lf 130857387475110) (lf 3691175955)) (node (lf 10847144912193109417990) (lf 8560262142083443753096) (lf 974931) (lf 10847144912193109417990)) (node (lf 12819226791) (lf 123709085524113) (lf 3309861) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 91882494582086001678942224) (lf 14295802005) (lf 3309885)) (node (lf 360297316978098184) (lf 33538661785629) (lf 8523604047) (lf 117659019165736)) (node (lf 51129237020685) (lf 11953868503918762827780) (lf 132507057823917) (lf 51129237020685)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 7986798679) (lf 8560118009301034123428))) (node (node (lf 11074183301) (lf 3959873587) (lf 119311441764553) (lf 3260747)) (node (lf 1946329107) (lf 4362592311) (lf 8302034753247350751392) (lf 123158187999296)) (node (lf 123156108116112) (lf 56629748359175) (lf 132507192058063) (lf 123156108116112)) (node (lf 3288702989) (lf 14966972615) (lf 140203706269886) (lf 3288702989))) (node (node (lf 11208417415) (lf 531458844581576742) (lf 53332555816989) (lf 3195245)) (node (lf 117108525670533) (lf 140200686117039) (lf 61029808365639) (lf 139652339056726)) (node (lf 1026915284316102788) (lf 1035945575865442438) (lf 62129655382064) (lf 1026915284316102788)) (node (lf 3288719375) (lf 62127843385361) (lf 3350935) (lf 3288719375))) (node (node (lf 110512261111943) (lf 4228358203) (lf 995415378645057692) (lf 116557896908816)) (node (lf 5838921751) (lf 106115557105825) (lf 132506789404873) (lf 5838921751)) (node (lf 100617059360903) (lf 181425459019852) (lf 1007667) (lf 100617059360903)) (node (lf 16040452239) (lf 5839167571) (lf 3309863) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 132504104607919) (lf 531476438915366982) (lf 3195205)) (node (lf 7674638247921714299016) (lf 106115557187741) (lf 140202833862871) (lf 109963377180726)) (node (lf 8117414157133615890572) (lf 125907840344261) (lf 1957999) (lf 8117414157133615890572)) (node (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 8523833403) (lf 8560118009301034107016))) (node (node (lf 1006706695) (lf 1482805) (lf 123159866671304) (lf 3211601)) (node (lf 1946329093) (lf 8523358271) (lf 9445746396616225063072) (lf 1572928)) (node (lf 29139809902597) (lf 12027736546106405347334) (lf 131407143362735) (lf 29139809902597)) (node (lf 7315365933) (lf 8781650092566125265038) (lf 141303419248833) (lf 7315365933))) (node (node (lf 1140924423) (lf 105015777091735) (lf 53332555702301) (lf 3342701)) (node (lf 3691175955) (lf 35738356260913) (lf 531481387455791142) (lf 139653278580836)) (node (lf 56628003282983) (lf 40136872591368) (lf 141303419314353) (lf 56628003282983)) (node (lf 7449468967) (lf 123709085573321) (lf 3195157) (lf 7449468967))) (node (node (lf 110512261177481) (lf 4228341811) (lf 6510338139) (lf 131951059927056)) (node (lf 100065692762246) (lf 9445602264933595545776) (lf 132506789159081) (lf 100065692762246)) (node (lf 1035923583082487942) (lf 14631420108) (lf 549504032302579762) (lf 1035923583082487942)) (node (lf 35737416622097) (lf 5839151123) (lf 3244331) (lf 35737416622097)))) (node (node (node (lf 2483200005) (lf 106114751733905) (lf 531476438915268630) (lf 3162439)) (node (lf 1204243) (lf 106115557073053) (lf 1008928926708973774) (lf 125356540198966)) (node (lf 51678791516174) (lf 117111747289221) (lf 69826572574767) (lf 51678791516174)) (node (lf 163831125229612) (lf 5436465167) (lf 572024230805094462) (lf 163831125229612))) (node (node (lf 1543626759) (lf 32988906012708) (lf 6241869851) (lf 3162451)) (node (lf 5704425477) (lf 4228309039) (lf 55531981545509) (lf 139651399532616)) (node (lf 55528894275589) (lf 127008023060679) (lf 1144046262788145326) (lf 55528894275589)) (node (lf 11611185293) (lf 62128917192783) (lf 3162371) (lf 11611185293))) (node (node (lf 2751537157) (lf 101167352037526) (lf 12839366271999003951132) (lf 3285391)) (node (lf 712727) (lf 4362584112) (lf 130857454854310) (lf 2080894)) (node (lf 56628540203047) (lf 128106595147913) (lf 9445818464107209818288) (lf 56628540203047)) (node (lf 11879702695) (lf 132505178579145) (lf 3293467) (lf 11879702695))) (node (node (lf 112709673787525) (lf 104466222637210) (lf 69825498701903) (lf 100066027552796)) (node (lf 1476558856) (lf 9445602263833815416992) (lf 1080992018976014504) (lf 1476558856)) (node (lf 26940786663433) (lf 5436448781) (lf 15302557876) (lf 26940786663433)) (node (lf 62125695672361) (lf 51132995624981) (lf 3178801) (lf 62125695672361))))) (node (node (node (node (lf 155655) (lf 62125695639569) (lf 46734747664404) (lf 3178813)) (node (lf 95667176464518) (lf 35738221977645) (lf 8523604059) (lf 1277980)) (node (lf 102265051635858) (lf 55530236715013) (lf 1639371844329504812) (lf 102265051635858)) (node (lf 26391030824968) (lf 3984911095072614285324) (lf 8523800679) (lf 26391030824968))) (node (node (lf 13221568645) (lf 3691421747) (lf 118761685827734) (lf 3162443)) (node (lf 10403111059) (lf 4362592315) (lf 6510329936) (lf 109964048269376)) (node (lf 123708011454621) (lf 56630151028807) (lf 13503584177088541343790) (lf 123708011454621)) (node (lf 1417261) (lf 14027448519) (lf 140754603065534) (lf 1417261))) (node (node (lf 10134560903) (lf 1499191) (lf 122060556427418) (lf 3342685)) (node (lf 99516339626131) (lf 140200686117051) (lf 59380406452260) (lf 126458199326806)) (node (lf 99517145063557) (lf 963883583378350214) (lf 62129789829200) (lf 99517145063557)) (node (lf 1433647) (lf 62127843418129) (lf 3260675) (lf 1433647))) (node (node (lf 4899282953) (lf 106115288703145) (lf 123709890928797) (lf 85771570872336)) (node (lf 5838659603) (lf 106115691389089) (lf 132506789404901) (lf 5838659603)) (node (lf 100617059377319) (lf 647245) (lf 974899) (lf 100617059377319)) (node (lf 11745419407) (lf 132505178546321) (lf 3162407) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 91882494649641645491191824) (lf 990910679573102740) (lf 3326269)) (node (lf 360314359609671688) (lf 11658630518499585654812) (lf 123710025195735) (lf 1376296)) (node (lf 414347110381682700) (lf 11953940561512800755716) (lf 132507057627309) (lf 414347110381682700)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 7986798647) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 3691405331) (lf 123709622509769) (lf 3293515)) (node (lf 3556941843) (lf 69823350956087) (lf 9445746397716005191840) (lf 125357211287616)) (node (lf 1351717) (lf 56630687948871) (lf 140203907735759) (lf 1351717)) (node (lf 7315267629) (lf 16040714439) (lf 141304358904033) (lf 7315267629))) (node (node (lf 13355901063) (lf 531458844581576726) (lf 51133398294557) (lf 3244397)) (node (lf 810733704834072708) (lf 140200551866551) (lf 61029808136231) (lf 125359358771296)) (node (lf 1026919682631049348) (lf 1646665) (lf 132507192107241) (lf 1026919682631049348)) (node (lf 7449485359) (lf 62128917192721) (lf 3178761) (lf 7449485359))) (node (node (lf 92918464454789) (lf 4094124083) (lf 1826911) (lf 117657408552976)) (node (lf 47832446984199) (lf 106115288670369) (lf 132506789404841) (lf 47832446984199)) (node (lf 127005875364007) (lf 1695949) (lf 811091) (lf 127005875364007)) (node (lf 1450033) (lf 6107603027) (lf 3326247) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 106114751766697) (lf 423386199232135190) (lf 3227973)) (node (lf 7674638256168252850316) (lf 103916399665309) (lf 140202833862863) (lf 116560447045686)) (node (lf 6375563287) (lf 112713432342661) (lf 69826572574823) (lf 6375563287)) (node (lf 385069) (lf 5436465223) (lf 2089087) (lf 385069))) (node (node (lf 1543577607) (lf 33538661834773) (lf 6376104027) (lf 3244369)) (node (lf 3557007381) (lf 4228341815) (lf 6913040483) (lf 139650862661696)) (node (lf 55528894308389) (lf 12027736550504854511622) (lf 1144046262788341966) (lf 55528894308389)) (node (lf 11879686309) (lf 1712209) (lf 141304291786976) (lf 11879686309))) (node (node (lf 2751537159) (lf 855785096552431766) (lf 12839366271999406669852) (lf 3162479)) (node (lf 5838659603) (lf 35738289143856) (lf 531485236082032678) (lf 1884262)) (node (lf 30239321546759) (lf 43985364631560) (lf 141303419117745) (lf 30239321546759)) (node (lf 4228243471) (lf 132505178595529) (lf 3277077) (lf 4228243471))) (node (node (lf 756683911430455428) (lf 4228341787) (lf 53332690001999) (lf 1179664)) (node (lf 117657878806662) (lf 9445602264933595545760) (lf 1080992019110461608) (lf 117657878806662)) (node (lf 1035927981531652230) (lf 5436448837) (lf 1876181) (lf 1035927981531652230)) (node (lf 62126769446959) (lf 12470404365078758055954) (lf 3260715) (lf 62126769446959)))) (node (node (node (lf 4630683653) (lf 132504104607913) (lf 122609976533143) (lf 3211591)) (node (lf 1543675923) (lf 103915996946589) (lf 1144036915530088654) (lf 126456051843126)) (node (lf 51681207468046) (lf 1026932878649892996) (lf 69826438291535) (lf 51681207468046)) (node (lf 1433773) (lf 6375989319) (lf 572024230804963390) (lf 1433773))) (node (node (lf 2617434119) (lf 32988906012692) (lf 6376087635) (lf 3277139)) (node (lf 5704687637) (lf 69823216672815) (lf 59930162274341) (lf 117661971955796)) (node (lf 10773132750418941878276) (lf 118210990497927) (lf 1144045712428351662) (lf 10773132750418941878276)) (node (lf 15906218149) (lf 53331750412305) (lf 3187075) (lf 15906218149))) (node (node (lf 4899020805) (lf 104465886920854) (lf 123709890978005) (lf 3342703)) (node (lf 3691175943) (lf 4362567728) (lf 1071984270166769830) (lf 3691175943)) (node (lf 56628540137479) (lf 8560262142083443769540) (lf 9445818464106941382832) (lf 56628540137479)) (node (lf 12819243183) (lf 123709085556881) (lf 3178789) (lf 12819243183))) (node (node (lf 95118293082253) (lf 1548349) (lf 6510338127) (lf 105563585773596)) (node (lf 180232) (lf 1613893) (lf 1941613) (lf 180232)) (node (lf 26940786647049) (lf 6241755205) (lf 1040503) (lf 26940786647049)) (node (lf 35737416605713) (lf 46734814781461) (lf 3211569) (lf 35737416605713))))) (node (node (node (node (lf 141838207991812) (lf 62126769446929) (lf 50583239688212) (lf 3244349)) (node (lf 113261375774854) (lf 35738221977629) (lf 6376054863) (lf 139648446742556)) (node (lf 119859250946194) (lf 55531042086981) (lf 1639370194458083372) (lf 119859250946194)) (node (lf 101716168319113) (lf 15906513101) (lf 8523800663) (lf 101716168319113))) (node (node (lf 10000375941) (lf 3959857203) (lf 122060220711062) (lf 3195211)) (node (lf 84672462880915) (lf 69823350956091) (lf 6510313552) (lf 116561118134336)) (node (lf 123708011454609) (lf 56630687899719) (lf 13503584176538181550126) (lf 123708011454609)) (node (lf 3288703013) (lf 16040730831) (lf 140754602934462) (lf 3288703013))) (node (node (lf 11208302727) (lf 34638307581975) (lf 1810525) (lf 3318163)) (node (lf 117108525670547) (lf 106115691372719) (lf 1062977070777794724) (lf 131955757547606)) (node (lf 125905424130181) (lf 1035941177416278150) (lf 62129789829168) (lf 125905424130181)) (node (lf 3288719399) (lf 62128917192777) (lf 3293443) (lf 3288719399))) (node (node (lf 79791760605864921497911300) (lf 105565532897460) (lf 123709890863261) (lf 105562780467216)) (node (lf 47832446984211) (lf 106115691323553) (lf 128108608659657) (lf 47832446984211)) (node (lf 100616656707719) (lf 745549) (lf 1007715) (lf 100616656707719)) (node (lf 16040452263) (lf 132506252353681) (lf 3211559) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 106114751783081) (lf 1761367) (lf 3350935)) (node (lf 6493974569610265067656) (lf 11658617006051033448476) (lf 140202833862875) (lf 123157382692916)) (node (lf 6936696433977169445004) (lf 11953940565911115702276) (lf 131957302001836) (lf 6936696433977169445004)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 7986667575) (lf 8560118005452542083208))) (node (node (lf 7231862348606289805445) (lf 3959840787) (lf 123709622493385) (lf 3342667)) (node (lf 5704425491) (lf 4362592303) (lf 9445746397716005126304) (lf 126456722931776)) (node (lf 29140078370853) (lf 56630687883271) (lf 140203907735727) (lf 29140078370853)) (node (lf 4094009381) (lf 16040845519) (lf 141304358904001) (lf 4094009381))) (node (node (lf 13356032135) (lf 531454995955236886) (lf 53332555767885) (lf 3260781)) (node (lf 1237015) (lf 140200551833775) (lf 531485236082262086) (lf 1835104)) (node (lf 1368103) (lf 44535120453641) (lf 132507191877809) (lf 1368103)) (node (lf 4228243495) (lf 101553901283135817486237712) (lf 3293453) (lf 4228243495))) (node (node (lf 110510650499205) (lf 4094124059) (lf 53332690034775) (lf 125353990062096)) (node (lf 118209782145171) (lf 141300197695649) (lf 128108608430249) (lf 118209782145171)) (node (lf 127005875298439) (lf 1794253) (lf 811059) (lf 127005875298439)) (node (lf 35737416622121) (lf 5704933395) (lf 3162411) (lf 35737416622121)))) (node (node (node (lf 4630585349) (lf 106114751766673) (lf 531476438915366934) (lf 3293509)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 140202699612375) (lf 117659958689846)) (node (lf 6375858199) (lf 125908377215173) (lf 62129856897103) (lf 6375858199)) (node (lf 483373) (lf 6376005711) (lf 69826438225983) (lf 483373))) (node (node (lf 2617319431) (lf 29140480991253) (lf 6241869907) (lf 3293521)) (node (lf 5704491029) (lf 69823216705591) (lf 1876069) (lf 125357748158536)) (node (lf 55528088969221) (lf 118211393167559) (lf 1144046262788341934) (lf 55528088969221)) (node (lf 12685025453) (lf 53331750412361) (lf 141304291786944) (lf 12685025453))) (node (node (lf 4899020807) (lf 104465954168998) (lf 12839366271999406604316) (lf 3211631)) (node (lf 188423) (lf 35738289143856) (lf 131407143297191) (lf 139653412798566)) (node (lf 56628540153895) (lf 43985364615176) (lf 9445818464107210014928) (lf 56628540153895)) (node (lf 7449600047) (lf 132506252353743) (lf 3244315) (lf 7449600047))) (node (node (lf 9887797121271134789636) (lf 8254906427) (lf 69825498701911) (lf 92369446043676)) (node (lf 1543675913) (lf 9445602264933595480224) (lf 1049465172316979368) (lf 1543675913)) (node (lf 1384489) (lf 6241787981) (lf 1876149) (lf 1384489)) (node (lf 35737416605737) (lf 1744981) (lf 3309867) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 132503030800529) (lf 122060287959238) (lf 3227975)) (node (lf 5570207763) (lf 851282596235411612) (lf 1843297) (lf 131953610063926)) (node (lf 51681207435278) (lf 1026937276964839556) (lf 69826438291503) (lf 51681207435278)) (node (lf 1532077) (lf 7449731143) (lf 572024230268092478) (lf 1532077))) (node (node (lf 4764917767) (lf 29140413874196) (lf 8255168603) (lf 3244381)) (node (lf 46732801187861) (lf 8523341879) (lf 59380406698052) (lf 1736788)) (node (lf 10773348923201055662084) (lf 127007083520135) (lf 1974385) (lf 10773348923201055662084)) (node (lf 12684992653) (lf 53331750395977) (lf 3195139) (lf 12684992653))) (node (node (lf 2751602697) (lf 106115288719541) (lf 123709890977949) (lf 3252619)) (node (lf 5838659591) (lf 106115691421873) (lf 127558852591782) (lf 5838659591)) (node (lf 10846928735012546469894) (lf 7969930299079227113608) (lf 9445818463007429755056) (lf 10846928735012546469894)) (node (lf 11879702671) (lf 132505178579089) (lf 3195173) (lf 11879702671))) (node (node (lf 112710479126669) (lf 35738222026805) (lf 8523620447) (lf 109961632350236)) (node (lf 163848) (lf 55530505183301) (lf 62129722662989) (lf 163848)) (node (lf 26391030841380) (lf 7315497029) (lf 974951) (lf 26391030841380)) (node (lf 62126769446957) (lf 51132995510293) (lf 3309873) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a36ec2ab05b1 0x2f407c46df864e 0x52414e82428dc3 0x51412141498192) (w 0xfac20b46e38192 0xb1416581a28dcb 0x158c2b4859c858b 0x106c2b184148dcf)) (q (w 0x8f220dc479082b 0x1bae11286e9817a 0x93a376c499083d 0x1052377c4d30ade) (w 0x38407c46f1864e 0x1bd628a859a8de7 0x167437bc56b0499 0x15942b884168df3))) (q (q (w 0x1bf6112824c8df7 0xfac20146ff81d6 0x163c07584188e03 0x1082382c3eb0e07) (w 0x106a383c491066e 0x12d4267441b81b6 0x193e32d864e8e13 0x137a385c56d0985)) (q (w 0xcec212470d8676 0x1c46112823e8e1f 0x101a389c5690b31 0x8540d1471588a2) (w 0x5400987108e2f 0x7540e8824a8e33 0x756188840c83a3 0x167238dc2a105b5)))) (q (q (q (w 0x191c316471d8afa 0x1c7e0cd836b0bee 0x3a390c16704b5 0xa8412c4723867a) (w 0x66c2e585f88e4b 0x1c9e2b784c28bf3 0x10320dac1b50345 0x1ca61888469018e)) (q (w 0x68a395c16504a9 0x12d426142cd859a 0x1cbe2c8859c8e5b 0x66a398c5710809) (w 0x14542d045f78bee 0x1cd61d6853c8e67 0x155a39bc5b30ab9 0x5a412d47398716))) (q (q (w 0x40e08184448e77 0x133a39ec56b047d 0x105a39fc4b50a2a 0x15c411e47418dce) (w 0x1d1615982da8e87 0x17cc3a3c65f0b81 0x1d1c3144749800e 0x8ea3a3c36b000e)) (q (w 0x197c314474b844a 0x161c23b84128e9b 0x1d46112824a8e9f 0x4d426147538b12) (w 0x1d5e23f84a48eab 0x12fa2e4c5cb0b91 0x5fa2e5c4010ada 0xab43a94759826a))))) (q (q (q (q (w 0x114405f84028ea7 0x1d76096823e8eb7 0x129a3afc2c305e9 0x6e42ab4761878e) (w 0x163c37f47638aba 0x155c3b185108dff 0x1d9607084148ec7 0x3f23b3c0db01f9)) (q (w 0xf342524769819e 0x1db618084008ed7 0x1a3b7c0b70cf1 0xbca2e0c5c30b82) (w 0x100a2e1c1e303b6 0x14423b8c23f0ae2 0x1dce2ac855d070e 0xd4a3bac05f01f9))) (q (q (w 0x17e432e477780ca 0x1dee06780f88ef3 0x1df603283c706a9 0x66a3bfc0bd0e21) (w 0x17cc0cd47498e92 0x1e062b7824a8be7 0x68a314c62906d5 0xa540d147838522)) (q (w 0x14407f4295853a 0x1e1e398823e8f0b 0x8fa33fc0b70cfd 0x3643704789817a) (w 0x1dbe05e876e8f17 0x1e362c480d904a1 0x1a3c7c56b0b39 0x1e322ddc5bd0b76)))) (q (q (q (w 0x114420145bd857e 0x1e4622884a28f1b 0x10523c9c2c90b49 0x37407e4795819e) (w 0x1e6605480f88f2f 0x1e6e2c782ab04a1 0x92612885650491 0x75c29182a70ef1)) (q (w 0x3fa128c5990b3a 0x14407e477980ba 0x10642b8824e8f3b 0x1e8605c80fe8f3f) (w 0x9623d1c1350301 0x1943d147a5819e 0x1e9e15587508f47 0x12aa3c1c2970f05))) (q (q (w 0x15bc26047a9874a 0x15623d6c23f0f57 0x60a1c3c55d070e 0x122420a455980ca) (w 0x15b426747af864e 0x1e0a3d9c4190f63 0x1ed617c82f50422 0xbd417d82170589)) (q (w 0x1ee61e583548f6f 0x3d23ddc5150b31 0x88a3dec00b0012 0xbe417a81e1036e) (w 0x1efe248841e8447 0xbd40db82930345 0x123420f41b785f2 0x1f0e07784248f83)))))) (q (q (q (q (q (w 0xb243e2c4930b4d 0x19402f86688f8f 0xa4c14d81a28f93 0x1f3625a84d08f97) (w 0x12a2309c6630c25 0xeb429d47cf88d6 0x1f4e28a87cc8fa3 0x1f2a3eac21305f1)) (q (w 0x1f5e17c82fb058e 0x84c0d187cb0ebd 0x133a3afc7d70432 0xf6425947d98ace) (w 0xf5c24884b08fb7 0x123422f84ac8fbb 0x1b2424486da8fbf 0x1f8e1e583568fc3))) (q (q (w 0x68a3f2c1db05f1 0xbec16182c70432 0x5b412b47e785ea 0x1fa616181a282db) (w 0x108a3f5c2c904ad 0x8c12147ed8852 0x16c43e347ef8042 0x1fc603a83608f8f)) (q (w 0x1062399c57d0e65 0x7740da47f3864e 0x77602484de836b 0x157227cc4e309f1) (w 0x1a3fac4f107c2 0x84c3c145c98b92 0x1fe61e5854a8fef 0x1f9616387e504ad)))) (q (q (q (w 0x1e0a3fdc16f04b5 0x1ff617d82f9058e 0x95a166c2cf0599 0x78c12d42cf83ce) (w 0xcfc1b047ff84b2 0x200e24984229003 0x20160a782a104a9 0x19ca403c5150a8d)) (q (w 0x952339c2030402 0xb3412c480983b6 0x203625a84d29017 0x1b62407c2c904b1) (w 0xa7a408c675040a 0xbe214fc19d0342 0x138a404c2c71012 0x81435848138a26))) (q (q (w 0x1d3430a46678cce 0x1a823a6c30d06d6 0x1fdc3f3481581d6 0x86417d47f78ffa) (w 0xc0436847fd852e 0x10b438348178d72 0x203e12f880e8e0f 0x1bd240cc58b0dbd)) (q (w 0x36c3d746f58b0a 0x1e6e075879a8f5f 0x1fca40dc5890b39 0x171c00347f38b16) (w 0x16fe2df80068b8f 0x66a003c5c5000d 0x17c40cd45c58bde 0x66e2fa819a8bdf))))) (q (q (q (q (w 0x8c22f8c6010461 0x18941b542318c06 0x1806313836a8beb 0xdaa301c62b06d5) (w 0x18bc1b546258c5a 0x189e31e83f486d7 0x17921fac63b07e9 0x198430d45e58cc2)) (q (w 0x18ae33086548c37 0x17d22e2c6610b89 0x19841fa45f58cc2 0x174e33185d287eb) (w 0x192a2efc6630bbd 0x198c2df462d8cc6 0x17be33185ee8b7f 0x1782300c6630c01))) (q (q (w 0x197c2f445e18cbe 0x185632f86148bd3 0x17c230fc65f0c3d 0x196c00345f18cbe) (w 0x66e32d819a800f 0x173a301c65b0c05 0x191c2ed45cf8c8e 0x185e32386168bb7)) (q (w 0x18da310c6470c41 0x191c321462f8c8e 0x171e32385c68c6f 0x17b2312c6470c49) (w 0x183c30645ed8c1e 0x174630785d08c1b 0x8fa307c5850fa5 0x4d43d6463b8ade)))) (q (q (q (w 0x4d4393823a8c7b 0x191e14386848c87 0x192e11482270e91 0x1956120823d0266) (w 0x196e15580eb0499 0x197e247849506e5 0x8f2330c2bf0dfd 0xacc16c4663844a)) (q (w 0x1c7a3d6c2870e4f 0x130426181ad06fe 0xfcc19485c08fa7 0x61240ec417082a) (w 0x8ea40fc20500be 0x85c3f44821826a 0x1fa617d82f50422 0x208e1f783ed0e8d))) (q (q (w 0xd5a412c0b7080d 0x2dc07f4827878e 0x20ae1e184a69053 0x15b4121812d0985) (w 0x20b620384010152 0x8f2417c0551045 0x5643a448318e62 0x34c2e0483382a6)) (q (w 0x20de23f84a2906b 0x3e241cc0d90499 0x11c4397483b81b2 0xeec1e1836a907b) (w 0x21062c88598907f 0x2102421c4ff0a89 0x21062a0883f08e2 0x20fc2cd85930bf1))))))) (q (q (q (q (q (q (w 0x1f32422c83d0a82 0x11cc251484782ae 0x2126069874688e7 0x1d1237cc0d90df1) (w 0x80c16e484b8406 0x100c02d882e909b 0x20be22880b701fe 0x364427c0b701f1)) (q (w 0x2bc06e85c890a3 0x214e07f80fd0176 0x215606980af01f1 0x214c02d80550b91) (w 0x8b4126485390aa 0x35c2e4485781a6 0x3f405d80af10b3 0x34407c485b81fe))) (q (q (w 0x172442fc0af10bb 0x218642d805b00aa 0x20fc239c44908e5 0x219623884a290c7) (w 0x218443148678892 0x21a62b8824c90c3 0xa3c0cdc19b0c11 0x20ae227882a90d7)) (q (w 0x2192436c0070ba9 0x36407e48658896 0x130409b830a90df 0xaac16d4871897e) (w 0x21d614482dc90e7 0x1bb243bc15709a5 0x2ac2e346ed866e 0x20bc1dd84a690f3)))) (q (q (q (w 0x92a43dc82b08a2 0xc041ab487d8ad6 0x554127487f80ca 0x220e12f82589103) (w 0x11fc442c2b90b39 0x35c07e48878b26 0x3f2445c0551113 0x20d2446c0d902fa)) (q (w 0x19407e483581ba 0x166413b85f8911f 0x12942a08841108a 0x7ec0f8857d08fe) (w 0xbc416485b49083 0x48434245b585f6 0x14fc07c80b71022 0x211640786da9023))) (q (q (w 0x16d43508811019e 0x14fc24f86a104be 0x16d642086bf03da 0x1e0c05b877b0ffd) (w 0x1a8412f82990d0a 0x129a2dac5b50d7e 0x11f4252481190c6 0xdac431c83f1083)) (q (w 0x214c408844f0892 0x80c35985b50d7e 0x1b6c16485aa8b6b 0x1294289846d08fe) (w 0x204635088610a92 0xdac2a483a10949 0x214c2398891907e 0x129a408c82b1022))))) (q (q (q (q (w 0x16d4408485390c2 0x12d40b148118d7e 0x4c40bf88618982 0xa3c02a81950a02) (w 0x22442f6860d10b6 0x20ac11988530892 0xb6c13582ab10f6 0x1afc36886b305ba)) (q (w 0xc722dac5b51022 0x16d2014c38d0052 0x16c185431d8af2 0xb6a1c6c185098a) (w 0x7342cd45b5855e 0x7342d0460d8392 0xf42dd48118392 0x2bc25e80fd0302))) (q (q (w 0x100c200805f0176 0x17d431783ed079e 0xe5c28286490ca2 0x12f625384a306f2) (w 0x17d2317c34d035a 0x18c61e7863108e6 0x11cc429c0d70e8d 0x17c07f80fd015e)) (q (w 0xe5c18483070c62 0x21ee30086328c63 0x15407e803d0301 0x172c1a686309123) (w 0xc7425384a30c5e 0x141431685fc8c5f 0x6b41bc8631841a 0x17d432485049127)))) (q (q (q (w 0x22560d683790beb 0x225425e83ed0ed9 0x129c2518397035a 0x12f440b85ca897b) (w 0x60225ec31d0c5e 0x6b42fa462f80b6 0x71c43e860c912f 0x148c2cc487d8392)) (q (w 0x1f4c44cc567096a 0x195c1068197034e 0x17ea0cbc6010bfa 0x2276106889b8b8a) (w 0x107a44fc01d0989 0x6b428248a18676 0xc2c2e486188a0b 0x108a452c01d1147))) (q (q (w 0x5ec12748a78856 0x7407f48a981fa 0x4dc02d84c51157 0x22a406980dd0b7e) (w 0x18b428288710ade 0x160c1e786330c26 0x22be032886e915b 0x17c613985f10be5)) (q (w 0x169a458c5230b35 0x22d62d788b38592 0x3a45bc8af0d71 0x22ee07888b981de) (w 0x12f445ec5790d7d 0x7240e38248897b 0x148c25a8572917f 0x21b643680c29183)))))) (q (q (q (q (q (w 0x1f32461c03f09a5 0x1b52462c1cd038e 0x2ec07f48c78a52 0x12d426048c980b6) (w 0x101c18388229197 0x1e0c12148cd8806 0xe8426748cf84be 0xc2a469c39d11a3)) (q (w 0x21b430c80ff00ca 0x16c45548d58b92 0x3f404e85c89157 0x235e0be813701fe) (w 0x230a46cc2990d09 0x224c26048c3807a 0x22a445f817d0ade 0xdd418548db81fa))) (q (q (w 0x237e1bc850491bb 0x193430c88dd098a 0x12fa470c5c10b92 0x1940c048e3896a) (w 0x4dc44f48e582c6 0x16ec46b862e913f 0x1aca317c6490ca6 0xedc31448cf919e)) (q (w 0x23a606885be91cf 0x233a475c88b11ad 0x1312467c0ff0152 0x1162476c37d0702) (w 0x1904477c0af0156 0x23c631486030b82 0xfec21b809f07e9 0xfee03e81a287eb)))) (q (q (q (w 0x2302318c1ad0c61 0x16742cc85f10732 0x164c04e862b07ea 0x227407e80ff0bf6) (w 0x8cc0d3817d041a 0x239446e43f59022 0x197422486130bda 0xe6429181970cae)) (q (w 0x13142b388ab0b32 0xfd444888cb0982 0xddc2be88111126 0x97c3594197894a) (w 0x3f406788cf0ffe 0x34c2df43f580be 0x83407e85fd01ba 0x8360d3817d026e))) (q (q (w 0x15bc45588491151 0x23b444b84c1098a 0x42c03b45f19122 0x19641cc85228217) (w 0x159c45585c10b32 0x1304262889101a6 0x224c10688db1196 0x12fa106c57d10fa)) (q (w 0x22642fdc87107fe 0x18bc30c865d11be 0xddc2be817911ae 0x17c4123883c8c57) (w 0x65a2f8c62b0302 0x1a820cbc4a5041a 0xffc470420d87ea 0x17121fac89f098a))))) (q (q (q (q (w 0x2254324883d0572 0x4b444883f511be 0xef41e481f9041a 0x17c07e80ff013a) (w 0x7e406e85f083f3 0xef407e80ff013a 0x12940cb805f0792 0x12f418e847f1022)) (q (w 0xe0444b41978afa 0xa9c32b88b083f3 0x232c2b3871f0c02 0x8362be88ed0982) (w 0xef628285f90ca5 0x30e224844b0185 0x20f21fac5670b31 0x17c61de81f9054e))) (q (q (w 0x1304465856704a1 0x1302128c57d0be2 0x16641538567077a 0x15f412883990b42) (w 0x12d42fd425186ee 0xfc2cd83550a46 0x195c30a82a70b26 0x1804314871f11e2)) (q (w 0x113c45e45f18afa 0x3f407f85f10bf7 0x7e4106817d026e 0x7bc250843508f6) (w 0x164c38e420d83ee 0xe641fa45f1854e 0x17c41de871f097e 0x15e435f886707fe)))) (q (q (q (w 0xddc128817d01fe 0x12f418e820d094a 0x65c0fb81ef0afa 0x1744085808a832f) (w 0x225c31886530746 0x42e21a83810a0a 0x113c22980d710d9 0x11f4429420d813a)) (q (w 0x3f407f809d041a 0x10d4119817d026e 0x7e444f885284a3 0x22a1fac09d086a) (w 0x6608586310032 0x62085c3ff1149 0xd5408584c5035a 0x2741fa839d0746))) (q (q (w 0x6647680fd01fe 0xdac478885d0b91 0x16c23e83a3886a 0x224425080190ba3) (w 0x60200cc25111da 0x23b400c81c70ba2 0x1b6a00cc2511122 0x94636c86b30b5e)) (q (w 0x174612f88d90485 0x18ae35088450d65 0x72e0e481cb023d 0x18aa3ffc381097d) (w 0x21260be886f0ed2 0x23c2429c4491179 0x16c02a88530bf6 0x11622fdc0fd01f2)))))))) (q (q (q (q (q (q (q (w 0xc2c05586150c7e 0x131230ac3ff0216 0xda430a81cb0c62 0x16c02a805f06ca) (w 0x3f407c85fb00ca 0x72c067862a8397 0x130a00cc0191092 0x15bc11680650216)) (q (w 0x224445480fd01f2 0x642c180d911da 0xc7425e81971092 0x3f41fa80fe8033) (w 0x65e19d84d88217 0x230a0e5c52909d6 0x42a1b2c57f096a 0x5f425e831d08fa))) (q (q (w 0x174c06186008217 0xdaa1fac3cf0c66 0x23ac00385d50186 0x27409b82331116) (w 0x30e0be80fd01fe 0xa9416c826f0239 0x9be44585c10be6 0x42c25280c30736)) (q (w 0x4dc0fb81ef097a 0x5f407e80ff013a 0x3f407f820d0032 0x12f4119817d026e) (w 0x42e47683a28187 0x18b418585050989 0xf3c05786330c26 0x224408584a507ea)))) (q (q (q (w 0x16c03280f911da 0x18dc477417d81fa 0x131428286510c5e 0x5ec0be83690c2a) (w 0x3f407c806500b6 0x18020bec8ed1122 0x141426288dd0892 0xf3c31986130c5a)) (q (w 0x1414430420d91da 0x17242df86530bce 0xe8e0c080ff013a 0x42e085820d0949) (w 0x9ba106c57f1019 0x11f4252839b01a2 0x7dc1d180650216 0x7bc0be88ed1122))) (q (q (w 0x58a085c2330402 0x141425a86490bca 0x22ac0c084c50986 0x2244476810b00b6) (w 0x7bc25e831d0186 0xffc07f40c38032 0x92c140817b11aa 0x15bc2fb82a305b2)) (q (w 0x194c28284c50982 0x7dc0f785c90b8e 0x1ddc456410b91da 0xda421a8335094a) (w 0x194430d863708b2 0x55c05985050c92 0x22ac0c080ff098a 0x34c085805b1192))))) (q (q (q (q (w 0x223444888ed02fa 0xc7411980c30b06 0x6600c8201097a 0x21b2061c06506a9) (w 0xe6c252409d813a 0x5ee016800e8217 0xd5a0bec06501fd 0x1543cb426f8792)) (q (w 0x6600c86d086d3 0xe340b185ed0c31 0x4dc02d8184871b 0xa3c055885c8737) (w 0x17142fb86050b8e 0x232c032838c8157 0x6cc0bf818511da 0x9ac44580ab0262))) (q (q (w 0x2ae1cd82dd05b6 0x1f321c6c42b0e1d 0x16d405543a38afe 0x2ae16d82ab0466) (w 0x22440b188e90bcd 0x131446583ff01f2 0x21ac09881b302fe 0x8cc228839b04d6)) (q (w 0x2ac16e82db055e 0xffc07c43f58032 0x6cc0bf84c5048e 0x1c304828f0262) (w 0x11441fa885506d2 0xb6c135839b0156 0x2ae00c823305ba 0x1382123c12d0309)))) (q (q (q (w 0xb0c1fd43f58a52 0x8841788099058e 0x1ae433a812107ca 0x1a8412f86d90d0a) (w 0x2364028806500be 0xffe2e886a087f7 0xfec07f80a9048e 0x2ac00c831d0d66)) (q (w 0x402123c8bd08a2 0x11f408d811f04ea 0x88404b808101b2 0x19d4314812107ca) (w 0x17c36c86850d72 0x17642e0805100ca 0xda44648855000e 0x112412386b310de))) (q (q (w 0x2ac45e844f08a2 0x45c07c4081863a 0x47e09684c48157 0xf3c05785c10c69) (w 0x91e02a805f119a 0x9d61ba83790b95 0x17c2e08635079d 0x73c098886a879f)) (q (w 0xb6c0c2818304d6 0x1acc123882f05ba 0x129c2518275072e 0xf441142479192) (w 0xedc07e81830802 0x3fc05d835704ea 0x148a1fdc0650602 0x164c2cd44bd8cb2)))))) (q (q (q (q (q (w 0x174e06c824e8ba3 0x33c06c88450d41 0xfec12345d581fa 0x20400c831d0466) (w 0x217c1e74247917a 0xf3e46485d51116 0xf3a2eac05f10dd 0x128c13a839708fe)) (q (w 0x6418e83fb094e 0x1b4412388bd0102 0x20627e855e8033 0x91e275852909b5) (w 0x17da18ec2a10b49 0xb6a1e7c1ef03ee 0x160c42343fb8562 0x179604380928bb3))) (q (q (w 0x10922fdc52909b1 0x169a302c33d01e2 0xfb42004613859a 0x4361bd810c8c2b) (w 0xdee2d085610b3d 0x16bc2cfc2c50b4d 0x86416285a48b43 0xc141a9461b8b5e)) (q (w 0x13ac29483868c57 0x18b62d785290c36 0x1082317c42b1141 0xcec1b044218642) (w 0x18ce1cb84a28c63 0x170231ac47f0db5 0x18de445885f1192 0x192623d84710c49)))) (q (q (q (w 0x194623d84710c51 0x3f2406c58d10ed 0x84c0d14117822e 0xf24252482f8432) (w 0x33c1908426908b 0x212619b8372908f 0xd8a429c375097d 0x941ae4855862a)) (q (w 0x7a429c402586c2 0xd7a1b0c5a70b46 0x144c3e6485d808a 0x21b6296876290c3) (w 0x9ba438c52f0b49 0x7cc2da426f80c2 0x21de45f82da83e7 0x4f2445c8c505b5))) (q (q (w 0x2102446c01b0bc2 0x15c19a4891876e 0x129219ac35706a2 0x104198489391a6) (w 0x18ce31984a6912b 0x1634154815b0495 0x5760ae824e912f 0x17dc2f985c7106a)) (q (w 0xe641ca84ce9133 0x222a449c893113b 0x7f416e488b855e 0x22a60b2825683fb) (w 0x4f2455c497083d 0x2ec20348ad8362 0x163444c48b18612 0x230623c84a29133))))) (q (q (q (q (w 0x6da467c3ab0695 0x6de2d882c91012 0xd4a30dc5290c35 0x1241a348098602) (w 0x234e21184250922 0x157a023c04703b9 0x135c0b941dd8a12 0x129226bc04f03ce)) (q (w 0xf342534509878e 0x235616282f4879b 0x11fc3c848d78ffa 0x16ec308830c91b7) (w 0x238623f850891bb 0x1292472c3011059 0x7a416748e988f2 0xb3e2c586e483d3))) (q (q (w 0x5ca412c3011049 0x2f420148eb8096 0x23be28c859891db 0x1722479c1b10be9) (w 0x207447ac0d501be 0x1eea47bc62906d6 0xc0426147bb8b0a 0x23ee03087e291f3)) (q (w 0x9540edc1db02e5 0x23fe1f0855e91fb 0x12aa3dcc0610f71 0x12441e984a905de) (w 0x10b41f084b09203 0x10d421e84029207 0xbd413c81b4920b 0x160c12641b585f6)))) (q (q (q (w 0x2d407c4907844a 0x1c5605b87149213 0x242e1f0842d0951 0x243606583190819) (w 0x168a487c3e7095d 0x12443d449118a52 0x14b424a85a88f53 0x2fc143823c892b)) (q (w 0x6d60da82429227 0x245621183ab0849 0xafc48bc2251071 0x49425749198b12) (w 0x107c02684229237 0x247e03080fc923b 0x1bda490c0e101f9 0xf6425546f78b06))) (q (q (w 0x49414c81109247 0x196e2c1865a924b 0x2dc493c05f01fd 0x24ae18b840c9253) (w 0x262270c33b09c1 0xf542ae407f80fe 0x13de0bb84f6925b 0x972497c347083d)) (q (w 0xf841b149318542 0x24d60e985249267 0x58a49bc14f09a5 0x1bc1af49398bd2) (w 0x941c5831e9277 0xf5c436431f86ba 0x93a1c5c5ad06da 0x78429d486d8df6))))))) (q (q (q (q (q (q (w 0x1c5e107871683c3 0xd2a49ec3eb0831 0xd741b183ad0092 0xe0421a836a8093) (w 0x134c0e9815e927f 0x1bec1264941899e 0x251607089438b1e 0x105a325c64b0479)) (q (w 0xfac2c0894781b6 0x7ac1d885389293 0x15f415987409297 0x1943b3494d8912) (w 0x1c860788720929f 0x3d24a6c0db1299 0x95c13d8167014a 0x1c4e389841684f7))) (q (q (w 0x11fc15f86f71035 0x14a42d2481b81b2 0x254e301862692a3 0x1f524aac46d0f75) (w 0x235c3fe8783058a 0x1ff6296892c8fab 0x116246bc1430325 0xc8420d492d86ee)) (q (w 0x25662c1824e92af 0xa24adc5830ea1 0xa6089840d0aea 0x24022a1c54311bd) (w 0x97c3fb48df885a 0x21f62c4887c8fef 0x1eca3eac5af0fa9 0x160449e47b38b16)))) (q (q (q (w 0x6de09281b69203 0x1c4a436c58f10d9 0x161439f47138b0e 0x9d61bb82748e7f) (w 0xdaa49ec0a30849 0x1d524aec449089e 0x2cc43c4755896a 0x17cc28085248167)) (q (w 0x4ec11f48798cb2 0x56402a818092bf 0x243e2d6890e92c3 0x10624b1c157049d) (w 0x162c19383f301aa 0x12bc1f0843092cb 0x1e042684431895a 0x259e0e681c90f03))) (q (q (w 0x12a24b4c0e101f5 0x105a4b5c3e1085e 0x494259496d81aa 0x16cc1f0842f08ca) (w 0x25c6196874692df 0xb3e167841301aa 0x15b417f84ff097d 0x39c116824e92e7)) (q (w 0x149e0e9852681cf 0x1b2a4bac0e110d9 0x1a5a4bbc47f08f2 0x128a4bcc5810b06) (w 0xafc3a0497792ee 0x109a4bdc0eb0912 0x74c2a4497d8926 0x158c477497f838e))))) (q (q (q (q (w 0x10f431348ef8ad2 0xdfc280871e8c4f 0x1f024c0c4c30982 0xc6449d49838676) (w 0x36c24487129277 0x36c2418416930b 0x262637b859a930f 0x262e2e486230665)) (q (w 0x3f407c80390176 0x36c1f5870310be 0x1ba611386e8931b 0x263e25283770945) (w 0x5822b2c5650f1d 0x19023c7c5c70bd6 0x24b649689918c06 0x19624c9c4e7032d))) (q (q (w 0x19d24cac5230b82 0x17321e4c6b90792 0x57a033c0670b76 0xbda2e6c5f30bd2) (w 0x15bc26845e98242 0x3bc2114997849e 0x266e09a823e9333 0x26760e081b905ed)) (q (w 0x17024cfc0db01f1 0x4e411d49a181ae 0x11d423786289347 0x269e16685aa934b) (w 0xc64206802106bd 0x161c24489469353 0x26ae27284da928f 0x26b626d804f09b1)))) (q (q (q (w 0x26be314861f0665 0x9224d8c06101fd 0x3ea4d9c15701b2 0x14544c249b5817a) (w 0x108621084d4936f 0x9624dcc15712e9 0x12ca475c25711d6 0x16044bd49bb824e)) (q (w 0x974190879492f7 0x26f60f687448f2b 0x1c0a4dfc3970e8d 0x268a434c0e110d2) (w 0x2f441849a3850a 0x270e11c84069383 0x104610684110491 0x27160d781b30981))) (q (q (w 0x271e13f82850bf1 0x1c6a4e4c91d125d 0x17842f9471b83da 0x55c20889b89397) (w 0x26e603281848823 0x17aa4e6c23905b9 0x27464a089cf8b8e 0x274e28084ff0e3d)) (q (w 0x2f44eac3010809 0x2766056889893af 0x18443749db8172 0x277641a85f290df) (w 0x1d924efc0bd01fd 0x34c07c476588ee 0x130c45684be93c3 0x278e0568746915b)))))) (q (q (q (q (q (w 0x16624f2c22b0495 0x1e824f3c47b0a3a 0xc0441849e980b6 0x7dc0c249eb817a) (w 0x21ec1e849ed8262 0x4dc18484c290f7 0x564197820c826f 0xd5c1be84a693df)) (q (w 0x1ffc25349f1877e 0x17424f9c3bf05fe 0x19419849f5854e 0x27e631b85f293ef) (w 0xd5a4fdc6370c51 0x5542e049fd80ca 0x4cc0c049ff8be6 0x280e3d280f89403))) (q (q (w 0xb5a502c51b0be5 0x6b42a24a0783fe 0xe042a24a098a92 0x283622784a69417) (w 0x38401c80370f3d 0x28462f785e6941f 0x267a509c3770a95 0xe741a84a158152)) (q (w 0x28440b04a17872e 0xac415385f69423 0x28661f3855a8563 0x134250dc1a70475) (w 0x14543dd8a1d8ace 0xe661cc871e943f 0x8ea510c1d70a91 0x89416b875102f2)))) (q (q (q (w 0x28960d9854a9447 0x1d6a385c3010e15 0x17023adc9130ae2 0x37c07d4a278182) (w 0x1040c14a2980aa 0x28b61998a2b8072 0x28be1d083970a91 0x73c13581af0bed)) (q (w 0xb740c181850b8e 0x28c607b80df05b6 0x23d42e4832f0831 0x60c01a89009467) (w 0xb5a0acc159065e 0x8c6118827304da 0xc1c200893f097d 0x10641ce843f0c52))) (q (q (w 0xfac2c08a310dca 0x8c42b980af0176 0x160451985c70b82 0x56405780bb07d6) (w 0x1ffc2004159896a 0xe7c2924231860e 0x232c0bc87cd041a 0x2314329865d0a0a)) (q (w 0xdac24085f084e7 0x5e43e6851d0bee 0x194c13985051196 0x7dc2c08a330b8e) (w 0x15ca139c9ef03de 0xcb446842d78872 0xfac2e08629059e 0x180c3208456859f))))) (q (q (q (q (w 0x5641018272887f 0x5661f584b50462 0x267c05780bb0466 0x1724515841884e7) (w 0xa3c16a445791ea 0x60c0b18199039e 0xcca16ac0f713da 0x28b2301c419073a)) (q (w 0xfac3728419073a 0x160422b86231462 0x190605780bb07d6 0x179c21a82d50dc9) (w 0x17042df836b0c0e 0x9d43bb83290646 0x190443f83010eda 0x8cc1f5858108ae))) (q (q (w 0xb5605780bb016e 0x188c4a480db0c05 0x2ec1f585810b92 0x1543b34457815e) (w 0xf4222bc4570c07 0xca419185c90c72 0x21fc18082750eee 0x14fc05780bb08ae)) (q (w 0x23c216ac2d50402 0x1db41948275086a 0xe7405d83eb10fe 0x190410186d887a3) (w 0x160406d841907a2 0x9cc16a894907d6 0x2ec0ac4273933e 0x11243144159815e)))) (q (q (q (w 0x104c4c784a3072a 0xb561f58581094a 0x115e4ae8275094d 0x170416a8475134a) (w 0x262a16ac0df11ea 0x3f423a805500ca 0x160416a86e50832 0x8cc139815907d6)) (q (w 0x5664cf80af0176 0x1a32139c98706d5 0x39c3a3415982b2 0xc2450789af02ae) (w 0x25a4482837d0602 0x1c0c1ce8403080a 0x160407086e507d6 0x17cc09888ca81cf))) (q (q (w 0xa8c15482ad10f2 0x27bc20885d90b82 0xe741e8898a85ab 0xda41e8c0af0176) (w 0x39c05d80af05aa 0x1b941f58703073a 0x564346858101c2 0xb56194898c82b3)) (q (w 0x1a1c33d880f0cf9 0x6140e381628653 0x119c1b944118302 0x3e2303c45f0bb3) (w 0x160448282cf01aa 0x8c409b89ef1292 0xb3a31cc3eb096a 0x8c431c80af130e))))))))) (q (q (q (q (q (q (q (q (w 0x160425a89ef026e 0x15407d413787d6 0xcca167c8f50b92 0xb3c30e8419000a) (w 0x121c1b5860111ea 0x10141be89050b02 0xc2418083eb0806 0x602002c3eb080a)) (q (w 0x37c02a84190082 0x179c07b8410859f 0xb3c1e885bf0832 0xb3e05780bb07d6) (w 0xffa0acc1590d65 0x2dc16780a9025a 0x4dc0ac8581000a 0x8c413940059292))) (q (q (w 0x1c0c1ce84b51466 0x160407086e507d6 0x4de07380af0176 0x39c09b82d507a1) (w 0x1b941f58703073a 0x1a34002858101c2 0x39e2bb86d0800b 0x66c1464005800a)) (q (w 0x1405e8690826f 0x4e41204005933e 0x2f44cf4159850a 0x9ce2d684308337) (w 0xb3e27583e106b9 0x17ca16ac4cb0ae5 0x17244ae43339272 0xf460b784de86bb)))) (q (q (q (w 0x10c616182c70345 0x179c20844cb84b2 0x4bc14282408823 0x19062c988848c73) (w 0x167233ec1ad0309 0x17ea343c59304d6 0x7c42f945fb89ca 0xabc2f941f183f6)) (q (w 0x7dc43a46e5854a 0x10141be88dc8e07 0x4cc38847478806 0xca433c48758182) (w 0x19e611383ce8653 0x10d421f83811425 0x14a44d54879945e 0x23460ab84d4910b))) (q (q (w 0x1f9616487e511d5 0x269a46ec2a90bed 0xa5c162490183d2 0x24fe17c82fb120b) (w 0x83c10a878311a9 0x854162493f927e 0xbe24c6c2f505f6 0x68a38bc2c50e2e)) (q (w 0x250213dc80b04f6 0xe420c49ab9186 0x2bc47a80fd0b92 0x124f7c58107d6) (w 0x27bc1b54a1384c2 0xfac200801d090e 0x39a241c4830e02 0xfac2008483060e))))) (q (q (q (q (w 0x9fc14285f68907 0x1a3e05e868e8e03 0x28ae0a7820d0da9 0xfac24188ed0d21) (w 0x23b628985a88907 0x39a516c4f311fd 0x1acc32d856f0462 0x2492073c3eb024a)) (q (w 0x99446c85b1036a 0x19742668526836b 0x1acc3cd89ef0a8a 0x39c13986d9036a) (w 0xdf420280a90176 0xe7421f838106ee 0x1a8436786850e0a 0x11b41f5840f07ee))) (q (q (w 0x142418435088e 0x1a8405b86f281cf 0x9ea073c47901ce 0x90c0a082cd1202) (w 0xa5416688a8836b 0x103c50a81b5053a 0x1a1405b899e836b 0x39c0028a13036a)) (q (w 0x1c5a002c69108da 0x16c44c682930536 0x6d602980fc81cf 0x12139c0db1211) (w 0x12d44a040058336 0x1600286da8337 0x157213dc3ad0b45 0x2522149c3e109e6)))) (q (q (q (w 0x73c0b04005800a 0xa56181835282c3 0x164a484890009 0xfae05780bb0b91) (w 0x166a241c1a705b9 0x16cc3af45278a36 0x1bce2d986b28cbb 0x1c1611e81af027d)) (q (w 0x286a38bc37706a1 0x1f4426d475f8352 0xf6418a835e8f37 0x22a61be843e862b) (w 0xbc23ecc5150fb1 0xfac1b542f18242 0x24962b5859a9203 0x1e3a4a4c5671301))) (q (q (w 0xdc3c7498d92fe 0x284e028876693df 0x20c250ac51309b9 0x12ec2024831803e) (w 0x286e2e086e48977 0x23fa517c3db0abd 0x494073431f863e 0xcbe197897081cf)) (q (w 0x4fa4b8c3211429 0x285611e823f050a 0x22a620288a90805 0x90246ec2a311b9) (w 0x6bc09b4a31802a 0x1b7a51ac26b1467 0x9f412046df8b0e 0x95c2e188ea946f)))))) (q (q (q (q (q (w 0x28e6295855c8b87 0x167428d85191291 0x137a2cec64106f6 0xce426e479b8f36) (w 0x1d1e11487469293 0x25c251cc3d51471 0x171c3804971829e 0x273e4e781629477)) (q (w 0x1b9251ec1f50e01 0x24e615582af1272 0x109a4c1c42d1305 0x6b41de4a3f892e) (w 0x261e1f88986877b 0x279a468c58d11a1 0x99449f49e78b0a 0x1976092865c927f))) (q (q (w 0x1f92434c58f10d1 0x161450f47e584be 0x259e0ad8966943f 0x2622507c58f141d) (w 0x16344b349898afa 0x29060d9854692cf 0x3f2521c133047d 0x7d42fc4a45941e)) (q (w 0xacc1bd4a4783fe 0x1d3c19084de9493 0x292e16682568e9f 0x192a526c229047d) (w 0x293e0ac82410276 0x1032528c03702c5 0x9fc1e7402b8056 0x29561cf898a94a7)))) (q (q (q (w 0xb6a52bc1ef07f5 0xac451ec2d9147a 0x1e4065811294b3 0xac60ff82b08197) (w 0x137252dc3bd0981 0x166415085130f2a 0x11dc3a785690dce 0xa0414485f689bb)) (q (w 0xb6415882dc8503 0xbfc1e083848513 0xa2c2fb42b189fe 0x4e4325428b8506) (w 0x25cc31442ff8482 0xe1620b881d07e2 0x1c023a7c0170985 0xa2652c8289032a))) (q (q (w 0x1c4c3cac3211025 0xfcc3c74813882a 0x6bc1358a1092e7 0x25a433181cf141e) (w 0x89438886ff049e 0x25ca4b4c0e10b1e 0x25144368417057a 0x9024a2c0e10b1e)) (q (w 0x1052241c2850906 0x10bc49549738082 0x27364e681849257 0x1c4c40e839f0979) (w 0x104225ec587082a 0xdd41a944118b7e 0x105c0eb86e6941f 0x12f62c384bd0e26))))) (q (q (q (q (w 0x38443689731289 0x1d062c387408dcf 0xb7416c82a7079d 0x21b60818372854f) (w 0x126e1b6836f0935 0x120420bc3f1082d 0x15242818a04928b 0x18a40f883c10a96)) (q (w 0x1704074881c83e3 0x129443288e681d3 0x5443a84503931e 0x3b44404865857a) (w 0x2206112882081db 0x239e12082291149 0xbca4b1c22512c5 0x1dd24b9c21d04ca))) (q (q (w 0x123c4884a0581c2 0x1ecc15088ec94b3 0x12a252ec0e110d2 0x28c0664a5f87a6) (w 0x10bc1ec84a894c3 0x299629e855a94c7 0x3ac32d85710fe5 0x2974236841481d7)) (q (w 0xdfc185465b81c2 0x2486032892094bb 0x28e2229c453094d 0x15a436f4a3989d6) (w 0xf0c22946df8f76 0x207407280e888a7 0x3a64c8845881cb 0x4d441088e70c85)))) (q (q (q (w 0x239e02d88f4903b 0x10624c8c98f01d1 0x106647a85c907e6 0x20fa33cc6790475) (w 0x112e25284a30896 0xe12533c2c106f5 0x142435843858646 0x196e193865a94d3)) (q (w 0x29ae05c80ad0b91 0x1d3e3d0813b0e9d 0x1dda518ca3101fd 0x23d430c4a6d864e) (w 0xa06059828094df 0xdca538c1a7100d 0x18aa1eac3d507b6 0xfcc4b6462b80ba))) (q (q (w 0xc9c4b289d087e7 0x1ecc2cb841492db 0x1de22cbc0e110d2 0x179c2f585bf0166) (w 0x136c027834490d3 0x271443549d189b2 0xe161c2841494e7 0x2ce05987790b8d)) (q (w 0x16723bcc89b0415 0x10b420f459d8e5e 0x16bc4a8472f8926 0x10a420f49518592) (w 0xa84236837a94eb 0x136253bc2550846 0x1d0c201452b8a56 0x27fe0a889fe8e87))))))) (q (q (q (q (q (q (w 0x22741cb856d0825 0x29e605b89b0872f 0x192a3d2c7a51211 0x1844ef428b8516) (w 0x3f4423835494f7 0xdac0688858908f 0x1cae131872a90b3 0x22ca53ec0b5124d)) (q (w 0x2d44d84a7f891e 0x2a0e19b841e9503 0x2a0a52fc49114bd 0x132a541c491085a) (w 0xc044714a8581de 0x2a2650e859a950f 0x13e6190851309f1 0x2562545c2c10a4d))) (q (q (w 0x240794959844a 0x11ec28c837a951b 0x14c41a084d8951f 0x3f400980f89523) (w 0x1a9453486aa9527 0x3fc01a88cc94d3 0x2212466c8b101f2 0x208a027c5fb009e)) (q (w 0x101c2018035002e 0x134a203c0f901fe 0x3f454ac0370072 0xdc3a44a9786ca) (w 0x92454980fd0456 0x160c42b8877049a 0x21de00286a88e93 0x2062421c3c31085)))) (q (q (q (w 0x1c5a240c3f10902 0xc941a8471786fa 0x119c491489d913a 0x289e0588a269247) (w 0x1f6a54cc3ef0805 0x226c10447db88c6 0x2a6e15b85d09137 0x22562688895099d)) (q (w 0x2a7609d87ab12bd 0x108a54fc4930fd9 0xb242d44aa181e6 0x124c1a38aa1075a) (w 0xdc07d4aa18b62 0x111c3cc840c9547 0x2bc05d85c6954b 0x2a9e248891c815f))) (q (q (w 0x26ea554c48d1239 0x1faa4ddc5b307ce 0x2aae12f880f0096 0x1002556c0ad0b7d) (w 0x222c38f470b8e16 0x15c2c5896c955f 0xd04295496d80ba 0xae016802a8a57)) (q (w 0x48404c83a9011d 0x84610887ca805b 0xea62e080571111 0x222602b803d01f9) (w 0xdca558c065108d 0x1efa559c46908c2 0x11741b947bf8682 0x95a015c02b08c6))))) (q (q (q (q (w 0x15c3cb4ab58862 0x28c052810e8f2f 0x41e2208106956f 0x29143c744418226) (w 0x171411785ba948b 0xc3a117c30b0c22 0x1234211430b86ea 0x184605685c6861f)) (q (w 0x1d5255cc33b059d 0x69c1204abb85fa 0x1b9416d4abd8352 0x28be2868a2e957f) (w 0x16920f5c1eb010d 0x19441442238446 0x2b062c887ba9053 0x187430f86010ca2))) (q (q (w 0x4c609889808ca3 0x16f2066c0090199 0x84c29e4ac382ae 0x69c46545578aae) (w 0x27fa562c501100e 0x155c2af4ac78456 0x1f5c10887e88aaf 0x7761ed81dc8423)) (q (w 0x7aa1edc2c304b9 0x15c2e041eb8762 0x179c0b043b180ba 0x1be20b0c24f049a) (w 0x57237cc2bf0afa 0x11fc524415d9186 0x292606e824e8faf 0x15b420f8321099d)))) (q (q (q (w 0x139c0f384de9593 0x14d629a853b0676 0x17a229dc14f0419 0x139429545e98442) (w 0x10f404f895289cb 0x10f61a18424813f 0x2862295c0ef04b5 0x13124a9c2210b66)) (q (w 0x3406644c5835e 0x3360678422801b 0x140a50cc1a905b5 0x201450f45038762) (w 0x6a43a447338e66 0xaac06c82d905b6 0x201609184aa8e93 0x23404483c500ed))) (q (q (w 0x2e455640778106 0x2261ca83968107 0x286a046c7190f41 0x7dc1cbc0d101ae) (w 0xf1616c82dd01fa 0x1b223d0c0d11341 0x286e35f89a1800a 0xd9e22d836708a9)) (q (w 0x1b0222ac33f07a1 0x2534359445b800a 0xf461a183d0943f 0x1fea363c0050d8d) (w 0x32400747fb81e2 0x19cc3334aad818a 0x19ce3e481830ccf 0x15fc10689350e11)))))) (q (q (q (q (q (w 0x243e091890e926b 0x16ec05783ef13a9 0x15c02e85dd0bc6 0x2afe31b8abe9597) (w 0x298a395c2c70e55 0x10b452f4a6388c6 0x77627881dc94bf 0x2a6a55cc42d1571)) (q (w 0x163c0764a9b8b12 0x2262c5808881db 0x29322c7c3010e15 0x16344cb470b815a) (w 0x24b61bb892c932f 0x2b220aec58d02b9 0x161c26e45638ac6 0x161e032896c89bb))) (q (q (w 0xf121a4caa10691 0x31c0ea43c580ca 0x2440ef808692db 0xc842fd40918132) (w 0x874131818a83bf 0x29362d68a588bf7 0x1d8a52cc97b0d41 0x144c4c247398e72)) (q (w 0x246a550c21d0526 0xc4c1b9491b8b62 0xc4e55c84e51306 0x13021dfc3bf1419) (w 0x14e44d344e5834e 0x2ad24d3c19f0342 0x21dc3534a0d84be 0x9b4135824c90ef)))) (q (q (q (w 0x2ae6273870c956b 0x3ea564c4931239 0x1352566c05b0176 0xd4a567c1cf03ae) (w 0x2432568c3550616 0x55c3774ad388ca 0x133438946ef8afe 0x2b5e484868495ab)) (q (w 0x235a56cc4650d09 0x51c0c948d780e2 0x88e164822295b7 0x112a56ec5750d7d) (w 0x20544a149a5934a 0x55c44286d4902b 0xafc41c4943829e 0x3e447380fe95bf))) (q (q (w 0x70c1c8851091cf 0xe46193841a8387 0x18041d88a0f06a9 0x283e29286570cb2) (w 0x1b92570c5ad12d5 0x36c20a4ae38c6e 0xc6e18d840c882b 0x21520f4c1e911d5)) (q (w 0xedc252485580e2 0x14e629c85aa876f 0x22b2572c9f50e3d 0x275402e8acb0ada) (w 0xec442d48ad81fe 0x11cc42f836b0c52 0x135242dc891077e 0x2b3c16d81c7039a))))) (q (q (q (q (w 0x284c1af44d58afe 0xfcc549832e95cf 0xcbe23c841b01b6 0x88a20dc07115b5) (w 0x39e2d880e70422 0x2012111c4d50b89 0x2b2c09e480588ca 0x2b2e1b88360827b)) (q (w 0x15142a481ad1135 0x12940d483989137 0x204441e8641131e 0xacc16d87270fae) (w 0x1f5e15a89d88733 0x1a424ecc7830d21 0x160c41c4adb8aee 0x2bae069889895d3))) (q (q (w 0x2a9e5548aa706e5 0x265a2eac5d50ce9 0x223c35c499782ae 0xa5c10b82f69553) (w 0x2bb622886be842f 0x3a4f7c2bb13dd 0x1f643dd443d887a 0xc6e231831a8f77)) (q (w 0x2b2a3ecc22d158d 0x259c0ec4ac7892e 0xaf40e8851f02b6 0x746046883482b7) (w 0x40c39141d99212 0x119425642bd892e 0x73c5194835824a 0x259e127824d156a)))) (q (q (q (w 0x26fa0eac46303a9 0xfb400b837501ba 0x3e425380ff07de 0x2dc3c687150f22) (w 0x18cc466471588a2 0x1e3612f86908c67 0x14424dfc25f04b5 0x23fc20d885511ae)) (q (w 0x16cc131821d09e6 0x124c309485587c2 0x2bbe14f88ea8c27 0xdcc3cec79d0629) (w 0x10b4248848d083a 0x1442578c4cb019e 0x13ac0f44af3871e 0x16cc17588ff0ab6))) (q (q (w 0xcec01241e987c2 0x14f42ae42eb89d6 0x11aa47fc3e11506 0x11ae2488a5f14ea) (w 0x14f439a836d06e2 0xcdc24883b28e6b 0xd6c3cc802e8767 0xc3c3e080cf06b2)) (q (w 0x70c0de83b306e6 0x23fc39a855b0a1a 0x10c416482c7010a 0x1f9c2e1812705ce) (w 0xbac32e85b30012 0x1e66216885507c2 0xb7c0e087350ab5 0xf842d98431058e)))))))) (q (q (q (q (q (q (q (w 0x1f9e10988ea85bf 0x7a62d981e905f1 0x7045798af11215 0x1f9c0f448eb8b66) (w 0x2bba0f4c65d05be 0x170c0f488eb0aee 0xf8417587c70cba 0x7a62d9842d10aa)) (q (w 0x20bc47f84f10f31 0x7a416182c705be 0xbac2d9865d0f8e 0x156a0f4c3e1085a) (w 0x12cc29e8373071e 0xb8c1728707061e 0xbac2d98253058e 0x15ea129c3e1085a))) (q (q (w 0x2141d9837308ba 0x2bcc1c7899d024e 0x1e72042c25f0012 0x68c1ed80cf083a) (w 0x237c24683730a1a 0x16cc2a680851216 0x240b981e904a6 0x10b417584f110aa)) (q (w 0x4943ee408587c2 0x2142ad87350a7a 0x10b417585b311fe 0x1764259408587c2) (w 0x16cc09287df0fba 0x1a3431e86d08347 0x1a1453e867485bf 0x49c34888550d1a)))) (q (q (q (w 0x10b40d1829f05ee 0x16cc12f808507c2 0x11aa042c1e904a6 0x94e1b68371066e) (w 0x118c02889b50d7d 0x33c20e8373062a 0x12c425983db091a 0x214176882f03b6)) (q (w 0x1a4417588550012 0x68c12981e904be 0x1f1c2d983e1085a 0x68e10c8a2e810b) (w 0x19aa0f4c0851435 0x1406d86890eea 0x1a04494866c84a7 0x49c12986bd0d16))) (q (q (w 0x1274316834a853f 0x10bc53184631352 0x16cc1b6836f03d2 0x7a6042800907c2) (w 0xb2453f849506e5 0x13ac49942e38b66 0x26a4206834b0042 0x241f0837308ba)) (q (w 0xb3a172c319085e 0xbb447e42cf8672 0x267c36442e785ce 0x6f401780a905d7) (w 0x1fd41ad81c30a22 0x1ef4173855d0ab6 0x16cc46783ad0962 0xb3c42a800907c2))))) (q (q (q (q (w 0xbe217831905ca 0xbc1af8a130d91 0xbe1f0842f0632 0x70a14fc125053d) (w 0x25c0f589530fea 0x49c110806f0132 0xb3e00483e10b66 0x94a172c45b0d95)) (q (w 0x1a42129c5b31542 0x1a2c3fb805f13be 0x17e35e85b3053e 0x28b446b841b0a21) (w 0x16cc131821d09e6 0x94c02f866c853f 0xbc14f82e5059e 0x1b6404281e905c6))) (q (q (w 0x10bc1f08ae6805f 0x1b443aa869080bf 0x13ac2bc868d0daa 0xbf418b873909e6) (w 0x12c41d783ab00be 0x17e21783e10b66 0x199406d87750ced 0x15e43488085816a)) (q (w 0x94e27981e9933e 0x7a64b7812703d1 0xebc024840912d5 0x7a410e82931472) (w 0x25bc1f085b304a6 0x17c0938373085e 0x17ea024ca1b06e6 0x6740de853d02d2)))) (q (q (q (w 0x13cc1498a2d0a22 0x1fc202fc5b3043a 0x3e20b7c16f09ae 0x102c05380cf010a) (w 0x3c03a86911266 0x25bc26f833f0af2 0x1d8c0b7896b0886 0x26ec1b8857500be)) (q (w 0xf8421785b308ba 0x674288405f85c6 0x1d8c02f853d0aae 0xdc417183e10b66) (w 0x11744dd82530aea 0x286c4b7842f0092 0x12601786d90d92 0x2a0c45d830f06e5))) (q (q (w 0xc3c424405f885a 0x1d621680ef0f86 0x126017805f0091 0x299202fc42d0c09) (w 0x10c4163882f0a1a 0xb7a042c36d0586 0xe3c2bd840d0152 0xe1c2ad835909fa)) (q (w 0x1f0c0ed84d703ba 0x214441869104ba 0x16cc1f0842d1006 0x132402f800f01de) (w 0x200c042825904c6 0x132402f800f01de 0x17e21683e10b66 0x22ec216870f0da9)))))) (q (q (q (q (q (w 0x10bc0ea405f80be 0x127455580f4810b 0x298c04280a314c2 0xdbc1b685b312de) (w 0x202c29e40a79436 0x1cec39582930346 0x16cc131821d09e6 0x79c3c940f586da)) (q (w 0x3d4316825d02e6 0x1274164880f001a 0x286c4b78a63010a 0xdb41b7805f014e) (w 0x1b642d9802f0092 0x1104087400d8d72 0x1262bc8690805f 0x1afa02fc5791435))) (q (q (w 0xffa053c5790f22 0x22ec06284cb0282 0x1a3439086e3001e 0x1a1446c85770032) (w 0x17c2078635014e 0x1654348825f048a 0x76a053c00d0d9e 0x3d617989730c36)) (q (w 0x24c24d806f1171 0x156c27881c30a22 0x203c09583e50aba 0x97c2d787d5116a) (w 0xa4441782970532 0x1e0c0f381e502d6 0x1fac36d406f8db6 0x1faa037c25f00de)))) (q (q (q (w 0xb242d78aab01ea 0x1b64053806f0db6 0x1a4412f86b9001a 0x29e1f2812a80df) (w 0x1ba20b5c0b913c5 0x1c04153416f84fe 0xe9c1f441a394ae 0x49407341bd8712)) (q (w 0x5b6163816c81cf 0x1a420e1c8bb0879 0x222420840198032 0x76e45d870e83ab) (w 0x9220f2c46f082d 0x1a420f3c24d0fb2 0x24143da41e9905a 0x11c40042538f6e))) (q (q (w 0x129421a80e8808f 0xf641e9837284bf 0xa4e56681e68523 0x18ca14fc5010f55) (w 0x9fc50842a788a2 0xb1e1ee84ae8587 0x9ee20f827b1391 0x168c1b683a70f9d)) (q (w 0x1a42167cacb06c2 0x88403f42998532 0x10ac4b6407f8242 0x22fc51042df88d2) (w 0x17405c80fa85c7 0xb9e27584e085cb 0x15bc2b684bb0f11 0x1e8448442ed817a))))) (q (q (q (q (w 0x15f423f839885ef 0xcde23a83b6862f 0xce628d860d0a91 0x201a19fc3270b2d) (w 0x2d4241434b8362 0xa7614e869086b3 0x1a420a0c1410d21 0xa5c34841498292)) (q (w 0x90e1218690852f 0x1a42064c0c90d21 0x99434840c5818a 0x5160a2869084cb) (w 0x9a2130c2610d21 0x8cc13342698466 0x536119814c84cf 0x1a421adc7ef0d21))) (q (q (w 0x220c348436d917a 0xdc646c869086df 0x1a421c4c7d50d21 0x8cc347438f87fe) (w 0xeae3f286908733 0x1a42119c2330edd 0x2aac34843af927e 0xede55686908767)) (q (w 0x1a421e9ca0d0d21 0x85c348405f80be 0x3d607a8690842f 0x1a421edc9bf0d21) (w 0x94c34843dd91ca 0xc24398895e84a7 0x5c00a87868613 0xfa61028184802f)))) (q (q (q (w 0xffe25a85151129 0x102606088310481 0x131a205c0bd02f9 0x15241aa814f09f2) (w 0x60c17e812d09fa 0x1f8c1f487f90796 0xd3429f820500c6 0x21944ee406382ee)) (q (w 0x290a1f4c225049e 0xadc1f444178172 0xade099812f0ea2 0x2b2a1f4c42d0c61) (w 0x12c448182911306 0x158450e441b8926 0x110621586ec887b 0x3a221c49315c1))) (q (q (w 0x32063c90d018e 0xd3436886d50e7e 0x24f419d83210aea 0x1f1c36d8085085a) (w 0x11a63e386da88b7 0x10b44d487c10521 0xcec39f86d488d7 0x1b44006846b0642)) (q (w 0x18142ba834d001e 0x1d2234c469085a 0x97222dc46908b6 0x1b5c16c82a10a76) (w 0xb7c32387270da6 0x124c190833b0d66 0x26643e180ef00ea 0x116c2ba842d0092))))))) (q (q (q (q (q (q (w 0x6740dc85e480eb 0x110c255850f0252 0xe4c3d686db0926 0x31c01080270d0a) (w 0x2a0c3028575001e 0x12404283d900ea 0x116c359842d0622 0x154c4d385b68373)) (q (w 0x12ac1b181290126 0x16dc25640938952 0xf841f189a70252 0x4140d080870126) (w 0x12342228021004e 0x2b4c18c8373081a 0x116c541842d0c0a 0x181400781b900ea))) (q (q (w 0xdca010c075085a 0x2a0c0dc80211306 0xdcc4c186d48043 0x11400740279506) (w 0xcec23580a306be 0xc4404286d5071a 0x9e216802707b2 0x11619e885d0849)) (q (w 0x21401080a301e5 0x10b41ec8311008a 0x15fc3dd86da808b 0x109423683210db2) (w 0x9c0228a9f0fda 0x246436d4027885a 0x12401086a1008b 0x1092013c0270886)))) (q (q (q (w 0x2a9c079830f1092 0x860138021085a 0x123421180a50889 0x9c541802106e6) (w 0x2a0c1b94021885a 0x84231845d004f 0x92c2b7880c8043 0x21e0d684e480eb)) (q (w 0x18a2049c4970b45 0x41605c85c1131e 0x149a094c6e10d4d 0x15f454541a18afa) (w 0x55c2c68074835b 0xa8447688d080eb 0x554524407580ea 0x92e097867c8373))) (q (q (w 0x84e2d7821305e5 0x1b9a16fc82313ad 0x3844ba876515aa 0x21c219ec0b908ee) (w 0x22ec1b743938b5e 0x239c3018a6a86df 0xcbe4c3832e87b3 0x145c19687b10825)) (q (w 0x11dc389432d88ea 0x104e01c85c887c7 0x1352221c0410b99 0x3240894445869e) (w 0xa84483445b80f2 0x11a617b862888c7 0x161419c897f0879 0x286416c43398a2a))))) (q (q (q (q (w 0x11be05f874288d7 0x11d6242848b06d5 0x161430681c70879 0x3f42b68a94891b) (w 0xfac3a687a10802 0xdac31484070176 0x3bc21343eb8afe 0x1d4401e86fc8803)) (q (w 0x15a44aa8562880f 0x2ac2cd44958a2a 0x30606083088937 0x163a184c1b30989) (w 0xe54404449d9386 0x2dc456439586ae 0x12ae2c48ade8953 0x1dfa257c00b1519))) (q (q (w 0x1ffc16f42b7856e 0xc04176813b093a 0x36448f866485bf 0x1dfc44e82de85db) (w 0x12d40ae830113d6 0x104404415d844a 0x171c0d142df806e 0x10f437a449d93d2)) (q (w 0x4c20944b38a2a 0x16ea009c35706a2 0x1a121a8c0d301ba 0x216c35c441395da) (w 0x131619d872e8977 0x1a32263c9610939 0xebc1d541938326 0x142c2ad43ab8b62)))) (q (q (q (w 0x63e0c7868c875f 0x136c190814f0f3d 0xe1a26bc0e109b2 0x174226cc5a50e36) (w 0x15bc4e244e184d6 0x13965198137047e 0x19a27cc48513a5 0x3e407f80d301ba)) (q (w 0xd640e4864a81bb 0x3e416e803505b2 0x72605a828701fe 0xba1acc42f15a5) (w 0x67c14e807d156e 0x1f61db8112805f 0xa144e388630e3d 0xa7642d8694833f))) (q (q (w 0x1f6a279c4f30d19 0xf7c03f44fd885e 0xf7e24c88a080ff 0x84a20dc42d0835) (w 0xb2c1c942138596 0x84609082108597 0x101a1c9c5ad0c25 0x162c19644078b06)) (q (w 0x7360e6848c865b 0x56a086c4a10219 0x2ec00b415b8b0a 0x2ee2c5832e802f) (w 0x1a32197c4b5152d 0x50c3464215842a 0x5060a0868c8287 0x1a32107c20f0d19)))))) (q (q (q (q (q (w 0x874346421b8436 0x1236274868c843b 0x1a32250c4ed0d19 0x98c34644e989de) (w 0x996132868c84c7 0x1a3210fc21f0d19 0x1b4346407380e6 0x1a6034868c80db)) (q (w 0x1a32035c06b0d19 0x9843464145828a 0x5960b2868c84c3 0x1a320b4c1690d19) (w 0x1c43464147828e 0x61e0c3868c80e3 0x1a320b3c1670d19 0x624346418b8316))) (q (q (w 0x6460c8868c8313 0x5c20c6c18d0d19 0x5dc0b9417182ee 0x52e0bb814a82e7) (w 0x13d2276c17709f5 0x5dc13444ef82ee 0x9a605b82a682ef 0x137a153c21d0321)) (q (w 0x78c0b844f582d2 0x124c1a48a7482e3 0xbe20f1c4290042 0x18343bc434984c6) (w 0x140616e86b289f7 0x1ae21d1c3a30da1 0xb943c7450d9242 0x8fa020c041064e)))) (q (q (q (w 0xb9605c80fb002a 0x143e0b484a10319 0x144636783170d65 0x8c0c3852b001d) (w 0x61e13182a68047 0xc32153c5710e8d 0x14f6202853b86fa 0x63c12b81430861)) (q (w 0x1c3450d414384c6 0xd9401b89b48a9b 0x173413f8a4e806f 0x83438481d3006e) (w 0x2aba1b2c57f02b2 0x18cc22784491126 0x26aa2a9c57f096a 0x15bc114805710d2))) (q (q (w 0x1acc07c891301fe 0x126a2abc57f017a 0x250439985150ace 0x19742f386db0db2) (w 0x217c36785bf036e 0x6de122826310b6 0x28540d782230bb9 0x88e2b7863b047a)) (q (w 0x177c2df82291429 0x179c11189408937 0x1acc0b783650936 0x33c02e8057036e) (w 0x91405e80f901fe 0x1a842ab86850afe 0x88e00b8294836f 0xa1444b89cb1429))))) (q (q (q (q (w 0x6dc375822502ba 0x88c05e82d102de 0x122c454415d8afe 0xa561db8242836f) (w 0x2d41438a310391 0xa1e54c85c68393 0x9941794365815e 0x5a413187ea8937)) (q (w 0xd1402682588aaf 0x13627a843104c6 0x10e04c80430129 0x39425e88ef03e1) (w 0x251424489470c82 0x36c244881281cb 0x1b2436f86d483e3 0xd1636c86b90fc2))) (q (q (w 0xd14072816903e1 0x145417286b90d42 0x198406d89850df6 0x14fc2be85950912) (w 0x33c12d40e5881e 0x4fa0f8c1691026 0x51c0c542e58036 0x59c0788254828f)) (q (w 0xd161428a0684ab 0xe9c0238025001d 0xcec4c984e70a6a 0x26e41cd88a2804b) (w 0xe401f80fa808f 0xfe16483488073 0xaf21a4cab31219 0x11041a488ab08c2)))) (q (q (q (w 0x15542a78092857b 0xe9e10f81928737 0x20e21b7c2c906dd 0x1082230c2bf124a) (w 0x1ccc53b846d029e 0x50c0a644218a2a 0x5a40c8818f042a 0x38c51d414389d2)) (q (w 0x7c00e87108323 0x7e0b4825a803b 0x7dc1e788dd13c9 0x5a424684de879f) (w 0xe9e03683a68913 0x195c54983690b7d 0xe7c0eb822d0a4a 0x1bbc4cb824f0492))) (q (q (w 0x3640ab857f0a7e 0xecc07a8256845b 0x5ca07ac2c90f1a 0x86452584cb0096) (w 0xb241798213043a 0x27640b283d28097 0x11443b84219852e 0x12a179c135017e)) (q (w 0x242433d439f84c6 0xd1e1a384268767 0x2a1c396889d11e5 0x50416244bd896a) (w 0x19d416485e88997 0x2f441d89270d42 0x2f441d86a1073e 0xb241318254873f)))))))))) (q (q (q (q (q (q (w 0x1b44179801884ab 0xa842f442f3800a 0x149629489ac89cf 0xa8416488150d41) (w 0x14a436484790b4a 0x53c3d180188a6b 0xd0c271840f0da2 0x1ae402785290a6a)) (q (w 0x1b42271c52509d6 0x22dc350452595ba 0x11c32985048a6b 0xdfc4f4870b0b92) (w 0x643aa81351196 0xc625b8031081e 0x14a4316809306e5 0x266c462822e8a0b))) (q (q (w 0x229402389e9138a 0xdfc4b0870b103a 0x6409a87551196 0x1b4425a857f081e) (w 0x15d422085050daa 0x972117c6bf0d72 0x2aa406782cb02e6 0xd3445786a10592)) (q (w 0x976294879282e7 0x5cc12e88af0d41 0x125c2d04173845e 0x1ff42af83730a16) (w 0x19d411083e503ba 0xe7a110c4f1124e 0x1b52117c4c9146e 0x4d4342822f12a2)))) (q (q (q (w 0x2f411086d105e6 0xfdc50d834d00de 0x3d441483708443 0x3d611086b90816) (w 0x95a110c78b0d41 0x1e94342422f82ca 0xbce0ab87808597 0xe7e190877b12f9)) (q (w 0x11be342864708dd 0x9d44fe813d06ad 0x22c430a81b1097a 0x1b4440b858f0b96) (w 0x2b24497413d8d72 0x212439743578926 0x117e485846708be 0x186418544678926))) (q (q (w 0x1b544d986a08617 0x1a842bf8916897b 0x49c12944f18daa 0x85e093821684a7) (w 0x13da149c0d90525 0xf5c296855d075e 0xc84067897c875f 0x124c0ab80750492)) (q (w 0x926249891080eb 0x23da1ebc86f0ce9 0x20642b883f1082e 0x12b422e82908a17) (w 0x13f432f842f0962 0x25c0de808e88bb 0x144c4a5854903da 0x1a6414e8692811f))))) (q (q (q (q (w 0xe5c2e38a3c812f 0xa761908716837b 0x9840b380f104b5 0x59e523836a81e3) (w 0x1b3c1cbc4bb0d7d 0x12c60d48a24895b 0x13f615a82bb026d 0x2baa2a7c39d0e11)) (q (w 0x10dc16b45558906 0x57405e839e85af 0x724342415d895a 0x5760ae86d4873f) (w 0x156e35c86b31436 0x1b9412c83b10ed1 0xb7415081ff10be 0x1b74350826105b2))) (q (q (w 0xa54342455f8db2 0x12d447c84a9025a 0x98456d86d1102e 0x9f43a486a101e2) (w 0x156c50d86d50abe 0x3f406b80ae852b 0x17dc42f83b101fe 0x1aca2adc2af0dca)) (q (w 0xa5635f86b9052a 0x57650d815d0d71 0x7e22adc2a50ab5 0x2a1c4ea889d07da) (w 0x1b4440b80a9096a 0x9f456d8243027a 0x15fc2ad82d905b6 0x6940a086d50d72)))) (q (q (q (w 0x14fc350839304c2 0x57414a84ad0e92 0x283a09ec6bf1436 0x261c3d984d5090e) (w 0xc9c2bf80db082a 0x4f4359415d92ca 0xa5610a88d4827b 0x20ea1f6c4bb0d9d)) (q (w 0x22cc35044ad8732 0x39a26ac5b10926 0xa5417d40e784c6 0x9942d881250532) (w 0x94c42882ec852b 0x13543c58265052a 0x1ae409e83ed0b62 0xbee28985aa827b))) (q (q (w 0x7600e8719104d 0x4f650d813d0d7d 0x21021f6c5131411 0x59c16e44d58776) (w 0x28f415782a5033e 0x11cc41584d50c4a 0x19c0f985f682cf 0x120c06b80170b8e)) (q (w 0x5bc370885f01fe 0xabe00b87a0833f 0x135441580ff0c52 0x4a605e812908e6) (w 0x1e8403381f30be5 0x67a0f9c85f01ae 0x4f4359834d017a 0xe842a7813e833f)))))) (q (q (q (q (w 0xf343b585dd12ba 0x34c06e83510b92 0x3fc07c808d006a 0x1dfc0d780bd0b06) (w 0x74407c40d38dd6 0x16b4233839e81bb 0x7460da85c0827f 0x2ea0cfc19f0d7d)) (q (w 0xd4647488c106ee 0x7f616c81fd0dc9 0x12d419783311281 0x119e56d86d086ef) (w 0x18a42f5861f06ee 0x20ac23984d50c4a 0x67c09e834d0d9e 0x1b522a7c6d5000a))) (q (q (w 0x153e2a7855b8afe 0x1f4c372888d0aa5 0xb6416e82a5010e 0x12d4449888b08e6) (w 0x7e41fc88e2810f 0x18cc1fe81e8854b 0x9c416d8573054a 0x9f4539826d04d6)) (q (w 0x12d44458893010e 0x9840848adb0da2 0x4341f5408788e6 0x213c253847d022a) (w 0x104c05b82690f22 0x1a8423980870d0a 0x67c09e834d0d9e 0x1acc2ad86d50a9e)))) (q (q (w 0x11cc48040878e92 0x20ac19788931076 0x21e04386b2821b 0xddc0af85170745) (w 0x17242df86230bce 0x2b6c368832f1116 0x2664007885f0022 0x1b54350857f01e2)) (w 0x10b42498005069a 0x67c043813d0e92 0x118d66 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,220453289377796),(6,1013416031312281672),(8,631418941203226601752908963880),(9,15089796980401340850194),(11,46732801024005),(12,1026874047126208553),(14,4169401049958079438853),(15,1040432681274490920),(16,123709488275657),(17,64986515060305552884154408),(18,628946084029577262529404018834),(19,1013429777355866313),(20,544758907139040309621623595156),(21,8302007727800624390277),(22,62569032400989367489888392),(23,52291945363584463420923956),(24,532355022271660110745675923497),(27,3800484189479333322759),(28,4764893191),(31,77380661164109204261437480),(32,1764750396223819852622602906550290),(33,7674638256168252833927),(34,17046102069),(35,2048731366867555096260306188517382),(36,1744948),(37,633902378027481710916028268727),(38,4706091021030469692809835504304168),(39,1148550411634647175),(47,1753140),(49,1031386441974095889),(51,21762140573662811898560516),(52,79723788034088),(53,110510113611816),(54,79723788017704),(55,869295340913229876),(56,110510113595432),(57,110510650499112),(58,633902377437118297076432035881),(59,5435965562736259444524163035881476),(62,66497856775238580838645812),(63,8892253987565024190600),(64,9445818460806795624557),(65,216057591799814),(66,1013427027905683604),(67,77077507511629393930395688),(68,56630687965263),(70,3691421701),(71,39881687938962874232937166036769054800),(72,62871743399174749788635270),(73,1153061708313092311),(75,1008922878186799158),(78,25389360799404313821626372),(79,28715161434176124608938005),(83,8892339564756990173340),(85,6375858196),(87,222656809050118),(89,1823997983205769222),(93,56631359103052),(96,55531041890309),(97,43985364631593),(98,86321663205428),(99,66498890031621679220957318),(100,86321663090740),(101,66498779238544706290983045),(102,122060287959063),(105,279805582297402214682540285992),(110,218256749535252),(114,900789752046477365),(115,77077876451004021784944680),(116,3431499767861163425820),(117,463918595274448951),(118,391843407506776071),(120,968374534258720808),(122,5192928280799765071684865515757609),(129,999920078253432979),(130,240188780698889960293157453830),(131,121508518387858),(133,53332622827535),(134,292188005226238054779490836535),(139,6375858184),(143,90716957876292),(148,64080152498259740638838837),(152,2292162378722577750525911377485865),(155,2361457992901016780828),(158,1148544363045388328),(159,77077913344504265039159349),(160,95118829191208),(161,4685801179857093708947682840977448),(162,90718635196456),(163,70126146975193350708174888),(164,828757449729155124),(165,1026915284114505769),(166,1026915284114505781),(172,454899300049461268),(173,572013781216280623),(174,4649083966363760402497),(176,970580657874800283588296359942),(178,100617059360808),(179,508960089911599157),(180,127005875298344),(181,3320765255823652986886),(182,1040437629144195247),(183,46733606740021),(184,860287595594170409),(185,5192928280800576773472199637631017),(187,101717039816745),(189,108312969494662),(190,4899282964),(195,72846340790326953545629736),(196,6789194543930004275240),(197,8560118009300832780328),(198,8560081975006121230376),(199,8560118003803140194344),(200,160950643255229123010412724228),(201,8560118009300698333224),(203,1071984270166909129),(205,727944410211966414434402107398),(208,572024230469156911),(209,1819524072808554537),(214,69827176570927),(218,1476534279),(219,314465787703444085630595989524),(220,531454995955261447),(222,279794095878617722693699551236),(225,8523368657783106977924),(228,4362510365),(229,1148550411634532553),(230,69825900978223),(232,1787941147902091268),(234,2068986535140217422234470829850628),(236,218256749535261),(237,8523368657784315240580),(238,9445818459157327061168),(239,1148550411634647111),(240,1144046262788145329),(241,631418941572175005576223408262),(242,531478088451285014),(243,35665599322618872151064580),(244,56826302378620841930293300),(245,16040190086),(248,69822255308792517060386856),(249,1724183099323233670025751610597380),(252,4132561616003654074417),(254,217707664867345),(262,56631627399206),(263,106114751782952),(264,9445602261634724896913),(265,9408924951217557668015),(266,106114751766568),(267,77379554359468629777588276),(268,869298644212678696),(269,106114751537192),(270,132504104607784),(271,132503030603816),(272,12214509621),(273,382846105198960645),(278,1085436786341503017),(279,855785096552505384),(280,454917444139106381),(281,85767611654165),(289,846777896022474804),(291,1148550411634417830),(292,9445881516150925041879),(293,490921499461754888),(296,141295700803648),(297,77380661308229890432180276),(298,9408807857626910089256),(302,9445881516150924779703),(303,29319882598398821862572060),(304,101717106917416),(305,106115288719400),(306,106115287646248),(307,105565532897333),(311,53331213451281),(313,5838905373),(314,55531042119757),(317,77380661330763833635692744),(320,2398351474450225078278),(323,14942277077601041301508),(324,1819524076029878325),(325,1000271571706995785064201109508),(328,123709689569481),(329,4353814441452332482601),(330,9408852893621438283816),(331,106115557072948),(332,106115556941876),(334,109407648718921),(335,508962286652989476),(339,247613700187312731283102154756),(343,1787975784867225609),(344,4169419074803425943564),(347,38387748587202080204464166),(350,77077101647232625978974365),(353,2068966730215651793863039443591174),(354,140200686117036),(355,77379554490089513793355921),(357,855785096552349749),(358,140200551833772),(359,5192928280498898865054328204984476),(362,36876591429803774273183794),(363,531478638341349426),(367,454910296507867143),(369,4169324483266855952406),(370,10773348923201055662101),(371,8892402627247341117606),(373,1753108),(374,702640711606394908),(376,58337681405931764137042065),(377,4353927053983474966569),(379,218256615120900),(381,140202632265839),(383,30527590793274302167826436),(388,55529901105197),(389,15052993570294655918084),(391,1013430327178879126),(393,8892371100951109099721),(394,68010047270111171421732997),(395,8523620417),(397,8302007727800557142149),(398,140754603065407),(399,348489191426497603892315798599155198771376),(404,47153641555681391724101660),(406,508963389251969103),(407,64878099079175),(409,30829748465705265861550086),(410,98531217821736868141146180),(411,53332153065545),(412,572019281995890735),(414,38386973832958183658029077),(415,572013783363952695),(418,508942496181952557),(419,69521425950597087591841926),(420,7969952819826344042629),(421,4685981958108189401125),(424,6913007703),(427,77077507516135194125517000),(428,1013427027636887685),(429,846777894210412596),(430,29319882602901317951209476),(432,9445881515601102094542),(434,1824008432324231172),(435,1567305453124878364),(436,3691323399),(437,224306412503116),(438,688180),(439,9408807857626910064692),(440,106115556081692),(443,54172004148843778249769255118813184040),(445,69826371108926),(450,292188005152419547238335954948),(451,9445818464106941358256),(452,9408924951217289035828),(453,9408924972660719100111),(454,1040449725718405270),(455,7121181884158260445212),(456,56631359103049),(457,9408924968811555643564),(458,3726625152293264719880),(459,14228717665),(460,1008859098793811989),(461,9408924965513020973233),(463,10469515317),(467,72846340749784110129520680),(468,218257957208068),(469,77077507516122547593936948),(471,42540468476322859581028254412111716393),(472,218257957208073),(473,819740897712709654),(475,86321663098932),(478,4132561606655657517102),(479,53332018831433),(482,328798510952816644),(484,109960827248721),(486,62128917282833),(487,122105861505443157737021478),(488,1044962121572868231),(489,869295344940531764),(490,132505782591689),(491,9664274487),(492,224855966785577),(493,869295344537747508),(494,56826302378620841930334260),(495,9408879927867479810249),(497,572017632325853206),(500,70126220946838673564442760),(502,131399223476269),(505,64877494984723),(506,9408924972660920205478),(509,69823350833199),(511,6612380003227904151515140037656648),(512,999917328065290387),(515,34088551882759),(516,46733271146501),(517,46734143561769),(520,252556090025577527100190015492),(521,116558702321757),(522,6308945990),(523,29140413915141),(524,15089968124883896418308),(525,9445881507353758081184),(528,4381532844222993411304503647281255),(536,106115691372716),(542,67627347927078),(543,3542193746400837730332),(544,1148536116775346377),(545,21460573363691889757585447),(546,3800394110890521518089),(549,1837530776884461597),(553,62128917159965),(554,1044962120633344135),(555,15052998081041377378381),(557,66497856775238581174181940),(558,9445881507353623863456),(559,633902378027459208862622097565),(560,69826908110903),(561,105007051874326),(563,819252),(564,3320765255823653052420),(565,4362584109),(567,702612125109461045),(569,6510305365),(570,224308895670348),(576,572013783632502857),(577,35737685041172),(580,1040457421293019176),(582,128108608659496),(586,7969961783588983464019),(589,77378373754336014173110312),(590,4685765757837814939654),(592,132506789404712),(596,30528513220562076968484893),(597,8523276338),(598,1008859098793828405),(599,12215050373),(600,62127776178221),(601,572019281995743270),(605,13422567509),(606,126456051515433),(610,1148544913673740489),(611,38387195094806776053530642),(613,9408708777334387671080),(618,7584096335),(619,8781695141200809091127),(620,77380661380312226703450177),(622,70126220757660545743331415),(624,572022031244566587),(625,633902378027486214512098156585),(626,250083232999524664507516551188),(627,77380144655277887897870399),(628,128108608430120),(630,1080992018976014377),(631,1080992019110461481),(632,126456051515445),(633,132506789158952),(634,1044962120432017448),(635,1049465172316979241),(636,314470926154735826961646960686),(637,2576168112700791787168167268515856),(638,2361467001750142943260),(640,12885393456),(641,38386973864493275043479561),(642,633902378027486226611491643585),(644,62128917299273),(645,2393579377291956744097573215051817),(646,109957001699369),(647,72846303851798961427906600),(648,15033958527),(658,819284),(659,4686022498755535159343),(661,968375087236694163),(666,13423263785),(668,77077876473537964384174254),(669,11953940570858649591812),(670,802215372033894032627111985156),(673,200118431785009),(678,1044962121371689126),(682,17115128945972698464917962596785750020),(683,1148544911525994536),(684,40135395975206),(690,69825297104947),(707,3800470679781305139209),(718,38387748713328161289912356),(719,1153061707239137452),(720,1148550411030372524),(730,4362469423),(733,213856219611140),(734,8523276326),(735,216055242866692),(736,218254266122244),(738,213858904293420),(739,222652312633348),(740,224851335888900),(742,17531416839961858464342022),(743,3318029),(744,572022031244574779),(745,64874877435942),(746,9664127017),(749,3318043),(752,3252517),(756,77380144655278989489971345),(758,3350823),(759,216057927548972),(760,69825297129531),(761,217707194990636),(762,4132561614353581309996),(763,222105241501740),(764,224854020571180),(768,216060075294796),(769,5838807047),(770,972895730502393991),(771,123709890871453),(775,572019281996062758),(776,1823986987552522244),(779,3318085),(784,3318087),(786,222657145061452),(787,14757823148216879308818),(788,217709342736460),(789,55530236723205),(791,1040453574143418569),(794,17046446175),(795,26642915369),(796,292763115857453076),(798,486444288650321940),(800,69826907979835),(801,454900949786730537),(804,1824027674583752780),(805,18135842856281024290144260),(807,3285357),(808,98834371735454046510235724),(810,18135842856281025699545094),(813,9445881440274957803575),(814,8892344059559383851165),(817,32989040254996),(819,1080969473349263401),(825,8855337980868839153702),(828,122103906128052246876069924),(831,900805693085909013),(835,572022030170824763),(867,131955757547605),(878,4362567735),(880,5704687638),(882,217707664891948),(884,46733271195701),(885,46733271162933),(887,463909248217456662),(888,463922444504735766),(889,141303419248704),(891,67624126308374),(892,8523595831),(893,51682885394454),(895,47832917008437),(896,1819489987679658030),(897,35737148137501),(898,722987208043732520057752944644),(900,531485236082286662),(901,3557064723),(904,30240126828564),(906,53332018651165),(907,51132458672198),(910,69827176415294),(911,3320765255823988736044),(913,968384434159108228),(914,101167351906367),(915,8523358268),(916,7969952819276588228755),(918,56631627382820),(920,46733808001044),(923,72846562326919316090921136),(926,67623522172948),(928,572008835561537558),(929,414377898989232148),(930,8523358256),(932,532535),(933,32989040255012),(935,55531914305541),(936,531458844581601318),(937,571992890495377446),(938,463926291520200745),(939,8523620432),(940,454892702644117542),(941,436895897461628957),(942,90713266470932),(943,29140413980717),(944,62128917282889),(946,572010484829044791),(947,712712),(948,1237000),(949,62128917299217),(950,454914145604223049),(953,77380144857964065150337196),(954,2751643665),(955,40136872591401),(958,508960089106333737),(959,46732935602212),(962,1122324),(963,382843355278901268),(964,46732801359908),(965,5704704053),(966,106115288719412),(967,30829305680793252013326340),(968,53332622876701),(970,127004733988935),(971,4899397639),(973,9372026980913873535142),(976,26642407428),(977,454903698095939622),(979,531460493849042982),(980,68010194893611054185111712),(983,69825901289545),(985,495452589698629654),(988,62127306489873),(991,1040455223477985487),(992,1013430327178879174),(993,972895730301067411),(994,1153061707440644286),(995,1148541614467588279),(996,109960826789897),(997,106115557081245),(998,531485236082286630),(1000,1144046262788087982),(1003,2089244186245757611359441625718788),(1008,17047404639),(1012,77378373745326616365760657),(1017,463918595878494230),(1018,77380144857962415681773744),(1021,1040449723772100743),(1025,1148541614534877334),(1026,68010268680586249578455185),(1032,572022030170726447),(1035,125357748035653),(1037,8523620407),(1039,62125158727697),(1040,454896551270432809),(1042,454914145604149277),(1044,46734143463453),(1045,62128917225549),(1049,31131979875570177766735876),(1050,77379554490087315307241629),(1051,8523620444),(1052,64875347238962),(1053,450580),(1054,572022030372397118),(1055,1837530776884428881),(1057,508967237811183693),(1058,53332622778385),(1059,999917320145543176),(1060,981902929958609095),(1061,69826572197929),(1062,62126769537065),(1063,5704491030),(1065,486444291670548557),(1067,64875347238931),(1068,405366852517289988),(1069,6510256201),(1071,696339),(1072,1076425189040627750),(1075,69825498669141),(1077,2250764014361342476316),(1078,8191345273908451582099),(1079,4899397649),(1081,4362526768),(1082,382836208453361669),(1083,117661972824128),(1084,4169396558455630069788),(1085,33853465129440271045066768),(1086,69822679752751),(1087,454910296977907753),(1088,454896551404675113),(1090,1148550411634647206),(1091,69826908004411),(1093,531481387657076783),(1095,4899282966),(1096,6510207049),(1097,531481387456012367),(1099,463906499438460975),(1100,255033179546539802133392408580),(1101,279807697290302658488111005712),(1103,486444287844851717),(1106,25390246441303524251942918),(1107,999917329072070806),(1111,4899397673),(1117,118209782145156),(1121,531481387455406087),(1123,140203907735654),(1124,5704589317),(1125,59380540940324),(1126,454914145604190228),(1128,495452588557656105),(1129,69521536635570077278847113),(1133,69825498619933),(1136,69826572460105),(1137,59380540940356),(1142,1153061707239112815),(1144,28110846071295949817298948),(1146,224855966539780),(1149,62127306473489),(1155,34088551882774),(1156,3557007382),(1158,8117540287063193264261),(1159,77077913344508114605678737),(1160,1153061708514517214),(1162,118761685901462),(1163,64875347238965),(1164,8523276341),(1165,77077323035185856701276317),(1166,122060287959175),(1167,4899127313),(1169,68010268680581851062206621),(1172,46731995881489),(1173,8449622216635707891860),(1174,3431499767861364768796),(1176,100616455241791),(1177,72846340934460285912645768),(1178,110621361578704934185582662),(1179,752166015869927494),(1180,3763428559650096996358),(1181,65289853509024612403519621),(1184,727944410211952903635519995910),(1185,9408924970999840317479),(1186,572022029969711126),(1187,8523538514),(1188,8781695141206782714022),(1190,8523538497),(1191,5839069225),(1192,1148550411634352311),(1193,8892402629996791210129),(1195,13355458647),(1196,30240126844950),(1197,34088551882790),(1198,1837521980522930254),(1199,454892702778163205),(1200,56627600588807),(1201,4353895502397200211990),(1202,56630687899667),(1203,292173194335214081405333241878),(1204,3763527634444456624148),(1207,8892344070555641061533),(1208,1044962114592628775),(1211,139652338819164),(1212,14362787959),(1213,8523538487),(1214,1148541614467629206),(1216,279804977871408416812245041188),(1217,1040455223679312073),(1218,8523726935),(1219,7919591511),(1220,572017629976780822),(1221,30830486416546749686530052),(1222,279805279438555332391464910852),(1223,6510329933),(1224,29319919532424863888818204),(1225,1071983720276877513),(1226,277332120254906584634660798468),(1227,495452587550908438),(1228,999917878961954963),(1229,454892702778335252),(1231,712724),(1232,1753173),(1233,454899300049502253),(1234,123325043930958643830816797),(1239,30830929165428868883472390),(1240,4899110929),(1243,69826572509271),(1244,40135395975204),(1246,11879309377),(1248,46733808074805),(1251,1842007985816510510),(1252,8486502191785355886792),(1254,2398315446753523048456),(1255,30829600855720029130375172),(1256,8781695141207252517064),(1257,34156176249234388490338350),(1260,106115557081140),(1261,255033179546553315131432206357),(1263,5704687624),(1264,3691151379),(1267,572024229798355023),(1268,3557105669),(1270,454899299512557576),(1271,252558810625198520023753236484),(1272,53331481927688),(1273,454917444944371785),(1274,572022031244599355),(1275,98530627489892762130653190),(1276,382837857251065897),(1277,405370700942639145),(1278,43985364615209),(1279,17531453724441157293981700),(1280,238713322789208069),(1281,104465954168852),(1282,47832447131665),(1285,508967237274173517),(1287,2555860942179922658159066190561298),(1288,30829748429675369062522886),(1290,722987208486467894123423760388),(1291,52232104517700),(1293,1753300),(1295,12885942359),(1297,35665710034617308832768041),(1299,1787975784867209222),(1300,47831507435527),(1301,126455045201990),(1303,77380144830927622167199917),(1306,2361467001749538906140),(1310,1819516376227233845),(1311,1148538315932745878),(1312,508967235126427693),(1314,2069021197763733339731811557851140),(1318,1148550411634614491),(1320,10847144912193109417993),(1321,14905261979071758606377),(1322,33551454954395203388096516),(1323,69823350825001),(1324,12214853719),(1325,277329097792774594871943348260),(1326,11953981098307493601284),(1331,69826371108911),(1332,8855446071661164216384),(1333,224853684822022),(1334,463918595274473513),(1335,178676478173188),(1336,4685981960860659458085),(1338,1013431976379195590),(1340,46734143365137),(1341,46734143561745),(1344,40135731421201),(1346,7932969247590541787283),(1347,486445391383535689),(1348,4686004479958308077606),(1349,572024230805119023),(1351,572019281593229374),(1352,1148545463832207567),(1353,180229),(1356,50583239294995),(1357,69826370822199),(1358,486444288650149893),(1359,1148541614467752086),(1361,21441953300487),(1362,972894630654484502),(1368,999917320145543209),(1369,121510330744989),(1370,531458295094239254),(1372,1040457422434017446),(1373,887265758219247657),(1374,29140346839060),(1375,382841705675980841),(1376,572019281996005467),(1377,69825901027369),(1378,572019281996062765),(1379,9445881515601102069975),(1382,46731995824133),(1383,531481385576685615),(1384,97926681115942210632744964),(1387,10469416982),(1388,123709890928668),(1389,1876020),(1393,382841706682613801),(1394,2576158206761814298244303869558828),(1396,4161200178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703233,get4 s2703233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45624985ad08bd 0x2dc07c80cf1005 0x1b6408a819f8d0a 0x21c09e842d0022) (w 0x1c5434240119436 0x1afa043c6cf0d42 0x34c36c40118022 0x34e09e834d0d42)) (q (w 0x1b5406984ad0d31 0x1354239885881a7 0x3644b342698dc2 0x8cc41d426d85a2) (w 0x106c09282ce8467 0x16c450d8493085a 0x34e008813d01a6 0x9a2138c21b05e1))) (q (q (w 0x2f441580ff002e 0xe6450142a58db2 0x34c13182c9054a 0x34c00887c70022) (w 0x1cc0c940d39436 0x160c34e42a58436 0x34c56d42f18afe 0x1b4425a810c8733)) (q (w 0x43617886d50d42 0x9c60a082c504e1 0xe64367810d0db1 0x11b443085aa821b) (w 0x1b44342857f0f22 0x90c06486cf0daa 0x95c56d8145029e 0x434164821906de)))) (q (q (q (w 0x43600880d304ca 0xdbe36a87090da1 0xb3e249842d059d 0x4f408685b1052a) (w 0x1afc50d801101a6 0x18a43d081d081a7 0x1f5c41d410d89aa 0x2ea0e8c22515d2)) (q (w 0x1ac0ba40bb931e 0x13cc10981930316 0x4241364175843a 0xbc405e8711044a) (w 0x4435082330dd6 0x98c05e8a028427 0x1afc00882130592 0x126c26581748427))) (q (q (w 0x1bc13285af043a 0x29a037c34d0a7e 0x14bc3b9855d0fea 0xa642d7838913b2) (w 0x874132806f052e 0x44069821309e6 0x59c34c4011827a 0x11ac161406f8d3e)) (q (w 0x21cc36e81c7080e 0x29e2c187a70556 0x6f2069c1670d8d 0x3fc07c848300ae) (w 0x88c09ec0bd10be 0x123426f83210db2 0x88400886b902d2 0x1b44060813c82cf))))) (q (q (q (q (w 0x3e209ec6d902ce 0x3040ac80ff03e6 0x2f40b7813d0d6e 0x17ca060c6b302ce) (w 0x256c15480dd81ba 0x4b43c2818f029e 0x1bc3758711035e 0x99c05e84e902de)) (q (w 0x1be19d84e909ea 0x1bc35881290d55 0x1b3a037c0110182 0x1bc43b806f01a6) (w 0x442628a1a80df 0x1a62037c06f0182 0x136a060c69310b6 0x14a406080d382d2))) (q (q (w 0x44037878b0942 0x306008806f0396 0x286a094c169048d 0x16b412440c18182) (w 0x128429480d2827b 0x30409e8a1a81a7 0x2632037c01100de 0x38c060c01d078e)) (q (w 0x38e4ad8407120e 0xdca0b3c4f50d41 0x14a42d780931522 0x63e2ab86a082eb) (w 0x1be3c5801100de 0xb343b081490825 0x70c12b86cf0d72 0x10cc13081690a56)))) (q (q (q (w 0x1bc36c8011012e 0x71e0b4854c812f 0x4404b84e90d42 0x5141d38674812f) (w 0x205c45d86b904de 0x5a456d801f05ce 0x14a436786a104c2 0x1bc00880970942)) (q (w 0x25e3a486b2803f 0x1ae0358071001d 0x7e50d8097003d 0x19d20f9c06f15b5) (w 0x2a4086824304e2 0x36441d885f1526 0x114422783710d0a 0xa92086c2650892))) (q (q (w 0x21c33a829904e2 0x1a8408683cd04ca 0x44274806f0aae 0x43600f84bb0db2) (w 0x14a4250838702e9 0x1b3a0bac21d0b5e 0x4400f8175021a 0xbc166401f9436)) (q (w 0x3c412d8257076e 0x1a82086c26102d2 0x48c08682138e92 0x12a447d86850cea) (w 0x1acc35c88170da2 0x7c26281f30db2 0x43650d801100de 0xdcc2d684d910ed)))))) (q (q (q (q (q (w 0x293409e8adb0716 0x4408685290942 0x1ae2086c01f00de 0x1314350867510de) (w 0x155c2d88a1b04a6 0x1bc00f810d04ca 0x1c5a008c6bf0022 0x27ba00fc8430f2a)) (q (w 0x174c54980fd015a 0x160c41d891701b2 0x73c522406f844a 0x38405c80ad12b2) (w 0xb62086c6ff12d2 0x2afa0f9c2db14a6 0x232413442218c72 0x2a62111c0111056))) (q (q (w 0x88c36c42338162 0x3344b142238d9e 0x91e513864a819b 0x21b451f8343001d) (w 0x80c110424986e6 0x241c0c88a228443 0x6e43d382ab02a2 0x7ca0c8c583044a)) (q (w 0x17042e384830dca 0x3fc06880d700b6 0x24244b3425381f2 0x89437580d90e22) (w 0x1acc3e386a10b06 0x4411180bd0442 0x141a110ca1b0db2 0xa3c44586090c9e)))) (q (q (q (w 0x151c1bc81b310d6 0x9ac2d585130a92 0x80c42682db0542 0x1c0c55f42238afe) (w 0x135423989fa84cf 0x9a600886cf1056 0x27da136c20310e5 0x265c07e86230a2e)) (q (w 0x217c06c85c90dde 0x16aa137c8c906d2 0x181c083853104f2 0x24249807d021e) (w 0x6bc419400980f2 0x232442f82db04d6 0x1ae428085591372 0x1f610182d10daa))) (q (q (w 0x41e35983ab0d41 0x9a4008822100fa 0x1acc11186d4821f 0x43c20d85b10022) (w 0x42413484930442 0xb6c16f8938821f 0x1acc101855913da 0x2a441da86071236)) (q (w 0x19436884ed10fe 0x132424986b915b6 0x9c61a0897c8447 0x9a408782230021) (w 0xf7c1b942238442 0x9e621689231306 0x9a4249810f0446 0x1a141018266821f))))) (q (q (q (q (w 0x9a41108011020e 0x20a435c4107821e 0x43c00882238d0a 0x41e1348107098a) (w 0x43e207826f0d5d 0x1b5415088ed132d 0x16c406c8245097a 0x41c249826d021e)) (q (w 0x922087c2690022 0x124c1388607058e 0x4413681068493 0x32400442678d66) (w 0xc0c39840098016 0xbc0f3824d0152 0x6940048249019e 0x205a004c2170542))) (q (q (w 0x19d2017c8fb00c6 0x16c42c1802f0012 0x13b44b840098532 0x18c2ac80c30a92) (w 0x85a017c2050796 0x2b3433481e70542 0x69400480d90eea 0x124c13385b10b3e)) (q (w 0x43c00881070b06 0x124c13c822104d2 0x1a12004c10f04d2 0x1ae400880091052) (w 0x26134810f098a 0x18e008807d0d65 0x58c16d81951271 0x36401e84c90d66)))) (q (q (q (w 0x3fc01e80af0bd6 0x19cc33387c901fa 0x2403182230246 0xca201ec01104d2) (w 0x33c05b867f05da 0x49c3e480fd01fe 0x165401e82d1024a 0x2400882690442)) (q (w 0x207c0d786e4807b 0x19d442682db0c6e 0x18e09186670d66 0x18c03ec42d033d) (w 0x441348009007a 0x13142d882ce80c7 0x2401e8063024a 0x264d086d904d2))) (q (q (w 0x273401ec0550b81 0xb6c12986e5015a 0x18e16e828513d2 0xf0c41f89af0831) (w 0x2435f40b78776 0xefc44886248013 0x113c186410788e6 0x8cc11484051336)) (q (w 0xe00180b107de 0x42058c30d0809 0x64367406380c6 0x18c008800515b6) (w 0x1acc07a86a080c7 0x2429f859504a2 0x18c07ac6cf0022 0x6140e78a5080c7))))))) (q (q (q (q (q (q (w 0x18a087c1350eb2 0x91c2f941638556 0x89415d82b50372 0x67e00888750b06) (w 0x17dc05f8451050d 0x160c15d81b909fa 0x67c135822510ea 0x18c0b180bf8022)) (q (w 0x67c097877e833f 0x17520cfc0630022 0x1c5404383710bd2 0x1654128819f0d66) (w 0x91415080090a7e 0x1b3c0b180630022 0x58e2d687c4810f 0x1400486c90542))) (q (q (w 0x67e16d8087810e 0x16a20dcc2fb05e5 0x12ea0dcc1b9118e 0x126435984bd0a0a) (w 0x165436782510372 0x4412280090a7e 0x18c0cf82058b06 0xb243594063810e)) (q (w 0x18c0cf82178d42 0x221402781708443 0x4412284bc809f 0x5c4027801882e3) (w 0x1400480110f16 0x18c043804f848a 0x1436486cf0442 0x1b24027820480c7)))) (q (q (q (w 0x58c004404f800a 0x58e00286c9042e 0x6e20b8c063033e 0x160c00286c90926) (w 0x6e600485ad0022 0x1abc16281a50525 0x6e448885830022 0x21c0b8801100ea)) (q (w 0x140cf86c90926 0x18e00480630b5a 0x2b8a03ac1cb0d71 0x41c0f9408783ee) (w 0x27e20b8c011020f 0x7dc04382d904fe 0x67e008806303de 0x42e23e810b0239))) (q (q (w 0x47607a819f15b5 0x15bc113830714b5 0x67e09a88210c86 0x40408584570c49) (w 0x5c400185db08e6 0x9fc169875b0007 0x67c4e386190e02 0x440f780090a7e)) (q (w 0x1b3c00c86d100c6 0x3d408e80050022 0x4443a819081eb 0x171c05789e0823b) (w 0x2bc4a183ce815f 0x18c00483691192 0x62057c0110b06 0x1400880af023a))))) (q (q (q (q (w 0x2fa057c0f50d9e 0x12ea05fc0630ebe 0x33c51f837303ba 0x14b446889970642) (w 0x7b436a85a50a26 0x14364801100c6 0x2429f859504a2 0x2bc07a804f0542)) (q (w 0x3d411280be823b 0x3d4027811d0032 0x1b3c00280af0022 0x2b6c0438106815f) (w 0x2bc031800900ea 0xa03aca1b0022 0x185c4e3827f05a6 0x1d6c368819f0e02))) (q (q (w 0x7bc004853f00ea 0x4400c80630022 0x13a001c075000a 0x16540018251063a) (w 0x2405785290a7e 0xe7a001c6cf01ea 0x13e2498675121e 0x13c223860708dd)) (q (w 0x8042d681ed075e 0x241c980630022 0xc004813f0006 0x2409e84670d42) (w 0x202027ca1b0006 0x12dc1a68a8709ee 0x1ae408a807c80eb 0x1b5433a83e700ea)))) (q (q (q (w 0x80400485ad03da 0xc02780630022 0xc2d684931222 0xa027ca1b0012) (w 0x8b2027c04f02c6 0x4402780090b2a 0x24364813d0daa 0xe35f8003000a)) (q (w 0x169c21180cf08c5 0x225c2aa80f88023 0xfb42d5404f844a 0xb8c15081d100c7) (w 0x29a203ac0d9122e 0x144c505407d88da 0xa8405585ab11e2 0x18a2040c46d086a))) (q (q (w 0x33c3d08427053a 0xd3c3b48426810f 0x1b400740af8642 0x11041b0406980d2) (w 0x3d610986b2817f 0x21c51e861101f1 0x211c02b805d0102 0x14243b083c7086a)) (q (w 0x1c04325408189aa 0x35c068805d0b8e 0x41e24180f901fe 0x171c0ff86e51479) (w 0xe04056854b0762 0x21c0e480e901f2 0x1d84284843509aa 0xf1c423805d00ae)))))) (q (q (q (q (q (w 0x12404086b8822b 0x41a040c6d90006 0x1ae208ec0ff088a 0x20436c846d0a12) (w 0x3e406881bc8103 0x18c372413f8906 0xec42e38a3d0542 0x15c02e813f015a)) (q (w 0x2043674063908e 0x35c02e813e8103 0x1ab209fc0f901fe 0xdf41c088e30aea) (w 0x135404380f911e2 0x15c02e86b10ec2 0x29a43b08847086a 0x1aac35886a5078e))) (q (q (w 0x1f404080030d5e 0x16e41b0407d8102 0xe7a040c0030882 0x128c223840d018e) (w 0x1acc188842b0c0a 0x1241b9808108da 0x1f422085b9158e 0x1f6367800301ea)) (q (w 0x234331827f009d 0x2061d685aa809f 0x85410782c50a71 0x247c4028674810f) (w 0x10a4063c6b3073e 0xe9454f86b9019e 0xc214835714ea 0x58e001804900fa)))) (q (q (q (w 0xbc400e83c700e9 0x1b6435086cf0daa 0x20d41d9401d8d72 0x10a42d880cf0022) (w 0x58c001801d153e 0x48404785aa8023 0x3f433a868500a2 0x1b3c1e3891f1212)) (q (w 0x9541a380cf0592 0xb200ec1630022 0x1a14028821b00f2 0x247c48480fd0cea) (w 0x1004213800f019e 0x4412a82c90102 0x1ae436c801d02c6 0x95412c80ef03c6))) (q (q (w 0xc00882c904c6 0x124001401182c6 0x622008c011003b 0x15d402881a5029a) (w 0x26c04680fd1132 0x89400180f3095e 0xad44ac81cf029e 0xb635080cf120e)) (q (w 0xbbc1748ab30221 0x29448480bf0d0a 0x1b5401680f30146 0x1104043842b123a) (w 0x229c067802100fa 0x2b5a016c0030022 0xb445d8349019e 0x442158441114e))))) (q (q (q (q (w 0x4600180490006 0x1a82016c2f106dd 0x1d600884c900de 0x1b3c35981150d71) (w 0xc008862f07ee 0x1440c4407d8db2 0x21e12f84a68103 0x1d4008855700f9)) (q (w 0x31c1da806280fb 0x33c21486d90d72 0x1acc3178003153e 0x4403a807d0aae) (w 0x4600180490006 0xaf439187291091 0x18e220842b0692 0x1ae41eb84e709e1))) (q (q (w 0x16842d7829b0d42 0x36456b40758022 0xb203ac0750d42 0x212419080930a26) (w 0x10ac2ba8a2f083e 0x16bc2d0807509e6 0xc00880f5043a 0x1a8405386b2805b)) (q (w 0xb400881750992 0xa016c0030092 0x195c49a40758aea 0x41c0438083015e) (w 0x12d4197888b13e6 0x16540e480750da2 0x15fc448853f07ee 0x169a03ac0030022)))) (q (q (q (w 0x1ae403a8251042e 0x4429f85950daa 0x1d6367802d048a 0xed40018aa5094d) (w 0xfe2d7803e80fb 0x1f435581c90d05 0xf541cd812b007e 0xc64038836307ca)) (q (w 0x2664067800f00c6 0x10ac453891d083e 0xc008807509e6 0xb400880d3005a) (w 0x9ea016c0030092 0x16b40108429027a 0x460018011005a 0x2b5a016c3c71561))) (q (q (w 0x229c20f80cf00c6 0xb435c403f8856 0xa016c0110db2 0x27340be4075807e) (w 0x236101807d80ca 0xb603a802d0d9d 0x1b5203ac5350021 0x4417886a1019a)) (q (w 0xc03a842b0c5e 0x1e8413f85f280eb 0x1f40f781f7078a 0x1ae4359888f13d2) (w 0xc4292407d8022 0x9740b980318daa 0x441fb807d0b5e 0xc03a802d0a7e)))))))) (q (q (q (q (q (q (q (w 0xb63678003007e 0x7201fc5750031 0x223c008401d805a 0xc00e8a9f019e) (w 0xc00e80210d72 0x1a14028807e8023 0x19d448480fd0db2 0x1b3c42280d90a12)) (q (w 0x124c23686a101ea 0x4424c849706e6 0xb742a184c0803b 0x170411a82370c9a) (w 0x1b4425a832f0ae6 0x2b421c84370aea 0x128c08e892d0172 0x1b542bf84a51122))) (q (q (w 0x1b3c236800307ee 0x34c016c0110926 0x11b428486d90392 0x44249801d0d9e) (w 0x12c3e582ca80eb 0x1b641288175045e 0x1acc10b82630a12 0x7412286cf00ea)) (q (w 0x44249846d0b2a 0x41200ec0030092 0x3fc07e80ad01ae 0x11b428486d88097) (w 0x138c01840758022 0xfdc359825102e6 0xc62ca80030a7e 0x35c09a84c90821)))) (q (q (q (w 0xc404b86d1005a 0x2d44f4888f00ca 0x740be8575015a 0xc2016c00300ea) (w 0x7403a802d05a2 0x74001840f007e 0x1ae400884930d9e 0xfe0b483f4805b)) (q (w 0x1094031839f0d65 0x103405480f9019e 0x10ac23684a3088e 0x125c1b9802d0622) (w 0x1d600180110932 0x15fc0cd85ed0895 0x1b5436886851076 0x13cc36c801108da))) (q (q (w 0x10941b1832100c6 0x33c01a8051071a 0x103405480f901fe 0x129422383b50aea) (w 0xc44215846d0946 0x126424b8373005a 0x13ba031c0030022 0x1441c683630062)) (q (w 0x2a407c80ff019e 0x111c1da8575081a 0xb4423684a3094a 0xc44215806300ea) (w 0x126424b8373005a 0xc02480030022 0x4600884930d9e 0x4da016c6870dd1))))) (q (q (q (q (w 0x24c42b2403189c2 0x8f451a823e80c7 0x12c01e862880eb 0xcac0b5403d89aa) (w 0x15440c3404b864a 0x1b43e5809902ca 0x48410880cb00f2 0x51a036c263043a)) (q (w 0x136c1a0800f03c2 0x5a427a83d10a56 0x14ac0b488d280f3 0x1e6246807880fb) (w 0x1f203fc2630cb9 0x1a6214806901de 0x10c04a81eb12a5 0xbe421881bf0382))) (q (q (w 0x16cc1f381270fd2 0x64c0bd89328087 0x1c6279800f00e2 0x60a03ec7250ac9) (w 0xada047c153039a 0x132049c58502ae 0x1e6c26d819d0a66 0x1e6a026c48d02d2)) (q (w 0x2560b484e902da 0x1ae131806b0285 0x2660b4848d09b5 0x252204dc4b1026d) (w 0x17044d240a38a62 0x114c06f80d511ea 0x29e4c884a2814b 0x25a2057c1d309a5)))) (q (q (q (w 0x101c50840bf867a 0x22640d88a70818f 0x1d2c11e801b015a 0x6a4520401b844a) (w 0x146423d85988197 0x4b404080fe819b 0x238436c4081847e 0x134131807881a7)) (q (w 0x1e606986da809b 0x17ca069c05706a9 0x7d405c80ad0752 0x1d1409f834504fe) (w 0x1b3a06ac2b30e4e 0xe74074407980f2 0x27c405e80b5086a 0x1940be85090ec2))) (q (q (w 0x10406940df8efa 0x2b412782e30182 0x894071896901c2 0x444bc86a10d92) (w 0x4c3114041878e 0x1740524013866a 0x29605a890901fe 0xc84060c4890da1)) (q (w 0x2940438717003e 0x5a41e38761066e 0xfdc02086d50d92 0x1b6403c80110012) (w 0x1b2200fc6d901be 0x1c5c04340418022 0xf1c193832d014a 0x241fb80410ec2)))))) (q (q (q (q (q (w 0x7e36c801f00f2 0x3843cb808302c1 0x1e62c0822512d2 0x20e19183b90185) (w 0x1a8200fc01f0d9d 0x3e4054831b1176 0x109424880cf06e6 0x21e21487c114ea)) (q (w 0x14ac0e1802b0311 0x1efc0b482630436 0x14436a86a10cea 0x21c19087b906aa) (w 0x95a015c429008a 0x1194108802905c2 0x1a140b48263024e 0x2a436a86a10cea))) (q (q (w 0x29621480f91212 0x244295807b0385 0x5a4131812700d2 0x1b5435086750686) (w 0x33c187891506e6 0xf2c0228087014a 0x10a41a6802b076a 0x1acc06a86da8057)) (q (w 0x202015c01f0056 0x101433a85710436 0x13405e88171362 0x1a8435f816904c6) (w 0xd3402286b30daa 0x35436040698056 0x1ec05e813e80f7 0xae364802b00d2)))) (q (q (q (w 0xc2a034c3210849 0x29ac0618777026a 0x2b406b83210822 0x27a40be80fd010e) (w 0x1b2402283f700ca 0x11420586be808b 0x1dda015c01f0056 0x11620682fd00d2)) (q (w 0x17cc1998a010f41 0x2cc145406981ae 0x3fc06880d700ba 0x192a03dc0b51212) (w 0x17607f805700ba 0x108420e87a91391 0x98c0928465010e 0x1ec35086850d66))) (q (q (w 0x3542bf84c9069a 0x902040c4291232 0x1b42048cabd0696 0x2ce56280a58aea) (w 0x133c1a7804b01fd 0x6b41e085670b22 0x12e28a857f0672 0x1afc01880bd00b9)) (q (w 0x14542bf808100f6 0x1afa025c04b01aa 0x32c0598091017a 0x7c36485150096) (w 0x110c268402b8056 0x15bc113804b899e 0x1762bf8031047a 0x1ee312860b0519))))) (q (q (q (q (w 0x1b6a040c0cb0121 0x2b64022402b8056 0x33c35f86c90852 0x3f405480bd016a) (w 0x1952022c06502fa 0x145404040918062 0xac022801e8103 0x39436d402b8082)) (q (w 0x1b6a020c02b069a 0x15b42c34045867e 0x34e5378ad08167 0x1a8206ac99f0055) (w 0x37e2d8865b01ce 0x152a071c5750011 0x13fc15886e50356 0xdac51e83670782))) (q (q (w 0x121c53585c70c7e 0x1d9c1c280570762 0x38c368898701b6 0x1e435085570d66) (w 0x2e40028581093e 0x253c36a80b5015a 0x7c020802b01aa 0x1d9c05987f280af)) (q (w 0x37c35980eb01b6 0x246c04686b28167 0xed41e0850b08da 0xc9c05980830186) (w 0x2d4342846500ae 0x242c0801f01aa 0x34a004c02b0082 0x734083401f81ee)))) (q (q (q (w 0x2436c402b8e8a 0x15a42c881b68013 0xf042a08ae48083 0x7d4242848b0026) (w 0x15e48c86a08027 0x1bc34b801d0d45 0x1a5c00886a2803b 0x7602b801c8107)) (q (w 0x61c0c583d10045 0x5a4250821d04c6 0x143c031875c8047 0x3fc07c8051019e) (w 0x8c288406382d2 0x23600e80090daa 0x120c031804109f5 0x1b22020c21f0e8a))) (q (q (w 0xf9c402408d811a 0x26c4031867508da 0x1841a940638852 0x103409182fd0cea) (w 0xc8403180a90052 0x119413e81ed010e 0x1acc1cf87270e8a 0x8c122834d0852)) (q (w 0x19d2014c0090daa 0x2f453d816f0082 0xa435f86b30392 0x15f4004853f0046) (w 0x7404686d5093e 0x4436d401d8d92 0x4436240298d92 0x7401440418dae))))))) (q (q (q (q (q (q (w 0x1a840b484dc803b 0x19d2030c6d5017e 0x98c34280431502 0x287c031c21d00fe) (w 0x128403086cf14b2 0x18600e80090daa 0x1fe04c84d70d41 0x1e43508957007d)) (q (w 0xfe36a84a10db6 0xfc367838b13a1 0x18436d852900fe 0x103c2c086d50942) (w 0x76004834d003a 0x1e8c03289e903a9 0x1afa01fc1350e16 0x186032857513be))) (q (q (w 0x914030803f0da1 0xa402bc01d00ae 0xd3428686a080c3 0x7c0ef86d080f3) (w 0x5f44f4888f007e 0x740048079048a 0x15c36d86d5000a 0x44354401d80c2)) (q (w 0x140c07f401f8d6a 0x2b5c34280d1016a 0x1c9441e403f88fe 0x424036892d1176) (w 0x1a841e48263007e 0x22442bf80090d92 0xfdc3ab8837088e 0xd3400e8919072e)))) (q (q (q (w 0x1a8201fc6cf0d66 0x2448c805780c6 0xfe01486b3007e 0x8f2030c22513b5) (w 0xfa031c27f044e 0x2b42015c01d0056 0x171c1d8832b065e 0x15fc2fb85f30c2e)) (q (w 0x1e60e683fa80db 0x2f4393827f00da 0x1c9a03fc0ad0172 0xfc015807f050a) (w 0x1aca015c029003a 0x11201fc6cf00ae 0x14fc128803f0cb6 0x1ebc29f839102ba))) (q (q (w 0xe840578a0e807f 0x1fcc3d9856d07e2 0x2594193857f0de2 0x2401f802a808b) (w 0x2af409b402b803a 0x8f42b788c2807f 0xaa02bc57f0caa 0x189c16a407f82fa)) (q (w 0x1c15c86410ba2 0x164c113857f0656 0x19045358474800f 0x30c3bb837501ae) (w 0x15fc07e806d000e 0x23c05680b9017a 0x45c2cc400780ca 0x15ac56884cd0b36))))) (q (q (q (q (w 0x6a4535823b0c32 0x26e44b081811196 0x15fc003812f0496 0xa403280b9017a) (w 0x1e015801d00fe 0xdd424083d906d5 0xc9c061808914da 0x1b406d804480db)) (q (w 0x7401580070a7e 0x6bc38840078012 0xb9433140098cc6 0x264c34d401d8e96) (w 0xae349869d0d2e 0x19b433889930cdd 0x76409b40458cd2 0x762f985e1003a))) (q (q (w 0xac36880990da9 0x1b5404a804c80db 0x14fc35082630da2 0x174200ec01d0b2a) (w 0x1b4289804d8572 0x762be801d1232 0x146c03fc47f14cd 0x1f4406086a0810f)) (q (w 0x71448c806d0a6e 0x762ca853f003a 0x1b64ad84070f1d 0x2264e9883f0a95) (w 0x23611382830479 0x17e42fb86490895 0x25605a8453011a 0x192c057c0d701f1)))) (q (q (q (w 0x25409b82410276 0x742be88870167 0xe0c01d808a817f 0x8241e68053036a) (w 0x17e438f883f0112 0x46a01dc5ef0bfa 0x35c07e843b0066 0x171c01d8471106e)) (q (w 0x2b4443803b8bee 0x15f428c80bf0172 0x2ca044c007003a 0x151a045c23d044e) (w 0x15cc1e682090972 0x192404f80e90bfe 0x164c11d859908e2 0x2f4421803b044e))) (q (q (w 0xc404580ad0172 0x226a01dc57d012a 0x2a3c066876b04ee 0x22401d847b0776) (w 0xee003801d0afa 0x257c54e84f90ac9 0x1d3c2b7895e8113 0x2d404685f305ee)) (q (w 0x46401980fc8117 0x13a40cb40338f42 0x144c36a86b9013f 0x1662059c6c9000e) (w 0x8f42b5859b0156 0x22e2be808b0062 0x1ae435f80210d9d 0x1b24059808b017a)))))) (q (q (q (q (q (w 0xee003801d0076 0x15ac305828d0479 0x2a3c0d0883d0c4a 0x1512045c1990afa) (w 0x1ea055c4ff10a6 0x8f44af848b08d2 0x18bc36a407b803a 0x1ec05e86b90d7e)) (q (w 0x16441bd846d0156 0xb04364856b0ace 0xec0cc851b1516 0x76003857d003a) (w 0x1b2c35d8ab90da5 0x20a01dc55702d2 0x10401d806f80de 0x1aec295806a8077))) (q (q (w 0x98c2ab81690d96 0x10401d84b700de 0x763598007003a 0xee15680c70ea5) (w 0x13a44c1829107d1 0x26436186b70d9a 0x2243d0406b8056 0x3fc028806b0566)) (q (w 0x144c03186d501f2 0x1cc35b407b8a32 0xac03580450132 0x166c00a873c8057) (w 0x3e407f82b30f42 0x17cc01d807b0afa 0x1b200ac31700c6 0x14c03b4045855a)))) (q (q (q (w 0x12140804053840e 0x17cc2ce80338066 0x1c9c159827f0472 0x176c2e380530056) (w 0xc5c36a82890b9e 0x2b4022857d0392 0xdea015c0150172 0x144c4fa82b30066)) (q (w 0x17cc2ed85c70afa 0xac28989f50bee 0x72400a80b9015a 0x16d200ac0290afa) (w 0x7400a802b83ea 0x8c3494015800e 0x1be4350401d8d4a 0x1acc317802308da))) (q (q (w 0x1b6435c86c90d7e 0xce00a86d5000e 0x3e407f82af0be5 0x11605e857d110e) (w 0x2bc290801706b9 0x20dc42f807f01fe 0xce01980bd008a 0x11635580230d31)) (q (w 0xc4c10e86f3063d 0x10b401083e10d66 0x128400e833b008a 0xcc36489190daa) (w 0x7600a80070db2 0x1b2400f802300dd 0x5436c801d0082 0xec43e82da803b))))) (q (q (q (q (w 0x7e15682d904fe 0x1b3c3508021038d 0x1b2436c84a10d72 0x1c18b86d5003e) (w 0x56014801d002a 0x1a8413187e103e1 0x1b542ca86b312f6 0x5200ec94d081e)) (q (w 0x1b6c359818f021a 0x7e00a86d5003a 0x2b44ac82a91489 0x25a407086ff0172) (w 0x11e426a80a68047 0x72400286d9130e 0x115400740338b02 0x28c1b9848f0206))) (q (q (w 0xd644cf80a9010a 0x4a401986cf08ca 0x1a1401186a102d2 0x7436d801f0392) (w 0x1b5435c8a1b09d2 0x560038015081e 0x7e20789190051 0x1ae4274833b02ce)) (q (w 0x2562011c0070daa 0x38405c80ad148a 0xce364819512d2 0x1b6409c829f1345) (w 0x1acc2ba81290da2 0x1b6c01986a10aae 0x1ae43648a1b003a 0x1c00a80230daa)))) (q (q (q (w 0x760438094802b 0x8e42f80af0939 0x273a019ca5713f1 0x5fc385805b00aa) (w 0x4bc0ca81fb030a 0x19d41da893a8077 0x22ec36787750eae 0xe34010842b019e)) (q (w 0x1a8420780290676 0xb040854041803e 0x175c2f986290202 0x18dc4438473131e) (w 0x4446d863510be 0x10435f80290afa 0x11600386b9081e 0x2a2c028806901f5))) (q (q (w 0xbf42b5822706be 0x1b4409a87871336 0x1f0c148853f004a 0x1b3c2168983001a) (w 0x15f419d8011008a 0x2f400f86a10052 0x1b5420780410d7e 0x1acc00a80070d72)) (q (w 0x144c31a8598804b 0x1b3c31e86d11326 0x904006856b0366 0x94097803b047e) (w 0xa42be80110d66 0x1afc05e801f0d42 0x1ae436a840f0082 0x2f40118015000e))))))))) (q (q (q (q (q (q (q (w 0x1b5401480410d7e 0x54003840f0d72 0x105c52a83e28023 0x89407680e10eca) (w 0x7e2c0847707e6 0x25dc4c384d51321 0x1162012c6c9000a 0x2514251898f0c8a)) (q (w 0x60402a80f714d6 0x1374368814f026a 0x9436c84eb0aea 0x7c35082eb016a) (w 0x1b5435c801508ee 0x16040028a1b000e 0x7e2ca80110d92 0x262a012c2730d09))) (q (q (w 0xfcc37d8519082e 0x1f8406d8985082a 0x342ca85811452 0x1b3c00a89190d42) (w 0x1c00886c9003e 0x15b44c0403b8d66 0x4d43a081d70a32 0x36c4c289470c82)) (q (w 0x24ac3f086d1130e 0x2a405a868508ca 0x2464350800d0076 0x54359801f0d9e) (w 0x160450d80070d72 0x25342ca80110d92 0x29200fc0110d92 0x2dc04d403b9102)))) (q (q (q (w 0x94417a40418b02 0xec13e8ab50082 0x19d40a886850242 0x25640f289090542) (w 0x1bfc5028177082e 0x91411280ed01c2 0x160450d8007002a 0x1acc00f80110d92)) (q (w 0x11e44c7803c8083 0xbac05c80ad130e 0x443648581002a 0xf44a886d8807b) (w 0x1b6c36a80410d42 0x9201ec6b3003e 0x962d8845d024a 0x1ae4359803d0d9e))) (q (q (w 0x443648a1b000e 0x27fa00fc01f0db6 0x256415180ad050a 0x38437f80f90076) (w 0xb4c33c403b93d2 0x171c2f581f3021e 0x15d436881350e16 0x5430189e90076)) (q (w 0x7c00886c91436 0x32c04a80308023 0x56c28a8a9b0036 0x7200ac57f044a) (w 0x17200dc0b50102 0xcc200ec5150102 0x22c3288acf0072 0x7419c83c30776))))) (q (q (q (q (w 0x7e00d857f0102 0x1d5c26a8ac11259 0x7c05e883708fe 0x6e00880070036) (w 0x18042f6861d06ed 0x224c466844f12ba 0x7e25a857f10ce 0x225c142827f00c1)) (q (w 0xa8c030403b844a 0xb7416c874b034e 0x89444b804f0076 0xf638584c68077) (w 0x10605e808d01b9 0x2f415387050f11 0xdec160815e808b 0xddc28e848b0f9a))) (q (q (w 0x178c2f5861d008a 0x5c42f85c70b7e 0x2f42bf80ff015e 0xd94050853c809f) (w 0x17742f185bb0c2e 0x832022c0bd008a 0xde05e8039006e 0x23c0c28227007d)) (q (w 0x16c09984170812 0x185c29d403f817a 0x4dc2fb87431382 0xa9c3c44051817a) (w 0x2a22029c0bd12c2 0x15fc28f81530582 0x1d14259820a80b7 0x16607f80590566)))) (q (q (q (w 0x12c4a0851d0661 0x42e6805880bb 0x603185ef0bfa 0xe44618aa309a5) (w 0x28542b782290b8e 0x17dc2e285dd0002 0x1d12000c57f00c6 0x172000c001157a)) (q (w 0x17bc2f385f70c42 0x1cb452e84c08073 0x12d438082390c2e 0x18c0ac803880b3) (w 0x401b84b50afe 0x605e803b00f2 0x3fc00b80350089 0x96a00bc0bd01f2))) (q (q (w 0x33c2128321126e 0x1f201ac57f1212 0x111c16b890d1176 0x224c31a8837014e) (w 0x1a8413180350d0a 0x15d436884b51036 0x442bf85950d66 0x1afc00386b90856)) (q (w 0xef432883fe806b 0x266c2b5822713ce 0xdfc02388a5039a 0x1d544b0870b1196) (w 0xd42ba86d1026a 0x15fc003840f062e 0x2ea01ac6bf0022 0x4401a86c908ee)))))) (q (q (q (q (q (w 0x1400a801a806b 0x63200ac0350022 0x4b43a8814f0f0a 0x8943bf815b00ea) (w 0x442bf88db017a 0x13cc359821d006a 0x1c35c80150db2 0x5400f8016802b)) (q (w 0x4400280bd000e 0x166200ac317006a 0x5e28f8153087a 0x6e029812f00a1) (w 0x6c01b84e505fd 0xfc31a802d002e 0x15fc05e88db0b2a 0x113c05080b0802f))) (q (q (w 0x185c1b285c7026a 0x23240d1803d015e 0x2f400a80170dc2 0x560088007006a) (w 0x1ae401082730d91 0x26dc36c40178d9e 0x1acc00b868512de 0x1b3c35c80210d92)) (q (w 0x1ae401086c9129a 0x20404840178d9e 0x1afa00dc5150afe 0x540038011002e) (w 0x240ad8040802f 0x1402780bd044a 0xb0443c837a8013 0x125400e8403039a)))) (q (q (q (w 0x2464350800d0a2a 0x10b405e86b30012 0x1b3c35c83f71436 0x27e2000c0050002) (w 0x3ea004c0bd011a 0x6c018805500ae 0x3428a80810012 0x1a8405e857f0d66)) (q (w 0x402d80230126 0x543678017017a 0xa2000c0070022 0x26008800106a2) (w 0x1b3c00180250d65 0x17040fe8066802b 0x1b44197888b00b2 0x267c54980ad0aea))) (q (q (w 0x2400a80db0ece 0xc00280070d72 0x15fc00080290db6 0x2aec36840058022) (w 0x267c054892b081a 0x54217839f08ca 0xc00280090d9e 0x1ae400080290db6)) (q (w 0x1a4a000c0070022 0x1cda002c6a5001a 0x456d4007843a 0x4600080488013) (w 0x52200ac51508c1 0x43c640178002 0x7600082428037 0xd6a00fc00113b1))))) (q (q (q (q (w 0x40f440238002 0xa6000836c804b 0x272016c00110d5 0x400c40318002) (w 0xd6000838e8033 0x17a01bc00107a5 0x41ed40398002 0xf600080c48077)) (q (w 0xa6201fc00107b9 0x406440418002 0x11e000845a808b 0x512024c00104c9) (w 0x4130404f8002 0x14e000814080a3 0x3c202ac0010951 0x410c40578002))) (q (q (w 0x164421a871c8003 0x116022800e80b3 0x5540a8848b1329 0x1be4566898910ae) (w 0x2b0c06c82bf0b7a 0xde424285f480b7 0x227c343839d13fa 0xc4016862b060a)) (q (w 0x5f439380d70502 0x1944f680fd14ae 0x204401640318afa 0xb60d4857d0be2) (w 0xce159846b0065 0xcc4106405d8be2 0x21fc2e481790c46 0x9d425a832f0986)))) (q (q (q (w 0x18a40268523060e 0xcc24584850cb2 0x212c3a2885f0c6e 0x17452b88c90afa) (w 0x85402981888067 0x2a14007404d8092 0x15c0248053009e 0x13e2098836801f)) (q (w 0x7401ec03d0089 0x1043508057001e 0x206c1fb804f0092 0x3e36785110052) (w 0x16a00cc0090031 0x8ac09840418afa 0x149c28c84850ade 0x20e456681e70dee))) (q (q (w 0x36415f84610df2 0x6436740458afa 0xe2007c039001e 0x3e0078019881e) (w 0x1a01cc0090da1 0x1afa003c3e109e6 0x14e007804f8042 0x14ac0ed83211455)) (q (w 0x15c038800b0f86 0x2e21686a100a2 0x14c019800f137a 0x7e408f801c80a7) (w 0xb402c803d142e 0x205c02a80250d0a 0x14402b80110d7e 0x1d1415986a10d72))))))) (q (q (q (q (q (w 0x2401c872704fa 0x7601c874900a6 0xe435c80330061 0x7401c874900a6) (w 0x144c0038096803b 0x15f400784610082 0x1e00780210d7e 0x12143b68231087d)) (q (w 0x213c2b785710916 0x127c06c84ab0df2 0xe435c8029001e 0x13c35c4007800e) (w 0x2c10e86b28043 0x1a1453c86748017 0x874350865d0086 0x2c00286b30092))) (q (q (w 0x2094226887a8017 0x3435040259252 0x1c359800f069a 0x1974342400d803a) (w 0x9d401286a10036 0xc04032887f072a 0x2c359800d000a 0x1c00e800f093e)) (q (w 0x1b6436480290072 0x6ec0a540058032 0x27d4015804a800f 0x2e28a84b5158a) (w 0x1532006c30100a9 0x2a00ec16909d2 0xb2005c0050afa 0x3418480f90026)))) (q (q (q (w 0x33c3a2872710be 0x7412d86b9102e 0x1afc00586d502d2 0x1402880110da2) (w 0x212c004857d048a 0x12005c213000a 0x1aca006c6a1002a 0x27c40b40138016)) (q (w 0x274c25f80110d7e 0x14642b7822b090a 0x12ac37c85130a36 0x1b5401c800508c2) (w 0x1a8400686c90012 0x8c026400d8afa 0x22ec3598001006e 0x12000c05104b6))) (q (q (w 0x5a436a80158c1e 0xe40068001029e 0x82000c00b0d92 0x402286c9115e) (w 0x1a840078039000a 0x1a1442786be801b 0x33c45d80170022 0x4c01d801b006e)) (q (w 0x1b240068015029e 0xc5401340138072 0xcec3e181c30046 0x56007842d1306) (w 0x11c01a80070225 0x20a40048685007a 0xfc33a8447024e 0x1afc00a86b9005e))))) (q (q (w 0x5b43fd801f0022 0x4c359801b0daa 0xe400280010a7e 0x3c364800d048a) (w 0x1b6a000c0190016 0x80110006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h62 h64 h76 h122 h126 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703233 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3557⟩,⟨Z300,Z1503,Z2394,Z3951⟩,⟨(R Z643 u5 5),Z1726,Z2766,(R Z643 u5 5)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u60 (R u57 Z3002 57) 60),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1228,(R Z2218 u105 105),Z3649⟩,⟨(R u1 Z421 1),Z1553,Z2437,(R (R Z4063 u62 62) u126 126)⟩,⟨Z817,Z1765,Z2826,Z817⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R (R Z3236 u64 64) u191 191),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3746⟩,⟨Z479,(R u15 Z1573 15),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4123⟩,⟨Z920,Z1808,Z2869,Z920⟩,⟨(R u85 Z1111 85),Z2023,Z3321,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1422,Z2362,Z3866⟩,⟨(R u12 Z522 12),Z1636,(R Z2645 u123 123),(R u12 Z522 12)⟩,⟨(R Z959 u17 17),Z1869,(R u57 Z2919 57),(R Z959 u17 17)⟩,⟨(R u85 Z1159 85),Z2054,Z3491,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1203,(R u122 Z2160 122),Z3602⟩,⟨(R (R Z374 u16 16) u136 136),Z1514,(R u15 Z2401 15),Z4023⟩,⟨Z671,Z1732,Z2791,Z671⟩,⟨Z1036,(R u101 Z1935 101),(R u57 Z3012 57),Z1036⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2250,Z3665⟩,⟨Z459,Z1558,Z2482,Z4069⟩,⟨(R (R Z824 u76 76) u79 79),Z1774,Z2837,(R (R Z824 u76 76) u79 79)⟩,⟨(R u21 Z1078 21),(R u101 Z1988 101),(R Z3261 u125 125),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1362 u28 28) u155 155),Z2330,Z3810⟩,⟨Z502,Z1586,Z2594,(R (R Z4131 u62 62) u126 126)⟩,⟨Z926,(R Z1815 u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),Z926⟩,⟨(R u21 Z1131 21),Z2029,Z3327,(R u21 Z1131 21)⟩⟩,⟨⟨Z173,(R (R Z1444 u76 76) u124 124),Z2373,Z3906⟩,⟨(R u15 Z530 15),Z1645,Z2677,(R u15 Z530 15)⟩,⟨Z971,(R u37 Z1879 37),(R u57 Z2924 57),Z971⟩,⟨(R u85 Z1170 85),Z2058,Z3501,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2188,Z3632⟩,⟨Z401,Z1527,Z2413,(R (R Z4048 u62 62) u126 126)⟩,⟨Z720,Z1749,(R (R Z2804 u117 117) u126 126),Z720⟩,⟨Z1040,(R u101 Z1941 101),(R u57 Z3117 57),Z1040⟩⟩,⟨⟨Z88,(R Z1256 u17 17),(R (R Z2273 u76 76) u124 124),Z3689⟩,⟨Z469,Z1562,Z2486,Z4075⟩,⟨Z896,(R Z1787 u33 33),Z2849,Z896⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),Z3300,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R (R Z1366 u28 28) u155 155),Z2342,Z3816⟩,⟨(R u15 (R u12 Z513 12) 15),Z1606,(R (R Z2616 u52 52) u179 179),(R (R Z4146 u62 62) u126 126)⟩,⟨Z941,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2902,Z941⟩,⟨(R u21 Z1141 21),Z2035,Z3380,(R u21 Z1141 21)⟩⟩,⟨⟨Z183,(R u21 Z1456 21),Z2385,Z3911⟩,⟨Z558,Z1653,Z2685,Z558⟩,⟨(R Z983 u81 81),(R u101 Z1895 101),(R u57 Z2928 57),(R Z983 u81 81)⟩,⟨Z1189,(R u57 Z2076 57),Z3519,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1223,(R (R Z2194 u44 44) u171 171),Z3641⟩,⟨Z405,Z1538,Z2425,Z4056⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1753,Z2814,(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),(R (R Z3232 u64 64) u191 191),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1305,(R u37 Z2284 37),Z3696⟩,⟨(R u12 Z473 12),(R u15 Z1569 15),Z2548,(R (R Z4112 u62 62) u126 126)⟩,⟨Z901,Z1797,(R Z2855 u117 117),Z901⟩,⟨(R u85 Z1106 85),Z2017,(R (R Z3316 u124 124) u126 126),(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1390 u89 89) u123 123),(R Z2354 u62 62),Z3821⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),(R (R Z4163 u62 62) u126 126)⟩,⟨Z946,Z1847,Z2907,Z946⟩,⟨(R Z1154 u151 151),Z2048,Z3446,(R Z1154 u151 151)⟩⟩,⟨⟨Z284,(R u85 Z1487 85),(R u15 Z2389 15),Z3944⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1657,(R Z2698 u124 124),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z990,(R u37 Z1908 37),(R u122 (R u121 Z2982 121) 122),Z990⟩,⟨Z1194,Z2122,Z3525,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3560⟩,⟨(R u15 Z305 15),Z1506,(R u15 Z2395 15),Z3952⟩,⟨Z651,Z1727,Z2769,Z651⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u60 (R u57 Z3003 57) 60),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),Z1231,(R (R Z2219 u105 105) u123 123),Z3651⟩,⟨(R u65 Z434 65),Z1554,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4064⟩,⟨Z818,Z1770,(R Z2829 u53 53),Z818⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1973 37),(R (R Z3258 u123 123) u125 125),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1335 u89 89),(R u101 Z2317 101),Z3747⟩,⟨Z484,Z1580,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4125⟩,⟨Z921,Z1811,Z2875,Z921⟩,⟨(R u85 Z1112 85),Z2025,Z3322,(R u85 Z1112 85)⟩⟩,⟨⟨Z160,Z1425,Z2366,Z3868⟩,⟨(R u15 Z524 15),Z1637,(R (R Z2646 u113 113) u123 123),(R u15 Z524 15)⟩,⟨(R Z962 u17 17),Z1870,(R u57 Z2921 57),(R Z962 u17 17)⟩,⟨(R u85 Z1166 85),Z2055,Z3495,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1205,(R u122 Z2163 122),Z3603⟩,⟨(R (R Z375 u16 16) u136 136),Z1517,(R u15 Z2402 15),Z4024⟩,⟨Z689,(R Z1734 u33 33),Z2792,Z689⟩,⟨Z1037,(R u101 Z1937 101),(R u57 Z3013 57),Z1037⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2251,Z3666⟩,⟨(R u12 Z460 12),(R u15 Z1559 15),Z2483,Z4070⟩,⟨(R (R Z825 u76 76) u79 79),Z1775,Z2838,(R (R Z825 u76 76) u79 79)⟩,⟨(R u21 Z1079 21),(R u101 Z1995 101),(R (R Z3263 u123 123) u125 125),(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u28 28) u155 155),Z2333,Z3811⟩,⟨Z503,Z1588,Z2606,Z4132⟩,⟨(R Z932 u81 81),(R Z1817 u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z932 u81 81)⟩,⟨(R u21 Z1132 21),Z2030,Z3328,(R u21 Z1132 21)⟩⟩,⟨⟨Z177,(R u21 Z1449 21),(R Z2380 u126 126),Z3907⟩,⟨(R u15 Z531 15),Z1646,Z2679,(R u15 Z531 15)⟩,⟨Z979,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57),Z979⟩,⟨(R u85 Z1171 85),(R u57 Z2067 57),Z3505,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1217,(R (R Z2191 u44 44) u171 171),Z3633⟩,⟨Z402,Z1529,Z2414,Z4053⟩,⟨Z723,Z1750,Z2806,Z723⟩,⟨Z1041,Z1957,(R u57 Z3118 57),Z1041⟩⟩,⟨⟨(R u1 Z89 1),Z1288,(R (R Z2275 u76 76) u124 124),Z3690⟩,⟨(R u12 Z470 12),(R u15 Z1563 15),Z2487,(R (R Z4077 u62 62) u126 126)⟩,⟨Z897,(R Z1788 u33 33),Z2851,Z897⟩,⟨(R u21 Z1085 21),Z2009,Z3310,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1373,Z2344,Z3817⟩,⟨(R u12 Z515 12),Z1608,(R (R Z2618 u52 52) u179 179),Z4147⟩,⟨Z943,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2903,Z943⟩,⟨(R u21 Z1142 21),Z2042,Z3413,(R u21 Z1142 21)⟩⟩,⟨⟨Z186,(R u21 Z1458 21),(R u15 Z2386 15),Z3914⟩,⟨(R (R Z559 u76 76) u79 79),Z1654,Z2692,(R (R Z559 u76 76) u79 79)⟩,⟨(R Z985 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z985 u81 81)⟩,⟨Z1190,(R u57 Z2080 57),Z3521,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1225,(R (R Z2195 u44 44) u171 171),Z3642⟩,⟨Z406,Z1540,(R Z2430 u79 79),Z4057⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1756,Z2815,(R (R (R u15 Z746 15) u16 16) u143 143)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1962 37),(R (R Z3233 u64 64) u191 191),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3697⟩,⟨(R u12 Z474 12),(R u15 Z1570 15),Z2551,Z4113⟩,⟨Z903,Z1799,(R Z2856 u117 117),Z903⟩,⟨(R u85 Z1108 85),Z2019,Z3317,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1391 u89 89) u123 123),(R Z2355 u62 62),Z3823⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),(R (R Z4167 u62 62) u126 126)⟩,⟨Z954,Z1854,Z2909,Z954⟩,⟨(R u85 Z1156 85),Z2049,Z3447,(R u85 Z1156 85)⟩⟩,⟨⟨Z286,(R (R Z1496 u89 89) u125 125),Z2390,Z3945⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1658,(R Z2699 u124 124),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z995,(R u37 Z1909 37),(R (R (R u122 Z2998 122) u124 124) u126 126),Z995⟩,⟨Z1195,Z2124,Z3545,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598⟩,⟨(R (R Z347 u69 69) u79 79),Z1511,(R u15 Z2398 15),(R (R Z3959 u62 62) u126 126)⟩,⟨(R (R Z665 u69 69) u79 79),Z1728,(R (R Z2777 u53 53) u62 62),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1931 u166 166),(R u57 Z3010 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R (R Z2220 u105 105) u123 123),Z3661⟩,⟨(R u65 Z443 65),(R u15 Z1556 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4067⟩,⟨Z819,Z1771,(R Z2830 u53 53),Z819⟩,⟨Z1076,(R u101 Z1985 101),(R (R Z3259 u123 123) u125 125),Z1076⟩⟩,⟨⟨(R u65 Z116 65),Z1341,(R (R Z2325 u105 105) u125 125),Z3749⟩,⟨Z491,Z1583,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4126⟩,⟨Z923,(R Z1813 u97 97),(R (R (R Z2880 u52 52) u64 64) u184 184),Z923⟩,⟨Z1129,Z2027,Z3323,Z1129⟩⟩,⟨⟨(R u12 Z161 12),Z1431,Z2368,Z3896⟩,⟨(R u15 Z525 15),Z1638,Z2674,(R u15 Z525 15)⟩,⟨Z967,(R u37 Z1873 37),(R u57 Z2922 57),Z967⟩,⟨(R u85 Z1167 85),Z2056,Z3498,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1206,(R Z2165 u105 105),Z3604⟩,⟨(R (R Z378 u16 16) u136 136),(R Z1524 u62 62),Z2409,(R (R Z4032 u62 62) u126 126)⟩,⟨(R (R Z693 u16 16) u142 142),(R Z1735 u33 33),Z2795,(R (R Z693 u16 16) u142 142)⟩,⟨Z1038,(R u101 Z1938 101),(R u57 Z3014 57),Z1038⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2254,Z3668⟩,⟨(R u12 Z462 12),Z1560,Z2484,Z4071⟩,⟨Z883,Z1782,Z2840,Z883⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),Z3298,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u28 28) u155 155),Z2336,Z3813⟩,⟨(R Z506 u76 76),Z1592,Z2613,Z4133⟩,⟨(R Z934 u81 81),Z1818,Z2886,(R Z934 u81 81)⟩,⟨(R u21 Z1133 21),Z2031,Z3351,(R u21 Z1133 21)⟩⟩,⟨⟨Z179,(R u21 Z1452 21),Z2382,Z3908⟩,⟨Z532,Z1649,Z2680,Z532⟩,⟨Z980,(R u101 Z1889 101),(R u57 Z2926 57),Z980⟩,⟨Z1182,(R u57 Z2070 57),Z3506,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1219,(R (R Z2192 u44 44) u171 171),Z3635⟩,⟨Z403,Z1532,Z2416,Z4054⟩,⟨(R u15 Z737 15),Z1751,Z2811,(R u15 Z737 15)⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z3211,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1294,(R u37 Z2278 37),Z3691⟩,⟨(R u12 Z471 12),(R u15 Z1565 15),(R u57 Z2490 57),Z4078⟩,⟨Z898,(R Z1791 u33 33),(R Z2853 u117 117),Z898⟩,⟨(R u85 Z1103 85),Z2011,(R (R Z3311 u124 124) u126 126),(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1388 u89 89),(R Z2352 u62 62),Z3818⟩,⟨(R u12 Z516 12),(R (R (R Z1627 u16 16) u28 28) u160 160),(R (R Z2619 u52 52) u179 179),(R (R Z4152 u62 62) u126 126)⟩,⟨Z944,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2905,Z944⟩,⟨(R u21 Z1143 21),Z2043,Z3417,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1461 21),Z2387,(R (R Z3916 u62 62) u126 126)⟩,⟨(R (R Z560 u76 76) u79 79),Z1655,(R Z2695 u124 124),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z988 u81 81),(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122),(R Z988 u81 81)⟩,⟨Z1191,(R Z2086 u33 33),Z3522,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1226,Z2214,Z3644⟩,⟨(R u1 Z408 1),Z1543,(R Z2434 u79 79),Z4058⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R Z1761 u97 97),Z2823,(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R (R Z3234 u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3703⟩,⟨(R u12 Z475 12),Z1571,Z2560,Z4114⟩,⟨(R Z904 u17 17),Z1800,(R Z2858 u117 117),(R Z904 u17 17)⟩,⟨(R u85 Z1109 85),Z2020,Z3318,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1393 u89 89) u123 123),Z2356,Z3825⟩,⟨(R u12 Z520 12),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R Z2643 u113 113),(R u12 Z520 12)⟩,⟨Z956,Z1865,Z2910,Z956⟩,⟨(R u85 Z1157 85),Z2052,Z3488,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1500,(R u15 Z2391 15),Z3946⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1712,Z2753,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1001,(R u37 Z1910 37),(R u60 (R u57 Z3000 57) 60),Z1001⟩,⟨Z1196,Z2126,Z3546,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3601⟩,⟨(R (R Z352 u69 69) u79 79),Z1512,(R u15 Z2400 15),Z3960⟩,⟨(R (R Z670 u69 69) u79 79),Z1729,(R (R Z2778 u53 53) u62 62),(R (R Z670 u69 69) u79 79)⟩,⟨Z1029,(R u101 Z1934 101),(R u57 Z3011 57),Z1029⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1242 57),(R (R Z2222 u105 105) u123 123),Z3663⟩,⟨(R (R Z455 u89 89) u105 105),Z1557,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4068⟩,⟨Z823,Z1773,(R Z2832 u53 53),Z823⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R (R Z3260 u123 123) u125 125),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1358,Z2329,Z3756⟩,⟨Z492,Z1584,(R Z2590 u113 113),Z4129⟩,⟨Z925,(R Z1814 u97 97),(R (R (R Z2881 u52 52) u64 64) u184 184),Z925⟩,⟨(R u21 Z1130 21),Z2028,Z3325,(R u21 Z1130 21)⟩⟩,⟨⟨Z164,(R (R Z1443 u76 76) u124 124),Z2370,Z3903⟩,⟨Z528,Z1640,Z2676,Z528⟩,⟨Z970,(R u37 Z1875 37),(R u57 Z2923 57),Z970⟩,⟨(R u85 Z1168 85),Z2057,Z3500,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1213,Z2170,Z3613⟩,⟨Z400,(R Z1525 u62 62),Z2411,Z4041⟩,⟨Z718,(R Z1737 u33 33),(R (R Z2801 u117 117) u126 126),Z718⟩,⟨Z1039,(R u101 Z1939 101),(R u57 Z3015 57),Z1039⟩⟩,⟨⟨Z87,(R u57 Z1254 57),Z2260,Z3670⟩,⟨(R u12 Z463 12),(R u15 Z1561 15),Z2485,Z4072⟩,⟨Z894,Z1785,Z2841,Z894⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),Z3299,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1365 u28 28) u155 155),Z2340,Z3814⟩,⟨Z512,Z1597,(R (R Z2615 u52 52) u179 179),(R (R Z4139 u62 62) u126 126)⟩,⟨Z936,Z1825,Z2895,Z936⟩,⟨(R u21 Z1140 21),Z2034,Z3378,(R u21 Z1140 21)⟩⟩,⟨⟨Z180,(R u21 Z1455 21),Z2383,Z3910⟩,⟨Z554,Z1651,Z2683,Z554⟩,⟨Z982,(R u101 Z1891 101),(R u57 Z2927 57),Z982⟩,⟨Z1187,(R u57 Z2074 57),Z3517,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1222,(R (R Z2193 u44 44) u171 171),Z3639⟩,⟨Z404,Z1537,Z2420,Z4055⟩,⟨(R u15 Z743 15),Z1752,Z2812,(R u15 Z743 15)⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),Z3231,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R u37 Z2281 37),Z3694⟩,⟨(R u12 Z472 12),Z1566,Z2541,Z4106⟩,⟨Z899,Z1796,(R Z2854 u117 117),Z899⟩,⟨(R u85 Z1104 85),Z2016,(R (R Z3312 u124 124) u126 126),(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1389 u89 89) u123 123),(R Z2353 u62 62),Z3820⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2639,Z4153⟩,⟨Z945,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2906,Z945⟩,⟨(R u21 Z1144 21),Z2045,Z3445,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1462 21),Z2388,Z3943⟩,⟨(R u12 Z567 12),Z1656,(R Z2697 u124 124),(R u12 Z567 12)⟩,⟨Z989,(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122),Z989⟩,⟨Z1193,Z2117,Z3524,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1227,(R (R Z2217 u105 105) u123 123),Z3645⟩,⟨(R u1 Z415 1),(R Z1551 u126 126),Z2435,Z4061⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R Z1763 u97 97),Z2824,(R (R (R u15 Z749 15) u16 16) u143 143)⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R (R Z3235 u64 64) u191 191),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3745⟩,⟨Z478,(R u15 Z1572 15),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4122 u62 62) u126 126)⟩,⟨(R Z906 u17 17),Z1801,Z2859,(R Z906 u17 17)⟩,⟨(R u85 Z1110 85),Z2022,Z3319,(R u85 Z1110 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1421,Z2359,Z3854⟩,⟨(R u12 Z521 12),Z1634,(R (R Z2644 u113 113) u123 123),(R u12 Z521 12)⟩,⟨(R Z957 u17 17),Z1866,Z2911,(R Z957 u17 17)⟩,⟨(R u85 Z1158 85),Z2053,Z3489,(R u85 Z1158 85)⟩⟩,⟨⟨Z288,Z1501,(R u15 Z2392 15),Z3949⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1724,Z2765,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u60 (R u57 Z3001 57) 60),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1197,Z2135,Z3550,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
