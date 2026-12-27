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
private def s2511224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 1433773) (lf 1925339) (lf 132507192107185)) (node (lf 110512261111943) (lf 132503030849705) (lf 114912724066449) (lf 3187075)) (node (lf 188423) (lf 35738221977645) (lf 123709890977949) (lf 3342691)) (node (lf 1368227) (lf 1630403) (lf 61029808136231) (lf 123156577386536))) (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 15906611405) (lf 1007667)) (node (lf 9961593105863934074886) (lf 8855234388183685070992) (lf 12470404365078758055954) (lf 3244315)) (node (lf 1476558856) (lf 4362592315) (lf 8523620447) (lf 13087408144)) (node (lf 94569074278532) (lf 56630151028807) (lf 131957033582760) (lf 16107044916))) (node (node (lf 1543577607) (lf 4228243471) (lf 14966972615) (lf 8523833403)) (node (lf 7674638256168252850312) (lf 531458844581576742) (lf 122610110881943) (lf 3309867)) (node (lf 33537050976269) (lf 140200686117051) (lf 1144037465621479630) (lf 109961632350236)) (node (lf 127005875364007) (lf 7896134315035445444742) (lf 69826572574823) (lf 117660629778496))) (node (node (lf 1122313) (lf 35737416622097) (lf 44535388905489) (lf 140754603065534)) (node (lf 1946329093) (lf 12886417576) (lf 6376087635) (lf 3227975)) (node (lf 51678791516174) (lf 106115691421873) (lf 8302034753247350751392) (lf 688163)) (node (lf 128104984289447) (lf 128107668906121) (lf 140203773452495) (lf 117661166649416)))) (node (node (node (node (lf 1106053) (lf 15033204832) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 6241787981) (lf 141303419117745)) (node (lf 900812294115631238) (lf 106114751766697) (lf 132506252353737) (lf 3260675)) (node (lf 5838659591) (lf 11658630518499585654812) (lf 15101304989) (lf 3309933)) (node (lf 29139809902597) (lf 55531042054213) (lf 531485236082032678) (lf 131952670539816))) (node (node (lf 4630683653) (lf 15906218149) (lf 5436465223) (lf 549504032302579762)) (node (lf 1187857) (lf 3557187603) (lf 50583239802948) (lf 3178789)) (node (lf 163848) (lf 69823350956087) (lf 69825364418639) (lf 123154966773776)) (node (lf 30239321546759) (lf 56629748359175) (lf 1958123) (lf 109963377180726))) (node (node (lf 2617368583) (lf 12819243183) (lf 14966972559) (lf 140753327849660)) (node (lf 1812111379) (lf 105015777091751) (lf 999917878962077846) (lf 3309873)) (node (lf 88521223397525) (lf 140200551866551) (lf 53332622934096) (lf 10469802012)) (node (lf 8486322024707295297670) (lf 44535120453641) (lf 69826572574767) (lf 15772155968))) (node (node (lf 4899020807) (lf 26941055115281) (lf 53331750363153) (lf 17249067249)) (node (lf 5704425477) (lf 4094124059) (lf 122060556427418) (lf 3195211)) (node (lf 106113677893777) (lf 141300197744817) (lf 9445746396616225063072) (lf 1335396)) (node (lf 101716705222793) (lf 8560262138234951729288) (lf 9372022478413690945710) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 5167947789) (lf 9445818464107209818288)) (node (lf 95118293082253) (lf 132504104607917) (lf 8855446076609906966728) (lf 3178761)) (node (lf 5838659591) (lf 12685107357) (lf 53332690034775) (lf 3285391)) (node (lf 55528357404677) (lf 55531042021381) (lf 127558852591782) (lf 1597492))) (node (node (lf 11074084997) (lf 1433647) (lf 6375989319) (lf 974903)) (node (lf 360314359609671688) (lf 33538661834789) (lf 1761367) (lf 3211559)) (node (lf 120407060603027) (lf 4228341815) (lf 123710025195735) (lf 131951059927056)) (node (lf 56628003266567) (lf 12027736546106405347334) (lf 1639371844329504812) (lf 12214632502))) (node (node (lf 10134560903) (lf 12819226767) (lf 53331750412361) (lf 572024230805094462)) (node (lf 10403094675) (lf 855785096552431766) (lf 123709622509769) (lf 3326269)) (node (lf 121506840682637) (lf 1581121) (lf 123710025212113) (lf 139648446742556)) (node (lf 26940786663433) (lf 43985364631560) (lf 13503521126143398363182) (lf 1597524))) (node (node (lf 4899020805) (lf 35737416572945) (lf 101553901283135817486237712) (lf 141304358904001)) (node (lf 83418980840616371454885892) (lf 12819341499) (lf 51133398294557) (lf 3342667)) (node (lf 105563922071696) (lf 141300197695665) (lf 55531981545509) (lf 17046986878)) (node (lf 8560118009301034123428) (lf 1695949) (lf 62129856716849) (lf 15033172052)))) (node (node (node (node (lf 1597587) (lf 17046683748) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 14832771277) (lf 974931)) (node (lf 918828891648401540) (lf 132503030800529) (lf 6107603027) (lf 3293453)) (node (lf 118209782145159) (lf 12684992669) (lf 69825498701911) (lf 3219847)) (node (lf 88255274414894044026257412) (lf 112713432342661) (lf 132506789404841) (lf 15033172020))) (node (node (lf 13221666949) (lf 7449485359) (lf 7449731087) (lf 7986798679)) (node (lf 114910844690577) (lf 29140413874196) (lf 531476438915366934) (lf 3162411)) (node (lf 119857237680274) (lf 69823216672815) (lf 140202833862863) (lf 10469408796)) (node (lf 88859811120685952352403462) (lf 127008023060679) (lf 132507057627309) (lf 139650191573046))) (node (node (lf 11208417415) (lf 1450033) (lf 53331750412305) (lf 4686022498755334094910)) (node (lf 1946329107) (lf 104465886920854) (lf 6376104027) (lf 3227973)) (node (lf 6375563287) (lf 4362584124) (lf 123709890961617) (lf 12215148598)) (node (lf 22542538801160) (lf 128107132035271) (lf 132507192058063) (lf 15436636262))) (node (node (lf 4899282953) (lf 91880723694654925561987088) (lf 132506252353743) (lf 17248821441)) (node (lf 1237015) (lf 1548349) (lf 51132995575837) (lf 3244381)) (node (lf 319523) (lf 9445602264933595480224) (lf 55531914428452) (lf 13087604776)) (node (lf 8560118009301034107016) (lf 1695939) (lf 62129789599792) (lf 16107044948))))) (node (node (node (node (node (lf 155653) (lf 15772336214) (lf 155653) (lf 155653)) (lf 1417379) (lf 1053962173398220994) (lf 132507057856721)) (node (lf 92918464454789) (lf 106114751783057) (lf 132506252353741) (lf 3195139)) (node (lf 450583) (lf 35738221977629) (lf 14832853149) (lf 3178861)) (node (lf 1351717) (lf 1613893) (lf 531485236082262086) (lf 11275108392))) (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 14832738445) (lf 811091)) (node (lf 113259362508934) (lf 8855301943827497320592) (lf 51132995624981) (lf 3277083)) (node (lf 180244) (lf 69823350956091) (lf 69825364451415) (lf 109960827043856)) (node (lf 1368103) (lf 43435608825863) (lf 128108541313192) (lf 17046683700))) (node (node (lf 2617319431) (lf 7449600047) (lf 16040714439) (lf 2105565)) (node (lf 7674638256168252833928) (lf 531458844581576726) (lf 119311441649815) (lf 3326251)) (node (lf 51131384569877) (lf 106115691372719) (lf 1843297) (lf 10469670940)) (node (lf 127005875298439) (lf 8486430125394151096454) (lf 62129856897103) (lf 123158187999296))) (node (node (lf 1140924423) (lf 62126769446959) (lf 62128917192781) (lf 140754602934462)) (node (lf 3557007381) (lf 1531963) (lf 14967087323) (lf 3293511)) (node (lf 51681207468054) (lf 106115691421857) (lf 9445746397716005191840) (lf 1335380)) (node (lf 128105521160359) (lf 8560262142083443769540) (lf 140203773452463) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 7315529805) (lf 9445818464107210014928)) (node (lf 900812294115631236) (lf 97318390276241) (lf 123709085524113) (lf 3293443)) (node (lf 5838921751) (lf 11658617006051033448476) (lf 14832738461) (lf 3342701)) (node (lf 55528894308389) (lf 46734143692805) (lf 130857454854342) (lf 139649252048936))) (node (node (lf 4630814725) (lf 15906349229) (lf 6376005711) (lf 1040503)) (node (lf 44533509398537) (lf 3959873587) (lf 50583239802900) (lf 3195173)) (node (lf 1269787) (lf 4362592303) (lf 6376054863) (lf 9664495632)) (node (lf 56628540153895) (lf 56630687948871) (lf 1941613) (lf 12214501430))) (node (node (lf 2617434119) (lf 16040468655) (lf 16040714383) (lf 2089087)) (node (lf 5570207763) (lf 105015777091735) (lf 122060287959190) (lf 3178813)) (node (lf 103914654638235) (lf 140200551833775) (lf 6510329948) (lf 126454307012636)) (node (lf 1384489) (lf 44535120437257) (lf 69826438291535) (lf 131954281152576))) (node (node (lf 1140924421) (lf 62125695672361) (lf 62127843385361) (lf 17249067233)) (node (lf 5704687637) (lf 8254890043) (lf 1810525) (lf 3244363)) (node (lf 123705863938193) (lf 106115557171361) (lf 6913040483) (lf 15436374118)) (node (lf 128105521225897) (lf 8560262142083443769480) (lf 1974385) (lf 131954818023496)))) (node (node (node (node (lf 1335431) (lf 15435874404) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 7315628109) (lf 9445818464106941382832)) (node (lf 112710479126669) (lf 132503030833297) (lf 8265082710607389065360) (lf 3211529)) (node (lf 5838921751) (lf 106115557073053) (lf 69825498701915) (lf 3342703)) (node (lf 55528894275589) (lf 11953868503918762827780) (lf 1071984270166769830) (lf 13422362676))) (node (node (lf 13221568645) (lf 3288719399) (lf 7449731143) (lf 8523800679)) (node (lf 360314359609655304) (lf 33538661720085) (lf 52232641372183) (lf 3227943)) (node (lf 120409073885339) (lf 69823216705591) (lf 140202833862875) (lf 139647641436176)) (node (lf 56628540137479) (lf 12027736550504854511622) (lf 1639370194458083372) (lf 126456051843126))) (node (node (lf 11208302727) (lf 16040583343) (lf 62127843434569) (lf 572024230804963390)) (node (lf 10403111059) (lf 104465954168998) (lf 14564376776) (lf 3350935)) (node (lf 8117288054694580748428) (lf 35738356260913) (lf 123710025212065) (lf 11275624488)) (node (lf 26940786647049) (lf 43985364615176) (lf 13503584177088541343790) (lf 14362894422))) (node (node (lf 2751602697) (lf 62126769446953) (lf 101553901350691461298487312) (lf 141304358772929)) (node (lf 10470203538) (lf 12685107355) (lf 53332555767885) (lf 3211601)) (node (lf 123156108116112) (lf 7121298999747529801888) (lf 59930162274341) (lf 11274715176)) (node (lf 8560081976655523119240) (lf 1679555) (lf 62129722499121) (lf 819284)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 15906513101) (lf 974899)) (node (lf 918828892453732493) (lf 132504104607889) (lf 5704933395) (lf 3162383)) (node (lf 100065692762246) (lf 864795044787617948) (lf 6510338135) (lf 10939924496)) (node (lf 95119098552453) (lf 112163609419970) (lf 128108608430249) (lf 819252))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 14027448519) (lf 7986798647)) (node (lf 6493974569610265067656) (lf 32988905898004) (lf 531472590289027094) (lf 3195179)) (node (lf 119859250954395) (lf 8523341879) (lf 140202699612375) (lf 100066027552796)) (node (lf 100617059377319) (lf 118210990497927) (lf 15906480301) (lf 13087801408))) (node (node (lf 13355901063) (lf 35737416622121) (lf 62127843434513) (lf 141304358887647)) (node (lf 3556941843) (lf 106115288719529) (lf 6241869907) (lf 3293509)) (node (lf 4228046863) (lf 35738289143856) (lf 123709890961569) (lf 12886237248)) (node (lf 26391030841352) (lf 114912455614601) (lf 132507192058031) (lf 16107724912))) (node (node (lf 79791760605864921497911300) (lf 91882494649641645491191848) (lf 123709085573265) (lf 141303419248833)) (node (lf 188435) (lf 35738222026805) (lf 12839366271999406604316) (lf 3277149)) (node (lf 417827) (lf 9445602264933327044768) (lf 59380406452260) (lf 109962437656616)) (node (lf 385069) (lf 1794255) (lf 62129655382064) (lf 17046683732))))) (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 1532077) (lf 1679437) (lf 132507057660081)) (node (lf 110512261111941) (lf 132504104607919) (lf 123709085556881) (lf 3227907)) (node (lf 712727) (lf 35738221912093) (lf 15101305037) (lf 3244397)) (node (lf 29140078370853) (lf 46734412161093) (lf 531485236082262054) (lf 126455112319016))) (node (node (node (lf 1409392645) (lf 139654083887216) (lf 1409392645) (lf 1409392645)) (lf 12685025453) (lf 15906480269) (lf 811059)) (node (lf 113261375783055) (lf 3691421747) (lf 46734814781461) (lf 3293467)) (node (lf 1476558856) (lf 35738356211759) (lf 6376087639) (lf 9664364560)) (node (lf 30239724216359) (lf 56630687899719) (lf 131957033337000) (lf 105565330604086))) (node (node (lf 4764803079) (lf 4058562945784431820814) (lf 13893165199) (lf 17248919741)) (node (lf 1204243) (lf 531454995955236886) (lf 122609976533143) (lf 3178801)) (node (lf 270231922305826828) (lf 140200686117047) (lf 53332690051153) (lf 117658213859356)) (node (lf 6715398561535624495238) (lf 1646665) (lf 62129856897071) (lf 12885721152))) (node (node (lf 40133315338247) (lf 62125695688721) (lf 62127843418129) (lf 1153061708313116862)) (node (lf 5704491029) (lf 4228358203) (lf 14832853147) (lf 3342663)) (node (lf 51681207468046) (lf 106115691389089) (lf 9445746397716005126304) (lf 14362632278)) (node (lf 101716168319113) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 13422592072)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 6241755205) (lf 9445818464107210014896)) (node (lf 9887797121271134789636) (lf 132503030833321) (lf 132505178546321) (lf 3326211)) (node (lf 3691175955) (lf 106115557187741) (lf 1008927827197264028) (lf 3211631)) (node (lf 55528088969221) (lf 55530236715013) (lf 130857454854310) (lf 12214255668))) (node (node (lf 9463472261) (lf 15906218125) (lf 7449747535) (lf 974951)) (node (lf 216182128902242312) (lf 3691405331) (lf 46734747664404) (lf 3227941)) (node (lf 10404369013426366930962) (lf 69823350956079) (lf 8523604055) (lf 126453501706256)) (node (lf 56627600613383) (lf 56630687883271) (lf 62129722662989) (lf 117659958689846))) (node (node (lf 4764917767) (lf 12819226791) (lf 8781650092566125265038) (lf 69826438225983)) (node (lf 3422740499) (lf 101717107859607) (lf 118761685827734) (lf 3277117)) (node (lf 121506840682651) (lf 864796144299327662) (lf 6510329936) (lf 15771861020)) (node (lf 26940786663461) (lf 43985364631620) (lf 69826438291503) (lf 139650862661696))) (node (node (lf 40133315338245) (lf 35737416605713) (lf 62128917192721) (lf 17249067201)) (node (lf 46732801187861) (lf 4228341811) (lf 53332555817045) (lf 3260747)) (node (lf 123708011454621) (lf 106115557105825) (lf 1594330349893869602) (lf 1925283)) (node (lf 128105521160329) (lf 8560262142083443753096) (lf 62129856946257) (lf 139651399532616)))) (node (node (node (node (lf 1597575) (lf 1925220) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 6241755149) (lf 9445818463007429755056)) (node (lf 112711552835717) (lf 106114751733905) (lf 8855378520966094717072) (lf 3227913)) (node (lf 47832446984199) (lf 12953559213) (lf 6510338139) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 11953940561512800755716) (lf 130857387475110) (lf 688180))) (node (node (lf 11074117765) (lf 4228259887) (lf 5302181903) (lf 8523800663)) (node (lf 88520417992841) (lf 32988906012708) (lf 531476438915366982) (lf 3309863)) (node (lf 120409073868947) (lf 8523341883) (lf 123710025162959) (lf 10940022812)) (node (lf 88858040197222780681601030) (lf 118211393167559) (lf 16175177933) (lf 15772074038))) (node (node (lf 13355786375) (lf 16040452239) (lf 44535523123217) (lf 572024230268092478)) (node (lf 84672462880915) (lf 104465954168982) (lf 15034163400) (lf 3178821)) (node (lf 8117414157133615939732) (lf 35738289143856) (lf 123710025179345) (lf 426019)) (node (lf 216195324652584968) (lf 114912455614661) (lf 13503584176538181550126) (lf 15033983072))) (node (node (lf 4899086345) (lf 62125695639569) (lf 123709085573321) (lf 17248952545)) (node (lf 10000416900) (lf 12819325083) (lf 53332555767837) (lf 3277139)) (node (lf 123158188531856) (lf 9445602264933595545776) (lf 59380406698052) (lf 100066832859176)) (node (lf 8560118005452542083208) (lf 1794253) (lf 62129789829200) (lf 15435874388)))) (node (node (node (node (lf 1089541) (lf 131956831289446) (lf 1089541) (lf 1089541)) (lf 3020201997) (lf 14832738501) (lf 1007715)) (node (lf 918828892453707908) (lf 7084346957107568115856) (lf 6107619411) (lf 3244303)) (node (lf 117657878806662) (lf 1564735) (lf 69825498701903) (lf 92368640737296)) (node (lf 94569275629730) (lf 112163408068740) (lf 132506789159081) (lf 15435874356))) (node (node (lf 1105927) (lf 3154436111) (lf 14966989007) (lf 7986667575)) (node (lf 7674638247921714299016) (lf 1499191) (lf 531476438915268630) (lf 3244331)) (node (lf 119859250946194) (lf 8523341871) (lf 140202699579599) (lf 105563585773596)) (node (lf 100616656707719) (lf 127008023109831) (lf 1080994218401956012) (lf 109964048269376))) (node (node (lf 13356032135) (lf 26941189333009) (lf 53331750395977) (lf 140203773386943)) (node (lf 5704425491) (lf 12886417590) (lf 8255152219) (lf 3342661)) (node (lf 6375858199) (lf 4362584112) (lf 123709622460577) (lf 1597603)) (node (lf 26391030824968) (lf 128107668906183) (lf 140203907735759) (lf 17047249022))) (node (node (lf 92918464454791) (lf 91882494582086001678942224) (lf 123709085556937) (lf 1157564758318907584)) (node (lf 3691175955) (lf 35738222026781) (lf 12839352759550854397980) (lf 3342685)) (node (lf 811043) (lf 9445602263833815416992) (lf 1892455) (lf 11274977320)) (node (lf 483375) (lf 1925327) (lf 132507192107241) (lf 123159664394326))))) (node (node (node (node (node (lf 1161947396767268868) (lf 139652339056726) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925293) (lf 5436448837) (lf 141303419314353)) (node (lf 110512261177481) (lf 132503030849681) (lf 132505178579089) (lf 3252619)) (node (lf 3691175943) (lf 33538661785629) (lf 123709890863261) (lf 3260781)) (node (lf 55528357437477) (lf 55530505183301) (lf 531481387455791142) (lf 15771959336))) (node (node (lf 2483200005) (lf 15906250925) (lf 1695823) (lf 679987)) (node (lf 113261375774854) (lf 3959857203) (lf 51132995510293) (lf 3326235)) (node (lf 180232) (lf 4362592311) (lf 8523604059) (lf 117657408552976)) (node (lf 56628003282983) (lf 47833655336967) (lf 1941739) (lf 13087719478))) (node (node (lf 1543626759) (lf 11879702695) (lf 16040845519) (lf 1941725)) (node (lf 1543675923) (lf 531458844581478422) (lf 122060287959238) (lf 3211569)) (node (lf 414347110381682700) (lf 140200686117039) (lf 53332622934096) (lf 123155772080156)) (node (lf 8486285992611741450374) (lf 44535120453701) (lf 69826572574799) (lf 126456722931776))) (node (node (lf 2751537159) (lf 35737416605737) (lf 62128917192777) (lf 140203706269886)) (node (lf 3556941829) (lf 4094124083) (lf 14967070875) (lf 3162443)) (node (lf 51681207435278) (lf 106115691323553) (lf 9445746397715736690848) (lf 15033720928)) (node (lf 128105521160357) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 131956428636256) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 7315497029) (lf 8892402629997261095088)) (node (lf 86321394720901) (lf 106114751766673) (lf 132506252353681) (lf 3350935)) (node (lf 47832446984211) (lf 12953559227) (lf 1826911) (lf 3244399)) (node (lf 55528894341157) (lf 55531042086981) (lf 1071984270166769830) (lf 12885426228))) (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 5436465167) (lf 974935)) (node (lf 360297316978098184) (lf 3959840787) (lf 50583239688212) (lf 3309861)) (node (lf 102814874558611) (lf 8523358271) (lf 8523604047) (lf 15771762704)) (node (lf 56628540203047) (lf 12027664488512367419398) (lf 62129722662957) (lf 123157516910646))) (node (node (lf 4765048839) (lf 16040452263) (lf 1712209) (lf 572024230805094494)) (node (lf 5570224147) (lf 105015642742935) (lf 122060220711062) (lf 3309885)) (node (lf 103914386186389) (lf 1144019871287689390) (lf 6510313552) (lf 131951865233436)) (node (lf 22542605918217) (lf 40136872591368) (lf 69826438094895) (lf 13423370312))) (node (node (lf 2751537157) (lf 62126769446957) (lf 101553310987325458780586000) (lf 141304358904033)) (node (lf 46732801122309) (lf 8254906427) (lf 53332555816989) (lf 3293515)) (node (lf 123708011454609) (lf 141300197728433) (lf 59930162520101) (lf 16107462768)) (node (lf 6789194545579406164104) (lf 181425459019852) (lf 62129856946225) (lf 14362001492)))) (node (node (node (node (lf 1335443) (lf 16107044964) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 14027432133) (lf 1007735)) (node (lf 918820095555379332) (lf 132504104607913) (lf 5839167571) (lf 3326217)) (node (lf 118209782145171) (lf 12953559197) (lf 53332690001999) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 11953940565911115702276) (lf 132506789404873) (lf 14362001460))) (node (node (lf 13221601413) (lf 3288719375) (lf 7449862223) (lf 8523800631)) (node (lf 114910844559501) (lf 32988906012692) (lf 423386199232135190) (lf 3326247)) (node (lf 102265051635858) (lf 4228309039) (lf 140202833862871) (lf 92369446043676)) (node (lf 88859811084653856798556166) (lf 127007486189767) (lf 16175177901) (lf 131953610063926))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 62128917192783) (lf 572022031244836926)) (node (lf 1220629) (lf 101167352037526) (lf 1794139) (lf 3195205)) (node (lf 8117414157133615890572) (lf 35738289143856) (lf 123710025179297) (lf 1335348)) (node (lf 26391030841380) (lf 119311039013063) (lf 140203907735783) (lf 1597540))) (node (node (lf 40134926016521) (lf 62126769446929) (lf 132505178595529) (lf 17248952513)) (node (lf 10470203524) (lf 104466222637210) (lf 53332555702301) (lf 3178845)) (node (lf 303139) (lf 9445602264933595545760) (lf 59380406698020) (lf 105564391079976)) (node (lf 8560118009301034123400) (lf 1925325) (lf 62129789829168) (lf 1925204)))) (node (node (node (node (lf 1409359877) (lf 139653412798566) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 15906480325) (lf 1007699)) (node (lf 1140973575) (lf 8855301943827497320616) (lf 5839151123) (lf 3277077)) (node (lf 1543675913) (lf 35738356244535) (lf 6510338127) (lf 9664102416)) (node (lf 92370051022980) (lf 1630279) (lf 131957033582792) (lf 1925172))) (node (node (lf 1006706695) (lf 7449468967) (lf 16040730831) (lf 8523833435)) (node (lf 7674638256168252850316) (lf 279253416822489110) (lf 122610110881991) (lf 3260715)) (node (lf 1286173) (lf 106115691405495) (lf 1008928926708973774) (lf 13087506460)) (node (lf 127005875314855) (lf 127008023044231) (lf 1957999) (lf 12885590080))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 62127843418185) (lf 140754603065566)) (node (lf 46732801122323) (lf 12416630952) (lf 6241869851) (lf 3211591)) (node (lf 34086605471758) (lf 4362567728) (lf 9445746397716005191888) (lf 13423108168)) (node (lf 97318121824393) (lf 128107668971721) (lf 140203907735727) (lf 13422461000))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 132505178579145) (lf 3162371)) (node (lf 5838659603) (lf 33539064504349) (lf 15101305051) (lf 3318163)) (node (lf 1351843) (lf 1614019) (lf 61029808365639) (lf 117659019165736)) (node (lf 1342104577880981538) (lf 1794243) (lf 132507192107217) (lf 14362116182))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd62248c3df0921 0xe9425a4827864e 0x20ae07581229053 0x12a2416c4970971) (w 0xd1c108482f8c3e 0x187c32943418682 0x166c1f348318c32 0x12f430c84b69067)) (q (w 0xada25ec51b096f 0x20de152883581d6 0xb1241cc53d098d 0xb6241dc5870c4a) (w 0x8441a58661049e 0x20f632483110632 0x7fc19c81a50581 0x1a1c35486bd032e))) (q (q (w 0x1c33f86850d02 0x42c091483f8c6e 0x210e2e086509083 0x3460a480d1026d) (w 0x54c0ab82f30279 0x52631082c2827b 0x189c25c41538ca6 0xa9416148458c36)) (q (w 0x12aa424c113108f 0x44c25d484b892e 0x213e24b884d8c7a 0x214629a83b50991) (w 0x160a25ec1050979 0x1c6437448538ad6 0x1bec388870690ab 0x215e31185788e0f)))) (q (q (q (w 0xee442cc1bf0b21 0x21761dc84cc90b7 0x193a42fc2a50571 0x13d425748618c3e) (w 0x2196194865290c7 0x1fea433c2890421 0x21a63b187f70682 0x21ae010801f10bd)) (q (w 0x8f6120823d0581 0x194a120c31d06b9 0x1bfc377486d8c56 0x21be0ff83ef0d82) (w 0xdd2438c1bd05ad 0xeec00d4873852e 0x7fc34786c290eb 0x21de24b84ac8d87))) (q (q (w 0xfaa43cc6250af1 0x84220bc3e9082e 0x16d4324487b8446 0xd7243fc50b10fb) (w 0x139c2a048818652 0x22160df85929107 0x842443c1bb05a1 0xe0443a48898692)) (q (w 0x222e2b5857890eb 0x22360bf818103e9 0x194a447c5ab0c91 0x14142af48918c7e) (w 0x225631384ac9127 0x195a360c6c103fd 0x6fc16b48978b82 0x4c609884e89133))))) (q (q (q (q (w 0x160a44dc6210571 0x12e244ec56b0b82 0xb5c3ac489f9062 0xedc3f048a18302) (w 0x62c15d48a3877a 0x18dc19482c0914b 0x22a613b835e914f 0x1c32455c627056d)) (q (w 0x21562e883ef10aa 0x1a12456c32f06b9 0x1c35e88af8e2a 0x1c45786ea9163) (w 0xa9415a48af87de 0x22d638a86ea9167 0x22de31a85190969 0xb0245cc2f906b5))) (q (q (w 0x22f631b88bb854a 0xc4618883190421 0x153245fc18b0af1 0x1a3c34648c18a42) (w 0x1a3e31185748d1b 0x62c0eb48c38952 0x22f619488bc918b 0x231e27a80ed0955)) (q (w 0x1ef2464c1830571 0x153a465c7c50712 0x18f442448cd88ce 0x233e139835c9093) (w 0x49a468c105024d 0x11b42a648d381f2 0x235e05380c091ab 0x1ce246cc3890951)))) (q (q (q (w 0x113c2a748db81ca 0x1a1c342800691bb 0xae431384aa8d0b 0x237e03981268d0f) (w 0x1e6a470c079079d 0x1c4a471c7930712 0x3e409148e58d86 0x1ec41c487a891cf)) (q (w 0x23ae12c835c91d3 0x23b603c846707a1 0x7fa477c0eb10bd 0x1af40ff48b19162) (w 0x23c631282c08d7b 0xf32375c6eb07dd 0x23d623388f38712 0x231247bc0610251))) (q (q (w 0x225415c48f984e6 0x23f607582b891f7 0x236a47fc1031055 0x1d438e48db81d6) (w 0x40c163490180f2 0x188432949038c6e 0x1a0433f8006920b 0x1a0619d89028cff)) (q (w 0x152a481c4f50955 0xd14330490789ea 0x242e07c84b69213 0x5ee0bb817b11f9) (w 0x1c9a486c50f0a95 0x41c093490f80e6 0x18f419382c69223 0xb1c30d82be9227)))))) (q (q (q (q (q (w 0x174419188e4857f 0xb1e32786530486 0x49a472c0710251 0x189c162491580c2) (w 0x39c09449178976 0x246e0c581d89233 0x48a05fc091017d 0x3e416a491d81b6)) (q (w 0x248603c891a923f 0x248e3d281bf0eed 0x22ea432c63710c9 0x9c41af4925864e) (w 0x24a630f84ac924f 0xae4495c6250aed 0x184c20d860c925b 0x24c603c81da925f))) (q (q (w 0x24ce1d2852d096d 0x12ec49ac6230b05 0xdf41478340926f 0x1704327493986ee) (w 0xfa424485a09277 0x84249ec4d107ca 0x14d4263493f8bc6 0x250e29884c69283)) (q (w 0x198a4a2c1170999 0x25261a289478a6e 0x155e26785570999 0x252e03c80730e45) (w 0xc3618683130421 0x1612189c8cb0959 0x1c6436b494d8ad6 0x172c2e6886e8daf)))) (q (q (q (w 0x25463118586929f 0xc324a9c1a30b09 0x25561bd837d0686 0x255e282847d0ad1) (w 0x256623c85350acd 0x256e29885010ac5 0x15ea4aec39f0b29 0x11ac1e9495f8796)) (q (w 0x8424b1c07712c3 0xdf419f83430522 0xe942c3496586ee 0x16fc2c149678ad6) (w 0x25464a884ba92d3 0xb4a4b5c33f0421 0x19cc4a4496d868a 0x225e31588969293))) (q (q (w 0x15a243dc24910f5 0x1a34003496f8836 0x25c629b84c88d1b 0x22224b9c46b0bf5) (w 0x93c16948898696 0x132a4bac34b0cc2 0xc7416849778a6e 0x17042fb49798346)) (q (w 0x25f618e82d292f7 0x161a4bfc88905a9 0x18e44b349818ad6 0x205c13a872a92cf) (w 0xc5418782109307 0x26141258660930b 0x26262df8594930f 0xe541f788b50db1))))) (q (q (q (q (w 0x17a62d485e8916b 0xf0a2f2c5a90bc9 0xe041e043c38702 0xe6e1bf839a8783) (w 0x21421cec37f0739 0x6040e2485189a2 0x7260c081c8838b 0x179a0e3c181038d)) (q (w 0x169c2de45e78b52 0x67e0bf819e8b7b 0x6720d0c17f0341 0x5fc43d419d82fe) (w 0x6d60bc81b490f7 0x6da0dcc1790371 0x5dc0ca417982f2 0x65e0bb8196832b))) (q (q (w 0x20a20ccc1770331 0x18cc42141b78c72 0x210e08289329053 0x194a489c1131225) (w 0xdbc4c349338c6e 0x5de0bb883e86df 0x1a345c68b000d 0x1a2400346838d06)) (q (w 0x1a2635c81fe800f 0x7fa35cc6bb03fd 0x1b9c1f741ff8d7e 0x1afe37483ee8d77) (w 0xfba373c6ed07dd 0x1bc41f746e98dde 0x128637a84a087df 0x1a6a2b6c7010ad9)))) (q (q (q (w 0x1c5c344469b8e2e 0x1aee38b86ba8d13 0x1a0a355c7190d55 0x1c6435c46838e32) (w 0x1afe38c86be8d73 0x1ab234ac7150d29 0x1c5435946ad8e2a 0x1b6638a86d88d67)) (q (w 0x1a370c7150dc1 0x1c440ff40078e22 0x1b9e38886e683ff 0x1a9234cc6ff0d31) (w 0x1bfc36d46a58dfe 0x1b8e37f86e28db7 0x1ba2345c6ff0d15 0x1b4c35346e98dfe))) (q (q (w 0x1ade36986b68d4f 0x1b4234bc6d30d2d 0xfe400d46d18da6 0xdfe1bf801a87f3) (w 0x6a1c0c3810035 0xffc00d43f387e6 0x1b4e3bc801a87ff 0x6a376c7d70035)) (q (w 0x1f4400d46ef8f9e 0x1bd63dd801a8de3 0x6a37fc7dd0035 0x1f4c00d47018fb6) (w 0x1c563d3801a8e23 0x6a38bc7d90035 0x1e4400d47198faa 0x1c86390801a8ef3))))))) (q (q (q (q (q (q (w 0x100a00dc73f0035 0x1d7420140198032 0x3e00784028e7f 0x1cfa00ac0150805) (w 0x5f42b644038eda 0x15b63a986d282fb 0x1bba369c7690dd9 0x1d8c37846ed8ebe)) (q (w 0x1bc63ad86f48ddf 0x1c0237ac7710dfd 0x1d9438846ff8ede 0x1c463ac87148e03) (w 0x1c6238ac76b0e2d 0x1d5c3bc47178ece 0x1c6e38d87208e33 0xdba00dc7350035))) (q (q (w 0x189415c436f86c2 0x1cfe0c5892c8e43 0x15ea3aec3271091 0x21e415a47798316) (w 0x22c23d3c18b0f23 0x6243ddc2a9054e 0xd7a3e7c2bb056e 0x44c16147d18606)) (q (w 0xa9415b47d3864e 0x1f5e19783588fab 0x1f66244859d07d5 0x18323edc3030fad) (w 0xd323eec5990bae 0x20fe32f866304a6 0x21e63d085c10f39 0x21ea496c27706b9)))) (q (q (q (w 0x7dc0fa82d30692 0x209a43dc1bf0b32 0x6fc2c649878606 0x7724c6c5d71317) (w 0xad213ac27500e6 0xd1c1bd498f8316 0x25aa1b7c98506de 0xdf41bb8283051e)) (q (w 0x26461a1837a92d7 0x264e4b589850506 0xe4a1b7c36f06ed 0x126445749958daa) (w 0x39425748af8936 0x266623383d2932f 0x153a4cdc0e50251 0x60c2bc499d88c6))) (q (q (w 0x268644a82b6933f 0x268e0d381ad1161 0x269614782830421 0x152a4d3c0fd0d09) (w 0x40c16149a98a42 0x26b608181229357 0xfba4d7c5131121 0x17d24d8c45708c6)) (q (w 0x38409449b38b5a 0x26de28a854a936b 0x16fc4dcc50f0cbd 0x54e08181529377) (w 0x9cc45649bd8676 0x2706139835e937f 0x270e37487090b65 0x3f44e2c2ad0585))))) (q (q (q (q (w 0x37407d8122938f 0x272e06b84ac9393 0x12a24dbc4ed136d 0x144c2a549cd89da) (w 0x223a4e8c4ed139f 0x189c16149d389d6 0x16fc2d785f693ab 0xc2c0ff86cc93af)) (q (w 0x2676279899c93b3 0x273a34fc0070d3d 0x40c09349cf89de 0x2776193835c93b7) (w 0x195a4efc30506bd 0x20e24f0c33b0a42 0x36434549e3876a 0x5400c86f093cb))) (q (q (w 0x188416049e7801e 0x27ae1c483d293d3 0x5437a49ed80f2 0x198a4f7c823001e) (w 0x16ac2fa49f18cda 0x27d619a865293e7 0x49a4fbc6410a42 0x27ee03389f98202)) (q (w 0x49a4d3c107134d 0x74409349fd80f2 0x280628f854c93ff 0x18b44294a039362) (w 0x281e195835c940b 0x282611a82390ca1 0x282e11a82390cad 0x283632885bf0c21)))) (q (q (q (w 0x1bca507c0d70251 0x11c62388a118d7e 0x284e35d87030b61 0x8d411989e91411) (w 0x15ac2e8864e93d3 0xa42bd4a158c3a 0x28661dc84c6942f 0x1b7250dc2190b61)) (q (w 0x287601483930d1a 0x198a50fc6690cbd 0xd143314a218cd2 0x161a512c6711447) (w 0x8cc15f4a278c4a 0x1a7c0784a29846a 0x1a7e026858681e3 0x28ae11c82331299))) (q (q (w 0x28b603780e90251 0x22ba517c56b0aed 0x28c625584af071e 0x28ce21884370b05) (w 0x184a34fc04b0d3d 0x15ac2ba4a358bae 0x28e60968164946f 0x1baa50bc18d142d)) (q (w 0xd141ba4a3b88a2 0x28fe2098a12947b 0x290620684130af5 0x1bec06e80d909f9) (w 0x36637586e70d0a 0x286e50d86c30e15 0x21b2521c61d0c9d 0x1f2a522c3230c82)))))) (q (q (q (q (q (w 0x2092523c6690cda 0x291e52387cd0cee 0x2872524c6250ae9 0x104c2ba4a4b894e) (w 0x293e1dc858a949b 0x1a7a528c5d70b2e 0x29563168a538ad6 0xf9a52bc2e902c9)) (q (w 0x1ccc2cb83b9091a 0x296641287ed103e 0xd624c0c62d1301 0x1e41e84a5b85f2) (w 0x1534216864e94bb 0x31c0784a5f8a3a 0x10be217854c81e3 0x28e2530c0790251))) (q (q (w 0x8dc0af4a39846e 0x70416c4237846a 0x2996033891094c7 0x3c00c80150da5) (w 0x63403781dc94cf 0x29ae316894c94d3 0x133a536c15d0245 0x279a537c2d900ba)) (q (w 0x14843fd49e78f92 0x101c20588c294e3 0x29d6320865094e7 0x197a53bc1030589) (w 0x1cc4ed4a798bba 0x29f600c838094f7 0x29fe04885b7045d 0x165c540c5d70b19)))) (q (q (q (w 0x2a1618e86609507 0x2a1e12d82670d81 0x1632544c32d06b9 0x1c02545c5db0382) (w 0x200c00c800f002a 0x195431985d0951b 0xee42674a8f8ca6 0xeec08c84cc9523)) (q (w 0x2a5644486629527 0x1c341918641151d 0x12a2547c6bf10de 0x185c32a4a978932) (w 0x188443246558cae 0xd0433146578586 0xd043304a998ce2 0x76254dc6710522))) (q (q (w 0x175c4974a9d8356 0x175c54d8a9f8b2e 0xee41f54aa18ce2 0x2a96215854a9547) (w 0x27ec4e48a2d0d09 0x147428986e893f7 0x147428986ea954f 0x176445185929553)) (q (w 0x273624c89cc9147 0x27be411801913dd 0x152a0aec15d024d 0xa141084aab89d6) (w 0x11a42a64aad8522 0x16a432f8822955f 0x2ace1cf84ce9563 0xeec53e4ab581f2))))) (q (q (q (q (w 0x5437f4a7d876a 0x15d255bc8210032 0x18dc32b4ab9880e 0x2aee1cc83ec8caf) (w 0xf8a32bc3290cad 0xf8a019c3eb0066 0x94c2f24abd873a 0x132255fc6630cbe)) (q (w 0xf92560c3bb0232 0x177c3304ac3873a 0x2b1e2138a8c958b 0x1532564c6e50765) (w 0x2b2e22883cd0862 0xd72566c261140d 0x28ac1ae4a299452 0x40c19382c2959f))) (q (q (w 0x2b4e2288a0095a3 0xf4c1e680690765 0x28ce519854c95ab 0x1c2256bc04f075d) (w 0x153a56cc3950db6 0x6bc1604aa5954a 0xb1256dc63b064a 0x1a2c4d38add8366)) (q (w 0x160a56fc6c10d7a 0x28cc570c42d0852 0x2b8e12c81f69467 0x2b3a572c70d0ba5) (w 0x9b41af4acf8656 0x2ba60dd82d295cf 0x652575c53b098d 0x16644c64aed843e)))) (q (q (q (w 0x40c19382be931b 0xe4407484ae95df 0x2b7e31d8ade95e3 0x16c22084c50781) (w 0x110628d854a8783 0xdba579c4750acd 0x2ab44c8436f868a 0x25964b2830f130a)) (q (w 0xf3a54dc5d71535 0x19b41b74af58712 0x2bde336866086df 0x15324b2c67712c9) (w 0x11b42a74af988ce 0x2bf6290890695f7 0xe5257fc44f07cd 0x1cda580c67f0daa))) (q (q (w 0x148457c4b03862e 0x2c1e28d854c960b 0x265a584c44f0c21 0x5a438e49978712) (w 0x2c3612c85f69617 0x482555caab0c91 0x3ac255412180ea 0x2c462e3864e961f)) (q (w 0x24ea589c21f1425 0x1ab4375493b8c66 0x2c5e1c48578962b 0x258258cc5210f15) (w 0x122430a496180ea 0x264e0b789929637 0x12ba58ec68f0959 0x14442a54b1f8712)))))))) (q (q (q (q (q (q (q (w 0x134424485669643 0x136427084aa9647 0x2c9e0718122964b 0x157a431c0e510c5) (w 0x2c9a594c48909a2 0x123c2b24b2b8206 0x162a597c675165b 0x175c32f43b7876e)) (q (w 0x14d423a85609663 0x3b418182b69667 0x192259bc2a5166b 0xcc55e4b39862e) (w 0x122426885b5157b 0xc741614b3b9636 0xa945684b3d8206 0x2d0615289aa967f))) (q (q (w 0x2d025a1c27106b9 0x15925a2c6370676 0x16c2654b4782da 0x1d4093405b898e) (w 0x52631881489693 0x2c8a4b7c96f0c91 0xa5c30a4b4b8a6e 0x1f4e31887d2969b)) (q (w 0x157a5a7c0730251 0x9243084b518a6e 0x2d5629884e896a7 0x164a5abc32906ad) (w 0xca416145938772 0x11ac2fc4b59854a 0x24c0614b5b84ee 0x30e23b86128127)))) (q (q (q (w 0xd625aec3c3098d 0xc7416c4b5f863a 0x2d8e120866696c3 0x15025b2c23f0ba5) (w 0x18bc25a4b6787ea 0x2dae29b865e96d3 0x6e253cc53914f1 0x107c1ce4b6d8d66)) (q (w 0x1bba5b7c3e30066 0x1fdc00a800f0032 0x2dce12585e696e3 0x12ea433c27f10cd) (w 0x13641f74b75892e 0xce44374b778826 0x8fc0da4b798666 0x19225bdc5830b0e))) (q (q (w 0x1a325bec3170cee 0x2d525bfc0df01de 0x22243304b5589fe 0x18f442282c29703) (w 0x2ada5c2c10b1707 0x7ba55bc821001e 0xada016c035005a 0x41425c40358f76)) (q (w 0x7ca3ddc4970c5e 0x2e1e041819b0516 0x14b4315832f113d 0x2e2e1a18ae89713) (w 0x1f5a438c11910e1 0x1840fc4b8d85f2 0x2e260828b88971f 0xbdc0de80d30239))))) (q (q (q (q (w 0x16ac2bb4b9185a6 0x218643084b89727 0x24ca5cac4d107d9 0x40c290833b0292) (w 0x2e5e2eb86609267 0x11025ccc6e70941 0x17740614b9b89d6 0x6fc14a81f68187)) (q (w 0x5ee0bd8754973b 0x16f23aac2f9111d 0x2e7e0ab8425045a 0x177c4c24ba18c92) (w 0x2e9621e85689747 0x15325d3c40909f9 0x2eae2878ba9889e 0x2bda0bdc17b0ec1))) (q (q (w 0xbe44e94761868a 0x2eb631888ba93a7 0x18525d7c5b70c91 0x25ba5d8c5b50906) (w 0xc5c43f496f8a0a 0x2ed63348b969767 0x2cca5d9c6771765 0x18dc4f04b3389a2)) (q (w 0x27a631b89e893c3 0x24da4c9c6791325 0x18bc5ba49378c72 0x218631a886096eb) (w 0x22a59dc6751675 0x3da044c0890012 0x2272045c0f30016 0xfdc55040f38c66)))) (q (q (q (w 0x22762048a7281ef 0xfba539c18b10bd 0x22fa550c4ed09e6 0x3844f24bb78ad6) (w 0x274c3bc49e582f6 0x22c23bcc7a711b2 0x8d417280c70d3e 0xb140eb82b9056a)) (q (w 0x6ac31d82a51176 0x85c15a48b182f6 0x6ac15288b103ae 0x22c400f82b89163) (w 0xae2458c1d9054a 0x19c0ec49d38326 0x5ec58041ad835a 0x2ee6335865e9603))) (q (q (w 0xb12596c66f1659 0x107c3244bbb8356 0x12b45bf8aa0883f 0x12ea5bfc17b11b2) (w 0x18e41d2849f01fe 0x159424484d2977b 0x23c42c24bbf8ac6 0x160a478c239046a)) (q (w 0x2f0e2b58bc1874a 0x2ce2533c81514cd 0x10c0da4bc58cda 0x2f2607f84b8978f) (w 0x15d25e5c4eb0a9d 0x188c1c38bcd8b5a 0x148428d8806979f 0x18ac31887b897a3)))))) (q (q (q (q (q (w 0x18bc31887ac97a7 0x14b419d889e97ab 0x16a449f489f8226 0x2694391493f8b2a) (w 0x2f5e233846d0fd2 0x15e42ba821f0b61 0x6438d4bd98c46 0x2f6e3978015001e)) (q (w 0x133a5d2cba50ac5 0x8fc2fc4bdd8a6e 0x18645884bdf8466 0x6fc4b646198c3e) (w 0x3ac39f4b1185b6 0x128627084a097c3 0x2f8e02c805d0991 0x15dc20785af10dd))) (q (q (w 0x250a5f2c17b0af2 0x1fc56149438772 0x148c327407f8012 0x149425c4ac38c7e) (w 0x5243284be7820a 0xec637283b097d3 0x48c02280e90d1a 0x21340bd89c9024e)) (q (w 0x20d25f5c105092e 0x10242a54bed854e 0x5ec1634bef8a9a 0x253e0bd894e858f) (w 0x268a3e7c17b0f9d 0x5ec33f49a382f6 0x1e0bd80068cff 0x22ba341c17b0d05)))) (q (q (q (w 0x5ec34648af82f6 0x1a160bd86848d1b 0x1b02345c17b0d15 0x5ec36146c182f6) (w 0x1af60bd86bc8d87 0x1ae2344c17b0d11 0x5ec0ff46b982f6 0x28c60bd8a3083ff)) (q (w 0x21ba547c17b151d 0x5ec543486f82f6 0x27660bd89d8950f 0x292a4fdc17b13f5) (w 0x5ec06c4a4b82f6 0x3c60bd80f081b3 0x286a50ec17b1439 0x5ec4d34a1b82f6))) (q (q (w 0x2b7e0bd8ade934f 0xd25bcc17b16f1 0x186c482403582f6 0x24161c3857482f7) (w 0x2fc62e385cb1039 0x2fce34586b502f1 0x2e9c5fac6e70df5 0x2fde34586c0974f)) (q (w 0x2fe606380c902c5 0xe9c2e886850e1d 0xe9e0db88b70866 0x9b6238826d10dd) (w 0x2fee3ff818b0efd 0x88e11482230c1d 0x1a4603d867f0d21 0x2ff615c89d30316))))) (q (q (q (q (w 0x840cb868b0d5d 0x3ac47e8bfd03a6 0x1b043508a3897fb 0x6d2350c68b0d0a) (w 0x17e251cc6bd0d66 0x146432a4bff88ce 0x3c00a87169803 0x182a601c80d0032)) (q (w 0xfba602c5b508fe 0x5a41bc4c078d1a 0xb1431285849813 0x2c362d58b0c9817) (w 0x107a606c1170995 0x62c15c441f883a 0x2e8e5d18af6981f 0x30460fb803103e1))) (q (q (w 0x304e315862d103d 0x3ac60ac0e30e85 0x8ac1138378982f 0x306608281228457) (w 0xad260dc1010d09 0x14443754c1d831e 0x22243334c1f8a2e 0x308e1c28c069843)) (q (w 0x14243a680ed095d 0xe242d3864909d6 0x1652612c36106d2 0x212c4014c27837e) (w 0x30a62d4859b149e 0x1e1c615c18b0d0d 0x13ac3244c299852 0xda42d38c29185b)))) (q (q (q (w 0xd8461287e901d6 0x16a4244860a984b 0x68c2ca4c2f8b4e 0x309661288149863) (w 0x2314619c1a30b19 0x16a412c8a670b4a 0x1e1c20083fd07ee 0x1dc4f58a66986b)) (q (w 0x30d414d8bdb08d2 0xfdc1fe8c030f0e 0x2dfa61ac7e90802 0x1b421985ad115e) (w 0x23cc5ff85fb00ca 0x20541c4846907a6 0xa5414b8bdb1042 0xff46018259186a))) (q (q (w 0x1963f4840107ee 0x2052036c5a71859 0x194075806d1852 0x1961b08369184a) (w 0x2dfe397829b1041 0x2052032c0650fed 0x68c0eb8c258316 0x162a614c5a90b1a)) (q (w 0x30b62d4858d00ba 0x1fa261ac50f1561 0x1e7a61bc1db00f2 0x18c459e406580ca) (w 0x30ee0d582c09873 0x30ea61ec1ab03b5 0x4a261dc62d054a 0x30ac5334c3f80ea))))))) (q (q (q (q (q (q (w 0xff41fb864909d6 0xafa620c5a70802 0x1ed2621c1ab0206 0x208c1a28c45935a) (w 0x31262908c02988f 0x20842b9897b188d 0x1a1c3c38297095e 0x299c3cf80eb1882)) (q (w 0x96432484eb0fee 0x10041b083690b4e 0x19440d83f707fa 0xd86075812480cb) (w 0x11ba1b4c5210a8d 0x1464294840b1422 0x25ec43085f91586 0x1982205c62d0b82))) (q (q (w 0x19433045298b52 0x2872623c66d0b52 0x3ac6204c4b81b6 0x1e7a620c7f70f3e) (w 0x313e0ee8c4d8316 0x3cc2fc839f15fd 0xa6c41085a10b82 0x1cc03c872f0fd2)) (q (w 0x2edc1c181dd00c2 0x15f412c879f0316 0x205462388230f0e 0x31460d588c495ff) (w 0x21de40180eb10ed 0xf9c26883830fee 0x2054079839f07d6 0x11b4235880d0fd2)))) (q (q (q (w 0x314e2e085f9089e 0x1e7c62986611045 0x9641b881eb03d2 0xa545ed80650b52) (w 0x20841fb840107fa 0x1d320f4caff052e 0x199a629c2b701c6 0x116c437453f8a7e)) (q (w 0x18fc11d85ad0b5e 0x19544bd85f90c82 0xfdc533894d0c9e 0x1704319840107fa) (w 0xff414a8bdb04b2 0xa5c41083f70802 0x116e623882315fe 0x1b7c5bc8849075d))) (q (q (w 0x11ac16986bf0f6a 0x68c02785ad0b5e 0x25344bd85f90862 0x1fdc0758b2501e6) (w 0x96422d879f14ce 0xff414a8bdb00ca 0x18cc0f483f70802 0x2bfc14b88210b82)) (q (w 0x15a20f4cc471046 0x18bc44f445b82de 0x12d424b87f6913f 0x311e2b3850f15ff) (w 0x1cba62ac5a90b15 0xf443c38075052a 0xe7c2c54c5794ba 0x30cc4984c5998ae))))) (q (q (q (q (w 0x1cbc14a8c338f0e 0x113c305882108d6 0x206c2d3825918ae 0xe7c3f485a903d2) (w 0x6fc498878698b7 0x31762d4858d0346 0x2dd60858b750fed 0x6fc3c38c290f3d)) (q (w 0x200c5ba87b50b1a 0x9641cf8c5b149e 0x162c0f4881b0b52 0x2dd62d481e91036) (w 0x16543da81a30d01 0x7a440d86611046 0xec2614c5a900ca 0x11a45bf43b18d1a))) (q (q (w 0x1fa4107876d17ae 0x1cbc14a85a496ff 0x1fa462b882108d6 0xe243fb4bd796ea) (w 0x1e1c53388e118b7 0x10043f48bd7052e 0x200a5ebc3f707fa 0xe7c5eb83b9113e)) (q (w 0x7a440d86611046 0x30a43da85a900ca 0x1fa45bf8c5697af 0x16a42ca839f0772) (w 0x1e7a614c1e91036 0xe7c4854c5f918a 0x317a485c59505b2 0x1e1c533890b0346)))) (q (q (q (w 0xff41fb82590b36 0x198441185190802 0x16a403281e91036 0x1e1c0d189309217) (w 0x1cbc1cf82950b2a 0x1fa45bf8aaf18ae 0x208c12c85191216 0x1940f4881b0cc2)) (q (w 0x317c533490b8b52 0x68c0f0878716ff 0x242c5468c2918bf 0x10041fe83f704b2) (w 0xfdc12c8c5e9217 0x200a614c40107fa 0xee41ee83d9188e 0x5bc2d2862b073e))) (q (q (w 0x203410582070542 0x208c61485951216 0x1940f4881b0cc2 0x252c62742a18b52) (w 0xa8414d859714ce 0x7a440d82590f0e 0x2dd41fb83fd0802 0x11ac62b42a197ae)) (q (w 0x2f6c410890b8fd2 0xa8414a82970b36 0x2dd46148595073e 0x16a41fb83fd0802) (w 0x2f6a150c1e91036 0xfdc14a859b1216 0x7a440d840107fa 0x1941b882d29217)))))) (q (q (q (q (q (w 0x100412c8c5f0542 0x299a032c3f707fa 0xff41fb8401189a 0x1fdc477879e86e3) (w 0x1e1c03287b506e2 0x7844ae890a80cb 0x16a4303882100ca 0x1960f4881b0542)) (q (w 0x2f6c410846b18b1 0x1942d48295052e 0xff420081e91036 0x16a412c8c3307ee) (w 0xa8603281e91036 0x206c2d480650b19 0x68c5bf437183d2 0x100412c878706e2))) (q (q (w 0x245a1b8c3f707fa 0x6fc1cf87b50216 0x18bc2c6858b0346 0x242e2d48a4f1006) (w 0x19415087e906e2 0xa7a032c1e91036 0x82c10385970b36 0x2e2441141e980ca)) (q (w 0x169c247860b0cde 0xa743e4829f0b52 0xa86105820700ca 0x200c1dc8c5d0fd1) (w 0x30b40e282590542 0x31542d4858d0416 0xa8645784a8838b 0x22b21b8c3b9186d)))) (q (q (q (w 0x1943e48b7584b2 0x2bfa5ebc82316ff 0x2bfe1cf862f0a36 0x68c57f83711005) (w 0x7144068c550b1a 0x7163c382590b52 0x1e440a8259189d 0x7140f487e90f0e)) (q (w 0xdc62158c06838b 0x2bfe03288eb0f91 0xb02614c5a91315 0x275442642c182f6) (w 0x23cc3fb484d8216 0x2dfc5b1882293ab 0x1943e482590b52 0x1ac410d86b896c7))) (q (q (w 0x187431f817917ca 0x219402585c70b92 0x195c5ab8a450caa 0x15f412c83290582) (w 0x18c45b1850f0396 0x1f242cc8821102a 0x277232bc1c500ca 0x2d5e03287c904b2)) (q (w 0x30a40f5824105a1 0xf045ab87b5037e 0x71403287c904b2 0x16a46134b5796c6) (w 0x24fc32b882296c7 0x1db42d482070b1e 0x7145b187b5041e 0x83c0f0858a841f))))) (q (q (q (q (w 0x242a107c1c50b52 0x7141078b5703d2 0x7a61808c1c838b 0x102a107c2591101) (w 0x18745e085830966 0x20842e088290caa 0x18b412c872f0532 0x1ed2205c1c51036)) (q (w 0x3ac4d044b3864e 0x18242fd88208caf 0x22ba3b6c259089e 0x24fe0918a3314aa) (w 0x20325abc2b3095d 0x15ac31684d1127e 0x206a49fc1c51036 0x25325e0c1c51466))) (q (q (w 0x22bc50985c50362 0x20a20d8c49910de 0x208c4108689065a 0x13ec33586750dee) (w 0x19240d88bc1101a 0x187c24c84eb0826 0xacc0c984ad095e 0x18b42d385790aea)) (q (w 0xbe40e2881b0ad6 0x1fdc17d83010606 0xfb20d8c0650f92 0x19d4151848b010e) (w 0x81c28484d10c92 0x1bde03285a70416 0x35c5f284ed0d0d 0x15cc0ab85c30b8a)))) (q (q (q (w 0x1db405c80b70bf2 0xa8c04383ed089e 0x96410582071042 0x71440d856b00ca) (w 0x2de1c487e90706 0x27441cf894f0b05 0x19a4304882307c6 0x18b42d38649016e)) (q (w 0xe0c0e2881b0ad6 0x2de1c487e9071e 0x169c2d488dd0c15 0x151c0798c348173) (w 0xfb41f4844f073e 0x2e441082a3010e 0x81c05b84eb0c86 0x1940e2881b0416))) (q (q (w 0x2de1c487e90706 0x13b43da832510dd 0x3e4255831d05b2 0x48c49f835d1466) (w 0x1bdc40680b701d6 0xe241c8838f0fd2 0x1d343fb81b10706 0xbe4181830105f6)) (q (w 0x1943e4862d04b2 0x71440d88150ad6 0x16a429b8666816f 0x1826197882287d3) (w 0x2dc1af46f787d2 0x2de03287c904b2 0x24fe032832f0f91 0x24fc411866b0cc1))))))))) (q (q (q (q (q (q (q (q (w 0x102a5e0c5a9063a 0x19d441182a30152 0x1d3428486490cd6 0x2f041ab82f90606) (w 0x9642d3820b040e 0x208a205c0650f92 0x2bfc18e893f0a7e 0x16a405b88030816)) (q (w 0x2de3cf840107fa 0x102e10d82210aed 0x4f229fc9dd0f69 0x2daa01bc0370072) (w 0xc0436140398b52 0xaa44d1413d85f6 0x1a14554493f854e 0x2d7602d8b5c9347))) (q (q (w 0xb625b5c389176d 0x49c5e0c31d01f2 0x1e1c12c807906ba 0x307603287c9016e) (w 0x1f24616c2590481 0x307429f4c3380ca 0x14fe03287c904b2 0x4561d6811512a1)) (q (w 0x1fa424686690c15 0x208c2d385a90a7e 0x2dc14e829f16fe 0x2de105820700ca) (w 0x14fe2d48c330cc1 0xa7c0f5897d15fd 0x14fc30382070416 0x1f242598065016e)))) (q (q (q (w 0x1af205bc06515fe 0x181e0ca84b38d5a 0x7724a8c5a91509 0x2dc5eb497d80f2) (w 0x14c0ef81c6816f 0x2f8c16781c880a7 0xa7c337853e83bf 0xa7403f81c68a7f)) (q (w 0x81c4c0839f0fb2 0x68c40d806507ee 0x82c0e280b700a6 0x1741e1407f8912) (w 0x1d446984c880bb 0xe6c2688876853b 0x1f663fb83f70706 0x1d3428486750c91))) (q (q (w 0x169c1af87d105f2 0x1e7c03287c904b2 0x20544a685c11042 0x206c05b81a30c5a) (w 0x7841f54877838a 0x1fc151829f0916 0x82c0298065040e 0x71440d8981073e)) (q (w 0xfa203fc0b70346 0x208c12c84d30482 0xa7e03287c910ee 0x82c10381e10a7d) (w 0x19443b8823016e 0x14fe3378c2e87d7 0x122c1f387d90f3d 0xe7c1f5853f0546))))) (q (q (q (q (w 0x81c14f88151302 0x82c05b80530346 0x21dc41181c51036 0x25c2103c065101a) (w 0x200c29b83e903be 0x26043f4805d074a 0x68c1fe820b00fe 0x208c0e2881b016e)) (q (w 0x2054103880d10ee 0x6c60d8881480ff 0x1db4410806d0171 0x113c03f82590bf6) (w 0x77e2e2886e8173 0x13b42a742079426 0xf9c22780b9040e 0xbec0d88383071e))) (q (q (w 0x82c02982f90816 0x2534219856b0fee 0x1fc4c0839f0c5a 0x206c40a80650f92) (w 0xd7c05b81a3038a 0x14e03287c904b2 0x1fa41c481b106bd 0x1f243fb825900a6)) (q (w 0x1e1c0f0881500ca 0x2dc0d18259118a 0xd7a029c79f102a 0x62c51740658566) (w 0x2de11d886e80ff 0x21ba05cc68b0d69 0x312a0d8c5af0b5a 0x15c1e141c581d6)))) (q (q (q (w 0x1e44ed87b480af 0x19843c387e9068a 0x19c430687dd0b2e 0x78602985a70b52) (w 0x81e17c831718a5 0xdf432481690a19 0x14c2d3840107ee 0x48c1a2891e8417)) (q (w 0x1d3415280e30f6a 0x124c1058317040e 0x82e3cf83fd07ee 0x3ac14fc3890959) (w 0x200c3fb84970547 0x3ac58f43e98072 0x81c32484eb0fee 0x82c16d87b5054a))) (q (q (w 0x1fa42d3879f07d2 0x1844306859d102a 0x19c402985a70b52 0x82e2d48908840f) (w 0x14a41f4c31d1885 0x82c3da82070f0e 0x7860f0881b0ce2 0x39c103c0db15bd)) (q (w 0x1464264880287d7 0x49c2a680f90a1e 0x12343c3872f00e6 0x18342ce83d907be) (w 0x169c2d48611089e 0x230440643d980a6 0x18440f08823089e 0x1f2402985a70b52)))))) (q (q (q (q (q (w 0x1d44ed41e19042 0x1fa462d881487bf 0x169c2d486110912 0x3ac094440180a6) (w 0x1d420083d28a7f 0x122424787e90e5e 0x16a4308844f03c2 0x78641080530b4e)) (q (w 0x217c15b821b0d79 0xa94038811f134e 0x1db607e81228803 0x1f662bc8aed0ae9) (w 0x12aa3eec0db180d 0x21de1c2838b115e 0x782469c06f1231 0x78641087c90cee))) (q (q (w 0x2682484c1a315dd 0x7724b8c0eb0712 0x11ca542c18704ce 0xe442bc44739422) (w 0x3343424a11831a 0x3ac47e86eb0246 0x1fdc066ca2d13a2 0x2edc51781ad081e)) (q (w 0x15ac519879f0316 0x183c2cb88151036 0x1e1c02985a70b52 0x1fa433488230c56) (w 0x2bb64108675101a 0x124012841501b1 0x2c405981db0252 0x136428e827100e6)))) (q (q (q (w 0x12342a7854d0e5e 0x208c3c38aed089e 0x19d440681e10cd2 0x153a012c7e91042) (w 0x12622e83d3081a 0x941e2857d0b45 0x1a14025891a8b47 0x2aa45098a170f3e)) (q (w 0x31c03c85130a3a 0x2a1c5444a17902a 0xb1c31f86e9151e 0x285c522854d08a2) (w 0x18ac2d18815150a 0x4a409386691046 0x943c380790092 0x208433a880d03c2))) (q (q (w 0x13401489a28b47 0x113c52e83d30a9a 0x31c02485a30c1e 0x9403c81270252) (w 0x19a433a8823101a 0x208402985a70b52 0x5044ec40258f0e 0xb9410d832d0566)) (q (w 0xd7409481dd0166 0x3102059c27106be 0x2cc41189511172 0x123c397894b04e2) (w 0x78422787870912 0x169c2d480250c22 0x1fa2059c82100a6 0x1fdc4f68ab107b2))))) (q (q (q (q (w 0x20342a6850f102a 0x94308844f0166 0x14c2d385a90f0e 0x3ac3cf40259042) (w 0x50609487f70167 0x15ac1ca84ad0fed 0xebc06780fd16f6 0x1b6437086850246)) (q (w 0x18ac55480d90d66 0xf6628c851d09b2 0x18c1ec84f30fed 0x293c40d814100d6) (w 0x153439785191006 0x183c227848d0a9e 0x169c2d487e90b3a 0x15e20a0c1cb00a6))) (q (q (w 0x31c342838d004e 0x15ac093812914aa 0xe2406e84ac818f 0x1a434287f7115e) (w 0xf6655480c700e2 0x11741c38a4d0a9d 0x168e4e887f6870f 0x2dec45cc9a70245)) (q (w 0x1c403483c901b2 0x1ba437586b5018e 0xf642a6854b0b46 0x18ac2b58a33070e) (w 0x1a434186c6818f 0x85c1e8827d00e2 0xd644e3839f13d2 0xca462a80a906ba)))) (q (q (q (w 0x183c3da844f0926 0x31c40d85991852 0x16a40a083c5102a 0x14c2d383fd07ee) (w 0x19a4411862b0396 0x5064108675101a 0x1cbc03a8c5b07a5 0x208a1ecc44f091e)) (q (w 0x2034063854d1372 0x1fa440d881507b2 0x18442ce8599089e 0x940e581410c1a) (w 0x169c2d4882103c2 0xc8c53a402580a6 0x944df878680a7 0x38c61282ba818f))) (q (q (w 0x310417c83170e9a 0x1af20a0c6790f3e 0x27ec37541e193f6 0xfde03c83d287b3) (w 0x1f22249c48b0ac1 0x20343c380c70282 0x168e36189b0818f 0x27442a6845707b1)) (q (w 0x75a397c0250b5a 0x332410c1dd0086 0x3ac0c5812900ce 0x16b4397851d0f3e) (w 0x1a12066c815004a 0x31a397c6bd0352 0x3363fb8787019a 0x17dc2e389d107b1))))))) (q (q (q (q (q (q (w 0x252e01285fb08c6 0x193c31f864110dd 0x18ac23184570be2 0x252c135825f0a9a) (w 0x3343fb8521004a 0xd5a063c787018e 0x1f2418e80cd84e6 0x310417c81410a52)) (q (w 0x208c3c380250cd6 0x4144164141818e 0x5060a0880c8a53 0xc0446284ed016d) (w 0xb9440a879f0fee 0x15341af8bef08ae 0x940a087870a96 0x2dc57b87c8816f))) (q (q (w 0xc7406388230b52 0x5063188b40816f 0x19b43cf820b0f6a 0x1a32416c0c71046) (w 0x1a124a5c0ff0212 0x20b43e449a380de 0x199a05bc0b706ba 0x31c41185a9063a)) (q (w 0x1e7a4dcc0b70a1e 0x26fe3da86311682 0xd743e48667068a 0x16a405b850f1372) (w 0x2bda05bc0c71046 0x31c41185a9063a 0x1e1c05b82730f92 0x9cc3e4882d004a)))) (q (q (q (w 0x2de0128787016e 0x2542063c3010f3d 0x14a43fb47878cd6 0xc7437b45298c5e) (w 0x20b648f81228def 0x1ed24a8c0b705b6 0x3ac4dcc9510676 0xe4411879f0fee)) (q (w 0xc7437b87c90cf2 0x285e17c86488def 0x5ec25582b709d6 0x1e7c3fb80eb1062) (w 0x1f2433c80391046 0x14a440186f706ba 0x1822547c80d0b4e 0x24143f446098f0e))) (q (q (w 0x21bc614859b102a 0x17042e385ef1036 0x1954522861d0c7e 0x9bc05b862b0ca6) (w 0xe23c3c02504c6 0x12c0bc40398cd6 0x1e1c3da82c10292 0x29142e086b90d62)) (q (w 0x2dc0e586530caa 0x94131826f0c56 0x182601c88230c12 0xe4411831d1371) (w 0x21ba3c3c7f701d6 0xadc2e3840d042e 0x12b4255863f0c82 0x20c4329817b0caa))))) (q (q (q (q (w 0x1fdc0758a0b0f0e 0x18ac30487c90f3e 0x14a440180391046 0x14a64068025151e) (w 0x242a304c8990785 0x9bc1ab47878b36 0x1e1c57c87e8920b 0x242e0128529016e)) (q (w 0x26c42fc82190be9 0x13c51c81b50d6e 0x19042c285830476 0x24ec2e0861d0c7e) (w 0x72c315890b1036 0x9429482bd016e 0x9bc063835e9373 0x21bc4db87f6951f))) (q (q (w 0x115c1958321151e 0x2bdc3e4854d17de 0x942d489b91046 0x21ba4dcc31d0a52) (w 0x16a457b4ab189e6 0x2bb419d882295db 0x26e43da83270f92 0x19b410549b9863a)) (q (w 0x225c485881a8417 0x1fa2485c9b9004a 0x1e1c1cf881511ea 0x1e1e01280b716c6) (w 0x115c43782fb0f3d 0xd64137826309da 0xd742a5854d17de 0x1fdc4dc8529004a)))) (q (q (q (w 0x82c48588228a53 0x26e44df85290f92 0x23d61528c388a53 0x208a485c5a91771) (w 0x14a4287890b0a5a 0x117c374490b901a 0xe7c3f489d50856 0x132c267881509a2)) (q (w 0x98c3cf82fb0d82 0x1bdc1ac835d018e 0x14a4592850f004a 0x31e059812301f2) (w 0x158c26783d70785 0xd8c43888990aca 0x143c2d383fd0c92 0x2dc16d86790a52))) (q (q (w 0x51c20888ae816f 0x12bc343874d0056 0x2dc27585090956 0x1e7c4a8852f02b2) (w 0x3e402080c70f92 0x2cc29481230252 0x242c40180391046 0x10045fe4039901a)) (q (w 0x2cc01c8c44816f 0x2fb436040398fee 0x17e455382f904c6 0x1514279806d151e) (w 0x17ac325867d0a52 0x1b62a18351004a 0x1a1c231802b115d 0x1b42a784ab095e)))))) (q (q (q (q (q (w 0x1e1c40d851d0b82 0x48c09480410a52 0x1b6012879f01d6 0x21ba059c4f30a9d) (w 0x147c18082fb04c6 0x2c9418e835906ba 0x1e7c41180eb0cce 0x14a428785a900da)) (q (w 0x2da036c025133a 0x20ac17d81290096 0x1e7c07582a51176 0x271c1378263125a) (w 0x18c4193835906ba 0x96012806d0f6a 0x14a410585211045 0x1e7a012c0250f92))) (q (q (w 0xe401287b511fe 0x1140218916804b 0x943fb40398216 0x158c24584d2804b) (w 0x13c346406d8aca 0x31e35c86b0816f 0xf320a3c4090bf5 0x5e20acc42b0862)) (q (w 0xc8c36040c7818e 0x2640ab4179865a 0x19e42848b388417 0x1006247861087fb) (w 0x24ec208c61d0b09 0x10b443745298b82 0x44c42287d28b4f 0x6cc08a45a98a36)))) (q (q (q (w 0x8ec1218584822b 0x22ec0e682b48cfb 0x22fa1abc2a506ae 0x1bde0c583890e42) (w 0x22c23a6c2210bf5 0x215a3c3c18b0ad6 0x189c463479f8712 0x182426747b5966a)) (q (w 0x1f2607786848c13 0x1f4e37481870d81 0x1fa621b842b0bf1 0x198a3fbc02b03b9) (w 0xeb425d48038cd6 0x12a2406c94b0d1a 0x18a240ac38f149a 0x1bec27d44dd89ba))) (q (q (w 0x1a5c03d46fb8dce 0x208e03388d09037 0x2116550889d0a9d 0x7640ee82330371) (w 0x48c4a58aa090af 0x22c624b84ab0a2e 0x19c25d804f03b1 0x2efc5d048bf8212)) (q (w 0x242e0b686790a12 0x153a48bc62f1585 0x8c0944951880e 0x22c624b84ad1162) (w 0xaea4dcc2770bf5 0x27560c589bf8606 0x7fe18481ff0d99 0x242a366c067024d))))) (q (q (q (q (w 0x63c15d490b862e 0x3ac60c4a8f8602 0x2bb63378bbe9587 0x2bfe2cb848907c5) (w 0x1af22bfc57f0c51 0x8c3fb4b3996da 0x14a44bc88968fef 0x2dfe3468aa096c7)) (q (w 0x8425ebc1c30b21 0xb5c19f83430302 0x215a5f1c02505aa 0x10cc2fa4bfd8d62) (w 0xc0415d4c1d8852 0x19044fa4c25830a 0x30a610c81dc93eb 0x1cfc15d82210b61))) (q (q (w 0x172432a4c2f8316 0x1de61c487789867 0x62c152818502ed 0x1904172865282ef) (w 0x1cec18b87a4986b 0x2e041a2875a986f 0x222261cc0250cc2 0x310601283450eb6)) (q (w 0x97e135825f0d79 0xb62621c4130b65 0xcac35e4c459882 0x99c4ef4c478642) (w 0x12b42068b0093bf 0xc5c1bc4c4b8956 0x3bc0c4885e989b 0x19ac334880e989f)))) (q (q (q (w 0x19d433b87c298a7 0x315e342870498ab 0x136437d8413028d 0xd144f841478fd2) (w 0x316e3d887c518b3 0xb4a62ec6791021 0x19ac3e14c5f8302 0x31743e64c618cda)) (q (w 0xc1c15d4c5d98c2 0x19d43d04c61830a 0x288c3c74c638f32 0x1eda632c7a30f1a) (w 0x3192633c7af0cea 0x31963d1878f0cda 0x2712634c5e31771 0x50c1ac410f821e))) (q (q (w 0xd0601283408287 0x20f2108c0250421 0x94188483d804a 0xc36012830c8623) (w 0x22224aac02512a9 0x944c24889804a 0x25fe012897e930b 0x3a43dc02510f5)) (q (w 0x944b5400f804a 0x24e6012893892d7 0x524d2c0251349 0x9400c4015804a) (w 0x27160128a988033 0x2a6a54cc0251559 0x944b24a9b804a 0xdbe012836e92cb)))))))) (q (q (q (q (q (q (q (w 0x2a5253ec02514f9 0x944c94a95804a 0x2ab60128b809327 0x3082433c02510cd) (w 0x945d14b81804a 0x2e8e0078718804b 0x2e82610c3250d81 0x643884c6b862e)) (q (w 0x5438a4c6d801e 0xfba637c00f0032 0x12a406e838f101a 0x18bc24b8af10956) (w 0x203624b88d917d6 0x1e8a5f5cb0f0f1d 0x19cc3314c71961e 0x3ac3c68799068a))) (q (q (w 0x6400a8ba298e7 0x31d62588bd09747 0x31cc29585251019 0x125c28d84ab0a1e) (w 0x3944858750901b 0x31d4408884b01ae 0x203628784b1101a 0x12ac639c0eb0f35)) (q (w 0x15b2406c80d092e 0x219a63ac00f0032 0xdde1be8377067e 0xc3c4c288671321) (w 0x125c5f5430f86ee 0x17fc5d0437d901a 0x20362b286491772 0x8424c8c0eb0f19)))) (q (q (q (w 0x2dea4bfc97f1722 0x2dc25d4b918d3e 0xc9c0898913021e 0x2de295852507de) (w 0x43e17d83010d81 0x17ea25dc0eb0f31 0x3ac3d0446f88de 0x125c1c780b68a4b)) (q (w 0x12a463980290c5e 0x125c1be84ab1322 0x244e2df8664816f 0x14245f5c3110c91) (w 0x4142db812311b6 0x1e643ab87a11112 0x2c3c63bc34b18a6 0x2c3e24b8c530cc6))) (q (q (w 0x24b4406816b0e3d 0x19ac28487570622 0xc741a580eb18f3 0x236c25d866b0cc6) (w 0x212e587884b01ae 0x21fc32485031805 0x22242ee83110b6e 0x314c3b3880f0e8e)) (q (w 0x146c4254b0f8696 0x31c405b837d0a1e 0xe406c40b7892e 0x7da1bec0e9024e) (w 0x22c2425c2990b3a 0x136431784f306fa 0xdf642784310216 0x2b4431288150f35))))) (q (q (q (q (w 0x236c37d816d0f1e 0x18bc24b884101ca 0x1e64427843109b2 0x51a40ac0b706fa) (w 0xdf413b884101ca 0x203420689ca828f 0x13ac09f83170df6 0x236c42048b18cd6)) (q (w 0x1c7c0a3878f1162 0x15943d084d30916 0x19ac40a8aed0ac6 0x213c218837d0f32) (w 0x13ac28784970962 0x203205bc0b709b2 0x49a0a3c66b0622 0x31e446d437d80c6))) (q (q (w 0xc7463b8c1901ae 0x1e6433586630696 0x2dc3c6851b18ca 0xc8443740b78a1e) (w 0xa0414682108697 0x20560828b26892f 0x2dea05bcac3016d 0x2b0c3d148418ad6)) (q (w 0xa244bf40b7816e 0x213e1a2837504fe 0x279a458c4430cbd 0x16dc41e497f8a06) (w 0x5400d483d8cd2 0x22ea4e5c00f0032 0x60c2bb4ac3863a 0x314e515835a95db)))) (q (q (q (w 0x31c6244859d0c25 0x51a05bc0b70f75 0x31d20a3c50918d2 0x546364c75802a) (w 0x31de19f821098db 0xd7263cc4f50ea1 0x2da63dc32504c6 0x60c5c940b78a5a)) (q (w 0x1c542cd88588a5b 0x31f60df82d29727 0x7ba05bc0b70f75 0xd0c63b47bb80c2) (w 0x308e1c58c2298ef 0x31fe06e80e90d19 0xd7a5c9cb930dd9 0x320e10d8c81842a))) (q (q (w 0x1942642ca551081 0x102c1ad4c878b92 0x19d423c856486b7 0x322e2e485f69913) (w 0x65a646c4770bd1 0xf32647c2b70436 0x2a641bc4c918812 0x255413f830c9927)) (q (w 0x3943a8427f86ee 0x32561cf885886ef 0x212a64bc40d0df5 0x123c2b4484b810e) (w 0x5a41b94c998cea 0x327613785fa9937 0x16c2524ca490585 0x8542fb4c9f8e12)))))) (q (q (q (q (q (w 0x17140d785849943 0x140428380189947 0x329e30e8be4994b 0x32a639c83170f1d) (w 0xc42655c04317e5 0x5b413f4cad84a6 0x32be2f08bb884ff 0x49c658c0750e3d)) (q (w 0x2e8a65ac16b1967 0x322a65bc4ff0a0a 0x1a40924c8b84c6 0x32ee01589a09973) (w 0x12b2123c2470391 0x1a1462345718ae2 0x32fe2418568997b 0x9fa660c47f0c29))) (q (q (w 0x2dbc58d427f85b6 0x5fc0c081f096df 0xeb41d58c069987 0x312c01584ac998b) (w 0xc040cb4cc78572 0x1a4a664c2b70572 0x325c25546ab8d56 0xc7c6104c97895a)) (q (w 0x332e19788969843 0x7fa666c0210575 0x33461728ccf8436 0xa5c2db8c7706e9) (w 0xb6c4274cd385b6 0x335622f86fa909f 0x5da4bfc50b12fd 0x3e45b141778312)))) (q (q (q (w 0x198a25cc6350972 0x97a5b1c661088e 0x215e42b81dd0d66 0x1f3a66bc4ff18e9) (w 0x1d5439f47cf98c2 0x115c06c4cd98576 0x33761ce83e699b7 0x222266fc5b70681)) (q (w 0x184a670cbb50b6e 0x171c6534ce38bb2 0x27d432a86530b92 0x2ed466f860c994f) (w 0x7da66fca9b0bae 0x2bda446c88d10ce 0x241c3a44ce58bc6 0x33a612585e499cf))) (q (q (w 0x261418a834119c9 0x33ae1548c4a99cb 0x6400780150dd9 0x33be11887ce99db) (w 0x33c627f850513cd 0x842671c47719c5 0x4cc2744cf38b6e 0xede2ec83b699eb)) (q (w 0xc4418c85df1559 0x33e62768a1299ef 0xc4266bc95719ad 0x33ee18c8aad0bc6) (w 0x43a2f2c5e50cc1 0x2e40dc4cfd8d16 0x3406153886e99ff 0xc6a2f2cb630bc9))))) (q (q (q (q (w 0x16ec324431b85e2 0x17e2681c3110422 0x98c0874d058c9a 0xcac5b68c469a0f) (w 0x77e2e181de96db 0x2db6180804316d9 0x133a4a1c4d11285 0x10345254d098a76)) (q (w 0x29e63358a789497 0x2d625d8c6751761 0x165c1db4b598c6e 0x286e10c8a1a876f) (w 0x2f0a5f3c49d17cd 0x18ec6514bc38c72 0xc3e16d830e9947 0x235266fc67119bd))) (q (q (w 0x19a467b4d0b8a42 0x213631e884c99ef 0x452160c6370581 0x80c41e41158c7a) (w 0x334e33b8cd2907b 0x23c2294c6330a51 0x18f401c48f1835e 0x18f6284880c8073)) (q (w 0x2fa2406c66d109d 0x18ec478484f8c56 0x18f6335863c91e3 0xae25f4c2210bed) (w 0x39439b4d0d8312 0x3446076873a9a1f 0x1d22689c0ed0e95 0x6c42ba4d1581da)))) (q (q (q (w 0x34662dd800e9a2f 0x346e13782630d85 0x2c0268ec32f0ca9 0xc7432a4b01880e) (w 0x60454087709a3f 0x348644482d29503 0xbec50d4d23837e 0x33660c58cd89a4b)) (q (w 0xd2693c2a90571 0x34a654782bb0326 0xd72695c0430371 0x229613988a516da) (w 0x26c25b6c34516c5 0xec445b849d0d1a 0x34b628c854d08ae 0x205a697c2fb150d))) (q (q (w 0xae2698c7a10e7e 0x2a2242bc857054e 0x19a44084d3384b6 0x341c1ae4d358cea) (w 0x34de0bc8d0786b2 0x2dc269cc5ab0e7d 0x17ea69dc4ff0a0a 0x68269ec21f042a)) (q (w 0x34fe0f88c110452 0x1852124c2490421 0xd626a0c29719a6 0x5e26a1c1231782) (w 0x286c2bb4d4584de 0x350e1818d429a8f 0x21626a4c5090e85 0x43c69448598702))))))) (q (q (q (q (q (q (w 0x1eee3dd81249a53 0xbf617e83050d81 0xc161ac8d4506bd 0x351617f83070d81) (w 0x352e15d818f0069 0x43a6a6c0230af1 0xc1669b830503f6 0x262269bc26106b9)) (q (w 0x12dc4308d4f873e 0xc0464082ba9aa3 0x354e0b58b2e9903 0x1efa032c06503b9) (w 0x1a2a6aac0b71712 0x1141d84d5780d2 0x47c25b88610866 0x218628c80db01ce))) (q (q (w 0x35425fec68317f9 0x2be26a8c1bf020a 0x4246964d598a32 0x218409380db01ce) (w 0xedc5d048619ab2 0x10945b88ba509a6 0x242c0aa815709ce 0xc5c6a4816d07fa)) (q (w 0xe9c1d84d2d8e86 0x22dc45f82430866 0x1874311864f0ca6 0x16ac3f9818b0aee) (w 0xe9e28c80b70c6a 0x1fe41d38b9b16f9 0x14646a8877d10c2 0x1eac3a18d2d0fe2)))) (q (q (q (w 0x35c2be80b70962 0x306406d80e701c6 0x2dc3f843a79aaa 0x35541d386790763) (w 0x18d443087f88c6b 0x19dc60c857d016e 0xf3a1d3cd55074e 0xe9c3ca4635880e)) (q (w 0x2a1a1d3c89f016e 0x21861af83590646 0x15a4299848516e1 0x1c940b58147174a) (w 0x19ac6a488d100ea 0x1fec3a187f109a6 0x2dc25883c50ec6 0x306407183a701ae))) (q (q (w 0x2b34087835e916f 0x22fe345869104ee 0x1a14543c301188d 0x5ac0364b9b86ba) (w 0x18c25b87250a1e 0xd726a8c4b1008a 0x22fc139835f150e 0x4144688d510d0a)) (q (w 0x19ac6a48d2d0f7e 0x1fec3a187f10ff2 0x35c05b84b1116e 0x36c07380e3074e) (w 0x2cfc3e148b79832 0x2a1e67b887e917f 0x14cc5c28b710f56 0x2cc453c831d0a1e))))) (q (q (q (q (w 0x1fec3a187f1176a 0x2dc45b8d350ec6 0x22de60c80e3074e 0x15345f7804519b5) (w 0x12f45f38441024e 0x1fe431781050a36 0x22dc60c80e7016e 0xba401f86a0916f)) (q (w 0x1efc1ac835d024e 0x58c0b38be70426 0x1eac4448345020a 0x2cc418e850f170a) (w 0x1fec3178669176a 0xe9c05b88b70ec6 0x306406d80e701c6 0xba405b879485d3))) (q (q (w 0x15344e78a3a874f 0x69445d46a197de 0x9dc38e48b78672 0xa944c74a3b84e6) (w 0x336e17c898e970b 0x34b615d82a91439 0x29da69ac18f15bd 0xd040124d518356)) (q (w 0x8141a64d55862a 0x38c094434d8402 0x1fc4054d5980f2 0x35763c088091ab7) (w 0x1a2a6afc5331661 0xe606d80e70072 0x1b026b0c07511a1 0x49c192831f0072)))) (q (q (q (w 0x42c42481e90246 0x5b46354039854a 0x336406b80e30e9e 0xc744894849902e) (w 0x244e085884d126e 0x282635c4750abd 0xb6c51e469d8d3a 0x32be29c8cae947b)) (q (w 0x358e14b8d551479 0x42c489850f096d 0x1e1e0d587869227 0x153a6b2c40f0725) (w 0x35a622e8d6789ee 0x28ca6b5c25b06b9 0x165c6714d6d8ad6 0xa1e143821099c7))) (q (q (w 0x35be0ee8d2b03ad 0x16f26b8c34505bd 0x187c25c422b8456 0x70c16944b99276) (w 0x359e2318d668387 0x1e9a5facbf509f9 0x34b60c5898f1a5a 0x26d26b9c06f1295)) (q (w 0x2fbc5fa49b580de 0x35de06b873e9aeb 0x174632782430ba1 0x35e63bb86770f11) (w 0x15342a584ef1361 0x245e2e089169af7 0x2d326bec33d0ca9 0x8fc5724b4d8cee)))))) (q (q (q (q (q (w 0x2b965e189670d7e 0x35fe07380db0d19 0x360604080850dfd 0x353648c81931a99) (w 0x360e01080230af5 0x38c6a14d858d22 0x333666681289a87 0x2236446833f05a5)) (q (w 0x1e826c3c3a511c1 0xc0c1ac48499092 0x4241d684b69b13 0x127e24f8bc89b17) (w 0x12da249c16b0925 0x42c42689370c9a 0x2f2619f82f6909b 0x23964f288e50d15))) (q (q (w 0x9f4362c6890d89 0x22464488ca69b1b 0x14dc653c4d1098d 0x36463388b969b1f) (w 0x12aa6c9c67b168d 0x69439748ab9156 0x10ac31184b4834b 0x19ac55f472f95c2)) (q (w 0xbcc0a581369b2b 0x34401d4d9781a6 0xe04102822d0452 0x16c2de83d507b6) (w 0x34c6cb8649098e 0xf560728c3e81a3 0x132a6ccc9b91009 0x80c6cc8d9b81a2)))) (q (q (q (w 0x52c32485ab0b7a 0x2dc22783f509d2 0x157c24581710912 0x366627f856306a2) (w 0x3446cec20d026d 0x247c59340d181a6 0xd8c1b588ff0f5a 0x351401a436b816e)) (q (w 0x1ac132868b123f 0x2c9c09485fb0082 0x81409b80c504cb 0x16ac2de84e90426) (w 0x1d1440283f50c92 0x1e5c3a2836b0f2e 0x158c3e0816d11b6 0x2dc27f855f089e))) (q (q (w 0x158c06884ca86d7 0x366a068c55f0912 0x2d54068816d0eb6 0x158c1fa8d9906d6) (w 0xdae27f855f0912 0x3440a589f30c91 0x2dc393844f0ac6 0x1cc439687330b82)) (q (w 0x2afc2af84890916 0xdac3938b551286 0xfd41fd84890916 0x34605b84ff0abe) (w 0x26821b5c05b0785 0x14fa4f9c0ed0606 0x1f843cb8d4580ea 0x6041084d998e4e))))) (q (q (q (q (w 0x46c1e1858d1516 0x17fc26584c700b6 0x52c32485b70c06 0x158c1fd8b550266) (w 0x366e27f81310abe 0x5c46cd80b71b31 0x157c24780d10ac6 0xb342c64d9989fe)) (q (w 0x181430185ff06ea 0x46c09b8649067e 0x132c02d80d31b2e 0x157c1fd8b5516ba) (w 0x16e27f856302da 0x1ffc3f0807513d5 0x123c6cc805b0e4e 0x2dc27f855f089e))) (q (q (w 0x3204623460381a2 0x1a434287971b12 0x39409489c900e2 0x2dc3e087e10e8a) (w 0x192410285bc8c0b 0x132c0698d97026e 0x5bc0b5860516aa 0xfec0688603092a)) (q (w 0x13fc2b1855f07ea 0x123c02d817081a3 0x4dc32482050b7a 0xfd426580d31b2e) (w 0x2d5427f855f0ac6 0x5ac6cd849480b7 0x158c1fa83fb00b6 0x1f7a02dc4ff0abe)))) (q (q (q (w 0x5c639287ef1ac2 0x1d0a301c0d10f29 0x180c302c7ef102a 0x13fc2b1817102d6) (w 0x1efa02dc05b01a2 0x20543ca41719152 0x5b40b846038e86 0x1fbc17c87250c06)) (q (w 0x1fe42b18d970996 0x16c245848909d2 0x27ae06884ff0abe 0x205406984cb0fdd) (w 0x198a40ac743026e 0x26e43df4d618482 0x16f4102881502da 0x13a44f586490b56))) (q (q (w 0x122c39287f90f2a 0x113c068805b0912 0x13fc1fa85630abe 0x242c17c817080b7) (w 0x41409180d71742 0x12543fc84d10fde 0x1c9427f83f507f6 0xf42068c05b0aba)) (q (w 0x1d40b8c127156a 0x12245df87df102b 0x16c227855d01a2 0x1a32068c72509fe) (w 0x15761f780fb0202 0x115423081271232 0x134c3ef807502e2 0x1fec54a87aa82e3)))))))))) (q (q (q (q (q (w 0x13443f78b890072 0x1fea01cc76302e2 0x1fe413b88ad1ac2 0x1efc32480390b6e) (w 0x3442b2816d0296 0x1e5402d84d70fe6 0x13fc274872509fe 0x1fec0a38abe8073)) (q (w 0xc5c0a787bf0fae 0x2ea068c76305f2 0x240178147814e 0x804113822d01ea) (w 0x34432485bd1742 0x5ac0368d5316aa 0x4c41fa83fb0072 0x180c3f7403989fe))) (q (q (w 0x1fea068c03900db 0xd6418e832f0cc6 0x52c18187948297 0x252459587aa8297) (w 0x17245f98ac2829f 0x1eac2fa80f301fa 0xde4187844f0ff2 0xa540b78565165e)) (q (w 0x133c3be8725073e 0x10403c807500e2 0x18ac593812901f2 0x16ac3f9814f0ff6) (w 0x1e5407187630c92 0xaec10e8144829f 0x4a40208071006a 0x261411880e3164e)))) (q (q (q (w 0x1efc3ca814f05f2 0x1d0c3b187df0296 0x3442688b550256 0x34602d84ff0072) (w 0x19220a2c0410251 0x2c743cd414b8456 0x365c443414f91c6 0xc3a0b8c363130a)) (q (w 0x1d43b9871f02de 0x1e4c3ab812900f2 0x34c304421d8cf2 0x21c42de8205026e) (w 0xb6c0b8864919a6 0x89e00b8d9c82e3 0xec1ff811914dd 0xbd404d839b033a))) (q (q (w 0x89c1fa8137040a 0x31dc53182108077 0x67648081288137 0x6743918b4f0ef5) (w 0x89c0b880d111b6 0xfd41fd816f02da 0x16c2688b5509fe 0x19220b8c6790a62)) (q (w 0x8b62db819d862a 0x4d426783c30136 0x22401d801101a6 0x22c1fa83fb092a) (w 0x16942c683c28077 0x4dc1bc80110592 0x81418a828f0bce 0x26c1e140898402))))) (q (q (q (w 0x26e1fd8011026a 0x4d609b82f30295 0x130c0448c770136 0x264c4a483f507f6) (w 0x1594187803b165e 0x19e45aa805b09a2 0x4d2044c53109fe 0x22426781170596)) (q (w 0xfd401d8993165e 0x159402d84d116aa 0x19e4187853109fe 0x16dc63b83788077) (w 0x240a340899532 0x269407a802f0686 0x2e7c11585bd0122 0xff40998089092a))) (w 0xfec01d8131062e 0x16c2688b5507ea 0x14c427f86790aca 0x5f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,9408924951217691926690),(22,6789194545579405975685),(23,68010157995607210899816608),(25,8560262142083443769477),(26,18135842856281024290144260),(27,66498963746517840032841861),(28,9445746397715937599572),(36,53331481927688),(41,572022031244599355),(43,1035941177416278159),(45,1153045214564933848),(46,1035941177416278183),(50,2398315446753523048456),(54,14362574932),(63,486445391383273513),(69,1278101),(73,62871706577752443885592712),(89,53332018856013),(91,712789),(92,162179173105668),(95,62870636653085369849487502),(97,77380661380308926490812592),(99,30829748429675369062522886),(102,508942496182009897),(104,1153045214564933716),(108,28110846071295949817298948),(120,25389360799404313821626372),(121,572019281996062790),(123,77077913371520365246292130),(135,1819489987679658030),(138,56630687752199),(144,40133650972689),(152,999920078253432979),(158,1842007985816510510),(160,4161200181),(161,418870503634346005),(162,1543667719),(164,67624126308374),(167,900779304806678548),(169,572022030170832951),(172,52232104517700),(174,6375858184),(184,8302021239698145861793),(187,314454301432251563378183651334),(188,1819524072808636460),(189,69825297104947),(190,224307217989731),(202,10773132750418941878276),(203,10773348923201055662084),(204,10773348927599370608644),(206,1153051261744455853),(207,11275640964),(208,11544076420),(210,17531453724441157293981700),(214,56627600588807),(216,34156176249234388490338350),(218,10846928735012546469894),(219,463922444504809545),(220,10847144912193109417990),(225,1040435979876753543),(226,2804229396313730621446),(227,1035923583082487942),(228,1035927981531652230),(239,34156250045217882449068076),(240,382837857251065897),(244,454899300049502253),(255,2361457992901016780828),(259,2089231806845364757556692634476548),(261,4462635249165255850931743397904516),(263,97315302416439),(264,102266259734690),(270,8301935659209925754900),(273,8892402627796626940069),(275,10940022939),(278,1153054010523525293),(283,26941189210134),(286,531454995955310607),(288,12818325552),(291,1035927981732978822),(292,860289795288826018),(303,1783487578738401321),(306,2292179704441596345384142177976337),(310,18611017558423014092934938014148599854),(314,62125158727697),(319,77379554359464781218594973),(323,8892168410377017901201),(334,8191327264457341083665),(335,454910297112125460),(336,27808430148951558582222852),(337,454910297112125493),(351,34088551759894),(352,572008833883758630),(355,2576168112700791985351292166348844),(372,15502860341),(382,1819489987679600669),(386,1819524076029878325),(390,869298643609600157),(391,9445602261084029599904),(392,103915527094429),(393,7379562367347023413268),(397,864796144500572316),(416,1148524020670759074),(421,27203708975713965157236780),(422,105565935550637),(427,35665710034617308832768041),(429,3726683691391100780589),(432,46732801130504),(436,69825498677328),(437,69521425955105635424600263),(439,9408708773487305834656),(440,28715308994614063085436932),(443,1144000075715485717),(446,1476534279),(447,887298196832829572),(448,896305396087570564),(451,454917444944371785),(461,13691846853),(462,13691822212),(467,1892439),(472,15033172055),(475,132506654990537),(480,122608969900183),(481,1035941177416278150),(490,46734143365137),(492,405370700942639145),(495,4899397649),(500,105010273116201),(501,255033179546553315131432206357),(503,224306412503116),(505,923326993851793540),(507,43985364615209),(508,932334193106534532),(510,129757473153181),(511,986377388634980484),(512,77380144857966263972266129),(513,119860593524899),(517,55531914371117),(520,554007632735428646),(523,8560262140434176327816),(527,140751247286460),(535,53332622827535),(544,6510313559),(557,77379554481080115716956305),(567,6815169433920379014168100794138640),(568,33853243727977340482420752),(569,33853465129440271045066768),(584,72544146368541726703468748),(585,68010268698602296885616785),(587,1085469776657326242),(591,64877494984723),(592,14757823148216879308818),(601,161082346160172),(603,51682885550102),(604,55617339782623201728381015),(605,123151745458197),(606,6510272582),(622,4353873005292334759986),(658,131948912222229),(660,572019281996005414),(662,130303201681506),(671,5704687624),(683,1013428126947221654),(686,405366852517289988),(694,756685010740740136),(696,3726688205987186515988),(703,36876591429803774273183794),(713,8781695141207319584934),(721,34155733477832074415423532),(723,33551012273072582468943916),(724,53332152950839),(744,7423676388583081296061343298338879),(754,9445881515601101832366),(755,1144046262788145326),(756,1144045712428351662),(770,117658213842997),(771,17531343052985563626119172),(780,572019281391935567),(794,364833905914200072),(798,77077323035168261293711508),(810,69826371108926),(811,46733808074805),(830,531481387455733807),(831,213856219611140),(832,8523276326),(833,216055242866692),(834,218254266122244),(835,414377898519330836),(836,213858904293420),(837,222652312633348),(838,224851335888900),(839,59380406575172),(840,21762140573662811898560516),(842,3252489),(843,3350793),(844,3318029),(845,3186959),(846,14610172612438741082118),(847,531481387455406087),(848,14610393316863263711261),(850,3318043),(851,3350811),(853,2400521),(854,3252517),(857,3252519),(859,3350823),(860,216057927548972),(861,213861052039244),(862,217707194990636),(863,216060075294796),(864,222105241501740),(865,224854020571180),(866,167679415926828),(870,2751643655),(872,3350845),(873,80273342496868),(875,3219781),(876,3252549),(877,3318085),(880,3252551),(881,3318087),(883,220458121805900),(884,222657145061452),(885,217709342736460),(886,900800198816596040),(887,80273342496852),(888,864771401797632064),(890,1143994578694602878),(891,3726625148993387438100),(893,3542193746400837730332),(895,1080944183911415920),(896,963850593599782998),(899,2990429),(904,819735405523927094),(906,1035908187637710950),(907,1008886589873487968),(908,80273342496820),(909,657604719426961424),(912,54429382639636),(919,4353895519991265615942),(927,486444288650321940),(934,508950742452011053),(938,140752253198397),(942,47833118335029),(944,140203706032311),(950,3691151379),(956,77374979080490209713233961),(963,463926290647785513),(968,454900949786730532),(975,454910297179234340),(979,454900949786730537),(986,436895897461628957),(989,55617081717386495295406100),(996,14647097629632178044934),(999,18135842856279375626797062),(1000,35737685065757),(1001,250091091644622525645348741157),(1002,32989040254996),(1003,8523358268),(1004,88255311515560969450618884),(1005,69823350874141),(1006,27203708975707365268570116),(1012,62128782958640),(1019,37936372719621),(1025,140202833854654),(1030,77076917076194252033433762),(1034,999917320145543185),(1037,123615321566895229081010180),(1040,26391030824967),(1041,5838807047),(1043,4362567735),(1044,572024230469492798),(1045,5704687638),(1046,104465954168852),(1047,67626139820100),(1048,69825297276990),(1049,69823140833611887920095368),(1050,46733271146546),(1051,46733271162933),(1052,1148536666665377990),(1053,4353895510643671613462),(1054,77077913321968672837968022),(1055,9445881505702947012790),(1056,727944410211966414434402107398),(1057,69825901289545),(1058,15052998081041377378381),(1059,531458844581601302),(1060,77380107905922523156316201),(1061,8892235968219517862033),(1062,572013783363928119),(1063,572017629976780822),(1064,1013428127551529110),(1065,531485236082286662),(1066,33854018585810625662386222),(1067,2292164841303107079818803161399302),(1068,574474000446768720772995268740),(1069,8560329699926144901289),(1070,1040450275608436886),(1071,30240126828564),(1072,1819524072808611881),(1073,53332018757661),(1074,572024229194113079),(1075,869296994543542434),(1076,869299742986715220),(1077,30240126607365),(1078,69827176415294),(1079,3320765255823988736044),(1080,968375087236718727),(1081,77380144655278989490192553),(1082,7933005284632488460420),(1083,27808430148949909382004742),(1084,1080990362929848372),(1085,77077913371508819166044296),(1086,1153054010523623612),(1087,1153054009516851357),(1088,69823350890544),(1089,1144037465621381275),(1090,8781695141206178586793),(1091,7010591510958125162646),(1092,1148522920622260386),(1093,56631627382820),(1094,70124818809623892112752776),(1095,140752253845613),(1096,38387748713328161289912356),(1097,9445746397715736690893),(1098,46733808001044),(1099,572019281996005438),(1100,1040432681274646678),(1101,67623522172948),(1102,55531042119757),(1103,8523538487),(1104,101166009729078),(1105,72846340961476933524832328),(1106,18777414496325044147852143883291099145),(1107,571992890495352870),(1108,62126769537041),(1109,414377898989232148),(1110,8523358256),(1111,3136320334185749331972),(1112,1153061707239252167),(1113,32989040255012),(1114,30226466255621554296102916),(1115,4686004449718382747689),(1116,218256749264900),(1117,531458844581601318),(1118,571992890495377446),(1119,8265006101027963199541),(1120,8523620432),(1121,486444291267928132),(1122,454892702644117542),(1123,436895898602479645),(1124,90713266470932),(1125,900825484295184448),(1126,62128917282889),(1127,62126769553449),(1128,712712),(1129,3557105669),(1130,62128917299217),(1131,515045322516465976012119801990),(1132,454914145604223049),(1133,10469679125),(1134,14026547292),(1135,2751643665),(1136,40136872591401),(1137,109956867596340),(1138,1823997983205769222),(1139,1237012),(1140,900819986737045558),(1141,11878801470),(1142,508960089106333737),(1143,46732935602212),(1144,56628540219439),(1145,454910296977907782),(1146,12818243637),(1147,1122324),(1148,4169419059958408093734),(1149,382843355278901268),(1150,46732801359908),(1151,5704704053),(1153,436895898602283028),(1154,508942496182009901),(1155,53332622876701),(1156,11207712823),(1158,14966071388),(1159,963849490866184201),(1160,3691053063),(1161,9445881440274957778999),(1162,1122326),(1163,572019281995980887),(1164,3556835333),(1165,454892702174330888),(1166,3556950035),(1167,1000271571706995785064201109508),(1168,454903698095939622),(1169,8523260544995784310824),(1170,531460493849042982),(1171,35738154770449),(1172,67625669918740),(1173,59380406312996),(1174,62126769553425),(1175,9445818464106941358256),(1176,40135395975206),(1177,8523620407),(1178,531485236082139206),(1179,495452589698629654),(1180,633902376256405123706014400657),(1181,572024230469492830),(1182,569520428081633533429688893576),(1183,31131795439656287464644612),(1184,1013428677844263110),(1185,1040455223679312073),(1186,972895730301067411),(1187,1153061707440644286),(1188,1148541614467588279),(1189,224855966539780),(1190,531485236082286630),(1191,38387490413869084560539692),(1192,53332488593477),(1193,752166016339730530),(1194,633883637574137181230851162269),(1195,9445746394416463552672),(1196,77380144799408473029337248),(1197,77379554476576516559077533),(1198,130857387212871),(1199,3984951628018747736073),(1200,62127306473489),(1201,508946894631018513),(1202,8892199939423438389408),(1203,463926292795432998),(1204,1076425189040603206),(1205,633883637721715641268445642897),(1206,1148524020201087142),(1207,9445746394416463446176),(1208,454910296508039221),(1209,508966136420106257),(1210,1153061704688918703),(1211,1148541614534877334),(1212,828762946816958503),(1213,572019282331623472),(1214,40135395975204),(1215,995408780232728640),(1216,56631627399206),(1217,1080943082117406761),(1218,106115557081250),(1219,35737819324445),(1220,127006881923183),(1221,1071984270166646953),(1222,1148550411634270377),(1223,454896551270432809),(1224,100061262823445),(1225,8301904129064732737681),(1226,14315051745353585434628),(1227,454914145604149277),(1228,508960089106317320),(1229,5704491016),(1230,62128917225549),(1231,90716488089668),(1232,382843355748802580),(1233,1787951593262489606),(1234,869296994543485073),(1235,218256749289476),(1236,8523620444),(1237,64875347238962),(1238,450580),(1239,572022030372397118),(1240,1837530776884428881),(1241,508967237811044429),(1242,2751700997),(1243,6510305365),(1245,140754602025055),(1246,69826907979831),(1247,292763115253374996),(1248,62126769537065),(1249,4021840617514677665836),(1250,9408924967160811716770),(1251,64875347238931),(1252,696339),(1253,981897982155915292),(1254,53332421550148),(1255,69825498669085),(1256,69825498669141),(1257,454892702778163205),(1258,3726535066004918345748),(1259,1076422440126906413),(1260,2250764014361342476316),(1261,450568),(1262,4362526768),(1263,35737148137501),(1264,69826371133495),(1265,1148536666665377993),(1266,222653050953734),(1267,981897982156210240),(1268,69822679752751),(1270,454910296977907753),(1271,1144034165945630846),(1272,140202632290494),(1273,382843356084346909),(1274,69826907979835),(1275,69826908004411),(1276,65543),(1277,26642915369),(1278,4899282966),(1279,26940786663446),(1280,6510215247),(1281,1837530776884428879),(1282,60480052568134),(1283,4362469423),(1284,572024230804594735),(1285,572022030170726447),(1286,5192893616968061177324143782051902),(1287,1220616),(1288,454917444138770437),(1289,4132561614353581309996),(1290,7423676387373934065976584440496174),(1291,140753327849533),(1292,1040453574210543817),(1293,4132561606655657517102),(1294,25390246441303524251942918),(1295,140203907727582),(1296,140203907596478),(1297,1153061707239137463),(1298,1148550411030372535),(1299,531481385576587302),(1300,292768064330915862),(1301,531481387656945711),(1302,5704589317),(1303,59380540940324),(1304,30528771529027799841030148),(1305,531481387456012367),(1306,77380661380308928101482672),(1307,59380540940356),(1308,17531416839961858464342022),(1309,756683909819277361),(1310,77380661164111953510400169),(1311,4132561616003654074412),(1312,55531578957860),(1313,572022031244877918),(1314,69825297129531),(1315,141295700803648),(1316,35667296630252431837945878),(1317,3431418694817707868166),(1318,454917444675936324),(1319,1071984270166909129),(1320,1148550411634532553),(1321,531481387656732679),(1322,56631627014151),(1323,423372453927411726),(1324,5152264412786800244220819554238480),(1325,12684107838),(1326,43985364631593),(1327,572024230804987983),(1328,4899282964),(1330,3691323399),(1331,119860593524836),(1332,55528558764037),(1333,60480052568102),(1334,6375858196),(1336,139644487065684),(1337,454893802491289620),(1338,572022031244574779),(1339,64874877435942),(1340,140203907621071),(1341,3691323409),(1342,65894390187793823386845316),(1343,72844717400281775747604625),(1344,1085495069048594558),(1345,1148550411634417830),(1346,454899299512557576),(1347,77380661380294081472905373),(1348,69823350833199),(1349,1085495069048758447),(1350,981902380337037398),(1351,454899300049461268),(1352,1040453574143320214),(1353,972895730502393991),(1354,9445881505702342918306),(1355,50583642480708),(1356,1085473625552068770),(1357,9408924972108614082722),(1358,463901000940683272),(1359,77380661380308376600780976),(1360,1837521980522930254),(1361,70126220906306276918108296),(1362,6510313551),(1363,1824027674583752780),(1364,1783495277937418316),(1365,1153051259596185694),(1366,9445881514498435940514),(1367,53332622778385),(1368,240188478467466595579633975340),(1369,122060220317767),(1371,1080983771162443888),(1372,486444291670548557),(1373,70125667467949770584162437),(1374,8560262142083645120710),(1375,9445881515601102094542),(1376,8191327264457543311495),(1378,1153061708514181295),(1379,981902380201853007),(1380,15053002578593220976646),(1381,53331616145476),(1382,4362461201),(1383,531481387657076783),(1384,64875548565554),(1385,6510207049),(1386,98531217821736868141146180),(1387,12027664488512367419431),(1388,13466573575556983988228),(1389,463906499438460975),(1390,4353895502396998729735),(1391,255033179546539802133392408580),(1392,531481387455881295),(1393,8560118005452541853745),(1394,2555860939762476901350322098241609),(1395,35738154803217),(1396,855785096552505513),(1397,1148538315999994054),(1398,90716957876322),(1399,4362526758),(1400,55531511914501),(1401,77379554490087314904653984),(1402,454910296508121096),(1403,140203706032318),(1404,62128917299273),(1405,62128917282833),(1406,69825498619933),(1407,72846304040972138493558980),(1408,30226134187202777844858884),(1409,869298643205947420),(1410,69826572460105),(1411,6510272592),(1412,9445818464107209556049),(1413,7121199905710507622416),(1414,130304007086190),(1415,631421661618267547455279857692),(1416,1148544911525994665),(1417,4132561614353581309989),(1418,161084493905996),(1419,454917444139032612),(1420,1144006670839177256),(1421,77380144848956865694474416),(1423,454914145604149268),(1424,53332488708183),(1425,77380144799411771564171424),(1426,52232909922324),(1427,3557007382),(1428,77380144799411771899830473),(1430,77077913344508114605703313),(1432,1153061708514517214),(1433,8302025743298712903840),(1434,382841706011574301),(1435,382841706145816605),(1436,30829748465705265861550086),(1437,72846340934459736156848304),(1438,105011279749170),(1439,64875548565557),(1440,64875347238965),(1441,35738288988177),(1442,8523276341),(1443,77379554490089513994952861),(1444,4899127313),(1445,77380661380305078736986272),(1446,8892393620597372362921),(1447,2751627281),(1448,77380661308244735987212496),(1449,77380144857966262831538351),(1450,123709756727450),(1451,3394583752918373408805),(1452,571992890495377430),(1453,508967235931873297),(1454,8486502191785355886792),(1455,12818325564),(1456,100616455241791),(1457,140754602811582),(1458,13503584177088541343783),(1459,1144037465621381325),(1460,51682885648454),(1461,3800484189480675614761),(1462,1153061706232504503),(1463,5192893615759762727196541350101168),(1464,119860593524820),(1465,1144046262788145329),(1466,11879309377),(1467,1837528577726980174),(1468,38386715538020300621275180),(1469,727944410211952903635519995910),(1470,1085497267333898397),(1471,29319882602901317951209476),(1472,9408911456361258516642),(1473,423386197889835030),(1474,454896551404675113),(1475,8560068465856640852101),(1476,8523538497),(1477,869295895434617001),(1478,12684615745),(1479,8560118009301034106889),(1480,727944410211952903635519995927),(1481,490279570148915054280358805576),(1482,70125999540869944015618184),(1483,1153061708514517182),(1484,27204004159657838140555282),(1485,19647295310231886391984132),(1486,574474000815771167788012544136),(1487,72544293924463971663061140),(1488,77380107883386930619195540),(1489,119860593524788),(1490,9445746396616225054880),(1491,28110846098320300186370076),(1492,14026547294),(1493,14966988897),(1494,34088551882790),(1495,1153054010523484333),(1496,1085495068646285488),(1497,132504910045341),(1498,140203907670206),(1499,463926291520200745),(1500,140203706294494),(1501,4353895502396998885398),(1502,56630687899667),(1504,100616454529047),(1505,495452590638293065),(1506,1148547662117085341),(1507,10846928735012546469897),(1508,869298094726373530),(1509,14831853648),(1510,508962289807368260),(1511,508962288800735305),(1512,139652338819167),(1513,17047142519),(1514,14362787959),(1515,1044962120432017543),(1516,13429734144349726933060),(1517,981897982155816976),(1518,1148541614467629206),(1519,62127776063527),(1520,486444290797903913),(1521,869295895434592406),(1522,279804977871408416812245041188),(1523,7919591511),(1524,508967235126427693),(1525,9445795936209307189405),(1526,46733271195701),(1527,6510329933),(1528,1080990362929848399),(1530,3431499767861163425820),(1531,2140029502323630850052),(1532,51681207427091),(1533,963862685005815845),(1534,252556090025577527100190015492),(1535,508967237542551600),(1536,572017632325853246),(1537,1008926177124515936),(1538,9445818464106941358281),(1539,3320765255821304053764),(1540,77378373754336014173970577),(1541,4353927053983005065238),(1542,999917878961954963),(1543,454892702778335252),(1544,8560118009301034123397),(1545,17047535735),(1546,85767544545301),(1547,10469416981),(1548,712724),(1549,218254601764868),(1550,62129655373895),(1551,1783478785128718412),(1552,1819489987813892140),(1553,27203967239142594794635270),(1554,292763115857453076),(1555,1071983718196240553),(1556,490917101146767368),(1557,3726656680787848798228),(1558,12819243073),(1559,110016382110509113201205268),(1560,130857387474983),(1561,572019281391763503),(1562,572022030170824763),(1563,851280389426561052),(1564,9445881514498435940416),(1565,463904850171043881),(1566,463901001410486280),(1567,4899110929),(1568,1148522920622260288),(1569,1639370194458222636),(1570,9408663730892821413952),(1571,217707664891948),(1572,8265123243004034801759),(1573,247613700556333164107648778244),(1574,9445602264932790042781),(1575,382836208453361669),(1576,3800484172986658979881),(1577,35667112162810045475029039),(1578,141303418191936),(1579,200662080077828),(1580,140202632290487),(1581,1148539957481570358),(1582,141295700672576),(1583,104465954168995),(1584,238715522013962260),(1585,141294761148468),(1586,999868390804209716),(1587,1157525167309324342),(1588,1148544913673797807),(1589,77379554490089514531938505),(1590,981897982156128310),(1591,1035947774888738918),(1592,77380144857960215047700649),(1593,6711582741),(1594,981897982156013608),(1595,869299743725289634),(1596,9371648620262064889941),(1597,62126769496111),(1598,1040435979876753577),(1599,224855832305670),(1600,35737685041172),(1601,4362444837),(1602,727944410211966414434402107415),(1603,4686022498755535159343),(1604,8892344075504718569632),(1605,572019282331312175),(1606,76775681952659249403863214),(1607,722987208043732520057752944644),(1608,418877101442646084),(1609,633898145016045481903791554720),(1610,1044962119425269831),(1611,29017540467535421450190868),(1612,8892344074404938121361),(1613,58337681405931764137042065),(1614,508966136890007597),(1615,1819515829424324652),(1616,508967238280519717),(1617,508963389318815791),(1618,1013431426018943123),(1619,1013431976379097286),(1620,103908144218140),(1621,30829305680793252013350916),(1622,1076465326986903709),(1623,140203236532431),(1624,79169736572937),(1625,79169736572950),(1626,8301759999025867030550),(1627,123709890871348),(1628,40133650972679),(1629,3136216737647807332357),(1630,2398360480549229871108),(1631,77380144799410672119685280),(1632,77380144848956864352297136),(1633,1044936280432255139),(1634,31133160660864922755940356),(1635,2028451434957481429006239620284422),(1636,722987208486467894123423760388),(1637,572019281996005441),(1638,32988905766917),(1639,2361457992901016723484),(1640,2361467001749538906140),(1641,72846525257770440561336482),(1642,279803466529666459439290982428),(1643,5192853998353627504654340796448808),(1644,9445723813186206244884),(1645,851235858467405865),(1646,70125372302027993497272452),(1647,9408924972660920164514),(1648,9408924975409699152034),(1649,9445818460256972906672),(1650,1148544911526043810),(1651,702616523961516117),(1652,1080995317645164721),(1653,2028451434957481429006789376000004),(1654,981897982156275784),(1655,52892718456142193724915718),(1656,1013431426019229760),(1657,1085497814807855266),(1658,999920078253678749),(1659,9408924949018198687901),(1660,277331515607596912021892333612),(1661,77380661335249289106178205),(1662,19647295310230786880356356),(1663,30829600855720029130375172),(1664,27203708975707367282163756),(1665,77379369946068889254510749),(1666,4685981953712290521136),(1667,1819516376227233845),(1668,1148538315932745878),(1669,69826572460049),(1670,238718270792957957),(1671,756690505009790997),(1672,6715317451105015078933),(1673,8486204891529061244949),(1674,702616523155873813),(1675,279804977871408416812916228142),(1676,1067472972280078469),(1677,1842034374364053553),(1678,69826371108929),(1679,105011884179550),(1680,9408668240540165521570),(1681,77077544224957611994587298),(1682,277331514832707546940707315758),(1683,29139474219027),(1684,122105234316143551899140102),(1685,10847144912193109417993),(1686,250089278182088114108220383238),(1687,14905261979071758606377),(1688,1080925490468167700),(1689,69823350825001),(1690,17115859112718429925053224698771554308),(1691,35738289037329),(1692,1067408640581115924),(1693,123709890871380),(1694,62127776047141),(1695,8744801627218759721126),(1696,5192893615759135434304247471349922),(1697,824249995636416541),(1698,46734143561745),(1699,277329097792774594871943348260),(1700,123709889871900),(1701,30527590793274302167826436),(1702,55531914305541),(1703,127004733988935),(1704,531481384569946153),(1705,8892344075504718160017),(1706,1148550409084182690),(1707,1823997982467497988),(1708,40135731519517),(1709,69521499255630490960830505),(1710,8486511172589150011445),(1711,9445881516150925041883),(1713,77380661380287484403196066),(1714,11953981098307493601284),(1715,62128917159965),(1716,53331481927709),(1717,35738289037353),(1718,531481387657338959),(1719,88859811120687052333850660),(1720,1148524020670865576),(1721,1842020079101992969),(1722,29319919532424863888818204),(1723,671095724884533289),(1724,1157517470727667752),(1725,1837530776884461597),(1726,69826371108911),(1727,224853684822022),(1728,8855342471824217809008),(1729,59380405968901),(1730,267425576519098709260820881414),(1731,463918595274473513),(1732,35738289086493),(1733,56631157776391),(1734,33852062992223840661471248),(1735,1148541614467653830),(1736,1148550411634352318),(1737,72846082666534654589804701),(1738,9408920467961378750670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2511224,get4 s2511224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2511224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e840ab8d530131 0x3407a8227062e 0xfd40178203002e 0x19e42988b5509fe) (w 0x2dc3cb402f82e2 0x1612044c7950077 0x68c5c883af0866 0x1a0c16b86b50dbe)) (q (w 0x1ac07c80fb0d16 0x15ac09481230082 0x192204cc2bd0c5a 0xb4c1b183671a7e) (w 0x26204dc59b037e 0x1c9c3ff880111b6 0x2dc03640998fde 0x236c5a78099026b))) (q (q (w 0x26603680b70e4e 0x26404d8cd90efd 0x1b405b88db0ffe 0xbc33c84ff0112) (w 0x30fa04cc3c502de 0x1d1439387e101c6 0x4de0b7802f0f2e 0x51e39280750fbd)) (q (w 0x4de0178135026d 0x1d940a5c0b70ddd 0x5c600b800d0026 0x1dfa04cc099026d) (w 0x4d446d8727169e 0x5bc04c82db00da 0x33643ff406d805e 0x1dfc27f879701c6)))) (q (q (q (w 0xbc33c8765061e 0x4d4036802f0e8a 0x1cfc3bf406d805e 0x1d943ff830f01d6) (w 0x5b404485ab016e 0x19e4017806d07fa 0x5546bb877c8133 0x1d8c3f984e7061e)) (q (w 0x16ac04480990072 0x1b418b83fd02da 0xbe33c84ff005e 0x38c2d583fd0e85) (w 0x1fd40c58cd9145e 0x12c433c83a70112 0x142425881348073 0xc3c3be87f30072))) (q (q (w 0x2c9c3ca40398cf2 0xe4082816d0e86 0xed426340398ec6 0x26629a8c8880db) (w 0x55c5cf842516e2 0x1d0c18b83fd02da 0x19e466c80d701c6 0x8cc0ee41358fe6)) (q (w 0x4de0c580791236 0x1b6c09b89b50725 0x30bc38187090d12 0x215a09bc0e30bd6) (w 0xe34092893f0096 0x13443ef80791236 0x1c9423d816f0ace 0x103c09b87f904ea))))) (q (q (q (q (w 0x318431282a70af2 0x38c0c5873f181e 0x4d46a48d3b0a6a 0x1fbc3be87f30f2a) (w 0xbc01c82bd0cf2 0x4de29a8c6a826b 0x5560b68c150251 0x1b629a84d100d9)) (q (w 0x19e420f8b710736 0x2141fc4205805e 0x11d41da83e51582 0x552113c535181a) (w 0x25ec3fa4147828e 0x31dc1ba82590136 0x16ac66985bb0ff2 0x89c5b88d3b0c92))) (q (q (w 0xbc102814709a2 0x1d8c4c98679061e 0xb6c3ca89490ff6 0xd8c57489848137) (w 0x1d8c187809b028f 0x2f8a04dc2db0cf2 0x26c3f74155822e 0x4ea01cc039026a)) (q (w 0x45c16a80d5067e 0xe0468c86488137 0x214426584cd0aa6 0x8a45c7413589a2) (w 0x1924669859f0252 0x17429a84cb0ab6 0xb6c01781350aae 0x19e413f88db061e)))) (q (q (q (w 0x2f8c16b836306ce 0xc3c438889905aa 0xb6c33c827f0136 0x221c4c24135805e) (w 0x219a09dc2db06c6 0x1eea102c37505ee 0xb411742278452 0xb626383810336)) (q (w 0x9fc46d82db044d 0x156c01642278cf2 0xb3c11386490aa6 0xc3c1028c7706ce) (w 0x9fc16d809b0272 0x46407c802f0cf2 0xe2451b402d826a 0x22c0a3802c8137))) (q (q (w 0xe433c827f061e 0x3ac473402d85b6 0xb43ab88a1026b 0xb616d8039057a) (w 0xd9c433836d05ed 0x8162088650828f 0xb6c4c983d50e4d 0x1d9433c827f0e8a)) (q (w 0x89e0168039016e 0x192416885bb18ed 0x2a344a685050346 0x2dec1d784270866) (w 0x1ad436f88010ad6 0x31434586831132 0x72c01782bd0cf2 0x25ea115c76505b6)))))) (q (q (q (q (q (w 0x226413288010156 0xb6c2d58cd3100a 0x2c9c07d80f90eca 0x2b1c51840ab900e) (w 0x2ac32484eb0a0a 0x51c1ba8c770426 0x18c07c822b0272 0xbc0948b2700d6)) (q (w 0xb6c4c98727061e 0x1d9413f874501ca 0x2dc403862b0cf2 0x1e5c40682270ffe) (w 0xb401c80b70eca 0x2ac473813a8157 0x9fc187874501ca 0x2dc33c802d0eca))) (q (q (w 0x3ac3cb402d8072 0x13ac34340ab816e 0x1e5c0168bfb0156 0x1ffc66c8039016e) (w 0x2ac016877f0cf2 0x2ae01c80b70f2e 0x12ba09cc99b0e91 0x30ac471414791b6)) (q (w 0x4e20a3c8db028e 0x4e60a387e500f2 0x1cdc3bd89970f05 0x13ac01680390272) (w 0x336410e41398a12 0x19e401c813911b6 0x51c53087e4828f 0x1a3a0a3c03911b6)))) (q (q (q (w 0xbe432484ad0b56 0x1e0c1c4821d8cae 0x51c113c7730ef6 0x4e401c867911b6) (w 0x260c4b94147805a 0x1594424847b0e56 0x8ae33c85351912 0x2dcc2c5897b1025)) (q (w 0x15941bc84bf04b2 0x25bc42485a518ee 0x299c43f85bb0836 0x1da440c87e50456) (w 0x16ac18b816d005e 0x4e4113814707fa 0xe401680ab1292 0x33640a7422b8cf2))) (q (q (w 0xe433c82270456 0xff42d5802d0272 0x3ac5d14227828e 0x55c5d084250132) (w 0xff40b6822701ae 0x19e409c8147062e 0x2660558039005e 0x2f6a09cc33d190d)) (q (w 0x51e0368c75169e 0x2d3c3958cd90e3d 0xee4642878482af 0x1a2c35a8557073e) (w 0x18c03580f901f6 0x1c7431581290246 0x14140ab878b0f06 0x5bc0b688db028e))))) (q (q (q (q (w 0xb401782bd0cf2 0xe405580991292 0x134429a8af28073 0x32dc59389ca828f) (w 0x1c6c24585690a12 0x29f426680f911be 0x100c00a8019001e 0xe44ab814718ea)) (q (w 0x1344016802f0cf2 0x2bfa016c0ab0132 0x2adc637837f14fa 0x134400a8019001e) (w 0x2a3405b8b70805f 0x10ec00a83c28073 0xa9431d8bba8133 0x55e298805a8157))) (q (q (w 0x1c42113c0ed0fa9 0x1c64016822b968a 0x48a13fc6f504cb 0x250400a428f91b6) (w 0x13440ab8a7d04fe 0x46c428427f8cf2 0x1fea164c0130806 0x9fa179c7a30cae)) (q (w 0x13440ab802d0592 0x5b4147427f8cf2 0xd8e5a287aa8593 0xbe417982c90f2a) (w 0x1441f28383083e 0x255c23e802d01f2 0xb261dd84d10cf2 0x1332179c4d10999)))) (q (q (q (w 0xb2626883bb0592 0x1c4437a8b450e31 0x3c016827f0592 0x171c32a427f8032) (w 0xef42c542c98a3a 0x45c1bf43678bc2 0x7c091436d8232 0x6442bb438d824e)) (q (w 0x29622480a48323 0x28c21eac5371005 0x2bc409181290082 0x10401188ae87eb) (w 0x48c09484af0956 0x10c02285868837 0x352212ca55024e 0x10c5fb4449822e))) (q (q (w 0xafc1c681270556 0x18c44e38a290586 0x11861c084c688ab 0x1eaa078c0f10251) (w 0x1f0224ac7ad016e 0x16ca261c7bf016e 0x26ca273c6c30e16 0x26ec25b455388c6)) (q (w 0x148c0db4557926e 0xfdc3b941b7893a 0x148e3ca88e30f26 0x1d941dc81810b21) (w 0x14f429d8ba28ab7 0x180e4fe856c8b7b 0x1af2304c2971985 0x307410a83af0dc2))))))) (q (q (q (q (q (q (w 0x16523ddca2f12f6 0x13645b448038302 0x1034648449d893a 0x212629b8bb8901b) (w 0x195242bc329109d 0xee440148678a42 0x2b841d083cc9007 0x2286014893e90e3)) (q (w 0x1f2246fc2731a49 0x126c25547c981be 0x2a8436883089203 0x246e21d83c29217) (w 0x25062c284311485 0x16fc32686670ee1 0x1da2326c31d0a1e 0x1d8c1a5843111e6))) (q (q (w 0x98c1378af909b2 0x119c2fa841317fe 0x193657c864d119a 0x25ce374810f0ead) (w 0x10c436988f30ec5 0x119c009800d002e 0x25cc27986ee9307 0x13641ae82631306)) (q (w 0x5c1ac8af9119a 0x19363268013001a 0x317c07c82db0c05 0x4c006801705b2) (w 0x180e326875b0302 0x80c6208b050ee1 0x5c388864d0c06 0x9e2301c013001a)))) (q (q (q (w 0x3ac37b464d8d8a 0x2f3c00f8c068d8b 0x273446c8b1f0936 0x23cc0228af902b2) (w 0x5c369838907a6 0x119c3b18013001a 0x1c406c88b8803f 0x11400f84f30dd6)) (q (w 0x2734479815907a6 0x3400b86d30712 0x2be430184670026 0x28cc0d8401f8ec6) (w 0x190431f801f0f76 0x160c02788970cfa 0x14a42e0864f0c3a 0x4c0a587690c5a))) (q (q (w 0x1dc4290800d002e 0x1afc63f8b248c07 0x10c41d786df0dca 0x214c2a9894d009e) (w 0x160a3ddc769003e 0x1da245cc58515ae 0x1bac37088b90ad6 0x153422b899d003e)) (q (w 0x4c0a5862d0f76 0x152c276800d002e 0x340a5862d0f76 0x1d5a3ddc013002e) (w 0x2fb40ef497381d6 0x1ba42e28c81021e 0x40c38849838b86 0x3e438c8983188a))))) (q (q (q (q (w 0x25cc20d812309da 0x180c4ce87bb0b86 0x5c00681810406 0x2a9c32746038026) (w 0xc2433686cf0ee2 0x229409447bb8eb6 0xa9c66c87bb11f2 0x13ac27a861b0c42)) (q (w 0x290447e82bb0b5e 0x62c39f8a730d0e 0x200c2df89730e32 0x1b4c2cd856d0e02) (w 0x180c3b5814b0ab6 0x3400b801f0ebe 0xe4a00fc7630026 0x24ac4e946038dba))) (q (q (w 0x2984376461b8326 0xd645e087108f77 0x340c088270246 0x52a401c013002e) (w 0x22960098017001a 0x25241ea88f50e21 0x1d9c38c88a50e02 0x5c0068013003e)) (q (w 0xd7413b871a91eb 0xf5431e831d02d6 0x200c17c83030e6a 0x23d437880eb01ea) (w 0x1c0429b87190ec6 0x4c00b800d114a 0x49247ac01f0ece 0x223c2ba492b8086)))) (q (q (q (w 0x2d143b8498389d6 0x5c006871911ea 0xb438849938026 0x7c3b389931367) (w 0x264e0098017001a 0xe3409380db1aad 0xc1416c80f90246 0x1bb41a78b450e22)) (q (w 0x1bc410682090302 0x264c38c88f50ee2 0x8360098017001a 0x21c0b58b3311ad) (w 0x1c6c3a985090916 0x24b412c82730e6a 0x824456832f1b12 0x1c04378801f0ece))) (q (q (w 0x1c6447a8771114a 0x4c00b800d1326 0xc741ea401f841a 0xd6417c863c8413) (w 0x1d438d816b0412 0x35c07289cb024e 0x3e437686ef0246 0xffc29b8bdd1b1e)) (q (w 0x7c1f983f90702 0x131c5d583e48413 0xd3e4158718841b 0x13b443782fb0e31) (w 0x143c2a6854b08ae 0x26741a780f9099e 0x98c13783590702 0xfe41048c0306ba)))))) (q (q (q (q (q (w 0x1bbc00f83ff07e6 0x1c6441586ee869f 0x26dc2d143e581f2 0x1bbc0758c810a9a) (w 0xfcc1fc82091806 0xc84287871907fe 0xe041f284cf0656 0x1152104c34f003e)) (q (w 0xca41ae826f0206 0x168e10486f5069f 0x195438a85bf184d 0x15b400f8381112e) (w 0x133a39ac35d04e6 0x7c1c0850f07ca 0xf94197873487cb 0x168c38882090dea))) (q (q (w 0xf9619d87108413 0x168e06e80e90d15 0x16442c5824f0bcd 0x97c03389a28e6b) (w 0x23140ec82a9054e 0x1bba12fc18b181e 0x1b4c38c825f01d6 0xf940df856d0346)) (q (w 0x2f40b4809c84bf 0x134424883e10182 0x131c1328540813b 0x169413a871b013a) (w 0x8244f3856d0316 0x8045b983f307fe 0x97c2ca85e704aa 0xfe432587350da6)))) (q (q (q (w 0x2762f5801f0702 0x7bc060c0f91229 0x279c04e82db110e 0xc741f983ff0412) (w 0x179c10081a116e6 0x192c1c0825f0b2a 0xf942f5801f07f2 0x1b8445c409d8e32)) (q (w 0xf92132c6eb04bf 0xfe410489e7005a 0x9d600f83f307fe 0xffc1f983f91892) (w 0xe3406c43e1803e 0x48c2a58bef1466 0x187431f8583009e 0x3e41f085291276))) (q (q (w 0x18cc2e08381099e 0x9d4601809d0e2a 0x7c1ff83f307f2 0xfe41ff82750a82) (w 0xd8204ec64b003e 0x1a4611427580f2 0xf9610d8ab087c3 0x8244f38b411365)) (q (w 0x7c1f983ff07f2 0x12463158719013a 0x1c641c08135099d 0xf9415b456d803e) (w 0x190425585c911fa 0x194c418865502f6 0x1c64075856d0a1e 0x124460189af0592))))) (q (q (q (q (w 0x7c1ff83f307f2 0x133a04ec62b013a 0x27437743e58a82 0x49c030820c813b) (w 0x2e82106c4cd01f2 0x1c6c18b80f502d2 0x11b427589cb0cda 0x1bbc2a6854b120e)) (q (w 0x17ac28785371806 0xffc1fc820913ce 0x27437a801f07e6 0x279c62c811a8923) (w 0xfcc1ff83f90412 0x7c1c08491099e 0x2a3204ec09d0dea 0xfcc1fc809d0296))) (q (q (w 0x2cc204ec01f07fe 0x19ac02d44918cde 0x19ec247845a80b7 0x15ac33e8c5288b7) (w 0x654355807a8adb 0x12a22f3c0050006 0xa0c18646ab8f3e 0x1e7e071885e8507)) (q (w 0x2a72443c4510a9d 0x1a44fc48a580f2 0x12c09348d78d0a 0x8641af48f580d2) (w 0x1a448849938442 0x1a24157867e9223 0xe5a157c3930daa 0x114c66a4397880e)))) (q (q (q (w 0x268e29884ca8dab 0x26ce10b82150575 0x28d24dcc2b3192d 0x311c1ae49bb8cde) (w 0x27ae2dc8cc09397 0x27e653e83b5001d 0x138c21e84191745 0x95612a80a6887b)) (q (w 0x266a4b1c9630e3d 0x18fc49d499b80f2 0x1b8435f8aa91453 0x28cc1324a418dbe) (w 0x97c35e4265933a 0x32dc65f8ba284bf 0x2e8a521c15712b2 0x1c62531c4790906))) (q (q (w 0x258a533c119022e 0x258e3d08ba102d6 0x214a537c16b0ad1 0x236c5a74a7d873e) (w 0x2a760b7816d0e3e 0x16bc4bd8215145d 0xee4079879c9563 0x33a41ba4ab5873e)) (q (w 0x238c4704ac18cc2 0x2b0e1cf83b90f26 0xa0e4aa828312d5 0x15224aac39f1a11) (w 0x188c457896b95c2 0x4a448184eb00ce 0x2ecc46d86490e72 0x101451680250b6a)))))))) (q (q (q (q (q (q (q (w 0x143c29b85bd0f32 0x18b405b87970eae 0x3194563c7a3068a 0x2b5e3ce8351057a) (w 0xb7c1f4802506e9 0x1e8c3ab8ad70f1a 0x1e32012c79d0396 0x1c7c5638073187a)) (q (w 0x964148829b138a 0x1e8c3ab879d004a 0x266c5d98738804b 0x9452887930b7a) (w 0xfa605b87970f46 0x19941a289db0f19 0x29443c9807907d2 0x1e5c3d180250bae))) (q (q (w 0x16f42654025816e 0xbe43eb878e87d3 0xdae1b58aea9337 0x1a1212ac44b04a9) (w 0x1e62225c07100d2 0x276e22784751796 0x236c38f80f90241 0x142423d84c90f2a)) (q (w 0x276c21e87930ab2 0x2372090c0890876 0x48421ec79909d6 0x48465b843c8243) (w 0x10f63388b308243 0x20e246ec385095d 0x27ec3b9443b8876 0x276e13b88ac9073)))) (q (q (q (w 0x54e19d862b02a5 0x106a563c38f0f29 0x1a7c56e4ad791b6 0x1e4c2448b9495bb) (w 0x3472574c06100ea 0x13440ab4aeb8a42 0x2bc6044879918c6 0x2baa579c5210f31)) (q (w 0x16fc45c4aff885a 0x2cae499878c963b 0x1e54597c103051d 0x1ce427a8ad69667) (w 0x2dce08382c496d3 0x160a467c8cf0ee5 0x131c0444b8f873e 0x2e542688af2972b))) (q (q (w 0x2ad4287808915e7 0xb8255ac79b0112 0x2ad468e41e383c6 0x1dcc1c787d2956b) (w 0x6c42cd87950aea 0x187431f858f17ca 0xb0452288650346 0x171c2e485bf0f36)) (q (w 0x22455a88790772 0x1f4e2f5878d0652 0x22455a8a9110f1 0x1f4e3e9850f0bd6) (w 0x68c2c7859b119d 0xca43e980f9057e 0x21e41dc85bf0f1a 0x1f4e04485eb156a))))) (q (q (q (q (w 0x2ad443c83b915e5 0x219628780890bd6 0xb5452781e30b29 0x15342f8835d063a) (w 0x21942df83510f32 0x2ad443c83b90fa6 0xee417980890bd6 0x2242f58ab510f2)) (q (w 0x9bc139860683c7 0xcbc4568891003a 0x78c08b8119013a 0x17243e98865148a) (w 0x1e6c044862b156a 0x166c42d808883c7 0x7da179c2730ee6 0xbcc3c682dd1212))) (q (q (w 0x21c2cd825906a2 0x9dc38f82730ee6 0x199c4eb89d885e7 0xd7c18e83210656) (w 0x1e5409180e506ba 0x1f4e0f187a30f36 0xd7442dc3270f19 0x1e64106839906da)) (q (w 0x1f4c29b85bd0982 0x78c3d1875705e6 0x83604483b901f2 0x15e436b85ad0725) (w 0x179c4e48693145e 0xe34212869100f6 0xf142b5862d024e 0x8343ce879b01f2)))) (q (q (q (w 0xbce139827704de 0x102c36089e513b1 0x2b3c091842505ca 0x15ac179835d06be) (w 0x3e4106879d0c5a 0x20e43ca420d8f36 0x293c2ea859b0e1e 0x15ac2df842d0f3a)) (q (w 0x16bc20585f70bf6 0x1fa45b442f383f6 0x1b0c4ec813f1af6 0xb943ca832b133a) (w 0xc741ea879905e6 0x78c3d1835f06ba 0x7ca179c0890f36 0x214c0d185ef15da))) (q (q (w 0x1e74316856b0b0e 0x133c1ee839f0772 0x1e8c3cd85bd07d2 0x964106808903c6) (w 0x1c7c1398773010e 0x17bc51b439984ee 0x126445782650722 0x276417582e70c52)) (q (w 0x28cc2128b69027e 0x224258862d0ad6 0x9bc3ca879b078a 0x293a175c2f304c6) (w 0x20cc267841f0cb6 0x36521f4c3b90b36 0xbac3cc841f8a6e 0x101424083e90f3a)))))) (q (q (q (q (q (w 0x834044839907e2 0x21c2f581e30f46 0x9dc38f82730ee6 0xd2a175c2f905e6) (w 0x15342a5845709da 0x1e721ccc99d0a1e 0xe7c1dc85bf140a 0x1e641cc84cf0cce)) (q (w 0xbac1ac831d07aa 0x1e6c179826f04c6 0x1e8c10687950112 0x255c5d141e383c6) (w 0x55c284816d026e 0x83604484d10cf2 0x8340168b330f19 0xbae0f1878f041b))) (q (q (w 0x1e8a179c9d104c9 0x16ec55543999266 0xd0428785bd062a 0x1e8c3368af70cbe) (w 0x26dc13285bf10f2 0x1d5c3ce862d0ad6 0x17ac3cd83c50962 0xbac3cc81e30f1e)) (q (w 0x3612132c0890f2a 0x27ec09181290202 0x5a45d080d71392 0x2f1438f86eb0b56) (w 0x1ce4275846d08ae 0xf14483854b0a9a 0x1e3c672866d0bd6 0x26743ab826503c6)))) (q (q (q (w 0xbac3cc879b136e 0x10c63f43e98f2a 0xc740938123057e 0x31944f883ef0206) (w 0x26dc1f4850f0a3e 0x1e540f1878f133a 0xfa63d182eb0f32 0x20e2240c3f116cd)) (q (w 0x21c5ce45e785b6 0x1bac2f388390b36 0x153468584570e3e 0x24cc3c6899d136e) (w 0x78c3c783e90a42 0x9943ca82eb0f32 0x134465b855e83c7 0x2243cc8c630912))) (q (q (w 0x1e52132c1e30f42 0xfa639c82eb920e 0x179e04f812d02c1 0x161c0da8b91000a) (w 0x2df41af878e800b 0x61c13485770b56 0x1acc1f4813f000a 0x1b9c375840b0d46)) (q (w 0x27d45f785cd129e 0x138c4298a3302a6 0x1e842a1854109ae 0x18b41da839f03c6) (w 0x1e6c1dc879d0ad6 0x192c044850f0e3e 0xfa64cd8648800b 0x32dc4fc85b5041a))))) (q (q (q (q (w 0x143cc8c6315e2 0xed40f187a10eae 0x209c3c640058112 0x21fc3c782f919ee) (w 0x1e5448387391766 0x19a429b85bd0f32 0x1d5c28780050f46 0x160f187a10112)) (q (w 0x26bc4a7826d06b5 0xcbc4fa8bef0a9a 0x8fc50f87a30a42 0x214c51985870b7e) (w 0xe7c0f187a1078a 0xee43ce856b0c5a 0xed400282650f36 0x31dc12b435b8112))) (q (q (w 0x54c2df81a30f1a 0x1e8c29088530b0e 0x16dc54c8211138a 0x140c27486490266) (w 0x4fc6548bb313f2 0x15ac316839f0eae 0x28c3cd83b90f3a 0xed400282650776)) (q (w 0xd6c3c786770112 0xbaa051c1e30f42 0x287c3d182578a42 0x1e843cd88530b7e) (w 0x1e74316839f03c6 0xed400282650772 0x1605187390112 0x28e3b9859d1699)))) (q (q (q (w 0x1e541c788390dd5 0x167451b89f909ae 0x184430985ab0b6a 0x12343ab86770536) (w 0x287c3d185cb000a 0x214c0f187a10b7e 0x1e74316839f0f36 0x22b2175c0890772)) (q (w 0x161c2d58577039a 0x16fc50f87a30ad6 0x18b41cf879b10a6 0x78c3d083b90f3a) (w 0xbac3c787730112 0x3e44ff88ac839b 0x183c1ee80890996 0x12343b98b75039a))) (q (q (w 0x1e8c2b58587000a 0x78c3d085bf143e 0x18b41cf879b10a6 0x1e3c04483b90f3a) (w 0x14b40f941cd85d6 0x167414c80870c1e 0x161c2df81a3039a 0x15ac316839f10a6)) (q (w 0x1e6c04483b90f3a 0x78c3d08005091a 0x16744cf81f2839b 0x2602175c0870532) (w 0xe0c2b582eb0346 0x1e6c2ce808707da 0x12341dc879d073e 0x12fc0f187a1000a))))))) (q (q (q (q (q (q (w 0x2ab2175c089039a 0x1e345ba87a30cd2 0x160c2df85870356 0x1d5c14d82930f1e) (w 0x18b41cf81e30f42 0x2241dc879d0ad6 0xbac3b980050f36 0x2fbc13688c086b7)) (q (w 0x1d5c4fc84d7115a 0x7342878a45078a 0x1e3c2c185cb0b9a 0x1e6c2b5839f0cee) (w 0x2241dc879d0c5a 0x78c3d086690f46 0x78c3d086690902 0x253a1eec543039a))) (q (q (w 0x61c26b83ed93ea 0x28dc2bb89f9158e 0x16fc30885ab0b6a 0x18b41cf875710a6) (w 0x2241dc879d0ad6 0x1e84002848d0f36 0x1dcc0e6850f03c6 0x61e1ee835b05d6)) (q (w 0x16f42da89690c21 0xd6c1ee81870f46 0x1e742b5862d073e 0x14246879b0772) (w 0x2240e681e30f42 0x1e8c2da83e8830f 0x32dc4bb89f908b6 0x61c3cc8c6315e2)))) (q (q (q (w 0x140e684c5097e 0x1e840448757076a 0x14141f4400583c6 0x1e8463185b5041a) (w 0x18420c3c79903c6 0xbf412c86e3163a 0x73631587d7115a 0x11341c180b51279)) (q (w 0x16ac2fe871f146e 0x34cc19781cd1686 0x1e7454e856b0f1e 0x1ce42ce85970ee6) (w 0x4dc2848795157a 0x61c5d184270a6a 0x143cd83c50962 0x318c521848915e2))) (q (q (w 0x1e6426881e30f42 0x14dc13240b58112 0x1e6405a87a314f2 0x2d60f187a10112) (w 0x1e5426780f9051d 0x33ca0c3c089000a 0x2e8c281864919ea 0x7363ab831110fe)) (q (w 0x288450f8253030e 0x78c3d087a30cd2 0x19a401280a2830f 0x28e0f187a10f46) (w 0x241c2758beb0e71 0x1854602824b0a96 0x16d423f86690eae 0x2d43ca81e30f42))))) (q (q (q (q (w 0x13ac50b8926841b 0x152c4db854d08e2 0x1dcc3ce862d1ada 0x1e3c106859d0b2e) (w 0x11fc2da87950146 0x61c28785bd080a 0xf1404487a30cd2 0x2d40f187a10f36)) (q (w 0x61e29080b48147 0x12b2106c2570169 0x31fc1f3838317b2 0x102a125c03d0102) (w 0x95e18581fb142a 0x95c1af826104d9 0x1afc23886cb0e1a 0x18ac2a68a450d76))) (q (q (w 0x27442a6825795fe 0x8340c38405078a 0x2d40f1879b0f2a 0x22741b4420d8146) (w 0x2d43cd84f304c3 0x61c483825684cb 0x78c3cd83c51182 0x1e5413280b509ae)) (q (w 0x836051820d1746 0x1c7c12bc29b1811 0x31dc41c86eb08b2 0x16dc0a9878d19a6) (w 0x13ac39c8ca916fa 0x15345f7890713a2 0x19dc3ab87950a96 0x78c3d0820d0f1e)))) (q (q (q (w 0x28c29080a3016a 0x177450f40a3816a 0x8340c387a2841b 0x61e0f187a10146) (w 0x1e84051820d0731 0x31fa132c0b503c6 0x2f6425680dd0bce 0x167404283e70706)) (q (w 0x1bac35387031072 0x274455084710d76 0x152c2a68bef120e 0x4643ca871913ea) (w 0x1e3426780f9022e 0x1e8c315818704ca 0x1e6c1e28089041a 0x11dc21380b5000a))) (q (q (w 0x3760f187a10146 0x5d409d8cd316f9 0x21401b83e682eb 0x191410540378e32) (w 0x125c30786130b6e 0x283c0058449025e 0x2c1ce83e700c2 0x16741258175006e)) (q (w 0x1bac05487031072 0x2a8439c84710d76 0x13043ca890713a2 0x143cd83c50eae) (w 0x109c1fd83f10a86 0x111c0f187a108ee 0x152c2758bef0a9a 0x28c044853d0f46)))))) (q (q (q (q (q (w 0x1baa01bc0b50a1e 0x16743ca883913a2 0x251454987190066 0x109c0028bef006e) (w 0x143c0f187a108ee 0x22406e853d0f46 0x1e8c59580b50146 0x2d404480dd0a7a)) (q (w 0x14f450f40058146 0x9c25640378bba 0x194a051c1990716 0x10cc1e640dd8ba2) (w 0x4be28e84510c9e 0x151a0bac04d024d 0x15ea0c3c51d08a2 0x6663c789931906))) (q (q (w 0x2e620f1c0e90541 0xb5a065c4e10196 0x19ec200420b822e 0x143c9420d8536) (w 0x99610d857a8497 0x9b629885351745 0xd7209dc13b06e9 0x2aa435042a1842e)) (q (w 0xc2e081878c85d7 0xd6e44b89790a51 0xd641ae821708a9 0x1baa1b4c3270206) (w 0x3ec080868515a6 0xe664068bf48717 0x112c375439d873e 0x2b4232808c87bb)))) (q (q (q (w 0x2fda046c09f0162 0x18b42b58a2b084a 0x2b6214872e813f 0x89617882250491) (w 0x76a124c86b1231 0xf3c2f8839f1862 0x1d12178c07907ee 0xfa63cb83e781c6)) (q (w 0x32f21fbc0230725 0x306a200c0fb0202 0xc84344444781f6 0x2dc3fd44498656) (w 0x116e04e86fe889b 0x1dba1dfc3bf17ad 0x2dc4024465803e 0x120605b877e88ef))) (q (q (w 0xe2446144978efa 0x6762dd819c897f 0x40c31888470ead 0x13061a28759063a) (w 0x7c3b785971501 0x13062608340898b 0xd746a689c9013d 0x1d5c547880305f6)) (q (w 0x1d8c4b987690ad6 0xc7432584c50ed6 0x13ac10e44c58eb6 0x1d5c3b48389095e) (w 0x19a43b189730ebe 0x214a00fc01f0ede 0x1386316898116ca 0xa7a262c4c5003d))))) (q (q (q (q (w 0x1abc33f85a30936 0x14b603480710d52 0x1e722a0c2db1715 0xbc62df82f10b02) (w 0x1e6a2ddc9fb1395 0xbc22dec07915ea 0xbc62fb85fb078e 0x1afc63f84990959)) (q (w 0x16ea2e8c6df0dca 0x25f42de82f1043e 0x12ba178c2731262 0x98c30341e383c6) (w 0x16bc01388ad04e6 0x19042ba8b17053e 0x1e541c4861d0c3e 0x23cc0df895c8b7b))) (q (q (w 0x16fc13985f10ee6 0x16f43288879115a 0x1e4c3ca862b0bd6 0x2d61978543016a) (w 0x11922dec4e70be9 0x94405245e79502 0x9463368b6c814b 0x16a2f8c60908c9)) (q (w 0x14246a9405b8a66 0x4de26881368c0f 0x358a304c50b1a05 0x100c017460f8cda) (w 0x2b631c80ac805f 0x349a322c3890d55 0x18ec605465b81b6 0x1a8e33b8d408d43)))) (q (q (q (w 0x2b72353c409174d 0x3ac10e463b8c76 0x1aae3378d5e843b 0x131626084c51111) (w 0x2d1a36bca9b1375 0x3c22d46e78ce6 0x20245db880a8dff 0x1dbe05b87f28e5f)) (q (w 0x41c63f47d38ffe 0x2ca401c129024e 0x31fc3b640b388ba 0x200c03880690d1a) (w 0x112c297869c88bb 0x8dc0b1815f00d2 0xcbc49681271392 0x9bc22a4163915a))) (q (q (w 0xb0a11bc3291102 0x3132173c2e705ca 0x19ac2b144558cf2 0x1214637469d8a6e) (w 0x200e05b87f48edb 0x1f9c0b180f91345 0x4ac33c848b0f8e 0x14c45aa895b0ac2)) (q (w 0x1a7440f8c99103a 0x5ac05b88010a12 0x58e23d876c8257 0x2fc437d88d91025) (w 0x21b432a88310c7e 0x122e3f3832f080a 0x6c4379826f08dd 0x17245f886bf10de))))))))) (q (q (q (q (q (q (q (q (w 0x291443686550c7e 0xcbc40e80a90a86 0x122c40983c5103e 0x31bc20286790f8e) (w 0x15842b4850f0a6a 0x1a7440f812b02c6 0x142409f85431932 0x4ae05b880102d6)) (q (w 0x16f2237c13f0915 0xe24131826f00a6 0x56422987e917e2 0x16f6075879c8917) (w 0x122c59286fb0835 0x107c40f8c1308de 0x1f9c09f8543103a 0x16f420283f109a2))) (q (q (w 0x11be05b88010256 0x14dc17c87d7103d 0x11bc33a860710fe 0x207a237c0b71002) (w 0x107c318850f137a 0x19e45d987b30aca 0xfc423787c7005a 0x2dc400816b0a12)) (q (w 0x4a422586bc88df 0x9bc3ce80eb05f6 0x22b43eb89c904c6 0x207c3e3848b903a) (w 0x181c2b2866b0cf2 0x58c2378c6f0a6a 0x13443f3816b0a12 0x58e05b88010256)))) (q (q (q (w 0xb43d98b450f39 0x107c40f848b0f8e 0x58c1fd85310c0e 0x200409584d10fce) (w 0x2002095c7f5016e 0x276c3e341639006 0x25bc43f816d103a 0x1f1a237c12b0e5a)) (q (w 0x11bc17c83170fae 0x11be0b18537103e 0x107c13b88ad103d 0x5b424187c7103a) (w 0xfc423785630abe 0x58c095872d0a12 0x1f9c04c829c88df 0x31bc29a81370abe))) (q (q (w 0x1cb4284815708de 0x207204cc1630256 0x4ac396867513b6 0x19ac40f86790f8e) (w 0x35143ce40998132 0x58c26887f50fce 0x266095872d0132 0x1622095c2f910fd)) (q (w 0xf3a09bc23b0486 0x69214ec3d1072e 0xb0c15f82ab150a 0xf8c20e8abc834b) (w 0x10762e883b2872f 0x11be31681ab1075 0x35ea245c6711469 0x21dc25745bd983e))))) (q (q (q (q (w 0x97e029825e8ba3 0x12bc14f8413115d 0x31fc56446078712 0x1bce0df888c8d3b) (w 0x1cb60918d730251 0xf423b6c3a50979 0x1c3c35f844b0c6a 0x1e5231ac5d30e1a)) (q (w 0xb43cc846713da 0x1e4a3f4c0050f26 0x1fa43c7800505e2 0x32a44b147e98f2a) (w 0x35c07288db09d6 0xe242f5814f1186 0x1e3c33c80050f26 0x236c0d48606829f))) (q (q (w 0x17cc1fe8a691262 0x27b4229814f0b56 0x1fa43c680050f26 0x119c4f6414f8f1e) (w 0x143c9814f0f32 0x1e54002879305e2 0x1aee35d8994829f 0x24e23f4c9fb188d)) (q (w 0x12da401c3791ae2 0x30c40ec44b7820a 0xa4c143418d831a 0xa4e0428aba850f) (w 0x1e3a419c4510a99 0x2c143cc802d016a 0x143c987a10f36 0x16644c540b58f46)))) (q (q (q (w 0x1c6408c88989073 0xb6c14b820b1822 0x223a38cc599037e 0x318c30e8575196e) (w 0x194447182f90f32 0xcbc00287d715d6 0x20e42df85d90c56 0x1c643c785eb0f2a)) (q (w 0xe9c3cb80b50f36 0x5d41d940b58f46 0x10a44e686eb0dc2 0x13641634175913a) (w 0x5e45a142c78c7e 0xb1e16386e908e6 0xb1c25f8a971425 0x1e64016878f150a))) (q (q (w 0x2384214889d02ea 0x1e4c471852300f2 0x1dcc3cd814f000a 0x15f41d38795016a) (w 0x32ca05ac7a30c56 0x3e40df81ef0516 0x1e4c07c89151132 0x46410441759132)) (q (w 0x1e3a239c0890416 0x21ec3d084731622 0x6fc0ba819b0182 0x1d5c69180b51132) (w 0x18457140c1816a 0x1e3c18e812706ba 0x3042cd896d18fa 0x6fc05a889901f2)))))) (q (q (q (q (q (w 0x1b042d187948183 0x1e620bac26f04c6 0xb8c0ba8bff07aa 0x1d5c2df85e30422) (w 0x5d609380690246 0x5d45c083c11109 0x1d5c44482d901f2 0xb6c3c781bf016a)) (q (w 0x5d600287930182 0x9dc058815b06b9 0x56e2358b4900ea 0x6fc0ba8b870e3e) (w 0x1e4c06082db0f1e 0x114c2fd4175800a 0x311c19585d50b5e 0x15f4223835d0e1e))) (q (q (w 0xb6c3c780b50c96 0xf0600287930182 0x1e64120c24107a9 0x1e3c05a83c117fe) (w 0x143c980c105b6 0x8bc44482d88783 0x79c0f581bf0eae 0x3c20f5c0b50182)) (q (w 0x17d42bd88e30796 0x1ce404781eb0b56 0xd640ca82f905fa 0x19fc3458c470d52) (w 0x1c7c08080fb088e 0x72c002879302b6 0x98c13780f902ea 0x1e3c3cd801d0782)))) (q (q (q (w 0x3c63d080c105b6 0xd6421b843914ad 0x1c3c35e8c470baa 0x9bc131844701e2) (w 0x2d4325857d0782 0x7406082db0f1e 0x7aa078c79b0f42 0x311c2bd85ab14b6)) (q (w 0x14b4471801d032a 0x23c09389c90896 0x5d4091879511b6 0x1e840ad871f01e2) (w 0x1e3c00287930f36 0x66406081cb05b6 0xb6c002879511c6 0x257a047c0c10f36))) (q (q (w 0x16bc1af85fb0436 0x564050417584de 0x3245fc826302be 0x1a6c224867f06ba) (w 0x2b2c28a80d88143 0x1e64233854f15f2 0x6542bd85ad07aa 0x1a409180a10d52)) (q (w 0x2863cd812702ea 0xb2c05088e30f29 0x56c00e80f1011e 0x1e3c00287930f42) (w 0x2d406081cb05b6 0x1b9421483b2811f 0x47c63f83cf07a6 0x14b431187d88193))))) (q (q (q (q (w 0x3c6094829f00e2 0x32520ccc1010191 0x16ac2f983cd03d6 0x1314048835d0af6) (w 0xd6417c88db0e3e 0x12c40cc80a1063a 0x238c07880e90afa 0x56c0478a670f2a)) (q (w 0x143c980b50f36 0x30416d878f0f42 0x5d40ca408f8396 0x664093852d011e) (w 0x12c42be80f101d2 0x1e843ca88e30f36 0x30416d878f0f26 0x2d44c680050396))) (q (q (w 0x53c3cd408f8112 0x2ed404787730f42 0x48430840a1816a 0x175c33485b70c92) (w 0x96413982f90f42 0x1e3c3b9835d06b2 0x28418e84c5068a 0x1922047c0b5011e)) (q (w 0x16dc65b831d14b6 0x2a54337803707aa 0x2b5a050c7570cde 0x142421388db11ba) (w 0x143c984eb196e 0x16ac4718a36816b 0x318c05a86490f36 0x2d62a185eb000a)))) (q (q (q (w 0x2843d187d705f2 0x253a050c08f0f3a 0x27d432a82170c7e 0x18b445687d70ca6) (w 0x9b43d18405065e 0x1e74050850f0a6e 0x40463f40a1811e 0x1bac2258129024e)) (q (w 0x2cc4db89c907de 0x143c980c195a6 0x2840adc799029f 0xb3c5c3403b8076) (w 0x1c7c267859f14ce 0x16fc262844316b6 0x14dc42483d5083e 0xbc43b980c10f32))) (q (q (w 0x2243d080050f26 0x2362050c08f0076 0x21bc4ec879b09f2 0x1e4c293852f0c3e) (w 0x1444b882914ea 0x22b43eb826f04c6 0xcbc3d0879d0c5a 0xec05087a310f2)) (q (w 0x162201dc795011e 0x4dc1ae82330472 0xe34662408f8c5a 0x146c25e8105093e) (w 0x53e0a787948143 0x1e620bac6771925 0xec3c7814f005a 0x53e0ad87948077))))))) (q (q (q (q (q (q (w 0x1e5a0adcab311e5 0xb1c0f14199913e 0x6340d28107085a 0x1e419489c70b7e) (w 0xb1c4178650831b 0x2274542818d0852 0x238c561852315ea 0x150c318879d0f36)) (q (w 0x1e5c3c683290bd6 0x1e3c3ca814f016e 0x1dcc03c83c50076 0x269c50880a2831b) (w 0xaac34486bd0d52 0x85412d86250c4e 0x229461e88a7057e 0xca403c818d0356))) (q (q (w 0x1e3c3b987950f1a 0x222051c24b0076 0x216a0c6c14f1092 0x175c0c641a58076) (w 0x2bba051c0a30f46 0xec3c681e38356 0x1e3c3b980a30f3a 0x236c47180f08147)) (q (w 0x140e687930f2a 0x19bc05181cb0f36 0x53c29b85dd0bbe 0xf4a0e6c18d0112) (w 0x1844227848f1962 0x1e6c471809b0b56 0x1e320f5c793029e 0x83e3c7803b041e)))) (q (q (q (w 0xca43ca8a5b0169 0x1e343ce81cd0f46 0x2d601d878f029e 0x194408380c91251) (w 0x326194863110ae 0x123c1e98ae90e3d 0x3242df8613089e 0x238c1078bb10736)) (q (w 0x22433a87930f2a 0x53c3c68005074e 0x2d42cc857d0076 0x184a064c78f0146) (w 0x175c53181a511d6 0x3243d1866f0d56 0x1e3c05180b50b32 0x205438f40a3829e))) (q (q (w 0x53c29b844f091e 0x1e6c53e8396816b 0x1344638859d0b7e 0x19ec01d878d0c62) (w 0x53c3ca80b70f2e 0x32609080a3052e 0x53c3d185dd196d 0x1e7414b80c903d6)) (q (w 0x2dc3cb85370922 0x1e5401287730f46 0x960a780a30cf6 0x1e4c05a86e7165d) (w 0x1e5c29b80251652 0x19ec3d18795016e 0xec3c6814f0146 0x28c6c98b2e804b))))) (q (q (q (q (w 0x2d601d878d029e 0x16d42df820d1965 0x40c4d586210cb2 0x2d4287826d0676) (w 0x28c0a786310f2a 0x664012803b0f1a 0x2d6012803b0f1a 0xec3c685310331)) (q (w 0x238c06840c9829e 0xf4c0a780a30cf6 0x298c38f80750192 0x1e4c05a844f091e) (w 0x28e0028025029e 0xe1461181b310a9 0x189c29785270952 0x26ac3298651047e))) (q (q (w 0x18c40a48681138e 0x1e342f581030676 0x28c27580250076 0x963ca80050f26) (w 0x2afa051c1071971 0xa3c3ca40b587f6 0x16ac1c48a488193 0xc44324879b0f2a)) (q (w 0xc7412980c90a12 0xf54335818d0f26 0x1e343188757000a 0x2243d1814f0076) (w 0x48601d830a8193 0x86432640c98192 0xa3a0c6c5f50bf2 0x6663ca813f0242)))) (q (q (q (w 0xc741fe8b0d08a9 0x53c42b884f0f1e 0xec3c680c90f42 0x238c2ba41a5804a) (w 0x68c16286250f36 0x1e3c1fe85ab0b2a 0x32d40d288790b7e 0x53c01d878d0c62)) (q (w 0x1ce400287930f2a 0x8dc06480250332 0xec3c680c90f42 0x322090c121004a) (w 0x66601d878d0676 0x113c1e883e10799 0x143c293816f0aca 0x2d240bd85c70e3e))) (q (q (w 0x19e408189ab109e 0x4841de8cb7073e 0x1e540cc89c7029e 0x943d080c90112) (w 0x1e3431880050f26 0xd3c3c740058076 0x943d080c9000a 0x12b2002c03b0f1a)) (q (w 0xcec3284089915e 0x1e3431885830c3a 0x1e74090839f0076 0x9400280c910f2) (w 0x962228056800b 0x2fbc2a682170b4d 0x2bac50589af13ea 0xee197835d0fae)))))) (q (q (q (q (q (w 0x1eb402bc8ff0009 0x81a064c7ef005a 0x243c61e41218662 0x1f520a7c2590536) (w 0x66617c831707ce 0x1b5a0d2cbb51001 0x3420e6c4890b2e 0x14e454640d18a66)) (q (w 0x47c0ec41eb8a66 0x83631889aa823f 0xbaa107c0fd15bd 0x18fc06e42198092) (w 0x92e0d586a0846f 0x298407089a713f9 0x224a070c0790432 0x18645bc42198cea))) (q (q (w 0xcdc65542539062 0xa3e29d80b484db 0x7220eac2b303a9 0x3234306424d849a) (w 0x2d3c39842ab8c2a 0x5dc08f885e858f 0x2ac19980fd020e 0x47e0d586311176)) (q (w 0x17340d788f10489 0x269a0bbc339047a 0x2dc3fc423d8492 0xb2e07587f8848b) (w 0x8ec66742cf935a 0xb9e16282c305ce 0x2012175c53b0995 0x41c1b842f1848a)))) (q (q (q (w 0x126c24c8023080e 0x241c091854f0252 0x13d4072890310c6 0xc2e215854e85fb) (w 0xbda199caa507e9 0x1217bc2110982 0x5a416342cf859e 0x16c469842c78f12)) (q (w 0x1e2462c850f17de 0x148448387f88673 0x31843818339104a 0x3ec080806f0cfe) (w 0xb1c3a781230252 0x1e2416787b70596 0x1952163c80f000a 0x26bc2a584f307da))) (q (q (w 0xd1431688250a42 0xb5440e8213063a 0xb6c08b889917c6 0xb4405284ce8673) (w 0x116c0de83bb00be 0x13cc51986ea80bf 0x205c2a584470ad6 0x207429089af0246)) (q (w 0xd1444c88251826 0xb5400e82db063a 0x360407582db00be 0x17e09a81690672) (w 0x4a408080210d21 0x2a43438b271392 0x17c3a7817309ea 0xb1c0e587f901d6))))) (q (q (q (q (w 0x1fac16787b7000a 0x2f1202fc2f1101e 0x2adc285873f0b56 0xb6c29d88170f12) (w 0x11941b7825118b2 0x331a052c245100a 0x297c310861f181e 0x2fbc4e489fb0dd6)) (q (w 0x48c08089b70a42 0x253c68f83728153 0x20745f182130512 0x2a43c482db1132) (w 0x27d45f789b701f2 0x209431585210246 0xb3c3db8317014a 0x2bf452340a58596))) (q (q (w 0x6e40fd85b0858f 0x1cfc0eb87050d62 0x28b40c584470d06 0x15f41bc8259102e) (w 0xc3c3c485e5130a 0x2adc202834508ca 0x9144028c590a76 0x40407d87b704a2)) (q (w 0x8041278c448373 0x2bdc1a880f90372 0x209409187b7068a 0x2943a782c715fa) (w 0x1fe416582cf06a2 0x17e002805f101e 0x29608c811708b5 0x17c0dcc02d0f6d)))) (q (q (q (w 0x14dc54a405f859e 0x165c1dc8032858f 0x2064071873e8067 0x2002167c7510f16) (w 0x27aa178c62f0c5a 0x138c2b443398522 0x3ac343434f8ace 0xdc63f78bfb06df)) (q (w 0x1d0a1b9c44d100d 0xf8a1cdc745016e 0x46408b836d0702 0x641bf83e286db) (w 0xdb44d189f9002a 0x156a1bfc4d100da 0x16742f843b38b2e 0x2bf43f643bb85b6))) (q (q (w 0x16dc18a8aaa8783 0xd143f685210cee 0x1f8a18ac75f18ee 0xdbc3ef43cf9352) (w 0x1dec3f280050316 0x1d7c1e787ed0c1e 0x192469c87e4879f 0x33bc3a043e18ef6)) (q (w 0xf8417c8317130a 0xf8633b875f0ef6 0xb6c14b813b061d 0x4a407c804107c2) (w 0xc5433b875f0246 0x4ec07587de8277 0x1f8c1e784eb000a 0xc5616d88728277)))))))) (q (q (q (q (q (w 0x4ee016813b00bd 0x1ff21e7c33d10dd 0x12ec34343e18762 0x20243f8818b07c7) (w 0x26a43fd43ed8f02 0x26a419988188857 0xb41f6842b01d6 0x16dc324800509d6)) (q (w 0x10ae02f867718ee 0x1bcc0df83db0b21 0xb6c2ce86a30556 0x31dc54c85b70856) (w 0xcfc02f86770276 0x36460742ab8686 0x5ec4d48bef1ada 0x15ac0d68d4d135e))) (q (q (w 0x18ac29083b30e2a 0x1da43b8814b0316 0x4c3b383bb0ea6 0x36618e8017001a) (w 0xd0c06c89850555 0x1409d802d00be 0x10344a7886681b3 0x26bc5178a37031e)) (q (w 0x1fcc63980a88557 0x16ac15580a98f06 0x20aa155c4eb0c92 0x62c35e877d088e) (w 0x28dc33e818f0056 0xaac054856b145e 0x16ac2db821105c6 0x17c33b84eb0c92)))) (q (q (q (w 0xc5460980051352 0x2a602f867701b2 0x12ec1f184eb19b1 0x1e04404818b0fe2) (w 0x3ac3fa42ab8cee 0x152c2758cd9067f 0x2a43c288130a42 0x19dc06c83150556)) (q (w 0x2a602f802d000a 0xe4c20586db193d 0x1924275836f1a5a 0x16ac20784251a9a) (w 0x2edc0c5856b145e 0x2a43c58819103e 0x36418a8c13000a 0x712054c05f0cee))) (q (q (w 0x6b45178b4f081e 0x1ffc5fd8727176e 0x13ac1b741c58efe 0x2d3c395818b19b2) (w 0x18042c542ab81d6 0x4740a683b90c92 0x2f2406981c302e6 0xdd414d8a9905aa)) (q (w 0x4762cb867712ca 0x1dfc3ff8be10fdd 0xb3444184ce829b 0xedc0a683b90b22) (w 0x19dc18a86490b56 0x53608e83a70b2e 0xedc2c882cd07c9 0x139408e85970772))))) (q (q (q (q (w 0x2f240a684eb06e2 0x4761d38677062a 0x140c117800f033d 0x1854246817302a2) (w 0x338c2db83390c92 0x47454c81750422 0x2a42cb8677062a 0x4ec06c8005005a)) (q (w 0x165c54540a980be 0x1ffc1f4873e823b 0x26a46ae414d8efe 0xb42758151859e) (w 0x103c1574175800a 0x26d463082b906de 0x62c5db80e3084a 0x206440f87510ad6))) (q (q (w 0xfb460989a90f16 0x14016825702ea 0xc5409d811d0462 0x13ac02f867701b2) (w 0x1e2c15587fa82eb 0x17c33b83ed1352 0x14016817509d6 0x19dc06c83150152)) (q (w 0xb40a8417580be 0x4740ba86490b56 0x36418a80a90276 0x546002805f0cee) (w 0x13bc0158a330d75 0x15ac51b84f509ee 0x1e143c18737145e 0x28bc071874a8387)))) (q (q (w 0x1fca157c18b19b2 0x70c157874909ea 0x474609800502a2 0x4ec06c83150152) (w 0x19dc0ba86490b56 0xc540168d5d00be 0x364054811d000a 0x5d432485ab0276)) (w 0xa8c05f0cee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,52),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,17114398883),(18,126457260597391),(22,15101075639),(23,557138912068617926376648736870),(25,72846304000439192561197189),(26,18135842856281024290144260),(27,140203907539151),(28,119861130412236),(29,572022030372421697),(36,53331481927688),(41,572022031244599355),(43,696375),(45,140202833830104),(46,1035941177416278183),(47,131954348261448),(50,2398315446753523048456),(54,123709488226505),(63,486445391383273513),(68,25692551701197325070286852),(69,1278101),(70,5435965562736259444524163035881476),(71,56629546983471),(73,62871706577752443885592712),(76,126458937974886),(77,486445391383535689),(78,80273342496881),(79,31133566358615309953417220),(80,4353895525489427800140),(81,40135865565191),(82,1080982120351064196),(84,628931877564569611621419057224),(85,463901001746030614),(86,56630687965263),(89,53332018831433),(90,9445881515601102094555),(91,712789),(92,162179173105668),(95,62870636653085369849487502),(96,6510256201),(97,77380661380308926490812592),(99,30829748429675369062522886),(100,123709421002838),(101,28715161434176124608938005),(102,508942496182009897),(104,1153061707440676948),(108,9371815289188177018952),(110,906210496653208166023113195598),(112,4685909884021946785821),(120,30528513220562076968484884),(121,572019281996062790),(123,77077913371520365246292130),(135,1819489987679658030),(138,56630687752199),(142,1085494517279678639),(143,572013781216305193),(144,2089244186245757611359441625718788),(149,1153054009516597309),(151,38387896309796549073379396),(152,999920078253432979),(154,10134134837),(155,531481385576685615),(156,572024230805119023),(157,900826040628019272),(158,1842007985816510510),(160,4161200181),(161,418870503634346005),(162,1543667719),(163,9445746393866841956512),(164,67624126308374),(165,80273342496855),(166,7895963154054241763381),(167,596751783588143081378776801321),(168,628931877564569605023946637384),(169,8523595831),(170,7932969247590541787283),(171,1153045214363582679),(172,52232104517700),(173,67103315764159089451073609),(174,6375858184),(177,15436791910),(184,1753251),(186,628940340229796877708676694088),(187,4686004476106796056623),(188,1819524072808636460),(189,69825297104947),(190,224307217989731),(195,572010485164662857),(198,279807697290302658488111005712),(200,486444291670253573),(202,10773132750418941878276),(203,10773348923201055662084),(204,7896075762185391235125),(206,1153042464644800685),(207,11275640964),(208,11544076420),(210,9408924962762563305558),(214,56627600588807),(216,34156176249234388490338350),(218,10846928735012546469894),(219,572013783632502857),(220,1080987618579972150),(226,64683730103966404218257461),(227,1035923583082487942),(228,1035927981531652230),(230,77077913371531360362569890),(234,18438074320190232779202568),(239,34156250045217882449068076),(240,382837857251065897),(241,56629211357225),(244,454899300049502253),(245,9408852910117939150934),(255,2361457992901016780828),(258,4686004479958308077606),(259,2089231806845364757556692634476548),(260,7932757550916841644097),(261,968375087236694163),(262,4161200178),(263,255033179546539802133392449540),(264,102266259734690),(268,8892344075504450142413),(270,9445723813188353949749),(273,8892402627796626940069),(274,105016045478050),(275,382838957366747165),(277,6715272442052011352117),(278,1153054010523525293),(283,906210496505607186337577525326),(286,218256749535255),(288,1148541614466539568),(290,16107044951),(291,1035927981732978822),(292,3691421701),(293,495452587550908438),(294,1035932929870848134),(296,140201625657527),(297,314470925601283958557255327788),(298,16040190086),(299,77380144655278989489971345),(303,172883050740094668620151938559754786684972),(304,4685927911617079189581),(306,486444289657118765),(310,252558810625198520023753236484),(314,382846104058011670),(319,628941550078075305860471005377),(321,633883637574137173534135525521),(323,1085469776657268881),(327,9445881515601102069975),(329,70125667467949770584432773),(334,97926681115942210632744964),(335,454910297112125460),(336,35738289152045),(337,454910297112125493),(341,1153000675148734505),(351,34088551759894),(352,572008833883758630),(355,77380661308241984993198242),(356,572019281593229374),(357,131948911960085),(371,292173194335214081405333241878),(372,15502860341),(373,1148538315999994006),(376,15436791927),(377,21103888037226468518463992566844661832),(379,77076142290417460775764122),(382,53332018651165),(386,1819524076029878325),(389,53332690042959),(390,869298643609600157),(391,9445602261084029599904),(392,103915527094429),(393,7379562367347023413268),(394,77380144655278989490184361),(397,864796144500572316),(409,454916894853079060),(412,77380144830927622167339181),(415,126450682732565),(416,1148524020670759074),(421,27203708975713965157236780),(422,105565935550637),(423,9445746396066469249184),(427,35665710034617308832768041),(429,55617339886213690410459230),(432,46732801130504),(433,100064081641525),(435,1148545463832207567),(436,532535),(437,631418941461512557183219908808),(438,4706053883131596377779641322233988),(439,50583239565348),(441,17047404670),(443,1144000075715485717),(446,1476534279),(447,4706076166052303528145285402607748),(448,896305396087570564),(451,454917444944371785),(453,3579073716052457349124),(454,180229),(459,8560284664480096919750),(460,28110846098318650583334940),(461,14362574876),(462,60147491025595662605033500),(467,1892439),(472,15033172055),(473,1085494517279514710),(477,8892235973168259735715),(479,1044962121572868231),(480,9371846762701945110557),(481,1035941177416278150),(487,38386715538020300621299756),(490,140202833797310),(492,405370700942639145),(494,3320765255824995139593),(495,4899397649),(496,15034138720),(499,963856087936049173),(501,255033179546553315131432206357),(503,224306412503116),(505,923326993851793540),(506,454914145604190228),(507,11953868503918762827785),(508,932334193106534532),(510,129757473153181),(511,986377388634980484),(512,292768613348335620),(513,119860593524899),(517,55531914371117),(520,554007632735428646),(523,8560262140434176327816),(525,414377900197380116),(526,252565763055637105694443339782),(527,9408920467961378693326),(530,531481387657347079),(535,53332622827535),(541,1148536666665394383),(542,1148550411634589889),(544,6510313559),(547,26642407428),(548,213859374194732),(549,218257957208073),(550,17046683735),(557,131951194325124),(558,224855832731703),(560,67103352950414751847989380),(562,1966243),(567,463909248217456662),(568,33853243727977340482420752),(571,131955757547605),(576,117659019157544),(581,77077913376038258994585776),(585,68010268698602296885616785),(586,14362787894),(587,14362673192),(590,51133398310982),(591,64877494984723),(592,14757823148216879308818),(601,161082346160172),(603,6308945990),(604,55617339782623201728381015),(605,123151745458197),(607,486444291267928137),(608,140200686117036),(609,14362869824),(610,140200551833772),(622,4353873005292334759986),(624,110621361578704934185582662),(627,4021840609816753848364),(658,131948912222229),(660,572019281996005414),(662,1319610221861609481),(671,5704687624),(672,106115154436265),(681,508967237811183693),(683,9445881440274957778966),(686,405366852517289988),(694,4353895527686773112879),(696,3726688205987186515988),(703,36876591429803774273183794),(713,8781695141207319584934),(724,53332152950839),(733,382841705675980841),(734,123325043930958643830816797),(744,3394583758416736583686),(754,9445881515601101832366),(755,127558852305022),(756,1144045712428351662),(769,15052921508301967499268),(770,117658213842997),(771,269901457077455982749745725444),(772,9445656305929161031837),(775,9408924951217222000802),(780,572019281391935567),(781,486444288650149893),(794,2555860942179922658159066190561298),(797,463924641380319239),(798,77077323035168261293711508),(802,454914145604149284),(810,69826371108926),(811,46733808074805),(813,3557064723),(831,213856219611140),(833,216055242866692),(834,218254266122244),(835,414377898519330836),(836,213858904293420),(837,222652312633348),(838,224851335888900),(839,59380406575172),(840,21762140573662811898560516),(842,3252489),(843,3350793),(844,3318029),(846,30830781623002576042762246),(847,531481387455406087),(850,3318043),(851,3431499767861364768796),(853,1148550411634614491),(854,3252517),(857,3252519),(859,3350823),(860,216057927548972),(862,217707194990636),(863,216060075294796),(864,222105241501740),(865,224854020571180),(866,454910296507981865),(870,2751643655),(872,3350845),(873,80273342496868),(874,34155696597859675224481820),(876,3252549),(877,3318085),(880,3252551),(881,3318087),(884,222657145061452),(885,217709342736460),(886,900800198816596040),(887,80273342496852),(888,864771401797632064),(890,1143994578694602878),(891,3726625148993387438100),(893,3542193746400837730332),(895,8855419053362740609158),(896,963850593599782998),(899,2990429),(904,819735405523927094),(906,1035908187637710950),(907,1008886589873487968),(909,657604719426961424),(912,54429382639636),(918,224855966687252),(919,8486511133004046704681),(922,9372026980913873797318),(927,486444288650321940),(934,508950742452011053),(938,140752253198397),(942,47833118335029),(944,140203706032311),(950,56631359103049),(951,819287),(956,77374979080490209713233961),(963,463926290647785513),(968,454900949786730532),(975,30240126828573),(979,454900949786730537),(986,436895897461628957),(989,7379355228705554505748),(996,1787975784867209222),(999,18135842856279375626797062),(1000,35737685065757),(1001,1753188),(1002,32989040254996),(1003,8523358268),(1004,88255311515560969450618884),(1005,69823350874141),(1006,27203708975707365268570116),(1012,382841706682613801),(1019,37936372719621),(1025,5192928266292470737374171620442257),(1030,51132458672198),(1037,123615321566895229081010180),(1040,26391030824967),(1041,5838807047),(1043,4362567735),(1044,572024230469492798),(1045,5704687638),(1046,104465954168852),(1048,69825297276990),(1049,53332622827593),(1050,46733271146546),(1051,46733271162933),(1054,77077913321968672837968022),(1055,9445881505702947012790),(1056,727944410211966414434402107398),(1057,69825901289545),(1058,15052998081041377378381),(1059,531458844581601302),(1060,140203706294487),(1061,8892235968219517862033),(1062,572013783363928119),(1064,1013428127551529110),(1065,531485236082286662),(1068,574474000446768720772995268740),(1070,1040450275608436886),(1071,30240126828564),(1072,1819524072808611881),(1073,53332018757661),(1076,869299742986715220),(1077,30240126607365),(1078,69827176415294),(1079,3320765255823988736044),(1080,4353895526038445301828),(1082,7933005284632488460420),(1086,1153054010523623612),(1087,1153054009516851357),(1091,53332488609865),(1092,1148522920622260386),(1093,56631627382820),(1095,140752253845613),(1096,38387748713328161289912356),(1098,46733808001044),(1099,572019281996005438),(1101,67623522172948),(1103,8523538487),(1104,255036504018761268568699232277),(1105,72846340961476933524832328),(1108,62126769537041),(1109,414377898989232148),(1110,8523358256),(1111,3136320334185749331972),(1112,1153061707239252167),(1113,32989040255012),(1114,30226466255621554296102916),(1115,4686004449718382747689),(1116,807172572984494191654445105224),(1117,531458844581601318),(1118,571992890495377446),(1119,8265006101027963199541),(1120,8523620432),(1121,486444291267928132),(1122,454892702644117542),(1123,436895898602479645),(1124,90713266470932),(1125,900825484295184448),(1126,62128917282889),(1128,712712),(1129,3557105669),(1130,62128917299217),(1131,218257957208068),(1132,454914145604223049),(1133,10469679125),(1135,269893900553137056182186655785),(1136,40136872591401),(1138,1823997983205769222),(1139,1237012),(1140,900819986737045558),(1142,508960089106333737),(1143,46732935602212),(1144,56628540219439),(1146,4899266567),(1147,1122324),(1148,4169419059958408093734),(1149,382843355278901268),(1150,46732801359908),(1151,5704704053),(1152,50583239294995),(1154,508942496182009901),(1155,53332622876701),(1157,1967624014094070759004298413441052),(1158,14966071388),(1160,4899397639),(1161,9445881440274957778999),(1163,572019281995980887),(1165,1035942826683719814),(1166,3556950035),(1167,1000271571706995785064201109508),(1168,454903698095939622),(1169,8523260544995784310824),(1170,531460493849042982),(1171,35738154770449),(1173,21441953300487),(1174,62126769553425),(1175,9445818464106941358256),(1177,8523620407),(1178,531485236082139206),(1179,495452589698629654),(1181,572024230469492830),(1183,31131795439656287464644612),(1184,38387748699818460912869414),(1185,1040455223679312073),(1186,972895730301067411),(1187,1153061707440644286),(1188,1148541614467588279),(1189,224855966539780),(1190,531485236082286630),(1191,38387490413869084560539692),(1192,53332488593477),(1193,752166016339730530),(1194,1148538315932352583),(1195,9445746394416463552672),(1196,77380144799408473029337248),(1200,62127306473489),(1202,8892199939423438389408),(1203,463926292795432998),(1205,35667112149316840926707791),(1206,1148524020201087142),(1208,454910296508039221),(1209,10939441173),(1210,1153061704688918703),(1213,572019282331623472),(1214,40135395975204),(1215,995408780232728640),(1216,56631627399206),(1217,9445579698001150713924),(1218,106115557081250),(1219,35737819324445),(1220,127006881923183),(1223,454896551270432809),(1224,100061262823445),(1227,454914145604149277),(1228,508960089106317320),(1230,62128917225549),(1232,382843355748802580),(1234,869296994543485073),(1235,218256749289476),(1236,8523620444),(1237,64875347238962),(1238,450580),(1239,572022030372397118),(1240,1837530776884428881),(1241,29140346839060),(1242,2751700997),(1243,6510305365),(1244,1947334176850331013301685891407900),(1246,69826907979831),(1247,292763115253374996),(1248,62126769537065),(1249,4021840617514677665836),(1250,9408924967160811716770),(1251,64875347238931),(1252,696339),(1254,53332421550148),(1255,69825498669085),(1256,69825498669141),(1257,454892702778163205),(1258,3726535066004918345748),(1260,2250764014361342476316),(1262,4362526768),(1263,35737148137501),(1264,69826371133495),(1265,1148536666665377993),(1267,981897982156210240),(1268,69822679752751),(1270,454910296977907753),(1271,1144034165945630846),(1272,140202632290494),(1273,382843356084346909),(1274,69826907979835),(1275,69826908004411),(1276,8043748802220925706402),(1277,26642915369),(1278,4899282966),(1280,6510215247),(1281,1837530776884428879),(1283,4362469423),(1284,572024230804594735),(1285,572022030170726447),(1286,5192893616968061177324143782051902),(1288,454917444138770437),(1289,4132561614353581309996),(1291,140753327849533),(1292,1040453574210543817),(1293,4132561606655657517102),(1294,25390246441303524251942918),(1295,140203907727582),(1296,140203907596478),(1297,1153061707239137463),(1298,1148550411030372535),(1299,531481385576587302),(1300,572019281996005467),(1301,531481387656945711),(1302,5704589317),(1303,59380540940324),(1304,30528771529027799841030148),(1305,531481387456012367),(1307,59380540940356),(1308,17531416839961858464342022),(1309,756683909819277361),(1310,77380661164111953510400169),(1311,4132561616003654074412),(1312,98834371735454046510235724),(1314,69825297129531),(1315,141295700803648),(1317,3431418694817707868166),(1318,454917444675936324),(1319,1071984270166909129),(1320,1148550411634532553),(1321,531481387656732679),(1322,56631627014151),(1324,5152264412786800244220819554238480),(1326,43985364631593),(1328,4899282964),(1330,3691323399),(1332,55528558764037),(1333,60480052568102),(1334,6375858196),(1335,77379554481080115716661393),(1336,139644487065684),(1337,454893802491289620),(1338,572022031244574779),(1339,64874877435942),(1340,140203907621071),(1341,3691323409),(1343,72844717400281775747604625),(1345,1148550411634417830),(1347,77380661380294081472905373),(1348,69823350833199),(1349,1085495069048758447),(1351,454899300049461268),(1354,9445881505702342918306),(1355,50583642480708),(1357,9408924972108614082722),(1359,77380661380308376600780976),(1360,1837521980522930254),(1361,70126220906306276918108296),(1363,1824027674583752780),(1364,1783495277937418316),(1366,9445881514498435940514),(1367,53332622778385),(1368,572019281996062765),(1372,486444291670548557),(1374,8560262142083645120710),(1375,9445881515601102094542),(1376,5192928280498898779469990621315256),(1378,1153061708514181295),(1381,53331616145476),(1382,4362461201),(1383,531481387657076783),(1384,64875548565554),(1385,6510207049),(1386,98531217821736868141146180),(1388,13466573575556983988228),(1389,463906499438460975),(1391,255033179546539802133392408580),(1392,531481387455881295),(1394,2555860939762476901350322098241609),(1395,35738154803217),(1402,454910296508121096),(1403,140203706032318),(1404,62128917299273),(1405,62128917282833),(1406,69825498619933),(1408,30226134187202777844858884),(1409,869298643205947420),(1410,69826572460105),(1411,6510272592),(1412,9445818464107209556049),(1413,7121199905710507622416),(1415,631421661618267547455279857692),(1417,4132561614353581309989),(1418,161084493905996),(1420,1144006670839177256),(1421,77380144848956865694474416),(1423,454914145604149268),(1424,53332488708183),(1425,77380144799411771564171424),(1427,3557007382),(1428,77380144799411771899830473),(1430,77077913344508114605703313),(1431,10469679159),(1432,1153061708514517214),(1434,382841706011574301),(1435,382841706145816605),(1436,30829748465705265861550086),(1437,72846340934459736156848304),(1438,105011279749170),(1439,64875548565557),(1440,64875347238965),(1441,35738288988177),(1442,8523276341),(1444,4899127313),(1445,77380661380305078736986272),(1447,2751627281),(1448,77380661308244735987212496),(1449,77380144857966262831538351),(1450,123709756727450),(1451,3394583752918373408805),(1452,571992890495377430),(1454,8486502191785355886792),(1455,12818325564),(1456,100616455241791),(1457,140754602811582),(1461,3800484189480675614761),(1463,5192893615759762727196541350101168),(1464,119860593524820),(1465,531454995955236871),(1467,1837528577726980174),(1468,38386715538020300621275180),(1469,727944410211952903635519995910),(1470,1085497267333898397),(1471,29319882602901317951209476),(1473,423386197889835030),(1474,454896551404675113),(1476,8523538497),(1478,12684615745),(1479,896281204415586402),(1481,490279570148915054280358805576),(1483,1153061708514517182),(1485,19647295310231886391984132),(1488,77380107883386930619195540),(1490,9445746396616225054880),(1492,14026547294),(1493,14966988897),(1494,34088551882790),(1495,1153054010523484333),(1496,1085495068646285488),(1497,132504910045341),(1498,140203907670206),(1499,463926291520200745),(1502,56630687899667),(1505,495452590638293065),(1507,10846928735012546469897),(1510,508962289807368260),(1511,508962288800735305),(1512,139652338819167),(1513,17047142519),(1514,14362787959),(1516,13429734144349726933060),(1518,1148541614467629206),(1519,62127776063527),(1521,869295895434592406),(1523,7919591511),(1524,508967235126427693),(1526,46733271195701),(1527,6510329933),(1530,3431499767861163425820),(1533,963862685005815845),(1534,252556090025577527100190015492),(1535,508967237542551600),(1536,572017632325853246),(1537,1008926177124515936),(1538,9445818464106941358281),(1543,454892702778335252),(1545,17047535735),(1547,10469416981),(1548,712724),(1552,1819489987813892140),(1553,27203967239142594794635270),(1554,292763115857453076),(1556,490917101146767368),(1557,3726656680787848798228),(1558,12819243073),(1561,572019281391763503),(1562,572022030170824763),(1563,851280389426561052),(1564,9445881514498435940416),(1565,463904850171043881),(1567,4899110929),(1569,1639370194458222636),(1570,9408663730892821413952),(1571,217707664891948),(1573,247613700556333164107648778244),(1575,382836208453361669),(1576,3800484172986658979881),(1578,141303418191936),(1579,200662080077828),(1580,140202632290487),(1581,1148539957481570358),(1582,141295700672576),(1584,238715522013962260),(1587,1157525167309324342),(1588,1148544913673797807),(1590,981897982156128310),(1591,1035947774888738918),(1594,981897982156013608),(1595,869299743725289634),(1596,9371648620262064889941),(1597,62126769496111),(1600,35737685041172),(1603,4686022498755535159343),(1605,572019282331312175),(1607,722987208043732520057752944644),(1611,29017540467535421450190868),(1612,8892344074404938121361),(1613,58337681405931764137042065),(1614,508966136890007597),(1616,508967238280519717),(1617,508963389318815791),(1618,1013431426018943123),(1619,1013431976379097286),(1620,103908144218140),(1622,1076465326986903709),(1623,140203236532431),(1629,3136216737647807332357),(1636,722987208486467894123423760388),(1637,572019281996005441),(1638,32988905766917),(1639,2361457992901016723484),(1640,2361467001749538906140),(1643,5192853998353627504654340796448808),(1644,9445723813186206244884),(1645,851235858467405865),(1646,70125372302027993497272452),(1647,9408924972660920164514),(1648,9408924975409699152034),(1650,1148544911526043810),(1651,702616523961516117),(1653,2028451434957481429006789376000004),(1654,981897982156275784),(1656,1013431426019229760),(1658,999920078253678749),(1659,9408924949018198687901),(1660,277331515607596912021892333612),(1661,77380661335249289106178205),(1662,19647295310230786880356356),(1663,30829600855720029130375172),(1664,27203708975707367282163756),(1666,4685981953712290521136),(1667,1819516376227233845),(1668,1148538315932745878),(1670,238718270792957957),(1671,756690505009790997),(1672,6715317451105015078933),(1673,8486204891529061244949),(1674,702616523155873813),(1675,279804977871408416812916228142),(1677,1842034374364053553),(1680,9408668240540165521570),(1684,122105234316143551899140102),(1685,10847144912193109417993),(1686,250089278182088114108220383238),(1687,14905261979071758606377),(1689,69823350825001),(1690,17115859112718429925053224698771554308),(1691,35738289037329),(1693,123709890871380),(1694,62127776047141),(1697,824249995636416541),(1698,46734143561745),(1699,277329097792774594871943348260),(1700,123709889871900),(1701,30527590793274302167826436),(1702,55531914305541),(1703,127004733988935),(1704,531481384569946153),(1706,1148550409084182690),(1708,40135731519517),(1709,69521499255630490960830505),(1714,11953981098307493601284),(1715,62128917159965),(1716,53331481927709),(1717,35738289037353),(1718,531481387657338959),(1719,88859811120687052333850660),(1722,29319919532424863888818204),(1724,1157517470727667752),(1725,1837530776884461597),(1726,69826371108911),(1727,224853684822022),(1729,59380405968901),(1731,463918595274473513),(1732,35738289086493),(1733,56631157776391),(1734,33852062992223840661471248),(1735,1148541614467653830),(1736,1148550411634352318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2511224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c36c8aa10725 0x28cc20689f50d7a 0x63c3c589a90a42 0x28bc51b8d4d0316) (w 0x1fd20e1cc130ad6 0x70e0e187850556 0x70e0e18d5b0f01 0x70c3c182ab0fe5)) (q (w 0x19242d5815104ae 0x2a4118811d02ea 0x1409d802d062a 0x2a606c805f0cee) (w 0x2c9c09480410f9d 0x4763c1874901c6 0x1d2c20781ad1439 0xaa407580e30aee))) (q (q (w 0x263c3d382bb0c4a 0x35346a541518316 0x1cdc2b580e3084a 0x304c08e81510f0a) (w 0x2614118831705f2 0x16ac1dc814c823b 0x7041d3860d0b1e 0x19dc08e85970bb6)) (q (w 0x4764c28285062e 0x5363ff8bfb145d 0x4ea0a8cba90c21 0x1402f80a9023a) (w 0x6ec4258172823b 0x261408e82db061e 0x4ec01680a9062e 0x292a054c05f0cee)))) (q (q (q (w 0x2edc4d4812301b6 0xb643b580f9035a 0x1dc40a5818b0766 0x1d9c1dd87530ed2) (w 0x5c00680130302 0xb402f80d90152 0x2872054c0050276 0x39c3ee40d9881e)) (q (w 0x4ee17d8bec823b 0x52e699810f10c1 0x5d64c888e90959 0x7063d888e90d1e) (w 0x19220e1c4850ad1 0x1b143de42318a12 0x2ff2155c7c50f7e 0xef42c742af91ea))) (q (q (w 0xdb442e42cd8bb2 0xb562848a6e859f 0x5400c82090071 0x1df2104c505001e) (w 0x279a187c77b0712 0x1bfa18ac47d08ea 0x32942808343802a 0x641a1436d8a0e)) (q (w 0x70e0b581c28687 0xdc62f0853d0cbd 0xd0a1c9c4f50665 0x31a1dbc5030a16) (w 0x11f41a143bb85f6 0x2e942998342877b 0x2d720e1c1c30ac6 0x77a1edc4c71162))))) (q (q (q (q (w 0x77e2fb85fb0812 0x158c23e853118e9 0xf8e0a384d10ad2 0xdb21f2c53b18e9) (w 0x14dc55f436d8876 0x2c0c32443e993c6 0x1df21f6c4eb09ea 0x343c4d642fd85fa)) (q (w 0x10e618e8b408857 0x142c2818c7516c6 0x10ee31880050cda 0x110e318843913e1) (w 0x9642368b0b06f1 0x16fc222c5f70bea 0x31d40ce84c115ee 0x125c221853d0a76))) (q (q (w 0x19b432485ab000a 0x2712221c43b062e 0xdc2db85b507ca 0x10ec32484430f12) (w 0x125c18b866d0ea6 0x5a414d80928877 0xbf421d87368127 0x95405d429b8f16)) (q (w 0x1a34223891c84ab 0xbf628f83ef0dd6 0x19242da83e5092d 0xf9633687531aaa) (w 0x1cdc2d583170889 0x19b43be84f507da 0x2bdc2df83e50f12 0x13ac1a2825118b2)))) (q (q (q (w 0x243462c43e58eea 0x48a1f2c3e50eea 0xa6c1f2443b9a1e 0xb43c0429b8f16) (w 0x14242b243e58536 0x1e040b6878b0ce6 0x2dc3be44438536 0x110c29b8496888b)) (q (w 0x110e14d87810f16 0x44c38e8b490ef5 0x31d43bf81c308fa 0x14e429b85550aa2) (w 0x5b43c586730a66 0x200a089c29b0f02 0x4cc2f189a5061a 0x31d4274828f0cbe))) (q (q (w 0x2d2438e848508f6 0x1564268877b0206 0x44c0b686730ea6 0xa6c3c080b70efe) (w 0xdb42b1430d8f16 0x1df405b877f061a 0x1e2c33984430226 0xa6c3c0816d0bd6)) (q (w 0x1dd2089c3e50eea 0x14dc33989ad1446 0x343c3c5829b0f02 0x1df408980b70efe) (w 0xf7c51287748227 0x2dc3bf85370ef6 0x44c3c4878b0efa 0xdea186c29b0f02)))))) (q (q (q (q (q (w 0x23643c1436d85be 0xdb418e89ab0c4e 0x13ac1f287750c62 0xc3438e816f165a) (w 0x2714148877b0ce6 0x2dc3bf85370ea6 0x44c3c4878b0efa 0x1dfa0b7c29b0f02)) (q (w 0xc363be80b71696 0x5b4016842b0ee9 0x44c3c4816f061a 0xa6c3c0878b0ce6) (w 0x335c2b441138efa 0x125c33d848909a2 0xa6e21d877c82df 0x5b401687750206))) (q (q (w 0x3e414d416f82de 0x5bc4ac816d10a2 0x5be24b84d10cf6 0x218c27a89510835) (w 0x1e0a14dc7371a1e 0x64634685ab0322 0x164a019c033059d 0x6444a742cf8b2e)) (q (w 0x152c2798aa107da 0x43416787850b96 0x18740a481a30096 0x194c4d782c10b7e) (w 0x2a43ba833b13c2 0x1df44fa84811af2 0x18ac32583510a42 0x5bc3c085eb078a)))) (q (q (q (w 0x15c447e410d8226 0x52607586250c46 0x5be2d78ca10aed 0x151a0c8c4a50ef9) (w 0x15d42f6877d0946 0x1e0400282b70322 0x194c1768629005a 0x44c3158641186a)) (q (w 0x13b40d88b790eea 0x17242e385ed0a8e 0x44c31586530c9e 0x20d20c8c5af0b5a) (w 0x17e2160c1910c42 0x7fc167c5c91416 0x19042d783510582 0x18ac0c8861f118e))) (q (q (w 0x35f40d842c18226 0x190416084570bda 0x64608981910c7e 0x15cc256849904a5) (w 0xff43ba88db10be 0x44c0c88781005a 0x1df42d785ad0b56 0x2ec02a891a8323)) (q (w 0x960128091017e 0x37202ac447164d 0x11442a286bf0e1a 0x18ac290803a8177) (w 0x26c4236881a8077 0x31d42418218817f 0x198206ec537006e 0x20ca129c5df16a6))))) (q (q (q (q (w 0x14ec1b542c18a2e 0x340415b42ed87f6 0xd641af82351902 0x172450485f8861b) (w 0xdb6682835c86d7 0x2132116c6770459 0x87c4bd437b874a 0xf960718c80843f)) (q (w 0xe461c8889513a5 0xfb6011802111f5 0x10ae0b48ad10f81 0x53e54d814f1001) (w 0x10ee0778cbb0575 0x1c9a21cc4390009 0x39c686444387be 0xc5c1f382b688ab))) (q (q (w 0x13441f4446d85f2 0x11d41de43e98cd6 0x11ce2688aa2877b 0x2c8c1de89430169) (w 0x104205ac5370ace 0x146429444118c2e 0xbc2f5834288eb 0x11ee02f87ca805f)) (q (w 0x1fbc1d3c3a70fe9 0x8d41718a1a890b 0x31441088c3b00fe 0x1fd42ef80050fe6) (w 0x19c43b18bb50cc2 0x14f45b884050ff2 0x1d8c4e288690a76 0x197a03fc7fb0ff2)))) (q (q (q (w 0x2fbc37544918a76 0x1224bc0e70d0a 0x129607c87bf1056 0x1efa005c00b0235) (w 0x2f64189411b9056 0x111c23987051196 0x48c094839100c2 0x14d429889e7080a)) (q (w 0x17ac3e287bf01d6 0x14c44f384830b32 0x6c2254c0050a6a 0xc4c2ba84990c32) (w 0x216225ec7c51196 0x105c14989450102 0xee42cd84d1062a 0x14d429889e70eb6))) (q (q (w 0x1f140a484bc8527 0x143d2829301d6 0x18ac4fa833d0676 0x14dc3e684a90f96) (w 0x345a18ac7bf0a1e 0xa4e14987c51196 0x171c14989bd0f49 0x195430e863f0b92)) (q (w 0x1f2c4fa83150ca6 0x18ac28787bf0952 0x1f32149c5370f9a 0x1344019431582a6) (w 0x1f12019c75b0b2e 0x394092433b95ea 0x16d432481011952 0x19d4214841d19e2))))))) (q (q (q (q (q (q (w 0xaac46589ed15ea 0xcc3de80790f8a 0x10142be84b10906 0x279c3bb83150f4a) (w 0xa4c29a850f0a62 0x1692019c7bf0a6e 0x129442e4315878a 0x1e419d441789a2)) (q (w 0xcec1cf87348677 0xcc20b87bd062a 0x14dc29a82930eee 0xee465340338f7e) (w 0x12149c0330f7a 0xaac002431581d6 0x2f3c22983dc8677 0x56c57a849b0932))) (q (q (w 0x133c1cf87c50626 0x1407583c50066 0x1f2c14984a50f7e 0xa4e3158c8682b7) (w 0x2dca1eec62b0271 0x61461441a98352 0xc2446387fc883b 0x1f02252c3510192)) (q (w 0xf2c1fb84a506ba 0x15e4207862717be 0x1b2c34686dd0e7e 0x2ce411d82a90cfe) (w 0x102c02182a7127e 0x217c60786250576 0x16c43bf88c50316 0x1fdc021868d0e16)))) (q (q (q (w 0x102c15481dd118a 0x18942bc840f0576 0x1dfc39f818b181e 0xa5c3388a3c8477) (w 0xc24368870a87ef 0xa141ba44a58b62 0x8c43a242858ce2 0x1832118c2f90606)) (q (w 0x22ea254c661044a 0x8fe318823f0486 0x110a151c8af0545 0x2f544d683e70856) (w 0xde2215c7ad054a 0xa9459e842b08da 0x1f843cb8bd50f5a 0x10ae40282970ce2))) (q (q (w 0x217c44580db01b1 0xa942b588fd0aee 0x2b8421a80b081b3 0x1b24372827b1172) (w 0x1c04062868b0d1a 0x21404380810e4e 0x63c0c981f300c2 0x167400280d90306)) (q (w 0x6bc0d9842b078a 0x15ac53588530346 0xa5c0e587ad17aa 0x175c40085bf0f82) (w 0x184a058c7ff100a 0x6be2ce80c59752 0x316332850f0189 0x138409389a70e1d))))) (q (q (q (q (w 0xac51983c70796 0x192c2b58a37145e 0x18442d587ad17aa 0x143c2a688051756) (w 0x166440087ff0cca 0x143c0d787e1018a 0x1e5c1528b3d0cca 0xa5c05880c90ffa)) (q (w 0x2f5440287c10ce2 0x6641ba40b18f5a 0x1eb4338879705be 0x3163d68bd50872) (w 0x1dfc3d68765029d 0x20143e080b1018a 0x3163b289848163 0x2abc2a784d905f9))) (q (q (w 0x353439381c508d2 0x2edc0a6840f0ad6 0x8ea0a6c77f0ffe 0x95c1f3812903a2) (w 0x15ac4a68425029a 0xbc400280c50ffe 0x19c42df85d71002 0xd1457b877f068a)) (q (w 0x177c61c414d8ffa 0x2014338814d0402 0x53605887c1005a 0x5341fb85410189) (w 0x2c640287c10162 0x35fa062c6711589 0x2820a6c72d1046 0x24d425a40a197ce)))) (q (q (q (w 0x53e28b85c30756 0x6660e7893f0571 0x1c46b489cf0715 0x6ce01d8780835f) (w 0x22b20e2c3bd0abd 0x28e20e7c16b1476 0x111c35e404f809e 0x8061968c3283a3)) (q (w 0x2b5211dc0550dd5 0x2f7c208427b8dbe 0xb7e2e0863306d6 0xfba150c2a106b1) (w 0x1042196c5270a5e 0xdae3198a090466 0xc2a1c5c6751651 0x1df439b829b09ea))) (q (q (w 0x45e08b84ce8537 0x65c24c83851629 0xdbc25584af0056 0x12c423430b81d6) (w 0x101c20d43859176 0x94c18843ab895e 0xf9e23f85b510fe 0x174c45c43f798ea)) (q (w 0x5e469b813c8837 0xe44186804100f6 0x3ac4158129151e 0x19a41fb417993a2) (w 0x20f21fbc753006e 0x84441f812301f2 0x13a409980eb0bbe 0x140c29d80050922)))))) (q (q (q (q (q (w 0xec3c5866907ee 0x4343bb877d0ea6 0x31d45c6887e87ef 0x14c429b85350f16) (w 0x1ddc284838b0cea 0xe2e1fb8781021a 0x27e450c85a1072d 0xe2c3a985070a02)) (q (w 0x157a1cbc53709a2 0x14dc26883970cd6 0xe5c02d83bc872f 0x2af21cbc38b09a2) (w 0xed41f88a190b42 0x2fc17e854c876b 0x4a4199804109da 0x3ac0a4882b1a9a))) (q (q (w 0x1df44ce83c50f06 0x17d421b86be85fb 0x1ec05f86930a9a 0xccc0208d8309da) (w 0x2fe4ce81230252 0xe5c3c082fd0009 0xbca17ec38b0f12 0xf3a179c6330b82)) (q (w 0x193c32a84570c82 0x26744e8862b0a9a 0x14843be878302de 0xe2c3c482fd0f16) (w 0xe5e17e8b1882df 0x17b42ba84a7017d 0xe5c46a854b0a9a 0x1e241e2878302de)))) (q (q (q (w 0x1205fc77d0716 0x1df43c180bf0292 0x142433c83e2817f 0x5be05f878102da) (w 0x158451d844f06d9 0x73e0e7850f0926 0x27642e3863f1371 0x195443688911062)) (q (w 0x80419787d70542 0x142431581cf148a 0x1e04268816f0eee 0x1e2417e878b017e) (w 0x4fc3be87830716 0x2764159829e817f 0x1f5c15088911062 0x804522862b065e))) (q (q (w 0x1dec09f87830efa 0x9c14f416f817e 0x15ec3118149032a 0x13640b740278aea) (w 0x1e0c05f830f152e 0x98c45641958efa 0x12cc01341cf8362 0x2bd20e7c1cf1916)) (q (w 0x9c296858b073e 0x17b435f827a804f 0x16fc3c280270b5a 0x190402983231052) (w 0x1e0c3be84b1039e 0x119c36a40278c56 0x16bc13784bf0bf6 0x9c0ac816e839f))))) (q (q (q (q (w 0xc3c09f8195039e 0x2fc3bd85eb0b4a 0xa7a013c77d0f06 0xc3c2ba8623062a) (w 0x2fc3c1877b0efa 0x2aa43e4860682df 0x15bc01081910a3a 0x6463c185ad0efa)) (q (w 0x1f2430e812f0dd5 0x18ac0c888fb0af2 0x266402289cd0b5a 0x1e0c1878467079a) (w 0xa7a0c8c77d0ef6 0x1874311812f0d3a 0xc3c25885791116 0x1df405f877b0f06))) (q (q (w 0x14b43ec41958c56 0x6440ca856f0042 0x119c4cc83cd008a 0x5bc2d583fd0f02) (w 0x1df418780270eee 0x9e3c180bf0ef6 0x5be0758acb0c0d 0x21241ea8cad0c91)) (q (w 0x5ba0c8c5090cd6 0x5be23383cd008a 0x5bc0cac0ef0721 0x140c887811332) (w 0x1df418787530b56 0x1e2c3c180bf0ef6 0x5242ba4027804e 0x1df4187802702df)))) (q (q (q (w 0x9e0028783017e 0xbe467b88270ee9 0x192c08987770ea6 0x13120e7c0270f12) (w 0x1924331883f0b6e 0x140c29d84e90266 0xdc0e7887f18ea 0x44c01387890cd2)) (q (w 0x88413241138c96 0x73e5ab86448267 0x15e4509861d025d 0x284c2ba42018af6) (w 0x12b430f8623025e 0x73c27982010566 0x8064e68133000a 0x1b7c30e80bb15a9))) (q (q (w 0x284c35f809b0aea 0x1f2438240bb89e6 0xf342ba83a30b62 0x2ec09784510c3a) (w 0x98450940bb89e6 0x63c05d88c3030e 0x18ac25889a10f22 0x143be8783139a)) (q (w 0x1e0c187862b0402 0x1e2c3be877b004e 0x2bd205dc0bf0226 0x872089c3d30852) (w 0x1df400286750a12 0x9c3c48783061e 0x120405f80bb0f02 0x2e3432440278efa)))))))) (q (q (q (q (q (q (q (w 0x55c63a85050b6a 0x343c09180f910a2 0x1dfc26880270efa 0x2ee0868777088a) (w 0x2ec3c5815701b9 0x2ee222877f09a2 0x2f6400289d318ad 0xa7c27c86270936)) (q (w 0x343c3ba89970146 0x1dec18785eb005a 0x1e0c01387370176 0x39407840a38efa) (w 0x28c3bb80bf93e6 0x1e0c05d877b061e 0x28e01387370efa 0x1cdc3be829b120d))) (q (q (w 0x28c3c080bb804e 0x28c2f58d788147 0x6cc33a80a281bb 0x19a43c540dd81ba) (w 0x97a051c0a301ba 0x2b3c07985c10862 0x1e0c2b58ccb1562 0x18ac0518789088a)) (q (w 0x3e442e878481bb 0x1df4687812301ba 0x1e0426883c5004e 0x376222877f0176) (w 0x11143bf843f0769 0x8242af40f18146 0x19ac02d80f1077a 0x3743c585371092)))) (q (q (q (w 0x2ec3c084d10f12 0x28e05184450efe 0x14dc335805b0389 0x13fc104405b89a2) (w 0x1dec18780be8177 0x1cdc3be87830146 0x26b43ba40a3804e 0x343c1c98781005a)) (q (w 0x9c39b80a30eee 0x21f2013c77d0f06 0x17841a140a38a0a 0x16c42483e90a0a) (w 0x51c4ab89ee817f 0x48a06ec4d102ae 0x40c06e816d06ee 0x3c633c80dd8ff6))) (q (q (w 0x100c00a800f08c1 0x14dc01b82190032 0x13440ab848901e2 0x2fc06e40f18cf2) (w 0x19e4268815701e2 0x37605b80c8817f 0x3c617c8c170fa9 0x36c0738d3501b1)) (q (w 0x26b408a8331066e 0x1415287d3108e 0x374064810b074e 0x2fe1e280bf0c62) (w 0x14142af850f02a6 0x3ce33c847d09a2 0x19e4268815704fd 0x192c079806d021b))))) (q (q (q (q (w 0x227c064406d817e 0x18f2036c06d017e 0x1fec0b683170a72 0x26b45a280d7182e) (w 0x3ce5a287fa817f 0x64c0e78a4d0545 0x2fa08ac3890292 0xd0433140bf91fe)) (q (w 0x1922097c6790a6e 0x14142da8bb301e2 0x34407940f18cf2 0x3c447f80d196e2) (w 0x3ca078c0bf0cf2 0x34ec068819d025e 0x119405f867911fe 0x34606e80bf81e2))) (q (q (w 0xe94489837b0ff5 0x3443f787df090a 0x140368679017e 0x23bc438811480db) (w 0x15ac31d838912e2 0x2cfc26140bf854a 0x346002863100da 0x52a079c68d0c05)) (q (w 0x20a208ac8d30d16 0x88a097c5c10822 0x19fa0a5c597091a 0x363a0a9c0fd020e) (w 0xfec28641878772 0x2fec343419d87e2 0x1ff40e5874509ea 0x1f4a0d9c0c90fde)))) (q (q (q (w 0x33643e941c594e6 0x7143d642098cda 0x6cc10483b704a2 0x3ac1a880b10bd6) (w 0x7e401341b38fde 0x7e61e08740838b 0x2022104c51b0fe1 0x9a10cc7af170a)) (q (w 0x106430841f583ea 0x97e29e843c8447 0x184424383df0e51 0x13041a285b90f5e) (w 0x300c07b87e31b22 0x19c42eb849104be 0x182a12fc7671536 0x30b449742618832))) (q (q (w 0x12ec3f842658cc2 0x9fe1728a7484f7 0x7fc15c86250815 0x149c0d8429b999e) (w 0x193c2bb852f05fb 0xac631086250562 0x1bdc25181cf0f4d 0x1a420e7c7790712)) (q (w 0x48c09480fd020e 0xc3e148822e820f 0xc56338834106f1 0x62c4628d2b03b9) (w 0xc8e35e84e70d66 0x182c30a82810bd1 0xf9411a80348683 0x48c1af804106b2)))))) (q (q (q (q (q (w 0xdb607183030252 0xdde39380b70e49 0x2fa2051c6750145 0x1454333886f0b7e) (w 0x115c231854b0a1e 0x280c43743798a9e 0x1eaa1bdc301027a 0x140c636438b8182)) (q (w 0x1b438843918a16 0x19bc5a84397805a 0xe9e5db80048747 0x1eea1dac8f703e5) (w 0x275400243c192e6 0x19d426882d50036 0x2d3c38d848d0da6 0x33e216ac45b0eb6))) (q (q (w 0x35b439f8c81081e 0x1c5c00283a70666 0xecc38a862d05aa 0x2dc4b987010782) (w 0x27422d80270dde 0x1c4216ac75b0da6 0x1ac35e82d9134e 0x1c6c205831d05ca)) (q (w 0x96414c835f06ba 0x4a407c806103e6 0x1d8a1d3c45b0246 0x2b3c1d343c192e6) (w 0x1c541e0862d0ad6 0x5fc22d83b30b3a 0xe9e25886d30302 0x123c14c85ab1419)))) (q (q (q (w 0x187c311871b0aea 0x25cc1c4829f187e 0x116c33a832f0dde 0x7c37a86ed0c56) (w 0x1c5a1d9c6d3074e 0x7c37a83b30076 0x5c43ad82d5074e 0x29cc0548758803f)) (q (w 0x25cc32580050dee 0xe24100897082e3 0x1d7c2ce83b48403 0x1414b862b0402) (w 0x1d8c4b98171004e 0x6040bf809d08b6 0x7c1cb87170da6 0x1d644738c4482e3))) (q (q (w 0xd440c08203135a 0x7c0b8877112e6 0xccc369401f8ec6 0x1c5c0b8c6ef01d6) (w 0x6062ce802682ff 0x19d4244837f19b2 0x1ba4087830c8403 0x28cc56784f30407)) (q (w 0x80438b817113a2 0x1b4c0a4862b01d6 0xffc01c845b0dde 0x5c600f83f907e6) (w 0xccc2098a1b0645 0x16fc39f8d3300a6 0x165c5278717004e 0x5c4637802f1726))))) (q (q (q (q (w 0xaf405486f1151e 0x3ac3698381013a 0x33b4315864b0dde 0xfcc1ff803908b6) (w 0x14e115801f07f2 0x16741a0848902fd 0x15f41b7818b004e 0x116c32586ef0da6)) (q (w 0x5fa04ec01f07f2 0x190c323809d005e 0xe4676805309d6 0x7c1fc83f307fe) (w 0xe046c7817e805f 0xe4676802f0dea 0x7c1fc83f307fe 0x27647f86ee80a7))) (q (q (w 0x1bc45198acf0405 0x9c04e87110c1e 0x13ac27984ed19b2 0x1c5c316856b00a6) (w 0x19a45288d8f0e2a 0x1b4c075802f0dea 0xe41c0845b19da 0x7c1fc83f307fe)) (q (w 0x304377402f8dde 0xacc2564053805e 0x30842bd8bd906b2 0x2b2c3748a130e12) (w 0x7a41c489cd0166 0x4d45ee409d854a 0xfcc1ff80390702 0x1c5c377801f07f2)))) (q (q (q (w 0xe2410e403980a6 0x6c28486d302e3 0x1bd422d86750fb6 0x1c5c1cb86f10072) (w 0x6e01786ef00a6 0x7a017c4890779 0x14dc0f54017802e 0xe631b88b6803f)) (q (w 0x2d2029c4870125 0xd1c142409389a2 0x3161a380c4816b 0x29fa0bfc1690505) (w 0x19bc16341eb8632 0x80e31883848403 0x53a0e1c16b0385 0x8e41b5414f8c72))) (q (q (w 0xa0e11084a48457 0x5da142c6690951 0x3a41f641778c66 0x28631c80a081d3) (w 0x9a163c56b0849 0xa2c01342898512 0xa3614680268517 0x9a0cdc19b004d)) (q (w 0xa5c0134295852a 0xb562cc8026852f 0x9a186c59b004d 0xa6401342db85b6) (w 0xa0614080268533 0x9a043c087004d 0x1f401340838106 0x206040802680fb))))))) (q (q (q (q (q (q (w 0x9a0f6c1ed004d 0x6ec01341e783ce 0x6fe0df80268377 0x9a042c085004d) (w 0x6f401341e583ca 0x7c60f88026837b 0x9a0f7c1ef004d 0x7cc01341f783ee)) (q (w 0x71e0e581c6804f 0xb820cfc1cb033d 0x3941c941cb8396 0xb8607e891c83e7) (w 0x7da00dc01b0009 0x6fc2c84319852e 0xd061528d508647 0x175c2f383810b15))) (q (q (w 0x116c16a86f508b6 0xdae5048d8c868f 0xdfe0df82d5004d 0xc40f2820b0035) (w 0x79616d83188063 0xe5218cc62719d5 0x66c63b4381881a 0xe1616d81f505a6)) (q (w 0xe4e52a804306c1 0xdb21cbc52f192d 0xdb60718303199a 0x2a821d3c9010d15) (w 0xece2a7854d0a3a 0xa0614682810421 0x25b21dac669150d 0xb4a1dec1bf05b6)))) (q (q (q (w 0xba40b143c185b6 0x3e416b43cd8962 0x6f408c82d0879f 0x6f618089048233) (w 0x1a2c41085ef0561 0xa9c20581390d82 0x1cfc15d86210552 0x3ac47e8149032a)) (q (w 0x1fc4315880f0316 0x1a2412d88208563 0x31542d887030cfe 0xc7468343d38bd6) (w 0x20840d182d30d16 0x19b413988f90396 0x203c158881118ba 0x2844275864907a6))) (q (q (w 0x1ebc2d587f106de 0x20240c58579081e 0x25f453480f28397 0x114026812481e7) (w 0x2d8c1db8ba0809b 0x106432442d3862e 0xa241c281a0876f 0xc340df81f703ea)) (q (w 0x71412381f48343 0xac014885e848f 0xe1651382b48053 0x202a1e9c5191b15) (w 0x203c40887c304be 0x182c14283b684bf 0x175c29d8c030b6a 0xdc61b887671662))))) (q (q (q (q (w 0x93c16c81350fe1 0x141a287610bca 0xede41587f0849f 0x1c341c68a650d05) (w 0x10cc12182ad0ba6 0x11bc12582c5057e 0x40c0d5862d0bd6 0x2f8c02c81c68487)) (q (w 0x2d414b82911a42 0x275202cc34506ea 0x1cbc4c78a6b1142 0x84c181880b1012) (w 0x30ec3d78a95161e 0x2cc42df831d1016 0x1d9c29d84910cc6 0x202205ac3e10bd6))) (q (q (w 0x1fc407689bf0316 0xed417c8218855b 0x300c156874710fe 0x1f0c3b38799016a) (w 0xdc205ac3e1006e 0x2c3c331421985aa 0xed4601853b0922 0x1d1c01b85eb0ece)) (q (w 0x140c67a883e855b 0x26c3f142bf8a76 0x1f24382847f0b62 0xbe418887d504a6) (w 0x10142da887f0fe2 0x18ec0f482bf1806 0x1d1c15687af054a 0x1f0c01b85eb0ece)))) (q (q (q (w 0x2d410c880b0ad6 0x15b402742c587c2 0x30142df8a6b10a6 0xd521b8c1810c5a) (w 0x14ec331831d013e 0x2a3c3f183711806 0x3b41c482a9054e 0x261c0ca89f3166a)) (q (w 0xdc40482c50606 0x2d410c880b0fe2 0x5a10cc7c307c2 0xbb2006c00d0026) (w 0x2e3c684401389aa 0x1efc31680e511ce 0x1cf424885bf002f 0x232c25742c592fe))) (q (q (w 0xbd44a982d886ab 0x26b447380d50f4a 0x182c14085bf0116 0x1f142b5862d0c2a) (w 0xa063df873d01da 0xa040c08b1f0f79 0x1420c87bf01da 0x15ac16289e70b6a)) (q (w 0x1cf4275800d0f8a 0x98216cc03712fe 0xb5424889e70b6a 0xdc16c87c70bae) (w 0xa1432442d98036 0xb5424889e70b6a 0x6a1b8c0370bae 0x11fc1aa42818502)))))) (q (q (q (q (q (w 0x1cf407684f50502 0x1f1c14285df0622 0xa063df80050b6a 0xa040c088cb0cad) (w 0x143df864905f2 0x1cf2140c3710b6a 0x124409885bf002e 0x15ac14089e70a76)) (q (w 0xdc16c83710f8e 0x5e00687c50036 0x62c07684f50d0d 0x1439e87bf0503) (w 0x1f1c2b582c50262 0x1f1401b853b1662 0xbe45c28c36850b 0xa0439e887f076a))) (q (q (w 0xa144f380050f7e 0x3401b87c5002e 0xa0c5c240178036 0x1d2c6228a2f0e76) (w 0x2ed417180d3038e 0xc3c260821105ee 0x6c006819f0316 0x21c450942858e92)) (q (w 0x191446189cd031e 0x18b4162c3890ad6 0x175c0c0874b0e82 0xa1414b86110c2a) (w 0x2ecc20280c50e92 0x108c20c84eb000a 0x162142c5b50c92 0x13541ed405985b6)))) (q (q (q (w 0xc5216cc3750cba 0x7b418780bd02e6 0x175c0c082d903ce 0x2f614b86110c2a) (w 0x3b414089ad0f61 0x2ed40e38c45050a 0xc3c17b80d30982 0x19242118005033e)) (q (w 0x6c00680c50b6a 0x5cc03f87aa82e7 0x2ed406981c7188a 0x67c18784c105ee) (w 0x192420c8423017a 0x355400d85b51766 0x5c06280a7001a 0x92c3d540d3806e))) (q (q (w 0x35407c882b0fea 0xf5c684408b8116 0x2c9c39d40d585d6 0x1eaa0b9c8db10be) (w 0x3e40b987430f3e 0x25c187818301aa 0x22c0c08615091a 0x16dc28184e50026)) (q (w 0x16fc002822d0522 0x124421e89c51446 0x355406980190a76 0x3401b801b002e) (w 0x2ecc60b89ac8117 0x108c05e40978f8e 0x35545d986490832 0x23fc3df40bd8b6a))))) (q (q (q (q (w 0x29c6a880bc81a7 0xdc04b80d3018a 0x14ec00782a50c62 0x66c0134097806e) (w 0x2140c089c5052e 0x3640c18246804f 0x9c3e287c705ba 0xf140c080850406)) (q (w 0x29e1e184ce804f 0x1fd440980eb181d 0x29c0138bad0356 0x25c331831d049a) (w 0x2c4a013c2a5006e 0x15ac04d888b10e2 0x3e44aa8852812f 0x1efc31680eb0246))) (q (q (w 0x288c62d85bf0f8e 0x29e15e853b0922 0xa3411782f91155 0x16d454a80950336) (w 0x1cf414084f501da 0x152204ac7bf076a 0x3ec518869108b2 0x2c9c09482c50202)) (q (w 0x13d414080950a1e 0x1efc39e862d01da 0x101400e87c50f8e 0xdc053800f076a) (w 0x248c2c64095801a 0xed439e828105aa 0x1efc00285d7057a 0x192416a8260814f)))) (q (q (q (w 0x16d439e831b0502 0x21fc66d8370817b 0x1e9415280bd0a16 0x1f143df80a7069a) (w 0x29e00285d7176a 0x355454d82230c91 0x124400a85b5014e 0x1eaa05ec0370bae)) (q (w 0x344c58f40c58282 0xe7c43a88530fce 0x18c416180f91a12 0x147c4b540d5854a) (w 0x18b434381931462 0x1ecc68881418ad6 0xf4004801101aa 0x12442df8a23017a))) (q (q (w 0x13ac3318005063a 0x14ec4e2822d0a06 0x316c68a89ac81ab 0xc7451180c501aa) (w 0x8b42818663000a 0x316a062c53b138a 0x22aa06ac8131876 0x33dc39e88db09ea)) (q (w 0x28da0b9c2f90f4a 0x101423f85b11196 0xafc188801504a6 0x63c3e4873d0e0a) (w 0xaf445987d5044e 0xf432482f902e6 0xdc3e280bd0f8e 0xbd42744173801a))))))))) (q (q (q (q (q (q (q (q (w 0x14ec3318a95107e 0x5cc2db85b5002a 0x5020b9c037001a 0x13ac4bf873d01da) (w 0x2f43e3803d02e6 0xf600680370f8a 0x54684805119b9 0x17f4008800910ea)) (q (w 0x6400d40118bfe 0x13fc007c00f002a 0x239c5ee40158a0a 0x1464298019873e) (w 0x1f943f3862d01d6 0x316a05ec8490b7e 0x1eca0a0c7c500da 0x188c34f4173805a))) (q (q (w 0xc2c25585d104ea 0x1b401687a88337 0x1b401687aa833f 0x20c12a41ab8f7e) (w 0x3d45d040098012 0x2ebc54a40f58262 0x21c40998a3e8263 0x25c404d84af0932)) (q (w 0x1f1446583130ad6 0x4ce3de85eb01d6 0x1ec42d58a1712e1 0x66a0e3c7a90382) (w 0x3944558307132e 0x265c183830a81cb 0x1b1440b419b9156 0x24bc23c800e83cf)))) (q (q (q (w 0x1aac16a82970916 0x14dc59841ed8bae 0x120c2dc86108447 0x15a4210800e844f) (w 0x8be2688147069e 0x251c0e4836503e1 0x271419c82290022 0x2c6c00681cd0a6e)) (q (w 0xa5c30985df0186 0x1ea2008c1810912 0x341a0e4c7af0716 0x1fd20e6c4010d16) (w 0x1322114c7e70182 0x2b4c2878515073a 0x1fe41b68af9119a 0x2b3c0e842478fbe))) (q (q (w 0x32043f387e501d2 0x20ac09d80c10252 0x1ef20e8c24701d6 0x744123c7bf0182) (w 0x7320e8c2290c5a 0x4a4640810101d2 0x203c25d89c90246 0x13540e887f10f86)) (q (w 0x2ddc64e8c4683a3 0x112c345868d1a0e 0x119c569806901b6 0x49c0918af9119a) (w 0x46c41587df0ff2 0x3e4052801d076e 0x1fba052c1c903a2 0xe620e8c7e10182))))) (q (q (q (q (w 0x23341b683a50a22 0x9140a787df15f2 0x130c0b181d1016e 0x29600280a507c2) (w 0xfba114c6251991 0x85c3a642459a36 0xcc419b81fe8497 0x20ac180820e849b)) (q (w 0x2b6c41b813b0492 0x292129c2a50fce 0x1f0a123c24706d2 0x296052824706d2) (w 0x343d483b50e81 0xbb400780c1048f 0x95605b81d1006e 0x2743a4812b106d))) (q (q (w 0x3c3da86690bd6 0x276129803705da 0x27440080bf0ffd 0x1ed412a863104a6) (w 0x1405b84d5014a 0x4ae640820e813b 0x34a2107c4db09b9 0x1ba45fa831f0286)) (q (w 0xa940f4820f10de 0xbec50d8a368287 0x214c1ac835d078e 0x287c33185bf063a) (w 0x50c2a7854b0a1e 0x15ac51983870c76 0x19a431685eb0fe6 0x2c820a1c2a515b6)))) (q (q (q (w 0x15ac1c38ae5093a 0x17ac32582c10ede 0xed43d541e9874a 0x3c1b681430e86) (w 0x1d8c3ef8037000a 0x1eaa0a1c2ed0fea 0x50c052425386d2 0x1fba0a1c09d09aa)) (q (w 0x1f7c3fa814303d2 0x279a04ec0a5013a 0x273404b84050026 0x17ac01b88cb0f8a) (w 0x1f1c261862d014a 0x4e04e87bd0f7e 0x1e6404bc6690431 0x71a009c0a50026))) (q (q (w 0xc746c4873b0a12 0x159204ec66b07aa 0x107c4248509087e 0x205a052c5370cd6) (w 0x5ac04d872b125a 0x644052831d0b56 0x50e009846507aa 0xd6418180510e91)) (q (w 0xf54424831d0b7e 0x4c316814311b6 0x2641b6874a80a3 0x1d2a028c01300a2) (w 0x14240e141438132 0xdb41cd41c38cd6 0x134c6a283770386 0x502028c01300a2)))))) (q (q (q (q (q (w 0x14dc0c885ab0136 0x6416388408137 0xfbc359814108ba 0x39427c84f10dd6) (w 0x107c213809b0e7a 0x1f1c316853708ca 0x4c02884c301d6 0x1c8c0b580a48033)) (q (w 0x1ef46c4892d0e82 0x1f841ea831d0fd6 0x660098019016e 0x12028cb5f07a9) (w 0x24b439240198032 0xf54052831d02d6 0x1fe402883030e86 0x643df8013000a))) (q (q (w 0x134c0e186048137 0x2963fc88a90e4a 0x2f0c4b385c51471 0x3442ab876f0222) (w 0x29418082fb0cd6 0x1f7c3f783a50ff2 0x1efc04d80050fea 0xd8200cc0130032)) (q (w 0x1aa433f80690d3e 0xaec31282a9032e 0x18b40758971056e 0x3410082130876) (w 0x29618e8d888137 0x26c04c83d50e96 0x26c41b809c8137 0x4c05e80130032)))) (q (q (q (w 0x1f844b887d28137 0x192204dc0b70136 0x19bc01b85b7002a 0x84417a8b54817b) (w 0x28c05e85df001e 0x3961ea8849006e 0xbe400680190026 0x2a5424a41118136)) (q (w 0x28c2db80d1003e 0x26c17c81110462 0x4c05b80190cde 0x2f204dc005001a) (w 0x1d8c100805105f2 0x4c04d80190f56 0x4142ab401386d2 0x23c2958634817b))) (q (q (w 0x41425b8be7126e 0x23e5de83a50c5a 0x1f7c3fa80130fde 0x642f5864b0136) (w 0x18b409980048027 0x6400987c70f7e 0x94418b8ac08027 0x93a00cc3450cda)) (q (w 0x241c3a5409b8cda 0x143c48387408223 0x26c0608c590032 0x15c00981c905b6) (w 0x1644d687a88033 0x3046aa800501d6 0x4c00c8671001a 0x202405f87ae8387))))) (q (q (q (q (w 0x18b46aa800500b2 0x70c3b3880b0fc6 0x6600980190ce2 0x6541638bcf0545) (w 0x107c213814102ea 0x18b429b83510f6e 0x19cc29b8a23017f 0x6402b800502e6)) (q (w 0x64009819f0026 0x346aa80e48283 0x4c00c814101cb 0xa443589988283) (w 0x5d628789f08053 0x1fc4009834515f2 0x67e0a087f90fbe 0x26ac57c831d02e9))) (q (q (w 0x1fe40cf87ab054a 0x18b43ef87f10026 0x1620bac1410fea 0x19c43b180599aaa) (w 0x14c29e800e833f 0xc7460b80610cc6 0x26ac4d68725024e 0x135417683df0206)) (q (w 0x19c40cf87ab054a 0x1fd4316801302ea 0x6ac00281410fbe 0x14e0a0801306a2) (w 0x1fd43f7876d0fe1 0x6602980190fbe 0x3240a0c0b70355 0x14c00983510032)))) (q (q (q (w 0xafc1f3800e8027 0x280200cc669006e 0x9141af405388ae 0x341c195832106f6) (w 0x26dc4ce80530dd2 0x1a4456686c082eb 0x320408080e90d16 0x4ec41589c90252)) (q (w 0xf140ba8525033f 0x7a607484468387 0x14c4ce81290dd6 0x46e075811b136e) (w 0x70e00981c30f96 0x104200892d0d21 0x48c64089c901d2 0x1f0c40784bb0252))) (q (q (w 0x70e00983c50386 0x111c3488acd0d79 0x67a100c9c90202 0x8661e2819f81d6) (w 0x291c01e8095002d 0x1e9400bc5eb0c96 0x70c04b8219007b 0x140c09840958026)) (q (w 0xed467b800f0a76 0x28c204bc669006e 0x15ac31d8a331542 0x2072098c2a51992) (w 0x18c435e813118f6 0x269c354868d1902 0x48c0a9804101fa 0x3ac124813b0252))))))) (q (q (q (q (q (q (w 0x964610835c8263 0x10407e81c50d16 0x48c640818300c2 0x3ac12488ef0252) (w 0xaf416e81310302 0x48a098c01301a6 0x4c445f41c3847a 0x5204ac0950c62)) (q (w 0x8640094131806e 0x19bc0988b28838b 0x25429b801307d2 0x84080807a812b) (w 0x1ee09482bb0246 0x65c5e380450709 0x1a2c223809f024e 0x1acc03d80db01ce))) (q (q (w 0x311c36086950d5a 0x9bc11a862d0642 0xf141ac835f1152 0x1163fa87f90026) (w 0xebc03dc72116f5 0x100435986e10042 0x65e080862d188e 0x841d786b300f5)) (q (w 0x98c34886e30d7a 0x65c1ae892d1a0e 0x4a409180fb0202 0x18b402982fb0602) (w 0x57c28a812c80f7 0x404093803f02ce 0x59e68386a50d16 0x77c2a284df02c1)))) (q (q (q (w 0xb1c01f8c430bf6 0xde43428703024e 0xcac62384490802 0x59c316831d06a6) (w 0xbec03d80db01ce 0x4c1e280450602 0x1fd41b687f90962 0x11604a87bf0fe2)) (q (w 0x1f5418f826f040d 0x31ec152835906be 0x36c0e1407b8492 0xc0417d8adf0d7a) (w 0xa9463d824900f6 0x1fd43df87f9008a 0x25c3d54045812a 0x1ee1b68743001a))) (q (q (w 0x1d0c03d82bd0031 0x1143df800d06da 0x144022c0950026 0x16a028c0950f7e) (w 0x4c02883031a92 0x14602280950f7e 0x14424481310745 0x116009804509a2)) (q (w 0x4f437187130835 0x15ac5678a33021e 0x1ee4ba85e480a3 0x25602281c50985) (w 0x2c1c22084090141 0x1fbc3fa80a18fe2 0x65e022809502cf 0x43c1ac8ae7188d))))) (q (q (q (q (w 0x1a44342868b159a 0x3064468838d01b6 0x19ac05e83ad020a 0x1fbc3fa8013078a) (w 0x65c02280950f7e 0xb1c1d78b7a808b 0x11400240958ad6 0x4161c78bcc808b)) (q (w 0x15720cbc5a90fdd 0x7164158053136e 0x1ec40a48195020a 0x40c17341df8f5e) (w 0x23fc0ef420786a2 0x4c1e2804500be 0x2dc1f480c88433 0x86602280130432))) (q (q (w 0x71211ac2951935 0x3ac4ce812901d2 0x20b2122c05f047b 0xd141e282450976) (w 0x4c022821905b6 0x6545198b7e848b 0x2724080856b0666 0x19b403d424f8246)) (q (w 0x2524122407b868a 0x91210cc219008a 0x866022821901ba 0x91631686310f65) (w 0x1ea10cc2190009 0x4844d6407b85b6 0x64c090c2a5041a 0x328c31d80d9031e)))) (q (q (q (w 0x17c3f9856b054a 0x1fd400983c5008a 0x1ec3d540d98432 0x1410c804501b2) (w 0x36605087ee80f7 0x914075824f0f61 0x9a106c7af0f66 0x3c062808b0016)) (q (w 0x17ac1a8864b1766 0x81a005c00d0ce2 0x3ac42f82a5027e 0x8345978837048a) (w 0x3ac4164027808a 0x114013834505b6 0xb40088092804f 0x19c4009802701ba))) (q (q (w 0x305a008c04500f6 0x30c08181230016 0x19c40098181052e 0x1fc43d5804500f6) (w 0x443fa80d90022 0x4402283510356 0x1ec338800d00b2 0x1eba005c005008a)) (q (w 0xeea008c7b702ea 0x209c11982030542 0x18c4492832713ba 0x7241b480d28027) (w 0x1160ba8476804f 0x2cc1c48acb0545 0x1040ba87eb102e 0x3ac094812301d2)))))) (q (q (q (q (q (w 0x1be4225811280b3 0x126c24c84fb0df6 0xe2414f8105095e 0x1f8c40788090292) (w 0x2c0df8d4300b2 0x3043e1405981d6 0x9e01380590f7a 0x56c01388ff0139)) (q (w 0x125202cc0270016 0x166013805901a2 0xa2c007800901e9 0x33ec304816b0122) (w 0x22240b887490e56 0x32bc63480bb0692 0x3433583d51092 0x3ac61f8d430a6e))) (q (q (w 0x9c02c800b037e 0x13ac33581708013 0x2440b8389095e 0x48a004c02701d6) (w 0x65454781290402 0x4ec00487e500b3 0x2c013815b01d6 0x32bc05d821c8013)) (q (w 0x20143ff83890cd6 0x2dc00484c30fc2 0x1af2004c00b004e 0x2eb419280278386) (w 0x60c47b81f50346 0x4441b885f0436 0xb74075830d0276 0x461dc830d0646)))) (q (q (q (w 0x443e5811b0f85 0xf82008c00b0012 0x442618011008a 0x1ffc09d80588023) (w 0x240c383c501d6 0x130c00880b70016 0x2c0048011030e 0x1244132800e8013)) (q (w 0x1eba008c0370cd2 0x1632022c7a90182 0x175c0228059837e 0x2c00488ff05aa) (w 0x29c24889e6808b 0x17ac3258a47006e 0x2944022407b8bae 0x2a0a045c00b0012))) (q (q (w 0x68c5414091837e 0x2445ea87ad1176 0x2c05b8bb5063a 0x1160458009008a) (w 0x162045c66f0445 0x342048c2d50bae 0x2dc04887ad0116 0x2c00480450116)) (q (w 0x6fc09a82d08013 0x2c0e4834505b6 0x17a022c8ff0012 0x1141de83c503be) (w 0x11647f800b0012 0x19c42488367001d 0xb5466f405f8bae 0x24005800d008a))))) (q (q (q (q (w 0x339400a888e808b 0x24e33981c1195e 0x192447485ab02dd 0x339400a8c5b00b6) (w 0x14dc3398351195e 0xef433981ed001a 0x2c004804501ba 0xd1a004c00511fe)) (q (w 0x17a022c081010a 0x19c42eb82d5125e 0x4c3d5405f852e 0x154c6a7880c8027) (w 0x112c2b9865a8103 0x10dc37c83d10bea 0x2fd427e81590862 0x350c57c84d90102))) (q (q (w 0x1fcc00581bf119a 0x1fc43fc87df08ce 0x2c2be80130012 0xc8a009c0090f7e) (w 0x2c00983b9061a 0x4e00487bf04a6 0x2400982e90fdd 0xef400540138016)) (q (w 0x49c06d826c8103 0x2d040818a77071a 0x2c2be8085935a 0x2763d582a50c62) (w 0x4e00480130102 0x20615286310109 0x2402f80110f7d 0x2c00982d50bae)))) (q (q (q (w 0x1fbc174800a8023 0xfba008c0090022 0x135c361845f08a6 0x16ac1a182630bea) (w 0xbec0c8860906ba 0x36241ac82130e86 0xc741a488890b7e 0xf5442487df18d2)) (q (w 0x2ec3f7805b0a6e 0x19ac0d583cd195e 0x44005857d001a 0x2404e80090ff2) (w 0x1d7402c87aa8027 0xb5404587ef0bae 0x4c33781ed0f7e 0x14004800b0022))) (q (q (w 0xd7469783588013 0x1af46238d6a8017 0x149409d89fb184a 0x16ea008c00902ea) (w 0x9cc25d8013984a 0x460048011101e 0x16661d831d0cc5 0x77a02fca2d0389)) (q (w 0x101402f408598b2 0xa3c042853d001e 0x24008811b0cda 0x22e0d987c0810b) (w 0x2dc04588ff0109 0x205a042c0090022 0x21440e847b16d6 0x17a042c0110012)))))))) (q (q (q (q (q (q (w 0x240202fc009133a 0x26c3e1408b81be 0x1eba008c0850022 0x202c31680110682) (w 0x4a008c009010a 0x24042c27301d6 0x3ac53087bc8137 0x44004809b07d2)) (q (w 0xfa405f87a88137 0x26c00889490022 0x26c33580588137 0x16600480110a6e) (w 0x14941f48a610fd5 0x166008800900b2 0x207413982410021 0x1f1a04dc00900b2))) (q (q (w 0x164008809b1292 0x27659b81428137 0x1ecc04e806d0f8d 0x16600880590136) (w 0x26e06e80850f81 0x16400880b7100a 0x1f2401a40118012 0x4e139801280b3)) (q (w 0xaec20582a70395 0x524607873f0cb6 0x3467288090316 0x1f0a04ec0090022) (w 0x12ec004809d0026 0x2a02fc8ff00be 0x1a143458c81188e 0x4a407d810100de)))) (q (q (q (w 0x298423d809d8246 0x29e02f80090a4a 0x9cc06687550bed 0x252403680928177) (w 0xc7402d80bb0556 0x21241ea80150b7e 0x44006866b195e 0x1faa049c009014e)) (q (w 0x32bc00a805b03ce 0x4400480a70126 0x2dc04d805e8023 0x4423b80110012) (w 0x2b644e64011800a 0x115c11089c30b66 0x16e2fc8bff0bee 0x267402989b707b1))) (q (q (w 0x24e13989dc80bf 0x1a1204dc2730481 0x311c06d806500ce 0xc04469835d013a) (w 0x1fe4139806586be 0x29e00280090022 0xb4a05dccd90fe5 0x19b406b8c1702d2)) (q (w 0x152c27580ba817f 0x1fe446a8725017e 0x143c33683450022 0x1fc4004800518b2) (w 0x1eac05387bf0022 0x26c0d540a78022 0x4400487f9014e 0x2404987f88137))))) (q (q (q (q (w 0x2fa049c0110136 0x1c940028b41063a 0x18c4081812314f6 0x24c3df80090136) (w 0x2841e640938022 0x1400880930fde 0x36c5cd89c08137 0x2f41d68c1901ce)) (q (w 0x19ac04987ef079a 0x1fe404d81ab04e6 0x4600280110012 0x26dc0598ad30dd1) (w 0x303c27983948127 0x126c04582a9095a 0x23ea001c00301be 0x26e0c480ef0fee))) (q (q (w 0x22050cbb51015 0x2c2032c00500ca 0xf605b85eb007a 0x33643a480970f61) (w 0x13ac0048011001a 0x2dc05889070a96 0x442f5864b148e 0x66446240a781d6)) (q (w 0x26c0948c611012 0x29c12f87af055a 0x291c00480eb14da 0x442f580b10c96) (w 0x1960028065016e 0x16435e409b864e 0xa9419b83310352 0x1660048c4f0c62)))) (q (q (q (w 0x1b0407684f5074d 0x18c419b81a9049a 0x16417282a5189e 0x166032809b0012) (w 0x2402c818511dd 0x202202cc00500ca 0x4405080050f0e 0x19402c809b8012)) (q (w 0x1fa40044059863a 0x286337894680cb 0x442f580b1063a 0x19602c8065016e) (w 0xed43ff88db151d 0x7c2f580b1000a 0x284109866f152a 0xc7402c80b700ca))) (q (q (w 0x125200fc00d0022 0x284058801f064e 0x17ac18e8059016e 0x1661ae801f8022) (w 0x143c00280a70f5d 0x1f0a032c0111442 0x339c4044017802e 0x236c27586870316)) (q (w 0x25c00b8d550c92 0x14ec00785b500ca 0x2ed451080370a1e 0x343258a47000a) (w 0x5e00885eb0012 0x2ecc088406580b2 0x2461d8b970f8e 0x442f5864b148e)))))) (q (q (q (w 0x14ec29e800f0a1e 0x4404d8a21000a 0x19600f806500b2 0x271439d83910459) (w 0x35401e8281068a 0x2400680371662 0x442f5864b148e 0x1ec01e409b800a)) (q (w 0xf60028011001a 0xd145d989070e75 0x143c29d800f007a 0xf600880370136) (w 0xf43d783450169 0x243258059148e 0x19400f80110bd6 0x1ee33480b480cb))) (q (w 0x2c2032c05700c9 0x442f5806506ba 0xcea00fc0b7003e 0x19bc07281311652) (w 0x2c400480110a6e 0x19600880b70bd6 0xfc01f00b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,97926570439980817106411539),(2,52),(3,220453289377796),(4,2089000),(5,1819489987746766889),(6,163),(7,14631420108),(8,2089200),(9,4169347002364370165780),(10,15101305038),(11,77077286110156010960715830),(12,631422265749181002391869472925),(13,9798992004),(15,17113456688),(18,569512871704852527901645709457),(19,2140070039669958869012),(20,4169401049958079438853),(22,15101075639),(23,123709689569481),(24,64986515060305552884154408),(25,8523409194579947683904),(26,18135842856281024290144260),(27,140203907539151),(28,571987392802971689),(29,8523620417),(30,631414406845441358571137122358),(34,8523301065852458090536),(36,53331481927688),(38,4764893191),(39,21460573363691889757585447),(40,171521921312975734880702010087312726663221),(41,7584096335),(42,218256615120900),(43,696375),(45,2292184662248006083130300085698564),(46,1035941177416278183),(47,62128917225513),(50,140202832732224),(54,15101075511),(61,9408924968260255612969),(62,79723788034088),(63,532372553909757400551726178345),(64,56078784438312),(65,79723788017704),(66,508953491499556905),(67,110510650499112),(68,25692551701197325070286852),(69,50583239565331),(70,5435965562736259444524163035881476),(71,4649083966363760402497),(72,1148550411634270248),(73,222657614880841),(74,54172004148843778249769255118813184040),(75,9408924963311849848989),(76,126458937974886),(78,35737685008404),(79,31133566358615309953417220),(81,132506252320956),(82,105007722962973),(84,1144020420506026056),(85,463901001746030614),(86,56630687965263),(88,1148535560240545856),(89,53332018831433),(91,712789),(92,162179173105668),(96,6510256201),(99,30829748429675369062522886),(100,123709421002838),(101,28715161434176124608938005),(108,123159664451668),(112,4685909884021946785821),(116,46732801024005),(120,1085491218206875701),(121,2048731366867555096260306188517382),(123,77077913371520365246292130),(131,2656578866585255673860),(134,76775091548749305166241985),(135,1819489987679658030),(138,4685765757837814939654),(139,999917328065290387),(140,7932955736791659372584),(142,3320765255823652986886),(143,572013781216305193),(144,3800277006303818514436),(149,17115128945972698464917962596785750020),(151,572019281995743270),(153,596747552310615229651164332085),(155,531481385576685615),(156,572024230805119023),(157,46733606740021),(158,1842007985816510510),(160,15100207168),(161,126458937524252),(162,1543667719),(163,9445746393866841956512),(164,55531981676597),(165,72846562322402519974977681),(166,224855966785577),(167,508963389251969103),(168,77380144857966260683284574),(169,213858702778372),(170,7932969247590541787283),(171,1153045214363582679),(173,8855477610603995463744),(174,6375858184),(177,15436791910),(179,126458871332948),(184,9445723813188353990709),(185,1035951622306185270),(187,572013781216280623),(188,37364140714160592044163942737198770835538089254952),(189,69825297104947),(190,224307217989731),(191,77378373727311666691154065),(198,279807697290302658488111005712),(203,963823652208910391),(204,255031667983396377978766172164),(205,227806659780197648862632189972),(206,123160135065756),(207,382845555107602472),(208,571989053793553297518934163496),(210,9408924962762563305558),(213,15100182592),(214,56627600588807),(215,4685909884020201807881),(216,34156176249234388490338350),(218,10846928735012546469894),(219,572013783632502857),(220,1080987618579972150),(221,100617059360808),(222,508942496181952557),(223,127005875298344),(225,218256749535252),(226,4169401056556558491652),(227,77379369923548686120828981),(230,279794095878617722693699551236),(231,9445187876035798409257),(232,117661166739542),(234,18438074320190232779202568),(240,382837857251065897),(241,56629211357225),(242,72846340790326953545629736),(244,1787975784867225609),(245,8892123372181184028817),(247,6789194543930004275240),(248,8560118009300832780328),(249,55531847458845),(251,8560118009300832550952),(252,9371846795138343542856),(255,2361457992901016780828),(257,34088551882759),(258,4686004479958308077606),(260,123151678365780),(261,968375087236694163),(263,531478638341349426),(264,102266259734690),(271,4685981958108189401125),(274,105016045478050),(275,77380144857960215316136109),(276,722987209740900535980469157892),(277,69825900978223),(278,132505916678317),(279,77379997225455333127299232),(280,633896635039470614642577350709),(282,58337681405931762861875240),(283,906210496505607186337577525326),(285,3320765255823653052420),(286,62128917225525),(287,61026586763311),(289,1085436786341503017),(291,77077913254424017497407516),(292,3691421701),(293,62127776178221),(299,77380144655278989489971345),(317,15033171989),(319,572022031244566587),(321,33853944681726445720387612),(323,1085469776657268881),(324,106114751766568),(329,572024230469156911),(330,106114751537192),(331,132504104607784),(332,132503030603816),(333,250083232999524664507516551188),(334,97926681115942210632744964),(335,454910297112125460),(343,2068986535140217422234470829850628),(344,72543813890235456817635369),(355,64878099079175),(356,572019281593229374),(357,131948911960085),(358,8892375605649576943782),(359,4686004481606971686959),(362,132506789404712),(365,106115288719400),(367,572019281995890735),(368,3691421715),(372,15502860341),(376,15436791927),(377,314470925933361388378298949704),(382,314470926154735826961646960686),(386,1819524076029878325),(390,128108608430120),(392,103915527094429),(396,247613700187312731283102154756),(401,1044962120432017448),(406,224308895670348),(415,126450682732565),(421,27203708975713965157236780),(427,35665710034617308832768041),(429,55617339886213690410459230),(433,100064081641525),(436,532535),(437,2576168112700791787168167268515856),(438,4362510365),(439,50583239565348),(441,17047404670),(446,1476534279),(447,72846303851798961427906600),(448,11953940570858649591812),(457,3800484189479333322759),(459,314465787703444085630595989524),(461,14362574876),(469,414377900398723092),(472,15033172055),(473,1837538473465782352),(478,1148544911525994536),(479,1044962121572868231),(480,869299193969426472),(486,6845816885),(487,101167352037399),(489,572013784035155975),(494,69827176570927),(496,15034138720),(501,255033179546553315131432206357),(503,224306412503116),(506,454914145604190228),(510,129757473153181),(512,292768613348335620),(520,67627347927078),(523,8523409190180961648704),(526,490921499461754888),(535,53332622827535),(541,46733271146501),(542,1148550411634589889),(547,26642407428),(549,218257957208073),(550,17046683735),(554,29140413915141),(557,131951194325124),(568,33853243727977340482420752),(569,70126220946838673564442760),(570,4685981958111478079526),(573,131948912115776),(584,1153061708313092311),(586,14362787894),(587,240188780698889960293157453830),(591,64877494984723),(592,14757823148216879308818),(604,55617339782623201728381015),(609,14362869824),(610,140200551833772),(627,4021840609816753848364),(671,5704687624),(681,508967237811183693),(686,405366852517289988),(703,36876591429803774273183794),(734,123325043930958643830816797),(744,3394583758416736583686),(781,486444288650149893),(810,69826371108926),(811,46733808074805),(813,3557064723),(833,216055242866692),(834,218254266122244),(835,414377898519330836),(836,213858904293420),(837,222652312633348),(838,224851335888900),(840,21762140573662811898560516),(843,3350793),(844,3318029),(847,531481387455406087),(850,3318043),(851,3431499767861364768796),(853,1148550411634614491),(859,3350823),(860,216057927548972),(862,217707194990636),(863,216060075294796),(864,222105241501740),(865,224854020571180),(866,454910296507981865),(870,2751643655),(876,3252549),(877,3318085),(881,3318087),(884,222657145061452),(885,217709342736460),(899,2990429),(912,54429382639636),(927,486444288650321940),(944,140203706032311),(950,56631359103049),(979,454900949786730537),(986,436895897461628957),(1000,35737685065757),(1001,1753188),(1002,32989040254996),(1003,8523358268),(1005,69823350874141),(1040,26391030824967),(1045,5704687638),(1051,46733271162933),(1057,69825901289545),(1058,15052998081041377378381),(1071,30240126828564),(1073,53332018757661),(1079,3320765255823988736044),(1091,53332488609865),(1092,1148522920622260386),(1093,56631627382820),(1096,38387748713328161289912356),(1099,572019281996005438),(1101,67623522172948),(1103,8523538487),(1105,72846340961476933524832328),(1109,414377898989232148),(1110,8523358256),(1111,3136320334185749331972),(1113,32989040255012),(1114,30226466255621554296102916),(1118,571992890495377446),(1120,8523620432),(1122,454892702644117542),(1124,90713266470932),(1125,900825484295184448),(1126,62128917282889),(1129,3557105669),(1130,62128917299217),(1131,218257957208068),(1135,269893900553137056182186655785),(1136,40136872591401),(1138,1823997983205769222),(1140,900819986737045558),(1142,508960089106333737),(1144,56628540219439),(1147,1122324),(1149,382843355278901268),(1150,46732801359908),(1151,5704704053),(1157,1967624014094070759004298413441052),(1160,4899397639),(1163,572019281995980887),(1167,1000271571706995785064201109508),(1168,454903698095939622),(1169,8523260544995784310824),(1171,35738154770449),(1173,21441953300487),(1177,8523620407),(1181,572024230469492830),(1183,31131795439656287464644612),(1184,38387748699818460912869414),(1185,1040455223679312073),(1189,224855966539780),(1190,531485236082286630),(1191,38387490413869084560539692),(1200,62127306473489),(1202,8892199939423438389408),(1214,40135395975204),(1216,56631627399206),(1217,9445579698001150713924),(1218,106115557081250),(1220,127006881923183),(1223,454896551270432809),(1230,62128917225549),(1235,218256749289476),(1236,8523620444),(1238,450580),(1239,572022030372397118),(1240,1837530776884428881),(1241,29140346839060),(1242,2751700997),(1243,6510305365),(1251,64875347238931),(1252,696339),(1255,69825498669085),(1256,69825498669141),(1257,454892702778163205),(1262,4362526768),(1263,35737148137501),(1268,69822679752751),(1274,69826907979835),(1275,69826908004411),(1276,8043748802220925706402),(1277,26642915369),(1278,4899282966),(1283,4362469423),(1288,454917444138770437),(1293,4132561606655657517102),(1295,140203907727582),(1296,140203907596478),(1300,572019281996005467),(1301,531481387656945711),(1303,59380540940324),(1305,531481387456012367),(1308,17531416839961858464342022),(1312,98834371735454046510235724),(1319,1071984270166909129),(1321,531481387656732679),(1324,5152264412786800244220819554238480),(1326,43985364631593),(1328,4899282964),(1333,60480052568102),(1334,6375858196),(1336,139644487065684),(1337,454893802491289620),(1338,572022031244574779),(1340,140203907621071),(1348,69823350833199),(1349,1085495069048758447),(1351,454899300049461268),(1357,9408924972108614082722),(1359,77380661380308376600780976),(1360,1837521980522930254),(1363,1824027674583752780),(1364,1783495277937418316),(1366,9445881514498435940514),(1367,53332622778385),(1372,486444291670548557),(1383,531481387657076783),(1386,98531217821736868141146180),(1389,463906499438460975),(1403,140203706032318),(1404,62128917299273),(1405,62128917282833),(1406,69825498619933),(1408,30226134187202777844858884),(1410,69826572460105),(1411,6510272592),(1412,9445818464107209556049),(1427,3557007382),(1437,72846340934459736156848304),(1441,35738288988177),(1442,8523276341),(1444,4899127313),(1447,2751627281),(1452,571992890495377430),(1456,100616455241791),(1461,3800484189480675614761),(1463,5192893615759762727196541350101168),(1469,727944410211952903635519995910),(1470,1085497267333898397),(1471,29319882602901317951209476),(1473,423386197889835030),(1476,8523538497),(1496,1085495068646285488),(1498,140203907670206),(1499,463926291520200745),(1512,139652338819167),(1513,17047142519),(1521,869295895434592406),(1524,508967235126427693),(1526,46733271195701),(1527,6510329933),(1530,3431499767861163425820),(1535,508967237542551600),(1536,572017632325853246),(1538,9445818464106941358281),(1543,454892702778335252),(1545,17047535735),(1547,10469416981),(1553,27203967239142594794635270),(1554,292763115857453076),(1557,3726656680787848798228),(1562,572022030170824763),(1565,463904850171043881),(1567,4899110929),(1573,247613700556333164107648778244),(1578,141303418191936),(1584,238715522013962260),(1587,1157525167309324342),(1595,869299743725289634),(1596,9371648620262064889941),(1600,35737685041172),(1607,722987208043732520057752944644),(1612,8892344074404938121361),(1636,722987208486467894123423760388),(1640,2361467001749538906140),(1644,9445723813186206244884),(1648,9408924975409699152034),(1658,999920078253678749),(1659,9408924949018198687901),(1662,19647295310230786880356356),(1663,30829600855720029130375172),(1686,250089278182088114108220383238),(1689,69823350825001),(1691,35738289037329),(1693,123709890871380),(1694,62127776047141),(1697,824249995636416541),(1699,277329097792774594871943348260),(1700,123709889871900),(1702,55531914305541),(1708,40135731519517),(1714,11953981098307493601284),(1715,62128917159965),(1718,531481387657338959),(1719,88859811120687052333850660),(1722,29319919532424863888818204),(1725,1837530776884461597),(1726,69826371108911),(1727,224853684822022),(1731,463918595274473513),(1732,35738289086493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2511224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e00480930015 0x16628f842f02c9 0x1cec5b580190f51 0x1d2200cc7b30f62) (w 0xe3c6a34093812e 0x263c3d38625054e 0x2114374409b8316 0x1a944db812d00b2)) (q (w 0xd4c3da800b0006 0x4f436e810f05f6 0x96c00885eb0136 0x64049801f0012) (w 0xd44008800d0f6a 0x2403d80050012 0x1eba001c3510022 0xc7401e807b068a))) (q (q (w 0x2e0088009002e 0x1ed400240038006 0x26c5b58050802f 0x192c3e9800504b6) (w 0x442f580b1003e 0x1ff41788009016e 0x15c05b80031002 0x121c0e7872a8007)) (q (w 0x16d454f8611048e 0x19a401b8491001e 0x175c00f82590012 0xc13887b50022) (w 0x66002801f0012 0x73c0f5814b0fc1 0x222433480170736 0x69400287270ffe)))) (q (q (q (w 0x341388019092a 0x15f400f82590012 0x2dc00880030bae 0x17ac00580b08007) (w 0x1ea005c0b70022 0x2400583510006 0x16d40a840038022 0x287c248850f001e)) (q (w 0x175c12c8669006e 0xe02b80028017 0x27ec35e813b0009 0x2400f825b04ce) (w 0x5c0328002802f 0x4432582428007 0x28840528742802f 0x440068097000a))) (q (q (w 0xd2a00cc0030f56 0x277c2778a2b1ada 0x1d0c3f987d11b12 0x440068097000a) (w 0xc3f880090c5a 0x64287854b17de 0xc3d587f50fe2 0x640f180088033)) (q (w 0xc0b380030fea 0x2c1c1438b088033 0x22245a185b70e4a 0x3418e83490cba) (w 0x25c3a1401f8cd2 0xc7400f87ef1b12 0x19a40028bb50cbe 0x1fc400485d7001a))))) (q (q (q (q (w 0xc3d580110032 0x4400589dc803f 0x7c00c80030fe2 0x7c00187f1032e) (w 0x1f4412d8a1a8017 0x33dc4c78743054e 0x16ac207864905f2 0x1fcc5db818b145e)) (q (w 0x17ac0068a791a76 0x44005866f0006 0x1400187f50012 0x89c11286488033) (w 0x33845568d3b001e 0x175c3378a79176a 0x343d580190d56 0xda400580030022))) (q (q (w 0x4a463081988017 0x1d0c60b8a6b136a 0x2bdc04b87f30b7e 0xd140048011001a) (w 0x14001800b0f7e 0x1fd406c80030fea 0x5c00440198006 0xc3fa80190f56)) (q (w 0x2abc2438724802f 0x3dc2dc87df0c22 0x2a6c287853d001e 0x19c42eb8491001a) (w 0x192c3d5807f087a 0x5c3f880090bd6 0xc008800b0f7e 0xc00587bf0ec2)))) (q (q (q (w 0x2600880170bae 0x42c18e82091705 0xc3d580090fde 0x2c3df86710cc2) (w 0xc00880170bae 0x4400b85d70ec2 0x26001800b0f7e 0x24001800b0355)) (q (w 0x2b6c09581228007 0x20c22d4009854a 0x43c01a400b80fa 0x40407d80710d16) (w 0x5e64081230252 0x320409180fb0399 0x4a408080710033 0xbec004401f8246))) (q (q (w 0x7ba004c2490faa 0x31e43fd403780c2 0xc06087fa807b 0xf2c0444051960a) (w 0x1662a6845100af 0x14602880c10ff1 0x1443ef823d0fd5 0x1960fc87de80a3)) (q (w 0x29c202cc52100b1 0x1fea03dc0030182 0x1fe001807d8076 0x2d143d582db12c9) (w 0xc5c12b4083801a 0x5a404140898cee 0x2abc392807f0f7e 0xc06087fb00f6)))))) (q (q (q (q (q (w 0xec3de407b80a2 0x2a40bc87bc80ff 0x1b6425687a9072a 0x2aa455388af01fa) (w 0xecc27986970d1a 0x1fb428e80eb0a9e 0x20c2a283aa8107 0x20ac07587ed0a3a)) (q (w 0xc01d87ec8107 0x41c22c86ea8127 0x1ef405487a90386 0x20c5f7854d0126) (w 0x20ac09480e90082 0x1f7c3f689d101d6 0x1442f5800300f6 0xf444385d08083))) (q (q (w 0x1c403480b300b2 0x1040018c170252 0x2c9c0d78128807b 0xf43fd8743182e) (w 0x10403280410006 0x30d45f6403d8006 0x1660dd89848083 0xf4060805f0fd5)) (q (w 0x1ee13f81fe80cb 0xc22041cb6102f5 0x24e15b82b9030a 0x1fb42f580a900fd) (w 0x19406087a90006 0x80c67e406591fe 0xe4318832906ae 0xc032807c8073)))) (q (q (q (w 0xadc66882b880fb 0x7fc4c4827e80ff 0x68c12e8269073e 0x7640ee83d1056a) (w 0x1dc23487f50c4a 0x62c3928a2f0aee 0x31dc2d587f30112 0x4fc315822d16fa)) (q (w 0x1f4028800d0f7e 0xc3fd87df007a 0x14627580650f56 0x47203bc0991015) (w 0xdd203ec3a10752 0x3416d82d100b2 0x226006821080b3 0x27e204bc00d0621))) (q (q (w 0x3463b4099801a 0x286006817e8137 0x2cea006c00d0341 0x19d40ab8bb10132) (w 0x8ac0ed409989a2 0x1b143d840a5834e 0x1b1440c40a78f56 0x32059c7ed0ff6)) (q (w 0x16f2006c2db008a 0x42407f894b0d0a 0x35d42a540459ace 0x2ee5a28810816b) (w 0x48205ec203018d 0x23c45ff40bf8052 0x34f405f40c1847e 0x2fe06084671166))))) (q (q (q (q (w 0x30405f824b0241 0x24cc41284670052 0x2fe10b8be88053 0xa604080290175) (w 0x2ee2e3851d0c9d 0xae40c180370251 0x3061e2803c806f 0xb6c0df83cf0245)) (q (w 0x235c35e40c384f6 0xbec13180e701b6 0x1f5c456801f037a 0x1f0c40880c5865e) (w 0xa43d7880f0186 0x30e060880b0182 0x103c03e852706b5 0x30fc2fa83d101f2))) (q (q (w 0x11ac03a89611692 0xb7c0c640c78b82 0x29b43758a7508be 0xd6c22585270a5e) (w 0x2c9c09480f901f6 0x31c2e0862b01c6 0x68c00581f6819b 0x143c208859f022e)) (q (w 0x26c44b8651004a 0xc5c0b48235063a 0x1ca414a80cd0e8e 0x18ac1e283e1018e) (w 0xb6c40785c10afa 0x314407400b8f86 0x1ebc40880c30016 0x1d0a005c0290182)))) (q (q (q (w 0x10c45fa402580ca 0x12407580e309b2 0x1e45308af9119a 0x8da014c00b11da) (w 0x152c2a684fd08a2 0x269c37e87131552 0x244402480eb1afe 0x18ac03c8a6113fa)) (q (w 0x126152845501c2 0xa41e280650ff1 0x30e13d8a608053 0x2022005c0290016) (w 0x4400540298562 0x1b45a287cc8017 0x92c69e82ba818f 0x10416786bc819b))) (q (q (w 0x2b52020c0eb019a 0x10429785271846 0x2724223868d0dca 0x1a4091802d0f72) (w 0x106075812900e2 0x15a066c15b0f8d 0x1c4020845308be 0x6ac075812900d2)) (q (w 0x2c06380cd0016 0x15e06287fa8083 0x15c00fc0eb003d 0x7c0ad40418082) (w 0x2f4c60987fb005a 0x7e00580410c56 0x1f02020c02d0f99 0x7c40380c9018a))))))) (q (q (q (q (q (q (w 0x3243e0401f8016 0x2d6407e8038818f 0x15e02b81aa8073 0x40403888e5123d) (w 0x38c593812901f6 0x1a403880348193 0x87c15d40cd8252 0x1f409440d19366)) (q (w 0x187431f85830792 0x18b416f83dd08be 0x3ac066407d8b82 0x18b4064805700f6) (w 0x1f603e80c50b82 0x2fc06880eb00ad 0x7c00585c100fa 0x160c0278584803f))) (q (q (w 0xadc31282a7009f 0xc2202bc62d00f6 0x34203ec6e90d9e 0x3ac3fd40bf817e) (w 0x6402087b8818b 0x4a40348071135a 0xb43dc4041818a 0x7c02040c980da)) (q (w 0x170405f401f8016 0x7e008801e8083 0x210c22640bf879a 0x7e008801f017e) (w 0x16c205fc06d0371 0x15d420984fb0e0e 0xe240a48499095e 0x205c54787f9053e)))) (q (q (q (w 0x2fc3e5836d0a86 0x7c165801f0016 0x22b411580168017 0x187c31f8396803f) (w 0x33601e880a817f 0x1ca2068c03d0fe1 0xf43d740d3807a 0x260a06ac3c5168a)) (q (w 0x232c3e284af0292 0x23a425740d78356 0x1eac07581c709d6 0x3542a18b4518ce) (w 0x35600585eb078a 0x2042058c0b1100d 0x36600187fb00ca 0x20406ec0030f71))) (q (q (w 0xc206ac0d501bf 0xb6c0f281f1077e 0xc60df82d5052e 0x3e41bf80831191) (w 0x6fc094812300c2 0x20c05f836a8107 0x34c14c88ad1902 0x1f0c61f87db0276)) (q (w 0x34401e803101d6 0x2c2f583c5019a 0x1ff2041c62b01aa 0x20e1e2808303a2) (w 0x50c01687db0f8d 0x195c17c80d6817f 0x3360d588cb01d6 0x18415c818306fd))))) (q (q (q (q (w 0x9641b581290c42 0x1f5c456830105f6 0x34e31585eb187e 0x2a2c2988cf50111) (w 0x28c324800f0b6e 0x34c60b87d705f2 0xf1433a8015019a 0xb540df82cd0062)) (q (w 0x35404180bf0016 0x14240b887ee81a7 0x350c33a87ff0e8a 0x2fc0df80d3018e) (w 0x20e06a800b0106 0x207a05fc3c501b1 0x5c440c40d38006 0xb3433a80150ff6))) (q (q (w 0xb5404881bf100e 0x35404180bf01a6 0x1eca041c3cd0016 0x1240534091968a) (w 0x20c00580c30bd6 0x1e446982ae8093 0x29e0c5865b1242 0x356401280511351)) (q (w 0x12406182bd078a 0xe406640258106 0x19d415280f108aa 0x1e429f87f28073) (w 0x941e28039014e 0x2ca012c0830016 0x20c01283c50006 0xe600187cc804b)))) (q (q (q (w 0x1332024c09b00b1 0x2840ce82d700ba 0x1d40248729045a 0x3ac091812901f2) (w 0xa5c16d84d501a2 0x1ff462a87c30f5e 0x2c1e28b450182 0x66a024c0250afa)) (q (w 0x142400a873b084e 0x6ac07581c709d6 0x2c33a83c5005a 0x4ca00ac049168a) (w 0x540d5862d078a 0x56012800b0092 0xe400180c901b1 0xfaa00ac3c5002a))) (q (q (w 0xa9c15b4049854a 0x7c00a405185f6 0xb1c14e401f804a 0x1b6c345844b0752) (w 0x33f41ac40598d7a 0xa940bb83290406 0x1b0202ec0db01ce 0x2a2202cc62d00b2)) (q (w 0xbec02c80758456 0x36c07380eb0fae 0x28618087d68107 0x9400a801f0106) (w 0x1abc1148584803f 0xd7434582330472 0x5c20080fb159e 0x48c094806900e2)))))) (q (q (q (q (q (w 0x540128c810c5a 0x5e00180c4802b 0xec200ac01f002a 0x1db404780b70356) (w 0x5442185eb003f 0x7fa00ac0250016 0x298400a40699366 0x29d4250857e80e3)) (q (w 0xea4003833513ea 0x1e32082a70c5a 0x4044fa8d7f0659 0x1c52e88e1080e) (w 0x3ac316812700b2 0x1e405280db01ce 0x19440ae864e800f 0x1b74310829d0b02))) (q (q (w 0x28bc10b8d7f056a 0x10744be81ad03b2 0x3ac3168007030a 0x1fea003c07901ce) (w 0x1c00b40598006 0x1e00a802500e2 0x101c0db814d07dd 0xe9452e80ad1b0e)) (q (w 0x5400385eb003e 0x217a003c00b004a 0x8d2005c7d50436 0x1d243d882db062e) (w 0x152a00ac31d139e 0x1cac00a82a5041e 0x9e42fd89b1135e 0x18ac2738aa711aa)))) (q (q (q (w 0x1b1c361817d0d82 0x118c46040158d72 0x5631589f7002a 0x1ec400bc02d1011) (w 0x19e40b68146803f 0x1ebc3d6873b021a 0x1dc3a540258f52 0x7e5a2801e80e3)) (q (w 0x14846be4015802a 0x5403cc5c900ef 0x26c42fd4015803e 0xbfc15b401f8362) (w 0x2a9c6bd4083854e 0x359c04186c30d82 0x404091408f81c6 0xaec0c98035014f))) (q (q (w 0x2b6047803583fe 0x2ce00a862b13ee 0xdf420a8047015d 0x7c13c8afb00c6) (w 0x1b1c361886f1362 0xfc0b0401f8d72 0x26a4080812709be 0x1b04345801f0a26)) (q (w 0x39c06d89f7003f 0x5431585c70166 0xadc15380ac808f 0x9e42b785f6815b) (w 0x2fd4364862915f6 0x193c2898aa70196 0x7c1538641056a 0x36c07380eb0aa6))))) (q (q (q (q (w 0x18ac047807b015a 0x2354177818c803f 0x147422b82c90176 0x543158047003e) (w 0x186c17e817a803f 0x514593404793a6 0x18944e940af81c6 0x20c35e80551a9a)) (q (w 0x7fc15d405581c6 0x2ce4e98193054e 0x6fc5f18289006d 0x1574202802505b6) (w 0x149c059812301f2 0xd415386410ca6 0x171c02a862b0c96 0x1af40538684804b))) (q (q (w 0x9403f82a70552 0x49a012c0550166 0xd6223815f007e 0x1ff201bc1ab0fc5) (w 0xc34527403f818e 0x1c401280eb006e 0x545a285bf00aa 0x9600f803f000e)) (q (w 0x18843288a6d0c9d 0x18ac02a807b056e 0x1560d587f0806f 0x9401b80b381d6) (w 0xada00fc015003e 0x1ba431086cf0612 0x18ac1648293135e 0x2ae42fa402583fa)))) (q (q (q (w 0x8ec03e40378b5a 0x5415b89d30a5e 0x18fc32a80370166 0x4e419e86210c3a) (w 0x7c0fe85c900f2 0x3200ac62b002a 0x6fc40387ed0416 0x2042006c2db077a)) (q (w 0x37a00fc0030192 0x1c00a80d3001a 0x163c2df807a802b 0x1f145a28923015a) (w 0x1ef41dc830d0c56 0xe404787c10f8e 0xdc07587be806f 0x134401984c6806f))) (q (q (w 0x1f0c03c80368067 0x1f0401c87bd082e 0x5600380150f8e 0xde19480bd1179) (w 0xc344a1802f08e5 0x1ee3ff87e51012 0x1ec1978047088d 0x1c4091812900c2)) (q (w 0x11e2e3805106da 0x1ec39580870fc9 0x1944010889a80f7 0x48c094832f088e) (w 0x14435e80470c56 0x18c04640478076 0x149c096406384ee 0xacc35e8891006a)))))))) (q (q (q (q (q (q (q (w 0x1ec3eb832f05f6 0x1a64352868b00c6 0xdb401d8071060a 0x11c07380db0c56) (w 0x9e0288026806b 0x15e4023c0031031 0x6401080230e42 0x6601a8129014e)) (q (w 0x6407580110ff5 0x281a008c5eb006a 0x1c00a801104c6 0x1f1c05480908023) (w 0x1ea200ac64b000e 0x1eb200cc7bd0062 0xd8a010c7c10152 0x11ec3f787bf0062))) (q (q (w 0x560088015000e 0x153c045802b1601 0x13d443180af0d0e 0x1af2011c0eb03e6) (w 0x27dc091812903d2 0x2dfa015c0eb0c56 0x4a405385cf01d2 0xac4d489c900ee)) (q (w 0x1eca00ac01501d6 0x1eba015c7c70152 0x2dba01ac7c30062 0x122420b82970cea) (w 0x641dc803509a2 0xfc5a2802b05aa 0x1c23d864b002a 0xc406f40158022)))) (q (q (q (w 0x5406980b10072 0x56008800708f6 0x250c01788f708e5 0x2014407830d0596) (w 0x27a41ae40198fd6 0xca41ac82fb006e 0xd60cf87de8063 0x96404c83230f5d)) (q (w 0xd41dc82d5115a 0x176c04b40358032 0xde33a80a3180a 0x22432a850f19e9) (w 0x184c2db85bf0bb6 0x1f5c19782590462 0x228c01b800f115a 0x14240df84890cea))) (q (q (w 0x1f843a287ad0ffa 0x6416a8031006a 0x1c1b6803b00e2 0x2092007c0150022) (w 0x34dc34840198006 0x9c05382e1064a 0x9243fd80eb0252 0xc8c06e40278006)) (q (w 0xc3f683b9004e 0x201a013c0d305aa 0x6401380318006 0x440038015001e) (w 0x460368172801f 0x561b6803b00e1 0x663df80a90f55 0x1dc013c62100fd))))) (q (q (q (q (w 0x14842df864f0caa 0x1fea01ac62b149e 0xf34007403791fe 0x1fd44ce81c4801f) (w 0x4640aa801b003a 0x4404d82db1016 0x1ecc00187c70056 0x6c180835e8037)) (q (w 0x84c19f800b1366 0xc5a287ec8017 0xf43f1401b800e 0x2843d487bd005a) (w 0x3c00d80030fda 0x5c3e2401b800e 0x63c3f98afd0f62 0xf0200bc3070576))) (q (q (w 0xc3401a401d8136 0x8ba01ac00b002e 0xff433c816d005e 0x1ebc3d2873b1286) (w 0xc3400b80350646 0x1eaa00bc00b0772 0xc3400b80eb0646 0x6c050800b0772)) (q (w 0x5e0408007001e 0xe43fd80eb1901 0x20400b80dd001a 0x3c00580030962) (w 0x743e0400b800e 0x84c05087ad037e 0x9bc1af400d85d2 0x2ed43e088050602)))) (q (q (q (w 0x3440384c5077a 0x84c17480810f5a 0x2e0058163001e 0x1fec0758a73008d) (w 0x360058b450006 0x44405805f0fe9 0xc00587c70056 0x3e00a8007001a)) (q (w 0x1af2008c079011d 0x56223863f07ba 0x14c4698123016a 0x1f7a00bc9f70a42) (w 0x1ea401687e300ca 0x75200dc00d000e 0x29c08a401d8096 0x1f7c015c0eb1392))) (q (q (w 0x2c003801b0f7a 0x2bf400880188037 0x30ac3d8402f8006 0x1dc35e403581d6) (w 0x27ec01ec471085a 0x13b44fb88c100be 0x3ac5a7803509e6 0x12e31580070f56)) (q (w 0x188415380bb1215 0x18ac00b40638576 0x111c366401780be 0xf7436086bd0d16) (w 0x14c35380658c7e 0x36c4fb89a91182 0x2a400b80eb01ce 0x5e3158003000e)))))) (q (q (q (q (q (w 0x17c4fd8bef0079 0x27dc4608521136e 0x5c3df80eb169e 0x18ac003802f0096) (w 0x13ac66c87b0802f 0x1e943d780350cf2 0x17ac014402f81d6 0xa6001802d0152)) (q (w 0xbc01480330f85 0xee4003801700aa 0x6c005803b002f 0x1fe2014c00d001e) (w 0x5ac4568c9904e6 0x1fc439284d11a92 0x34cc0f0402d8e86 0xdb45a78051005a))) (q (q (w 0x49c00e8114805f 0xb40398271124e 0xa401780eb01b6 0x3c00d801706da) (w 0xb2007c00d0016 0x5e1978b431b12 0x6e054805f0ff5 0x37400187cd003e)) (q (w 0x11c0c588fa803b 0x1840428a590706 0x1fec0758b4f0252 0x4c41240298006) (w 0x3c014801c8027 0x3e006800b000e 0x35bc410806f0171 0x6140fd826b03ba)))) (q (q (q (w 0x1ec405487c4803b 0xaec110873f0053 0xc00e801901d6 0xd7a00ec1850cb6) (w 0x1c00e830104ce 0x36007800d0016 0x196c037806719fd 0x7ec13581dd03ae)) (q (w 0x545fa400f830a 0x14c09188d317de 0x445e889a913ee 0x2fd200ac62b0c96) (w 0x27dc0298bef00ca 0x38c06d8bd11352 0xfc315801501ce 0x1c3258021001e))) (q (q (w 0x2d14006816305d2 0x18c1b7400f8016 0x56075862b0572 0xfc010805f001d) (w 0x2d1432580070016 0x3e006816305d2 0x2c007802b0fdd 0x2e006816305d2)) (q (w 0x58c00582e90061 0x234c022400b801a 0x104008400d964e 0x2d1401b400f81c6) (w 0x10402b401d8006 0x1341d740218b82 0x115c0128a41026e 0x10401082df08c6))))) (q (q (q (q (w 0x1a9a010c00f0c5a 0x148446080531452 0x8407580259352 0x3e0058007001e) (w 0x1afc35b86df0129 0x28cc1fa84f31542 0xa42b5862d13a2 0x1c007801901d6)) (q (w 0x3e00e800b0006 0x3743fd823d0151 0xc00e800f0072 0xb6c25c400f800e) (w 0x146444f84950032 0x2dc3df800306e6 0x2c003800f0962 0x38c6308010801f))) (q (q (w 0x24a00ec0250023 0x8c41b86cb05ca 0x11543fd815301d6 0xa9461d80ab023e) (w 0x7400740218006 0x16c15b401d8016 0x2674094862503a6 0x62c07585c105e6)) (q (w 0x3ac02080150312 0x12c4008801d002b 0x76003800b001e 0xaec1c782a70505) (w 0x62c5db8c0f0e7e 0x6407580230052 0x3c0108003003a 0x5200cc0070016)))) (q (q (q (w 0x9a008c7ef0022 0x127c24b893b034e 0x11d40a789171802 0x4428c83d3001a) (w 0x372006c5c10c5a 0xc00c80390036 0x1c005800f0042 0xdcc00680a88023)) (q (w 0x8400884c3092a 0x2c003800f0006 0x1fea007c03b001b 0x1c001800f033e) (w 0xbec0244011801a 0x561528adb0602 0x22cc10a831f0091 0x2400a835f06b2))) (q (q (w 0x272004c2a515b6 0x3c00187fb01d6 0x23f2006c00d0022 0x3e0758319191e) (w 0x253432a833d0369 0x3c04a85cb0a5e 0x1a0c35786b50dbe 0x29c07489c90d16)) (q (w 0x12c4075862d0252 0x2602007c055168a 0x46075804d0726 0x3c1f08141007d) (w 0x22d44a08588801f 0x12b427884f9129e 0x5631680cf0116 0x188c36085cd0b09))))))) (q (q (q (q (q (w 0x66400a8c4b0d16 0x2c9c09480a711a6 0x18b4075808318c2 0x231200ac00f00aa) (w 0x303c32d893f013e 0x540c5856b1422 0x1540758c610106 0xa9c0344015801e)) (q (w 0x115421d80a503ba 0x66075806f0312 0x22ac32b86db0701 0x6e07581ff0d82) (w 0x3ac0d6831911f9 0x69c19e8204803b 0xa2010c62d0b9a 0x190419a86510b82))) (q (q (w 0x192c00e81850036 0x5400c862d0042 0x660078055023e 0x303c15d82a70535) (w 0x3ac00a80190316 0x3e007802100aa 0x3e007801f0071 0x80c08782490d15)) (q (w 0x1743ea8177138e 0x3c31682a50652 0x22b4097827c802b 0x66094806b065e) (w 0x13c5bd85cb075d 0x451c80188037 0x602886b90d8e 0x13434f892b0b0d)))) (q (q (q (w 0x332431282a90d16 0x1b0434486a90002 0x22b2000c62d00a2 0x6a000c0011366) (w 0x1ae435886c10dc6 0x49402189808033 0x2a3c00c8a53009a 0x3c31684b100a2)) (q (w 0x35942bb401b8ad6 0x43c15986db1116 0x6c07387d70ad6 0x3400780150fe6) (w 0x6200ac0070016 0x15ac0088019951e 0x3ac09d80090002 0x3c2588075002a))) (q (q (w 0x2c3168007001a 0x18b40288018802b 0x2e243f740198ad6 0x4400c401b801e) (w 0x3ac00480750002 0x3c00a801b016e 0x6003800b001a 0xac00780170fbd)) (q (w 0x196c3454009801e 0x62c2b58a110022 0x5600487d28023 0x103c69688df01e5) (w 0x2edc0d6865b145e 0x8400780150316 0x1b0400887d2802b 0x54075813b184a))))) (q (q (w 0x3c00080210012 0x6003800b001a 0x26007819f00b1 0x13440b58c990025) (w 0x1fb440885090e66 0xc1b98751169e 0x164075836d0012 0x1c006800f0002)) (w 0x50016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2511224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u101 Z1901 101),Z2889⟩,⟨Z177,Z1215,Z2050,Z3318⟩,⟨(R u15 (R u12 Z517 12) 15),Z1511,Z2359,Z3774⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2613,Z4025⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨(R Z323 u5 5),Z1231,(R Z2086 u33 33),Z3445⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u15 Z1556 15),(R u15 Z2392 15),Z3905⟩,⟨(R (R Z934 u90 90) u114 114),Z1771,(R (R Z2695 u114 114) u124 124),(R Z4046 u90 90)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1143 21),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨Z404,(R (R Z1363 u28 28) u155 155),Z2203,Z3524⟩,⟨Z688,Z1583,(R Z2432 u79 79),Z3949⟩,⟨Z980,Z1813,Z2811,Z4069⟩⟩,⟨⟨Z141,Z1190,Z2024,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u12 Z470 12),(R (R (R Z1446 u76 76) u90 90) u124 124),(R u37 Z2287 37),Z3645⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1634,Z2483,(R Z3995 u106 106)⟩,⟨Z1022,Z1864,Z2849,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4133 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u37 Z1907 37),Z2905⟩,⟨(R Z192 u76 76),Z1219,Z2054,Z3323⟩,⟨(R u12 Z521 12),(R Z1524 u62 62),(R u126 Z2371 126),Z3816⟩,⟨Z897,Z1726,(R (R Z2619 u52 52) u179 179),Z4030⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1109 85),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z353,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3488⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1560,Z2399,Z3909⟩,⟨Z944,Z1775,(R u101 (R u85 Z2742 85) 101),Z4053⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1157 85),(R u101 Z1999 101),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R u1 Z411 1),Z1372,(R Z2218 u105 105),Z3550⟩,⟨Z698,Z1592,(R (R (R Z2457 u16 16) u44 44) u176 176),(R Z3953 u114 114)⟩,⟨Z988,Z1825,Z2815,Z4074⟩⟩,⟨⟨(R u12 Z150 12),Z1194,Z2029,(R u126 Z3292 126)⟩,⟨(R u12 Z474 12),(R u21 Z1455 21),(R (R Z2325 u105 105) u125 125),Z3663⟩,⟨Z817,Z1641,Z2487,(R Z4002 u114 114)⟩,⟨Z1032,Z1868,Z2858,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),Z2909⟩,⟨Z287,Z1223,Z2058,Z3351⟩,⟨(R u15 Z530 15),(R u126 Z1536 126),Z2383,Z3823⟩,⟨Z902,Z1732,(R (R Z2644 u113 113) u123 123),(R Z4037 u90 90)⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R u37 Z1969 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z378 u16 16) u136 136),Z1293,Z2170,Z3500⟩,⟨Z651,(R u15 Z1565 15),Z2409,Z3914⟩,⟨Z955,(R Z1788 u33 33),(R (R Z2777 u53 53) u62 62),(R Z4057 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1169 85),Z2016,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R Z1388 u89 89),Z2254,Z3604⟩,⟨Z712,Z1606,Z2463,Z3960⟩,⟨Z995,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2829 u53 53),(R Z4082 u106 106)⟩⟩,⟨⟨(R u12 Z156 12),Z1199,Z2034,Z3299⟩,⟨Z484,(R u85 Z1475 85),Z2336,Z3670⟩,⟨(R (R Z824 u76 76) u79 79),Z1650,Z2551,Z4016⟩,⟨Z1037,(R u101 Z1889 101),Z2869,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4147 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u57 Z2921 57)⟩,⟨(R Z296 u69 69),Z1227,(R u57 Z2070 57),Z3378⟩,⟨Z558,(R u126 Z1546 126),Z2388,Z3868⟩,⟨Z908,Z1751,Z2680,(R Z4041 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),(R u37 Z1974 37),(R u57 Z3013 57)⟩,⟨Z399,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2193 u44 44) u171 171),Z3517⟩,⟨(R (R Z666 u69 69) u79 79),Z1571,Z2416,(R Z3944 u90 90)⟩,⟨Z962,Z1799,Z2795,Z4064⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2020,(R Z3237 u191 191)⟩,⟨(R u12 Z460 12),(R (R Z1393 u89 89) u123 123),(R u37 Z2278 37),Z3635⟩,⟨(R u15 Z737 15),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2472,Z3986⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1850,Z2838,Z4090⟩⟩,⟨⟨(R u12 Z161 12),Z1203,Z2045,(R u126 Z3306 126)⟩,⟨Z512,Z1500,Z2347,Z3745⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4021⟩,⟨Z1041,(R u101 Z1894 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4120 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4128,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),Z2897⟩,⟨Z179,Z1216,Z2051,Z3319⟩,⟨(R u15 (R u12 Z518 12) 15),Z1512,(R u126 Z2365 126),Z3810⟩,⟨Z883,Z1712,(R (R Z2615 u52 52) u179 179),(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨(R (R Z348 u69 69) u79 79),Z1232,Z2124,Z3446⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1557,Z2394,Z3906⟩,⟨Z936,Z1772,(R (R Z2697 u114 114) u124 124),(R Z4049 u90 90)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),(R u101 Z1996 101),(R u126 (R u122 Z3196 122) 126)⟩,⟨Z405,(R (R Z1364 u28 28) u155 155),Z2205,Z3525⟩,⟨Z690,Z1584,Z2435,(R Z3950 u106 106)⟩,⟨Z982,Z1814,Z2812,Z4070⟩⟩,⟨⟨(R u12 Z146 12),Z1191,Z2025,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u12 Z471 12),Z1447,(R u101 Z2304 101),Z3649⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1635,Z2484,(R Z3996 u106 106)⟩,⟨Z1024,Z1865,Z2850,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z2906⟩,⟨(R Z193 u76 76),Z1220,Z2055,Z3325⟩,⟨(R u12 Z522 12),(R Z1525 u62 62),(R u126 Z2375 126),Z3817⟩,⟨Z898,Z1727,(R (R Z2641 u113 113) u123 123),Z4033⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R u37 Z1960 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z372,(R u57 Z1248 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3489⟩,⟨Z618,(R u15 Z1561 15),(R u15 Z2400 15),(R Z3910 u114 114)⟩,⟨Z945,Z1782,Z2753,(R Z4054 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),(R u101 Z2000 101),Z3211⟩,⟨(R u1 Z415 1),Z1373,(R (R Z2219 u105 105) u123 123),Z3598⟩,⟨Z700,Z1597,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3954⟩,⟨Z989,Z1831,Z2823,Z4075⟩⟩,⟨⟨(R u12 Z152 12),Z1195,Z2030,(R u126 Z3293 126)⟩,⟨(R u12 Z475 12),(R u21 Z1456 21),Z2329,Z3665⟩,⟨Z818,Z1644,(R u57 Z2490 57),Z4004⟩,⟨Z1033,Z1869,Z2859,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4141 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u37 Z1913 37),Z2910⟩,⟨Z288,Z1224,Z2059,Z3352⟩,⟨(R u15 Z531 15),Z1540,Z2385,Z3825⟩,⟨Z903,(R Z1734 u33 33),(R Z2645 u123 123),(R Z4038 u90 90)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R u37 Z1970 37),(R u57 Z3010 57)⟩,⟨(R (R Z379 u16 16) u136 136),Z1305,Z2188,Z3501⟩,⟨Z654,Z1566,Z2411,Z3917⟩,⟨Z956,(R Z1791 u33 33),(R (R Z2778 u53 53) u62 62),Z4058⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1170 85),Z2017,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z443 65),(R (R Z1389 u89 89) u123 123),(R (R (R Z2273 u76 76) u106 106) u124 124),Z3613⟩,⟨Z719,Z1608,Z2465,Z3982⟩,⟨Z1001,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4084⟩⟩,⟨⟨(R u12 Z158 12),Z1200,Z2035,Z3300⟩,⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R u85 Z1481 85),Z2340,Z3690⟩,⟨(R (R Z825 u76 76) u79 79),Z1653,Z2560,(R Z4017 u90 90)⟩,⟨Z1038,(R u101 Z1890 101),Z2875,(R (R Z4116 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u57 Z2922 57)⟩,⟨(R Z297 u69 69),Z1228,(R u57 Z2074 57),Z3382⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1547 u90 90),(R u15 Z2389 15),Z3899⟩,⟨Z921,(R (R Z1759 u106 106) u114 114),Z2683,(R (R Z4042 u90 90) u114 114)⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R u101 Z1985 101),(R u57 Z3014 57)⟩,⟨Z400,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2194 u44 44) u171 171),Z3519⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1572 15),Z2420,Z3945⟩,⟨Z967,Z1800,(R u126 Z2799 126),Z4066⟩⟩,⟨⟨(R u65 Z129 65),Z1187,Z2021,Z3245⟩,⟨(R u12 Z462 12),Z1425,(R u37 Z2281 37),Z3639⟩,⟨(R u15 Z741 15),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2474,Z3988⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1851,Z2839,Z4096⟩⟩,⟨⟨Z164,Z1204,Z2046,Z3310⟩,⟨(R u15 (R u12 Z513 12) 15),Z1501,(R Z2353 u62 62),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),Z1657,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4022⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4123 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4129,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),Z1905,Z2901⟩,⟨Z183,Z1217,Z2052,Z3321⟩,⟨(R u15 (R u12 Z519 12) 15),Z1514,(R u126 Z2369 126),Z3813⟩,⟨Z894,Z1723,(R (R Z2616 u52 52) u179 179),Z4027⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨(R (R Z350 u69 69) u79 79),(R u57 Z1239 57),Z2126,Z3447⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1558,(R u15 Z2395 15),(R Z3907 u106 106)⟩,⟨Z941,Z1773,(R (R Z2699 u114 114) u124 124),Z4050⟩⟩,⟨⟨(R u1 Z92 1),(R Z1154 u151 151),(R u101 Z1997 101),(R u126 Z3199 126)⟩,⟨Z406,(R (R Z1365 u28 28) u155 155),Z2214,Z3545⟩,⟨(R (R Z692 u16 16) u142 142),Z1586,Z2437,Z3951⟩,⟨Z983,Z1818,Z2813,(R Z4071 u114 114)⟩⟩,⟨⟨Z148,Z1192,Z2027,(R Z3261 u125 125)⟩,⟨(R u12 Z472 12),(R u21 Z1449 21),(R u101 Z2311 101),Z3651⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1638,Z2485,Z3998⟩,⟨Z1029,Z1866,Z2855,(R Z4106 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),(R u37 Z1910 37),Z2907⟩,⟨(R Z272 u5 5),Z1221,Z2056,Z3327⟩,⟨(R u15 Z524 15),Z1529,(R Z2377 u106 106),Z3820⟩,⟨Z899,Z1728,(R (R Z2642 u113 113) u123 123),(R Z4034 u90 90)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1112 85),(R u37 Z1961 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z374 u16 16) u136 136),(R u57 Z1251 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3491⟩,⟨(R Z643 u5 5),Z1562,(R u15 Z2401 15),Z3911⟩,⟨Z946,Z1785,Z2765,Z4055⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),Z2009,Z3231⟩,⟨(R u1 Z420 1),Z1375,(R (R Z2220 u105 105) u123 123),Z3602⟩,⟨Z701,(R Z1600 u79 79),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3956⟩,⟨Z990,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2824,Z4078⟩⟩,⟨⟨Z154,Z1196,Z2031,(R u126 Z3294 126)⟩,⟨Z478,(R u21 Z1458 21),Z2330,Z3666⟩,⟨Z819,Z1646,(R (R Z2511 u33 33) u53 53),Z4008⟩,⟨Z1035,Z1870,Z2862,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4143 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u37 Z1914 37),Z2911⟩,⟨Z292,Z1225,Z2060,Z3353⟩,⟨Z532,(R u126 Z1541 126),(R u15 Z2386 15),Z3854⟩,⟨Z904,(R Z1735 u33 33),(R (R Z2646 u113 113) u123 123),(R (R Z4039 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R u37 Z1971 37),(R u57 Z3011 57)⟩,⟨Z384,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2191 u44 44) u171 171),Z3505⟩,⟨Z663,(R u15 Z1569 15),Z2413,Z3942⟩,⟨Z957,Z1796,(R u126 Z2793 126),Z4060⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1171 85),Z2018,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1390 u89 89) u123 123),(R (R (R Z2275 u76 76) u106 106) u124 124),Z3632⟩,⟨Z720,(R (R (R Z1627 u16 16) u28 28) u160 160),Z2466,(R Z3983 u90 90)⟩,⟨(R (R Z1010 u28 28) u148 148),Z1845,(R Z2832 u53 53),Z4086⟩⟩,⟨⟨(R u12 Z159 12),Z1201,Z2042,(R u126 Z3304 126)⟩,⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R u85 Z1487 85),Z2342,Z3703⟩,⟨(R (R Z828 u76 76) u79 79),Z1654,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4018⟩,⟨Z1039,(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4150,Z35,Z35⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨(R Z298 u69 69),Z1229,(R u57 Z2076 57),Z3385⟩,⟨(R (R Z560 u76 76) u79 79),Z1553,Z2390,Z3900⟩,⟨(R (R Z931 u90 90) u114 114),(R (R Z1763 u106 106) u114 114),Z2692,(R Z4043 u90 90)⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u101 Z1986 101),(R u57 Z3015 57)⟩,⟨Z402,Z1341,(R (R Z2195 u44 44) u171 171),Z3521⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1573 15),Z2425,Z3946⟩,⟨Z970,Z1808,(R Z2802 u114 114),Z4067⟩⟩,⟨⟨(R u65 Z130 65),Z1188,Z2022,Z3257⟩,⟨(R u12 Z463 12),(R (R (R Z1443 u76 76) u90 90) u124 124),(R u37 Z2284 37),Z3641⟩,⟨(R u15 Z743 15),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2479,Z3992⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1852,Z2840,Z4102⟩⟩,⟨⟨Z173,Z1205,Z2048,(R Z3315 u124 124)⟩,⟨(R u12 Z515 12),Z1503,(R Z2354 u62 62),Z3749⟩,⟨(R u21 (R u1 Z849 1) 21),Z1658,Z2594,(R Z4023 u106 106)⟩,⟨(R u21 Z1050 21),(R u101 Z1896 101),Z2886,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4132,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1064 85),(R u37 Z1906 37),Z2903⟩,⟨Z186,Z1218,Z2053,Z3322⟩,⟨(R u12 Z520 12),Z1517,Z2370,Z3814⟩,⟨Z896,Z1724,(R (R Z2618 u52 52) u179 179),Z4029⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1106 85),Z1958,(R u57 Z2928 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1242 57),Z2135,Z3449⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1559 15),(R u15 Z2398 15),Z3908⟩,⟨Z943,Z1774,(R u101 (R u85 Z2736 85) 101),Z4052⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1156 85),(R u101 Z1998 101),(R u126 (R u122 Z3201 122) 126)⟩,⟨(R u1 Z408 1),(R (R Z1366 u28 28) u155 155),(R (R Z2217 u105 105) u123 123),Z3546⟩,⟨(R (R Z693 u16 16) u142 142),Z1588,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952⟩,⟨Z985,Z1819,Z2814,Z4072⟩⟩,⟨⟨(R u12 Z149 12),Z1193,Z2028,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u12 Z473 12),(R u21 Z1452 21),(R u101 Z2317 101),Z3661⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1640,Z2486,Z4000⟩,⟨Z1030,Z1867,Z2856,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u37 Z1911 37),Z2908⟩,⟨Z284,Z1222,Z2057,Z3328⟩,⟨Z528,(R u126 Z1530 126),Z2382,Z3821⟩,⟨Z901,Z1729,(R Z2643 u113 113),(R Z4035 u90 90)⟩⟩,⟨⟨(R u65 Z63 65),Z1128,(R u37 Z1962 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z375 u16 16) u136 136),(R u57 Z1254 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495⟩,⟨Z650,(R u15 Z1563 15),(R u15 Z2402 15),Z3913⟩,⟨Z954,(R Z1787 u33 33),Z2766,Z4056⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),Z2011,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z421 1),Z1384,(R (R Z2222 u105 105) u123 123),Z3603⟩,⟨Z703,(R Z1603 u79 79),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3957⟩,⟨Z992,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2826,Z4080⟩⟩,⟨⟨(R u12 Z155 12),Z1197,Z2033,Z3298⟩,⟨Z479,(R u21 Z1462 21),Z2333,Z3668⟩,⟨Z823,Z1647,Z2548,Z4010⟩,⟨Z1036,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2863,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u57 Z2919 57)⟩,⟨(R Z295 u69 69),Z1226,(R u57 Z2067 57),Z3359⟩,⟨Z554,(R u126 Z1542 126),Z2387,Z3866⟩,⟨Z906,(R Z1737 u33 33),Z2679,(R Z4040 u90 90)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1132 21),(R u37 Z1972 37),(R u57 Z3012 57)⟩,⟨Z395,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2192 u44 44) u171 171),Z3506⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1570 15),Z2414,Z3943⟩,⟨Z959,Z1797,(R u126 Z2794 126),Z4061⟩⟩,⟨⟨(R u65 Z127 65),Z1180,Z2019,(R (R Z3236 u64 64) u191 191)⟩,⟨Z459,(R (R Z1391 u89 89) u123 123),Z2276,Z3633⟩,⟨Z723,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2468,(R Z3984 u90 90)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1849,Z2837,(R Z4088 u114 114)⟩⟩,⟨⟨Z160,Z1202,Z2043,(R u126 Z3305 126)⟩,⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z1496 u89 89) u125 125),Z2344,Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1655,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4019⟩,⟨Z1040,(R u101 Z1892 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨(R u15 Z305 15),Z1230,(R u57 Z2080 57),Z3417⟩,⟨(R u12 Z567 12),Z1554,(R u15 Z2391 15),(R Z3901 u90 90)⟩,⟨(R (R Z933 u90 90) u114 114),Z1765,(R (R Z2694 u114 114) u124 124),(R Z4045 u90 90)⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1142 21),(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨Z403,(R (R Z1362 u28 28) u155 155),Z2201,Z3522⟩,⟨Z671,Z1580,(R Z2430 u79 79),Z3948⟩,⟨Z971,Z1811,Z2806,(R Z4068 u106 106)⟩⟩,⟨⟨Z139,Z1189,Z2023,(R (R Z3258 u123 123) u125 125)⟩,⟨Z469,(R (R (R Z1444 u76 76) u90 90) u124 124),(R u37 Z2285 37),Z3644⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2482,Z3994⟩,⟨Z1021,Z1861,Z2841,(R Z4103 u106 106)⟩⟩,⟨⟨Z174,Z1213,Z2049,Z3317⟩,⟨(R u12 Z516 12),Z1506,(R u126 Z2358 126),Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2606,Z4024⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1898 101),Z2888,(R Z4125 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
