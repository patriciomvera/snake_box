import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 522446697188851732) (lf 14967070935) (lf 3326251)) (node (lf 114361021612168) (lf 139650796044462) (lf 1941613) (lf 116561655005256)) (node (lf 29140078370853) (lf 745549) (lf 958547) (lf 29140078370853)) (node (lf 4094042157) (lf 14295916691) (lf 8523833435) (lf 4094042157))) (node (node (lf 11074117765) (lf 531458844581478422) (lf 15504023779) (lf 3195211)) (node (lf 5704687637) (lf 125907571875973) (lf 139104396091565) (lf 138553766936676)) (node (lf 125906229502117) (lf 13758931085) (lf 2007219) (lf 125906229502117)) (node (lf 7449485359) (lf 1098997070630109332) (lf 563013732344234044) (lf 7449485359))) (node (node (lf 10134610055) (lf 4094124083) (lf 9003074083391570215076) (lf 3309933)) (node (lf 712727) (lf 12027664488512367419398) (lf 13503521126143398363182) (lf 712727)) (node (lf 10847144912193109417990) (lf 14027448463) (lf 8389566565) (lf 10847144912193109417990)) (node (lf 16040452239) (lf 9076770979996205891734) (lf 140204578824383) (lf 16040452239))) (node (node (lf 110512261111943) (lf 16980091067) (lf 9076843046387410583718) (lf 1490998)) (node (lf 1476558856) (lf 44535120453701) (lf 62129856946257) (lf 1476558856)) (node (lf 26391030841352) (lf 14027432137) (lf 8523800679) (lf 26391030841352)) (node (lf 3959857203) (lf 14967070875) (lf 3350935) (lf 3959857203)))) (node (node (node (lf 1204357) (lf 6936804533563976614036) (lf 17114587343) (lf 3244349)) (node (lf 10403094675) (lf 55531042054213) (lf 68727060930637) (lf 131954818023496)) (node (lf 55528088969221) (lf 1794255) (lf 974899) (lf 55528088969221)) (node (lf 7315365933) (lf 981902380739747986) (lf 16980598971) (lf 7315365933))) (node (node (lf 13221798021) (lf 105015642742935) (lf 522476937181675588) (lf 3342667)) (node (lf 14295408787) (lf 125908377182341) (lf 130307497500845) (lf 139653412798566)) (node (lf 1026915284316102788) (lf 5436465223) (lf 2023603) (lf 1026915284316102788)) (node (lf 4228243471) (lf 1761367) (lf 139105000128700) (lf 4228243471))) (node (node (lf 13355901063) (lf 16845873339) (lf 61029808136231) (lf 3285391)) (node (lf 5838659603) (lf 127007486189767) (lf 132507192058063) (lf 5838659603)) (node (lf 100616656707719) (lf 16040714383) (lf 7852564533) (lf 100616656707719)) (node (lf 62125695672361) (lf 119311441764553) (lf 1148555360443547838) (lf 62125695672361))) (node (node (lf 13490266249) (lf 16980091053) (lf 128108608659657) (lf 125356540198966)) (node (lf 119859250946194) (lf 43985364631560) (lf 508967238280806448) (lf 119859250946194)) (node (lf 6789194545579406164104) (lf 16174948553) (lf 7986798647) (lf 6789194545579406164104)) (node (lf 12282405043) (lf 68725718605909) (lf 3227941) (lf 12282405043)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 14899937488) (lf 3178821)) (node (lf 14161240211) (lf 55531042021381) (lf 68726792429613) (lf 131955623329876)) (node (lf 10773348923201055662084) (lf 6241787981) (lf 811091) (lf 10773348923201055662084)) (node (lf 12684992677) (lf 522468140014780484) (lf 1144052860663316666) (lf 12684992677))) (node (node (lf 4764803079) (lf 9076626847213796245654) (lf 134706081112293) (lf 3178845)) (node (lf 14295670933) (lf 1630279) (lf 1957999) (lf 14295670933)) (node (lf 56628003282983) (lf 7449731143) (lf 1859795) (lf 56628003282983)) (node (lf 12819243183) (lf 531472590289027094) (lf 2089087) (lf 12819243183))) (node (node (lf 4899020807) (lf 9224227824150620029082) (lf 531485236082032678) (lf 3219847)) (node (lf 5838921751) (lf 127007083520135) (lf 140203773452495) (lf 5838921751)) (node (lf 127005338427527) (lf 62127843418185) (lf 16980549813) (lf 127005338427527)) (node (lf 132503030849705) (lf 1794139) (lf 3162371) (lf 132503030849705))) (node (node (lf 1679501) (lf 69823216705591) (lf 128108608430249) (lf 1638472)) (node (lf 12617728140) (lf 119311039013061) (lf 132507057660081) (lf 12617728140)) (node (lf 483375) (lf 5839167571) (lf 17114783927) (lf 483375)) (node (lf 12282388627) (lf 1826911) (lf 3211559) (lf 12282388627)))) (node (node (node (lf 4630683653) (lf 279253416822489110) (lf 1769680) (lf 3211591)) (node (lf 5704425491) (lf 125907840344261) (lf 139104396091621) (lf 131955757547606)) (node (lf 125905692598437) (lf 7315628109) (lf 2023669) (lf 125905692598437)) (node (lf 15906349229) (lf 119311307530389) (lf 563017031416119388) (lf 15906349229))) (node (node (lf 9597689991) (lf 12416630952) (lf 9003074085041039229124) (lf 3318163)) (node (lf 3691175955) (lf 47833655336967) (lf 69826572574799) (lf 3691175955)) (node (lf 56628540203047) (lf 4058707078566841466894) (lf 1024117) (lf 56628540203047)) (node (lf 11745419407) (lf 135804653068439) (lf 572024230804963390) (lf 11745419407))) (node (node (lf 4899282953) (lf 1423171021246464044) (lf 131407143297191) (lf 125356405981236)) (node (lf 117657878806662) (lf 963883583378350214) (lf 1144046262788341966) (lf 117657878806662)) (node (lf 26940786663461) (lf 16174948559) (lf 1040503) (lf 26940786663461)) (node (lf 16174686381) (lf 6376087635) (lf 3252619) (lf 16174686381))) (node (node (lf 113261375774854) (lf 8523341879) (lf 132506789159081) (lf 1884262)) (node (lf 516119) (lf 7969930299079227113608) (lf 1085498367650955440) (lf 516119)) (node (lf 1532079) (lf 5839151123) (lf 2056315) (lf 1532079)) (node (lf 33538661720085) (lf 69825364418639) (lf 3195179) (lf 33538661720085))))) (node (node (node (node (lf 155655) (lf 522450545680875540) (lf 17114587355) (lf 3178801)) (node (lf 114361021595784) (lf 1613893) (lf 68727060930661) (lf 117661166649416)) (node (lf 55528357437477) (lf 181425459019852) (lf 958515) (lf 55528357437477)) (node (lf 7315267629) (lf 14698602707) (lf 8523833403) (lf 7315267629))) (node (node (lf 13221601413) (lf 105015777091751) (lf 15436906723) (lf 3244363)) (node (lf 46732801122309) (lf 125908377247941) (lf 132507057627309) (lf 139653278580836)) (node (lf 125905692565637) (lf 15906480269) (lf 2056439) (lf 125905692565637)) (node (lf 4228243495) (lf 9002984002601856041108) (lf 139105067180221) (lf 4228243495))) (node (node (lf 11208351879) (lf 4228341811) (lf 9003074085041038983332) (lf 3342701)) (node (lf 3691175943) (lf 12027736546106405347334) (lf 13503584177088541343790) (lf 3691175943)) (node (lf 100617059377319) (lf 14966972615) (lf 8389566549) (lf 100617059377319)) (node (lf 8781505959783715618958) (lf 9076798002144061472918) (lf 140203773386943) (lf 8781505959783715618958))) (node (node (lf 11342520453) (lf 12685058221) (lf 9076870068535266164902) (lf 109963377180726)) (node (lf 12550627475) (lf 44535120437257) (lf 62129722499121) (lf 12550627475)) (node (lf 26391030824968) (lf 16174948557) (lf 8523800663) (lf 26391030824968)) (node (lf 3557187603) (lf 14698569883) (lf 3178761) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 9002857885867424759972) (lf 140202699612375) (lf 3277117)) (node (lf 14161191059) (lf 46734143692805) (lf 68727060930605) (lf 139651399532616)) (node (lf 55528894341157) (lf 14631420108) (lf 1007715) (lf 55528894341157)) (node (lf 11879686309) (lf 1744981) (lf 17114816731) (lf 11879686309))) (node (node (lf 7231862348606289805445) (lf 7010591510958326464662) (lf 522476937181675556) (lf 3211601)) (node (lf 117110136283283) (lf 954875284611965060) (lf 1080994217999302828) (lf 139654083887216)) (node (lf 1026919682631049348) (lf 6376005711) (lf 2056419) (lf 1026919682631049348)) (node (lf 7449600047) (lf 531476438915366982) (lf 139105000063164) (lf 7449600047))) (node (node (lf 13356032135) (lf 16845889723) (lf 531485236082262086) (lf 3342703)) (node (lf 47832446984211) (lf 113812943986823) (lf 132507192058031) (lf 47832446984211)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 7852433461) (lf 127005875314855)) (node (lf 1369121227842879528) (lf 14564384969) (lf 1148555359906676926) (lf 1369121227842879528))) (node (node (lf 900812293645844612) (lf 1135011022429913260) (lf 128108608659625) (lf 126456051843126)) (node (lf 10403094669) (lf 43985364615176) (lf 62129789599792) (lf 10403094669)) (node (lf 8560081976655523119240) (lf 1712329) (lf 7986667575) (lf 8560081976655523119240)) (node (lf 12550840499) (lf 68725718556749) (lf 3309861) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 9002857885867424645268) (lf 1818840) (lf 3227973)) (node (lf 7748434236364146507923) (lf 11953940561512800755716) (lf 13429734148748914294828) (lf 138552693194836)) (node (lf 10773348927599370608644) (lf 7315529805) (lf 811059) (lf 10773348927599370608644)) (node (lf 11611185293) (lf 522468140014780436) (lf 2072701) (lf 11611185293))) (node (node (lf 2617434119) (lf 9076653869361651826838) (lf 130307766132901) (lf 3244381)) (node (lf 117110136283269) (lf 47834058006599) (lf 69826572574823) (lf 117110136283269)) (node (lf 30239321546759) (lf 5302181903) (lf 1859763) (lf 30239321546759)) (node (lf 11879702671) (lf 531476438915268630) (lf 69826438225983) (lf 11879702671))) (node (node (lf 40134925950983) (lf 1548349) (lf 131407277777095) (lf 1376296)) (node (lf 118209782145171) (lf 127008023109831) (lf 140203773452463) (lf 118209782145171)) (node (lf 127005875298439) (lf 1513271052884099148) (lf 16443547861) (lf 127005875298439)) (node (lf 16174686383) (lf 6376104027) (lf 3187075) (lf 16174686383))) (node (node (lf 13758472325) (lf 8523341883) (lf 132506789388489) (lf 1736788)) (node (lf 12617678988) (lf 128107668906181) (lf 1085498367919587536) (lf 12617678988)) (node (lf 163831125229612) (lf 6107603027) (lf 16577781975) (lf 163831125229612)) (node (lf 12550824083) (lf 69825364451415) (lf 3227943) (lf 12550824083)))) (node (node (node (lf 4630814725) (lf 531458844581576742) (lf 1859683) (lf 3293511)) (node (lf 46732801122323) (lf 112713432342661) (lf 132507057823949) (lf 138552827412566)) (node (lf 99517145063557) (lf 14027432133) (lf 2056437) (lf 99517145063557)) (node (lf 15906218125) (lf 117112149942421) (lf 563017031416119356) (lf 15906218125))) (node (node (lf 10134560903) (lf 12416614568) (lf 9003074085041039229092) (lf 3228003)) (node (lf 5838659603) (lf 56629748359175) (lf 69826572574767) (lf 5838659603)) (node (lf 56628540137479) (lf 14027448519) (lf 958565) (lf 56628540137479)) (node (lf 16040452263) (lf 9076798002144061571270) (lf 572024230268092478) (lf 16040452263))) (node (node (lf 9740205152082650513412) (lf 1423205656064114732) (lf 9076870068535266394310) (lf 126455917625396)) (node (lf 1543675913) (lf 1035941177416278150) (lf 1080995317645164718) (lf 1543675913)) (node (lf 22542605918217) (lf 1712335) (lf 974951) (lf 22542605918217)) (node (lf 16174686377) (lf 4501428942933745877018) (lf 3260675) (lf 16174686377))) (node (node (lf 96766553849992) (lf 8523341871) (lf 1080992019110461608) (lf 1966192)) (node (lf 778263) (lf 8560262138234951729288) (lf 1085497268139327664) (lf 778263)) (node (lf 12483674284) (lf 12470404365078758055954) (lf 8523849851) (lf 12483674284)) (node (lf 270245118056103956) (lf 6376054863) (lf 3244331) (lf 270245118056103956))))) (node (node (node (node (lf 141838207991812) (lf 103916265447589) (lf 14967038159) (lf 3211569)) (node (lf 1204243) (lf 46734412161093) (lf 62129722662989) (lf 125357748158536)) (node (lf 29139809902597) (lf 1695949) (lf 1007735) (lf 29139809902597)) (node (lf 4094009381) (lf 14430134419) (lf 17114833147) (lf 4094009381))) (node (node (lf 11074183301) (lf 105015777091735) (lf 1876069) (lf 3260747)) (node (lf 10182981059645083369476) (lf 117111747289221) (lf 139104127590605) (lf 131956831289446)) (node (lf 125906229436549) (lf 1062963875027648652) (lf 2023651) (lf 125906229436549)) (node (lf 3154436111) (lf 1098995421161226388) (lf 139105000128748) (lf 3154436111))) (node (node (lf 13355835527) (lf 12819341499) (lf 1892455) (lf 3211631)) (node (lf 5838659591) (lf 12027736550504854511622) (lf 13503584176538181550126) (lf 5838659591)) (node (lf 96218610196615) (lf 16040714439) (lf 8389566517) (lf 96218610196615)) (node (lf 1450033) (lf 9076798001593970114710) (lf 1148555360443678942) (lf 1450033))) (node (node (lf 13490004101) (lf 139100905971885) (lf 9076870067985174806694) (lf 116560447045686)) (node (lf 14698111123) (lf 43985364631620) (lf 62129789829200) (lf 14698111123)) (node (lf 101716705222821) (lf 1712333) (lf 8523800631) (lf 101716705222821)) (node (lf 3959873587) (lf 16846119067) (lf 3277077) (lf 3959873587)))) (node (node (node (lf 9798992004) (lf 9002857885867424759956) (lf 140202699579599) (lf 3309885)) (node (lf 10403111059) (lf 55530236715013) (lf 62129722466349) (lf 117661971955796)) (node (lf 55528894275589) (lf 1679437) (lf 1007699) (lf 55528894275589)) (node (lf 12685025453) (lf 51132995624981) (lf 17114816699) (lf 12685025453))) (node (node (lf 1105927) (lf 9076653869361651925158) (lf 522473088689405988) (lf 3293521)) (node (lf 12147925125) (lf 1026932878649892996) (lf 1135039063399170220) (lf 139654889193596)) (node (lf 1368103) (lf 7449747535) (lf 2056403) (lf 1368103)) (node (lf 4058562945784431820814) (lf 423386199232135190) (lf 1139548161054703804) (lf 4058562945784431820814))) (node (node (lf 1122313) (lf 12550824091) (lf 531485236082262054) (lf 3252619)) (node (lf 3691175943) (lf 127008023060679) (lf 140203907735759) (lf 3691175943)) (node (lf 127004935774343) (lf 1712209) (lf 16980549861) (lf 127004935774343)) (node (lf 1369155862660497452) (lf 14564368585) (lf 1148553160883421374) (lf 1369155862660497452))) (node (node (lf 1155205) (lf 1564735) (lf 132506789404873) (lf 138550679928886)) (node (lf 10335977612) (lf 114912455614661) (lf 62129655382064) (lf 10335977612)) (node (lf 8560118009301034123400) (lf 1974481) (lf 17114783975) (lf 8560118009301034123400)) (node (lf 12148170899) (lf 1567303803656110156) (lf 3326245) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 1818832) (lf 3293509)) (node (lf 1220629) (lf 11953940565911115702276) (lf 13429788193594314162220) (lf 139652204838996)) (node (lf 99517413531813) (lf 6241755205) (lf 679987) (lf 99517413531813)) (node (lf 15906218149) (lf 522464291522641940) (lf 68727731888189) (lf 15906218149))) (node (node (lf 4764917767) (lf 9076653868811560468630) (lf 128108474179749) (lf 3277149)) (node (lf 1237015) (lf 56630151028807) (lf 62129856897103) (lf 1237015)) (node (lf 56628540153895) (lf 7449862223) (lf 1728691) (lf 56628540153895)) (node (lf 16040468655) (lf 119311441649815) (lf 572024230805094494) (lf 16040468655))) (node (node (lf 2751537157) (lf 68723570860085) (lf 131407277777063) (lf 139649252048936)) (node (lf 118209782145159) (lf 127007486173319) (lf 131407143362735) (lf 118209782145159)) (node (lf 819750800968704134) (lf 14027448521) (lf 16443547829) (lf 819750800968704134)) (node (lf 11879686313) (lf 6241869907) (lf 3195139) (lf 11879686313))) (node (node (lf 13758734477) (lf 4228309039) (lf 132506789388457) (lf 1753174)) (node (lf 221207) (lf 119310502109321) (lf 1085498367919587504) (lf 221207)) (node (lf 1433773) (lf 5704933395) (lf 16577781943) (lf 1433773)) (node (lf 1482805) (lf 6376087639) (lf 3309863) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 531458844581576726) (lf 6913040483) (lf 3342663)) (node (lf 3556941829) (lf 125908377215173) (lf 132507057823917) (lf 139652339056726)) (node (lf 125906229469349) (lf 15906513101) (lf 2007267) (lf 125906229469349)) (node (lf 3288719399) (lf 1098997070630109380) (lf 563017031415988284) (lf 3288719399))) (node (node (lf 11208302727) (lf 1531963) (lf 8707908163813707907236) (lf 3342691)) (node (lf 188423) (lf 56630687948871) (lf 69826438291535) (lf 188423)) (node (lf 10846928735012546469894) (lf 14966989007) (lf 958549) (lf 10846928735012546469894)) (node (lf 12819226767) (lf 8191327264458147414166) (lf 572022031244836926) (lf 12819226767))) (node (node (lf 11342520455) (lf 12685107381) (lf 9076870068535266394278) (lf 131953475846196)) (node (lf 188425) (lf 1035945575865442438) (lf 1144046262788145326) (lf 188425)) (node (lf 26391030841380) (lf 14027432137) (lf 974935) (lf 26391030841380)) (node (lf 1466419) (lf 14967070931) (lf 3293443) (lf 1466419))) (node (node (lf 114358739894408) (lf 140200551866551) (lf 1080992019110232232) (lf 2064508)) (node (lf 778303) (lf 8560262142083443769480) (lf 1007733) (lf 778303)) (node (lf 1417261) (lf 14430150867) (lf 8389615707) (lf 1417261)) (node (lf 522450545680990244) (lf 8523604055) (lf 3260715) (lf 522450545680990244))))) (node (node (node (node (lf 1106053) (lf 101716973625493) (lf 17114587351) (lf 3178813)) (node (lf 10134659219) (lf 55530505183301) (lf 62129722662957) (lf 126457259802696)) (node (lf 55528894308389) (lf 1794253) (lf 974931) (lf 55528894308389)) (node (lf 7315234853) (lf 14698569875) (lf 16980599003) (lf 7315234853))) (node (node (lf 13221666949) (lf 101717107859607) (lf 55531981545509) (lf 3293515)) (node (lf 12147925139) (lf 125907840311429) (lf 139104127590573) (lf 138553901154406)) (node (lf 810742502202318980) (lf 1695823) (lf 2023635) (lf 810742502202318980)) (node (lf 7449468967) (lf 1098997070629994644) (lf 1139548161054703804) (lf 7449468967))) (node (node (lf 11208417415) (lf 12685107355) (lf 56631493189671) (lf 3244399)) (node (lf 5838921751) (lf 118211393167559) (lf 140203907735783) (lf 5838921751)) (node (lf 127005338443943) (lf 16040845519) (lf 7852564565) (lf 127005338443943)) (node (lf 62125695688745) (lf 14564384981) (lf 1148555360443678910) (lf 62125695688745))) (node (node (lf 110512261111941) (lf 16980091061) (lf 132506789404901) (lf 117659958689846)) (node (lf 14698373275) (lf 40136872591368) (lf 62129789829168) (lf 14698373275)) (node (lf 128105521160357) (lf 16174948557) (lf 7986798679) (lf 128105521160357)) (node (lf 3691405331) (lf 1126021967331868826) (lf 3178789) (lf 3691405331)))) (node (node (node (lf 1089541) (lf 9002839869819446395028) (lf 14899937488) (lf 3350935)) (node (lf 14161207443) (lf 55531042086981) (lf 68726792429645) (lf 126458065109076)) (node (lf 10773132750418941878276) (lf 5436448837) (lf 1007667) (lf 10773132750418941878276)) (node (lf 15906250925) (lf 51132995510293) (lf 16846119099) (lf 15906250925))) (node (node (lf 2617319431) (lf 9076653869361651925142) (lf 522476937181429796) (lf 3277139)) (node (lf 14295408773) (lf 1026937276964839556) (lf 1135037413527748780) (lf 14295408773)) (node (lf 30239724216359) (lf 6375989319) (lf 2056371) (lf 30239724216359)) (node (lf 11879702695) (lf 531476438915366934) (lf 139104597409980) (lf 11879702695))) (node (node (lf 2751537159) (lf 16845856923) (lf 531481387455791142) (lf 3187075)) (node (lf 5838659591) (lf 118210990497927) (lf 132507191861423) (lf 5838659591)) (node (lf 127005875364007) (lf 62127843434569) (lf 16980549845) (lf 127005875364007)) (node (lf 11879702697) (lf 119311374647496) (lf 9408965512754617893054) (lf 11879702697))) (node (node (lf 1417357) (lf 4228341815) (lf 132506789404841) (lf 139650191573046)) (node (lf 12617728148) (lf 119310502125765) (lf 132507192107217) (lf 12617728148)) (node (lf 8560118009301034107016) (lf 1728595) (lf 17114783959) (lf 8560118009301034107016)) (node (lf 12550856883) (lf 1567320846287716428) (lf 3162407) (lf 12550856883)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 14899937488) (lf 3342661)) (node (lf 3556941843) (lf 117111747322053) (lf 13429788191944442740780) (lf 126458199326806)) (node (lf 95119098552453) (lf 7315497029) (lf 4501537042519412064306) (lf 95119098552453)) (node (lf 12684992653) (lf 522468140014665748) (lf 68726792364093) (lf 12684992653))) (node (node (lf 4765048839) (lf 101717107974313) (lf 130307497435301) (lf 3342685)) (node (lf 188435) (lf 56630687899719) (lf 62129856897071) (lf 188435)) (node (lf 56627600613383) (lf 7449731087) (lf 9224480056518695862450) (lf 56627600613383)) (node (lf 12819226791) (lf 122609976533143) (lf 572024230805094462) (lf 12819226791))) (node (node (lf 4899020805) (lf 68723570810925) (lf 128108608413863) (lf 1474612)) (node (lf 100065692762246) (lf 127008023044231) (lf 140203773255855) (lf 100065692762246)) (node (lf 1384489) (lf 132505178595529) (lf 16443416757) (lf 1384489)) (node (lf 132503030833321) (lf 8255152219) (lf 3227907) (lf 132503030833321))) (node (node (lf 13892706439) (lf 69823216672815) (lf 128108474212521) (lf 1867876)) (node (lf 516123) (lf 8560262142083443769540) (lf 1085498367919390896) (lf 516123)) (node (lf 1532077) (lf 6107619411) (lf 16577650871) (lf 1532077)) (node (lf 29140480991253) (lf 8523604059) (lf 3162411) (lf 29140480991253)))) (node (node (node (lf 13221568645) (lf 531454995955236886) (lf 194620404039779) (lf 3162443)) (node (lf 5704425477) (lf 117111478853765) (lf 139104396091597) (lf 126459138850916)) (node (lf 125905424130181) (lf 15906480325) (lf 2007251) (lf 125905424130181)) (node (lf 4228259887) (lf 972894631594852500) (lf 563017030879117372) (lf 4228259887))) (node (node (lf 13355786375) (lf 4228358203) (lf 9003056068993060733092) (lf 3178861)) (node (lf 450583) (lf 56630687883271) (lf 69826438291503) (lf 450583)) (node (lf 10847144907794660253702) (lf 16040730831) (lf 958517) (lf 10847144907794660253702)) (node (lf 16040583343) (lf 9076798002144061571222) (lf 140204578824415) (lf 16040583343))) (node (node (lf 13490004103) (lf 139100906021045) (lf 8781695141208057757862) (lf 139650057355316)) (node (lf 172041) (lf 1646665) (lf 1974385) (lf 172041)) (node (lf 22542538801160) (lf 132505178579145) (lf 974903) (lf 22542538801160)) (node (lf 3691421747) (lf 16846151899) (lf 3326211) (lf 3691421747))) (node (node (lf 114361021612172) (lf 140200551833775) (lf 1080992018976014504) (lf 2080894)) (node (lf 1351717) (lf 8560262142083443753096) (lf 958563) (lf 1351717)) (node (lf 3288703013) (lf 14698586323) (lf 8389615675) (lf 3288703013)) (node (lf 522450545680990228) (lf 8523604047) (lf 3309867) (lf 522450545680990228))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ca357c2b70755 0x84a115c22b0a52 0x8ba104c2090a42 0x15ec2dc421383d2) (w 0x1ac62b282790467 0x1ace2cc850d0721 0x1ad6283850d0b71 0xeb61d985070759)) (q (w 0xece2d7851b0b55 0x152c2d5c0a103fd 0x144c10f45af83be 0xadc1d646b7889e) (w 0x10f428e84428d73 0x9dc097821a887b 0x179c2fd811102e6 0x17442eb85d30bb2))) (q (q (w 0x1172221c565000a 0x1712294c5290a66 0x3a235dc5270a5a 0x1af607680f3048e) (w 0x16e435fc50f0439 0x142428a83ae8d83 0xe9c28f839e8d87 0x169429683a0873f)) (q (w 0x77c10e43a78a9e 0x1692363c0d10d8b 0xec2364c54f0b0a 0xf0a365c56b01a2) (w 0xb1c1dec3bd0a4e 0xa7c1d143c3880a 0x107422546cd8166 0x1b462c285a88d9f)))) (q (q (q (w 0x16a2369c6510c41 0xf0236ac58504ca 0x15ec2da46d7859a 0x1b6e0ef82008db3) (w 0xeac36ec50d0b69 0xe5e29e83968dbf 0x169a370c2970739 0x15642db46e38b0a)) (q (w 0x1b9e29f86da8dcb 0x6960d481a50435 0x16b20d4c297073d 0x140c0fd46e98902) (w 0x12641d941fb8406 0x140e2ac85b88407 0xc0c2ff86390c4d 0x7b410646eb82e6))) (q (q (w 0xcdc36f46ed8156 0x178430043338666 0xdf41d0433782e6 0x1b7e2b8822e8c03) (w 0x16a2377c5130859 0xbf2378c2670aa2 0x5ea379c2fb0636 0x147c2d4418b8316)) (q (w 0x1bde24f83b28deb 0x1be60a5857508c5 0xeca13ec27d02f5 0x16042dc46fb8902) (w 0x149c29a82308dfb 0x1c0628a83948dff 0x16f22ffc5ff02e5 0x3941f347038966))))) (q (q (q (q (w 0x12cc22540e5870e 0x1ad41d74705883a 0x1c262bb82308e0f 0x14da385c29d087d) (w 0x14540ff470d8b1e 0xc0c36986448e1f 0x16142e246d38982 0x1c4e32685d68e23)) (q (w 0x12b238ac0050bf6 0x1c5e21c843f032a 0x1c6612f826502f5 0xc0c00287130c45) (w 0x1c6e285842a8e27 0x10ea38ec4a50871 0x77c10d471f894a 0x984134817a8e43))) (q (q (w 0x1c96083842c8e47 0x24a2efc5e10bbd 0x144421445e183da 0x14da394c3910e4f) (w 0x15ec2cc472b83de 0x1cbe28883948e5b 0x19c2398c5870a6d 0xc2a399c6770512)) (q (w 0x13e427a833b0946 0x13e40c784f28677 0x1b1e2b586c68e6b 0x12be2798735095d) (w 0xe4239bc58d02f5 0x12042cc47398512 0x17642eb80048e77 0x17662a1859c8baf)))) (q (q (q (w 0x1cf610085150725 0xb9a386c3830e19 0xc5c2cc473f80b2 0x1d0e04a83968e83) (w 0x5ea3a2c1e90415 0x9b42db4747828e 0x1b6e05086da8e93 0x7fa38ac71502e5)) (q (w 0x17ec0b9474b8a86 0x1d3628584288bf7 0x5ea311c6230605 0x16723a7c26304ba) (w 0x1d4e1c887518a1a 0x8023aac28905c9 0x1d662a587578e02 0x8023adc1910419))) (q (q (w 0x10ea3aec54b0142 0x2fc110475f894e 0x143c2dc47618aca 0x174c2e880048ec7) (w 0x174e13c87608ba3 0x19da3b0c0b50759 0x1d9607f8107087e 0x8623b3c5850b8d)) (q (w 0x87a10cc2210a12 0x145410f422183be 0xaa421f47698762 0x1db624185988ed7) (w 0x41c0af476f8a82 0x1dce037807e8ee3 0x1dc23bac2a9073d 0x7c429b477780b2)))))) (q (q (q (q (q (w 0x52c32947798702 0xefa3bec6610ef7 0x93429b477f86fa 0x95c2cd424d849e) (w 0x91c135424f8916 0x1e0e28683948f03 0xe8a3c2c283073d 0x144c215478786fa)) (q (w 0x1e23c5c2010f13 0x1640b041b98372 0xadc1fe83ac8f1b 0xec4288844a8f1f) (w 0x1e4e25985b48f23 0x366004800701b1 0x5ea3cac06f01e5 0x10141dd479789a6))) (q (q (w 0xe0c20083ba8f33 0x34c1c283c08f37 0x151c1ca479d8aee 0x1e8633b87330f3f) (w 0x8c23d1c41d0899 0x8223d2c0490096 0xd1426e47a781fe 0x12f425f86ea8f53)) (q (w 0x1eb6210845c8f57 0x10623d1c4b30f45 0x101420b47af86ba 0xd8c20c47b186b2) (w 0x1ed620084128f67 0x11923dbc4830b35 0x120c21747b98562 0x1ef60a7822c8f77)))) (q (q (q (w 0x1efe20e82b7089d 0x113a3e0c4b10b69 0x156411947c38562 0x1dfa3e3c3fd0f8b) (w 0x2543d3477f878e 0x14e429e86928f93 0x8a402381548f97 0x15643814229836e)) (q (w 0x1f3615b83b08e07 0x11820c5c1b10315 0xfc43e247cf807e 0x1f4e25986d88fa3) (w 0x123eac01f087d 0x10041de45df8bbe 0x1f6620383bc8faf 0x1084233857308c1))) (q (q (w 0x1f760a982308fb7 0x83a13ec27f04f9 0x8b23efc555024a 0x6dc11847e18376) (w 0x16240bd81e90426 0x15d43de47e38a46 0x84e2ba82128f7b 0x83a3f2c2d105f9)) (q (w 0x12cc273475b8eb6 0x1e9e12987a68fcf 0x20a3f4c2490a6d 0x8407947eb86da) (w 0x1fbe20e844e8fdb 0x10e23dfc5670f7d 0x10ea3f8c49b0532 0x14ac22047f3831e))))) (q (q (q (q (w 0x148c2e647f58b4a 0x10c0dc45cb8b96 0x6e61e583c28087 0x1b6a1e1c5510da9) (w 0x153438f45cd8a96 0x1b6e2a9870a8dab 0x1daa385c54d0ebd 0x159c357471f8aa6)) (q (w 0x1c962a487248ebf 0x1fd23b5c0c10f1d 0xfe4199478f8a9a 0x1f362b387cc8667) (w 0x122eec5dd0009 0x176c00245d58baa 0x176e2fb8172800b 0x5ca2fbc5f902e5))) (q (q (w 0x187c18141738bfa 0x17f631083028bf3 0xc0a30fc6250605 0x18a418146218c4e) (w 0xdee317837a8607 0x107a312c63b083d 0x193c2f7441f8c7a 0x176e32785da8bdf)) (q (w 0x17522fcc64f0bf1 0x19442fb45d58ca2 0x17f632885fc8bef 0x17ca2f4c64d0bd1) (w 0x193430945f38c9a 0x189632686248c27 0x5ca002c6490009 0x192430f41738c92)))) (q (q (q (w 0x185631c86148c3f 0x18b230dc6390c35 0x18e42ee46278c72 0x188631c86208bbb) (w 0x1e8a2f6c60f0bd9 0x158c199460f8ac2 0x18a628982008667 0x10ba316c1070f15)) (q (w 0x1bbc0fe462f820e 0x10241854639820e 0x78c0f087148c77 0x7ec0ff81050c7b) (w 0x18e62a486388c93 0x1eda326c5450f6d 0x15d4230464f8a82 0x13ca3c5c14b0ca3))) (q (q (w 0x18ea279c49b06c6 0x6642d4463b8806 0x14b43dbc4ab0f47 0x153c1d0839f063e) (w 0x9e436343a7874e 0x1fde0ef81fe8feb 0x175a36fc27d0dbd 0xeb41bc87f98572)) (q (w 0x12cc32d47fb875e 0x1edc2d2465b8cba 0x14e429d86a08cbb 0x14ec29f86588d43) (w 0x41c2a481fc8cb3 0x1ff614183a48f6f 0x1936326850f0f6d 0x82a3ffc34d0105))))))) (q (q (q (q (q (q (w 0x142c2cc4801804a 0x1c4a401c5410856 0x10b2402c37506e6 0x254288820901fe) (w 0x201e2a383970722 0x1d2a404c70103fd 0x1c522ecc5d90a1e 0x17223a5c131026e)) (q (w 0x2e42eb480b8b0a 0x203e05f821c901b 0x107425981350899 0x1b0605f86c09023) (w 0x190424b481384f2 0xdcc1c948158c42 0x20660f3821c902f 0x15bc405481b8172))) (q (q (w 0x207e28a821c903b 0x16a2410c55b0895 0x142f248238b12 0x20462b288108bcb) (w 0xbaa412c0b10741 0x1392413c0590512 0x9cc2dc48298902 0x2036061880c9057)) (q (w 0x193a416c4830851 0x181c12c464f8af6 0xc8401182ac8c0f 0x155c05880f3074a) (w 0x20c60f28516905f 0x173a419c57f0b39 0x155c36648358ade 0x12dc098844c8d9b)))) (q (q (q (w 0x67c0d085b6906f 0x18ae2fe862a9073 0x82410881e90471 0x17e431f84949077) (w 0x20f62ed8602892b 0x64217483f839a 0x354069800c8033 0x123c14787289083)) (q (w 0xc3c3a685989087 0x17940524845891e 0x179601a844e814b 0x112a423c41d0855) (w 0xcc2f24849866a 0x212e26384f88bcb 0x62426c41d0851 0xc6424a40198212))) (q (q (w 0x84429785a8892b 0x214618c8428909f 0x116a427c551109d 0x10742f24853859a) (w 0xdf41d248558ab6 0x1fbe2ad87ee90af 0xba242cc4810b49 0x6042cd485b80b2)) (q (w 0x1d342cd485d8922 0x2186014800c90bf 0x1c6e248871b10b9 0x21761be83c90dad) (w 0x58a0adc15b043d 0x9b42dc486381fe 0xc3c189872890cb 0x219e32384c08e53))))) (q (q (q (q (w 0x87a434c5830b6d 0x1334388486b817e 0x1884320849290db 0x21be32584c08c83) (w 0x21c62e782290789 0x1172439c57d0b39 0x117243ac46d098e 0x173a43bc4cb029e)) (q (w 0x3541e048798a56 0xe4243dc577059e 0x14142dd487d86e6 0xa3417345bb8b7a) (w 0x21fe05583a08b7b 0x35a440c4cb08c5 0x220e1df83bb0092 0x221605a82b10789))) (q (q (w 0x221e1e2853108c1 0x201e40382530ea5 0x32444c2c70615 0xa6c17f488b8156) (w 0xbf400f82f6911b 0xabe15782f6911f 0x832448c0ab0745 0x6fc26d48019002)) (q (w 0x207640e87111127 0xbe244ac03b05f1 0xa6e032829b06c2 0x1b22257c4cd095d) (w 0x1d3c1064897893e 0xac417e48998162 0x227630e82c49137 0x10a2424c2b51091)))) (q (q (q (w 0x227e2a08287091e 0xbac17280510589 0x210e2a088429143 0x1774406813b043d) (w 0x112a406c5ff0bf6 0x32451c32d0652 0x130a452c05d00c6 0x150440348a78c8a)) (q (w 0x22a60a1822c900f 0x2032455c187021d 0xedc16c480d8ad2 0x105a1dbc0490686) (w 0x15843e948ad86aa 0x22be2b887668fa7 0x201a458c4990b49 0x15d43ee48078512))) (q (q (w 0x217e2a0885e8fbb 0xb9a459c2890906 0xf43e748b58512 0x1f3e1598622807b) (w 0x22de25a82b50895 0x22e62e886110525 0x22ee24e81210875 0x1ce245ec34d0101)) (q (w 0x108421d47398a8e 0x23061b783ae917f 0x1f82461c5630465 0xdf41e047e1837e) (w 0x231e25c85b4918b 0x232605d80c50bbd 0x232e31183030ff6 0xacc199c3330671)))))) (q (q (q (q (q (w 0x15843c943398972 0x23362a0882c8f27 0xe72467c5e90c45 0xa741ce48d186fa) (w 0xf1c30048d3879a 0x23561b484fa8c03 0x231246bc0ad0fbd 0x15ec37248d981aa)) (q (w 0x236e20288ac8dcb 0xf2c46ec369082d 0x77c2af821c91bf 0xe7401383a091c3) (w 0x8340f6886091c7 0x145a472c3a50412 0xa7c1cf48e783be 0xdb420a48e9815e))) (q (q (w 0xb26164845a91d7 0x1712476c56d09a2 0x1af2477c56d098e 0x10242e5407380e6) (w 0x49a479c4cd11e3 0x15cc36b48f5832a 0x23de21b83a48daf 0xaba1d1c29d0745)) (q (w 0xda41e5849f111e 0xd6c20b42af91aa 0xefc1a183c0882f 0x23560ef880e8687) (w 0xefa47cc56504f2 0x10ea47dc3bb0092 0xfc420748fd8932 0x1722480c34d11ff)))) (q (q (q (w 0x7fa449c5c51126 0xe8a481c1df0a8a 0x153c37043a38aa6 0x1afa482c37d0792) (w 0x4b410c46bf8abe 0x24261ab82fe920f 0x1af237ac52d0de9 0x1534458490b80e2)) (q (w 0x24361b184109163 0x1b92487c35d0821 0xa741cf49118966 0x24561c083a09227) (w 0x10fa0cdc19b0959 0x162c1f349178842 0x66425649198806 0xd9c03880829237))) (q (q (w 0x2476133820286cf 0x234227ac4cf09e9 0xe0c1df48d1853a 0x10fc47a8438877f) (w 0xbfa47ac51f0a62 0xd3420a491f86d2 0x248e2bb82349243 0xe72492c1a70985)) (q (w 0x52c11849278a9e 0x7a42aa820e9253 0x21b6204886c9257 0x24aa496c193024d) (w 0x12ba497c237023a 0x87a182c30506b2 0x6d426e44af8d86 0x24ce2ba822c9263))))) (q (q (q (q (w 0x217249ac56d08b5 0x15d4395485d8ae6 0x131c2b684628e57 0x113c0d3813c926f) (w 0x10843c549398896 0x26c05185de9277 0xe0405585e0927b 0xd541ae830a927f)) (q (w 0x22be13e88ae86ab 0x25062b586c30439 0x16940cc824502f5 0x18f40ff49438b52) (w 0x23462a988d08c7b 0x15744a2c0c1075d 0x12a4220437186e2 0x24ee235893a928f))) (q (q (w 0x136a4a4c1870b41 0x7f24a5c1c10692 0x9aa4a4c2571292 0x382135c17502f2) (w 0xfc41d7494d8182 0x1eb60a787ac929f 0x1c2a36ec6dd075d 0x94c2d649518242)) (q (w 0x214e210885292a7 0xaaa4aac31705c9 0x51c4404957863e 0x11741a282d89103) (w 0x256e1e683a292b3 0x10e23c5c9590f15 0x94c37d431d863a 0xda41e6841892b3)))) (q (q (q (w 0x1eb62ba87ac92bb 0xaaa4afc55f043d 0xd8c27d49618052 0xf1c1d04963893e) (w 0x66a4b2c37d0a9e 0xf24468419b8646 0xf262a988d28647 0x2362468c3cb11b5)) (q (w 0x11bc44048d38aee 0x18be2a4862e9103 0x210a43fc55710fd 0x152c404484387d6) (w 0x1d4e2a187529013 0x2262394c5470e51 0x14043a848998aae 0x20762b7881c8ea3))) (q (q (w 0x1e4246cc55711c9 0x152431647918ace 0x21162a088448c5b 0x21c238dc17f0e35) (w 0xfe419c48718ade 0x12be2b584ae8673 0x118a36ec5630db9 0x1c1222fc45f0a4a)) (q (w 0xe0443f44638ac2 0x1fde29f87f68e0b 0x2112394c3110e51 0x150438d48458622) (w 0xce61a783388e37 0x23da43fc1070dcd 0x16a41d9884f0a5a 0xc2a46dc0b104ce)))))))) (q (q (q (q (q (q (q (w 0x59417884f9099e 0x4a425582ad02ce 0x8340bd8029063e 0x161c0ca83a1074a) (w 0xecc296852f0b12 0x2c413386f1109e 0x14fc0ff40298a9e 0x59e086820082cb)) (q (w 0xbc609b804f02bd 0x1bc227cc135043d 0x108c29b484f8b0e 0x259e18f83b291cb) (w 0xec24b4c36b0831 0x159c15b83790176 0x25b615b844a92d7 0x31c070496f883a))) (q (q (w 0x16142b8853692e3 0x128413283b292e7 0x25de1e6840e92eb 0x13fc1c9497986d2) (w 0xbc09e497b8a22 0x18a627f862892fb 0x10a205dc0bb075d 0x14442808287090a)) (q (w 0x222e059888a8a03 0xe944bfc2ef0741 0xe0c1e249819116 0x79c10f49838ade) (w 0x1d041c849858196 0x5fc089498787d6 0x12be06384ae8227 0x26262ac855f0cdd)))) (q (q (q (w 0x199a4c5c4d308bd 0x1c1a4c6c55d0abe 0x34606883fd04f2 0x1c1e2b6879708c9) (w 0x1e5e2b784070789 0x263e0ce81a709d5 0x231e2868507118d 0x1052493c3c7124d)) (q (w 0xf641bd49918812 0xc5c24386ea86f7 0x1e6a18bc42d0856 0x16d21ecc573059a) (w 0x1b724c9c58107e6 0xeba4cac0c107fa 0x16da1fac0c107ea 0x7842d549978d7e))) (q (q (w 0xd941ad830a8b57 0x147429883a49333 0x2676054800c9337 0x4fa3b1c5090ec5) (w 0x214a4cfc5dd0bea 0xaec227485388d2 0x13042eb86469343 0x52c235845c9347)) (q (w 0x17442f149a58842 0x17cc09e405b80b6 0x144c226413d8bf6 0x41c10045e3843e) (w 0x15642ad86a8934f 0x26ae3a3845e9353 0x26b62fc863107d9 0x1392091c1230879))))) (q (q (q (q (w 0x26be25c85b50656 0xe544d8c1f9085d 0x175a4d9c53f0512 0x8dc3a249b5817a) (w 0x53416b8460936f 0x12a409149b98ae6 0xa9c11886df08ae 0x1c4e14287128247)) (q (w 0xbe2494c5751251 0x7614f839f003a 0xa7e2ab80b30749 0x25123dcc12d0f71) (w 0x26924a2c56307fa 0xfc16c49bb8aea 0x26fe233845c937b 0x25c24e0c10702c5))) (q (q (w 0x4d43df49c380b2 0x271e09a8160938b 0x272609a80bf0431 0x2d44e5c0a101c1) (w 0x273e2598994939b 0x12ba4e8c48b0dd5 0x9e410c49d3826a 0x9bc36349d5826a)) (q (w 0x3462ae80d093af 0x117a4ecc56d0b8d 0xac43b049db8562 0x1d862ba8465046a) (w 0x1da24eec0bf01c1 0xfc435849df818e 0x278e402839093c3 0x31c4f2c81f0d95)))) (q (q (q (w 0x249e1be892693cf 0x27a62a7837d11c5 0x8b24f5c0a11011 0x62421549ed83d2) (w 0x17a42fd49ef830a 0x15f41f4859893e3 0x27d602c816293e7 0x1baa4fbc3370c95)) (q (w 0x41c42349f9896e 0x166a4fdc5450906 0x17742fa49fd8af6 0x3fc0fd45f59272) (w 0x5660ac844c93ff 0x121624384850dd5 0x1b1a243c35109d9 0x940934a0184da))) (q (q (w 0x10b445584289407 0xa2c40283929157 0x7840fe4a05850a 0x2841448808940f) (w 0x1c5638d87149413 0x1c6e14483e910f9 0x10b2315c62b06a5 0x16d2084c1090522)) (q (w 0x1641754a0b81fa 0x283e1b58410941b 0x175a508c1a302c1 0x218a509c5fb0266) (w 0xf4c2cc486380b2 0x1b0c1004a158afa 0x15fc12a859a942f 0x286e25d85fa9433)))))) (q (q (q (q (q (w 0x233250ec1810dd5 0x139250fc41d0512 0x1da2510c3110632 0x288e0638031005e) (w 0x1392512c5f70be1 0x289e24485990622 0x72a512ca25027d 0x2bc3ba4a298c06)) (q (w 0x28ae285844c8eeb 0x28b60d181ab0899 0x41c14486290e49 0x1c960c484ec8c53) (w 0x382517c0a30bad 0xec2518c04f018a 0x28ce46485df057e 0xe4243ec3d310f9))) (q (q (w 0x145a147c28f10a2 0x18d41f7439187ae 0xfa443943d78c3e 0x6740a0461f8a7a) (w 0x1bc20a0c15f02c6 0xdc0af46358b0a 0x21462ae89928de3 0x44e0af811302c1)) (q (w 0x8c42ba85710d51 0x96c0b9860a9327 0x182e0f285fe82e7 0x13ee24c847309f5) (w 0x58a51ac15308c1 0x24da008c011002e 0x17c40a04a3788da 0xca419884e49473)))) (q (q (q (w 0x20ae2c1882a9477 0x110a51ec18302c5 0x110e08381df0202 0x28fe2c1823f0b71) (w 0x71c0b081a709d1 0x131c210893489d3 0x15c411a4a4188ce 0x7240e385fa9487)) (q (w 0xfac1f48622948b 0x292613e8a42948f 0x6b2503c255140d 0xc5445c41a5834a) (w 0x1b9a0d6c393072a 0x1e3a45cc0a3020a 0x1264101825313fe 0x27fe2c3830a8f1f))) (q (q (w 0x24b2378c0310de1 0x131c4ec40218042 0x108426389be925b 0x14c17349bf8ada) (w 0x14ac21c40538572 0x15b426987108573 0x119c21c4a4b8e32 0x32e0658818949b)) (q (w 0x15443688a4b0cf1 0x292e25381269033 0x124a526c4211499 0x15fc4184a4f8312) (w 0x200c3d385a09063 0x176c30347a78906 0x294613786ea8c0f 0x1722529c50f0b35))))) (q (q (q (q (w 0xaa52ac57104fa 0x143c0fe402b80da 0x245e235891694af 0x245a52cc4b10b95) (w 0x22a252dc555023a 0xdac1e748a984fa 0xea41c58413082a 0x75c0bd4a5d87e2)) (q (w 0x24ec33c4a5f83a2 0x155408e89b694c3 0x17c420e8938936f 0x298e0c883b29273) (w 0xf6a532c4a50615 0x29741b843db8afa 0x26ce4d9885e86e3 0x4fa494c1e91251))) (q (q (w 0x2614065813f8346 0x10ae240842a8197 0x177a4c2c25102f5 0xa2c3894a5d801e) (w 0x26404f85de8e27 0x29a625d85b694cf 0x2692535c31105d5 0x26962ba893b0f52)) (q (w 0x7f2536c4ef08bd 0xd6420a4a6f830e 0x29ce25d84e694e3 0x11d424c854d0571) (w 0x61408842b99162 0x29de18882e494eb 0xf5a53cc1890c0d 0x4643854a7b862a)))) (q (q (q (w 0x29fe265845c94fb 0x5160e8814502d9 0x1db20b6c4a702f5 0x12c422e474d8e9a) (w 0x2a0641c8a728edb 0x10fc21d802712ad 0x2a0e28785b692af 0x4aa4e8c48913a1)) (q (w 0x98c1084a85800e 0x2a260df8722950f 0x2a2e268856d0e21 0x118a546c05101c1) (w 0x134416c4463856e 0x4643f9816a951f 0x202600d88088fe7 0x1baa548c7a50019))) (q (q (w 0xe52549c3eb07d2 0x73c0bd4427884e 0x29ec1c94a9583aa 0x1c8c3684a7b872a) (w 0x2a660c28172952f 0x1b42357c5630d5d 0x4142214a9b84a6 0x171c1a3880a8887)) (q (w 0x17cc52245c78b0a 0x18b254ec14102c6 0x25b2316c1fb12b2 0x152c47349598ace) (w 0x49e0c8812691cf 0x153421c8a4b087d 0xa84092843e92db 0x23f62a688fc9497))))))) (q (q (q (q (q (q (w 0x13ea54fc4d308b9 0x78c0d644fb86d2 0x173453a85ae9543 0x5ec3a38a9e8b5f) (w 0xa6438e45cd8ada 0x29d6250817a8e3b 0x5ea164c4c90591 0x2a7e295858910ee)) (q (w 0x22ba45fc467117d 0x16240b64aa389a6 0x2a9625285a482db 0x1c8c2d4816d0765) (w 0x14e141805282db 0x1c2e2538a630e15 0x1eb2531c1910881 0x12d44fc4aa789a6))) (q (q (w 0xd84038832493f3 0x7f21b0c4a50532 0xf840744aa98202 0x2441f1838887c3) (w 0x7bc39582510123 0xf661e583d887c7 0x214a4c1c40b1305 0xf1c4f448538ae6)) (q (w 0x24a611b892893d3 0x1b6246dc55511b5 0x14e43964aab8ab2 0x292e2aa8a4a8e5b) (w 0xb2243bc57510ed 0x153455242c988da 0xfd61bb83f4954b 0x25ba0b3c54902cd)))) (q (q (q (w 0x152c2d5496f8ace 0x221e2b988868b57 0x93a084c5470211 0x151c38d424f8a8a) (w 0x1eee2a087ba8e37 0x25220b6c54d02d9 0x155c4c049498a8a 0x261e2a189869303)) (q (w 0x279a39ec54b0e79 0x13ec15749e78ad6 0x13ee29c859c855f 0x288a216c5470859) (w 0x151c1474a238ad6 0xe00180ca851f 0x28ca065c559132d 0x14ec3d349978ace))) (q (q (w 0xbcc0a284aa8f4f 0xe8418f82ad05ea 0x65409481eb02f6 0xe9421b88d9000e) (w 0x83429785ad0a6a 0x99c05882090aa2 0xa646d8028828b 0x48a001c56b0005)) (q (w 0xa243cf41238ada 0xecc2c48a74832b 0x8d2156c7230b52 0x226a179c5230a5e) (w 0x62427342f5809a 0x12ae4fb84c4886f 0x1baa262c1050401 0x121421447238b02))))) (q (q (q (q (w 0x226e201830a8f3f 0x2366176831b0555 0xcee52f833b0b99 0x154438c882302f5) (w 0x14ac28e85a89047 0x14cc0f785cc91b7 0x28ce0df89a493ef 0x802316c1070c59)) (q (w 0x941cf4a7583c6 0xa7436d83cd12da 0x1b22012c42108d2 0x1e8e2a785850f46) (w 0x19ca556c14f02f5 0xf344b44aaf86e2 0x41c1f88a1692d3 0x941b586770822))) (q (q (w 0x3ca012c671079a 0x2aba50bc06d015e 0x38402c853f004a 0x9632986570182) (w 0x153c25282a30881 0x6c60d8817a9563 0x1e2e0a585750f15 0x2a8a519ca331375)) (q (w 0xeb2551ca970f46 0x26541fe84b113b6 0x19cc0608aa30cfe 0x2ace012814b06e2) (w 0xdc4559854f0ce5 0x2ad628088ca9567 0xff407083af00ae 0x19fc19c80c107ea)))) (q (q (q (w 0x19c4237867b1546 0x153c235867708e2 0x18f255bc3710ce6 0x1bba55cc1fb0216) (w 0x4360868167051a 0x1fec1bb85010c45 0x2adc559428d875e 0x96330855d004a)) (q (w 0x1bbe13e81ef0469 0x24ca559c1e103fd 0x12c413684650a66 0xeb436e86b50562) (w 0x279a499c575075e 0x31c06584b113b6 0x2892483c0c7120e 0x68c5118185047e))) (q (q (w 0x1b1c10f89710fee 0x31c2b581df0dce 0x77c373815b13b7 0x25c432b80c70ad6) (w 0x269a012c025088a 0x51c156415b8a92 0x5ac4de845e828f 0x105453884f109de)) (q (w 0x297c4b144f188de 0x161c22e84c90616 0x11bc291852b0b12 0x13c454282d8934f) (w 0x11bc20a8a6d14e2 0x11741a2830a89e3 0xe943a382a308c2 0x148c29685890b0e)))))) (q (q (q (q (q (w 0x288e23584210a9e 0x1d82489c3cd1225 0x14ac29785790f82 0x15e42b188650ac6) (w 0xac43be84648f83 0x14ac4ca83ad0962 0x219606081570a46 0x197418f88c10749)) (q (w 0x153c2b188650b4a 0x219604a84250182 0xc2c0b5837f11ed 0x1e2c1a281b5007a) (w 0x15d449d89bb134a 0x244c330846b0842 0x169455282610e8e 0x11ac3858a230b52))) (q (q (w 0xea443286770842 0x153c01285b1012a 0x12c415889aa8e17 0x9840608995075a) (w 0x153c4d385a904d2 0x153c385814708de 0x12e455a414787fa 0xebc33d86710cee)) (q (w 0x158c06083f5132a 0x2541d383cd013a 0x9a6151830a84c3 0x1984499814f02d9) (w 0x5b613085630182 0x1984499814f0559 0x5b42a785630182 0x51c012823b07fa)))) (q (q (q (w 0x219a012c3710ce6 0xeb436e87fb0662 0x175451c41478ac6 0x9861fe87c082db) (w 0xb9a385c6110529 0x9432b478b861e 0xebc0d586b4804b 0x51e2b181470dba)) (q (w 0x9235ac1330149 0x2a8c33f402581a2 0x1b762a780250cc2 0x2a5c2698a0113b1) (w 0x942a7867f0b0a 0x961b886730dba 0x195a072c0e50615 0x123450d46dd804a))) (q (q (w 0x29141a884ed09d6 0x33c3fd448d8c46 0xcfc18540cf8bae 0x1e243db47c18636) (w 0x18e404a87fc8f13 0x21ba31cc54f0c5a 0x153445f47fd866e 0x153c1bf839c90cb)) (q (w 0x21be1bf853690cf 0xcf4250818d09ed 0xae42c38268867b 0xa0c31742b99162) (w 0x18be2968481074a 0x14b4289842b0b49 0x41c2a786390f6e 0xecc31785a88857))))) (q (q (q (q (w 0x18b404a842b04a6 0x14b41ce442b8a9e 0xe9404a878e8c5f 0x280c1d246398a9e) (w 0xcf438847b78882 0xcf62668571115e 0x1cfa460c40311dd 0xadc31c88f78506)) (q (w 0x297c27a817a8c73 0x1264295858914fa 0x100c47544f588ea 0x225e44b830b1267) (w 0xac415685751101 0x1dac440c3ad0cf2 0x19e24d3c3f10182 0x5ec0a184f10ed6))) (q (q (w 0x19844d383e7048e 0x16942d484a10fea 0x153c1d4858706fe 0x19e2123c6710cae) (w 0x13dc23784b112de 0x16942c48a5f12c6 0x91c185849f06c6 0x257433b854f0ce2)) (q (w 0x9b415b89e6848f 0x15b42e586610cf2 0x21b4266833d0812 0x153c33f86710da2) (w 0x2204330433d92ba 0xff43fa876b0182 0x19c419e854f0cae 0xae627a82b8867b)))) (q (q (q (w 0x128609a82b713bd 0x202a278c3cd0f5d 0xe94293836f129e 0x1b1c3fb826d012a) (w 0x13d6063855d0a9e 0xe9404a81650cad 0xfc41d786c306de 0x153c3308a550182)) (q (w 0x149e3d185850aba 0x279c3c8826d14b1 0xf344564587818e 0x21b623585cc8f5f) (w 0x2206364840914c9 0x2a2a456c09501c1 0x15ac250494f8812 0x208e4ba88228943))) (q (q (w 0x31c2c383f10759 0x94c24087888b0f 0x41c2a785a90d92 0x74c0bd47898b0a) (w 0x15c413e85c683a7 0x25d613386568b8f 0x216232dc65b1329 0x143435749a78af2)) (q (w 0x18bc2d446af8f26 0x269c3f3462f8a9e 0x32406749a78f26 0x53c4c540c98ff6) (w 0x1fee0e486ea819f 0x262e25a82bd0d9d 0x13062da81ab0981 0xa324d5c27b0b75))))))))) (q (q (q (q (q (q (q (q (w 0x2984330428d8566 0x17f40d388a693b3 0xa523dfc96f0f7e 0x229e17482e5002a) (w 0x177a4efc2b70b0d 0x1c62500c09d012e 0x7a411b82651152 0x19842d488a98ae2)) (q (w 0x1b6a501c5850a9e 0x10ac32b46db88ee 0x10ae32c86530cee 0x195a50dc2b70e7d) (w 0x22c429686710c72 0x19e401486530856 0x18e653187b68857 0x1aba215c95d0855))) (q (q (w 0x1e2433f46af87fa 0x19ec33b865708c6 0x10ac33c86710cb2 0x29744b646598ca6) (w 0x114420d81370606 0xa0c187833912b2 0xadc50d896b10b6 0xce625988510aba)) (q (w 0xa0c33f8a9b0a4d 0x19c42508a1b0672 0x196433c854f0cf6 0xce6329842b08fa) (w 0x198425883c3115d 0x118c4e2896f0cfe 0x2954201888088c7 0x19fa1e1c5850786)))) (q (q (q (w 0x19841e1847d8ed6 0x19c423186770942 0x10ac32986790cf6 0x232430b43398672) (w 0x153c4ba86d08787 0x196632d865e88c7 0x12cc4d3890109d5 0x118c01486588cb7)) (q (w 0xe9c04a86530c5a 0x19dc2158339079a 0xbfc01f82f6874f 0x144c0ac865a88c7) (w 0x12cc29f81fb03fe 0x22043d7830a82b3 0x12941e6829d10ce 0xf24296854f0b4a))) (q (q (w 0x19fc0ac89748b4b 0x18bc129867b0b4a 0xa741e6855d0a9e 0x194c1d38913012a) (w 0x56633c842b0672 0xcf412388970cfd 0x1ae42d9867e848f 0xadc06389e70b0e)) (q (w 0xce4501847c8673 0x564338896f048e 0x149a123c95d0cee 0x1b4412981f509ea) (w 0xa432b43398a9e 0x1b2432e831f0672 0x19fa19ec54f0b0a 0x91c33d833d139e))))) (q (q (q (q (w 0xcf640f87cc848f 0xeb21d3c0570b79 0x2ea215c0c5057e 0x25ac2fa40bb86f2) (w 0xae4458447d856e 0x1e4410b84508573 0xf2429886da842f 0x149e45489b689eb)) (q (w 0x29522a7c5870cfd 0x129433085c71136 0x19fc2c286c90f46 0x161e15b876b0a9e) (w 0x19fc19c829d0ce1 0xce44e7867a8673 0x153a19cc2b90b0e 0x13d43308671056e))) (q (q (w 0x195c33f811d0a4e 0x149e0ac82470672 0x279c3c885b30759 0x1abc33d454f818e) (w 0x47427a42b98572 0x149c15c86570ce2 0x5660ac82470672 0x19e2123c05705cd)) (q (w 0xa341d6415982b2 0xa436e8158851b 0x8dc2ba89ec8053 0xaa422041598296) (w 0xce602c894c8573 0x5aa15cc1250571 0xd1426d44f5836a 0xbcc1e281bb08b2)))) (q (q (q (w 0x15c42e485cb0a5a 0x101c1e583ba8a4f 0x10b6144842c8b0f 0xf122d2c0b30fbd) (w 0x1c3c1c945b386de 0x171e0978a128b7b 0x228c19585110755 0x19cc01486748beb)) (q (w 0xb1e16383ba8c5b 0x1643b8819d02c5 0xa24426462f820e 0x196e51585b68cb3) (w 0xb1e20283cb058d 0x119232ec88f0019 0x29a232fc421155a 0x14c423246af84f6))) (q (q (w 0x1c42368c5730776 0x15a427c46db8ade 0x77c4af44f983be 0x105e20284168dbb) (w 0x161a387c2790d89 0x13f42d045878ade 0xb4c49a459f8b3e 0x101c40545a189a2)) (q (w 0x7c0b547718ade 0x26fa3c4c11f087e 0xe72025ca410096 0x2aa23d1c55304d2) (w 0x12042cf47af84ae 0x155c05886008f6f 0x7c406980928c03 0xdc4332480b870a)))))) (q (q (q (q (q (w 0xdc433a46658cce 0x125a316c62d103f 0x5a224bc3370c86 0xfcc3af4117822e) (w 0x60c0ae43f386ee 0x21920aec103108e 0xc5453b475f8932 0x219618c89ac90a3)) (q (w 0xb9236dc4070db5 0x1102433c8a3056a 0xcbc3754881894a 0x226e04d8a2e912f) (w 0x72a454c3750725 0x35c1e2483d907a 0x18a60508628915f 0x1ace14284890d65))) (q (q (w 0x2406287859502c9 0x10624a6c34f1009 0x1644ee495f8796 0xe9402980a492db) (w 0x1eea029c36f06f2 0x22cc288819503f2 0xf1c20940a5919a 0x10a24d3c40712df)) (q (w 0x3f43e946fb8df6 0xfac35949c59222 0x26404f85dc8d67 0x116c0dd84dc939f) (w 0x1644e549dd88c2 0x280e2ab839c93db 0x93c12b810b14ad 0xa244d9410b8a92)))) (q (q (q (w 0x116c0a5847e9367 0x28541d54a1388ca 0x101447d43ab86ee 0x289620088fa9447) (w 0x162c2c6833b1269 0x23bc263846f0a56 0x141428683b08677 0x14dc1f2830a926b)) (q (w 0x246a517c42105a6 0xae441d843f08ce 0x108449782a9024a 0x24fc1c0824c9077) (w 0x21be2c5886e925f 0x175218ec31d0e2d 0x159c23e45d5812e 0x1ea23ec05700a2))) (q (q (w 0x10e21a0c0830682 0x25c4cf4a398936 0x87c0d1880c948b 0xb4c3cc480d8d8a) (w 0x155c44847998ae6 0x295e21086509123 0xeb2448c3811121 0x297601b8a5981fa)) (q (w 0x1e06076878101e5 0xefa52fc30f0529 0x5fc0fd4a618802 0xc1c039417f8302) (w 0x298e0e0807880e7 0xc5a532c4b91525 0x1ecc18541038206 0x106218bc7b50f62))))) (q (q (q (q (w 0x174a3d9c7b51332 0xf1c18b4a6d826a 0x29c607d87c4862f 0x13b22e3c1e50b8d) (w 0x7cc0494a778392 0x7ce1a48a628127 0xd2602b80510bad 0x2906520804b05b1)) (q (w 0x2332309c613114d 0x156436048a7883a 0x30c10f46c184f2 0x11a40dd846094c7) (w 0x13742b982cd0842 0x101c40e41bb89b2 0x20761e587b289b3 0x26e2260c4c10b71))) (q (q (w 0x278a4dcc42108d6 0x34c11849e3813e 0xe92542c57703e2 0x154c14e83810152) (w 0x2a5e20384129517 0x10ba54dc0af1339 0xc6c208442f830a 0x1004202830a8637)) (q (w 0x27f629c89fc8823 0x215a449c58b1125 0x1c4242bc5530552 0x16142e48943037e) (w 0x2a8e1a486228e23 0x29f2554c1bf09b9 0xaaa53ec42108d6 0x652011c0230642)))) (q (q (q (w 0xc8614484830e4e 0x17d22eac09d0ba9 0x6340d845f58652 0x146443a41b1848a) (w 0xedc11a47278a3a 0x11bc0a5852908be 0x4b43b643b78aea 0xeae1d589ac8a53)) (q (w 0x28d23b6c0b71369 0x117243ac57505a2 0x834111827d1552 0x26d60f4857507c6) (w 0x7a410682270bc1 0x6fe0df8234955b 0x2ad62ba814f0f5a 0xc2c16c87f11369))) (q (q (w 0x194411a8345048a 0x15540f484210aea 0xe0429681770016 0xe1c047808b070a) (w 0x914111820c936b 0xb24185422383d2 0xc7c1558245895a 0x97c102843f0876)) (q (w 0x10842ba83e30426 0x14b40bb80090aaa 0xe1c04783850702 0x88c4da845c8593) (w 0x10842ba808b0592 0x1fc416c42238aaa 0xd143d480d30616 0x2c328845d046a))))))) (q (q (q (q (q (q (w 0x14dc39b824b0b1e 0x15d421081e90446 0xb260bb81790aaa 0x10fc21d831f0489) (w 0x21c109820712ae 0x92c1648aad0156 0x9342c482490b1e 0x15d40bb82230a6e)) (q (w 0x5de2aa81e90842 0x84e18488ed0b21 0x277417782ed081d 0x84c18583df0b16) (w 0x2ac04589570a6e 0xc7c0cc849d0422 0x4844a8843f0876 0x10842ba814f02f6))) (q (q (w 0x84e0bb855503d2 0x170421d849d1551 0x8c429b817b040e 0x21c0458ab5046a) (w 0xd140bb855503d2 0x1084109845d0ca2 0x664108408b8aea 0x88e2aa81210876)) (q (w 0x103a122c71d13fd 0x260438b88d905de 0x9142c8830707be 0x34c04782d90a6e) (w 0x5ec5538a7f156a 0x11741a2808b0446 0x2c0bb82130ca2 0x7a421085750012)))) (q (q (q (w 0xe243f4408b8aaa 0x1274184821102f6 0x292c21d82d912ae 0x1e2aa8007024a) (w 0x137438c8a9f0b51 0x117402482d5156a 0x7a42ba81530ca2 0x3421089510aaa)) (q (w 0x1c64108408f8116 0x292c06c8957156a 0x7a4210808f024a 0xdc434a408f8aaa) (w 0x12b412f817a81b3 0x255c15382230422 0x292c003843f0876 0x1eb40a9800d024a))) (q (q (w 0x10842ba845d08b6 0x1e045855503d2 0x9f404887191309 0x23c4b9858509a6) (w 0x15540f4842112a2 0x21d4155408f800e 0x1c5c21d812510c2 0x14dc1c48307095a)) (q (w 0x7a421085750e6e 0x131c047808b0aaa 0x21d40064091800e 0x88c21f802712ae) (w 0x15540f484210242 0x13bc20741778116 0xf7418382ab0872 0xf3c12585370712))))) (q (q (q (q (w 0x194402487a9046a 0x10842ba887502a6 0x1c045855503d2 0x2440bd808b001a) (w 0xf74207409182ee 0x132427785370616 0x8441e784ad0492 0x10fc21d8957054e)) (q (w 0x5ec04881251496 0x15540f484210aea 0x23e0bb808f000e 0x1240068a4b05b1) (w 0x53c26a8ab50ca2 0x22c0f48421011e 0x155445d4007800e 0x9a451c830a811f))) (q (q (w 0x8d4125853706fe 0x7a422c82d90092 0x21dc047817b0aaa 0x13242ba80070842) (w 0x246092800c811f 0x1c7c006421382a6 0x84e0a98213048b 0x1084045808f08c2)) (q (w 0x912047c575000e 0x1172122c00d024a 0x1c04584210426 0xe6c21f42138aea) (w 0x9f429b81210446 0x2ad411a87a90b82 0x9140a986510092 0x22c2aa81e90842)))) (q (q (q (w 0x1e1098575000e 0x23c43a8a4b0019 0x22c2108213000e 0x10840458244800f) (w 0x15d416b8a34811f 0x97c26484ac8427 0xa9c108843b0616 0x1084006802710c2)) (q (w 0x24421f42238aaa 0x5dc0bd870d0446 0x15d4230845b029e 0x23c045855503d2) (w 0x24621080070426 0x53c53f85a30959 0x1c341c1817b0a6e 0x255c15382110616))) (q (q (w 0x34092843f0876 0x15540f4857502ee 0x1084109808f0116 0x1c04882d3059a) (w 0x22e103880a800f 0x23e00384670cf5 0x2202048c3830e61 0x1554092830b054e)) (q (w 0x140c43e862282ef 0xd3c39f86550692 0x19c429e82e705ca 0x202103c0850506) (w 0x62c0bd81bd06ca 0x92c10384410242 0x1294035826d0af2 0x248c29b8973061a)))))) (q (q (q (q (q (w 0x3406983850616 0x10842ba809102ee 0x11ac234855503d2 0xb5c00384570562) (w 0x2a1a0c5c08f05a6 0x164413e82078242 0x1784491853701c6 0x15d40698385014e)) (q (w 0x88e2aa81e90842 0x88c00680ad0d79 0xb5c003845700e2 0x1102111c18b060e) (w 0x2004013824b9236 0x2a1454881250fbe 0x15540f484210aea 0xb26003845708ce))) (q (q (w 0x9c29b83e501d9 0xc2c22083830046 0x7a42108575024a 0xb4c00384690aaa) (w 0x22c22040238446 0x341558385145e 0x7a421085750046 0xb5c00384690aaa)) (q (w 0x8e0c582230592 0x9e05380ad0019 0x10cc48d808b8422 0x15540f482230046) (w 0x62c16b800708ce 0x99c12540238ce6 0x207a0c5c555040a 0x502011c6730046)))) (q (q (q (w 0x184414a80010036 0xfd42fe85f90be2 0x1cfc42d8351069e 0x19c433a80590aba) (w 0x109410a808f0ca6 0xac42358469088a 0x506011838b000e 0x24fc51782a30749)) (q (w 0x222c42b800d01a6 0x8c0a082d706fa 0x8e2aa81e90aea 0x50601183c70f39) (w 0x248c1a385bf1551 0x3540a983c508ca 0x2cc42b42058aea 0x88c0a0800c8447))) (q (q (w 0x15d41be8537040a 0x119c2aa81e90842 0x6fa0a0c023000e 0x15d40bd865f029e) (w 0x81c0dfc02303d2 0x155405581e9125e 0x197a102c4210aea 0x1d6c124817b0fc2)) (q (w 0x2ac01181e90dda 0x10842ba85550ef2 0x19d44ca867e8447 0x119425887070497) (w 0x5041028023044e 0x15d42aa87790492 0x1ea14ac2230842 0x1ac14a818d032e))))) (q (q (q (q (w 0x89c23281f30012 0x8c21085750446 0x11a423582050016 0x10d41d24197800e) (w 0x15540f481970422 0x65e05580070702 0x81a102c58d0e0d 0x812103c55503d2)) (q (w 0x1634103865f08aa 0x8c00384210aea 0x34154829e840f 0x81c33f826102a6) (w 0x14dc0cb81410cea 0x15542ba842103d2 0x12c4269824a840f 0x8c2ba865f02f6))) (q (q (w 0x65c48542238282 0x251a103c20706fe 0x81a130c5550242 0x12c412542078162) (w 0x504011842108ca 0xc2a0a0c57502a6 0x11940a084d110de 0x1554103802302a6)) (q (w 0x5062ba842103d2 0x844253825f0445 0x2cc09282b91076 0x10841038141001a) (w 0x5060cb855503d2 0x9341f287970b21 0x65e1c2880b0a6e 0x81e12e8263037d)))) (q (q (q (w 0x10842ba80d3032d 0x65e011855503d2 0x7040c5801f00f5 0x1b40398465036a) (w 0x1f7c10882270e9e 0x16409280e1012a 0x2d406980d5001a 0x15540f484210aea)) (q (w 0x11ac329802308ce 0xdc433a84690ce2 0x1ee00381410ce6 0x6fc016823d1539) (w 0x3fc0928121001a 0x65c1088445042a 0xdc433a855503d2 0x81c02c81410ce6))) (q (q (w 0x11ac32984690ce2 0x23e047807b000e 0xc2c0c5c3650829 0x260c26885c3032f) (w 0x12c413686e50cfe 0x7a42ba8465046a 0x6d40a98026836b 0x19f40118421011e)) (q (w 0x50433983710cea 0x259c130408f80f6 0x10140df830b04ca 0xe1429b83c50b12) (w 0x8c03d862d0122 0x10840f48555011e 0x2aa411a41b58aea 0x5dc006815308ca)))))))) (q (q (q (q (q (q (q (w 0x8c03d862d0122 0x1554047800708ce 0x6d42ba842103d2 0x160453d867282ef) (w 0x19fc2ac85b709fa 0x169c2198211012a 0x135411a871904da 0x164c0f484b108aa)) (q (w 0xf141b7852d064e 0x18b40bb84050aea 0x15540a0808f00f6 0x22a003c0070046) (w 0x54c38c800d024a 0x8c0038465029e 0x10840f48555011e 0x23c31a81b50aea))) (q (q (w 0x15342e18710800f 0x2ac409385ac8047 0x8c23282d70712 0x25cc11a827d14fa) (w 0x54c00384210aea 0x1ee25285850a9a 0x16142a6827f1285 0x10ec22987668117)) (q (w 0x23e252854d0842 0x1b8c093819110d9 0x10842ba808b011e 0x22e252854d000e) (w 0x1194011823b0455 0x1ec0f7808b1276 0x54c00384210aea 0x1b241e740238616)))) (q (q (q (w 0x12406a846108d2 0x10842ba84a50046 0xc92011c30b02a6 0x86220802106ca) (w 0x3541e7855304d2 0x11a449d830b000e 0x54c210857508c2 0x154c210802080f7)) (q (w 0x8d2010c93b000e 0x82045c5370b82 0x1e5a010c30b04d2 0x841e7823b0dfe) (w 0x11a449d800700f6 0x54c210857508c2 0xe6435e4021801a 0x1cac11a80d50712))) (q (q (w 0x5ec13e820503de 0x84218819b0952 0x15d4230846509a6 0x8c18581530842) (w 0x1bbc0bd4021801a 0x11ac48b8aa70232 0x1d407840238aea 0x9f407484a90c72)) (q (w 0x1e9411586ff03de 0x154c13480230476 0x1c2108575079e 0xc2c16b82d10092) (w 0x86006802102a6 0xb5c03ac81f0ce5 0x14d41ce407b801a 0x23c11d8a90811f))))) (q (q (q (q (w 0x15d403d855304d2 0x8a03dc021000e 0x1732047c55304d2 0xc7c0f7843b0232) (w 0x10842ba80230116 0x10f2011c9bb08d6 0x170c25481190636 0x8c290823504fa)) (q (w 0x11ac4dd808f0712 0x15d416b804900f6 0x84006830b02a6 0xdcc1f483da8043) (w 0x1ee1af82fe8047 0x32045c23f14f1 0x1554092820d03da 0xcec329408f8412))) (q (q (w 0x249436740f18cf6 0x87a093c55b0fde 0x65209fc21d027e 0x17ac2e889cf06ea) (w 0x50602880570bce 0xe520bbc54d0e21 0x18742fe8a6706e6 0x278c1cb41918c32)) (q (w 0x1cb418989548337 0x6ac36c41b590a2 0xf3437041bf9186 0x8162a28a188383) (w 0x27ca103c3831449 0x159c4c5420d8a86 0x8ae2a386588447 0x1ca125c5450f5d)))) (q (q (q (w 0x159c2fa40098012 0x93604b8a7480e7 0x43212fc5690bc5 0x15a410b410d8a92) (w 0x9862ba8a12842f 0x11f214ac5690679 0xe2c029429f80b2 0x1f40d9807880a7)) (q (w 0x162c46041b38106 0x1cdc0d7845c8547 0x1cb20d7c56d0a56 0x17e431889d107da) (w 0x15f41e9859c8573 0x99e13380f28593 0xb56120823f0439 0xb662b7840711f5))) (q (q (w 0x382176c0a91229 0x1a3a177c055013e 0xc6e34b83710052 0xc9e19783311555) (w 0xcae196832b1555 0xcb60d181ab08a1 0xcbe1748a5f05cd 0xf220c8c1910589)) (q (w 0x1140e1433b86fe 0x116233815108be 0x1c220e1ca05072d 0xb2c17e433d83d2) (w 0xd1e29d884c868b 0x20121c0c279101d 0xa241cb81950632 0xe1e2a383208633)))))) (q (q (q (q (q (w 0xe261f483eb0c55 0x27f21ccca671139 0xba21cdc49113de 0x191c2fe83490f16) (w 0x1e6a1e4c4c30c8a 0xdac4bb43cf85b6 0xa1c42282ea87b7 0xf7e06083ac87bb)) (q (w 0xe7a1f1c56b13c9 0x7640e942a5854a 0x766033888c83a7 0x14e4396808b0b39) (w 0x154c45f43e58af6 0x10c60e38a92881f 0x1c6c39f83290c55 0x10ce4218289104e))) (q (q (w 0xbac30e83290589 0xb1606d8a6705ce 0x10d60bd87370e55 0x11061e284590b9d) (w 0x11f60ce81a108a1 0x2a5a252c0c10f99 0x221422744a78796 0x14541b78511043e)) (q (w 0x13562458a768987 0x1d540ca82b10b65 0x137602b82ea832b 0x23aa277c3591321) (w 0x30c54644fd880e 0x14de18488928a07 0x139427581831079 0x152618a87408307)))) (q (q (q (w 0xc2a2b3c0db02bd 0x12322b5c2071446 0x4d412f45898bae 0x7c4069823484bf) (w 0x163e2ba89b9001a 0x14da2c8c1e70b8d 0x159c37345a38816 0x9c405c80c30886)) (q (w 0x4d42af872109f2 0x9542bf84fa8887 0x77c2af880c89f3 0xb2e16582f68acf) (w 0x169e23682cd111d 0x1a722d4c0a10e79 0xda420c40d981b2 0x6a61e681a88b5b))) (q (q (w 0x7ea2d9c2050dd5 0x95c4fe85bf830e 0x9cc13d86ea8b83 0xa9e153830a8b87) (w 0x171e47482ed0019 0x19c21b2c3650831 0x106633b86730c52 0x3ca2e6c53110e9)) (q (w 0xb4c22f45e18e9e 0xcc43fe45e38992 0x17c642086d68663 0x7b60f680ab0421) (w 0x150624185410e99 0xbf2152c2a50615 0xbee17d845f0f82 0x11722d9c24f0b65))))) (q (q (q (q (w 0x13d63a3817b09ea 0x1504190838d1365 0x164410c45418906 0x13444784591843a) (w 0x18461bf83a08beb 0x1876241878510bd 0x1c1a01ec03d0fc9 0xd54447415182a2)) (q (w 0xec02382fa8c63 0x98c12e8150808f 0xd3c1cc41518e9e 0x1f2217dc2eb01c2) (w 0x22cc19087bb04a6 0x2742144c2890a8e 0x22400643998972 0x24da044c8e307ce))) (q (q (w 0x17e438543e7825a 0x95c537859a8a8f 0xc444fc46358a8a 0xd12188c4e709da) (w 0xc2a1a2c30b06aa 0x15bc29b46398802 0x17742f585ae8c8b 0x195640086568c8f)) (q (w 0x196602b809d01c1 0x1d7232fc3d90c61 0x2842898511084e 0x18063008656884f) (w 0x1782347c0b10cad 0x20e427540b18162 0xadc2a745e18976 0x61e0c387e68a9f)))) (q (q (q (w 0x1b262a4835105d5 0x195a131c2630cad 0x82c32b4115822a 0x83e10786568417) (w 0x195a108c2110cad 0x2b432b42098412 0x29e0538656815b 0x195a055c0ab0cad)) (q (w 0x154432b40b38166 0x155e2ab86568aa3 0x195a2aac5550cad 0x8dc32b411b8236) (w 0x7a60f48656846f 0x195a0f5c1eb0cad 0x47432b425d84ba 0x4860908656823b))) (q (q (w 0x8ea092c1250cad 0x7d4095423b83ea 0x99613286568257 0x195a36bc7450cad) (w 0x1d6c32b46e18e9e 0x1bb641786568dc7 0x195a377c7050cad 0x226432b46cd8d9a)) (q (w 0x1c2646b86568e0b 0x23d2135c1f504d5 0x24ac32b470b83ea 0x1c664c086568e2f) (w 0x195a38ec91d0cad 0x201c32b472b909e 0x1cf644586568e63 0x195a3a0c8190cad))))))) (q (q (q (q (q (q (w 0x1e9c32b47458fc6 0x1d3649486568e8f 0x195a3a7ca5b0cad 0x51432b475b936e) (w 0x1d9e5258656828b 0x195a012c1f50049 0x208c32b415982b2 0x7d60fa87808ef3)) (q (w 0x195a3c0ca030cad 0x91432b47859122 0x9e0138656848b 0x195a047c08f0cad) (w 0x1c32b45a58b4a 0x99e1338656800f 0x195a19ec33d0cad 0x54432b41ed83da))) (q (q (w 0xa26144865682a3 0x195a3c5c8250cad 0x1c040b340b18162 0x4c3ab41678522) (w 0x2a042d94015802a 0x15ec24189af041a 0xffc1fb85c2841b 0xcac19382e88523)) (q (w 0x170e05f86668b67 0x195e051880903f5 0x29c2333c0fb0465 0xa64192470181f2) (w 0x4040fd432580e2 0x3a41f085368f4b 0xf8604e84c481d3 0x285411f88391439)))) (q (q (q (w 0x1b944fe89af09ce 0x14e42ac8a270db2 0x21c422f44c58af6 0x134437c852b0a62) (w 0x14de169840d0b42 0x1be60f5825d0421 0x1e9e1e3837d0f45 0x1cf412285310745)) (q (w 0x1e1417b82ff007e 0xbfe2828a2a807f 0x11c436882290b9d 0x14b41de88ed09a2) (w 0xb342b983bb0a62 0xe8e474899c8453 0xdf41e581a910f6 0x743cd83548a0b))) (q (q (w 0x1ed4185401d8796 0xdf42bb82c70796 0x100446f45058a0a 0x9e432286a88da3) (w 0x1c6405a86d10d8a 0xf2c2b5879b077e 0x19ac200855f06fa 0x12121dfc50507b2)) (q (w 0x1d8c534842907fe 0x874287851303ca 0x157c34f853b0d4a 0xef405a88dd04f2) (w 0x1aa41418089059e 0x148c2b7839d0742 0x100433583bf0a32 0xdf41e583d107b2))))) (q (q (q (q (w 0x19e2044c5050646 0xef61be83cb0f32 0x1dfa1dfc55f0e1d 0x19ac1df80b513c2) (w 0x1e0448286a70a0a 0x70428c83cb052e 0xb641d143bf86fa 0xf2c0d483bf0d52)) (q (w 0x22418542d986fa 0xb6616c8089877a 0x21c17c803b0019 0xb6442e82cd003a) (w 0xa5c0d481c10a32 0xdf41e5808906ba 0xb3c44a88c4803b 0x21c1d181a8810f))) (q (q (w 0xa5c1be81c10a32 0x1ab2043c3cb06ba 0x22241e04089914e 0xf2c2b580d714c2) (w 0x6e43eb830a81af 0xd1a0e0c2cf0796 0x1a8c35580890dd2 0x19843fb88f904a6)) (q (w 0xe741418523012a 0x18042b7837d0a32 0xf2c1918505003a 0xf2c0e083b911ba) (w 0xf2c474800d010e 0xdf405480d70152 0x39200ec0870a0a 0x141406b40898c72)))) (q (q (q (w 0x146428d82c70112 0x74043837d0742 0x2984185401d8796 0x17741d38492810f) (w 0x176c2ff8a150c7e 0x4ec0f281b50f56 0x12fc10c821d0892 0x14e4119881b0dca)) (q (w 0x34434640898aca 0x162c20585c48153 0x254c0b240d78ade 0x77429785210383) (w 0xd0c53082688467 0x9a61be83c7124e 0xb3e33b87331059 0x1e6420083650615))) (q (q (w 0x216a16cc37d078e 0xb644b742f9869a 0x23e41db866085b3 0x1a40f98079037a) (w 0x76c1b3807f00ba 0x1004185836300e2 0xc8e203867f080a 0x9b413c81590cc1)) (q (w 0x258c0e887788687 0xc8c1a187d10cfa 0xc2c203867f08de 0x214a191c4050802) (w 0x26ec33b435d8376 0x9e41a18661041a 0x156455587c50962 0xdcc4638484841b)))))) (q (q (q (q (q (w 0x19dc39987a10852 0x1e74030800c86cb 0xf2c1aa86f303b2 0x100418582cd08e2) (w 0x109c1b241d9880a 0x1b521b2c0a10cee 0x1084235858f023e 0x19843be81d906ca)) (q (w 0x9b413d82790686 0x156429e882b02ae 0xc8c33d820d0cfa 0x1014200830b061a) (w 0x19cc1f884070cfe 0x1ccc3cf420d85b2 0x14f40ec89bb0cee 0x764409866083b3))) (q (q (w 0x160425884bb0972 0x8342dc85bb0a16 0x19cc191867b1056 0x19fc2ac83f105b2) (w 0x1b0433f41d9880e 0x17c42e6800c841b 0xf2c2d383238f3a 0x19f21a1c2cd08da)) (q (w 0x58455581c512c6 0x194422d812d0962 0x3fc05e816c86cb 0x1c24d843d13da) (w 0xb9c33b82830516 0x2141b282b1116a 0x15cc2228213001a 0xd0c33880590cfe)))) (q (q (q (w 0xc2c106866106c6 0xfc420384050802 0x76432982d90ce6 0x10a442c867c8747) (w 0x108433b87330866 0x14f4295851d0836 0x5b21dbc67109be 0x27b407f80bd016e)) (q (w 0xa0c003849b087a 0x3c45a82e70cee 0x11141b283a30562 0xedc33880590ae6) (w 0x83433083630686 0x194c1f884010616 0x1014203867f03b2 0xeca007c2d90ce6))) (q (q (w 0x19f424f816d92ea 0x119c33b84190866 0xd8c1a18671001e 0x194c106866109be) (w 0x10141f884010616 0xb64339840703b2 0x12ec25c8722801f 0x2a742dd85b90202)) (q (w 0x1c4f680bd01f2 0x111416f805908fe 0x1bf438943439056 0x27b405e80b701f2) (w 0x216c33b834f000e 0x1642ac88b505ce 0x64401b878c86cb 0x209c214834f09c6))))) (q (q (q (q (w 0x106c21086770e66 0xd0c1b282b113ba 0x3c33d881d0ce2 0x764329820d0cc2) (w 0x19fc1858559061a 0xfc42038401080a 0x14f42b984450752 0x1e32007c2d90ce6)) (q (w 0x644214803709c6 0x2774394834f0836 0x1ccc23f8827116a 0xb7c29e84450cee) (w 0x64632980590cf6 0xf141c189990829 0x64400389ed016a 0x16c400785730752))) (q (q (w 0x64632982d90ce6 0x1c4f680fb06c9 0x64415888b50cee 0xb64339865300b2) (w 0x1344e641918cf6 0x47c29084f5156a 0x163c0ba81790f12 0x26ec51989a51262)) (q (w 0x15cc210846b000e 0x18cc1f741758296 0x5e605a89cb0692 0x65411a84e10e91) (w 0x1404240823302f2 0x19f4286837506e6 0x15043d083970852 0x14f42b980a1084e)))) (q (q (q (w 0xb7c39986770ab2 0x15440d8865482f3 0x229408d867d02d2 0x8dc06988410512) (w 0x5e40f481590e9a 0x6440a581750cee 0xb6433985b1001e 0xd6c20a414b8cf6)) (q (w 0x8ea0a5c14b001e 0x343d087dd1276 0xf1429a836f070a 0x19c20acc5731082) (w 0x21020a5c14b103a 0x8a43ec830b0536 0x19c416683cb07b2 0x5a60a5867f001e))) (q (q (w 0x11fc06786e101e5 0x272c456806d000e 0xb64339815700b2 0x210405a816905be) (w 0x45a0bac14b0cfe 0x172452a8a95044a 0xe0c2c5891901ce 0x35403681b31332)) (q (w 0x3c2b980d3114a 0x19f420d82ce81cf 0x39c268894f08ca 0x5d4329877d13b2) (w 0x19cc29e8573088a 0x19ec0b482df05b2 0x52c33f82151082 0xed4007841281cf)))))))))) (q (q (q (q (q (w 0x2418540e781ce 0x260c0168385001a 0x25415882fb0f2e 0x11141d480e1116a) (w 0x14dc02c82d90ce6 0xd41628320822f 0x1d0433e873f022e 0x19dc20c873308fe)) (q (w 0x19cc29e84450752 0x52c33f800f05b2 0x39c33d816905be 0x12a421c411782ae) (w 0x5d618582a70dbe 0x260c0ac851f0a6a 0x52c33f800f0f2e 0x1084073816905be))) (q (q (w 0x8ec16c86730142 0x5660ab8117000e 0x77429087650eb9 0x108418582a70246) (w 0x48e0ab80070476 0x14843ae88f70ec9 0x35c091417983ba 0x6ca06bc2d90ce6)) (q (w 0x35c035806f05f2 0x5e411886df08b2 0x52c33f857302b2 0x19cc073816905be) (w 0x55c003823b05b2 0x35e08b84210426 0x14d41c281750019 0xac43cb89830a3e)))) (q (q (q (w 0x52c33f821301ae 0x1c11d842101ce 0x171206bc157022e 0x1e5c29686ff08aa) (w 0x52c33f800f0ae6 0x45c003823b01ce 0x14bc2e2412382ae 0x48c22b84531326)) (q (w 0x19fc0078573088a 0x1c11d80e70296 0x35a08bc157022e 0x52c33f81170a6e) (w 0x4643ea87f281af 0x14840f889f7001a 0xd3c55141178842 0xb941f483750247))) (q (q (w 0x5661cb839505ce 0xa0c49088290879 0x46433e86b302b2 0x12c408b8a4914fa) (w 0x1d34050853d1376 0x140409141178562 0x65445a837506e6 0xb5c08b86770f42)) (q (w 0x3c2b988870562 0x19cc3a680a105be 0x114c36d411785b2 0xc841b7867d078a) (w 0x45c23586770f42 0x194c3be874d0142 0x5a416f80e701ae 0x15cc10a814b0cfe))))) (q (q (q (w 0x3c16c86730a7a 0x14044a640d78cf6 0x19dc3d083a70eaa 0x1c4c12340e78ce2) (w 0xdd41a78351100a 0x191c3a7411786e6 0x45c17282830516 0x4fa08bc42506ea)) (q (w 0x179c2f785d10172 0xa2c3a781df0b5e 0x194c08b83950506 0x157c281853d088a) (w 0x140c073896d084a 0x21cc33e40e78ce2 0xd3c12989750e26 0x194c11c885b011e))) (q (q (w 0xa0c399838f0e9e 0x19ec29e82d70562 0x28404a82cd0ce2 0x1c413341178132) (w 0x291c1e8867d0616 0xd3c1a8819b0606 0x299c2eb811705ca 0x254338853d05a6)) (w 0x39c04c809f0142 0x198415882cd0cf6 0x8bc2d90ce6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(3,127008962437172),(4,13758529669),(7,15503974615),(8,26391030702085),(10,4280027460207342854149),(12,4280131069388460826629),(14,14430150857),(16,42374010715946587046437488984683856004),(17,563001636575420442),(18,139103723774005),(19,10000318516),(20,16980287575),(21,882795696851320965),(30,609136625549358438073316745351),(31,574473397201542205999301558324),(33,13825794191),(34,596759038545247553771170816135),(35,574474001738252496559116836999),(37,1148550411634647175),(41,40545774391142060756903903256402632708),(45,2656511300495478931460),(57,56630687965263),(58,1753300),(61,72846340893921841952358536),(67,9076770979995937505430),(68,2576175538527306796195688103641110),(69,490926998093725742),(71,8449455563653923258420),(72,76473634987712128990503090),(73,7748474768760792842387),(82,37783101282028116576337973),(83,10000425012),(84,963886877013344311),(85,117107988783156),(86,10000310324),(88,117109666447412),(89,117107988668468),(93,64877494984723),(100,14647246270964299276292),(101,572017629976780822),(103,9408884439712303341743),(104,8523538487),(107,131956899242167),(108,139652339761278),(114,1126021966459404435),(115,69822845289327810495045652),(116,77078097879507241876545682),(120,1148544913471569960),(129,19276098101260002734855728285442482217),(132,454917444138770437),(133,563012082606710829),(134,454903698095767557),(137,88255274414892394825711620),(138,95119098552372),(139,8855477605105363501062),(141,92919806599220),(142,125905424130100),(144,125905692565556),(146,125905155432500),(147,110621361578704934185582662),(149,1026915284114505781),(158,17531416839961858464342022),(159,727944410174865749708068012038),(160,1319610221861609481),(162,139102516609076),(163,314470623664994976676645617668),(168,77077544414117043821928500),(173,454892702778335252),(174,4280108551390592573478),(178,32988906012692),(179,4280099535395781509125),(182,16980475956),(185,558479892791279660),(187,1148557009711046878),(191,29140346839060),(193,4169459600601727221800),(195,4685981958108189401125),(197,1818829),(203,14899953870),(210,292187097019033137788999819302),(212,117111747322004),(214,2353007127724150102341988797956100),(215,77078282337941882249027756),(217,936861981587079302),(218,572025877320769606),(220,118211393167510),(221,76775645059170552631640265),(223,4686036009553142407215),(224,76473782561670205083631636),(225,35062243352582662803062790),(233,16174760113),(244,12282388532),(245,12550823988),(246,9002970478055991173172),(249,16040190086),(250,1135001674030612533),(253,32988905898004),(257,139104396026044),(258,68726724976693),(259,1108005919353659527),(260,846777896022474804),(261,9002857885867223318580),(263,9002839868169239298100),(264,9002857882567748780084),(267,4058747614811174461495),(268,34088551759894),(272,531454996156563478),(273,508963389520404559),(276,77077544396112542662516937),(277,486445391383535689),(283,101717107875892),(290,70126147164364874680680500),(293,562979093835259945),(294,63775231475731),(295,563017031214342189),(302,12685107252),(303,495452587550908438),(304,594283158466672309414565298359),(305,12684992564),(306,139100905906228),(308,9335160512713877790870),(309,138551150108725),(318,140200551833772),(324,55615199897253658359308340),(326,292188005152419547238335954948),(327,454917444139106381),(328,572009384579162156),(330,3800421132488084480022),(335,3800470679781305139209),(337,140203907670235),(338,8043753310768690528389),(342,139104597450926),(343,626470506219291841189572559024),(348,2576175538829058685301822352474158),(355,1108003719927685321),(356,563013731471810620),(357,70125667467950870096281735),(362,531458295094239254),(364,15503909077),(374,134154915848339),(375,46731995824133),(376,56627600588807),(377,1130507972356915350),(378,8560262142083442728969),(383,67627347927078),(385,224306412503116),(386,9408974517204690960591),(392,279807093676073700546348187692),(395,16174997717),(396,269901457077455982749745725444),(397,139103657705574),(398,623995533130310267332200112324),(401,574474001664461016664651522180),(402,1062975420101140681),(403,69827377619015),(405,69827377635407),(406,531481385576685615),(407,97926681115942210632744964),(408,33854018585800178959499308),(409,38387453479846891496267846),(411,224854020571180),(412,47833655091220),(413,125908779966665),(414,7932928714642998607924),(416,113811265781896),(418,70125741290954312685518983),(419,59380540940356),(420,218257957208073),(426,14631444681),(430,76775645023141755612676297),(432,139103590523081),(435,132504909906056),(440,712789),(445,14757823148216879308818),(448,69826907660338),(451,4612194980716322824212),(452,4612190472718649008206),(456,35667591764660558150385714),(459,50583239688212),(460,314474553079813667132507897902),(461,4686036008454100631597),(463,118761551593620),(467,55530236723205),(469,20771581045707274954056086919127334982),(470,51682885550102),(473,16980476092),(481,178676478173188),(484,2555860942179922658159066190561298),(487,609136020643681736443536408710),(491,558497487125069900),(492,127008291610825),(493,14899912905),(494,563005483926495240),(495,6308945990),(496,522446697188892677),(497,391851654649405462),(498,4686035995257410584622),(499,9408924972660920205351),(505,572013783632502857),(506,7919591511),(519,8892393620049025999012),(520,14967038156),(523,14497276111),(524,1026937276695224361),(527,224307217989731),(531,522473088756654133),(533,56631157776391),(534,454917444139032612),(535,4280131069390273093677),(536,2535581003015998902780852609318953),(538,631423173033954123608812273836),(539,508967235126427693),(542,1062977070777794724),(544,42374213577181429352227435052864430230),(545,572013781216305193),(559,1071984270166769830),(561,8560262142083443753095),(574,531481385576570927),(579,508966136688746544),(582,980486898678163469707078221865),(586,37480832969669508069965868),(587,37480722248663321169739820),(592,463918595274367017),(594,56630687973449),(595,17114521801),(597,38085258954455229361668140),(599,51682885427238),(608,906210496653208166023113195598),(609,609133602644027140251121541158),(610,572025879736991852),(618,563012081197359145),(620,9408979020254428192974),(622,43985364615173),(628,4169450593401734242312),(631,17114734799),(632,14295867593),(633,1085498367651127501),(636,68725651234869),(637,68727664771132),(638,17114734807),(659,77077876437505318000713878),(660,9076843046387409870887),(675,30226466282644251840389124),(676,563017031415865413),(679,572013783363952695),(680,16980549684),(682,16443547700),(683,16443416628),(691,255033179546553311831286497284),(707,1148536116573970630),(708,21103786568223535939442643953273323524),(712,35665599322618872151064580),(719,68726725247036),(720,9408884439714182652111),(721,9408947495057036632279),(722,8449568153646620778548),(724,50583239565348),(725,46733271195701),(726,16175005897),(727,88255274563518880117227524),(729,572025877454987272),(733,69826371108926),(734,4280059002999605207060),(735,490925348289355796),(736,572025875709927444),(737,117659958689815),(739,1098997070630035590),(741,140203706269886),(744,213856219611140),(745,8523276326),(746,216057591799814),(747,218254266122244),(748,4612100396326377136148),(749,213858904293420),(750,222652312633348),(751,224851335888900),(752,4686022498755535306799),(753,8892375605649576943782),(754,531481387455406087),(756,3252517),(758,3350821),(759,3186983),(761,3252519),(762,140203236384958),(763,216057927548972),(764,213861052039244),(765,217707194990636),(766,216060075294796),(767,222105241501740),(768,14430150708),(771,274751466596843564),(773,1819484489450373164),(775,572019281996062758),(776,1098998720098902164),(777,119989577323913041765015622),(778,3318085),(781,3318087),(782,65289853238766847614820412),(783,68725584339004),(784,222657145061452),(785,217709342736460),(786,218259904036963),(787,3318097),(788,454910296507981865),(789,504452641725202508),(790,2072790),(791,454903698095988777),(792,8560271153680745021573),(794,563017027187785773),(797,17114587340),(798,287220224957064504800886964228),(800,33853944789827131569438764),(804,287220224957064504802296365062),(806,4612194980714644938793),(807,572025879736918076),(810,9002857885867223064628),(811,46733271146501),(812,40135731363845),(813,4686004479958308077606),(814,70125667467947571359662214),(815,70126220906306276448321669),(818,117661972742198),(819,572025880072142871),(839,14295408692),(848,16913301621),(855,572024230805119023),(856,69827377741879),(857,4612208498112274735177),(858,207990551248609640026606813188),(859,4353895510643671613462),(860,463922444504735766),(861,140203706269907),(862,119856700735628),(863,67624126308374),(864,8523595831),(865,51682885394454),(867,47832917008437),(868,37783433390990831190089736),(869,47834259308599),(870,7969952822025367101492),(871,531485236082286662),(873,33854018585810625662386222),(875,9002857885867558862900),(876,572025880072536158),(877,140204713033943),(878,30240126844950),(880,12685000756),(881,9002839868169843277876),(882,69827377872958),(883,30240126828564),(885,3320765255823988736044),(886,8412674679794329681972),(887,118761551192116),(888,39035414544391),(890,16980271292),(891,139104395829436),(892,1098981124422664244),(893,9334899241805431980100),(896,8523849751),(897,572019281996005438),(898,959367887646474292),(899,77077544414117043620905126),(900,1031425481684066356),(901,70126147096801535897665589),(902,74357940935341591244529842),(904,1148557009711169758),(905,27203967239142594794635270),(906,309515537338333352333466976260),(907,8449437548706731819060),(909,563005484866117705),(910,139104396025908),(911,8560320698775009263749),(912,531458844581601318),(914,508950742452011053),(915,9408942992007232037030),(917,16980336692),(918,69827377856604),(919,522471988305362964),(920,55615199843205515028537396),(921,125357748035653),(922,1085498367650955437),(923,140204578291884),(924,454914145604223049),(925,1067421839351775324),(927,40136872591401),(929,81919790981188),(930,76473819184913245789143092),(931,55616048501530842670792756),(933,31131979875570177766735876),(935,1040457421158686772),(936,68725651431484),(937,563000536661000252),(939,4280027468455894876180),(940,382843355278901268),(941,1031427681043161140),(942,46732801359908),(943,1139543212379906212),(944,4827785482278566801817606686490711),(945,69825297104947),(947,8560320698774203703348),(948,4353823453049633685526),(949,69825901289545),(950,26642407428),(951,563017031214735452),(952,140204712845502),(953,114361021866126),(954,125908578640005),(955,454903698095939622),(957,127005875298344),(958,127004800630824),(959,1108007568553975958),(961,554006531545792532),(962,972894630654926900),(963,9002984003701568995476),(965,1098997070630109236),(966,40135395975206),(967,9335137994714464559124),(968,495452589698629654),(969,572024230469492830),(970,12617883796),(971,1148536116573946006),(972,1040450275608510671),(974,972895730301067411),(976,1026930671908175892),(977,8449590689239293116622),(978,270245117720600596),(979,1031444175865422030),(981,38387490413869084560539692),(984,132505648423119),(985,1769687),(986,14698610903),(987,130300517253180),(988,9076870067985173766183),(989,563012082606833700),(990,8523251547150365376687),(991,2555860939762476901350322098241609),(993,896281203945783334),(994,69827377741886),(995,69827377684542),(997,16913170549),(998,463918595878494230),(999,14610226678178284904519),(1001,572025879736934494),(1004,1148536666665304214),(1005,8892371100950437871782),(1013,132502963454088),(1014,103365167186053),(1015,56631627399206),(1018,69824827285557),(1019,32989040254996),(1020,14647106647829904506884),(1021,279801652587471652243129090089),(1022,33854018585804027250196524),(1023,96766419599441),(1025,563009333827960868),(1026,3136320334185749331972),(1031,64875347238962),(1032,4685981958111746252841),(1034,37480722248671019093557292),(1035,522468140417458196),(1037,64875347238931),(1039,1753173),(1040,60480052543558),(1043,454910296977907753),(1045,69826907979835),(1048,37783285817029995511898167),(1049,563013731270230075),(1050,9408965508355497582782),(1051,4353940564784772931625),(1052,572024230804594735),(1055,504435047391412268),(1056,118209782145156),(1057,68726255427661),(1059,522476937315917860),(1060,4353895526039519092809),(1061,9408924972660920287408),(1064,51132458672198),(1065,1071983720276877513),(1066,56631627014151),(1069,43985364631593),(1071,563009333827764284),(1072,108312969494662),(1073,90714608631849),(1074,490943492714561614),(1075,4353895526038445301828),(1076,572022031244574779),(1077,64874877435942),(1082,8560329705973458854023),(1084,9408947493957323702462),(1087,454893802491289620),(1089,74357129233564152391712914),(1092,981902929958609095),(1099,28715308972093318854197292),(1101,1787975784867209222),(1103,563005485335814217),(1104,98531217821736868141146180),(1105,531481387455881295),(1107,563012082741321796),(1108,522468140014272531),(1109,722992045518114597826852093956),(1110,9999400968),(1111,609133602644441523650286469254),(1112,139105000104165),(1113,4612194980716322824252),(1114,454910296508121096),(1115,4353940564784773193801),(1116,382836208453361669),(1118,96766553817169),(1122,9076770979996407218326),(1124,224855966539780),(1125,292182262348916477983153790980),(1126,563012082607079492),(1127,161084493905996),(1128,14430101705),(1129,7969961830873688367239),(1130,64875347238965),(1133,16980402364),(1135,132506051076297),(1136,34088551882774),(1138,75566940623003356736667826),(1139,36876591371247083512586293),(1140,118761551634565),(1141,1974494),(1143,1148555360108077278),(1145,140203907473598),(1148,8523276341),(1150,9335137996365948010660),(1151,14497218655),(1152,563017579627978772),(1153,562982942461566996),(1155,8560329651539981877303),(1156,72846340893922941463986312),(1158,132506051084493),(1159,122060287877321),(1160,572025879736934462),(1161,125908377215124),(1165,1135039063399170237),(1167,8892375597402300121224),(1171,139102651064516),(1174,1148555360108077246),(1177,17114734811),(1178,67625804152854),(1180,970580657911900948314630455302),(1182,1842018980395655174),(1184,423386197889835030),(1186,8523538514),(1188,563000534513369133),(1189,131957436235919),(1195,604184865318429938479321612437),(1196,495452590436966473),(1197,1031441426750709908),(1198,16174981321),(1199,14430109897),(1200,954875284611965093),(1201,1139543212446818480),(1202,139102651064468),(1204,1745097),(1205,56630687899667),(1208,47832446959624),(1210,16980090932),(1212,132506051059913),(1213,54432000286740),(1214,10846928735012546469897),(1215,73752334255334215948738708),(1217,1148538315932745878),(1219,563017029335531597),(1220,17047142519),(1222,14362787959),(1223,62127776063527),(1226,8523726935),(1227,15089900570890291265540),(1228,1786065),(1229,124808865546388),(1231,30829305680793252013326340),(1232,4353895526038042361863),(1233,277332120254906584634660798468),(1235,17114521813),(1236,17047535735),(1237,69826371108911),(1238,418884249006489676),(1239,4686022498755535536207),(1240,35062833720445117183467541),(1246,963883583378350217),(1247,1148550411634647206),(1248,454892702644117512),(1249,391853303446970388),(1250,69827377897575),(1251,463901001410486280),(1252,56629010030633),(1253,46732801130504),(1255,222656809050118),(1256,37783101318059662709833774),(1257,463922444504588329),(1258,572013781216206870),(1259,47832715681845),(1261,3763527634444456624148),(1263,1148474535667376183),(1267,47833453936695),(1268,139102651064453),(1269,46733808074805),(1270,382846104058011670),(1271,522473088689348653),(1272,161082346160172),(1274,40135395975204),(1276,34156250045217882449068076),(1277,4612194981816908029993),(1278,69827377856572),(1280,224853684822022),(1283,563013729055580196),(1284,454910296508039221),(1285,572024230805094463),(1286,43985364615209),(1287,14899937481),(1288,283753167957860360),(1291,14295728261),(1293,463918595274473513),(1295,4612194981816908292169),(1296,62129789706317),(1299,4612235521361185718349),(1300,1747423596542001192),(1302,531481387455733807),(1304,47831507435527),(1307,9408924972109151125670),(1309,62129655373895),(1310,490917101146767368),(1311,572022030170824763),(1312,77077913371533560258347208),(1313,9408695262138332397718),(1314,252555787978608090124245843972),(1315,1783494178157273166),(1318,9003096605238333579460),(1319,13429734148748914294845),(1320,27203708975712865108738092),(1321,563013732343971891),(1323,8560329707622524969126),(1324,47833453944854),(1326,391847804814934023),(1329,531454995955236871),(1330,2576175538829833489089161882615852),(1332,4686022498755535159343),(1333,418877101442629640),(1334,69825901027369),(1337,572019282331172911),(1341,37480980458049306242957332),(1344,4686022498755535536175),(1345,572022031244574771),(1346,968375087236694163),(1348,139104261497021),(1349,125908377215123),(1351,77077839584549018143350918),(1353,37782363340203724858834988),(1355,17114530007),(1356,558479892791279653),(1357,14295408774),(1360,19275834390316237638534209163440996356),(1362,139105000005837),(1363,9408884439714383716527),(1365,69827377872990),(1367,1736791),(1369,522450546083667988),(1372,287232616705001498078764646404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c12181c913e1 0x86410f81610226 0xa0c3a786530266 0x14445a82e70cee) (w 0x28404f81170186 0x157c16c867301ce 0x19c433d82b10cc2 0x156435740e7859a)) (q (w 0x48e2a585bc822f 0x28f20a5c13314c5 0x11cc21c41598202 0x83a0b4c2990936) (w 0x6ac390417581fe 0x18f20bcc55f034e 0x4040828513106e 0xc2a0c8c1fb03fe))) (q (q (w 0x340b480611212 0xbb4298837f0e16 0xa742a9839d0eea 0xd5c165416988e6) (w 0x1e1400641958616 0x118a0cdc29d02d2 0x1b320cac19506be 0x66a0cfc7670a62)) (q (w 0x5a40cf829d032a 0x170a0b4c33b08e6 0x3f44e941958182 0xf340b4419b9392) (w 0x67e292887882d3 0x16620d5c7b70879 0x233c08841b18a72 0x1e74057800c83b3)))) (q (q (q (w 0x484108420d91a6 0x89601b813c8427 0x13ea118c36f0729 0x8ce3758a930afa) (w 0x8ee03680ad01e5 0x131c15184f30615 0xd3c272424388ce 0xa0c07f8756848f)) (q (w 0x99e05084390876 0xbfa14dc6191141 0x12cc2b085e1131e 0xfdc1ff8302854f) (w 0x20e40ce82fe858b 0xa1446742cb8ac2 0xe5c00d811106e6 0xa1605085a90726))) (q (q (w 0xa6a167c7430421 0x2a241d9429b8bfa 0x59a17cc6db0ee2 0x62421740a38146) (w 0xbac19488b482cf 0xbee2a8871085d7 0xe0217fc4070ade 0x18ac30943218aca)) (q (w 0xfe419943298c46 0x283a199c32b097a 0x1d6c32943438796 0x6443a589a086af) (w 0x144c0f081e3020a 0x6460ff81fb0a12 0x2e605c80c30ba1 0x8844e5802f027d))))) (q (q (q (q (w 0x16bc2f385ef0172 0x2a3c23040b98abe 0x101c078413f88ba 0x886166858683c7) (w 0x194a05cc1df0171 0x474329416f82de 0x147c29a820a823b 0x9460f582508417)) (q (w 0x1174158812d0ed1 0xf9a1adc0c708b6 0x279c10c835f8562 0x31c1ad819f04da) (w 0x21a21adc56d098e 0x144c4f74365847e 0xe0654c81730402 0x1e521c9c3cd11d1))) (q (q (w 0xf34176439d84c6 0x3b412e80e885db 0x2b4203823b11d6 0x15241a340e980da) (w 0x1aa2076c539091e 0x1ab435586a3114e 0xf1411384648477 0x15dc20284c905a6)) (q (w 0x262446a866e844f 0xc6618c822a8747 0x7b21d9c4790ca5 0x15bc2d141ed8aae) (w 0x2be05782a4876b 0x1e2a152c545140d 0x103411443b78aae 0x6fe2b181be8453)))) (q (q (q (w 0xaba022c4cb0089 0x14ec1cd42af803a 0xee62b486b68737 0x109a051c54b0145) (w 0x68416543bd89fe 0xe6625d83988597 0x1aca09fc56d027d 0x15b422043bf8a86)) (q (w 0xaf615e83328783 0x130a00ac09f0029 0x75432943338a0e 0x75e0eb865283ab) (w 0x194a08ac1150ca5 0x11ac32943e788ea 0xfe623b865287df 0x194a205c46f0ca5))) (q (q (w 0x76c329440d88e2 0x7460e8865283b7 0x194a0e7c1cf0ca5 0x18c329406980d2) (w 0x17602e865280c7 0x194a030c0610ca5 0x8dc329411b8236 0x50e0a18652846f)) (q (w 0x194a0a6c14d0ca5 0x47c32941198232 0x19e0338652823f 0x194a0a4c1490ca5) (w 0x55c0aa416b82d6 0x4a60ab812882ab 0x11fa11cc1570471 0x55c23d441382ae)))))) (q (q (q (q (q (w 0x1ae0ab806a8837 0x10fa029c09500a5 0x5520abc555023a 0xcc38a4155836e) (w 0x1ddc31789c1054a 0x192a0dbc059020e 0x1efc0938377132e 0x18aa093c96b056e)) (q (w 0x1ad40b042a587e6 0x14f445440118022 0x1b40ed87ea87e7 0xadc32c899e80db) (w 0x4c1004037806e 0x5aa009c09d01c2 0x109e0ed877b0816 0x2a82214c11902d5))) (q (q (w 0xc54149442f8a2a 0x215401789ca8527 0xc5615a8318805f 0x16042dd83ff14f5) (w 0x155c10843198a1a 0x273c45485dc8867 0x75c0e8817a8883 0x75e25a824683a3)) (q (w 0xe6041803900fd 0x31c36584470db9 0xdc4054407f8a22 0x72c24484868107) (w 0x176c31b860307da 0x38c0064247866e 0x1bc0a7815302f6 0x119407980ef0552)))) (q (q (q (w 0x154c2108095074a 0xc4342857501c2 0x94c34086630d0e 0x27f406485d7119a) (w 0x274415880130a92 0x1b0c1b785110dd6 0x25141fa83df0176 0x1fd41b8853f0182)) (q (w 0x1b6425c84b10fa6 0x15ec12781bf0bf6 0x54e2ac83fd1056 0x19f41d480250635) (w 0x54c4ca84b307db 0x114e05a88e082a7 0x197216cc2d90cf1 0x10840dd833f007a))) (q (q (w 0xb342b9885308d2 0xc401a80e0807b 0xd607180928063 0x24e168814d08bd) (w 0xfbc210811f0e3d 0x47e154878681c7 0x6ee13c8a83101d 0x1ee14c847300f5)) (q (w 0x1c5a14cc30f0c55 0x95455942a9823a 0x135425584e485a3 0x122442881b088ab) (w 0x295a22bca510363 0x225a22cc77b07de 0x16dc36786d9145a 0x15ec2b0841d0f56))))) (q (q (q (q (w 0xecc263809288b7 0x23f44b189608127 0x92429581d10872 0x153424c82031162) (w 0x114c1e2424987ce 0xf1606b80e70cc2 0x1e3c129828313d5 0x1252101c0a10406)) (q (w 0xe5c1b9886702ce 0x1e8420e8a090456 0x28410186770e66 0x19c426f853d0b26) (w 0xba403981268407 0xadc14f889f074e 0x1cd40d74127883a 0x1e5a0d7c4c71096))) (q (q (w 0xd6418543738d76 0xd8c25184f6872f 0xf3e10383ce874f 0x46608c849d081d) (w 0x103e278863b07b5 0xcf208ac1150dad 0x35611b814901aa 0x154411b82650229)) (q (w 0x5260378340822b 0xe42132c1810e49 0x2a9431d433d87aa 0x1e5a0bbc58502ee) (w 0xd0605a839506de 0x136436d833f0829 0x147c3884391880e 0x1204115867687ab)))) (q (q (q (w 0x5de2b782f902ee 0x22dc0ec42f98cf2 0x7ec2878513049e 0xefc32b861f03fe) (w 0x75c2cb897a83b3 0x11320ebc55b116e 0x67423e82e10e5e 0x2a4c4fc831109ca)) (q (w 0x75c14283e90b2e 0xefc16881d904ae 0x28417c867d143e 0x1d433c867b0ab6) (w 0xc2a0cec6710a7a 0xe4040807100ee 0x1741da81d99332 0xb6c07288ae850b))) (q (q (w 0xc24183858b0706 0xa1401342db8ade 0x136c19f807c85c3 0x94441a80eb1296) (w 0x73c370817b0e6e 0x101c02e82e103aa 0xd3c275407d804e 0xefc30f89f90466)) (q (w 0x8dc01382a881d7 0x28a4075423381aa 0x135c0cb40eb8bb6 0x15e4142883505b6) (w 0x122c0bd859b039e 0x1f437c80eb02fa 0x474203826f04ea 0x19dc11986610aaa))))))) (q (q (q (q (q (q (w 0x14f417f867d143e 0x5f6136867b0cf2 0x4e42cd848b01d5 0x203c10c86bf03ca) (w 0x5f42ad853d017e 0x287c33b82330cc2 0x19e433d82ff0cfa 0x12c4297883481d7)) (q (w 0x60403e84e70422 0x101c13a86070116 0xd5c3308555023a 0xbfc33e8a1f0cee) (w 0x9b4129867b0cf2 0x70a03ec0eb047e 0xb8c1ca408b83ae 0x181c04a88ad04ca))) (q (q (w 0x77428a81390422 0x2fc40782d50432 0x1f4129855b0a7a 0x4742aa83570cc2) (w 0xbfc33e8a1f0cee 0x19e433d80eb04a6 0x19cc338819d00ea 0x3ae0d3813c80fb)) (q (w 0x1f603e84fd00e9 0xaec066813b0771 0x1f6253807c819b 0x1d209cc37511cd) (w 0xa84015407d80fa 0xfa42cb83108057 0xa0c29982ce8277 0x4f62aa843d0876)))) (q (q (q (w 0xa0c0d5417d8902 0x94c0be41978ea6 0xcf451089ac82fb 0x118416b81f2833b) (w 0x4a021c04308ba 0x1d7405c801b0682 0x111421280e70142 0x2e633081df0a7a)) (q (w 0x1dc413683d50789 0x1ccc33b80a50cfa 0x101c338867b0172 0x35c03a807d0ada) (w 0x32052c07500fa 0x1f643188385008e 0xf2c1ec82cd0442 0x2942068075008f))) (q (q (w 0xd8c18540a580fa 0x23bc29581af0b42 0x102c03a82a3080e 0x29603e80a50173) (w 0x1c42023c40d008d 0x15b417d41ab880e 0x29433e81cf880e 0xbac2fc41f380fa)) (q (w 0x5c08785e70282 0x35e06b8660802f 0x2d41e0410f80fa 0x4b410d821f04da) (w 0x5ac0ee852f0a6a 0x664155801f0422 0x255c18f84ad031e 0x4742aa843b087e))))) (q (q (q (q (w 0x157c03e842107de 0x1eec0b38016803f 0xefc459871b070e 0x14f40f186770e66) (w 0x7c0238671008e 0x11c0e781f3021e 0x1d4052807d080e 0x52200bc07d0172)) (q (w 0xc2eb401f83aa 0x5c33940038be6 0x13940e287fe802f 0xc7c48d404789ce) (w 0x1f604d83f280eb 0x6440eb84310275 0x14f41688901049e 0x26c04585d88137))) (q (q (w 0x22e29e89ed017a 0x19f425381770ce1 0x22c1a186708137 0x5c203809b0142) (w 0x22e40f86790cf6 0x3204dc89b0c79 0xc2c072898305ae 0x20c2052c30b0b16)) (q (w 0x24f41c685fb083e 0x157c29e87f70136 0x189409c85d68137 0x26c12a85950bf6) (w 0x9d40d2409b8abe 0x157c0978179038e 0x13e42fd40b983be 0x1eea03ec07d0bae)))) (q (q (q (w 0x26c43f8107071e 0x157c0a580b900fa 0x1f60ef824b1172 0x216c39f834f0e25) (w 0x129c2a684188137 0x5c045856d0356 0x35c04540b98cfa 0x22c22280b900fa)) (q (w 0x1f640f867b002e 0x37c10f81e70359 0x1e3402a804f01ba 0x4d42ad853d138e) (w 0x2b43f682108117 0x7240ae808a8173 0x27e2045c1350a7a 0x143c12f8023130e))) (q (q (w 0x2fc07e826f01ee 0x4d42ad89c910d6 0x22e09a83330116 0x21ac096839d0e0d) (w 0x3760ee853303d6 0x6ca06fc1c51179 0x1c4c118406b80d6 0x26c15882b50f2e)) (q (w 0x3d407d80b70046 0x25401388ad005a 0x84a016c0590a7a 0x149a04dc55504c6) (w 0x19dc016809b04fa 0x19843388a1f03d2 0xf2c33e84070cf2 0xb603e8391002e)))))) (q (q (q (q (q (w 0x198406980e91081 0x2a5c016807d0ade 0x13441698372805b 0x35c016409b880e) (w 0xf64114830a805b 0x19e205bc3cb121e 0x101c2b7867d0116 0x22e1c88017005a)) (q (w 0x292047c027011d 0x26e203809b0316 0xb5c05a820b0f2d 0x2961048027115a) (w 0x4b406e817502bd 0x98c0a88707004e 0x9e2aa842104ba 0x1c1c0ec81eb0e19))) (q (q (w 0x26c0e2812d0076 0x48409289f502be 0x9c052808f01fe 0xa2433b84210aaa) (w 0x19f433880e700b2 0x157c10a856f0472 0x22c0e78017005a 0x22c20380b700fa)) (q (w 0x494032802a802f 0x207c00b867a804f 0x13a422a40178ce6 0x26fc02581548057) (w 0x13ec0c48598805b 0x5c27e86748077 0x954419404b86e2 0x12e025867280fb)))) (q (q (q (w 0x17602e80630019 0x12a031c4490339 0x2524375408b934e 0x154c08f408f935a) (w 0x29651f85aa8137 0x96a05bc36502e5 0x26ac37540dd8202 0x37410040e58f56)) (q (w 0xfbc21d40dd83fe 0x1ed43d8830a81cf 0x95c3d240e9921a 0x100420287a681ef) (w 0x47e14584dc821f 0x1af2090c4bb14c9 0x20fc0b041398016 0xf2c0dc80868283))) (q (q (w 0x5bc430891e810f 0x5261d9800d00ce 0x3a61e3810f01d1 0x1ed44b18889055d) (w 0xb3432f414b8796 0x4c4165816082a3 0x30e06182c082ab 0x1a2c34a86290d45)) (q (w 0x5be37882c282bb 0x139427681a1048d 0xeb417a80e082eb 0x10842a980e682ef) (w 0x1dec1f7845c81cf 0x126c19241798842 0x14c44bf899a8313 0x1dec51b872708ba))))) (q (q (q (q (w 0x62e1d98571098e 0x1bc3b9803900f1 0x7d4135818d0073 0x184006407981e6) (w 0x7e42cf406180ce 0x14ac47e40679006 0x69c227418d9162 0x133439a827c8333)) (q (w 0x118c16e419d91e6 0x60421b41a585ee 0x6b62ba81788357 0x6ce15d805105d1) (w 0x16041f0876d0919 0x16e43b1882b0972 0x14fc07c80fb0b76 0x284453441b98ab2))) (q (q (w 0xc6c35341c5838e 0x68c01b8a58839f 0x31c36380970dba 0xd3c42d403793b6) (w 0x93c22b41a38566 0x24d451688b706ee 0x31c363807f0d96 0x19fa0ecc2b70aba)) (q (w 0x35c33c41dd91f2 0x77633a81dd01af 0x2d40f1c2b11189 0x25414180e10e7e) (w 0x1641e38965124e 0xf1c3d941e78ae6 0x7d616c867483e7 0xa0c28c81e30e7d)))) (q (q (q (w 0x78e1be839f0742 0x61e0bf818703f5 0x78422582250899 0x14fc05b81ff0a26) (w 0x183412d40b78ab6 0x143c2c081650c42 0xa9c08b834f06a2 0x23e425980b702e2)) (q (w 0x84e0a1822c8417 0x82c0c3c1ab030d 0x7cc33941ab8966 0x19d40d580a103e7) (w 0x8ea0d5c67f03ba 0xe7c1d082830aa6 0x28434a83c706fa 0x271433f420b812a))) (q (q (w 0x11420d5c1dd0356 0x61a10dc2bb026e 0x259433941878966 0x2bc42042218cea) (w 0x15dc20b81e3079e 0x2541e389650cda 0x19d44f680e10ce6 0xb7c22284430372)) (q (w 0x6ac0ee867f00b2 0x43e087877e815f 0x70c37581c70275 0x1a541df81d70046) (w 0x2f41d18577021e 0x2d407c80fb01ea 0x3dc16880e10322 0x271434e86a30416)))))))) (q (q (q (q (q (q (q (w 0x164057859313f6 0x774222853f0356 0x2be04586748047 0x8a035c13900d5) (w 0x54c33f4023815e 0x144414f40b585be 0x76406087cd01c2 0x2d605a8022817b)) (q (w 0x151c31187f905cd 0xdc429f86c901eb 0xacc1a782e881ef 0x43e1b883dd135a) (w 0x15fc1a884890055 0x1641b880f701ea 0x15741fa802b8346 0xa3207ac097013a))) (q (q (w 0x200c37580f787a6 0x4e60db83dd04aa 0x88c44f83ab00cd 0x157429f841d0906) (w 0xcba09dc2b706e2 0xa433e41918786 0x8c05a80170357 0x10d40ea8428836f)) (q (w 0x26f4005802106fe 0x116409f8aa709a2 0x154c07183ef02f2 0x2e3bd856d0842) (w 0x8629f8a5303fd 0x3bc0f8808d1485 0x11a046ca9b001a 0x12c4269817b00de)))) (q (q (q (w 0xbcc11a85cf03de 0x37c27340ef8ada 0x67c13040df89ca 0x12402080df0962) (w 0x10650b808d01de 0xd3425581a109d9 0x1bc00f8039008e 0x10413e827f03aa)) (q (w 0xa3402683f107f6 0x8412980c101c2 0x19dc241810b021a 0x19e4330877b0016) (w 0xb7c29f82d113b6 0x16c4011855d0752 0x7e0db80b5002e 0x5d201bc0370cc1))) (q (q (w 0xd241fd862306a2 0xfd4060810f051a 0x120c085820500ce 0x2741b8855d0cee) (w 0xea400b800b012e 0x7c01b867905be 0x2e0db8023016a 0x26038800900d5)) (q (w 0xebc28b88c9083d 0xac2be83770592 0x27d44e081f903ee 0x27402c855d0a7e) (w 0x3d419c4017812e 0x41c2418138803f 0x7240e3801f0c9a 0xce404e8097002e))))) (q (q (q (q (w 0x157400580590346 0x6dc01180b50b62 0x12d40d889ac8017 0x1e4449a82c90ea2) (w 0xdc429f86b90f9a 0x36c0c84017856e 0x6c412a808e803f 0x14541bb84b5096e)) (q (w 0x1f343c88935002e 0x7a00bc2b706e2 0x5c05e809d0276 0x6dc01182b706e2) (w 0x1d62005c67b0016 0x38200bc28b020a 0xc642db40238e02 0x27a442082688057))) (q (q (w 0x205c37540378aee 0xb1455584b90242 0xe629f82d1066e 0x1ccc33b83bd0df5) (w 0x27ac129853f0ce6 0x924020c6730e66 0xb6433e800b05be 0x22c34b40478cea)) (q (w 0x22c34d40498d52 0xfb402340678d5a 0x4b415887da808f 0x3fc141815f0e7e) (w 0x153424c875f149a 0x79c020806b80b2 0x2c33c867505be 0xc5c0054041808e)))) (q (q (q (w 0x1d8c06e408d8d36 0x3e407d8609014a 0x28400b853f0eda 0x23434989ed0ab2) (w 0x57200bc0470082 0xb7c045806b03ce 0x5c02480670cea 0x51a00bc0470016)) (q (w 0xfb400b40418cb2 0x95c24889fc802f 0x12647c8660808f 0x1bc02184210255) (w 0x1b43f584270102 0x15dc026836d03b6 0x102c10a877d0bc6 0x19e07c86668087))) (q (q (w 0xb6433980431396 0x5c00586750cf2 0x19ca021c0490ab2 0xc5c02c80230142) (w 0x10c00b800b0cea 0x3041fe80408087 0x814432807c8083 0x10402140498a7e)) (q (w 0x19fa020c00b09be 0x1ae0208043815e 0xc2c159830d1195 0x3c41f88409075a) (w 0x196433f86790546 0x2c26f83f50182 0x1f6035855d0082 0x3241ef830d0f9d)))))) (q (q (q (q (q (w 0x23ac27783f10616 0x2361fa86a91266 0x13bc185807100f1 0x23433f82a306da) (w 0x30432c80e1012a 0x10400b85930016 0x1ac03e80590aba 0x156c16f8202802f)) (q (w 0x1ae18b86728083 0x2c33a867d0082 0x9ec3724041802e 0xcac1a94071897e) (w 0x177415d81b3036a 0x1e603885ff0c4e 0x20ac16483ff0091 0xe5a024c53f04aa))) (q (q (w 0xf4422d407d86c6 0x1dc20e889f0616 0xd9c040800d0222 0xdb40368085049a) (w 0x15c2f4834903b6 0x1c401185fb009a 0x1b629f82d10b82 0x12433b804700f1)) (q (w 0xf1c1be83a10aa6 0x28404e80970ce6 0x137c33a806d012a 0x10400b855b0016) (w 0x11e18b86948083 0xcba020c0410085 0x12630a85dd0576 0xcba036c1ab0ce5)))) (q (q (q (w 0x17ac2e8861500a2 0xcc07540778bce 0x14544ac844f0f9a 0x14fc08882010a26) (w 0x1b2019c2b70ab6 0x6142b3406d86e2 0x31c37389030cb2 0x1e629f82d112d6)) (q (w 0x144c4ac80eb089d 0x6c0fd820104ae 0x156c000805705ce 0x629f82d1056e) (w 0x6e12b85bf0041 0x49c00080770066 0xadc29f82d100f2 0x137c036896b06e2))) (q (q (w 0x21241e440018ed6 0x1ae43c8832d06ee 0x31c363807f0d96 0x864b582b70ab6) (w 0xddc19a81990791 0x1ae43e687910a22 0xce4b582b70ab6 0x31400f85d51271)) (q (w 0x404e80210066 0xadc2ad84df0ed6 0x5c005804106e2 0x7e0bf81728003) (w 0x86080817f13e9 0x156c0b980fb147d 0x59428985e48083 0x1042ad853f0c92))))) (q (q (q (q (w 0x164070802102aa 0x5c02180590046 0x1d2c0a040218002 0x16d41bd85168083) (w 0x7340b08449088e 0xaec2ea80050c0a 0x784050855b0a7e 0x25c0aa80410b06)) (q (w 0x122002c059013a 0x1643a585ff0eee 0x10604b809d0142 0xffc42d82990e7d) (w 0x156c415800507ee 0x1640aa804109be 0x112450585b6800b 0x7f430b850f065e))) (q (q (w 0x57c42381811402 0x4040ac89f505e2 0x2842ad853f000a 0x11a002c059013a) (w 0x1405086750116 0x400b800b0042 0xc3c26f82a4800b 0xadc42d80731436)) (q (w 0x8406080328043 0x5c000800509be 0x67401640018016 0x290423383590bea) (w 0x125c0e584e6800b 0x21a2005c5f70c0a 0xe14030401784e6 0xd5400783bb05fa)))) (q (q (q (w 0x10342b983cb07b2 0x19d4338800f859a 0x32010c0010cf2 0x1a42016c0e31516) (w 0xb2019c689003a 0xb6206842110ea 0x1060498a9b0315 0x257a023c0010ce1)) (q (w 0x11c33c83d906aa 0x73c0128674808f 0x2da012c67d008e 0x702023c4b3030e) (w 0x14fc133852b0142 0x7433840498a9a 0x2c187818280e7 0x2e05084b3030e))) (q (q (w 0x1604451830f1029 0x1abc1538a730a16 0x61c2ad800b0596 0x14ac458400b8142) (w 0xecc2a6849904ce 0x19c429f867b0cee 0x1abc005878280ef 0x14fc03b804702e2)) (q (w 0x1fba005c0a10ab6 0xbe0508031005e 0x52a03bc53f1571 0x1dc1c0823d03a2) (w 0x14fc023867b0766 0x9ec01540478ce2 0x28c0178047097e 0x156c29f88f90016))))))) (q (q (q (q (q (q (w 0x18b403986730142 0x58c0f0801e8017 0x4141f0865702aa 0x7e050853f00aa) (w 0x48c4f586150525 0xae05081730bfe 0x14fc178842f0eb9 0x9ec32d402f8142)) (q (w 0x11e2ad84bf0262 0x19dc23984990091 0x9cc2db84b30cf6 0x40401581e10b06) (w 0x156c0238671005e 0x18b40398673003e 0x7841c0401f8016 0x7c083815b03f6))) (q (q (w 0x18b403986730142 0x10c005853f008e 0x1a52005c62d0752 0x7e045868b003a) (w 0x19f401280010015 0x1a0c045868a8017 0xae0258694804b 0xbe29f86c30025)) (q (w 0x3e33c800f0ce9 0x289c12782910f25 0x15ec29f84b31222 0x12603380e0808f) (w 0x19e33a801d0ce5 0xac43ac87ef0221 0x25f448f82fd0506 0xecc29f804d002a)))) (q (q (q (w 0x17cc02480a106d2 0xf2c16885fb0bd2 0x28400d867500e2 0x19ec33888f900ce) (w 0x14fc2ac8021008e 0x1a7200ac00b0002 0x540214021881e 0x19944ad8668802b)) (q (w 0x19e40d68676808f 0x2544668153008e 0xafc01885490982 0xc9c32585dd0dd6) (w 0x12c431a83370bfe 0x9cc13d83df005e 0x14541b7851106f2 0x1f1c1fe80d1132a))) (q (q (w 0xea429f857b128a 0xc62ae83f50182 0xe7c30e82831361 0x11e241853f012a) (w 0xdac1ed83f102ed 0x10340168677008e 0xac1e686790cc2 0x19da016c67106e2)) (q (w 0xf3404a80471226 0xbc215805a808f 0x3841ed83f10176 0x3042ae8671008e) (w 0x30401683710056 0x30452e402d8062 0x12652289da808f 0x25c407e80bb00b5))))) (q (q (q (q (w 0x28ec031404d8aba 0x93c2458949126a 0xdc402680970ace 0x9d4023804900fe) (w 0x1b1c4eb886b0026 0x30429f802d03be 0x104330402d8aba 0xdc433986790cfe)) (q (w 0xc2a020c6710cf6 0x25e40d28403052e 0xf340b4867f060a 0xea41b8867306d2) (w 0x10422286710cf6 0x10633d86710766 0x284015895d0ce1 0x21ac0098047009a))) (q (q (w 0x19ec02081df0d8e 0x15740608031005a 0x164c000853f002a 0x16b433d40138016) (w 0xfac22040158796 0x17fc01c8055009e 0xb4400a81170046 0x19d403380a10036)) (q (w 0x2c2bd80130a7e 0x27f200ac0010ce2 0x13041cc816f03f2 0x177432582bf1462) (w 0x17fc19b83270c36 0x9cc13d83df0496 0x265401786c306f2 0x25143e383fd07ea)))) (q (q (q (w 0x42bd85590182 0x2e00a80130016 0x25a401540138086 0x2c009867106e2) (w 0x1ec20840018002 0x2e1e580690686 0xd7401e8385058d 0x23ba009c3cb0ae6)) (q (w 0xcac1724015835e 0x102400a401b864e 0x1b4a00ac24306b2 0x50c140402d834e) (w 0xe145428035045e 0xfa017c57703e2 0xa741e68469063a 0xc600084210aaa))) (q (q (w 0x156401ac4b30375 0xb6401a867a8073 0xa402180e90abe 0x2ac006403d8cfa) (w 0x8dc06a82a90b4a 0xf4330800103d2 0x106316867c807b 0x8e40a2403d807a)) (q (w 0x19f401e80370002 0xde33e80290cea 0x63201ec0b30135 0x11e000811d07ce) (w 0xcec1e68355007d 0xfe000829d07f2 0xfbc0738075087d 0x47401b85930aaa)))))) (q (q (q (q (q (w 0x1ee410c40498002 0x4bc305404d87c6 0xcda027c219043a 0x1884027826f04ea) (w 0xcc34c404f8606 0x5a418b86828067 0xca2019c38b0066 0xffc1fb8449036a)) (q (w 0x157c35881bb0ba6 0x1094021867505b2 0xce01b80330716 0x19c201ec0010079) (w 0xfc344405582d2 0x1140bd405b80aa 0x1a3c219404583a2 0x7b4006804503d6))) (q (q (w 0x120413689fd04a6 0x39c0718119120e 0x47401b854f0cf2 0x19e2022c00107ce) (w 0x11433f801513be 0xcc33d805b07ce 0x43008674802b 0x29444d6803a808b)) (q (w 0x6c41968377096a 0xa543e68217126a 0x16e2af8539056e 0x63c0a6805d02d5) (w 0xc7c0f684ad048a 0xfbc073804902ae 0x47401b85930842 0x19e2024c00109be)))) (q (q (q (w 0x19c4024838b00b6 0x5401f8045018e 0x27543434015806e 0x30a00ec0bf003a) (w 0x144c2fb821f0c32 0x1144226848b064e 0x12cc1388277098a 0x157c34b81351222)) (q (w 0x7601b8033003a 0x94010838b003d 0x81c006401d803a 0x1e6401e87a30dde) (w 0x741be8573078e 0xc4341401f8002 0xdc01984df0b26 0x5400f8015003a))) (q (q (w 0x7941fb87fa803b 0x1ac4011881b0022 0x15ec0e28279101e 0x16cc1c580010abe) (w 0x16429c857b0d92 0x54019801d006e 0x152453540118086 0x1524506401d935a)) (q (w 0x1cb401d86410626 0x4200fc57b0a72 0x15433d402181a2 0xea4002867e804b) (w 0x128433c82df0cf6 0x840088015004a 0x1a1c20786a8800b 0x940188670804b))))) (q (q (q (q (w 0x137c01b85930336 0x5400280210022 0x7401d804e8043 0x762af85390d92) (w 0x143435f80fd075d 0xfd400e80258abe 0xdc02c81a30716 0x14010855f018e)) (q (w 0x244a002c0150022 0x1982008c0010d1e 0x1a3c1544005800a 0x19c200ac001046e) (w 0xdbc25240118022 0x19e450d8283074a 0x400385550d1e 0x1400a80450022))) (q (q (w 0x4600083b6800b 0x40cb817d0e59 0x150c39d813c802b 0x293c2ce401d8002) (w 0x401340218b32 0x17c032800c804f 0xce000820e8063 0x82201bc0010421)) (q (w 0x4347403d8002 0x1160008258807f 0x155a024c0010aa1 0x42aa404f8002) (w 0x17600081e880ab 0x49202fc00104b9 0x44ba40638002 0x19e00086e080cb)))) (q (q (q (w 0x1bb2034c0010dc5 0x437740738002 0x1de000870480eb 0x1c2203cc0010ca9) (w 0x438e407b8002 0x206000872a80ff 0x1d12042c0010e61 0x4089408d8002)) (q (w 0x24e0008746811f 0x14a04bc0010c0d 0x445540538002 0x1e00080068137) (w 0x29a04ec00107c9 0x405840a18002 0x29600080ac8147 0x5b2053c0010239))) (q (q (w 0x408d40ab8002 0x2be0008236815b 0x452058c0010551 0x421940b38002) (w 0x2de00080d4816b 0x32000c0010171 0x1433940b9814a 0xec1c482e48177)) (q (w 0x33404487130892 0x19c405f83f70ba6 0x12f440d857b0b72 0xee13c80bb0dca) (w 0xfa430f82530039 0x262401d867c803b 0x1400587cb0096 0xb42e9400b808e))))))))) (q (q (q (q (q (q (w 0x15ec2dc86e5066a 0x541f5800b04f2 0xf9c053857b003a 0x12c4c4867d0176) (w 0xea40218047000a 0x561f888de8017 0x4cc09783ff1345 0x1b0417780cb1036)) (q (w 0x29b405f82790ba6 0x2c1d486730086 0x2e002804b1312 0x12c06c80830ce9) (w 0x2e33d800b000a 0x7618083eb003d 0x23a005c00b0cc1 0x7e2f685df026e))) (q (q (w 0x190c18183e90041 0x27c04c801e8043 0xcd40f28588803f 0xfdc177881b0266) (w 0x174c360880f0376 0xb62b280bf04f2 0xe633c80390015 0x15940dd85290ba5)) (q (w 0xe421083ef0ae6 0xe453686788073 0x7240e385fe8077 0x19cc0168038808f) (w 0xec0098671000a 0x2e00584df0b62 0x2c40f80050151 0x14025867e8017)))) (q (q (q (w 0x2e330800b0027 0x17403d80a10019 0x2dc00580af0162 0xb605d881f0016) (w 0x15403180a5006d 0x21a01cc00b00ba 0x2c2bb83690312 0x8400f80228077)) (q (w 0x109402c85b3003a 0x762bd802d0a7a 0xec42080a5004d 0x19f400e86710016) (w 0x1c33c867b00fe 0xd84043401d8016 0x19401c88410aee 0x3ec381401f8016))) (q (q (w 0x8602c80e101f2 0x273c01b804710c5 0x19c410d8021012a 0x17402a8065003e) (w 0xb433c84b3002e 0x16c400580071352 0x19e200bc01d0cfa 0x5c0058007138a)) (q (w 0x2abc05d8675003a 0x2e2002c013000a 0xe6c37540078142 0x203c0f285131086) (w 0x69c36083f707fe 0x174c13c80bf0196 0x794081400b8ab2 0x29a425c83f70a26))))) (q (q (q (q (w 0x203c17785910d7e 0x2fc13c81bb0d82 0x4a2009c5590a7a 0x59c04b401780d2) (w 0x19da00ec2b90a92 0x3b4375401f800a 0xdf403a88828043 0x2343bd88e48047)) (q (w 0x341c280d3150a 0x2bc05b80b300f2 0x14024805d0aee 0x2b402f803c804f) (w 0x1c0a4800d03a2 0x34069802e801b 0xb341914007800e 0x361e5846d02a2))) (q (q (w 0xf5a00ac0150d81 0xffc1fb8739051e 0xc8436085130a2a 0x7c338806b005b) (w 0x843fe4015802a 0x69c28981e50736 0x174c19083ff07ee 0x156400f81bb0d62)) (q (w 0x7d433940218af6 0x560108014805f 0x19f43308065004d 0x1bdc468830a8043) (w 0x9e1e587b500ca 0x19e40de82270f79 0x8ac20284cf0696 0x1bd446d84810616)))) (q (q (q (w 0x2ac04086f7055a 0xac402e804900ca 0x1ccc413873f069a 0x19f433080270ce2) (w 0x54002801f0042 0x16c4003402783e6 0x1e1e580b7015e 0x47c14d841d0135)) (q (w 0x6c52385e90712 0x19c4399871b010a 0x9c42180af000e 0x19840f9801f0a76) (w 0x20aa003c005002a 0x210c1f4845b11fe 0xe62ac841d0736 0x20141dd81370f85))) (q (q (w 0x145c25e83f106de 0x25c12086e50f8a 0x1c401c859d013a 0x4241cd88430af6) (w 0x15dc2ac853b083a 0x3433c83cb0cc2 0x18aa006c66106d2 0x1ccc38d88270036)) (q (w 0x54003800d0ce2 0x7cc00f80271086 0x1e33d8675000a 0xff41fa882b01c9) (w 0xaf41cd80070ac6 0x7c2bd841d01da 0x6fc198400d800e 0xff44ca83df1056)))))) (q (q (q (q (q (w 0xe6a00ac0070ac6 0x344a280150a22 0x1a006c01f000e 0x64c094400780da) (w 0x13c0798001016a 0x1a000c005007e 0x14d40004007801a 0x5c019400180e6)) (q (w 0xd4003400d800a 0xb433840158cc2 0x5400f800f005e 0x82007c5590cc2) (w 0x183c0034015842a 0x19d400a800e802f 0x3c4088660801f 0xba00ac01f000e))) (q (q (w 0x7c00380150026 0x832009c661001e 0x19d43398221078e 0xbf43ce8030802b) (w 0xda00dc3cb06aa 0xc5407f809500ca 0x42400d8671085a 0x19f40248091002a)) (q (w 0x107433a857700ba 0x137c222841b0846 0x5c09b82b1000e 0x10744108005003e) (w 0x1c00780130966 0x1c26f80d7003e 0x3e33a8013042a 0x19dc330800b03e5)))) (q (q (q (w 0x35a005c005001e 0x12cc10a800709be 0x3c00f8483098a 0x2e33a800b000e) (w 0xdc400e400f80da 0x15ec54089af0a72 0x2c2b1800f0906 0xff41fa882b000e)) (q (w 0x158c003801f0c9e 0x84a003c00b001e 0x15c4057805d04fe 0x2bc02e80768017) (w 0xd142e3400b8016 0xbb430881a900c2 0x3e1e6804f007e 0xfc4257835f0759))) (q (q (w 0x4e063840b06b6 0x19c200ac0070cfd 0x1c0158015081e 0x277c0098678802f) (w 0x19d44c6867b0cc2 0x4e00b80150116 0x103414183470cf1 0x19dc01f800f073e)) (q (w 0x19c42418005079a 0xac33a86770356 0x1400a808b0026 0xb54022400f800e) (w 0x188c143885f02ce 0xa3400183fb0c12 0x120c29d805700a2 0x1dba001c3f5018e))))) (q (q (q (q (w 0xfd4001810f004a 0x19d4063867700b6 0x43a001c0050116 0xc0d5401b81ee) (w 0x263401586750cc2 0x4c00780150116 0x54015800b000e 0xe2c0254003800e)) (q (w 0x32001c0150006 0x2574355400b8a6a 0x19c420780070d16 0x2006c0070056) (w 0x19e2000c003000a 0x3e00186610942 0x53c0bd81d3074d 0x14ac2c683f10ec2))) (q (q (w 0xa8c49685cb0616 0x4e479805d098e 0x172c295826d0099 0xfc4263856d11de) (w 0x24185401d9282 0x101c2b780228013 0x23cc0044021878e 0x2600182a300fa)) (q (w 0x24136801d0cc1 0x38404a8021032a 0xb7c0108059032a 0x8433a8003001e) (w 0x1c00680150056 0x6ac09386788013 0x3e00280070cee 0x9f413f806f0145)))) (q (q (q (w 0x22c33a800f0026 0x2400a802b042a 0x2633d8007001a 0x1c01581ab0085) (w 0x3e0038042801b 0xfc1c9800b0021 0x13c3388239079a 0x2e003802b0006)) (q (w 0xfc00c801b0125 0x198411c80c71386 0x164007855d0a72 0xac00f84830016) (w 0x1c001800d0012 0x36060800e8017 0x19c33c82b1019d 0x14c00087cd0762))) (q (q (w 0x120c00680e10032 0x164027801f002a 0x5c26f82df0826 0xea4020855d0012) (w 0x3c01486a10016 0x1c00280030056 0x12c00a40018716 0x2)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h64 h76 h96 h110 h112 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3903 u8 8) u32 32) u96 96)
  have u78 := (R (R (R Z3946 u14 14) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1312 u28 28) u154 154),(R u112 Z2409 112),Z3525⟩,⟨(R (R u72 Z404 72) u80 80),(R (R Z1603 u79 79) u96 96),Z2753,Z4103⟩,⟨Z894,(R u37 Z1875 37),(R u57 Z2917 57),Z894⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),(R u57 Z3117 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1366 u28 28) u155 155),(R u121 Z2516 121),Z3663⟩,⟨(R u12 Z475 12),Z1754,Z2794,Z4146⟩,⟨Z927,(R u101 Z1938 101),(R u121 Z2934 121),Z927⟩,⟨(R u21 Z1133 21),(R Z2166 u110 110),(R (R Z3184 u64 64) u190 190),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1452 21),Z2592,Z3816⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1787 u33 33),(R Z2829 u53 53),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z962 u17 17),(R u101 Z1988 101),(R u57 Z2951 57),(R Z962 u17 17)⟩,⟨(R u85 Z1171 85),Z2220,Z3252,(R u85 Z1171 85)⟩⟩,⟨⟨Z177,(R u78 Z1536 78),Z2644,(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1819,Z2862,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u72 Z2050 72),(R u57 Z3010 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),(R u101 Z2317 101),Z3328,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1335,(R u112 Z2416 112),Z3601⟩,⟨(R u65 Z437 65),Z1726,Z2767,Z4110⟩,⟨Z899,(R u101 Z1895 101),(R u57 Z2922 57),Z899⟩,⟨(R u21 Z1085 21),(R Z2112 u97 97),(R u121 Z3138 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1384,(R (R Z2562 u52 52) u178 178),Z3670⟩,⟨(R u78 Z492 78),Z1758,Z2798,Z4153⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),(R u121 Z2938 121),(R Z932 u81 81)⟩,⟨(R u21 Z1143 21),Z2170,(R (R Z3207 u110 110) u128 128),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1482 85),Z2613,Z3823⟩,⟨(R u15 Z525 15),Z1797,Z2838,(R u15 Z525 15)⟩,⟨Z970,(R u101 Z2000 101),(R u57 Z2955 57),Z970⟩,⟨Z1195,Z2251,(R Z3260 u128 128),Z1195⟩⟩,⟨⟨(R u72 Z186 72),(R u78 Z1546 78),Z2676,Z4057⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),(R (R Z670 u69 69) u79 79)⟩,⟨Z1036,(R u112 Z2054 112),(R u57 Z3014 57),Z1036⟩,⟨(R u121 Z1265 121),Z2335,Z3491,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3632⟩,⟨(R u65 Z450 65),Z1732,Z2771,Z4120⟩,⟨(R Z906 u17 17),(R u37 Z1907 37),(R u57 Z2926 57),(R Z906 u17 17)⟩,⟨(R u85 Z1107 85),(R (R Z2138 u44 44) u170 170),(R Z3155 u117 117),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1391,Z2578,Z3742⟩,⟨(R u78 Z504 78),Z1765,Z2806,(R u78 Z504 78)⟩,⟨Z943,(R u37 Z1970 37),(R u121 Z2942 121),Z943⟩,⟨(R u85 Z1157 85),(R (R Z2194 u44 44) u171 171),Z3211,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1496,(R (R Z2619 u52 52) u179 179),Z3868⟩,⟨(R u15 Z531 15),Z1801,Z2849,(R u15 Z531 15)⟩,⟨Z981,Z2023,(R u121 Z2979 121),Z981⟩,⟨Z1215,Z2276,Z3317,Z1215⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1566,Z2683,(R (R Z4067 u32 32) u96 96)⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z1855,Z2901,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u21 Z1050 21),(R u57 Z2067 57),(R u121 Z3038 121),(R u21 Z1050 21)⟩,⟨(R u121 Z1277 121),Z2382,Z3500,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1362 u28 28) u155 155),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3644⟩,⟨(R u12 Z463 12),Z1750,Z2790,Z4129⟩,⟨Z922,(R u37 Z1913 37),(R u121 Z2930 121),Z922⟩,⟨(R u85 Z1111 85),Z2147,(R (R Z3179 u64 64) u190 190),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2588,Z3756⟩,⟨(R u12 Z515 12),Z1774,Z2814,(R u12 Z515 12)⟩,⟨Z954,(R Z1983 u167 167),(R u60 (R u57 Z2947 57) 60),Z954⟩,⟨(R u85 Z1167 85),Z2215,(R (R Z3234 u64 64) u191 191),(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z1521 u14 14) u32 32),Z2639,Z4042⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1813 u97 97),(R Z2853 u117 117),(R (R Z560 u76 76) u79 79)⟩,⟨Z990,(R u112 Z2045 112),(R u60 (R u57 Z3000 57) 60),Z990⟩,⟨(R u72 Z1224 72),(R u37 Z2287 37),Z3322,(R u72 Z1224 72)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u15 Z1572 15),Z2692,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u16 (R u15 Z730 15) 16),Z1866,(R Z2910 u128 128),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),Z3105,(R u85 Z1066 85)⟩,⟨Z1305,Z2399,Z3519,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1314 u28 28) u154 154),(R u112 Z2411 112),Z3545⟩,⟨(R (R u72 Z405 72) u80 80),Z1712,Z2764,Z4104⟩,⟨Z896,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2918 57),Z896⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),(R u57 Z3118 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1372,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3665⟩,⟨Z479,Z1755,Z2795,Z4147⟩,⟨Z928,(R u101 Z1941 101),(R u121 Z2935 121),Z928⟩,⟨(R u21 Z1140 21),Z2167,Z3193,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1458 21),Z2593,Z3817⟩,⟨(R u12 Z520 12),(R Z1788 u33 33),(R Z2830 u53 53),(R u12 Z520 12)⟩,⟨Z967,(R u101 Z1995 101),(R u57 Z2952 57),Z967⟩,⟨Z1180,Z2221,Z3257,Z1180⟩⟩,⟨⟨(R u72 Z179 72),(R u78 Z1543 78),Z2645,Z4053⟩,⟨(R u78 Z650 78),Z1831,Z2875,(R u78 Z650 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u112 Z2051 112),(R u57 Z3011 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),(R u101 Z2320 101),Z3351,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1336,Z2420,Z3602⟩,⟨(R u65 Z441 65),Z1727,Z2768,Z4113⟩,⟨Z901,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z901⟩,⟨(R u85 Z1103 85),Z2117,(R u121 Z3143 121),(R u85 Z1103 85)⟩⟩,⟨⟨Z87,Z1388,(R (R Z2563 u52 52) u178 178),Z3690⟩,⟨Z495,(R Z1760 u97 97),(R Z2802 u117 117),Z4164⟩,⟨(R Z934 u81 81),(R u37 Z1960 37),(R u121 Z2939 121),(R Z934 u81 81)⟩,⟨(R u21 Z1144 21),(R (R Z2191 u44 44) u171 171),(R (R Z3208 u110 110) u128 128),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),(R (R Z2615 u52 52) u179 179),Z3825⟩,⟨Z528,Z1798,Z2839,Z528⟩,⟨Z971,Z2009,(R u57 Z2956 57),Z971⟩,⟨(R (R Z1203 u8 8) u32 32),(R u112 Z2254 112),(R Z3261 u128 128),(R (R Z1203 u8 8) u32 32)⟩⟩,⟨⟨(R Z191 u76 76),(R Z1548 u96 96),Z2677,Z4058⟩,⟨(R u78 Z702 78),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u78 Z702 78)⟩,⟨Z1038,(R u112 (R u72 Z2055 72) 112),(R u57 Z3015 57),Z1038⟩,⟨(R u121 Z1268 121),Z2346,Z3495,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1340,(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3635⟩,⟨Z455,(R Z1735 u33 33),(R Z2776 u53 53),Z4122⟩,⟨(R Z908 u17 17),(R u37 Z1908 37),(R u57 Z2927 57),(R Z908 u17 17)⟩,⟨(R u85 Z1108 85),(R (R Z2140 u44 44) u170 170),Z3158,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1392,Z2580,Z3745⟩,⟨Z505,Z1770,Z2811,Z505⟩,⟨Z944,(R u37 Z1971 37),(R u121 Z2943 121),Z944⟩,⟨(R u85 Z1158 85),(R (R Z2195 u44 44) u171 171),Z3231,(R u85 Z1158 85)⟩⟩,⟨⟨Z151,Z1500,Z2626,(R (R Z4019 u32 32) u96 96)⟩,⟨Z554,Z1808,Z2850,Z554⟩,⟨Z982,(R (R Z2035 u8 8) u48 48),(R u121 Z2980 121),Z982⟩,⟨(R u72 Z1218 72),(R u37 Z2278 37),Z3318,(R u72 Z1218 72)⟩⟩,⟨⟨(R u78 Z291 78),(R u15 Z1569 15),Z2685,(R (R Z4068 u32 32) u96 96)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z1858,(R Z2906 u128 128),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),(R u121 Z3039 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1280 121),Z2394,Z3501,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1363 u28 28) u155 155),Z2488,Z3649⟩,⟨Z469,Z1751,Z2791,Z4131⟩,⟨Z923,(R u101 Z1932 101),(R u121 Z2931 121),Z923⟩,⟨(R u85 Z1112 85),Z2152,(R (R Z3180 u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2589,Z3769⟩,⟨(R u12 Z516 12),Z1775,Z2815,(R u12 Z516 12)⟩,⟨Z956,(R u101 Z1985 101),(R u60 (R u57 Z2948 57) 60),Z956⟩,⟨(R u85 Z1168 85),Z2217,(R (R Z3235 u64 64) u191 191),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z1524 u14 14) u32 32),Z2641,Z4043⟩,⟨(R u12 Z567 12),(R Z1814 u97 97),(R Z2855 u117 117),(R u12 Z567 12)⟩,⟨Z992,(R u112 (R u72 Z2046 72) 112),(R u60 (R u57 Z3001 57) 60),Z992⟩,⟨(R u72 Z1227 72),(R Z2299 u173 173),Z3323,(R u72 Z1227 72)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u15 Z1573 15),(R Z2695 u124 124),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u16 (R u15 Z731 15) 16),Z1868,(R Z2911 u128 128),(R u16 (R u15 Z731 15) 16)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2086 u33 33),(R u57 Z3106 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1309 u28 28) u154 154),(R u15 Z2400 15),Z3521,(R (R Z1309 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1325,(R u112 Z2413 112),Z3546⟩,⟨Z406,Z1723,Z2765,Z4106⟩,⟨Z897,(R u101 Z1889 101),(R u57 Z2919 57),Z897⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),(R u121 Z3132 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1373,Z2541,Z3666⟩,⟨(R Z484 u14 14),Z1756,Z2796,Z4150⟩,⟨Z929,(R Z1957 u110 110),(R u121 Z2936 121),Z929⟩,⟨(R u21 Z1141 21),(R Z2168 u110 110),(R (R Z3205 u110 110) u128 128),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1475 85),Z2594,Z3820⟩,⟨(R u12 Z521 12),(R Z1791 u33 33),(R Z2832 u53 53),(R u12 Z521 12)⟩,⟨Z968,(R u101 Z1996 101),(R u57 Z2953 57),Z968⟩,⟨Z1182,Z2222,(R Z3258 u128 128),Z1182⟩⟩,⟨⟨(R u72 Z180 72),Z1544,Z2646,Z4054⟩,⟨(R u78 Z651 78),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u78 Z651 78)⟩,⟨Z1026,(R u112 (R u72 Z2052 72) 112),(R u57 Z3012 57),Z1026⟩,⟨(R u57 Z1248 57),(R u101 Z2322 101),Z3417,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1337,Z2425,Z3603⟩,⟨(R u65 Z443 65),Z1728,Z2769,Z4114⟩,⟨Z903,Z1905,(R u57 Z2924 57),Z903⟩,⟨(R u85 Z1104 85),Z2124,(R u121 Z3144 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z88,Z1389,(R (R Z2565 u52 52) u178 178),Z3694⟩,⟨(R u78 Z502 78),(R Z1761 u97 97),(R Z2803 u117 117),Z4167⟩,⟨Z936,(R u37 Z1961 37),(R u121 Z2940 121),Z936⟩,⟨(R Z1154 u151 151),(R (R Z2192 u44 44) u171 171),(R Z3209 u110 110),(R Z1154 u151 151)⟩⟩,⟨⟨Z141,(R u85 Z1490 85),(R (R Z2616 u52 52) u179 179),Z3854⟩,⟨(R u15 Z529 15),Z1799,Z2840,(R u15 Z529 15)⟩,⟨Z972,Z2011,(R u121 Z2977 121),Z972⟩,⟨(R (R Z1206 u8 8) u32 32),(R u112 Z2260 112),(R Z3262 u128 128),(R (R Z1206 u8 8) u32 32)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z1553,Z2679,Z4063⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1845,(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1040,(R u112 (R u72 Z2057 72) 112),(R u121 Z3036 121),Z1040⟩,⟨(R u121 Z1271 121),(R (R Z2351 u14 14) u48 48),Z3496,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1341,(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3639⟩,⟨Z459,(R Z1737 u33 33),(R Z2777 u53 53),Z4123⟩,⟨Z920,(R u37 Z1910 37),(R u57 Z2928 57),Z920⟩,⟨(R u85 Z1109 85),(R (R Z2141 u44 44) u170 170),Z3168,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1393,Z2583,Z3746⟩,⟨Z512,Z1771,Z2812,Z512⟩,⟨Z945,(R u37 Z1972 37),(R u121 Z2944 121),Z945⟩,⟨(R u85 Z1159 85),Z2205,(R (R Z3232 u64 64) u191 191),(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1507,Z2627,Z4033⟩,⟨Z558,Z1810,Z2851,Z558⟩,⟨(R Z983 u81 81),(R u112 Z2042 112),(R u121 Z2981 121),(R Z983 u81 81)⟩,⟨(R u72 Z1220 72),(R u37 Z2281 37),Z3319,(R u72 Z1220 72)⟩⟩,⟨⟨(R u78 Z293 78),(R u15 Z1570 15),Z2686,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1859,(R Z2907 u128 128),(R u16 (R u15 Z725 15) 16)⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u121 Z3040 121),(R u85 Z1060 85)⟩,⟨Z1288,(R u15 Z2395 15),Z3505,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1364 u28 28) u155 155),(R u57 Z2490 57),Z3651⟩,⟨(R u12 Z473 12),Z1752,Z2792,Z4132⟩,⟨Z924,(R u101 Z1934 101),(R u121 Z2932 121),Z924⟩,⟨(R u21 Z1130 21),(R Z2164 u110 110),(R (R Z3181 u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1447,Z2590,Z3774⟩,⟨(R u15 (R u12 Z517 12) 15),Z1782,Z2823,(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z957 u17 17),(R u101 Z1986 101),(R u60 (R u57 Z2949 57) 60),(R Z957 u17 17)⟩,⟨(R u85 Z1169 85),Z2218,(R (R Z3236 u64 64) u191 191),(R u85 Z1169 85)⟩⟩,⟨⟨(R u72 Z173 72),(R u78 Z1532 78),Z2642,Z4046⟩,⟨(R u16 (R u12 Z570 12) 16),(R Z1817 u97 97),(R Z2856 u117 117),(R u16 (R u12 Z570 12) 16)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u112 Z2048 112),(R u60 (R u57 Z3002 57) 60),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1235,(R u101 Z2313 101),Z3325,Z1235⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z1592,(R Z2698 u124 124),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u16 (R u15 Z734 15) 16),Z1869,(R u57 Z2915 57),(R u16 (R u15 Z734 15) 16)⟩,⟨Z1076,(R u121 Z2093 121),(R u57 Z3111 57),Z1076⟩,⟨(R (R Z1310 u28 28) u154 154),(R u15 Z2401 15),Z3522,(R (R Z1310 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1328,(R u112 Z2414 112),Z3598⟩,⟨(R u65 Z434 65),Z1724,Z2766,Z4107⟩,⟨Z898,(R u101 Z1891 101),(R u57 Z2921 57),Z898⟩,⟨(R u21 Z1083 21),(R u121 Z2109 121),(R u121 Z3137 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1375,Z2551,Z3668⟩,⟨(R u78 Z491 78),Z1757,Z2797,Z4152⟩,⟨(R Z930 u81 81),Z1958,(R u121 Z2937 121),(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R Z2169 u110 110),(R Z3206 u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1481 85),Z2610,Z3821⟩,⟨(R u12 Z522 12),Z1796,Z2837,(R u12 Z522 12)⟩,⟨Z969,(R u101 Z1998 101),(R u57 Z2954 57),Z969⟩,⟨Z1189,(R u112 Z2250 112),(R Z3259 u128 128),Z1189⟩⟩,⟨⟨Z183,(R u78 Z1545 78),Z2674,Z4055⟩,⟨(R u78 Z654 78),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u78 Z654 78)⟩,⟨Z1030,(R u72 Z2053 72),(R u57 Z3013 57),Z1030⟩,⟨(R u57 Z1251 57),(R Z2325 u110 110),Z3488,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z35,Z1338,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3613⟩,⟨(R u65 Z447 65),Z1729,Z2770,Z4117⟩,⟨(R Z904 u17 17),(R u37 Z1906 37),(R u57 Z2925 57),(R Z904 u17 17)⟩,⟨(R u85 Z1106 85),Z2135,(R u121 Z3150 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1390,(R (R Z2567 u52 52) u178 178),Z3703⟩,⟨(R u78 Z503 78),(R Z1763 u97 97),(R Z2804 u117 117),(R u78 Z503 78)⟩,⟨Z941,(R u37 Z1969 37),(R u121 Z2941 121),Z941⟩,⟨(R u85 Z1156 85),(R (R Z2193 u44 44) u171 171),(R (R Z3210 u110 110) u128 128),(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1493 85),(R (R Z2618 u52 52) u179 179),Z3866⟩,⟨(R u15 Z530 15),Z1800,Z2842,(R u15 Z530 15)⟩,⟨Z980,Z2017,(R u121 Z2978 121),Z980⟩,⟨(R u72 Z1214 72),(R (R Z2273 u76 76) u124 124),Z3263,(R u72 Z1214 72)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u15 Z1565 15),Z2680,Z4064⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z1846,Z2888,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1041,Z2064,(R u121 Z3037 121),Z1041⟩,⟨(R u121 Z1274 121),(R (R Z2353 u14 14) u48 48),Z3498,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3641⟩,⟨(R u12 Z462 12),Z1749,(R Z2778 u53 53),Z4126⟩,⟨Z921,(R u37 Z1911 37),(R (R u57 Z2929 57) u185 185),Z921⟩,⟨(R u85 Z1110 85),(R (R Z2143 u44 44) u170 170),Z3178,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1422,Z2586,Z3749⟩,⟨(R u15 (R u12 Z513 12) 15),Z1773,Z2813,(R u15 (R u12 Z513 12) 15)⟩,⟨Z946,(R u37 Z1974 37),(R u121 Z2945 121),Z946⟩,⟨(R u85 Z1166 85),Z2214,(R (R Z3233 u64 64) u191 191),(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1518,Z2630,(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R Z559 u76 76) u79 79),Z1811,Z2852,(R (R Z559 u76 76) u79 79)⟩,⟨Z989,Z2043,(R u121 Z2982 121),Z989⟩,⟨Z1221,(R u37 Z2284 37),Z3321,Z1221⟩⟩,⟨⟨(R u72 Z333 72),Z1571,Z2689,(R (R Z4071 u32 32) u96 96)⟩,⟨(R u16 (R u15 Z727 15) 16),Z1865,(R Z2909 u128 128),(R u16 (R u15 Z727 15) 16)⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R u121 Z3041 121),(R u85 Z1062 85)⟩,⟨Z1296,(R u15 Z2398 15),Z3517,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1365 u28 28) u155 155),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3661⟩,⟨(R u12 Z474 12),Z1753,Z2793,Z4141⟩,⟨Z925,(R u101 Z1937 101),(R u121 Z2933 121),Z925⟩,⟨(R u21 Z1131 21),(R Z2165 u110 110),(R (R Z3182 u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2591,Z3810⟩,⟨(R u15 (R u12 Z518 12) 15),Z1785,Z2824,(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z959 u17 17),(R u101 Z1987 101),(R u60 (R u57 Z2950 57) 60),(R Z959 u17 17)⟩,⟨(R u85 Z1170 85),Z2219,Z3251,(R u85 Z1170 85)⟩⟩,⟨⟨(R u72 Z174 72),Z1533,Z2643,Z4049⟩,⟨(R u16 (R u12 Z576 12) 16),Z1818,Z2859,(R u16 (R u12 Z576 12) 16)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2049,(R u60 (R u57 Z3003 57) 60),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R u101 Z2316 101),Z3327,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z1597,(R Z2699 u124 124),(R (R Z4078 u32 32) u96 96)⟩,⟨Z883,Z1870,(R u57 Z2916 57),Z883⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),(R u57 Z3112 57),(R u21 Z1077 21)⟩,⟨(R (R Z1311 u28 28) u154 154),(R u15 Z2402 15),Z3524,(R (R Z1311 u28 28) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
