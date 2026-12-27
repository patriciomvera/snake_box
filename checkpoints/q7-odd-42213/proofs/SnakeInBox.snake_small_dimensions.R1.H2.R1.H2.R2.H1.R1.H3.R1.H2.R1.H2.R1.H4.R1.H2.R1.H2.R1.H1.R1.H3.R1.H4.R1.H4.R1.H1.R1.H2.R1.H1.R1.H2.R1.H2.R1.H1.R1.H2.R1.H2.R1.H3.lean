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
private def s2755658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (lf 11611185293) (lf 1679437) (lf 62129655382064)) (node (node (lf 110512261111941) (lf 125358687682646) (lf 110512261111941) (lf 110512261111941)) (lf 522450545680990228) (lf 8043744303020015894674) (lf 8523800631)) (node (lf 118209782145171) (lf 139100906021045) (lf 6376054863) (lf 3326217)) (node (lf 56628540137479) (lf 125908377247941) (lf 1049465172316979368) (lf 11275468840))) (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 7449747535) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 16913358972) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307581975) (lf 531476438915366934) (lf 17114833147)) (node (lf 778267) (lf 4228341815) (lf 15504023779) (lf 3260715)) (node (lf 8486285992611741450374) (lf 12027736550504854519879) (lf 13429734148748914294828) (lf 11275567144))) (node (node (node (lf 7231862348606289805445) (lf 14228652116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318524493969) (lf 62127843434569) (lf 2056419)) (node (lf 3556941843) (lf 9076653869361651826838) (lf 14564384969) (lf 139105067180221)) (node (lf 1351717) (lf 1144019871287689390) (lf 9003056068993060733092) (lf 3293509)) (node (lf 6789194545579406164104) (lf 8486466157489704943750) (lf 62129856897071) (lf 12080021539))) (node (node (node (lf 13355901063) (lf 17047249022) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 14027399313) (lf 7852564533)) (node (lf 1237015) (lf 16845873339) (lf 14698586269) (lf 1148555360443678942)) (node (lf 125905424130181) (lf 55530505183301) (lf 8781695141208057757862) (lf 3318163)) (node (lf 1925295) (lf 8560226109437932765320) (lf 131407143362735) (lf 15435874339)))) (node (node (node (node (lf 1161947396767268868) (lf 131952670539816) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906218125) (lf 5167947789) (lf 1085498367919587504)) (node (node (lf 900812293645844612) (lf 138552827412566) (lf 900812293645844612) (lf 900812293645844612)) (lf 103916265447573) (lf 63777379336212) (lf 17114783975)) (node (lf 1543675913) (lf 106115557073053) (lf 17114587355) (lf 3195173)) (node (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 1958123) (lf 1597584))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 7449862223) (lf 811059)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 531454995955236886) (lf 122610110881991) (lf 17114816699)) (node (lf 778255) (lf 69823216672815) (lf 55531981545509) (lf 3211569)) (node (lf 22542605918217) (lf 118211393167559) (lf 132507057823917) (lf 1597596))) (node (node (node (lf 2617434119) (lf 1925312) (lf 2617434119) (lf 2617434119)) (lf 106114751766697) (lf 14027448521) (lf 1859763)) (node (lf 5704425477) (lf 106115288719529) (lf 6376087635) (lf 69827243663455)) (node (lf 55528894308389) (lf 869299194305118384) (lf 56631493189671) (lf 3227975)) (node (lf 8560118009301034123400) (lf 44535120437257) (lf 69826438291503) (lf 1572899))) (node (node (node (lf 4899020807) (lf 126457259802696) (lf 4899020807) (lf 4899020807)) (lf 3691405331) (lf 5839167571) (lf 16980549813)) (node (lf 188423) (lf 16845856923) (lf 2072781) (lf 1148553160883421374)) (node (lf 125906229436549) (lf 55531042086981) (lf 132506789404901) (lf 3342701)) (node (lf 1417261) (lf 745549) (lf 8855513644349823500462) (lf 16107044899)))) (node (node (node (node (lf 1597573) (lf 12886376500) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1679557) (lf 1085497268139327664)) (node (node (lf 112710479126669) (lf 131956697071716) (lf 112710479126669) (lf 112710479126669)) (lf 6936804533563976614036) (lf 117112149942421) (lf 16577781943)) (node (lf 102814874558611) (lf 139100905971885) (lf 140202699612375) (lf 3326245)) (node (lf 100616656707719) (lf 47834058006599) (lf 68727060930661) (lf 15302000740))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 14966989007) (lf 2056437)) (node (lf 3025491222364862709779) (lf 101717107859607) (lf 9076798002144061571270) (lf 68727329366077)) (node (lf 303139) (lf 106115691405495) (lf 522473088689405988) (lf 3178813)) (node (lf 26391030824968) (lf 118210990497927) (lf 139104127590573) (lf 15302099044))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (lf 132504104607917) (lf 14027448465) (lf 1024117)) (node (lf 99516339626131) (lf 105565532881064) (lf 1794259) (lf 69826438225983)) (node (lf 88253503491431971867082756) (lf 106115624272048) (lf 531481387455791142) (lf 3195211)) (node (lf 483375) (lf 43985364615176) (lf 140203907735783) (lf 13422362659))) (node (node (node (lf 40134925950981) (lf 139651399532616) (lf 40134925950981) (lf 40134925950981)) (lf 12148170899) (lf 5839151123) (lf 1135041811574325428)) (node (lf 5838659591) (lf 68723570810925) (lf 16980287645) (lf 3195139)) (node (lf 1368103) (lf 11953940561512800755716) (lf 132506789404841) (lf 3309935)) (node (lf 4094009381) (lf 1794253) (lf 62129856946257) (lf 17046683683)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 15906480269) (lf 958515)) (node (node (lf 113811198713999) (lf 131956831289446) (lf 113811198713999) (lf 113811198713999)) (lf 9002857884217955877012) (lf 1761367) (lf 8389615707)) (node (lf 86322065875085) (lf 9298023808194401632412) (lf 14899937488) (lf 3309863)) (node (lf 127005875364007) (lf 47833655336967) (lf 68727060930605) (lf 16912613500))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 16040845519) (lf 2056439)) (node (lf 14161207443) (lf 7010591510958326464662) (lf 9076798002144061472918) (lf 68727664902204)) (node (lf 1351843) (lf 140200686117039) (lf 128108474179749) (lf 3277119)) (node (lf 97318121808009) (lf 127008023044231) (lf 9298226494919463764140) (lf 16912711804))) (node (node (node (lf 10134610055) (lf 15436636262) (lf 10134610055) (lf 10134610055)) (lf 132504104607889) (lf 16174948557) (lf 8389566565)) (node (lf 117110136283269) (lf 8254890043) (lf 16846119067) (lf 572024230268092478)) (node (lf 95119098552453) (lf 1728707) (lf 128108608413863) (lf 3342667)) (node (lf 1532077) (lf 128107668906183) (lf 140203907735727) (lf 14362001443))) (node (node (node (lf 110510650499207) (lf 15772319828) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 14295916691) (lf 974935)) (node (lf 3691175943) (lf 106115557187765) (lf 69825364451415) (lf 3293443)) (node (lf 56628540153895) (lf 112713432342661) (lf 128108474212521) (lf 3219847)) (node (lf 11879686309) (lf 1925327) (lf 62129789829200) (lf 12886278184))))) (node (node (node (node (node (lf 286725) (lf 125355600674856) (lf 286725) (lf 286725)) (lf 15906218149) (lf 5436448837) (lf 132507192107217)) (node (node (lf 110512261177481) (lf 126458199326806) (lf 110512261177481) (lf 110512261177481)) (lf 522446697188851732) (lf 1744981) (lf 7986798679)) (node (lf 118209782145159) (lf 106115557138605) (lf 8523604055) (lf 3244301)) (node (lf 88858040197222780681601030) (lf 125907840311429) (lf 1080992019110232232) (lf 12080775220))) (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 6375989319) (lf 1007699)) (node (node (lf 936845489248256140) (lf 17047576702) (lf 936845489248256140) (lf 936845489248256140)) (lf 279253416822489110) (lf 531472590289027094) (lf 16980599003)) (node (lf 516119) (lf 69823216705591) (lf 8634112179769926238370) (lf 3309867)) (node (lf 8486322024707295297670) (lf 12027664488512367419398) (lf 13429788191944442740780) (lf 12080873524))) (node (node (node (lf 1105927) (lf 14362869846) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 62127843418185) (lf 2056403)) (node (lf 5704425491) (lf 9076653868811560468630) (lf 14564368585) (lf 16980484285)) (node (lf 29140078370853) (lf 106115691421873) (lf 9003074083391570215076) (lf 3342661)) (node (lf 8560118009301034123428) (lf 1646665) (lf 69826572574799) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 116561655005256) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 132505178546321) (lf 7852433461)) (node (lf 188435) (lf 12819325083) (lf 1745101) (lf 1148555360443678910)) (node (lf 99517413499013) (lf 55531042054213) (lf 9076843046387410583718) (lf 3228003)) (node (lf 1532067) (lf 8560262138234951729288) (lf 140203773255855) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 138549740404776) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 147339658502148) (lf 139652339056726) (lf 147339658502148) (lf 147339658502148)) (lf 101716973625493) (lf 522464291522641940) (lf 17114783959)) (node (lf 188425) (lf 139101174472877) (lf 14967038159) (lf 3227941)) (node (lf 100617059377319) (lf 8412670170696942895236) (lf 1925347) (lf 13422952520))) (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 7449731087) (lf 679987)) (node (lf 1543675923) (lf 531458844581478422) (lf 119311441649815) (lf 16846119099)) (node (lf 778303) (lf 8523341879) (lf 59930162274341) (lf 3309873)) (node (lf 26391030841380) (lf 127007486189767) (lf 139104396091597) (lf 13423050824))) (node (node (node (lf 4764917767) (lf 16107700336) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 132505178595529) (lf 1728691)) (node (lf 5704687637) (lf 106115288703145) (lf 8255168603) (lf 69827243663423)) (node (lf 55528088969221) (lf 869299194305118384) (lf 61029808136231) (lf 3293511)) (node (lf 8560118009301034107016) (lf 43985364631620) (lf 13503521126143398363182) (lf 1573027))) (node (node (node (lf 40134925950983) (lf 15772221512) (lf 40134925950983) (lf 40134925950983)) (lf 92484965266054652776169490) (lf 6107603027) (lf 16443547861)) (node (lf 450583) (lf 9224227824150620029082) (lf 1679517) (lf 9408965512754617893054)) (node (lf 6641602578041397330052) (lf 46734412128261) (lf 128108608659657) (lf 3211631)) (node (lf 3288703013) (lf 181425459019852) (lf 9372026984762365821102) (lf 16107462768)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 15906480325) (lf 1007733)) (node (node (lf 112711552835717) (lf 138553766936676) (lf 112711552835717) (lf 112711552835717)) (lf 9002857885867424759972) (lf 14564368581) (lf 16577650871)) (node (lf 119857237680274) (lf 139100905971869) (lf 140202699579599) (lf 3162407)) (node (lf 127005875314855) (lf 56630151028807) (lf 62129722662989) (lf 15436218470))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 16040730831) (lf 2007267)) (node (lf 10134659219) (lf 105015642742935) (lf 8191327264458147414166) (lf 68727664967788)) (node (lf 319523) (lf 140200686117051) (lf 522476937181429796) (lf 3244349)) (node (lf 97318121824421) (lf 127007083520135) (lf 130307497500845) (lf 15436316774))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (lf 106114751733905) (lf 14027432137) (lf 958565)) (node (lf 117110136283283) (lf 1531963) (lf 2056411) (lf 572024230805094494)) (node (lf 88255274378863047984037892) (lf 106115490054320) (lf 531485236082032678) (lf 3244363)) (node (lf 1342104577880981538) (lf 119310502125765) (lf 132507192058063) (lf 13423108168))) (node (node (node (lf 4899282953) (lf 117661971955796) (lf 4899282953) (lf 4899282953)) (lf 12550856883) (lf 12470404365078758055954) (lf 2023543)) (node (lf 5838921751) (lf 1423171021246464044) (lf 16980222109) (lf 3227907)) (node (lf 30239724216359) (lf 11953940565911115702276) (lf 128108608430249) (lf 3342703)) (node (lf 7315234853) (lf 1925325) (lf 62129856946225) (lf 17046986878)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 1695823) (lf 1007735)) (node (node (lf 113261375774854) (lf 138553901154406) (lf 113261375774854) (lf 113261375774854)) (lf 9002857885867424645268) (lf 52232641470535) (lf 8389615675)) (node (lf 846763051944411276) (lf 9298010295745849426076) (lf 1859683) (lf 3162411)) (node (lf 127005338427527) (lf 56629748359175) (lf 62129722466349) (lf 17046831230))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 1369121227842879528) (lf 16040714383) (lf 2023651)) (node (lf 14161240211) (lf 9076653869361651925158) (lf 9076798001593970114710) (lf 563017031416119356)) (node (lf 1368227) (lf 140200551866551) (lf 9003074085041039229124) (lf 3350935)) (node (lf 128104984289445) (lf 7896134315035445444742) (lf 1957999) (lf 17046929534))) (node (node (node (lf 11208351879) (lf 1925315) (lf 11208351879) (lf 11208351879)) (lf 8855301943827497320616) (lf 14027432081) (lf 8389566549)) (node (lf 810733704834072708) (lf 4228341811) (lf 1794261) (lf 572022031244836926)) (node (lf 125905692598437) (lf 1859779) (lf 131407143297191) (lf 3178833)) (node (lf 1925293) (lf 128106595147913) (lf 132507191861423) (lf 14362632278))) (node (node (node (lf 110512261111943) (lf 131955623329876) (lf 110512261111943) (lf 110512261111943)) (lf 33538661720085) (lf 14698602707) (lf 974903)) (node (lf 5838659591) (lf 106115557187741) (lf 6376087639) (lf 3326211)) (node (lf 56627600613383) (lf 125908377215173) (lf 132506789159081) (lf 1278096)) (node (lf 12685025453) (lf 1794243) (lf 62129789829168) (lf 13087604776))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 12684992653) (lf 7315529805) (lf 132507192107185)) (node (node (lf 756683911430455428) (lf 15772336214) (lf 756683911430455428) (lf 756683911430455428)) (lf 522450545680875540) (lf 46734814781461) (lf 7986798647)) (node (lf 100065692762246) (lf 106115557138589) (lf 8523604047) (lf 3277077)) (node (lf 88859811120685952419553314) (lf 125908377182341) (lf 1080992018976014504) (lf 12214992950))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 11879702671) (lf 7449731143) (lf 1007667)) (node (node (lf 936845489248256136) (lf 138554572243056) (lf 936845489248256136) (lf 936845489248256136)) (lf 531458844581576742) (lf 531476438915268630) (lf 16980598971)) (node (lf 778263) (lf 8523341883) (lf 1876069) (lf 3326251)) (node (lf 1384489) (lf 12027736546106405347334) (lf 139104396091621) (lf 12215091254))) (node (node (node (lf 2617319431) (lf 15302393956) (lf 2617319431) (lf 2617319431)) (lf 106114751783057) (lf 1513254010252525640) (lf 2056371)) (node (lf 46732801122323) (lf 106115288719541) (lf 119311374647496) (lf 1139548161054703804)) (node (lf 55528357437477) (lf 106115691389105) (lf 9003074085041038983332) (lf 3162439)) (node (lf 8560081976655523119240) (lf 44535120453701) (lf 69826572574767) (lf 12214255651))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 16174948497) (lf 16980549861)) (node (lf 3691175955) (lf 16845889723) (lf 2072789) (lf 1148555360443547838)) (node (lf 125906229502117) (lf 46734143692805) (lf 9076870068535266164902) (lf 3309923)) (node (lf 1925307) (lf 8560262142083443769480) (lf 9372026984762366017742) (lf 1925155)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 1712333) (lf 1085498367919390896)) (node (node (lf 86321394720901) (lf 126459138850916) (lf 86321394720901) (lf 86321394720901)) (lf 103915996881045) (lf 63777379221524) (lf 17114783927)) (node (lf 172041) (lf 139101174472861) (lf 17114587351) (lf 3260709)) (node (lf 96218610196615) (lf 8412670172895966150788) (lf 2056427) (lf 14228258900))) (node (node (node (lf 9463472261) (lf 116560447045686) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 4058707078566841466894) (lf 4501537042519412064306)) (node (lf 3422740499) (lf 105015777091751) (lf 118211661586583) (lf 9372081034554964132026)) (node (lf 6375858199) (lf 8523341871) (lf 522476937181675588) (lf 3162419)) (node (lf 22542538801160) (lf 113812943986823) (lf 132507057627309) (lf 14228357204))) (node (node (node (lf 4765048839) (lf 16913006716) (lf 4765048839) (lf 4765048839)) (lf 132503030833321) (lf 114912858284177) (lf 9224480056518695862450)) (node (lf 46732801122309) (lf 101717040857256) (lf 549490837693284378) (lf 69827243532351)) (node (lf 55528894341157) (lf 106115624304824) (lf 531485236082262086) (lf 3342663)) (node (lf 385069) (lf 40136872591368) (lf 13503584177088541343790) (lf 1597475))) (node (node (node (lf 2751537157) (lf 131954818023496) (lf 2751537157) (lf 2751537157)) (lf 12282405043) (lf 5704933395) (lf 16443547829)) (node (lf 712727) (lf 1548349) (lf 2072733) (lf 3162371)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 128108608659625) (lf 3244399)) (node (lf 4094042157) (lf 1695949) (lf 9372022478413690945710) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 109963242962996) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 13758931085) (lf 958563)) (node (node (lf 918828892453707908) (lf 139653278580836) (lf 918828892453707908) (lf 918828892453707908)) (lf 9002857885867424759956) (lf 14295802005) (lf 2056315)) (node (lf 119859250954395) (lf 7084401006900703232156) (lf 1827033) (lf 3211559)) (node (lf 127004935774343) (lf 43435608825863) (lf 62129722662957) (lf 1925264))) (node (node (node (lf 10000375941) (lf 15772074038) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 14966972615) (lf 2007251)) (node (lf 14161191059) (lf 135802505322647) (lf 9076798002144061571222) (lf 563017031416119356)) (node (lf 417827) (lf 106115691372719) (lf 130307766132933) (lf 3277117)) (node (lf 128104984289447) (lf 127008023109831) (lf 8855504637150434525356) (lf 1925276))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 132504104607913) (lf 132505178579145) (lf 958549)) (node (lf 99516339626117) (lf 4228358203) (lf 1794203) (lf 572024230805094462)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 131407277777095) (lf 3260747)) (node (lf 1433773) (lf 110514274869385) (lf 132507192058031) (lf 14227767331))) (node (node (node (lf 9740205152082650513412) (lf 125358553464916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12282388627) (lf 14430150867) (lf 1040503)) (node (lf 5838659603) (lf 1423205656064114740) (lf 1135026967093543068) (lf 3252619)) (node (lf 56628003282983) (lf 117111747322053) (lf 132506789388489) (lf 3252619)) (node (lf 7315365933) (lf 1695939) (lf 62129856716849) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 5436465223) (lf 974931)) (node (node (lf 792713258540826760) (lf 139653412798566) (lf 792713258540826760) (lf 792713258540826760)) (lf 1499191) (lf 531476438915366982) (lf 8523833435)) (node (lf 221207) (lf 9298023808193998979228) (lf 6913040483) (lf 3195179)) (node (lf 127005875298439) (lf 56630687948871) (lf 68726792429645) (lf 1277987))) (node (node (node (lf 13221666949) (lf 1597632) (lf 13221666949) (lf 13221666949)) (lf 1369155862660497452) (lf 8781650092566125265038) (lf 2023635)) (node (lf 7748434236364146507923) (lf 9076653869361651925142) (lf 14564384981) (lf 68727262249020)) (node (lf 1466531) (lf 140200551833775) (lf 9003074085041039229092) (lf 3178821)) (node (lf 101716168319113) (lf 8486430125394151096454) (lf 69826572574823) (lf 11274616867))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (lf 8855234388183685070992) (lf 132505178579089) (lf 8389566517)) (node (lf 954848892909928580) (lf 4501284810151336230938) (lf 2072795) (lf 140204578824415)) (node (lf 99517145063557) (lf 1613893) (lf 9076870068535266394310) (lf 3211601)) (node (lf 1433763) (lf 8560262142083443769540) (lf 140203773452495) (lf 15301640227))) (node (node (node (lf 92918464454789) (lf 138552693194836) (lf 92918464454789) (lf 92918464454789)) (lf 270245118056103956) (lf 14430134419) (lf 8523800679)) (node (lf 5838921751) (lf 139101174472891) (lf 8523604059) (lf 3350935)) (node (lf 30239724199943) (lf 117111478853765) (lf 1080992019110461640) (lf 1179683)) (node (lf 15906250925) (lf 1925339) (lf 508967238280806448) (lf 109962437656616))))) (node (node (node (node (node (lf 286727) (lf 15771959336) (lf 286727) (lf 286727)) (lf 15906349229) (lf 7315497029) (lf 1085498367919587536)) (node (node (lf 900799099506311300) (lf 131955757547606) (lf 900799099506311300) (lf 900799099506311300)) (lf 103916265447589) (lf 63777379336260) (lf 7986667575)) (node (lf 117657878806662) (lf 139101174472885) (lf 14967070935) (lf 3178789)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 1941739) (lf 1573008))) (node (node (node (lf 2483200005) (lf 12886392886) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 5302181903) (lf 811091)) (node (node (lf 936845489248239752) (lf 139654083887216) (lf 936845489248239752) (lf 936845489248239752)) (lf 531458844581576726) (lf 119311441748167) (lf 17114816731)) (node (lf 516111) (lf 4228309039) (lf 59930162520101) (lf 3178801)) (node (lf 26940786663461) (lf 12027736550504854511622) (lf 132507057823949) (lf 1573020))) (node (node (node (lf 4764803079) (lf 15436611686) (lf 4764803079) (lf 4764803079)) (lf 132504104607919) (lf 1513271052884099148) (lf 1859795)) (node (lf 3556941829) (lf 101717107974313) (lf 1794139) (lf 2089087)) (node (lf 29139809902597) (lf 106115557171377) (lf 1892455) (lf 3211591)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 69826438291535) (lf 12215148598))) (node (node (node (lf 2751537159) (lf 125357748158536) (lf 2751537159) (lf 2751537159)) (lf 3959873587) (lf 1728595) (lf 16980549845)) (node (lf 5838659603) (lf 12550824091) (lf 1745053) (lf 1148555359906676926)) (node (lf 125905692565637) (lf 55530236715013) (lf 9076870067985174806694) (lf 3309933)) (node (lf 1053944579064430754) (lf 8560262142083443753096) (lf 9372026984762366017710) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 15906513101) (lf 1085498367650955440)) (node (node (lf 95118293082253) (lf 15772450916) (lf 95118293082253) (lf 95118293082253)) (lf 134702322458773) (lf 119311307530389) (lf 16577781975)) (node (lf 1476558856) (lf 103915996946589) (lf 17114587343) (lf 3309861)) (node (lf 127005338443943) (lf 1630279) (lf 1941613) (lf 14362476630))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 14027448519) (lf 2023669)) (node (lf 5570224147) (lf 105015777091735) (lf 122609976533143) (lf 2072701)) (node (lf 1335331) (lf 11732696719070832541742) (lf 522476937181675556) (lf 3227955)) (node (lf 26391030841352) (lf 127008023060679) (lf 139104127590605) (lf 14362574934))) (node (node (node (lf 2582715319200744800263) (lf 17047224446) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 106114751766673) (lf 16174948559) (lf 2007157)) (node (lf 10182981059645083369476) (lf 105565532897448) (lf 1827035) (lf 69826975227999)) (node (lf 55528894275589) (lf 106115624304816) (lf 531485236082262054) (lf 3162443)) (node (lf 483373) (lf 43985364631560) (lf 13503584176538181550126) (lf 1597603))) (node (node (node (lf 4899020805) (lf 138551887888456) (lf 4899020805) (lf 4899020805)) (lf 12550840499) (lf 6107619411) (lf 16443416757)) (node (lf 3691175943) (lf 68723570860085) (lf 14295867549) (lf 3187075)) (node (lf 8412526040113556504708) (lf 11953868503918762827780) (lf 132506789404873) (lf 3285391)) (node (lf 7315267629) (lf 1679555) (lf 1974385) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 116560312827956) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 1941709) (lf 958547)) (node (node (lf 113809185431687) (lf 15772467302) (lf 113809185431687) (lf 113809185431687)) (lf 9002839869819446395028) (lf 9002984002601856041108) (lf 8523849851)) (node (lf 119859250946194) (lf 9298023808194401697948) (lf 1777873) (lf 3227943)) (node (lf 100617059360903) (lf 56630687899719) (lf 68727060930637) (lf 16107307120))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 16040714439) (lf 2007219)) (node (lf 10403111059) (lf 135801968320663) (lf 9076770979996205891734) (lf 68727664967740)) (node (lf 811043) (lf 140200686117047) (lf 130307766132901) (lf 3309885)) (node (lf 101716705222821) (lf 127007486173319) (lf 9298240007368015970476) (lf 16107405424))) (node (node (node (lf 13355786375) (lf 15302418532) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 114912724066449) (lf 958517)) (node (lf 117110136348821) (lf 4094124083) (lf 14698569883) (lf 572024230804963390)) (node (lf 99517413531813) (lf 1630403) (lf 131407277777063) (lf 3293515)) (node (lf 1417379) (lf 128107132035271) (lf 140203907735759) (lf 14228414548))) (node (node (node (lf 92918464454791) (lf 126458065109076) (lf 92918464454791) (lf 92918464454791)) (lf 12550824083) (lf 14698586323) (lf 974951)) (node (lf 47832446984211) (lf 1423205656064114732) (lf 1826911) (lf 3260675)) (node (lf 30239321546759) (lf 125907840344261) (lf 132506789388457) (lf 3187075)) (node (lf 3984766962290204639244) (lf 1794255) (lf 62129722499121) (lf 100066832859176)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 4058562945784431820814) (lf 6376005711) (lf 974899)) (node (node (lf 936828446616682632) (lf 16108052592) (lf 936828446616682632) (lf 936828446616682632)) (lf 34638307680295) (lf 423386199232135190) (lf 8523833403)) (node (lf 516123) (lf 1564735) (lf 1594330349893869602) (lf 3244331)) (node (lf 6715398561535624495238) (lf 56630687883271) (lf 68726792429613) (lf 1335452))) (node (node (node (lf 13221798021) (lf 13423345736) (lf 13221798021) (lf 13221798021)) (lf 106114751783081) (lf 1712209) (lf 2023603)) (node (lf 1220629) (lf 9076626847213796245654) (lf 119311441764553) (lf 16980599021)) (node (lf 1859747) (lf 864796144299327662) (lf 8707908163813707907236) (lf 3227973)) (node (lf 128105521225897) (lf 8486466154191170060422) (lf 62129856897103) (lf 11275624488))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 16174948553) (lf 7852564565)) (node (lf 954862087049461892) (lf 12819341499) (lf 1794205) (lf 140204578824383)) (node (lf 125906229469349) (lf 46734412161093) (lf 9076870068535266394278) (lf 3277139)) (node (lf 1532079) (lf 7969930299079227113608) (lf 140203773452463) (lf 15302156388))) (node (node (node (lf 110510650499205) (lf 139652204838996) (lf 110510650499205) (lf 110510650499205)) (lf 522450545680990244) (lf 14698569875) (lf 8523800663)) (node (lf 47832446984199) (lf 103916399665309) (lf 69825364418639) (lf 3178761)) (node (lf 56628540203047) (lf 125907571875973) (lf 1080992019110461608) (lf 1335440)) (node (lf 12684992677) (lf 1053962173398220994) (lf 62129789599792) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb02455c3970939 0xa6a15cc2b90c7e 0xc3c148c2910c6e 0xaf2160c0d502c6) (w 0x1a5c36b48ad84da 0x22c6340832b115f 0x121a459c4690941 0x79a45ac6b30c46)) (q (w 0x1b5a45bc3330672 0x127a45cc61d0c46 0xe3224fc4a50c3a 0xa02252c66d0cde) (w 0x98433188bb8196 0x1a2c28984b0917b 0x154431482a8917f 0x230e1cb849e9183))) (q (q (w 0x14fe29f86330a89 0x74c19481730549 0x1bd4383871f02a6 0x2437686f30dde) (w 0x19242af45458d02 0x16f436a48c58c7e 0x18f432186e0918f 0x232e31282a69193)) (q (w 0x18ac25048cd8dae 0x98415348cf8c3e 0x1222469c0fd11a3 0x1a2c25a48d588d2) (w 0x236634b86b691af 0x236e34380fd0945 0x18f425c48dd88d2 0x142c1d484b38966)))) (q (q (q (w 0x3641be84968973 0x208c2d2881a91bf 0x14742a648e19042 0x23963bc875091c7) (w 0x2112473c6270a61 0x23a63fc883f0af2 0x1b4a475c3af096d 0x98414148ed8d2e)) (q (w 0x23c631186d291df 0x195424648f3893a 0x23d634b86d4891b 0x12ca47bc6a10d89) (w 0x1b5247cc50d0762 0x55c0f348fb8cea 0x23fe12481e691fb 0x1f5c43c88b710fd))) (q (q (w 0x240e32b88ee9203 0x85e10d82170549 0x9f210dc25506a5 0x1d5a13ec2850c32) (w 0x74c1f587230ec2 0x24160c882be850b 0x34c483c2710529 0x109c21588f29213)) (q (w 0x74c37e8724884f 0x1c9631a84b68857 0x122a479c68d0579 0xcdc1a6490b88d2) (w 0xf8c20583e4921b 0x24460fc81e6921f 0x244e0c986910ac9 0xae248ac3130529))))) (q (q (q (q (w 0xcec0f349178316 0x242e32a890a9233 0x181a48dc69d0dad 0x192c15f491d8b4a) (w 0x18ac245491f8c7a 0x1c8e39181d29243 0x722491c5bd0db5 0x17b2492c573032a)) (q (w 0x16f42a64927886e 0x22e425049298a3a 0x24b634982be9257 0x24be09d813d0f8e) (w 0x245613686691229 0x1502498c4d30c99 0x1aac326493386f6 0x24de3158280926b))) (q (q (w 0x172c1f588e50ed5 0x24e635086e091cb 0x1c7c49dc7750de5 0x80c2db493d8012) (w 0x72a49fc53b0a82 0x25062db81fd0406 0x250e180831103cd 0xfac004893b0ea5)) (q (w 0x23f647e82969277 0x1d4a4a2c26104fd 0x188429749478eea 0x252e2d7853a9293) (w 0xa924a6c5af0a79 0x524298494f84c2 0x1bee37e86fa92a3 0x14b237ec2710179)))) (q (q (q (w 0x255624389538c4e 0x241a4abc2730c99 0x5240d5490781a2 0x256e13981e692b3) (w 0x19324aec6970d65 0xcc41a6495f8d46 0x21141b1883e92c3 0x2596343849c92c7)) (q (w 0x259e4188591106d 0xffa4b2c46912c9 0x183c304842f0b5a 0x7f4303496986ae) (w 0x1a1c469496b8c1e 0x181c4b585b891a7 0x25be35481e692db 0x121a4b8c0f3093d))) (q (q (w 0x163c359497386c6 0x1bd4379800892eb 0x1bd632d86b68de7 0x25de11482210695) (w 0xa0c4bcc62b0911 0x183c20785b892f7 0x11ec49a497d8c12 0x25fe03983cc926b)) (q (w 0x260640a83631035 0x260e41883631055 0xaf24c2c4070d65 0x256e09d819912b6) (w 0xa4a4c3c0bf0919 0x9b440f498984da 0x26360c781e69317 0x74a477c0cb11dd)))))) (q (q (q (q (q (w 0x1894140493d927a 0x1c7e38f81d2931f 0x1aca4c8c6290549 0x14b24c9c4890c46) (w 0x1d4c1f549958c42 0x265e17c81e68ea7 0x266618782ff03cd 0x23f24cdc8490f4e)) (q (w 0x23f62c6864505c2 0x121c4cec6230d6d 0x26861b183ca933f 0x198c4d1c9210505) (w 0x269e0ff8294934b 0x26a633180cb0505 0x1e024d5c0cb0f45 0x16c429e49ad80e6))) (q (q (w 0x1a0407582aa935f 0x26ce31286d69363 0x1bb637786ed0011 0x1b8a377c32b1361) (w 0x38424f49b1866e 0x25be2c6896e936b 0x26de09881351351 0x5040a485411089)) (q (w 0x26ee35086e29373 0xa8e155861f0545 0x98415442ab863e 0x128c31582a8937b) (w 0x27061c28540937f 0x270e10382e10631 0x19644e2c5910d65 0x27260a481ac938f)))) (q (q (q (w 0x1ada4e5c08f0145 0x1cc4e449cd8c4a 0x11e413a864c939f 0x209c0c987f893a3) (w 0x275623a84b493a7 0xb9e17482e70c99 0xba62cc82f10d69 0xc724cbc303132d)) (q (w 0x122a18bc31703b2 0x104c29e431d8c46 0x18a429749d78a82 0x103c30449d98506) (w 0x8ac04d49db8c1e 0x277e03981ae93bb 0x278600c8015020d 0x278e1cb8503093d))) (q (q (w 0x279625186270a99 0xd441a68245132d 0xd4c12788b693cf 0x7e414949e9869a) (w 0x27ae0fe86c50c8a 0x15fa4f6c5bd0da5 0x13041ef83e308be 0x34005810693df)) (q (w 0x27ce2ef81e693e3 0xd3411381fb04b9 0xb7c18c49f586a2 0x27e628584b093ef) (w 0x27ee23d85070961 0x4044fec47d096d 0x143437249ff8d26 0x280e34983371403))))) (q (q (q (q (w 0x265a502c0730f15 0x79a503c3071142 0x150a504c2fb0612 0x197c2454a0b86ba) (w 0x283e4228963141b 0xa4a508c51d0a9d 0x284e0ec826f02da 0x28560308063057d)) (q (w 0x17aa50bc1410521 0x17241424a19886e 0x14842af4a1b8b8e 0x287e2de8a10943b) (w 0x22c2510c5bd0a9d 0x91c1a84a238a06 0xd4c19a8a08944b 0x28244b04a2786a2))) (q (q (w 0x289c128824703ce 0x28a6232878e92c3 0x1462515c58f0d89 0x1ad2516c44f0a16) (w 0xe3c2b34a2f8b22 0x14ca519c5bb1463 0x140c4544a358b22 0x8841a84a379112)) (q (w 0x265c12783529473 0x28ee4f38339116e 0xcc419a825103cd 0xaea51ec34d06a6) (w 0xe5c2a84a3f8332 0x2362521c51d1483 0xe3c2a848d98ca2 0x139427680dc948b)))) (q (q (q (w 0x79a523c00b0026 0x19d44574a498662 0xaea526c5031497 0x2752527c68d066e) (w 0xc414849d5897a 0x2fc50b4a51805e 0x11a4328848894a7 0x194432a887c94ab)) (q (w 0xacc02f819e94af 0x16943624a598452 0x248e33a892294b7 0x244252ec3970945) (w 0x15c2b149118446 0xa6c137891094bf 0x22ca14dc353052a 0x16f44764a618cf2))) (q (q (w 0x159c32086e294c7 0x19241494a658d12 0x1a3c2b34a678c66 0x15d422f860e94d3) (w 0x1bee37d800894d7 0x12ca536c6890abd 0x1a3c2b14a6f8a1a 0xd32538c5210ad2)) (q (w 0x265a539c2ed063e 0x293441d4a75848e 0xaea53bc31f116e 0xafa53cc3351472) (w 0xcd44cb4a7b833a 0x154a53ec35306a2 0xcf448c4a7f872e 0x19b40b482969233))))))) (q (q (q (q (q (q (w 0x2a0e11682ba9503 0x1a34350833d0dc6 0x22b411482be950b 0x1a940f38a8784da) (w 0x1a4451f4a898c72 0x2a2e34888ac947f 0xa5a546c3b307c9 0x143446b49a7934e)) (q (w 0x5c418f82b891af 0x2a462de85fa951f 0x1baa50bc2ed142d 0x1932549c31f0b76) (w 0x11940534a9585c2 0x2a6628e8550952f 0x22ba521c6831485 0x1a344564a9b8a06))) (q (q (w 0x2a144a14a9d866e 0x25bc3714a8584da 0x4c00580dc953f 0x169c1bb853a9543) (w 0xc2c17e81e69547 0x7540ef831a954b 0x2a9e32286e28637 0xf7a554c5210ab9)) (q (w 0x17644b74aab871e 0x1b92556c6e90dca 0x189434a82a7063e 0xfac4a3873e955f) (w 0x16442cb894786e2 0x29f453a8a3c9563 0xc0c128835294eb 0x2ace320854294fb)))) (q (q (q (w 0xa6c32285870d89 0xa6e183834d052a 0x1b9e37386390dd1 0x1ba643783631125) (w 0xde01b820102d9 0x296202dc05b13b9 0x4e401b42018276 0x1ab62c686ac806f)) (q (w 0x17922f6c5890bd9 0xd5c1e045e58b12 0x17a62c485e88783 0xef22f3c5890bcd) (w 0xd6c29143bd86ae 0xeee1ab83ba8a47 0xe32240c3590901 0xd54252438d86aa))) (q (q (w 0xe1e1aa8386894b 0xe2a1c4c3550711 0x130425c438b86aa 0x67e09d819e8973) (w 0x6820d1c13b0345 0xd5c1df41a18276 0x17ae2c485ea877f 0x16da2dac5870b69)) (q (w 0x161c2dc45b78b0e 0x5b609c816c8b73 0x5ba0b5c13902d5 0x1624493416f8272) (w 0x270e36089c2924f 0x24424eec2c51539 0x162450c49118272 0x60e09981829433))))) (q (q (q (q (w 0x6120c4c1330311 0x4cc0c341858266 0x9ae09a826a830f 0x54a0a8c13102a1) (w 0x4c40aa41538262 0x23e626088f882ab 0x23ba492c07b1249 0x19944a648ef8cc6)) (q (w 0x266e3e5899a929b 0x26ba499c66b1265 0x19ac4e049af8cca 0x296634188aa9383) (w 0x278a4a8c66112a1 0xc444f549e381da 0x256e348895a93d7 0x23f24b4c1db12d1))) (q (q (w 0x161c4a048fd8c62 0x284e0f18a129283 0x1aca213c4ff084d 0x186c5574a9d8cb6) (w 0x29de41a8a76955f 0x151252ec68314b9 0x1be400445458262 0x1bc637880088df3)) (q (w 0x74a004c6f70011 0x1c740e946f78e36 0x74e39081d28e37 0x9aa38ec72f04d5) (w 0x1d3c1f5426b8e5a 0x1cb63a883ea8e43 0xfaa397c75507d5 0x1d641f5474f8eae)))) (q (q (q (w 0x11ce3af847287d7 0x147a3a8c7630a3d 0x1ddc389451f8eca 0x1d163bb87448e27) (w 0x9aa37bc7770ded 0x1ddc390426b8eee 0x1c263bc87088e43 0x1c6a378c7790de1)) (q (w 0x1de4396471b8ef2 0x1c2e3ba870a8e5b 0x1cfa38bc7750e2d 0x1dd43a4473f8eea) (w 0x1c763ba871c8e93 0x1c323a8c7750ea1 0x1dbc004470d8ede 0x74e3b781d28013))) (q (q (w 0x1d02397c76f0e5d 0x1d843a547418ec2 0x1be63b086f88e97 0x1c423a7c7610e9d) (w 0x1cec38047118e76 0x1cee42d801c8e03 0x721fac3f50039 0xd5400e435986b2)) (q (w 0x1d563e6801c86ab 0x721abc3570039 0xfbc00e435b86b6 0xfee1fd801c87df) (w 0x723abc7fb0039 0x214400e475990ae 0x1d86429801c8ebf 0x723b1c83d0039)))))) (q (q (q (q (q (w 0x218400e476590be 0x1dd642e801c8edf 0x723bbc8550039 0x216400e47799052) (w 0x1fee409801c8f9b 0x723c4c7890039 0x6c1ff401d8f52 0x1ea63e783fe8037)) (q (w 0xffa008c01107fd 0x1f9c3d44017802e 0x1cee3f3873a87ff 0x1d52291c13f0a45) (w 0x4fc1ad4755825e 0x147e09b851e86b7 0x1d5a3a8c1370ea1 0x1f7c3ac47578f7e))) (q (q (w 0x1d7e3e9875e8eb3 0x1d8a3b0c7d70ec1 0x1fbc3b247638f96 0x1dbe3f9876e8ecb) (w 0x1dda3bac7eb0ee9 0x1f1c3bc47778fb6 0x1ea63f187cc8ef3 0x1e223e6c7c30ff5)) (q (w 0x1e7c00e477f8efe 0x1e2633489ea803b 0x287a3e7c95b0571 0x19fc21347fb8cfa) (w 0x204e3e38a76884f 0x2762414c6290505 0x98c49e483d8292 0xa040a3885184ca)))) (q (q (q (w 0xdec1f3485384fa 0xa9a42ac45f0aea 0x1964517485781fa 0x216e348856290b3) (w 0x1164303485d8326 0x143c00b485f8b4e 0x7e40b748618a12 0x6542b98925038e)) (q (w 0x256e19588d2924b 0x23ca4ecc2610501 0xe5c40e48f39232 0x8bc19f49eb902a) (w 0x287e35089390dca 0x127c23883990de5 0x13ec3a74a2f8942 0x16f440e4a778a02))) (q (q (w 0xd8c4384ab59042 0x57414b4ab7912a 0x194c32b881a9573 0xaec19d89109577) (w 0x15c446281c9038e 0xcee0c9868d0ba2 0x9fa462c1930abd 0x292255ec1490cc2)) (q (w 0xd4c1a68245049e 0x2afe19a83509493 0x2b065248aa5048a 0xa4a561c25f054d) (w 0x284c1378ac58076 0xd343c4822303ce 0x1aca14dc29b06a6 0x284e32c852f0c42))))) (q (q (q (q (w 0x2b1e236846b1275 0x189c14881410a61 0x197c2468487017e 0x2b2e49082809593) (w 0x24f60ba817b1279 0xa6a566c6a10dc9 0x79a14dc3070cd2 0x1bca567c24f048a)) (q (w 0x3ac1534ad181ca 0x16f40bc854e95a7 0x5e45084ad58a3a 0x16ec27b86e095af) (w 0x2b6e07588cc95b3 0x4c40d54add8656 0x22c0fb4adf8266 0x1d3c3b385a28117))) (q (q (w 0x2b8e2e183ea95c3 0x394572c269054d 0x2ba63458acc95cf 0x2622575c02b0919) (w 0x105c2da4aed858a 0x18ac15345b58d8a 0x2bc633b854c95df 0x1542382c0090e09)) (q (w 0x2bd628e8af382f2 0x22fa56ac68115a9 0x6c3b14af78752 0xf4257cc011002e) (w 0xaa257dc07306c6 0x5c3b74afd82ee 0x29a57fc8a30022 0xaf2580c08d00fe)))) (q (q (q (w 0xc9436b4b03858a 0x4dc29787dc960b 0x3bc5684b078262 0x2c26081876e95a3) (w 0x2162585c5910a59 0x1cc41794b0d8d2e 0xb6616c86f7161f 0x1aca588c721161d)) (q (w 0x1ada16cc6bd05b2 0x1a2c3754b138d36 0x237e33788de962b 0x2c5e2e081750a9d) (w 0x2c6610882130da9 0xb3a3aec72d0eb9 0x2c6e148829904da 0x2c7611e86f70e4d))) (q (q (w 0xa9258fc0290a65 0xebc2584b218646 0x99c5904b238d1e 0xdbc37d87429643) (w 0xb1414a4b258052 0xc0c5564b2784da 0x2ca616283370696 0x2552595c1ed0d79)) (q (w 0x1aca596c59d06d2 0x2cbe2ce8403132a 0x1542067c705019d 0x174444d47058096) (w 0x2cce28e852e9663 0x10a42a64b358ca6 0xc1c18287b8966f 0x19a41838b269673)))))))) (q (q (q (q (q (q (q (w 0x1c1602487049677 0x183a59ec31f0549 0x14742964b3f8ba2 0x2d0e03981ac9683) (w 0x262258fc14b163d 0x2d161628669060e 0xa425a3c01b0ef1 0x1b9a5a4c2c51672)) (q (w 0xebc2ae4b4b8ba2 0x2d3e2e8856f169b 0x2d4633b851d0e09 0xf3a54cc6771531) (w 0x7b435a4b5380e6 0x18b25abc59f16ab 0x265435a4b598a4e 0x2c0e1368b02932b))) (q (q (w 0x2d5a5adc03f06a9 0x12225abc59f1292 0x1d62057c0c3015e 0x2d76008801b002e) (w 0x6c2595c1ef1655 0x28425afc14b00da 0x1a4c5814b618cee 0x2d9606c876496c7)) (q (w 0x281a5b3c1410361 0x1592503c3070fde 0x2d6a5b4c68b0ba2 0x212457c4b5b8272) (w 0x20dc12c878495f3 0x2db63b685ca96d7 0x2dbe3cd8259114d 0xaa25b8c69f0da9)))) (q (q (q (w 0x6c1ab4b7381d6 0x100c20288b496eb 0x1d3c3b385a096ef 0x2de63b985ca8ecf) (w 0x12ea5bdc7490ea5 0x2dfe3758b7d8402 0x157a5c0c6990d6d 0x2b5a5c1c5d50332)) (q (w 0x9445564b858cf6 0x2ca634683371652 0x6c00880170eed 0x191c2ae4b87910a) (w 0x15bc1d785d10976 0x80432086ea9713 0x17445b48b890aba 0x12da5b4c3af0d1e))) (q (q (w 0x2e2634983b10206 0x121a5c5c1710359 0x186c36c4b8d88d6 0x22dc55646d98db6) (w 0x91c45b8a9e8db7 0xd9c1e64a9f84a2 0xc1406b8b26971f 0x5e40d64b918cde)) (q (w 0x2da62b78b689727 0x147456b84250aa1 0x2c8a56bc1790d0a 0xf925cac4bf08ea) (w 0x2e662b78b97875e 0xe225cdc08d0145 0x2e7e24b8b9d8822 0x1b125d0c00d01a6))))) (q (q (q (q (w 0x1840824ba38d4a 0x2bfa5d2c4b50962 0x25fa57fc8a30036 0x1a145794ba7871e) (w 0x2ea62e785fa95e7 0x2eae128824703cd 0x2eb62c686e11145 0x2ebe09e81390525)) (q (w 0xa5a5d6c5891759 0x1d1c1d34bb18c8a 0x2ed61c784ba9767 0xbb44cf4bb781c2) (w 0xc141484bb99592 0x2ef612c83529777 0x2efe3cf8305175d 0x2dd61d483b116e9))) (q (q (w 0x227c00d80170ee9 0x2f0e201852c9783 0xf9a5e2c0d306ad 0x11341f24bc786f2) (w 0x1574116819e9793 0x162c2914bcb8ac6 0xf9401983dc8a47 0x2f3e1c683dc979b)) (q (w 0x1af25e8c0d3092d 0x2b1414a4bd385da 0x2f560bc81aa958b 0x24e45ebc22f0bd1) (w 0x3841514bd995d2 0x35414c4bdb8966 0xde422b83de97bb 0x134c3564bdf80fe)))) (q (q (q (w 0xec408184b297c3 0x2f9623e835897c7 0x2f9e06b89990529 0xaa25f4c41b170d) (w 0x2fae0758133026a 0x14b25f6c393166d 0x2fbe32c83610b3a 0x2cb25f8c04d0745)) (q (w 0x6041544b2d8cb2 0x1c7c37c8ad117e7 0x10742a64bf58e46 0x1dac2e64bf78842) (w 0x2ee632c8bb897f3 0xb6052802d0145 0x5425fdc5110961 0x1a2c5a74bfd83e6))) (q (q (w 0xdb4064848c969f 0x2fd63428bf497ff 0x18421a84af0775 0x300605c8480895f) (w 0x1462601c0e10571 0x19f45314c058892 0xf0621a83c094c7 0x2ee2603c5910bf5)) (q (w 0x1a4453d4bb986c6 0x164432c899494f7 0x174454f499586c6 0xbb435b4c098d12) (w 0x30361b183cc9817 0x14fa607c0570779 0x15452f4c118b1e 0x304e2d3861094bf)))))) (q (q (q (q (q (w 0x153260ac58f0a59 0xd3260bc5bf0726 0x298260cca7d116e 0x14e40b64c1b81fa) (w 0x1cf41b84c1d807e 0x269c0b64c1f8dda 0x59429e4c21852e 0xd8c5644c238b52)) (q (w 0x309632f89729593 0x22ba613c5210a79 0x8bc5414c298cfe 0x30ae06887569507) (w 0x293a616c6831165 0x2a9e0cc85df154e 0x1222617c05f0341 0x170c3694c318196))) (q (q (w 0x39c07886fa9867 0x30d63a983eb145e 0x10b261bc1fd0695 0x19f44f64427884e) (w 0x27b632c8b0a885b 0x41a61cc70b0ea5 0x2a0c4b74c3b80b2 0x30f648c86e70dca)) (q (w 0x68261fc3311221 0x30fc4c44c418442 0x310e22f8610987f 0x122a622c0d51501) (w 0x3546154c4792a6 0x23ee34b88fa9857 0x1304624c45f0a31 0x313626484889897)))) (q (q (q (w 0x23d62dd831f11e9 0x86a627c0cb0915 0xb8c488421b8596 0xa9a171c353069a) (w 0x18b2488c2610cf6 0x17643734c518d2e 0x31561d5855c98a7 0x1b8262bc6890bba)) (q (w 0x2d3262cc6890ba2 0x6cc2af4c5b8d1e 0x317628786e68367 0x1a3c25b4c5f8bae) (w 0x318e101816a98c3 0xa42475c68f11d5 0xb2c14842e385c6 0xdec24b4c6582be))) (q (q (w 0x31a62b58bca98cf 0x954165857b0385 0x2f3e5e68bce98d7 0x310c22f84c10b56) (w 0x1a8418586c498db 0xc7c1534c6f8cca 0x16c46374c7181d6 0x31ce228851898df)) (q (w 0x10d625a8435096d 0x125a63ac26115a5 0xc7c1a84c778822 0x1a041958c7498f3) (w 0x12c403084b498f7 0x31fe2d2853c98fb 0x1b92640c3870a81 0x14ea5ebc6e117ae))))) (q (q (q (q (w 0x19741404c8386f6 0x19ac6334c8584c2 0x232e33d88ca98cf 0x312a643c1710545) (w 0x16f447d4c898a1a 0x2e8e2d28ba29917 0x1502646c2090b6d 0x199452d4c8f8a42)) (q (w 0x10c421986e694b7 0x32460aa81b08863 0x31f2649c2070b6d 0x2440534c9588f6) (w 0x183a22ec45d192f 0x50429f4c998896 0x32760d285809937 0x12d264fc5d70c1d))) (q (q (w 0x1a845014ca188f6 0x1504631853a9947 0xf9a631c6350c8e 0x64c0e34ca588be) (w 0x32a634982c2994f 0xae2655c2190b99 0x64c15f4cad866e 0x30de61b88f6995f)) (q (w 0x32c6136866d052d 0x622659c50d0dc1 0x57c6584cb58e2e 0x2040e34cb7858e) (w 0x1fc1ef4cb98ae6 0x2f34209838c9977 0x233c1544cbd87ba 0x4400d8760997f)))) (q (q (q (w 0x2f92660c879002e 0x1a3c25984b50772 0x330e11385ea97cb 0x33160af826f0525) (w 0xaea47fc23f11fd 0x11a42514cc78d22 0x332e344855c9993 0x157c2b0868f0775)) (q (w 0x255e3488956999b 0x333e19183290509 0x1e9a668c03f02d5 0x8640c14cd38626) (w 0x217266ac54d0aa2 0x34c37e4cd78a42 0x114c00b4cd988f2 0x233c1534cdb8892))) (q (q (w 0x337e0798cdd8d0e 0x2f0644f80111781 0x2fea428c8510501 0x12825fdc68b08f6) (w 0x11a433c8ce181da 0x33962d9854299c7 0x54a66bc56d19ad 0x1be438580ff15fa)) (q (w 0x1af2673c7230e3e 0x10ec2f44ce983e6 0x33a413f4ceb8462 0x191453c4ce985e2) (w 0xa54059875499db 0x4cc3418a4099df 0x28843f04a41826e 0x15d42b58cf18fd2))))))) (q (q (q (q (q (q (w 0x2d0a679c1370266 0x1fa267ac1310266 0x15dc6784a219442 0x1f4467a87bd0ada) (w 0x19d409b813319e6 0x1941ae89ee99e3 0x1f842a881ad071e 0x1fa42bd856f0f7a)) (q (w 0x14c41b185910fa2 0x1f6467887dd160e 0x4d4099862d08d2 0x19d432881370262) (w 0x11bc1d14cf38d2e 0x153c2a885c70e42 0x1cf42b787450fc2 0x16742c8836f0fd2))) (q (q (w 0x18b43ee8b070a62 0xc09a813319e2 0x194409b8131000e 0x33cc1e186970cea) (w 0x19bc06c8ab88007 0x2a1c47e8294800f 0x19bc136810101a6 0x24121b7c693058e)) (q (w 0xdbc3aa87458206 0x1f64349864d000e 0x15c43f085231482 0x16443de87e9058e) (w 0x1f7467a8b0708ce 0xc3e88cf10c5a 0x1a5c67987d50cde 0x4dc09781350cea)))) (q (q (q (w 0x1f22001c65104da 0x33d43e84007858a 0x23f60c8875486df 0x1f940978a3b0ef9) (w 0x1fc43e48905800e 0x2b1467740038006 0x2ae6182879c9477 0x2b043be4cef8f92)) (q (w 0xb14678c7e5025e 0xe3e480030fda 0x1e72679c0d10f39 0x33cc67bc75501aa) (w 0xb1c13682bf0322 0x57401781c699e7 0xa3461f87c899f3 0x14c0e381c9051e))) (q (q (w 0x1f941598cf90eaa 0xa3e05982c70006 0xa3c15d805f19ed 0xb1c1368cf30166) (w 0x1f2412a8a20851f 0x33e43aa80530392 0x4dc09980b3056e 0x1fc433982c70006)) (q (w 0xa3c34887e10d1a 0x182c231877c856f 0x16ec2de87e904aa 0x29042a7858f0fa2) (w 0x194c09b8133160e 0xc0af8a218fba 0x1f6434687f10ce6 0xa3c34887e10d26))))) (q (q (q (q (w 0x265c19a89169483 0x1f940978a410526 0xa3c31782c704da 0x3b4087428f856e) (w 0xa3e14787c8856f 0x1f543f6846918a1 0x4dc09a866f0cd2 0x1d540ae81c29483)) (q (w 0x2a1c15d81010446 0xb1c3a280030316 0x23f23a2c26d0d26 0xbac45682bb016e) (w 0x5740ab81e70662 0xa54148862f0c62 0x9b43f2812f132e 0x22b63e4828f058e))) (q (q (w 0x19cc3f08a210fe1 0xaec6638a4f0fb2 0x22b419a818b0e8a 0xb1c1478cb70f92) (w 0xa52147c00304da 0x1f24136862f1572 0x1fc4281892a8e8b 0x22b633c831f067a)) (q (w 0x1bac47ec4f70941 0x117c3054a218cf2 0x2cd42c785910fd2 0xaec0cc82210fc2) (w 0x1f2459d83350fda 0x1f7454180030262 0x40c08087551502 0x9b43a28a870fb2)))) (q (q (q (w 0xdbe14787bd06de 0x1f2250ec1991439 0x2ae632887ed1676 0x2c1e1368cef0529) (w 0x1f543f884691441 0x2c1c318866f1482 0x3841368a830452 0x19e43a28a871572)) (q (w 0x22b415d4ab986de 0x2a1c070826d1572 0x1f221b7c36f0e8a 0x22b615d8745866a) (w 0x2ae613686910332 0xdbc059819719ed 0x22b613688ad150e 0x8d42dd8c3b0465))) (q (q (w 0xad40598adf0a9e 0x19dc1b781370266 0xa3c3de8ab90fc2 0xae215ac8ad0d26) (w 0x1fa215ac2b50e8a 0x16f43be83e108c6 0x1943e8835d071e 0x33d424585510a9e)) (q (w 0x4cc32a8469035a 0x118e33b81370262 0x1f5406c80d30ea9 0x1f6415a819708c6) (w 0x22b434686930fe2 0xdbc05f8ab90fc2 0x1c14787bd0006 0x65e32a88d4800f)))))) (q (q (q (q (q (w 0x11a43ea8be70f39 0x194434b8a410c5a 0x19e41368137026a 0x4bc00387e5058a) (w 0x4d467887ec826b 0x4d616289050fe2 0x1f2215ac8f10941 0x40c51d4135826a)) (q (w 0x5940f383311606 0x1f24162899715da 0x9b43f2812f0cda 0xf9a003c693000e) (w 0x14c41ae84610982 0x1f6400387dd0ca6 0x33d43e8877d026a 0x4c409981ad00ca))) (q (q (w 0xa3c3de8003026e 0x1f1433d8bea8007 0x5944d740038006 0x4be2908b4c800f) (w 0x1b9a098c4070795 0xe1a099c5bb09ee 0x190c25d41358826 0x10b2147c6eb026f)) (q (w 0x10bc666436f89ee 0xbe466244638ac2 0x28923a2c2cb0cda 0x306453e8997116e) (w 0x157c21b83ba8eab 0x1ef62dd85f88efb 0x21723e2c4c318cd 0x139c3ce47c98efa)))) (q (q (q (w 0x175c64c479d8faa 0x1f560ac81ca8fa3 0x1e723ecc2730575 0xe00187c1136e) (w 0xaa23cec6911439 0xfc1c347c18cf6 0x16ac22c86108fbb 0x1f8623285188b57)) (q (w 0x16da3f2c58f0c0d 0x106464647e9882e 0x1fc626188548fdb 0x2e8242ac6651745) (w 0xb1453a48ad8cde 0x24960058924920b 0x267a4d7c6631595 0x197c4aa499f8cb6))) (q (q (w 0x267630b899c92ab 0x2a9a4dbc68b17b1 0x1a0c4f24a1d8d22 0x289633c8cc893cb) (w 0x2cba41ec6611079 0x196c5bb4a3b8cb2 0x29d60f58b569483 0x30f2553c68b16fd)) (q (w 0x1a1c65f4ab98d1a 0xad633f82b49597 0x15862b0863b0ac9 0x22b22b2c67d1251) (w 0x1ec49248ad88f2 0x24a632b89d8924b 0x29d219ec33d1439 0x2cc4fe49d98cb2))))) (q (q (q (q (w 0x28760a4890293fb 0x1b8253ac51d12a1 0x18c431785dd0a1e 0x2c1e32b828095bf) (w 0x6b2597c14f0505 0x307a5a6c17b00ce 0x5e41544b578006 0x2dfe27687a696ef)) (q (w 0x1f725d0c5230c99 0x39c2514ba38822 0x2f66341839708e2 0x2fd25f3c6610505) (w 0xaa4153817f05aa 0x2b8a5f5c0030d0a 0x11bc23886d30df6 0xa92571c0030c46))) (q (q (w 0x153a60cc2d505ae 0x84c10889919322 0xfc29c8388983f 0xe5c2a6403f98ee) (w 0x43a61dc51d0a73 0x223c5ae4c3d81e6 0x1a84346864c96bb 0x189c30a848898a3)) (q (w 0x32660228182991b 0x1282414c6151051 0xe7449d4cbf81ce 0xc616849d01ce) (w 0xd842c9852c9277 0x2f1230bc6270c2e 0x11ec25d4bc581b2 0x2d5c2434c2d8d16)))) (q (q (q (w 0x3dc13482a8998b 0x33be4c284869993 0x2b2a678c1eb02a9 0x19ec41d4cf381e6) (w 0x19ec4174cf58cea 0x16445994cf78cf2 0x140c195892a99f3 0x252442c492b81fa)) (q (w 0x159c2c489f29293 0x1fa429d49f38d12 0x6c3bf47e98926 0x33ee3ca80170022) (w 0x12242468365158d 0x12ea67ec0030b2e 0x17fa67fc68b0a1a 0x30ca680c20f0432))) (q (q (w 0x293a619c6230c3a 0x284a681c2c90326 0x11ca682c1490b22 0x18c25944c98992) (w 0x15c2594d0780be 0x16541424d0980a6 0xc298852f080e 0x1a3c1d789fa9a17)) (q (w 0x32ee1be8cba93f7 0x343634e84f90da5 0x343e07685030569 0x344607684fb0941) (w 0xe92689c8cb0da9 0xdac2454d158e9a 0x1d1c39686f10192 0xa8c573804d074a))))))))) (q (q (q (q (q (q (q (q (w 0x298427d88db0256 0xc076865508d2 0x13e427f828486d7 0x98c45d4d178006) (w 0x116c22880109177 0x286e0018a1a9a33 0x24f2429c00310a5 0xc376493d8006)) (q (w 0x2600180088ddb 0x2b1a378c0030de1 0xc37d4ac78006 0x1bce00186f28df7) (w 0x1c8a37cc0030df1 0xc21547238006 0x1c7e001871e8857 0x1c6a37bc0030ded))) (q (q (w 0xc0e9471b8006 0x28be0018a2e83a7 0xa1216cc00305b1 0xc58e42858006) (w 0x33e00180ce963b 0x2b42592c0031649 0xc5fa4ad18006 0x30d60018c3497eb)) (q (w 0x2142667c003199d 0xc67348518006 0x187e30f89b28007 0xd8614283610a59) (w 0x26ce37c8719030d 0x1c8a097c56b025d 0x1bcc3b64ce78df2 0x15b42af4d1b8b96)))) (q (q (q (w 0x200268ec5210326 0x1bfa68fc8810292 0x1c3a37fc0750dda 0x60a690c1530df2) (w 0xfaa691c71f0e2e 0x28241a94d258df6 0xaa4314854e9a4f 0x12d2695c1791a53)) (q (w 0x34b623e86930202 0x70a697c1490505 0x2272698c1c90062 0x1eb2699c6750cee) (w 0x4ec4c64d358196 0x2f941de84b2931b 0xa040138d209a6f 0x7f41a74d2184fe))) (q (q (w 0x59c29f4d39840e 0x1b4c20f85f89a77 0x77c18a4d3d8b86 0x3a4379431583aa) (w 0x350616389889a7f 0x1a3c0ca83b90ac5 0x15642d98d3a9a87 0x35161c182bf11e6)) (q (w 0x34926a3c9190dd5 0x1a446574d4986be 0x28c60b88a30995f 0x338633f850319c1) (w 0x227a6a5c4ed0f69 0x22843ca82591a0a 0x64c2b34d4d9a96 0x35461298cfa9a9f))))) (q (q (q (q (w 0xfcc6a68d53900e 0x22126a6c3fd07f2 0x16242b98c5b11aa 0x25ea46ac6570b16) (w 0x23544038d558292 0x195c24448d58cae 0x117c3034d578196 0x355a6acc5870b12)) (q (w 0x35764428d5b88d2 0x162c2c4856b18b6 0x1b126afcd4d111e 0x35862c3858d0cca) (w 0x228c6ad850d170d 0x358e28c84f71496 0x1f7629d87dd0a79 0xff41fc83f319f5))) (q (q (w 0x161c1f987dc9acb 0x28c44ef47dd8b16 0x21ac2c5858916a6 0x234c4424d67900e) (w 0x359c348868f106a 0x358c18f8235087e 0x35844508d6504a6 0xfcc6a6888f1abe)) (q (w 0xd0c18f83fd07f2 0x357e19b88a29a9b 0x320a6b1c6911a39 0x162c2c3866b0ad6) (w 0x359646988349907 0x359e3ca8259113d 0x161c2c686670d89 0x35ae27387b49ad3)))) (q (q (q (w 0x21e26b6c0570775 0x35366a68d6b9ad6 0x5040a4853f111d 0x15740b883d30356) (w 0x162c2c385890abe 0xf4c3488d6487a7 0x162c2c48c5b110a 0x32c46a4d65863e)) (q (w 0x2284362866710f2 0x15bc5ae889f1a0a 0x16344038d650ad6 0x161c1fe83f907e6) (w 0x130c6ad887891ab 0x23542b98c5b110a 0xd0c2c58589046a 0x1a4446248d59a9a))) (q (q (w 0xff41fc8d50918b 0x96467d4d5b87e6 0xff41fc83f319f7 0x20d44b288849acb) (w 0x2eb419b84f70952 0x1aca254c38f1146 0x2eb647d89658be2 0xe3c1e784a90d2e)) (q (w 0xc7c2c585890ace 0x12a434784c48953 0x120c32b81af02e2 0x359444f807310d6) (w 0x23544358d4d046a 0x352c4508d5b100e 0x19ac24985428953 0x6c40a08149111e)))))) (q (q (q (q (q (w 0x124e2c5858700e6 0x6c26b7c5690abd 0x33ec44f4d718292 0x12a424988789ae7) (w 0x23544358d5b100e 0x20d2249c2351a9a 0xa4c4c4825f10ae 0x1cc0dd88068953)) (q (w 0x2fc1c7810f0ac2 0x18ac0b8829511b6 0x3cc15382a304be 0x1932254c4a90b12) (w 0x9b45938691091e 0x123e337858b0b1a 0x221443586790951 0xd1433784bd0986))) (q (q (w 0x207c2478835063e 0x6ca247c3430926 0x6ce2c585890376 0x6ee2af80630ab9) (w 0x125c5ad81b3183a 0xa5431f864b04e2 0x162c2c481db0522 0x16240dd41b38cde)) (q (w 0x1cc61e41bb8b16 0x6cc06b87b490af 0x207c1a28343091e 0x28542b341b38926) (w 0x123e2c58589033a 0xee446ac8dd1109 0xa4a46ec879071e 0x3cc0a08b870e4a)))) (q (q (q (w 0x80440382a30356 0x23742b38171036a 0xfe41f98589046a 0x6ec18f858b07fa) (w 0x1ad2392c48f106a 0x122c0a2852b05e6 0x2fc3998b5d1142 0xa44379866d0cd2)) (q (w 0x9a40a080230526 0x6bc312862b04ce 0x6d440382a50356 0xfe41f9823502e2) (w 0x19ec32a881f07fa 0xee426248dd906a 0x1c9446e856707b2 0x162402181bb091e))) (q (q (w 0x21e440f831f0b16 0x2d745dc88a08377 0x1934247c66d0cd2 0xf6443583bb094e) (w 0xff41fc83f30b1a 0xff424744a78b16 0x123e43583f907e6 0xe3c24783af11a9)) (q (w 0x193405a873a8e4b 0x162c2c68ac5052a 0x159c0da819e91bb 0x162c0f085890e4a) (w 0x316c46a4725853a 0x1c942ae838f091e 0x21e41a2858b0b12 0x1c96249881f0366))))) (q (q (q (q (w 0x16242af84a70acd 0x1c9446e44a78b16 0xd141a181b30376 0x21aa392c493103e) (w 0x2e1c26081af00e6 0x5c40c98503100e 0xfe41f984a71496 0x12d45c344a787fa)) (q (w 0xfe41f984f70a06 0xf5c24748d587fa 0xacc28c84b10abe 0x13dc28188d5170e) (w 0xcdc45184a71496 0x19a44508725106a 0x8d40dd88dd0c6a 0xff41fc83f30b12))) (q (q (w 0xd0c1a2831f0b16 0x6cc43c8493103e 0x123e06887b48377 0x31343a987490749) (w 0x10946778cdf0952 0x151c07988fb144a 0x10c34b84690caa 0x228405f848f0e76)) (q (w 0xa5441a88851146 0x1a3c34486c5158a 0x6ec31786730d22 0xd1418f85870b1a) (w 0x21e4249881f0686 0x19ec63841b38366 0x9b441a825f0377 0x6ce249881f0366)))) (q (q (q (w 0x2b12247c1791485 0x1b12249c62f0c7e 0x129e2c3858d0cd2 0x6ba254c1790549) (w 0x984254472582f2 0x35545ae44a98cee 0xff41fc83f31ac2 0x5e407582a28e77)) (q (w 0x231e34b88c691ab 0x225c18f88d51aa5 0xff419b88350366 0x35ca46ec3f307f2) (w 0xc7c46e88a3118e 0x19dc1f983f907fa 0x352c45081b3112e 0xdec335853a8367))) (q (q (w 0x286a46ec58b0b0e 0x5045054c1d89fa 0x161c0d883d11417 0xc1c3624d4d8b16) (w 0x194432b88a1103e 0x20d26a9c5870b1a 0x32c0874bd597aa 0x20d26b9c0e11aab)) (q (w 0x35d60b881790576 0x10146bbc75d0889 0xad42ff8d0d09fe 0x35e633b85bd1522) (w 0x13dc4428c1b1069 0x306e373868b0d1a 0x35726bdc30d0f69 0x207c45186e30d16))))))) (q (q (q (q (q (q (w 0x13d435b83050d2e 0xff41f985890b1a 0xd3417688790caa 0x306c3714d5d9142) (w 0x357260dc5890b1a 0x251a6bec34d1af6 0x121c0ba802914fe 0x11a452a8d0d1a2e)) (q (w 0x19dc34b86d30caa 0x9ec67e4a558b7a 0x19b40d8817b103e 0x160c3ee807313be) (w 0x29545c384c110d6 0x107c28c86b705aa 0x165c2cc843f09ee 0x231c54885ff0da6))) (q (q (w 0x306c45185bd0d2e 0x151c1fe83f907e6 0x201c44f8677111e 0x358445088790caa) (w 0x6cc11a8d7d068e 0x160a3eec88f1aca 0x161c29e854306f6 0x2f5252ac66b0b16)) (q (w 0x16242c686e30d1a 0x306e6bd8d6094ff 0x146426185830fd1 0x1b4c2ff84f7087e) (w 0x227c335858b03b6 0x16f460d88a10d2e 0x29540a08a7f1146 0x6cc11a86770fba)))) (q (q (q (w 0x223c6b2889f0a8e 0x166414247dd900e 0x29560bc8cf28fd3 0x1a3427b8885106a) (w 0x201c37186e70d16 0x29fe2c685890366 0x5e460dc32b0545 0xf941c785649a2f)) (q (w 0x964230889f0afe 0x194039879510d6 0x1f7429288070a8e 0x35d26b0ca7f1146) (w 0x20d26b2c69304da 0x52440f8d650e4a 0x35826b2c1b1035e 0x201c039886b0982))) (q (q (w 0x6cc11a8d651ac3 0xfe41fe8b87100e 0x1cea6b2c7dd07e6 0x129c43c881f0196) (w 0xb1440f473b89ca 0x6c441a8d758292 0x201c11a8d610e4a 0xfe41fe8b870fba)) (q (w 0xaf26b0cd6507e6 0x359a6b2c2bb185e 0x35f63ee8b350b22 0x50414983050f69) (w 0x2c0c61782ba9aff 0x9b46bf4c2f84da 0x2d14249816c9aff 0x35fc6be88a1140e))))) (q (q (q (q (w 0x7840ed8c2f0c5e 0x1f7429285470366 0x2e1436882a282db 0x20d40bc8a5501e6) (w 0x29fc451880702da 0x227a0b6c7dd1ac2 0x1cc3ca82591af2 0x29fc4518807046a)) (q (w 0x11c459244939ac2 0x233c25083970506 0x3842818a61093e 0x6ac0b8817b0572) (w 0x8d453a8b35080e 0x29fc451867d0366 0x1f740a486611ac2 0x2f540b6881f100e))) (q (q (w 0x8d40b6881f0292 0x65a0b6c8070fba 0x35a424988790212 0x5240d88d7d1142) (w 0xd1c6b08807046a 0x359a249c7dd02da 0xb1441a81790ff6 0x228c0b68493103e)) (q (w 0x5b640387dd14fe 0x2372249c32111a5 0x230c43c886b0af2 0x193c6a947dd94c2) (w 0xfcc6a8816c8c9f 0x331a0b6c3fd07f2 0x6c40b881491316 0x19e449548dd835e)))) (q (q (q (w 0x262e34486e29257 0x316c442892b1069 0x225c4c588a30b16 0x16342c481b302da) (w 0x2d744f688a094c3 0xf9c64184e506ba 0x189c234806510f2 0x146427b849d035e)) (q (w 0xe3c403825d08c2 0x157c2ae81710326 0x356444f8a610d22 0x19e40f081db046a) (w 0x16242c58c5b110a 0xfe41fe816d112e 0xe3c2b04a6187e6 0x2d4c6ad880694eb))) (q (q (w 0x1a44377883494ff 0x2c962b0855d02e2 0x225c4c588a30b16 0x16342c481b302da) (w 0xee44b8888497ab 0x277c27b8171199a 0x1e5412988070a32 0xfe411a8a7f087e)) (q (w 0x16240b688970b16 0x201a4b8c38f10d6 0x157c0b8819313be 0x25c441a8a7f8d22) (w 0x8d4530886b17aa 0x16240b688970b16 0x162c2c48a7e92e3 0x30f423880ce94c3)))))) (q (q (q (q (q (w 0x22140a4836311b6 0x333429f83b916ba 0x5dc0a0802b06ba 0x277c0d883cd02e2) (w 0x1e54129880700e6 0x8d44358a61106a 0x161c1fe83f907e6 0x16240b688970b16)) (q (w 0x130c43c4a61871e 0x2c0a53fc0f3144a 0xf4c512881f01c2 0x64c261880710f2) (w 0x29fc41a86910abe 0xe3c5308c5b110a 0x16240d9858b046a 0x25c4592816d112e))) (q (q (w 0x225c4c588a30b16 0x16342c481b302da 0x25c60b886ee87a7 0x3572530c6fb1a29) (w 0x1994336866b059a 0xf340a0835d0a86 0x201c2c280730362 0x161c11a879504a6)) (q (w 0xf4c0d9886b0b16 0x13944ae88a094ff 0xff467d8a7e964b 0x221253fc3f307f2) (w 0x29fc1d78bd59256 0x225c4c588a3071e 0x16342c481b302da 0x25c42b34a7f906a)))) (q (q (q (w 0x2f542c585890d1e 0x5b444b898b1146 0x25c62c685890366 0x20d25eac0731a99) (w 0x2c324b8ca7f12e2 0x262453fc8a105da 0x50440f8b45058a 0x26d2586c1ab12b2)) (q (w 0x1a442b382c3071e 0x19a453f834c936b 0x2564586881f058a 0x15bc2b5889f16ba) (w 0x201c0d7807310d6 0xfcc11a8171036a 0x262c45183fd07f2 0x16240d9816d112e))) (q (q (w 0x164c59241b58b1a 0x3c42348ae310f2 0x2d7c27b849f093a 0xf5c4428b5d0a32) (w 0xfcc1d7856b07b2 0x19d41c783fd07f2 0x207c6b9887887af 0x18dc336866b0586)) (q (w 0xf340a0835d0a86 0x21ac2c280730362 0x161c11a889f07ae 0x162c0da8567071e) (w 0x262c451864f0d22 0x16240d9816d112e 0x23720dac8070b1a 0x2d7450281b11aea))))) (q (q (q (q (w 0x6d412c85690ade 0x225c0d98235100e 0xfcc1fc83fd02da 0xff46a8897107a6) (w 0xf320b6c3f307f2 0x161403981b11416 0x201c2c5858710d6 0x6d6075810e8367)) (q (w 0x129a1e9c0f3137d 0x78645081e1140e 0xf5e29e8cd10a75 0x12821ecc4f71161) (w 0x2b1c24343f381ee 0x162c2c488c487fb 0x231630f82a4894f 0x3cc46ecaef11b5))) (q (q (w 0x5b60b6884892e3 0x162c2c486911a9d 0x163428686ea940f 0x9b415d4a0b8b12) (w 0x7c40fa852e94ff 0x16343458cb295c7 0x18dc15d4b0d8b12 0x2d76335853c964b)) (q (w 0x30be1d186fb0e99 0xb0a659c1470361 0x1c7a666c31f01c2 0x1a643594cd18e16) (w 0x18bc31f829299f7 0x231627b88c49a2b 0x300a6a6c0730361 0x10ac3b94c03863e)))) (q (q (q (w 0x354603183bc9a9f 0x1ad26a9c5c10509 0x1be438c4d598d2e 0xa126aeccd51ab7) (w 0x12226b0c5950b26 0x1a344d84d6788ce 0x23524d8c5890b1a 0x11943ca4d69863e)) (q (w 0x5b42c385890c1a 0x3045fa4795913e 0x2b4438f489f818e 0x14c45fe852c9ae7) (w 0x35d6563848897fb 0x9fa6bcc35f06ca 0x2c8458e4d7d84c6 0x1bec3a183729643))) (q (q (w 0x36061b18b8c9aff 0x43a223c75d088d 0xdb4298475d8186 0xe7c54c4d838296) (w 0x35ec39d4d8582f6 0x1a5c4e2473b8c9e 0x1cec45089c58ca2 0x35ee40387951092)) (q (w 0x361e5b081a71665 0x19ac5eacbd510d5 0x194435b4d899906 0x11ac08f84cc9b17) (w 0x21e446c82d5050a 0x18042cc85971b12 0x1b4c2e185c51496 0x25943ca86750d2e)))))))) (q (q (q (q (q (q (q (w 0x228434b86510da6 0x1e5433a88490e76 0x225c6bd888f100e 0x242c08681b092cb) (w 0x14f4442835d0282 0x16242b58c5b0a76 0x21e45ea858b0b0e 0xbbc45d490b9b12)) (q (w 0x207c0658c4d050a 0x170c43c890b0cda 0x36242cc85970b8a 0x19443ca86010bfe) (w 0x17c409588fa9217 0x228434b86510d6a 0x2f563ca88490e76 0xa408680cb1921))) (q (q (w 0x1bdc5c68c4d0e0e 0x4346ba4c91850a 0x8540d7806d00ce 0xb542fd85991922) (w 0x2eb432887950da2 0x1a5c3288a4117aa 0x223c44b890b083e 0x1e54424873b1142)) (q (w 0x2f56134862c975b 0x1d3c1f586fb0a3e 0x30f427c849b004e 0x1a443478835110a) (w 0x6cc1c7804d0ace 0x5c40d881410a7a 0x21ac4ef80730886 0x2eb443c8c830cd6)))) (q (q (q (w 0x225c4b2890b083e 0x17bc2c585870b12 0x1cec45086970ca2 0x201c3ca86751092) (w 0x231a0d9cd7b111e 0x1a5c0d9842d0256 0x19d4424873b1142 0x1aca0d9c8070f2a)) (q (w 0x19d436985878be6 0x23ea485c6970ca2 0x1a5c328812b0b0e 0x212439d88a11216) (w 0x165c359473b8f2a 0x201c39d81b29217 0x1cee09586d28367 0x32c179496591f6))) (q (q (w 0xa1437b8c4d0e62 0x320e03983d0975b 0x1bca648c215035d 0x35ee38f8d7582ee) (w 0x2d9a6c4c0ed1165 0x280c4244b6780e6 0x363e3458a0a9b1b 0xc7c0bc898b112d)) (q (w 0x16242c68cdf1596 0x5e444b4d9181e6 0x1b8418f86890546 0x3cc6c884f70dce) (w 0x2c344d88885106a 0x201c2c4858d1092 0x1bea0d9c1b31146 0x1932073c0e701e2))))) (q (q (q (q (w 0x1bca403c81f0cde 0x51c0d64d9180da 0x1a6c17786b49b27 0x13946c488789b2b) (w 0xd426c4c8a10cf2 0x6cc0b68d978592 0x366419588349b33 0xc7c4248b0d1146)) (q (w 0x366e2e2871e9b33 0x21e406588b90911 0x193c27288a3103e 0x36644248b0d03c2) (w 0x7864508d89110a 0xeea327c1ed0509 0x281c2b982b900c2 0xfe61fc84a70326))) (q (q (w 0x225c53189b11145 0x7840d982c907f2 0xfe642484990f2a 0x1cb4447861710d5) (w 0x158438a856d0ae6 0x10b46198897030e 0x6cc0d287950b12 0x2faa253c62302e2)) (q (w 0x14bc2fd81ed0056 0x223c2c8885913da 0x27cc44b87dd0a96 0x11bc23884a71146) (w 0x1341c786230c4e 0x12844678171042a 0x20d40798acb093e 0x1f9c0ed831f07f2)))) (q (q (q (w 0x19440d9858b03ca 0x76e33c879503c2 0x7841fc8a4b1abd 0x20d20f2c1db1092) (w 0x76e0ed81e519be 0xbb442482c90691 0x225c68e888f10b2 0x6cc0b68589085a)) (q (w 0x282c45186970f2a 0x76c4428693063e 0x363445141e583c2 0x22140f0858d1496) (w 0xfaa0f2c1e503b6 0x1acc215846b0b2e 0x207c06582f10912 0x236417683490596))) (q (q (w 0x1e5418f81b302da 0xc8c19486970ca2 0x20d445881e087f3 0xc7c6c788a303ca) (w 0x27b2253c1db110a 0x98440347dd86c6 0x275407082a704be 0x19ec2c5858d08ea)) (q (w 0x163628e87dc8b17 0x22bc3eecb0d1145 0x19ec0ed888503c2 0x76e25381e5106a) (w 0x1bca0ddc2610375 0x140c45141e18732 0x129e6a588a083cb 0x3cc0238045137d)))))) (q (q (q (q (q (w 0x1ed418283528fcf 0x201e38d87148f6b 0x1ed2435c31f1585 0x6cc0b688490596) (w 0x7923dac81f02db 0x212444281db1362 0x242c1748cce83cb 0x76c34b84ff09f2)) (q (w 0x234c3ca84a70ca2 0x228437388a29143 0x79441a88d3063e 0x22140ed84f70b12) (w 0x4ac0ed41e58f6a 0x162c34788968f6b 0x162e43c87b5118e 0x216417882ef1759))) (q (q (w 0x225c68e888f165a 0x1b5446385c50b86 0x76c0d985890f6a 0x19d434b816d103e) (w 0x1a4c3ca84a70ca2 0x54a2c4cd6b03ca 0x34f4383859115d6 0x69419483f90dee)) (q (w 0x1a5c33a87950366 0x201c0c343f9894e 0xa9c02485c50f6b 0xfe44a786d5118e) (w 0x23bc06582f105de 0x1a5c0d981a5117a 0x9843ca84a70cea 0x21242c488350b16)))) (q (q (q (w 0x207c0f281db09ee 0x1e54253867502da 0x6ce393823a82db 0x5b60f2816d0fb9) (w 0x14fa0edc46919dd 0x18320f2c3db07aa 0x18842a743d588ca 0x129e2de842d07f3)) (q (w 0x162610a821d0a9d 0x5241b1882912a1 0x1e560fa86008b17 0x14f23eec36311cd) (w 0x3c408748078cca 0x1340d7481f80ce 0x20d61d28829808e 0xfac3a380e70946))) (q (q (w 0x107c2ff48498e5a 0x3443ac48798852 0xac0d8488581aa 0x1bec1cf84a2911f) (w 0x165c300489781ce 0xda424348a19482 0x24ec1ce8b369147 0x231e23486f30ea6)) (q (w 0x128a473c45f07c1 0x20a607386fb1052 0x309249dc6551701 0x34441f5495188d2) (w 0xfac6c083a49363 0x29824dfc6fb0e9a 0x30c064842312a2 0x281e1cc836a92a3))))) (q (q (q (q (w 0x1e9a505c30719a5 0x2b0e3dd87a513ba 0x6b40d8820f0311 0x2bae2758af89597) (w 0x34444634b0d89be 0x360c45181970186 0x19e432a851d1b0a 0x1340d648c788d2)) (q (w 0x3c403384a3166f 0x1c540848aca975b 0x2eb44a886f10946 0x2fae06180c908d2) (w 0x333e3348a0b1635 0x18b416b826b161d 0x121c29585290d76 0xab4510426b8996))) (q (q (w 0xa6431886330ace 0x2664348826d0522 0x2be42ee843d0132 0x1e1c23084eb09be) (w 0x1954295895d109e 0x1f2c0a080bf09ee 0x19e4251838f0f4e 0x20fc243816d08d2)) (q (w 0x39c37d84a30732 0x211c41380c907d6 0x2fac0a2826b165a 0x11a413c81970186) (w 0x213428086550cf2 0x2fac0a080bf199e 0x19e467188c7032e 0x132e27687a48133)))) (q (q (q (w 0x2d2441c46bb9676 0x1eec4f08ab89443 0xa4418283031586 0x2d260b6826d058a) (w 0x9c400d8adf0531 0x13ac26f8b010ef2 0x20ec4158461060a 0x2d243c288330f4a)) (q (w 0x212437d82350086 0x50427b849907d6 0x140c612850102da 0x28841358b2d0192) (w 0x51405f81410d76 0x9e40cb80c317d6 0x26432a867908d2 0x26c204ccce3118e))) (q (q (w 0x1954135c8971146 0x22cc23488db0846 0x30c064867901e6 0x281c4a846bb832e) (w 0x236c21181970d76 0x19e407988b308d2 0x46a04cc0990d77 0xc14148803705c6)) (q (w 0x2fc3d0816d0a4a 0x1fe43fb82c5032e 0x108c13540378132 0x3cc459846911b6) (w 0x108c50389be84d7 0x30c135846911b6 0x22cc0cb86550192 0x202c596867901e6))))))) (q (q (q (q (q (q (w 0x26401b87a109da 0x26633c8d0c806f 0x2eb2135c4ed1099 0x1c4441486fb19e2) (w 0x7c40f681b085c7 0x33bc35e869b05e6 0x2eb467888349093 0x1cd4376870d073e)) (q (w 0x1c36171874d0e62 0x5e43928cf10359 0x1cc637c8a610e1e 0x2122135c26b0f4d) (w 0x19542348487080e 0x212c0f68600906b 0x1af42ba869b05e6 0x1e1c23083e119de))) (q (q (w 0x1c34135883500ca 0xd7c2018407107e 0x128c1c7884507d6 0x121c1ae827905c6) (w 0x11a433c8d110caa 0x20d62ba88e687c3 0x30c064803707c1 0x3b42518423032e)) (q (w 0xf8667184690cf2 0x21263d884ed1125 0x228e3d284ed1071 0x2ce4424866d164e) (w 0xc14162890c918f 0x239e3d88831112a 0x25460d68cf1035d 0x26fe11b8b2b05b1)))) (q (q (q (w 0x27845944a078c02 0x1e9456187bb0f6e 0x1e43e88b469443 0x137c3c28b6b00fe) (w 0x20ec41b88350aea 0x28841828b271056 0x231c473866d140e 0x128c1c782790932)) (q (w 0x11a4243835d0cf2 0xa62463c16d0caa 0x7dc42481410cda 0x281c11c8b3905ea) (w 0x18a4391854f0b9a 0xaa4193832104be 0xe7c0bc88d50df2 0x101c20488c706d6))) (q (q (w 0xdc438684010806 0xb8c3b987430946 0x11a4243867904f2 0xd7c1f541f78caa) (w 0x140c688848703ee 0x128c21180bf09ee 0x324061865505c6 0xf8433c846904f2)) (q (w 0xdc671819701da 0x941e38b5683ef 0x14843448c6885eb 0xe7c27c8805101a) (w 0x1ff45ab89470086 0xdc6211838f1006 0x26c21e3c1f70ff1 0x3241b883990df6))))) (q (q (q (q (w 0x11a425184230186 0x2c9c33c80ed1166 0x200c33680bf060a 0x65c3d083c7006e) (w 0x11a432a848703ee 0xa9c3128cee86e3 0x11a433c86550256 0x3b445984ed1016)) (q (w 0xc1459387f70cf2 0xdc401866d017e 0x7dc0cb87a1078e 0x1a3444e403786e2) (w 0x1cd20fbc2bf0d22 0x34421b8c2f703a6 0x28221e3c4690cf2 0x2c042ef87cd0032))) (q (q (w 0x1e0c373834f08c2 0x8d440a8825066e 0x10c1cc8503103a 0xfac37d88971052) (w 0x3b42518423078e 0x203c2768823165a 0x11a433c86bb1022 0x32c06189ab09ee)) (q (w 0x76c1f543c782da 0xf8627c84ff0d2e 0x65c01b80cb1021 0xf8632a83e08813) (w 0x14046888cef07d5 0xcdc34686e50d2a 0x208c1f088250caa 0xb8c27b89ab09da)))) (q (q (q (w 0x19e423480c3078e 0x65c065840919c6 0x19441a43e1806e 0x281c1cf88210e62) (w 0x100c203881506d6 0xfac243835d06be 0x236c1c784231a22 0x13b441183e1101e)) (q (w 0x30c1e3881b05c6 0x19540cb80cb1356 0x338c01b84690cf2 0xf1e092810e85c7) (w 0x338c17180c900da 0x195461887f485c7 0xde171803708d2 0x15bc171c45f07b9))) (q (q (w 0x10262b783dc87c3 0x184235dc2670e45 0x3492386c5a50aea 0xd4a398c3650722) (w 0x32d438f4735860e 0x20d6012888e9053 0x129e2538a8f1245 0x158a447c16d1511)) (q (w 0x4ec0f348b3833a 0xaf415f8331066a 0x9c0d848c782da 0x111c1e840218042) (w 0x26c638a8aca91cf 0x17e2503c66d164d 0x2c12530c41d084a 0x7bc0d84a898d3e)))))) (q (q (q (q (q (w 0x9840a18544951f 0xb5436b45458292 0x8642fe4ac38d3e 0x332a2fec237035e) (w 0x2b7e2b485d10a42 0xb0a582c51f0c59 0x1f2c48c4b478d1a 0x1c7a5b5c16d066e)) (q (w 0x2d1a5d6c239046e 0x13b43d84beb96d6 0x32d627687aa98d3 0x35f2667c33705a1) (w 0x85c10f4cd385de 0x3340a38902842f 0x33c631286b2843f 0x34361af83990e61))) (q (q (w 0xaea59bc047166d 0x262a692c13d0276 0x17446b74d4b8ba2 0x1b926afc6890a42) (w 0x154a6b5c68d066e 0x16f45824d6f82f2 0x15a429d46c98d92 0x3de07b8ae4960b)) (q (w 0x2c12572c5b102d5 0x5b445b4b058a42 0x79e0b681e6916f 0x25f23e7c16d0f9d) (w 0x5b44cc497d82da 0x24fe0b6893e9333 0x28224cbc16d132d 0x5b44b64a0982da)))) (q (q (q (w 0x289e0b68a2692db 0x2462482c16d1209 0x5b451e491982da 0x2a960b68aa4947b) (w 0x2a124a1c16d1285 0x5b44f34a8582da 0x23ce0b688f293cf 0x4219dc16d0675)) (q (w 0x5b414d401182da 0x29260b68a488537 0x2b3a4f4c16d13d1 0x5b400b4acf82da) (w 0x6e0b6801a802f 0x2a7a430c16d10c1 0x5b436d4a9f82da 0x2eae0b68baa8db7))) (q (q (w 0x30223aac16d0ea9 0x5b44b04c0982da 0x2dd60b68b7492c3 0x2b0255cc16d1571) (w 0x5b461f4ac182da 0x23fe0b688fe987f 0x346266dc16d19b5 0x5b46934d1982da)) (q (w 0x351e0b68d469a4f 0x35124c6c16d1319 0xa7c316416d82da 0x35160f98154853f) (w 0x1f8a6bec1a5006d 0x1f7c3f987eb1abe 0x7d42d04d898276 0xcdc53c8d649b1b))))) (q (q (q (q (w 0x1f3253cc26d0d1a 0x285c35e4d8f8022 0x23ea50bc5911426 0x2c3a6ccc219042a) (w 0xc841424d9d8dee 0x368631286b49b3f 0x4400d80170f51 0xda444b83ea9b47)) (q (w 0x2ffc24484870186 0xda633c865508d2 0x2bb25ddc1411775 0x35ac0ab83030c62) (w 0x183a6d2c26d1572 0x1fac6d24da78b76 0x86a6d4c2cb106e 0x28865108dab860a))) (q (q (w 0x36926d4c4991b52 0x369616589dd13c2 0x2fc5098bbb0f49 0x369441c8967032e) (w 0x149424c8da90bde 0xdaa4b3c0370596 0x19e42348c2506d2 0x2fc4cd829086d3)) (q (w 0x2ae40ea81570912 0xb1c3e5865508d2 0xda44b3882704da 0x13ec280803709ee) (w 0x126451088a686d7 0x284c0a08b4892cf 0x259c2c88197017e 0x22a442783691076)))) (q (q (q (w 0x126428084fb06d6 0x293a1b5c03709ee 0x30c440849678276 0x30c44124a218caa) (w 0x259c5044b498caa 0xd34372823f0c8a 0xb24346833706a2 0x259e06589ab101e)) (q (w 0x140427d8369032e 0xdc1b58a211692 0x22da1b5c4f708d2 0xd441a98bbb8606) (w 0x265c45b834c9863 0x30c6618823f0492 0x224463283050f6d 0x2ce46324da5817e))) (q (q (w 0x1a6c6ce4da99126 0x1af42fc8b2b0426 0x2ac420188a103b6 0x30c2518d0d128e) (w 0x11a4243802901da 0x228613c86790caa 0x2efc181863f0db5 0x57c3368c65052e)) (q (w 0x22846d28dab0f62 0xb2c27b850109f6 0x1eea450c037017e 0x2fc44a8c65060a) (w 0x251c4508da8928f 0x65c01b836b017e 0x1a6c20387e89143 0x282435b86bd041a)))))))))) (q (q (q (q (w 0x5c6c7440785da 0x1f44595c01b128f 0x137c27d8d0d102a 0x1f4612a857709d6) (w 0x6fc0db8c110bf5 0x24ec20341b7846a 0x22da0dfc65505da 0x101e1a683530492)) (q (w 0x1b9c1a785bb036d 0x13ec3988b56836f 0xa8c465804d03b6 0x6fc20381b7063e) (w 0xd7421187d11042 0x206c3e1848711b6 0x30c06580f31046 0x19544d589670192))) (q (q (w 0x2d2401b836b09ee 0x6de0cb84691142 0x211a0dfc5a90a7d 0x1fe4474856d14ba) (w 0x2f4c14c41db908a 0x150429f86490b1e 0x3cc243835d03b6 0x195405f8cb7104e)) (q (w 0x35f43fc815f109a 0x21142348a210cda 0x65e0cb836b036e 0x6de3468b6b1559) (w 0x76e3508d6b0995 0x76c28084fb06d1 0x1eea0edc19709ee 0x65c0ed836989da)))) (q (q (q (w 0xdae27689aa83b7 0xdac1838c651091 0x11a424486af017e 0x76c01b81970caa) (w 0x4400d8756806f 0x22dc47f835083b7 0x1d1435285b486d7 0x1cd410d878911fe)) (q (w 0x23fa10dc669060e 0x11a61a9834d0662 0xbf455288ff157d 0xdc5bf44fb88d2) (w 0x9bc50f4037832e 0x23402041978c7e 0x14062b68c8e8083 0x20821ccc3990945))) (w 0x16ec37347318196 0xe6607f83988e6b 0x30c23a2c57b1885 0x7d18596))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,160629894301343519389951444589643965808644),(3,9335097462319832539309),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,26391030702085),(22,936845489248256133),(27,69275608604757),(31,4949484888639168088682494141178004),(32,59243416400319521383055493),(45,13825794191),(69,663568504858268763906440986628),(76,69826371084375),(87,63777378852883),(103,3099287203109908037636),(115,224855966539780),(123,531472588946726931),(151,9076870067985376272585),(152,490936345016475718),(153,140200484135007),(154,1067469673342738564),(155,9261373532570748764310),(168,10773132750418941878276),(169,10773348923201055662084),(170,10773348927599370608644),(181,810742502202318980),(182,2843679889047808211698101058758707972486119557),(183,1026919682631049348),(193,10846928735012546469894),(194,10847144912193109426215),(195,10847144907794660253702),(196,10847144912193109417990),(203,77078356052838589528449203),(207,819750800968704134),(208,1035923583082487942),(209,1035927981531652230),(217,1747423596542001192),(218,3691151368),(219,9408924967160140628130),(221,12818243637),(223,8892375604548789969060),(233,220455974060076),(237,8043708269822064246824),(240,14647106647829904506884),(242,8707894637619850805385),(243,102266259734690),(251,55617340012335922936791142),(256,105014636109975),(267,292187097019033137788999819302),(269,9334921797192333467810),(271,382836208453361669),(309,1572988),(318,32988905898004),(322,3320765255823988736044),(327,631423777755100336306609701014),(328,846777897163456660),(333,76472970675218802156044450),(335,302093037177397441584343474215),(337,34088551759894),(341,105007051751446),(346,572017632124526614),(347,5838635016),(348,855785096552431766),(352,828761848849604741),(364,4612208495361280819244),(369,8892375597402300137668),(371,9076897086833086128283),(372,4612235521361185251373),(378,30225949715258441121996806),(394,864795044384989340),(395,1135012671898681500),(397,1135011022027219100),(398,554006531545792532),(413,77077913371508819166044296),(414,9408879915221015519407),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(432,19275996689211984476503616796328575020),(436,17047724158),(437,77076142281415759079219362),(439,1004372544080191591),(440,558479892791279660),(451,954875284611965060),(452,1026932878649892996),(453,1026937276696404100),(454,1026937276964839556),(460,4353823459647911550983),(477,963883583378350214),(478,1035941177416278150),(479,1035945575462789254),(480,1035950524204638342),(483,6375505928),(489,531472589483597862),(490,1085498367919128721),(491,604186074354943536044875022504),(492,122604070346807),(496,8892371093802672767172),(501,224306412503116),(503,923326993851793540),(505,4353854987594686193683),(506,932334193106534532),(508,554007632735428646),(509,986377388634980484),(510,35061985066639333630459908),(511,119860593524899),(515,9408708775686396256418),(516,72846304000435343800713412),(531,38387453479846891496267846),(533,224854020571180),(534,572024230469492830),(536,140201759989950),(538,9076770979996205965462),(547,504452641725202508),(558,8892253978219175354504),(561,589329584920792349826102902918),(564,7121289990349184639138),(569,14757800630218742456338),(576,981902380739747986),(582,5704810516),(583,3800484190580187258921),(585,47832715681845),(591,51682885550102),(594,1103494072113733764),(595,455617248347862554591932244062),(596,463904850171043881),(599,122608969900183),(601,999917878962077846),(604,118211393167510),(612,14757823148216879308818),(613,16980033590),(637,9334921797192467685538),(640,9003051565391419875492),(655,222108194734179),(657,15436906723),(668,4353927053985891147849),(671,1062977070777794724),(674,2576009637333004807194080471728132),(688,1071984270166769830),(690,572019281996062790),(707,4612235521361185726513),(708,531481387455733807),(709,3726625148993387438100),(710,4612194981816908292169),(725,1139543212446818480),(730,76473782561672415852069036),(731,1135039063399170220),(732,1135037413527748780),(754,1144046262788341966),(755,1144046262788341934),(756,1080995317645164718),(757,1144046262788145326),(758,1144045712428351662),(766,4169450593401734242312),(779,508962288800735305),(783,69825297104947),(807,27203708975711765798461486),(854,1144052860663316666),(861,1819484489450373164),(868,67128589945346827633368782166284714034),(876,69826371108926),(877,77078097884006443927306402),(883,140203706269886),(884,9298185943824139460677),(886,213856219611140),(887,8523276326),(888,216055242866692),(889,218254266122244),(890,68727664713788),(891,213858904293420),(892,222652312633348),(893,224851335888900),(894,7748447747163028619411),(895,2656511300495478931460),(896,3350793),(898,531481387455406087),(900,3219749),(901,3252517),(902,9335137994715271078064),(904,3350821),(905,3186983),(907,3252519),(909,216057927548972),(910,14646976032994075500562),(911,217707194990636),(912,213861052039244),(913,222105241501740),(914,463901001410486280),(918,216060075294796),(919,220458121805900),(920,1080962874132307989),(922,140202632265839),(925,572024230805094463),(927,3252549),(928,3318085),(930,1085497266058690729),(932,3252551),(933,3318087),(935,222657145061452),(936,218259904036963),(937,217709342736460),(938,9408924951217289207970),(939,756685010740740136),(940,1026900988382969956),(942,46730720731144),(943,900800198816596040),(944,954843394345042004),(945,105562915258500),(946,1134987379439861884),(947,33853944789827131569438764),(951,1143994578694602878),(954,1080944183911415920),(955,963850593599782998),(956,819735405523927094),(958,4990047236500344315685013342699654),(959,80274013601924),(964,1139511872942645421),(970,508950742452011053),(974,8781695141208258961583),(980,1035908187637710950),(986,30829748429675369062522886),(990,131399223705680),(992,30239925518358),(994,1031441426750709908),(996,40878466961410820634091620507504132230),(998,810728206269186100),(999,8523251547150365327510),(1000,1148524019999645858),(1002,70124486732196270763475077),(1004,9076653871010986516646),(1006,4280099535397795209252),(1008,132506051084433),(1010,1085498367650955373),(1011,531472588476588039),(1012,309519165997544756920166334510),(1014,138554573168781),(1016,1085493418573504648),(1021,572019281996062758),(1027,9335115478367811158180),(1033,58337718272391713299030070),(1039,47831507435527),(1044,30829748465705265861550086),(1050,37936372719621),(1054,486444288650321940),(1060,15301836900),(1064,287220224957064504800886964228),(1065,287220224957064504802296365062),(1066,1139543212245352635),(1067,391853303446970388),(1068,563017031214735420),(1069,8560329705973257527462),(1070,8560329705973257527465),(1071,1085498367651127501),(1072,140202699489415),(1077,860285943037747222),(1084,62128782958640),(1090,8412530535465772695652),(1095,626473526762809314453939830934),(1099,123617018951115824445931524),(1103,255033179546553315131432206357),(1105,12214829110),(1109,4353895523839958990921),(1110,8412688192242479177875),(1111,572025880072405054),(1112,69827377741879),(1113,74357498236005667501957255),(1114,563013732344176708),(1115,1148524020670759074),(1116,69825297276990),(1117,522464290046173237),(1118,46733271162933),(1119,9408812373322977894598),(1120,4353895510643671613462),(1121,463922444504735766),(1122,8227819878902483312678),(1123,74356059178275094828253334),(1124,140203706269907),(1125,67624126308374),(1126,4686004471159463534614),(1127,51682885394454),(1128,531458844581601302),(1129,47832917008437),(1130,56629010030633),(1131,1148536666665402518),(1132,8523849788),(1133,47834259308599),(1134,4353823453050103586838),(1135,7969952822025367494789),(1136,8744567407048492089396),(1137,531485236082286662),(1138,33854018585810625662386222),(1139,33853243714465441887322120),(1141,8523368657784919367830),(1142,572025880072536158),(1143,46732935602212),(1144,572022031244836947),(1145,77075810226508334890238102),(1146,1076465322825850998),(1147,1148557009576886460),(1148,1148536115969572999),(1149,69827377872958),(1150,1004367593928802326),(1152,7822288786995836600404),(1153,30240126828564),(1154,1085473625350774946),(1155,9002857885867424587923),(1156,9002970478057333629075),(1157,563017031416160333),(1158,1148524020469530807),(1159,8560262140434176327816),(1160,34088551882774),(1161,8781695141206178586793),(1162,9334881264245931221140),(1163,7010591510958125162646),(1164,1148522920622260386),(1165,572022030171070526),(1166,9335137999664684245200),(1167,950360688727212182),(1168,522464290582978580),(1169,572019281996005438),(1170,69823878703367138647023751),(1171,1144045712428294318),(1172,32989040254996),(1173,8523538487),(1174,7932928714643804045462),(1175,968375085894385718),(1176,9076897086833690296498),(1177,8560320698775009566884),(1178,74357940935341591244529842),(1179,522463190534496276),(1180,1148557009711120606),(1181,68725584339004),(1182,31131979875570177766735876),(1183,623995533130310267332200071364),(1184,623994324093810174514053849224),(1185,1139514621721690274),(1186,522450545815232548),(1187,8043708269822869651508),(1188,37783212016548400624795684),(1189,76473561146694288360972484),(1190,9335097462319832735908),(1191,531458844581601318),(1192,88255274414892394825711620),(1193,522476937181552708),(1194,59380406591556),(1195,75566866777478066511241399),(1196,454892702644117542),(1197,69824827285557),(1198,69827377922156),(1199,76473634987712128990462130),(1200,8892199939423438389405),(1201,1026930679088848965),(1202,572025880341037166),(1204,72846562326915467196104877),(1205,1085498367650955437),(1206,76171219038349435975893196),(1207,1148555905367113890),(1208,531472589483655223),(1209,522473087817105481),(1210,130300517498996),(1211,869298094524981415),(1212,63777379082260),(1213,522464289576222740),(1214,76171219038349435975631020),(1215,40136872591401),(1216,8412616116498780954676),(1217,8412616117598292582454),(1218,563017031415865413),(1219,9999917124),(1220,9002857885867559002276),(1221,1148555359906750654),(1222,1040433780048076967),(1223,554006529867948052),(1224,4353927053983474966566),(1225,563013732344176660),(1226,4612194980716322824252),(1227,869298644079460514),(1228,851279847053607069),(1229,105565801324718),(1230,8389287996),(1231,68725181546556),(1232,454910296977907782),(1233,4280027468455894876180),(1234,382843355278901268),(1235,9002839869819446468756),(1236,46732801359908),(1237,98966516178965),(1238,92368641007625),(1239,382843355748802580),(1240,118478493701241618152095750),(1241,30829305680793252013326340),(1242,4827785482278566801817606686490711),(1243,77078356133924276226678990),(1244,604184865207614355043260899365),(1245,1148557009711120574),(1246,531454996156563478),(1247,37783212016548397336371241),(1248,8560320698775009263749),(1249,1130533811484336284),(1250,69827377897573),(1251,68727664943205),(1252,454892702174330888),(1253,7674638263315883761806),(1254,68727261855795),(1255,454903698095939622),(1256,75566940623001156706558099),(1257,1040437078246473768),(1258,1108007568553975958),(1259,9003056068993060806820),(1260,68726255132717),(1261,1085498367650930864),(1262,1148524020133961878),(1263,40135395975206),(1264,14362632343),(1265,69825901289545),(1266,495452589698629654),(1267,7121298997548305105041),(1268,9408708775686396199057),(1269,8486403092793753395252),(1270,563012082607079492),(1271,569521334775998244401569923208),(1272,14362534021),(1273,631419243840446821342454792354),(1274,72544367589844177684594832),(1275,9298023809294114586780),(1276,9076770979996205965510),(1277,1040451924943102153),(1278,9076770979995400183955),(1279,972895730301067411),(1280,1148555360443490494),(1281,1148555358362935479),(1282,109960826789897),(1283,8449478083853432561812),(1284,869298643609600157),(1285,16980091061),(1286,454910297112084500),(1287,8412616123095850827796),(1288,531485236082286630),(1289,68726725320740),(1290,9076694401758298259591),(1291,55617266090229097007292517),(1292,1144046262788087982),(1293,38387490413869084560539692),(1294,454893802491289620),(1297,69827377684535),(1298,47834460635158),(1299,7121271975400449523869),(1300,132505514156118),(1301,1139548161054310509),(1302,132505648423119),(1303,119990241451739539671531524),(1304,9076870067985173766183),(1305,9076838540034976899143),(1306,4612208498113348403236),(1307,1144052858179518559),(1308,869299194036609191),(1309,68726255394893),(1310,8892199941622528925858),(1311,8523251547150365376687),(1312,68725181653069),(1313,463926292795432998),(1314,896281203945783334),(1315,16979763335),(1316,7121289990349184581777),(1317,69827377741886),(1318,69827377684542),(1319,9408708773487305965734),(1320,846777897163235461),(1321,846777897162416149),(1322,463922444504588329),(1323,16913170549),(1324,463922444504809545),(1325,1139548160853319868),(1326,463918595878494230),(1327,9076843046387410083975),(1328,62129655373895),(1329,572025879736934494),(1330,9408911461310067622054),(1331,1022420481855627428),(1332,8781690634858913120422),(1333,1085498367449571504),(1334,9408911461862038323366),(1335,1148536666665304214),(1336,8892371100950437871782),(1337,106115220627517),(1338,1071984270166507591),(1339,222657480679500),(1340,77077507372002411715928232),(1341,8523224525002509566087),(1342,1085473625417883821),(1343,9076653869361651949734),(1344,8449437547608159715461),(1345,9076874545743393079471),(1346,77078355904215403845820578),(1347,9076626847213997645974),(1348,69826907979835),(1349,8523251547150365401238),(1350,70126220906302428157116551),(1351,490917101146767368),(1352,572019282331623472),(1353,9408965512753543241791),(1354,74357940935336641697374386),(1355,1085464276951466120),(1356,56631627399206),(1357,572025880072347710),(1358,68727664902229),(1359,77078097884015240020369570),(1360,116558702747783),(1361,73753367372096930460573897),(1362,1139516821281816738),(1363,5172633490890096238072543470485671),(1364,9076870068535266418886),(1365,7969930299079092404295),(1366,77078097884006443725979810),(1367,9408947485154249990166),(1368,309519165997544756919897989124),(1369,9261364533069014925476),(1370,8855473082259450224692),(1371,9371972920119111884869),(1372,77077212183564285625335970),(1373,15302295669),(1374,454896551270432809),(1376,9334921797192467628177),(1377,572022030170824763),(1378,9002857885867424759941),(1379,3136320334185749331972),(1380,6936804533558808584265),(1381,88859811120683203371794438),(1382,1148557009710989502),(1383,869296994543485073),(1384,218256749289476),(1385,64875347238962),(1386,4685981958111746252841),(1387,463926292258414633),(1388,1148555360442638431),(1389,572022030170832951),(1390,69826907979831),(1391,1148550411634647238),(1392,37480722248671019093557292),(1393,522473088689348653),(1394,76473302878739515617616004),(1395,64875347238931),(1396,1148557008100319422),(1397,119860593426589),(1398,9002880406064719110308),(1399,531470389923471382),(1400,60480052543558),(1401,463924642386993193),(1402,4353895527687108616233),(1403,9408812373322977894601),(1404,119860593524928),(1405,454910296977907753),(1406,4353679326865501896711),(1407,1144034165945630846),(1408,7674750854955835465861),(1409,9076667383459068944534),(1410,9003096605238333579460),(1411,32988906012692),(1412,76774722469722402436710526),(1413,4612208498113348649028),(1414,13825999005),(1415,1747430194417139756),(1416,27203708975711765798486060),(1417,68727261855803),(1418,9408965508355497582782),(1419,4353940564784772931625),(1420,572024230804594735),(1421,73751559392992931148497044),(1422,504435047391412268),(1423,4280131069388460826629),(1424,314472437422483618816598573094),(1425,8523395679932775022793),(1426,9076901570639759335590),(1427,9002880406064719110292),(1428,77077913330981370322133154),(1429,981897982156111924),(1430,68726255427661),(1431,4280099517803394138117),(1432,9408974517205159870566),(1433,522476937315917860),(1434,59380540940324),(1435,39035414544391),(1436,106115557138556),(1437,1139516820879220884),(1438,860252403705200678),(1439,9408924972660920287408),(1440,522476937315917892),(1441,40134926188580),(1442,1139516820879220900),(1443,9408695262138332397718),(1445,1148550411634589886),(1446,56627600588807),(1447,9408924972110828986569),(1448,56631627014151),(1449,43985364631593),(1450,4612235521360849674285),(1451,30225949719762040749342724),(1452,302093037177446991626880040997),(1453,108312969494662),(1454,8707908163813708046500),(1455,55528558764037),(1456,60480052568102),(1457,7932969250889076744342),(1458,76170185763930494244798588),(1459,90714608631849),(1460,77077913371529712034717864),(1461,140200551833772),(1462,14610325770565971460142),(1463,1144020420103487600),(1464,572022031244574779),(1465,64874877435942),(1466,65894390187793823386845316),(1467,4353895502396998885398),(1468,15053047628335000698926),(1469,179776191578188),(1470,609133602644441523650890629287),(1471,2072768),(1472,68727262109756),(1473,74357830281905344559374511),(1474,495452590638030889),(1475,981902380337037398),(1476,7969961829224622252167),(1477,91811972677640),(1478,63777782014020),(1479,454903699236519941),(1480,959372835784401053),(1481,463901000940683272),(1482,1040453574143418569),(1483,70126220906306276918108296),(1484,72846304000439192561197192),(1485,7674638254518985408645),(1486,125357748953220),(1487,604183655912936430039030988932),(1488,75566940623003356736667826),(1489,116561655931045),(1490,74357129233564152391712914),(1491,109406306467881),(1492,906210194089666827543604756526),(1493,1085473625552068770),(1494,1783487578738401321),(1495,1098981675520925859),(1496,9261364504478491115668),(1497,14462706768234515324934),(1498,9076798001593969721415),(1499,9076798001593969074199),(1500,6789217039383924482121),(1501,9408708777335999340706),(1502,1085473625686343825),(1503,1098984424299995299),(1504,1080983771162443888),(1505,4280131069392286523469),(1506,7859209291242790887558),(1507,70125667467949770584162437),(1508,70125667463443971732283528),(1509,609136625549358428175966994566),(1510,8560262142083443769477),(1511,574473094970082798742581878982),(1512,73752444949314404689027219),(1514,36876591452319023630835731),(1515,77078245480486929828659406),(1516,56630687899667),(1517,67103352950434537419497510),(1518,73751411787513494544556165),(1519,7969916788280344584325),(1520,139654890217658),(1521,8191327264457543311495),(1522,69823657410009289765077124),(1523,454892702778294292),(1524,981902380201853007),(1525,9408663734191759081622),(1526,4353895526039519092809),(1527,563005485335814217),(1528,12027664488512367419431),(1529,4353895502396998729735),(1530,255033179546539802133392408580),(1531,531481387455881295),(1532,14462814868921438027822),(1533,1148538315999994054),(1534,722992045518114597826852093956),(1535,6778691589),(1536,981902380739747991),(1537,828762947890700311),(1538,122060287893705),(1539,563012083211083824),(1540,9408924972108614082722),(1541,103912238432372),(1542,454910296508121096),(1543,1035941177416278153),(1545,8892375604549595537584),(1546,1067416890140016708),(1547,4353940564784773193801),(1548,531458295094239270),(1549,69822679662614),(1550,38387490413871833339609132),(1551,4353895502396931825702),(1552,604183654732200676539210301572),(1553,73753367372096930460377261),(1554,55531042127945),(1555,9003074085041173471396),(1556,572025878461734974),(1557,6678478045741919027240),(1558,9408839397120100843670),(1559,25994783138088232987705348),(1561,572019281391935567),(1562,292182262348916477983153790980),(1563,631425893596514972658419826861),(1564,161084493905996),(1565,4353927053986092474441),(1566,47832446959624),(1567,604173076889564994062798725297),(1568,1035925232349929606),(1569,1085497268139270320),(1570,8449437547608159789189),(1571,4280131069391414001684),(1572,132506051084489),(1573,132506051076297),(1574,522469789684899860),(1575,522464291522641973),(1576,77078356151936474907336882),(1577,1148550411030347951),(1578,74357719601440902302261449),(1579,9408884439714182586569),(1580,1148555360108077278),(1581,8781695141208057897161),(1582,140203706147006),(1583,140203907473598),(1584,8523368657784919343254),(1585,70126147096801536703266948),(1587,8449581680390569533588),(1588,16980410468),(1589,72845197092193284243374244),(1590,5132046386948918391887741249437872),(1591,1148557008569901229),(1592,105011279749170),(1593,122060287893649),(1594,64875347238965),(1595,9002984002601856114836),(1596,106115221553215),(1597,8523276341),(1598,9076798002144061571207),(1599,76473561187228334476247204),(1600,4949482416688578056024804088381572),(1601,43985364615209),(1602,562982942461566996),(1603,91813382119446),(1604,140203907539145),(1605,572025879736934462),(1606,6644473876),(1608,283753167957860360),(1609,1135039063399170237),(1610,9076798003793396162695),(1611,7674768869354344947848),(1612,10846928735012546469897),(1613,1062977070777794597),(1614,1049465172316979241),(1615,9408924972659376775344),(1616,9076798003793396162710),(1617,1148557007630377143),(1618,8892375597402300121224),(1619,70126220762173494038659208),(1620,7932955736241568268438),(1621,13503584177088541343783),(1622,9408708773487305867414),(1623,8523224525002509721750),(1624,8449437548707872800916),(1625,238717171281231877),(1626,16980181064),(1627,1031424932129874068),(1628,69822882502617717389164677),(1629,65289853509024612403519621),(1630,586853704731496090487578239174),(1631,531476438915366931),(1632,981901280825409620),(1633,1144046262788145329),(1634,2353007127724150120384974609760260),(1635,8523251547150365376678),(1636,531472588476825619),(1637,9408911461862038323398),(1638,9076622340864583655447),(1639,9408699766837807055016),(1640,161082346160172),(1641,563013729055580196),(1642,727944410211952903635519995910),(1643,1040457421293019305),(1644,959366236768223379),(1645,119860794826887),(1646,423386197889835030),(1647,51682885484599),(1648,8523538514),(1649,6308946005),(1650,73752924623204367514050724),(1651,2140029502323630850052),(1652,563013728652902445),(1653,131957436235919),(1654,9261373516625749663919),(1655,4612235521359306440781),(1656,68727262249011),(1657,51682885427238),(1658,17047142519),(1659,14362787959),(1660,4612208498113482891300),(1661,68727262249051),(1662,2535588436701749188387380054360070),(1663,1148536116573946006),(1664,62127776063527),(1665,9408879915220948369577),(1666,563012082606710825),(1667,999917878961823879),(1668,999917878961578119),(1669,2353039319001465177594693394219044),(1671,8523726935),(1672,64877293658194),(1673,4686004479955556556822),(1674,1112492474403037348),(1675,572013781216206870),(1676,119860794368133),(1677,277332120254906584634660798468),(1678,9076870067985376010409),(1679,8412679160296561352741),(1680,2353007120167293719528285115924486),(1681,17531416839961858464342022),(1682,1107989974287311011),(1683,7121271971552024608925),(1684,4353927053983005065238),(1685,4353927053983005089814),(1686,999917878961954963),(1687,4280099517803394310164),(1688,8560118009301034123397),(1689,17047535735),(1690,116558701961237),(1691,4503229787095005882048728666259588),(1692,130305081458861),(1693,8707908163811694452869),(1694,4686022498755535536207),(1695,218254601764868),(1696,9002857885317668872356),(1697,8560329705974398263431),(1698,10773389486384832880644),(1699,631424986976139917556459077794),(1700,222854899623056136557652131844),(1701,1148555360108077246),(1702,40135395975204),(1703,201764276387884),(1704,1035941177416278183),(1705,279808000370424894123485380652),(1706,46732801130504),(1707,5704925237),(1708,572025879938302012),(1709,162179173105668),(1710,2393579378500255266307510307438596),(1711,1148550411634647206),(1712,34156176249234388490338350),(1713,1071983720276615337),(1714,609136019573626447386241253544),(1715,116006262054932),(1716,105010273116201),(1717,1148555358832697527),(1718,963883583378350217),(1719,4353927053984011837481),(1720,454892702644117512),(1721,2140070035821533782020),(1722,14646962515047495122948),(1723,405368501919383624),(1724,35061985066637684430241798),(1725,143617668984422448746939432964),(1727,30226244885681618611650564),(1728,522473088219783241),(1729,4280099542544754745349),(1730,463926292795170823),(1731,35062907538965853551075369),(1732,734156016010969188),(1733,8389607484),(1734,13429734148748914294845),(1735,65894058146388948185825332),(1736,1787951593262489606),(1737,238713322789208069),(1738,563013732343963701),(1739,869299193969508521),(1740,69827377356839),(1741,14610393325660497461292),(1742,274751466596843564),(1743,27203708975712865108738092),(1744,563013732343971891),(1745,1035947774888738918),(1747,1085495067505197167),(1749,1085473625216458909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2286336815f0a01 0x101c17d830906d5 0x79a203c2c906d7 0x101a474c243049a) (w 0xcdc34682c91a4a 0x23fe66b8846880f 0x259e336815f1a81 0x22a250fc51d19a9)) (q (w 0x1c5450f436986d2 0x6c00b801c943f 0x1a642664a218022 0x117c2bd860e957f) (w 0xde01b8ce29693 0x79a0edc01703b5 0x9b46574bd38662 0x32bc324885c9823))) (q (q (w 0x61e10a81869863 0x331a01bc503006d 0x2d143f74c658326 0xdc6714c8f8272) (w 0x32be17581e6806f 0x2f4a66ac0650381 0x2ebc10d4bd3866a 0xd946a4421b8cd2)) (q (w 0x30c06486fa99c7 0x35062e286d49a1b 0x1a4466b8a191a39 0x35260f9827e9a3b) (w 0x30c26bec5c50bf5 0x7c40a94c318ae2 0x289c11f8a089b4b 0x1df42b14da988d2)))) (q (q (q (w 0x36b650c855e8efb 0xde6229837907bd 0x8746d7c1f51b39 0x2efe5df87ca9b63) (w 0x18326d9c5d50abd 0x10441c34db58bb6 0x36e62dd855e9b6f 0xfaa6ddcb191af9)) (q (w 0xf409a4dbd9a1a 0x1b5209ac5410a7a 0x5fc2a74dbf8c4a 0x165c3f44dc18b82) (w 0x137c275801a8fd3 0x1e8c18688109b87 0x180421085fa861b 0x371e18782989b8b))) (q (q (w 0x1f2a6e4c387127d 0x1a2449c4dcb991e 0x370c4a34dcd8bba 0x2caa4a3c4eb09be) (w 0x43a6e7c4dd09d2 0x17741dd4dd180d2 0x375601589ae9ba7 0x375e317863b0a81)) (q (w 0x329a6ecca1506ad 0x14a42454ca78ada 0x32b61648cac8a53 0x36a26edc4550c21) (w 0x32f46214da98592 0x37762d48610997b 0xae26efc6210dad 0x64c6b18d1d045e))))) (q (q (q (q (w 0x378e66881529bc3 0xb546f2c1f106e1 0x22ae33f88aa9bcf 0x129a2a2c1470a89) (w 0x129e33f84a101c2 0x1b8a637cc6f116d 0x10e45664de98bbe 0xd3a6f5c6a10dc6)) (q (w 0x1c5c5d64ded959e 0x76a6f7cacb0362 0x25dc6b24df189ba 0x1a0c29c4df38576) (w 0x37d60ff816a8a73 0x199429d8ae50a81 0xdfc0b4854095cb 0x31fe3328c7e9bef))) (q (q (w 0x158a6fcc5df0abd 0x117c3864dad9b5a 0x4400b875e8e1b 0xb2427d4dfb8036) (w 0x23bc6d288bc89f7 0x1f1c1648a4e9b4b 0x37fe42a8baa9bfb 0x380626e84e915f1)) (q (w 0x1a240f3898d1bf1 0x252e1bb894a931b 0x181a62ac5d318a9 0x7e429e45db8bb6) (w 0x13a46f841f987ae 0x309e2b48c2687af 0x96a4ddc5e91375 0x96e053809f044a)))) (q (q (q (w 0x26ea0c4cd5b0311 0x346401649bb9bd6 0x37c60ff85429ab7 0x354a6fcc5df0f39) (w 0x50c13f4d538b7e 0x38160ba81ae9c07 0x2ee05d84d70901 0x135e139895705d6)) (q (w 0x27ea703c06b035d 0x144461649fb8982 0x4be347812e985b 0x3322608c2c71821) (w 0x19d44764cc98d0e 0x2576328895c9c13 0x37da07bc68701ed 0x1a445c14df78cda))) (q (q (w 0x31562b78c549707 0x344261fc343187d 0x19845974d1188de 0x30ee3418c3a965f) (w 0x351a45dc6631175 0x1a146b74d478d1a 0x360e32f8d829adf 0x3602174c65d05d1)) (q (w 0x196451a4d818cbe 0x11a61648468946b 0xe6210dc2cb0435 0x1a146e043998d0e) (w 0x33a632e8ce89b83 0x25ea677c65b19dd 0x1a1c4b8497b8cc6 0x65e136819692e3)))))) (q (q (q (q (q (w 0x31b253cc2c514f1 0x5fc60f4c6d8e1a 0x382e32f8530983f 0x344a3f3c6870fcd) (w 0x1b3c3644d138cea 0x1b3e34188968d93 0x285a0b6c00f02d9 0x1ac467e48978ca6)) (q (w 0xe34380028d63 0x30fa50bcac71989 0x11c17a4c3f858a 0x86e183821a85eb) (w 0x5b260fc685183d 0x196c50b416d8d12 0x28361b18a0c942f 0x33161ae838f07b9))) (q (q (w 0x18e631c86450585 0x4267ec1f50bf5 0x173a706c4530892 0x338c24545cf9a9e) (w 0x383e0a382829a9f 0xcfa708c69d0509 0xc5618a89bb05be 0x363a19fcd610a59)) (q (w 0x143c28488610036 0x23a44b4898c90c3 0x1fcc2e88a6c91d3 0x26324ddc13b027e) (w 0x2464663864904e6 0x8bc68e4a6d8326 0x99613282829b1f 0xafa709c5d50c1d)))) (q (q (q (w 0x79a70ac13d0276 0x13a46604e178332 0x15ac4994e1989ba 0x88c0f34e1b8a42) (w 0x64c34887c88447 0x387627687ac8f93 0xd5c42e4e1f89ca 0x363c6b1485d86b6)) (q (w 0x388627288409b1f 0x214266accd5021d 0x1d4a711c27d029a 0x1284517846f0c2e) (w 0x246413982c29c4b 0x38a613182809c4f 0xc7c2b38649198d 0xad445c838f0b76))) (q (q (w 0x38ae34884a1093e 0x344c2dd8a7512e1 0x29d60798c8701e6 0x1f9c0f882d50f69) (w 0xaa461e8929042a 0x1a1c130890311a6 0x198469747b581e6 0x5c00d8354990f)) (q (w 0x34be1c2838107fe 0xad4517842516d9 0x387a5b6c67f093e 0x1bc44d84e2d806e) (w 0x38be39e83729363 0x22e2718c4030799 0x2db415a84a1043a 0x5dc0674b6d8cfe))))) (q (q (q (q (w 0x5240a180029c67 0x11bc250400384c2 0x166c6cd4e3589f2 0x2eb422186010bfe) (w 0x3ec517459b8ea6 0x11c41f940fb8de6 0xca40b9894e87e7 0x1b64519849c9b37)) (q (w 0x10cc00b48b99172 0x3fc57e4a338816 0x1b2637c86c881ff 0x309a57ec42b16f1) (w 0x5e45b94b798cca 0x38e61308b769c6f 0x27863e389e117d5 0x38ee31e864b0575))) (q (q (w 0xd2a71ec11305d5 0x193271fc2550596 0x190452d4e4188ee 0x39161078b1c9c87) (w 0xbf45528bab1b69 0x36d62848c5885fb 0x14c2723c35d12fd 0x31720a5c14b06ce)) (q (w 0x1f9c37c43678672 0x5e41cb83d28a63 0xd9e2f1836687a7 0x178e09e813b1bf9) (w 0x1cd23f3c5bb13c9 0x3cc4b889e5063e 0x39262f6860c9bfb 0x3732725c0bf021d)))) (q (q (q (w 0x1a1c1e94dcd8a1e 0x37f427b849e87a7 0xc7c0994dfd81e6 0x16f43298d869c9b) (w 0x282c1864d879522 0x10b431184a6861b 0x10b431188aa894f 0x282e2c7853a9157)) (q (w 0x1f0a727c19d198d 0x74c39c4baf975e 0x1c2c011815483a7 0x5e4392871f0356) (w 0x16f469547398b82 0x28bc07a80fa9a57 0x3ee11c828481eb 0x172e369821d0b95))) (q (q (w 0x702155c1710555 0xcb436c4a2f84a6 0x38961c88e249ca3 0x2fe247fc8ff104d) (w 0x30ec521872d0432 0xf2c01283729487 0xe5c6fe4bf9879e 0x31c06086fa9ca7)) (q (w 0x395e1cb897e9cab 0x35fa073c0e70e85 0x6c4221817b0056 0x1cc72b8b5313be) (w 0xf726bfc39717b2 0xa7a72cc3e700ae 0x297214fcd130d9a 0x1bc5c746cd95de))))))) (q (q (q (q (q (q (w 0x3c41cf849e95df 0x32fe2388cbe971f 0x35761cb8bd91ab9 0xa864f282a10aa5) (w 0x25c44f286d1093d 0x1bc1e64e5b81e6 0x3896712849e9cbb 0x64c163869114fd)) (q (w 0x397e1c2854294ff 0x397a15bc073056d 0x1bdc3934e5f82d2 0x398621b85e88e4f) (w 0x18e425d822d0ab6 0x1a3437286e70c86 0x143426084b09cc7 0x15744b481e69ccb))) (q (q (w 0x190435386a91706 0xcdc2e88c091316 0x280c3218e6492d3 0xb1c0e14e678d26) (w 0xebc2b985629cd3 0x382e1b18e0a9cd7 0x12c2736c0d91501 0x2aa2737c475097a)) (q (w 0x18d42584e718ba6 0x24de49b84889ce7 0x12726bdc1731af5 0x12765fb841f0c4e) (w 0x31c6bd8ad10551 0x28e273ac2610182 0x3a437d4a398452 0x245a73bc3eb01c6)))) (q (q (q (w 0x311c40d49178592 0x4fc3264c479302 0x18c1614e79827a 0x205c01b88189cf7) (w 0x2c963178b249cfb 0x1d8273fc5091ad5 0xb1414d4e81806e 0x291c3bb429b89f6)) (q (w 0xaec15c86930166 0xd2c6ff825d12ee 0x9b4183816517a6 0x2b0459d8b450076) (w 0xee3578c8f058a 0x6c2523c3a90961 0x52403989c9041e 0x2cee3ed84fa9583))) (q (q (w 0x3352741c3631681 0x1dfa66ac13b0272 0x32c0708cd504a6 0x546e587c3125e) (w 0x1abc27d8019001e 0x13ee1648e1f053a 0x2cea66ac3f90da9 0x13ee70f803709f6)) (q (w 0x1eba59dc6751115 0x387c01b8dcb89da 0x3a1e01b87ae9d0b 0x291e28584c1148d) (w 0x2f8c6968bcd06b1 0x130422483a9148e 0x1232744c50b0d26 0x5244bd4e8b9356))))) (q (q (q (q (w 0x26ac74589811d1b 0xa6a745c7a10f62 0x387c3578e8b191e 0x385a14dc4ed09f6) (w 0x323e29085670276 0x26b64d68a050ff9 0x350270bc4ed0f45 0x1cc3d54e8b865a)) (q (w 0x106c6714e8f821e 0x11ac0748cb51442 0x3a3c2468489015e 0x13a432a84dd0f42) (w 0xa6c01d84ed1356 0xee70f803709f6 0x2be260850b1809 0x13a405784ed1441))) (q (q (w 0x3a1401d829b89ba 0xd545ba83e08077 0x6c0088bc11b46 0x330227dc4c1002e) (w 0x159a602cb87006e 0x330634784b10c8e 0x24e26d1c6470961 0x5c1de49398d16)) (q (w 0x1a145bb4e85885e 0x9843e04b7784c2 0x31ce2858c728f83 0x3992739c62f1ce5) (w 0x31ec3bc4e658d16 0x4144754e8f8076 0x86c0ed4e918982 0x1de426e832b11aa)))) (q (q (q (w 0x4142594e938076 0x3a3c74987cc9d2b 0x3a3e01d8e910f52 0x205a748c76f07ea) (w 0x5a749c6550cae 0x13747488e97815e 0xffc08284b89d23 0x3a5c1ac4e99802a)) (q (w 0x137401d8e991d22 0x6c0088e9189d2 0x3a6600581049d2f 0x1af230cc61919e1) (w 0x332a35cc6b90c26 0xd5235ec5dd076a 0x2b32678c1030202 0x357a566c68b0a1a))) (q (q (w 0x380a74dcadf00c6 0x192c63b4e0385e2 0x163c35c4e9d8c6e 0x9d408080bc9d3f) (w 0xd642584ea188fa 0xdc4164ea386ae 0xdc4214ea5905e 0x168a710ce211d4f)) (q (w 0x2eaa2d1c42b0ed2 0x35941a88ea984e6 0x279456c849e9d57 0x3ab6504834c95b3) (w 0x13e623784f914b1 0x158a4a0c0331281 0xebc757c13b027e 0x39f2758c7db0d1e)))))) (q (q (q (q (q (w 0x137c1ff4eb389ca 0x2ccc0f781aa9d6b 0x2b46174eb7828a 0x1c9415182a5008e) (w 0x5e433d8c1f0b12 0x4fc09d8a68815b 0x2de62d28b7894d3 0x199e23a86671cf1)) (q (w 0x1df2617c4eb1d69 0x1df609f813b002a 0x3ad62c885f717f1 0x24e2333c6a10ccd) (w 0xdc3eb4eb98a1a 0x4fc09c8b5c9d77 0x2fdc1c983ca96bb 0x199e34586669d7b))) (q (q (w 0xa1275fc5af0a85 0xe6c2a94ec18846 0x1222761c6850302 0x15d44994ec588da) (w 0x12ea499c13f0272 0x300c4f24ec7877a 0x1222601c5bd1916 0x4e44eb4ec9933a)) (q (w 0x14f42db89d7827e 0x3b2e09f813903ae 0x162a393c7270475 0x165c45a458b8196) (w 0x1cc3ab48b586be 0x2dee5bd83a29d9b 0x2fc62a78bf10a99 0x3b3e5f580eb0ef1)))) (q (q (q (w 0x15ac70d8ebb1d61 0x19444c94ebb8272 0x31c0608ce69327 0x321c701817705de) (w 0x52456089c9128a 0x198613080730cc2 0x12d24e4c50d13a9 0x35c18c4ac1820a)) (q (w 0x4f40eb8baf052e 0xc663e181e30272 0x1de4673c2c5149d 0x6433a867b0fe6) (w 0x4ec00a800f027a 0x3b4e2c7895c9da3 0x5400c800f0039 0x3b2632a8ec89dab))) (q (q (w 0x3b2276bc441158d 0x4e409e8299017e 0x18d45238c2e9d93 0x3b541828ec90c5e) (w 0x6d603981b49d93 0xb2c05f87790eae 0x19b45d7829915da 0x4e409e89950fbe)) (q (w 0x1d7c76a830504f2 0x3c3eb87cb1d92 0x3672764c019002a 0x34a276cc239183e) (w 0x6ac08581f10e72 0x5e460c8ed90e4a 0x6d43af473984f2 0x1d5c39c87e31d76))))) (q (q (q (q (w 0x3b4457682cb0ef2 0x4f414c80bf0a4a 0xbb43368baf0272 0x6400782791d92) (w 0x640078763002a 0x164430c4739802a 0x640078762975f 0x4e45174ed9802a)) (q (w 0x2fc4c94a2f8276 0x164417681390522 0x5400c800f0eb2 0x3b762c889929db7) (w 0xc7c1958a010fe5 0x3b7e3188a0195a6 0x2fc5d782990c5e 0x3b6c16287791dba))) (q (q (w 0x4e409e8ed91da2 0x3c00c875905da 0x1f5c7648739002a 0x1ce427687ee8e73) (w 0x1ce676a84e71daa 0x35c14c83050ec5 0x4f401b87610cde 0x6439c87db0272)) (q (w 0x1ce676a8015001e 0xdc3b084e70f3d 0x2ebe00a8019001e 0x3b2627184db07fd) (w 0x3aec3ab8d050eb1 0x1f3409f813b1cd6 0x2ebc3bb868b0e72 0x39ae00a8019001e)))) (q (q (q (w 0x189c506827b1469 0xd8c768c9ed132a 0x3c39c87cd1dab 0x3b2a76dc0150032) (w 0x15b433d82611dbe 0x3b3a765c68b0bc6 0x32c039810f01c2 0x3b6c3ef8ecb0eae)) (q (w 0x17bc3f78e6b0ebe 0x1f3409d813d03ae 0x3c5d787770e72 0x1de2735c0150032) (w 0x6ee6518acd0376 0x190c3738e610975 0x4145698a01063e 0x64286868b03ba))) (q (q (w 0x17bc130829d002a 0x1ce43e687a90cee 0x640078baf0eee 0x1cc3af4a01802a) (w 0x3842f4810f015e 0xcdc5f587570dce 0x32c50087790bc6 0x4f40eb85ef1cd6)) (q (w 0x6ec28681dd0276 0x1ce43e68baf0eee 0x1d8c00c800f002a 0x5400c800f0fae) (w 0x178e19b86e68377 0x2e5452385e9020a 0x11d40ee80150032 0x2756345850d13aa)))))))) (q (q (q (q (q (q (q (w 0xef456084370bc5 0x3b222f1c50d0d16 0x17bc4ea85e3076a 0x14347378475097a) (w 0x2ebc3bb81bb0d16 0x3b6400a8019001e 0x6ec63d87f28377 0x6400787390f9a)) (q (w 0x136c35649d5802a 0x78c23a866b1cf2 0x292c03983c683c7 0xb0c164831f0eae) (w 0x4ec3bc8693125e 0x3c00c8015027a 0x1efc1648a2e878f 0x384087806500e6))) (q (q (w 0x6ec3f9877f078e 0xec3f78baf0eee 0x1f3406589d50ef2 0x5400c800f0e72) (w 0x322c0958a628e73 0x1f4c75d87a9125f 0x1fcc0f187d70e72 0xec3f786930376)) (q (w 0x2ebc3bb89d50ef2 0x78e0078019002a 0x1a5c0f189c70eb1 0x27543bc803b0fde) (w 0x6400781bb0fe6 0x640078763002a 0x1a3c3d441bb802a 0xcac3bc41e39916)))) (q (q (q (w 0x1be24eac6930e73 0x1d92500c0c30192 0x19ac24b4a2f9d1e 0xc145034ac1897a) (w 0x1d8406587cd1442 0x43a503c0bf1582 0xcac3bc8a070246 0x15b43af875700e6)) (q (w 0x2be41ac83550ad6 0x6ec1f783fb07ea 0x157411685ea975f 0x27143b24ca38ac6) (w 0xfec57c83591d1e 0x1ce40c9858507de 0x27546518baf0eb2 0x6ec1ab83f50d8e))) (q (q (w 0x28ba730c5ef06b6 0x130425884f71c12 0xfec57c83590b0a 0x39842b385bb07de) (w 0x1b1c4ea8ca3175e 0xd6c0dd835707ea 0xfec57c8d970bde 0x159c661831f07de)) (q (w 0xd6c4ea83571cc2 0x17bc0dd83f50d8e 0x4ac70447398e72 0x1de401d876513ab) (w 0xfec1fa8af90656 0x1ea42de81bb07de 0x1cc6aa47398e72 0x2be4182801c945f))))) (q (q (q (q (w 0x6ec1f783fb07ea 0x13dc0f184b0975f 0x6ec1ac83571496 0x277a0f1c7650e72) (w 0x64c1a48757046a 0x1d7c08282c50566 0x159c25d81710982 0x322c2dd87a90d1e)) (q (w 0x78c52584f70daa 0xd5c1ad87650d2e 0xfec1fa8af906b2 0x19d439c81bb07de) (w 0x13b400e41e3975e 0x12f425941e383c6 0x1b5431282a701c2 0x13dc1ab86930ef2))) (q (q (w 0x6ec33a85bd1246 0xace39c868f0f52 0x1d7c57380cb1a9d 0x108c15987611d22) (w 0x1a744a7854d0302 0x1f3430986210c46 0x1d940f189230daa 0x1de43d485bd11f6)) (q (w 0xfd457c86930d1e 0x1b1c0dd83ef07f6 0x43a159c6750e72 0x64c065875f1d9a) (w 0x12ec2b384c101c2 0x13dc2dd87a90962 0x1d9452588fb1916 0xd6c63a87790076)))) (q (q (q (w 0xfd457c835906ae 0x1ce40dd83ef07f6 0x19d40f187cd0566 0x292c272876483c7) (w 0x1ce40f1876109ee 0xacc0f187611cde 0x1dba0f1c1bb06ae 0x1d5a159c1e30a1a)) (q (w 0x43c0398a21080e 0x1d7c0708105140e 0xfd457c83551cca 0xacc25d83ef07f6) (w 0x1a2c0dd835906ae 0x255239cc1e30ede 0xec082495586c6 0x1d844aa85910eca))) (q (q (w 0x2be473284bd0ebe 0x12ec1f783fb07ea 0xd641ab82b30962 0x78c3b7868b0376) (w 0x20f20f1c7390eb2 0x139c00e42b38b22 0x20f62de85388e73 0xdc503c7390ec1)) (q (w 0xfbc1fa81e3170e 0x31f25d7c1bb07f6 0x23a46654d4f8a0e 0x15c432086a70d52) (w 0x128a474cc590ba2 0x6a665c61b0c46 0x14841da864d09b2 0x15042b48c929b2f)))))) (q (q (q (q (q (w 0x5a472f82c51636 0x32dc1368a81070a 0x270c2a143858a42 0xb9a58dc2871387) (w 0x390265bccd908f2 0x170c7044e618d4e 0x184c4b9487990f2 0x17c52749738c46)) (q (w 0x39ae13682c513ba 0x33a73cc0c10de1 0x2af2067c0f711a6 0x1f7424340f7939a) (w 0x1a0c6ae47dd8cbe 0x39c24e6c06f00d2 0xfc24b4d5d876a 0x318e1bd8c62807f))) (q (q (w 0x2822738c5a70a75 0x318c6334245848a 0x33e632e8cf898c7 0x79a747c0c11365) (w 0x3a12748c8c704e6 0x3a1628c84db09c6 0x21fc75dc4e70f75 0x2e4e0398b929d97)) (q (w 0x2344154821517e9 0x2c260808b089d9b 0x27e634783b513f1 0x2f42767c4db0021) (w 0x148442d4bd18cde 0x2cc05b811a9db3 0x135626a8116816f 0x183a5e8c47917a1)))) (q (q (q (w 0x4ac24f4edb88c6 0x26cc770c04d1dbf 0x3b961778d7a9dc7 0x251470180c1018e) (w 0x98432882a91206 0x3ba620183729dcf 0x70a650c5071941 0xf82775c2cb04aa)) (q (w 0xc1c6494eed875e 0x7b40f5827c9ddf 0x376e2d68dda9de3 0x2dd65ba83a90021) (w 0x2caa779c4db1655 0x26a77ac45b08a2 0x27d43714ef78462 0x1ef63de856693eb))) (q (q (w 0x342a77cc22f03cd 0x2c06d4efb828a 0x3bfe5168dce9dfb 0x3c0608181010f99) (w 0x251a781cef50f05 0x10fc28c4f05945a 0x3c265e687cc9e0f 0x3122785c38f11c5)) (q (w 0x14e4704881509ee 0x3c3624c8eb31046 0x25b4787c4650f05 0x205c2718f0d0b76) (w 0x147424c8eb3006e 0x33ea4b6c81d1036 0x1bcc30387530b1e 0x52c2dd85c7087e))))) (q (q (q (q (w 0x2f645f78c3b16a6 0x1474261881513d6 0xdc40b896d103a 0x20743fa881b1b0a) (w 0x126475988230ca2 0x25b62c88d868297 0x1fd440d814b1042 0x12647598823103a)) (q (w 0x27ac75a8d7e8297 0x205c40e84c3102a 0x146426d8f029877 0x1d4c39f895d1876) (w 0x298c04c84f709fe 0x1a5c4108ab51216 0x194440e8037102e 0x26624c8eb31046))) (q (q (w 0x146426185391029 0x3acc4118e0909ee 0x16ec01b88170932 0x184430381f90a36) (w 0x3b4c01b88170cd6 0x52c29280991e1e 0x3acc411881d0fea 0x81c77c40998932)) (q (w 0x52e16f86110c1e 0xa7a61dc50311d9 0xad4694849b0a92 0xb2440780f31cb6) (w 0x3acc41186510cfa 0x129c407429f8932 0x208455a829f1256 0x382214fc503103a)))) (q (q (q (w 0x9545a482b58b76 0x3b44618815053e 0x208c40e80990a06 0x300a04cc4991d66) (w 0x2a4214fc55302e2 0x14143f4828516aa 0x298c196832509fa 0x1a5c32888fb1216)) (q (w 0x126e4108ab5103a 0x1fd433e80eb1a55 0x126c411803b101e 0x1bba24dc81d1042) (w 0x138c7794a6382f2 0x34ae25e8a2d16ab 0xd3c6ce82351c09 0x1acc17682d503ea))) (q (q (w 0x1a5c47d831f0d6e 0x292a6bfc7f500e6 0xb4c5d54d85824a 0x163c0fa86091b3a) (w 0x16ec2e486b70d66 0x3c1426088151afe 0x1a5c40c87c30f46 0x181c12385ec9aff)) (q (w 0x34ac7498d7e9b0f 0x207404c88190936 0xbf46ff86109aff 0x208c4708dcf089e) (w 0x149424d85ef1afe 0x9643c142fd8f86 0x8bc60a86088937 0x130440b8aa51302))))))) (q (q (q (q (q (q (w 0x3bfc695835306a2 0x1f0c01d82cd0936 0x238640d851d1576 0x2a9641186971815) (w 0x312c2c78e831029 0x292c2dd84f70c12 0x18261a7831f11f6 0x2a943048d2b102d)) (q (w 0x206447088231036 0x207417e8abb0132 0xec40740998936 0x20844b6882315aa) (w 0x1fd417e881b0132 0x7ac5994099903a 0xbf632985951522 0x14f42a084131281))) (q (q (w 0x28241a7459582c2 0x23861338d7a8c13 0xd2a218c4310a31 0x25cc54e49419d52) (w 0xc8c1948d9c92db 0x2a766c3861092e7 0xebc40a898112fd 0x17544be4aa5871e)) (q (w 0x1e8a56aca090612 0x8e43004c159412 0x35fe4e3881a9a57 0x91651382451491) (w 0x209401b850d1031 0x10446f885809b0f 0x312c1a78df18c22 0x175c59585ad08b2)))) (q (q (q (w 0x1b9c31886410d4e 0xcdc6c381b71ad6 0x209401b88190f86 0x35a41a84dff834a) (w 0x6946ff880f059a 0xd4a24dc49b103a 0x75419b82cd182a 0x17446c386db0dce)) (q (w 0x2094345849b1812 0xdc40c81a50f86 0x23ec0968e088937 0x304e22a8c12825b) (w 0x357205ec2770179 0x27e45aa42778d1e 0xef260ac4bd08ea 0x3bda1decbfb192a))) (q (q (w 0x1a4379443b8876 0x3a6c1dd4bfb80de 0x27ec5954c9595be 0x11443c14d5d8892) (w 0x2cac26f87a29b0f 0xaa26c3c40d1b0e 0x37fe315846d1af6 0x38161958ab511f5)) (q (w 0x22fa754c32b11f5 0x10cc21788bf9192 0x1cfe39f8bf89d6b 0x2b6a5fcc51d13d9) (w 0x2fca56dc32b0cea 0x31bc6f54bf38e0a 0x3bc1544c6f8d16 0x12c41c7854c9bd7))))) (q (q (q (q (w 0x158a779c4670c4e 0xebc290856b045a 0x8b62f285eb0d1e 0xd3a2f2c50d136d) (w 0x144c49c49b784b2 0x9c24549398bae 0x9da77bc15506ca 0x172c36b42778ad2)) (q (w 0x3be61d383cc8b97 0xb543598db11c11 0x236634b8a4b11b2 0x350e290856d1a85) (w 0xff26d8cd870a31 0x1a2c36d43fd8192 0x3bfe67184868db7 0xafa630c3b918c1))) (q (q (w 0x3c0e34982750202 0x36c21eac25907a9 0x15dc3054f058a1a 0x3c360f885328c17) (w 0x3bf2788c4e70f45 0x2b9c7194efd8026 0x3ac4074f138546 0x35663288d589e2b)) (q (w 0x17aa78bc6a717ad 0x10541c34f19845e 0x164462340398072 0x254c50644159036) (w 0x39e24a9c3630b22 0x14c3b04c47818e 0x127273cc0b3005e 0x7ec111449d883a)))) (q (q (q (w 0x11f4082422385be 0x14342588a6f1e37 0xf6c6074f1d8d16 0x16121edc435096e) (w 0x5c42b085670a42 0xf342fa838f035e 0x1cc0d283c31906 0x12de0b88db8886b)) (q (w 0x2cea4d6c9ad021d 0x38c69f4b3b8cf2 0x21f401b8888981f 0x122c3158be69a7f) (w 0x1a441d988b297cf 0x3c7e23f89309b73 0xab448c8f190abd 0x9b434884d7052a))) (q (q (w 0xa5415886fc9e43 0x8bc1614f2384da 0x1a440cc879d1e4b 0xeec5518f209e4f) (w 0xb0c21b82df0036 0x9b4290869110b6 0x76400c80130cda 0x2d423e84790c86)) (q (w 0xa52790c47f0172 0xb7e13682df055a 0x3ca62db8c550035 0x150429e8413070e) (w 0x135c5458301050e 0x3433685210d22 0x11f423c864303b2 0x157a23fc47f0172)))))) (q (q (q (q (q (w 0x2d423f82df1e42 0xb7e33685210d22 0x40400d8aa30775 0x157c16184371432) (w 0xb94355801310b6 0x9b416f864d12de 0x6433686910a42 0x3ca223fc1d903be)) (q (w 0x4d42a0853d0826 0x34c0598a8b0516 0x1aac172847f1e46 0x193417386a505c2) (w 0x148434881d905be 0x1ab216fc66d04da 0x6a23fc3f718ae 0x4d4326847f09a6))) (q (q (w 0x81c14c80d3016a 0x1c2a0853d0826 0x1a440cc81e702ca 0x64336826d0a42) (w 0x16a478c447f85be 0x79c14586df0a7a 0x3c9c16182bf0c9a 0x19b413680b3016a)) (q (w 0x216c21b82df0032 0x1a44290847f0abe 0x14f41038298816b 0x6a26bc66d02ca) (w 0x19345f0894b0d46 0x3c9c08080b90776 0x2d426b81e71bf2 0x11fc42d855f086e)))) (q (q (q (w 0x1a44009801905be 0x2d6336826d0a42 0xa640f384811529 0xeec09a85a907ee) (w 0x2c0b48df70a7a 0x36dc29d40b98cda 0xedc79385eb0b4a 0x67442d855f00c2)) (q (w 0x19b413686911b72 0xdc3bb42df8a42 0x2d416f8761076f 0x3c9c4a1829885bf) (w 0x5a46fb89f1026a 0x19b4136852105be 0x6ec5bc87ea85bf 0xb7e16f847f8272))) (q (q (w 0x1fba351c03710fd 0xc040f3447f88fe 0xe0c26b82990b6e 0x2e42a0853d026a) (w 0x6741ab81691bee 0x157c2ae879d0276 0x19b413685210d22 0x250c65740b9816a)) (q (w 0x1a842ef89190176 0x148400382df18a2 0x1e05c866d04da 0x5a45ad8db9070d) (w 0xfc42db893f0a7a 0x1a444b7864d0902 0x2d4336826d0a42 0x2ee05c85d1000e))))) (q (q (q (q (w 0xf409a8db906a9 0x14840b284d70a82 0xb7e05a866d04da 0xb9432684d10901) (w 0x67442d80610586 0x19b413685210d22 0x19fc61d46ab816a 0x1aac3bb876f0eca)) (q (w 0x1c05c85bb016a 0x2ee16f80bb03ce 0x174c32684d10021 0xe0c14c85b705c2) (w 0x37dc2a0853d026a 0x1a440f380bb02d2 0x2e4336826d0a42 0xeea003c2df000e))) (q (q (w 0x216c03083571bee 0x1c0cc85e11e4e 0x2e405a826d0a42 0x23ec6668a24800f) (w 0x1f5c757847f071e 0x4ec0dd8d890fb6 0x149405c85bb000e 0x1e13686910a8e)) (q (w 0x6ec3f589330ef9 0x2ee3368c228173 0x11dc6978e71002d 0x18416182e50c9a) (w 0x19b4136855b0776 0x14845c180bb03ce 0x174c34880070172 0x13465a1875688ff)))) (q (q (q (w 0x5c40a081690ebe 0x27041aa46ab833a 0x335c355477d8a82 0x11fc2b1819d0efa) (w 0x2e4290866d016a 0x1df223fc691000e 0x15740ce835702d2 0x2d433685210abe)) (q (w 0x1aae34880070172 0x5a43cecbaf0ee9 0x15024a5c66d0efa 0x19340b284d70922) (w 0xb0c50c86df1232 0x67442d80611e4e 0x19b413685211296 0x1a4400380b9016a))) (q (q (w 0x130c1ee44918d56 0xdec1ab853b0c06 0x124423f8db91bee 0x1a4400380b90d56) (w 0x1e05a866d0a42 0x3ac425f83e11295 0x14846dc83af06f6 0x2e60038499016a)) (q (w 0x1d7c53881711685 0x57c0b4875706ae 0x2d43be894b0282 0x2e43368521000e) (w 0x25fc734875688ff 0x157c302838f06ba 0x2d7475787d30a82 0x4e409d81bb0fd6))))))))) (q (q (q (q (q (q (q (q (w 0x148405a847f001e 0x2e605c866d0d22 0x11fe34883b91165 0x4418085d30b6d) (w 0x2d6c1c182990a7a 0x19b42908355007a 0x134427d875e8923 0x5a40f183ef07ea)) (q (w 0x24d424885410282 0x5c40cc82df03ce 0x158c66b855d1d5e 0x19b413686910a8e) (w 0x1c23f80b9016a 0x1b042db44918a42 0x79c32681991b66 0xa64008893508f6))) (q (q (w 0x150429e81350706 0x1a4416f835702d2 0x2e405a866d04da 0xed41d7852108fe) (w 0x320205ac0070922 0x2d4007813913ae 0x11fc05c8491075e 0x1e3368521000e)) (q (w 0x1ab205ac1bb0fd5 0xb942d985af1232 0xb1442540b987e2 0x156405a83571e06) (w 0xb7e00385690772 0x15a41368ce71095 0x1eda248c0070ab2 0x163c6ac82ed17ba)))) (q (q (q (w 0x229c4bf835d0a86 0x9b429088a50922 0x15ac436838f0cda 0x15b42b4880902d2) (w 0x11ec4af4491800e 0x441c18ebe89a3 0x5a424884d109af 0x9b4290869105be)) (q (w 0x135a16fc3b50cda 0x1d4a248c66d02d2 0xf2c2208bfb171a 0xd7441f8655079a) (w 0x13cc08a44d78152 0x135c2a1828b0dfa 0x193420085af05ca 0x11f400d82c51952))) (q (q (w 0x12440f18f030202 0x9b4290869109a2 0x15641c7856b0cda 0xb7c1da83b9000e) (w 0x24640b28dc689af 0x32a432681110d5a 0x40423e80d10dfa 0x19b413685210d22)) (q (w 0x16be0038569016a 0x5a41c184170a85 0x19b429085af06ae 0x1c2ac8569016a) (w 0x26b22d7c3f10772 0xa6405f802f04b6 0x2c6c3f685b3081e 0x19340b483830a86))))) (q (q (q (q (w 0x38408084ad06ae 0x1a4415d82c3058a 0x15ac336826d0a42 0x15642b480b50ada) (w 0x135c2d783b9000e 0xbc12d8786895b 0x180c4fb82988c07 0x2e4326847d06b2)) (q (w 0x14dc3f685b3081e 0x19b413685210d22 0x1c2b480b50ada 0x12b426b85af0772) (w 0x5a41c185428173 0x10442a145af8cda 0xb94356891902ca 0x16bc0f1847d0c9a))) (q (q (w 0x9b429086910172 0x1c2b480b50cda 0xb7c26b83f10772 0x24c10540b9895a) (w 0x37644cb81650b66 0xcd45e98c3f1e06 0x24e336826d058a 0x2d434884ad0172)) (q (w 0x2e600385590ad2 0xf416fcc930a85 0x37640b48a81158a 0x9b429086911e06) (w 0x15642b480b50cda 0x2843c344ad800e 0x4423d89308143 0x9b478f801a89af)))) (q (q (q (w 0x16bc26b83568b5f 0x9b429086910172 0x1c2b480b50cda 0x210205cc3b50772) (w 0x12b226bcf03058a 0xb145a28cc70126 0x135c1ab81691082 0x9b434883b90172)) (q (w 0x1c2ac8569016a 0x285408382be8127 0x2e61368691058a 0xafc5e980b3134d) (w 0x210416280b9198e 0x2d4336826d0d22 0x24c00385590ad2 0x1ab448a8e86895b))) (q (q (w 0x2d413689a71232 0xf44e142e585ca 0xd5c0b480d5158a 0x193417280b30172) (w 0xafc1dd83f71802 0x9b42908cc7142a 0x2d42ac856b0cda 0x24c34880070ad2)) (q (w 0xa1c18982de807b 0x24c75342878cda 0xf6256803d058a 0x265a049c037110d) (w 0x2e44848cc7066a 0x212c05cc26d058a 0x15a405a8559007a 0x96a16fc66d000e)))))) (q (q (q (q (q (w 0xac5654095812a 0x1c5439e83730002 0x1104688872d0e42 0x19e44bf8b530886) (w 0x1fe441f884300e6 0x149414e80b905be 0x15b42b5866d0a8e 0x15a405a8559071e)) (q (w 0x2e601e8483000e 0x397c26984170021 0x13bc08a425b8cda 0x336465b8d9709b2) (w 0x193412d83570202 0x2e41dc83b508ea 0x9b42908691007a 0x1c2b480b50cda))) (q (q (w 0xf425e89fe807b 0x78e0f187748173 0xa6435f84171925 0x96e33681691cbe) (w 0x32a421c86dd1e31 0x40c0ce84bb0ace 0x36412d42df8d22 0x96c05c81e284b7)) (q (w 0x1a4423a864d05be 0x15a4336826d0a42 0xa6205cc03d000e 0x78e33681650622) (w 0x79c64781991e49 0x15a405a826d0d22 0x45212dc03d000e 0x96c0b28299061e)))) (q (q (q (w 0x9b466c8cb709b2 0x1a4433689d101a6 0x2a0c64741158a42 0x269c17c899705bf) (w 0x9b434882c5164e 0x1c2b480b50cda 0xb7c0f342e5807a 0x9b448489a705c2)) (q (w 0xf40038569016a 0x1a4433689d101a6 0x343c42743738a42 0x2d44f984ad9086) (w 0xf415885670b76 0x2e408a80d305ca 0x274417080070ad2 0xdcc29086910cda))) (q (q (w 0x7ec102809c85c3 0x10ec006808905c2 0x1a441b982b10ace 0x1e1c009803d0a42) (w 0x15b408a80d305ca 0x25208ac0070ad6 0xfc27184e70a2e 0x1e1c08a829902ca)) (q (w 0x11e42b4866d04da 0x15ac009856d0112 0x34c172800d000e 0x3b2c6878842807f) (w 0x323c0f385bb0bbe 0x1c2b480b50d22 0x25605c8483007a 0xfb408acb0d0f4d))))) (q (q (q (q (w 0x19b40b28ce4840b 0xdce172820485c3 0x246415d82891c79 0x1a440ef85eb0d52) (w 0xa260ce80b504da 0x150c20784190141 0x16454182c50516 0x96c0f38cc300a6)) (q (w 0x6742b3828913e6 0xdcc06c80d707de 0x2d4336826d0d22 0xfc01e80070ad2) (w 0xe0417083f107da 0x59457640a18a42 0xa263368bd3132e 0x177436f8e4115f1))) (q (q (w 0x388442688fb109e 0x8bc144831f0b76 0x15a405a866d04da 0x1a440ce85670142) (w 0x1c05c803d0a42 0x159c2dd84ac8517 0xb1405c803d0a42 0x674136828b0576)) (q (w 0x398400b40b98d22 0x6742b380b90bba 0x9b433680a1007a 0x25205cc6910a42) (w 0xb9414c85b10602 0x3640b48e5f070a 0x148405080b90f3a 0x1c2b4866d04da)))) (q (q (q (w 0x2a0c144403f807e 0x2d413682c51c9e 0x6742b380070ad2 0x25601e85210d22) (w 0x1a445458a870511 0xb140038569016a 0x265c18182de8143 0x2cc3ce8ac505f2)) (q (w 0xb1417280950142 0x2d4336826d0d22 0x25601e80070ad2 0x212a050c10314f5) (w 0x2ce04a80070ad2 0xb9c26c8cff0d59 0x2e623e8ea10c9a 0xa2e17f830f04b5))) (q (q (w 0x148434881010171 0x2e601e866d04da 0x27216fc67511e9 0x89c11882870066) (w 0x266c04684eb0ace 0x2a0414c87a70562 0x5a408780bf0f0e 0x404081879d00e6)) (q (w 0x9b4290869101c2 0x1fe401e85690cda 0x210c2b5883f0ada 0x1c01f8841006e) (w 0xb4c6f74231812a 0x5943ce825b0086 0x151c14e814102d2 0x1e9a143c0070ad2))))))) (q (q (q (q (q (q (w 0xa62145c0950516 0x19b413680b9050e 0xfc42080371086 0x15ac41f828b00e6) (w 0x8c4003856d0ff2 0x2be2059c0950166 0x213c61685dd040a 0xb0c2dd831f11f6)) (q (w 0x2e613686910ace 0x81606880d50f39 0x2cc05c819d0f4e 0x213401e85690a42) (w 0xfc42080371086 0x2ce1188095000e 0x96c00d841105c1 0x193425d86a50a16))) (q (q (w 0x8c471084d108fa 0x19b4059803d012a 0x2e6348852104da 0x6742b38f190585) (w 0x388426884910f3a 0x15a401e80950462 0x9b433680b3000e 0xa1e05c86910a42)) (q (w 0x1b5430984891081 0xa6405f884f0cea 0x250c18f86c50a6e 0x16ec2ab85e10586) (w 0x119c32180b504da 0xa1c28586910976 0x25405982311c42 0xf43368569007e)))) (q (q (q (w 0x81471e428b800e 0x16c414c82ad04b6 0x1e743628169158a 0x159c0cc819d1286) (w 0x142c25d86430516 0x8c471084d1016a 0x1c2b4803d012a 0x1484136866d0166)) (q (w 0xf614380b90d22 0x246424880dd03c5 0xf45668dcd09da 0x2cc71084d10172) (w 0x15a405a803f012a 0x1a44136866d000e 0x138c26240078a42 0x15ac00b8103007b))) (q (q (w 0x67429086910ac6 0x193436f82c2807f 0x1e742718016812b 0x192c67f84c48167) (w 0x33fa05cc3370586 0x2e426282d1123e 0x335c003803f0166 0x148434885630ad6)) (q (w 0x14ea01fc79d033a 0x389c0f340b39a5e 0x15b42808df902b6 0xecc01e40b98d22) (w 0x1e7401f80170772 0xfe7538840807b 0xfa059c66b0165 0x262a0f1c79d0772))))) (q (q (q (q (w 0x8c629081f90aaa 0x155429e8df5069d 0x18e411885211316 0xcdc1618637000e) (w 0x1e740308691033a 0x96e01b878c8463 0x37a40f385b30461 0xcdc16182730c72)) (q (w 0x1e740308691033a 0x1e7400b81e3016a 0x3a742778efc83c7 0xb0c6678dd88463) (w 0x1c34881e30462 0xf400b819d016a 0x2e201ec79d00c2 0x26320f1c66b1a5e))) (q (q (w 0x104c139853d02b6 0x148434880b9012a 0x14fa04acd630ada 0x24642d9815b0822) (w 0x120404a86370586 0x18401e856d03c6 0x67405a86910772 0x2afa01ec79d002e)) (q (w 0x138c0ed409588d6 0xb546d740b989b6 0x2c145d18b7883c7 0x9c45d742318b4a) (w 0xa443368169052a 0xa2e3158398850f 0x128c1c783c50f79 0x14cc29786270a36)))) (q (q (q (w 0x212c47487f8855b 0x25fc3df42b18f96 0x36242b8838f06c6 0x151c4dd85d114d2) (w 0xb960dd87eb0d8e 0x3bac2bb8c250fbd 0x235431587c30f7e 0xb943f18ad311a2)) (q (w 0x6ec3f5813b0272 0x1efa172c0eb0cf6 0x234446a87c318d6 0x6ec3f5813b0272) (w 0xb9e5a787e301d6 0x6418f82e50ebe 0x1fac09f8015001e 0xcdc3e3867b0376))) (q (q (w 0x1fac09f82e685cb 0x2efa173c67b0376 0x1f0c3df866f0596 0x3ac33d88d111aa) (w 0x43c5778f1286e7 0xe3c3df866100e6 0x26ec2e88a690ae2 0x1f4c1b987e31b12)) (q (w 0x1b1c33382e70fde 0x3ac33d81bb0fd6 0x159c1c7897085cf 0xdcc3f186890ba2) (w 0x6ec3f5813f0276 0x1b1c48082e70fb6 0xcdc45b87c7063e 0xdce01b87da85cf)))))) (q (q (q (q (q (w 0xb9645b82e705ca 0x30bc2eb83a9117d 0x6ec3f5850d0982 0x16942ba880685cf) (w 0x6ec3f5813f0272 0x2a6465588e2827f 0x1a2c4e443858cee 0xa9c0c382a88733)) (q (w 0x28042368a0c830f 0x1bc383870f0dda 0x11ac24543b380d2 0x1d1c3a6872d1a1a) (w 0xff61fe848c881f 0xe6c32a8443078a 0x2b4c0c143c58726 0x18a417981d105aa))) (q (q (w 0x17c46a685530a9a 0x19dc67d85990bee 0x4341e741838caa 0x351435b818308f3) (w 0x163432a8cfb0d32 0x280439b87190e1e 0x110423c41838192 0x195445a818307d6)) (q (w 0x101409841839a1a 0x874476413192ba 0x6ec6c444799852 0x12064dd80b48377) (w 0x3862248c9330169 0x19bc48444a389ca 0x134e19a8916895b 0x39fa1f9c68707e5)))) (q (q (q (w 0x19746ca44d78d4e 0x11ee23d8d4e89b3 0x3bb228bc5751825 0x11d456045338982) (w 0x150e2898eb48a6f 0x33ea144c3350511 0x1a1c07f45af8cb6 0x16c632f8e8281ff)) (q (w 0x380a301c68d12d1 0x88c0a546058cba 0x184e2298d5c8297 0x13ea333c513117d) (w 0x1a0c24e44fb87fe 0x1a0e1b187dc893b 0x34a2132c0c104c9 0x1a1415046a58d0a))) (q (q (w 0x3de32c80f68543 0x3bca355c68517e5 0x1a1436646bf8c3a 0x1b3603989cc8d83) (w 0x38aa18ac315062d 0x178c1df43178cfe 0x27c112809a877f 0x117c59f4225814e)) (q (w 0x95416481c28bc7 0x1b7e3538db48dbb 0x20e237ec9190fb1 0x93462147199256) (w 0x302459f473d8b52 0x25bc110855e8eeb 0x157a3bec6890c82 0xaae34486e70556))))) (q (q (q (q (w 0x25723dec0110f39 0xddc27d47d98fd2 0x151c299827713f6 0x40476344fb8bde) (w 0xaea3eec6930026 0x2223efc2c517a6 0x15023f5c00d0026 0xa9a3f6c56b06fe)) (q (w 0x31f2403c2d705aa 0x37ea459c68b0a1a 0x43a45fc4db09c6 0x21da47ac06d0192) (w 0x20ca480c03709ca 0x240444149098d26 0x108c2128e089203 0x108420f8e08922b))) (q (q (w 0x7d42cb8b10883f 0x245e35b86b3100e 0x24c640584e50ffd 0x24ce10a821d0aa5) (w 0x257e1e78ee90799 0x9841538a730501 0x150e2a1851892d3 0x25ba206c40d0a31)) (q (w 0x10445e7498d8bbe 0x103c1d3499b87ba 0x19dc0bc88c0874f 0x269e2758b74881f) (w 0x1f524a2c6571289 0x5840e547d58102 0x25de18d8976935b 0x7ec4fa8ced04b9)))) (q (q (q (w 0x97619b8351069a 0x66c2b0805d0465 0x18c45d8405d8ad2 0x26ee6bc848c8467) (w 0x2332496c26d1259 0xeb41f248cd8656 0x27263298b409387 0x30da4e6c32b15a5)) (q (w 0xd8c246430b8616 0x275e32f895293a3 0x14741cd8bef1b79 0x82420c85b893e3) (w 0x167c2e48d9c8413 0x257435b8e091512 0x19dc34b8db109ee 0x39bc1d48b548833))) (q (q (w 0x126c345850d102e 0x208c2608419104a 0x1fd42b7881d1c2e 0x3c4473e44198af6) (w 0x356220cc41913eb 0x1d9a4fbc59f15c6 0x1dc63a78771070a 0x1cb45fd8e31079d)) (q (w 0x17362e6876b0eda 0x1db627188611b61 0x2044430c03b1045 0x28564aa8814941b) (w 0x205a512ce171045 0xf0c2224a699e22 0x180421087210eb6 0x16442d78b2d180e)))))))) (q (q (q (q (q (q (q (w 0x164432c89bf144a 0x28942c88a15144a 0x35a437349bf94d2 0x29ce076849e942b) (w 0x2372543c49913e9 0x2a0c6b248dd8d0e 0x2a5650087229517 0x16ba551c081178d)) (q (w 0x16863b483eb0b42 0x32e22cac5950f99 0x78c35b4abf82b2 0x2b0634b865112ba) (w 0x1e8a565c66b184d 0x138c49f4aed9b52 0x19ac290837b0ad6 0x2c464e28a0c927f))) (q (q (w 0xec5928f030b29 0x363c6a188110592 0x2c4440d85210ada 0x2a1c40c88210326) (w 0xee46184595904a 0x3c0c69887cd0206 0x15c40c982c904aa 0x2a1c40c85951022)) (q (w 0x27564ea88fa8b2b 0x2c4641285bb141a 0x18b435b82d70e39 0x43c28f80c3090a) (w 0x13f4092874f0ea6 0x3a4c45a86970a8e 0x27542e18675053a 0x1cc4128f11102e)))) (q (q (q (w 0x4bc40a85950fea 0x2a1c40c881b1622 0x275421a8e9311b2 0x205434888210fea) (w 0x3c4440d8b11025e 0x16544128a871032 0x1682242c81110c2 0x5544118711083e)) (q (w 0x7ac1af836516f2 0x6bc5a983cd0282 0x15740b8838f035a 0x12142f785690abe) (w 0x2c44097881500e6 0x205c348881b0a42 0x209454388191e22 0x111a0aac5950fea))) (q (q (w 0x2bec6c0897f083a 0x3c22242cb2d06c6 0x130430989ff17c6 0x184c4ff8f088a3f) (w 0x15840ce85a18982 0x147c27b88ed0b76 0x208424288150ade 0x205c33a8aa5137e)) (q (w 0x283429288191e22 0x2a1c2ca87f502aa 0x32b44084155904a 0x34ea28fc19302aa) (w 0x7f40f280870066 0x56c0e18ca70496 0x335c2b6806114da 0x1f43c141e58326))))) (q (q (q (q (w 0x70412587828b2b 0x293c408471d8326 0x1654430c7cd04ea 0x147c0c9871d00a6) (w 0x14c430459582aa 0xab42c888228e3b 0x40c40c8eb30cf2 0x204468182750f9a)) (q (w 0x56438e833b1042 0x64c34885950282 0x205455d881b01c2 0x1f0c0aa851f03ca) (w 0x177c25786ea855b 0x192413981e713e6 0xab448c8c650c8a 0x64c0aa86910f86))) (q (q (w 0x2afc43042ad8a3e 0xab42b9892514da 0x5543e1851f03ca 0xb2440841e58326) (w 0x15a430141e583ca 0x79c4b78956855b 0x5542868b688677 0x15ac2d044af83ca)) (q (w 0x12bc41089bf1036 0x7943fa8815075e 0x13ac4d544af8016 0x3842ee810f1656) (w 0x143426b8e630dce 0x205c257881100e6 0x1fd40aa89f5182a 0x156c37544af83ca)))) (q (q (q (w 0x2d2c257451f8976 0x1b1c24d44af82aa 0x55428684ae8b2b 0x165440844af93ea) (w 0x7960f287f502aa 0x5540f2850d1cc5 0x7964fa84af1e02 0x3c040f28399102d)) (q (w 0x7960aa89f5095e 0x5540f283371021 0x7962d4860a82ab 0xe3c4f58e6f1031) (w 0x165604089ac895f 0x206a2d0c2351a99 0x236220cc4190aea 0x204401d88230ca2))) (q (q (w 0x29041af8c828c17 0x1fd42c085250ece 0x1acc17681f508d2 0x182c28284fd0d6e) (w 0x55434b85ef0f86 0x204401d88230ca2 0x16067888817102a 0x5543e18aed0131)) (q (w 0x10642c0460b9022 0xec41186510c16 0x2bb43fa45819022 0x29a440887c30936) (w 0x27ac53945818b02 0x182e27b850d1032 0x2ad441283370dce 0x5542c088110b76)))))) (q (q (q (q (q (w 0xdac122825c8e3b 0x322c4998ac084bb 0x1f0c3d1825d104a 0x204401d88230cee) (w 0x160473e86931042 0xdae0aa881d1e22 0xd423e6c92f1049 0xdac1e285ff046a)) (q (w 0x205478888171022 0x1604410871d103a 0x23ec412436b82aa 0x208c1b5831f066e) (w 0xdae38e88110076 0x26ac68c8acf1735 0x384780810f0f06 0x1b9c73186a919d6))) (q (q (w 0xcdc26b860b1406 0x160c0398099104a 0x39f41b582c90fea 0x1f0c40a8f11102e) (w 0x2660aa85811022 0x120c73e84c11e09 0x130c3b6436b8132 0x1f3404c836b102e)) (q (w 0x204401d8823103a 0x2660aa85811042 0x189c1548bb70aa1 0x25420aac62b08ce) (w 0x1c2c379817700d6 0x34aa1b5c099101e 0x4cc35243c58b32 0x2cfa099ccf31ad2)))) (q (q (q (w 0x316a2c0c2550ae2 0x3c3c306460b9b46 0x205440d85b10b1e 0x1dc44f889d08e3b) (w 0x26042d88d811d7a 0x17bc04c880f0cf6 0x206c28e881517de 0x1b6c0f48a69103a)) (q (w 0x2044412850d0f86 0x1f0c36d82511bba 0x1db640888250a1a 0xe4c40b898107f9) (w 0x14745f788e3095e 0x203c761867b1036 0x12be40e88150132 0x194474984e51045))) (q (q (w 0x206c785899a8ee3 0x2d242bd873d0b76 0x264407867b0982 0x95440b80371032) (w 0x12ba39ecd871022 0x373c411876d0aee 0x361c34585bb0bae 0x23a440e87710e7a)) (q (w 0x206428687c30db6 0x126c3fa8825006e 0x12be7888811102e 0x1cf425781e50e39) (w 0x23a440e82550db6 0x1f0c01b88190a1a 0x205c24d87f5104a 0x7966c388111e22))))) (q (q (q (q (w 0x23ec2dd87e512b9 0x194419584190937 0x203c4088e171046 0x10666c381e50132) (w 0xd7c671818111c9 0x18ac28284fd090e 0x2b4c36b86d50432 0x19ec46586ef15ce)) (q (w 0x203c2f780eb0656 0x106440a81e50132 0x37420f2ce93102e 0x121e4dd841981de) (w 0xbca0f2cf1103c9 0xdac6c58733100e 0x23d41e2810f0186 0x203c33d89bf00e6))) (q (q (w 0xdae0f288210132 0x56c37288b71021 0x1f0c29d853f0c62 0x20944fa868b0a1a) (w 0xe3c0828c2c895f 0xe1c1e58b2b001a 0x163c257835d0816 0xaac35e85bb0bf2)) (q (w 0x1fd42908d430ada 0x36c425e881706d6 0x2094345850d155e 0x79404c880f1042) (w 0x10fc4fa8613102a 0x7b41d98150895f 0x28d406483d10c02 0x10544c08591132a)))) (q (q (q (w 0x205c1b584af1036 0x205421f8db1097a 0x2094345850d155e 0x208432889f50c26) (w 0x105604c880f03ca 0x1e0c77a84511e2d 0x1a2c28681e5082a 0x3c5a20ac82513ea)) (q (w 0xbd40c144af87ee 0x1a44dd83fd0186 0x794410858d0ca2 0x280439b82f285eb) (w 0x60a38ec39b0c27 0x203c33d88c10302 0x1c740f288210132 0x2cac20d82f5021e))) (q (q (w 0x201c2cc87a309d6 0x205445a8d8b0d66 0x207425e84c1102e 0x2084328867b155e) (w 0x1a2c2578099101e 0x79441289f50a1a 0x20944fa850d0a32 0x15b45be4183882a)) (q (w 0xaac2b386e71192 0x148434585dd076a 0xaac4a387a28557 0x2644078aaf1afe) (w 0x20944fa868b0a1a 0x28940c181e51042 0x60c04c8f148307 0x17fc0f787268307))))))) (q (q (q (w 0x271440d41ef8bf2 0x60c0f288210ada 0x338c2f985ae85eb 0xbd43fa843513be) (w 0x191c2ae856702e2 0x38407780e50976 0x203c34785c30b76 0x28940f288210132)) (q (w 0x10560c18f11102e 0x1a5c1b585f112b9 0x3c4440b81e51042 0x2aa440d436b8306) (w 0xdac3fa89c505ea 0x28940f28821082a 0xbd60c1868f0b76 0x12c46838f1b0965))) (q (q (w 0xbd440a84c11982 0xf6434785bb0132 0x28940c18099101e 0x3aa40c142f593ea) (w 0x26440782f5144a 0x79404c880f1c0a 0x245a17ac183144a 0x1a5c52584fd01d6)) (q (w 0x264407867b0b86 0x19440f288210306 0x60c04c880f0656 0x60c04c880f1d52) (w 0x6d7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1764713253186938012756388855562244),(3,127008962437301),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,26391030702085),(22,936845489248256133),(27,712789),(28,116561655931021),(29,16980123831),(30,42374010715946587046437488984683856004),(31,14363033792),(32,59243416400319521383055493),(45,13825794191),(46,596759038545247553771170816135),(69,663568504858268763906440986628),(73,131955757547605),(74,563001636575420442),(76,12282396724),(80,8523364137141049639047),(86,17115798334821213194556887710734557188),(87,14430101705),(89,71335183677961896652873934),(90,1966243),(91,846763051743076492),(92,117111814160424),(93,8892375604550803300525),(94,7748474768760792842387),(103,26297235908875982630600708),(115,178676478173188),(122,14647246270964299276292),(123,563005482785480745),(125,279801652587471652243129090089),(127,391843407506776071),(138,1687744),(150,69827377872919),(151,1071983720276877513),(152,572025877320769606),(153,77072821421555200957923350),(154,604184865318429938479321612437),(155,9261373532570748764310),(159,139103590490275),(165,8892375593003582464162),(168,10773132750418941878276),(169,10773348923201055662084),(170,609133602644027140251121541158),(181,810742502202318980),(182,42373828169301139768269101795583901829),(183,1026919682631049348),(193,12080627764),(194,10847144912193109426215),(195,727944410174865749708068012038),(196,30829600855720029130375172),(203,9408979010356273127603),(207,819750800968704134),(208,1035923583082487942),(209,1035927981531652230),(217,1747423596542001192),(218,40135865737236),(219,9408924967160140628130),(221,89618654216292),(223,8892375604548789969060),(233,175375997321260),(237,981897982156013608),(240,14647106647829904506884),(241,490926998093725742),(242,16174710836),(243,102266259734690),(247,4169459600601727221800),(251,55617340012335922936791142),(252,604186074354943536044875063464),(256,105014636109975),(258,1080963426908545158),(260,138554371768461),(267,292187097019033137788999819302),(269,139101174407337),(271,382836208453361669),(273,105016045478050),(274,7674773355910401163398),(278,76775645059170552631640265),(280,76473561187227784720318664),(281,1130504673687797908),(290,7121271975399509958801),(301,14228258903),(302,631423777828756691168817070237),(306,63775231475731),(309,1572988),(315,1085494519158989007),(318,32988905898004),(322,3320765255823988736044),(323,69217939977471082215030897),(324,8449478085502700003490),(325,391853303447052295),(327,631423777755100336306609701014),(328,846777897163456660),(333,16980304073),(335,30575955898485086596765260352919887942),(336,4058747614811174461495),(337,34088551759894),(341,631419243951235388121035497494),(342,77077913371533558848872610),(344,9408879931164470411304),(345,4612194980714175078420),(346,131400163369054),(347,47833655091220),(348,855785096552431766),(352,828761848849604741),(364,4612208495361280819244),(367,131404458352765),(368,8449626711987857039533),(369,8892375597402300137668),(370,140200686117036),(371,1148536115969679517),(372,563017031214342189),(378,13289029684),(382,572019281996062765),(389,77078356151918331623309485),(390,16980090932),(394,5172623587974539909148500842414236),(395,571983915489803958286568579094),(396,76171329606201894363226164),(397,1135011022027219100),(398,554006531545792532),(413,5172618633494152180603390147264674),(414,9408879915221015519407),(415,2353039319001465177594694065405998),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(432,19275996689211984476503616796328575020),(435,140201625657519),(436,17046683772),(437,12080619572),(439,1004372544080191591),(440,558479892791279660),(441,14362632277),(444,7969916788280344510597),(450,110621361578704934185582662),(451,954875284611965060),(452,1026932878649892996),(453,1026937276696404100),(454,1026937276964839556),(460,140202162692246),(467,2353012079786649406283575592517638),(473,1319610221861609481),(475,963850593599782997),(477,963883583378350214),(478,5172623584951930333818784113606856),(479,5172583966638990025563275955159174),(480,1035950524204638342),(482,563012081197359145),(483,4361195958909535042478898875383828),(489,463918595274367017),(490,1085498367919267985),(491,139102046715944),(492,122604070346807),(493,609136927743874817037295599753),(496,8892371093802672767172),(501,224306412503116),(503,923326993851793540),(505,51682885427219),(506,932334193106534532),(508,554007632735428646),(509,986377388634980484),(510,4280027473954996781062),(511,119860593524899),(515,1148524020133863581),(516,72846304000435343800713412),(518,14899937485),(519,463909248217456662),(524,40135865565191),(527,69827377635407),(531,38387453479846891496267846),(533,224854020571180),(534,572024230469492830),(536,1148539965267370174),(541,16040190086),(547,504452641725202508),(558,8892253978219175354504),(561,589329584920792349826102902918),(564,869298094457823394),(569,14757800630218742456338),(572,4686036009553142407215),(573,1108005919353659527),(575,8560329705974398378119),(576,127558852305022),(578,4612190477116695453737),(579,4280027473954795347988),(582,5704810516),(583,3800484190580187258921),(584,125908377215139),(585,47832715681845),(589,8892375592999286972478),(590,56630687965263),(591,51682885550102),(593,16980230228),(594,1103494072113733764),(595,55617339782623201728381015),(596,463904850171043881),(598,959370087072440467),(599,9408947495057036656859),(601,999917878962077846),(603,9076843046387409870887),(604,118211393167510),(612,14757823148216879308818),(613,16980033590),(616,76473634987712128990503090),(617,869295345141883030),(618,12483518610),(619,140202430963895),(620,68726724976693),(636,572013783632502857),(637,1085494519158989001),(640,9003051565391419875492),(651,1085493418036633776),(655,42374213577181429352227435052864430230),(657,15436906723),(660,35062575457030233252995092),(664,14942254543110095839236),(665,1085494518219350212),(667,1031442526463623316),(668,495452590436966473),(671,1062977070777794724),(673,1148539965267435727),(674,314454301432251563378183651334),(688,1071984270166769830),(690,572019281996062790),(704,9408924972109620846761),(707,4612235521361185726513),(708,531481387455733807),(709,454910296507981865),(710,4612194981816908292169),(714,70126147051758943091368069),(717,980486898678163469707078221865),(720,97311678341156),(721,37480722248663321169739820),(725,1139543212446818480),(727,68726725238869),(728,486445391383535689),(730,76473782561672415852069036),(731,1135039063399170220),(732,1135037413527748780),(741,906210496653208166023113195598),(742,2555860942179922658159066190561298),(743,38085258954455229361668140),(749,8892393620597372477615),(753,9408924972660920230064),(754,9408979020254428192974),(755,1144046262788341934),(756,1080995317645164718),(757,1144046262788145326),(758,1144045712428351662),(766,4169450593401734242312),(769,77077913376038257987870882),(770,562979093835259945),(772,7121298993149788831901),(773,4990062092083231698630300707397830),(777,25691924430825231170576390),(779,508962288800735305),(780,8389492787),(783,69825297104947),(796,1130507972356915350),(807,27203708975711765798461486),(816,4612140922125618159657),(819,9408911453064871403718),(833,55531042054180),(849,139652204838999),(850,495452587550883862),(853,463924641380319239),(854,1144052860663316666),(856,2535581007851702181247616450461702),(860,8389492796),(861,1819484489450373164),(862,9408884439714182652111),(863,74357129233564145680179283),(864,3800421132488084480022),(868,172882718493962758847562259167171942858756),(870,3800470679781305139209),(871,15089900570890291265540),(876,69826371108926),(877,77077913330993465621053602),(878,72846340790326953747202212),(879,140203907670235),(883,140203706269886),(884,9298185943824139460677),(886,213856219611140),(887,8523276326),(888,216055242866692),(889,218254266122244),(890,68727664713788),(891,213858904293420),(892,222652312633348),(893,224851335888900),(894,631423775873361286408464285858),(895,2656511300495478931460),(896,3350793),(898,531481387455406087),(900,3219749),(901,3252517),(902,1139543212245459120),(904,3350821),(905,3186983),(907,3252519),(908,1135007170179334231),(909,216057927548972),(911,217707194990636),(912,213861052039244),(913,222105241501740),(914,463901001410486280),(915,261235719509737512),(918,216060075294796),(919,220458121805900),(920,1080962874132307989),(922,140202632265839),(924,117107787350148),(925,572024230805094463),(927,119989577323913041765015622),(928,3318085),(930,1085497266058690729),(932,3252551),(933,3318087),(935,222657145061452),(936,218259904036963),(937,217709342736460),(938,9408924951217289207970),(939,756685010740740136),(940,1026900988382969956),(942,46730720731144),(943,900800198816596040),(944,954843394345042004),(945,105562915258500),(946,1134987379439861884),(947,33853944789827131569438764),(951,1143994578694602878),(954,77077913376038258994585762),(955,963850593599782998),(956,819735405523927094),(958,631425288912419899384035377314),(959,80274013601924),(964,1139511872942645421),(970,508950742452011053),(974,131951194325124),(980,1035908187637710950),(986,3763527634444456624148),(990,8855419053362740609158),(992,30240126844950),(994,1031441426750709908),(996,574474002033391393988452622470),(999,8523251547150365327510),(1000,1148524019999645858),(1002,70125113957525223443341445),(1004,38388006967739144835907630),(1006,569519521387309359252769267859),(1007,609124836751527081486377599138),(1008,132506051084433),(1011,1076416941629423638),(1012,37783101318059662709833774),(1013,109962438271113),(1014,73752998423703006441930885),(1016,1085493418573504648),(1021,572019281996062758),(1027,531458295094239254),(1033,58337718272391713299030070),(1039,47831507435527),(1044,30829748465705265861550086),(1050,37936372719621),(1054,4685981958111545188425),(1060,15301836900),(1064,287220224957064504800886964228),(1065,287220224957064504802296365062),(1066,1139543212245352635),(1067,391853303446970388),(1068,563017031214735420),(1069,8560329705973257527462),(1070,574474000446768720772995268740),(1071,1085498367651127501),(1077,860285943037747222),(1084,572025879736737840),(1090,8412530535465772695652),(1095,626473526762809314453939830934),(1099,6789217052029919043685),(1103,255033179546553315131432206357),(1104,1040457421158785193),(1105,12214829110),(1109,4685981958111276752969),(1110,8412688192242479177875),(1111,572025880072405054),(1112,69827377741879),(1113,1148536666665402503),(1114,4612208498112274735177),(1115,1148524020670759074),(1116,4990044759106894469259077324824638),(1117,46733271195701),(1118,46733271162933),(1119,117111814422600),(1120,4353895510643671613462),(1121,463922444504735766),(1122,8227819878902483312678),(1123,74356059178275094828253334),(1124,140203706269907),(1125,67624126308374),(1126,572022030170775574),(1127,51682885394454),(1128,531458844581601302),(1129,47832917008437),(1130,56629010030633),(1131,1148536666665402518),(1133,47834259308599),(1134,391851654649405462),(1135,7969952822025367494789),(1136,16624611785777595736539140),(1137,531485236082286662),(1138,33854018585810625662386222),(1139,33853243714465441887322120),(1140,9408924972110560174242),(1141,8523368657784919367830),(1142,572025880072536158),(1143,46732935602212),(1144,572022031244836947),(1145,77075810226508334890238102),(1146,46731995824133),(1147,1148557009576886460),(1148,1148536115969572999),(1149,69827377872958),(1150,1004367593928802326),(1151,8449500604049652498486),(1152,139103657705574),(1153,30240126828564),(1154,1085473625350774946),(1155,9002857885867424587923),(1156,1112515566226948150),(1157,563017031416160333),(1158,1148524020469530807),(1159,8560262140434176327816),(1160,34088551882774),(1161,8781695141206178586793),(1162,69827377619015),(1163,20771662180299868307401803513263980566),(1165,572022030171070526),(1166,9335137999664684245200),(1167,950360688727212182),(1168,522464290582978580),(1169,572019281996005438),(1171,1144045712428294318),(1172,32989040254996),(1173,8523538487),(1174,7932928714644005372054),(1175,69827377897575),(1176,92367298920488),(1177,531481385576685615),(1178,74357940935341591244529842),(1179,522464290046124052),(1180,1148557009375387855),(1181,68725584339004),(1182,31131979875570177766735876),(1183,9298240004069145616585),(1184,596745436616959224265984860322),(1185,1139514621721690274),(1186,32989040255012),(1188,37783212016548400624795684),(1189,4868352778273971378819967776604294),(1190,9335097462319832735908),(1191,531458844581601318),(1192,88255274414892394825711620),(1193,37783212016544551260463124),(1194,59380406591561),(1196,454892702644117542),(1197,69824827285557),(1198,8523849836),(1199,97926681115942210632744964),(1200,8892199939423438389405),(1201,1026930679088848965),(1202,572025880341037166),(1203,1031427681043259561),(1204,477900470105813108245454307348),(1205,1085498367650955437),(1206,563009333827903561),(1207,1148555905367113890),(1208,47833453936695),(1209,4685756755037546512428),(1210,130300517498996),(1211,76169447907695389121503388),(1212,63777379082260),(1213,46732801245204),(1214,76171219038349435975631020),(1215,40136872591401),(1217,8412616117598292582454),(1218,563017031415865413),(1219,9999917124),(1220,9002857885867559002276),(1221,1148555359906750654),(1222,9408970012505484394658),(1223,554006529867948052),(1224,4353927053983474966566),(1225,68726725189652),(1226,4612194980716322824252),(1227,869298644079460514),(1228,851279847053607069),(1229,70126110225840185393356998),(1230,8389287996),(1231,68725181546556),(1232,454910296977907782),(1233,4280027468455894876180),(1234,382843355278901268),(1235,8043748800571523743901),(1236,46732801359908),(1239,382843355748802580),(1240,252556090025577527100190015492),(1241,30829305680793252013326340),(1242,4827785482278566801817606686490711),(1243,1085473625820594321),(1244,604184865207614355043260899365),(1245,4280027473954795061254),(1246,531454996156563478),(1248,8560320698775009263749),(1249,70125667467950870095790215),(1250,69827377897573),(1251,68727664943205),(1252,59380540940356),(1253,7674638263315883761806),(1254,69826907660338),(1255,454903698095939622),(1256,55531042054164),(1257,1040437078246473768),(1259,4612194980716322824212),(1260,68726255132717),(1261,1085498367650930864),(1262,1148524020133961878),(1263,40135395975206),(1264,77076917008631460388954166),(1265,69825901289545),(1266,495452589698629654),(1267,7121298997548305105041),(1268,9408708775686396199057),(1270,563012082607079492),(1271,569521334775998244401569923208),(1273,631419243840446821342454792354),(1275,4686036008454100631597),(1276,1040450275608510671),(1277,127008291610825),(1278,9076770979995400183955),(1279,972895730301067411),(1280,222656809050118),(1281,1148555358362935479),(1282,109960826789897),(1283,80273342496852),(1284,869298643609600157),(1285,9003056068993060733037),(1287,8412616123095850827796),(1288,531485236082286630),(1289,68726725320740),(1290,9408911456355888848937),(1291,2535548814156867580247910194921476),(1292,1144046262788087982),(1293,38387490413869084560539692),(1294,454893802491289620),(1295,970580657911900948314630455302),(1296,119860593524892),(1297,69827377684535),(1299,7121271975400449523869),(1300,132505514156118),(1301,1139548161054310509),(1302,132505648423119),(1303,382846104058011670),(1304,9076870067985173766183),(1305,1076480171736342663),(1306,563012082606833700),(1307,1144052858179518559),(1308,106115221545127),(1309,68726255394893),(1310,8892199941622528925858),(1311,8523251547150365376687),(1313,2555860939762476901350322098241609),(1314,896281203945783334),(1315,1108003719927685321),(1316,7121289990349184581777),(1317,69827377741886),(1318,69827377684542),(1319,9408708773487305965734),(1320,846777897163235461),(1321,846777897162416149),(1322,463922444504588329),(1323,16913170549),(1324,463922444504809545),(1325,1139548160853319868),(1326,463918595878494230),(1327,9076843046387410083975),(1328,62129655373895),(1329,69825901027369),(1330,9408911461310067622054),(1331,1022420481855627428),(1333,1085498367449571504),(1335,1148536666665304214),(1336,8892371100950437871782),(1337,6308945990),(1338,8560329651539981877303),(1339,222657480679500),(1340,9408875411621321023656),(1341,8523224525002509566087),(1342,1085473625417883821),(1343,1040435979809628329),(1344,8449437547608159715461),(1345,9076874545743393079471),(1346,77078355904215403845820578),(1348,69826907979835),(1349,609138741132487128346504085672),(1350,70126220906302428157116551),(1351,490917101146767368),(1352,572019282331623472),(1353,9408965512753543241791),(1354,3136207726600731664390),(1355,1085464276951466120),(1356,56631627399206),(1357,572025880072347710),(1358,628946386445513125418786996417),(1359,77078097884015240020369570),(1360,116558702747783),(1361,70125667467949770584432773),(1363,5172633490890096238072543470485671),(1365,7969930299079092404295),(1366,77078097884006443725979810),(1367,9408947485154249990166),(1368,309519165997544756919897989124),(1369,9261364533069014925476),(1370,8855473082259450224692),(1371,9371972920119111884869),(1372,77077212183564285625335970),(1374,454896551270432809),(1376,572025876381073454),(1377,572022030170824763),(1378,9002857885867424759941),(1379,3136320334185749331972),(1380,6936804533558808584265),(1381,8892393620049025999012),(1382,140204712845502),(1383,869296994543485073),(1384,218256749289476),(1385,64875347238962),(1386,41875570502413332156125882329723060381),(1387,463926292258414633),(1388,77078245480411603684343830),(1389,8523595831),(1390,69826907979831),(1391,1148550411634647238),(1392,37480722248671019093557292),(1393,522473088689348653),(1394,626467786025566774630070681732),(1395,64875347238931),(1396,1148557008100319422),(1397,119860593426589),(1399,55530236723205),(1400,60480052543558),(1401,463924642386993193),(1402,4353895527687108616233),(1403,9408812373322977894601),(1404,119860593524928),(1405,454910296977907753),(1406,33854018585804027250196524),(1407,1144034165945630846),(1408,7674750854955835465861),(1409,9076667383459068944534),(1410,9003096605238333579460),(1411,32988906012692),(1412,9371914363979785339006),(1413,4612208498113348649028),(1414,13825999005),(1415,1747430194417139756),(1417,68727261855803),(1418,9408965508355497582782),(1419,4353940564784772931625),(1420,572024230804594735),(1422,504435047391412268),(1423,4280131069388460826629),(1424,314472437422483618816598573094),(1425,8523395679932775022793),(1426,1103486374659940518),(1427,9002880406064719110292),(1428,77077913330981370322133154),(1430,68726255427661),(1431,454892702778163205),(1432,9408974517205159870566),(1433,522476937315917860),(1434,59380540940324),(1435,39035414544391),(1436,106115557138556),(1437,17047404663),(1438,860252403705200678),(1439,9408924972660920287408),(1443,9408695262138332397718),(1445,1148550411634589886),(1446,56627600588807),(1448,56631627014151),(1449,43985364631593),(1451,30225949719762040749342724),(1452,302093037177446991626880040997),(1453,108312969494662),(1455,55528558764037),(1456,60480052568102),(1457,7932969250889076744342),(1458,76170185763930494244798588),(1459,90714608631849),(1461,140200551833772),(1462,314470623664994976676645617668),(1463,1144020420103487600),(1464,572022031244574779),(1465,64874877435942),(1466,8043748802220925706402),(1467,463901001746030614),(1468,1139543212379906212),(1469,27204004132632391682940934),(1471,2072768),(1472,68727262109756),(1474,495452590638030889),(1475,981902380337037398),(1476,7969961829224622252167),(1477,91811972677640),(1478,63777782014020),(1479,56631157776391),(1480,959372835784401053),(1481,463910897484898340),(1482,1040453574143418569),(1483,70126220906306276918108296),(1484,72846304000439192561197192),(1486,125357748953220),(1487,604183655912936430039030988932),(1488,75566940623003356736667826),(1490,74357129233564152391712914),(1491,109406306467881),(1492,906210194089666827543604756526),(1493,1085473625552068770),(1494,1783487578738401321),(1495,80273342496881),(1497,14462706768234515324934),(1498,9076798001593969721415),(1500,6789217039383924482121),(1501,9408708777335999340706),(1502,1085473625686343825),(1504,1080983771162443888),(1505,4280131069392286523469),(1506,7859209291242790887558),(1508,70125667463443971732283528),(1509,609136625549358428175966994566),(1510,8560262142083443769477),(1511,574473094970082798742581878982),(1512,972894630655205523),(1513,869299743725289634),(1514,36876591452319023630835731),(1515,77078245480486929828659406),(1516,56630687899667),(1517,67103352950434537419497510),(1519,7969916788280344584325),(1522,69823657410009289765077124),(1523,35062575393970490674806804),(1524,981902380201853007),(1525,9408663734191759081622),(1526,4353895526039519092809),(1527,563005485335814217),(1528,807172572984494191654445105224),(1530,255033179546539802133392408580),(1531,531481387455881295),(1532,563012082741321796),(1533,218257957208073),(1534,722992045518114597826852093956),(1535,6778691589),(1537,3732416503301393357200823033716806),(1538,981902380739707084),(1540,9408924972108614082722),(1541,103912238432372),(1542,454910296508121096),(1543,26642407428),(1544,1040432131384615062),(1547,4353940564784773193801),(1548,531458295094239270),(1549,69822679662614),(1550,38387490413871833339609132),(1551,56628540219439),(1552,604183654732200676539210301572),(1554,55531042127945),(1557,6678478045741919027240),(1558,1148538315932745878),(1559,13825761437),(1561,572019281391935567),(1562,292182262348916477983153790980),(1564,161084493905996),(1566,47832446959624),(1568,1035925232349929606),(1569,1085497268139270320),(1570,8449437547608159789189),(1571,216057591799814),(1572,132506051084489),(1573,132506051076297),(1574,522469789684899860),(1575,522464291522641973),(1577,1148550411030347951),(1578,9076883578784056991945),(1579,9408884439714182586569),(1580,1148555360108077278),(1582,140203706147006),(1583,140203907473598),(1584,8523368657784918950023),(1585,4706086069875033720009534223843460),(1587,8449581680390569533588),(1588,16980410468),(1590,626470506219291841189572559024),(1591,77078356084376432981581986),(1592,105011279749170),(1593,118761685901457),(1594,64875347238965),(1595,9002984002601856114836),(1596,106115221553215),(1597,8523276341),(1598,9076798002144061571207),(1599,9335137996365948010660),(1601,43985364615209),(1602,562982942461566996),(1603,454892702778335252),(1604,140203907539145),(1605,572025879736934462),(1606,6644473876),(1608,283753167957860360),(1609,1135039063399170237),(1610,77077913371533560258347208),(1611,7674768869354344947848),(1612,10846928735012546469897),(1613,1062977070777794597),(1614,1049465172316979241),(1615,9408924972659376775344),(1616,1108005919353659542),(1617,628947897750361596845895565510),(1618,8892375597402300121224),(1620,7932955736241568268438),(1624,8449437548707872800916),(1625,238717171281231877),(1626,16980181064),(1629,65289853509024612403519621),(1630,4888635187575022654970029940457648),(1631,64877494984723),(1632,71939609662750368669941926),(1633,1144046262788145329),(1634,8560262142083442729029),(1635,8523251547150365376678),(1636,47832447107091),(1637,67625804152854),(1640,161082346160172),(1641,563013729055580196),(1642,4686004479958308077606),(1643,1040457421293019305),(1645,119860794826887),(1646,423386197889835030),(1647,51682885484599),(1648,8523538514),(1649,27203967239142594794635270),(1652,68723033915437),(1653,131957436235919),(1655,563017029335531597),(1656,7932987261437885997188),(1657,51682885427238),(1658,17047142519),(1659,14362787959),(1660,4612194981816908029988),(1661,68727262249051),(1662,508967235126427693),(1663,1148536116573946006),(1664,62127776063527),(1666,563012082606710825),(1667,999917878961823879),(1668,999917878961578119),(1669,2353039319001465177594693394219044),(1670,224855832305670),(1671,8523726935),(1672,7919591511),(1673,572017629976780822),(1674,1112492474403037348),(1675,572013781216206870),(1677,277332120254906584634660798468),(1678,76775645023141753464930473),(1679,8412679160296561352741),(1680,2353007120167293719528285115924486),(1681,17531416839961858464342022),(1682,1107989974287311011),(1683,7121271971552024608925),(1686,999917878961954963),(1687,1031444175731146949),(1689,17047535735),(1690,116558701961237),(1691,4503229787095005882048728666259588),(1692,130305081458861),(1694,4686022498755535536207),(1695,138552828133500),(1696,4686022498755535159343),(1697,1040457422433755271),(1698,10773389486384832880644),(1699,77078245444448234050519202),(1700,4280135550448905371693),(1701,1148555360108077246),(1702,40135395975204),(1704,1035941177416278183),(1705,34156250045217882449068076),(1706,46732801130504),(1707,5704925237),(1708,69827377856572),(1709,981881485521961093),(1711,1148550411634647206),(1712,34156176249234388490338350),(1713,1071983720276615337),(1715,116006262054932),(1717,1148555358832697527),(1718,963883583378350217),(1719,495452588557656105),(1720,454892702644117512),(1721,2140070035821533782020),(1722,14646962515047495122948),(1723,405368501919383624),(1725,17531453724441157293981700),(1726,572019282331172911),(1728,55531444805705),(1729,454917444138770437),(1730,69827377479703),(1733,8389607484),(1734,13429734148748914294845),(1736,1787951593262489606),(1737,238713322789208069),(1740,69827377356839),(1741,4686004449718382747689),(1742,274751466596843564),(1743,27203708975712865108738092),(1744,563013732343971891),(1746,88255274563518880117227524),(1747,1085495067505197167),(1748,869295344739172509),(1749,1085473625216458909),(1750,628947897750361596845895303334),(1751,490925898380771374),(1753,74357830281905344559308966),(1755,116561655931012),(1756,8560329705973458854023),(1757,4686022498755535536175),(1759,572022031244574771),(1760,508963389318815791),(1761,13825712275),(1762,62129655373872),(1764,41875631369449486008200261808541991044),(1765,16980295766),(1766,140204712976591),(1767,139102046814260),(1769,77077839584549018143350918),(1770,3136216737647807332357),(1771,1112516666678870180),(1773,8892375591354986004653),(1775,572022030506639422),(1776,628946084029577244935070228630),(1777,30225285519868054475153412),(1778,558479892791279653),(1779,558480992504234021),(1781,531454995955236871),(1782,7121298999747663904913),(1783,279805278626961644643747430406),(1784,2721018985639339197421763920922219507891937448),(1785,4990042273254063605149242020479144),(1787,8560320698774204096645),(1788,9408884439714383716527),(1789,981897982156275784),(1790,1148474535667351607),(1791,2393534808124926451710785698840580),(1792,16980230336),(1795,328789163828887559),(1796,69827377872990),(1797,454917444139032612),(1798,119860794826885),(1799,4279883343371408932869),(1800,38387933023129165116063788),(1801,8892375605649106927791),(1802,1107986675685154966),(1805,1040457422299799716),(1806,16980279380),(1807,2072660),(1808,16980295872),(1809,287232616705001498078764646404),(1810,292188005152419547238335954948),(1812,522450546083667988),(1814,2072663),(1815,14315123807345938309124),(1817,207990551248609640026606813188),(1818,572022029969711126),(1819,531481384569946153),(1820,4353895502397200211990),(1821,950363987329343654),(1823,8892199942722308972713),(1825,1139543212245672124),(1826,504435047391395879),(1827,108306794856489),(1828,628946386445504106124769886382),(1829,9999400968),(1830,140195182403647),(1832,69826371108911),(1833,1148474535667376183),(1834,224853684822022),(1835,463918595274473513),(1836,8560262142083443753095),(1837,572013783363928119),(1838,40136872591365),(1841,77077876437505318000713878),(1842,1148536116573970630),(1843,9408807862025963708599),(1845,1148524020133961863),(1846,8449568153646822473861),(1847,1108007568553976006),(1849,1103503968993730758),(1850,982960056644340609500383092757),(1851,405366852517289988),(1852,954846144130785364),(1853,74356280566225577106915463),(1856,954843394345042007),(1858,8486502191785221619911),(1860,8560257637934060462242),(1861,572024230805119023),(1862,454910295165706260),(1863,252555787978608090124245843972),(1864,609124836788429574634028155030),(1866,67103352950434545473306758),(1867,628950012558812608264693948609),(1868,100065692762245),(1869,1148550411634647175),(1871,15905824828),(1873,609133602681357510002217107588),(1874,117661972742198),(1876,69827377872951),(1877,40878649500611398897027081660515287202),(1878,7121298997547835343005),(1880,1044962120633180246),(1881,139102583685172),(1883,4280108551390592573478),(1884,140204713033943),(1885,17047396478),(1886,4353895526038445301828),(1888,28715308972093318854197292),(1889,495452588758982663),(1890,63777378828307),(1892,14295875747),(1893,17046683732),(1894,19608202169634354490088709730781511684),(1895,117111814455429),(1896,37783101282028116576337973),(1897,15905841277),(1898,4612194980716322824245),(1899,279800141614687102589108011012),(1900,8560329707622524969126),(1901,4888650044064973364516164249895046),(1902,563012082606972948),(1903,47833453944854),(1904,391847804814934023),(1905,2069021200181584978961069907263492),(1906,2535452245765937192140834678652932),(1907,37783285542285676479021078),(1911,8855504620655411175605),(1912,29140346839060),(1915,5922750836581683778209939072581669),(1916,807167736395659413863899660294),(1917,19276098101260002734855728285442482217),(1918,98966516703367),(1919,287229293081465383518948442118),(1921,968375087236694163),(1923,14899937361),(1926,4280131069390273093677),(1933,968389930576437382),(1934,9408812373322172383366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3acc17a83b51b9d 0x1b521b5c36b1046 0x19ec2a686210656 0xbd41c78099101e) (w 0xdac0c18ab5103a 0x94c3c7409983ca 0x265c04c4183869e 0x117c2b7877483cb)) (q (w 0xc1e183809885eb 0xdae284850f170d 0x6b220ac0d70f71 0x34c5b244358212) (w 0x20e45c887b88e3b 0x19bc59c82948e7b 0x97c6384415882a 0x105639e867b082a))) (q (q (w 0x1e6239ec6f30b35 0x9bc3f78349159e 0x2ce43dc80d7052a 0x1a9220ac66f082a) (w 0x93c1a7476d82f2 0x1a9c372424f8606 0xa2c07f47718d12 0xebc260860a8517)) (q (w 0x35043b3460b8d1e 0x22bc36a8429050a 0x9d408082c28f07 0x15b43488d4310ba) (w 0x1f0e630879c8f47 0x12ba3e6c26911c1 0xd1c56a47e58a22 0x68e11481a2868f)))) (q (q (q (w 0x3bc2a284351205 0x253c5bb832301ca 0x1eda21ac1790cf6 0x1a6c6c5454589ce) (w 0x52477347f585de 0x8546f2480f8cf6 0x204615482a7100e 0x2056130867b1d99)) (q (w 0x1eda40bc0af1781 0x1eda40bc81709be 0x21ea40bc81709d6 0x221c01b88198a8a) (w 0x21b440bc8171037 0xeb61d683dc903b 0x79c172896f05d5 0x208e13a879c9043))) (q (q (w 0xf7a412c2c50131 0x24b2031c06300aa 0x4043ce4861858a 0x189c24448d98206) (w 0x2a8c3ea85b891c3 0x9542bd8c430b2a 0x165622f803b0592 0x3a420dbc50d036d)) (q (w 0x1a4c5b182b912ee 0x25046f947d597a6 0x249620b85b89233 0x25062b783af1799) (w 0x117c74485ed0c1d 0x142c73784f4928f 0x17b449383ed07ee 0xea4285843c89eb))))) (q (q (q (q (w 0x10f60078a3c8753 0xd0c10384f50c19 0x117c01d8bd3066a 0x91c75543438d26) (w 0x2584349834306a2 0x1b9c3228a8a89eb 0x1a4c19b850d1406 0x1a4c27a891892af)) (q (w 0x117c4a08957001e 0x10f227ac4c10b2a 0x25844ab84f50686 0x13044a08595001e) (w 0x105c306434388be 0x12e465085ed0022 0x1a4c1578335068a 0xabe22f84c11282))) (q (q (w 0xabc01d8d391249 0x17b21a2c5750686 0x251c1a2860d145a 0x117c2608941001e) (w 0x28b42758010868b 0xc6c1a7443d89be 0xec1a284c1087a 0xabe1a182af058a)) (q (w 0x1dea18dcd5510fd 0x130421e82af04b2 0x19dc44142af9912 0x9446ed43438cf2) (w 0x1ebc01b87ac868b 0xabc27ac4eb087b 0x17b64b0843c8b2b 0x165248cc9050131)))) (q (q (q (w 0xeac1f0459589c6 0x117c1e085188757 0x3b3c1d5800b0783 0x1dea1d5c4c306fa) (w 0x130c27383ab1976 0x133c28c43ab88be 0x133e065897a87c3 0x822492c8731a3e)) (q (w 0x29421d83d514d6 0x117c12c807f014e 0x1a8c44549478016 0x251c12d878e92af) (w 0xabc2ca83ab0076 0xd7464d42af903a 0xdce1b987d68757 0x24942c785751885))) (q (q (w 0xc242dc459592ba 0x16ec1a783d514d6 0x9642ca4925863e 0xec69f89570f1e) (w 0x10f448280991b52 0x2494687459586e6 0x165412d8259149a 0xec69f8957087a)) (q (w 0x135c62f8c0484b7 0x288212dc25b066e 0x165619b84d718be 0xf52492c4e71441) (w 0x1eec3bd895d0b1e 0x10e4273803b0f72 0x251e261845f0a32 0x25de02a80530571)))))) (q (q (q (q (q (w 0x24942738595128d 0x130c22f83e104b6 0xcdc62f425b84b6 0x96e12d881c8b2b) (w 0x404678835707b9 0xd541ee49258206 0x32845ba80170036 0x1a4c2608e89124a)) (q (w 0x31cc1f083fe928f 0x130400c80150efe 0x27fc6508b749303 0x265e34984c10202) (w 0x40c23d84b9002d 0x3da4d5c6930982 0x24141a7809905da 0x2145258259063e))) (q (q (w 0x13dc28689ef0ede 0x1d943ac83570eae 0x15ec2ba856f1d46 0xec4a3899706aa) (w 0x26ac34984c108be 0x207422f825b1302 0x13ac3cf4085855e 0x96e2b78eb081ef)) (q (w 0x117c654841100c5 0x13045c4864b0206 0x2eac2d68e48928f 0xcc61988bd3066a) (w 0x117c08188f9128e 0xfb419848f987da 0x193427186708663 0x77c28b86ad0a46)))) (q (q (q (w 0xfc401d81a11882 0x235c1988b631952 0x40422f847d0982 0x151c47c83ef04ea) (w 0xaf4164869301ee 0x40423e88d70662 0x151c47c83ef04ea 0x3dc34984c108be)) (q (w 0xd1449287d483bf 0xec164857b1b52 0x1e4a1f8c4c108be 0x684620822b014a) (w 0x235c1ed83311952 0x23e41f7827508fa 0x1a4c260845f0ade 0x2a72198c0f707e2))) (q (q (w 0x6dc1f6845f082e 0xf6e07b8331068a 0x192c1aa80551951 0x23ac2998b9913fe) (w 0xd145e983db075e 0x3dc260845f0662 0x40c08083ee8663 0x3de07b81df0662)) (q (w 0x77e441803710ed 0x292198cb290131 0x138c27a434584b2 0x2074157808501ee) (w 0x1b740ff8bd2810b 0x15c4234819306a2 0x21c207bc2c904aa 0x19e418f83371536))))) (q (q (q (q (w 0x181448a8afc83ff 0x343c23c88cf093e 0x19e407685031512 0x3dc3fe854710e2) (w 0x21943e989050132 0x2074042803b10de 0x135c62f8dfa81ef 0x1c7c6c881ae855f)) (q (w 0x36a43fe8605163a 0x2e3c24f87ab0a96 0x343c23c8cbf119e 0x1f4c07685031512) (w 0x3dc434803b10de 0x21bc0ff82af10e2 0x26443286790076 0x1f4c40e84e3120a))) (q (q (w 0x28b445f40f7810a 0x21440e80f7097a 0x2614235876681ef 0x7d40a48489091a) (w 0x1a5c4c98d8b12f6 0x165443841ff8ca2 0xec437841b03fe 0x241404c80f710c6)) (q (w 0xabe04287d3103a 0xabc27584df1bf5 0x24143fe80990196 0x218c3e9881d1b52) (w 0x2143d5808501ee 0xabe26a811a81ef 0x2621edc4d90509 0x7cc13e43ef9722)))) (q (q (q (w 0x11a61788d5907e3 0x1356192832d0509 0x310220ac4151a7d 0x13d61a58e3f1812) (w 0x122228bc02f07e9 0x3482299c67511e2 0x422cac2810182 0x14243b8464d8706)) (q (w 0x1ab62c8896c8ce3 0x20fa3b8cd270f49 0x1f5642288410b16 0x1f0a46bc335147d) (w 0x191c6dc47c391b2 0x2ebc0ce891e91e3 0xcdc185419d8f86 0x164432c89488617))) (q (q (w 0x13ac26f80108cb3 0x21bc71688648f87 0x174c1da856091f3 0x10962128afc920b) (w 0xa62475c92511d5 0xf924a3c27101a6 0xf8e1f185611466 0xa8a1edc2e907b5)) (q (w 0x31723e6c2a70f9a 0x2b8c1b049498bba 0x25b61788ee486c3 0x25ee4f48bbb13cd) (w 0x260606280cd12d9 0x27ca4d6ca5f1519 0xd8c3ff419b8336 0x370c1ab49bf8ffa))))))) (q (q (q (q (q (q (w 0x38345e649d58f86 0x114c2248af893cf 0x27be47a87cc93d7 0xf8e029805f07c5) (w 0x266418782ff0335 0x5c3de419b802a 0x13ac6e184df0f7b 0x1ef600d87bc93e3)) (q (w 0x294a4facc731619 0x26544a98a3505da 0x2992506c3630cbe 0x166430c4a25871e) (w 0x1fa230cc2a70f9a 0x31cc2514a338b86 0x114e22987bc8947 0x37fa51ec4030c01))) (q (q (w 0x39d442b4a418c3a 0x1a1c15481730e3e 0x38ba343c26101e6 0x352435a4a538e42) (w 0x1a1a532c65d05e2 0x270a343c2610c0a 0x12ba4e1c7bd19b6 0xc1404c44af8d16)) (q (w 0x2bdc2868bd694d3 0xa4a536c6350c62 0x3692543c1650606 0x31d2545c6f90e1e) (w 0x1a544ba4a8d863e 0x2624bac6e10c1a 0xc161768305117a 0x43a54dcac50131)))) (q (q (q (w 0x27c2552c06f018e 0x2ad64068aa98a1e 0xd3c2c181f91005 0x2824733858f0b22) (w 0x252421b88011326 0x27c401b80cb06ce 0x139c31886410ffe 0x26455a86e50dce)) (q (w 0x97419b880b058a 0x20343df868d0076 0x5fc15141f98bde 0x201413c8d9d064e) (w 0x200c4f482ab059a 0x271c3c0880703ea 0x3ac5578d8b0d66 0xd9c4008a090d16))) (q (q (w 0x27c401b86551016 0x1efc27387ff09da 0x1fdc33d85ef101a 0x17bc4068aa903f2) (w 0x146428780b883f3 0x7e60fc87a08557 0x81c08b811b0f41 0x45e3df88b70666)) (q (w 0x45c05ccc5f0171 0x1fac0288089005e 0x15a410480a70146 0x1b7c2e8877507aa) (w 0x1e0412c846509ca 0x1efc40681f91012 0x1fdc19b80b8822f 0x45c40283971bfa))))) (q (q (q (q (w 0x202440684bd1002 0xaaa05cc7fd03f2 0x7e4404880d08ca 0x76a05cc0b90f02) (w 0x34e431886411be2 0x280c62f8b4b069e 0x1b6c12884d7066e 0x200428684650f7e)) (q (w 0x203405c87ff006e 0xd4208bc1f91012 0x2a5208dc24f059a 0x2012104c17f0302) (w 0x8240b888031abe 0x18ac1338489184a 0x46c18f8ad30546 0x45c3fb867b01d6))) (q (q (w 0x7a43fe86550f02 0x14343df86db04a2 0x20343ff80371002 0x2e605c81f91012) (w 0xaaa08bc0370ffd 0x3224400411b8986 0x117c08d87ff006e 0x20340fc88090172)) (q (w 0xdc51189308173 0x2143fb80b91002 0x202a08dc5ef0786 0x14641eb84f71496) (w 0x46c22f84c10656 0xf0c04287f70172 0x46c2608a2d0bde 0x46e27387a0810b)))) (q (q (q (w 0x202405c8c8b1009 0x8264fd89e683f3 0x18a431385291351 0x15bc2f142598196) (w 0x35e06b80988557 0x36045ff8c3917f9 0x14441de42c58cb6 0x9c404c433387ee)) (q (w 0x1f0c6e180de84e3 0x18c455940df89ce 0xef605c87f886cf 0x2c642ff43d78d8e) (w 0xe5c72d43f78b8a 0x7ce0f98a908a53 0x178e4c2844307a1 0x262187c30f0131))) (q (q (w 0x55c04c416382c6 0xa4e149809882af 0x26214bc2970131 0xa5404c42c18582) (w 0xbe617c8098852b 0x262181c3030131 0xa4404c42998532 0x36e13c80da8523)) (q (w 0x262252c4a50131 0x34404c40d581aa 0x34e069809881a3 0x26206cc0d90131) (w 0x19bc04c46698cd2 0x19b633680988cdf 0x262165c2cb0131 0xb1c04c415d82ba)))))) (q (q (q (q (q (w 0x9b61368098858f 0x262137c26f0131 0xc0404c42ff85fe 0x57e0af80988603) (w 0x2620b2c1650131 0x9e4168416982d2 0xb3613c82cc85a3 0x5ba0b5c27902d5)) (q (w 0xa3404c416f84f2 0xc4e1898098851b 0x262188c3110131 0x266404c47759312) (w 0x1fae53e80988f03 0x26245bc9dd0131 0x1e2404c493194a2 0x250e4a180988f13))) (q (q (w 0x2624c4ca850131 0x299c04c49999502 0x2946581809893bb 0x262533cb630131) (w 0x22b404c4a7d964e 0x237e46f8098915b 0x2623aac7550131 0x311404c4a819856)) (q (w 0x2a566588098950b 0x262554cbb90131 0x345404c4ab3978a 0x223e4478098956b) (w 0x262442c8850131 0x65c04c4897912e 0x29e653c8098832f 0x26255dcc110131)))) (q (q (q (w 0x9e439848a19142 0x259e4b380988e63 0x2623e8c7d10131 0x36ac04c421b8436) (w 0x241e4838098957f 0x262562c27915c9 0x9e418a4ad59bee 0x29fe53f8098862b)) (q (w 0x262572ceef0131 0x2f4404c4aed9842 0x12b625680989607 0x262588ce6b0131) (w 0x252c04c42898512 0xb8617080989297 0x26205dc0bb0131 0x9e477e4205840a))) (q (q (w 0xa1e14380989637 0x262593ce6d0131 0x1f7c04c4007800e 0x24b649680988fbf) (w 0x262119c2330131 0x93c04c4415882a 0x251e4a38098849f 0x26238ec71d0131)) (q (w 0x9e463144f589ea 0x218643080989653 0x262564cac90131 0x66c04c497b92f6) (w 0x283650680988337 0x37a04cca870131 0x248459740df84f2 0x8c4d1427986da))))) (q (q (q (q (w 0x1f0c3d64025804a 0x40c19b876118be 0x69443d82cd0202 0x1a942dd8a1486db) (w 0xdb4412882d02f2 0x21dc28685ef01c2 0xcdc46a882c86db 0x20b23e1c31f1082)) (q (w 0xe3c6a88d6f0586 0x190c32285bb19fe 0x1f0c62f86e50dce 0x21dc286868b1912) (w 0xb0c1b688408587 0xdb6276843c8587 0x15ac56285210fd9 0x2fc2280c5010a42))) (q (q (w 0xf6a3e1c51d0b7a 0x164469e85af1b76 0x17b444343db8d2e 0x21cc3ed8b2d07b6) (w 0x255c59d836d1a7e 0x141427e84d48bdb 0x1fb6534843c89ab 0xf6a3c1cc4d0f05)) (q (w 0x31c40c14a15965a 0x20bc13088bd05da 0x245a0c1c87319ee 0x10f455f888709fa) (w 0x20bc36a88af0852 0x1a5c439865519ee 0x1f6c0c187d112ae 0x20bc195836d1a7e)))) (q (q (q (w 0x1f6c0c187d112ae 0x20ba0c1c82f01d6 0xf543c749178656 0x221c34b86d50b76) (w 0x34fc67b895d0b1e 0x1e3e417832b06da 0x2a1e20f8915079d 0x1e0a55fcad1021d)) (q (w 0x1a5c4a782ef1302 0x1b223c1c8af03ea 0x170c01080ab158e 0x1ac441a8ab08157) (w 0x5dc055848d189a 0x36bc40382d71832 0x35042f985c30f06 0x165c48b86d5115e))) (q (q (w 0x1adc4ae878f138a 0x20bc1b68d3f0d2e 0x2004439865519ee 0x3ac41740ab8306) (w 0x20bc07588068be7 0x23446ce46c999ee 0x33dc41781730be6 0x7d436481831002)) (q (w 0x122407786128f07 0x253c15282a30c56 0x33dc41781f50f06 0x184e36488730caa) (w 0x184c35980eb1195 0x1954417836d1a7e 0x232c6c5461390e6 0xdb469f86130be6)))))))) (q (q (q (q (q (q (q (w 0x16643914613905e 0x262c2e888871402 0x5dc0bc82151106 0x188c34d82a90912) (w 0x1adc35c86250d2a 0x33dc417836d1a7e 0x60c40088730caa 0x184c18f80ab12ae)) (q (w 0x51c6ff84888d93 0x195417889811206 0x30c2108a168f07 0x18042fd8a131a9a) (w 0x36740fa81f11326 0x221c200878311ea 0x25243388c09170e 0x5dc0bc82151106))) (q (q (w 0x20bc1b68d3f0fb6 0x60c400887319ee 0xbb41a7823505aa 0x255c309831f0d92) (w 0x1bb458740ab8156 0x6bc0d5806703e2 0xaa4130826911ea 0xb541a782350156)) (q (w 0x33dc41786c905da 0xc7c0c1880110e6 0x2ae41780eb0c26 0x60e0668dd504f9) (w 0x32ca210c125115d 0x101c1a78801046a 0xbb421e80ab066e 0x195406680250306)))) (q (q (q (w 0x48c6c2461390e6 0x34fc30989570d93 0x1874244478386da 0x285a3c7c0cb0caa) (w 0x5c407480e313be 0x1b8c1b586390802 0xdae34680e10dce 0x6bc02480e3142d)) (q (w 0x1244dd410b8216 0x17ec2cb810b13be 0x21cc065836b0b76 0x106c4f8410b866e) (w 0x195411a810b06d7 0x200406582b30bde 0x34fc439843d080e 0x220a085c0ab06da))) (q (q (w 0x21445a387050332 0xa04106825f0c52 0x42c1a782ed1412 0x38432a87db0f1e) (w 0x10f419b80cb0f06 0x2e1a085c0ab10e6 0x221c31ccc5f09d6 0x2ac19b84d70216)) (q (w 0x2fa40ff410b887a 0x36a440084eb09be 0x34fc21e80ab0fb6 0x7fe43980cb06da) (w 0x257420d80e90d61 0x17bc34b89f10d6e 0x48c52546b18caa 0x32c358843c8dc7))))) (q (q (q (q (w 0x11ac55846b190e6 0x19544ae848d0912 0x1ac41b5878f8196 0x1e0c1b68d3f087a) (w 0x255c0ff85ef10e6 0x170c096436b8216 0x4b60ff836d1a7e 0xdb469f878f10e5)) (q (w 0x255c09681ff0f06 0x1b24517410b8216 0x4b61b68d3f10e6 0x378466b80610f91) (w 0x220a358c56d0a42 0xb243588783925e 0x17bc055812d1002 0x32c4a988810786))) (q (q (w 0x21cc32a836d1a7e 0x3bc4045412d8d8e 0x1c0c2cc82f10286 0x20045178c0f06d6) (w 0x4b44ab84070c26 0x22d405580cb087a 0x21cc32a836d1a7e 0x6bc51883ce8117)) (q (w 0x29a45b38292825b 0x2094136843d0cda 0x1fb41a4436b8156 0x2204144836b046a) (w 0x1f6c0458825141a 0x2ac1b68d3f10e6 0x22043f6896686d7 0xdb469f8873141a)))) (q (q (q (w 0x2ac1b588010592 0x1946aa408b8116 0x38444085790392 0x8fc269818b0bda) (w 0x21cc21e80ab080e 0x134e0a1827c86d7 0x32c309c655126d 0x188c4c246b190e6)) (q (w 0x1224246846d16ae 0x42c6aa88f500ce 0x195415986b105e2 0x32c045836d1a7e) (w 0x34743c1410b90e6 0xdac4ab85ed1102 0x42c40082c9080e 0x22c43285ef0156))) (q (q (w 0x22e1b68d3f087a 0x42e1b689c51a7d 0x42c4ab868d04b9 0x20942f787db087a) (w 0xd32085c0ab0116 0x2204144843d14d2 0x1f6c04588250216 0x135c31c408b8156)) (q (w 0x10f40ff8957066e 0x2ac04588871232 0x1ebc273808b8fb6 0xaa46cd8d728157) (w 0x102c29f410b84c2 0x383a0ffc5a70c22 0xc8c085436b818e 0x42e0a38143129e)))))) (q (q (q (q (q (w 0xdb628783370861 0x33ec16a8b190c9d 0x23ec6ac8d3d0bf6 0x1a5c32886751216) (w 0x191c5538560880f 0x1af42ee89130c82 0x250a218c3b50a26 0x14d463788f7062a)) (q (w 0x34244e183df071a 0x13742868f1d0016 0x179421b844907da 0x1a2c2608a6d09da) (w 0x2b3475c822f016a 0x11262248452862b 0x2e5a229c2ed0cb1 0x27ec25745358982))) (q (q (w 0x143428c8c4b0892 0x252c3238c66895f 0xf741f380571566 0x186c1fc43e79606) (w 0x330410086ea87f3 0x12cc62b85dd0ae6 0x1a3c25886470c86 0x381c37c45e5875e)) (q (w 0x33446a245ed9af6 0x33e230dc5910b32 0x12fc57b4639829a 0x164420344bf88ea) (w 0x1cb43a387c28c9f 0x141427e89c90b26 0x1ac65fc88a88cb3 0x1d12375cc7b1151)))) (q (q (q (w 0x2bc00d470384aa 0x2262396c4e309b6 0x226c44e888d138a 0xcac32c89228e8b) (w 0x1ac44534659914a 0x2fe441c46b1912a 0x145a3c1c831106e 0x319c28bc3df1a12)) (q (w 0x145a3c7c47506f6 0x3aa44494495892a 0x27242c8881c8a2f 0x1e0c35885170cb2) (w 0x1e3c25f83c30932 0x39cc24b835d016a 0xea42dd874508ea 0x125c1be879d00b2))) (q (q (w 0x19cc349878f092a 0x142c4fc8a471ce6 0x11245ba84bf0972 0x11d426080b50f7a) (w 0x1cb427184db09ca 0x2884260850b1892 0x16626d84e309ce 0xdf626e84e916e9)) (q (w 0x2bca1d4c92b10e5 0x1b6a24ac2a50c52 0x21fc43d87d70a1a 0x1a9c28886e0892f) (w 0x307447d44bf8d16 0x2f7c3c345119496 0x1e9c4fa87868a2f 0x2be422c85188cb3))))) (q (q (q (q (w 0x19042b384ab076a 0x23a462c86e70402 0x14343e585d10dbe 0x21144b18b0a8403) (w 0x19ce27387a68957 0x181a21fc43f16a5 0x13a420b884d056a 0x15c4286884f09ee)) (q (w 0x142c2838af908b2 0xcac53f8826856b 0x8b409746b1863e 0xf6c6b188448e5b) (w 0x16ec19586b1104e 0xf6e33a8e091496 0x14b42358c331ac1 0x1d164228963141e))) (q (q (w 0x2a8c4ff807b10b9 0x15cc26089eb121e 0x141c57c87cb075e 0x9643a247838a16) (w 0x25323a2c0cb108a 0x14842b687a302c2 0x209c4e987830e8a 0xc7c196832b0d62)) (q (w 0x195454481a50f96 0x212c1ed884d0cea 0x141c57c8401056a 0x13dc286884f0a16) (w 0xcfa1edc6731082 0x1e0c6b1884512c6 0x2b74413433f8caa 0x16ec2e285c3067e)))) (q (q (q (w 0x1b5c36c86210d3a 0xad44258a8907b6 0x19d427b86731082 0x213a15ac50d109e) (w 0x23c43b1433f95b6 0x13044a089ff11d6 0xf6e3e583af0ade 0x382411a85ab1099)) (q (w 0x15740b885bb035e 0x3a44d846b190b6 0x169c29f8a2f0282 0x21141ae8365000e) (w 0x1ac41c78c0d079a 0x151c23f87630152 0x20fc039884f0d1e 0xcfc413845907b6))) (q (q (w 0x1434285850715f2 0x1fe4339884109ee 0x38044264745856a 0x14843c1c845090a) (w 0x26c23c7c83f0bde 0x28bc0a080e901c6 0xd7400385a70a7e 0x7c60683cd108a)) (q (w 0x151c3588745071e 0x1e3c41f80730d1e 0xcfc413845907b6 0x1fe427b850715f2) (w 0x142c286884f056a 0x1e0a00fc6731082 0xf6c41f801f0ad2 0xcfc41385ef08b2))))))) (q (q (q (q (q (q (w 0x13dc2838af90ff2 0x210428682b50a16 0x170c708401f8ce6 0x1b6436b81430b8a) (w 0x28bc07481231bde 0xf0c0398585000e 0x19621edca890a8e 0x246c67146598982)) (q (w 0x28bc07480e30246 0x2d4c4228441000e 0x1cc33a8c0d079a 0xe9c02689de8d63) (w 0x2bec29684410bee 0x146c290884512c6 0xf6c358838f1946 0x7c4258659107e))) (q (q (w 0xad43fc833f104e 0x213c57c86750802 0x13dc28685070a16 0x195434785470932) (w 0x123200fc6731082 0xad61e189630196 0x2dfc42589c51099 0xb4219fc007108a)) (q (w 0xd645078a7b19ae 0x12ec325846708fa 0xe9e34787cb11b2 0x19543478d670975) (w 0x23fc15a43db8196 0xf6c0708a2f0ff2 0x151c08a83b5067e 0xa7400f86731082)))) (q (q (q (w 0xad432c883e856b 0x2be428b88d8856b 0x13044fd85e514de 0x213c00f883f075e) (w 0x10c4586433f856a 0x1e9c6aa80070b0a 0x19cc42081a500e6 0x213c070833f0786)) (q (w 0x146c25543db856a 0x17746e68567109a 0x1fe44e988ff022a 0x1954347854707b6) (w 0xcfc1e186731082 0xad4427829d1096 0xf6c1da811487b7 0x1e9c6168aea87b7))) (q (q (w 0x19cc4208c0d071e 0x21142c2843100e6 0xcfc1e182b5109e 0x14ea255c1a507b6) (w 0x2be432688f30b66 0xe9c31a864b0a2f 0x7c3e58cff185a 0xcfc1e182b5109e)) (q (w 0x2104065852107b6 0x12ac00382d10ce6 0x26e44d443a7834a 0x19340b6825f0c6e) (w 0x1c168852115f2 0x391c4dc416d834a 0x17de12f86371352 0x19cc42084bf02d9))))) (q (q (q (q (w 0x23c21f822482db 0x5b404487a70f0e 0x17dc15f88f30ab6 0x213c34787cb074e) (w 0xf6c19f83c3056a 0x1c16886731082 0x12ac290847f034a 0x11f428b835882db)) (q (w 0x33fc61686350c96 0x1f2c23f816d071e 0x14841ed82b5109e 0x694255800705a2) (w 0x247c2ab86e082db 0x7c3478cff0c86 0xb441ed82b5109e 0x8960d284ab000e))) (q (q (w 0x15540fb86450dc1 0x1a3c2a382250ab2 0xf6c15a884f003e 0x694255800705a2) (w 0x7dc218816c83ef 0x4520b6c2b5109e 0x155475c41f78862 0x254c233884d0976)) (q (w 0x7dc2b68845141e 0x5b43fc8abb0196 0x213c19f83c307b6 0x210432a868f056a) (w 0x5b6425801f0ce6 0x2bbc4d086171dad 0x7de41f8845141e 0x110c5638ce31cb9)))) (q (q (q (w 0x896235846d0882 0xd741b28a8b1141 0x149423682250796 0x1bb40728186844b) (w 0x9846d287070e26 0x122c1ae83651142 0x19542a387f9044a 0x6d4292867b0832)) (q (w 0x6d641f841903ee 0xc346718b811099 0x2d4c143844105da 0x258c45087f9059e) (w 0x19541dc838f06ba 0x2fc1d7883f1096 0xff20fbc0c30196 0x7dc1e584410886))) (q (q (w 0x212c0da883f0caa 0x2104413838f075e 0x8e466841f78ce6 0x6bc4a8821105b6) (w 0x1fe40bb82a30552 0xf34422835d1142 0x7dc0778069181a 0x21040da80cb0192)) (q (w 0xe3c413867b0ce6 0x6d61d7883f1096 0x7de1c7854b17b5 0x3a2a108c50d0a85) (w 0x1a1424a42258cea 0x1cd46b742b582f2 0xa8a168c2b5063e 0x38432186a51526)))))) (q (q (q (q (q (w 0x1a2c2868a6f1cca 0x1bbc42742db8982 0x230216dc17905b6 0x1a1416d838f01d6) (w 0x5dc6f542db82f2 0xe9e0a18a8e867f 0xddc2d385750a75 0x10c6241808a87b7)) (q (w 0xa5a21fc25f052d 0x8744a744958282 0x210a10ec67b0432 0xdec17144ab8156) (w 0x10dc30744bf8aea 0x36c0b5801b0372 0x14ec63380310406 0x19ac31d863d1bae))) (q (q (w 0x136c22f857506f6 0xd5a0dcc7f109c6 0x386c62a80310036 0x6e41e084910a42) (w 0x12fc3f884db09c6 0x1ec3f841b980b2 0x6e40058b1b1652 0x112c1d6400b8aea)) (q (w 0x139c00541b9802e 0x12441ab82e28017 0xdec0058b030aea 0x6e422a8e5885c7) (w 0x2b5432388de8373 0xdec0dc82e2875b 0x136c2ba800b075a 0x6e607685f28017)))) (q (q (q (w 0x2952171c0611cf5 0x2a1d6c8d50256 0x3a7c29f400b8986 0x112e32886b28783) (w 0xae222ac5db1285 0x299a25fc289104a 0x30e40a9451791b2 0xe443ec88e48a87)) (q (w 0x140c196832514e6 0x293468889e31a1e 0x58c14c45558cf2 0x59414c4163861e) (w 0x15660268d228aaf 0x362a2adc4670915 0x265a2edc2850d32 0xf743ab8bcb06ee))) (q (q (w 0x13ec22489e7135a 0x14843df89fb0982 0x17ce1d7868f0ad6 0x268a2fbc32b0fed) (w 0x14ec29e835d0282 0x11b45ea453b8196 0xfdc68083f88c2f 0x1fe21fbc5bd0cfa)) (q (w 0x83c1fc4637810a 0x45a1fcc67d1632 0x10c4dd41178236 0x46c3ff80bf1502) (w 0x30e231ec66d14fa 0xac0a9846b06be 0x32c2678489091a 0xa8c0be8d9c86bf))))) (q (q (q (q (w 0x2b4a0bec0ef100e 0x280439b82f305ae 0x1fdc4b9848702fa 0xbb4292835f0c7a) (w 0x257434b8d8b03ea 0x1ffc32d80b90cea 0x76c20d87f90236 0x13b427584df1016)) (q (w 0xa620bec7fd0f42 0xdbc35f42f3930e 0x5f21b7c5bd0c46 0x20943fc446b8c6e) (w 0x20242de88fb0bee 0x45c40085f3100a 0x1e82235c46b02fa 0xef4235880b09da))) (q (q (w 0x26ac4cb8756877b 0x5f43df84eb150a 0x1e8413681171002 0xca456043bd877a) (w 0x1fe404280b903f2 0x1fdc3d084ed1016 0x45c40085f3077a 0x4ac29943bd82fa)) (q (w 0x2e40fc88090b7a 0x198c2f98805010a 0x46c3ff83bd0196 0x20040be84ed1016) (w 0x2163d087f9022e 0x2e65ba85d70ccd 0x200c27689c51015 0x203431b8809010a)))) (q (q (q (w 0x33413c411787ae 0x5f60fa8f0c819b 0x7e61e8841d1819 0x149c065841b0589) (w 0x123440581db0b3a 0x13b426f89550d06 0x26fc3fe87ff09d6 0x45c04288030236)) (q (w 0x106c3de40858f42 0x45e27484dd1376 0xc5427485dd0f79 0x2c1a08dc0591d72) (w 0x98407589031022 0x2bc2748afe83b7 0x44751427989ba 0x13a400d83ff002e))) (q (q (w 0x9e4345850d1272 0x9e2162c4c109ba 0xa7426e82c50236 0x9e6272887e8237) (w 0x120c162c0370115 0x46e08d8e1f077b 0x3a5a1e8c6811399 0x3474c43d789ba)) (q (w 0xf5e05783d6801b 0x11ae08d86c709d2 0x11ac08d892b0115 0xed425d411b89ca) (w 0x13b469a446b8d1e 0x139433d86af03b6 0x288210dc21b03b7 0x13a427684dd0a16))))))))) (q (q (q (q (q (q (q (q (w 0xffc0828d368a4f 0x14ce00b80110036 0x37409e81390531 0x28b429940dd87ea) (w 0x137408d829d0a4e 0x13b43bd452789d2 0x137429387bd18e6 0x5406e452789d2)) (q (w 0x1ec206ec019001e 0x11ac3d94533984a 0xa9c15280e102f2 0x11ae299862b08ce) (w 0x13b4042831f0f56 0x86c33d85270a2a 0x1c8a2f9c11b1c3e 0x51434145ed8bda))) (q (q (w 0xca419185ed0f62 0x11b424387bb0042 0x8d43d5853308d6 0xc1c2f98acd069e) (w 0x86c042811b03b6 0x13b470f86550cf6 0x11ae20d85270a2a 0x11ac637832b0f75)) (q (w 0x387c24184ed01ba 0x121e0ed83070cd2 0x18ac0bb84fd1dfd 0x3ac15382a3119a) (w 0x1eec243867b0caa 0x31bc20d821b010a 0x120c27680dd08d6 0x76c18386691c3e)))) (q (q (q (w 0x1406189ba81bb 0x387c32a841b01ba 0x1374510811b196a 0x387c1de84ed09d2) (w 0x303208dce2101bb 0x1cfa10dc045009a 0x109a1dec753088e 0x109e20f85c709fe)) (q (w 0x212235c56f0c15 0x3bc376448792ce 0x1140c344ff81ca 0x1c4c27f89bd1aaa) (w 0x61e33d8da50e0e 0x158a27fc95d1075 0x20e2299c55f1ba6 0x143415844ff89fe))) (q (q (w 0x17de1d78e648be7 0x21fa0c3c261030d 0x18de43e882d1162 0x720e5c1cb0109) (w 0x29a4148463d94d2 0x196614485168c9b 0x18ce31986490529 0x212089c1131041)) (q (w 0x22c43dd415f82be 0x91c1a946678f4a 0x1a0e5e98a66848f 0x1a6631a864b0525) (w 0x29e2175c26f05d5 0xe5c14f46b18fa2 0x16a4306429f8b7a 0x71e0e380848e27))))) (q (q (q (q (w 0x3254604842f0c1d 0x10be2b48adf0ba2 0x2b8a39fc2d516e1 0x37941b882830c52) (w 0x1d5e128820a8e8b 0xc3c04780b7055d 0x26144e440b783b2 0x2272157c6510b3a)) (q (w 0x22a4453889517f2 0x117c2ba891c8b3b 0x1e3e2728ea48f07 0x2143d480dd05b5) (w 0x1a3c1d78bca85b7 0xd6c14e82db0ade 0x142c1ff42db8f3a 0xb9c3f945078a0e))) (q (q (w 0x1e7e1aa895d0f3e 0x18bc3368155189d 0x15d41bb853d0a0e 0x1aaa317c68506ba) (w 0x2b45bd842b04ce 0x2b5c54c8d8307d6 0x1d64596851d1d6e 0xd741ad8b8d0c5e)) (q (w 0x1ea40bc83c316b6 0xd5424c879d04b6 0x21402c87610cb6 0xe2e39c838a815b) (w 0x12f41c085071d29 0x1004223462f853a 0x18bc3b08387171a 0xf3420e838f0716)))) (q (q (q (w 0x1d7c03986511906 0xd740428baf015a 0x3b4c0dd40ad86aa 0x1f5c3f185251596) (w 0xa6431e82ce8717 0x1d64330866f15da 0x1f5c42b80bf0716 0x1e743af83d3006e)) (q (w 0xd5409e8b5b010a 0x10e4764438b853a 0xc621eac3d50fc2 0x12943bf83d5059e) (w 0x130c3ac85b9101e 0x1e741b9849106ea 0xa741aa81d7010a 0x1ddc1c580f30d5e))) (q (q (w 0x2b42c7879e8633 0xd52056c2db0eca 0x1c0c3e542db8f96 0x1e7402c838d0826) (w 0x3dc3e3437386aa 0x2ebc1b982db015a 0x39ca056c3550786 0x163c29e8607124e)) (q (w 0x141c644876f12ba 0x4fc1bb85750eca 0x96c260845f015a 0x7745ad835b0f3a) (w 0x1f2a056c49906aa 0x11d425e8e6f077e 0x1a2c2868411070e 0x1dba09fc0ad06aa)))))) (q (q (q (q (q (w 0x31fc3b281dd92ba 0xd6c29e858f0f3a 0x357c09f425b96b6 0x4fe1aa813b0f3a) (w 0x4fc12d866b1b6d 0x18bc3bc413f815a 0x25fc1c78e6f0d26 0x2141ae83810a0e)) (q (w 0x1e741aa813f0aee 0x1de212dc0ad0ebe 0xff21b9c03b01ba 0x320c1e6841d0736) (w 0x1d841c386550802 0x2143d4807304b6 0x1e7409f85770ad2 0x2e74056875f06ba))) (q (q (w 0x288c3bc40ad815a 0x1d942008554827f 0x1ddc1ba875f09ca 0xe5c3f3425b815a) (w 0x160412a87a90c1a 0x1ddc3ce831901e6 0x1fcc16d89e1015a 0x1d7c272876504b6)) (q (w 0x75c1ba840b0826 0x2b41aa813b027a 0x34bc26f801c84b7 0xe242bb860f0bae) (w 0xc6412a825b0786 0x4ec0838beb0ef2 0x2b41aa81d7027a 0xb6e3ce83730eca)))) (q (q (q (w 0x1f4c00585b90e05 0x2fac3bc831905b6 0x4f40eb879d020e 0x96c05683550276) (w 0x712083c3730eca 0xc6404382550aee 0xffc1c484d70ef2 0x41c227845f08ca)) (q (w 0x2b41aa813b16b6 0xdcc3b2879d04b6 0x21472b87a8820f 0xd743ce85770ad2) (w 0xe5c76c87e285b7 0xc643e3897f071e 0xd5409d835d010a 0x1ddc1b9876505b6))) (q (q (w 0x1b7409f4375815a 0xd5409d8b5b06ea 0x1d943af82db0f3a 0x1244056877706e6) (w 0x41e083876f06aa 0x1c0c07b83190ef1 0x41c1c485b90786 0x2ebc3ce83730eca)) (q (w 0x96c056835503ae 0x1ddc74083550f96 0xdcc3b240ad815a 0x15ec04241078ec6) (w 0x96e22f8448827f 0x366a16dc66f128d 0x1a2c3f243198d02 0xd16232834486ab))))) (q (q (q (q (w 0xcca1b9c65d19a5 0x30bc4ea43338d16 0x266336809886eb 0x12ba1bbc5130bc9) (w 0x196c5c643818982 0x8c633282308713 0x1f7a1c5c67f08f1 0x11f43ee438d84da)) (q (w 0x1762ea805c877f 0x14021eace151d21 0x16463643ff8cca 0x104605a894a8817) (w 0x230220ec65313ed 0x198c06644398d0a 0x96630a8258819b 0x28ca109c21307f1))) (q (q (w 0x1a2429943f98b8a 0x11e632d88b48893 0x672248c6890a3d 0x1b0c22a419d91b2) (w 0xe761ce842688ab 0x2f9a001c1470005 0x4ec27a44278cbe 0x960648024894b)) (q (w 0x2120aac61d02a9 0x92c04242498492 0x93612680848497 0x2120acc1590109) (w 0x8fc042415782ae 0x94e1298084847f 0x21212ac2550109 0x15b404244af8aee)))) (q (q (q (w 0x14062bc808489eb 0x212283c5710109 0xb2404245138ae6 0xb2e16580848593) (w 0x21212bc2570109 0x90404242438486 0x20e04180848483 0x21203ec07d0109)) (q (w 0x1ec042407780ee 0x5760ae808480f7 0x212163c2c70109 0x634042418b8316) (w 0x63e0c78084831b 0x2120cac1950109 0x56c04241938326 0x5860b0808482b7))) (q (q (w 0x212040c0810109 0x64404241bd837a 0x70e0e180848323 0x2120e0c1c10109) (w 0x71404241c98392 0x67e0d2819e810b 0x5aa0d0c1a50341 0x694167416b834a)) (q (w 0xb3e0d28584838b 0x15fa28fc1a50b05 0x6940444533834a 0x6960d282cc8113) (w 0x3846aa89190ec5 0x1d7c3b0879d00e6 0x15561448a50859b 0x28bc67f86e30edd))))))) (q (q (q (q (q (q (w 0x12ec27b87630aaa 0x41c1ac8357059a 0x15d425787610ebe 0x1dba166c6930f3a) (w 0xd5c08286ef19fe 0x1de40bc877906b2 0x12bc2b487a9059a 0xfbc00e42cd8f3a)) (q (w 0x36a2b6c763059a 0x356206dc53701be 0x15b206fc2f1074e 0xb341fa80ad01b6) (w 0x2dcc1338b1c81b7 0x6bc60f8b9303d6 0x14de0bc8073059b 0x1ea433b80db0ef2))) (q (q (w 0x15d425785690ebe 0xf7206dc79d175e 0x15021eec4c104b6 0x33fa2b6c66d02be) (w 0xe32082c1b7020a 0x1ea45c987790d26 0xd5c0d6817114e2 0x15040a0879d0176)) (q (w 0x36c056835b0cda 0x1e7205dc76300e6 0x15c61ac8357020a 0x2cc0a084cf0ec1) (w 0xfec3ce85a90a7e 0x2ce1ad80ad07ea 0x15c429f8ed30edd 0x2ec08380b302d6)))) (q (q (q (w 0x1de2059c0ad01b6 0x1dbc0c985bb1d52 0x2b7c34785630aba 0x41c3ce835b0f52) (w 0x259205dc0db06ae 0x258400e416b8d2e 0xfd63b182c90f3a 0x15c6059832b0ef2)) (q (w 0x15c41fa8c750ef1 0xd6c05680db0ada 0x2ee05980bb0cee 0x6fa1fac2550391) (w 0x2ec3b7810502b6 0xd641ab879d015a 0x1d7a059c0b301b6 0xd5c05680b307ba))) (q (q (w 0x158a059c0db07f6 0x4fc1ee40bb8326 0xd5c3ce80ad0ebe 0x8a40cf40db87f6) (w 0x2ee34880ba820b 0x1dba0dfc149099d 0x28bc07083c717d6 0x41c5d7877901ee)) (q (w 0x4ec09e81d70196 0x98471b413b8ec6 0x2cc33b813b03af 0x14fa09dc1bf0eb2) (w 0x15a409c81bb1da6 0x1ea40df87590166 0x41c056879d0276 0x6ee2c789928277))))) (q (q (q (q (w 0x4e429f81070196 0x4ec25780ad0166 0xd5c2ae40ad8f3a 0xd6c3ce85d10902) (w 0x32c4e842298ede 0x133c295848c86af 0xb9c0ee435b8196 0x741b1875f01b6)) (q (w 0x197412c835b0a5a 0x2b43ac813b020e 0x6b44ec8e44815b 0x62c504413b8362) (w 0x1e74283822883bb 0x2b60568a068453 0x8a212cc2c906a1 0x2b41db42298d12))) (q (q (w 0x2ef2056c7390ec2 0x1e7400e877f14d2 0x2b431e42e7815a 0x30bc20d89ba86b7) (w 0x19b414c80bf0832 0x1d640598139027a 0x41c3288baf090a 0x2b441287790596)) (q (w 0x7600e835b05ce 0x1de427b88b10edd 0x1d7c07b8c4b0702 0x1e740838baf003a) (w 0x1dba00eca070ec6 0x741db40b38452 0x11bc3678772820f 0x2f641cb8a43070a)))) (q (q (q (w 0x4f627c84468273 0x281a114ce4d0545 0x38cc0d742e7820e 0x1954762435b8042) (w 0x23412b8a96870b 0xe5c55289b2811b 0x8c14143b7809a 0x212011c0c7021e)) (q (w 0xf1e12b81930a0e 0x721eec15b0109 0xc601881bd1e06 0x2f4a0dec2c907e9) (w 0xb240e38cc702b2 0x2d440228d5482b3 0xfd63118488808b 0x213416482450f71))) (q (q (w 0xa62122c7990fde 0x67c28343fb8cde 0x1744320855d0ace 0x3540b1419f98b2) (w 0x1be20b1c6450c62 0xd2a20cca011d8a 0x90c0f344818596 0xb245274243849a)) (q (w 0xb2415d424d8326 0xeec03087ce890b 0x18605d8bd30592 0x169c12a84af0c21) (w 0x14405143bb88b2 0x26343724051814e 0x35c32640a38dce 0x236c2a487c0814f)))))) (q (q (q (q (q (w 0xea227cc62701e6 0x11043a9455d806e 0x2db4619859a8ae3 0x140c6708a8901ea) (w 0x140c18b40f59c6a 0x22ac44d457381da 0x22944378a371112 0x34443f486b28aef)) (q (w 0xe2c47685c30cae 0x19d42818a890d2e 0xb240c985728af3 0x21bc41c857701ea) (w 0x16f40118e2d109a 0x15e40768d0f119e 0x1b1c32b850312b6 0x3d624c85ef0cea))) (q (q (w 0xafc18f86491171 0x64c18b80e10572 0x9c0a942bf8d22 0x98c1b98281062f) (w 0x15ce384871b05de 0x1ef22bbc1610385 0x40c15c457989b6 0x2f3417342b98322)) (q (w 0x14841168433135a 0xebc347812f0ad6 0x11c025810e845b 0x12e19b8258808f) (w 0x114a05ec1110179 0x2cf458a41118282 0x35bc57985bb0c52 0x270212cc1790d0a)))) (q (q (q (w 0x114e27a852102c2 0xa5228bc3370a2d 0x2b4a14ac66f1816 0x5622bdc32b1b7e) (w 0x8fc0b781e704e6 0x64c0e481c70492 0x100c22341598a26 0x16060af8a948aff)) (q (w 0x240a2c1c23f03cd 0xa014c02b0052 0xe4818c8505de 0x17e22c2c2ef1c51) (w 0x112a1e2c3c50b9e 0x16e66cf844b8b2e 0x3b622e7c68d0df9 0x70a2f2c19309ea))) (q (q (w 0x3b02303c2bb0446 0x1b5447188ed0b12 0x1a5c33e851d1436 0x167c0a6852e8c2b) (w 0xb2c3aa452f8cba 0xc7c54f834e8b3f 0x5e43b682a30b76 0xaea317c0eb0c3b)) (q (w 0x20941368b11094a 0x62c1c644a5866e 0x20b231ec30303ca 0xb92326c8770eda) (w 0xb2415c465d82ae 0x55c0e542b9866e 0x1560c6805503ce 0xb2c240865d0521))))) (q (q (q (q (w 0x141c0c78db2831b 0x19760bc89908903 0x4400b801b0039 0x1c1232fc4e909ba) (w 0x12244dd8a2f0c4e 0xec415466186be 0xad40fb865c8cfb 0x390c63f41f78656)) (q (w 0x142c2e9846a8d87 0x2c3420d86608ba7 0x184c17883570f4e 0x106e33b865b0196) (w 0xff410d839b1531 0x211428e8b2d1d7a 0x20fc33b865b12c6 0xf3c24e813887fb))) (q (q (w 0xe5c3668bef15de 0x15a442f41398a3a 0x2cfc4b5877c8cc3 0xbc04346cf8ba2) (w 0x226c46a8838810f 0x1b8e63886e48dbb 0x79c0f282490695 0x1b9437386a90bbe)) (q (w 0x3ac4f746fd8596 0x59c1c183668e07 0x3a1473741678b66 0xe0e286868b097a) (w 0x15e65598c770af1 0x16ce4a486710f79 0x9241a8467189c6 0x93419e827303ce)))) (q (q (q (w 0x9ce19b80b50592 0x4400d80170159 0x20b41ab88308e13 0x1eb41ab87b08e73) (w 0x26bc17687568eab 0x16a429f835d0072 0x32c39c84af02b6 0x1a9c3844739905a)) (q (w 0x1a2c2868c5f0dca 0x183c3898c9c8e13 0x33fa389c44f0bae 0x16ec07087599192) (w 0xb4432e82a3071e 0x70a3afc50d02f2 0x124c343405580aa 0x5c00882e68d0f))) (q (q (w 0x276c22780118036 0x1b7c2838255167e 0x17c67f40178ba2 0x2324344819f0ace) (w 0x143462c86410ba2 0x11642d6860c8037 0xed40cfc01100bf 0xed400d45678036)) (q (w 0x113c2878519098a 0x420cfc19f0672 0x1b7c4a4876189c6 0x1d960708ad88ec7) (w 0x1dbe00780150159 0x2b408182e319fd 0x16b43088c9d02ce 0x190c322876f036e)))))))) (q (q (q (q (q (q (q (w 0x1a342868a03077e 0xcdc62f801108b2 0x169c64e40ad89ae 0x2eac2ec89db0c1a) (w 0x349417c863d03ca 0xcdc3468825094a 0xb8e00c876e82cf 0x12f451684db0ec1)) (q (w 0x11bc1b58c3485f3 0x184a1dfca590c56 0x17476d45a785da 0x148428385d5031e) (w 0x56c2d48aca8c1b 0x95430686088ec3 0x1204290897c8c1b 0x1fac1a981e50baa))) (q (q (w 0x120616582550a0e 0x118c2b080570391 0x52c31d85d5031e 0xd441a9848103ca) (w 0x15e16582550a0e 0x1ef20a5c4db04b5 0x14620c7c4d706da 0x420a5c4c30296)) (q (w 0x138c0a5850f0a12 0xf8420b80108297 0x72a1b6c4c1015e 0x1dd2101c1fd0406) (w 0x1dc0e0441782ae 0x40c49644638322 0x105a240c2c70322 0xc4633482c70622)))) (q (q (q (w 0x262418884870b69 0xb1c05a86a10cd2 0x14942be8084882f 0x14260f6879489c7) (w 0x33fa28cc6210d55 0x1586070848b08ce 0x150a2dac4ed0f65 0x189431482e9182e)) (q (w 0x60c49d828104fa 0x74c197418388f2 0x19dc6468c1683a7 0x60c178835f065f) (w 0x2dfc426858d0a87 0x211c42586770196 0xa622eac83f0caa 0x2fc634815f032e))) (q (q (w 0x3b0c2c781170b62 0x3ae433485bb0d8a 0x1ef208bc50d0d42 0x1440528091012e) (w 0x116c22887bc8123 0x1dc1aa81978122 0x10cc04f4451840a 0x2c5408c8ceb0bd2)) (q (w 0x1e040f3896f05d6 0x1dc228824b0482 0x27e102850d016a 0x354c2ed84410bfd) (w 0x45a08cc4791276 0x105c11788271286 0x45e05a8acd1d72 0x120416382050b01))))) (q (q (q (q (w 0x1bdc0d98118845f 0x4642cc86b88233 0x8bc4138321064e 0x21342c688450f4e) (w 0x212c4238655022e 0x1ad42cc81188367 0xa8c465826702fe 0x19dc32a80eb15a6)) (q (w 0x1e9c11788270366 0x45c426858d108a 0x466423884b0caa 0xa642dd86451629) (w 0x1e9c0f6809f0bf6 0xc9c3c38d9d03c6 0x209c336815f0a1a 0x21342c68845090e))) (q (q (w 0x212c4238655022e 0x46416a831f05da 0x6ce19789ba813f 0x392c28483c90915) (w 0x5fc14c8d9d017e 0x201c151825f0c56 0x19dc32a80eb15a6 0x121c413809f05da)) (q (w 0x1634422815f0cda 0x4641768117109a 0x195401f88471096 0x27e420883f0baa) (w 0x4208bc9390cbd 0x113c64f411989d6 0x12bc0af81ff0022 0x78e2eb897482ff)))) (q (q (q (w 0x6400780150039 0x7fe10c8d22803b 0xff2117c117007d 0x95c3d384df02fe) (w 0x8bc426841b0f0e 0x27c4208847107e 0x924172834c813f 0x3e40c0843882ff)) (q (w 0x92408940f98736 0x15f414881cb040a 0x4040ae89310316 0x22dc28b8a4f090e) (w 0x2d4345826d0c7a 0x1ee2089c2b90592 0x228c01d82c904ba 0x20da117c01d0d16))) (q (q (w 0x32c1ab86770a86 0x29243bd42418caa 0x9743db818305da 0x19dc1ab82410592) (w 0x32c00e86550d16 0x906164825c8307 0x8bc0c188330f66 0xb920c1c01d0d16)) (q (w 0x5fc1a9422f8492 0x44a0bfc2cb14d2 0xb2c4bd878506aa 0x160a089c01d0306) (w 0x1b941a786a90492 0x22f41768a8d0307 0x1dea175c67b0573 0xbac165817f12f6)))))) (q (q (q (q (q (w 0x74286868b0226 0x9743d54113813e 0xae4415432f8592 0x25ec3c542b9865e) (w 0x21a433b82b90596 0x143404f868b0226 0xeec3aa4113803a 0x1ce419b87090c12)) (q (w 0x143436d81d504aa 0xbac04f8113003a 0x27c00e850d0d16 0x68c04381c08573) (w 0x25ec1a5818d1542 0xcc40bf830302ae 0x21e04f82550596 0x9843d58c710c11))) (q (q (w 0x21a407b86771056 0x1b6c0ea80870572 0x7408985ef04aa 0x2c52043c09f0a1a) (w 0x9743d641138b76 0x1f5c345818d8592 0xbb442c85948347 0xc7c557818305d2)) (q (w 0x98463a80eb01f2 0x1a2c43d81a3105a 0x19dc43e850d0fae 0x1eb207cce1d14ae) (w 0x60e3eb82c912c2 0x20b43d68a8d0c11 0x95436d81d50306 0x21dc33b87d701f2)))) (q (q (q (w 0x21c04f850d10c6 0xb2c4bd878c81f3 0x27c04387d701f2 0xf544b78764810f) (w 0xcdc1a88249047e 0x37f441682c90d1a 0xdc431839705c6 0x21c04f81df0116)) (q (w 0x3e40bf843c81f3 0x2c2043c09f010e 0x119c523409f88da 0x1e9c058cb0d0912) (w 0x21c32b80cb0d16 0x10207cc03f1082 0x62c4a1404186fe 0x2dac46c82bb1536))) (q (q (w 0x9b4163831111e6 0x21c18a86690d16 0x137c4d341a3803a 0x74230808307ca) (w 0x192417942b98982 0x19b429f853d06ba 0x351c541878085e7 0x81416082330522)) (q (w 0x163c179423384da 0x57411987a685e7 0x12041638d2d01b6 0x143434583c3104e) (w 0x36e2f784c1003a 0x8ce28082b90f0d 0x370435c81f105b1 0x21142c8851d166a))))) (q (q (q (q (w 0x211c06d87a70466 0x3e42f781a3109a 0x4206dc0870caa 0x7427584df0172) (w 0x3224425401d8982 0x2e601f808701b6 0x640078015020d 0x267c1ae83c081b7)) (q (w 0x2e605c884081f3 0x722083c2530691 0x94c041810703ba 0x19ec41941a38592) (w 0xbb417941c98cee 0x8ce1c0808683bb 0xb1215cc1f10d71 0x1652119c0b90466))) (q (q (w 0x195c6748d8b0a32 0x8fc75642f384c2 0xbc46f1431586a2 0x195c49489030b0a) (w 0x33a41778bf4865f 0x85419780c105e6 0x3cc46982a90046 0x19dc130838110e6)) (q (w 0x149432b808710ee 0xbce1198e1d10fa 0x636416868d0319 0x2e411980b505e6) (w 0x21cc09583f285e7 0x37045fa8ae70702 0x18e44e4802909b2 0x21dc28e867704c2)))) (q (q (q (w 0x21d470e887d0b22 0xf0c40e823305e6 0x8cc05a818d010e 0x5fc3d640298172) (w 0x8cc05c8029016b 0xc7c30487ac8053 0x183c43985d911a6 0x4fc416845f0702)) (q (w 0x2e40148255010e 0xf0c07b823305c6 0x2e401480870bde 0x36e06d87d6810f) (w 0x2e401480870b3d 0xee421d402981b6 0x16e02d855f0ac6 0x61c01585610045))) (q (q (w 0x14940da80cb1352 0x209c13086550a8e 0x21346e68e00810f 0x21c4b188451da2) (w 0xfc014883f1096 0x21e01f802902da 0x279c23e83e306b1 0x27ec1d785f714de)) (q (w 0x144c01f80b98982 0x21e01480db010e 0x1b3c35e84590021 0x1b7c2868c590c82) (w 0x636283803f02ff 0x21e01480db010e 0x38ec324830b0675 0x64c126833d164a))))))) (q (q (q (w 0x280a119c3370592 0x197a171c24d0c8a 0x1af44f842f39b9a 0x275c418852109ea) (w 0x20e43d283811056 0x5c41b80cb05e6 0xa404382c505c6 0xcf628980b88617)) (q (w 0x1a2428682eb0615 0xa404382c501b6 0xbae1378292810f 0x2ce03d80810165) (w 0x4d42098ae50521 0x57c336853d0a82 0xc2e165852109ea 0xd3601482f31099))) (q (q (w 0x1c1c1d981f90e41 0x209a013c02702a2 0xd66014815182da 0xaa418f80e10921) (w 0x19143258171054a 0xcc14c808504be 0x16dc0fe8207070e 0x14f42a081350826)) (w 0x148427a815f0cda 0x19c67b0052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,309511305987302251089151295506),(3,127008962437172),(4,220453289377796),(5,132506520821961),(6,12215050373),(8,14631420108),(11,1148550411634352168),(13,77077913371525862603014318),(14,1148550410560675997),(15,127008560046272),(16,26391030702085),(17,522446697188737029),(18,522464289576001541),(19,137489031775204724804542072441543038640149),(20,140203169316904),(22,936845489248256133),(24,64986515060305552884154408),(25,347129889809569806100348218852736674201640),(27,712789),(28,116561655931021),(29,16980123831),(30,42374010715946587046437488984683856004),(31,14363033792),(32,567037292566379003711650332805),(34,3800484189479333322759),(35,4764893191),(37,1148524020133920808),(40,936845489248239751),(42,4705979597358883394684320961953832),(43,623994626103760028049965744168),(44,14430150857),(45,74357498236005668642996367),(46,72846304058972241673969799),(47,1085498365838753965),(48,315820422545363654568992668773513369501736),(49,7969930299079092658311),(59,79723788034088),(61,110510113611816),(62,79723788017704),(64,110510113595432),(65,110510650499112),(66,8560081975006121230376),(67,1148534458916708392),(68,900795251014271017),(69,117661972832342),(70,8892037788393221955624),(72,594277112988789783760586473607),(73,131955757547605),(74,563001636575420442),(76,8449478081654073696308),(79,3136171686807120019475),(80,8523364137141049639047),(81,77078097838970447452274850),(83,7859182271294428389428),(85,14362878038),(86,42374030995876078715027158934762201129),(87,14430101705),(88,609131486507667276647652565012),(89,8523301065852458090536),(90,9408794346821383520296),(91,6383280597668063223860),(92,9408884439713444339874),(93,8560329705973257527336),(94,7748474770410060284051),(102,55531041890309),(103,26297235908875982630600708),(104,86321663205428),(105,117107988783156),(106,86321663090740),(107,117108525670452),(108,117107988668468),(109,1736867),(110,16980123703),(111,4686035973815725793288),(115,178676478173188),(122,900789752046477365),(123,106115153920072),(124,8560320664684242575420),(125,279801652587471652243129090089),(127,391843407506776071),(130,860287595594170409),(131,7121298999747529547816),(133,38387748452092991066390565),(136,851271047671849061),(137,9408965499558934593647),(138,1687744),(139,140204713058519),(140,14631420061),(141,16980295735),(150,4990062091780815136696132941717512),(151,1071983720276877513),(152,572025877320769606),(153,77072821421555200957923350),(154,604184865318429938479321612437),(155,9261373532570748764310),(156,311998672964313385240023867446),(157,37783064388525123602513928),(158,314470623701856936328474230857),(159,132506789158952),(165,17114505417),(168,1080990918591905846),(169,10773348923201055662084),(170,74357129228998971589320742),(171,95118829191208),(172,38386083265389311663699432132508557352),(173,125905692565544),(174,90718635196456),(175,125905154768936),(176,125905155432488),(177,1130498624762978356),(178,125905692565556),(179,5172611205551020908122778902126644),(180,125905155432500),(181,69827377938542),(182,1080990918591905975),(183,1026915284114505781),(190,522473086676082733),(191,9408924972660920344738),(193,8892285512764160114728),(194,10847144912193109426215),(195,30831298131823994318684164),(196,30829600855720029130375172),(197,100617059360808),(198,77077913371524212932755496),(199,9408920460263387832503),(200,100616522227752),(201,127005875298344),(202,127004801294376),(203,72543592750013743658762375),(205,631419243840446822990715346996),(206,4868350298464477935338960794452081),(207,2843673084563584886250211104072726604712116397),(208,1035923583015108649),(209,4706016738280661644627941843410984),(210,101717039816745),(217,35063018196902400187596806),(218,8855477605105363583158),(219,9408924963311849930914),(220,14362787863),(221,130300517195796),(222,72846340790326953545629736),(223,55531041890345),(224,6789194543930004275240),(225,8560118009300832780328),(226,105565532897321),(227,8560118003803140194344),(228,15436529783),(229,8560118009300698333224),(233,4648863265240792809516),(235,531481384569970729),(237,16978993205),(238,70126146885084519084826676),(239,126458200227942),(240,14647106647829904506884),(241,5172623588276476288214468022739060),(242,869298643609600052),(243,102266259734690),(247,4169459600601727221800),(249,4685981958108189401125),(251,549710667369640005756527239209),(252,3726625152293264719880),(255,33549831559837081724575750),(256,77078097884011393206190231),(257,8744801627218558124072),(258,1080950232232017972),(260,70126220906306276448321669),(264,140202229817551),(265,69825900978223),(267,292187097019033137788999819302),(269,454910296507867143),(270,61026586763311),(271,382836208453361669),(273,105016045478050),(274,69827176570927),(276,9408339429381003067414),(278,628946084029577262529404018834),(279,1148524020670799912),(280,9335137995816192082120),(281,77078356093371535997550632),(287,106114751782952),(288,631423777828756690617651929128),(289,1085469776657268776),(290,138550747037736),(291,1085473625686343855),(292,106114751766568),(293,97318390079528),(294,9408879915220948369448),(295,869299193298165812),(297,106114751537192),(298,132504104607784),(299,132503030603816),(300,631424986090592553798444965929),(301,14631444681),(302,631423777828756691168817070237),(306,63775231475731),(309,1572988),(310,12282388532),(311,12550823988),(312,12013690932),(313,9408920468508986761256),(315,1085494519158989007),(316,139654956302420),(318,32988905898004),(322,3320765255823988736044),(323,69217939977452939333476404),(324,8449478085502699847732),(325,391853303446970375),(326,103914923008052),(327,631423777755100336306609701014),(328,846777896022474804),(329,9002857885867223318580),(330,527418073890981761762179579956),(331,9002839868169239298100),(332,9002857882567748780084),(333,16980304073),(335,3732416491514292797456696350531657),(336,4058747614811174461495),(337,34088551759894),(341,1148550411634417840),(342,77077913371533558848872610),(343,563017030543646797),(344,9408879931164470411304),(345,4612194980714175078420),(346,463909248687333417),(347,47833655091220),(348,68726724861989),(351,571983915489628312953298804776),(352,828757449729155124),(353,631422266302646385993256173609),(354,117661972832341),(355,101717106917416),(356,106115288719400),(357,106115287646248),(358,292187702994657026689372307464),(359,1080992018976014377),(360,9408839333338694475817),(364,4612208495361280819244),(365,959370085729984564),(367,131404458352765),(368,8449626711987856973876),(369,9408879927316247404584),(370,140200686117036),(371,9798992004),(372,563017031214342189),(373,9002857887516893413428),(377,140204712976599),(378,9408924972109151084706),(380,16174997717),(382,572019281996062765),(383,103916399468596),(384,139100906020916),(385,106115557072948),(386,869298642468118583),(387,139101174472756),(389,594281042772628935630511308840),(390,16980090932),(391,103915459944500),(392,1139511322648936488),(393,139100905775156),(394,7121298997547029995560),(395,10773348923201055662101),(396,571987392802971689),(397,9371900821838244265992),(398,554006531545792532),(407,309515234996215998633901981700),(408,77077913330981370321977396),(409,9408875425917187055816),(413,5172618633494152180603390147264674),(414,9408879927316784103464),(415,531454995955261447),(417,15436791927),(418,1085473622800318600),(419,41875570502413332156125882330327040157),(422,9408807868072874442792),(426,1148549861811642583),(427,55531042054197),(428,77077876405978471474839592),(429,207990551248641166323510034440),(431,287232315395996402943254691880),(432,19275996689211984476503616796529999918),(435,1130533264211607716),(436,17046683772),(437,522446697188892677),(438,130306558001353),(439,74356907868083283227893843),(440,558479892791279660),(441,68723436593188),(442,113263053611142),(443,9408879927867479810249),(444,7969916788280344510597),(446,1139528916715233442),(448,17114521801),(449,1148544363246821576),(450,5704417299),(451,954875284611965060),(452,68725584339012),(453,572025878461734959),(454,74356059173765447081541684),(460,140202162692246),(462,572025879065714767),(467,490921499461754888),(468,963886877013344311),(469,1062977070776754213),(470,56630687752233),(475,1764750396223819852622602906550290),(478,277328795266207825829244248134),(479,19608465952385593778734403817847562281),(482,20937876514619975096159613612529664041),(483,72846303851792363083071528),(488,8523276338),(489,463918595274367017),(491,9372085518361368797377),(492,122604070346807),(493,9003096601389707141321),(494,70126146939162904421793832),(496,14698610896),(499,39881545959617351220865758086777028660),(501,224306412503116),(503,959372835784204340),(504,490925348289355796),(505,51682885427219),(506,67627750432788),(507,572019281995890735),(508,38388006967750691788636218),(509,7859159749997756579892),(511,76473081517822177854128181),(515,572025879736991852),(516,72846304000435343800713412),(517,76473450466222147844489392),(518,14899937485),(519,463909248217456662),(520,594281345004146896826260308020),(522,9298122889585092427828),(524,1824021626463764484),(525,7084112730888442814517),(526,572025878931587117),(527,69827377635407),(528,572025880072142871),(530,33854018585800178959499308),(531,3726625146244608327700),(533,224854020571180),(534,572024230469492830),(535,631422266339602925635977617570),(536,117660696887381),(538,572013781216305193),(541,16040190086),(542,14363033756),(543,9002839860471583375411),(547,504452641725202508),(548,631419546256495281921452195974),(549,68727664943181),(553,1040457422299242536),(554,626470506219260313242596294708),(558,8892253978219175354504),(561,55617340003327623834951720),(564,572025875709927444),(565,8892402627247810994377),(569,14757800630218742456338),(572,563012081533165641),(573,1108005919353659527),(575,8560329705974398378119),(576,968374534258720808),(578,74356059205296692592427048),(579,1031427681042202664),(582,5704810516),(583,3800484190580187258921),(585,47832715681845),(586,9002839868168164769829),(587,64987585093062865529471060),(589,8892375592999286972478),(590,56630687965263),(591,51682885550102),(593,1139529467410128980),(594,77078097883990500673249332),(595,55617339782623201728381015),(596,463904850171043881),(597,1753174),(598,959370087072161844),(599,132506789388328),(601,999917878962077846),(603,9076843046387409870887),(604,118211393167510),(607,69218124440399974285623348),(612,14757823148216879308818),(613,16980033590),(615,5704687652),(616,76473634987712128990503090),(617,270245117720600596),(618,572009384579162156),(619,140202430963895),(625,4868347817747257159006905627877416),(634,128108608659496),(636,463925193283657781),(637,1085494519158989001),(639,1144052856031903798),(640,128108474212392),(643,132506789404712),(648,38388006922695450907066412),(649,128108608430120),(651,77077876405968025511034932),(655,1080992019110232105),(657,15436906723),(659,1139529467410522167),(660,572013783363952695),(663,563005485335617581),(664,14942254543110095839236),(665,1080992019110461481),(666,8560329699926614810760),(667,4353936061183467905065),(668,495452590436966473),(669,604186074354943536040579342389),(671,1062977070777794724),(674,16107872368),(682,74357387384380797488382004),(683,73752924452052736723288116),(684,21460573363691889757585447),(685,950323298754396180),(686,963886877013368887),(690,572019281996062790),(691,42374031015687955711053567145438199981),(694,8560320698773867495464),(696,14610330262619317436489),(697,973058654090266867435919736872),(699,70126146975193350708174888),(700,40546322184599290544206982332363620404),(701,69826908110903),(703,504452641725202501),(704,8449437548705657290792),(706,563013729055580180),(707,4612235521361185726513),(708,531481387455733807),(709,454910296507981865),(710,4612194981816908292169),(717,980486898678163469707078221865),(718,76776087785532471915823172),(720,97311678341156),(721,37480722248663321169739820),(723,103909553512468),(725,1139543212446818480),(727,68726725238869),(729,1148549861878628542),(730,16980426854),(731,1135039063399170220),(732,2535603291981519605142432944341036),(741,906210496653208166023113195598),(742,2555860942179922658159066190561298),(743,77075920911479125554020514),(745,1085494518219399369),(753,37783433390990831190089736),(754,1040457421293019176),(755,1144046262788341934),(757,1144046262788145326),(758,1480759518735630159382039777918980),(761,9408879927316179714088),(763,1148544913002610889),(766,4169450593401734242312),(769,77077913376038257987870882),(770,562979093835259945),(771,40878466857411162469216502701664518184),(772,7121298993149788831901),(773,8781695141207789461705),(774,4888632711996585157724487587962920),(777,46733271146516),(778,314474552710833739215743172652),(779,36876591452319023832162323),(780,309520677302267114360011931652),(781,309519165997400627436425879556),(782,42374132435152128302788250912275374102),(783,69825297104947),(791,5172623588275406286961456410189865),(793,1022420481855356980),(795,9372081013110996713556),(798,74356059200793091890380840),(806,69521056867044041353928726),(807,572025879736991845),(812,594280437793124716511207915572),(814,4353927053983474966569),(815,16980304078),(816,1085498367584018637),(819,1144014371380240478),(820,16980549684),(822,16443547700),(823,16443416628),(824,1148549861878702270),(825,1745088),(830,1139520669840113718),(833,64986884071752070709035060),(835,4612077871730834972713),(844,950362887817560116),(849,139652204838999),(850,495452587550883862),(854,563012082606973001),(856,9408875411621320867892),(860,8389492796),(861,1819484489450373164),(863,74357129233564145680179283),(864,3800421132488084480022),(865,9335137996365947699364),(868,8523849751),(870,3800470679781305139209),(871,77078282351452681131393186),(876,69826371108926),(877,77077913330993465621053602),(878,9298194941127789363241),(879,140203907670235),(881,77078245480477026706448434),(883,140203706269886),(884,9298185943824139460677),(885,1144052852139155509),(886,213856219611140),(887,8523276326),(888,216055242866692),(889,218254266122244),(890,68727664713788),(892,222652312633348),(893,224851335888900),(894,5172623585254161671614553886457896),(895,2656511300495478931460),(896,3350793),(897,4353814441452332482601),(898,531481387455406087),(901,3252517),(902,1139543212245459120),(904,3350821),(905,631422266302610350598564192297),(907,3252519),(908,1135007170179334231),(909,216057927548972),(910,9298118361792853803060),(911,217707194990636),(912,213861052039244),(913,222105241501740),(914,463901001410486280),(915,261235719509737512),(918,76775645023141755612676297),(919,220458121805900),(920,1080925488924762133),(922,140202632265839),(925,572024230805094463),(926,21103786568223535939442643953273323524),(927,572022031244566587),(928,3318085),(930,307044192318060186777042665492),(932,3252551),(933,3318087),(935,222657145061452),(936,218259904036963),(937,217709342736460),(939,72846488364282292471103628),(940,9408911456363406213270),(942,46730720731144),(943,77076953631865690034462761),(944,8892371100950303449128),(945,1148550411634516158),(947,33853944789827131569438764),(950,495452587550908438),(952,58337460017976883677511734),(961,1139543212849668297),(964,1139511872674177076),(967,139102583701558),(974,131951194325124),(986,3763527634444456624148),(990,131956026753228),(992,30240126844950),(994,1031441426750709908),(998,35665599322618872151064580),(1002,8412670170696606195753),(1004,38388006967739144835907630),(1018,8389091381),(1021,572019281996062758),(1027,531458295094239254),(1031,4612140912229879193622),(1032,37481054114404717065183254),(1033,58337718272391713299030070),(1034,255033179546553311831286497284),(1035,16107774064),(1036,16107044948),(1037,16107880560),(1038,16107044936),(1039,47831507435527),(1041,1080964527896445060),(1042,106115288719412),(1044,30829748465705265861550086),(1054,4685981958111545188425),(1060,15301836900),(1064,287220224957064504800886964228),(1065,287220224957064504802296365062),(1066,1139543212245352635),(1067,391853303446970388),(1072,7932969247039644942388),(1077,860285943037747222),(1084,572025879736737840),(1090,8412422444675662381108),(1095,626473526762809309505466318900),(1099,6789068420597026693172),(1103,255033179546553315131432206357),(1105,12214829110),(1110,8412688192242478899252),(1112,69827377741879),(1113,1148536666665402503),(1117,46733271195701),(1118,46733271162933),(1119,117111814422600),(1121,463922444504735766),(1122,8227819878902483312678),(1123,74356059178275094828253334),(1124,140203706269907),(1125,67624126308374),(1127,51682885394454),(1129,47832917008437),(1130,56629010030633),(1131,8523265057949247488175),(1132,1080982120351064196),(1133,47834259308599),(1134,391851654649405462),(1136,63778318884884),(1138,33854018585810625662386222),(1139,33853243714465441887322120),(1141,38552297649236088332736271831444766852),(1143,46732935602212),(1146,46731995824133),(1148,117661166960712),(1149,69827377872958),(1150,1004367593928802326),(1152,139103657705574),(1153,30240126828564),(1154,8892375605649576943782),(1155,9002857885865813893172),(1156,1112515566226948150),(1157,563017031416160333),(1158,1148524020469530807),(1160,34088551882774),(1162,69827377619015),(1164,1085473625350619188),(1168,522464290582978580),(1169,572019281996005438),(1170,4706053883131596377779641322233988),(1172,32989040254996),(1173,8523538487),(1174,7932928714642998607924),(1175,69827377897575),(1176,846777894210412596),(1177,531481385576685615),(1178,74357940935341591244529842),(1182,31131979875570177766735876),(1183,9298240004069145616585),(1186,32989040255012),(1188,140203236384958),(1192,88255274414892394825711620),(1195,139652339761278),(1196,454892702644117542),(1198,8523849836),(1199,97926681115942210632744964),(1200,8892199939423438389405),(1201,1026930679088848965),(1204,477900470105813108245454307348),(1205,1085498367650955437),(1206,309503447969474753250602401796),(1207,1148555905367113890),(1208,47833453936695),(1211,855785096552194183),(1212,63777379082260),(1213,9408708773485896409140),(1215,40136872591401),(1217,8412616117598292582454),(1218,563017031415865413),(1221,1148555359906750654),(1223,554006529867948052),(1226,4612194980716322824252),(1228,8449437545956878884916),(1229,70126110225840185393356998),(1230,8389287996),(1231,68725181546556),(1234,382843355278901268),(1236,46732801359908),(1241,30829305680793252013326340),(1242,4827785482278566801817606686490711),(1243,1085473625820594321),(1250,69827377897573),(1251,68727664943205),(1252,59380540940356),(1253,7674638263315883761806),(1255,454903698095939622),(1256,55531042054164),(1257,1040437078246473768),(1259,4612194980716322824212),(1260,68726255132717),(1262,1022420481855488052),(1263,40135395975206),(1265,69825901289545),(1266,495452589698629654),(1267,8560271153680745021573),(1268,9408708775686396199057),(1270,563012082607079492),(1272,16107815069),(1273,631419243840446821342454792354),(1276,1040450275608510671),(1277,127008291610825),(1278,9076770979995400183955),(1279,972895730301067411),(1280,222656809050118),(1281,1148555358362935479),(1282,109960826789897),(1284,869298643609600157),(1285,9003056068993060733037),(1286,55615199897253658359308340),(1288,531485236082286630),(1289,68726725320740),(1290,38388006990269788900204597),(1291,2535548814156867580247910194921476),(1292,1144046262788087982),(1293,38387490413869084560539692),(1294,454893802491289620),(1295,970580657911900948314630455302),(1298,9408911461309530554439),(1299,7121271975400449523869),(1300,132505514156118),(1301,1139548161054310509),(1303,382846104058011670),(1304,9076870067985173766183),(1306,563012082606833700),(1307,1144052858179518559),(1308,106115221545127),(1309,68726255394893),(1310,508966136688713776),(1311,8523251547150365376687),(1312,210474894029341685010047090692),(1314,896281203945783334),(1315,1108003719927685321),(1317,69827377741886),(1318,69827377684542),(1320,9076667383459068690484),(1321,30226466282644251840389124),(1322,463922444504588329),(1323,16913170549),(1325,1139548160853319868),(1326,463918595878494230),(1327,9076843046387410083975),(1328,62129655373895),(1329,69825901027369),(1330,563017027187785773),(1332,106115556941876),(1333,1085498367449571504),(1335,1148536666665304214),(1336,8892371100950437871782),(1337,6308945990),(1338,8560329651539981877303),(1339,222657480679500),(1346,8449437545957482864692),(1347,572025877454987272),(1348,69826907979835),(1350,105011279749173),(1352,572019282331623472),(1355,1085464276951466120),(1356,56631627399206),(1357,9002857885867223064628),(1358,628946386445513125418786996417),(1362,40135731363845),(1364,6788964824609578360884),(1365,7969930299079092404295),(1366,77078097884006443725979810),(1367,9408947485154249990166),(1370,1112492474402897972),(1371,9371972920119111884869),(1372,77077212183564285625335970),(1374,454896551270432809),(1375,1787959289978093572),(1376,572025876381073454),(1377,572022030170824763),(1379,3136320334185749331972),(1380,6936804489577269633076),(1382,140204712845502),(1383,869296994543485073),(1384,218256749289476),(1385,64875347238962),(1389,8523595831),(1392,37480722248671019093557292),(1395,64875347238931),(1396,1148557008100319422),(1400,60480052543558),(1402,4353895527687108616233),(1405,454910296977907753),(1406,33854018585804027250196524),(1408,7674750854955835465861),(1409,972894630654926900),(1410,9003096605238333579460),(1411,32988906012692),(1412,9371914363979785339006),(1414,13825999005),(1416,1148524020133584948),(1417,68727261855803),(1419,4353940564784772931625),(1420,572024230804594735),(1422,504435047391412268),(1423,4280131069388460826629),(1424,314472437422483618816598573094),(1425,8523395679932775022793),(1426,1103486374659940518),(1427,8449568153646620778548),(1430,68726255427661),(1431,454892702778163205),(1432,9408974517205159870566),(1433,522476937315917860),(1435,39035414544391),(1445,1148550411634589886),(1446,56627600588807),(1449,43985364631593),(1452,302093037177446991626880040997),(1453,108312969494662),(1455,55528558764037),(1456,60480052568102),(1459,90714608631849),(1461,140200551833772),(1462,314470623664994976676645617668),(1463,1144020420103487600),(1464,572022031244574779),(1465,64874877435942),(1466,8043748802220925706402),(1467,463901001746030614),(1468,1139543212379906212),(1474,495452590638030889),(1477,91811972677640),(1481,463910897484898340),(1482,1040453574143418569),(1484,72846304000439192561197192),(1487,604183655912936430039030988932),(1488,75566940623003356736667826),(1490,74357129233564152391712914),(1491,109406306467881),(1492,906210194089666827543604756526),(1494,1783487578738401321),(1497,14462706768234515324934),(1498,9076798001593969721415),(1502,1085473625686343825),(1505,4280131069392286523469),(1508,70125667463443971732283528),(1511,574473094970082798742581878982),(1513,869299743725289634),(1515,77078245480486929828659406),(1516,56630687899667),(1522,69823657410009289765077124),(1526,4353895526039519092809),(1527,563005485335814217),(1531,531481387455881295),(1533,218257957208073),(1537,3732416503301393357200823033716806),(1540,9408924972108614082722),(1543,26642407428),(1547,4353940564784773193801),(1549,69822679662614),(1554,55531042127945),(1562,292182262348916477983153790980),(1566,47832446959624),(1571,216057591799814),(1573,132506051076297),(1577,1148550411030347951),(1580,1148555360108077278),(1583,140203907473598),(1594,64875347238965),(1596,106115221553215),(1597,8523276341),(1598,9076798002144061571207),(1601,43985364615209),(1602,562982942461566996),(1603,454892702778335252),(1605,572025879736934462),(1608,283753167957860360),(1609,1135039063399170237),(1610,77077913371533560258347208),(1611,7674768869354344947848),(1612,10846928735012546469897),(1614,1049465172316979241),(1616,1108005919353659542),(1617,628947897750361596845895565510),(1618,8892375597402300121224),(1626,16980181064),(1630,4888635187575022654970029940457648),(1631,64877494984723),(1633,1144046262788145329),(1634,8560262142083442729029),(1636,47832447107091),(1637,67625804152854),(1642,4686004479958308077606),(1646,423386197889835030),(1647,51682885484599),(1648,8523538514),(1649,27203967239142594794635270),(1652,68723033915437),(1653,131957436235919),(1655,563017029335531597),(1657,51682885427238),(1658,17047142519),(1662,508967235126427693),(1663,1148536116573946006),(1664,62127776063527),(1666,563012082606710825),(1667,999917878961823879),(1668,999917878961578119),(1669,2353039319001465177594693394219044),(1670,224855832305670),(1671,8523726935),(1672,7919591511),(1673,572017629976780822),(1675,572013781216206870),(1677,277332120254906584634660798468),(1681,17531416839961858464342022),(1683,7121271971552024608925),(1689,17047535735),(1694,4686022498755535536207),(1695,138552828133500),(1696,4686022498755535159343),(1701,1148555360108077246),(1702,40135395975204),(1705,34156250045217882449068076),(1706,46732801130504),(1707,5704925237),(1708,69827377856572),(1709,981881485521961093),(1711,1148550411634647206),(1712,34156176249234388490338350),(1717,1148555358832697527),(1718,963883583378350217),(1720,454892702644117512),(1722,14646962515047495122948),(1723,405368501919383624),(1725,17531453724441157293981700),(1726,572019282331172911),(1728,55531444805705),(1729,454917444138770437),(1733,8389607484),(1734,13429734148748914294845),(1737,238713322789208069),(1740,69827377356839),(1742,274751466596843564),(1743,27203708975712865108738092),(1744,563013732343971891),(1747,1085495067505197167),(1750,628947897750361596845895303334),(1756,8560329705973458854023),(1757,4686022498755535536175),(1762,62129655373872),(1764,41875631369449486008200261808541991044),(1765,16980295766),(1771,1112516666678870180),(1775,572022030506639422),(1779,558480992504234021),(1782,7121298999747663904913),(1788,9408884439714383716527),(1796,69827377872990),(1797,454917444139032612),(1801,8892375605649106927791),(1805,1040457422299799716),(1806,16980279380),(1809,287232616705001498078764646404),(1810,292188005152419547238335954948),(1814,2072663),(1818,572022029969711126),(1820,4353895502397200211990),(1821,950363987329343654),(1829,9999400968),(1832,69826371108911),(1833,1148474535667376183),(1834,224853684822022),(1835,463918595274473513),(1841,77077876437505318000713878),(1842,1148536116573970630),(1847,1108007568553976006),(1850,982960056644340609500383092757),(1851,405366852517289988),(1852,954846144130785364),(1861,572024230805119023),(1862,454910295165706260),(1863,252555787978608090124245843972),(1869,1148550411634647175),(1874,117661972742198),(1884,140204713033943),(1885,17047396478),(1893,17046683732),(1898,4612194980716322824245),(1902,563012082606972948),(1903,47833453944854),(1904,391847804814934023),(1905,2069021200181584978961069907263492),(1912,29140346839060),(1915,5922750836581683778209939072581669),(1916,807167736395659413863899660294),(1917,19276098101260002734855728285442482217),(1921,968375087236694163),(1923,14899937361),(1933,968389930576437382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755658 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c51a817d004d 0x258c23c89951b02 0xcf432a85f3108a 0xd64019833d107e) (w 0x143419e82f3069a 0xfc043802901b6 0x9e01480db031a 0xb94124830306a5)) (q (w 0xb2c162850d0dfa 0x1a2406d8087004e 0xb8c0b640278052 0x10f2043c0290067) (w 0x210419b82c9062a 0x21e01380db010e 0x94c37385df0c11 0x36c63a878d063e))) (q (q (w 0x210433d80270052 0x21c41687ad0a1a 0x854771417d804e 0x3cc06380c10f82) (w 0x21cc0c6c8d30f6a 0x151c043882d02fa 0x2102043c0270052 0x9c0148087002e)) (q (w 0x21e2098c928053 0xa401380b51081 0xe3c09b86e4804f 0x38e4168831f01c2) (w 0x1232014c68b0952 0x96205ac2830756 0x12d42598643071e 0x3141c241378d16)))) (q (q (q (w 0x28bc07481b2818b 0x2c441f417d8caa 0x32c3d3865502fa 0x20aa058c0270d16) (w 0x32c0be82078702 0x9665028d5482fb 0x355a152cacf1ab5 0xa9412c84c10d7e)) (q (w 0x38446c85bb19d6 0xcdc3548e630dce 0x143434580db1406 0x5f401380b106aa) (w 0x19dc2868029004e 0x38473140b1804e 0x212c40e8337145e 0x20da168c50d02fb))) (q (q (w 0x19dc05882d10052 0x1e4a058c50d004e 0x1aa446c8ceb054a 0x135c19b8e630dce) (w 0x143406d88471406 0x3ac4b442d18162 0x20cc0d2884705c7 0x2c406582d10392)) (q (w 0x210a058c0270caa 0x2c40e4c037058a 0x1ac1ca83ce8163 0xc9c10b406b8882) (w 0x19ec0b9821d046e 0x1fd438f421784c2 0x85c062c0c50de6 0x181410f867b067e))))) (q (q (q (q (w 0x1104671421d84c2 0x25b2168cb5312fe 0xcf651789df01ca 0x20c4415856b0171) (w 0xd3617980b0867f 0x17dc0708a2f10dd 0x280c19b86431cc6 0x204448143558a1a)) (q (w 0x19ec13088bd01d6 0x32c42683551072 0xd3601380b1069a 0xbec1c78a3913e5) (w 0x27a416883091412 0x4740928785012a 0x148451780e301d2 0x1e941598831067e))) (q (q (w 0x36c0d280cb104e 0xa9412c42b3804e 0x38446c81030876 0x1aa473186e70bee) (w 0x280c26b83370c86 0x2c406d82b302da 0x8741a680270a1a 0x2eb2058c027069a)) (q (w 0x966517833d15a2 0x69433d82e31095 0x2c4398817d106e 0x72401386550a1a) (w 0x1db418f81128163 0x1222089c1790546 0x8e432a8725021a 0x2546778d5282fb)))) (q (q (q (w 0xc8408f86250eda 0x23545b980eb0256 0x5540be81790cee 0x2dc4f9415582f2) (w 0x9bc5b984bb02e2 0x1a2c12f86490c96 0xc84193871e82fb 0x186c15c42b38f9a)) (q (w 0x3bda15ccd4d0bda 0x290438581ad0d5a 0xae411c8bad1af6 0x30c30c8321064e) (w 0x19ec32a8073021e 0x3992171c0eb11ea 0x103c089838f0c86 0x143409b80e10a1a))) (q (q (w 0x213435888388227 0x33fc671855a826f 0x254168838f0726 0x10c08e812501c6) (w 0x195405f82051c96 0xc3c2ab40e380e6 0xb404442d18cda 0xb445b58e62805b)) (q (w 0x1634136884501c6 0x14344238827107e 0x13b401384c1026e 0x3722044c0db0162) (w 0x19143248bd707da 0x5042d0834e85f7 0x29a4168829905ca 0x10dc67f42d18cda)))))) (q (q (q (q (q (w 0x19143258bd70dc2 0x1634071883105a2 0x22435888331056 0x130409b850d0d16) (w 0x36c05884ed004e 0xbb41ae899e8113 0x19b42db82990a7e 0x3542758169016e)) (q (w 0x9b446c8787108a 0x211c413883f0b1a 0x9c26081370a3e 0x22406d80b109da) (w 0x19b417d82d081c7 0x163403988311c96 0x1ac4419882b001a 0x4dc04480e101c6))) (q (q (w 0x2c406d84c10a3e 0x13b428680270d16 0x10341088010801b 0xe04006850d0666) (w 0x17741da8758801b 0x28a044c9f10a1a 0x392c05b40a385ca 0x384415878500e6)) (q (w 0x38c412825c81c7 0x1a2c0a880890146 0x2c4006850d004e 0xddc3de40e381b6) (w 0x4de26084eb13f6 0x1e92006c00d01c6 0x2c406d87a70d62 0x209448640e3801a)))) (q (q (q (w 0x54405183030f4a 0x38c006850d0d16 0x211a006c0db0162 0x1db2071c84d02aa) (w 0x1b7444d831f0e6a 0x19143714211853a 0x201c6ce425d84be 0x22340b98995028a)) (q (w 0x19ec39289df1a9a 0xc7c3e6414580e6 0x51411a8239069e 0x19ec0398e4b05a2) (w 0x554434414594d2 0x23d4108825d028a 0x1a2c05880e301d6 0x9c006867b0a1a))) (q (q (w 0x1cc39240e389da 0x38a0a2c89b10de 0x5543d940e38702 0x1a2c3d380dd0f72) (w 0x38c00680270a1a 0x556102828681c7 0xee4070869919fd 0x84614882051c96)) (q (w 0x5c40be84950359 0xc3c0cd89f3040a 0x5f6336852105fe 0x27cc0cb826f1269) (w 0x22411a817100a6 0x5040b28d4d035a 0x1e1c0be821102aa 0x283442285210cda))))) (q (q (q (q (w 0x213441f81b500e6 0xa74286868b038a 0xbcc013800d0cf6 0x14e06d80b101c6) (w 0xa9c05f83651241 0x22407080b70f9a 0x1e64127831f03d2 0x22617186550cf6)) (q (w 0x2de3e6831f049d 0x22407588f50f16 0x1a2c02980a303d2 0x9c006867b0a1a) (w 0x36c05880e305e6 0x1e9c029c0e3026e 0x93c18f87028113 0x28c33d81e90ef6))) (q (q (w 0x34286868b0112 0x36c05880e3004e 0xc0c54d400d80a6 0x14e28b8ab90c62) (w 0x1060b4807f0081 0x212c501882500a5 0x3405880db04da 0x130408940538a1a)) (q (w 0x38e006884a8113 0x19ec09bc1790599 0x1e5a0bec81d00e6 0x19ec07588f5016e) (w 0x5f444c80a303d2 0x1434029883701c6 0x9c06d868b001a 0x29a40aa400d8162)))) (q (q (q (w 0x3600681c880a7 0x236421d82a50f19 0x398c37386a90206 0x210450184d7066e) (w 0x1434006882d01b6 0x2de0068e1c8163 0xacc08783211ce9 0x1cc071c0eb18ea)) (q (w 0x21d20aac2610c0a 0x29bc2b580e1101e 0x44c43b83af0172 0x36c0aa88630982) (w 0x2c4130867b06d6 0x2dc43e80270cae 0x197443b40b7801a 0x2b3417985bb063e))) (q (q (w 0x19ec006887d1d72 0x21d205cc0270162 0x2fc3d682d1138e 0x2abc4318073021e) (w 0x3ac420825d0702 0x2e405b850d0d16 0x9c43d80b10cf6 0x17f41e240b1801a)) (q (w 0x2e670e887c816f 0x840014113801a 0x100453b83f30df2 0x1c8c71c88770b66) (w 0x85c24980fd063e 0x98430280ff11a6 0x2c443981130cf2 0xe006802710f6))))))) (q (q (q (q (q (q (w 0x362a07ec4eb031d 0x3fe0898d6b0d2a 0x3fc35482ed1bd9 0x145419b80db1ad6) (w 0x343d6878d01fa 0x3441680fd9082 0x3f2001c00301ff 0x31e446940fd801a)) (q (w 0x210407e882d034a 0x2c44398003046a 0x30f2001c027001a 0x6ba010c06d0042) (w 0x28a07eccc90a62 0x21dc1f9868909ee 0x210406d81791af6 0x9c058887301fe))) (q (q (w 0x1e3412780fd001a 0xc19383210e46 0x21cc07f80211082 0xc7c013800d0162) (w 0x21dc0b88a248147 0x13dc52a8cf3093e 0x16642fd85bb0dce 0x3fc079831f0146)) (q (w 0x21ec05888730226 0x2ea2051c00d004e 0x7342cc81790ed6 0xa8c211804d0de2) (w 0x25c466f8ae70f9a 0x44c36380210146 0x3cc013887b0cf2 0x34058887301fe)))) (q (q (q (w 0xd3c53487ac8043 0x8d4001831f0147 0xe00688410042 0x99c391890b14ed) (w 0xc66f82a71196 0x3cc01082370472 0x19e4089865101fe 0x3443d80b110e6)) (q (w 0xf0c0564003804e 0x3dc19882510043 0x9c06d8839109a 0x2c628680030bde) (w 0xd9c01cc0390ead 0x18c4418882707b6 0x20fa07ec5ad0c82 0x1cc07b884507b6))) (q (q (w 0x6ac0d7814101fa 0xbb416a81d3042a 0x190431886c70dea 0x1b9435380110d2a) (w 0x1b9c2e880b118be 0x1a2c06d850d155a 0x17bc255831f159a 0x3f601380370006)) (q (w 0x2d8441984a5108d 0xb540e9821512b2 0x1b1c07e86b705da 0x1a542dd80270caa) (w 0x1b9c2e880b10dca 0x1a2c06d850d155a 0xc255831f159a 0x2240a240fd806e))))) (q (q (q (q (w 0xa4a07fc0271136 0x21140e2802902ca 0xe2089c29d108e 0x16b464e82e102ca) (w 0x2241ed888c8073 0x18441a581a50072 0x1adc176811304a2 0x1954013867b053a)) (q (w 0x1a5432286410c62 0x16b422c86e70ba2 0x317c37286a70022 0x143406d868b155a) (w 0xe600180370956 0x1adc12882ed069d 0x19540138b85108e 0x16ec34a80db155a))) (q (q (w 0x1a2c37286e70ba2 0xc01b84ab0a1a 0x174407f80398072 0x12ac566850d0dce) (w 0xc7c001803701fa 0x1a2c2868aac8113 0x2240f484ab01fb 0xc06d831f006e)) (q (w 0xe3c070828e8113 0x197415a82a30b76 0x1b9a07fc68b02f2 0x3fe57480ff1662) (w 0x44e41c83371099 0x5162d4808f0ead 0x4166af8e9b0209 0x1aca0aac2610c09)))) (q (q (q (w 0x420b2cd8b03ea 0x1a2c62f86e50d4e 0x1744058417d8a1a 0x36c57480fd0dce) (w 0x45c089850d0006 0x106c41f40b18006 0x63e42387a7003a 0x65e28686e70ba2)) (q (w 0x13ac3d2802101ed 0x9c2f7819704a2 0x5f406d80fd0162 0xc28686e70ba2) (w 0x1e9c62f8b0c8043 0xc0c1a7417d8006 0x3f4010817d04a2 0xc01b84ab01b6))) (q (q (w 0x5f60d2877081fb 0xcdc172833904a2 0x9c00180db031e 0xce40be418f8162) (w 0x15a43ea83371812 0x63c2e8817f08d6 0x9c001850d01b6 0x58c1c3836682fb)) (q (w 0x25ac37081fd193a 0x2c3422785d70e26 0x74286868b004e 0x13ac01b80030956) (w 0x7441f8d4d0282 0x12ac0db802702fa 0x209c06d80370006 0x420b1c7a701fa)))))) (q (q (q (q (q (w 0x74275871309be 0xb9400ec7a504a2 0x3f40138163066e 0x58e01b80030956) (w 0x20fc4b18ba719fd 0x2324235868b0402 0x2e9a0c7c50d0ba2 0xce400d882b1306)) (q (w 0x11ac2b4818f066e 0x36c0b185d102fe 0xc255850d004e 0x3fa00dc0fd006e) (w 0xdc255850d0072 0x3f600180270cf6 0x211c17281e90e05 0x6ba07fc67b004e))) (q (q (w 0x258c039897f1462 0xa74082868b107e 0x316432085d108d6 0x19ec3af80fd01fe) (w 0x1434044801b004e 0x58e00180370956 0xb9460483390acd 0x3fc2e886df02c6)) (q (w 0xa7433d875f01fa 0x36c01b84ab0036 0x6e0448003004e 0x1c7a044c2ef1625) (w 0x2c425540fd957e 0xc0c31740b1806e 0x213436d868b0052 0xc255850d022e)))) (q (q (q (w 0x2c433d80db006e 0x1b7c2b34029804e 0x226a07fc1d50ba2 0x213436d80ff0052) (w 0xa74255850d022e 0x8d400180db0162 0x42014c0370036 0x2c626f84eb03c6)) (q (w 0x1b6a010c17d0041 0x14340138827003a 0x36c00180370956 0xcc43898114803b) (w 0x36c1e1801d036e 0x84286801b046a 0xc01b84ab004e 0xdc10384aa803b))) (q (q (w 0x3dc1c0883e8043 0x17bc255801d0042 0x187200ec0370006 0x1a2c3c9878714d2) (w 0xdc255801d01d6 0x8606d80270006 0x28bc01084650161 0x6c11a865501d6)) (q (w 0x74286868b0052 0xdc00184ab004e 0x1d7c18f80388043 0xdc25580290073) (w 0x843d9867b004e 0xe44344021803a 0x9c01b84ab0052 0xe04010801d0cf6))))) (q (q (q (q (w 0x1b6a00ec0370956 0x1744373833701fe 0x2ed44bf40218a1a 0x232434580270402) (w 0x258c41f850d0ba2 0x6c11a82ab0042 0xdc255817f0ad2 0x6e00e800301b6)) (q (w 0x174436f86610021 0xc7c1288348803b 0x1d7c24b82c30606 0xc2f786c703ae) (w 0x6c43b86771082 0x8a43264029804e 0xa443980f319e6 0x9c43b882d02f2))) (q (q (w 0x94405640298036 0x4422c8167036e 0xe626b833718be 0x12741df84f70819) (w 0x21cc262839716a6 0x100422c81670072 0x135c1e18c5f0022 0x19dc01480f7066e)) (q (w 0xc2f780db10ee 0x387452b80271082 0x67c17240298036 0x20b4079880f0146) (w 0x1b7c2e88e1d10fa 0x84217887510e6 0xc01482f51812 0x9c00d884101b6)))) (q (q (q (w 0x26d40cc896e804f 0x13dc320864500be 0x317c5a5898b0022 0x844398027066e) (w 0xa42e88c090dbe 0x6c420800301b6 0x1dc03e879c8037 0x3c00a82e68043)) (q (w 0x139c3d2400f8032 0xe041c1801a802b 0x14040b081ca8033 0x33a414240278102) (w 0xe600a801a8053 0xe4488831f0ce1 0x6c1cc80e10032 0x15e2019c0190066))) (q (q (w 0x12f44598e6f13f2 0x3c33784750d16 0xbe400d80190066 0xdac07140198036) (w 0x3c1c5a9403382aa 0x39bc1c784bd0032 0x1eaa00cc01b0d16 0x16400c803989ce)) (q (w 0xebc20440198036 0x66286801880bf 0x72a03bcac31175 0x1cfc1b8407d82b6) (w 0x2b60a182f68147 0x2c650d8e510509 0x2b614080ad0505 0x36e1408de70505)))))))) (q (q (q (q (q (q (q (w 0x3c5ba8bc90f79 0x3fe27a853c81c7 0x198c2b485a50a75 0xbc426941158a42) (w 0xb9c6618576822f 0x11fc781855f076a 0x1a4c29081930176 0x3c120415589ea)) (q (w 0x3c164896082c3 0x289c1248bd282c7 0x13840084167801e 0xbc438f417d89de) (w 0x2c740d7417f85de 0x12e46508010831f 0x3c0f341978982 0x66e00781e48333))) (q (q (w 0x30220cfc00f1411 0x3c5ba41b5801e 0x74e0078be4836f 0x223a0ebc00f1a4d) (w 0x3c5e941e3801e 0x79e007896083cb 0x180a0fac00f1231 0x3c1444201801e)) (q (w 0x8460078222840f 0xcea10bc00f0719 0x3c4924223801e 0x90600788ea8453) (w 0xdf2127c00f068d 0x3c1f34251801e 0xa1e00784be84bb 0x1a0a144c00f08a9)))) (q (q (q (w 0x3c2aa428f801e 0xaae007842e854b 0x182156c00f0559 0x3c32c4061801e) (w 0xb0e007860c856b 0x68a166c00f0629 0x3c30441a3801e 0x15e007805685ab)) (q (w 0x90a0acc00f02b1 0x3c02a4243801e 0xb8600786ce80ab 0x25ea119c00f0465) (w 0x3c31e42e3801e 0xbce007860685cb 0x3292007c00f0b9d 0xb9c04081cb16b6))) (q (q (w 0x5040a242f5827e 0x18ac4db89a903ca 0x32c309848905da 0x16ac0db840a828b) (w 0x9444cd41b789ba 0x8261d7820884a3 0x6ba03ec50100f9 0xb3217dc1750426)) (q (w 0x3bc1d1416782ce 0x20b42c5883081df 0x21fc2c588948607 0x1784030430f90e2) (w 0x64c6d6855f03aa 0x18629084f50d22 0x8fc51f80271045 0x14846dc8dad066a))))) (q (q (q (q (w 0x9e34881930a26 0x5620eacb370749 0x93413a82c90166 0x19ac07f40b38d8e) (w 0x13d42af40ff8a42 0x88a126c5210326 0x384c16a431582b6 0x18442d481e48663)) (q (w 0x1c9a199c5690662 0x14ac2fc86010b8a 0x9240cc414d829a 0x272c028809a8673) (w 0x9242db4051811e 0x4204dc1cb0a7a 0x1ec173433b889a 0x68c3cd40818102))) (q (q (w 0x9ec35c433d9076 0x2c44a433f9426 0x8642a8434790e2 0x175c4b58b6a8697) (w 0x1344af434d98be 0xd660f68cfc86ab 0x1e941b3c6910499 0x5521bbc7b30f62)) (q (w 0x166a030c0610592 0x170c34e836b181e 0x1b6436b861f1512 0x19d432b8123024a) (w 0x6b21beca2f02ab 0x9ec3a086f906aa 0x195c0448d8b0e46 0x8dc6488d408113)))) (q (q (q (w 0xdfe480889a86ab 0x3b7a1c0c4f11111 0x3043e08215076e 0x8563da80f311a6) (w 0xe0e1c8844116a5 0x305c23782e90b71 0x13e446d8ccb0b12 0xe5c33c80f311a6)) (q (w 0xe1e3478908870b 0x120c01d84a30f09 0x139c3dc438d897a 0x37463d884e8727) (w 0x54442343958dd6 0xe6601d84ca82a3 0x5441cc82451071 0x372c4444395872a))) (q (q (w 0xe321cac3950747 0xe3625e86730a4e 0xe9670e80eb145d 0x54401d81551075) (w 0xe3470e8a2f074a 0x21f21c6c3951b96 0xe54454839306fa 0xb240b3438d871a)) (q (w 0xe9641987b3072b 0x1e9403089c50f61 0xece63d8eba8757 0xe9476584e70755) (w 0x120c1e186730766 0x8ec43c835e874b 0x195c76a85730e52 0x21d21afc69705d2)))))) (q (q (q (q (q (w 0x20b403083ab938a 0x544112835f10ee 0x1a5c1d28c7b0786 0x3ac552435f871a) (w 0x213c030883b030e 0x227443f8ed5112a 0xe341d283c306be 0x22e0458842830f)) (q (w 0x61e1c683a5030e 0x3f632b858501f9 0x2a9408780c10111 0xba40aa848300e6) (w 0x1cc33a869706aa 0xd7e1c681871a0a 0x195c130867b0065 0xd7e1af8eba8067))) (q (q (w 0x2a24192812105b9 0x1a5c33a82ef04c6 0x1cc17480888243 0x17d45a942dd8182) (w 0xb744e78d71009a 0x1ac1f584fd1c12 0x48438f842b0de6 0x554552810f0182)) (q (w 0xd5417485e306fa 0x1cc32b86750d2e 0x87c12c88bc80d7 0x48632b80cb0b0a) (w 0x1c7c4148d93181d 0x303c2b8425981d2 0x35344ef81471a02 0x47404a8259046e)))) (q (q (q (w 0x45c2c28121024a 0x21fc18d80cb08f2 0xe3432b835f00d6 0x9f2035c18700e6) (w 0x153a04acef103e6 0x18a4131854d0ab2 0x19dc32b80a30502 0x1d3c39b82f6822f)) (q (w 0x189434e8b07023b 0xfdc11284410886 0x31ec2de811703a2 0x61e27283928243) (w 0x48404ac3590129 0x61c05c41218b7a 0x1ac09080cb03e7 0x37401d883a8243))) (q (q (w 0x486090836885bb 0xcba17bc0cb1d95 0xc9c0b8806509c6 0x2dcc552810f0282) (w 0x984075890318ea 0xcbe33b85470786 0x133c0a983650919 0x195c2c2871f0e16)) (q (w 0x6ec10543599daa 0x41c0f2808f02b6 0xb24129820d033e 0xbc44c782e8820f) (w 0x3b5444a810706b2 0x94c197883b1d96 0xbdc427879b0f76 0x1ac32b8121125e))))) (q (q (q (q (w 0xe6c0bd8552820f 0x2562de80948243 0x7ca0adc4e50171 0x41c1b48155145e) (w 0x139c0d9887e82ab 0xbdc08787bb01d2 0x41c0398155125e 0x1eba035c06b0cae)) (q (w 0x6400180e989ce 0x5843d7406b80d6 0x1a340b041078d1a 0x46c29488a882ab) (w 0x8fc19c41618932 0xf0c07a8eca833f 0x189c36641b3806e 0xe140768a5d021e))) (q (q (w 0x6ce0d9806a8377 0x294c3a981e10799 0xdc32b85e303c3 0xbde2c8833e8417) (w 0x1a6c2218597016d 0x1cc01b820b03c2 0x31c33c8d110706 0x39c4af40b78182)) (q (w 0x6cc0c3800281cf 0x1e9413987b28417 0x6cc03587b504e7 0xcbe0d9800309ce) (w 0x11dc111824b07b9 0x17746b68013007a 0x9342f284491bf2 0x1484335845309ea)))) (q (q (q (w 0xa02009c1930d12 0x19ca01ec6571b42 0x88e0d98003065e 0x1e12125c21504e5) (w 0x92e125821502aa 0x94c02582150029 0x1e1c025c0030496 0x12c10a88268497)) (q (w 0x9360258846842b 0xc00982f71089 0x85412683c30932 0x6cc111804b0496) (w 0xada001c20b00d6 0x1b1c0018d05016e 0xe105806b0366 0x39a009c99d14b9))) (q (q (w 0xbbc014404b8212 0x11bc2df85c10896 0x279466580130c56 0x12a009c39714ba) (w 0x4c0dd80c705ee 0x82c0358397006e 0xec41b40038006 0xe5441b401381ba)) (q (w 0x644538c7b0f6e 0x2692014c0031096 0x43a035c365028e 0x6445380b78d92) (w 0x39e00988a500e6 0x212c07380cb1031 0xc40d80030052 0xa61fa86d48007))))))) (q (q (q (q (q (q (w 0x2222073c5b51135 0x258c24641098236 0x260c246411b8172 0xbe441680cb0462) (w 0x31ec41788391066 0x22a20a3c0030786 0x426084801903b6 0x6ce41780191075)) (q (w 0x282084c1470212 0x70c018847f0c92 0x141c12a82c9037a 0x32c08d40318326) (w 0x241432f411b8172 0x213400185070326 0x42407380030062 0x6444141098746))) (q (q (w 0x199408a4147913a 0x22a400c8888822b 0x6f6127834e8377 0x2134105c1630f71) (w 0x4240018e2d0e32 0x22a400b884c842b 0x1264716837f042a 0x29c2084c0030212)) (q (w 0x6b44bf8171071e 0x2de4582814106ba 0x85603986650b4a 0x76c181803b0235) (w 0xe8c1e184e5042a 0x46e084800301ce 0x76e44482f90005 0x1ccc03b861f0159)))) (q (q (q (w 0x195c6078123024a 0x28bc33a80cb00d6 0x42408d81db10fa 0x854272830e80d7) (w 0x6ec6e583c30032 0x424001806b028e 0x1de5528b6c80d7 0x1b1c2f780ed146e)) (q (w 0x1ac71680030932 0x273c0b889b4815b 0x224c27b86410c8a 0x44c1568b4b1a96) (w 0xa7445485d1109a 0x234c18f87628237 0x46c24c8d3f1072 0x38b41bf80ad1152))) (q (q (w 0xc084806b0932 0x2c646cc81ae80d7 0x4ea056c6970cea 0xcc2084c14906e6) (w 0x1e1208dc60f05be 0x9543d2811b08ca 0x31ec41988270a0e 0x1eca09dc06b0006)) (q (w 0x5ba0edc1630062 0x294047805b0a42 0x95c0468a97078e 0x1a4c032878708ca) (w 0x141c14e89d3120a 0x5be0918420811f 0x21043d3808f1aaa 0x12ac0ed88470ce6))))) (q (q (q (q (w 0x4ec33a806b0006 0x37c34b8088811f 0x32c06080c7015a 0x17bc0848073016e) (w 0x23c039806b0006 0x3b428180768113 0x1de00185ef0112 0x22642780191085)) (q (w 0x141c10080311115 0x2b6546834e811f 0x1eec17c887f060a 0x95404781b30cf6) (w 0x23e25580190112 0x1e6c5b784650665 0x6cc3dd82f9061e 0x6404780730066))) (q (q (w 0x17bc1e180890956 0x1dc0a3806b0006 0xb0c0de83508067 0x58c41d88d3063e) (w 0x213c3dd850704aa 0x23e35783c3113a 0x6c06fc4e70f65 0x1ac0198077011e)) (q (w 0x100461a41098006 0x143c24f80110722 0x1b7c00b82b109ee 0x3b4552808f0212) (w 0x1ac00185ef1a22 0x5e019867900ee 0x255a047c0df10ed 0x204a084c4991d76)))) (q (q (q (w 0x1e145de87630612 0x6c0d288270f4a 0x2af41c881e08277 0xbb42008a73119e) (w 0x1b9c1a7801109ee 0xdc0da833718be 0x43c0608aa51a22 0x1744039867901da)) (q (w 0x19cc00d41a58dbe 0x424343813b034a 0x1dc0358003011e 0x5e0198017006e) (w 0x20e2019c4af0d85 0x31ec1cc806b8416 0xbe405c40778006 0x1de03b826a811f))) (q (q (w 0x12ac084c01905b9 0x1dc09dc1bb0112 0x696130889e80ef 0x14745f7831f0a21) (w 0xbb413281530692 0x1c7c42886f90e16 0x11a432b85850e46 0x6d605b806f00d2)) (q (w 0x6f62e4832d11f5 0xd5c41641b5836a 0x2fec13282f902a6 0x1bc12a81b50592) (w 0x6f438f870b016e 0x31ec23486570b0a 0xbe40c1882c836b 0x12ac63d81b50196)))))) (q (q (q (q (q (w 0x60e03b80170006 0x2fbc00884c70c29 0xb9c0a980970a3a 0x2a4132845d014a) (w 0x1e9c12b8465011a 0x1bc3c3870b17f6 0x6f405b871f00ca 0x23632b858508d2)) (q (w 0x32c04bc6731081 0x5c0018183011a 0xbb4056408d80ee 0x22412a8677190a) (w 0x6cc0b187ba814b 0x12ac00c8089014a 0x2b617c887e814b 0x12ac00c80a50196))) (q (q (w 0x5c0018077011a 0x1be41cd895e80ef 0x1ac426408d8e82 0x20e2035c0b909ca) (w 0x1a44af40a58f1e 0x1c1c38786ed0e82 0x297402481fe80d3 0x18a431585390aa2)) (q (w 0x19dc32b81530506 0x394c0b04049872e 0x2052035c03700d6 0x240c6428aa503e2) (w 0x195c2c28bd901e6 0x14e40ff855082c3 0x9f414182f10c52 0x403783cd0056)))) (q (q (q (w 0x195c2c283970cee 0xbc41f8803c80df 0x1bc0348049007b 0x195c2c281610272) (w 0x1ac5ec8037072e 0x1732024c9e30bde 0x2794499846f17da 0x234c27c88db1186)) (q (w 0x2f641cb867701e6 0x10a41a585cc80d3 0x29744f2862708de 0x2f641cb86771186) (w 0x12c6238a1e80d7 0x31c034806b01e2 0x19dc2f789e30092 0xc03b8037072e))) (q (q (w 0x3bc46a64049802e 0x494561404b8286 0x1c12034c67706e2 0x195c4298b070c52) (w 0x12c17d80690cee 0x1cc05b8073021e 0x6cc0a2879a8097 0xc3c43f87bb01d6)) (q (w 0x12ac044801905f2 0x1cc08783c30cae 0x12400b80030096 0x1a649e818e8097) (w 0x152436984c90c59 0x1ca411e81af0a96 0x195c1cd8c470012 0x1a7c13180cb0cee))))) (q (q (q (q (w 0x31c06082fb00d2 0x273c046400980e6 0x32c039893d0e46 0x25fa034c0c1018e) (w 0x13f42828b530afe 0x17bc33b8a890012 0x2603982fb00d2 0x152c034c73b0da9)) (q (w 0x9fc3a1862512be 0x6b459981ed1caa 0x50c1d38d4d169a 0x32c33b86570012) (w 0x2b2004c073018e 0x2406584ab0032 0x12400b80030096 0x100c2f7813c8013))) (q (q (w 0xe5c5a9849d1cae 0x12c076806a8097 0x5c02480090bde 0x7c448140038006) (w 0x11fc17340099252 0x40413a88c6802f 0xd3408240498d26 0x32542b4844f1292)) (q (w 0x251418b89288097 0x20bc097883080d7 0x1aa037c82b1066 0x1ae38f870b06e2) (w 0x226a03bc03b1125 0xddc03b836709da 0x8ec2fd406f80de 0x23638d87290b46)))) (q (q (q (w 0x20ac41c83d7105d 0x39c0138060815b 0x100405682c900ee 0x17bc03785bb011a) (w 0x2dc2030c06b0d8e 0x1bc2dd806b864a 0x18633a806118f6 0xfb405685e500ed)) (q (w 0x1bc2f385eb1432 0x17bc030820d18f6 0x2d6414140618d8e 0xdc413e406f8cae) (w 0x1de597814f04c6 0x358429684030299 0x187c27e8657050a 0xdc4140827d0c52))) (q (q (w 0x11ca078c5c30cae 0x14295806f091a 0x111411d80750c02 0x1cac380875b021e) (w 0xfac390872f1cee 0x195c14180770e9e 0x2b401d8244800b 0x1b5c27e80050802)) (q (w 0x1b1c07882630d3e 0x14b2002c5c30cea 0x195c1428d61147a 0x47c11d84cd00df) (w 0x18ac131871b0e52 0x1b4436580db0c52 0x162e18657000a 0x8ec0948ddf00dd))))))))) (q (q (q (q (q (q (q (q (w 0x19d4607810d009e 0x31c39186f90e3e 0x1be38d87290182 0x1bc34e84fd0dad) (w 0x49c027406f8cea 0x614607806f021a 0x1d3437c87150742 0x10ac391871b0e3e)) (q (w 0x170c00280c1018e 0x1be001806118f6 0x182a03ac15b10dd 0x13dc03a80778a26) (w 0x14065806f1512 0x31ec33a85bb01ce 0x161d1800300c2 0x28c140862500d1))) (q (q (w 0x2e2034c6750cae 0x1a4065807500b2 0x1600183a3000a 0x195c2c98bc30bf1) (w 0xa04282811c80d3 0x2e54073406f8cae 0x1bc06580750172 0x1a7436c84f700d2)) (q (w 0xcb41d186250c42 0x140e885c51d16 0x16001867500c2 0x1860dd81090745) (w 0x11f40404005800a 0x96c00f84b107ca 0x144c34784c113f6 0x210c41f801f875e)))) (q (q (q (w 0x160018005108e 0x144c4fd825b0a69 0x225400c888080d3 0x20fc018882a80df) (w 0x210c07b882e8063 0x211c07b883280eb 0x13ec12a8cbc8147 0x130402c845f003e)) (q (w 0x28c2838031075e 0xc40e83a318f6 0x229a002c13b000a 0x21ea051c8870032) (w 0x20b2056c86d00b2 0x8b206dc8750bca 0x28dc15f40f193fe 0x213449580a50592))) (q (q (w 0x12641bf86c70cf2 0x4260c68004820b 0x14846fc83151c35 0xb240598e3b164a) (w 0x42405281130326 0x22a42898d3f109a 0x12641bf88f9020a 0x160028e2d0006)) (q (w 0xc00c8c7b10e1 0x20ac01d883e8213 0x9e2084c0030212 0x6400480cb18f6) (w 0x794242410d800a 0x47601d87a68227 0x2ec3248113003d 0x1a3c0f484cb0326))))) (q (q (q (q (w 0x42407383af0a26 0x6ea084c10d000a 0x2132086c49918f6 0x64c05d86490226) (w 0x144c1d7810d1072 0x39c347810910de 0x2ee00281e90006 0x32c3d7838110e5)) (q (w 0x2ec71680050012 0x9d404081588013 0xb2408985ef004e 0x1a440c9884300ea) (w 0x7a400186c7105e 0x8cc42140759c5a 0x2441780751116 0xc47c80051c5a))) (q (q (w 0x1f02004c0bb06fe 0x234c06380c11dc6 0x22240e687b501e6 0x3c6fc819880eb) (w 0x64c28982c90166 0x22a403a80a5109a 0x23e40048889020a 0x140f480bb06fe)) (q (w 0x18442740058006 0x2663d84990032 0x20fc00480030cf9 0x115c19d400f8006) (w 0x5041ae83fe80c3 0x3a34267848d1062 0x13a45e740758196 0x130408a856f08be)))) (q (q (q (w 0x2e403a803b02da 0x16d400783af00b2 0x2112004c009000a 0x622007c83101ee) (w 0x6ac132806d00ce 0x73432b82390362 0x96408740758286 0x98c1ef8e8b00ca)) (q (w 0x109c643835d0c4a 0x17bc11688930292 0x27ec07b89ff04b6 0x19d41d780190982) (w 0x32c08688390376 0x226c24c805910fa 0x2134002800310de 0x1d407b40a58012))) (q (q (w 0x43441c884d014a 0x1600480050006 0x14004ce2d0745 0x1d40c38d3e80eb) (w 0x25408b4005800a 0x32c05a40758b7a 0x6c4ab40a58cae 0x2d602c8cb48167)) (q (w 0x254046840303dd 0x2b82046c0cb0b7a 0x188434e8bf70806 0x84c74583f71afa) (w 0x32c04a8677011a 0x19042d38a5a811b 0x4fc33285a50a76 0x32d432b881d001e)))))) (q (q (q (q (q (w 0x23418e40958196 0x25403a81d11d16 0x23606586770cae 0x32c02380451531) (w 0x25632b8e22808b 0x1d141698243036d 0x1d440e813f012a 0xa203accb50cae)) (q (w 0x11403a85c9065a 0x195c63d808d019a 0x2d405c80cb0cee 0xdc430940298012) (w 0xcb466a40458196 0x1d633b85c902ea 0x3c2ba85a50149 0xc9436a85bd103a))) (q (q (w 0x50c02282630d3e 0x19dc03a8cb5099e 0x2405a80b9086a 0x98c3a2400f8052) (w 0x3c0a48c8704fa 0x2405a80b90196 0x4ec014865700ea 0x21fa007c0090932)) (q (w 0xa600c887100b2 0x3e0028003001d 0x3c022c39310f9 0x3dc1b7848880eb) (w 0x213463d88390d26 0x34fc26080cb0cae 0x1403a886f0906 0x6a002c00f0006)))) (q (q (q (w 0x22a4001886f0296 0x242002c00f000a 0x3e58082e700f2 0x1d6432801910e1) (w 0x2363dd80190f5d 0x94c0418061192d 0x25600d887e8123 0x29632b88cf0045)) (q (w 0x21a205ac6751429 0x9a018c8650062 0x9e41788810592 0x2ee41f80f71055) (w 0x31e42080f71d49 0x21c441581550f55 0x59c3d540cd907e 0x39e41f882b0592))) (q (q (w 0x36a013c0271105 0x36e02c8877075e 0x271406d80271085 0x38a06dc5ef0d8e) (w 0x144c4fd80830122 0x130441987a50f0a 0x1f603e81e48123 0x140412980830346)) (q (w 0xb243d9888d0f26 0x279c4ff819c81c7 0x38c28989fb075e 0x9c26080910592) (w 0x54442140278bde 0x39c06d80b5004e 0x1b1c00285ef18f6 0x95430740278006))))) (q (q (q (q (w 0x211c00f88428123 0x20bc02c882c803f 0x20cc08d87a4816b 0x117c00f80f704aa) (w 0x207463d8031027e 0x9e0028003004e 0x242c17484d50859 0xc634b86571916)) (q (w 0x2ea06dc16f021d 0x16442040e798f6 0x41605a80f71086 0x4fc12a836d0c21) (w 0x2a640a9410988be 0xf941ae838f134a 0x1940128c99194a 0x32c22f813f0cae))) (q (q (w 0x1c7c385871701b6 0x12ac0de84c10b0a 0x31ec08280cb007a 0x9c018881d01ce) (w 0x1400186570cea 0x9e0a5888a804b 0x36e03a8029012a 0x20c29a40e78006)) (q (w 0xb144fd825b0f36 0x144c07384830036 0x436044800300ea 0x47c011809f0dfd) (w 0x2b4c0658d550302 0x98407580e716e6 0x27e33b86570006 0xc01481071115)))) (q (q (q (w 0x20c03e40e78bde 0x14043cd833d04a6 0x340468edd00de 0xb2407384830196) (w 0x142f7809f0366 0x12aa006c00300ea 0x51c006881d0212 0x9403a8089021a)) (q (w 0x1f14418400d8006 0xafc07140259d4a 0xd9c422407d8592 0x3d4012807d108e) (w 0x26142e580bf13da 0x1be4142839f008e 0x10ac39189150ee6 0x29cc05285bb14ca))) (q (q (w 0x189c2388325065a 0x24ac687862b08ce 0x1a5c6708a4d0a06 0x344407684990cae) (w 0x52c41d40258cf2 0x2540a58eca808f 0xdc2f780cd00fb 0x3b47704083804a)) (q (w 0x33674787b4813f 0x30f40958cbf0dfd 0x33a440a40e38cf2 0x27c06680e30182) (w 0x124c5b98023064e 0x195c041826111a6 0x11a041c67901da 0xdc063867301ee))))))) (q (q (q (q (q (q (w 0x692023c0bb0932 0x2c27387b10a5e 0x188c47e8c528183 0x69412a8a6505aa) (w 0x30441f88710f56 0x13e4469831f04c2 0x38c06580950cf2 0x8c193809f019a)) (q (w 0x984469849316e6 0x94041881d008e 0x195c006867901da 0x3a2006c0050006) (w 0x8e001803900b2 0x42a012c3af01e1 0x11e33a80fd0352 0xc443b80250755))) (q (q (w 0x1b1c08280b50bde 0xc663d808b0982 0x2e6442381bd0189 0x2dc032806d00ce) (w 0x117c065803d0982 0x2bc1f081188107 0x20c07b87a5013f 0x31ec260881d08be)) (q (w 0x1b403384188107 0x1b611280b70e46 0x32c01e85850106 0xc32b808b0062) (w 0x8c0028697001a 0xc6402388ee8063 0x11e065803d043e 0x1614023806d0175)))) (q (q (q (w 0xc443180cb007a 0x3400186570046 0x3562011c0050d2e 0x172c1fc81d504f6) (w 0x1be43b9839f103e 0x1c8c21589150e96 0xc941968a730c0a 0x343c05288cf08e2)) (q (w 0x338452685031a22 0xc34b867501da 0x8e011800d000a 0x2ddc03784fb028d) (w 0x3dc0d980eb143a 0x28c03a80890956 0xc406580da8063 0xc60018023001a))) (q (q (w 0x312023c059004d 0x5fc607831b00ce 0x32c1b58613007a 0x14023801b10fe) (w 0x34011800300ea 0x238458b403d8cae 0x25e401e406d8cae 0x32c0a38d3300da)) (q (w 0x1d4023801b10fe 0x3401880230006 0x8740d9403d8cae 0x1304037803d004a) (w 0x6c43f8957037e 0x1401885ef008e 0xc0118075001a 0x3627387b0800b))))) (q (q (q (q (w 0x8c002803700f9 0xc01b80950072 0x1a8a001c0050046 0x18400740058036) (w 0x8b423e8a46801f 0x8e260868f0e5a 0xf2a012c2e118b1 0x92018c915083e)) (q (w 0x7600e844f0a1e 0xd02012c21911c9 0x3c0c05e82bd0316 0xf6349827508fa) (w 0x19d4023c5bd0af5 0x12b452f82e680c3 0x15b42098c930136 0x148427a80ff08a6))) (q (q (w 0xb2c0af866d0d1e 0x5e4099406d8006 0x1f611f819880df 0x160459380d305cd) (w 0xc13682c70902 0x14046eb82f28107 0xb1c136815f06f6 0x215204dc003090e)) (q (w 0x14f2052c0030602 0x96c12e40b593ba 0xdec28084db0986 0x21c2a040bd8006) (w 0x1abc33684f501fe 0x21e001815f030e 0x2ad40e0823f0335 0xc63e8d091a0e)))) (q (q (q (w 0x237451882a28183 0xa9c0b986ba818b 0xc9c21540c78546 0xfac3a780c70642) (w 0x9c40698296818f 0x29e16580a68197 0x33600187b3108e 0x10fa053c003014d)) (q (w 0x5c461e82a9017e 0x9540e581c300ca 0x19ec0af866d095e 0x19600182cb01e6) (w 0x2192056c0ad110d 0x120c056800b05f2 0x152c09883bc815b 0x15ec377850509fa))) (q (q (w 0x226406dc67b1162 0x6417c88a700da 0x149405686730156 0x660c386af0906) (w 0x2ae0058065107d 0x2ae05580bd10d9 0x176121805d0331 0x9bc1fd80d70f4d)) (q (w 0xbb416d82e700ba 0x29d42c7831f1ab2 0x211c07f84530ec2 0x12bc0af81870a52) (w 0x394c423405d8006 0x19402e884f003a 0x1eda00ec0ab095e 0x6400e884b014e)))))) (q (q (q (q (q (w 0x61a00cc00302be 0x1b43d7401d925e 0x61c35787a70f66 0x23427385ef003a) (w 0x29c3d5401d89ce 0x5946cf405d907e 0x112c499846f0b7e 0x1b0452e82a11996)) (q (w 0x19633d8651072e 0x15401082cb0f0d 0x7640fe8195010a 0x104c16d85b70822) (w 0x13d407f80870ada 0x57c0c386af0a42 0x332010c0030bde 0x3cc02e802100ca))) (q (q (w 0x642f780bd003a 0x66001815f030e 0x21a200ec0030195 0x7ac59040219a2e) (w 0x5e45c9872505f6 0x37c02ac0730cf6 0x4dc0a3405d815a 0x2b4039867b00ba)) (q (w 0x19613b817c80bb 0xbe41958a290935 0x232036c569030e 0x17403684ab00ca) (w 0x164010405d8a8a 0x1d1c077402181d6 0x2454314871b0552 0x101c2a9854f0b32)))) (q (q (q (w 0x322c2de83230652 0x8433d888302f2 0xa2010c18700ba 0x8403a80270906) (w 0x12f44fc88be8043 0x9e010847500b2 0x17bc357893f10c9 0x64010818700ba)) (q (w 0x3ea010c019004e 0x2b9c1ad826709fa 0xcac56988b1016e 0xc33d869706aa) (w 0x178c5438483004f 0x178c01340298d2e 0x19440144027950e 0x174010818700e6))) (q (q (w 0x139c04640218032 0x320a010c0210053 0x5943b38405130a 0x17634b865112ba) (w 0x21a2032c92b0041 0xd1c41f82ab00de 0x1264292881d0016 0x12c765406d81e6)) (q (w 0x21ac338404b8932 0x212c45387b705a2 0x2fc1e184830096 0xf4c42b80df0cf6) (w 0x6400180f300da 0x2272025c0650042 0xe2036c8690296 0x1abc1d6806d127e))))) (q (q (q (q (w 0x19401085ef030e 0x31a032c0190096 0x19ec32885e302ca 0x232c09584a080db) (w 0x3444036867b0c46 0x3cc0c380730706 0x8402580650cf6 0xc17140198032)) (q (w 0x6600c80148043 0xd74203851b1415 0x395c2de883d0a3e 0xc1e1866d0a8e) (w 0x71c10889768097 0xc0c882c70386 0x160406b87ae80cb 0x1b600182c70106))) (q (q (w 0x1a3423182110575 0x1ecc14f87bb0ef6 0xc0c882c704da 0x35c3d5806d0f6e) (w 0xd0c0c8809b0b02 0x12bc0c380070106 0x19b400e82e700ca 0x121c13682c7164e)) (q (w 0xb9a00ec00302be 0xa3c0248b270206 0x1ebc3d388250132 0x64273800304da) (w 0x2c07b883e80cb 0x2aac601400b8bde 0x2c4403189770f76 0x2c0c12d8b2705ce)))) (q (q (q (w 0x130c26d8207104a 0x1eac3d987a706f6 0xc1368007030e 0x64273800b103a) (w 0x7d43db400b80ca 0x18e27380030f4e 0x12c41280210f75 0x1c3d987a70ef6)) (q (w 0x139c03180030bde 0x740c380650016 0x7744ae400b8032 0x2d200cc00301f2) (w 0x72c33681fb0406 0xb9a00ec00302be 0xc53489071262 0x72c00e807c8097))) (q (q (w 0x14c149807b04de 0x14040af866d14d2 0x4d200ec0030596 0x27740e5804b00f6) (w 0x29a412a82cb0522 0x12bc0af800b0cda 0x363435b404b8006 0xbfc17540538d66)) (q (w 0xc02040638006 0x1e403f82e68083 0x1b6001829280cb 0xb02037c003052d) (w 0xc41240798006 0x1f6001829880f7 0x34a03fc0030521 0xc06c40838006)))))))) (q (q (q (q (q (q (w 0x21e0018668810b 0x19b204dc0030cdd 0xc13640a78006 0x2b600182fe8157) (w 0xa3205ac00302d1 0xc18340bd8006 0x33600183128197 0x24c2069c0030335)) (q (w 0xc3c440d78006 0x37e001899881b3 0x22b2071c00314a1 0xc54d40e78006) (w 0x3be0018a8481d3 0x2ad2078c0031551 0xc0f140f58006 0x3ee001895081f3))) (q (q (w 0x221207ec0030619 0xc44b40ff8006 0x41e00181f4820b 0xb62085c0031b39) (w 0xc256410d8006 0x4560018b108227 0x1a08bc003040d 0xc10b40078006)) (q (w 0x46e001892c8233 0x105208fc0031581 0xc38e41298006 0x4c60018860825f) (w 0x342099c00307dd 0xc56440d18006 0x2660018098826b 0x81209bc00314d1)))) (q (q (q (w 0xc50641398006 0x35600180d4827b 0xa220a1c003050d 0xc0af41458006) (w 0x53600182ca8293 0x18ca0a7c0030549 0xc0ae41538006 0x56600182c682ab)) (q (w 0x121a0abc00302ad 0xc2c0415d8006 0x58600182b482bf 0x15a0b1c0030621) (w 0xc14a40578006 0x59e001848082cb 0xc2a0b4c00305c9 0xc15c416d8006))) (q (q (w 0x5be46281f68007 0x5d634283d903ed 0x5120bec14100f9 0x524019865f089e) (w 0x89c0cc4033895e 0x2943c1870d01b2 0x36606a82e6814b 0x2c420804b0f59)) (q (w 0x213402587b8828b 0x10a401286ee82ff 0xcac34b86d711f6 0x12bc0a48018804b) (w 0x66019817f028a 0x64044804b0119 0x5e40b740198932 0x21340e280a48067))))) (q (q (q (q (w 0x374531889a814b 0x13ec24c813b014a 0x22c427b8c4a814b 0x16ec5b78a6a828b) (w 0x51c0bc80eb0d4a 0x13ec05281450112 0x2c00d80190932 0x5cc2828d1a814b)) (q (w 0x23d46898ae702ee 0x3ac19586ef15b6 0x4ec0b7ca63028b 0x33d400c84990172) (w 0x620bfc00b0036 0x13f402e418194c6 0x218c0398a8715b6 0x2c05280190a4a))) (q (q (w 0x33d40c0814502fe 0x5fe00c800b0036 0xb20c0c53700e9 0x2dbc1a2846514be) (w 0x9dc347805b0f36 0x60444e85210ad2 0x33d4052817f0112 0x6424c800b0036)) (q (w 0x255c2ae808a8033 0x6600c800b0036 0x4dc036825f07a1 0x29c0a487b7029a) (w 0xb402a8144805b 0x21ec340884b103a 0x1264051800b0032 0x6443d80930032)))) (q (q (q (w 0xfa402e40198016 0x209c02587a4805b 0x228a025c019106e 0xdb454e405b8032) (w 0x13ec2ba845f015e 0x6441b86c7104e 0x1bec0bd80fa80bb 0x1da402940938e22)) (q (w 0x324061809280a7 0x9dc1ba8a708127 0x3ec021883302e2 0x2dc0648d0d0126) (w 0x2a1c01680530e22 0x1a5c02e80bb00e6 0x20dc32a804b00b6 0x14940058019105a))) (q (q (w 0x2c75280190f4a 0x6c41d404b8032 0x6600580190096 0x5dc21482670e79) (w 0x15ec27e88f515ce 0xcac3778adb15a6 0x62025c68101d6 0x4dc036405b80c2)) (q (w 0x1a0456987b304be 0x16c423832b029a 0x1bba02dc149014e 0x1a3c340857b096e) (w 0x16e02d852109ea 0x298c44d80dd108d 0x32d4437405d80b6 0xa8c30b8d7480c3)))))) (q (q (q (q (w 0x19543a88ad11196 0x8e411b87228147 0x2be072875c814b 0x2c05c804b00b5) (w 0x1b1c02e802300c2 0x285a02ec0190bde 0x9a4677804b11ea 0x306c15381770c56)) (q (w 0x322c282887701d6 0x2c292832b1162 0x1a0402e80190d2e 0x33bc50b40c380b6) (w 0x141447a862b02ee 0x3ac56986ef15ce 0x1a5c340832b1162 0x17400588630193))) (q (q (w 0x30c011852500b6 0x39600c85ef0d8e 0x9e34b8073004d 0x6402d805d0ca2) (w 0xd9477c40fb81ca 0x1d24051800100e2 0x22c428284fd0ea6 0x3ec23c86810656)) (q (w 0x1494061854701ca 0x6402e805b0932 0x1c8c2cc86b28003 0x161a02dc65b0df2) (w 0xea202ec65b0d2e 0x400581c90016 0x165c0e7810c8003 0x1c632d8a1700b6)))) (q (q (w 0xd22051c01b1115 0x97c569831f033e 0x29c182806300da 0x2c0a680950292) (w 0x6c67a884f011a 0xd4a031c0010016 0x1b609b82cd045e 0x404a803700c5)) (w 0x638016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125906296234039),(1,20771479527181300342287869796264591364),(2,14228111447),(3,15504023735),(4,16980295804),(5,1876181),(6,15302565988),(7,72543592862614180508876945),(8,14631420108),(9,139104328622192),(10,14295679030),(11,70126220951342271513641092),(12,15369420912),(13,2089172),(14,72543998690993147967578152),(15,905329085063544872),(16,140200686059665),(17,9372026980363983839433),(18,314474553264285607620940234807),(19,314474553190503125028983726121),(20,14295220310),(22,314474553042870622345885196329),(24,572025877454987332),(25,534855081420093041181827981353),(27,712789),(28,14295826504),(29,16980123831),(30,42207350059660456499340799918726078504),(31,14363033792),(32,8449514095605672190085),(34,16912449620),(35,572022031446237239),(36,7932969247590541787283),(37,4685981948214262554665),(40,62871743471248288959930513),(41,123315045836213536938557516),(42,4685977454510239834153),(43,9298244507666826666024),(44,14430150857),(45,2535603291981335047620354969223172),(46,4686036006805504172081),(47,72846304000439192561197252),(48,13422788680),(49,125906295644200),(50,110510717673609),(52,1040449724912566312),(53,69826908110907),(54,1148524020200874024),(55,1098979476094877844),(56,170161456479564850611796603905404399828996),(58,109959619199048),(59,8781690632659889889320),(60,101166680875141),(61,12953526455),(62,1098981675118133396),(63,103366442385556),(64,110510717607976),(65,14295408787),(66,14295408773),(67,2072821),(68,12885934166),(69,14363033686),(70,10470015062),(71,132505580568660),(72,8892402627796627103784),(73,123616465535281712014204936),(74,14228111444),(75,1572948),(76,1031430429889413293),(77,2007253),(79,972895730972303517),(80,8523364137141049639047),(81,117661972283478),(82,1819516375757365289),(83,2007269),(85,1499315),(86,12685107357),(87,46732935323656),(88,314467903286734919235539517484),(89,14363033726),(90,15369281669),(91,69827377135624),(92,14228095060),(93,109958679560246),(94,12684927125),(96,4503229787095153424488216518516776),(98,609138438938087789088779722774),(99,292181052980325453342517305366),(100,38388006909189600498343977),(101,16980123837),(102,16980091037),(103,26297235908875982630600708),(104,10537312403),(105,12953559214),(106,10537312389),(107,103366442164357),(108,86321663197318),(109,314474553042884145239864975415),(110,16980123703),(111,1031425481684189317),(113,1107991623957405846),(115,1026939476592099475),(116,1098981675520901253),(119,1031425481684263045),(120,828731057691598921),(122,135802304004260),(123,106115153920072),(124,9335183005970855198870),(126,2072765),(127,1026907036703572068),(130,828743703686160485),(131,16174817463),(132,1085485721186738216),(133,33538997338156),(136,851271047671849061),(137,117110606332051),(138,140200686051463),(139,125907034955959),(140,1107991623487553702),(141,968375087236694166),(142,16980041884),(143,69827377487918),(144,4353927053984213049351),(148,1135024766795055228),(150,4990062091780815136696132941717512),(151,1135024214086041724),(152,968380035039019158),(153,117110941868189),(154,846777891794100297),(155,12953559197),(156,131951932645510),(157,8456732758),(158,6788964831207721967689),(159,132506789158952),(161,1031430429822206102),(162,38387748708825110814318633),(163,126452293746774),(164,15369281576),(165,17114505417),(166,12953526312),(167,1108011415368032406),(168,1080982120954642486),(169,124807187726484),(170,11074052136),(171,11611185192),(172,12416639016),(173,16979558484),(174,125906699345960),(175,1031425482019733544),(176,8855468597905706115204),(177,139100503253032),(178,64382089098020234590109812),(179,118209782013992),(180,1107991623890296872),(181,69827377938542),(182,72544072604080680618958888),(183,4686004481056611688489),(186,65289926931167549606780969),(190,1098981675118002213),(197,100617059360808),(201,127005875298344),(203,1108003719524982934),(206,4868350298464477935338960794452081),(208,1035923583015108649),(217,100064014549046),(220,14362787863),(222,69827377815599),(224,6789194543930004275240),(233,8523395679932774531204),(235,869295894964846749),(239,126458200227942),(242,106115691372716),(243,1085473625417900189),(249,1015892),(252,3726625152293264719880),(260,8560329700476840386693),(269,454910296507867143),(274,69827176570927),(276,574469468155712448459428782212),(287,106114751782952),(288,4706091021635264689054720682549380),(289,132503634845736),(291,1085473625686343855),(292,106114751766568),(296,626467785988628260933886148809),(298,132504104607784),(301,14631444681),(309,1572988),(322,3320765255823988736044),(325,391853303446970375),(333,16980304073),(337,34088551759894),(343,563017030543646797),(345,119688009821171855262924804),(359,1080992018976014377),(366,139654956851326),(371,9798992004),(378,596752388346232359206310166568),(380,16174997717),(382,572019281996062765),(386,869298642468118583),(432,19275996689211984476503616796529999918),(444,7969916788280344510597),(451,135804115271734),(452,68725584339012),(453,572025878461734959),(462,572025879065714767),(465,14362312790),(488,8523276338),(526,572025878931587117),(530,33854018585800178959499308),(536,117660696887381),(547,504452641725202508),(565,8892402627247810994377),(573,1108005919353659527),(583,3800484190580187258921),(595,55617339782623201728381015),(597,1753174),(604,118211393167510),(613,16980033590),(616,76473634987712128990503090),(639,1144052856031903798),(649,128108608430120),(657,15436906723),(665,1080992019110461481),(690,572019281996062790),(701,69826908110903),(718,76776087785532471915823172),(727,68726725238869),(745,1085494518219399369),(795,9372081013110996713556),(807,572025879736991845),(819,1144014371380240478),(825,1745088),(883,140203706269886),(884,9298185943824139460677),(887,8523276326),(888,216055242866692),(889,218254266122244),(908,1135007170179334231),(945,1148550411634516158),(950,495452587550908438),(990,131956026753228),(998,35665599322618872151064580),(1004,38388006967739144835907630),(1021,572019281996062758),(1027,531458295094239254),(1035,16107774064),(1036,16107044948),(1038,16107044936),(1060,15301836900),(1067,391853303446970388),(1105,12214829110),(1112,69827377741879),(1121,463922444504735766),(1125,67624126308374),(1130,56629010030633),(1131,8523265057949247488175),(1132,1080982120351064196),(1139,33853243714465441887322120),(1146,46731995824133),(1149,69827377872958),(1169,572019281996005438),(1173,8523538487),(1175,69827377897575),(1201,1026930679088848965),(1215,40136872591401),(1241,30829305680793252013326340),(1250,69827377897573),(1252,59380540940356),(1256,55531042054164),(1260,68726255132717),(1277,127008291610825),(1278,9076770979995400183955),(1279,972895730301067411),(1280,222656809050118),(1288,531485236082286630),(1301,1139548161054310509),(1309,68726255394893),(1314,896281203945783334),(1315,1108003719927685321),(1317,69827377741886),(1328,62129655373895),(1337,6308945990),(1347,572025877454987272),(1348,69826907979835),(1352,572019282331623472),(1371,9371972920119111884869),(1379,3136320334185749331972),(1385,64875347238962),(1389,8523595831),(1395,64875347238931),(1400,60480052543558),(1402,4353895527687108616233),(1405,454910296977907753),(1406,33854018585804027250196524),(1408,7674750854955835465861),(1412,9371914363979785339006),(1423,4280131069388460826629),(1425,8523395679932775022793),(1430,68726255427661),(1433,522476937315917860),(1446,56627600588807),(1455,55528558764037),(1459,90714608631849),(1465,64874877435942),(1477,91811972677640),(1487,604183655912936430039030988932),(1488,75566940623003356736667826),(1490,74357129233564152391712914),(1497,14462706768234515324934),(1502,1085473625686343825),(1554,55531042127945),(1580,1148555360108077278),(1617,628947897750361596845895565510),(1634,8560262142083442729029),(1646,423386197889835030),(1648,8523538514),(1658,17047142519),(1668,999917878961578119),(1669,2353039319001465177594693394219044),(1671,8523726935),(1672,7919591511),(1673,572017629976780822),(1681,17531416839961858464342022),(1689,17047535735),(1694,4686022498755535536207),(1696,4686022498755535159343),(1702,40135395975204),(1708,69827377856572),(1712,34156176249234388490338350),(1723,405368501919383624),(1725,17531453724441157293981700),(1728,55531444805705),(1729,454917444138770437),(1747,1085495067505197167),(1750,628947897750361596845895303334),(1757,4686022498755535536175),(1762,62129655373872),(1797,454917444139032612),(1810,292188005152419547238335954948),(1818,572022029969711126),(1833,1148474535667376183),(1852,954846144130785364),(1861,572024230805119023),(1874,117661972742198),(1885,17047396478),(1893,17046683732),(1917,19276098101260002734855728285442482217),(1921,968375087236694163),(1933,968389930576437382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755658 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10c5a6813902f9 0x16fc0468071026e 0xc9c12f862504d2 0x2dcc427876d11ea) (w 0x29c29280eb11aa 0x6c67a80190bde 0x5e40058001012a 0x4ec011814700c6)) (q (w 0x17bc000801b00ea 0x1c624c800b0032 0x99c0bb817300b5 0x2bc56982a31196) (w 0x16e07588f500e6 0x35340d682391af5 0x69c001407580e6 0x50403e825f16e6))) (q (q (w 0x16c193832100ea 0x4ec04680bf026e 0x3ac47a810f109e 0x6c67a8073015e) (w 0x12640008095014e 0x18c03880190016 0x6000800b0166 0x642f7801d0f49)) (q (w 0xe00088270002 0x4276892f1071 0x5b441987a50032 0x2c00c85ef104e) (w 0x40d980030002 0x40d940038932 0xa6c41c401d8932 0x8c419892f0002)))) (q (q (q (w 0x642f7801d0d8e 0x24bc451401d8002 0x12640d980190002 0x426540238002) (w 0x4b42f884fe80b7 0x14841c385bb00ba 0x1cc02d88390036 0x6cc00c801d1056)) (q (w 0xc01188330932 0x5ac0058001105a 0x6c67a805b1072 0x400584990366) (w 0x600580011d4a 0x2ac07780d105cd 0x1e9c000815902be 0x574349816702d2))) (q (q (w 0x39e40a140038002 0x34c11f818b0382 0x5740a4800b1082 0x66000815902be) (w 0xc01b84311085 0x35403e40038032 0x2c0024019816a 0x2ac0538018800b)) (q (w 0x3bc3d640198002 0x1a4c071810305ce 0x45c03d80990092 0x2ac005884110e6) (w 0x2fc06f401d8002 0x384081810f05ce 0x12407b814f00e6 0x4055807b0132))))) (q (q (q (q (w 0x13b408e40238006 0x13ac0cb405b8002 0x2da02ec0010d26 0x2a1c01680530126) (w 0xc32a852500e6 0x1043c3402d8d2e 0x402e822901aa 0x1e9c22f84c10aea)) (q (w 0x16c426802d0176 0xa7401188471096 0x8e0008693000e 0x236434984f3032d) (w 0x42f780cd0032 0x48c09289228033 0x2d9a016c073021e 0x2fc500807d014a))) (q (q (w 0x6441f8121005a 0x1ac05580a7019a 0x34cc00188470b7a 0x1e9c3638001000e) (w 0x1ee200cc023109a 0x1ec01d816101de 0x17bc00080ab0032 0x24bc42340198046)) (q (w 0x1dea016c001000e 0x684110822b013a 0x3bc06f8035005e 0x53c0b082bb0206) (w 0x64016811700f6 0x22c34980230bde 0x400380ab0016 0x3da001c01d0006)))) (q (q (q (w 0x140c07684a71186 0x403d800703be 0x126401f800b0932 0x232001c00b0006) (w 0x53c08182e701de 0x1a4c03d80990092 0x405580a30112 0xc002800b0006)) (q (w 0x44c07482e68003 0x21417340038136 0x55403740058106 0x702003c09b010a) (w 0x2e0a6824902ae 0x66173815500fd 0x44c00c401d8272 0x55402482e68033))) (q (q (w 0x8e0b3814d02ae 0xa12016c0d101b1 0x99c3148b2d083a 0x2b6c27e850515a6) (w 0xcac0758d130432 0x5ba017c6750dde 0x99c77d40358cea 0x35042e184fd0c52)) (q (w 0x2b4c47a87cd1196 0x3ac195857b15b6 0x3da01fc6750caa 0x2132020c07b01e2) (w 0x4fc128404989ca 0x427284c108be 0x16e000884880a7 0x120c02c80db10cd)))))) (q (q (q (q (q (w 0x344a02ec00100b6 0xcac12a813f1b4e 0x117c422817501d6 0x16c44088910982) (w 0xc145de40638002 0x1540a687910f62 0x21d40318867108a 0x4440889100ba)) (q (w 0x2e9427b8ada80ab 0x11d425e805901ce 0x9202ec001053a 0x441ae84010712) (w 0x117c4fd805f0ba6 0x17443a86810982 0x16c02a888d0d1e 0x4600088911102))) (q (q (w 0x16c357814500ad 0x4448888d0d02 0x211402e88750022 0x220402a888d0d1e) (w 0x41c42240118002 0x400888311122 0x41c41840119256 0x444888450022)) (q (w 0x9615782848023 0x15622f813f0121 0x423a80e71749 0x14e029884c80af) (w 0x3c0c07c81931741 0x3a4173847d0202 0x1a4c0ac816702c6 0x17600080870156)))) (q (q (q (w 0x90c0aa80ad00fd 0x17e01682f505ce 0xb402f81010079 0x27fc3238016807b) (w 0x15bc10483af0482 0x14a00bc45f0982 0x15ec01a85bb00aa 0xd602c80b90cea)) (q (w 0x154235803310ed 0x15ec45885bb09ee 0x16433a88410656 0x4401a802f0982) (w 0xf443158c248067 0x44030808f006b 0x9457e40338066 0x8643148267083a))) (q (q (w 0x1bbc1e8850509fa 0x19d4008857b1162 0xce01980258d2e 0x25c17c81071059) (w 0x3f402e40538066 0x1ee202ac84d104e 0x228c01d807b03ce 0xf202ec03304d6)) (q (w 0x13040b381590d8e 0x3c405d403d8f4e 0x1740ac803d00bf 0xcc41380530022) (w 0x12c40bd8a44807b 0x171c27b8467158e 0xb5c47d8a4b0c5a 0x6f435b811f0216))))) (q (q (q (q (w 0x360c20e8b2d0d2e 0x1a4c33a86530a3a 0x5c42384c1104e 0xc42234017904e) (w 0x258c018cd8115f6 0xcc01e80170176 0x14c008805d165a 0xf608480178002)) (q (w 0x53409b824703ad 0xf402f406384aa 0x4402e8033029a 0x27a01ec053002e) (w 0x3dc3d2805f8982 0xc2038c3c308be 0xf403880bb06c6 0x14c02e8b2d002e))) (q (q (w 0x210c00bc0330022 0x5c01283a28063 0x20bc08380308067 0x205c00bc0170066) (w 0x4c01288a48063 0x1eda012c0171096 0x59c0b4807f005a 0xb603d86930046)) (q (w 0x2dc43d80bf02c9 0x1ec01680730082 0x1a5c01288370156 0x21b44258013114a) (w 0x194c00b88870062 0x342478d40138022 0x2eca00bcb2303a6 0x2d7c0d786f102f2)))) (q (q (q (w 0xb9c05e80c0804b 0x2e9431f8007173e 0x407384750136 0x240948048800f) (w 0xb601b84990172 0x140c6888a890161 0xe7420e80130cfe 0x4434b851d055e)) (q (w 0xe2c21240318026 0x140c6878a731512 0x1072019c0130cfe 0xc467080330c4e) (w 0x1c62008c0110026 0x2e4004804900f6 0x2601b8499005a 0x218a008c0110026))) (q (q (w 0x11c00840138072 0x1a545158a908063 0x1ac6918e8b041e 0x209c41c80cb010e) (w 0x1594508804d0062 0x4402d85bd05fa 0x25c01a80608063 0x6200fc05b003e)) (q (w 0x16425e8007025e 0x1dc3744007829a 0x26cc02180070172 0x342c6b0852d0056) (w 0x18a413384f709fa 0x2b9c2dd85c50b86 0x15ec1e886ef15b6 0x16c32980110656))))))) (q (q (q (q (q (q (w 0x7c00080dd1136 0x19d445180310746 0x46406b800a800f 0x46c46c805502d2) (w 0x1a4c14e80110bde 0x1fec008400b82b2 0x54401d889a8033 0x2c0b881930032)) (q (w 0x442f78007053a 0x25a003c3a300b6 0x1c02d8011007e 0x37401f80448017) (w 0x16c00880070016 0x1943c3400b9146 0x130412d83e513fe 0x2fc07e807c803f))) (q (q (w 0x18470589d10282 0x21c268815b003e 0xe8c34980ab109a 0x151c29985230a3a) (w 0x16c1c780110bde 0x1e43dc401f8002 0x4c403d811911b2 0x640b8801f0076)) (q (w 0x17bc2de851d15e2 0x1c1d1800b0d26 0x1ef2003c05b0022 0x35c31a8379148e) (w 0xebc4ff819d01d2 0x442f784c113f6 0x18200cc6930156 0xc05c8019026a)))) (q (q (q (w 0x226c46b80a101a6 0x1c0a8803b00f6 0xa7402d80110bde 0x1e1d1800b0156) (w 0x442de857b1061 0x16f432780010cea 0x25a005c0070022 0x1c4228827005e)) (q (w 0x4006401f8002 0x141413387d8801b 0xf4456d822509fa 0x20c400380110d2e) (w 0xbc43b402b8002 0x54c651403180b2 0x20400b89fd0a16 0x144c1d780690412))) (q (q (w 0x442f786c70d1e 0xc441940178982 0x21da00bc14d002e 0x21a43d9813d09ce) (w 0x18a41b040318022 0x3ac1e884fd100e 0xce27386c70c6e 0x39c5d284f70ccd)) (q (w 0xcc3d68475097a 0x34f435786c70026 0xc434786971b76 0x16446ac82ed002e) (w 0xac00886510cea 0x1c005801f029a 0x1c015802f0002 0x4f4273882c8027))))) (q (q (q (q (w 0x5c009882b0f4a 0xac2c88d5905da 0x44005801f029a 0x32443a400b800e) (w 0x400383c300b2 0x4401388668027 0x12c00080070ca2 0x44418801310ce)) (q (w 0x1a005c0010016 0x2e0058011138a 0x8c03f80ff0f61 0x1ec349816702d2) (w 0x2e2c6d640138002 0x2fc03f81530282 0xb3c4338073016e 0x223446b80d30032))) (q (q (w 0x211403d8013125e 0x2ac00885ef0d8e 0x4003800b0d26 0x2e0088007138a) (w 0x4400589c51101 0x24003c001000e 0x1c49588308013 0x34f43ec400b8002)) (q (w 0x242c886971b76 0x4e00880070cfe 0x35640798e35100e 0x2433f80110b22) (w 0x547524009800e 0x1c24c800b0012 0x2e09987b08013 0x1c01b884510ea)))) (q (q (q (w 0x4a004c0010012 0x242818d111512 0x3b2c003c0070cfe 0x213c03187ba8013) (w 0x11ec12d4011800e 0xd740a083df01ea 0xec40a3859d1666 0x534040801d00d2)) (q (w 0x225445385910ca6 0x4dc26082dd1152 0x4e0038001109e 0x53400980d10209) (w 0xb744548895114e 0x4e0008007109e 0x21c200bc0070f75 0x229c00b813d0026))) (q (q (w 0x120c01b80b30022 0x225416e88a90012 0x4003884f029a 0x4e0a6806d0023) (w 0x44188e531119 0x7601683a28033 0x4c0a680210ef5 0x6a009c011012e)) (q (w 0x4600880130906 0xe40a580071d75 0x312009c007012a 0x31643738641063e) (w 0x337427b85d10d12 0x14343458056803f 0x123c3d94021897a 0x6427380110f4a)))))) (q (q (q (q (q (w 0xc7c00f80148033 0xf0c01081b90ec6 0xf0c01084ab0032 0x1c0098009012a) (w 0x25408386728013 0x2640c80070012 0x272457a85331989 0x400885ef0a8e)) (q (w 0x180451d8d76802b 0x211200cc5911b8a 0x1ba005c0010016 0x45400280030222) (w 0x26c03d81330f76 0x33a001c0070156 0x1658f8e250256 0x7e00380290129))) (q (q (w 0x3cc145800510ad 0x342c884e70f4a 0x19440048013012a 0x1c00f867903e6) (w 0x1ec02440058022 0xc005400d803a 0x126400680970012 0x1c04a801f000a)) (q (w 0x239a002c4830007 0x26001836303f2 0x1400d8007109d 0x1400d88948017) (w 0x232006c0070002 0xdc051845f00be 0x4e00280070006 0x19ec00a84610f35)))) (q (q (q (w 0x4ec2c880a30982 0x4c40e800d006e 0xc00280070786 0x35ec033804e802b) (w 0x298419081270de6 0x31c15987cd0152 0x6411a8239001e 0x2cb407588f50f36)) (q (w 0x164400b867b0b5e 0x22744fd813b001a 0x207401b80a3002a 0xc00883c30026) (w 0x1400d8005000e 0x6bc10d8024801f 0x7e4057803712fe 0x21c4039800d156e))) (q (q (w 0x1c0088003001e 0x3ac06340138002 0x7e400989d90022 0x1cc33d8b2d1b02) (w 0x3744388ab71152 0x44001800d001e 0x6c0058001000e 0x12e40284001800a)) (q (w 0x2c040f283351612 0x6423082350692 0x5c2d781370f36 0x1ec1e180f70b22) (w 0x1c01b883b0276 0x3e00080030016 0x1cc09e8d810011 0x4ec596800f10e2))))) (q (w 0x20ec03d80370146 0x1c0088003001a 0x6c00080050016 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h64 h76 h110 h112 h128 h188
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),Z1905,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z183,Z4125,Z183,Z183⟩,(R (R Z1311 u28 28) u154 154),Z2112,(R u57 Z3012 57)⟩,⟨Z554,Z1533,(R u15 Z2400 15),Z3359⟩,⟨Z956,Z1755,(R Z2697 u124 124),(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1358,(R (R Z2193 u44 44) u171 171),(R u121 Z3132 121)⟩,⟨(R u16 (R u15 Z728 15) 16),(R u15 Z1565 15),(R u121 Z2516 121),Z3522⟩,⟨Z985,(R Z1786 u33 33),(R Z2776 u53 53),(R Z3943 u14 14)⟩⟩,⟨⟨⟨Z87,(R Z4068 u32 32),Z87,Z87⟩,Z1214,Z2017,(R u121 Z2939 121)⟩,⟨(R u12 Z462 12),Z1392,(R u112 Z2254 112),Z3193⟩,⟨Z883,(R Z1603 u79 79),Z2591,Z3639⟩,⟨Z1036,Z1817,Z2813,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),(R u112 Z2055 112),(R u57 Z2955 57)⟩,⟨Z512,(R u85 Z1482 85),(R u110 Z2362 110),(R Z3258 u128 128)⟩,⟨Z925,Z1724,Z2643,Z3756⟩,⟨(R u85 Z1068 85),Z1867,Z2851,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4030,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R Z2907 u128 128)⟩,⟨⟨(R Z191 u76 76),Z4131,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1326,(R (R (R Z2140 u44 44) u46 46) u170 170),(R u121 Z3036 121)⟩,⟨(R u12 Z567 12),Z1540,(R u112 Z2411 112),Z3489⟩,⟨Z962,Z1761,(R u101 (R u85 Z2742 85) 101),(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R (R Z1365 u28 28) u155 155),Z2201,(R u121 Z3144 121)⟩,⟨(R u16 (R u15 Z733 15) 16),Z1571,Z2551,Z3546⟩,⟨Z992,Z1796,Z2792,(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4074 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1219,(R u112 Z2042 112),(R u121 Z2943 121)⟩,⟨(R u12 Z474 12),Z1425,(R u37 Z2287 37),Z3225⟩,⟨Z898,(R Z1653 u80 80),Z2610,Z3645⟩,⟨Z1040,Z1831,Z2824,(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4107,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u57 Z1251 57),(R u57 Z2067 57),(R u121 Z2979 121)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u85 Z1493 85),(R u112 (R u110 Z2369 110) 112),(R Z3262 u128 128)⟩,⟨Z929,Z1729,Z2674,Z3817⟩,⟨Z1076,(R u37 Z1875 37),Z2855,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4035 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u110 (R u101 Z1936 101) 110),(R Z2911 u128 128)⟩,⟨⟨Z288,Z4144,Z288,Z288⟩,Z1335,Z2152,(R u121 Z3040 121)⟩,⟨Z650,Z1544,Z2420,Z3496⟩,⟨Z970,Z1770,Z2764,(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨(R Z429 u137 137),Z1375,Z2217,Z3176⟩,⟨(R u21 (R u1 Z836 1) 21),Z1580,(R (R Z2565 u52 52) u178 178),Z3598⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1800,Z2797,(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4080,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1223,(R u112 Z2046 112),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z491,(R (R Z1446 u76 76) u124 124),(R u110 (R u101 Z2307 101) 110),Z3231⟩,⟨Z904,(R (R Z1657 u80 80) u128 128),(R (R Z2618 u52 52) u179 179),Z3663⟩,⟨(R u21 Z1050 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2837,Z3993⟩⟩,⟨⟨⟨Z157,Z4113,Z157,Z157⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R Z2998 u124 124)⟩,⟨(R u12 Z521 12),Z1518,(R u110 Z2374 110),Z3319⟩,⟨Z936,(R Z1735 u33 33),Z2680,Z3824⟩,⟨(R u21 Z1081 21),(R u101 Z1891 101),Z2862,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u57 Z2918 57)⟩,⟨⟨Z336,Z4150,Z336,Z336⟩,Z1339,Z2170,(R u57 Z3111 57)⟩,⟨Z702,Z1550,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3505⟩,⟨Z980,Z1774,Z2768,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨(R u65 Z447 65),Z1388,Z2221,(R (R (R Z3182 u46 46) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1588,Z2583,Z3610⟩,⟨Z1027,Z1811,Z2804,(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1228,(R u112 Z2051 112),(R u57 Z2951 57)⟩,⟨Z505,(R u21 Z1456 21),(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),Z2630,Z3670⟩,⟨(R u85 Z1062 85),Z1852,Z2841,Z3997⟩⟩,⟨⟨⟨Z174,Z4119,Z174,Z174⟩,Z1288,(R u121 Z2100 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u15 Z529 15),Z1527,Z2394,Z3325⟩,⟨Z945,Z1751,Z2689,Z3868⟩,⟨(R u85 Z1103 85),(R u101 Z1896 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4019 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),(R u37 Z1906 37),Z2888⟩,⟨⟨Z186,Z4126,Z186,Z186⟩,(R (R Z1312 u28 28) u154 154),Z2117,(R u57 Z3013 57)⟩,⟨Z558,Z1537,(R u15 Z2401 15),Z3375⟩,⟨Z957,Z1757,(R Z2698 u124 124),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨(R Z403 u80 80),Z4161,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1362 u28 28) u155 155),(R (R Z2194 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨(R u16 (R u15 Z730 15) 16),Z1566,Z2537,Z3524⟩,⟨Z988,(R Z1787 u33 33),(R Z2778 u53 53),(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z88,(R Z4069 u32 32),Z88,Z88⟩,Z1215,Z2023,(R u121 Z2940 121)⟩,⟨(R u12 Z463 12),Z1393,(R u112 Z2260 112),(R u110 Z3204 110)⟩,⟨Z894,Z1634,Z2592,Z3641⟩,⟨Z1037,Z1818,Z2814,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),Z2056,(R u57 Z2956 57)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u85 Z1487 85),(R u112 (R u110 Z2366 110) 112),(R Z3259 u128 128)⟩,⟨Z926,Z1726,Z2644,Z3769⟩,⟨(R u85 Z1069 85),Z1868,Z2852,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R u101 Z1932 101),Z2908⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z4132,(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,Z1328,(R (R Z2141 u44 44) u170 170),(R u121 Z3037 121)⟩,⟨(R u16 (R u12 Z570 12) 16),Z1541,(R u112 Z2413 112),Z3491⟩,⟨Z967,Z1762,(R u101 (R u85 Z2745 85) 101),(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨(R u1 Z408 1),(R (R Z1366 u28 28) u155 155),Z2205,(R u121 Z3150 121)⟩,⟨(R u16 (R u15 Z734 15) 16),(R u15 Z1572 15),Z2560,Z3550⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1797,Z2793,(R Z3949 u14 14)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4075 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,Z2043,(R u121 Z2944 121)⟩,⟨(R u12 Z475 12),Z1431,(R u37 Z2290 37),Z3226⟩,⟨Z899,(R Z1654 u128 128),Z2613,Z3649⟩,⟨Z1041,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2829 u53 53),(R Z3988 u32 32)⟩⟩,⟨⟨⟨Z151,Z4109,Z151,Z151⟩,Z1256,(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1496,(R u112 (R u110 Z2370 110) 112),Z3263⟩,⟨Z930,Z1730,Z2676,Z3820⟩,⟨(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2856,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u57 Z2915 57)⟩,⟨⟨Z292,Z4146,Z292,Z292⟩,Z1336,(R u110 Z2154 110),(R u121 Z3041 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1545,Z2425,Z3498⟩,⟨Z971,Z1771,Z2765,(R Z3911 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨(R u65 Z434 65),Z1384,Z2218,(R (R (R Z3179 u46 46) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1583,(R (R Z2567 u52 52) u178 178),Z3601⟩,⟨Z1016,Z1801,Z2798,(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4082,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1225,(R u112 Z2048 112),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z495,Z1447,(R u110 (R u101 Z2310 101) 110),(R (R Z3232 u64 64) u191 191)⟩,⟨Z906,(R (R Z1658 u80 80) u128 128),(R (R Z2619 u52 52) u179 179),Z3665⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1846,Z2838,Z3994⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4114,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1274 121),(R Z2086 u33 33),Z2999⟩,⟨(R u12 Z522 12),(R (R Z1521 u14 14) u32 32),(R u110 Z2375 110),Z3321⟩,⟨Z941,(R Z1737 u33 33),Z2683,Z3825⟩,⟨(R u21 Z1083 21),(R u101 Z1892 101),Z2863,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),Z1958,(R u57 Z2919 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4152,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1340,Z2181,(R u57 Z3112 57)⟩,⟨(R Z718 u80 80),Z1551,Z2488,Z3517⟩,⟨Z981,Z1775,Z2769,(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1203 u8 8) u32 32),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨(R u65 Z450 65),Z1389,Z2222,(R (R Z3183 u46 46) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,Z2588,Z3613⟩,⟨Z1028,Z1813,Z2806,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1230,(R u112 Z2052 112),(R u57 Z2952 57)⟩,⟨(R Z506 u76 76),(R u21 Z1458 21),(R u112 (R u110 Z2356 110) 112),(R (R Z3236 u64 64) u191 191)⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2639,Z3689⟩,⟨(R u85 Z1064 85),Z1854,Z2842,Z3998⟩⟩,⟨⟨⟨Z177,Z4120,Z177,Z177⟩,Z1305,(R u121 Z2102 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u15 Z530 15),Z1529,(R u15 Z2395 15),Z3327⟩,⟨Z946,Z1752,Z2692,(R (R Z3896 u8 8) u14 14)⟩,⟨(R u85 Z1104 85),(R u101 Z1898 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R u37 Z1908 37),Z2889⟩,⟨⟨(R Z188 u76 76),Z4128,(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R Z1314 u28 28) u154 154),Z2126,(R u57 Z3014 57)⟩,⟨(R (R Z559 u76 76) u79 79),Z1538,(R u15 Z2402 15),Z3417⟩,⟨Z958,Z1758,(R Z2699 u124 124),(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨(R Z404 u80 80),Z4163,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1363 u28 28) u155 155),(R (R Z2195 u44 44) u171 171),(R u121 Z3138 121)⟩,⟨(R u16 (R u15 Z731 15) 16),(R u15 Z1569 15),Z2541,Z3525⟩,⟨Z989,(R Z1788 u33 33),Z2790,(R Z3945 u14 14)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4071 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1216,(R (R Z2033 u8 8) u48 48),(R u121 Z2941 121)⟩,⟨Z469,Z1421,(R (R Z2273 u76 76) u124 124),(R Z3206 u128 128)⟩,⟨Z896,Z1637,Z2593,Z3642⟩,⟨Z1038,Z1819,Z2815,Z3985⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,(R u57 Z1245 57),(R u112 Z2057 112),(R u121 Z2977 121)⟩,⟨(R u12 Z515 12),(R u85 Z1488 85),(R u112 (R u110 Z2367 110) 112),(R Z3260 u128 128)⟩,⟨Z927,Z1727,Z2645,Z3773⟩,⟨(R u85 Z1073 85),Z1869,Z2853,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u110 (R u101 Z1933 101) 110),(R Z2909 u128 128)⟩,⟨⟨Z284,Z4141,Z284,Z284⟩,Z1331,(R (R (R Z2143 u44 44) u46 46) u170 170),(R u121 Z3038 121)⟩,⟨(R u16 (R u12 Z576 12) 16),Z1542,(R u112 Z2414 112),Z3493⟩,⟨Z968,Z1763,(R u101 (R u85 Z2746 85) 101),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u1 Z420 1),Z1372,Z2211,Z3155⟩,⟨(R u15 Z743 15),(R u15 Z1573 15),(R (R Z2562 u52 52) u178 178),Z3553⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1798,Z2795,(R Z3950 u14 14)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4077 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1221,Z2044,(R u121 Z2945 121)⟩,⟨Z479,(R (R Z1444 u76 76) u124 124),(R (R Z2299 u46 46) u173 173),Z3227⟩,⟨Z901,(R (R Z1655 u80 80) u128 128),(R (R Z2615 u52 52) u179 179),Z3651⟩,⟨(R u21 Z1044 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2830 u53 53),Z3990⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4110,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1265 121),(R u57 Z2074 57),(R u121 Z2981 121)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1500,(R u112 (R u110 Z2371 110) 112),Z3317⟩,⟨Z932,Z1732,Z2677,Z3821⟩,⟨(R u21 Z1078 21),(R u101 Z1889 101),Z2858,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R u57 Z2916 57)⟩,⟨⟨(R Z298 u69 69),Z4147,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1337,(R u110 Z2161 110),Z3105⟩,⟨(R (R Z668 u69 69) u79 79),Z1547,(R u112 (R u110 Z2462 110) 112),Z3500⟩,⟨Z972,Z1772,Z2766,(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨(R u65 Z441 65),Z1386,Z2219,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1584,Z2579,Z3602⟩,⟨Z1022,Z1808,Z2802,(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1226,Z2049,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z502,(R u21 Z1449 21),(R u110 (R u101 Z2311 101) 110),(R (R Z3233 u64 64) u191 191)⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),Z2626,Z3666⟩,⟨(R u85 Z1060 85),Z1848,Z2839,Z3995⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4116,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u15 Z525 15),(R (R Z1523 u14 14) u32 32),(R u110 Z2380 110),Z3322⟩,⟨Z943,Z1749,Z2685,Z3854⟩,⟨(R u21 Z1085 21),(R u101 Z1894 101),Z2869,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u57 Z2921 57)⟩,⟨⟨(R Z400 u80 80),Z4153,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1341,(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1552,(R u57 Z2490 57),Z3519⟩,⟨Z982,Z1782,Z2770,(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1206 u8 8) u32 32),Z2009,(R u121 Z2937 121)⟩,⟨Z455,Z1390,(R u112 Z2250 112),(R (R (R Z3184 u46 46) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1597,Z2589,Z3632⟩,⟨Z1029,Z1814,Z2811,Z3981⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1231,Z2053,(R u57 Z2953 57)⟩,⟨(R Z507 u76 76),(R Z1470 u157 157),(R u112 (R u110 Z2358 110) 112),Z3251⟩,⟨Z923,Z1712,Z2641,Z3690⟩,⟨(R u85 Z1065 85),Z1865,Z2849,Z4001⟩⟩,⟨⟨⟨Z179,Z4122,Z179,Z179⟩,(R (R Z1309 u28 28) u154 154),(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨(R u15 Z531 15),Z1530,(R u15 Z2398 15),Z3328⟩,⟨Z953,Z1753,(R Z2694 u124 124),(R Z3898 u8 8)⟩,⟨(R u85 Z1106 85),(R u101 Z1901 101),(R (R Z2882 u52 52) u184 184),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4029,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R Z2906 u128 128)⟩,⟨⟨(R Z189 u76 76),Z4129,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1325,(R (R (R Z2138 u44 44) u46 46) u170 170),(R u57 Z3015 57)⟩,⟨(R (R Z560 u76 76) u79 79),Z1539,(R u112 Z2409 112),Z3488⟩,⟨Z959,Z1760,(R u101 (R u85 Z2736 85) 101),(R (R Z3903 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4050 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨(R Z405 u80 80),Z4164,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1364 u28 28) u155 155),Z2198,(R u121 Z3143 121)⟩,⟨(R u16 (R u15 Z732 15) 16),(R u15 Z1570 15),Z2548,Z3545⟩,⟨Z990,(R Z1791 u33 33),Z2791,(R (R Z3946 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4072 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,(R (R Z2035 u8 8) u48 48),(R u121 Z2942 121)⟩,⟨(R u12 Z473 12),Z1422,Z2276,Z3211⟩,⟨Z897,Z1643,Z2594,Z3644⟩,⟨Z1039,Z1822,Z2823,Z3986⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4106,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1248 57),Z2064,(R u121 Z2978 121)⟩,⟨(R u12 Z516 12),(R u85 Z1490 85),(R u112 (R u110 Z2368 110) 112),(R Z3261 u128 128)⟩,⟨Z928,Z1728,Z2646,Z3816⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1870,Z2854,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R Z2910 u128 128)⟩,⟨⟨Z287,Z4143,Z287,Z287⟩,Z1334,Z2147,(R u121 Z3039 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1543,(R u112 Z2416 112),Z3495⟩,⟨Z969,Z1765,Z2753,(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨(R u1 Z421 1),Z1373,Z2214,Z3158⟩,⟨Z830,(R Z1575 u32 32),(R (R Z2563 u52 52) u178 178),Z3557⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1799,Z2796,(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4078 u32 32),(R Z113 u131 131),(R Z113 u131 131)⟩,Z1222,(R u112 Z2045 112),Z2946⟩,⟨(R Z484 u14 14),(R (R Z1445 u76 76) u124 124),(R u110 (R u101 Z2304 101) 110),Z3228⟩,⟨Z903,(R (R Z1656 u80 80) u128 128),(R (R Z2616 u52 52) u179 179),Z3661⟩,⟨(R u21 Z1046 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2832 u53 53),Z3992⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4112,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u121 Z2982 121)⟩,⟨(R u12 Z520 12),Z1507,(R u110 Z2373 110),Z3318⟩,⟨Z934,(R Z1734 u33 33),Z2679,Z3823⟩,⟨(R u21 Z1080 21),(R u101 Z1890 101),Z2859,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),(R u110 (R u101 Z1939 101) 110),(R u57 Z2917 57)⟩,⟨⟨Z333,Z4149,Z333,Z333⟩,Z1338,Z2167,(R u57 Z3106 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1549,(R u112 (R u110 Z2472 110) 112),Z3501⟩,⟨Z979,Z1773,Z2767,(R Z3914 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4061,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨(R u65 Z443 65),Z1387,Z2220,(R (R (R Z3181 u46 46) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1586,Z2580,Z3603⟩,⟨Z1026,Z1810,Z2803,(R Z3957 u14 14)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,Z2050,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z504,(R u21 Z1452 21),(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),Z2627,Z3668⟩,⟨(R u85 Z1061 85),Z1850,Z2840,Z3996⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z528,(R (R Z1524 u14 14) u32 32),Z2382,Z3323⟩,⟨Z944,Z1750,Z2686,Z3866⟩,⟨(R Z1102 u150 150),(R u101 Z1895 101),Z2875,Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R Z1154 u151 151),(R u37 Z1960 37),(R u57 Z2922 57)⟩,⟨⟨(R Z401 u80 80),Z4155,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1352,(R (R Z2192 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨(R u16 (R u15 Z727 15) 16),Z1553,(R (R Z2511 u33 33) u53 53),Z3521⟩,⟨Z983,Z1785,Z2771,(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1213,Z2011,(R u121 Z2938 121)⟩,⟨Z459,Z1391,Z2251,(R u110 Z3192 110)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1600 u79 79),Z2590,Z3635⟩,⟨Z1033,Z1815,Z2812,Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u112 Z2054 112),(R u57 Z2954 57)⟩,⟨(R Z509 u76 76),(R u85 Z1475 85),(R u112 (R u110 Z2359 110) 112),Z3252⟩,⟨Z924,Z1723,Z2642,Z3703⟩,⟨(R u85 Z1066 85),Z1866,Z2850,Z4002⟩⟩,⟨⟨⟨Z180,Z4123,Z180,Z180⟩,(R (R Z1310 u28 28) u154 154),(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨Z532,Z1532,Z2399,Z3351⟩,⟨Z954,Z1754,(R Z2695 u124 124),(R Z3899 u8 8)⟩,⟨(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
