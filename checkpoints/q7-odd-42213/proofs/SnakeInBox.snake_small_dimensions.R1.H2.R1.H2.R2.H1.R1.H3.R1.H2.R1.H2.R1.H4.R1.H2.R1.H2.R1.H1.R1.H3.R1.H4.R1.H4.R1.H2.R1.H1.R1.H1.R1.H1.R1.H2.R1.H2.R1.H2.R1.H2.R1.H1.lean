import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1969816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (lf 88521357615247) (lf 95509714830349899919622172) (lf 14497218720)) (node (node (lf 110512261111941) (lf 109961363914776) (lf 110512261111941) (lf 110512261111941)) (lf 1026915284316102788) (lf 869298094524989600) (lf 1941613)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 11879686285) (lf 8560262142083443753096) (lf 16443547861)) (node (node (lf 88520954912905) (lf 15772336214) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 1712273) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (lf 35736342732817) (lf 139100905971885) (lf 9003074085041039229092)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 127005338443943) (lf 46734412128261) (lf 1648378493627121710)) (node (node (lf 99516339658901) (lf 14362001462) (lf 99516339658901) (lf 99516339658901)) (lf 4228243471) (lf 1925327) (lf 2072701)) (node (lf 10404369013426501148690) (lf 34638307680295) (lf 9002984002601856041108) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3244411) (lf 2617434119) (lf 2617434119)) (lf 10805813401) (lf 11732417495893935570974) (lf 9076870067985174806694)) (node (node (lf 927837191354310790) (lf 116558836432926) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716705222793) (lf 47834058006599) (lf 15906709713)) (node (node (lf 17044108140551) (lf 13422362691) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605737) (lf 13758931085) (lf 137455464202430)) (node (lf 51131384569883) (lf 4228358203) (lf 14564384969) (lf 3309875))) (node (node (node (lf 40133315338245) (lf 116557896908816) (lf 40133315338245) (lf 40133315338245)) (lf 29139809902597) (lf 35738221944865) (lf 15638257833)) (node (node (lf 225194276496244755) (lf 1925155) (lf 225194276496244755) (lf 225194276496244755)) (lf 1925293) (lf 8486430125394151096454) (lf 2007251)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 11879686289) (lf 1712209) (lf 3350935)) (node (lf 846764701413228692) (lf 9224227824150620029082) (lf 137453652033690) (lf 3342661)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 720663361889681550) (lf 106115557187741) (lf 106993846205060452603936802)) (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 25841275035655) (lf 811075) (lf 13429788191944845393964)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 876621) (lf 2023639)) (node (node (lf 7969714099905612644488) (lf 15772450916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012692) (lf 14698602707) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (lf 10625612834976808763408) (lf 9298023808194401697964) (lf 9003074085041038983332)) (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 1384489) (lf 117111747322053) (lf 1958095)) (node (node (lf 117110136316053) (lf 1925174) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1679437) (lf 68727731888189)) (node (lf 120407060603027) (lf 34088551858214) (lf 52232641372183) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3342721) (lf 10134560903) (lf 10134560903)) (lf 106113677861009) (lf 106115691405471) (lf 57731273498665)) (node (node (lf 2951695242168969052172) (lf 15771877406) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8560081976655523119240) (lf 56630687948871) (lf 130857723297968)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 11215908654132681342992) (lf 6376005711) (lf 137455464202430)) (node (lf 33537050976269) (lf 4228341787) (lf 119311307448473) (lf 3309885))) (node (node (node (lf 40133852274697) (lf 9664552976) (lf 40133852274697) (lf 40133852274697)) (lf 55528894275589) (lf 292768064666468384) (lf 128108474212521)) (node (node (lf 12013723795) (lf 105564391079976) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 40136939708425) (lf 2023635)) (node (node (lf 963857191877664914) (lf 13422649416) (lf 963857191877664914) (lf 963857191877664914)) (lf 7084346957107568115856) (lf 1513254010252525584) (lf 3326217)) (node (lf 1302559) (lf 33539064504349) (lf 51132995575837) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 18144022470681) (lf 139100906021021) (lf 55531981545509)) (node (node (lf 1155085) (lf 86871887822876) (lf 1155085) (lf 1155085)) (lf 56627600613383) (lf 1859779) (lf 16980484301)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488437388) (lf 876635) (lf 8389615675)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 51132995510293) (lf 3244321))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (lf 10805829789) (lf 35738356244535) (lf 495453140528414758)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 468400752277372964) (lf 125907571875973) (lf 16040911023)) (node (node (lf 117110136283269) (lf 109964048269376) (lf 117110136283269) (lf 117110136283269)) (lf 12819226767) (lf 6241755205) (lf 563017030879117372)) (node (lf 837756402579759250) (lf 106115288703145) (lf 1108004270019068102) (lf 3244331))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (lf 7084274890716363292816) (lf 12953575583) (lf 7047258185)) (node (node (lf 7674638256168252850316) (lf 442403) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 385069) (lf 113812943986823) (lf 129757943038128)) (node (node (lf 47832446984211) (lf 15435874371) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783057) (lf 5302181903) (lf 3187075)) (node (lf 3394471143134332141580) (lf 4501284810151336230938) (lf 6376104027) (lf 3244351))) (node (node (node (lf 79791760605864921497911300) (lf 86871619387416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413531813) (lf 106115691389089) (lf 893035)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 468418346611163144) (lf 2056371)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 14027448465) (lf 3211535)) (node (lf 34636696870935) (lf 35738221977629) (lf 52232909938719) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 35736342749209) (lf 106115557073053) (lf 468429893160960036)) (node (node (lf 95118293082253) (lf 10469425180) (lf 95118293082253) (lf 95118293082253)) (lf 88859811084653856798556166) (lf 55531042054213) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 548918) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 1794253) (lf 16980599003)) (node (lf 50029859676187) (lf 9002857885867424759956) (lf 50583239688212) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 106113677910161) (lf 35738356146207) (lf 9076870068535266394310)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (lf 97318121824421) (lf 7822338331541218279556) (lf 16040960177)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 14027432133) (lf 139105000128700)) (node (lf 981886983952621714) (lf 105565532881064) (lf 1108003719927611542) (lf 3178801))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 811043) (lf 1581121) (lf 15638257893)) (node (node (lf 1812111379) (lf 14227767331) (lf 1812111379) (lf 1812111379)) (lf 876603) (lf 127008023109831) (lf 8188084274)) (node (node (lf 47832446984199) (lf 1597547) (lf 47832446984199) (lf 47832446984199)) (lf 97318390276241) (lf 16040730831) (lf 3260675)) (node (lf 103914386186381) (lf 12819325107) (lf 8255135771) (lf 3178821))) (node (node (node (lf 110512261111943) (lf 10200989720) (lf 110512261111943) (lf 110512261111943)) (lf 125905424130181) (lf 869299194305118384) (lf 1941739)) (node (node (lf 29139004465171) (lf 11275165736) (lf 29139004465171) (lf 29139004465171)) (lf 7315365933) (lf 8560262142083443769540) (lf 9224480056518695862450)) (node (node (lf 17593863946248) (lf 138552693194836) (lf 17593863946248) (lf 17593863946248)) (lf 92484965266054652776169490) (lf 14027432081) (lf 3195157)) (node (lf 52231030431759) (lf 68723570810925) (lf 1769680) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (lf 105014166282395) (lf 95509714816837451367415836) (lf 14497218720)) (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 1026919682631049348) (lf 1597507) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (lf 15906250925) (lf 647245) (lf 16443547829)) (node (node (lf 119307817394325) (lf 138552827412566) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 14430150867) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (lf 35736342700049) (lf 139100905971869) (lf 8707908163813707907236)) (node (node (lf 918820095555379332) (lf 116558702215196) (lf 918820095555379332) (lf 918820095555379332)) (lf 127004935774343) (lf 55531042021381) (lf 1958119)) (node (node (lf 117108525703317) (lf 15301640246) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 1794243) (lf 8389615709)) (node (lf 87421711769747) (lf 34638307680279) (lf 1098995421161226388) (lf 3211559))) (node (node (node (lf 4764917767) (lf 3277179) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 11732417495893935505438) (lf 1908841)) (node (node (lf 26940249612297) (lf 117658348077086) (lf 26940249612297) (lf 26940249612297)) (lf 128105521160329) (lf 56630151028807) (lf 15906709681)) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 15906480269) (lf 16779231422)) (node (lf 33537319477269) (lf 4094124083) (lf 14564384921) (lf 3178813))) (node (node (node (lf 22541666164741) (lf 117657408552976) (lf 22541666164741) (lf 22541666164741)) (lf 55528894308389) (lf 4362575921) (lf 128108608430249)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 1532079) (lf 8486466154191170060422) (lf 2007219)) (node (node (lf 118207768879239) (lf 117661166649416) (lf 118207768879239) (lf 118207768879239)) (lf 12953460905) (lf 44535523123217) (lf 3178761)) (node (lf 846764701413228684) (lf 1548349) (lf 68725718605909) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (lf 855771900802187414) (lf 139101174472891) (lf 15504023779)) (node (node (lf 7379382255801213173892) (lf 10201423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628003282983) (lf 1614019) (lf 16980484325)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 12684992653) (lf 647235) (lf 16577781975)) (node (node (lf 7969822190145161576596) (lf 138553766936676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140413874196) (lf 14430134419) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 10625612834976674545680) (lf 9298023808194401632412) (lf 1892455)) (node (node (lf 25840603750407) (lf 10469859356) (lf 25840603750407) (lf 25840603750407)) (lf 26940786663461) (lf 125907840344261) (lf 1958063)) (node (node (lf 99516339626117) (lf 16912449590) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 5436448837) (lf 8389501021)) (node (lf 120409073885339) (lf 34088551858198) (lf 6308945990) (lf 3326247))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 10805780625) (lf 12953575611) (lf 7047274569)) (node (node (lf 2951695242168969035784) (lf 138549069316126) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8560118005452542083208) (lf 56630687883271) (lf 1071986469257216176)) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 7449747535) (lf 1024065)) (node (lf 51129237020685) (lf 8254906427) (lf 14564270233) (lf 3326269))) (node (node (node (lf 40134926016521) (lf 15771762704) (lf 40134926016521) (lf 40134926016521)) (lf 88253503491431971867082756) (lf 106115691421881) (lf 15638012073)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 3288703013) (lf 468418346611163204) (lf 2023603)) (node (node (lf 963857191877664902) (lf 15772221512) (lf 963857191877664902) (lf 963857191877664902)) (lf 1466419) (lf 14027448521) (lf 3178765)) (node (lf 52229017165847) (lf 68723570860085) (lf 68725718556701) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (lf 18144022470673) (lf 106115557138605) (lf 59930162274341)) (node (node (lf 24740957921293) (lf 10469269532) (lf 24740957921293) (lf 24740957921293)) (lf 56628540203047) (lf 1613893) (lf 16980484269)) (node (node (lf 83417800140907063963435012) (lf 15772057652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1433647) (lf 12175328519692063703106) (lf 8255135803)) (node (node (lf 1269787) (lf 16912449643) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 6174711876) (lf 3326241))) (node (node (node (lf 13221666949) (lf 3260783) (lf 13221666949) (lf 13221666949)) (lf 88521357598865) (lf 35738356244511) (lf 468430992672604198)) (node (node (lf 96216999387271) (lf 92369580261406) (lf 96216999387271) (lf 96216999387271)) (lf 468396903785332744) (lf 125908377247941) (lf 16040714415)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 7315497029) (lf 139105067180221)) (node (lf 981871590655615122) (lf 106115288703129) (lf 972895731106496662) (lf 3260715))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (lf 303139) (lf 12819325087) (lf 7047258153)) (node (node (lf 7674638256168252850312) (lf 12885426211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 483373) (lf 127008023060679) (lf 1007715)) (node (node (lf 30238650327047) (lf 15436636262) (lf 30238650327047) (lf 30238650327047)) (lf 12953460911) (lf 7449862223) (lf 3195139)) (node (lf 88521223397525) (lf 12819341499) (lf 8255152219) (lf 3277119))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 125905692598437) (lf 106115691323553) (lf 909419)) (node (node (lf 15944596496403) (lf 117659019165736) (lf 15944596496403) (lf 15944596496403)) (lf 3020201997) (lf 468418346611146760) (lf 1859795)) (node (node (lf 13745439023113) (lf 126458065109076) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 14027432137) (lf 3244303)) (node (lf 52231030431771) (lf 68723839311925) (lf 52232641437727) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (lf 35736342749201) (lf 139101174472877) (lf 486445941139210276)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 88859811120682653817520134) (lf 46734143692805) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 1597494) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 1925325) (lf 16980598971)) (node (lf 10404368998033204142098) (lf 9002839869819446395028) (lf 1098997070630109380) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3162491) (lf 2617319431) (lf 2617319431)) (lf 10805829777) (lf 34638576148511) (lf 9076870068535266394278)) (node (node (lf 113810124955783) (lf 10603749406) (lf 113810124955783) (lf 113810124955783)) (lf 97318121808009) (lf 8412634141899923931268) (lf 16040927441)) (node (node (lf 17044108140563) (lf 12885778496) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622121) (lf 15906513101) (lf 139105000063164)) (node (lf 1286173) (lf 101716906541208) (lf 14564384981) (lf 3244337))) (node (node (node (lf 22541666164743) (lf 9664225296) (lf 22541666164743) (lf 22541666164743)) (lf 1351717) (lf 35738356260897) (lf 128108608659657)) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (lf 10994736881380318609442) (lf 118211393151111) (lf 2023669)) (node (node (lf 84022336846697872777953286) (lf 1925315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879686313) (lf 16040714439) (lf 3293443)) (node (lf 103914654638229) (lf 12819325083) (lf 549490837760466970) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 869299194305118368) (lf 1958123)) (node (node (lf 46731190509587) (lf 15771959336) (lf 46731190509587) (lf 46731190509587)) (lf 3984766962290204639244) (lf 8560226109437932765320) (lf 16980549861)) (node (node (lf 17593863929864) (lf 125358687682646) (lf 17593863929864) (lf 17593863929864)) (lf 12550840499) (lf 14027432081) (lf 3227925)) (node (lf 2287540397372235497486) (lf 68723570810909) (lf 14497218720) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3195229) (lf 548869) (lf 548869)) (lf 105014032031887) (lf 95509714830349899516968988) (lf 1859683)) (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 565315) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 13087703092) (lf 29138736029701) (lf 29138736029701)) (lf 12684992677) (lf 630851) (lf 16443416757)) (node (node (lf 119309428007049) (lf 126459138850916) (lf 119309428007049) (lf 119309428007049)) (lf 33538661720085) (lf 14698586323) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (lf 10625612834976808796184) (lf 139100905906333) (lf 9003056068993060733092)) (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 95668787273862) (lf 97926090784102505085681668) (lf 16040911055)) (node (node (lf 99516071190661) (lf 15435874358) (lf 99516071190661) (lf 99516071190661)) (lf 4058562945784431820814) (lf 1925339) (lf 8389615677)) (node (lf 102815008792731) (lf 30239992635415) (lf 1098997070629994644) (lf 3227943))) (node (node (node (lf 4765048839) (lf 3309947) (lf 4765048839) (lf 4765048839)) (lf 10805813393) (lf 11732417495893667069982) (lf 7047274597)) (node (node (lf 2951623176328392572936) (lf 125354929586206) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 6789194545579406164104) (lf 56630687899719) (lf 15906513073)) (node (node (lf 47830836387863) (lf 14227767363) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605713) (lf 1695823) (lf 16779165886)) (node (lf 51129505521685) (lf 8254890043) (lf 14564368585) (lf 3244349))) (node (node (node (lf 40133852209157) (lf 125353990062096) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969221) (lf 4362575905) (lf 15638241481)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 1925295) (lf 1646665) (lf 2056439)) (node (node (lf 118208171532423) (lf 125357748158536) (lf 118208171532423) (lf 118208171532423)) (lf 11879653521) (lf 44535388905489) (lf 3211529)) (node (lf 846763051944411276) (lf 35738222026805) (lf 51133398294557) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 855771900802154638) (lf 103916399665309) (lf 1876069)) (node (node (lf 7379454313395251101828) (lf 15771828248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 30239321546759) (lf 1630403) (lf 15906676941)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 15906349229) (lf 745551) (lf 2056315)) (node (node (lf 7969822186296669536392) (lf 15435915366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32988905898004) (lf 14698569875) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 88521357631641) (lf 9298010295745849426076) (lf 56631493189671)) (node (node (lf 9961593105863934074886) (lf 15771861020) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 22542605918217) (lf 125908377215173) (lf 16040714415)) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 6241787981) (lf 8389369917)) (node (lf 102815008776339) (lf 30239925518358) (lf 6308945942) (lf 3162411))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 12953329817) (lf 106115691307167) (lf 7047274537)) (node (node (lf 6493974569610265067656) (lf 11274616867) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8560118009301034123400) (lf 98531217785703672605851654) (lf 130857723101360)) (node (node (lf 30238650327059) (lf 15301640259) (lf 30238650327059) (lf 30238650327059)) (lf 97318524493969) (lf 6375989319) (lf 25770819648)) (node (lf 51131384569877) (lf 3959840795) (lf 977398781112287384) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 138548129792016) (lf 40134926082057) (lf 40134926082057)) (lf 88255274378863047984037892) (lf 106115691421873) (lf 1049465172316979368)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 4094042157) (lf 360328107062231048) (lf 2056419)) (node (node (lf 963857191810515078) (lf 138551887888456) (lf 963857191810515078) (lf 963857191810515078)) (lf 3691421747) (lf 14027448521) (lf 3244301)) (node (lf 52231030448159) (lf 68723570860061) (lf 12839492372788972978204) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (lf 35736342749213) (lf 106115557138589) (lf 486445941139456068)) (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540137479) (lf 46734412161093) (lf 15906480301)) (node (node (lf 83418980840616371454885892) (lf 138550545711156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719399) (lf 1695949) (lf 13946297033705294348346)) (node (node (lf 17044376608787) (lf 16913358972) (lf 17044376608787) (lf 17044376608787)) (lf 6936804533563976614036) (lf 6174711828) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 106113677910169) (lf 35738356211759) (lf 495453140528185382)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (lf 468400752277372936) (lf 125907840311429) (lf 16040960233)) (node (node (lf 7822122132367603810436) (lf 117660629778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452239) (lf 5167947789) (lf 139105000128748)) (node (lf 981886983952629915) (lf 101716973658265) (lf 1108004270019068054) (lf 3309867))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (lf 319523) (lf 12819226783) (lf 57731139051561)) (node (node (lf 7674638256168252833928) (lf 1597475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 876589) (lf 118210990497927) (lf 1007667)) (node (node (lf 47830836371463) (lf 876611) (lf 47830836371463) (lf 47830836371463)) (lf 11879702673) (lf 6375989263) (lf 3227907)) (node (lf 103914654638235) (lf 12685107355) (lf 6241869851) (lf 3326271))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (lf 99517145063557) (lf 106115557171361) (lf 876643)) (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 114912455614601) (lf 1859763)) (node (node (lf 17593863946260) (lf 14227955796) (lf 17593863946260) (lf 17593863946260)) (lf 3691405331) (lf 14027432137) (lf 3326223)) (node (lf 34636696838159) (lf 35738221912093) (lf 1576312102422429726) (lf 3293515)))) (node (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (lf 18143888220177) (lf 139101174472861) (lf 130307497681093)) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (lf 88859811120685952352403462) (lf 55530236715013) (lf 1957999)) (node (node (lf 117110136283283) (lf 13422362678) (lf 117110136283283) (lf 117110136283283)) (lf 3154436111) (lf 1695939) (lf 2056411)) (node (lf 10404369013426501156891) (lf 9002857884217955877012) (lf 972894631594852500) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 12953329823) (lf 34638307647519) (lf 9076843046387410583718)) (node (node (lf 783713206245908614) (lf 13087522846) (lf 783713206245908614) (lf 783713206245908614)) (lf 101716168319113) (lf 8412670172895966150788) (lf 16040927409)) (node (node (lf 30238247673875) (lf 15772155968) (lf 30238247673875) (lf 30238247673875)) (lf 26941189333009) (lf 14027432077) (lf 139104597409980)) (node (lf 33537051025429) (lf 105565532782744) (lf 119311441764553) (lf 3162419))) (node (node (node (lf 40133852209159) (lf 13087408144) (lf 40133852209159) (lf 40133852209159)) (lf 29140078370853) (lf 4362592317) (lf 128108608659625)) (node (node (lf 1812127763) (lf 15301640227) (lf 1812127763) (lf 1812127763)) (lf 1433773) (lf 127008023044231) (lf 2056437)) (node (node (lf 118207768879251) (lf 16912449603) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766673) (lf 16040714383) (lf 3318163)) (node (lf 6936696433977169445004) (lf 12550824091) (lf 14698569883) (lf 3260741))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 869299194305052832) (lf 1925347)) (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 11879686309) (lf 8560262138234951729288) (lf 16980549845)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (lf 12148170899) (lf 1712329) (lf 3277077)) (node (lf 3468267126628559306766) (lf 68723570745373) (lf 1769632) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (lf 105014031999119) (lf 106115557187765) (lf 6913040483)) (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 30239724216359) (lf 581699) (lf 13429720636300764741676)) (node (node (lf 46730922074117) (lf 109963242962996) (lf 46730922074117) (lf 46730922074117)) (lf 11611185293) (lf 745549) (lf 2023655)) (node (node (lf 6789122479188201341064) (lf 15301697636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32988906012708) (lf 14295916691) (lf 3293463))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (lf 10625612834976808796176) (lf 7084401006900703232156) (lf 9003074083391570215076)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 126455515504774) (lf 97926681079912863791333380) (lf 16040911023)) (node (node (lf 117108257235077) (lf 876598) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 1053962173398220994) (lf 68727732019293)) (node (lf 120407194837147) (lf 34638307581975) (lf 1761367) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3342715) (lf 9597689991) (lf 9597689991)) (lf 12953329821) (lf 11732412989545260630046) (lf 57731273498697)) (node (node (lf 2951695233922430500872) (lf 126454441230366) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8560118009301034123428) (lf 47833655336967) (lf 130857723298000)) (node (node (lf 30238247673863) (lf 14228676692) (lf 30238247673863) (lf 30238247673863)) (lf 35737416572945) (lf 5436465223) (lf 16510730430)) (node (lf 51131384602653) (lf 4228341811) (lf 14564368537) (lf 3277117))) (node (node (node (lf 22541666230281) (lf 126453501706256) (lf 22541666230281) (lf 22541666230281)) (lf 55528894341157) (lf 4362477601) (lf 15638241449)) (node (node (lf 10403111059) (lf 11274731560) (lf 10403111059) (lf 10403111059)) (lf 128655344124076) (lf 44535120453701) (lf 2023651)) (node (node (lf 711652314142883974) (lf 126457259802696) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953460881) (lf 1513254010252525640) (lf 3227913)) (node (lf 846764701413179532) (lf 35738222026781) (lf 68725718556749) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (lf 1318945) (lf 139100906021045) (lf 59930162520133)) (node (node (lf 7379454317793297612932) (lf 138548666662936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 56628540153895) (lf 1728707) (lf 15906676909)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 15906218125) (lf 876623) (lf 8389615707)) (node (node (lf 7969822190145161576584) (lf 15772467302) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 1744981) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 106113677910173) (lf 1564735) (lf 495453140528414790)) (node (node (lf 9961593105864873598982) (lf 138548935098396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26940786647049) (lf 117111478853765) (lf 16040911055)) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 7315529805) (lf 68726792364093)) (node (lf 120409073901723) (lf 34088551759894) (lf 5839044630) (lf 3195179))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 12953329809) (lf 12953575599) (lf 57731273269289)) (node (node (lf 7674638247921714299016) (lf 12080021539) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560118009301034107016) (lf 127007486189767) (lf 130857454665904)) (node (node (lf 47830836371475) (lf 15302418532) (lf 47830836371475) (lf 47830836371475)) (lf 11879702697) (lf 7449731143) (lf 3162371)) (node (lf 2213753419977885646860) (lf 8254873627) (lf 1794139) (lf 3211583))) (node (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88255274414894044026257412) (lf 106115691389105) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 109962437656616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315267629) (lf 468414498119122952) (lf 2056403)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 1712335) (lf 3260685)) (node (lf 17044242358287) (lf 35738221977645) (lf 105181121517887267174711324) (lf 3195211)))) (node (node (node (node (lf 106662426886276) (lf 3293535) (lf 106662426886276) (lf 106662426886276)) (lf 18144022437905) (lf 139101174472885) (lf 486445941139456036)) (node (node (lf 9887797121271134789636) (lf 98966515908636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 88858040197222780681601030) (lf 55530505183301) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 12885426230) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 1679555) (lf 2072827)) (node (lf 32437673631771) (lf 9002857885867424759972) (lf 5704810516) (lf 3195173))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 10805829785) (lf 35738356211743) (lf 495452590436827174)) (node (node (lf 96217938927759) (lf 10603642910) (lf 96217938927759) (lf 96217938927759)) (lf 468400752277356552) (lf 125908377182341) (lf 16040960209)) (node (node (lf 7822230218758660702340) (lf 125357211287616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715618958) (lf 7315628109) (lf 1139548161054703804)) (node (lf 981886983818403986) (lf 106115288604825) (lf 1108004270018969750) (lf 3326251))) (node (node (node (lf 13356032135) (lf 9664118800) (lf 13356032135) (lf 13356032135)) (lf 417827) (lf 864796144299262110) (lf 7047028777)) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (lf 483375) (lf 127007083520135) (lf 811059)) (node (node (lf 47832447049751) (lf 1925187) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 14027448519) (lf 3252619)) (node (lf 103914386186389) (lf 16845873339) (lf 8255168603) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 98966247473176) (lf 110511187370119) (lf 110511187370119)) (lf 125906229469349) (lf 106115557105825) (lf 1007723)) (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 4094009357) (lf 119310502125705) (lf 1728691)) (node (node (lf 13745371906056) (lf 15772319828) (lf 13745371906056) (lf 13745371906056)) (lf 3959840787) (lf 1712333) (lf 3178773)) (node (lf 52228882882575) (lf 33538661785629) (lf 14564335777) (lf 3342667)))) (node (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (lf 35736342732825) (lf 103915996946589) (lf 9003074085041039229124)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 96218610196615) (lf 55531042086981) (lf 1648378493627318350)) (node (node (lf 86321931657349) (lf 14227767350) (lf 86321931657349) (lf 86321931657349)) (lf 7449468967) (lf 1794255) (lf 2056379)) (node (lf 10404369013426366930962) (lf 9002857885867424645268) (lf 1098997070630109332) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 11732417495893935570990) (lf 9076870068535266164902)) (node (node (lf 927837190414786694) (lf 109961766567966) (lf 927837190414786694) (lf 927837190414786694)) (lf 128105521160357) (lf 1630279) (lf 16040730801)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622097) (lf 15906480325) (lf 16779231470)) (node (lf 51129237069845) (lf 1531963) (lf 119311441764505) (lf 3277107))) (node (node (node (lf 40134925950983) (lf 109960827043856) (lf 40134925950983) (lf 40134925950983)) (lf 55528357437477) (lf 35738356162593) (lf 15638257865)) (node (node (lf 3422740499) (lf 15435874339) (lf 3422740499) (lf 3422740499)) (lf 1532077) (lf 7896134315035445444742) (lf 2007267)) (node (node (lf 87421443301511) (lf 16913031292) (lf 87421443301511) (lf 87421443301511)) (lf 12953460909) (lf 1071971074416623758) (lf 3326211)) (node (lf 720662262378037388) (lf 16845856923) (lf 16846119067) (lf 3293509))) (node (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (lf 810742502202318980) (lf 869299194036617376) (lf 2056427)) (node (node (lf 15944596496389) (lf 12080037940) (lf 15944596496389) (lf 15944596496389)) (lf 12685025453) (lf 8560262142083443769480) (lf 16980549813)) (node (node (lf 101715631349911) (lf 14362173526) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 14027399313) (lf 3293461)) (node (lf 88521357615255) (lf 95507501207548606221221916) (lf 1704096) (lf 3293521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7a38ac6770e29 0xb9a1cac3950dc6 0x1cea4cbc44b089e 0xe2239dc73d0dba) (w 0x26661b6873d8212 0x266e20a83b30731 0x5d24cec7090b61 0x1b7c314499f8212)) (q (w 0xcd405f46238c46 0x18a60a58174817f 0x149c05380b5019d 0x1ba4377873e814f) (w 0x1a2c01984ba816b 0x1c6439a859b0b3e 0x6c2067c5850dfa 0x6e20e9c1d301ca))) (q (q (w 0x26860ef81e707aa 0x16762d286e10b39 0x1bf439a86ef0b3d 0x268e1b683aa8b4b) (w 0x1c5c39a49a582ae 0x1c242da49a78dfa 0xe7415e83989353 0x26ae0ab85ae857b)) (q (w 0x16ce2d986e90b6d 0x16de09884af0b41 0xfc44d6c1010711 0x1e9e41a87a6935f) (w 0x26c648a868b1219 0x26ce4bc868b12e1 0x232a4dac6e50e69 0x63a4dbc93f047a)))) (q (q (q (w 0xecc47449b9846e 0x113417349bb876a 0x181c31744498892 0x26f638b8738889b) (w 0x1fba4dfc1290b3d 0x15f42fc49c1907e 0x27162e388f09387 0x26f24e3c4171379)) (q (w 0x272e20b89c98dfe 0x273638b84210e71 0x25824e7c45505cd 0x258a4e8c5cb0b8e) (w 0x1d0a4e9c5c30b96 0x1a8c3a049d588a2 0x2766334861e93af 0x276e48b83b711cd))) (q (q (w 0xf3c0d049dd90f2 0xb5c0d043cf8bb2 0x21d41d8887a8bb3 0x172c49849df9376) (w 0x278e38b873693c3 0x22424dfc705137d 0x1e040ad49e5847e 0x279e1ab82e68f03)) (q (w 0x27a644d83b71129 0xea24f5c977132d 0x12024f6c321063a 0x8b410449ef86c6) (w 0x27c62be86028413 0xe2a4f9c5cb1141 0x1a2c39d49f586da 0x1d763ae878693ef))))) (q (q (q (q (w 0x26ec48083b711c9 0x1bfc37e89088f0f 0x1ed440c87f493f3 0xb9a4fdc2db0a26) (w 0xd8c23c49fd8d56 0x135626a801693ff 0x1a2c500c6ab0d91 0x1bfc20b87389407)) (q (w 0x8d4228847e940b 0xb6c3b087b6940f 0x28262c1859e8f6f 0x1862505c4510419) (w 0x1bfc39c4a0d8dae 0x55c4594a0f8846 0x1e0e41c87829423 0x239a509c6fd0b3d))) (q (q (w 0xb9a50ac8ff076a 0x1a4439d4a1785fa 0x286e38b8a0e9433 0x135250ec24d1201) (w 0x93449a44d5891a 0x2886340873a943f 0x1782511c2370bf9 0x1ed416d4a258e32)) (q (w 0x289e37e89bc8f6b 0x1b1a514c2370c01 0x6a42f04a2b8a7e 0xd6c368458d8b1a) (w 0x8f45054a2d8d26 0x22f645e80169417 0x1892042c0850311 0x27044174a2f895a)))) (q (q (q (w 0x1c5c39f49c18a26 0x28ce035884a9463 0x1ec451ac8390ea9 0x10841734a378012) (w 0x28d43f84a39881e 0x1fc251ac5130012 0x69c2f04a3b9072 0x28fe1f18398947b)) (q (w 0xb9a520c36d0751 0x1882521c411084a 0x1d843af4a4584ee 0x3be1be80ee8ebf) (w 0xac23b0c30505cd 0x12644984a4784c6 0xf8c23e4a49926e 0x155c34a85269497))) (q (q (w 0x293624686cf0d92 0x293e36783030d8d 0xb9a528c6c70d36 0x10642244a538e3e) (w 0x2956117848108fe 0x225a52bc4990b25 0x1d540044a598206 0x126445047558eae)) (q (w 0xc9c23e4757914e 0x14ec34d4a5b865a 0x13ba52ec6c90d9e 0x243252fc06d0caa) (w 0x2472530c9070932 0xb9a531c9230932 0x28dc16d4a658542 0x1ec63d882da946f)))))) (q (q (q (q (q (w 0x144a533c6d70751 0x101c17347f18fe2 0x107c20682e694d3 0x107e49e889b081b) (w 0xe62535c71d1479 0x4241c54a6d860a 0x29660848a5894df 0x214a538c36b0739)) (q (w 0x1882539c06d00d2 0x50c1d74a758d32 0x1d443a7800894ef 0x1d460a585ae8e9f) (w 0x29ba529c67f14a5 0x218a53cc25304ae 0x51c0bc4a7b80ce 0x29fe21b83ae94fb))) (q (q (w 0xeba540c7170e81 0x51445b4a83885e 0x2a1e25b8624950b 0x1672544c10502f5) (w 0x114c3a44a8b896e 0x2a3e0d381e0951b 0x16d2548c0f10b29 0xf7437c4a938b06)) (q (w 0x1c7c54643dd87be 0x2a5e0448190952b 0x226a54cc1390b5d 0x104c5344a9b87f6) (w 0x2a762ab85fa94d3 0x2a7e1c586d70c2d 0x2a86367853b0d91 0x11fc23d835114d1)))) (q (q (q (w 0x2a9608188989547 0x1cdc37882fd072d 0x17ac2ca43038606 0x65c0cc89fa954f) (w 0xd7c35a83108333 0x2aae2c485b09553 0xbf624082fd0729 0x2ab6036806710bd)) (q (w 0x2abe20b899514d1 0x1026204841905cd 0xe5a558ca490b2d 0x2ace16f837b0502) (w 0x11fa55ac2470901 0x15cc3014ab786a6 0x12041af84489573 0x15bc3004abb88f6))) (q (q (w 0x2afe395861a957b 0x2a4a560c1a507c1 0xa41ca4a938b76 0x19344b34ac3804e) (w 0x14c1524ac58cae 0x1a2c39b4ac7865a 0x2b2e26285ae9593 0x120450bc329142d)) (q (w 0xe7e1cc839f06f6 0x1d02566c24d08fd 0x1bd41cb4acf8dda 0x1bd41cd4ad18dbe) (w 0x14ec3014ad38dbe 0x19942be86ce95ab 0x1d7e3af800895af 0x18c256cc06b09e5))))) (q (q (q (q (w 0x29b41cd4adb8c0e 0x34005816c94db 0x2b76303863282db 0x294c3a04adf898a) (w 0x15f432f84fe95c3 0x5ac008816895c7 0x8f4224847e82d3 0x44005813482d7)) (q (w 0x2b961958a52826b 0x2b9e20d840b05cd 0x10b2574c10f154d 0x18e2575c2dd05c6) (w 0x135c5714aed8c16 0x1d0c3558a5289af 0x254c2934aef8e8e 0x19fc376871d0c82))) (q (q (w 0x10bc3a14af18e7e 0x2bce36a870d0756 0x129c2898a3b0fb5 0x273e4e78aee9477) (w 0x2a5638386a3152a 0x2bd646581571255 0x2bde209835f0901 0x2be639a86ed0c4d)) (q (w 0x294c17384530e85 0x1bc433c873695f7 0x105c23d8399073e 0x1d143728746873f) (w 0x231c0ab89248e8b 0x25b424c898a8e8f 0xb4183828095fb 0x2fe2ae80be860f)))) (q (q (q (w 0x137a270c48d09c1 0x122c25e44df891a 0x12e624584b8897b 0x138a25dc48b0975) (w 0x19e434d44e3891a 0x266e090899a8d37 0x1a1a344c6710d11 0x95414d46878ce2)) (q (w 0xa5e12a82968537 0xa6214ec2550539 0x95c1bc429984aa 0x129e24284a686f3) (w 0x9aa266c4870999 0x19cc350426b84a6 0x129624284a48d43 0x182234fc6730d3d))) (q (q (w 0x94c13646098cea 0x9be129826e84db 0x28ba4e6c6ff1399 0x1bec53a4a2f8e02) (w 0x2a1e3808a8694eb 0x29fa56fc64715bd 0x1bec57c4aff82ae 0xc0e210830295f3)) (q (w 0x245a210c2e11499 0x148c0674a4d8296 0x29e00980a6819f 0x22580c929132d) (w 0x1d4c004475b8eb6 0x263ac80088ea7 0xb6a3acc7ad05b5 0x1ecc16d47ad8f5e))))))) (q (q (q (q (q (q (w 0x1ebe3df837885b7 0xde23d9c7c106f1 0x1fb428943798f7a 0x1efe3f785128f7b) (w 0x144a3e0c7f30a25 0x1fdc28947ed8fea 0x1fbe41086088a27 0x18223f9c8250c11)) (q (w 0x208c30447f5903e 0x182640e86088fef 0x1c5240ec8430e29 0x211438a481f908e) (w 0x208e42087149043 0x1f3238ac83b0e29 0x20f43d047cd907a 0x1f8e41e87e28f43))) (q (q (w 0x1d62407c83d101d 0x20f41bc4759907a 0x1ef641e87bc86f3 0x1c52304c83d0c11) (w 0x20fc3bc4715907a 0x1e5e41f87968ef3 0x1d4a402c83f1009 0x20fc3d64753907e)) (q (w 0x1efe41f87be8f5b 0x1d9a3fac83f0fe9 0x20e43bd47679072 0x1e6641c87988ef7) (w 0x1f6a3d2c8390f49 0x20e43f347db9072 0x1fbe41c87ee8fcf 0x20ca3cdc8350f35)))) (q (q (q (w 0x20d43ee4825906a 0x1dbe41a876e8fbb 0x223f4c8350fd1 0x20d416d4009906a) (w 0x1f0641a87c085b7 0x1f7a3bfc8190efd 0x20643ff47df9032 0x202e40c880a8fff)) (q (w 0x1d6a40bc819102d 0x20643f6475b9032 0x1f563eb87d48fdb 0x1e7a3bac7d70ee9) (w 0x1f5c3c5479f8fae 0x1eae3eb87aa8f17 0x1f2a3b4c7d70ed1 0x1f5c3c947cb8fae))) (q (q (w 0x1f5e4ad80168f27 0x5a28ec51d002d 0x122c00b448f891e 0x206646a80168917) (w 0x5a419c959002d 0x123400b44838906 0x12462488016891b 0x5a28bc517002d)) (q (w 0x23b400b45238a46 0x20e64a78016906b 0x5a41dc943002d 0x24bc00b483d928e) (w 0x21064af8016907f 0x5a421c94b002d 0x254c00b48459236 0x21fe43f8016908f))))) (q (q (q (q (w 0x5a46ac905002d 0x227c00b485d90ba 0x5600a8526802f 0x149a007c00f0a4d) (w 0x9643f940138026 0x1fce12c87f68a4f 0x1fd2304c2590c11 0x9643f747f584b2)) (q (w 0xc0e37f83028fdf 0x29a067c519019d 0x98c54f40a78016 0x4c007848e8fef) (w 0x227e2c380b50d52 0x186a476c4371349 0x28341c3490584c6 0x1a4444f491b84c6))) (q (q (w 0x167c2d285850cf2 0x1dc26b489f8dfa 0xfc41f988ae89af 0x195c3298964925f) (w 0xdc41b78a369287 0x19942568500928f 0xeaa4a7c57d1297 0x109a4a9c43702ae)) (q (w 0x1cd4368871b06b6 0x199c37d868b0e76 0xdec347842a92b3 0x2b4c1ca839b0c42) (w 0x256e33382770e06 0x257e34685770d8d 0xe62506c30d0e71 0x1bc438f8a6d0856)))) (q (q (q (w 0x2c0e0878596953f 0x13fe2be866b09fd 0x19c4177853313f5 0x243a582c6170c32) (w 0x1b22583c907098a 0x115a584c6610d46 0x1c5c51887430666 0x17cc2f887ec9617)) (q (w 0x2c3e13a839a961b 0x2c464b8865112c1 0x17e254fc6dd153d 0x19444864b138ade) (w 0x19444b64b15920e 0xa845294b179316 0x2c243a0863b0d1e 0x199c30587070d46))) (q (q (w 0x1d1417f8ae49633 0x114423f847b0e86 0x124c2d14ae58e12 0x2c7601883969637) (w 0xb9c559cab306f6 0x120423d83030652 0xc1c0f34303873e 0x40c2cc4b1f872a)) (q (w 0xa2c1488a369643 0x2c9638b87429647 0xc0e20b86ff0605 0xe6401883090501) (w 0x1cec39c86f1072e 0xdec5598398964f 0xd741a882e69567 0xd7609e875486a3)))))) (q (q (q (q (q (w 0x66a594c28f0c61 0xa3c56d40dd81ba 0x2cae1b98a368337 0x2cb612a82530561) (w 0x2cbe38c85891479 0xd4642b892906a1 0x2262598c1030b29 0xeaa599c8570486)) (q (w 0x4f609e8b3586ea 0xac259bc0f10b2d 0x1c245924b39853a 0x110416b84449677) (w 0x111622888b68883 0x2cf607b813b02e9 0x1b6259fc14302e9 0x1c6c39c4b418c1e))) (q (q (w 0x2d162288b3a9687 0x12ea5a3c0090ef9 0x18ca5a4c53f006a 0x4c42414b4b851e) (w 0x5441f4b4d823a 0x13ca5a7c00f0026 0x2d4e0368b518932 0x11f25aac28d0759)) (q (w 0x51c1ae4b5788a2 0x90c117884e828f 0x2d660a183aa86bb 0x1f4a5adc7c307fd) (w 0x1f4e1e0844305b6 0x1e725aec42f08f9 0x16da5afc26f0eb6 0x12142c945b78e0a)))) (q (q (q (w 0x2d8e1de839496c3 0x2d5a5b2c693132d 0x209c3444b67845e 0xbbc2978b698f7a) (w 0x19c45b4452f8ce2 0x1ee25b5c2ef16d3 0x186a3dcc3490eb2 0x1ef43fc4b6d8042)) (q (w 0x2dc6177868896df 0x84252875f0fc1 0x121452f44a5890a 0x96c5384b73890e) (w 0x185a5bac6d914e3 0x1b5c3194b778cea 0x2dee5ab88b696f3 0xc541d74b7d882a))) (q (q (w 0xc5c1d44b7f862e 0x95412982b29703 0x2e1624f85929707 0x45211cc23916ad) (w 0x10c3194115968e 0xc6418a8ada968f 0x18c083817a970f 0x2e2e30386169713)) (q (w 0x22ba5c6c5530c5d 0x2d1a5c7c417082a 0x50c0bc4b478082 0x2e4e21783a89723) (w 0x110a5b2c67916c9 0x1a8c3674b958796 0x2e663038614972f 0x2db25cdc06d0565))))) (q (q (q (q (w 0x14dc30d4b6d84ca 0x3cc2f74b9d8a62 0x1f043aa880901ee 0x1bc439c45ef8fe2) (w 0x1bfc20b8b9f873a 0x2dc43db882c9743 0x272c49d4ba38ce2 0x16442524ba59326)) (q (w 0x2e9e29b8614894b 0x1d125cfc6ff173d 0x1c144bc4ba98d46 0x197c26986389757) (w 0x181c5a34bad8d46 0x2ec603684f0975f 0x2dda5d9c6850c35 0xd42454b778ce2))) (q (q (w 0x29f602d8a7c976b 0x20e25dbc01f0565 0x2ee600780150026 0x18fa5d5c6ff1755) (w 0x24fa5ddc7090d46 0xd4c1734bbd9436 0x2f0604a81d0977f 0x1d125a7c93d169d)) (q (w 0x14ac2c94bc38d56 0x2f1e1b38856978b 0x2f2633886750c29 0x28c25e5c1430759) (w 0xc244f14bcd8d52 0x2bbc1af847c979f 0xa925e8c451045e 0xd043da4bd38026)))) (q (q (q (w 0x4c4214bd58676 0x2f5e4c08015001e 0x1a8c2dc86f30c71 0x2b3a5ecc65f09a6) (w 0x2eec5ec8639158e 0x2b1e269870b0d46 0x2bba567c1bd0bb5 0x1b4c3984bbb932e)) (q (w 0xbbc17582ed0c2e 0xd4c4cb8ae097b3 0x12742774ae186be 0x2f6e3038618893b) (w 0x2b1a5eec28f0565 0x153c3194ac78cbe 0xa3c30386490336 0x197c3518aa097bf))) (q (q (w 0x2f8e38d873697c3 0x2cec518833315f5 0x1a9c31f4be5939a 0x28e4349873697cf) (w 0x4c5da4be985ce 0x2fb600784ba97d7 0x2fbe39f86ed0c71 0x2e7a5f8c45515dd)) (q (w 0x40c59f4bf38846 0x2efe1af8bbe97eb 0x2fde33d867f0e7d 0x1d125fcc9cd132d) (w 0x29a45fdc9970d62 0x12fc2dc4bfd8826 0x1202600c13917ff 0x4742464c0386ce)))))))) (q (q (q (q (q (q (q (w 0x18e419782a4980b 0x4742d04c078c7a 0x2c7658e83989813 0xd545298a8d05cd) (w 0x1aa45284a8d86c2 0x303634889a69817 0x303e35584550e81 0xe72546ca8d0d9d)) (q (w 0x50c4614c1186fa 0x30562618b8c9827 0x125e24b86830c29 0x1a0e0a184370755) (w 0xb2260bc53f0975 0xa4c1d44c19854e 0xa541d64c1b886a 0x152c2a3862e852b))) (q (q (w 0x121427589408a97 0xbd41354c1d890e 0x2eb63848bac983f 0x166253fc14314fd) (w 0x6e22ccc4a3020e 0x1e140ad4c2181ce 0x4940c84c238012 0x104c17e4c2580fe)) (q (w 0x1bfc1cf42fd932e 0x309e3a588fc873f 0x2b82614c68b0e69 0x13ba570c7070d46) (w 0x30b62628c2b8932 0x30be2e181610b69 0x123a618c6810c29 0x265c23d4c3380ee)))) (q (q (q (w 0x55c2d64c3595ee 0x23bc32588f6986f 0x62c02481909873 0x30f656986249877) (w 0x30fe3a787d9094d 0x1882620c23f08f5 0x1882621c68f04f6 0x12645904c458c16)) (q (w 0x4fc0a4875e9643 0x166a623c5130b5a 0x160c2cd4c498926 0x1d1419584089897) (w 0x2954117845108f6 0x31364e588fc94ab 0x313e2e284ad0b35 0x1b42504c5bb1411))) (q (q (w 0xa4c5954c518afa 0x2cae1d783ab027a 0x27c2629c56b0bf1 0x17442ca4c558b82) (w 0x95412b83a898af 0x316e034885a98b3 0x121c2b0858109da 0x316c0bc4c5d890a)) (q (w 0x317e107824518b7 0x285a630c3b113dd 0x318e240847b07b6 0x31962cd80330b3d) (w 0xe541cc837d1769 0x319e0808174976b 0x832634c4870ea1 0x165a635c745066a))))) (q (q (q (q (w 0x160405f4c6d890a 0x22ec50584510e8a 0x121c2d789ab0272 0x17f42e189490bfe) (w 0x26fa637c919049a 0x1c245dd4c718b8e 0x120c09581e7013a 0x255c0d48415048e)) (q (w 0x22ec1088b3e813b 0x40c384874308a2 0x177c04e889d0257 0x252204ecc691292) (w 0x31ce2dd81a98ea2 0x25145a687050b3e 0x2762ee8487013a 0x8f463ac0e702cd))) (q (q (w 0x17742dd85fd1352 0x31bc43e84870352 0x4242cb4c779232 0x121463b894518f3) (w 0x31bc43e809d1206 0x17042fc409d9232 0x121463c4c6f8afa 0x31ee0a188ba98ef)) (q (w 0x254463ec6450c29 0x1214355873f0e0e 0xb9c63fc94d0912 0xf5418686810d16) (w 0x177c4ab87390e6a 0x17fa641c95d1903 0x170c2da4c858b02 0x254c1d589490272)))) (q (q (q (w 0x24b42ee88bb086e 0x246463b887d06da 0x69c581889c990f 0x2502643c485190e) (w 0x321c4814c898afa 0x1b6c37e86ff128a 0x320e04e895d1906 0x320a645c4871355)) (q (w 0x27604e892d0e96 0x2fa24ebc70713ad 0x320e38b89571786 0x1c1c35784cf0c71) (w 0x323e3298618991b 0x32461da82770729 0x1c1c649c6a30e7d 0x325e3a5895c992b))) (q (q (w 0x6cc007809f1341 0x39c54e89570906 0x30bc2e189a90b62 0x39c4d4409f8e12) (w 0x30bc04f82410366 0x6ca04fc7090b86 0x26862fe8241046e 0x27e2e1809f0b16)) (q (w 0x170c04f80e51341 0x240c4e4895c813f 0xf5421b89a50e96 0x90411b81b51176) (w 0x3a04fc09f1292 0x255c2ff85770ade 0x2464496809f01cb 0x15bc00a4a9d813a)))))) (q (q (q (q (q (w 0x120c4ab85ff0aee 0x274496809f153a 0x1aa43a2409f9232 0x540078482953b) (w 0x2b2637d8ac8985f 0xe5264cc3b308f5 0x43c1c44c6398c6 0xf5420a81b69937)) (q (w 0x327e64788ea993b 0x13ba650c26317b5 0x328e24284870cae 0x301a652c94100d6) (w 0x253438584d30c16 0x1934329894112a2 0x329e47586430cae 0x1cea654c30904fd))) (q (q (w 0x9242ff4cab883a 0x13bc2b0806b10b6 0x1214243865709d6 0x32b42e58940995b) (w 0x32be2b085fe995b 0x4e40c3805909da 0x121c4a485af049a 0x172c2e18941090a)) (q (w 0x12144a2859701e2 0x13b665688eb076e 0x22ec658c363140d 0x13b42df89491916) (w 0x13b665688eb076e 0x2d2e24484871695 0x934656c4ed0bf9 0x17f204fc09f1232)))) (q (q (q (w 0x32d61268cb38b8e 0x29a40da834b02d5 0x318c1ea84150826 0xec41ca4cb792ae) (w 0x9d464f4cb984ee 0x12b42d04c9f8906 0x32f632d8c069977 0x1c2c1ee8bfb05cd)) (q (w 0x329c5a589510c16 0xf76475891912ae 0x2fee2be8ae1172d 0x120c07683dd0351) (w 0x1c0c13e827b04ee 0x246404f887d090e 0x91c1ea81b487bb 0xec465b8399047a))) (q (q (w 0x12242428c8e994f 0x32fe0818174991f 0x91c45d8bf51139 0x251465b820f047a) (w 0x23ac1d88ca70e0a 0x327c4a680eb191e 0x121412d83dd129a 0x27404f887d0912)) (q (w 0x19ac16340eb9232 0x23ac14283630762 0x121c3228b4b15ba 0x2b744a843dd929a) (w 0xb3c1628661050a 0x23ac02c83630762 0x121c3288b7309de 0x2fea5b9c94d090a))))) (q (q (q (q (w 0x25041ee89510cbe 0x29a21eec95716e6 0xe6c1ce846b1786 0x32745b3446b92ae) (w 0xdf40db81b9177e 0xf74381846b06f6 0x27c43e895701d6 0x2512075c919013a)) (q (w 0x3ac0788b4d0b2e 0xf6c3a140eb890a 0x11ae2438c7287bb 0x1cda5a6c3fb0711) (w 0x2d9e37d87170836 0x3b42dc8c5509c1 0x6d40dc8c21048e 0x1cfc22886a90d46))) (q (q (w 0x1b62076c7090e86 0xb7c0768b738e1a 0x12244ab87091776 0x3ac481891906da) (w 0x1a645b340eb813a 0x121c07581a881db 0x3ae48c809f10fa 0x24b234ccc5d1911)) (q (w 0x26f25b3c0eb192e 0x320a0dac1b507aa 0x6d40d68be908aa 0x286c37f89570e2e) (w 0x22ea0d6cb67013a 0x6d61b681a30d06 0xdb40da89af1139 0x27c43e81ad1206)))) (q (q (q (w 0x3ae075892d1232 0x6e40db823101c9 0x121c0d48b3b07b6 0x246404f887d013a) (w 0x276075848316ce 0x62204fc48916e5 0x9608f81e7004a 0x16ba072c717181d)) (q (w 0x8cc04240eb890e 0x47e0818628810b 0x26720d6c36d16b1 0x193c5a541b589b2) (w 0x26be4ab89ce8467 0x11fa1eec3df07b9 0x91c2ff43df885e 0x1d0c22881b8939f))) (q (q (w 0x2d2e1ee86ef0b12 0x1562d880550b69 0x18925b3c3f31331 0x1a4425d4b738972) (w 0x1a40bc4be98d16 0x2fee3808cba97eb 0x308638d85df036d 0x240a62ec56d0a01)) (q (w 0xafc1ce4c8398ee 0x1a2c63f42bf8732 0x32040db4c7f8d02 0x1bf4610873907aa) (w 0x30a2640c09d0022 0x11541064c898df6 0x6c405c823702be 0x444ab83d51472))))))) (q (q (q (q (q (q (w 0x22744a2810f1206 0x43c48186ff0e72 0x31a443e80111842 0x25142cb8945113a) (w 0x246404e84851902 0x1adc212873a8173 0x1cfc2ff81b9135e 0x1bfc4818c8707ba)) (q (w 0x27400886db0dba 0x109622c80b90482 0x26f439a8c7f1485 0x2e44ab84250e2e) (w 0x1094656892c884b 0x109605c82411232 0x9042128cb31289 0x31a443e40b98172))) (q (q (w 0x251205cc9190172 0x1ce448186fd18ee 0x26be1ed8b3a884b 0x26a20dbc011036e) (w 0x5940db8c218bba 0x6de00889af0362 0x31dc481870917c9 0x6c40db85bb128a)) (q (w 0x21f40088957135e 0x1c5c5078c82836f 0x21f42dd8945135f 0x27405c8949036e) (w 0x1b94377805497cb 0x283c0ea84248dcb 0x21f45f286e50bfa 0x27405c8949036e)))) (q (q (q (w 0x170c00889a0836f 0x1b9612685fc884b 0x170c0b18c210849 0x27405c8949036e) (w 0x6de1b686d88173 0x325a212c36d0711 0x328c47549a18172 0x22725f2c05900ea)) (q (w 0xdb41c4812307f6 0xecc2cb8903128a 0x12140c4818f01e2 0x58c07589489843) (w 0x13b46104c7f8272 0x2f965f2824d18fe 0x1b925a6c36d1699 0x2f944a08c218b96))) (q (q (w 0x31fe12385fc97cb 0x11f2640c23d0bf9 0x93c62d4c838d7e 0x250444e82110bfa) (w 0x22ec0a18c7f1176 0x2f9443e89c31902 0x2e44ae89a1125a 0x17fa62dc919013a)) (q (w 0x1a66123887d0d32 0x2522640c57d0bfd 0x1732634c5c118d2 0x21f463489450256) (w 0x22740d985df18e6 0x4ae43e84870d32 0x282c5a580510b71 0x11ac2e681650e12))))) (q (q (q (q (w 0x25745f2812b10fa 0x17040d440518022 0x2f9443e8c5b00a2 0x2e44ae89a1125a) (w 0x14648c8487013a 0x276123841503c1 0x2e61188c7b18bd 0x25143a589af12b9)) (q (w 0x165a095c91908d6 0x227423589450206 0x4ae48c84850256 0x40c481809d1139) (w 0x12142cb8c7701e2 0x2464028846b128a 0x17fa095c12b125a 0x307445d8561046e))) (q (q (w 0x170c4a484871356 0x2464095887d0b96 0x6a613b839a82cb 0x49401781df12b5) (w 0x188429f868b0972 0x6ce38182770c4a 0x1bec345809f0e69 0x19444a68c9706da)) (q (w 0x2504276892d02ca 0x2464095887d0b96 0x240c1da81b2813f 0x13b42e38051013e) (w 0x195c47586431232 0x253432589510c16 0x172c4a081650ca2 0x256204fc12b10fa)))) (q (q (q (w 0x257437d868b148a 0x27c2fb82410e96 0x253447589510c16 0x190c32886570c96) (w 0x2504276892d02ca 0x2464095887d0b96 0xb2c02b84fe813f 0x4a40c084830972)) (q (w 0x1a2c4ad8117024a 0x9dc31086250a7e 0x9341208703076a 0x5963a5892c8257) (w 0xcac36341b3849a 0x27dc3458a3918a2 0x255c2be81b312ba 0x23ac125885b194a))) (q (q (w 0x4ae04f812b08d7 0x123a276c06d1945 0xa427c8587009a 0x253c2568c4f145e) (w 0xa627689410afa 0x40c276c06702f5 0x8c411d889d10b6 0x1c5c61445df841e)) (q (w 0x24b43a5895d0d33 0x5d4081889d048e 0x25142ef88bb0286 0x592014c20f0052) (w 0x5d4081889d048e 0x177e48c820f0286 0x22ec0b2c23d02c9 0x12c04545df8bbe)))))) (q (q (q (q (q (w 0x93c1d882cf058e 0x2a1c3a5892d06c6 0x25742ef8945145e 0x23ac13b86210d16) (w 0x27c095887d0052 0x1672014c7031232 0x17f2095c129095a 0x270a014c09f0052)) (q (w 0x2cdc1cd45df813e 0x17f423583b504ee 0x27c24289bf128a 0xa437986f50e06) (w 0x165c081889c88d7 0x250205cc4850172 0x21f42fe80b91386 0x2e648c809f08d6))) (q (q (w 0x25740b28b3f1175 0x166c078861d0e6a 0x83c05c89450b3e 0x1bcc235887d0bfa) (w 0x27c48c80290dda 0x92c30140298e06 0x1ac2b0887d10b6 0x25046518c1d00da)) (q (w 0x250411988ea8173 0x1964332866712a2 0x167a014c9190052 0x6cc43e41658b0e) (w 0x20b42b4868900d2 0x142c3ce879f0ffe 0x2e413541b38a0a 0xbd42b086030366)))) (q (q (q (w 0x186430a8c1d09de 0x25342ef89410ca2 0x121400284870052 0xa61bf809f0912) (w 0x2f8a05cc013185d 0x265c23f41b38d16 0x255c05c423395ee 0x11ae2c38bfa8173)) (q (w 0x14161d9824d073d 0x2274285c2410bf9 0x31b4084810f10fa 0x25140148903013e) (w 0x177e38e85e08053 0xa4028861d8b0a 0x1462bb85f88053 0x27c0148b130172))) (q (q (w 0x27e2ac87448053 0x1cd205cc4cf09f1 0x93430044cf8dde 0x21f62c4805490b7) (w 0x15ec04dc09b01a9 0x1c5c2118ac89177 0x25062b686ce9233 0x19b24a6c6ad0d91)) (q (w 0x13842d8494f8552 0x25661b68c9a92a3 0x268611f812103c1 0x31f2095c5c90255) (w 0x312a4d7c489090a 0x16242da49bf895a 0x29162c589a8945f 0x1bcc3128ca90c3d))))) (q (q (q (q (w 0x15f42804b378dc2 0x46608c846a9697 0x1a82235c6fb0d31 0x1bf42cd4699863e) (w 0xac019818c97c7 0x9dc08b839a97cb 0x2240c74bfb8e06 0x1a3c1ad8c50983b)) (q (w 0x14542b78c0a9853 0x3c00a883c9817 0x28da617c9770026 0x306c1d6843101ae) (w 0xdec1cb4c1b8752 0xd2c4f34c4b84ee 0xa841a782cc93cf 0x317e383863898b7))) (q (q (w 0x14de29b85d10a25 0x31a635187070c7d 0x42444d8a0f1201 0xd413f4c6d8206) (w 0x31de211889a98e7 0xe4c16783270595 0xc7c14b4c7b9472 0x2d5a14bc62f0c66)) (q (w 0x4443af431f847a 0x5443f4c7d81fa 0x321e446800f0026 0x1d0a512c5891449) (w 0x4a647c6ef0dd2 0x16b264bc56b0ae6 0xf4c1734c9d8296 0x1ce439a830d193f)))) (q (q (q (w 0x32961088c669947 0x26fa4a3c9470711 0x1c2455549bf8e02 0xdc40118c22994f) (w 0x16441c4838d06da 0x5645aa826c9847 0x1ed43d8875b0f32 0xeb402285ae9953)) (q (w 0x151c2664cad82b2 0x32ee1be8818996f 0x18ca660c7ed1041 0x330e12c8255098a) (w 0x2e6e12982551735 0x2c3e3828131161d 0x94c662c4990c31 0x49440c4cc784b2))) (q (q (w 0x1d2c4714819822e 0x160412580d29993 0x9dc3458c449997 0x194432588dd11be) (w 0x2cea622c6430dfe 0x333e62c8ccd885e 0x1bdc1cd4cd191a2 0x55c4dc88b099a7)) (q (w 0x9541d64cd58272 0x330c46f4cd784ae 0x190c335866111ae 0x336e02c8b8299b3) (w 0x33764668cd719aa 0x334446d864319b2 0x337446d4cd991a2 0x62a66ec8d119a2))))))))) (q (q (q (q (q (q (q (q (w 0x22c403a82371032 0x234409c815719aa 0x335466b88d099ab 0x334666888db19ba) (w 0x140451c88191769 0x15f40448c5b09ae 0x194432288d711be 0x334466c86ff11c2)) (q (w 0x2b440448c7a99ab 0x311431088d715a6 0x9dc37f88e10d16 0x334466c8cd511ba) (w 0x1a9c51c8bb498f7 0x1a2c36388190c3e 0x23742be860b09ae 0x193432988d711be))) (q (q (w 0x334463d88cd0cae 0x135e37f88e119b2 0x92c5dac5810c01 0x2cb41a3885118f7) (w 0x1a9c0d982e699a3 0x1884363838f04f6 0x23742be860b0d16 0x193432988d711be)) (q (w 0x234c66886430cae 0x135c1da83b3119a 0x237a1c7c6ff11c2 0x1c34661842f13ae) (w 0x195c26bc6d918b2 0x96412b83b5119a 0x236c46885cb11ae 0x332a661c38f0b86)))) (q (q (q (w 0x61c42888190162 0x2cb402c806b0672 0x55c45882371706 0x234432b8cd70272) (w 0x96412b84d69033 0x234440c88cd188a 0x170c46d85cb11ae 0x236a1c7ccc3071e)) (q (w 0x95466783ad0296 0x23441c7887304ae 0x1a8c3838a80871f 0x20660a58cd689af) (w 0x12ea622ccc711b1 0x1a743a24cc38016 0x333e29f84b89997 0x334612c82570db1))) (q (q (w 0x1a743778bff0c6d 0x96412a87450e86 0xe3c66446378e12 0x61c124885097ff) (w 0x2e0c09c805900d6 0xecc12b8255075a 0x9264688bff11a6 0x23845fe824d1869)) (q (w 0x21465ff88d30766 0x2ff65348c4b05cd 0xb1c31082a10d1e 0x1c0c30583b104ee) (w 0x195c46e88cd06c6 0x234c47086430ca2 0xa845fe4cc997fe 0x23841b1868f058e))))) (q (q (q (q (w 0x18845ff88d30762 0x1974305870304ee 0x21cc5cd88cd17fb 0x32ea66accc910a2) (w 0xa8453483971586 0x238416382cf0546 0x32ee5ff88d30762 0x33665ff847911a5)) (q (w 0xcdc02680b70115 0xa843538c5b0c7e 0x32ec13a8cd914d2 0x236438283630cc2) (w 0xec466a88dd198e 0x31645cd842f119a 0x332466b81431162 0x2ffc46988e109ca))) (q (q (w 0x234442888730e16 0x18fe1508be6816f 0x2972428c1390b71 0x1a8c31c8ad104e2) (w 0xd8c5fe863f14d2 0x134c385838f11c2 0x198c5ff88d30762 0x235a331c0b711ae)) (q (w 0x2b8a5cdc0b7175a 0x237432985c119b6 0x198c4668b9b0c16 0x2de05b88d709a6) (w 0x2362331c81911a1 0x61c2e480f1154e 0x2e0c11a8059031e 0x335c09c81571162)))) (q (q (q (w 0xecc1c788e311a2 0x2ffc469866310e6 0x206605b88db119a 0x235c12481291889) (w 0x21cc4cd88931032 0x234c46686530cc6 0x1b7c05b88db17fe 0x206630588dd0dea)) (q (w 0x32ec13886a314b9 0x182c40c83630cc2 0x234c1c788e10dbe 0x8d41ef481997fe) (w 0x21cc0ab88b118b2 0xec41b1866319ae 0x236c5ff88d311a2 0x2a9c44943df816e))) (q (q (w 0x3c4094812111b2 0x198c439824915c7 0x236c1c788e31992 0x2b8c4714249816e) (w 0x1c1c603438f871e 0x62c0c384f700ee 0x21cc11a83b3071e 0x4e40ab814b1162)) (q (w 0x234412b8255075a 0x2dc46d8bff11a6 0x92446b865f1032 0x312a05bc3df119a) (w 0x9261d88703080e 0x31621c7c21d02f5 0x4e431b43df885e 0x95462c83ad085e)))))) (q (q (q (q (q (w 0x237c33188db04ae 0x2ada05bc8d1016e 0x30d457b8a69132e 0xecc470824d09ef) (w 0x2ffc46980b710e6 0x18de4e086a0816f 0xe1a331c6a91281 0x233c12982570e4a)) (q (w 0x28a240cccd1016e 0x233a458c5cb0afa 0x237246bc0b714f2 0x234246dc6531912) (w 0x224c11f847d07be 0xf8c231810f11a6 0x2cb41c3838b0672 0x2064471825311b6))) (q (q (w 0x96412b86d90e1a 0x235c43980b7119e 0x234422e8a4084b3 0x233c12a83b711a6) (w 0x31044694255816e 0xf7e1f1842f08ba 0x9541ef8c5911a1 0xe1c1c5810f1126)) (q (w 0x2dc467825304ae 0xf7e2e589f084ab 0x21cc12c82551199 0xf8c510425591ae) (w 0x21ce2e58a9684b3 0x2b9a449c6ef0b45 0x2240c448cd8d56 0x234e2e2860291a3)))) (q (q (q (w 0xf8c39c48d78afa 0x94c12b8717070e 0x238c12a88d90dfa 0x2de05b88cf1032) (w 0x12e2129c42f09ad 0x1a4c39d4255806a 0x1a442bb86d084af 0x233e20e8a189033)) (q (w 0x1fca46cc6a309c1 0x12243f747f38912 0x149e24485268fdf 0x1fd2304c4890c11) (w 0x16f44df44898912 0x4662e481188b7b 0x2eba3fac64515b9 0xd9c11c48db8c8a))) (q (q (w 0x23763808c4e8473 0x26820d9c6fb0365 0x19c429b48df882a 0x23863818c4a8a6f) (w 0x18fa471c3b517f5 0x1c5c54f463f8cc2 0x26863228b8a9283 0x2d4a4dfc5211815)) (q (w 0x1bfc59346558caa 0x238e1be88e29383 0x2e120cdc6490335 0x14b45e249f18bce) (w 0x193432989849443 0x2a5e00a8bea94f3 0x220254fcac51871 0x1cfa519caad1466))))) (q (q (q (q (w 0x2ade36e86db0d5e 0xf0406b8b47146d 0xac41c58387062e 0xa3c1b68a41075a) (w 0xbb41c34a37816e 0xa3c1b68a370562 0x28dc00c838a946f 0xacc51bc02906da)) (q (w 0x66c3398a3695bb 0x181c14786490566 0x2b8e41886a0946f 0x30fa593c2690715) (w 0x1c645074b2d816e 0x14fe29f873a96a7 0x16ba5c1c56109e1 0x17325c2c4c5027e))) (q (q (w 0x2e2e2fe85ff0afa 0x2e6e1e083c30751 0xc5c533ca670c61 0x13143174baf8632) (w 0x5da5f3c607178b 0x26245dc4beb8296 0xc346518aee9773 0x26f439a8a310d56)) (q (w 0x17e25fdc7171312 0xe2a5fec57d0b8a 0x132451a4bff8dae 0x2dc2d685ab027e) (w 0x301e40885f4946b 0x4c46024c0b8f7e 0x1c242c485b8980b 0x30e62f18592986b)))) (q (q (q (w 0x1d7c5968c3f8a26 0xdd41d64c41816e 0x1ddc0894c4582a2 0x13c2625c0b70e9e) (w 0x313e26085ab0a92 0x15a262cc2eb04dd 0x3dc5af4c5b8686 0x5dc17581070212)) (q (w 0x2dc03682b50566 0x32ee25d85a296bf 0x312a3a4c6b10e91 0x331e0a5815102b2) (w 0x17fa664c7090b71 0x16ec5f14cd18aee 0x335e08487f699ab 0x784198830b193d))) (q (q (w 0x826105820903be 0xc2e024804d0b65 0x2aae38584d31555 0x327e0a285f10b59) (w 0x1d7c66cc7eb0999 0x5e40ba803d020e 0x165a66dc0b7167a 0x1efc3a981070942)) (q (w 0x4f402284cd0fca 0x1d4466d81ed075e 0x2dc0a285ad0be2 0x1cf61b7873c8943) (w 0x336e0a2821902f1 0x2c8a0ccc0b70331 0x2dc5824b23816e 0x1d3e05b874e960b))))))) (q (q (q (q (q (q (w 0x1d4a004c0b70011 0x2dc3af4753816e 0x1d5605b87548ebf 0x1ed23adc0b70eb5) (w 0x2dc3db47b5816e 0x1ec605b87b08f6f 0x1eb23acc0b70eb1 0x2dc16d47ad816e)) (q (w 0x27ee05b89fa85b7 0x1ee25eac0b717a9 0x2dc25247b9816e 0x17be05b85ee894b) (w 0x2e8a08ac0b70229 0x2dc3e94ba3816e 0x51e05b81468fa7 0x311a595c0b71655))) (q (q (w 0x2dc60d4c47816e 0x308e05b8c229837 0x31f24a3c0b7128d 0x2dc6544c7d816e) (w 0x32a63d48298816f 0x337649186451249 0x144a66fc0ad03f9 0x14cc3444ce198fa)) (q (w 0x98c3038ca10c2e 0xb40dc81e49943 0x1d8a016c00d0062 0x1d6c3ce4ce38e9e) (w 0x174c6604ce584da 0x144a660c6d90b2a 0x102455a4ce78ebe 0x21d44ef89fe956b)))) (q (q (q (w 0x332c0cd4ce988b2 0x135c674888910f2 0x221c20b888d17f2 0x33a620b87171592) (w 0x33ae1d686d70c61 0x1c245184ced851e 0x21e44d2887099df 0xe2a678c42f08a2)) (q (w 0x23345404cf384c6 0x33d608088a2919b 0xc340f34cf78212 0xc2c0c44cf9861e) (w 0x7c672430b82c6 0x236267dc3870712 0xecc61248d98aae 0x131c63e8526984b))) (q (q (w 0x1d4c3c04cfd898a 0x33fe0a281748f03 0x340616e82e3084d 0x1c2c15184dd0c79) (w 0x137606b8c4a8547 0x339a64dc3f11935 0x164c08680fb092a 0x340e26384c1154e)) (q (w 0x34161b6814b0755 0x1b1a683c36311f5 0x342633c867b0afa 0x146c30f82550c41) (w 0x2fda12ac67d0cf2 0x196431d467d8e0e 0x1fc43f384cc97ef 0x1b6c3758b1c9a17))))) (q (q (q (q (w 0x2c7633d867f0e7e 0x19e433f86ff0e6d 0x25dc55388ac8e6f 0x343607881290242) (w 0x2324687c4c51355 0x24a42e5845112d6 0x170c4c0867d131e 0x64415d82809a23)) (q (w 0x2c741708d0d072a 0x11b46888737132a 0x1f5a15dc46f08e6 0x30ec0c5839901d2) (w 0x2c7415d87031a1a 0x11b46888737132a 0xad2074c46f08e6 0xa3c1d442bb851e))) (q (q (w 0x10bc494846d86da 0x244c33e898f1a0e 0x19e439d40e981d2 0x11ce1478a7688df) (w 0x114446489291a0e 0x14940748c87085e 0x19f44c7851b0a42 0x146e10b817881d3)) (q (w 0x3a4290c67b0e89 0x2654557873681d3 0x1c1c3a0452585ca 0x1f5e3af8cd88e6f) (w 0x29de3108c730c3d 0xe7258ec74b1329 0x15246734c3b87c6 0x13ac06b852d0ba2)))) (q (q (q (w 0x165c2c985ab0b5e 0x33664ab866f0932 0x19e433f86fd0e69 0x33562c18cd49a0f) (w 0x343637e858318c9 0x34463fa85a9075d 0x344e17882f90c2d 0x19ec33f87090e7d)) (q (w 0x262436d82549a2b 0x19ec27584991462 0x1584683897712d6 0x342433d86790d8e) (w 0x192c68a8981098a 0x1d2c4ca8d0912d6 0x19f44c780e9127a 0x1f413a82ca84ab))) (q (q (w 0x254602a89509a0f 0x16ba671cce300dd 0x952684c4cb02b2 0x10bc3a24d178cce) (w 0xea268dc67b1a33 0x263c494828f16f2 0x26042628d1b0cfa 0x25ac33e898f1a2a)) (q (w 0x190c68b88fb0cca 0x269c58e4b7984aa 0x345e074893d0cf2 0x34761478d111939) (w 0x260433e898f1252 0x31ea68fcd1b1a2a 0x19b468f888d0b96 0xb9417088fb06d2)))))) (q (q (q (q (q (w 0x3a64c480e90cfa 0x104277806119b1 0x131456f84991596 0x19ac1b2896b10d6) (w 0x190c0748d1712ee 0x263c68a898104aa 0x1865bc89890cfa 0x3a636d86eb072d)) (q (w 0x138212ac06d056d 0x1d6c3d442e180ae 0x96c1c64297852e 0x19e433f873485cb) (w 0x19f6131838686d3 0xa3410880210229 0x5e40bb865509e6 0x50c09e81ad075e))) (q (q (w 0x114403689291192 0x23ec4c4896b085e 0x2c2432c865f0e6e 0x1b2432189570cfe) (w 0x19e433d86cd0ac2 0x12642cb411580c2 0x13c256fc1090cff 0x21ac2628b7980d2)) (q (w 0x158468a85811302 0x4544c7866b12d6 0x19ec36686c90c86 0x232266cc0610cf2) (w 0x1484217845108e6 0x263c4948cd911f6 0x10bc6824115822a 0x223408a893c99b3)))) (q (q (q (w 0x186460f8614822b 0x345e1b78386983f 0x30e268fc79d04d5 0x2c8c3194c398932) (w 0x97c1a082b69a43 0x2dbe5b785689a47 0x349609f80f702ed 0x349e13284a30c31)) (q (w 0xa4614884cb0fe9 0x34a6111858110d5 0x11a2695c74b0229 0x346c2378d2d87c6) (w 0x26542c0886b068e 0x45469488fb1a56 0x18433c867b0d9a 0x33544c04115911a))) (q (q (w 0x124c24c84c512ee 0x21ac03484f309e2 0x263c4c485610b02 0x19ac330866712d6) (w 0x45436486cd0c86 0x19e433d8d2b132a 0x13ca08ac88d00c2 0xa343aa446f80da)) (q (w 0x5243af46798f62 0xf43a8486b827e 0x23ee022875e911b 0xe520cec3c90339) (w 0x4b4545498987c6 0x2c7437f8368825b 0x340c2d7498f927a 0x255c33785ad0be2))))) (q (q (q (q (w 0x171c4b589770bd6 0x23240ab85250b96 0x10544568929140e 0x93403083b30902) (w 0x1b9408a4061822a 0xda2030c98f00c2 0x2c7433d8a310db6 0x26944644115927a)) (q (w 0x24a4290842f08a2 0x1860308913022a 0x260208ac5810d99 0x18c2030c0611a2a) (w 0x1ac27843698da6 0xc6c19186308a43 0x98c3038adc8a4b 0x16c0a481768cdf))) (q (q (w 0x22b602282b48cf7 0x1fac464c4cd007a 0x16c0b9875f0b5e 0x16ac02184dc9227) (w 0x33fa494c0290b5a 0x15342d7493d8432 0xad4146875292af 0x153446489130fca)) (q (w 0x1d4408380f70b5a 0x164a489c0290296 0x132c2d7496b965a 0x164a4bbc86b0ebe) (w 0x1f8428984a70ba2 0x22a450d89909303 0xf361e685da931f 0x1c4c30a86d9094a)))) (q (q (q (w 0x20b43038a350d12 0x129607b810712ee 0x265624f8ba70b25 0x348c15a84a51645) (w 0x3dc08385ad02e6 0x2a2e3a5892a894b 0xf0c234820f0bfd 0x16ba1e3c7b3078e)) (q (w 0x1fc423484c902e2 0x175c41183cb078a 0x1b642be83c69047 0x13942528823078f) (w 0x1d6c303899506fe 0x263c14881070eaa 0x208e07b81030e96 0x19dc16c87af0db1))) (q (q (w 0xdfc004882305b3 0xa4430380f7020e 0x208e081874b131e 0x2b6c3fa854f0d41) (w 0x20dc5b889a10556 0x1cea56ecb87105a 0x22744ae86810846 0x25dc56e489d935e)) (q (w 0x41c081889d135f 0x2c76303899501ee 0x2dc63f084a7187d 0x26f25d3c6a10c61) (w 0x174c1e34c3f8846 0x25dc3ad880d0bda 0x200a1e3c60706fe 0x15342f685f5101e)))))))) (q (q (q (q (q (q (q (w 0x4fc2d685af18ae 0x14c4242893d078e 0xf1e2cb84a30b2a 0x2b6a407c5d30db1) (w 0x33fe3398b77055a 0x2e321e3c291078d 0x144c5c6ca350992 0x4fc435800905b2)) (q (w 0xf1c10f85e502ea 0xdfc30382910e96 0x128c2ca8531090a 0x8c45c543c78b2e) (w 0x321268dc58f1a2b 0x19c4338d298476 0x346c454821f02f6 0x15345b589a09a37))) (q (q (w 0x16b42d782af18ae 0x12144d7813f1a4a 0x165c25185950a62 0xb645c687f0935f) (w 0x1b625b5c0090eaa 0x2684582872706ee 0x16b42d782af0a9a 0x178c5b5813f1a4a)) (q (w 0x12143038291135e 0x165c25185950a62 0x20242f643778676 0x169c68d47278f82) (w 0xf1c49e88c702de 0x231c11d8b8a878f 0xf1c1a3837710ce 0xdfc0b785a70b1e)))) (q (q (q (w 0x20342f64377927a 0x16bc2d5886b18ae 0x16542cb8531090a 0x26be2be84fa878f) (w 0x2c1635187071461 0x8ec45b4b8d90da 0x163c5c6cb8b171a 0x87c0bd80670b4e)) (q (w 0x5bc4d784bf078e 0x197c2cb8493127a 0x34ae28685ec9a37 0x1fac40683c71192) (w 0x5dc0bd886b043e 0x14c42428d1b00b2 0x1d2c31585950b2e 0x346e2cb84a30932))) (q (q (w 0x163c0b785a71719 0x346c3a58347127a 0x286c450437786ee 0x180a5c6c17b043e) (w 0x2e3455685810476 0x1734306874b15fa 0x22fc2c7816f0b4e 0xddc2cb8499127a)) (q (w 0x200c3a585ec86ef 0x144c3b48070955b 0xdde1bb88e6971b 0x208c44c8bf315f9) (w 0xddc08180f10c1a 0x1a244d0825b0e96 0x164c36c87b305a6 0x18ac25285d10bae))))) (q (q (q (q (w 0x14444bb882d0eb6 0x40c3a5889d16d6 0xddc083829101ee 0x12961bf8607132a) (w 0x2c72411c06d1859 0x208c1bb84a50e96 0x16bc02d88ac894b 0x11a244ec86b0ebe)) (q (w 0xa7416b831b0806 0x5c40b98d23056a 0x16bc2a684cc915b 0x1e8c45685ad163b) (w 0x40c3aa87530f8a 0x41c07b889d0fd6 0x16bc2a688c8985b 0x1d2c6164d1b8b5a))) (q (q (w 0x22743f58d1b0292 0x16b2616c0f7020e 0x1e8c2f185d1115a 0x1d543a985130f8a) (w 0x2f2452f84c70982 0x195424c8a571442 0xdfc014889d185a 0x22b607b81070206)) (q (w 0x96c4958bf31131 0x16b4616c1730566 0xb6268dc10301e2 0x3c46164d2f8cea) (w 0x1e8c14e8d1b163a 0x40c3af87530fd6 0x2c7619d80f7020e 0x52402d846702f1)))) (q (q (q (w 0x2c763a588ad163a 0x13043af88010ad1 0x12645108a5f098e 0x3dc0838b1d0caa) (w 0x200601488ad068e 0x28845e485d10bdd 0x195424c8a57098e 0x20022f7c54d020e)) (q (w 0x1332252c377094a 0x20063f585131872 0x286c61348ad8ebe 0xddc52fc103112a) (w 0x19cc6734377894a 0x1296147819b188a 0x1f941568b770f7d 0x12943eb84cd188a))) (q (q (w 0x14c424c84a3111a 0x16542cb8beb18ae 0x16b43a8854d0052 0x10d45714b1d8296) (w 0xa4468e819b0eaa 0x28845e488ac95c7 0x1f5c32a84990bde 0x17be07b81070a9a)) (q (w 0x16c1d7845f0569 0x2b8c2f78a7d051a 0xa458e810701ee 0x52c2d687510a9a) (w 0x88c4468b8c88bf 0x315c29884990946 0x16542cb862917d6 0x16b43a8854d0052)))))) (q (q (q (q (q (w 0x117c47c8a5f0296 0x286c44c437786ee 0x178c571c92b14bf 0x31da5c6c5950bca) (w 0x2dd430c4c2d882e 0x186607885910ba6 0xf3636a83cd0f65 0x1c345baca0f1131)) (q (w 0x30b430c83cd0db2 0x1b6230cc37f0dfe 0x178c1e6c70f079a 0x2e3408186191256) (w 0x349c4ca875b16d6 0x4fc1bb837f0c0e 0x245a30cc5ad0292 0xddc4e3c6ff138e))) (q (q (w 0x31de2bf85fe971b 0x69c2bf8c97017d 0x282c10585ff0e8a 0x247405fc061047a) (w 0x245c44c8445116e 0x12645c6892b154e 0x51409c83770b2e 0xc5414e4b8d8b5a)) (q (w 0x2dd268dc2b3056e 0x1bfc616839d0de2 0x40c078837716eb 0x1d4c3d18d1b04b6) (w 0x2e340b9813f020e 0x34c62d681490c32 0x34ce45b823910ad 0x31444c8917082a)))) (q (q (q (w 0x22b404b85470aa2 0x97c698892b13e2 0x1e8c3b58d2f1a36 0x5cc3a9874f0012) (w 0x2e34081810702e2 0x4fc0a481450c32 0xddc1bf85ad0b56 0x247463b88568c33)) (q (w 0x19c698c20f171b 0x2dac09f8d2502ea 0xa4430c837f18ae 0x181c4ca8d271046) (w 0xd4403382b69047 0x1cc423e86130672 0x22644958415048e 0xefc52f8917088a))) (q (q (w 0x164c36c87b30786 0x1d6c64f85d10bae 0x208c08180f716d6 0x181c1488d27132a) (w 0xefe30c837706fe 0x200c411c54d0f79 0x14c462b85ed078e 0x5da1e3c5950b2e)) (q (w 0x2dae435875f00b6 0x1f942d780070999 0x144c3df886b16d6 0x2a9c05f88989a4b) (w 0x4e449588b7123a 0x15342f985af088a 0x271c48b89271a4a 0x315c29884990946))))) (q (q (q (q (w 0xaca692c5950b2e 0x16c2d78d35808a 0x5cc68d4d378292 0x17bc3a985af0f46) (w 0x34e607b81071a6e 0x1b641e1837916b5 0x164c30986110e62 0x245a1bcc5d10bae)) (q (w 0x85c6984b5b86ee 0xabc2fa84c702f2 0x22743af88150b5e 0x1f0628987c110d6) (w 0x69423e80c506a1 0x1dac123820b012e 0x22643a788b7082a 0x4e40a4817102e6))) (q (q (w 0x15542f985af088a 0x249c3e0854d0a92 0x24ac1bc89f1020e 0x97c078825b16ea) (w 0x349408180f71a72 0x18641df8b5b06fe 0x327c221435186ee 0xc8c28983730f9e)) (q (w 0x25dc4ca83ad0ea6 0xa3c1488d1d0336 0x16b43a8854d0c0e 0x2c7407b81070296) (w 0x1eb43e7844286f3 0xad412f84a1062e 0x34dc26383af06e6 0x17bc1468cad00b6)))) (q (q (q (w 0x1d442a68b1d06f2 0xeba1bcc14b0b5a 0xa3419c820f16ba 0x10542f7891314fa) (w 0x24ec455819b0932 0x40c1bc86731792 0x52c3a88b1d0b5a 0xd461bb802906a2)) (q (w 0x239a1dfc4171381 0x67407045ef86a2 0x4f41ba821d042e 0x1e2c3b4875f00e2) (w 0x1264251888d0a26 0x18a45f58c570a62 0x1d442a685950b2e 0x2e2a30cc14b0b5a))) (q (q (w 0x114426b47c1848e 0x2d6e2d387c09227 0x2d76459870717a1 0x18640818b5b1129) (w 0x163c0b788eb11f2 0xddc1a888e90bde 0x9bc16987b286a3 0x174c68d86d906ef)) (q (w 0x130462387a30f3a 0x1d4c3ad852700da 0x4fc0a5886b165a 0x14c42d584870292) (w 0x1ece52685ac8bdf 0x2d6e49189191131 0x8c5c48467056d 0x13145968b758036))))))) (q (q (q (q (q (q (w 0x34bc2f74d1d890e 0x52409f814b0012 0x34722f7c5ab090e 0x2dd42f74d1d8a62) (w 0x16542cb87b31a3a 0x52409f85ab06fe 0xb4414e47b38b5a 0x346c62c826f056a)) (q (w 0xbc4223846896eb 0x316413782d305a2 0x245c5ad8a8a888f 0x52c1a887b30206) (w 0x131459647b38b5a 0x121c0a4813f0bde 0x22622f7c5310b56 0x24ac5538b7d96fa))) (q (q (w 0x2e2415b820f0672 0x272c2f7801b0046 0x52c1bf85950b2e 0x34ca68ec5ad028a) (w 0x34961bf8c590196 0x2bc062835d08f9 0xacc15b83150672 0x226422284151a4a)) (q (w 0x179c2c9852b0a6a 0x132452f892b1882 0x1e746978b75098a 0x1d6c00487710f46) (w 0x41c0b881730ea6 0x121c3d98d1d0206 0x52c09f8149028a 0xd441bf85ad0b56)))) (q (q (q (w 0x2ec42a4851286bb 0x21ac0048b2d1a5e 0x16a409f814b090a 0x37606e83d08f67) (w 0x2e240a58467122d 0x1ecc00d8023056e 0x315c33d85950a62 0x165c1bf835106ba)) (q (w 0xce41078b7c9a3b 0x8745c64d25856e 0x2e241078d1d1a4a 0x1ecc24d801b0046) (w 0xd441bf814b028a 0x14c433d835d18ae 0x21a25c6c5950b2e 0x83c51d896918ee))) (q (q (w 0x1534036806300ce 0x2e342d7817702ea 0x165c62b84850a62 0x2e361ae83510b2a) (w 0x17b468ec74b122d 0x3dc3a788030206 0x17440a58149020e 0x34c628185f49a4b)) (q (w 0x5141ae85d11a4a 0x41c07b87531022 0x15a2692c149171a 0x245c22382b7068e) (w 0x1ecc596850d1762 0x1fec3e785a9028a 0x5243a9875b0f3a 0x17d2699c37f0296))))) (q (q (q (q (w 0x5243a98811028a 0x164c69985030a0e 0x41c1ae83511a4a 0x2e340b9817101ee) (w 0x2440658bc69a4b 0x91c5be81e70672 0x144c2a48899082a 0xbc439840918ba2)) (q (w 0xce415b826f05ea 0x2264495824716fa 0x164c3d985d714be 0x5240a5837f0122) (w 0x141c6984091828a 0x2d6e5ad892a8197 0x34bc69280cb0121 0x243af88110f3a))) (q (q (w 0xd441bf87530eb6 0x41c08180f106ba 0x5140a4814b01ee 0xa45c6817302e2) (w 0x1d7c62c8d368123 0x34da0b8c79f113a 0x34bc3cd800904de 0x17442fa417385aa)) (q (w 0xd7444ec5af0a9a 0x24407581711036 0xd445c6810701ee 0x1d2c49d4b7d86fe) (w 0x226c48c893e978f 0x9145c54919926e 0x248c23588af10da 0x34ce41086d89a4b)))) (q (q (q (w 0x246466d80671a49 0x163c0b985130bce 0x5c4081816f0b4e 0xdfc08380f701d6) (w 0x24642f385129a4b 0x11cc3eb4d399276 0x336c21b8a7d00da 0x2df46928d390432)) (q (w 0x16bc2a681030ba2 0x244075817106ba 0xd445c6810701ee 0x1e745ba4a7d86fe) (w 0x2df63a9875b0f46 0x260403684c5098e 0x1032692c5f50a0e 0xdac32083990d62))) (q (q (w 0x182c38386d9050a 0x131c49c852716be 0x141c2eb8981098a 0x226c38183bd0bea) (w 0x3c40b789371276 0x16bc2a684bf0206 0x3ac0b8881b06ba 0x2e3408380f70122)) (q (w 0x34e6030837f06a2 0x16bc2a681731a49 0x3dc07581711036 0x1c0c57e4d25820e) (w 0xbc41cd87310dfe 0x2f5415b825b05ea 0xa1c1b583730f6a 0x149c3ad8b5f0db2)))))) (q (q (q (q (q (w 0x139403684c5098e 0x144428385d71302 0x34e469283bd0bea 0x16bc2a680f102de) (w 0x3ac0b8881b06ba 0x2e3408380f70122 0x29f42c9837f06a2 0xaec62c82b29a4b)) (q (w 0x1d6c3eb879d051e 0x85c63b88589a73 0x12544988179041e 0x91463b4d3b8b26) (w 0x24c469d806710b2 0x24ec44d8513092a 0x164c1bf80eb02e2 0x19944d74c77993e))) (q (q (w 0x12fc491891d1a77 0x16bc2c980590926 0x2bfa69eccdb00da 0x1f5c69e8d3f851e) (w 0x31dc66d806d00b6 0x40c1a88a7d1a4a 0x3ac5c680f7020e 0xd7404885af0a9a)) (q (w 0x29f63e088a680b7 0x29c66568a711a6d 0x3ac0b8881b1139 0x22761bf810701ee) (w 0x153425385070be9 0x5c440d87e10b5e 0x31de2c9837f01d6 0xd0c15b82f3018d)))) (q (q (q (w 0x175c36c83730f6a 0xa1c05785f50a22 0x1e8c3ce822716ea 0x1d6c5af87710f1e) (w 0x131c0bc85270ea6 0x31dc03684c509ce 0x1534081889d0b26 0x3ac0b8881b0b5e)) (q (w 0x11641bf810701ee 0x29c459487d68ee3 0x22ac0b98703082a 0xdfc3398675130e) (w 0x22764e5892a82e7 0xeb421e86d7174d 0x29c6250828f08e6 0x2ca62b0820f0bf5))) (q (q (w 0x2d7e1598c590569 0x169c2c787c11131 0x16bc0b98a7102de 0xdfc0758171106e) (w 0x5e410785fc82e7 0x5cc272806d0b9a 0x5bc2d3858f0ee2 0x16bc2a6810301e2)) (q (w 0x110a0b9c10701ee 0x5cc02d47718646 0xd441ae8b8d0122 0x2460a588e680b7) (w 0x2cb20b9c05b0b5a 0x28ea1aec01b09d2 0x5dc2a6801b09d2 0x315c0488a718b5e))))) (q (q (w 0x23e4475835102e6 0x16c2ca85970a62 0x16b462b8a7082e7 0x2e362ca85970a62) (w 0x16c0484c778122 0x182c3838cbc8123 0x32f601b84cb11ee 0x23d447588ef165a)) (q (w 0x108c6134d25897e 0x175c36c836b0732 0x1d6c3af87f30a26 0xef469284c5098e) (w 0x23d438188f911d6 0x613c8e90a9a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,65288930955623952536486021),(20,67),(22,65893393982529255817584773),(40,1769677),(42,1108004270019068039),(45,54710091911992932271726617),(48,235),(66,65289410566464070132859025),(72,54710091911992932271595543),(77,62871706577752443885592712),(78,869294244422172820),(79,14027448510),(83,38884340957047103400135936313234882695),(90,1949907),(91,1182075622925584638699248678375628351238979588),(92,70126220906302428560302276),(95,7416460416823598489750),(101,192420910833694),(103,1139531116745236680),(110,46857761528237877659098425386554589207),(114,139104731127967),(116,1112492474403037348),(117,5839020054),(118,139103590424749),(119,7748447747163028619411),(138,130857722839185),(140,1031441426146336915),(143,3210116305032505958425),(149,1031441426146566297),(150,1031443076219117701),(154,954848893111279751),(158,34088551653395),(163,14647012062339038109700),(178,1098997070629601427),(180,117658348617879),(181,8633945522391034986655),(182,117658348609669),(184,67958890902716908204788327087291383812),(185,54710091911992932271595540),(204,2150128559605231334346751075393563),(205,495452590638030889),(206,10404369016175280226331),(212,73752924434039987816964244),(214,279253417023758361),(217,139103590383803),(218,1040450275608510671),(219,67076786413621),(233,837758051981418645),(260,579404301285114319073577189524),(281,8633945522391370563744),(284,106115489849489),(292,1031430430090764457),(297,16980435007),(298,3837251556495415607321),(299,16980082861),(300,16979435581),(309,10773132750418941878276),(310,10773348923201055662084),(311,10773348927599370608644),(328,463926292795170823),(330,463901001544548359),(331,17282053276050488806794382342292029444),(332,10847144907794660253702),(333,10847144912192706764806),(334,10847144912193109417990),(337,8560329705974398263431),(349,3837386668332997222408),(350,73751411787513494880026761),(351,73753072026006976002859156),(364,14757877198007464001554),(365,1806001728584532012),(368,1035941177416278183),(370,90713736257556),(382,70729281750956954652770452),(385,626468390451434468412533047456),(387,125355601207437),(389,7969961801733610045575),(399,106115489988767),(424,54710091912000628987699225),(430,247610980067397176060280905734),(436,554003234286264358),(443,8194816467083355486296141260275716),(444,17614380564839100298166733071114903577),(455,130618134431408136),(458,846777897163456660),(463,9334921797192333394068),(479,9335079428127295185064),(483,20605184105319087844116563759236022276),(486,8194402994507247179168883598065682),(487,1270082716897075218),(494,16510312603),(495,13490192537),(516,1053948428361777309),(518,1053946228801650845),(527,7084401004151520624668),(528,8781695134059420057773),(530,32989040254996),(544,1432179870104207390),(546,106115690315806),(547,52842735543662327129817483431800717316),(548,1053948428495978655),(550,495453140528439366),(559,257522056758420677097286869017),(565,2072805),(566,463904850171043881),(567,3837283095438514528281),(569,3800308532600386084889),(577,80273342496835),(580,216060880781411),(581,108311694327940),(582,109411205955716),(583,116008275722372),(584,124804368744580),(587,4612154448320548937801),(590,3837377671030823256069),(592,17614339965356967173698035830191546393),(594,140213118500505720982149428001397092171780),(595,11953940561512800755716),(604,954875284611965060),(605,1026932878649892996),(606,1026937276964839556),(614,12027736546106405347334),(615,139104597410003),(618,968384434159108228),(619,16980435134),(622,163423802254450953630540414980),(623,963883583378350214),(624,1035941177416278150),(625,1035945575462789254),(630,184665178586120209),(635,1053948428026290336),(639,972888033719558280),(642,1139516820744773780),(645,14496800921),(649,15053020595190753755202),(651,112709740839044),(653,139625333820366856),(654,113809252466820),(656,3837283095438648746001),(657,120406322233476),(658,468430992672546863),(659,224307217989731),(663,37480722203630075017445425),(667,15053034108739421585474),(671,139101979844796),(677,468430992672694351),(710,137453651599507),(716,454914145603756037),(718,118761551593620),(722,1139540462594072724),(729,118761685827734),(731,7969952822025367494789),(734,125908511531209),(748,10404369007379187195922),(751,14698561690),(759,141574081895834498136421696372120695791620),(772,213861857525859),(780,2150185508172285532132468093820948),(782,14698586266),(785,1062977070777794724),(788,391843406298685460),(795,33551602609416438540681262),(799,1108012515215138985),(810,3726625152843020312601),(817,127557242003632),(823,262474724200294771623815618598),(828,17613609726801645310645872814238875652),(829,391835709247488007),(830,454896551270432809),(831,55531042054164),(833,292764215704543257),(835,1639370194458083372),(836,1639378441399271468),(844,201218077605927),(845,1135037413527748780),(847,201218077802574),(848,201218077605934),(882,14497095833),(906,1751968433023172666),(915,307041169708493860410606764060),(923,137454927274174),(925,16980476092),(926,382838957635182617),(930,1949886),(931,1035914782559625239),(932,1126035162276544687),(935,1751936540138848260),(936,47833453879321),(937,1769950938648330244),(938,1787965337157812228),(939,8412616103304641421340),(940,1751958533056086060),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,1053946229137195173),(947,3252489),(948,3350793),(951,3285261),(952,11732629165626513375262),(954,3350799),(956,3219733),(957,3252501),(959,3318037),(960,163424406791147737239764647940),(961,3252503),(963,833250047998459944),(965,3350811),(969,3350817),(971,3219749),(972,3252517),(973,3285285),(975,3350821),(976,3186983),(978,3252519),(979,3285287),(981,3350823),(982,1769972931565568044),(983,14757656497436332810258),(984,1783483730447679532),(985,9500875809233050509148047877777729781883681685508),(986,1819512527466643500),(987,1842030525603495980),(988,32038895664264827462058000),(990,14352044320389790793794),(991,14499618272979467206722),(992,963886881443127448),(997,3350845),(998,3187007),(1001,32038895686789422668677150),(1002,3350847),(1003,252563344724350999821138575364),(1005,3252549),(1006,3285317),(1007,3318085),(1009,3187015),(1011,3252551),(1012,3285319),(1014,14942340130748496445506),(1015,218259904036963),(1016,14610298737421724516418),(1017,222108194734179),(1018,56631627399206),(1019,3984965149811403989012),(1023,3318097),(1024,555361594152593699966346006912925086269446),(1026,3219805),(1029,3318109),(1031,53882311630898),(1035,3318111),(1036,139103791849648),(1038,1801508028924248122),(1039,1837536825943212090),(1040,1819522427433730106),(1041,117571947095157761389420610),(1042,3285359),(1049,80273342496875),(1050,756685010740740136),(1052,1026900988382969956),(1053,900800198816596040),(1054,954843394345042004),(1055,864771401797632064),(1056,1134987379439861884),(1057,963850593599782998),(1058,80273342496822),(1059,1035908187637710950),(1064,1108003719927611415),(1069,118761216024729),(1070,657604719426961424),(1077,15089828501747556081668),(1081,7416419872882147139732),(1086,1108005919353659527),(1087,684627416702812184),(1094,391843405828792327),(1097,1130537661184376980),(1102,106115019800630),(1103,139102718173332),(1110,1393940871581444104355520597332455419044478980),(1112,13490184345),(1117,7563957791726800871560),(1118,711649014467035166),(1124,807168341448865030987638505513),(1126,9335160515461180276925),(1127,139101979811997),(1128,65289410611503914898604180),(1129,117111948648608),(1130,810728206269186100),(1131,14295834784),(1132,1076475223330054278),(1133,56631627014151),(1134,125908377288905),(1135,869294244422172825),(1136,8449455565305607004329),(1137,1031423831812808851),(1142,391848905400557599),(1149,15089756444154457636868),(1154,3984965149812410720297),(1161,139103724642463),(1164,7084364944013454213148),(1165,3837377668281373466665),(1172,28412966728615186464415748),(1175,1134992872366907445),(1182,391848903789715476),(1184,9261130317297867784340),(1185,125357748199465),(1187,2150098844208105591415719610859524),(1189,8449581680390435315848),(1190,1062977069301235887),(1191,1049465172316979241),(1192,74357424381469331744735432),(1193,391848905400533023),(1195,52232641437718),(1196,382838957366747165),(1197,623990997887383082222459519124),(1199,130857454837965),(1205,2028468767024873448570838644211716),(1211,123616465476724470424158212),(1216,67792777968065419576748815993490915332),(1220,828761848245551165),(1223,1035927428419862556),(1226,468429893161099341),(1227,128655814025388),(1228,382838957366747161),(1229,9002880402216092672153),(1230,118761685926086),(1231,382835107532316694),(1232,59380540940324),(1233,34088551882774),(1234,391847256133115935),(1235,16980476117),(1236,118761685926038),(1237,47833453879327),(1238,270245118056046617),(1239,1044945627757707400),(1240,1067452076055625780),(1241,1067469668241670228),(1242,139104798802156),(1243,1134995625105424414),(1244,7969822189595405762696),(1245,833265447134036008),(1246,16980541628),(1247,138554036224207),(1248,9335079425378516115624),(1249,1769673),(1250,977373488384475176),(1251,139100368142390),(1252,16980082869),(1253,16980123829),(1254,16980025517),(1255,13960224925),(1256,119307279958088),(1257,119307279974472),(1258,137455463833759),(1259,16779108542),(1260,73753182891143743537709225),(1261,833250047998476328),(1262,833201119059836952),(1263,833265441161150488),(1264,977386682523910208),(1265,139104597409980),(1266,7121168378863580069916),(1267,1053948428160475305),(1268,6825997952931338715164),(1269,954869236693827668),(1270,30239925592079),(1271,869298094524932256),(1272,68726255427661),(1273,977366891314610204),(1274,30240126828564),(1275,16980418748),(1276,139104663273524),(1277,262470492037476332793191841836),(1278,131407344517292),(1279,869299194305118377),(1280,129757942775983),(1281,1139538264442929327),(1282,139104999710901),(1283,869295894964723865),(1284,134154848739476),(1285,106113543618702),(1286,1139548161054711981),(1287,139104999612573),(1288,6198817625339981004823),(1289,1139529467276443796),(1290,833250047327371304),(1291,1053947328648847525),(1292,16980222140),(1293,16980025501),(1294,810736453880905780),(1295,963858841211682880),(1296,5704917069),(1297,14496817305),(1298,139102919516314),(1299,16980287676),(1300,118761215746201),(1301,1071984268623323333),(1302,1139538263033618601),(1303,1108005919353659542),(1304,16980558062),(1305,900803498021822473),(1306,17614360265099242864697709635766894596),(1307,3800484172986658922532),(1308,1139539361270243502),(1309,2150183033198643116711202311913476),(1310,1126020317460029597),(1311,9002839869819446263869),(1312,34088551882790),(1313,1139539361270186141),(1314,118761685434515),(1315,3837377660034230853670),(1316,8412616123095850721344),(1317,869299193499615293),(1318,864738961506115607),(1319,130857454665901),(1320,76171108339870595209101516),(1321,16845750444),(1322,1053948428026110109),(1323,55531511914569),(1324,810733700538114069),(1325,869298093920936096),(1326,76171108339870595208839340),(1327,139100368060444),(1328,8412616116498780954676),(1329,1026930671908069430),(1330,8634116660276118233255),(1331,4058752127206357917734),(1332,1053948428361834670),(1333,120410617405597),(1334,9002839869819446468756),(1335,382835108740366361),(1336,144296340851476987807802982365842192384020),(1337,756683907134595081),(1338,9335097462319832473764),(1339,604186074354943536044875022504),(1340,126459138875433),(1341,7895855029175781105673),(1342,68916667879366644722335772),(1343,292764214899236889),(1344,139104731644094),(1345,105007051751446),(1346,711616573504430103),(1347,8560320698775009263749),(1348,238708374114467845),(1349,16911966262),(1350,74357719610448650104463505),(1351,8080520668986331078804),(1352,9999974485),(1353,135254360367254),(1354,128658364006559),(1355,8634058124478226407589),(1356,10134151238),(1357,7084252354570109820981),(1358,1695934),(1359,126457260343401),(1360,130857454641328),(1361,70729281746453355025399953),(1362,702608274738061333),(1363,68725181227028),(1364,72241914774010535626440844),(1365,1040451924943102153),(1366,14315092285447081566236),(1367,869298644079460476),(1368,8412616123095850680340),(1369,73752887558569537844977832),(1370,8633945522391035003037),(1371,16443564239),(1372,118761014763680),(1373,8633945524590595014815),(1374,14497210528),(1375,4612154448320213319716),(1376,75564874335441879278280861),(1377,846777897163235461),(1378,126457259827241),(1379,127008023060648),(1380,139105000005820),(1381,56630687899670),(1382,869299194036617369),(1383,36875705900513244815269909),(1384,1022420481855627428),(1385,1022418282630906004),(1386,130306625085600),(1387,130857253281968),(1388,3837283095438514528273),(1389,495453140528439334),(1390,1010196552594665051445745033257),(1391,454910296507981849),(1392,128658364178609),(1393,99514124255260),(1394,968380035106078879),(1395,1139539361538744494),(1396,68725181423645),(1397,1135011022027219100),(1398,9076870068535266418886),(1399,16510337196),(1400,74357719484332466704269414),(1401,135248185057302),(1402,1134993975838171159),(1403,869295895300382880),(1404,1139540463466348708),(1405,1108014162871943327),(1406,9298185943824139460677),(1407,391848905400434719),(1408,106115691282486),(1409,46733808017437),(1410,2072807),(1411,8486403092793753395252),(1412,129757875667113),(1413,1139545958541377694),(1414,122407650373614628820762655),(1415,7859141737249454235781),(1416,1026937276695650388),(1417,1769679),(1418,1026930678283706420),(1419,1135032463845720169),(1420,1040457420756091049),(1421,1098995421160833093),(1422,257522056758420671598789074964),(1423,564557484216872355952596328596),(1424,3726656680789190877209),(1425,2150190453584585897409895756611588),(1426,16980558014),(1427,454892702778163205),(1428,14496178209),(1429,17614360195766137003243353391516139524),(1430,247610980104290664207699984388),(1431,1139531116677685405),(1432,50583239368729),(1433,869283242392649744),(1434,34088551628819),(1435,70126147096801536703266948),(1436,5963285945831363328468749115490310),(1437,16980304062),(1438,382823562593116179),(1439,247715573772001300),(1440,549499084701474866),(1441,139104597016763),(1442,139102650900639),(1443,468430992672219143),(1444,1067478469435760805),(1445,1044953874296242312),(1446,562980193548083220),(1447,981897982156210240),(1448,3837377677628564643848),(1449,139102919237789),(1450,247725470047715335),(1451,869298093987987615),(1452,279253416822431769),(1453,815219708986310684),(1454,69822587372726386185011230),(1455,722988418703555085364703068164),(1456,6174711875),(1457,58035376132517817715196052),(1458,139104127295679),(1459,4612068860133533720601),(1460,37480722203628425615786028),(1461,1012661248707172562111654150148),(1462,3984965149810598518789),(1463,32039854998555396720312336),(1464,67793163348704680587185952576523223044),(1465,4949482416688578056024804088381572),(1466,400220582430492951235215441899464352120836),(1467,58830852235300),(1468,3837283095438648614929),(1469,7121289985949593681950),(1470,141574414324461043250913283661286479020036),(1471,30239858483222),(1472,247725470584791078),(1473,941309501624598536),(1474,463918595274121235),(1475,468430992873758767),(1476,382828510462550021),(1477,117661972562072),(1478,262473514684107295087332081684),(1479,869298644079050780),(1480,247715573772001288),(1481,105007051849766),(1482,11732683208822041722910),(1483,127558852673712),(1484,486445941273698372),(1485,33539064520742),(1486,468429892825489444),(1487,1139514071965794452),(1488,1139516820744863892),(1489,37480722140567033904218156),(1490,99514124689472),(1491,110620549881430543996141606),(1492,1892542),(1493,134702322122836),(1494,127008761372873),(1495,3837386668333064380454),(1496,3837283095438648746009),(1497,4612154448318535409700),(1498,14496825489),(1499,3837107435808439205893),(1500,1026940575633997924),(1501,135255635271852),(1502,864790644794556480),(1503,128655813984433),(1504,44531004028663239178086170507977293828),(1505,1556655),(1506,4058752127208774099017),(1507,12885925995),(1508,58830852235332),(1509,247725469846462489),(1510,16980558031),(1511,1139544858761207973),(1512,1107991623822991517),(1513,70730204155725629187489959),(1514,14905446628855839596585),(1515,981902380337037398),(1516,4612154448320146055213),(1517,468430992873914404),(1518,3837386668332527419400),(1519,463926292258414633),(1520,127007351972016),(1521,1139529467276443844),(1522,7969880750134456926341),(1523,4058752127208975425609),(1524,1139541011276013700),(1525,391843405828882440),(1526,70730573144651400432124101),(1527,1108016365787996358),(1528,135251675676831),(1529,1139510222534189204),(1530,328780366661992465),(1531,9076870067985376362662),(1532,1139539361538760885),(1533,1139545962031382628),(1534,1745097),(1535,54429382639636),(1536,1108003719926571031),(1537,869298094524858513),(1538,959376134184804486),(1539,1765463286771990558),(1540,73752444949314404689027219),(1541,32040039506528530462162974),(1542,16980287693),(1543,137455463686303),(1544,9002857884217016221843),(1545,7895918079571503816727),(1546,3837386691975651647561),(1547,1067478469435760772),(1548,574473697957081921931403395206),(1549,144296838723723621971026709771024144056324),(1550,65289410679062857581273238),(1551,722988418740655753939327975428),(1552,13490462873),(1553,15453999626671632325746908029262159878),(1554,65289410719601851297374341),(1555,1177092031012255380043283418116358232757111710167142121476),(1556,1044961021121634473),(1557,3837377677628094857224),(1558,1139514621720789020),(1559,981901280825409620),(1560,1067410293070250052),(1561,7785431306752970793092),(1562,120410953269398),(1563,51682885427231),(1564,563005484866117705),(1565,9002826357370357186621),(1566,604184865318294815096062640276),(1567,139104596959389),(1568,170158797759864815615706548080821821030404),(1569,9003056068993060610221),(1570,47832447107091),(1571,2150168177918503742550628370685956),(1572,1098997070630109253),(1573,163423802254450952530827460612),(1574,869294245160124456),(1575,468422195304538120),(1576,129757942980784),(1577,14497210569),(1578,14430052512),(1579,52232909922324),(1580,10773348927599706152964),(1581,101552757571491347288137769),(1582,8560262141533687939208),(1583,1071984270166999238),(1584,869298094323605664),(1585,579414275993158908073238290580),(1586,1098997070630109317),(1587,238708374383042582),(1588,127558852591782),(1589,855780147206545558),(1590,76473782327400012070461461),(1591,1761481),(1592,117112082702489),(1593,887308094182588581),(1594,711653963477475462),(1595,3407707286928164738518226554789908),(1596,46733808017433),(1597,14496768145),(1598,15089819494550180372486),(1599,14497095837),(1600,1646752),(1601,8818485025670910410912),(1602,1310865),(1603,981897982155882520),(1604,16980590821),(1605,47833252552735),(1606,1044962122311262409),(1607,1728702),(1608,8449455562006065258644),(1609,16779231463),(1610,2048231),(1611,1053962173599522951),(1612,7121298999747328344217),(1613,382841706011574301),(1614,51682885427225),(1615,50033617788953),(1616,901257829137551587253078556713),(1617,9335178535359999369390),(1618,238707824627228694),(1619,120411020517574),(1620,14905428604010761609222),(1621,139104060186781),(1622,47832447205383),(1623,1310801),(1624,869295894494961817),(1625,14295498905),(1626,14295769241),(1627,12027736547755672788998),(1628,8449478083853298245780),(1629,604183655802242451499356684420),(1630,567037293820807106779729428487),(1631,382823562458898454),(1632,20605184112746123358709677951319162900),(1633,1026932878649892999),(1634,3837377684775725768740),(1635,215421516141055859897210675204),(1636,118211594469526),(1637,1556591),(1638,16980303935),(1639,1067469673342738564),(1640,1679520),(1641,9002961468658854166676),(1642,139102651064516),(1643,32644834507272614469509145),(1644,860235361274994713),(1645,391848903789715464),(1646,126459138875446),(1647,44863351597381040143491275976083636230),(1648,2150158272886700134584118252052486),(1649,178283313818643190094904737796),(1650,247607956756593339174915981316),(1651,262470492037476332790507159556),(1652,1139516820744765464),(1653,4058752127205888016406),(1654,4058752127205888040982),(1655,16980492503),(1656,7121303483549437304856),(1657,454892702778335252),(1658,7822122094977765023765),(1659,954848886466486293),(1660,1067448230181314708),(1661,2028404386586195586886435954900998),(1662,2028486098790218399601680219283477),(1663,3948071662766717739017),(1664,864795044384989340),(1665,20771337597365468860754538394114605085),(1666,391847256133115929),(1667,70124486754712069675884677),(1668,56630687752199),(1669,2150187984958800258232302042628102),(1670,1139529467410686085),(1671,463918595274367007),(1672,31133566525269388095316006),(1673,468429893160902701),(1674,963886879161426072),(1675,32989308690468),(1676,1949759),(1677,727940178934492589958258294790),(1678,12885925942),(1679,14905203422929881440260),(1680,144297005627753958997277645950011090026500),(1681,3837377666631099293704),(1682,27915816367868137580902128901337268228),(1683,3837377684775725506565),(1684,1302673),(1685,12839492372788234780700),(1686,851216067862069280),(1687,1801498678444589074),(1688,1576312102422421534),(1689,14905527711793221681202),(1690,3837242545447534395399),(1692,9500875786090858470990399611101419866932400668676),(1693,1031434828875595912),(1695,3800421128089568092191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969816,get4 s1969816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153469bc753180d 0x12544778cbd1a7b 0x23ac0b78c270a0e 0x16bc25f85ad11ea) (w 0x13a469d88ee984f 0x124c6138cdb00b2 0x41c078835111ea 0x5cc081889501ee)) (q (w 0x23a404885af097e 0x1ef45564c2780b6 0x16bc2a688f911d6 0x23f2556c5d111d2) (w 0x164c55685e7187e 0xd4447a8703184e 0x16b40b98103112a 0x2d72556c05b0122))) (q (q (w 0x23dc3af8513193e 0x23ac69284c5098e 0x153407b810711f2 0x105404885ad0b5e) (w 0x40c44a8aad06a2 0x20d25aec05b02e6 0x22cc1ce81a304fa 0x131c65684a106d6)) (q (w 0x144c3af8977006e 0x2d742c985d1013a 0x3dc08388f911d6 0x2442d685af0a9a) (w 0x40c44a841511ce 0x23d4381817301e2 0xde02d8aad06a2 0x2762a688eb1a6d)))) (q (q (q (w 0x11f25aec4bf1979 0x2cac174899706ce 0x23ac10b81ed10a6 0x34ea613c06111f2) (w 0x309c0bc8cbd80b2 0x23bc5ae87d7013a 0x41c4758493092a 0x16bc2a684bf01ee)) (q (w 0x105447380910b5a 0x2ab4123835111ea 0x16c0b98103112a 0x292048c0370a0e) (w 0x17fc13e85cd0afe 0x32ac5d08cf90bfa 0x164c2f381e711fa 0x91c01b85290122))) (q (q (w 0x23d40b785a70b1e 0x2ab420a80f106a2 0x16c0b98103112a 0xdbc6898400806f) (w 0x16e4808263071a 0x98c1c683ef1941 0x181c36c805b11fe 0x17b428685d30fae)) (q (w 0x16e243875b0f92 0x98c048c72f0719 0x1d2c480409d99ae 0x126402d809d02e7) (w 0x165c29881490296 0x2dac416880d0b2a 0x16b409f85ab090e 0x1a2c57c43518376))))) (q (q (q (q (w 0x96c24989231256 0x1e8c59684c51a36 0x52409f835d0ea6 0x52c29885ab090e) (w 0x2ab62d685970b2a 0x2ab42f18bc7188d 0x4fc1a88b2d0982 0x16ac24385ad0292)) (q (w 0xd462ca85970a62 0x121c3eb8cff0a25 0x98c1f8838c955b 0x52c02d891711fe) (w 0x20340a485950a62 0x16ac2438b6b105a 0x165c24c85ad027e 0x2a9c04e889680b7))) (q (q (w 0x16e1a8859500b6 0x179410f893b188d 0x22642d584c1090e 0x16c1ae8b2d02f6) (w 0x52409f814b06a2 0x14c42d584870b5a 0x1f1a02dc5950b2e 0xbb41a8c40105b6)) (q (w 0x2404537838d06de 0x71c1c647c79276 0x165423389010f8e 0x1cb41c647c7862a) (w 0x21525d0c90116bb 0x11841c68bc7990a 0x83c3e38ba10446 0x8c5c482b3056e)))) (q (q (q (w 0x16542cb805b0036 0x1f1e08488fe80b7 0xdc2d6814b00b6 0x16b40a588fe80b7) (w 0xbe617c86889743 0x335c1318c27871a 0x121c435882d1742 0x165c29885ad0b56)) (q (w 0xc740634ba18b2a 0xdbc3da833d056a 0x89c28885d30db2 0x311a67cc5ed012e) (w 0x97467c85e5124e 0x139c26087f31a36 0xd74596817b098a 0x5140a58ba10bde))) (q (q (w 0x21ac406875b08b2 0x1dac3a987a30f1e 0x16ac243813f0e9e 0x165c29885ad0292) (w 0x27447f45ef8b2a 0x1e3e2e685fc813b 0x2cb40bd84e5041e 0x14c42f7809d06ba)) (q (w 0x169c2c785950b2e 0x52409f814b02de 0x1f1c2d584870b5a 0x17b22f7c5ad0296) (w 0x1d64405886b8a22 0xbb420087c30f92 0x29bc1c6836f038e 0x23fa0e3c45911fe)))))) (q (q (q (q (q (w 0xadc18a81c716ba 0x165c29880230566 0x41c0318b890b2a 0x16b40a5805b0bde) (w 0x2c7447f405b806e 0x24443d98a70838f 0x1b622f7c4850cf6 0xd7433b867506e2)) (q (w 0x1ece2d78177171a 0x2ec42e68b2902f5 0x16a459684e500da 0x19ec0b785a7027e) (w 0x163c2f787b3090a 0x14c42428c570cf6 0x71c2f7c5950b2e 0x19ee4168688838f))) (q (q (w 0xe341b88d1316d6 0x335c131860f14de 0x165c2988485038e 0x2c7404e85ef0b2a) (w 0x16c01b85950bde 0x71e22f87c6813b 0x117e5e8841915dd 0x240c0e3837911fd)) (q (w 0x1cd20e3c1091222 0x17321bcc7171362 0x141c4c085fd09ca 0x163c45a82310bea) (w 0x17be40d89111206 0x243448a86fb06f1 0x1d2c08481c706f3 0x27401b81091202)))) (q (q (q (w 0x15fc00780a48f67 0x1a5c38c85cd0ad6 0x17fc0f385fd061e 0x32ac20e86fb0e72) (w 0x17ba2bfc061048e 0x241a2f7c5a70a1a 0x16bc5d88139017e 0x240c289854d0a92)) (q (w 0x22d42f78d311222 0x22d4228881b02de 0x132c65e8d388bdf 0x124c24a89070942) (w 0x327c28985e70b26 0x1d4425f854d0bde 0x1ecc2bf891511fe 0x24440e3890d02e2))) (q (q (w 0x42452c80f71206 0x169c2c7809d01e2 0x27602d816f006e 0xdc0838beb11fd) (w 0x346a0b8c09d00c6 0x1eb42a987a30c5e 0xacc15b831513f6 0xdbc1768927038f)) (q (w 0x5c4537838d0dae 0x14c401185a9056e 0x165c62b8beb02ee 0x408380630b2a) (w 0x1602d809d000a 0x16e1f782670719 0x239a04ec65f135d 0x42447c88eb0c32))))) (q (q (q (q (w 0x31dc002803711ca 0x239408488f911d6 0x20fa01bc037000a 0x79c03b83071822) (w 0x1bfc61680250312 0x24fc4f082410242 0x245a012c9311136 0x286c447417182a2)) (q (w 0x2fca183c87710de 0x17be450896d0242 0x17ba3d9cc3f1131 0x100c234820f07be) (w 0x2f54158825b04be 0xa3c36c83a306e6 0x1d6c3eb87c90c0e 0xa40128ae302a2))) (q (q (w 0x18342d580430272 0x172c2854025860e 0x9453088970807 0x174c2f285e3060e) (w 0x18342d680370a1a 0x21e2012c4990946 0x30dc438450b82a2 0x1ac4540845510f2)) (q (w 0x144c26488890e0e 0x26f451c850b0ebe 0x16ac02180290dfe 0x1d2c447450b80c2) (w 0xdc43b887b0a16 0x9425185310b5a 0x11a22f7c5950b2e 0x2b6c4d0820f0556)))) (q (q (q (w 0x2474350868907be 0xb4c16b83e70796 0x181c48b86d91982 0x54406f84cd0bda) (w 0x1f9c4018827105e 0x1fc43de87bf0ebe 0x165429880290a26 0x165c24c84a30086)) (q (w 0x1f262be84f88557 0x209e2e5880b8cbe 0x20be2498a63124a 0x23ae30685ab097e) (w 0x29c64f08a231171 0x8dc27c865f118d 0x2a062e583df0afa 0x2b8e5408b0512cd))) (q (q (w 0x2bd258ec4990926 0x2c7457e8b299162 0x183425f88eb186e 0x942f782ab0992) (w 0x16ac2d685950b2e 0x23ae1918ada8557 0x24c256dc7230db1 0x2f4c5784b1d9502)) (q (w 0x1d14668871d08aa 0x90438386a30e7e 0x2a044508967117e 0x144c2a284c900c2) (w 0x347461b81510ebe 0x12fc29884930052 0x128c2d685ab0086 0xaac55380250932))))))) (q (q (q (q (q (q (w 0x962cb85950bde 0xaae43b8ce9111d 0x63c08b80771081 0x2bf42e58c250316) (w 0x4e41d9824d077e 0x29820c5c60d0b5a 0xdc155818b1842 0x114405f418b8c1a)) (q (w 0x21e461b88710bdf 0x2c7a578c88110de 0xecc58fc121082a 0x2d744f985fc96bb) (w 0x28741ef4b6b849a 0x2dac5d0ca611713 0x11640c58aa715e2 0x16b409c8037004a))) (q (q (w 0x962cb84990c1a 0x2416c84a50fad 0x144433a86d901be 0x126401286770a1e) (w 0x165c29880290946 0x16b42d580430b2a 0x1e543d28b74804b 0x223a0c5c7bd0fe2)) (q (w 0x2dd216cc88708d6 0x1e7c3d5875f02a2 0x1d2c16c4bb18a26 0x8f405f878e85b3) (w 0x21c443780bf88a2 0x21e44478c37154e 0x21dc16c887b1396 0x16b409c85a70b1e)))) (q (q (q (w 0x5c60b88b2c85b3 0x1e3e36c83a516bd 0x1d7c3ad85270f3a 0x2ec42e9891702a2) (w 0x5c426084e9098a 0x2dd20b8c0430a62 0x182429387950f56 0x28ec2f287b29763)) (q (w 0x1ece37f85310992 0x1c5422382d71671 0x1b6452f83470442 0x2dd43f9850d00de) (w 0x1f7c06f87b3099a 0x5440a7892b11fe 0x1f340148043165a 0x1e7c3ec87e30f42))) (q (q (w 0x14c425387e10ed2 0x1b642e9818a888f 0x37e5be80df1762 0x149c3ce85d30f1d) (w 0x1d7c3ad85130317 0x13a426280df02a2 0xa40b884470982 0x245a06fc0430a62)) (q (w 0x2d6a0b8ca7102ae 0x10cc0fe44478bca 0x56c05682150332 0x200c3c187750bda) (w 0x1ef43f8851313f6 0x65c0fe41998052 0x17b40ad82150866 0x1ea440287ad0eba))))) (q (q (q (q (w 0x15442648d1b0f46 0xc5402184470332 0xadc1a083470566 0x2b8c540896c8333) (w 0xde40cc8c37051e 0x6c01182b302e2 0x16b406f80030936 0x16ac25f85310926)) (q (w 0x2cb401182b281bf 0x5c61ae84c5051e 0x339a0ccc4bf1639 0x212223c49b0982) (w 0x1d2c0cc40858b96 0x30dc0a88171088e 0xa406f85e31a3a 0x16542cb85310926))) (q (q (w 0xb642d685ab0086 0x62a06fc037004a 0x126c223875f0eb6 0x10c0a8817106ba) (w 0x227447f418b8a62 0x24ac4e388fe8333 0x1da620b84808e2b 0x9343b48a071195)) (q (w 0x308448347838766 0x8c15b83390f06 0x5440c5835d165a 0x14c40148199186e) (w 0x6662d685ab0086 0x48446f841518c5 0x1841d988990482 0x934119478f91fe)))) (q (q (q (w 0x241a119c0610766 0x8cc44b88b50bde 0x8c15b83390bdf 0x30dc0a8818b165a) (w 0x14c409c80290f1e 0x62e2d685ab0086 0x62c1ae81510f1d 0xb6406f8199154e)) (q (w 0x165c29880370052 0x16b42d580430b2a 0x1d2c4c940df804a 0x1c6c50b418b88d6) (w 0x28143b4839708f6 0x22ac5538993082e 0x24ec12683b31336 0x1b64381836b0316))) (q (q (w 0x19d44458911130e 0xdc01280df0cee 0xa2c4fd402580c2 0x286c44d40df8992) (w 0x11ac50788a68317 0x8fc5ae41998e2e 0xecc4e088af05b3 0x339a3b4c2ab171e)) (q (w 0x1ece08685e50bd2 0xada3e6c019176d 0x30b2402c019003e 0x29c44de84c10f66) (w 0x27824e0c93b0dfe 0x17fc2fe856109e6 0x17ac4948019138f 0x22e411b89c1127e)))))) (q (q (q (q (q (w 0xa443d8917186e 0x16ac02180d70b22 0x91464249c18b5a 0x2a06437884b142f) (w 0x2b8e2608b6f09e5 0x1ba58eca5f1515 0xa745ea82b50192 0x13240fe84390866)) (q (w 0x1ecc2a385510982 0x243b287a31a5e 0x6fc3c087530eb6 0x2c7408681c50396) (w 0x16ac02180d70052 0x8dc64241cb8b5a 0x2c76448884d0ecb 0x2ce639083071436))) (q (q (w 0x2d6e465876510d9 0x1b625aecc8510bd 0x2d725b7c6770cea 0x2f461208bb787be) (w 0x179c2f18b6f15c6 0x2ce45408b1d16b6 0x20141598347074a 0xa44948019003e)) (q (w 0x30dc2d585ad0b22 0x222c2854ae38396 0x8dc125884e97a7 0x1ecc5e4898697e7) (w 0x16442358bb70982 0x10c06b834717e6 0x97c26485269823 0xac436c87b30f62)))) (q (q (q (w 0xe8c1d3882116de 0x7142348431086a 0x1d7c2f585e5039a 0x35c086875b0eaa) (w 0x30445e941cd8086 0x4342f485e5186e 0xa42d685ab039a 0x2f4c5ad888e97a7)) (q (w 0x2b8c2f581cd068e 0xa44e081cb186e 0x16ac2d68025006e 0x2f4e2e5896c8397) (w 0x21e2608c4950a25 0xcf43d84c258a0a 0x974176838c985b 0x311e17782b6987f))) (q (q (w 0x31de010849916f9 0x172c2be866509f1 0x98c61387f6993f 0x6242e58a62984f) (w 0x96448d4cbd849a 0x131468d4cc1920a 0x3246714cd789d2 0xbb417b82b719d3)) (q (w 0x179420042f78052 0x37c3d28d1a99f3 0x298a06fc2b30f62 0x182c62f4cff88d6) (w 0x2644692c6590d46 0x178c67f8d319316 0x2cb427284c5088e 0x34de25f853104c6))))) (q (q (q (q (w 0x335c3968c271659 0x20b43d18d37071a 0x14c4014875f0ea6 0x16ac02185950b2e) (w 0x27dc4914d378b5a 0x98c1f1872d1256 0x35061b8838b0712 0x1d6406f87c319f1)) (q (w 0x1cb461f831508c6 0xe3415982b706de 0x34dc130801b0716 0x350402185310052) (w 0x16b42ca85970b56 0x13042534c3f924e 0x200c40487bd0fba 0x1fca3eec5310bda))) (q (q (w 0x202626084c50fda 0x28ec3ec84c90c11 0x1ca436c8809094e 0x34ca67cc5310fba) (w 0x202626088090fda 0x248a61fcc3f0049 0x1b643868d311912 0x1d2c25f84c519fa)) (q (w 0x221c1ef89649a63 0x11ac44388a70482 0x22bc201896c9a6f 0xe0c6988d37111e) (w 0x1d2c014810f04c6 0x350623589229a63 0x2644634c65918d1 0xac41428d411316)))) (q (q (q (w 0x350e3a5836f17aa 0x1b641f285d3103d 0x131467e8d43070e 0x4443ad8c7d097e) (w 0x24aa6a1c74b01fa 0x43c6a1874b1a6e 0xbe448d4d438052 0x34c46a18b9d0c36)) (q (w 0xa40218c7d105a 0x21aa17cc74b0b22 0x43c3a582f90a12 0xa40218c7d101a) (w 0x1b64391874c85f3 0x21ae1c1884919fa 0x2dc436c84c90fe5 0x245a698c5e70e46))) (q (q (w 0x1d326a1c899083a 0xe0c4358d319a62 0x212408880fd0eb6 0x1fc2435c02918fa) (w 0x1d346a2c5e70bc6 0x21243aa84c11a8f 0x352607e811118fa 0x2492616c3431859)) (q (w 0x30b4158828518d2 0x132468d8ce31246 0xdbc3a685e716e2 0x31f44248755097e) (w 0x3f408887530f46 0x34c4014886b1a92 0x44407e875b1a92 0x21ae0148c7d1092)))))))) (q (q (q (q (q (q (q (w 0x186c48d872f0e99 0xbe4493886b04c6 0x10c63e88490b22 0x33fc54542f98052) (w 0x1994311486b89ca 0x327c4b64a8b8d16 0x34dc447898b16e3 0x124c25f810f10d6)) (q (w 0x21ae3a582f90b26 0x11a455681f10bb5 0x338c14e821b0992 0x1a2415b82b105a2) (w 0xdbc1c0861717aa 0x1d6c3c086d50dae 0x10c3a987a3105a 0x86e1318b770052))) (q (q (w 0x338c65b831d0191 0xac465080970f62 0x11941f783e5056e 0x2ddc10d838708c6) (w 0x21ac1318499093e 0x20b43f5810f0e96 0x10c3aa876d18fa 0x164c014811101fa)) (q (w 0x86e2d685ab05f2 0x1fc436c870f0e99 0xe0c2608cfd092a 0x221c65e8936853b) (w 0x16ac25f8d3a90d7 0x247402c85930926 0xc6415a805910d6 0x1b4c3d88b230c62)))) (q (q (q (w 0x4e43a687310e22 0x1f5c29989270eaa 0x10c2c98b2d0a06 0xc662d580290b5a) (w 0x3c412e8385053a 0x212408880fd0eaa 0x164c014804318fa 0x249c2d685ab05f2)) (q (w 0xfac591486b8436 0x140c3eb89270632 0x16b40218593165a 0x2ab63a685ab0052) (w 0xac455683f905f5 0x335c59685350a66 0x16ac02187530f46 0x1d342c980290b5a))) (q (q (w 0xacc6168ce285f7 0x1d5418c8aad07d6 0x1d4c3d18cd7124e 0x16b402185930052) (w 0xc6617d874d0b56 0x67c21f822b19bd 0xc6416982d10686 0x1dcc3e8878105f6)) (q (w 0x140c3aa87910f12 0x1e8c66b8b2d0a0e 0x16b42d580430ea6 0x3c443580290b26) (w 0x4440218c7d1092 0x16ac17c802901fa 0xbee087821b0b5a 0x16443c8cbd122d))))) (q (q (q (q (w 0xbec131860d056e 0x3c409c82f90b26 0xdc2d685ab0436 0x338c1594319987e) (w 0x1d543d88c2d062a 0xfac68b43438052 0x1d3418c8bd90686 0x31f442480fd0222)) (q (w 0x86c49380290086 0x164c17d849904c6 0x30fc2d685ab05f2 0x338c68d421b806e) (w 0xbee0e5837885f3 0x7c623481f103a1 0x9bc62c83f505e6 0xf9c5914319842a))) (q (q (w 0x3240fa846907ea 0xa415b82b119c6 0x65c0e841f5842a 0x1f5c0fa846317aa) (w 0x2cb4281852b0a6a 0x1e74697831919ae 0x1d6c00482150f46 0x8426e87810ea6)) (q (w 0xdc01482fb0b26 0x35c3a584590436 0x16b42d58043187e 0x7f4129890e83eb) (w 0x1ecc48a85510992 0x35c01481cb037e 0x94e2d685ab0086 0xc6621984390f61)))) (q (q (q (w 0x2a418e8ce30569 0xf9c0de87b103fa 0x1d5418c821508d2 0x65c5e040a98052) (w 0x2a42318bd5068e 0x94c2c98a57093e 0x2410a876d1a5e 0x13743c087550eb6)) (q (w 0xdc014801f04be 0x35c3a584590436 0x16b42d58043187e 0x72c47f419783ea) (w 0x7c20e5c4590436 0x2a467183f50126 0x85406b8029056e 0xd1c56e82f88127))) (q (q (w 0x1d7c3a987a30126 0x8424f84dd0f02 0x2ddc0e5859314ae 0x16ac02181f5032e) (w 0xa43a585ad01ae 0x24e10d8c3f006e 0x6fc3d9855103f9 0x327c49840a9838a)) (q (w 0x248a0cbc87b126e 0x6fe43c891d193e 0x1d34398870f1a06 0xa43af8849097e) (w 0x31da0e2c5930926 0x7120e5c4c509d2 0xbc417a843f0152 0x34bc13782d305a2)))))) (q (q (q (q (q (w 0x1d6c00487d10f3a 0x7c26e87810eaa 0x16ac02180d70052 0x21246a340a98b5a) (w 0x131468d87ab0f4a 0x270448041f18982 0x7c43c78af083eb 0xa449489270032)) (q (w 0x16b42d580430272 0x23fa0f8c1f50152 0x7c42f5892b184a 0x1d320f8c0f103ea) (w 0x94e3af81fd9092 0x10c0f885930042 0x16b406b85ab0052 0xff41f687b085f3))) (q (q (w 0x84c06481ef03a2 0xadc1588ce30516 0x1cc20f7c0290eaa 0x712109c71107da) (w 0xa43aa87b107fa 0xb441a141c58426 0xbe40f78213038a 0x14ac29985350fae)) (q (w 0x245968d2f0a06 0x840e584dd0f02 0xa405481f10b26 0x16b42d5804301ae) (w 0x1d7c2f581fc8153 0x10c06b802909ba 0x1c520e2c5ad0b56 0x2a40e28b6d0e56)))) (q (q (q (w 0x24e44f0880a838b 0x243a0f7c87b1262 0x7c62498a61104e 0x144a17cc82f10f1) (w 0xbe42648607079a 0x244248d2f0e9a 0x8424f875f0eb6 0x2a430681c50b26)) (q (w 0x35c2d584bf0086 0x30fc01b80290b5a 0x34aa049c0930436 0x33a415a40a98a06) (w 0x2c8c1a182b0838b 0xa40e2421b8052 0x111c3f9880e838b 0x16542cb82630a62))) (q (q (w 0x13141b68b6f13ea 0x290415684f285f3 0x17b4218852d079b 0x33f436c85d3103e) (w 0x1644406836d04c6 0xac414387b087db 0x118c1f783e50867 0xc9221fc36d070e)) (q (w 0x2f5421a828713da 0x12542238713016e 0xfb467e85930db2 0x1304262869f05f2) (w 0x1d7c41b875b16de 0x974131836d1936 0x165c2988b2c87db 0xa3c60d469f8b2a))))) (q (q (q (q (w 0x140c054896a8f57 0x1a7c3d587d7104f 0x10fc131825d07da 0xdb45b7874b1936) (w 0xfb63af880d0eaa 0x174c21fc3c5103d 0x2dbc0148d46905f 0x21ae260884906da)) (q (w 0xa1c17683c50f61 0xacc15b83870db2 0x295c274829d0fe6 0x131417c886b0b26) (w 0x1d6c3aa836d16de 0xa41f6875f1092 0x27d4131869e853b 0x25ae538887a90d7))) (q (q (w 0x1d6c1b68b6f1a61 0xa741f6875f1092 0x94a4e0c2630052 0xc8c05b49ed8052) (w 0x1cc436987110c62 0x1f5c147846d13da 0x164c59685030a66 0x98c12e83851382)) (q (w 0x21ac1f6836d16de 0xa40a88159053a 0x1b6410d87f29383 0x94c39283eb07f2) (w 0xa43ad836d16de 0x1c961a1843284a7 0x154417b874d07d6 0x94c51b87d7196e)))) (q (q (q (w 0x43c11289c1070e 0x1e441f6829d10d6 0x1d7c3aa87eb1092 0x55c0a880370052) (w 0x94e1b68b6f02b2 0xa76088826113e9 0xfbc1f28bd50865 0x290217bc36d070e)) (q (w 0xf2c1e643e5855a 0x174c2f6881f0a5a 0xf36087880d0b22 0xa1c52083170569) (w 0x12542898713016e 0x9741e6859309d2 0xada1e6c4c106da 0x10042c982ed09d2))) (q (q (w 0xf341c383c5105e 0x164a1e6c10f06da 0xf346a2870f1822 0xdb45b78cfd0db2) (w 0x209a1e6c4c10f8a 0x1ec21f6c75f101a 0xa741294433862e 0x174e642886484a7)) (q (w 0x2d6a389c46b1195 0x174c2fe85cd08d6 0x261454a88c48ba7 0x83c2e947c580c2) (w 0xad41d3874d08d2 0x164c27484e7018e 0xbc417980af0f66 0x9bc62c82d105aa))))))) (q (q (q (q (q (q (w 0x21240ab85a70b1e 0x1e743aa87730ebe 0x5443ad84c109ca 0x2dbc3d940af82b2) (w 0xac427483a50b26 0xf3c36c42d5856e 0xacc04a83a503a2 0xbec2c984e9092a)) (q (w 0x1164231834708ce 0x1d543c4876d02ae 0xb54262875b0fe6 0x9449484c1015e) (w 0x5440ac85ab04a6 0xdc01480930b5a 0x5643af88490e9a 0xa404985ad02a2))) (q (q (w 0xf3c1a0874c879f 0x9449480af05aa 0x5643af884904a6 0x16b40a880370052) (w 0x2be04985ab0982 0x2dbc36c870f1a05 0x164c2748b5f074a 0x24a43f980af0bd6)) (q (w 0x1d6c3ce8253004a 0x56401b802902a2 0x24c2d584c50b5a 0x295c5e487b2815f) (w 0x130405782d58932 0x24a40ac81510052 0x16ac1298025006e 0x1d32057c0930b5a)))) (q (q (q (w 0x140c5968593039a 0x9bc158828f0fae 0x1d6c3ce875f1092 0x7421a0c15902a2) (w 0x34e40d08ce30442 0x164c59685030a0e 0x1d543c48157039a 0x1d34014815902a2)) (q (w 0x1d7c42482f105e6 0xd04169815102b2 0xa42d685ab1252 0x143440f86d8879f) (w 0xa3c1d287d70fe6 0xd0416983cf0562 0x1d6c3af89290b56 0x16b40ac802902a2))) (q (q (w 0xf3e1a3874c8683 0x94c17dc45905f5 0x118e04985ad0b56 0x22d4487870713a9) (w 0x118c0fa82ab0f06 0x2cb436c85930e1a 0xa3c1d285030fe6 0xf3c6718b5f1a72)) (q (w 0x940ab83410672 0x1d7c42485ab04a6 0xa40a8875b0f3a 0x24c2d68159006e) (w 0x1a841b44341815e 0x9bc17882d10e62 0xa3c6718c2d0562 0x14cc3eb8d390426))))) (q (q (q (q (w 0x164c59685030a12 0x9449483410bd6 0x20dc3aa85ab04a6 0x5443ad879d0ebe) (w 0x16b40ac80370052 0x11a2137c0af0126 0x1b541d185db037a 0x144c3a687ab0442)) (q (w 0x2654671825f0f66 0x181c15d82b10ce6 0x21243eb828f0336 0x1ec2168c0290ebe) (w 0xdcc1d183a5064a 0x21dc285888e8683 0x143c2868503176e 0x223c042886c86d3))) (q (q (w 0x21609c8af512da 0x11a4107822106d1 0x1d7c40f83cb078a 0x14340a8802902b2) (w 0x1ec41f384688747 0x338c14383a70442 0x1b6430882b70562 0x143c3aa83410746)) (q (w 0x9bc16885510a9e 0x164c0a88159015e 0x94c0128929039a 0xdc01485ad0b56) (w 0x88423441cd8126 0x348c1588ce3074e 0xa40e6825f07ea 0xdc494815902a2)))) (q (q (q (w 0x16b42d58253004a 0x73613780af0126 0x1d32110c6db13a9 0x5643af8849039a) (w 0x24c2d681510052 0x1f5c350819a839b 0x21da168c75f106e 0x140c1b48bf30a16)) (q (w 0xb44042850f0a1a 0x9407881570676 0x9bc05785ab04a6 0x1d7c42481cd079e) (w 0x54401b802902b2 0x1b62042c0930b5a 0x1d320e6c3a90796 0x5643af8849010a))) (q (q (w 0x24c2d681510052 0x184c5678730810b 0xa3c25282b10e1e 0x1ec219dc5ab0fae) (w 0x97c30982870426 0x61a1a0c2b7056a 0xda612681f10766 0xda4440809d1111)) (q (w 0x13240f7834100b2 0x12fc09c833b0a1e 0x5443aa80f10b56 0x183401485ad02b2) (w 0x17ac2c9849313e2 0x2e1c168433b9252 0x9345db42d18fae 0xe8e18f887086d3)))))) (q (q (q (q (q (w 0x9340f883b30901 0x17640e841f18746 0x8a611480950692 0xdcc10987111681) (w 0x7c41f18229185a 0x143428784c903de 0xcec19c8bd905a2 0x17ac4f885930926)) (q (w 0x9bc30680850e96 0x24a425f8157015e 0x1db42d58253004a 0x1d543dd87910f12) (w 0x24c2d6815902a2 0x2442042c0370052 0xf240e840af974a 0x30b41b98b9b0752))) (q (q (w 0x34e41478ce30186 0x2cb428185350fae 0x30e01487550b22 0x164a0e8c4c105a9) (w 0x94042802105f6 0x24c2d685ab04a6 0x7d412685fe83e3 0x43401b830703e2)) (q (w 0x9404280210b26 0x24c2d685ab04a6 0x1c4462d87b683e3 0x144c3df86d90ff6) (w 0x7c46a285e30fde 0x130427985610a5a 0x842c988050052 0xe945b7828f050e)))) (q (q (q (w 0x21400f80190566 0x16b42d58253004a 0x1d9445a41f18126 0xd1c57188551502) (w 0x7d42f78af08453 0xdc0f881f58452 0xce408681570272 0x2140108593100a)) (q (w 0x16b42d58253004a 0xd1c20241f18126 0x1f2c3ff83d10ad2 0x14bc416882b0baa) (w 0x8a617786891746 0x1cbc4fd878b01b9 0x13cc1148c391002 0x7d417785930982))) (q (q (w 0x349c5b68b9d0da6 0xa3c1d28b6f03e2 0x164c19c8287074e 0x7c402810d0566) (w 0x9404280190042 0x55c0ac85ab04a6 0xa404985ad0272 0x11ac49b4025806e)) (q (w 0xdb44934085927e 0x2814042409396de 0x20b461340dd86f2 0x7c625183710ebe) (w 0x7d648789131169 0x21b44b685610a41 0x8a664283df0bfe 0x2be2129cd411255))))) (q (q (q (q (w 0x1a2c4fb83e305ca 0x1254263844684df 0x28c41e989fc85a3 0x187c18286e715de) (w 0x1a2c37d86651516 0xb5603087171592 0x144c2d7815518f9 0x17c407e849505a2)) (q (w 0x8dc44842e58be6 0x24741ef840305df 0xc1601e8d3485f7 0x144c63e81550b5e) (w 0x21e219dc5f30be2 0x126424f833b05f6 0x330408782630052 0xaca17dc26316ee))) (q (q (w 0xbec49543498072 0x16bc020834885f7 0x15fc4434305860a 0x2e740f8434990de) (w 0x98c2ca85970716 0x94c131830505f6 0x7c601b8029004a 0xbee12e83f70719)) (q (w 0x14dc1e2c3710ebd 0x165c3fb838b0946 0x16ba1e4c2630b2a 0x15341e7c5f30f02) (w 0xe2c1e484a306e2 0xf2613180290b2e 0x1d3a1e8c36f0435 0x1f7440185af02a2)))) (q (q (q (w 0x3821f3c5310bda 0x18d43f9440582a2 0x144c14386d90aa6 0x1d7c05b881d05f2) (w 0x1014004875b0d3e 0x2dbc14e83e90382 0xdb41c48c57195a 0x9742ca85970a62)) (q (w 0x165c62b83e713ea 0x32b45b7829d0b2a 0xf9427842f986da 0x15342a483ed0862) (w 0x175c40d85f5103e 0x9743d585270db2 0x43c5b7895305ee 0x3f43aa875b18fa))) (q (q (w 0xa41b68cad05f2 0xa3c3eb43e5853a 0xb942d783ad07cf 0x3f41b681570be6) (w 0x18d419186a088c7 0x33f43f9828f08da 0x141c2eb89810db2 0x20dc1b68b6f0a1a)) (q (w 0xee45f9818688cf 0xf2c40f43b990f6 0x290431a85270db2 0x10fc36c43cb86da) (w 0xa3c1568527070e 0x154c1f684f10796 0xdb42fa854d0a92 0x10bc66543cb9036))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc147846d0c6a 0x175c4c086d919fa 0x43c1e5850d0a0e 0x118c07e875b18fa) (w 0xfb6014836d16de 0x16bc1d683cd07cd 0x43c1b683cb02ae 0x2a407e875518fa)) (q (w 0xf941f685930ba2 0xbe463e880d021e 0xdb4656829d004a 0x1ce217cc02903e2) (w 0x7f21e5c7430db6 0x1d5417b802918fa 0x98c4fa80fd0eb6 0xa745b78cad05f2))) (q (q (w 0x7c601481f106da 0x249c22383cf0a25 0xa41b88b2d0ebe 0x20440a785f483fb) (w 0xbde28987bf0ebe 0x129c31a82ad09e1 0xc9217cc7e10a4e 0x18d21e6c2af055a)) (q (w 0x129c3ec86090516 0x1edc22083cd09e2 0x154c2f982f90faa 0x16bc17b85490aaa) (w 0xfac3948cf90db2 0x2dbc1c5838904ba 0x179c3a58ae903fa 0xa42cb8c570b2a)))) (q (q (q (w 0xad419e856883fb 0x17c3fd828909e2 0x28ec3df89fb098e 0x2a045e88b1c8513) (w 0xad425387db185a 0x16bc01c804109e2 0xa242a685490be6 0x974014836f124e)) (q (w 0x1f7c3f9428b860a 0x1042788635094e 0x16bc2a485530072 0x1ca467c82890db2) (w 0xa2c5b7838907d6 0x2ba40fe830504ba 0x165c62b85950bce 0x37c0e341fd8052))) (q (q (w 0xdbc1fc8315124e 0xe3415982b70dae 0x4130801b0716 0x165c62b85e703fa) (w 0x16ba06fc0290b2a 0xcec596878119ae 0x164439886710a66 0x1d4c3d183810daa)) (q (w 0x3f40888383060a 0x1e044ab41c78052 0xc143aa833b1a8a 0x179c01480fd0222) (w 0x71c2c9892703fb 0x1b620e3c0df0706 0x16bc1688cfd0bae 0x44401482e50f02))))) (q (q (q (q (w 0x189a144cb6f01fa 0x2c0436d86e70d1e 0x18c434e87450e7e 0x12fc3eb81971646) (w 0x100c498428b8052 0x2fda18ac87b1136 0xe06383860b0d46 0xa41428b23124a)) (q (w 0x247459983de879b 0xf340e28c2d10f2 0x16bc0f581f7062a 0x1c3436987110516) (w 0x96c12e83850e62 0xa2e49180290eaa 0x16bc18e81eb0191 0x346c26682b100de))) (q (q (w 0xfe43da821b0686 0x17d4145838707d6 0x1e8c3a787630eb6 0x14cc29a80290ea6) (w 0x129c28185070a56 0x1fac40d874b0512 0x2ba40148c7d0fc2 0x71c5b780fd0222)) (q (w 0x1be06f85910926 0x1b743a18445122d 0x181434086270db6 0x17c42eb86d90e62) (w 0x1efc1728c068437 0x2492144c1111476 0xc5422287430e0e 0x1f6430486d90e1a)))) (q (q (q (w 0x1042788635094e 0x154c2f985af0072 0xa4144854d0a92 0x2472144cb6f0222) (w 0x125443c88990806 0x2ba4491821b0512 0xe143a5825b0926 0x71c2c8806f060a)) (q (w 0xdc01281f101be 0x56e0ad85ae80df 0x144c3c2854d0be6 0x4440148c7d0012) (w 0x17c277400981fa 0x8ac0fd421b898e 0x27ec0cf833d062e 0xad43f786d90e22))) (q (q (w 0xf402284cb007e 0x1e4c3c581550b5e 0x17d45b780290a26 0xa46a287bf1022) (w 0xfe2f385d116de 0x1a8c06283691111 0x1e443a28097044a 0xc543f784450eda)) (q (w 0x10431a87230db2 0x154c2f985af0072 0xfc2a685490aaa 0x974004821b0e96) (w 0x164c2e885e703fa 0x3f40e38b6f00de 0x9401b80df0222 0xf4201fc1f115d2)))))) (q (q (q (q (q (w 0x181c4d086d90d0a 0x14342eb85af0fae 0x7f4004878114ae 0xf2408880fd0676) (w 0x98c4f88b77060a 0x9401b8029007e 0x1d7c17c403f83e2 0xbdc0a885490aa6)) (q (w 0x1ca467c86d90b5e 0x27d462b83890bce 0xa7457485950b2e 0x1be1b68cad16de) (w 0x71206fc28f0c69 0x2dc1438a41062e 0x1dac1b6825d012e 0xe1a0cfc0290e9e))) (q (q (w 0x1b64388819f0e52 0x1d2c11280df0a4e 0x15542a985f309d6 0x179c6a2854d0a92) (w 0x31f45b78ae90b22 0x3f43a7878d0eaa 0xa41b68cad00de 0x1d6c233419f853a)) (q (w 0x1bc63e829d01fa 0x17d20e3c36d195a 0x102411c41fd9036 0x1c1c454874710ce) (w 0xc4c21780610e86 0xabc15680b7064a 0xdb4014838704ba 0xac205bc5530aaa)))) (q (q (q (w 0x1ed41438a41062e 0x1c4405b838507f2 0x149c1dc86d90e1a 0x37c09c805900d6) (w 0x154c25385af09e2 0x7f4281854d0a92 0x164c3a58463038e 0x31f43ad87e1033e)) (q (w 0xa403780f101fa 0x2ba41bf8025006e 0x32b45b7829d03e2 0x2902037c03f06da) (w 0x1ed41438a47062e 0x3f41f583f90eb6 0x1bc13189f5070e 0xdb414e8b6f195a))) (q (q (w 0xfe01481f1007e 0x16bc56584e916e9 0x2de3ce837680df 0x3860ca814f01c1) (w 0x2be4680871b0ec1 0x26c437d873b0e6a 0x1e720a7c061121a 0x13c45af84a70fbe)) (q (w 0x15242d780390082 0x16ba0cac0010a9a 0x131c02f8b5f0082 0x6543f68a3b0f3a) (w 0x132c464419f8002 0x86c0aa8c590b5e 0x3ec08687b3060a 0x1efc393879d0fca))))) (q (q (q (q (w 0x339a0e3c5910fda 0x7c62f885f3033e 0x35c3ce87a900dd 0x2c340cf8a3b00df) (w 0x17c42f9802103e2 0x1e040e585ae83fb 0x1bc0e5c0210052 0x8424a819f0fda)) (q (w 0x840148a3b0052 0x224445888a080df 0xa2e376861e8513 0x1eca156c3df1239) (w 0x111c68542af81f6 0x254c2d7828f06ea 0xbde0ab85f315fe 0x3860f8837501c1))) (q (q (w 0x261a17cc69d01bd 0xbdc18ec98d0702 0x2bfc142828d051e 0x16542cb853118ae) (w 0x126c0b884cc8677 0x1efc07087e50006 0xcec057819f0e4e 0x315c0ab85f30b5e)) (q (w 0x2be2ca85970a62 0x38638386b11461 0x32243e241719472 0x1c5c39c8735061a) (w 0x196430f433b8dfe 0x154c06f833a867b 0x261a1bbc54d0687 0xe161bb8c0b08d6)))) (q (q (q (w 0x24e21dcc1511669 0x1bfc4e589bd02e2 0x6c159417180c2 0xace622875f0046) (w 0x14c462b838506f1 0xa405785950b2e 0x302c2a68228870b 0x8a646582371326)) (q (w 0x2bc1c283c9911e 0x16542cb8c570a62 0xe0448740af8052 0xb443eb4385921a) (w 0xabc0cc43cd8042 0xe1418e83cd0b26 0xee4142828d051e 0x16bc014843715fe))) (q (q (w 0x3ec168431d82ae 0x10742e58897120e 0xf3e48887390dca 0x1ce42f4841d112d) (w 0x1c5c1e78593038e 0x244448689010df6 0x20221e7c02910ee 0x28ec06d83b90876)) (q (w 0x16bc2f885f303e2 0x11ea1e8c02102ae 0x1841d9824d05fa 0xc243758bba87cb) (w 0xecc4f183950732 0x1bfc0cb82ab082e 0xa41e8849500c2 0x55c2d783cf097e))))))) (q (q (q (q (q (q (w 0x3c42f985f1063a 0x24ea0cbc493015e 0x24621f3c88b0a0a 0x164c0e389cb0bd2) (w 0xc741e783e7032e 0x17cc05780f10052 0x65e0ab85af0be2 0xa1414783811321)) (q (w 0x12545b8431d95fe 0x16bc25f849307a2 0xf3e4c5899302ae 0x71c2f48b8f07c9) (w 0xc7449f83cf0b26 0x264c48a888f1316 0xa42f985f1032e 0x2d7a0cbc0af01e2))) (q (q (w 0xc7614681c7807a 0x56414681c70b5d 0xde20e3c7970ea6 0x2b2c19d43cf807e) (w 0x1f8c14784cc87a3 0x1e7c3ec831d0566 0x141c2888981094e 0xa42d483d107cf)) (q (w 0x2e4c3a243d18042 0x37c319869d0dae 0xf4419d83ed851e 0x13321e8c03f004a) (w 0x2dbc1478c0b092a 0x54406d8c450b5e 0x20540e387e9000e 0xa41e885f51022)))) (q (q (q (w 0xddc010803f004a 0xfc1298197015e 0xdde1e78037004a 0xebc36b8435174d) (w 0x209419d828f075a 0x15342d485f5102a 0xd1c59c433b8ba2 0x20440e3810d100a)) (q (w 0x16bc06b85d10bea 0xa40cb85930676 0x164c19d8343015e 0xfc129819706ee) (w 0xcee1e78037004a 0x2d7c1a1c2850701 0x131c274874f0f2a 0x71c40885f507ce))) (q (q (w 0xd0c62243779316 0x34f21a1c98b06ee 0x132c5658c4507ce 0x16a41a18991051e) (w 0x96c32c86248687 0xdcc1d28bd50562 0x2644293860b0db2 0x24544c587031326)) (q (w 0x17d42eb83ed06ef 0x71c3af875b1022 0xd0c2d780d702b2 0x124c19d81970052) (w 0xfc12980af0042 0x1cfa1a1c037004a 0x1c1c35183770e1a 0x35c4c8875f0eb6))))) (q (q (q (q (w 0x154c0ca85af01be 0x841a185030a9a 0xcec05780290926 0xdc012803f04a6) (w 0xf7c56c896c8687 0x1744114852d16b6 0x232c11b83430b26 0x65c014833b111e)) (q (w 0xdc012803f04a6 0x7d60fa89008677 0x265a19ec60b0679 0x184173434380c2) (w 0x29e03080a685cf 0x29721bbc0610891 0x18452143cf80c2 0x1036030840c87a3))) (q (q (w 0x102221fc06114d1 0x184528440980c2 0x11260308aba8883 0x5aa231c0611529) (w 0x184573416b80c2 0x13260308a3888cf 0x2a8a273c06115f5 0x18400744ef80c2)) (q (w 0xc0e0308302801f 0x52009c0610025 0x1845dd401580c2 0x142e0308bec8a0b) (w 0x2efa17ec06105f9 0x184546450d80c2 0x13de03084f68a1f 0x2b82290c06117f1)))) (q (q (q (w 0x184631452f80c2 0x153e0308a548a6f 0x279a2a8c0611945 0x18464b456980c2) (w 0x82603082088ba7 0x2ad22eac061152d 0x18453245d980c2 0x18603088cc8bb7)) (q (w 0x2dfc61682eb0f71 0xc7446483730f32 0xf341688cad060a 0xc7601081c70fca) (w 0x1c8419d871701b9 0x1b6206ec2a9007e 0xdcc0e643cd86e6 0x17be5ca86d8839b))) (q (q (w 0x1a8436b83230751 0xc8e14780df0c66 0x18c662287cd0225 0xee2344cb051319) (w 0x1d7c14380db0bde 0x17be3ea80210566 0x44c34382130f5d 0x18243bf882d0db2)) (q (w 0x1e743cf879b05d6 0x1045af82b50f2a 0x1c263805f0b5e 0x2dc36c405f860a) (w 0x129c3ec87df0c12 0xc14003802100be 0x19dc2eb806e80bf 0x94002819500be)))))) (q (q (q (q (q (w 0x16441548253007e 0x1b642748bb080bf 0x72c06b80db0b5e 0x84154803f000a) (w 0x1f6430486d8816f 0x2dc62084a701b6 0xfc012806f0bae 0xaa412980050052)) (q (w 0x1e02037c05f0042 0x255c05bc02901ae 0x249c012805f00de 0x17e15480050042) (w 0x16bc020803916bd 0xc1462c88c900df 0x2dc26685ae8397 0x20543cb87e90396))) (q (q (w 0x141c24a85f51022 0x94002805f0a06 0x17e01082a9007e 0x6f60de81c303f5) (w 0xe54274c3b310f1 0xf7c4834609887e 0x7bc3048877143a 0x44c10987590626)) (q (w 0x1e543ce82eb0efe 0xf40228b5f056a 0x55412d85af097e 0x1a860788007060a) (w 0x84c6718c2d0191 0x7dc26e8b7d0eaa 0x32601480d703d6 0x3242d784bf037d)))) (q (q (q (w 0x125429985350d42 0x249c02f81fd0a56 0xa424985910042 0x1401f8253004a) (w 0x1534037405f8552 0x1ddc3be87bd0f36 0x1c0008113124e 0x1534605406f8052)) (q (w 0x2de01480b70b5e 0x1efc3ae854d02b5 0x7c68d87a30f52 0xa405b80030032) (w 0x2b6a001c92700de 0x2de0148c4b01b6 0x2dc00c801f1a35 0x249c6a287a50fde))) (q (q (w 0x179c03780030be6 0x17c2c985eb0ba2 0x14014803f04a6 0xf9a001c2a9004a) (w 0x5640cf85af098e 0xaa4014803f004a 0x19642c0850e80bf 0x24e442c87070d46)) (q (w 0x61a037c9371172 0x2ed205bc3b3049a 0x212c2e680c9847a 0x1bc05b815b90e2) (w 0x2ea20dfc58f0b4e 0x7ae45a890f08a2 0x164035806f037e 0x1409c83a516be))))) (q (q (q (q (w 0x6fe15484e5007e 0xff439882f5188d 0xd745af82870f6a 0x1b641b981bf0b5e) (w 0x149c28987950bae 0x1d7c3a7875b165a 0xa401f802500be 0x2dc0f541bf8552)) (q (w 0x164035806f02b6 0x4e4037c4e5189e 0x15340ca85af165a 0x169c2c780fb037e) (w 0x940028029007e 0x164400180f10552 0x1a1c398415b8042 0x20a422182d30782))) (q (q (w 0x1b6429387ef0faa 0xee41438c0b0bae 0x17c62580db188a 0x56c66385af0a9a) (w 0x14014803f004a 0x842c880030552 0x1cc41f183e480bf 0x19dc44589111276)) (q (w 0xfc002805f0ce2 0x17e2c880f10552 0x1d1423d86b1155d 0x26dc1d9815b88a2) (w 0x65649f89911196 0xfc02f8915111e 0x17e06e82a9000a 0x12243f481cb0bdd)))) (q (q (q (w 0x204440a881b0f2e 0x141c24a80210bea 0xfc012805f0a06 0x17e00182a90052) (w 0x10fa0dfc9d71271 0x9341f2847f0656 0x1c1c44481cb8766 0x11ea0f5c74515e6)) (q (w 0x7ac1c241f7882a 0xa14217870d037e 0x36c62283b90db2 0xa458681f10fe6) (w 0x9401f802101e2 0x17c0ab82a9000a 0x1c0c51f41fd8006 0x24ec39883b306d6))) (q (q (w 0x222c4888b6f130e 0x1b62169c6710cee 0x10bc3f281eb0912 0x1c06d83b9099a) (w 0x17c42f98029063a 0xb4c0fe849503de 0x3c42c88025032e 0x17c0ab85af097e)) (q (w 0x1401f84930006 0xa141c241ef8552 0xb4c18e81ef188a 0x17cc2f881970b5e) (w 0x942c8805f02ae 0xaa40028029007e 0x245202fc00301e2 0x17a42f38307032a)))))))) (q (q (q (w 0x142e880291816 0x374154803f004a 0x18f20cac05f0b26 0x196c2fd818909ea) (w 0x278411b860b0e0e 0x24dc45c89391262 0xe0444441ef90f6 0x7bc1c28233110e)) (q (w 0x20143e68339050a 0xa401f85eb198e 0x13ac2c980f1000a 0x16bc09c854900be) (w 0xaa401281950a9a 0x65428183c90006 0x174406e80050052 0xaa4012805f0b26))) (q (q (w 0x7be1c08938832b 0x10bc0f541fd926e 0x3c406d83b90db2 0x8ce38883cc83d7) (w 0x644028c5b09e5 0xe140f581fc863b 0x8cc3da831d0226 0xa1414682871a16)) (q (w 0x1dec3f787f90c62 0x179c6a28b0d0f7a 0x17cc0cb85af0bd6 0xa401f819502ae) (w 0x17c2c985d1000a 0xe15480250006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150192940346546564883274640203797),(2,6198574430962116272153),(4,144295509982560145972425375716587975385094),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(18,6198574434810541547561),(20,67),(22,65893393982529255817584773),(27,756661917842055193),(31,6198574430962116370473),(40,1769677),(42,1108004270019068039),(45,454899300049461268),(47,2109623168774143548345054157676565),(48,1139545958608519357),(55,1311974833918151554977419004792210256393564587002645692440),(66,105561438584896),(72,4612176961917619044372),(73,876597),(77,62871706577752443885592712),(78,1040442028130336904),(79,14027448510),(83,4422080338314117699579800034803847),(84,1567320846287626268),(87,168797335985206877054085590262181372559380),(90,1949907),(91,7121258448107148050568),(92,70126220906302428560302276),(95,64685353638152063490916502),(97,43611093930717629310663517323592668879317567719588281864289304580),(100,118760209113233),(101,192420910833694),(103,1139531116745236680),(110,9334520930639700205609),(111,4058752127206894788649),(112,16980435119),(114,139104731127967),(116,1112492474403037348),(117,5839020054),(118,139103590424749),(119,7748447747163028619411),(138,130857722839185),(140,1031441426146336915),(143,3210116305032505958425),(149,1031441426146566297),(150,1031443076219117701),(154,954848893111279751),(158,34088551653395),(163,14647012062339038109700),(167,626456904327923993936141254708),(173,69822587354719134703411324),(178,1098997070629601427),(180,117658348617879),(181,869295894964830367),(182,117658348609669),(184,139100368453696),(185,105565196886068),(197,1139516270988230684),(203,168797335985206877054085590262181372616728),(204,139100368437276),(205,495452590638030889),(206,10404369016175280226331),(207,1182081069604039135981493164435869549675749383),(212,73752924434039987816964244),(214,279253417023758361),(217,139103590383803),(218,1040450275608510671),(219,67076786413621),(222,18740600846431277616898062),(223,1126005472710410304),(226,9500652770468108066127486679072313332726499426308),(227,65300434911147076458994229814000500740),(229,8818412966427000774804),(230,53880029634598),(232,141574247907337292753549031664864257523718),(233,837758051981418645),(247,1031429878925017152),(248,9683608122196288541085926395508425866568123170820),(250,9334863205309348216862),(251,7121298997548305088669),(260,48362899556350420787052692),(265,563009333223710749),(269,3837314620635906121735),(272,137455396724895),(276,41873785382934774021415814618952310814),(281,68726053888055),(284,106115489849489),(292,1031430430090764457),(297,8322318390),(298,3837251556495415607321),(299,16980082861),(300,16979435581),(309,10773132750418941878276),(310,10773348923201055662084),(311,1139536612959887380),(324,702645659341406236),(325,9261364533069216522436),(328,463926292795170823),(330,463901001544548359),(331,17282053276050488806794382342292029444),(332,10847144907794660253702),(333,10847144912192706764806),(334,382836208453361669),(337,8560329705974398263431),(341,869278299288141848),(342,87971198468150),(343,262471398990104467994314973190),(345,8295763045718387087059775989792774),(349,3837386668332997222408),(350,73751411787513494880026761),(351,73753072026006976002859156),(360,2150158273491421285300415744196626),(361,366468034508389160850261704728),(362,139103590490308),(364,8412584591856715931801),(365,1806001728584532012),(368,1035941177416278183),(370,17614197988489741427524116663320698901),(371,12483674284),(375,725165312181518364),(379,9683507755230271207883646823065028551208243290118),(380,8818012098223959105577),(381,238715522013962260),(382,7121303501147932459156),(385,76472970675218802156044448),(386,468422192754098183),(387,684615316571127832),(389,7969961801733610045575),(394,864730715168931864),(396,14610298723676822274079),(399,106115489988767),(401,110620549881419548343066665),(413,415985333737669000999306010665),(414,1099008066954502340),(416,4415717708106904416096414770383984068233764872),(417,12953575596),(420,5131979532140876327432623478767640),(424,307041168638452088749129302044),(436,106113140326416),(443,106115691282591),(444,98964368818228),(448,15504023718),(450,810739199237718068),(455,130618134431408136),(458,846777897163456660),(463,9334921797192333394068),(465,7121289985949056614424),(476,47832917008403),(479,9335079428127295185064),(482,15089733919010300411908),(483,20605184105319087844116563759236022276),(485,139104999686332),(487,9298230997419579277484),(488,139100905914525),(494,16510312603),(495,13490192537),(499,637592982562721881297641930293316191380938061627326275588),(502,468430990793433129),(513,13490167961),(514,3209981194294503047187),(516,106115557081245),(518,103915996954781),(527,7084401004151520624668),(528,8781695134059420057773),(530,32989040254996),(537,14610298722576975142956),(543,106115557138606),(544,9298230997419579539660),(546,106115690315806),(547,144294679154210597108698960016868626284550),(548,869298094524858527),(550,495453140528439366),(559,1107991623957209245),(561,15503556767),(563,139101174472878),(565,2072805),(566,463904850171043881),(567,3837283095438514528281),(569,3800308532600386084889),(577,80273342496835),(581,108311694327940),(582,109411205955716),(583,116008275722372),(584,124804368744580),(587,4612154448320548937801),(590,3837377671030823256069),(592,17614339965356967173698035830191546393),(594,140213118500505720982149428001397092171780),(595,11953940561512800755716),(604,954875284611965060),(605,1026932878649892996),(606,1026937276964839556),(612,139100905971886),(615,139104597410003),(618,968384434159108228),(619,16980435134),(623,963883583378350214),(624,1035941177416278150),(625,1035945575462789254),(627,135251608567967),(628,869296445055221784),(630,184665178586120209),(631,7121298997548305088657),(635,106115221594272),(639,972888033719558280),(642,16510361772),(645,8412697195593711812805),(646,12953534641),(649,15053020595190753755202),(651,112709740839044),(653,139625333820366856),(654,113809252466820),(656,139101174489269),(657,120406322233476),(658,468430992672546863),(663,15503728817),(667,58337607600939420448153748),(671,139101979844796),(677,468430992672694351),(679,106115221414045),(680,1139548161054335150),(692,106115355779241),(703,626466878777736689401308840084),(710,137453651599507),(716,454914145603756037),(718,118761551593620),(722,1139540462594072724),(729,118761685827734),(731,7969952822025367494789),(734,125908511531209),(745,119860794826887),(746,981897982156251301),(748,869295894964846749),(749,1040433780048076967),(751,14698561690),(759,4560643966848959231701267347828882716636651526),(772,58337349301477045585756184),(780,2150185508172285532132468093820948),(782,14698586266),(785,1062977070777794724),(788,391843406298685460),(795,33551602609416438540681262),(799,1108012515215138985),(810,3726625152843020312601),(817,127557242003632),(823,262474724200294771623815618598),(828,17613609726801645310645872814238875652),(829,1837536825003573292),(830,454896551270432809),(831,55531042054164),(833,292764215704543257),(836,16979419238),(844,201218077605927),(845,1135037413527748780),(847,247613700187371261035693522948),(882,14497095833),(905,125904685596702),(906,68174016331828),(914,36173347605004798216156109762231513391728762601476),(915,307041169708493860410606764060),(923,137454927274174),(925,16980476092),(926,382838957635182617),(930,1949886),(931,1035914782559625239),(932,1126035162276544687),(935,1751936540138848260),(936,47833453879321),(937,1769950938648330244),(938,1787965337157812228),(939,8412616103304641421340),(940,1751958533056086060),(941,1823994134176776196),(943,1842008532686258180),(947,3252489),(948,564558995263407838805146959896),(951,3285261),(952,11732629165626513375262),(954,3350799),(956,3219733),(957,3252501),(963,833250047998459944),(965,3350811),(967,869278844346335260),(969,3350817),(976,3186983),(979,3285287),(982,1769972931565568044),(984,1783483730447679532),(985,2150165700526935801809428260470790),(986,1819512527466643500),(990,14352044320389790793794),(992,963886881443127448),(995,810694665794953237),(996,1044953874296258756),(997,3350845),(998,468396903785209861),(1001,32038895686789422668677150),(1002,3350847),(1003,252563344724350999821138575364),(1011,3252551),(1016,14610298737421724516418),(1018,56631627399206),(1019,3984965149811403989012),(1024,555361594152593699966346006912925086269446),(1029,1040450274668888260),(1031,53882311630898),(1035,3318111),(1036,139103791849648),(1039,1837536825943212090),(1040,1819522427433730106),(1041,117571947095157761389420610),(1047,1837536825943236669),(1049,80273342496875),(1050,756685010740740136),(1052,1026900988382969956),(1053,900800198816596040),(1054,954843394345042004),(1055,864771401797632064),(1056,1134987379439861884),(1057,963850593599782998),(1058,80273342496822),(1059,1035908187637710950),(1064,1108003719927611415),(1069,118761216024729),(1070,657604719426961424),(1081,7416419872882147139732),(1086,1108005919353659527),(1087,684627416702812184),(1094,391843405828792327),(1097,1130537661184376980),(1102,106115019800630),(1103,139102718173332),(1110,1393940871581444104355520597332455419044478980),(1112,13490184345),(1117,7563957791726800871560),(1118,711649014467035166),(1124,807168341448865030987638505513),(1127,139101979811997),(1128,65289410611503914898604180),(1129,117111948648608),(1130,810728206269186100),(1131,14295834784),(1132,1076475223330054278),(1133,56631627014151),(1134,125908377288905),(1135,869294244422172825),(1136,8449455565305607004329),(1137,1031423831812808851),(1141,3837386693622771343398),(1142,391848905400557599),(1149,15089756444154457636868),(1154,3984965149812410720297),(1165,3837377668281373466665),(1175,1134992872366907445),(1182,391848903789715476),(1184,9261130317297867784340),(1185,125357748199465),(1187,2150098844208105591415719610859524),(1189,8449581680390435315848),(1190,1062977069301235887),(1191,1049465172316979241),(1192,74357424381469331744735432),(1193,391848905400533023),(1196,382838957366747165),(1197,623990997887383082222459519124),(1199,130857454837965),(1205,864730715168948248),(1211,123616465476724470424158212),(1220,828761848245551165),(1223,1035927428419862556),(1226,468429893161099341),(1228,382838957366747161),(1229,9002880402216092672153),(1230,118761685926086),(1231,382835107532316694),(1232,59380540940324),(1233,34088551882774),(1234,391847256133115935),(1235,16980476117),(1236,118761685926038),(1237,47833453879327),(1238,270245118056046617),(1239,1044945627757707400),(1240,1067452076055625780),(1241,1067469668241670228),(1242,139104798802156),(1243,1134995625105424414),(1244,7969822189595405762696),(1245,833265447134036008),(1246,16980541628),(1247,138554036224207),(1249,1769673),(1250,977373488384475176),(1251,58034342988713709598670856),(1252,16980082869),(1253,16980123829),(1254,16980025517),(1255,13960224925),(1256,119307279958088),(1257,119307279974472),(1258,137455463833759),(1260,73753182891143743537709225),(1261,833250047998476328),(1262,833201119059836952),(1263,833265441161150488),(1264,977386682523910208),(1266,7121168378863580069916),(1268,6825997952931338715164),(1269,954869236693827668),(1271,869298094524932256),(1272,68726255427661),(1273,977366891314610204),(1274,30240126828564),(1275,16980418748),(1276,139104663273524),(1277,262470492037476332793191841836),(1279,869299194305118377),(1280,129757942775983),(1281,1139538264442929327),(1282,139104999710901),(1283,869295894964723865),(1284,134154848739476),(1285,106113543618702),(1286,1139548161054711981),(1287,139104999612573),(1288,6198817625339981004823),(1289,1139529467276443796),(1290,833250047327371304),(1291,1286289),(1292,16980222140),(1293,16980025501),(1294,810736453880905780),(1295,963858841211682880),(1296,5704917069),(1297,14496817305),(1298,139102919516314),(1299,16980287676),(1300,118761215746201),(1301,1071984268623323333),(1302,1139538263033618601),(1303,1108005919353659542),(1304,16980558062),(1305,900803498021822473),(1306,17614360265099242864697709635766894596),(1309,2150183033198643116711202311913476),(1310,1126020317460029597),(1312,34088551882790),(1314,118761685434515),(1316,8412616123095850721344),(1317,869299193499615293),(1318,864738961506115607),(1319,130857454665901),(1321,16845750444),(1323,55531511914569),(1324,810733700538114069),(1325,869298093920936096),(1327,139100368060444),(1328,8412616116498780954676),(1329,1026930671908069430),(1331,4058752127206357917734),(1333,120410617405597),(1334,9002839869819446468756),(1335,382835108740366361),(1337,756683907134595081),(1338,9335097462319832473764),(1339,604186074354943536044875022504),(1340,126459138875433),(1341,7895855029175781105673),(1342,68916667879366644722335772),(1343,292764214899236889),(1344,83564762955792),(1345,105007051751446),(1346,711616573504430103),(1347,8560320698775009263749),(1348,238708374114467845),(1351,8080520668986331078804),(1352,9999974485),(1353,135254360367254),(1356,10134151238),(1357,7084252354570109820981),(1358,1695934),(1359,126457260343401),(1360,130857454641328),(1362,702608274738061333),(1363,68725181227028),(1364,72241914774010535626440844),(1365,1040451924943102153),(1368,8412616123095850680340),(1369,73752887558569537844977832),(1371,16443564239),(1372,118761014763680),(1374,14497210528),(1375,4612154448320213319716),(1376,75564874335441879278280861),(1377,846777897163235461),(1378,126457259827241),(1379,127008023060648),(1380,139105000005820),(1381,56630687899670),(1382,869299194036617369),(1384,1022420481855627428),(1385,1022418282630906004),(1386,130306625085600),(1387,130857253281968),(1388,3837283095438514528273),(1391,454910296507981849),(1394,968380035106078879),(1396,68725181423645),(1397,1135011022027219100),(1398,9076870068535266418886),(1399,16510337196),(1401,135248185057302),(1402,1134993975838171159),(1403,869295895300382880),(1406,9298185943824139460677),(1407,391848905400434719),(1409,46733808017437),(1410,2072807),(1411,8486403092793753395252),(1412,129757875667113),(1413,1139545958541377694),(1414,122407650373614628820762655),(1415,7859141737249454235781),(1416,1026937276695650388),(1417,1769679),(1418,1026930678283706420),(1419,1135032463845720169),(1420,1040457420756091049),(1421,1098995421160833093),(1423,564558995374146874239064711321),(1424,3726656680789190877209),(1426,16980558014),(1427,454892702778163205),(1428,9298064320795677220887),(1429,17614360195766137003243353391516139524),(1430,247610980104290664207699984388),(1431,1139531116677685405),(1432,50583239368729),(1435,70126147096801536703266948),(1437,16980304062),(1438,382823562593116179),(1439,247715573772001300),(1441,139104597016763),(1442,139102650900639),(1443,468430992672219143),(1444,1067478469435760805),(1445,1044953874296242312),(1446,562980193548083220),(1447,981897982156210240),(1448,3837377677628564643848),(1449,139102919237789),(1450,247725470047715335),(1451,869298093987987615),(1452,279253416822431769),(1454,109961900785680),(1455,722988418703555085364703068164),(1456,6174711875),(1457,58035376132517817715196052),(1458,139104127295679),(1459,4612068860133533720601),(1460,37480722203628425615786028),(1461,68915892976490216644214812),(1462,3984965149810598518789),(1463,876594),(1465,4949482416688578056024804088381572),(1467,58830852235300),(1468,3837283095438648614929),(1469,7121289985949593681950),(1471,30239858483222),(1472,247725470584791078),(1473,941309501624598536),(1474,463918595274121235),(1475,468430992873758767),(1476,905322491416150068),(1477,117661972562072),(1478,262473514684107295087332081684),(1479,869298644079050780),(1480,247715573772001288),(1483,127558852673712),(1484,486445941273698372),(1486,468429892825489444),(1487,1139514071965794452),(1488,68915413234997875259736116),(1492,1892542),(1493,134702322122836),(1494,127008761372873),(1495,3837386668333064380454),(1497,4612154448318535409700),(1498,14496825489),(1499,87971198468112),(1500,1026940575633997924),(1502,864790644794556480),(1505,1556655),(1506,4058752127208774099017),(1507,98966784344080),(1508,58830852235332),(1509,247725469846462489),(1510,16980558031),(1511,1139544858761207973),(1513,1135026413377650760),(1515,981902380337037398),(1517,468430992873914404),(1518,3837386668332527419400),(1519,463926292258414633),(1520,127007351972016),(1521,1139529467276443844),(1522,7969880750134456926341),(1523,4058752127208975425609),(1524,1139541011276013700),(1525,391843405828882440),(1527,1108016365787996358),(1528,135251675676831),(1530,328780366661992465),(1533,1139545962031382628),(1534,1745097),(1535,54429382639636),(1536,1108003719926571031),(1537,869298094524858513),(1538,959376134184804486),(1540,73752444949314404689027219),(1541,32040039506528530462162974),(1542,16980287693),(1543,137455463686303),(1545,7895918079571503816727),(1546,3837386691975651647561),(1547,1067478469435760772),(1548,574473697957081921931403395206),(1550,65289410679062857581273238),(1551,722988418740655753939327975428),(1552,13490462873),(1553,15453999626671632325746908029262159878),(1556,1044961021121634473),(1557,3837377677628094857224),(1558,14610298719827592028177),(1559,981901280825409620),(1560,1067410293070250052),(1561,7785431306752970793092),(1562,120410953269398),(1563,51682885427231),(1565,9002826357370357186621),(1566,604184865318294815096062640276),(1569,9003056068993060610221),(1570,47832447107091),(1572,1098997070630109253),(1573,163423802254450952530827460612),(1574,869294245160124456),(1575,468422195304538120),(1576,129757942980784),(1577,14497210569),(1578,14430052512),(1579,52232909922324),(1582,8560262141533687939208),(1583,1071984270166999238),(1584,869298094323605664),(1586,1098997070630109317),(1587,238708374383042582),(1589,855780147206545558),(1590,76473782327400012070461461),(1591,1761481),(1592,117112082702489),(1593,887308094182588581),(1594,711653963477475462),(1596,46733808017433),(1597,14496768145),(1598,15089819494550180372486),(1599,14497095837),(1600,1646752),(1601,8818485025670910410912),(1602,1310865),(1603,981897982155882520),(1604,16980590821),(1605,47833252552735),(1606,1044962122311262409),(1607,1728702),(1608,8449455562006065258644),(1609,16779231463),(1610,2048231),(1612,7121298999747328344217),(1613,382841706011574301),(1614,51682885427225),(1618,238707824627228694),(1619,120411020517574),(1620,14905428604010761609222),(1621,139104060186781),(1622,47832447205383),(1623,1310801),(1624,869295894494961817),(1625,14295498905),(1626,14295769241),(1628,8449478083853298245780),(1629,604183655802242451499356684420),(1631,382823562458898454),(1633,1026932878649892999),(1634,3837377684775725768740),(1635,215421516141055859897210675204),(1636,118211594469526),(1637,1556591),(1638,16980303935),(1639,1067469673342738564),(1640,1679520),(1641,9002961468658854166676),(1642,139102651064516),(1644,860235361274994713),(1645,391848903789715464),(1646,126459138875446),(1648,2150158272886700134584118252052486),(1650,247607956756593339174915981316),(1653,4058752127205888016406),(1654,4058752127205888040982),(1655,16980492503),(1656,7121303483549437304856),(1657,454892702778335252),(1658,7822122094977765023765),(1659,954848886466486293),(1660,1182075623922992485173781906040528981559836676),(1661,2028404386586195586886435954900998),(1662,2028486098790218399601680219283477),(1663,1139520662592331830),(1664,864795044384989340),(1666,391847256133115929),(1667,70124486754712069675884677),(1668,56630687752199),(1669,2150187984958800258232302042628102),(1670,1139529467410686085),(1671,463918595274367007),(1672,31133566525269388095316006),(1673,468429893160902701),(1674,963886879161426072),(1676,1949759),(1678,12885925942),(1679,14905203422929881440260),(1680,144297005627753958997277645950011090026500),(1682,15504023750),(1683,3837377684775725506565),(1684,1302673),(1686,851216067862069280),(1689,14905527711793221681202),(1693,1031434828875595912),(1694,235235810914898493923309699076),(1695,3800421128089568092191),(1697,1139514613868970012),(1698,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c2f5899b1155 0x264c49d819586d6 0x222c4888b6f130e 0x1402f85930006) (w 0xe06e82a9007e 0x17e126823d10e1 0x245c43c824d0559 0xbf40e5874483d7)) (q (w 0x21e417ec24d03fb 0x1447f891709d2 0xc7607882a9007e 0x2784195c1391595) (w 0x17d21aec191030e 0xfb42a684c507ce 0x164c01281c71022 0xa43e68c4b0bd6))) (q (q (w 0x3424154803f000a 0xc74001828f188a 0x7e406181c4838f 0x16bc295853503da) (w 0x55c0f883af1596 0xa43e68c4b004a 0x3424154803f000a 0x164c0e3828f188a)) (q (w 0x34243e68c4b0bd6 0xfc18e828f188a 0xc15480050052 0x24ec0ca82d28187) (w 0x222c4888b6f130e 0xaa401f80050186 0x2b2c4b640c381e2 0x6440c385cb0272)))) (q (q (q (w 0x1d3c3ca8b5f00b2 0xecc62287cd1a12 0x24fc0cb89b7051e 0x30c1298915111e) (w 0xfc01280f10006 0x37415480050052 0x169c2c7806e8007 0x2404553889b0242)) (q (w 0x154c06f887b007e 0x302c2a685af0272 0x16542f38c571276 0xa406e893f0006) (w 0x245c1548025000a 0x24c44f08ab880df 0x8240d38b4f00de 0x15142a685af0272))) (q (q (w 0x24ec01488b91816 0x4842f3802518ae 0x226c120803f1202 0x24fc0018595154e) (w 0xaa4002887b01ba 0xa1414781ee80df 0x1bc2f985130566 0x16542f3819f126e)) (q (w 0x165c49d80dd127e 0xfc48b800318ae 0x1be1548029004a 0x14553878f10f1) (w 0xc03782a9007e 0x37612684f68187 0xee20cac06f0766 0x65e1ba840503e6))))) (q (q (q (q (w 0x6540cfc7c110dd 0xaa400285a70b1e 0x6560018aa700de 0x68c0e3c00f11a9) (w 0x82c2bc80b1034e 0x1ac09c88551416 0x153462784510b5e 0xa460588b50a8a)) (q (w 0xaa401f8911004a 0x2c40cb81f08163 0x17f42e589070936 0x244450e88970bfe) (w 0x2a9c2f3819510ee 0x30c2ca859718ae 0x940028029007e 0x1be03780030552))) (q (q (w 0x9403780af04a5 0xc1548005007e 0xc19d874b0007 0xc5c46440038552) (w 0xa440aa81bd0b5e 0x27ec3f387550156 0x21da037c7f11816 0x295c0f540ab9742)) (q (w 0x2be15480050006 0x7ea058cd1307fd 0x245a056c22b015a 0x28745e340c38c12) (w 0x3464056419590ee 0x65406183130d56 0x30e1208898815b 0x15842fc85ff0b9a)))) (q (q (q (w 0x1e4c27280ad15b2 0x20046858c0b0eea 0x35c06c85af0a9a 0xa42d3858f000e) (w 0x3c42f380250ba2 0x186c12d86150c0e 0x2bc2f585910e56 0xaa4002803f0006)) (q (w 0xe40628368815b 0x89402f85af1716 0x15242aa85f3012e 0x1dbc3c883150a9a) (w 0x1df43bd821b0f7a 0x2b40898c4b0eee 0x1cac5b6861b04be 0xa42d3858f0b22))) (q (q (w 0x17ac2f380250ba2 0x1401f8003015e 0x2dac43c40ad8552 0x165c24c80ab062a) (w 0x183405785eb015a 0xc1548005007e 0x183411f8b1e815b 0x2b649380ac818b)) (q (w 0x2b206bc2ad10f1 0xf0439840ad8e96 0x1f542f784430c1e 0x342c40085f10bae) (w 0x31141dc8287051e 0x16544f88029000e 0xc056859314ae 0x36615480250a9a)))))) (q (q (q (q (q (w 0xebc12f84330569 0xa34182803d06e6 0x44c625877b195a 0x128c66385af01b2) (w 0xa401f85950b26 0xc05682a9000a 0x27ec21d8c0a81b3 0x65c12f8bb2832f)) (q (w 0xa3c2a68d0b0932 0x31141dc85af050e 0x27c4014800702a2 0x942e88003015a) (w 0x118c44441bd8552 0xb6414441eb90e2 0xc5402f8b8b03df 0x1d546a285f30156))) (q (q (w 0xa42d3858f060a 0x1401f860d004a 0x128c06c81bd0552 0xc520f8c0030932) (w 0x30b454080ab03de 0x17cc1438225038a 0x1ec404b85490aaa 0x1d543b687911a8a)) (q (w 0x18344f880250052 0x6f41548005007e 0x97c24c84a301b2 0xc0f886110466) (w 0x10f46054097815a 0x16bc1d7854d032e 0x97c04b8159051a 0x2b44f8802903e2)))) (q (q (q (w 0x9406c85d10006 0x2afc06c40978552 0x1dda0f7c003012e 0x331c08985af1046) (w 0x25c2cb81ef003e 0x9406c85d1037a 0xaa40028029007e 0x7e00180ad13e2)) (q (w 0x183c34282330e49 0x1c9204bc0290eaa 0x1cc206cc0290eaa 0x185c06c86d307fa) (w 0x25e18280970426 0x2dfc1d783210389 0x14bc1d140d9850e 0x24e20dec87b1112))) (q (q (w 0x2dc36d86dd1926 0x7be0de80ab073a 0xecc0c28c7b10b1 0x30b40558185872a) (w 0x6f40f78059056a 0x36409c85a90646 0x70c0e4836b0ace 0x175c39886d907c6)) (q (w 0x183401f87f10be2 0x1ff4309825b01e2 0xa1c01289f11062 0x8cc01487550f62) (w 0x43404b825f0c22 0x295c2c98aa701f6 0xaa4002801f0bd6 0x6f206cc0ad0006))))) (q (q (q (q (w 0x6fa0f8c87b087e 0x16405581f1016e 0xea421783170682 0x183439886d50e1a) (w 0x2de14383130bd6 0xdac055818503dd 0x30b418b81bd0752 0xf8c0e181c9038a)) (q (w 0x2f7c2d78139016e 0x15342a485550be6 0x1d543d8828701b2 0x18340128029007e) (w 0x8cc12f825b01e2 0x43404b86130c22 0x1452b8aa701f6 0x7c2f585930552))) (q (q (w 0x1f4a05bc003015a 0xad45bf806f0be2 0x1b542a6803d0e62 0x32b414685af075e) (w 0x184c11980b702b2 0x43404b825f0c22 0x2a9c52b859301f6 0xa4012801f0bd6)) (q (w 0x2b44f882a9000a 0x3c44c4401f8006 0x22ac2f58aa70e62 0x2ddc1d9825b018a) (w 0x19dc44589111276 0xfc002801f0ce2 0x7e3a580030552 0x2452037cb8f1931)))) (q (q (q (w 0x17c037809783ea 0x342c2f8896b060e 0x16bc147842f0a9a 0x54462283b901f6) (w 0x3442037c029000e 0x66c14781cd0ee2 0x56c4c840ad8c0e 0x17c1d983031196)) (q (w 0x2b44b580970556 0x1fc204bc60d0552 0x1f4404b85f30be2 0x25a056c49f0052) (w 0x65c3d685f10f9e 0x97c2a688c9062e 0xa442d78373075e 0x564656828d060a))) (q (q (w 0x1bc05687e70eaa 0x164c24f80290946 0x2bc001859514ae 0x14012803f003e) (w 0x7c38a406f8552 0x165a04bc2a9007e 0x2bf426380ad855e 0x17f42d785cb12da)) (q (w 0xefc11481570be6 0xa43b483b30bd2 0x25c01285d10c1a 0x14155824d0006) (w 0xaa401f801f00de 0x298456c8194815f 0x17fc2e58561120e 0xaac12680af0dca))))))) (q (q (q (q (q (q (w 0x7c001860d000a 0x1292057c2a9007e 0x2f7c14889951a4e 0x2de00180290c0e) (w 0x2bc4808171127d 0x25c05b801f007e 0xaa4012806f0ba2 0x25e00f892a80df)) (q (w 0x2be00780151089 0x21e4062c5cb1385 0xaa452b8005123a 0x126427540d98006) (w 0x15342a4823701ae 0x35e0148c0b116e 0x18540adc0c514c5 0x2c2c38389250c0e))) (q (q (w 0x103c34080d703d2 0x1c5c4de85e90e6a 0x174422c860d14be 0x1bc00180970dfe) (w 0x1401280d910f2 0x1a8c48740978552 0xfc04b88fe81af 0x321442b40978552)) (q (w 0x342c1468afe81b3 0x25c01480b71816 0x1bc2c9849f14ae 0xaa4012854d0006) (w 0x65600a8840830b 0x15cc2b585d3001e 0x173c2f888cb1452 0x25b42e58025030a)))) (q (q (q (w 0x14447800314ae 0x16ba0cbc01f0552 0x295c4b681971652 0xaa4002888f0006) (w 0xb6c40a4197803e 0xeac2fa84350862 0x165c36b8cc712a6 0x127c4ca826504be)) (q (w 0xa401f8727173a 0x25c037801f0006 0x6f615480250ba2 0x6fe28185f30451) (w 0xa3436b8d270ea9 0x10dc57f89530772 0x6f42f482290fe2 0x223c0cb85d1037e))) (q (q (w 0xc0028029004a 0x25c154806f003e 0x2dc5828888832f 0xaa40028197012e) (w 0x1a740cd8888837f 0x70e59287450e0e 0x13241738bcf16c5 0x21c40e1845508a6)) (q (w 0x21dc37f81bf0be2 0xc012803f000a 0x3c40cb809708b2 0x6fe154806f0b2a) (w 0x71638386af1461 0x3c00a8013108d 0x1a7468c8d108393 0x259a0f7c19b051e))))) (q (q (q (q (w 0x7c611b8b0507be 0x7bc0f88b05118d 0x295c0cb8097004a 0x6fe15481bf0006) (w 0x55c2f881850b5d 0x25c1548025037e 0x1ecc17b8596830b 0x6f41dc828d0bd2)) (q (w 0xa42f9843715fe 0x6142e8809700de 0x139a0dec2a9004a 0x273438381c308aa) (w 0x6fe43b888910e2 0x1adc3a284550991 0x1cd44de82370bfe 0x2c2a0e1c7170dfe))) (q (q (w 0x103c0e188c70e0e 0x11640f7c6ff137a 0x174405b81bd037e 0x1bc04b8197030a) (w 0x1401f80250006 0x2c1448740058552 0x6142e880b7000a 0xaa4012803f032e)) (q (w 0x66c4934005812e 0x264c33980030d12 0x21d2001c01f000a 0x144a002c003006e) (w 0x2d8407b849f12ee 0x7e2cc85950b26 0x1c1c33086a317dd 0xde21f847a804b)))) (q (q (q (w 0x8c41d8845103ed 0x111412381f6807f 0x2264037c9170762 0x21e42ca8103012f) (w 0x101c2b440b7800a 0x11440c2c47f08f6 0x277c43d887100be 0x232c01f88ae832f)) (q (w 0x1ed41d088ea837b 0x2c439886851656 0x1d3c3ad83730f86 0xa430384cb0db2) (w 0x10bc0c240b18296 0x1140bc83af041e 0x6f405888ad111a 0x52c014837f0762))) (q (q (w 0x3dc08187510b32 0x6162c9849f0b2a 0x8c44df8cd1169d 0x22e4498889b0cd6) (w 0x40c52b860d030a 0x6f449f41858b2a 0x173c2eb8184837b 0x1d4424f854d1816)) (q (w 0x2dc01481970b26 0x1d5205bc0050006 0x16bc08680fb0996 0xa44f885950fe2) (w 0x1c7464340fb82ae 0x1a8c4df873f1542 0x3ec44487070cc2 0xd8c27b824710de)))))) (q (q (q (q (q (w 0x1443c888f0c1a 0x3ee00189df10f6 0x61620a824718c1 0x22620dfc24f1769) (w 0x1407d81851662 0x295c00f84a083e3 0x7c448b401f9916 0x17c42f980fb003e)) (q (w 0x1f1c2ca40b7816e 0x2e2a0f8c87901f7 0x7ce2d3858f00be 0x175c3a280b101ad) (w 0x245445a8c0b08a2 0x40c07b849f0a9a 0x16542c987510212 0x7c401481f30b32))) (q (q (w 0x4242ca40b1816e 0x7c6480887b01af 0x32b44f88ce10b29 0x223c43b887906da) (w 0x7c07d41f38052 0x2c42f985f103e6 0x13da058c0b703e2 0xc4dd816f00be)) (q (w 0xdb465640b78162 0x43c2a7889481f7 0x22fa0f9c8b311ca 0xd8c503887314ae) (w 0x7cc078816f00be 0x2de05880b70006 0x295c0f9c3df11dd 0x5bc02f8003076e)))) (q (q (q (w 0x7de65888b483eb 0x2c40fa80b70b29 0x15342a484ea816f 0x21cc52b893083eb) (w 0x8dc00188e91376 0x43c52b831483f3 0x5bc07881f91202 0x2c405b85951172)) (q (w 0x7ee07d8c7c816f 0x26ec1268a9103f9 0x104c1a142138006 0x89623f84810437) (w 0xd5c21f834308f5 0x934112c2250696 0x31f407d88e68453 0x23944f885950a26))) (q (q (w 0x8ae014800311fa 0x11fc24084190685 0x2ac2c9423386c6 0x43c52b88a08157) (w 0xd8c30685d90156 0x21cc1b1847f089e 0x9342ca816f01e2 0x17cc2f882130456)) (q (w 0x8ac1db80b1016e 0x17c42f980b10426 0x19ac5a540ab816e 0x278424980b78112) (w 0x8ae52b85931262 0x13fc0c684bf1531 0x23a2129c5cb0112 0x2c405580030456))))) (q (q (q (q (w 0x199c3818c3c8157 0x8f444840b184ee 0x1bac282422b848e 0x1c0c65c839b0826) (w 0xec4443825f84ee 0x40c12f88a684cb 0x3c41d8818504ca 0x97e2ca80ab000a)) (q (w 0x67a132c68f0685 0x163c43b819f821e 0x71a146c25f0b4e 0x2e2a0e3c0150026) (w 0x296412385a70b1e 0x97e2ca825f051a 0x2d5c35c86bd0c3d 0x1b6c37386ab0812))) (q (q (w 0xa36228845f0e8a 0xa3445982e503e5 0x225411f84930052 0x164c10988e5021e) (w 0x2ac00188f50b2a 0xedc06e41f384be 0x2c2403a82a681bb 0x1a3c109c2cf058e)) (q (w 0x2434333834304e6 0x8fe2278363076e 0x9cc34786670425 0xedc2048343114e) (w 0x8fc087844f06c6 0xd8c126848108fe 0x97c0f980dd076e 0x1a3c31140dd8156)))) (q (q (q (w 0x16520f9c66704e6 0xf8c39840dd81ba 0x1bd43408af3073a 0x199c31286230dce) (w 0x164c249870304ee 0x24fc07889170296 0x7c400188e910f6 0x165405580dd126e)) (q (w 0x7741e984288427 0x20fc05281a30416 0x1f404180750272 0x118c49c835d1596) (w 0x226c45c822d19a2 0x2404498810f05ca 0x3c449680b104a6 0x302a041c49303e6))) (q (q (w 0x8fe36985d7182a 0xe1c67d82f50e61 0x114c37583e084bf 0xb9c52984e7034a) (w 0xfac1fc87b10626 0x24e411f825f07c6 0xb9424a88b908c6 0x3ec44d83150eaa)) (q (w 0x277408780fd06da 0x840f980830f0e 0x23a449685930926 0x5bc49b893f0006) (w 0x20e06e80ab0426 0x1bac37886ab0e7d 0x32444ad839b081a 0x1882055c2770e06)))))))) (q (q (q (q (q (q (q (w 0x1d0c3a286e70d72 0xb9c52988e107a6 0xb2c167829f06b6 0x2ac092883f00ea) (w 0x199c47182770e06 0x20e041859481bb 0x84e0818a5f0f8d 0xe7c52c854f1169)) (q (w 0x8ae08180f10456 0x296200fc5f1003d 0x7a11fc58f0f82 0x8fc1d8822b0be6) (w 0x1c842d382ab0426 0x4240cf401f800a 0x16542d3858f003e 0x43c155401f8106))) (q (q (w 0x3c4390858f0692 0x24342bf8a58833f 0x84e08480f10b1e 0x84c20b8cb914f9) (w 0x163c078819f0206 0x1404185a70b2a 0x14844ff401f803e 0x5441a419f882e)) (q (w 0x30844774213801e 0x11fa115c00314ae 0x106c20583430ad2 0x97e126823f93de) (w 0x287411f428d876e 0xa341154291876e 0x2792115c083003e 0x8d61db823f046a)))) (q (q (q (w 0x43c44a841d1379 0x165407881cb11ca 0x1bec07683430e8a 0x8ac146800311ea) (w 0x226a00fc01f0106 0x21ec0f88a0f1662 0x72e041801f0e2e 0x2f0a0f8cc0f09cd)) (q (w 0xaae264822b88aa 0x27340f886eb0732 0x2c2a159c6ff0e2e 0x270a169c6eb06f6) (w 0xb66565893113c2 0x103c58587071272 0x22e40ab82d30732 0xb6e48b86ff046e))) (q (q (w 0xb4c13880e509cd 0x1bfc1cc83950dd6 0x24e4195820c85cb 0x2c943a28707066a) (w 0x2b2c49c420d88aa 0xbde58581570e0e 0x103c264820d1172 0xb6c439893105ca)) (q (w 0x3c400188e9122e 0x1b6c35b8a30841b 0x17fc38b87390e76 0x2d3c29d873485b7) (w 0x2c9404f8a6b0db6 0xb9638b8455191e 0xb9445c82f7122d 0x278416d841107a2))))) (q (q (q (q (w 0x226c12085ff0bfa 0x83448082e5821e 0x7c04181cb0b2a 0x1e1c1728594841b) (w 0x20c00f81cb041a 0x42443c401f8006 0x22d20e5c8ff0107 0x16ba106c8710212)) (q (w 0x51466d875f007a 0x23ec2d742e581ee 0x10dc0ab8aff0772 0x25b217bcc0b0a26) (w 0x61c4398059189e 0x16bc4658139046e 0xc47e854d0be6 0x3c00981948607))) (q (q (w 0x210404089ae832b 0x8142e680ef0cd6 0x2d430080bb040e 0x1aa42b7855f0e8a) (w 0x232c1188cd1032a 0x153417b85cf0be2 0x40c3a888af097e 0x3c42d3858f111e)) (q (w 0x2c41298afc8103 0x232a05dc493076a 0x1b9c3768cdb03e2 0x7cc69d862500b2) (w 0x25b413b87030cce 0x127c24a84bf1316 0x2ec44780810ea2 0x164c07884930042)))) (q (q (q (w 0x1d2c47e892b0b2a 0x206014801f0006 0xa6205dc5cb11a1 0xeb421a80ef8c5a) (w 0x10a2102c5a90756 0x69c0f0820b08a6 0x15142d781950272 0x232c22c82f7088e)) (q (w 0xc1648a836d12a6 0xc5e22a845305cd 0x65418ec6a90e8a 0x25b40f983050b9e) (w 0x32c66883df15fa 0x206c4a982411196 0x3ec1b6888f115e 0x42408780fd03f6))) (q (q (w 0x1d2c47e892b122a 0x164c07884930042 0xc01480810b2a 0xb942894081803e) (w 0x22427f42e59816 0x1aac26443058b96 0xaf616082bd0d9e 0x154c2f9844d03d5)) (q (w 0x1bfc15e42c18a9a 0x16bc1d287f4857b 0x1b6415e89af097e 0xacc0f886070dd6) (w 0x17c42eb887103d6 0x19ac2be82c105ee 0x124c24f8881139a 0x164c52b80f10042)))))) (q (q (q (q (q (w 0x7c43c87170b2a 0x7ae01480050102 0x1c1c0228a830e85 0x21320f8c8a90fae) (w 0x16404381790446 0x2284335857d09f6 0x1d440a584bf141e 0x295c002871714be)) (q (w 0x164c24985950206 0x21e040801f03d6 0x124c333868b0c45 0x20444382770b26) (w 0x2020f5c087000a 0x7ac2ca81030332 0x10c46994087810e 0x36c1dc85af040a))) (q (q (w 0xa40898cc7000e 0x36e26385ae800f 0x44e2f985f105ed 0x21c00180c511dd) (w 0x81611b887283d7 0x154c2f9844d03dd 0x22820f7c4590a9a 0xaca102c891040a)) (q (w 0x94c45f42bd876a 0x7bc17b85f1057a 0x20400f80f102b6 0x128c0f583b50052) (w 0x21c3068499093e 0x2de2e580b683d7 0x7ae2c981eb0b29 0x132437580e505a5)))) (q (q (q (w 0x9dc37f8c910736 0x132414f82ca83df 0x211403a8ac90cce 0x9dc47181ef024a) (w 0x239c50a89230e2e 0xaf61bf84590006 0x7ba160c45518d5 0x2b2c4c24321876a)) (q (w 0x2b2c22a8a108647 0x2c1435588f70e8a 0x2b2416a84c911de 0x261216ac8f50e2e) (w 0x1c1c4b288c51a1e 0xc845fd82530566 0x124c16a86ff076a 0xaf42ca859301e2))) (q (q (w 0x7c22c800303d6 0x21da043c0870102 0x7ae52c886f021e 0x2434129c109110d) (w 0x83424f8112857b 0x2e2c2358231057a 0x169c2c781cb03d6 0x164c01080290102)) (q (w 0x72e00f80870b2a 0x83638384550e91 0xaf62fe85cb19fd 0x23fc08788990482) (w 0x72c04385950b26 0x100c53042d58102 0xcee20188ee8657 0x15342a9844d0531))))) (q (q (q (q (w 0x208460582d7039a 0x7363d486d90bae 0x18441c383e305b5 0x2043908003039a) (w 0x1d6c0fd881b0196 0xa42c9802101f6 0x254c120859501fa 0x72c00f82d506da)) (q (w 0x83409c8322839b 0x129c16d83d10582 0x32c12081cd118a 0xdb43f0881b12a6) (w 0x84014832b03f6 0x7c04385950b26 0xb5404087170396 0x44c51188b48197))) (q (q (w 0x298448685cb093e 0x229c52b8288839b 0x7341b6810f12a6 0x164c01080290196) (w 0x72c00f80870b2a 0x56406d401f85aa 0x32e12082ee810f 0x7e040846b003d)) (q (w 0xb6a040c3d10e75 0xcec44a41cb87a2 0x62e4e5818a839b 0x25a106c2ab1391) (w 0x1400181970ea2 0x1744605854d0e96 0x25e00f85e70052 0x174449e810705c9)))) (q (q (q (w 0xa262f98029003e 0x21e41448185122d 0x22343af42d5800a 0x18a40bc8b3d020e) (w 0x18645c642d782ae 0xebc0228755020e 0x1d4416b81ed0772 0x21ea0f6c1570006)) (q (w 0x2e2c12382d78e96 0x169c2c782d503da 0xa42f985130fe2 0xb5600f85d10bce) (w 0xb5444c81ed10dd 0x25c2f987f10a26 0xa400f85d10bce 0x169c68a88ca812f))) (q (q (w 0x9dc61d42d5915e 0xd144c584690e06 0xdac36b8b2b132a 0x1a421b89530fae) (w 0x5e449f886d111a 0x1d441078247048a 0x3dc16a8b8b0296 0x14c42cb80f1020e)) (q (w 0x22bc3a8854d0e4e 0x163c04b892b111e 0xa400f85d10b4e 0x8446054097800a) (w 0x1d440a581750a9a 0x17a4495888f0206 0x7c2e880970bd6 0x83445b40978052))))))) (q (q (q (q (q (q (w 0x21c0f842d5812e 0x41c07b875512ee 0x14c440d88130b2e 0x52c2a687270bea) (w 0x7c2e883070ea2 0x21c20f8c7170e42 0x302c2a68751041a 0xb5450d81f10bd2)) (q (w 0x25c014801f0ba2 0x245c2f4828883e3 0x25c4e5887914be 0x26540cc4289803e) (w 0x31b40ccc9530dae 0xc1c39385310b2e 0x272c38b87210ba2 0x165a16ac5f3003e))) (q (q (w 0x43444382e58946 0x7b443d811308d6 0xb542f487f10a26 0x272c0f885f30512) (w 0xa400f85d1012e 0x24ac3a5806e812f 0xc4738a5f1132 0x17ac106892a80df)) (q (w 0x1be00f88b700de 0x62e0c581bd11f9 0x23f44b683b510e5 0x286c1da8204837b) (w 0x6427981bd039a 0x62c2cb80f1000e 0x205440b87790f4e 0x179c29685311022)))) (q (q (q (w 0x17440018c0b0bea 0x1bc0b78029003e 0x23a2003c0970196 0xfc45f418b83fa) (w 0x1644275403f9262 0x4840c58873007e 0xfe00180cb0f0e 0x48446f84150a6d)) (q (w 0x73406e8ab0839b 0x4840c58873007e 0xc3c387210196 0x2254112889a807f) (w 0x32c0018787007e 0xb3c3628622807f 0xfa0f8c6670bfe 0xfe2a4854d0e96))) (q (q (w 0xc0a0feca1b11f9 0x4840fe83b51436 0x126c27541fd8006 0x1d3c0fe85fd13e6) (w 0x200c2d7815902a2 0x15342a4803f0152 0xa400f80cb000e 0x2312003c06f012e)) (q (w 0x1c1c463844d0e26 0x1bfc4de840f1616 0xfe12682371196 0x24fa037cc4d11d1) (w 0xb0426441fd85fa 0x1bfc4e587391172 0x16bc09c81fd0e2e 0x24fa0fec0030f0e))))) (q (q (q (q (w 0x57c1604289844a 0x1ce445c883f0992 0xa2438b86ff1396 0x1bc0fe8117024a) (w 0x22ca0afc0030f0e 0x22fa0fec8fd041a 0x26f462784c90582 0xc0c0c386ff00b2)) (q (w 0x4e40fe83b510e6 0xa26001854d0b5e 0x172c57e827703e1 0x232c42080751372) (w 0x16bc09c81fd076a 0x49408b80030a9a 0xa2407885970926 0x4c37485de83e3))) (q (q (w 0xb0445e81b11616 0x17fc29d840f0992 0x1c5c37f87350e72 0xa2408b812503e2) (w 0x57c22c85af0272 0x15142a68553007e 0x6ec2f585e91816 0xa400f85d1000e)) (q (w 0x1e1c0c54007812e 0x225409082410e96 0x226a01fc5eb0006 0x934120815f8e96) (w 0x2e6449c418b8bd6 0x29245a7871d192a 0x374668856f126e 0x73439085ff0e56)))) (q (q (q (w 0x1d2c1da812110e6 0x7c04b818b007e 0x7c4112815e83e3 0x17ac01f83b50316) (w 0x27a01fc097003e 0x14ec16280130652 0x17e404fc5df053e 0x60c1c981d3108a)) (q (w 0x57e08b81250302 0x248c0ad825b17b5 0xc47381ef0736 0x2c2c383892505a6) (w 0x7a437f89bd081e 0x17fc03a809e82b7 0xe4c0af88450362 0x1ba40ad8117024a))) (q (q (w 0x1cd420784c91616 0x1bfc52f89bd0376 0x2854495889d0e2e 0x7a404b800311ce) (w 0x23d204fc03f000e 0xabc2cb846b0946 0x16bc2f480450226 0x1c5c507889515fe)) (q (w 0x7c00188fd00de 0x22ba037c1570be6 0x56e393889b0332 0x57e49f82d902e1) (w 0x11ac4324171849a 0xfd4234834510da 0x128c685829313f6 0xdcc086859705a2)))))) (q (q (q (q (q (w 0xee408985af008a 0x5c421b8aff12a6 0x904125815b0bd2 0x7c2e8820f049a) (w 0x56e01481570be6 0x5c61da81cd1779 0x5c445789cb1135 0x25b4190896482e3)) (q (w 0x644ca887309e6 0x11436b8c4b01e2 0x254c1dc85970b5e 0x5c422c843715fe) (w 0xa4393852d0a62 0x661da815702de 0x57e1da822502bd 0xfd42348345176d))) (q (q (w 0xb44685829313f6 0x1141b9810d0b2e 0x254c08983b90b5e 0x57c21b821515fe) (w 0x1bc0ad80190bd2 0x17cc01f809f02ae 0x17440148097000e 0x1d2c41f4007803e)) (q (w 0x2242e5818c8033 0x144c0f68c0a807f 0x7c2e885e71a8a 0xde2022c7510a9a) (w 0x240434186d7132a 0x1c9c1188247116a 0x83c314810303d6 0x1143a8854d0ba2)))) (q (q (q (w 0x2e2c00f890310ee 0x1be00385a70b1e 0x5ca04bc34308fd 0x90400188e50466) (w 0x7c03785eb112e 0x1d2c3c3409f800e 0x27e0378003013e 0x16bc58384bf0609)) (q (w 0x8dc45a8157192a 0x2402086c00311ca 0xb0445a41138522 0x2c1c56589ab0272) (w 0x56e48380e1121e 0xbdc157849b0b2d 0x21e2f480870ba2 0x7d42498499029d))) (q (q (w 0x11644818897010e 0x241c00188e50226 0x1c5c08685fd0b96 0x1bc00f809f122a) (w 0x172c0ad81cb000e 0x245438b810d0bfa 0x23fc003806f013e 0xf40384007800e)) (q (w 0x5dc10b84990946 0x5140ba8b8d0b5e 0x17446a28c0b0ece 0x8ca037c5970bce) (w 0xd6c1734071876e 0x6742024087869e 0x165c01187550772 0x3ec1b681fb0716))))) (q (q (q (q (w 0x514652409f8f16 0x22bc11a889a821b 0x206c63e85968227 0x174460585f50a62) (w 0x203404f8806829f 0x3ec2e8814f0152 0x226405f8916813f 0x91c45c40bf916e)) (q (w 0x4e405f415b8462 0x15342d3858f0b5e 0x7c2e885e71816 0x57e3ca826c817f) (w 0x2fe014874b017d 0xdbc06382ed0801 0xe343e58793044e 0x74406817b0716))) (q (q (w 0x1554054801b0046 0x40a785970a92 0x1c00f8109078e 0x1d6414d8324803b) (w 0x118422d83ef0f42 0x154c401836f0c5e 0x2ffc1c6854d0aaa 0x1c9c2f6817b0716)) (q (w 0x14c400d80230002 0xa42cb801d078e 0xc05f88790212 0x6003801f0ba2) (w 0x2e3403782e5078d 0xc084814501d6 0x21e42f98007003e 0x8f445b40018002)))) (q (q (q (w 0x1be5c58917003b 0x10bc3a286a31249 0x251c04a833f08d2 0x1e240d081cf05e6) (w 0x8c31787550eda 0x87c39e838d0dae 0x4fc03783f11936 0x15342a985af0292)) (q (w 0x21e401485971816 0x43c2e885a70b1e 0x7c00085e9000e 0x2a61088174812b) (w 0x43c04a8879028a 0x245a000c0070002 0x90447388990466 0x226a04ac9db1132))) (q (q (w 0x24c205fc24d0482 0x252063c9e1183a 0x1d2c00080eb8006 0x13ac01e814e8293) (w 0x24aa0a7c1f509e6 0x384492417199fe 0x5c427584c50396 0x17fc2e58561123a)) (q (w 0x30c0a4892b0bfa 0x55406d41498002 0xe2424d83c481b7 0x144c06d80090b2e) (w 0x22a2004c0290be6 0x52444c40db992a 0x55612689168293 0x8dc45b41718002))))))))) (q (q (q (q (q (q (q (q (w 0x11a419f88568303 0x28ec02d89fb0872 0x8c0c085f30012 0x2c0c64d838d06de) (w 0x83c125817107e2 0x40b780290ba2 0x5242f48007021e 0x8fc4954009803e)) (q (w 0xc4734171922e 0x2c0c15e892a8303 0x40a485eb0012 0x21ea000c007003e) (w 0x169c2c7886f0f82 0x164439683888013 0x10f46544149829e 0x269458683ad1596))) (q (q (w 0x1584477814902ae 0xc2fe85ff0b96 0x2fc2f3836d01f6 0x401480450012) (w 0x24c20a4c01f000e 0xfe40af418b80e2 0x126c61189f50e9e 0x15240a785910932)) (q (w 0x179c2e880291816 0x57e0c588a0829f 0x16bc0a883df029e 0x17440018c0b0a9a) (w 0x2405f85e701f6 0x1c0008029008a 0xe22004c149003e 0x17cc289872d03f6)))) (q (q (q (w 0x179c014836d0ba2 0x1143a58008808b 0x260038001003e 0x207c3d180ef0db1) (w 0x44407e81fb0ea6 0x10f421d85310b2e 0x269439383ad0b5e 0x2404f85f302ae)) (q (w 0x3ec00f85d10006 0x1c000802906da 0x1b64308826c8013 0x1d7c3a7881f0f2a) (w 0xfa40e083f7080a 0x27d41c485970046 0xa4004810f0bd6 0x1c00080fb06da))) (q (q (w 0x600f85d10006 0x1e47f83b1122d 0x202004c55b0e7d 0x1b6200fc6b70d56) (w 0x1163af8611105e 0x1bfc38b86910e69 0xe2459380448103 0x5a022c5970716)) (q (w 0x27e00780150026 0x16b2077caa510f1 0x51400e41498002 0x245c47f8225003b) (w 0x14003814910f2 0x53e12d8616800f 0x327443b8c37032d 0x40018005000e))))) (q (q (q (q (w 0x245c11488fe800f 0x62e00187870302 0x22cc22882c1006d 0x16b4126813902ae) (w 0xc3c388e911ca 0x238c0fc8936806f 0x61c03e8075107e 0x8a445c8a91046e)) (q (w 0x65e2d6813902ae 0x271a0ccc1a30411 0x1d441f88e31492 0x13940c3805900fa) (w 0x1ce2063c237018e 0x1c5c0cec6ff0992 0x226c2f5893f0343 0x8dc16080c70242))) (q (q (w 0x52409c81571172 0xc3c381970452 0x4003818b006e 0x240461b81f6818f) (w 0x1e1c0c58037018e 0x1e0008003000e 0x22640a28d15116d 0x249201bc5a710f2)) (q (w 0x132400d80e1146a 0x87c39c859702f6 0x1bfc2f485e50206 0x21e4495871714be) (w 0x31e2d58043090e 0x24ac0638b3114bd 0x23fc2d6874b10f2 0x223a063c0070002)))) (q (q (q (w 0x21c443b874b041a 0x327400385ad02ae 0x22fa063c001018e 0x13ca0a4c83b0332) (w 0xfc0a4818b995e 0x61c03a807d00b2 0x62c10241498272 0x4e40c380590292)) (q (w 0x124c0588a628293 0x61e32e86248163 0x3254492418b95a6 0x24ac48e8717098a) (w 0xfc0588592832f 0x2c609c8003142a 0x65e25f8305032d 0x16b40c08a910161))) (q (q (w 0x22fc52b88c48163 0x2b4c0c389908333 0x25b43818277098a 0x1d1a0c3c49315fa) (w 0x66426282770316 0x61c37f82b3117e 0x124c0fe83b5007e 0x16542c985ab01e2)) (q (w 0x16b409c80b102ae 0x1c063874b0006 0x295c1bc40b18002 0x8dc07880bb120e) (w 0x4e40ab88b50b2a 0x2c447288ff0b5a 0x1c063874b0006 0x19ac36740b18002)))))) (q (q (q (q (q (w 0x65c2d5418b8afa 0x4003874b0302 0xabc0a44197818e 0x61c0de85970982) (w 0x7f41da8029007e 0x2bd411b80030272 0x111c5e989b88293 0x210429885e500ea)) (q (w 0x45c0928597115e 0x2bd40a480f10242 0x4e40fe83b50052 0x7442cb41218006) (w 0x224445f88c50932 0x1c5c5078c890566 0xfe1da8029007e 0x224445f85e505a1))) (q (q (w 0x283c01480b70386 0x3c42cb84930e2e 0x16ac0fe8121007e 0x4e40ab815102b2) (w 0x1d2c00181970b5a 0x2c40008007018e 0x130416880ac807f 0x72c44b40ad8bca)) (q (w 0x16ac2e58907015a 0x22d411b85fd0582 0x65c0ab815102b2 0xfc48a85ad0272) (w 0x31c014874b0162 0x1a7a003c001000e 0x184467c403f8046 0x8c39485e30db2)))) (q (q (q (w 0x2ba42ca85970b56 0xfa058c9f50712 0x165c2ca838b008a 0xfbc1338386807f) (w 0x21e40a2806e818f 0x42d6858f0b4e 0x6942b4847c80df 0x2b42ca41218812)) (q (w 0x21bc0f58ae9007e 0x16ac10582c10242 0x544438805f19e2 0x21ec2d6813902ae) (w 0x32741b680fb0052 0x1c1bf800100de 0x20c0034005800a 0x28d404e8924807f))) (q (q (w 0x24740bd802300b2 0x1794056821f071a 0xa42c7803707e2 0x14c42d58043097e) (w 0x4fc2cb84930b2a 0x1401f88790b5a 0x1201bc001000e 0xb040e5403f8e96)) (q (w 0x4e401f888f00bf 0xdb464d886f0462 0x142d6815710e2 0x401b8c9d000e) (w 0x1c08780ea800b 0xc040f34037800a 0x10240d2847d05ce 0x225422882c10416))))) (q (q (q (q (w 0x57a01fc8e91166 0x1c3c36c406f817e 0x164c52b82d119fa 0x2ec03784c11a8a) (w 0x4e40ab85ab007e 0xdb407d85ad0eaa 0xa40008003006e 0x2fc08880fd01e2)) (q (w 0xde0028007021e 0x24e404ec0e10395 0x44c05f8071127e 0x16ac05d806f098a) (w 0x16b409c8157007e 0x43c05f8037012a 0x1c000800301e2 0x2ba40754037800a))) (q (q (w 0x2c201fc005000e 0x1c000803f06da 0x5c201fc0370052 0xc4ed88e702aa) (w 0xbc40228ce480df 0xe242ca85970046 0x3ec2d6815113ea 0xdc01f806f06da)) (q (w 0xa400380010006 0xa841e84037800a 0x197430589bd0c7a 0x154201fc7070df6) (w 0x1a8c31f8c5f0dbe 0x249438384d70cc2 0x24ac48e8717098a 0x239c06180bb097e)))) (q (q (q (w 0x3c43a581390006 0x17c44a406f821e 0x2642038c8fd1166 0x12fc4b684c5004a) (w 0x22fa012c1390176 0xf6c26b409580be 0x2b61e882e703c2 0xa643da84311481)) (q (w 0xf4412b80ac8163 0x231406380b10626 0xdb402f88c7007e 0x12fc0128095098a) (w 0x4443a987a30eb6 0x2ec07e80290086 0x4e4001874b00e2 0x1bc0ab80cb01e2))) (q (q (w 0x401b85ad0b56 0x960028007021e 0x228438b84c501b5 0x1c405d8025115e) (w 0x43c03781570196 0x1d2c09c800301e2 0xdc00085ad0b56 0x1d5a012c007000a)) (q (w 0x124c457826f016e 0x217a02fc2410b2e 0xc64234833f016e 0x1d5434f805b0f6a) (w 0x308c16880230eb6 0x17941b8836f071a 0x239c02f8c9b07e2 0xa4001820f0496))))))) (q (q (q (q (q (q (w 0x16543a5804302de 0x84a02fc5970926 0x4c057406f8026 0x298c01f8924812b) (w 0x1394262892b1132 0xfe2cb84bf055a 0x17941b882d10559 0x17c0c0803f1936)) (q (w 0x16b42d5874b0052 0x165c2ca80050002 0x160038037004a 0xfe01183ef19c9) (w 0x5444fa8389008a 0x16542cb800506da 0x16ac021874b004a 0x1c01480370b5a))) (q (q (w 0x2a9a000c0010006 0x1a0430b40058206 0xb343338282800f 0x41c3af4025858a) (w 0x15bc2ff403781ee 0x1a2c37d828a8087 0x2022cc890cce 0x3c40d4405f924e)) (q (w 0x2b65e48597130e 0x841cd814f1659 0x1c0c4c3402181e2 0x222a056cbc9015a) (w 0x83c12688ab023e 0x1d2c49d8225030a 0x4488800311f2 0x1645f540af80be)))) (q (q (q (w 0x2dc01089af1116 0x12fc26584930cd6 0x2f1431780ad12d2 0x1b644c6836b06ea) (w 0x142433b8671192a 0x23e44aa86750ce6 0x1bfc38b805f0006 0x448880af1326)) (q (w 0x223400d8d3c8043 0x6e2cb8177127a 0x96c13b8b77130d 0xe7421188aa815b) (w 0x6c37f80f10206 0xdd4056874b1326 0x52c3a886d906d6 0xed41d8888b1276))) (q (q (w 0x19d428886770042 0x244400188f912aa 0x8200dc05f0002 0x244400188f9076a) (w 0x17c00d8c9d1116 0x600080930002 0x18ea001c27314e9 0x293c529401b8d4e)) (q (w 0x1a2c33386208043 0x24e53a82e680bf 0x20605b80810979 0x13244708ad10125) (w 0x24e16582cf064e 0x2b613b80890cd2 0xe6c26486eb01c9 0x1d442040af872a))))) (q (q (q (q (w 0x2bc58540b180fa 0x1bac1ca840f082e 0x9dc04940af8736 0x18840198cce8127) (w 0x2fc427340338c4a 0x1f403a84908177 0x238c333809300be 0x5b45f2407d84ee)) (q (w 0x1aac1a78ad68127 0x106435583ce817f 0x2de442a40c38812 0x32e2ff8c850ac2) (w 0x189206dc06910a9 0x165a070c6db0dce 0x15d436840e58c22 0x3ee0d381de81d7))) (q (q (w 0xb9a07ec219133d 0x29ba088c359069a 0xfe0848389007e 0x1bec64486ed00bd) (w 0x47e1b68c9a8227 0xd42090c42f1495 0xf4439c413f85e2 0x181c13186168293)) (q (w 0x5460768342829f 0x1fda0aac37708f9 0x13ea0afc38d04b2 0x8f4459416d897a) (w 0x606107862882e3 0x61e23e8ac10a19 0x31cc25c841b0a7d 0x196430f8621006a)))) (q (q (q (w 0xd630586fb0d16 0x1a8c26b8b650d91 0x9f431241978a5e 0x14fc25c41998962) (w 0x1b220d2c27d0347 0xd0c59241a98d3a 0x65c44441bd81da 0x1b420e0c0010c86)) (q (w 0x143425585d50ada 0x70e310861f0e32 0xb320e6c6a708cd 0x1bb40e141d18ad2) (w 0x1a2c37d8ac90366 0x70e32181968367 0x102c233850d1401 0x190c53c868b1592))) (q (q (w 0xa3447b41df8e2e 0x40e081c303be 0x243432988e48383 0x70c0ef88f683c3) (w 0x187c20b81a483bf 0x182c34580350c42 0x190c54f88f50df6 0x9e40d1861e806b)) (q (w 0x1bec305805f0d16 0x22040d9888680bf 0x23bc0d988f48347 0xd8c1268480834b) (w 0x190c0d181a5076e 0x432686450002 0x27a443741a38382 0x74419786c8834b)))))) (q (q (q (q (q (w 0x27744ac81a483a3 0x19340d1841d07c6 0x280a0d2c1c10002 0x21d444384670ad2) (w 0x280c47a41ed8816 0x1934321850d04be 0x102c23380010c8a 0x190c0d181a503da)) (q (w 0x70400086450c9a 0x119c2b481d0834b 0x23943c389b10112 0x1c840d2890710ee) (w 0x190c0d184170816 0x70400086450c9a 0x22432580008113 0x197c0cb40898382))) (q (q (w 0x69633281b28347 0x432682a903bd 0x706107847c8367 0x5400780131075) (w 0x760a5801c83a3 0x24920cbc197121d 0x67a0efc91d0346 0x1b6c282419f8762)) (q (w 0x7b639d8693137a 0x1c5c682842f0795 0x7c64cc890c83df 0x65e3228643032d) (w 0x19140cb899903bd 0x2fc48341978002 0x65c0f8899911ca 0x77e1f1841708ce)))) (q (q (q (w 0x239c2b48a031245 0x190c233819703be 0x102c1f181b30002 0x65e04481ed082e) (w 0x17e02f81cd0d91 0x2c5448789b106c6 0x17a0d9c6430e42 0xd8c49189250d16)) (q (w 0x192c0f781b280bf 0x43288657006a 0x2242c7819709ca 0x77c321805e83bf) (w 0x195c32880350c96 0x163c000819709ca 0xf8c4cc805e83bf 0x190c04481b303be))) (q (q (w 0x195c32880350c96 0x163c000819709ca 0x195c3288035033e 0x163c0cb84e50002) (w 0x24e43228084806b 0xd40008721160a 0xb9c2ed801a806b 0x1a4c173405f8e0e)) (q (w 0x1b740d585e0810b 0xdbc69040898dc2 0x1cd20cbc6d706e2 0xf4c213419f8d2e) (w 0x77e12e83868367 0x34320f6c5c11555 0xed468341ef8b76 0x666381819883eb))))) (q (q (q (q (w 0xaea0cfc6fb033d 0xec411241f78c9a 0x2b61da80ac83f3 0x3f203ec3b500f9) (w 0xa4c5d740fd8286 0x53e324814e83f7 0x2aa06ec3b501b9 0x191c5f340ab876a)) (q (w 0x1f637d807c83fb 0x372061c41d0185 0x1f405540dd80fa 0x2ae0368bea80fb) (w 0x1ce439d871b0109 0x1b3a104c3d1040b 0x1a40bd42138d5a 0x5d210cc223042b))) (q (q (w 0x24c05b4225843e 0x69c10540818102 0xed405680808127 0x1bfc2078ab28103) (w 0x69e1968380815b 0x199436483290e89 0x2b2426486ab0d16 0x40c44a420b8e2e)) (q (w 0xca4367422790ea 0x40c45442298aa2 0x250c47742339112 0x23d432288f6846b) (w 0x194447a423f94f2 0x8fa11ac943046a 0x95e2358001160a 0x17e043842100bd)))) (q (q (q (w 0x9664868645121d 0x17fc118811f1151 0x191449289670afa 0x97600080350ca2) (w 0x52c0f8845d0755 0x22c444341f186da 0x248c325896503e2 0x2c1412c825d130a)) (q (w 0x231a0f8c0350002 0x4322892511da 0x23b4491425d806a 0x9640f8825d118a) (w 0x11ac01a8001160a 0x221c322888883e3 0x97e32288a684bb 0x1bfc2648b4305cd))) (q (q (w 0x1944322896684db 0x2594325898484df 0x97c4c7426f84de 0x97c10f862884bf) (w 0x7c43908717141e 0x2c1412e8cdd006a 0x286c12f40358002 0x97401a81030e42)) (q (w 0xd60f88001160a 0x2062e588b10101 0xd40408b0504dd 0x95c000858f0b4e) (w 0x9dc089403583e2 0xd612b81f1006a 0x44e37686df0e71 0x251a0afc26302bd)))))))) (q (q (q (q (q (w 0x16e02d838d04d2 0x7c608d85871425 0x12dc54380310b39 0x1c5c50689a68063) (w 0x194c3fb42578dfa 0x9a6033884e84bf 0x2a1a141c32905cd 0x1ed2144c60b04f2)) (q (w 0x12ea145c3e907ee 0x1bf40a4428d8a72 0x56e0ad889a8293 0x952148c347056d) (w 0x54245425584c6 0xa4e25b84b30026 0x5414cc48f0b45 0xa6e009800f0a16))) (q (q (w 0xab638c85851479 0x52157c22317e9 0x52c54242b38b1a 0x2ce05980cc856f) (w 0x2c6a066c15916a9 0x57c48d815981e2 0x42c3ad42bb8dfa 0x12ec5f140f981f2)) (q (w 0x3e607c828a8217 0xa2e1b6828f0759 0x53a15ec0f10849 0xd0c5e1414f8d02) (w 0x52c14542c188ce 0x29e02680a68597 0x21c2166cc170b45 0x168a0abc1570296)))) (q (q (q (w 0x3c009848f0266 0x1bf434b8293002a 0x1c5c22a855085a3 0x11438c829285a7) (w 0x1c6464440459912 0x26f434982c085ab 0x269a160c6fd134e 0x124c48242d98d16)) (q (w 0xb9637786810b46 0x1bbc36b80070e69 0x98c37e82bb0cfa 0x1cec1728738800f) (w 0x57c078800707c6 0x57e32980078dfa 0x5a403888ed11cd 0x171c0dd82ad03aa))) (q (q (w 0x2ff41ea80cf084e 0x169c39088e90bbe 0xb2c44340718b0a 0x248c4c280cf0b8e) (w 0x1c5fd870717fa 0x8fa003c6fd00e2 0x1a4c3998007192a 0x2ee40af806e800f)) (q (w 0x1d14336822880e3 0x2f3435485c50e0e 0x57e2b786fd1626 0x1ccc348800700e2) (w 0x23fa003c2c1134e 0x2c1c2e388770ea2 0x71c64a8bfd019e 0x1c38b8c0d02be))))) (q (q (q (q (w 0x1e16c86fd137a 0x171c44f40719396 0x47416641698252 0x177c5fe81b1001a) (w 0x8340af8c870b0a 0x2b438b8c0d134e 0x286c37e8169077a 0x2ba0b4c071000e)) (q (w 0xa6c2c285a31692 0x1bf40af889f0b8a 0x2be4d38c0d0e2e 0x18745a78225013d) (w 0x286c106815f0362 0x3c408e8c0d0e2e 0x5bc1de80ad015e 0x27c10682b6813f))) (q (q (w 0xb64038800702d2 0x1c62338204800f 0xb9a04fc4511539 0x1c6c0018087129a) (w 0xe333868b0dda 0x1092056c44f0e89 0x1a4414d40af8202 0xaf406786fd0b4a)) (q (w 0x57e2e38a2707c6 0xb9c4a9822b10e1 0x321c2c285df07aa 0x21ec60689bd04ae) (w 0x2ff41b686fd02be 0x16141ea85de82bf 0x26f412b81c7084e 0x21dc6598241181a)))) (w 0x2520afc15f0dfa 0x2ff42e380cf181a 0xafc15f10f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,1139548709803647145),(2,68725181227033),(3,139102516478039),(4,137455463948487),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,864771401797632125),(13,9076843046387410395302),(14,869283244607217687),(15,139104261644445),(16,1130534363924660398),(18,455616342612931225477283119236),(20,67),(22,65893393982529255817584773),(24,8560320698775210991749),(25,604184865318429938479321612437),(26,16979255381),(27,15089819494548301324294),(31,136127071215480290500650524182880366772230),(33,1695904),(34,1139536614101991593),(40,1769677),(42,1108004270019068039),(45,2150185501824687082370019671310342),(47,589329584920792354773838282921),(48,1139545958608519357),(55,981897982156013608),(56,139104597057710),(62,8449473576404574740628),(64,76472454251962477057482905),(65,684593876228808725),(66,139104127238318),(67,12483698857),(68,134704872775837),(72,4612176961917619044372),(73,8080529676185585819798),(74,119860593524790),(75,869295894964830368),(77,62871706577752443885592712),(78,139103724372125),(79,13893116063),(83,4422080338314966267830386014953607),(84,139627533044989972),(85,3210062261837581459476),(86,15973490863),(87,270246217769000985),(88,9297920205609078169724),(89,53199193144125146398785671),(90,1949907),(91,110514073313433),(92,70126220906302428560302276),(93,16510189727),(95,125907571695785),(97,8560316177031829520541),(98,1646745),(99,454899300049502253),(100,118760209113233),(101,54407565309176398037286937),(102,391843407506776071),(103,1139531116745236680),(107,50583239565337),(108,10737860624),(109,6641476425017444212745),(110,8449473576404574740544),(111,4058752127206894788649),(112,1112516666678870180),(114,454917993894551572),(116,1112492474403037348),(117,1062977069167222960),(118,139103590424749),(119,702645110458204181),(124,262463237855265752723526688774),(125,8080394567646874599564),(126,3136239256746529644569),(133,626466576620073274987484086404),(134,391842306719981593),(136,102266461036689),(137,16980402364),(138,130857722839185),(140,1031441426146336915),(143,382841706145816605),(144,869291495843684413),(149,1031441426146566297),(150,1031443076219117701),(154,954848893111279751),(158,34088551653395),(159,307041168638452088749129244700),(163,14647012062339038109700),(164,1139548158973821085),(167,1067409743314067497),(168,139103590424767),(170,7121289985950399856799),(171,711652309847171095),(172,1098995421160185877),(173,864779643436384284),(175,626466576509361275450618994712),(178,1098997070629601427),(181,869295894964830367),(182,4706083592785844875715963922743428),(184,869287097864093726),(185,105565196886068),(192,725127372453650452),(194,106115020169373),(195,619028357324096065914090545309),(197,130855374028969),(202,1135026966690889852),(203,17614380569785721819540063253036343300),(204,8560320698774204096645),(205,495452590638030889),(206,139104999612590),(207,139105000005837),(208,16980025518),(209,139103724708033),(210,1139536613296578748),(211,127008962502831),(212,129757942775919),(214,279253417023758361),(217,7084410015749225414812),(218,1040450275608510671),(219,67076786413621),(222,139104731570369),(223,14497095825),(224,869299194305052705),(225,139103724642409),(226,16980435151),(227,981897982156111924),(228,1035947774888738918),(229,139099899166877),(230,1139542112867983549),(232,981897982156275784),(233,837758051981418645),(239,270245118056177705),(240,1026919682362122292),(245,810733705034899477),(246,127008291610825),(247,139102651064453),(248,1139529467276009619),(249,125907236135081),(250,8560104494653659881605),(251,463901001410486280),(252,106115020169376),(253,468430989786751023),(254,495452590638293065),(260,139104596902045),(261,139103590490293),(262,16980025503),(265,1044949476652220591),(266,328780366661976081),(268,328798508603834385),(269,106115691421877),(272,137455396724895),(275,6198808653876867432469),(277,1433759),(281,8486204919017993052181),(282,125357748715625),(284,106115489849489),(287,126459139391593),(292,1031430430090764457),(297,8412399899736201928725),(298,31435797881075160949530649),(299,16980287661),(300,1035953270701236276),(302,1035953268822188056),(303,486444288650321940),(306,130307497402559),(308,5829819668180561502217),(309,10773132750418941878276),(310,139100369043628),(311,126459139653737),(321,105015844151468),(324,8560329707623531487365),(325,463901001746030614),(326,1026935627428962436),(328,3837215523849770246152),(329,1031444175731146949),(330,463901001544548359),(331,17282053276050488806794382342292029444),(332,73752334192254680550129796),(333,604183655986723404135114801300),(334,382836208453361669),(337,8560329705974398263431),(341,139100905971871),(343,328798508603850769),(345,1126013170231779475),(347,86867257270295),(351,73753072026006976002859156),(352,16980287681),(357,3800421122591875735577),(360,5132036482521540800242596785127576),(361,139104597041311),(362,16980418779),(363,105563317837848),(365,16980082848),(368,1035941177416278183),(371,12483674284),(380,8818012098223959105577),(381,238715522013962260),(389,7969961801733610045575),(394,864730715168931864),(395,12819202207),(398,13892944031),(399,106115489988767),(414,1099008066954502340),(417,12953575596),(443,106115691282591),(444,98964368818228),(448,15504023718),(450,810739199237718068),(455,130618134431408136),(458,846777897163456660),(465,7121289985949056614424),(476,47832917008403),(488,139100905914525),(494,16510312603),(495,13490192537),(502,468430990793433129),(516,106115557081245),(518,103915996954781),(527,7084401004151520624668),(528,8781695134059420057773),(530,32989040254996),(543,106115557138606),(544,9298230997419579539660),(546,106115690315806),(548,869298094524858527),(550,495453140528439366),(563,139101174472878),(565,2072805),(566,463904850171043881),(567,3837283095438514528281),(569,3800308532600386084889),(577,80273342496835),(581,108311694327940),(582,109411205955716),(583,116008275722372),(584,124804368744580),(587,4612154448320548937801),(590,3837377671030823256069),(604,954875284611965060),(605,1026932878649892996),(615,139104597410003),(618,968384434159108228),(619,16980435134),(623,963883583378350214),(624,1035941177416278150),(625,1035945575462789254),(630,184665178586120209),(631,7121298997548305088657),(635,106115221594272),(642,16510361772),(646,12953534641),(649,15053020595190753755202),(651,112709740839044),(653,139625333820366856),(654,113809252466820),(656,139101174489269),(657,120406322233476),(658,468430992672546863),(663,15503728817),(677,468430992672694351),(679,106115221414045),(680,1139548161054335150),(710,137453651599507),(718,118761551593620),(729,118761685827734),(731,7969952822025367494789),(734,125908511531209),(748,869295894964846749),(751,14698561690),(785,1062977070777794724),(788,391843406298685460),(795,33551602609416438540681262),(810,3726625152843020312601),(817,127557242003632),(823,262474724200294771623815618598),(828,17613609726801645310645872814238875652),(829,1837536825003573292),(830,454896551270432809),(831,55531042054164),(833,292764215704543257),(844,201218077605927),(845,1135037413527748780),(882,14497095833),(923,137454927274174),(925,16980476092),(930,1949886),(935,1751936540138848260),(936,47833453879321),(938,1787965337157812228),(940,1751958533056086060),(941,1823994134176776196),(943,1842008532686258180),(984,1783483730447679532),(986,1819512527466643500),(996,1044953874296258756),(1001,32038895686789422668677150),(1018,56631627399206),(1029,1040450274668888260),(1031,53882311630898),(1036,139103791849648),(1049,80273342496875),(1052,1026900988382969956),(1053,900800198816596040),(1054,954843394345042004),(1055,864771401797632064),(1056,1134987379439861884),(1057,963850593599782998),(1058,80273342496822),(1059,1035908187637710950),(1064,1108003719927611415),(1069,118761216024729),(1070,657604719426961424),(1086,1108005919353659527),(1087,684627416702812184),(1094,391843405828792327),(1097,1130537661184376980),(1117,7563957791726800871560),(1118,711649014467035166),(1127,139101979811997),(1129,117111948648608),(1130,810728206269186100),(1131,14295834784),(1132,1076475223330054278),(1133,56631627014151),(1134,125908377288905),(1142,391848905400557599),(1154,3984965149812410720297),(1175,1134992872366907445),(1182,391848903789715476),(1184,9261130317297867784340),(1187,2150098844208105591415719610859524),(1189,8449581680390435315848),(1191,1049465172316979241),(1192,74357424381469331744735432),(1199,130857454837965),(1211,123616465476724470424158212),(1228,382838957366747161),(1230,118761685926086),(1232,59380540940324),(1233,34088551882774),(1234,391847256133115935),(1235,16980476117),(1236,118761685926038),(1238,270245118056046617),(1241,1067469668241670228),(1242,139104798802156),(1243,1134995625105424414),(1246,16980541628),(1247,138554036224207),(1249,1769673),(1250,977373488384475176),(1252,16980082869),(1253,16980123829),(1254,16980025517),(1255,13960224925),(1256,119307279958088),(1257,119307279974472),(1258,137455463833759),(1260,73753182891143743537709225),(1269,954869236693827668),(1274,30240126828564),(1275,16980418748),(1276,139104663273524),(1282,139104999710901),(1284,134154848739476),(1287,139104999612573),(1289,1139529467276443796),(1291,1286289),(1292,16980222140),(1293,16980025501),(1294,810736453880905780),(1295,963858841211682880),(1296,5704917069),(1298,139102919516314),(1299,16980287676),(1300,118761215746201),(1301,1071984268623323333),(1302,1139538263033618601),(1303,1108005919353659542),(1304,16980558062),(1305,900803498021822473),(1312,34088551882790),(1314,118761685434515),(1316,8412616123095850721344),(1318,864738961506115607),(1319,130857454665901),(1321,16845750444),(1323,55531511914569),(1324,810733700538114069),(1325,869298093920936096),(1329,1026930671908069430),(1331,4058752127206357917734),(1333,120410617405597),(1334,9002839869819446468756),(1335,382835108740366361),(1337,756683907134595081),(1339,604186074354943536044875022504),(1341,7895855029175781105673),(1343,292764214899236889),(1348,238708374114467845),(1351,8080520668986331078804),(1353,135254360367254),(1357,7084252354570109820981),(1358,1695934),(1359,126457260343401),(1360,130857454641328),(1363,68725181227028),(1364,72241914774010535626440844),(1371,16443564239),(1374,14497210528),(1377,846777897163235461),(1378,126457259827241),(1379,127008023060648),(1381,56630687899670),(1382,869299194036617369),(1386,130306625085600),(1391,454910296507981849),(1394,968380035106078879),(1396,68725181423645),(1397,1135011022027219100),(1398,9076870068535266418886),(1399,16510337196),(1403,869295895300382880),(1406,9298185943824139460677),(1409,46733808017437),(1410,2072807),(1411,8486403092793753395252),(1412,129757875667113),(1415,7859141737249454235781),(1416,1026937276695650388),(1417,1769679),(1418,1026930678283706420),(1419,1135032463845720169),(1420,1040457420756091049),(1424,3726656680789190877209),(1426,16980558014),(1431,1139531116677685405),(1435,70126147096801536703266948),(1437,16980304062),(1439,247715573772001300),(1442,139102650900639),(1443,468430992672219143),(1446,562980193548083220),(1447,981897982156210240),(1448,3837377677628564643848),(1449,139102919237789),(1452,279253416822431769),(1454,109961900785680),(1459,4612068860133533720601),(1460,37480722203628425615786028),(1465,4949482416688578056024804088381572),(1468,3837283095438648614929),(1469,7121289985949593681950),(1472,247725470584791078),(1473,941309501624598536),(1474,463918595274121235),(1475,468430992873758767),(1476,905322491416150068),(1477,117661972562072),(1480,247715573772001288),(1483,127558852673712),(1484,486445941273698372),(1487,1139514071965794452),(1492,1892542),(1493,134702322122836),(1494,127008761372873),(1500,1026940575633997924),(1505,1556655),(1506,4058752127208774099017),(1508,58830852235332),(1509,247725469846462489),(1510,16980558031),(1515,981902380337037398),(1518,3837386668332527419400),(1519,463926292258414633),(1520,127007351972016),(1521,1139529467276443844),(1524,1139541011276013700),(1534,1745097),(1536,1108003719926571031),(1537,869298094524858513),(1538,959376134184804486),(1540,73752444949314404689027219),(1542,16980287693),(1545,7895918079571503816727),(1547,1067478469435760772),(1548,574473697957081921931403395206),(1551,722988418740655753939327975428),(1552,13490462873),(1556,1044961021121634473),(1557,3837377677628094857224),(1559,981901280825409620),(1560,1067410293070250052),(1561,7785431306752970793092),(1562,120410953269398),(1569,9003056068993060610221),(1572,1098997070630109253),(1576,129757942980784),(1577,14497210569),(1578,14430052512),(1582,8560262141533687939208),(1583,1071984270166999238),(1586,1098997070630109317),(1587,238708374383042582),(1591,1761481),(1592,117112082702489),(1594,711653963477475462),(1596,46733808017433),(1599,14497095837),(1600,1646752),(1601,8818485025670910410912),(1602,1310865),(1603,981897982155882520),(1604,16980590821),(1606,1044962122311262409),(1610,2048231),(1613,382841706011574301),(1619,120411020517574),(1621,139104060186781),(1625,14295498905),(1626,14295769241),(1629,604183655802242451499356684420),(1631,382823562458898454),(1633,1026932878649892999),(1634,3837377684775725768740),(1636,118211594469526),(1637,1556591),(1638,16980303935),(1640,1679520),(1641,9002961468658854166676),(1642,139102651064516),(1644,860235361274994713),(1645,391848903789715464),(1646,126459138875446),(1653,4058752127205888016406),(1654,4058752127205888040982),(1655,16980492503),(1656,7121303483549437304856),(1657,454892702778335252),(1658,7822122094977765023765),(1659,954848886466486293),(1661,2028404386586195586886435954900998),(1664,864795044384989340),(1666,391847256133115929),(1668,56630687752199),(1671,463918595274367007),(1676,1949759),(1678,12885925942),(1679,14905203422929881440260),(1682,15504023750),(1684,1302673),(1686,851216067862069280),(1695,3800421128089568092191),(1697,1139514613868970012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c3558cd90e89 0x5a62c285df07aa 0x5a414d80f10711 0x32a0b4c3e306da) (w 0xf54583842703aa 0x71c2c285df192a 0x95c0b48b15120e 0x1bf438b8c0d137a)) (q (w 0x414446875a8197 0x2ff4065416981ea 0x3640348cda8197 0x75445b8d43123a) (w 0xb9c213822b0376 0x26f42c285df07aa 0x303404a82570dfa 0x57c0658bfd02be))) (q (q (w 0x3408e8cba8197 0x3662c285df0362 0x3c445e893d10fd 0xa6c00980150252) (w 0x83406c8b4f001e 0xb8c50d86fd181a 0x62a06cc9cd04da 0x9b41a780d90d56)) (q (w 0x168a065c0cb139a 0x157c0ed84e31986 0x10c2a883310366 0x95c37487070e8a) (w 0x1c5c4de8bcd0d52 0x3662b785150dfa 0x10d421881690f69 0x3414063817502f2)))) (q (q (q (w 0x362063c36d0296 0x2c3c25d40d98b4e 0x4a41da859d0dee 0x138a0afc5c718e2) (w 0x944198855f014e 0x145410687450086 0x9b4356856f0a3e 0x1ab43678661139a)) (q (w 0x15bc2d3826d069e 0x36450d815f139a 0x42a053cbfd0a2a 0x32a06cc6fd18ca) (w 0x29e00382c1014e 0x29c64480030089 0x13143a84003800e 0x11635980ac800f))) (q (q (w 0x4ca053c5c518a5 0x133c5f140ad81c6 0x32e37e829305a2 0x1bbc0cf8013091d) (w 0x32c5f181f1025a 0x269446040cb8526 0x57e3a888828217 0xb4a0b4cc9512e5)) (q (w 0x67e51887450db6 0x1a740cf8d0f1181 0x5a4001803503fa 0x247c00180350e2e) (w 0x25c44b08003006a 0x5e20b4c0350006 0x11ac0b4419f8296 0x6ce147866e82d3))))) (q (q (q (q (w 0x6cc48485210e89 0x194c4ba819b0d3a 0x68c4b988f112e2 0x247c001803502d2) (w 0x1820d1c0350006 0x82c0d28a770dce 0x26cc07681510cca 0x68c37d860d0e42)) (q (w 0x186001803502d2 0x274451488ed1181 0x184499857d09ca 0x3b60b48003006a) (w 0x220c06384650cf9 0x25d44a2836d01da 0xd447880611266 0x83446040ed8006))) (q (q (w 0x242458289731a7e 0x18449988f101da 0x18601a800312e2 0x15f427289d10bf1) (w 0xd4030891e81db 0x1d0a030c46b0006 0x62c35580710db6 0x28b438b836313d6)) (q (w 0x2e2a0a8c66b0afa 0x3b444180c7041e 0x25c44ba89450b4e 0x5a403081511266) (w 0xd448f8003006a 0x124c60f40ed8006 0x5e43ca805909f6 0x3cc25f84cb0e9e)))) (q (q (q (w 0x87c0ba875101fe 0x247c04088830296 0x3b44848a0f1146 0x2c144b986070c8a) (w 0x15f433581511266 0xaa40b489450b4e 0xc01a897100c2 0xa42001c46b0e2e)) (q (w 0xd54173406180d6 0x24e432289368103 0x3ce007848e81db 0x3fe487864b120d) (w 0x2cda0a8c17111d1 0x16145354169824e 0x140402684f882e3 0x69658387508347))) (q (q (w 0xa5a0d9c0650939 0x18d20edc4c5170a 0x5e20f8c5af074e 0x137a102c1450422) (w 0x82e31c863b00ae 0x19f2112c2e30341 0x16c207cccf301f2 0x2f22114c5830b76)) (q (w 0x1a94576422b8932 0xa4637085b084db 0x166a14bc2870cf1 0x16aa0b4c59d02d2) (w 0x51c1d642ad8a92 0xdb407a8105052e 0x18e402b82a481eb 0x101c28641058c76)))))) (q (q (q (q (q (w 0x51e57b844902d6 0x39c1ea81d50361 0x15f406740e783fe 0x16cc25f84f082d7) (w 0x1a45888a2503fe 0x3224441886112de 0x158438c80cf12c2 0x17f411b823b0006)) (q (w 0x33e2fc857d0bf2 0x22144b181030429 0xcdc17342bb914a 0x28bc2d9870b05c2) (w 0xaec43142bd8a3e 0x270c36286b7057a 0x6bc0ff82030402 0x83c11882370006))) (q (q (w 0x17e42fe823b019e 0x1c6439a8739061a 0x218c2be82ba8403 0xc1008a250407) (w 0x33c1078231046e 0x8062fc85fd0476 0x17840ff85b50405 0x33c10086db0dc2)) (q (w 0x8c411b823b0006 0x17f410785f90e32 0x16cc00884e0819f 0x39e1ea80e70362) (w 0x25420ffc05509c1 0x39e07387390db6 0x16245128201992a 0x147c2fe8241019e)))) (q (q (q (w 0x25f2101c9c30e32 0x32244bd8c951732 0x242c37f87350d02 0x25ec32884991606) (w 0x32241018963114a 0xd42fe87190482 0x4240bd42039386 0x22144b1890b00d2)) (q (w 0x1540b3423b90c6 0x75439c86db145e 0x33c2fe8589144a 0x8ea15dc7190b1a) (w 0x94450782bb006a 0x270c06785fd041e 0x17e42c087190406 0x16c425f84ea8477))) (q (q (w 0x194424c80e70e16 0x22144438589144a 0x17e42b0851f1102 0x32244e18035019e) (w 0x17f411d82470e32 0x15463a42bd8406 0x2894073870b145e 0x33c38c851f0b12)) (q (w 0x2d42073c5fd048e 0x25ec4b180690ca2 0x8ec15e80e710c6 0x158438c8c890b02) (w 0x270c10180350bf2 0x160407382508407 0xaec06785f90bfa 0x39c120820081cf))))) (q (q (q (q (w 0x1c6428f8589144a 0x25ba067c0cf0bfa 0x17e40b580e78006 0x17e42be80cf0406) (w 0x5e460084f0819f 0x2e2c4b0806902d7 0x33c2b085f70afa 0x8064418861042e)) (q (w 0x144c09d81410ebd 0x158c2b281791512 0x17344b0806902d6 0x220c10b894512ea) (w 0x25bc063891e8277 0x25144ba813b0b82 0x91c4998883042e 0x173c4b882010bfe))) (q (q (w 0x1c645078909019e 0x1c6464485dd10c2 0x31c51280e6818f 0x31c38480e6818f) (w 0x39a063c8c1142e 0x25c2063c0c7165e 0x2c4209dc6451912 0x25bc2e081419912)) (q (w 0x1c6406780c70006 0x4440598522818f 0x1a447984b710c6 0x13cc237897b00b2) (w 0x2744be864b1732 0x17fc2d185610926 0x7540eb81d90d02 0x1cd42f0814907aa)))) (q (q (q (w 0x16ec4b188850e72 0xc37e85c50b0a 0x33c38c858d018e 0x168c6448c16813b) (w 0xe241b689208167 0x1bf4080873907c6 0x25bc45288851216 0x31e001809d0e32)) (q (w 0x1ce2088c6e90bc1 0x2ca0a4c7190556 0x5240d8800d023a 0x25bc2e285850bc2) (w 0x1ce439a840f0006 0x1c6439080c71756 0x16a059c09d019e 0x5ec01c8469170e))) (q (q (w 0x15444fc810118ce 0x25c451889730666 0x32243848b3b192a 0x5044a28975199a) (w 0xfc44fc8738818f 0x319a063c0c707c6 0x247c46081418286 0x242439c86db13aa)) (q (w 0xbcc0e74149940a 0xe40328947071a 0xc4c0808c6702f6 0x24240a483e308ce) (w 0x25840638933140a 0x275201cc94512ea 0x230449980c78e12 0x228c01c8211043e))))))) (q (q (q (q (q (q (w 0x28942dd81931106 0x1c6404e80b30b82 0x170c0734039819e 0xe606780390b8e) (w 0x276349841b0e75 0x146a059c4991731 0xd461740e780ce 0x1bcc2d8414997ae)) (q (w 0x155c00984e08327 0x123424785b0839f 0x1234247899c83ab 0x7662e1885a83af) (w 0x26d2100c5c30dc9 0x1b6c14842038db6 0x94600581668477 0xb22057c3fb015d))) (q (q (w 0xa4613c86250056 0xe02069c24f01a5 0x166a155cd2500ae 0x77a15dc7010526) (w 0xf431941df87f2 0xee46d81790076 0xf6382812f1411 0x1802097c0031215)) (q (w 0x130c27542bd8b86 0x13842dc42c18a96 0x1d0c3a286ef0d52 0x155c27042cd8e12) (w 0xb4e11e860085a3 0x16d42d8816705a2 0x5842d942d98e12 0x41c3ad42e18b86)))) (q (q (q (w 0x171c2ce40f781ee 0x1c7c02f8c5e85c7 0x1a8c33086ed0e3a 0x49c2d0405f992a) (w 0x274c24c896e824f 0x2e1c23442e58b8e 0x76a176c6070a4a 0x9b202ec06500ba)) (q (w 0x156c2d9406589b2 0x9b60368bdc83b7 0x3022177c06d02f5 0x202a178c5870e0a) (w 0x12bc09342f389a6 0x48e09182e2824f 0x1b42075c69501d5 0x302171c68d0cce))) (q (q (w 0x57446a42f7866a 0xccc17342fd82c6 0xc0e00581328603 0x300a182c0ad0b3d) (w 0x15dc0e343078486 0x11cc45a43198ade 0xc02190c42f08a2 0xf4c36886cf061a)) (q (w 0xc8e2dd85fc8603 0x13b2192c06b03ed 0x91c43b885503d6 0xcae107824d049e) (w 0xa5a19ac40908f9 0x102444b429786e6 0x6a634081a8866f 0x71c227871d0e81))))) (q (q (q (q (w 0x32345f086a3054a 0xe14383852f0556 0x1934483890f0c16 0x190c32981e10cae) (w 0xaf20f0c2a90002 0x15f415ec459143a 0x215219dc1e11216 0x14bc1b3890f064a)) (q (w 0x15dc15e43258672 0x2ca19fc1e11216 0x243c336819b0352 0x6a630689070552) (w 0xd0635186590d91 0x1c740e78851075d 0x1cfc05a86cd085e 0x30d20e7c7090e8a))) (q (q (w 0x18d40e38139097e 0x73c34e86a919d6 0x1a3c1a0890f051e 0xc620e7c9070cae) (w 0x6a464a82bd0e3a 0xcfc28281cf121a 0xcec4838657064a 0x784485870911fe)) (q (w 0xc84195847e8353 0x6a443b88ff0776 0x14120e7c90f0552 0x242c38481cf06be) (w 0xcdc24041cf83c2 0x50c0bc820f0422 0x114447f83bb116a 0x1b4282874505ba)))) (q (q (q (w 0x14bc3518ac7120e 0x1c240d48877039e 0x6a60f0890b0552 0x71a0e7ca1d0645) (w 0x6d417981ed0952 0x16f412c41e18b06 0x167a0f0c5bb03c2 0x235415d8a2f01c6)) (q (w 0x1c0447282a30512 0x195c385860b036a 0x78448380ff162a 0x38e32185830b76) (w 0xcf2032c70b00c9 0x21f427041b58d1a 0x157417b41e1994e 0x242c000890883db))) (q (q (w 0x22d2144c5c30b8e 0x1d2c48a42a3967e 0xbce02f88e4857b 0x155c17bc0b51339) (w 0x2d1c14a43218ab2 0x6f638481bc852b 0x4ba03fc07f1865 0x224042432598de)) (q (w 0x28640e382090e76 0x1aa4677408587a2 0x19632c80648413 0xa2406783190bf1) (w 0xc9448386510513 0x1c24282432b921a 0x4561b38114866f 0x31920e7c74b039d)))))) (q (q (q (q (q (w 0x160c0e789150dfa 0x16fc4d482fd0b7e 0x4418141cf8b06 0x21dc5bc890685fb) (w 0x15f442a8561097e 0x8a42fe85f9049e 0x38c38481cf0b76 0x15441998a3081c7)) (q (w 0x1bf40e7c7170e86 0xcee1ed82828607 0x40463388db00b5 0xf4444188a305da) (w 0x1cec2e1820f07c6 0x15dc34885f90bfe 0x73c617897113f2 0xccc01c846b0276))) (q (q (w 0x2cec1048cef0e12 0x25e4001871712de 0x16e4a289750e96 0xbe01785410971) (w 0x1b3c39f871f010d 0x4ee2a382ac810f 0xa0e1e982ff0505 0x242c44281011149)) (q (w 0xad419c86ce855b 0x1a8c26f82850aae 0x196469282ab0702 0xcf63818c4285db) (w 0xcfe24686a30c71 0x1c0c13e84b50c4d 0x220c01a88848683 0x24bc54d893e868b)))) (q (q (q (w 0x4041c74349870e 0xd3602f88e88697 0xd463fa86990899 0x2e5c64a832914a5) (w 0xd5e3848a9286ab 0x30aa172c5c305c9 0xa0c18043598ca2 0x9b6327826c8603)) (q (w 0x1720b4c70102d1 0x121401f405d80da 0xb6616c84e2807f 0x264201dc6450075) (w 0x262a1aec96d0c96 0x2e5a1b4c9910c8a 0x192c492436f8afa 0x42448a4371923a))) (q (q (w 0x1cb42ca4385911e 0xe2e08483879332 0xe4e45780bf0819 0x34920dac4ab0369) (w 0x4c007839f891a 0x190c64683a1802a 0x4121d2c60b0002 0x1a8c365863b064e)) (q (w 0xe9434681b50db6 0x182c2be80010c86 0x1c7464a43a580be 0x225a1d2c3a5074f) (w 0xb9c12481eb070e 0x2fc1b186d10d1e 0x15f40008643112a 0x4326800502de))))) (q (q (q (q (w 0x22a41198aa6870f 0x15f44e783870753 0x226a1c3c16f074a 0xcf417343bf800a) (w 0xcf61ce86f506f6 0x24043818277083e 0x83c31480f10212 0x2fc1df81bb0bfe)) (q (w 0xe1c49c864d11d2 0x15f400086430e96 0x2ba448041bb874a 0xc5432688e901ba) (w 0x21da06ec87b1272 0x1a3c57482e70492 0x21d405f83630da2 0x273c444886f0c9a))) (q (q (w 0x9262be86431842 0x6ec124874b01b9 0x3761d284e50002 0xe4c38182770679) (w 0x223c0788103070a 0x6ec0c085fe8377 0x23f405f80c5111e 0xd406e89910c9a)) (q (w 0xe942be80010c86 0x13ec02c8176817f 0x3bc2cb84930afa 0x12fc3a58917139e) (w 0x24ac2be86430b5e 0x5bc05f8001006a 0x245c00e85fe818b 0x24ac2be80c50e96)))) (q (q (q (w 0x347200ec035017e 0x2fc495801d0492 0x761d280350002 0xd41b489cf0751) (w 0x74000857d1842 0xd40028368817f 0x400e8c2104ba 0x266409083aa800b)) (q (w 0x3374486814b06da 0x144538247030a 0xd8c12e80bf0c8a 0x74000823f1842) (w 0x143a580ec800b 0x7401a800106d2 0x262c32988fc800b 0x23a43298936817f))) (q (q (w 0x2fc3a58b970a5e 0x28ac22040c58c86 0x190c06280b70d46 0x14bc5cb40b78afa) (w 0x223c3a5887b01bb 0x43218035016e 0x2de002801d0afa 0x401a805f0189)) (q (w 0x16002801d0afa 0x1bb452983270c75 0x19445dc401d8e0e 0x15bc2bb81d10742) (w 0x190c35183a7149e 0x2c0158c18818b 0x9cc36885770972 0x9bc1ad868f03e6)))))))) (q (q (q (q (q (q (q (w 0x190c16e80c5153e 0x8d40d38a52818b 0x1a8c02f8c950e8a 0x4862b7855e81db) (w 0x1b3c34682b916e5 0x177c00941818d8e 0x1b9c09081810aee 0x13c1ed873f0db6)) (q (w 0xb9c529800b00ae 0x2d42c7832d054e 0xb5c44740578e8a 0x3c408481e70482) (w 0xf6c21481b113ea 0x96c13b80ff0bbe 0x29438e873f01c2 0x15dc2c080130972))) (q (q (w 0x2a7c32180350ade 0x2d4076837104de 0x3143a283170686 0x442c78001000a) (w 0x9041a441818016 0x4c58985ff0b9a 0x9dc07f836d0bbe 0x1b9c25c862504b6)) (q (w 0x21c346833b0db6 0x2c0c086c70d9e 0x2a7c32180350b4e 0x2d4076837104de) (w 0x1406287450686 0x742043c58f0002 0x2f20c0c1c90c96 0x157c367833106ca)))) (q (q (q (w 0xd41a440bd8ade 0x3fc29182b306da 0x2a7c12d827704f2 0x140c0837104de) (w 0xcec2ef41858002 0x61431284b90522 0x1c7439f86db0dce 0x138c4af80bd0302)) (q (w 0xd0c18b8057010e 0x190c2d38745016a 0x314076826f153e 0x15e00080050b1e) (w 0x21e450864b1151 0xd43a588ed1195 0x2f4574893e817b 0x2f601a8001010e))) (q (q (w 0xcc312802f03c9 0xf6c04485df0de6 0x1bcc2ef408987a6 0x3fc381839d0066) (w 0x9bc3218089017a 0x3b4354818106e2 0xf4c1ed83170686 0x15c35582e707b2)) (q (w 0x4002858f018a 0x79412081368067 0x2f450b80a503c6 0x9e40c280ff0022) (w 0xf6c1e9803304ee 0x9bc54f8343062e 0x1aac52982e706e2 0x31407680570d52))))) (q (q (q (q (w 0xce00080050b1e 0x17e405e824d0b99 0x169c0d781ab0bfe 0x1adc2ef80050b1e) (w 0x9e407f84b90c3e 0x9bc54f864304ee 0x60435582e706e2 0x1b6c07680570d52)) (q (w 0xcc57786e90dce 0x4002858f018a 0x1ae40058c188113 0x38431084b90056) (w 0x2bbc36d86e70112 0x9bc54f86430066 0x42c780c501da 0xce02b86ab000a))) (q (q (w 0x90411b80bd01fd 0x17e42e6818300fa 0xd8c1b885a70bfe 0xcc137857705c6) (w 0x163c06280ed153e 0x23f2000c0050002 0x8d2002c96d0cae 0x44047403386c6)) (q (w 0x449a4057801a 0x2e04158407d9266 0x2f61fd89ac8113 0x3861e183c10755) (w 0x59202ac70900a9 0x41c0bb40ed8236 0xc4be406380c6 0x72419085f88237)))) (q (q (q (w 0x4de08d80cf00a2 0x2cbc2bb80430391 0x2e4449241658236 0x17fc0b288c7042e) (w 0x170c444896700d2 0x219c09b811b0b82 0xafc1094165942e 0xb414081c9069e)) (q (w 0x27345cf8a190de2 0x108c5078b53044a 0x42448781a10dfe 0x83c235821501e2) (w 0x170c44485f70462 0x285c43385bb12e6 0x46c09b85c112ce 0x8b4049402d82ca))) (q (q (w 0x25e400089828127 0x4de2e385c30237 0x6520b2c1ff0475 0x161446e41818aee) (w 0x1a7468c83ae830b 0x1af436d8740834f 0x10ac1bd83d70736 0x7d416282ff0506)) (q (w 0x11640928275072a 0x6ec14283ae8377 0x6ee49f892b086e 0x78e21b8d2d0729) (w 0x1cfc4c8869d0335 0x262c4a08709192a 0x23f41a381e304fa 0x44c1892b0376)))))) (q (q (q (q (q (w 0x92c436820f0272 0x93449f82371196 0x4dc09281910482 0xd8c1db847e826f) (w 0x49408b88408323 0x2c241328b188377 0x1cc42041e386c6 0x2eb44c1407380f6)) (q (w 0x67e0cf892a80f7 0x6520f2c57d0009 0x7940c285c50172 0x25e438084ad036a) (w 0x1405f86430002 0x1ec47e864d1322 0x1432689910c16 0x2102002c8fd017e))) (q (q (w 0x31c203dc16302ba 0x14e42fc40b98b0a 0x2fe2e381290b3a 0x2fc0ca85c71625) (w 0x1b8466940b98172 0x210409b818c817f 0x2e44bc83b50162 0x4a40ae89a88253)) (q (w 0x2e44bc80011306 0x260c2e183b5017e 0x2fe05c89790002 0x21042c585c31351) (w 0x260c05f827500f6 0x2fe05c89790002 0x58c03a85c30319 0x25e40008983017e)))) (q (q (q (w 0x65203ac3b50172 0x16cc51784db00a2 0x44c1807b0e12 0x60c09281171082) (w 0x2fe05c897900ea 0x2fc094c5c3031d 0x49408b807b0162 0x44c183b500ea)) (q (w 0x260a03ac0b912f2 0x2e44bc80010252 0x170c0ae8a448163 0x2af41d38180817f) (w 0xebc14789910c02 0x170c47e893f086e 0x13da08bc0011306 0x24ac08b81258766))) (q (q (w 0x1d409c81611196 0x2e44bc80011306 0x1bbc0ed873e822f 0x1c242e181171352) (w 0x2e44bc80011306 0xd641a0898a8253 0xc2c02c8073011a 0x25b405f80750312)) (q (w 0x12fc4d486f307be 0x4a40ca8ad50b66 0x170c3848117145e 0x2e44bc80011306) (w 0x2c41c8862680e7 0x165c026898b0926 0x1cc07881bb0cfe 0x1b842d983df12da))))) (q (q (q (q (w 0x65456a89a90de6 0x1c2408b8a2f0252 0x25e400089830b86 0x5f409b40738172) (w 0x25e4000898300f6 0x264203dc0730172 0x12fc64a80b505f2 0x144d485b30dde)) (q (w 0x44c1807511fa 0x1ea002c0b912f2 0x170c002807302fe 0x2e44bc80011306) (w 0x87c0bd40059256 0x1d2c5c4407380da 0x1d64838325122a 0x1ee18785430d35))) (q (q (w 0x23631584e501fd 0xd52058c12f0579 0xe9c3a28319149e 0x23403a40b98d46) (w 0x1d632180b9121e 0x202046c2171169 0x1b7439f408186c2 0x2fe37081648173)) (q (w 0x3fe1b18661172d 0x448585c30bf9 0x245208bccb31212 0x240403a874b0512) (w 0x4a6677812e80eb 0x19fa097c4bf1991 0x214483890914b2 0x24541bc83250606)))) (q (q (q (w 0x1aa4355807510ee 0x12c15340758e12 0x199c13982c7059e 0x5cc03a408586b6) (w 0xaf203ac9010162 0x1d648080750252 0x232058c1a511fd 0x1c74034816b018e)) (q (w 0x160418c88550b12 0x23638480750ac2 0x83c12780db02f1 0x15bc05385ff120e) (w 0x1b417940a780ea 0x5e45fe89070162 0x1d4071890b0296 0xeec04b40c791fe))) (q (q (w 0x71c36680ff0d2a 0x14bc1d386a30632 0x31c10788d70162 0x242c0a580a702de) (w 0x29e47f807501c6 0x190c0628c2904b1 0x242c02f8075066e 0xa8a02fc9090002)) (q (w 0x17fc52c820f047a 0x31bc483808d139e 0x6a448588e500be 0x1d405389090002) (w 0x287408b405f91fe 0x1d422c805f10ee 0x1d6034851a80bf 0x25ea044c2870111))))))) (q (q (q (q (q (q (w 0x23623589a7029e 0x10bc2288b591185 0x1914644897a814f 0x203c2c940b18e2e) (w 0xb04133838316d2 0x2cc662832b0b2e 0x25bc2e686ff0932 0x1a4460686030e6a)) (q (w 0x25245eb85290aee 0x181c4b187170e42 0x2c0c45240c792f6 0x1bfc518805f003e) (w 0x2cc34087350406 0x31c01c85ff0932 0x32044b187170086 0x1b3200fc0b112f6))) (q (q (w 0x15dc348873b0506 0xe9c35181c517ae 0x11ac00f897d09ae 0x31e092805e803f) (w 0x1d1423e86bb0185 0xdb405780a7114a 0x25bc3958a5681b7 0x221417285c71732)) (q (w 0x7e41b1805f01b6 0x1d2c49a89210bfa 0x25f4322801f1306 0x15f44b1897b074e) (w 0x33440218bd70bfe 0x2f7c5c3863681b7 0x1ac15a84970336 0x258c06d88f3051e)))) (q (q (q (w 0x218c2be86070c8a 0x32142ff897d1242 0x10c5eb85cf074e 0x260c4a4897f19a2) (w 0x2d3206dc97b003e 0x11cc4be40e3821e 0xf8c053847c81ff 0x17c084836d0712)) (q (w 0x230a053c1f906c6 0x45e217845108e6 0x11f41dd8bc3087d 0x7dc19c811708fe) (w 0x195c03682ed12fa 0x32044b180a711e6 0x33445eb40a782de 0x1d52049c09f0126))) (q (q (w 0x5340a987b1053a 0x24c461843b087a 0x38c0ef8139114a 0x25fc147846d075a) (w 0x49402f836d1292 0x24c5d4897c8127 0x412049c0a7110a 0x1c1c351860b0cb2)) (q (w 0x27c236897c813f 0xaa4049842f089e 0x29c442812500be 0x113c04283428127) (w 0x23cc0f18191076e 0x248405388850126 0x22942a788c2810b 0xdb405783bb1796))))) (q (q (q (q (w 0x24e442892106fe 0xce41b38a7b03ed 0x21465a896e814f 0x260c3a5893501b6) (w 0x10fc02f4085803e 0x29c049847d020b 0x22144798921051e 0xe22049cba912fa)) (q (w 0xdb41f18409055a 0xd8c02f847d1242 0x1d14355809303f2 0x23cc04f80fe8127) (w 0x1d443140a79242 0x30a436889630b02 0x1a3c0a180a70cce 0xd0c49088c30a1a))) (q (q (w 0x10bc22784510896 0x36c04288850126 0x7c4c1874b126a 0x22941078cbe803f) (w 0x8f44618143048e 0x248400f824d110a 0x19c0c588f2810b 0x1ab403a817912c6)) (q (w 0x1cec38c869117ae 0x50402f8417140a 0x218c12388a5041e 0x8f44618143049e) (w 0x248400f824d110a 0x25bc37e807106a6 0x197c06e4067810a 0x1d44b140718afa)))) (q (q (q (w 0x40c4b78bfd010b 0x93c4318247114a 0x221411e88c30286 0x24e00f8459143e) (w 0x5d2042c1430109 0x230c0498143041e 0x116450f8885047a 0x2c92049c921003e)) (q (w 0x80a053c7170222 0x36e3a28b250d72 0x1cec36d86b91461 0xa0c19487170aa2) (w 0x24d43a5898301b6 0x34b44e440db8126 0x230c21b801f041e 0x24d43a58983041a))) (q (q (w 0x2cc4b140ff8126 0x1cd435586810316 0x11ac4bd87170342 0x36c582897d0162) (w 0x24d43a589830dfe 0x5343ad41118126 0x1d641b983ab052a 0x8c13587950f3a)) (q (w 0x181c30b861505d6 0x269c0d086810626 0x25fc154811112de 0x2c4235897b1292) (w 0x230c21b8b0512fa 0x24d43a58983041a 0x8e02f80ff0126 0x218c1258a7f1109)))))) (q (q (q (q (q (w 0x8c4798347051e 0x7c582897d01fe 0x260c02f820d1186 0x248404989350e96) (w 0x24c64d89348047 0x230a058c02306da 0x904118888501fa 0x24c49a80b1114a)) (q (w 0x2f5a058c023003e 0xb9c54e83d5014e 0x289c60682570aa2 0x2484058896f0dfa) (w 0x24d43a589830e2e 0x21443140a78126 0x9140c588851186 0x340447982410462))) (q (q (w 0x2c44b78a27011a 0xdfc05386ab1242 0x2c144be80db0046 0x24c49a874b1306) (w 0xf5c173401f803e 0x2161ba82968047 0x23637186dd030d 0xeac070831b027d)) (q (w 0x134427c40a7875a 0x17c52c8cf48163 0x3861af80ea81b7 0x2de44180b71109) (w 0x3ae45280011145 0x3f65eb8001185d 0x25ca07fc5c103a9 0x34a088c97d0002)))) (q (q (q (w 0x8f42ff40d386ce 0x49616c8228822f 0x19a094c005111d 0x136417b40678006) (w 0xc3434d41378d5e 0xdf408e839c827f 0x50653588b8823b 0xa41d58085075d)) (q (w 0x22406680f8810b 0x226131836d0052 0x336601821b09dd 0x3e6477849911e1) (w 0x304a031c0630109 0x40c03940858296 0x3ce00980f280e7 0xa43d880f50155))) (q (q (w 0xdb40a583ad050e 0x228c05488c081eb 0x3d2054c37f01b6 0x2fa06dc36d03be) (w 0x2636e823b0012 0x17f207ac41500bd 0x2cfa0a6c45902a2 0xd9c04d414f844e)) (q (w 0x1bbc2d0409b8486 0x51403a41538dba 0x17fc2628b8282bb 0x5442288ba911ee) (w 0x23cc22c815d1166 0x21d453988530b76 0x2ea20b1c58f138a 0x8d41c0809f065a))))) (q (q (q (q (w 0x81444a409f953e 0xc340dc88b303ba 0x5961a1844b08a2 0x1cdc0b9c6dd1125) (w 0x23c013802b02ca 0x34402c8057008e 0x45432c807b01aa 0x21d41d386a301ba)) (q (w 0x93c2c08003138a 0x27c477816306ce 0x9e2c785bb11e6 0x23dc262875111cd) (w 0x27144798875004e 0x9e2c788ef0b76 0x23ca015c14300e9 0x6fc429814d02ba))) (q (q (w 0x9c2fe824d10ea 0x4e403a404791de 0x93443a804706ae 0x5340df88530bfa) (w 0x239a013c8ef004e 0x3212023c8ef0056 0x11c4298057849e 0xc7c20983ba808f)) (q (w 0x11c459815115ca 0xcdc1af845902de 0x9c478800111e6 0x21f41688ca6808f) (w 0x2af42bb806f074e 0x21d42e1824d03b2 0x44798709008e 0x3084013c02711e2)))) (q (q (q (w 0x462a88f2808f 0x27e2be88d311e2 0x11c43a814f11cd 0x91c22c8151041e) (w 0x23c2023c027013e 0x9e013804717fa 0x2a3c07d84190149 0x29ba023c519045e)) (q (w 0x27e08486d701ca 0x2962e484ad02d1 0x17a06ec65f06dd 0x144037403d807a) (w 0x1d2c47e80cf0412 0x9e01388e880a3 0x3e463c405180a2 0x11ac0ce88f500be))) (q (q (w 0x2cec199871711e2 0x170c43a85c119de 0x9a028c0510b76 0x14447940278e96) (w 0x9e01388fd0006 0x762028c51f03c1 0x9c402f406f8642 0x3e61cb805e81cb)) (q (w 0x17a07dc39900bd 0xe7402f41158826 0x53e1ca805e829b 0x17a099c37f0265) (w 0x1bfc02f41318262 0x576382805e82a3 0x17a0b1c70300bd 0xdfc21641658762))))))))) (q (q (q (q (q (q (q (q (w 0x5be1bd805e82d3 0x17a0bec27700bd 0xdfc1dd417f84f6 0x61e1bf827e8307) (w 0x17a0c4c41f00bd 0x2b0c02f418b95ee 0x63e536805e831b 0x17a0c8c37f15d5)) (q (w 0x272c02f419d8b6e 0x4ae095805e834b 0x17a0d4c37f166d 0x3a402f41b5980a) (w 0x6e61bf81ea81d3 0x17a012c37f0049 0xdfc06541998332 0x6860d0805e8197))) (q (q (w 0x2b20a3c14700bd 0xbc402f40ad86fe 0x7161bf83048377 0xbf20e3c37f0709) (w 0x1402f41d986fe 0x4a6094805e800b 0x17a08ec11d00bd 0xdfc052405f819a)) (q (w 0x1462e18050814b 0x1be2066c0690695 0x25ca0b7c71f02de 0x15f4169405b80b6) (w 0x8c466841db8b82 0x1c2438e873e83bb 0x7bc5f48cd483bf 0x187a0f0cbfd0e76)))) (q (q (q (w 0x78e255868d0cca 0x51a0f2c35308f1 0x17244a54147847a 0x2920f3c11900fe) (w 0x155c07940a58cca 0x19a44ec84fd0a76 0x1bcc2e484ad0e02 0x79c08c807f0b0a)) (q (w 0x123203fc12b014a 0x15f428084f900ee 0x172403f81270cca 0x1de25687010232) (w 0x1bcc2c380310265 0x12b4380859b0b3a 0x4a018c66500ee 0x123c0f1807918ba))) (q (q (w 0x3b437985850352 0x12b4380859b025a 0x2c2018c0310cca 0x1f2203bc0130ada) (w 0xc40dd8665091a 0x15d40d14079895a 0x1bcc0ce407780ee 0x1dc03c407f8332)) (q (w 0x1994018807f095a 0xadc04289208063 0xc60c2803080ef 0x1e65a781411135) (w 0x1fe2c3858501e5 0x216347817f0c45 0x2fa018c5c50061 0x24406b40a58db6))))) (q (q (q (q (w 0x320c2ff40918212 0x1044d140b1820a 0x3c40a640419482 0x41c07b8d1e817f) (w 0x35e157821911b6 0x3b63848151039d 0x29a079c1030cfd 0x27d459f83890422)) (q (w 0x24a053c36d0286 0x31bc03340f7806a 0x4660068250820f 0x49e58985bb00cd) (w 0x19a095c3b7004d 0x8241a2412d8402 0x19fa099c127025a 0x2d1403341418372))) (q (q (w 0xb6a033c1271182 0x29c67b8247083a 0x4cc22c872100ce 0x3da033c12712ea) (w 0x23120a6c067037a 0x2d140a8c1090cfe 0x19c07b8133029a 0x83c2b885fe829b)) (q (w 0x29c0158b3f10d2 0x1c840338109029a 0x22fa033c13308b2 0x116439080a7168a) (w 0x258408480f712d2 0x4cc093810700ce 0x2cec062834280cf 0x41c01a89630b1e)))) (q (q (q (w 0x7440198818806b 0x160c2dd80cf0576 0xce321800312c6 0x41c019803512c1) (w 0xb540e4403380ce 0xd8c40c81c304de 0x192c3218067020e 0xce0198657004e)) (q (w 0x19b201ac3431675 0x11dc40c86cd039a 0x1a4439d85770c06 0x33dc0dc8882824f) (w 0x233c39d83e3084a 0xe461741338d22 0x126404f86148073 0x261a0a6c8bf118a))) (q (q (w 0x53405389690456 0x1c8439d89f70d02 0xf8c084810708b2 0x552053c0331332) (w 0x27439d85ff0d8a 0x26641f180a7047a 0x296c00d8888814f 0x1b0417380b30db6)) (q (w 0x6ac34081130e72 0x91c655841d139e 0x27464488870282 0x22046438a250e32) (w 0xcc0338107014e 0x19c099803901ee 0xcbc0124033825a 0x305c173808b0d9a)))))) (q (q (q (q (q (w 0x76406c8127051a 0x102c20e847508ee 0x284c06780cb037e 0x160c2dd81e10646) (w 0x32d40498cd503de 0x41c0198003013a 0xe3a012c1a500ce 0x131406f40338206)) (q (w 0x19e21d89a48073 0x97432580311101 0x191c05940938c56 0x247c0008920814f) (w 0x32e16780268167 0x9a063c24d018d 0x1bc407d40df82fa 0x1a3c36640f78dba))) (q (q (w 0x2eb4269819281f7 0x170c03741078e0e 0x44e05a8cc880df 0x1d444c8a1710ad) (w 0x248448e8145021a 0x2cc2e388790b8a 0x4b60128844824f 0x4ce420848b19a9)) (q (w 0x210409980031085 0x50633580268267 0x53638481610b71 0x83c10f81cb002d) (w 0x170c43f810902ea 0x33bc0ea81390d56 0x123c24687091992 0x147428b85230292)))) (q (q (q (w 0x4b441f8133107a 0x57408e412d9082 0x34e2c080d2823b 0x79204dc57b0135) (w 0x1c240284155889e 0x2ee38480ba80a3 0xd42004c6db0011 0x8bc04641618c8a)) (q (w 0xee303803a811b 0x1b740c7802301ed 0xd6c01340238de2 0x396072802681ef) (w 0x9a0bec363004d 0x198401341858cce 0x5960b280268327 0x9a0ccc34f004d))) (q (q (w 0xa7c013419d8586 0x69615080268347 0x9a0d4c273004d 0xb1401341ab858e) (w 0x9e16480268373 0x61a0ddc2a90549 0xaa41de41878552 0x23e154808e837b)) (q (w 0x3b20c1c2a90305 0x14742918149025a 0x3b609988410a2e 0x123c24681671991) (w 0x3b2096c1d70b86 0x1a3c05d41338e96 0x21fc136825b0c4e 0x123c246814c8293))))) (q (q (q (q (w 0x59c0c1854e82cf 0x20f407680e3002e 0x31c0a44167908a 0x4cc41f816702c6) (w 0x6142458491108a 0x20ec32c8847025a 0x16ec2cd41498cca 0x16ec0eb41678e02)) (q (w 0x1f4c52041498292 0x58c41e8b671332 0xbac0fd86250e02 0xa3c13681f704b6) (w 0x1b424584911066 0x52443f884501da 0x22f4247848d029a 0x6fe2e087c8829b))) (q (q (w 0xe7c423814d1076 0x5360a4848d0916 0x70e0b180df0c49 0x188c34783770119) (w 0x96c00b883f0c4a 0x27d41f183fb07e6 0x20f41b681090712 0xb8443f8167108a)) (q (w 0x122c248814d0386 0x524247848d01da 0x3494423408d917a 0x122c0df883b0c96) (w 0x2360468149091a 0x4b20a4c309030d 0x187a046c08d03d2 0x62096c6250292)))) (q (q (q (w 0x5040df4149818e 0x536245848d1076 0x93c06882390181 0x20fc03d813f0d56) (w 0x1c843a586d10d9e 0x160428e851701da 0x24e04988828183 0x62068c133107d)) (q (w 0x21120b3c0ed02fa 0x22f20dfc42f134a 0x8a20dfc1bf08a2 0x11fc0df88430e12) (w 0x4cc41f812b049a 0x7520b3c48d02ce 0x6fe42187090b7e 0x195c41c80311075))) (q (q (w 0x9840cb41c38ca6 0x3c41c6838905f6 0x171c00b85a107f6 0x211c24784c50246) (w 0x1c0441d812d0cb2 0x122c41984830062 0x59c0e180ed0922 0x2244224197837e)) (q (w 0x6fc0b381c31066 0x48c00b81971072 0x22607681490916 0x147407e85c303ad) (w 0x22604485170a46 0x3b413180911341 0x20e207ec08910fe 0x3f607e8123811a))))))) (q (q (q (q (q (q (w 0x124456f8bad1075 0x22443f80fd108e 0x19440a640fd8246 0x124419f41499072) (w 0x2443098c7882cf 0x185424c814c8123 0x3b40a4809f0122 0x20e407e808910fe)) (q (w 0x64c0b3408d811a 0x31fc05681528123 0x22424589a9192a 0x23441e85bb0b06) (w 0x49204fc133107e 0x16ec5fe85830e12 0x20f4099883f013e 0x2112046c089011a))) (q (q (w 0x4041fd809f884a 0x21fc0768c7f002e 0x2112056c0d10112 0x22443f842f1a0a) (w 0x5f2068c08d1086 0xf8c23e833904aa 0x22443f8651013e 0x1b0c313409f81a2)) (q (w 0x5f41af812d030e 0x189c360811681fb 0xf8c1c6825b0c4a 0x20e438080fd08fa) (w 0x124424580d1013e 0x20ec099883f047a 0x1a6a04fc0ad0b8a 0x26436786cd030a)))) (q (q (q (w 0x160406980d503da 0x1b442e809b02fa 0x5c107821700b2 0x514086817502ee) (w 0x4cc41f809f117a 0x23442180ed0e42 0x21fc05685c51076 0x285c42e40598112)) (q (w 0x22443f814500ea 0xa6a04cc08d1086 0x45c2b785770442 0x26445e8d29008e) (w 0x122c07881731076 0x21fc02c8101002e 0x11e05685c50112 0x122c02387010531))) (q (q (w 0x3b400c805901e2 0x1663838090808f 0x234048c0011085 0xb32023c047107a) (w 0x20fc0ed84511752 0x4e40a188bd0266 0x2114044887f02f2 0x1c2407f883a811b)) (q (w 0x93c0c580968133 0x1a40b2817d10ba 0x1d2c41f809900da 0x22443f80ed011a) (w 0x3d4183408d808e 0x84410b801710ba 0x25e023808910fe 0x23404b81471179))))) (q (q (q (q (w 0x2c840914097808e 0x21fc07680170bd6 0x15844e740998112 0x22443f81230caa) (w 0x26404b804702ca 0x25c62a883a812f 0x3b400c808d041e 0x22f4064885c8033)) (q (w 0x87c108821d107e 0x20f42dd803d002e 0x22443f808d0032 0x660488017808e) (w 0x70c3228059108d 0x20da01ec019107a 0x2e14262816112ee 0x174278854b011b))) (q (q (w 0x120c26281b3000e 0xf402c88470c0e 0x5c421808910fe 0x12fc2e287c8807b) (w 0x50400c883d0916 0x21fc3a8803d1076 0x211400b88430112 0x1a8c03d86cc807b)) (q (w 0x1c84047894f01aa 0x20fc12785810112 0x30446980ed0e96 0x5bc2868581049e) (w 0x6441e815d091e 0x1d2c41f80470922 0x1660768839007a 0x114418f811515dd)))) (q (q (q (w 0x16442e80e7117a 0x1244247816f0a1a 0x11c00c883d02ba 0x21140a58839007a) (w 0x22443f80171086 0x166076874b107e 0x211c14781a70335 0x20e401e80590e0e)) (q (w 0x5c42188450296 0x211a01ec08910fe 0x20ec4228007073e 0x6441e803d0062) (w 0x22443f80171086 0x3dc0d48026802f 0x19040dd81928033 0x325435186ed0c72))) (q (q (w 0xf60b28478804f 0x16607b819905cd 0x1a340be81850da1 0xc447407b8aee) (w 0x23e35f81de8113 0x2464b98ced123d 0x5b204bc0e50685 0x30d419b80490d1e)) (q (w 0x4400584d50026 0x32a005c6b70d6a 0x68c02582e701ca 0x12626283ec8023) (w 0xa9c1a180e50355 0x5f40b28105007a 0xda4018835c8097 0xf404b814e8063)))))) (q (q (q (q (q (w 0x6440aa409782ca 0xc4429e86cc8133 0x69400d409b8d2a 0xa3c533401b8326) (w 0x21e45318c78813f 0x165c09e803e815b 0x12fc2268253110e 0x268c02081390b72)) (q (w 0x222201fc0ad06da 0x7c01f898515be 0x2cec217826f0006 0x684370846b0d3a) (w 0x2942e18cef0d56 0x1c5c64a8709039e 0xc00f820918de 0x4e44d1891c807f))) (q (q (w 0x259c22684bf1992 0x1a7459d842f12ca 0x2b2020c26f19de 0x1cc45440ad813e) (w 0x9bc056802d1112 0x170c02d8041007e 0x73c0d086e1014a 0x1a743558c6f08d6)) (q (w 0x33bc104842f192a 0x7c59d87170e12 0xd1c0fb402d8006 0x30c4364403f80d6) (w 0x1a9c00d81990c0a 0x94491401b8326 0x9448f4041926e 0x2b7c43d40259266)))) (q (q (q (w 0x27401a406b9262 0x10405285c300d6 0x31bc23581cf0342 0x33bc1998209192a) (w 0x7c59d87170e12 0x9601680250006 0x362016c577169d 0x160c5898293181a)) (q (w 0x16ec0678cd517fa 0xe001801f004a 0x1442fc8b130301 0x47c49540258b86) (w 0x8644368a17115e 0x1d2c001888f038e 0x1a3c07b86d0806b 0xdac05f4041830a))) (q (q (w 0x232c1808683167e 0x10405d8aef1256 0x1d2c38485ff041e 0x37c001818502c6) (w 0x1a4111816a80d7 0x16040ca886d0b12 0x24aa04ec5610aee 0x22bc50b886d007e)) (q (w 0x1d2c03582ef0206 0xfe00185ff041e 0x35c4578a1710d9 0xc3a5895d01e6) (w 0x181c66280a705ea 0xdc510867a80d7 0xbd403582ef0caa 0x181c0538cc50076))))) (q (q (q (q (w 0x17fc107803f1316 0xc3a5896d12ba 0xdc2b7809c806f 0xd74012888f006a) (w 0x1d2c02d899112da 0xb2012c0030e12 0x170c02885f91626 0x245c0a188b8805b)) (q (w 0x5d417780410176 0x1e201ac5ff041e 0x85c2b78b4f0b12 0x216403480cd02f6) (w 0x24dc01a85770b02 0x245a01bc10915be 0x56c50b88590056 0x17fc01a81031136))) (q (q (w 0x2e643958592806b 0x24fc01a8a49126e 0x24c443d864b0006 0xc440198188806b) (w 0x24cc0bf8085005e 0x13ca017c93100d2 0xf74173802f1492 0x177c35586bb0d6e)) (q (w 0x16240ef808f00d2 0x15dc2c08b4f10b2 0xdc01a85610ade 0x24e4325802d10f6) (w 0x1c2401289331262 0xb63848950804b 0x1f2012cc6f0049 0xc012811b0e96)))) (q (q (q (w 0x2ff4589802c804b 0xbe01285830b76 0x15dc275807f1891 0xce58985f90ac2) (w 0x7c4c884c50b8e 0x1c04001802f0e96 0x1b6c05c4035804a 0x942e38033006f)) (q (w 0x262c0fe869d098a 0xbc00f835d006a 0xc3a5899112da 0x34146859c806b) (w 0x1c041ee81b103a6 0x1c742f080330db6 0x8dc2bb8b4f00fe 0x2c4c2fe85f90482))) (q (q (w 0x131401289310b8e 0x24e4325802f003e 0x7a006c0351262 0x1d2c4c8802f000e) (w 0x1d2c001892b0006 0xc3a5896d0112 0xce017801f001a 0x23201ac007122d)) (q (w 0x1740d984f10276 0xee303864b098a 0x24c449c803510f5 0xbc00f800d0066) (w 0x345fe8024801b 0x1944af8194801b 0x108452940258cb2 0x64c00d80590c72)))))))) (q (q (q (q (q (q (w 0x1c7c37687070d46 0x6541208cd08037 0x43c2e18b13115e 0x19fc08d8979038e) (w 0x774465402f92f2 0x1cc0bc88af0286 0x24ac03680030e96 0xbc09485ff041e)) (q (w 0x325457e8b170036 0x46c35180251316 0x341d3896d12f2 0x6e00185770e96) (w 0x16e4196820708ad 0x65426c86410242 0x1d14376871f0036 0xe9c08d8c95016a))) (q (q (w 0xc00687070d46 0xcb4010401b8e96 0xe0401284df0aae 0xe9c32c82ab1a4a) (w 0x863518745192a 0x82c0c9806d033d 0x16ec107888f003e 0x15dc2fc85ff0b8e)) (q (w 0x1c1c35183a7032a 0x3254376801b12da 0x96001800d0e96 0x97a017c5bb026d) (w 0x1b34340890502b2 0x98c030886d0102 0x1c7c3518037016a 0x64c2b7898b192a)))) (q (q (q (w 0x6c0128021137e 0x1d2c001896d001a 0x2ac078818e8067 0x232c18e892b037a) (w 0x4a4002806d19b6 0x64c017801f0066 0x6c4b68025137e 0x325437886a3006e)) (q (w 0xc006874b0042 0x340018021162e 0x7439f40058e96 0x15f432f80dd149e) (w 0x1c1c35180050037 0x50c0ad4005801a 0x83c17781790206 0x170c43d891700da))) (q (q (w 0x24cc49885f90bfe 0x15dc002807d069a 0x141d38b4f001a 0x13c013401d801a) (w 0x13643208121065a 0x32543a286ed003a 0x3438386a300fa 0x29340bc401d800a)) (q (w 0x21ec00f802180da 0x17fc2e385bb041e 0xe9c5a785770bf2 0x24c4006834d003a) (w 0x8443d4025800a 0x2c4c02185c7041e 0xd34012802f003e 0x740028931001a))))) (q (q (q (q (w 0x3435187070036 0x83c59f89b6800b 0xdb41c483e308fa 0x25e4447892b038e) (w 0x3600284590006 0x33b41f68139025d 0x24ac0d688ca8037 0x93c02f401d911e)) (q (w 0x960a180628043 0x6d402280230e7d 0x8a401680550ab6 0x8e38485830b76) (w 0x8a43a2855b0059 0x2b32019c5830b76 0x1400680358256 0x1144100801c801b))) (q (q (w 0xc08d800d085e 0x11a006c00502fa 0x7600780150026 0x21e44438607036d) (w 0x2b7c49140379112 0x2b7c453403f923e 0x91c66840459146 0xfc0578045008f)) (q (w 0x170c00e807b006e 0x1bbc386871d005a 0x3400287090e86 0x13140af4045953a) (w 0x4440598001009f 0x5f401a8045003e 0x2844504045800a 0x96c1f183fb0622)))) (q (q (q (w 0x744fa83890d2a 0x1c243a183370e3a 0x4084836d003e 0x1144b0891d1102) (w 0x140be8a9d006a 0x14400e4035801a 0x64443404580de 0x1a7425f804d089a)) (q (w 0x77c61a88d90d76 0x1a040534019939e 0x1aa402086cd110e 0x21bc00c801d0ade) (w 0xa141d580e30272 0x222443c836d1482 0x10bc006817d1106 0x11401a8343018a))) (q (q (w 0x124c2cb4019800a 0x6140d4868f0c46 0xfe48f8083007e 0xdb45ac838b1181) (w 0x340228019007e 0xd41a18451085e 0x1c8c52b4019800a 0xde4418037110e)) (q (w 0xdb45ac81511181 0x80403d8037007e 0x1144217800d0032 0x3600280350686) (w 0x7c05980010215 0x8040d688808033 0x64006891d117e 0x1401a842f08a2)))))) (q (q (q (q (w 0x17645748898801b 0x247c19b82dd06be 0x60c00280031256 0x1d0c38e801c806b) (w 0x231a01bc709153a 0x11b41d588890286 0xdb401b842f08a2 0x340028045006a)) (q (w 0x38c2ec886e807f 0xc44788830a1a 0x1bbc00d4041800a 0x1d1434e87090e86) (w 0x222405788a88037 0x10bc00d40459322 0x11c022846d009b 0xc01f8201006a))) (q (q (w 0xfe0068ac5000a 0x2cc000804912c1 0x2b1401f801f0222 0x41401e400d801a) (w 0x634045403d9786 0x53c09a82a70372 0x39408a80210bb2 0x5f40638343089e)) (q (w 0xf4006800502ca 0xfe002800d02fa 0x1c740e4801b0129 0x1463848a9d0e86) (w 0x215c2b0821702d5 0x1c2450b89cf0b12 0x1b3c07d894e80ab 0xbba02cc56f0d52)))) (q (w 0x3bc44c805b8422 0x1114036809500aa 0x16448f8879123a 0x2b14028834306be) (w 0xfc002800d018e 0xab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,253),(2,192),(3,463918595274367001),(4,1103508367040241864),(5,4848082743838955653200953147400327),(6,126458065911861),(7,119860593524869),(8,574460400068223072287630721064),(9,119860593524871),(10,119860593524883),(11,9798992004),(12,963886879093538869),(13,7932955692805824897065),(14,119860593524789),(15,1753174),(16,106115221299252),(17,69521167687169557399011380),(18,262468980289811416460074147865),(19,1108012515215130758),(20,67),(21,328793011448389649),(22,8486475169637500305608),(23,127008023158991),(24,1135033564229763177),(25,9076834030391190421694),(26,7933054798382617763881),(27,118211191750709),(28,33249297426088229165522985),(29,31133566489232894763384857),(30,869299193498730536),(31,126458065911848),(32,524942798496798845840705101848),(33,1695904),(34,76170812840640655999295541),(35,13758898333),(36,3837386685926861103145),(37,70126183909212793113837608),(38,7932568382685430865961),(39,64078676713692349975830583),(40,8486470659989215969321),(42,8486470664388202790966),(43,1581201),(45,2693409299390693318676),(51,391845606865674271),(55,118211393101977),(56,15503794369),(58,328779816906178577),(59,117658347577367),(61,125907840278568),(63,117112150016204),(67,1035937875927834652),(72,69521056542781569648369686),(73,684604874633674776),(75,7121289985948788359208),(76,9298028309044511604789),(77,8781573520375263109284),(79,4058752127206357917737),(84,64078898313310363392876566),(87,562980193548083225),(88,8818412966426531070004),(89,14363033654),(90,1949907),(91,963886881979957272),(94,562979093835128857),(97,8560316177031829520541),(99,12953264180),(109,2535563670041617366103649683841049),(112,1044947826982265005),(114,95118829191208),(116,1112492474402897972),(117,117661972529180),(119,702645110458204181),(124,9002857885867223318580),(125,1071982619355644077),(130,106115557081140),(131,127008090284233),(134,391842306719981593),(136,126458200227942),(137,130856313733270),(138,106115557072948),(139,13960224927),(140,86871620378757),(142,959370085729984564),(147,977398770507882527),(152,117107988668468),(154,954848893111279751),(159,1135037413527748797),(160,15638011944),(171,711652309847171095),(174,16443416628),(178,106115287646248),(180,9298010295745312423989),(184,120410818732189),(190,12953460776),(193,101715026550825),(194,15638241320),(197,869295894763405364),(201,15638257704),(206,128105520898088),(211,61026586640406),(213,8560118009300832780328),(224,869299194305052705),(226,4949442797771027097356962188263477),(237,118210990448799),(248,33249297426088228964261943),(254,495452590638293065),(281,8486204919017993052181),(308,5829819668180561502217),(325,463901001746030614),(347,86867257270295),(357,3800421122591875735577),(375,328785314934104084),(410,7121298993149788815517),(411,14429986988),(417,12953575596),(427,14430150806),(440,126457259827254),(465,7121289985949056614424),(467,1892571),(476,47832917008403),(495,13490192537),(502,468430990793433129),(546,106115690315806),(630,184665178586120209),(646,12953534641),(748,869295894964846749),(751,14698561690),(817,127557242003632),(930,1949886),(1069,118761216024729),(1117,7563957791726800871560),(1131,14295834784),(1234,391847256133115935),(1255,13960224925),(1305,900803498021822473),(1358,1695934),(1360,130857454641328),(1364,72241914774010535626440844),(1371,16443564239),(1378,126457259827241),(1381,56630687899670),(1439,247715573772001300),(1454,109961900785680),(1469,7121289985949593681950),(1483,127558852673712),(1492,1892542),(1505,1556655),(1506,4058752127208774099017),(1534,1745097),(1576,129757942980784),(1578,14430052512),(1599,14497095837),(1610,2048231),(1626,14295769241),(1636,118211594469526),(1637,1556591),(1654,4058752127205888040982),(1656,7121303483549437304856),(1659,954848886466486293),(1661,2028404386586195586886435954900998),(1666,391847256133115929),(1668,56630687752199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1969816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x12fc34e81390225 0xa3c1f6809f075e 0x222401288c680b3 0xba402c898d12e6) (w 0x154217834308a2 0x1400680c700a2 0x2dea012c03f158a 0xd7c08a820f0422)) (q (w 0x3bc44c833705de 0x31c48f8879123a 0x94023803f001a 0x7041774051800a) (w 0x2224119850d020a 0x6c38f896712e6 0x31c3848bc30e86 0x22a200dcac5000a))) (q (q (w 0x25cc444823300b6 0x114402c88c712ce 0x11c028801b085e 0x31c01f8ac5004a) (w 0x258200dc005001a 0x4440598001009e 0x34063801b003e 0x714011400d800a)) (q (w 0x114403784710232 0x240168c7f0bfa 0x160c2dd83570066 0x2600680050e12) (w 0x1b5c0b880bd1131 0x1a742d78bc500ee 0x248c03d801d0e8a 0x2474492803b098a)))) (q (q (q (w 0x2a74014892b10f2 0x140068cb5003e 0x33ea00dc0090006 0x6bc1f1816905d2) (w 0xee40ab83a302e2 0x7f40f885af134a 0x34241b68881098a 0x9612383348047)) (q (w 0x1c4b680af1142 0x140be80030046 0x1a745e1807f0bbe 0x1e54e801d0e8a) (w 0x2f0c00380250089 0x1e002817d0006 0x25b444080af1141 0xc02385af098a))) (q (q (w 0x67445d4023800a 0x11fc23e88670186 0x11446382470056 0x55c01189671112) (w 0x1c2bb807b022e 0x7c0be80290036 0x140068cb50012 0x8745ae40078006)) (q (w 0x52c0808175041e 0x222200dc0930c96 0x94043801b017a 0xc41b8836d1786) (w 0x7c0be858f000e 0x140068cb50012 0x31fc44c40078006 0x34142228127021a))))) (q (q (q (q (w 0x10bc004801f19e2 0x1d4433401b800a 0x8e4b38889118e 0x3465a801b000d) (w 0x5f401e4007800a 0x2b2a012c005000e 0x21e448e8925056e 0x4600881aa8053)) (q (w 0xae0518aa90e7d 0x222444081fd110d 0x26c34e815702ea 0xa400881850056) (w 0x3c409880170de2 0x25c08e80f9041e 0x62c2ec802101d2 0x1144227811501ca))) (q (q (w 0x59401283430896 0x5f465a800702ba 0x2400f800d000a 0x45c15b85ae800f) (w 0x1b426284f10ac2 0x32d443c891d124a 0x2b1400f8005001a 0x2202008c009000e)) (q (w 0x231a010c8890072 0x11406d81710876 0x34144c8898d12ce 0x1d1434e80210596) (w 0x2b140028cb50006 0x231c03380da8043 0x26444c689671112 0x15dc08b81570516)))) (q (q (q (w 0x32d40088021003a 0x340028003153a 0x860038009003e 0x140108cb50035) (w 0x124440400d801a 0x33b200dcac51112 0x2c2010c14b1996 0x5e45e18745041e)) (q (w 0x2b14010896700da 0x14063801b0296 0x7c00680070022 0xa3c1d7401b8012) (w 0x8402b80228043 0x10bc228801102ae 0x1c00680c70036 0x1e0028009003e))) (q (q (w 0x54009800f002d 0x2e5c550856f0013 0x1a8c1d3819302fa 0x3e5d48006801b) (w 0x9c32080531991 0x1bb435180b50e0e 0x1a543664011992a 0x5600480138aee)) (q (w 0xd7c00c801109b2 0x10bc1a18451089e 0x1a8c1d38005001e 0x13640084017800e) (w 0x3e423886010b9a 0x1b3464a83090de2 0x31c351856f156e 0x5408a835f089e)))))) (q (q (q (q (q (w 0x5c007834306be 0x1c35183a7000a 0x462e3885a801f 0x28cc67882b702f1) (w 0x60c240820f049e 0x3ec00f813f0022 0x742b7802f0d9a 0x3435183a70006)) (q (w 0x2ea41a1835f08a2 0x3e0028007001e 0x1bc407c84710085 0x4543668c950612) (w 0x24007856f156e 0x2ea41a1835f0026 0x1400383a70d46 0x41ef8882800f))) (q (q (w 0x235c0038c55003e 0x273c0024009800e 0x3aa007c0070afa 0x25e4059800f015e) (w 0x7c00480010006 0x2ca004c00718aa 0x22007c1110596 0x6aa004c00711ae)) (q (w 0x2c01b82a708e2 0x1c419b80e10612 0x1b3c355866318a2 0x2e0a0857d02fa) (w 0x2dc03b80010151 0x91c003800b003e 0x14004824d047a 0xd2005c00717fa)))) (q (q (q (w 0x140058009049a 0x9340c180408023 0x9a2009c009000a 0x4c67b817b167e) (w 0x83c19b82df0022 0x60c04c824f047a 0x24123800b049a 0x2da001c003000a)) (q (w 0x1c4001801f001e 0x14004824d000e 0xe0038bfd0016 0x176404b81350095) (w 0x3436786ab020a 0x5942be814102fa 0x1400180c7000e 0x3bc27688568013))) (q (q (w 0x162005c879123e 0x2224006c64d009a 0x83c123824f0016 0x1c2e0810718aa) (w 0x1400180c70012 0x25cc1198b3e801f 0x2c0ed800d118e 0x31541078247049e)) (q (w 0x2400385c1020e 0x3c0028003018e 0x19340d380908017 0x52c0388973051e) (w 0x7c05b80b30002 0x31c00380090016 0x1c5fe80050006 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h81 h91 h110 h111 h112 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,Z752,Z1524,(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨⟨Z183,Z3928,Z183,Z183⟩,(R Z932 u81 81),(R Z1658 u128 128),Z2753⟩,⟨⟨Z471,Z4035,Z471,Z471⟩,(R u85 Z1105 85),Z1870,(R u121 Z2980 121)⟩,⟨⟨Z602,Z4128,Z602,Z602⟩,Z1294,(R u120 (R u112 Z2057 112) 120),Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,Z791,Z1544,Z2589⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,Z969,Z1730,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z497,(R Z4055 u91 91),Z497,Z497⟩,(R u21 Z1143 21),(R u101 Z1896 101),Z3158⟩,⟨(R Z644 u5 5),Z1352,Z2167,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3869,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u112 Z816 112),(R Z1576 u63 63),Z2646⟩,⟨⟨(R Z352 u69 69),Z3970,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1032,Z1770,(R u120 Z2897 120)⟩,⟨⟨Z517,Z4079,Z517,Z517⟩,Z1193,(R u101 Z1938 101),(R (R u127 Z3259 127) u128 128)⟩,⟨Z681,(R u21 Z1449 21),(R u112 Z2254 112),Z3560⟩⟩,⟨⟨⟨Z154,Z3907,Z154,Z154⟩,Z897,Z1620,(R u120 Z2680 120)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4006,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R u85 Z1064 85),Z1814,(R u121 Z2933 121)⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,(R u120 Z1224 120),Z2011,Z3328⟩,⟨(R Z720 u110 110),Z1496,(R (R Z2325 u110 110) u111 111),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z772 u111 111),Z1529,Z2511⟩,⟨⟨Z187,Z3933,Z187,Z187⟩,Z942,(R u37 (R u1 Z1678 1) 37),(R Z2777 u56 56)⟩,⟨⟨Z475,Z4039,Z475,Z475⟩,(R u85 Z1109 85),(R u37 Z1876 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z613,Z4143,Z613,Z613⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z802 u48 48),Z1548,Z2593⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,Z989,Z1749,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z501,(R Z4060 u91 91),Z501,Z501⟩,(R u85 Z1157 85),Z1905,Z3168⟩,⟨Z651,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2188,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3892,(R u65 Z116 65),(R u65 Z116 65)⟩,Z820,Z1582,Z2651⟩,⟨⟨(R Z377 u136 136),Z3976,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1038,Z1782,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,(R Z1206 u56 56),(R u37 Z1960 37),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z688,(R u21 Z1461 21),Z2264,Z3603⟩⟩,⟨⟨⟨Z159,Z3912,Z159,Z159⟩,Z903,(R (R Z1627 u28 28) u160 160),Z2689⟩,⟨⟨(R u65 Z446 65),Z4019,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1076,Z1822,(R u121 Z2937 121)⟩,⟨⟨(R Z561 u91 91),Z4108,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1229,(R (R Z2035 u48 48) u56 56),Z3359⟩,⟨Z724,Z1506,Z2347,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z778,Z1536,Z2551⟩,⟨⟨Z247,Z3940,Z247,Z247⟩,Z946,(R u101 (R u65 Z1704 65) 101),(R u120 Z2793 120)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,Z1128,(R u37 Z1885 37),(R u57 Z3112 57)⟩,⟨⟨Z617,Z4152,Z617,Z617⟩,Z1328,Z2135,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u112 Z807 112),Z1554,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,(R (R Z1011 u28 28) u148 148),Z1754,(R u127 Z2850 127)⟩,⟨⟨Z505,Z4067,Z505,Z505⟩,(R u85 Z1169 85),(R u37 Z1910 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z665 u69 69),Z1431,(R Z2217 u111 111),Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3898,(R u65 Z127 65),(R u65 Z127 65)⟩,Z824,(R u127 Z1589 127),(R u60 Z2661 60)⟩,⟨⟨Z403,(R Z3985 u91 91),Z403,Z403⟩,(R u21 Z1044 21),Z1798,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,Z1216,(R u37 Z1971 37),Z3318⟩,⟨(R Z695 u142 142),(R Z1470 u157 157),(R u37 Z2278 37),Z3609⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,Z920,Z1638,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R u21 Z1081 21),(R (R Z1843 u44 44) u164 164),(R u121 Z2941 121)⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,(R u57 Z1245 57),(R u112 Z2046 112),Z3384⟩,⟨Z736,Z1512,Z2395,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,Z783,Z1540,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z287,(R Z3945 u91 91),Z287,Z287⟩,Z959,Z1726,Z2797⟩,⟨⟨Z489,(R Z4051 u91 91),Z489,Z489⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u121 Z3137 121)⟩,⟨Z622,Z1337,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z811,Z1561,Z2641⟩,⟨⟨Z343,Z3966,Z343,Z343⟩,Z1016,Z1760,(R u120 Z2889 120)⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,Z1182,(R u101 Z1932 101),(R (R Z3207 u110 110) u128 128)⟩,⟨(R Z670 u69 69),(R (R Z1442 u91 91) u124 124),(R Z2222 u111 111),Z3545⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,(R u21 (R u1 Z849 1) 21),Z1606,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z411 1),Z3995,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1057 21),Z1808,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z532,Z4093,Z532,Z532⟩,Z1220,(R u101 Z1987 101),Z3323⟩,⟨Z705,(R u85 Z1484 85),(R u37 Z2296 37),Z3632⟩⟩,⟨⟨⟨Z177,(R Z3924 u91 91),Z177,Z177⟩,Z925,(R Z1654 u128 128),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z465,Z4028,Z465,Z465⟩,(R u21 Z1085 21),Z1865,(R u121 Z2945 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4122,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1256,(R u112 Z2052 112),Z3413⟩,⟨Z744,Z1518,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,Z753,Z1525,(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨⟨Z184,Z3929,Z184,Z184⟩,(R Z934 u81 81),Z1659,Z2770⟩,⟨⟨Z472,Z4036,Z472,Z472⟩,(R u85 Z1106 85),(R u37 Z1873 37),(R u121 Z2981 121)⟩,⟨⟨Z604,Z4131,Z604,Z604⟩,Z1296,(R u121 Z2093 121),Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,Z794,Z1545,Z2590⟩,⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,Z972,Z1732,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z498,(R Z4057 u91 91),Z498,Z498⟩,(R u21 Z1144 21),(R u101 Z1898 101),(R u64 Z3161 64)⟩,⟨Z645,Z1353,(R Z2168 u110 110),Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3870,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,(R Z1577 u63 63),Z2647⟩,⟨⟨Z370,Z3971,Z370,Z370⟩,Z1035,Z1771,(R u120 Z2898 120)⟩,⟨⟨Z518,Z4080,Z518,Z518⟩,Z1194,(R u101 Z1941 101),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z683,(R u21 Z1452 21),(R u112 Z2256 112),Z3598⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,Z898,(R u64 Z1621 64),Z2683⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1066 85),Z1815,(R u121 Z2934 121)⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,(R u120 Z1226 120),Z2018,Z3351⟩,⟨(R Z721 u110 110),Z1500,Z2335,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z773 u111 111),Z1530,(R u121 Z2516 121)⟩,⟨⟨Z189,Z3934,Z189,Z189⟩,Z943,(R u101 (R u65 Z1692 65) 101),(R u120 Z2790 120)⟩,⟨⟨Z476,Z4040,Z476,Z476⟩,(R u85 Z1110 85),(R u37 Z1878 37),(R u121 Z3039 121)⟩,⟨⟨Z614,Z4146,Z614,Z614⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z803 u48 48),Z1550,Z2594⟩,⟨⟨Z317,Z3955,Z317,Z317⟩,Z990,Z1750,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z502,(R Z4063 u91 91),Z502,Z502⟩,(R u85 Z1159 85),(R u37 Z1906 37),(R u64 Z3172 64)⟩,⟨Z654,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u112 Z821 112),(R u127 Z1583 127),(R u60 Z2655 60)⟩,⟨⟨(R Z379 u136 136),Z3979,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1039,Z1785,(R u120 Z2908 120)⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,Z1213,(R u37 Z1961 37),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z689,(R u21 Z1462 21),(R u112 Z2267 112),Z3604⟩⟩,⟨⟨⟨Z160,Z3913,Z160,Z160⟩,Z904,Z1633,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1077 21),(R (R Z1839 u44 44) u164 164),(R u121 Z2938 121)⟩,⟨⟨(R Z563 u91 91),Z4109,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1235,(R u112 Z2042 112),Z3372⟩,⟨Z731,Z1507,Z2348,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,Z779,Z1537,Z2560⟩,⟨⟨Z261,Z3941,Z261,Z261⟩,Z954,Z1712,(R u120 Z2794 120)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,Z1129,(R u37 (R Z1888 u5 5) 37),(R u57 Z3124 57)⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1331,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,(R u65 Z70 65),(R u65 Z70 65)⟩,Z808,Z1556,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,(R (R Z1013 u28 28) u148 148),Z1755,(R u127 Z2852 127)⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,(R u85 Z1170 85),(R u37 Z1911 37),Z3193⟩,⟨(R Z666 u69 69),Z1432,(R Z2218 u111 111),Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1595 127),(R u60 Z2662 60)⟩,⟨⟨Z404,Z3987,Z404,Z404⟩,(R u21 Z1046 21),Z1799,(R u57 Z2923 57)⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,(R u120 Z1217 120),(R u37 Z1972 37),Z3319⟩,⟨Z698,(R u85 Z1475 85),(R u37 Z2284 37),Z3610⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,Z922,Z1640,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,(R u21 Z1082 21),(R (R Z1844 u44 44) u164 164),(R u121 Z2942 121)⟩,⟨⟨Z567,Z4117,Z567,Z567⟩,(R u57 Z1248 57),(R u112 Z2048 112),Z3385⟩,⟨Z740,Z1513,Z2400,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,Z785,Z1541,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,Z960,Z1727,Z2804⟩,⟨⟨Z492,(R Z4052 u91 91),Z492,Z492⟩,(R u21 Z1140 21),(R u101 Z1892 101),(R u121 Z3138 121)⟩,⟨(R Z640 u5 5),Z1338,(R Z2164 u110 110),Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3865,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u112 Z812 112),Z1565,Z2642⟩,⟨⟨Z344,Z3967,Z344,Z344⟩,Z1027,Z1761,(R u120 Z2891 120)⟩,⟨⟨Z513,Z4073,Z513,Z513⟩,Z1187,(R u101 Z1934 101),(R (R Z3208 u110 110) u128 128)⟩,⟨Z671,(R (R Z1444 u91 91) u124 124),(R u112 Z2250 112),Z3547⟩⟩,⟨⟨⟨Z149,Z3904,Z149,Z149⟩,Z883,Z1609,Z2676⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1809,(R u121 Z2930 121)⟩,⟨⟨Z533,Z4094,Z533,Z533⟩,(R u120 Z1221 120),(R u101 Z1996 101),Z3325⟩,⟨Z709,(R u85 Z1487 85),(R (R Z2299 u41 41) u173 173),Z3635⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,Z927,(R Z1655 u128 128),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z466,Z4029,Z466,Z466⟩,(R Z1102 u150 150),Z1867,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4125,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u121 Z1268 121),(R u120 Z2053 120),Z3415⟩,⟨(R Z745 u143 143),Z1519,(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R u1 Z7 1),(R u1 Z7 1)⟩,Z764,Z1526,Z2488⟩,⟨⟨Z185,Z3930,Z185,Z185⟩,Z936,(R u37 (R u1 Z1666 1) 37),Z2771⟩,⟨⟨Z473,Z4037,Z473,Z473⟩,(R u85 Z1107 85),(R u37 Z1874 37),(R u121 Z2982 121)⟩,⟨⟨Z611,Z4141,Z611,Z611⟩,Z1305,(R u121 Z2096 121),Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z800 u48 48),Z1546,Z2591⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z983 u81 81) u91 91),Z1734,(R u120 Z2838 120)⟩,⟨⟨Z499,(R Z4058 u91 91),Z499,Z499⟩,(R Z1154 u151 151),(R u101 Z1901 101),(R u64 Z3162 64)⟩,⟨Z647,Z1355,(R Z2169 u110 110),Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3871,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u112 Z818 112),(R Z1578 u63 63),(R u60 Z2649 60)⟩,⟨⟨(R Z375 u136 136),Z3973,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1036,Z1773,(R u120 Z2901 120)⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,Z1196,Z1958,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z684,(R u21 Z1456 21),(R u112 Z2260 112),Z3601⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,Z899,(R u64 Z1622 64),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1068 85),Z1818,(R u121 Z2935 121)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,(R u120 Z1227 120),Z2024,Z3352⟩,⟨(R Z722 u110 110),Z1501,Z2336,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z775 u111 111),Z1532,Z2541⟩,⟨⟨Z190,Z3935,Z190,Z190⟩,Z944,(R u101 (R u65 Z1698 65) 101),(R u120 Z2791 120)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R u85 Z1111 85),(R u37 Z1879 37),Z3105⟩,⟨⟨Z615,Z4148,Z615,Z615⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,Z804,Z1551,Z2610⟩,⟨⟨(R Z323 u5 5),Z3956,(R Z323 u5 5),(R Z323 u5 5)⟩,Z992,Z1752,(R u120 Z2842 120)⟩,⟨⟨Z503,Z4065,Z503,Z503⟩,(R u85 Z1166 85),(R u37 Z1907 37),(R u64 Z3174 64)⟩,⟨Z656,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u112 Z822 112),Z1587,(R u60 Z2656 60)⟩,⟨⟨Z400,Z3981,Z400,Z400⟩,Z1040,Z1788,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z524,Z4087,Z524,Z524⟩,Z1214,(R u37 Z1969 37),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨Z690,(R u21 Z1464 21),(R Z2273 u124 124),Z3606⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,Z906,Z1634,(R Z2697 u124 124)⟩,⟨⟨(R u65 Z450 65),Z4021,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1078 21),(R (R Z1840 u44 44) u164 164),(R u121 Z2939 121)⟩,⟨⟨(R Z564 u91 91),Z4112,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u57 Z1239 57),(R u120 Z2043 120),Z3375⟩,⟨Z734,Z1510,(R Z2353 u48 48),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,Z780,Z1538,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,Z956,Z1723,(R u120 Z2795 120)⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R Z3129 u63 63)⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,Z1335,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,Z809,Z1558,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R (R Z1014 u28 28) u148 148),Z1757,(R u120 Z2886 120)⟩,⟨⟨Z507,Z4069,Z507,Z507⟩,(R u85 Z1171 85),(R u37 Z1912 37),(R (R Z3205 u110 110) u128 128)⟩,⟨(R Z668 u69 69),Z1434,(R Z2219 u111 111),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R u1 Z842 1) 21),(R u127 Z1599 127),Z2663⟩,⟨⟨Z405,Z3990,Z405,Z405⟩,(R u21 Z1048 21),Z1800,(R u57 Z2925 57)⟩,⟨⟨Z530,Z4091,Z530,Z530⟩,(R u120 Z1218 120),(R u37 Z1973 37),Z3321⟩,⟨Z700,(R u85 Z1481 85),(R u37 Z2285 37),Z3612⟩⟩,⟨⟨⟨Z175,Z3922,Z175,Z175⟩,Z923,Z1644,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,(R u21 Z1083 21),Z1851,(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4118,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),(R u120 Z2049 120),Z3390⟩,⟨Z741,Z1514,(R (R Z2406 u48 48) u63 63),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,Z788,Z1542,Z2573⟩,⟨⟨Z290,Z3947,Z290,Z290⟩,Z962,Z1728,Z2806⟩,⟨⟨Z495,(R Z4053 u91 91),Z495,Z495⟩,(R u21 Z1141 21),(R u101 Z1894 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z642 u5 5),Z1339,(R Z2165 u110 110),Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u112 Z813 112),Z1570,Z2644⟩,⟨⟨(R Z347 u69 69),Z3968,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1029,Z1763,(R u120 Z2892 120)⟩,⟨⟨Z515,Z4074,Z515,Z515⟩,Z1188,(R u101 Z1935 101),(R (R Z3210 u110 110) u128 128)⟩,⟨Z677,(R (R Z1445 u91 91) u124 124),Z2251,Z3553⟩⟩,⟨⟨⟨Z150,Z3905,Z150,Z150⟩,Z894,(R u64 Z1610 64),Z2677⟩,⟨⟨(R u1 Z417 1),Z4001,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1060 85),Z1811,(R u121 Z2931 121)⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,Z1222,(R u101 Z2000 101),Z3326⟩,⟨Z718,(R u85 Z1490 85),(R u101 Z2320 101),Z3637⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z929,(R Z1656 u128 128),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z469,Z4032,Z469,Z469⟩,(R u85 Z1103 85),Z1868,(R u121 Z2978 121)⟩,⟨⟨Z596,Z4126,Z596,Z596⟩,(R u121 Z1271 121),(R u120 (R u112 Z2054 112) 120),Z3417⟩,⟨(R Z748 u143 143),Z1520,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,Z767,Z1527,(R u57 Z2490 57)⟩,⟨⟨Z186,Z3932,Z186,Z186⟩,Z941,(R u37 (R u1 Z1672 1) 37),(R Z2776 u56 56)⟩,⟨⟨Z474,Z4038,Z474,Z474⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2100 121),Z3428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z801 u48 48),Z1547,Z2592⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z988 u81 81) u91 91),Z1735,(R u120 Z2839 120)⟩,⟨⟨Z500,(R Z4059 u91 91),Z500,Z500⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),Z3166⟩,⟨Z648,Z1358,Z2170,Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3872,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u112 Z819 112),(R Z1579 u63 63),Z2650⟩,⟨⟨(R Z376 u136 136),Z3974,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1037,Z1774,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z520,Z4082,Z520,Z520⟩,Z1199,(R u37 Z1959 37),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z687,(R u21 Z1458 21),(R u112 Z2262 112),Z3602⟩⟩,⟨⟨⟨Z158,Z3911,Z158,Z158⟩,Z901,(R u64 Z1626 64),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z443 65),(R Z4018 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1819,(R u121 Z2936 121)⟩,⟨⟨(R Z559 u91 91),Z4107,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u120 Z1228 120),(R (R Z2032 u48 48) u56 56),Z3353⟩,⟨(R Z723 u110 110),Z1503,Z2346,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,Z777,Z1533,Z2547⟩,⟨⟨Z191,Z3938,Z191,Z191⟩,Z945,(R u101 (R u65 Z1703 65) 101),(R u120 Z2792 120)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u85 Z1112 85),(R u37 Z1880 37),(R u57 Z3111 57)⟩,⟨⟨Z616,Z4149,Z616,Z616⟩,Z1325,Z2117,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,Z806,Z1553,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z326 u5 5),Z3959,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1001,Z1753,(R u127 Z2849 127)⟩,⟨⟨Z504,Z4066,Z504,Z504⟩,(R u85 Z1168 85),(R u37 Z1908 37),Z3178⟩,⟨Z660,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u112 Z823 112),(R u127 Z1588 127),Z2657⟩,⟨⟨Z402,Z3983,Z402,Z402⟩,Z1041,Z1797,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u120 Z1215 120),(R u37 Z1970 37),Z3317⟩,⟨(R Z692 u142 142),(R u21 Z1467 21),Z2276,Z3608⟩⟩,⟨⟨⟨Z163,Z3918,Z163,Z163⟩,Z908,Z1637,Z2700⟩,⟨⟨Z455,Z4022,Z455,Z455⟩,(R u21 Z1080 21),(R (R Z1842 u44 44) u164 164),(R u121 Z2940 121)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R u57 Z1242 57),(R u120 (R u112 Z2045 112) 120),Z3376⟩,⟨Z735,Z1511,Z2354,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3755,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z782,Z1539,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z272 u5 5),Z3944,(R Z272 u5 5),(R Z272 u5 5)⟩,Z957,Z1724,Z2796⟩,⟨⟨Z488,(R Z4050 u91 91),Z488,Z488⟩,(R u21 Z1131 21),(R u101 Z1890 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z621,Z1336,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3489⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,(R u112 Z810 112),Z1559,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z334,(R Z3965 u91 91),Z334,Z334⟩,(R (R Z1015 u28 28) u148 148),Z1758,(R u120 Z2888 120)⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,Z1180,(R u37 Z1913 37),(R Z3206 u128 128)⟩,⟨(R Z669 u69 69),Z1437,(R Z2221 u111 111),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3902 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1600 u91 91),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z408 1),Z3993,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1050 21),Z1801,(R u57 Z2927 57)⟩,⟨⟨Z531,Z4092,Z531,Z531⟩,Z1219,(R u101 Z1985 101),Z3322⟩,⟨Z703,(R u85 Z1482 85),(R u37 Z2290 37),Z3613⟩⟩,⟨⟨⟨Z176,Z3923,Z176,Z176⟩,Z924,Z1646,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z463,Z4027,Z463,Z463⟩,(R u21 Z1084 21),Z1853,(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4119,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u57 Z1254 57),(R u120 (R u112 Z2051 112) 120),Z3412⟩,⟨Z742,Z1517,(R u112 Z2479 112),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,Z789,Z1543,Z2588⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,Z968,Z1729,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z496,(R Z4054 u91 91),Z496,Z496⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z643 u5 5),Z1340,(R Z2166 u110 110),Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R Z1575 u63 63),Z2645⟩,⟨⟨(R Z349 u69 69),Z3969,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1030,Z1765,(R u120 Z2895 120)⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,Z1190,(R u101 Z1937 101),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z678,Z1447,Z2253,Z3559⟩⟩,⟨⟨⟨Z151,Z3906,Z151,Z151⟩,Z896,Z1614,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z420 1),Z4003,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1062 85),Z1813,(R u121 Z2932 121)⟩,⟨⟨Z543,Z4100,Z543,Z543⟩,(R u120 Z1223 120),(R Z2009 u111 111),Z3327⟩,⟨(R Z719 u110 110),(R u85 Z1493 85),(R u101 Z2322 101),Z3639⟩⟩,⟨⟨⟨Z182,Z3927,Z182,Z182⟩,(R Z930 u81 81),(R Z1657 u128 128),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z470,(R Z4034 u91 91),Z470,Z470⟩,(R u85 Z1104 85),Z1869,(R u121 Z2979 121)⟩,⟨⟨Z597,Z4127,Z597,Z597⟩,Z1288,(R u112 Z2055 112),Z3418⟩,⟨Z751,Z1521,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3694⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
