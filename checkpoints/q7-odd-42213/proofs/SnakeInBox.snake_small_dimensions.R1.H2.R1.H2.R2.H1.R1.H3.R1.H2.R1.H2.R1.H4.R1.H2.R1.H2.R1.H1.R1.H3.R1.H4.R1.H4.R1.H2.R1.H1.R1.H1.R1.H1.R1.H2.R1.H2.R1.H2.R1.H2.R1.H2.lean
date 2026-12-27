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
private def s1970120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874358) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 55531042021381) (lf 16040960177)) (node (lf 7379382255801213173892) (lf 15906250925) (lf 1925339) (lf 3195139)) (node (lf 6641530511650192507012) (lf 101716973625493) (lf 1108003719927611542) (lf 3244369)) (node (lf 34636696870935) (lf 139101174472861) (lf 495453140528185382) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 56630687899719) (lf 2007219)) (node (lf 96217938927759) (lf 11879702695) (lf 7449747535) (lf 3211543)) (node (lf 47830836371463) (lf 106115288703145) (lf 1794259) (lf 3187075)) (node (lf 35736342749213) (lf 34638307647519) (lf 57731139051561) (lf 125354929586206))) (node (node (node (lf 11208351879) (lf 125357748158536) (lf 11208351879) (lf 11208351879)) (lf 101716705222793) (lf 8486430125394151096454) (lf 16443416757)) (node (lf 1543675923) (lf 106114751783081) (lf 1712335) (lf 3244331)) (node (lf 17593863946260) (lf 12685107355) (lf 52232909938719) (lf 116557896908816)) (node (lf 106113677910169) (lf 4362575921) (lf 876643) (lf 98967321215016))) (node (node (node (lf 79791760533807327459983364) (lf 126459138850916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532079) (lf 8560262142083443769480) (lf 8389615677)) (node (lf 29138736029701) (lf 3959857203) (lf 696388) (lf 3350935)) (node (lf 10404369013426366930962) (lf 68723570810925) (lf 486445941139456068) (lf 117657945423896)) (node (lf 417827) (lf 1597507) (lf 139104127590573) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 112713432342661) (lf 1071986469257216176)) (node (lf 9887797121270329483268) (lf 15906218125) (lf 7315497029) (lf 3293443)) (node (lf 1237015) (lf 9002857885867424759956) (lf 14564384969) (lf 3342687)) (node (lf 52231030431759) (lf 139100905906333) (lf 9076843046387410583718) (lf 15771861020))) (node (node (node (lf 13221666949) (lf 15301640259) (lf 13221666949) (lf 13221666949)) (lf 126455515504774) (lf 56630687883271) (lf 2023603)) (node (lf 927837190414786694) (lf 16040452263) (lf 7449862223) (lf 3244321)) (node (lf 87421443301523) (lf 105565532881064) (lf 1794205) (lf 3342721)) (node (lf 18143888220177) (lf 106115691405471) (lf 128108608659625) (lf 11274616867))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 44535120453701) (lf 2056315)) (node (lf 14161207443) (lf 11879702673) (lf 1712333) (lf 3178801)) (node (lf 88520954929301) (lf 9224227824150620029082) (lf 1777825) (lf 138548129792016)) (node (lf 12953329823) (lf 106115691421881) (lf 1925347) (lf 13087604776))) (node (node (node (lf 110511187370119) (lf 15435915366) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 876621) (lf 16980484285)) (node (lf 46731190509573) (lf 92484965266054652776169490) (lf 14564368533) (lf 3342661)) (node (lf 120407194837147) (lf 95509714830349899919622172) (lf 130307766132933) (lf 15771828248)) (node (lf 55528357437477) (lf 1614019) (lf 1648378493627121710) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 125907840311429) (lf 1007715)) (node (lf 918820095555379332) (lf 4228259887) (lf 14027432077) (lf 3178765)) (node (lf 30238650343447) (lf 34638307680295) (lf 14564368537) (lf 3309923)) (node (lf 105014032031887) (lf 9298010295745849426076) (lf 7047274597) (lf 98966650126366))) (node (node (node (lf 4764803079) (lf 876611) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 113812943986823) (lf 1859795)) (node (lf 2951695233922430500872) (lf 8781505959783715618958) (lf 16040714439) (lf 3260709)) (node (lf 118207768879239) (lf 4228358203) (lf 2072789) (lf 9663963152)) (node (lf 10625612834976808796184) (lf 12953575583) (lf 15638241481) (lf 1597475))) (node (node (node (lf 40134925950983) (lf 14227955796) (lf 40134925950983) (lf 40134925950983)) (lf 483373) (lf 468418346611163144) (lf 13946297033705294348346)) (node (lf 29138736029715) (lf 12953460909) (lf 1712273) (lf 3309875)) (node (lf 119309428007049) (lf 33539064504349) (lf 6913040483) (lf 92369177608216)) (node (lf 12953329821) (lf 106115691389089) (lf 13429720636300764741676) (lf 125355600674856))) (node (node (node (lf 92919001325701) (lf 16913358972) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 12175328519692063703106) (lf 16779231422)) (node (lf 83418980840616371454885892) (lf 33538661834773) (lf 6308945990) (lf 3260743)) (node (lf 33537319477269) (lf 103916399665309) (lf 8707908163813707907236) (lf 92369446043676)) (node (lf 55528894341157) (lf 1613893) (lf 1958095) (lf 138550545711156)))) (node (node (node (node (lf 2483200005) (lf 15772155968) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 8412670172895966150788) (lf 2023669)) (node (lf 25840603750407) (lf 7449468967) (lf 15906480269) (lf 3178773)) (node (lf 47832447000599) (lf 34088551858214) (lf 1794139) (lf 3244399)) (node (lf 855771900802154638) (lf 35738356211759) (lf 7047274537) (lf 13087522846))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 468400752277356552) (lf 127008023109831) (lf 16980549861)) (node (lf 97317584773257) (lf 35737416605737) (lf 1513254010252525640) (lf 3309863)) (node (lf 1253401) (lf 8254906427) (lf 2072733) (lf 105562780467216)) (node (lf 88521357631641) (lf 1581121) (lf 1049465172316979368) (lf 15301640227))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 114912455598217) (lf 2056411)) (node (lf 46732801122323) (lf 12953460881) (lf 14698602707) (lf 3211583)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 1876069) (lf 10201096216)) (node (lf 12953329809) (lf 869299194305118368) (lf 15906676909) (lf 138549740404776))) (node (node (lf 110511187435657) (lf 7315365933) (lf 1695939) (lf 1024065)) (node (lf 99516071190661) (lf 32988906012692) (lf 972895731106496662) (lf 3260747)) (node (lf 1302559) (lf 106115557138589) (lf 57731273252903) (lf 10469531676)) (node (lf 88255274414894044026257412) (lf 46734143692805) (lf 16040911023) (lf 13422362678))))) (node (node (node (node (node (lf 155655) (lf 876598) (lf 155655) (lf 155655)) (lf 125905424130181) (lf 97926681079912863791333380) (lf 16040927409)) (node (lf 7379454313395251101828) (lf 12684992677) (lf 1053962173398220994) (lf 3227907)) (node (lf 7822122132367603810436) (lf 103915996881045) (lf 14564384981) (lf 3211615)) (node (lf 34636696838159) (lf 103915996946589) (lf 495452590436827174) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 47833655336967) (lf 2056439)) (node (lf 113810124972175) (lf 12819243183) (lf 6375989319) (lf 3277079)) (node (lf 47832447049751) (lf 106115288703129) (lf 2056411) (lf 3219847)) (node (lf 18144022437905) (lf 11732417495893935570990) (lf 7047028777) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 126457259802696) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 8486466154191170060422) (lf 2023655)) (node (lf 3422724115) (lf 11879702697) (lf 14027448465) (lf 3260715)) (node (lf 13745371906056) (lf 16845873339) (lf 52232641437727) (lf 117657408552976)) (node (lf 10805829785) (lf 4362575905) (lf 1007723) (lf 11274731560))) (node (node (node (lf 84122371432583) (lf 15301697636) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 8560262142083443753096) (lf 68727664902204)) (node (lf 46730922074117) (lf 3557187603) (lf 696340) (lf 3178821)) (node (lf 10404369013426501148690) (lf 68723570810909) (lf 486445941139456036) (lf 125354526933016)) (node (lf 811043) (lf 565315) (lf 9298226494919463764140) (lf 109963242962996)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 125908377215173) (lf 130857723101360)) (node (lf 9887797121271134789636) (lf 8707709976289488437388) (lf 5167947789) (lf 3326211)) (node (lf 17044108140563) (lf 9002839869819446395028) (lf 14564384921) (lf 3162467)) (node (lf 2287540397372235497486) (lf 7084401006900703232156) (lf 9076870068535266164902) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 15302418532) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 98531217785703672605851654) (lf 2056419)) (node (lf 927837191354310790) (lf 12819226767) (lf 6375989263) (lf 3178789)) (node (lf 118207768879251) (lf 101716906541208) (lf 16980336853) (lf 83572547584016)) (node (lf 35736342732825) (lf 12953575611) (lf 15638257865) (lf 12080021539))) (node (node (node (lf 22541129293831) (lf 117661971955796) (lf 22541129293831) (lf 22541129293831)) (lf 8560118009301034123400) (lf 40136939708425) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 106114751766697) (lf 14027432081) (lf 3244337)) (node (lf 88520954929289) (lf 1548349) (lf 1712289) (lf 85772107743256)) (node (lf 106113677893785) (lf 106115691421873) (lf 2056427) (lf 109962437656616))) (node (node (node (lf 110512261111943) (lf 15772467302) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 745551) (lf 1139548161054703804)) (node (lf 46732801187861) (lf 12550840499) (lf 9002984002601856041108) (lf 3162439)) (node (lf 981886983818403986) (lf 106115557187765) (lf 128108474179749) (lf 138548666662936)) (node (lf 29139809902597) (lf 1630403) (lf 1958119) (lf 126455917625396)))) (node (node (node (node (lf 106662426886276) (lf 125357211287616) (lf 106662426886276) (lf 106662426886276)) (lf 30239321546759) (lf 125908377182341) (lf 1007667)) (node (lf 918828891648401540) (lf 7449485359) (lf 1679557) (lf 3244301)) (node (lf 47830836387863) (lf 34638307680279) (lf 119311307448473) (lf 3342691)) (node (lf 105014031999119) (lf 1564735) (lf 57731273498697) (lf 10603642910))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 468400752277372964) (lf 127008023060679) (lf 1859763)) (node (lf 2951695242168969052172) (lf 1450033) (lf 16040714383) (lf 3309861)) (node (lf 118208171532435) (lf 4094124083) (lf 1745053) (lf 92368640737296)) (node (lf 10625612834976808796176) (lf 12819325087) (lf 15638241449) (lf 13422362659))) (node (node (node (lf 22541666164741) (lf 15772319828) (lf 22541666164741) (lf 22541666164741)) (lf 876589) (lf 468418346611146760) (lf 2072827)) (node (lf 46730922074131) (lf 11879686289) (lf 14430150867) (lf 3178813)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 106993846205060452603936802) (lf 98966247473176)) (node (lf 106113677861009) (lf 106115691323553) (lf 13429788191944845393964) (lf 126455112319016))) (node (node (lf 110511187370117) (lf 3020201997) (lf 1695949) (lf 16779165886)) (node (lf 99516071190675) (lf 29140480991253) (lf 6308945942) (lf 3342663)) (node (lf 33537050976269) (lf 139100906021045) (lf 9003056068993060733092) (lf 98966515908636)) (node (lf 55528894275589) (lf 46734412161093) (lf 1958063) (lf 12885426230)))) (node (node (node (node (lf 4630683653) (lf 138551351017536) (lf 4630683653) (lf 4630683653)) (lf 56628540137479) (lf 1630279) (lf 2056437)) (node (lf 9961593105863934074886) (lf 4228243471) (lf 1695823) (lf 3227925)) (node (lf 30238650327059) (lf 34088551858198) (lf 8255168603) (lf 3285391)) (node (lf 1318945) (lf 35738356211743) (lf 57731273269289) (lf 109961766567966))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 97318121824421) (lf 118211393151111) (lf 16980549813)) (node (lf 7674638256168252850316) (lf 26941055115281) (lf 1513254010252525584) (lf 3326247)) (node (lf 18143619768341) (lf 3959840795) (lf 16980287693) (lf 9664225296)) (node (lf 106113677910173) (lf 4362592317) (lf 1925227) (lf 15435874339))) (node (node (node (lf 40133852274697) (lf 14362173526) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 8560262142083443769540) (lf 2056379)) (node (lf 15944596496389) (lf 7084346957107568115856) (lf 14430134419) (lf 3244351)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 59930162520133) (lf 13087473688)) (node (lf 7084274890716363292816) (lf 869299194305052832) (lf 16980484301) (lf 12080037940))) (node (node (lf 110512261177481) (lf 3984766962290204639244) (lf 1794255) (lf 25770819648)) (node (lf 117108257235077) (lf 29140413874196) (lf 1108004270019068054) (lf 3293515)) (node (lf 52229017165847) (lf 139101174472885) (lf 495453140528414790) (lf 13087506460)) (node (lf 99517413531813) (lf 55530236715013) (lf 16040714415) (lf 14227767350))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925174) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 117111747322053) (lf 130857723298000)) (node (lf 7379454317793297612932) (lf 15906218149) (lf 1679437) (lf 3252619)) (node (lf 7822230218758660702340) (lf 6936804533563976614036) (lf 119311441764553) (lf 3277151)) (node (lf 52228882882575) (lf 139100905971885) (lf 9076870068535266394310) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 56629748359175) (lf 2023651)) (node (lf 113810124955783) (lf 16040468655) (lf 7449731143) (lf 3244315)) (node (lf 47832446984199) (lf 101716973658265) (lf 1794261) (lf 3309947)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 15638257893) (lf 15771877406))) (node (node (node (lf 13355901063) (lf 13422649416) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 2023639)) (node (lf 10134659219) (lf 106114751783057) (lf 14027432137) (lf 3309867)) (node (lf 17593863946248) (lf 12819325107) (lf 1576312102422429726) (lf 126453501706256)) (node (lf 106113677910161) (lf 4362477601) (lf 1941739) (lf 105564391079976))) (node (node (node (lf 110510650499207) (lf 15772450916) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 647245) (lf 16980599021)) (node (lf 46732801155093) (lf 3959873587) (lf 5704810516) (lf 3227973)) (node (lf 87421711769747) (lf 68723570745373) (lf 468429893160960036) (lf 126454038577176)) (node (lf 1351717) (lf 581699) (lf 1957999) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 109964048269376) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 117111478853765) (lf 130857454665904)) (node (lf 86321394720901) (lf 1433647) (lf 1712333) (lf 3350935)) (node (lf 30238247673875) (lf 9002857884217955877012) (lf 119311441666201) (lf 3195235)) (node (lf 3468267126628559306766) (lf 9298023808194401697964) (lf 9076870067985174806694) (lf 10603487262))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 118211393167559) (lf 2056403)) (node (lf 26940249612297) (lf 16040583343) (lf 14027448519) (lf 3195173)) (node (lf 87421443301511) (lf 105565532782744) (lf 16980336797) (lf 85771570872336)) (node (lf 35736342732817) (lf 106115691307167) (lf 15638257833) (lf 442403))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034107016) (lf 468418346611163204) (lf 8389615675)) (node (lf 1220629) (lf 11879686313) (lf 1712329) (lf 3162419)) (node (lf 101715631349911) (lf 35738222026805) (lf 14497218720) (lf 86871619387416)) (node (lf 10805813401) (lf 106115691421857) (lf 1941613) (lf 116559507521576))) (node (node (node (lf 84122371432581) (lf 138553901154406) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 876623) (lf 16779231470)) (node (lf 46732801122309) (lf 12148170899) (lf 1761367) (lf 3211591)) (node (lf 981886983952621714) (lf 106115557187741) (lf 9003074085041039229124) (lf 86871887822876)) (node (lf 55528894308389) (lf 1728707) (lf 16040911055) (lf 12080472116)))) (node (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 7822338331541218279556) (lf 811059)) (node (lf 1171471) (lf 4228243495) (lf 15906480325) (lf 3211535)) (node (lf 30238247673863) (lf 30239992635415) (lf 14564270233) (lf 3244397)) (node (lf 720663361889681550) (lf 35738356244535) (lf 57731273498665) (lf 105563719991326))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 468396903785332744) (lf 118210990497927) (lf 1728691)) (node (lf 2951695242168969035784) (lf 35737416622121) (lf 1071971074416623758) (lf 3326245)) (node (lf 711652314142883974) (lf 8254890043) (lf 2072781) (lf 98965710602256)) (node (lf 10625612834976808763408) (lf 12819226783) (lf 128108474212521) (lf 14227767331))) (node (node (node (lf 40133852209157) (lf 138552693194836) (lf 40133852209157) (lf 40133852209157)) (lf 483375) (lf 114912455614661) (lf 16980599003)) (node (lf 29139004465171) (lf 12953460905) (lf 14698586323) (lf 3277117)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 15504023779) (lf 10200989720)) (node (lf 10805780625) (lf 106115288670369) (lf 16980484325) (lf 11275165736))) (node (node (lf 110512261111941) (lf 7315234853) (lf 1679555) (lf 16510730430)) (node (lf 117108257235091) (lf 33538661720085) (lf 5839044630) (lf 3195211)) (node (lf 270233571774644236) (lf 139100906021021) (lf 9003074083391570215076) (lf 10469425180)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 16040714415) (lf 548918)))) (node (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 47834058006599) (lf 2007267)) (node (lf 9961593105864873598982) (lf 7449600047) (lf 5436465223) (lf 3277077)) (node (lf 47832446984211) (lf 30239925518358) (lf 8255135771) (lf 3342703)) (node (lf 18144022470681) (lf 35738356146207) (lf 7047258185) (lf 116558836432926))) (node (node (node (lf 11208302727) (lf 116561655005256) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 127008023044231) (lf 16443547861)) (node (lf 7674638256168252850312) (lf 35737416572945) (lf 14027448521) (lf 3162411)) (node (lf 13745439023113) (lf 8254873627) (lf 16980222109) (lf 13087408144)) (node (lf 10805829789) (lf 35738356162593) (lf 893035) (lf 1925155))) (node (node (node (lf 40134926016521) (lf 15772336214) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 7969930299079227113608) (lf 16846119099)) (node (lf 29139004497941) (lf 1466419) (lf 14698569875) (lf 3277119)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 55531981545509) (lf 109961363914776)) (node (lf 303139) (lf 869299194036617376) (lf 16980484269) (lf 105565196386356))) (node (node (lf 110512261243017) (lf 11879686309) (lf 1925327) (lf 3162371)) (node (lf 117110136316053) (lf 32988905898004) (lf 9076770979996205891734) (lf 3342667)) (node (lf 52231030448159) (lf 106115557073053) (lf 495453140528414758) (lf 109961632350236)) (node (lf 125905692598437) (lf 55531042086981) (lf 16040960233) (lf 14362001462))))) (node (node (node (node (node (lf 1106053) (lf 16912449590) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 125907840344261) (lf 130857723297968)) (node (lf 24740957921293) (lf 15906349229) (lf 5436448837) (lf 3260675)) (node (lf 7822230220957683957892) (lf 9002857885867424759972) (lf 119311441764505) (lf 3318163)) (node (lf 52231030431767) (lf 139100905971869) (lf 9076870068535266394278) (lf 10469859356))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 95668787273862) (lf 56630687948871) (lf 2023635)) (node (lf 783713206245908614) (lf 12819226791) (lf 5302181903) (lf 3211553)) (node (lf 84022336846697872777953286) (lf 106115288604825) (lf 2072795) (lf 3342715)) (node (lf 35736342749201) (lf 11732412989545260630046) (lf 128108608659657) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 15772221512) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 1646665) (lf 16577781975)) (node (lf 12013723795) (lf 12953460911) (lf 14027432137) (lf 3326251)) (node (lf 17593863929864) (lf 12819325083) (lf 1777873) (lf 15771762704)) (node (lf 10805829777) (lf 292768064666468384) (lf 1958123) (lf 11274838056))) (node (node (node (lf 92919001325703) (lf 138553766936676) (lf 92919001325703) (lf 92919001325703)) (lf 128655344124076) (lf 745549) (lf 139105067180221)) (node (lf 29139004465157) (lf 3691405331) (lf 5704810516) (lf 3293509)) (node (lf 102815008792731) (lf 95507501207548606221221916) (lf 486445941139210276) (lf 10201423896)) (node (lf 29140078370853) (lf 811075) (lf 1648378493627318350) (lf 117659824472116)))) (node (node (node (node (lf 1597575) (lf 116561118134336) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 125907571875973) (lf 129757943038128)) (node (lf 112711552966797) (lf 3288719399) (lf 15906513101) (lf 3178761)) (node (lf 47830433718291) (lf 9002857885867424645268) (lf 14564368585) (lf 3228003)) (node (lf 105014166282391) (lf 9298023808194401632412) (lf 1908841) (lf 92369580261406))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 127007486189767) (lf 2056371)) (node (lf 2951623176328392572936) (lf 16040452239) (lf 16040730831) (lf 3227941)) (node (lf 118208171548823) (lf 1531963) (lf 1745101) (lf 86871082516496)) (node (lf 35736342700049) (lf 12953575599) (lf 128108608430249) (lf 12885426211))) (node (node (node (lf 40133852209159) (lf 126458065109076) (lf 40133852209159) (lf 40133852209159)) (lf 385069) (lf 468414498119122952) (lf 8255135803)) (node (lf 15944596496403) (lf 106114751766673) (lf 14027399313) (lf 3277107)) (node (lf 101715631349909) (lf 35738222026781) (lf 1859683) (lf 10200834072)) (node (lf 106113677893777) (lf 106115691389105) (lf 68726792429613) (lf 117659019165736))) (node (node (node (lf 110510650499205) (lf 16912449643) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 876635) (lf 137455464202430)) (node (lf 83417800140907063963435012) (lf 1482805) (lf 52232641372183) (lf 3227975)) (node (lf 33537051025429) (lf 139101174472891) (lf 9003074085041039229092) (lf 10469269532)) (node (lf 55528088969221) (lf 1859779) (lf 16040911023) (lf 15772057652)))) (node (node (node (node (lf 4630585349) (lf 12885778496) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 8412634141899923931268) (lf 8188084274)) (node (lf 25840603766799) (lf 3154436111) (lf 1941709) (lf 3244303)) (node (lf 47830433718279) (lf 34638307581975) (lf 977398781112287384) (lf 3342701)) (node (lf 855771900802187414) (lf 35738356244511) (lf 7047274569) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 1925315) (lf 4765048839) (lf 4765048839)) (lf 468400752277372936) (lf 127007083520135) (lf 9224480056518695862450)) (node (lf 97316511015049) (lf 26941189333009) (lf 1712209) (lf 3211559)) (node (lf 963857191810515078) (lf 4228341787) (lf 1679517) (lf 9664118800)) (node (lf 10625612834976674545680) (lf 864796144299262110) (lf 15638012073) (lf 14362001443))) (node (node (node (lf 40134925950981) (lf 125358687682646) (lf 40134925950981) (lf 40134925950981)) (lf 876603) (lf 119310502125705) (lf 16980598971)) (node (lf 46731190509587) (lf 11879653521) (lf 14295916691) (lf 3309885)) (node (lf 7969822190145161576596) (lf 35738221977645) (lf 1053968771944571074) (lf 105563317338136)) (node (lf 12953329817) (lf 869299194305118384) (lf 15906676941) (lf 15771959336))) (node (node (lf 92919001391241) (lf 4094009357) (lf 1925325) (lf 137455464202430)) (node (lf 117110136283283) (lf 32988906012708) (lf 1108004270019068102) (lf 3244363)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 9003074085041038983332) (lf 105563585773596)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 16040911055) (lf 1597494)))) (node (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 56630151028807) (lf 2007251)) (node (lf 87420906365063) (lf 4058562945784431820814) (lf 6376005711) (lf 3293461)) (node (lf 30238650327047) (lf 34088551759894) (lf 67076518273050) (lf 3252619)) (node (lf 18144022470673) (lf 34638576148511) (lf 7047258153) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 117661166649416) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 7896134315035445444742) (lf 16443547829)) (node (lf 7674638256168252833928) (lf 11215908654132681342992) (lf 14027448521) (lf 3195179)) (node (lf 144128933447761928) (lf 12819341499) (lf 1135026967093543068) (lf 109960827043856)) (node (lf 88521357598865) (lf 4362592305) (lf 909419) (lf 16912449571))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 1925293) (lf 8560226109437932765320) (lf 2072701)) (node (lf 46731190542357) (lf 3691421747) (lf 1744981) (lf 3326271)) (node (lf 32437673631771) (lf 33538661785629) (lf 59930162274341) (lf 116558433779736)) (node (lf 319523) (lf 869298094524989600) (lf 15906480301) (lf 12080144436))) (node (node (lf 6198790635083801870468) (lf 12685025453) (lf 1794243) (lf 3187075)) (node (lf 117110136283269) (lf 103916265447589) (lf 1108004270018969750) (lf 3211601)) (node (lf 17044242358287) (lf 139101174472877) (lf 468430992672604198) (lf 116558702215196)) (node (lf 99517145063557) (lf 46734412128261) (lf 16040960209) (lf 15301640246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3a328c5c30ca1 0x99a182c3050c42 0xbe2439c3ab075e 0x13da43ac2df01ca) (w 0x3940a048778c8a 0x15c430e857690f3 0x15de08c81408ae3 0x21ee313862d0cd9)) (q (w 0x48c43ec2df0635 0x220632284fa90ff 0x8fe186823f0611 0x13fa441c12309e9) (w 0x13aa27cc4f90c4e 0xbe227fc0ff081a 0x17543f4488581ba 0x175442648878fe2))) (q (q (w 0x7243d3488990aa 0x70c0ad488b9036 0xc9419187c4911b 0xea41d68266911f) (w 0x22462a8857a875b 0x99a449c5110f99 0x144441e4895876a 0x134c44048978a2a)) (q (w 0x20fa44cc7e70fca 0x19c244dc50b0a2a 0x17ac337489d8762 0x22862ea856c913f) (w 0x228e3f983270f85 0xcf40b148a58eaa 0x9540b1433d8a3a 0x1d44190875684ab)))) (q (q (q (w 0x1454406451d911e 0x22a6329866a914f 0x1db2455c43509f1 0x1a8409348ad8396) (w 0x22be0fd82668d43 0x1dc2458c2cb04cd 0xc62459c777064e 0xf7a45ac29b052e)) (q (w 0x14543be48b785aa 0x22ee16f82fa9173 0x22f642a80fd0fe1 0x223c3ee83270f81) (w 0x1b1438386fa917f 0x99a460c25908e2 0xbb418448c38be6 0xb541eb48c581ee))) (q (q (w 0x232621a8012918f 0x1754465c5f30c0d 0x7041d883dc919b 0x96434686c6919f) (w 0x23461d881988d8f 0xdec0fd887307ad 0x1f3c19287e691a7 0x235e091878e91ab)) (q (w 0x23663ed83250f85 0x1f7246dc27d04cd 0xfac46448dd83ae 0x237e0eb88109193) (w 0x1532362c6c504b1 0x125430248e18386 0x23460e488d0892b 0x5523ccc7990025))))) (q (q (q (q (w 0x102c2b9407980f2 0x197632e863691c7 0x1caa472c6530cd9 0x1c7c34148e780ba) (w 0x23ae00286c111d3 0x23b61b9838504cd 0x11c400288e90ded 0x22be457830a91d3)) (q (w 0x1bda477c2df05ed 0xd2c18448f18e3e 0x23d616f831891e7 0xe261ba838904cd) (w 0x32a345c68d0d15 0x7b411940cb85da 0x23de07584e28d1b 0x23e640983f71019))) (q (q (w 0x120a47dc34b07b5 0x183430384ad0bbe 0xa0430248fd87d6 0x18142f188ff8c1a) (w 0x240e32d82669203 0xf7c1ee837d0759 0xfdc27049058376 0x242606f8772920f)) (q (w 0x1a0e34286830009 0x181c306848f0bc5 0x242e2d0844e8d0b 0x1972486c0590289) (w 0x17c485490f89b2 0x1f8c1fb87e89217 0x1ffc1fb87f89223 0x245611182669227)))) (q (q (q (w 0x96248bc0e51175 0x1b0412c48eb91d6 0x246630a83188d83 0x99a37bc6f708e1) (w 0xdc4133491b86d6 0xd0c45743718706 0x1df21c1c5cb0c5e 0xa0c18448af81be)) (q (w 0x247e07282fa923b 0xc32484c0e51211 0x16c399492185ba 0x17842b7492380be) (w 0x249e088831e924b 0x19f633f867d0009 0x240a33fc11909e9 0x78448f49038b96))) (q (q (w 0x1643a1491f83ba 0x24ae1f884e09253 0xc7a08ac1150289 0x194c337492d8736) (w 0x24c61c9831e925f 0xe3a499c1130f25 0x20fa49ac2870686 0xecc33b493780be)) (q (w 0x24e606684e28cef 0x19da49dc4d309f5 0x1f40ae493d8cb6 0x250608484f4927f) (w 0x246a4a1c3630eed 0x134c275491b86ee 0x18342478606928b 0xf64162891a891f)))))) (q (q (q (q (q (w 0x37c3ba494787ba 0xf642f088729293 0x252e329837b0cd6 0x19ac317827d060d) (w 0x17f414542818502 0x136427b494d85a2 0xf7c13e8304929f 0x17c02c873e92a3)) (q (w 0xdec438891a92a7 0xdb41be826692ab 0xbac105830686db 0x7441ef495784ba) (w 0x574011830a92b3 0xb1c1ee495b81f2 0x257e260854c92bb 0x25860ad802102ad))) (q (q (w 0x24ea4b1c1670691 0xfc42b2493b8a06 0x84011830492cb 0x168c2cc884292cf) (w 0xa9c021822692d3 0x25b62ea866a92d7 0xc124b7c42109e9 0xa8c46d4971819a)) (q (w 0xc3c17583df11b7 0x75c1ee430f8612 0x25d607e84ea92e7 0xc1a4bbc62b0cdd) (w 0xc2a4bcc61d0c66 0x25d24bdc61d0c66 0x18324bec64109a6 0x124bfc5b1099a)))) (q (q (q (w 0x174229468b8d16 0x260e130838e9303 0x15f24c2c5e50cdd 0x247418549878aa2) (w 0x240038136923b 0x26161c989849313 0x10844c5c5510afd 0x263e2a3860a931b)) (q (w 0x11824c8c9030cdd 0x40a4c9c4cd0b56 0x240a4cac00d000e 0xdbc1334997854a) (w 0x9841c8499986fe 0x15542c2426184b6 0x267601284ea9337 0x240a21bc4371325))) (q (q (w 0x267e33a86710be6 0x192418d83930ce1 0x23c437249a18c26 0x267a372c40308e2) (w 0x190c2f5893d112a 0x1e9c0918806912b 0xddc16883de91e3 0x268e3158574927b)) (q (w 0x240c13383b30ce1 0x18bc2e2866a934b 0xdec1ec8309061e 0x19cc3118674861f) (w 0x1e8c09188008ce7 0x21241fb88668ceb 0x26a61768136934f 0x1102222c3eb0889))))) (q (q (q (q (w 0xfbc2ab444187d6 0x10fe1f5843e8aaf 0x105220cc3e90831 0xfa420b441587d2) (w 0x110e1f58442882f 0x24d22f1c5c50bc5 0x141c4be46678cce 0x174e2de85d2926b)) (q (w 0x8722e8c5bd0ba1 0x77c10f421d83be 0xba60f082e8843f 0x10aa201c3e30805) (w 0x7740fa442b87ca 0x17a62df85e883eb 0x154a2f3c5bf0bcd 0x7740fb45538b82))) (q (q (w 0x7e60ee81f883ef 0x2492471c63d11c5 0x19044ba49258c72 0x25f62c9898c92eb) (w 0xa024c6c1231259 0x97c47e4281870a 0xe0e30d838291fb 0x21ca4a5c6391295)) (q (w 0x1a2400249ab900a 0x1a0634080048d13 0x962002c6870009 0x1afc12c46878d7a) (w 0x96636182588d7b 0xba235fc6cf05d1 0x1b3417446c38da2 0x1b3637a847085d3)))) (q (q (q (w 0x11c2367c6f908e1 0x1bf423846d18df6 0x1bd6387855288e3 0x154a37cc7130aa5) (w 0x1c442a946fb8e1a 0x154e38585528dfb 0x1942385c7270ca1 0x1c8437546518e4a)) (q (w 0x1a1e39086868dd7 0x154a174c72105d1 0x1c8c35645538e42 0x1a0639186808d5b) (w 0x1b3235ec7230d79 0x1c8c37d46cd8e46 0x1a6e38f869a8df7 0x1bba357c71f0d5d))) (q (q (w 0x1c7c37a46ef8e3e 0x1ac638d86b08deb 0x12378c71b0de1 0x1c6c12c40058e36) (w 0x1b3e38d86ce84b3 0x1b9a34fc7070d3d 0x1c1c34446e78e0e 0x1b4638386d08d13)) (q (w 0x1ad236fc6e10dbd 0x1b8435d46b58dc2 0x1b8641b80128d77 0x4a23cc4790025) (w 0xfa400943ed87da 0x1c1e3d8801287d3 0x4a386c8350025 0xfac00943e187c2))))))) (q (q (q (q (q (q (w 0xfbe1f7801287d7 0x4a23ac4750025 0x1f24009447f88fe 0x1c4641580128e1f) (w 0x4a389c81f0025 0x202c009471b9046 0x1c8641d80128e3f 0x4a391c8270025)) (q (w 0x20bc00947258fee 0x1d6e3ad80128e4f 0x4a3d8c7e10025 0x1dec009473d8e7a) (w 0x4600884828027 0x120a005c00b0905 0x78c37c400f801e 0x1be60f186fc8907))) (q (q (w 0x1bea2a9c1e30aa5 0x78c37a46fb83c6 0xa0631d82808deb 0x21fa37ec32111a5) (w 0x1a421b477b8736 0xd641ad878a886f 0x168c2cf88408f93 0x16c420584628fc3)) (q (w 0x118a405c4cd0fef 0x207e2d884cd081e 0x208e1cd81230635 0x15bc17585d9071d) (w 0x18fc4bd83050616 0x1812413c5b30402 0xc22415c5d70992 0x18bc32d891d071e)))) (q (q (q (w 0x804176830a905f 0x20de07584e4906b 0x20ee26685b708c1 0x234e3f184210fd5) (w 0x16b44d6c5eb0c0d 0x19c415683b6935f 0x1b424d8c65311ca 0xc2a4d9c5430a82)) (q (w 0x186c41749b583fe 0x1f8c2ce87e8905f 0x219c2ce8848936f 0x176411189029373) (w 0x17ac4d7866f0b0e 0x26ee2d985550c86 0x19c4339827f132d 0x19141d883dd07b2))) (q (q (w 0x9e0138306932f 0x99c4abc95705d6 0xf7c1ec82810546 0x85c4754281861e) (w 0x194c33849bd8422 0xdec31d8280937f 0xbac4ab83088503 0xb3c162826692af)) (q (w 0x270610a857c858b 0x23aa4e1c215130d 0x77411949c585ca 0x201416249c783be) (w 0x37c27149c98e6e 0x1cdc0e787749397 0x273e173831a939b 0x19144df410d821a))))) (q (q (q (q (w 0x274e1d8879293a3 0x42e069810b0281 0x185a4eac1110281 0xec44e849d78ab6) (w 0x1a76002869c93b3 0x21da4edc2150afd 0x4438f49dd885a 0x114a4efc00b001e)) (q (w 0xc724f0c05f07ee 0x1bc05f49e38426 0xec41ed408d811a 0x73c0dd872e93cb) (w 0x279e088831a839f 0x1b724f4c6d306cd 0x1b7619883a504b2 0x1aca4f5c39307b5))) (q (q (w 0x13fa4f6c1f90d12 0xf8c27044ff8c82 0x27c62ee88a893df 0x21ca4f9c32d0609) (w 0x6ec4f249f58bba 0xafc34386c893ef 0x191c21984f68d93 0x27ee13785d293f3)) (q (w 0x242e1f283e31215 0x158a490c1e51241 0xaa447649fd8b82 0x18542bf49ff8b8e) (w 0x280e4f287929403 0xa3c18f4a0586f2 0xa4418c4a078522 0x77c0ee82349413)))) (q (q (q (w 0x28361fe84e09417 0x3c20e2c1c513c9 0xd42bf40f18d3a 0xa4c14789868d3b) (w 0x28462a88562941f 0x1e2a509c4a90af5 0x1a7250ac37b06f2 0xe4c18c469d8066)) (q (w 0x27d62e289f4942f 0x183250cc3390749 0x15442b04a1b8bd6 0x287e02f8234943b) (w 0x1c5a510c0110e49 0x1b1e2de89fb0d8e 0x2152511c5eb0ce5 0x10cc2c24a258c82))) (q (q (w 0x1142513c5eb0b56 0x16f44fe4a2980be 0x28ae01583e893fb 0x452516c5dd0415) (w 0x6411a4115809a 0x440078710945f 0x18ec5124a318016 0x19142f5858a944b)) (q (w 0x28d616382669467 0x277a51bc08902e9 0x17cc33949df9032 0x28ee16c87369473) (w 0x28f62de85c10ac1 0x239251fc1110639 0xe144f84a418be2 0xa1445443858c76)))))) (q (q (q (q (q (w 0x291600883ea9487 0x6ec4cf82d107b5 0xae43624a478762 0x3c3914a49856a) (w 0x292e42e80110016 0x17ac28086310b09 0x25da526c5ab0866 0x28cc526858512d6)) (q (w 0x25ae21986470bd6 0x267a4bbc16f0a3d 0x18443314a3390e6 0x9bc135826d0ac6) (w 0xb1c4398990949f 0xfec227499185a2 0x29462a8856487f7 0x25aa529c2150469))) (q (q (w 0x12942bf496b8b56 0x8542a885951386 0x16ac2f5848e94ab 0x141426989f894af) (w 0x16ac219846093f3 0x13ac249841694b3 0x297600480f714b7 0x269232bc6570cd5)) (q (w 0xe144e888e5055a 0x29862f7858a94bf 0x99c47685dd0cd5 0x29960078a2a94c7) (w 0x299e336862b0b09 0x2752534c3b5133d 0xb4451a4a6b81be 0x171c2e5866c946b)))) (q (q (q (w 0x29be1c2887294db 0x19ca538c62f0615 0xddc48d88730bf2 0x29d620d850094e7) (w 0xb641ef4a778212 0x10b421a8a4494f3 0x29ee07b83ea948b 0x16242c282a9044d)) (q (w 0x155e2e485568b13 0x29f6230802508b5 0x13aa53fc41908b5 0x9c1844a8181ee) (w 0x2a0e26d83ec804f 0xb24481867704cd 0x17c4480467785a6 0x17cc1da866e950b))) (q (q (w 0x19de33b860c950f 0xc1a544c1110f3d 0x18a43358027145a 0x107c5094a8b8c46) (w 0x2a364f78820883f 0xc62547c229048d 0x15ea548c3990432 0x2ea250c4a1093a)) (q (w 0x7d200fc0bd003e 0x191451341f584ea 0x24b6088892c944f 0x2a4e20080e309cd) (w 0x254254ac4bd0a99 0xc3a4a8c87306ee 0x19e43ec430f8c76 0x41c0068082952f))))) (q (q (q (q (w 0x25864b0815702b6 0x2a6632185eb1321 0x183a54dc3f7089d 0x17342b04a9d8bae) (w 0x2a8603483ec953f 0x2a8e49e887307b1 0x1f4a552c12309e5 0x572553c7cb0b2e)) (q (w 0x15ca554c1570076 0x1b8c2014aab92f6 0x24741054aad8cfa 0x2ac60e583d8955f) (w 0x15ba559c6410611 0x15ba55ac5d9040a 0xa941b64ab78aaa 0x6ec1d883d90ce6))) (q (q (w 0x13343074905920a 0x43410c89c49573 0x15324e2c31f0636 0x2af62848abb899a) (w 0x2afe0ef81e10631 0x28aa560c321116d 0x2b0e182830905da 0x662562c0dd0281)) (q (w 0x2092563c673055e 0xc32564c5030cfe 0xf944414acb8402 0x227e321889e959b) (w 0x2b3e2fb842f0b09 0x8041824ad18c86 0x17ac3364ad3864a 0x20e256bc64315ab)))) (q (q (q (w 0x14445464ad98cf2 0x2b762f8867295b7 0x19e441c85311519 0x4400583e095bf) (w 0x25b2571c4c115c3 0xc8c1ec496d8c72 0x2b9e07582f895cb 0x209241ac63f1069)) (q (w 0x75c0ab4ae9959a 0x29460f68a5095d7 0x233a576c2850411 0xf944ed4aef85aa) (w 0x13245714af187ce 0x804190830495c7 0x2bd620584ea95e7 0x50257bc5a70b11))) (q (q (w 0x16dc1224af981be 0x1f1c10682d50642 0xf942c88af11316 0x262c4164af19052) (w 0x93412185ad041a 0x1f1c02482d50642 0xf942ce890b089e 0x20b2227c82907c6)) (q (w 0xf94564490b93f2 0x2b261b182f893f3 0x293253eca7d14fd 0x19aa526c6470212) (w 0x178431c865306fe 0x29fe3298a868bc3 0x13d257dc4c30a99 0x6fc03c4afd87ca)))))))) (q (q (q (q (q (q (q (w 0x6fe06f857680f3 0x13aa57fc2df13cd 0x10e443b4b018926 0x2c162f2857a9607) (w 0xf72571c83315c5 0x11427d4b078726 0x10ec27c4b0989ee 0x2c361ad88749617)) (q (w 0x2bd2587c05b0289 0x191452f4af58c7a 0x188c3168b0894bf 0x2c4e16f86169623) (w 0x2b2258ac2df05f1 0xb5450d4ac985be 0x1fd44fc8a8c962f 0x2c66100830a93f3))) (q (q (w 0x27e64fc8adb0eb1 0x2b6e0eb86791011 0x2b8a58dc059028d 0x70c3cb4ae3801e) (w 0xf9433f8acd0eb2 0x2074578890a963b 0x1d6456f8809089e 0x794412883915b6)) (q (w 0x2a342b28b1d0a62 0x113e2ac83e707c6 0x2092485c54b162d 0x37c0df8141149a) (w 0x14e429887791042 0x1de656c87f50336 0x1f43cb8a5915d1 0x20243bc87590386)))) (q (q (q (w 0x207441687c71216 0x163c2ce85910b3e 0x1fd42a589f9089e 0x16c405881c889f) (w 0x27bc41081450092 0x1cec088819b13f2 0x7240ec87590f2e 0x20a456f880903ae)) (q (w 0x2b82227c7f5089e 0x175432b473b801e 0x13044198ae28caf 0x14942a68779891a) (w 0x113e4fc844f151a 0x2c2a39dc8330e75 0x1cc40f481d8262 0x20a609888aa903f))) (q (q (w 0x15ca416c4d715e9 0x75c18748ab8aaa 0x2bfc3cb490b8646 0x2b6c0e483930eb2) (w 0x20242f8854d0ce6 0x1de441c873b0cf2 0x27e429885250a5e 0x2a3422787df0fea)) (q (w 0x1cee2578672889f 0x1532217c42f08b5 0x1364584475983ae 0x194c1c3896c8ef3) (w 0x1fd625f860c8f2f 0x16e24fcc5f50c0d 0x110427b4a4d8456 0x2a3616f8ae694b3))))) (q (q (q (q (w 0x220256cc4d909f5 0x2bb42b64adb89b6 0x2b7e30f86310ae6 0x20b2570c4cd08c5) (w 0xa642f440f581ea 0x3f4320830a905b 0x94014815895c7 0x804079830a95d3)) (q (w 0xb3455c4aed8c7e 0x13045424af18bb2 0x4438d4a8588e6 0x2c2e429800f0016) (w 0x13e427d843d1505 0x304475443d8c8e 0xc64548831d072a 0x80417583069507))) (q (q (w 0x22c616088b09523 0x2c5e11182c30495 0x118c258803f0889 0x190c2c24b1d88b6) (w 0x2c86321858a963f 0xac1044b238bd6 0x9341508248964b 0x872181c8ed0606)) (q (w 0x8762bd857f0532 0x1a2a14cc1c913c9 0x1d6a593c0d901da 0x1da4005800f0022) (w 0x12f4262800e9653 0x2cb608c84f29657 0x253a597c19d1589 0x144c0ae4b318c8a)))) (q (q (q (w 0x278c0fb4b3380fa 0x1b0434486af024a 0xdc27a4b358d8a 0x10aa59bc125063a) (w 0xbb43834b39893a 0x77c210857e9677 0x15ac4ba4b3d83c6 0x77c50f4b3f95c6)) (q (w 0x3fc4da4a1f83ba 0xfdc2b249b58c82 0x1c1a5a0c1e303ba 0x1efa383c0f301f2) (w 0x75405e4b438cf2 0x175455b4b4589a2 0x165c3dc87bb0402 0x2d1e2c7863b0b3a))) (q (q (w 0x2d2655f839313a1 0x18d41854b4b8f5a 0x48c446878c969b 0x77c18e488d8212) (w 0x2cf43dd4b4f83c2 0x163c2db85ad0f66 0x2d4e0248a0a96a3 0x2d563d48b4f111a)) (q (w 0x2d2c3db858f16a2 0x2d543db4b518f5a 0x55a5aac7ad1696 0x1e3403381c30e0e) (w 0x1eb40848123111a 0x22345a787ac911b 0x22365a587b716aa 0x118c47687071585)))))) (q (q (q (q (q (w 0x133403e8b17086e 0x16742c887b30f76 0x22345a8863b0f7a 0x25e403e83029697) (w 0x2d1c2b787b312f6 0x80431d87bd0baa 0x22345a88b4b0f72 0x17bc4768ac28607)) (q (w 0x175430287070ada 0x1ee42668555086e 0x16642cf87b30f76 0x223418187a90b46) (w 0xc0e31d87bd16a2 0x75421bc4d10a99 0x271c15e8731111b 0x17bc32b82669697))) (q (q (w 0x15bc30282ff040a 0x1ee426685550baa 0x16642cf87b30f76 0x1ebc5a5858f0b46) (w 0xc0c19283230f52 0x1eea17fc63b0f7a 0x192459e8393113e 0x168c181c617157e)) (q (w 0x78c0f083250f52 0x1edc3d685150f66 0x2d1259ec2ff0a16 0x54c3988707013e) (w 0x271c024805d0566 0x48c3c681c31416 0x1eb42d18b4f0212 0x78c0f08302813f)))) (q (q (q (w 0x1eb404f87a9168e 0x142c3db85150f66 0x1eda04fcb3d05fe 0x77c5a4831d0232) (w 0x1eb404f874f03c2 0x8161028924813f 0xbfe2f58643125d 0x1ed2181c119169d)) (q (w 0x179433947079682 0x78c0f08616967b 0x18b453a8582968b 0x77c33986710bca) (w 0x2d0a0f1c64503c6 0x74c3984583813e 0x424024805d02a6 0x7840ef831d1416))) (q (q (w 0x1eb42c187af0646 0x29cc0eb8aa283a7 0x160c3d783230f7a 0x246c54882668e63) (w 0x15bc11185d914e7 0x15541908201048a 0x1ee43d482d50c7e 0x1ef42c7859d0b46)) (q (w 0x29ca53ac5830f5e 0xb542ec82450446 0x160c3d783210f7a 0x155431f82010ade) (w 0x287c3d48a738b52 0x2d0e53a87310e9e 0x246c18389671675 0x91412682250446))))) (q (q (q (q (w 0x160c3d783210f7a 0x160c1eb87ae844b 0xfc05080809677 0x17bc58b858b0562) (w 0x7fc59d891b0446 0x190416a85ad044a 0x2d0c3dc8b410f6a 0x287c1c987a90642)) (q (w 0x2d3c088878d157e 0x1ebc3de844714ea 0x1cc43a786470b06 0x88c530458b8f5a) (w 0x287e08485008e63 0x16144bc81fb0d09 0x29cc398891b0bd6 0x191c04f87bd05aa))) (q (q (w 0x160c3d783210866 0x16be2c587b30b5e 0x1cc62c58a270f65 0x167c2848b531325) (w 0x1ea439885550f72 0x162c3d984330b5e 0xc0e18187ac8b17 0x3342d7c4e30f69)) (q (w 0x1240ad81530a26 0x48c3c68a0b0382 0xc8c3d68b4f0212 0x160c3d783030e9e) (w 0x1cc62c587b70f52 0x1ecc0e980fd0e0d 0x167c181874f0e62 0x1ee42c587b70f52)))) (q (q (q (w 0x3f459947078aaa 0x17ac342473183ae 0xb542d6822503f6 0x1ef430e85550e0e) (w 0x27e2c187af013e 0x1e3455f81c1160d 0xc0c5a7874f0246 0x1ebc3d6832105aa)) (q (w 0x8962c587b70b06 0x16be06680fd0b5d 0x29d4181874f03a6 0x16220e9c58b0f6e) (w 0x54c22b80690c86 0x70419185af02ae 0x48c08c878d0e9e 0x7840ef831d0212))) (q (q (w 0x1edc2c187af0f5a 0x1ecc2d5809f0b16 0x27e11287a903a6 0xc8431f836b1521) (w 0x8960d4814683a7 0x2afa22bc50d1051 0x4240f145898726 0x77c55f831d0726)) (q (w 0x1eec18187b703c2 0x257204fc7ad013e 0x2a8c49e891b10e6 0xc8c3de81d703c7) (w 0x160c3d7809f0e9e 0xc0e2f887f4813f 0x7740f0866105ed 0x160e5a2809f0f56))))))) (q (q (q (q (q (q (w 0x162e28a84cd11c1 0x16be04f891f0f55 0x17542aa892b0ad9 0x16643dc87bb0c72) (w 0x1eb230ec58f0b3e 0x1dbc0e583db0b12 0xd2c1e080eb0f5e 0x271c17b82fb0566)) (q (w 0x160c3df81dd0c3a 0x1d3c04f87ab03c2 0xeec47a45898b5e 0x77c19387af0f5a) (w 0x1eba0efc09f0f56 0xd2c1c983bb1562 0x187455f87ac8c3b 0xbec075876f03be))) (q (q (w 0x1eac0ee81e105ee 0x1d3c2c487a9013e 0x145449f409f8b5e 0x160c29887be83bb) (w 0x266204fc09f0f6a 0x1f40aa41df8be6 0x160e015841483c3 0x1bd22c4c3e70df1)) (q (w 0xf9c24145af87ce 0x154e1f385528907 0x3d21f3c3e70df5 0x143c40540f58a26) (w 0x1bd62c8898a8c3b 0x195a0e2c2d90389 0x145440f46578c72 0x1bee31f8a908df3)))) (q (q (q (w 0x20ba383c32515d9 0x1644508474f8ca6 0x1e363208a5c8edf 0x27823d4c47d1509) (w 0x186454545a18b42 0x1eb631d8a628f57 0x270a383c2ed0e0d 0x135c3c647af8b2a)) (q (w 0x16642cf88608f1b 0x1ed60088a648f67 0x1d723dbc969154d 0x19b23dcc95311ce) (w 0x1eee30d86190bee 0xcc4060869d11d5 0x8cc17d82f70522 0x85416f88f5063a))) (q (q (w 0x9b417b469d813e 0x85416f869d0466 0x1a7400a82fa8d3b 0x8d434ec44f05be) (w 0x154410a85950f7b 0x16fc34e47bf83da 0x8542ca82350f5e 0x1c642f4469d8aa2)) (q (w 0x7ce0f982fa8feb 0x2692405c09f1559 0x14e43bb481f94fe 0x108408784f49053) (w 0xcc41998318905f 0x23ae48c857c91cf 0x105a48cc2930522 0x15ae580802b0ad6))))) (q (q (q (q (w 0x154448fc4210af5 0x254e08c8142927f 0x14d44aec8651461 0x23a24c5ca410a4e) (w 0x13cc278810f084e 0x1c0c2a248e9813e 0x29ea4e1c6cd1327 0x136428049c781fe)) (q (w 0x202c27049e18c8a 0x474173831c9417 0x19f434c80ee9463 0x127c2284699813e) (w 0x7e252ec41d09e2 0x34c4f64a6184d6 0x50c13580e301ca 0x27c02f8237046a))) (q (q (w 0x4ac079815693db 0x19045578ae294c7 0x75c0ae4a6581fa 0x4439e4a738a22) (w 0x29d63a3800f0016 0x46408e81250d31 0x2a16322850094f7 0x1e3607b88350f19)) (q (w 0x20d601d803f09f1 0x253e3238433129d 0x652545c123063d 0x15042794195838e) (w 0x1bcc21541c78226 0xc4071868b1523 0x27c08581450282 0x38c1ff84e48217)))) (q (q (q (w 0x10ac37686cd0d02 0x5f418f810d006e 0x13cc2a0867f0216 0x2a085c09f0226) (w 0x5121ffc4cb0986 0x2a8e08984cb834a 0x19f24dec09f1379 0x27c002467d813e)) (q (w 0x1a0604f8680800b 0x1a0a345c09f0d15 0x27c3444683813e 0x1b1604f86c48d13) (w 0x1a1a360c09f0d81 0x27c35e4687813e 0x96604f82588d7b 0x2922460c09f1181))) (q (q (w 0x27c3644a49813e 0x3c604f80f08d93 0x1b72363c09f0d8d 0x27c4e246dd813e) (w 0x2a0e04f8a82938b 0x2cd2553c09f164d 0x1644400409f813e 0x26c0c64aad8ffe)) (q (w 0x215c0f687ce8137 0x2ac65538470955f 0x29442b184890ba5 0x1a3a528c1ed0aa2) (w 0x1a243594abf8cfa 0x1a2c23841f783ee 0x25661b6895895db 0xee43a8851d118d)))))) (q (q (q (q (q (w 0x1d5459e87ae9603 0x29bc17f8b010eca 0x25b43b1837b0ed2 0x15f2580c37b0ca6) (w 0x854583c31d0c2a 0x2c9e32288e4962f 0xec43aa887f0e99 0x7b417d4b338726)) (q (w 0x77e0ef892e85f7 0x394497c0dd0efd 0x4c441a8154966b 0x10f422084f8906b) (w 0xbe400c81f6887b 0x2a9c24141f785ee 0x1a8259dc4210846 0x44c0a046a18d02))) (q (q (w 0x2d0e06086989683 0x2bb21acc35915cd 0x138407480d707e6 0x2b9e211841d09c6) (w 0x1054012802902b9 0xb7c08c831a8053 0x2d1e16a87d6968b 0x17142e384cd0c09)) (q (w 0x15b42c1856e9693 0x160e2e485c508ee 0x161a2e4c64314d9 0x1bbc2154a6d8b4a) (w 0x18a40134b4b8dee 0x171c2e5866d0c32 0x172c31d866a804f 0x138c4294b4f8b8a)))) (q (q (q (w 0x220a5a8c0cd01fa 0x211c3d288838842 0x21ac40285150762 0x2d4e285885d0b92) (w 0xc140ae823d0415 0x2d4c013825f16a2 0x82e1e783d30796 0x55c18480c70dc1)) (q (w 0x82c31f8b511552 0xf4c1e58b53004e 0x85411b4027879e 0xb7c10a8318818f) (w 0x2d1c1c988050417 0x9c3f785c910d6 0x56c062815c804f 0x249e10a89268797))) (q (q (w 0xec43d28805168e 0x12040138b290726 0x1724435847708fa 0x11f60d18144804f) (w 0x9c5a3c5c70ce5 0x2d4607284e2804f 0x14c45a788530fde 0x21c44aa8b4e96a7)) (q (w 0x190c3374b4f84c6 0x2a463458a9096ab 0x2c962b78b250ad9 0x1b8607980f90dc1) (w 0xc7a5abc67910e1 0x158a5acc6f509de 0x19b213cc27104f2 0x2d6e2e385cb0c8a))))) (q (q (q (q (w 0x239443286190b05 0x211c2e3844d07ee 0x2174210853110a6 0x211c25b859716b6) (w 0x19e44388b490c0a 0x9c40c85c50b8e 0x922226c5c910d6 0x29622c1c07103fe)) (q (w 0x2afc0304a599612 0x10a409284f4957f 0x2d762d9844c9693 0x171c5afc3930ce5) (w 0x854500831896c3 0x172443588051403 0x2d6c42e842116c2 0x16c442385c910d6))) (q (q (w 0x11342c78b5d0fae 0x20642988b5696bb 0x2d645964b63804e 0x21ac4028b65842a) (w 0x2d845ad885d0b92 0x1da428a888c96cf 0x1f5c16d85b916ce 0x9c2e4826304be)) (q (w 0x241c423402790ca 0x9c5b188530b6e 0x9e5ae8865089a 0x97e30c8629060d) (w 0xbda226c9bd0465 0x1a2435c45c983ca 0x7b417b421d843a 0x67400d80f096bb)))) (q (q (q (w 0x50c2d084530426 0x43457f831f028a 0x17c40287a50222 0x219442383930762) (w 0x16942d58b550fae 0x163c41985cb135e 0x171c30584b70c0e 0x1392078c0270b8a)) (q (w 0x1686072810d87ee 0x1d1c210805b08a1 0x12dc5ad84d110ba 0x3c443585b7108e) (w 0x171c30586070b1e 0x1e925aac0270b8a 0x2d1c1c983b1124e 0x21ac4028b550fae))) (q (q (w 0x3c63b4881901e2 0x7d62b281f50ac1 0xc622b0c2e105ed 0x26f42bf4b5585ca) (w 0x2d9e3448a4896c7 0x2da60f482b90471 0x7be0f784010ac9 0x85e10b84290de9)) (q (w 0x2dae0d784d10e8d 0xf1a5b6c67901e1 0x2d845a98b6f8696 0x21c42688747057a) (w 0x3c45b587d716da 0x9c2e285c70c16 0x14c442940f18ed2 0x1d1c02d845307ee))))))))) (q (q (q (q (q (q (q (q (w 0x211c43284b709a2 0x182c2c785b70b66 0x2db443880f10c0e 0x1da401385c50b8e) (w 0x1b04109868281e3 0x43c08b868a8e8f 0x2196018867e8ed3 0xc12438c0370d15)) (q (w 0x171c4c74b538696 0x1b824c7c0270b8a 0x3c40ab815b00ce 0x21ac2108a008dc3) (w 0x172c5b0866d0c86 0x1b822e5c8050b8e 0x25bc3eb8109064a 0x21ac26688470b96))) (q (q (w 0x70c47088e50c86 0x98c2e38b47076e 0x263c5ab80f104ca 0x2b9c27a42639032) (w 0x20cc2dd84f30a82 0x1454288884710a6 0x201446787a50246 0xc8c1ef83790f12)) (q (w 0x99607881d7004e 0x120423b80fd0a7d 0x137c29f45bb81e2 0x181a23bc48108ee) (w 0x17142e38a65167e 0x1e32240c0f1004e 0x11dc42984810e62 0xc8c1ef83790cbe)))) (q (q (q (w 0x32407881d7004e 0x55c09b89a91312 0xde413285bb1552 0xc8c32f88cf07be) (w 0x9c1318b4f03ae 0x1e22064c4ed01e2 0x21fc3d240f18a72 0x20145a383930762)) (q (w 0x98e268860a826f 0x214c27180eb01e1 0x1fbc40c8b570a62 0x3243f781370192) (w 0x3245ad885c8193 0x17142e386068193 0x9e064858f004e 0x8a2064c6110af9))) (q (q (w 0x3c612682430b5a 0x4de0f685510f79 0xc4132c037046d 0x1da427a84778856) (w 0x120636684710dda 0x1a2c27a86f308ed 0x2d0a2ddc04d027a 0x113c27984f1006a)) (q (w 0x171e0d28b408b8b 0x1a022e5c4a309e9 0x16ec37682370426 0x34c27984a308ee) (w 0x113c08c867f01c6 0x1a2c21484f48b77 0x100c27046e18ed2 0x14e443647318dd2))))) (q (q (q (q (w 0xcec28f47898f0a 0x1e9633c88068677 0x1e943dec5390ee9 0x1afc30b47d781be) (w 0x17a23f7c5c304ae 0x8b44c386f5094a 0x1c5c38e89fb0ede 0x17a42be4805941e)) (q (w 0x27f411789869033 0x109c50948338b7e 0x1a0c3f786f711d2 0x133422f4847800a) (w 0x17ac32188e490a7 0x1f5e3eb84e290bb 0x1a2c27a804d04c9 0x1ef440342658ed2))) (q (q (w 0x1fbe2e087ee90d7 0x23a637989070855 0x14e454b498f8d16 0x26a627180df0ee2) (w 0x1ebc51885bf15d9 0xe643fa4a01842a 0x85c5b287af0d06 0x38c251898e8feb)) (q (w 0xef411b4a1381a6 0x454109804d063e 0x38c06987f51426 0x19fc251844f09c6) (w 0x26a41dec11909e6 0xcec36147d78fae 0xcee32586170c26 0x138c06f87bd100e)))) (q (q (q (w 0x7bc5068689108e 0x45c08782ef0aa2 0xa3c10f47f589e6 0x1ef24d4c2350472) (w 0x2aa62718a6581be 0x14a459fc53713bd 0x1e4c0e287369683 0x1dd43f98379168f)) (q (w 0x22c24e84a7015e 0x26a40f48a0d131e 0x1a0433e86b70d22 0x37c071813b027a) (w 0x45c08987f509c6 0x1f5c27984f1021e 0x272402c8238893b 0x198c1ed855f0566))) (q (q (w 0x1dd4403837903a2 0xcbc3de87f313a6 0x138430b86c30666 0x211c34481c70a36) (w 0x283427180df01a6 0xbbc2a8821703de 0x8d23fac49d0fae 0x13427a8847806e)) (q (w 0x4f44d44b4f822e 0x284c34084f50d6e 0x2d5e06980e3169e 0x185c19982e913d1) (w 0x13842af855d0cc6 0x1f5c3f942e98a36 0x443dd830c93d3 0x14a4046872505da)))))) (q (q (q (q (q (w 0x1fe426783790a6e 0x66c39b88010eea 0xb42a281450346 0x1a2c38282b30462) (w 0x11c436784810ed2 0x2722046c02703ca 0x22c0b383db015e 0xde434881d1032e)) (q (w 0x4f43ba867d0f26 0x274c08481170276 0x127c255854309ea 0x241c401808d0946) (w 0x201c1748a0d01c6 0x2d5c0f480cd0f7a 0xbbc27180df01a6 0x1f5c24e87f513d2))) (q (q (w 0x1b640e383a4811b 0x1a0414e847105ca 0x1ebc3708a0d063a 0x128c10a821716ca) (w 0x38c08c84f30cfe 0xe92174c4e301a6 0x42c14886bd0db2 0xc7c172823703d2)) (q (w 0x2cdc0268b4f0846 0x138c1748a130426 0x464279867f0946 0x66c4f5831e85d3) (w 0x16ec08a82130566 0x1ebc1fb83791426 0x16fc51e88170f0e 0x138c27980df05d2)))) (q (q (q (w 0x113c04681190cfe 0x4563e1808d8fae 0x9a4481896304cd 0x17944c382190d8a) (w 0xec41ed8673054a 0x185c0e882dd05ca 0x1a240e3851b0f1e 0x1b842148a0d08e2)) (q (w 0x128c3ea87c70aa2 0x9c08c84f30cfe 0x12761d882fe8903 0x16ee3c78643148d) (w 0x128c4c784230216 0x34c24087d30cfe 0x138c06f877101c6 0x46427987c70faa))) (q (q (w 0x138c06f877106f2 0x1f5c04687c5022a 0x7e412886c2811b 0x1ffc3cb8774822b) (w 0x8dc127821e8903 0x1a464d48a6103f2 0x93c13883a7078d 0xe9e53081f904a2)) (q (w 0x37c3f984810f49 0x13cc08c808d09c6 0x1b3e50287748d87 0xbbc53080b5168d) (w 0x2bc0e783da816b 0x8e414782b3013a 0x274c1bc80b5046a 0x1384243848b0eea))))) (q (q (q (q (w 0x1a4421084271416 0x1a2434a86b70d66 0x38c09d813d0d02 0xf9436184e301be) (w 0x46408781170226 0x23417784f309e2 0x28a424f8470815f 0x1da4002880b0fde)) (q (w 0x13bc087811907c6 0x43e33c87f2816b 0x12ea0e7c4650a89 0x1fcc1d38239057a) (w 0x2d4405846b1452 0x1bfc36c84ef0226 0x45c34086890d66 0x15121d3c2ef0232))) (q (q (w 0x45c34087030226 0x13841d3846508ce 0x34c07180af011a 0x4ee271813d0276) (w 0x7e413a82710cc5 0x74436782b30472 0x146c3de8775100e 0x46417784e1016a)) (q (w 0x73a1d3c113022e 0x4ec1d383e388ce 0x1a0434487030d66 0x38c06f80af011a) (w 0x4f4089811701a6 0x2d3a09dc44f09c6 0x1ad4132868b14c2 0x140fc8b4e827b)))) (q (q (q (w 0x99612987ef0d62 0x1a421d3c6510c2d 0x1a0434486b70d66 0x17c21084230977) (w 0x19462a284670e62 0x163418485f906e1 0x190c30b820d05ba 0x205424189ed0aaa)) (q (w 0x146c39884210846 0x18fc196854508ce 0x33409c88130eee 0x13d4251841b01be) (w 0x2bf409e8709015e 0x138c07180d30276 0x1b0e01382ef011a 0x1c2427a84a30ca1))) (q (q (w 0x38c0698afd027a 0x18ec31f89a68ca3 0x9d4138830b0cc6 0x1b14524823903ca) (w 0x185c10782dd05ca 0x108c241868913da 0x1cc4223805f0842 0x151423784670a36)) (q (w 0x4e43618651065a 0x2bc27a84a3019a 0x4ec57e813d0e12 0x23427180e301a6) (w 0x8d2328c4e105de 0x1acc10a80c714c2 0x117a361c6891522 0x12d42d8897f016e))))))) (q (q (q (q (q (q (w 0x133c29489df0be2 0x5140d180b78e72 0x1ddc1f884f50836 0x13841f9880d090a) (w 0x133c02c80b6899f 0x11c424283f3101a 0x106c40988170eee 0xbbc57e813d09ea)) (q (w 0x2de0e384e107e2 0x1fe4267c5b110a5 0x1241f8841b0ffe 0x2a8c02f84f509c2) (w 0x1bfe10a898c8d9f 0x17c0268a910d9e 0x23432880b71546 0x138c06980e301be))) (q (q (w 0x4ec27a84a315fa 0x14e4433404d815e 0x24845a740b78f06 0x119c2a24651966e) (w 0x1ba427a84a30806 0xbbc57e813d0e12 0x9cc05846cf89c2 0xb9436282bb0472)) (q (w 0x1514237851b0c2e 0x6cc348820f013a 0x1a5435386b70d66 0x120c340868913da) (w 0x10842248423028a 0x37c27086cf00be 0x4f438484f50946 0xbbc07180d315fa)))) (q (q (q (w 0x2704548409d8772 0x99431f83790ca2 0x16fc2e088630f0e 0x185440c40b185de) (w 0x854493831d0742 0x298411b41b38216 0xc0c5104265846a 0x1cdc51d806f00ca)) (q (w 0x14a402481450346 0x1dd43fc84cf0b62 0xfc427a841b0ffe 0x12140d9802709c2) (w 0x1ba427a84030162 0xbbc57e813d0e3a 0x14e4437406589c2 0x1b5c1b3866300df))) (q (q (w 0x170c12b82530f0e 0x108c23886890b7a 0x71c270806507e6 0x128c06f80cd013a) (w 0x34c57e813d09ea 0x1961dc82ef01c6 0x13204ec29d0749 0x2bc271813b00ca)) (q (w 0x4643e1404d811a 0x5c225880a80cb 0x1960268064815f 0x1f4c2aa864315ed) (w 0x202c016c02d0852 0x106c3e887c70f96 0xc241c38a968163 0x11c428d861705ba))))) (q (q (q (q (w 0x108c344868b0b12 0x1f1c19680b10842 0x128c3e8863f0faa 0x1a044c9413b8f8a) (w 0xb4129c4a30367 0x4ec23383f30f96 0x13cc3e887c70272 0x1f2a09dc4f50836)) (q (w 0x2a8c024844b099e 0x2343e883f10276 0x1dc406980e3019a 0x13d420d84e301be) (w 0x138402687c500ca 0x11c40e385ba8277 0x108421187d30d16 0x38c3ea87c70162))) (q (q (w 0x13cc27a84a301a6 0x4ec046837900ca 0x13427180df0ee2 0x1f1c0d940b189c2) (w 0x106c01641b38946 0x21cc16c83da805b 0x5f439989c504d2 0x9c3ea87c70346)) (q (w 0x112602484ce84af 0x2a440d98257028a 0xfc41f987cb005a 0x106c06980e30f8e) (w 0x19427984f50946 0x2343e883790f86 0x37c3b8813b03a2 0x2c4233804d09c6)))) (q (q (q (w 0x20cc238402d89c2 0x1b52026c3e51522 0x1f6a032c36904b2 0x2c6271808d81ca) (w 0x4ee01684f30232 0x1f6a0d9c0110f61 0x38c27142578232 0xda61de808c84b3)) (q (w 0xef6523837d133d 0x1f7c1b482e90fb5 0x1fc2174c0e50fda 0x19e407289090a72) (w 0x138c01680e50fba 0x2c00781b286d3 0x1534246873b0b77 0x146439884470a2e))) (q (q (w 0x74427684df08ce 0x2d42704651804e 0x11c425184f5022e 0x19440e787ed0fbe) (w 0x1e441d887090272 0x10a422486c2816b 0xfc41f987e30216 0x2d40e3847109c2)) (q (w 0x1f6c33f841b0946 0xba43f4813d06d2 0x242406987df0fda 0x4ec01684e301ca) (w 0x16ac42940b584b2 0xb45a887c0822f 0x14e43b5402d816a 0x6ca09ec74b0277)))))) (q (q (q (q (q (w 0x116a0d9cb2b0016 0x73e2d581c7899a 0x244c40082598a2a 0xa744c342e987e2) (w 0x1d4c580876a86d3 0x1aac35d86908893 0x2bb2328c5530906 0x1e21fcc3f9083a)) (q (w 0x5451740798a2a 0x170c2e08616802b 0x70c0ea872e8d2b 0xade15b86c08d4f) (w 0x12ea35dc26f0471 0x234a367c01b07ee 0x15d42b885550b62 0x13342d8845a8dab))) (q (q (w 0x145448946d78a2a 0x26a23b4c1d702aa 0x2afa3cbc44b0842 0x9dc11c87d78166) (w 0x2c7a13bc44f04da 0x1fd62d285eb0aaa 0x107421086d10b11 0x206436883a69033)) (q (w 0x162430b43a7883a 0x2afc0d383c69033 0x29243608237073a 0x26f422786890d06) (w 0x16945914833889e 0xe043f9492190da 0xaec15b49878eea 0x270629c8782856f)))) (q (q (q (w 0x15d42aa83890f09 0x9c31c85d512da 0x1e941f889c11393 0x192432786c1051a) (w 0x2cec1f986f70c2e 0x794075841d0842 0x1df23d2c2f303ce 0x16c42b849e98a72)) (q (w 0x27044f489eb8baa 0x1b5c42449ed83ca 0x27b43b58867140b 0x1a0c20d80eb0f4a) (w 0x113c01a80ed01b2 0x1e9633c84e107e2 0xbc4524827b1065 0x20ce227868905c2))) (q (q (w 0xf041ab834d0899 0x122c548883305ee 0x1e5c40584650912 0x1a0435b86a10f4a) (w 0x113c06c80ed006a 0x1bc3c3444d89c2 0x1be33c80eb089a 0xf1c02681810a3d)) (q (w 0x2afc10f81a7084e 0x174c11c8233049e 0xb8417885631492 0x1a2435086130c2a) (w 0xd434086b70e2e 0x1360f689fd089e 0x2afc59c82970165 0x8cc528808b0d82))))) (q (q (q (q (w 0xf0c1ab834d0472 0x27f402682f70782 0x1bc0f683f707fa 0x1c5c37980eb0cf2) (w 0xd43418693154e 0x138422780ed01b2 0x19ea026c4f309e2 0xfcc37b86170c96)) (q (w 0x1be179841d1676 0x22e3b187691025 0xfc4278841b099d 0x22c3fc804909c2) (w 0x15f414982370092 0x193430886c1137a 0x1a0c084867b0cc6 0x119454884891006))) (q (q (w 0x13cc01a84e11016 0x1bc045c4f1089e 0x1a0c06681e705ea 0x2a9c39480ed01b2) (w 0x13c4270844f006a 0x69e026880309e6 0x200c04583531379 0x138440584651522)) (q (w 0x13c422784f3006a 0xd8413d421f8cf6 0x122c2448233043e 0x1a0435b87971016) (w 0x113c27984f1006a 0x2afa13dc67b09c2 0x87c1a98235056e 0x1e5c40186830116)))) (q (q (q (w 0x138422786810d6e 0x19ec27884f3006a 0x6dc04d408b84f6 0x93c15d81610746) (w 0x1a8413d808b04a2 0x1aa435286970db6 0x202c23384650d06 0xd434086b70f2e)) (q (w 0x113c27084f309e2 0x2a9c39480cd034e 0x113c06c80ed006a 0x3ac02684f309e2) (w 0x1d543b487f28117 0x7b42ac82390092 0x33408484e10116 0x138c01684f3009a))) (q (q (w 0xa3c55f82348137 0x113c34186c1056e 0x5841a9856082c3 0x3b433d809b149e) (w 0xd4553872901b2 0x7b40268803089e 0x13c4270808b07ee 0x13601684e309e6)) (q (w 0x5d2045cabf1351 0x9cc04dc3c70302 0x6840fc8a6106ba 0xd741a789bc8303) (w 0x2afc0598183078e 0x68422782390466 0x29240af81748307 0x122c54881830782)))))))) (q (q (q (q (q (q (q (w 0x1e5c4058465090e 0x1adc35987ef0302 0x1a0434480050342 0x138400d8b430d42) (w 0x304026802d089e 0x13cc278803509c6 0xe5c1ce86c08303 0xa5c55f82368307)) (q (w 0x5bc360818d012e 0x60c0d083c7069e 0x28da04bc44f0d06 0xf0452482bd02be) (w 0x138448383fd012e 0x140d086930fde 0x2d0c35086830d12 0xb4227801903d2))) (q (q (w 0xd427180c1009a 0x57e0c084f309e2 0x2afc1ae80870135 0x3042278239012e) (w 0x201404540878342 0x1a0435b8087057a 0xff45a186a10d16 0x27f427089070036)) (q (w 0x13c401a818102be 0x113c33c84f30182 0x21e02684e3005a 0x1d5c40986d71019) (w 0x1fe436b87fe8117 0x192c57380978eaa 0x1ca420d867b0cc6 0x13841f8844f0d16)))) (q (q (q (w 0x108422586ce8137 0x9c413a809a82bf 0x1435987ef03f2 0x113c00c8b430d12) (w 0x13cc27880350182 0x606394867a8033 0x138400d81838d16 0x304278844f006a)) (q (w 0xd54360418d89e6 0x2cc0bf817506ca 0x8cc55f8211033e 0x5fe22786830472) (w 0x67e32683550cc5 0x1a0c36083650135 0x58204dc19f089e 0x5fc0cf809b049e))) (q (q (w 0x12242458a91031a 0x202c3f78465090e 0x57c5a186a1000a 0x113c00c84e10036) (w 0x13cc27880350182 0x205445381ce8033 0x1faa04dc757101a 0x5fe1f8891104b2)) (q (w 0x11c20c6c2e90ea9 0x63421385510676 0x1439487ef0cf6 0x6c1fe868b0d12) (w 0xd400c855909c2 0x13cc06084f10836 0x134271802d089e 0x1f5c11b4019810e))))) (q (q (q (q (w 0x26f40b08232806b 0x113c01a404d889e 0x8cc10786c0806b 0xf041ab834d010f) (w 0xa7a0c6c2df05ee 0x29241cc820f116a 0xfcc1fc864f013e 0x138c59d84e10c2e)) (q (w 0x1a5420e84210bce 0xb7c345871d0d12 0x2a0a0d0c1e703da 0x119450541a7842a) (w 0x69c0e7ca91036f 0x7b40f381a109c6 0x1a0c16f8695031a 0x68619a870a831b))) (q (q (w 0x83c13683350d81 0x8d411c82f70c2e 0x241c225806f0b12 0x1a5421084e309c2) (w 0x1ca4344868305be 0x1be227818d0d16 0x8463bb85391035 0x87e31c86690ae9)) (q (w 0x27a12cc44f0305 0x1844326857d053a 0x85410582590cc6 0x202c23284891522) (w 0x7b40f382f509c2 0x138c0c682df0d2a 0x113c08e812500de 0x185c026858884b3)))) (q (q (q (w 0x60c330835306c2 0x113c34482df0d2a 0x9b60b080868307 0x129c13b867b06a6) (w 0x60c34e8a911672 0x3ac0d8825905ee 0x1aa40c6806f09c6 0x1a2c34186f30e52)) (q (w 0x48c08e802d089e 0x1be16f8695024a 0x60e07681eb1175 0xd5c1a68a49010d) (w 0x1b02043c2df05ee 0x60c037418d8522 0x218444a87a080df 0x29fc3d141b1804e))) (q (q (w 0x87c312855511da 0x18e44b685d50daa 0x106c4908259804e 0xc5430b86490362) (w 0xfc42258237041a 0x7e4530826909c2 0x1624359812303ca 0x1084092811d0d12)) (q (w 0x8e422584e084ef 0x5d419e861684f7 0xfcc11a8089062a 0xaf41e284e10896) (w 0x1a9434981230782 0x108434485890d06 0x138c2e2827704f6 0x47409284f100de)))))) (q (q (q (q (q (w 0xb4227801909e6 0x49434587290cf6 0x113c00c84f3023a 0xa4c15c867a8527) (w 0x1ca4037827704f6 0x47422781250d16 0x9de00c84f109e6 0x1a5430b864b15cd)) (q (w 0x13842258265062a 0x138c2e2858904ee 0x47434486b300de 0x13cc092802d089e) (w 0x241c00c84f10842 0x8cc10a81ce84ef 0x47434486b303f2 0x6b40ba41cf824a))) (q (q (w 0x119c3618163157e 0x48c270880b08ca 0x49408e86830d4a 0x9c4139867b089e) (w 0x474092868b0e52 0x13c42e281cf04a2 0x185a0b1c44f09e6 0x2a442c4846b0e16)) (q (w 0x58c1198215062a 0x1a2c27881cf04a2 0x494227811d0d12 0xaf433d416389e6) (w 0x2afc0db86c2839f 0x1bc2718163039e 0x474345872909e2 0x13cc092802d089e)))) (q (q (q (w 0x3220b1c2770032 0x9c412786630bd2 0x2afc15b823303f2 0x2a44361819f042a) (w 0x202c23284690912 0x138c2e2816309c2 0x1c7434184f100de 0x47434486b30d16)) (q (w 0x13cc092802d089e 0xf1a064c2770032 0x184c189851f02de 0x11c433d81a7035a) (w 0x16fc5068abf03d2 0x8543d780c70466 0x113c34587291522 0xc5414f86c082c7))) (q (q (w 0xac20d3c2e50626 0xed42f980a10592 0x3c0bf87ad0f32 0x2ca4005801114ea) (w 0x28601385270a6a 0x21243b580790e91 0x28203cc10911e2 0x13c4213849b0836)) (q (w 0x8340d6855900f2 0xcd41978319078e 0x48c324870b0672 0x47422781250d16) (w 0xd3c1e3424f88d6 0x83c18b81ad0d82 0x157411c8233157e 0x3340d3824f0c2e))))) (q (q (q (q (w 0x129c252846d0d06 0x49413b80c902c6 0x138c2e284e1023a 0x113c27984f100de) (w 0xf1a0b1c019005a 0x8cc55f8317035a 0x58c0f4835d16d2 0x1714092811d089e)) (q (w 0x13c403784e3005a 0x32413b801909e6 0x49434587290cf6 0x64279811d089e) (w 0x2a442f487ae82c7 0x2820d3c68b0e3a 0x156420d80790ca6 0x159c27884270936))) (q (q (w 0xb9418c820d045a 0x11b44fd8a49065e 0xefc15a81a708ca 0x1bc27180cd0246) (w 0x9dc38b868909e2 0x1ca40b181cf0192 0xb422781250d16 0x1e600c84f3023a)) (q (w 0x28618c83390c2d 0x1a2c39480790cf5 0x13cc08e844f024a 0x25dc33140798032) (w 0x2804119864b0abe 0x58e2788a91042a 0x157c107819f0d81 0x6b611c823703d2)))) (q (q (q (w 0x75c0bf832302a5 0x1d7408b8764839f 0x26c0d68049039e 0x4240b1846d084e) (w 0x1a0c06684f10836 0x113c2798125023a 0x13841f88a0d0ab2 0x283c0d341178b8a)) (q (w 0xa643a641639522 0x5fc19183de834f 0x5d20bfc1a703ae 0x6d404482bf04aa) (w 0x67c32689d68113 0xd2c04482b705ca 0x11b4213809b02fe 0xacc527816308d6))) (q (q (w 0x283427083f1022e 0x3242ac80790cf2 0x171420d812304ee 0x1a4c278806f09c6) (w 0x1a0c36586a90d4a 0x642798125023a 0x5d200cc02d089e 0xb944738319066e)) (q (w 0x85455f80ad056e 0x11942458a910d86 0x1be22786831016 0x138c00c801b09c1) (w 0x1a5416f88028033 0x194c4c3896c80f3 0x12743c840898ffe 0x14e43c340ad8fd6))))))) (q (q (q (q (q (w 0x27a40f289ea8193 0x11c417083f305ee 0xf1c34586891492 0x3b40bd81870242) (w 0x3ac06483f101b2 0xfe208bc5410a86 0x230a0b1c3f30846 0x18944cf88e5067e)) (q (w 0x16c44f5856d0506 0x194c4b685d50c72 0x58c27a4175804e 0x32406c8541022e) (w 0x15ec4e4411781d6 0x182c2a785e50be6 0xacc0f284b70aea 0xbc11b823508a2))) (q (q (w 0x113c27786a10066 0x5fe2ea86390ca6 0x185c35b82f30f2d 0x2cec211851b0d02) (w 0x45c0bf84f502c6 0x25b41a5817513d2 0x194c06c80ed089e 0x1ffc07580c907e2)) (q (w 0x484553411789c2 0xfcc0b1847109ea 0x145455d417f81b2 0x150c2a0817e830f) (w 0x138c08b880682ff 0x1db208bc02d0032 0x61c29c81b58386 0xc442341cf8ff2)))) (q (q (q (w 0x2a9c09084f5045b 0x93e2a1854108e2 0xff412781cf0ea9 0x3ac0f6844f07ee) (w 0x73e0f689fd09c2 0x1a0c10b885d1001 0x9ce017823484ab 0x73e27181cf100d)) (q (w 0x9ca13bc02d0032 0x8b611684f50066 0x27a208bc277022d 0x222139c9c102ea) (w 0x226271880701d6 0x22213bc5390e95 0xb400c8117039e 0x79c1af82fc8113))) (q (q (w 0x73e170804c822f 0x13d418e82151521 0xb7c091854302fe 0xa742f4427b81b2) (w 0x162410a820b0b02 0x146c39886171676 0x1c7416f846b08ce 0xca435381528527)) (q (w 0xce438542b18eae 0x23d42c084830c2e 0x68430b42b585be 0x854117848305ee) (w 0x12a40db8451056a 0xb7c2a284a3093e 0xe4c59e41a18e12 0x162410a820b0b02))))) (q (q (q (q (w 0x146c39886171676 0x1a2455381a108ce 0xb7c34a827b01b2 0x6427184e1089e) (w 0x22416f8b370306 0x190c29c87848343 0x6020dbc6530ce2 0x1a0c043844f154e)) (q (w 0x7b445d80d90d12 0x60c34a8b370342 0x21e227808905be 0x202c350879709e9) (w 0x198c2de8489049e 0x1a0435b82f10c26 0x36407682f3045a 0x22627184e1089e))) (q (q (w 0x58c59d851b0c2d 0x113c0bf86a109ea 0x60634a80d901da 0x186431285d90ae9) (w 0x1794339866d1356 0x2a4404589bd0afa 0x61a0d0c44f0836 0x1ddc40682b5839a)) (q (w 0x17ac53642bb8eae 0x200415fc6430aaa 0xba6227820d137a 0x1d543fc89cd030d) (w 0xaec1748035056e 0x68427a817b030a 0x198c32486110c9a 0x1a0c0f281e705ea)))) (q (q (q (w 0x2ca0d0c7ff089e 0x18427a829702f6 0x5844d4842b0466 0xd4c1b086c5009a) (w 0x1a242a281a105ee 0x1a0435b867d0d1e 0x121c244848b089e 0x604201846508ce)) (q (w 0x1ba437987090cf2 0x3b447b844f154e 0xfc4044869501b2 0x274c3f9404d89c6) (w 0x15d430c861b0ce2 0x185c331854f0b9a 0x264a030c5410a36 0x3b437286cd02fe))) (q (w 0x19c4321880082c3 0x185c32482bb13a6 0x160420186e30aa6 0x13d4017803308a2) (w 0x128c24f84a90a86 0x1a54076844f02c2 0x2c3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(10,468396903785209861),(12,6198574434810541547561),(15,7674638256168252850309),(19,235),(20,534854177566896264415896928409),(22,756661917842055193),(26,9500652770468108066127486679072313332726499426308),(38,1393938148990080048397837531081961846092267526),(48,311731217512101051695378493393764560060466),(50,307041168638452088749129302044),(55,649855940501509628659475903199286359610950863807223742468),(60,876597),(67,50779459684766901013487657),(68,170158465452890630907939084188859245076504),(69,59849060059347147161075736),(70,810694665794953237),(75,7305793413696360726552),(77,59849060059348246672703512),(78,11732629165626513375262),(79,1182075622925584638699248678375628351238979588),(80,441385202766725158),(86,9334921794988007653406),(87,247610980067397176060280905734),(88,98961751195673),(90,6198574430962116272153),(91,125352647884828),(99,3837386668332997222408),(100,16979419164),(101,7748447747163028619411),(120,55617081739906142700634246),(122,1031441426146336915),(133,17614339965356967173698035830191546393),(134,55531042054164),(135,12885925942),(138,8194816467083355486296141260275716),(139,238715522013962260),(155,262474724200294771623815618598),(157,86321864343576),(158,83571205439512),(175,9500730840775140449233160685246802386970277462022),(176,5223161713153726307737949179162594998756175139182903671562247),(177,2150158273491421285300415744196626),(186,139103590490308),(191,17614197988489741427524116663320698901),(193,382836208453361669),(195,13490192537),(198,14610298722576975142956),(202,716157013214765198),(207,68726724976669),(211,7121289985949056614424),(214,539028040540393605479670767868754497085448),(216,1026915279886385182),(217,579421832554393842440318910516),(218,725165312181518364),(219,139100972433436),(223,3210116305032505958425),(226,106115489849489),(227,1044953874296258756),(231,9683608126275854723985475241104477420440957009924),(233,1031430430090764457),(238,7416419872882147139732),(239,9335160515461180276925),(240,65289410611503914898604180),(241,1053948428026290336),(247,3837377684775725506565),(249,454892702778163205),(250,722988418740655753939327975428),(251,2028404386586195586886435954900998),(252,10773348927599370608644),(258,9335097462319832539309),(261,463904850171043881),(264,105561438289948),(267,463926292795170823),(270,17282053276050488806794382342292029444),(271,9335083949869669785764),(274,130618134431408136),(278,468422192754098183),(287,73751411787513494880026761),(295,1182081068773109366956366222642902766570430485),(297,235235810914898493923309699076),(298,8052743040838178536731634812731396),(299,810695765172363287),(300,42041906536134658807045638999792582686),(303,1112492474403037348),(304,1135011022027219100),(305,130857722839185),(306,722988418703555085364703068164),(310,36173347605004798216156109762231513391728762601476),(313,1139518464575733788),(315,139098421690392),(316,468429893160902701),(317,9683507751146550173290122341603780824902852984836),(320,626468390451434468412533047456),(329,305338750107993780356550733249436681123191094471991300),(332,106115489988767),(344,31905123148559831629339771465852190736),(346,13490167961),(347,14610298719827592028177),(349,864730715168931864),(351,15504023718),(354,1053948428160475281),(381,454892702778335252),(383,16980435134),(385,127557242003632),(386,846777897163456660),(391,9334921797192333394068),(428,382841706011574301),(436,3837386693622771343398),(438,1053948428361777309),(440,1053946228801650845),(449,75867068878839691840135316),(450,16980025517),(452,1139539361270186141),(467,168797668292193443882329002093111010607154),(470,1053948428495978655),(478,1107991623957209245),(485,7969822190145161552008),(496,80273342496835),(497,192420910833694),(499,216060880781411),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(509,3837377671030823256069),(511,1053962173599064197),(513,11953940561512800755716),(522,954875284611965060),(523,1026932878649892996),(524,1026937276964839556),(527,3837386691975651647561),(533,12027736546106405347334),(535,70126220906302428560302276),(539,14496825489),(542,65289927286993155009855620),(543,963883583378350214),(544,1035941177416278150),(545,1035945575462789254),(546,1035945575865442438),(548,869278299288141848),(551,67),(555,118210990121095),(568,15053020595190753755202),(570,112709740839044),(571,807168341448865030987638505513),(572,113809252466820),(574,139625333820366856),(575,120406322233476),(576,1139510218238378012),(577,224307217989731),(583,130857454641328),(586,1071984268623323333),(592,468430992672694351),(605,141574414324461043250913283661286479020036),(613,292751019887214600),(615,1031434828875595912),(636,118761685827734),(639,7969952822025367494789),(654,833265441161150488),(681,213861857525859),(683,15436906723),(693,4949484888639168088682494141178004),(696,1062977070777794724),(699,391843406298685460),(705,70124486754712069675884677),(708,222108194734179),(709,13490184345),(720,454910296507981849),(727,218259904036963),(733,8634058124478226268212),(739,391848903789715476),(740,90713736257586),(741,52232641437718),(744,1639370194458083372),(752,139103590424749),(753,1135037413527748780),(756,201218077605934),(782,125908377215112),(808,17282032998601409581726821136954605572),(811,139103590383803),(814,74357940935341590908985522),(819,1130533811484336284),(825,1949886),(826,1035914782559625239),(827,74357719610448650104463505),(830,1751936540138848260),(831,47833453879321),(832,1769950938648330244),(833,1787965337157812228),(834,76171108339870595208839340),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,3837377660034230853670),(840,400220582430492951235215441899464352120836),(842,876594),(844,163423802254450952530827460612),(845,3252501),(847,3318037),(848,163424406791147737239764647940),(854,3219749),(855,3252517),(856,3285285),(858,3350821),(861,4021858607171692167176),(862,1769972931565568044),(863,14757656497436332810258),(864,1783483730447679532),(866,1819512527466643500),(867,37480722140567033904218156),(868,32038895664264827462058000),(872,14942340130748496445506),(878,32038895686789422668677150),(879,3350847),(880,123616465476724470424158212),(882,2150183033198643116711202311913476),(883,3318085),(885,3187015),(887,3252551),(888,3285319),(890,56631627399206),(891,14610298737421724516418),(892,125907571515525),(893,8449455565305607004329),(894,76473192036146037067686053),(895,3800421128089568092191),(899,1031423831812808851),(902,80273342496875),(903,756685010740740136),(904,1026900988382969956),(905,900800198816596040),(909,954843394345042004),(911,864771401797632064),(912,1134987379439861884),(913,963850593599782998),(914,80273342496822),(915,1035908187637710950),(920,15052993570844076212228),(925,14027448510),(926,657604719426961424),(931,17613609726801645310645872814238875652),(935,9261130317297867784340),(940,118761216024729),(941,684627416702812184),(951,59380540940324),(956,1108005919353659527),(957,391848905400557599),(964,126452159528988),(966,65289853472986468395065491),(972,711649014467035166),(980,138554036224207),(981,76473671809121789301661864),(982,9335178529859219923118),(983,495452590638030889),(984,810728206269186100),(985,126459138875433),(986,8634058124478226407589),(987,126457260343401),(988,900803498021822473),(989,16443564239),(990,16978984988),(991,3911173669917072728105),(996,1134992872366907445),(1008,125357748199465),(1018,15504023750),(1019,8449581680390435315848),(1029,247610980104290664207699984388),(1036,1819521326512898098),(1038,972895730904801415),(1039,1139545961359835295),(1041,391848905400533023),(1043,623990997887383082222459519124),(1044,139101106339868),(1045,130857454837965),(1046,201218077605927),(1047,463918595274121235),(1050,7969961801733610045575),(1051,46733808017437),(1053,972888033719558280),(1065,1044945627757707400),(1070,2072807),(1074,391843405828792327),(1077,8321941532),(1080,15089756444154457636868),(1081,128655814025388),(1082,382838957366747161),(1083,118761685926086),(1084,382835107532316694),(1085,1949907),(1086,34088551882774),(1087,391847256133115935),(1088,118761685926038),(1089,463918595274367007),(1090,270245118056046617),(1091,1067452076055625780),(1092,1067469668241670228),(1093,1134995625105424414),(1094,14496768145),(1095,833265447134036008),(1096,495453140528439366),(1097,977373488384475176),(1098,128658364006559),(1099,119307279958088),(1100,7969804170244597121076),(1101,119307279974472),(1102,137455463833759),(1103,16779108542),(1104,9335151507164830122180),(1105,833250047998476328),(1106,833201119059836952),(1107,977386682523910208),(1108,139104597409980),(1109,9003056070092773687460),(1110,7121168378863580069916),(1111,7379400237759766667285),(1112,1053948428160475305),(1113,6825997952931338715164),(1115,869298094524932256),(1116,977366891314610204),(1117,30240126828564),(1118,9297848145814540156980),(1119,833250047998459944),(1120,262470492037476332793191841836),(1122,9002970478057333629075),(1123,869299194305118377),(1124,968384434159108228),(1125,129757942775983),(1126,1139538264442929327),(1127,869295894964723865),(1128,106113543618702),(1129,8486403092793753395252),(1130,7896039713597162946600),(1131,6198817625339981004823),(1132,833250047327371304),(1133,1053947328648847525),(1134,810736453880905780),(1135,963858841211682880),(1136,118761215746201),(1137,8560320698775009566884),(1138,16980558062),(1140,123314197191393509412233222),(1141,4058752127206357917734),(1142,1139539361270243502),(1143,32989040255012),(1144,1134993975838171159),(1145,9002839869819446263869),(1146,34088551882790),(1147,5704687645),(1148,8412616123095850721344),(1149,869299193499615293),(1150,8781695134059420057773),(1151,130857454665901),(1152,76171108339870595209101516),(1153,16845750444),(1154,1053948428026110109),(1155,6778691657),(1156,810733700538114069),(1157,1139516820744773780),(1158,184665178586136593),(1159,74357940935341591244529842),(1160,8412616116498780954676),(1161,1026930671908069430),(1162,8634116660276118233255),(1163,382836208453320729),(1164,3837386668333064380454),(1165,1053948428361834670),(1166,9002839869819446468756),(1167,4058752127208774099017),(1169,756683907134595081),(1170,9335097462319832473764),(1171,3800308532600386084889),(1172,7895855029175781105673),(1173,1613909),(1174,292764214899236889),(1175,7822122094977765023765),(1176,105007051751446),(1177,711616573504430103),(1178,968391031027835033),(1179,7896107230754913853449),(1180,1220693),(1181,135254360367254),(1182,869295895300382880),(1183,4058752127208975425609),(1184,10134151238),(1185,7084252354570109820981),(1186,9002984003701568995476),(1187,70729281746453355025399953),(1188,702608274738061333),(1189,76473192198282221259759776),(1190,72241914774010535626440844),(1191,1040451924943102153),(1192,70729281750956954652770452),(1193,391843405828882440),(1194,869298644079460476),(1195,73752887558569537844977832),(1196,8633945522391035003037),(1197,604180027954741832651149353093),(1198,1026940575633997924),(1199,14497210528),(1200,294039193618516669775639425767550124998800),(1201,75564874335441879278280861),(1202,887266307975430180),(1203,846777897163235461),(1204,126457259827241),(1205,127008023060648),(1206,139105000005820),(1207,56630687899670),(1208,846777897163456533),(1209,869299194036617369),(1210,7969952822025031950489),(1212,1022420481855627428),(1213,1022418282630906004),(1214,463926292795432998),(1215,130857253281968),(1216,3837283095438514528273),(1217,9298023808193663434908),(1218,137455463161919),(1220,117658348609669),(1221,139104731562084),(1222,391848905400434719),(1223,2069055869152957708736376541855748),(1224,1108016365921902769),(1226,954848893111279751),(1227,968380035106078879),(1228,1139539361538744494),(1229,9076870068535266418886),(1230,73752444949314401467441285),(1231,16510337196),(1232,135248185057302),(1233,9261364533069014925476),(1234,1108014162871943327),(1235,9298185943824139460677),(1238,129757943226544),(1239,129757875667113),(1240,1139545958541377694),(1241,122407650373614628820762655),(1242,7859141737249454235781),(1243,1026930678283706420),(1244,1135032463845720169),(1245,1040457420756091049),(1247,16980558014),(1249,32040039506528530462162974),(1250,17614360195766137003243353391516139524),(1251,959376134184804486),(1253,5704491033),(1255,34088551628819),(1256,16980304062),(1257,106115690315806),(1258,247715573772001300),(1260,139102650900639),(1261,3837386691973973729321),(1262,972895731106570441),(1263,981897982156210240),(1264,120410953269398),(1265,247725470047715335),(1266,869298093987987615),(1267,279253416822431769),(1271,696387),(1272,139104597016749),(1273,58035376132517817715196052),(1274,139104127295679),(1275,869298093987979421),(1276,1062977069301235887),(1278,58830852235300),(1279,1139542110049312935),(1280,140213118500505720982149428001397092171780),(1281,7121289985949593681950),(1282,76170776136327885608681544),(1283,30239858483222),(1284,247725470584791078),(1285,247613700334972260511901597700),(1286,6778691661),(1288,486445941273698340),(1290,869298644079050780),(1291,105007051849766),(1292,11732683208822041722910),(1293,127558852673712),(1294,486445941273698372),(1295,1108003719927611415),(1297,1892542),(1298,134702322122836),(1299,127008761372873),(1301,108312969494662),(1302,9335119979764321132676),(1304,47832447107091),(1305,135255635271852),(1306,128655813984433),(1308,1556655),(1310,58830852235332),(1311,247725469846462489),(1312,16980558031),(1313,1139544858761207973),(1314,70730204196258027646017668),(1316,14905446628855839596585),(1317,981902380337037398),(1318,1049465172316979241),(1321,3837386668332527419400),(1322,463926292258414633),(1323,127007351972016),(1324,74357424381469331744735432),(1325,604183655912936430039030988932),(1326,468422195304538120),(1327,1139539363015073951),(1328,10773348927599706152964),(1329,65289927187903518518485139),(1330,1139457438592999445),(1331,1108016365787996358),(1332,135251675676831),(1333,3136194208104395808793),(1335,1139539361538760885),(1336,9261364504478491115668),(1337,7859182271293690118280),(1338,981897982155816976),(1339,1108003719926571031),(1340,869298094524858513),(1341,215421516141055859897210675204),(1342,574473094970082798742581878982),(1343,139104731127967),(1344,73752444949314404689027219),(1346,118211594469526),(1347,137455463686303),(1348,7895918079571503816727),(1349,391847256132993055),(1350,382838957366747165),(1351,574473697957081921931403395206),(1352,252563344724350999821138575364),(1353,55531041660933),(1354,118761148981408),(1356,128658364178609),(1357,3837377677628094857224),(1358,1044961021591658672),(1359,1067410293070250052),(1360,7785431306752970793092),(1361,391848903789715464),(1362,51682885427231),(1363,15089819494550180372486),(1364,139093925609497),(1365,604184865318294815096062640276),(1366,126459138875446),(1367,8412679160296561352741),(1368,2150158272886700134584118252052486),(1369,7859159753297432559764),(1370,9003056068993060610221),(1371,9003074085041173471396),(1372,129757942980784),(1373,14497161376),(1374,14430052512),(1375,178283313818643190094904737796),(1376,869298094323605664),(1377,73751743860435318383739014),(1378,238708374383042582),(1379,855780147206545558),(1380,562980193548083220),(1381,73752924452054386326446228),(1382,47833252552735),(1383,9076843046387410657481),(1384,1044962122311262409),(1385,8449455562006065258644),(1386,16779231463),(1387,2048231),(1388,1108005919353659542),(1389,118761685434515),(1390,1695934),(1391,70126147096801536703266948),(1392,1044953874296242312),(1393,7859141737249454194841),(1394,7121298999747328344217),(1396,7969880750134456926341),(1397,7969862735735947444372),(1398,262470492037476332790507159556),(1399,869295894494961817),(1400,1044961021121634473),(1401,8449478083853298245780),(1402,8449581680390569533588),(1404,382823562458898454),(1405,118761148645521),(1407,279253417023758361),(1409,1040450275608510671),(1410,1076417492459208774),(1411,4058752127205888016406),(1412,1108004270019068039),(1413,981901280825409620),(1414,4612068860133533720601),(1415,328780366661992465),(1416,138003206561927),(1417,67076786413621),(1418,32989040254996),(1419,4058752127205888040982),(1420,73752924434039987816964244),(1421,184665178586120209),(1422,591805464962424588981524570308),(1423,1071984270166999238),(1424,1071984270166769830),(1426,604186074354943536044875022504),(1427,16980492503),(1428,981897982155882520),(1429,1053962173599522951),(1430,51682885427225),(1431,238707824627228694),(1432,120411020517574),(1433,7121303483549437304856),(1434,954848886466486293),(1435,47832447205383),(1437,2028486098790218399601680219283477),(1438,1556591),(1439,981897981350617152),(1440,113262583849024),(1441,163423802254450953630540414980),(1442,391847256133115929),(1444,56630687752199),(1445,2150187984958800258232302042628102),(1446,9002961468658854166676),(1448,5704687641),(1449,828761848245551165),(1450,34088820334630),(1452,31133566525269388095316006),(1454,454896551270432809),(1455,1949759),(1457,144297005627753958997277645950011090026500),(1459,2150098845719447346883892655210500),(1463,851216067862069280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970120,get4 s1970120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d543ba82b50ff1 0x1ffc030816107e6 0x19e40f283f111ee 0x224026822d05ea) (w 0xb400c808709c6 0x150c09384f4809b 0x1423886a30946 0x364076844f154e)) (q (w 0x13602684e0800b 0x1dbc30b85cf039d 0x146c27a8a910aa2 0x14350890708d6) (w 0x138c07680d9049e 0x7b450689fd045a 0x64016844f009a 0x8542c04005810e))) (q (q (w 0x3643448292809b 0x2cdc2718aa70306 0x1c242a2406185be 0x1d141b681c48113) (w 0x19c432187850cea 0xa7c1468393004e 0x79c118822f013e 0x12ac16f844f05ee)) (q (w 0xa44119409f8952 0xd84362820f11ea 0x1924326809f05ea 0x17424182b10c2e) (w 0x114402681090092 0x127c254840309ea 0x18404484650946 0x1ba4270867904f6)))) (q (q (q (w 0x33406c8aa70d12 0x64016844f09c6 0x60c04388f705de 0x1416f8b370d2a) (w 0x1a3414888f480c3 0xd8434486c5041e 0x22ec17b80d906a6 0x1a5459b806103da)) (q (w 0x21c00282df0306 0x112c3484005889e 0x452030c4f512de 0x1b9c35940878d66) (w 0xcc22882650806 0x128c24f84f5005e 0xcc27a40898002 0x1acc211805104ca))) (q (q (w 0x404486d10dca 0x14d452085ba8003 0x2bb204fc0270a4e 0x3b62a085430002) (w 0x30435986b900c1 0x26cc00086e500c3 0x15042a1801b01da 0x1ffc0ba87f8822b)) (q (w 0x5862588604824f 0x200c08a83f3024d 0x13841f88807089e 0x1a840af84f48303) (w 0x207a0afc01b089e 0x8b40f2821f0c4a 0x1e4c1c2896d02be 0x1ffc1f88653024e))))) (q (q (q (q (w 0x201c3ed848101ae 0x49e2708181004e 0x4368806102bd 0x1b94227801b07e6) (w 0x1df2030c01b089e 0x1fe20c0c76d0b16 0xb409341a1830e 0x49e27180050032)) (q (w 0x234c0e7c5e50099 0xec432186730fd6 0x218a10fc653113a 0x15b2117c869057e) (w 0x4744e742318b4a 0x7400b8234849f 0x1faa00eca310d16 0x2a4213dc7e9057e))) (q (q (w 0x1384149c01b02c6 0x8341098215045e 0x113c1cd898d049e 0x6ca117c12309ea) (w 0x1f8c28a854d097a 0x149c3b980d702c6 0x9c3f685350a72 0x113c3a988dd09c2)) (q (w 0x93c1cf83a68367 0x150c07686e50186 0x6c09184f50a82 0x75c4a883d8852f) (w 0x28ca14fc0270646 0xc1418482850c52 0x11241bd83231152 0xfcc013863b0116)))) (q (q (q (w 0x6cc20d844f052e 0x1504117812309ea 0xfc427180cd0a86 0x1d9c48588168117) (w 0xac404584e08563 0x138c066822f0366 0x48c27a85410a86 0xa5c1f98a048117)) (q (w 0x48c27a841b07e2 0x1dac270886710de 0x22e271844f0116 0x111c4698643013d) (w 0x8be01882648367 0x202c35a82978426 0x6c22781b30e62 0x138c29c877301ae))) (q (q (w 0x85418a88188367 0x1a2402486ab04ca 0x42409281530cfa 0x119c28d81b309ea) (w 0x35c00d80cd089e 0x1e440e185390ee6 0x6ce27187530116 0x494109822f09e9)) (q (w 0x1512117c6ad0d02 0x35c11787030366 0x6c04585390ee6 0x16ea0d9c44f09c6) (w 0x14d429381b30936 0x49c1dc8329004e 0x1384002802d0032 0x1bac10a842a8367)))))) (q (q (q (q (q (w 0x1ad43718297003a 0xac623387310806 0x9a40d881e504b1 0x83c52486c50472) (w 0x1aac30b826505ca 0x1a2c33e86890906 0x194c00d83f1089e 0x1e141c9889e84b3)) (q (w 0x14e412c80d7049e 0x112c4b784230ca6 0xad61c2889484b3 0x113c27782590561) (w 0x96628d846f0036 0x179430a8a170ce5 0xba610a804d0afe 0x18944d88a871349))) (q (q (w 0xdcc33481b10aea 0x7940fc830d04d2 0xb9418a8a490466 0xba4241861705ba) (w 0xfc431d83b9019a 0x19f435586890d16 0x194c00d844f0182 0x13d40928005004e)) (q (w 0x64237851b04b2 0xfcc21541f9800a 0x13d434a82151386 0xc08e80c31462) (w 0x1c0c382822f0de2 0x6422781f90a8a 0x1e620fcc01b000a 0x2c0088727056a)))) (q (q (q (w 0x9c29a8527001e 0x126c25184a9009a 0x49c04584e303f2 0x6cc0168019000a) (w 0x83415f41b389c2 0x19f4355826503f3 0x151415884230896 0x966433822f0e06)) (q (w 0x219c12c81f91461 0x28c4158825283f3 0x96610a842912de 0x7e627781f910da) (w 0x8cc0f285a50ae5 0x185c17283151492 0x21bc43684830aaa 0xad63f888670c7e))) (q (q (w 0x1c0c2a2851b05d2 0x494117868b0d12 0x113c0fc84f50182 0x6c1f881b30116) (w 0x64002812709c6 0x192433641f9805a 0x1a2432185eb056a 0x134060886d0d16)) (q (w 0x128c254808909ea 0xfc400d81f908ca 0x49c0d984e3089e 0x6ce2708019000a) (w 0x7e63b2890b1029 0x9a413d81b1057e 0xb94106820f0d82 0x120c355861704ca))))) (q (q (q (q (w 0x112c34586830cfa 0x11bc28d82b10846 0x113c11787030a8a 0x93c1c981b68363) (w 0x33400d81b101ae 0x6c22784ef04b2 0x2b605687dc8363 0xba4056885d03f1)) (q (w 0x1f720d8c0cd0362 0x2ca20dbc791043e 0x149c29a89df1216 0x3044058447036e) (w 0x1194251808909ea 0x33422781b10936 0x155411841b18036 0x7e60138872836f))) (q (q (w 0xeb210fc02704cd 0x9c37e4231804e 0x99e013868484b3 0xdc215ac0270711) (w 0x9c48d42f1804e 0xbd6013836c85e7 0x2402189c0271295 0x9c44a4317804e)) (q (w 0xcbe01388da8653 0x23b219ac0271331 0x9c4d24337804e 0xcee01389468673) (w 0xa02005c0270015 0x9c1624281804e 0x3e013800e858b 0x297a008c0270021)))) (q (q (q (w 0x9c4c8433d804e 0xd3e01387ac869b 0x25421aac0271465 0x9c51a435d804e) (w 0xdc6013867686db 0x29ba0f1c02703c5 0x9c54c4389804e 0xe760138a44872f)) (q (w 0x22c21d1c0271209 0x9c59543a7804e 0xefe01383fe875b 0x25621e0c0270f69) (w 0x9c48a43c5804e 0x9e01381de87f3 0x281c15b826b0d91 0xa5c23b82e50d5e))) (q (q (w 0xa4c0b18b37045a 0x77e00d822f0dda 0x6cc04581b109c1 0x1432f812709c6) (w 0x6c611580b50032 0x282149c2e50c2d 0x286430b40a185ca 0x185414e8318852f)) (q (w 0x854026857f0bd2 0xa7642e8868809b 0x83c0618297049d 0x1b7c00d801d0d16) (w 0x17440cf86be803b 0x1a7c38b861701de 0x1ad4358826b0aa6 0x99411b86ab0d66))))))) (q (q (q (q (q (q (w 0x108c02884f50066 0x185a14bc22d0006 0x1b8c3738553010e 0xc00d82970806) (w 0x146c0304087845a 0x2d404480870b86 0x8ac09380050032 0x185c2258650810f)) (q (w 0x57c06080c309ea 0x6c1158005016a 0x1b8c2a9861682bf 0x57c50584030186) (w 0x1400c80610a36 0x6c11580b5089e 0x3043504061810e 0x1842e5815f889e))) (q (q (w 0x6c4018019010e 0x992030c22b016a 0x11dc27a8033005e 0x13d2017c22d14c2) (w 0x1bc4017815f0856 0x151438187050d5a 0x184232846707e6 0x8ac0028019016a)) (q (w 0x5c40c540338036 0xc8c3aa406182de 0x57e1798305010f 0x1d4c46e81870fc5) (w 0x1a1c146809b02be 0x9ac34f80ef033e 0x99411b86ab0d66 0x13d420d8031006e)))) (q (q (q (w 0xc116812103ca 0xadc059415f819a 0x12ec341819f157e 0x3040bd81851686) (w 0x106c04b40b3889e 0x122c0af80b309ea 0x45424383f30912 0xfc400d88030066)) (q (w 0x140938019089e 0xce270822b016a 0x427a84230561 0x113c0028019024a) (w 0x13441b840018456 0x1ce432185eb0b4a 0x25e4098795102a 0x2ce19181d702a5))) (q (q (w 0x145c060c1c9086d 0x2cc08ac74d0e56 0x57e26f84ed012e 0x1e443f583b11445) (w 0x17404b815f02f7 0x42418a82650092 0x8ac2238005016a 0x198c13a86ba82bf)) (q (w 0x99410786c506ca 0xb940af84f5015e 0x11c4355851b0c2e 0x19f4344880b0906) (w 0x1400c80010d16 0x5ea057c22b089e 0x17404b81150166 0x4242238a5d0092))))) (q (q (q (q (w 0x128c04484f51016 0x13b426f80d7015e 0x6405a844f000a 0x6c01980cd0456) (w 0xcc42e886628113 0x1b7c38a83a504a2 0x146c30b84830b5e 0x28c4127820f1386)) (q (w 0x128c00086990186 0x640448a7b09ea 0x8ac05a844f000a 0xa7a000c01b0066) (w 0x1fb440b86630696 0x42de85c30ece 0x3341158005016a 0xf642fc89548003))) (q (q (w 0xc8c044c3b10ce6 0x206c43687a71116 0x1400087f10ed6 0x60d8822b016a) (w 0xf9c378802f0039 0x1c0c38287090d5a 0x1c82017c01b0a8a 0xfcc01740978252)) (q (w 0x64000846508ce 0xcc115844f000a 0xbe44f88148003 0xa7c1ee82a505e5) (w 0x1d94057c32303ae 0x45633989a10c86 0x9ea0afc37907b1 0xe4c324802f022a)))) (q (q (q (w 0x28c41278617041a 0x26cc07685890186 0x1400d80cd089e 0x48c11580b50032) (w 0x23ca0bdc0330002 0x198c19182dd0c7e 0x1fb434a8863102e 0x6162de85c30ece)) (q (w 0x1bb408a83e70c2d 0x30c127842b0726 0x150c22781df0006 0x5ec1f9809b0a82) (w 0x33400c808b030a 0x409184f50836 0x2d400283f10066 0x83413d409b8456))) (q (q (w 0x6140ef809b1462 0x150c2a0808b09ea 0x1400c80010246 0x33411580b5089e) (w 0x193414940018066 0x600084e08067 0x26e0f282b30465 0x30e0eb81c90e99)) (q (w 0x1fcc3aa81d70341 0xd740578672822b 0x21c3aa81d702f7 0x1405a87db0fe6) (w 0x25ba043c0cd0456 0x54c45381a18212 0xac42a241df82ba 0x1c0c17484a30842)))))) (q (q (q (q (q (w 0x542708019045e 0x28c41158005089e 0x8be0438001042a 0x5f40c4806f0069) (w 0x25bc27a84870916 0x6409180ed063e 0x2d422780150d32 0x28c45a4822b000a)) (q (w 0x21c270822f042a 0x1405a81850002 0x2122037c0cd0456 0x54c28a810912de) (w 0x1aac132804902ba 0x28c400a8b490cfa 0x22c44582150646 0x49c3f8876b1036))) (q (q (w 0x64066800100de 0x8ac05a844f000a 0x78a000c4e30362 0x2c3d8401583ae) (w 0x21e1cc86c480df 0x40d986790001 0xa4423b40018456 0x85c090806109ea)) (q (w 0x230437786830132 0x61a030c6f71386 0x22e3a9891111ba 0x2d400089070229) (w 0x9e41b340998456 0x45633c809881db 0xe942ad83310cc5 0x150428d86df003a)))) (q (q (q (w 0x83c10a8b4b11d2 0x113c0018a31049e 0x138448384e3141a 0x642518001022a) (w 0x63411b401d8456 0xc4172831f03d2 0x1a6c59b8213045a 0x13d400e80ef0d32)) (q (w 0x138c270840114f6 0x8ac05a844f000a 0x270a00ec001022a 0x1d92077c8c1073e) (w 0x9b2090c74d0652 0x1a0c2ad85cf0066 0x1a0c1364127889e 0xd94331417d889e))) (q (q (w 0x67c2b1817d0c22 0xd2093c22d024e 0x83c503831f0536 0x1d941cb81a682fb) (w 0x2b5440a41858eae 0xc3405986190c36 0x1ce20c4c1850116 0xc141918151111a)) (q (w 0x8dc15b808b02a3 0x1340c281890092 0x12e40be810909de 0xd2c0b8817305ba) (w 0x150428d86630c2e 0x3342ac80050dee 0x1c64380855f03ca 0x1b041078019141a))))) (q (q (q (q (w 0x1574019844f0d06 0x35c074812703d2 0x7448384e109c6 0x454000822b016a) (w 0x1d5c1798184809b 0x5f4059802e82fb 0xa440d680490116 0x184c32483190726)) (q (w 0x83c14685590cc6 0x22c0a88188805f 0xa440c2831905ba 0x5c40b98035056e) (w 0x13d4084802f0696 0x127c255854314aa 0x1b04107804d0946 0x6422780050d06))) (q (q (w 0x7a40f280cd0ab2 0x49c2af855d0066 0x241c27180d701d2 0x74270822b016a) (w 0x1b72017c001022a 0x8dc50380610a82 0x184c25180310cc6 0x2cdc10984f5063e)) (q (w 0x157c019802f024a 0x3a409381e90aba 0x138c48384e101ae 0x2d42278019003a) (w 0x408a8a0d0456 0x198c0668b52803b 0x27f419181e509c6 0x170c3b387ed102e)))) (q (q (q (w 0x1405a801d0b7a 0x7633c80010456 0x1fc2017ca1515c9 0x30c0178031815a) (w 0x2d2c2a08211027a 0x13d410a83930946 0x474518824f01ae 0x2d62001c44f0006)) (q (w 0x1ebc10a80a1013a 0x224436402f8aa2 0x30c19182810f4e 0x277a018c0310892) (w 0x149c29a81c3152a 0x206c47c8795114e 0x8ac01780310eae 0x150437b402f8ab2))) (q (q (w 0x113c36d802f0a86 0x1b64017403187fa 0xa4407786bd0a82 0xc7c0f484a308ee) (w 0x8b410b84f505ca 0x1a0c0928b370426 0x100400180310dde 0x241c27083fd089e)) (q (w 0x7404c800109c6 0x8ac05a8019000a 0x28340f78a008007 0x113c2a88a55042e) (w 0x74403402f8002 0x2c00887248063 0x238454a83ad0067 0x14d428a87930386)))))))) (q (q (q (q (q (q (q (w 0xd63fc87550a4e 0x138c3de80d704a9 0xff42a186f70802 0x642a0800109c2) (w 0x2d401a822b089e 0xc4000822b120e 0xd62f587ea8063 0x270c5a582131319)) (q (w 0x241c018844f005e 0x400184e107fa 0x13611580190946 0x2c030c0110e41) (w 0x238426284bd075a 0x13428c85410f4e 0x241c42485150032 0x8ac05a876b0002))) (q (q (w 0x162c4784089803a 0x241c424808909ea 0x8ac05a876b0002 0x21743b24089803a) (w 0x2d40448031005e 0x1ebc3b2402f8456 0x26fc33986430bca 0x87c52189f28133)) (q (w 0x2641da83b3066e 0x18ec01785410e9a 0x6400280b50ea6 0x22401883b90002) (w 0x8ac00184e3019a 0x190c2fb88e48007 0x440078726800b 0x14d442e802f8016)))) (q (q (q (w 0x2d7c5ac40998a4e 0x2763d782150bca 0x70c42e81871085 0x28442e87a28143) (w 0x2240188019013a 0x8ac0018001120e 0x150402684f48007 0x8ac00c80030246)) (q (w 0x1ebc40140038062 0x21bc2df8001053a 0x1d42000c01d0006 0x11c2001c001005a) (w 0x27bc06983fd0dc2 0x6654984e309c2 0x190c2d685eb14cd 0xb617983d8803b))) (q (q (w 0x6f419083b102bd 0x274c0e8815e8063 0x37c3ba87f30642 0x136001875509c6) (w 0xf741ec836b074d 0x1d3406183b10113 0x1e2a04ec51d0eae 0xda2018c7a70062)) (q (w 0x173c4e286c50622 0xb9436980ed0cc6 0x10a430b867d0d12 0x28608c844f0aa2) (w 0xc7c0cd83930111 0x263c4328037028a 0xbbc19080310142 0x19fc5498119089e))))) (q (q (q (q (w 0xc627180d301be 0x1ddc2db87a9167d 0x241c2ac8031101a 0x146428d84e301be) (w 0x19fc1fe84a31386 0x134227809d09c2 0x1a0a018c0030002 0x13d407480d70852)) (q (w 0x113c50684e30dee 0x1964594404d8246 0x17ac3d4866d091e 0x1343b286430b5a) (w 0xb540f181d10e96 0x1d5c00187550ab2 0x2b02026c0010a3a 0x10da044c37903a2))) (q (q (w 0x272c3ba40ad83b2 0x2ce001804d0112 0x2b3448380190215 0x6405987f28033) (w 0xc42a08543009a 0x13605887548063 0x14dc2f885291651 0x19cc47b874b0167)) (q (w 0x2d63a687530762 0x146c33980a10069 0x1fc43c889c30762 0x37c06983fd0946) (w 0x138c270867f01ca 0x13422780b51526 0x2d443ab40358062 0x2ac4271404d8fba)))) (q (q (q (w 0x1d5416f8b37141a 0x2c2050c44f0ea6 0x150c2a080a10032 0xc6018804d006a) (w 0x223c09c80c303c5 0x2cda01ac0310002 0xe8c3b840a185be 0x2c63c787c101d6)) (q (w 0x233c0ee89070f35 0x33409c80c305aa 0xc401a80010162 0x2c60c387ca806b) (w 0x30c0008327120e 0x2bbc3c840b58272 0x2d401a84e281af 0x241c40640358062))) (q (q (w 0x43e2888f03ba 0x241c15d40b58386 0x33405a87dd01d6 0xd427187950272) (w 0x28455340358062 0x75c49c817a81d3 0x7e2076c001111e 0xf741ef80ef86ee)) (q (w 0xbcc0fc83d88217 0x42e08582c10596 0x2843e1411583ae 0x28342718471154e) (w 0x47622780010f82 0xf741ef837d03f1 0x22c270412785aa 0x3ac483877c8117)))))) (q (q (q (q (q (w 0xb542ac83c50116 0x77416a83dd075e 0x75c2718139019a 0x150c2a080ed023a) (w 0x4741938031006a 0x15042a1803101da 0x16dc5704035806a 0x229c1f8808b80fa)) (q (w 0x47648384e1101a 0x20ec0ac841b1281 0x1f1209ec51500fa 0xc401a8001023a) (w 0x16cc31f8aaa8063 0x7243b640358402 0x18a41aa411d83a2 0x18fc579830b06ee))) (q (q (w 0xc843b181518402 0x37c0a8878282bf 0x334190808902be 0x54627180310006) (w 0x19cc4fb85f305e9 0x7e20afc3b105aa 0x19cc30381718bb2 0x1d2c05982d50b66)) (q (w 0xc3b1875301d6 0x1ba059c03102a2 0xc0c0b9c011001e 0x1e442a081630fc6) (w 0x16cc0af85370a52 0x138433f87df05aa 0x23406980e50fd2 0xc01880b31212)))) (q (q (q (w 0x15b2046c4e302a2 0xbd44f286010c06 0x19cc30c86250be6 0x2c2059c3b1077a) (w 0x113c059878f02fe 0x3ac3b881cb07e2 0x138c27080ed0f82 0x23401880010fa2)) (q (w 0x5619380148163 0x9144d780670451 0x7f42ec80b3849a 0xc9c3f485b303f2) (w 0x2ca076c3af05aa 0x1e0c0fe85d90b66 0xb5419382f503f2 0xf7407680eb075e))) (q (q (w 0xc9c16a81d707be 0xc404680b1002a 0x7f42ec8570802b 0x54271408d8b66) (w 0xc341a58662802b 0x189431985cd1342 0x8042d985730ae2 0x46427083f10c7e)) (q (w 0x1d5c40d80cd0fe6 0x204c02680010f8a 0x1362718031002a 0x65c0bb833f0719) (w 0x42438f809302ca 0x25bc038807700ce 0x14dc194881503be 0x5fc3bb87950372))))) (q (q (q (q (w 0x4f43ee880d01d6 0x2340668809006a 0x107c4e1407787e2 0x198a058c6110a36) (w 0x2ce17b81f704ea 0x59c1d986290691 0xa3410f89030672 0xd2c1a983610d82)) (q (w 0xca440a80b10166 0x1a0c0bf83f30f2a 0xb7c05087770576 0x22fc45280eb01b2) (w 0xfc400d808d00ee 0x43e2880909c2 0x13409c88131036 0x19b200ac0150062))) (q (q (w 0xbc4314862f0be6 0x18fc56988270616 0x18042b740318402 0xcfc33886730c4a) (w 0xb3410f89030df6 0x19c124824d0442 0x18fc01880f90e3e 0xc62d987070402)) (q (w 0x1e4200ac01509c5 0x47418789090746 0x62026c0df019a 0x14e448440198a82) (w 0x1342a1801880ef 0x112453280770642 0x9da00cc0030cbe 0x138c00c80e501d6)))) (q (q (q (w 0x3ac2244019802a 0x2da026c65f04ee 0x37c03b837b15e6 0x138c32f80cd009a) (w 0x6600c8003002a 0xc2412c82eb074d 0x13631d837b060a 0x1de1bd8389118d)) (q (w 0x28600580110e1d 0x149c25e80b1875a 0x1f2c28a85350a9a 0x2ce00081d7120e) (w 0xdbc0fc83a707b9 0x75c05bc8b706fe 0x2cc08ec32701db 0x22b2059c0150032))) (q (q (w 0x2de19380b70382 0x3ac0a8c5390ee1 0x138c06680af0f82 0x1f442f081f90ce6) (w 0x54059811d0002 0xdec56040198032 0x2ce4e58776815f 0x5400c87570a72)) (q (w 0x596543833882bf 0xcdc0bdc3b51471 0xe140b286290612 0x26c20bec63b0ca6) (w 0x13d20bfc62905d6 0x152c20c845d0836 0x2034453807d0a6a 0x26c4321881512de))))))) (q (q (q (q (q (q (w 0xc2410081ff06e6 0x1e54091817f0616 0x1fcc31d84df0386 0xce20c2c0010f8a) (w 0x18a40bf81fb14fe 0x62631d8309060a 0xabc40a81a10331 0xed44df86730c86)) (q (w 0x190c4b78814831b 0x6343ca89b10246 0x20340c48373066e 0x1f143f9818503ba) (w 0x20a20c2c0cd0002 0x6143ee818981d6 0x6400a815f09c6 0x22fc0c484e2830b))) (q (q (w 0x5400c815f030a 0x3943aa40158002 0x93c43884f48033 0x11c41cd8123131a) (w 0x16a4455415f9386 0x2c0078060830b 0x1c8403a885280c3 0x64428b80cb0b6e)) (q (w 0x21ec2a680a50326 0x17c426084b50ce6 0x1e9c0de853700c2 0x128c0af85190a82) (w 0x37c33f878b0836 0x33427684df0ed6 0xd409e89a6814b 0x1e9a0c4c3f1064a)))) (q (q (q (w 0x18943158aa302ca 0x23426785730092 0x2124100863f0b66 0xff41f9841b10ce) (w 0x6243b580a50cfe 0x138406683f10036 0x19e43ec880709c6 0x29622780150002)) (q (w 0x1820c4c51503c1 0x6360af849b0a52 0x6461da83b3043d 0x1840ccc5f10ce6) (w 0x269c046818d0a32 0x1e9c1f18537030e 0x1e2c3848823039a 0x3ac07482df0ed6))) (q (q (w 0x1f6440387f101ca 0x13841f8801b0cf2 0x422780a509c6 0x1f441d40a5802a) (w 0x17cc19b40e98a2a 0x636120823f0c1a 0x12a42a188910241 0x18ec0c6419f8946)) (q (w 0x13d418a86f4831b 0x185c0c688530836 0x5f40b285510c52 0x150428d874d0242) (w 0x16dc266819f02be 0xfc41fe875d070a 0x138448380cd0036 0x543aa865309c6))))) (q (q (q (q (w 0x67e2278003014a 0x190c01b89310ce1 0x1cb201bc7851522 0x12403d8145035e) (w 0x1df42db84cd08be 0x19fc08c841b0a72 0x37c48380030f7a 0x67c27083f109c6)) (q (w 0x15c203dc0a5002a 0xfc40cfc5b30baa 0x2943b1820109c2 0xda0d0c07b0006) (w 0x46433f87310dc2 0x10840c28784806f 0x14e43c18201006e 0x19fc329863b08ce))) (q (q (w 0xdc0b18272806f 0x113c05287bd0cfe 0x138c06980df0036 0x19fa01bc4e107e2) (w 0x37c3de80370946 0x29403d81a109c6 0x2a5405840378006 0x1ee28a81c311c2)) (q (w 0x2c62a1854102bd 0x149c29a807b0f1e 0x5400087c30f96 0x61601b844f014a) (w 0x7742a585b708c5 0xfc4489851500fa 0x70c0ee41a1864a 0x2c00887130f32)))) (q (q (q (w 0xc942938535001e 0x69e1fb849b0a86 0x1e6a0d6c32502f9 0x57c2a081ad027a) (w 0x5406681a1034e 0x614192844f014a 0x15641fb83fd0802 0x1454045415f806e)) (q (w 0x13840af84e28117 0x18a453f817e82bf 0x18ec569830b066e 0x88412441858402) (w 0x19c4b685b3066e 0x1c1c0c280f90e4a 0x23643ff86530402 0xbbc1dc80010f86))) (q (q (w 0x69e1da8ac68343 0x235a0c2c3250309 0x1f4c339896f076a 0xcdc3e5885d0be6) (w 0x1f44329896d02ea 0x1e84441886082eb 0x4f40be86431082 0x5d419281851316)) (q (w 0x138c27080cd07e2 0xee4000815f0342 0xde01b80a5002a 0x24243a580eb0ea5) (w 0x138c0528539027b 0x3ac3de415f806e 0x29401b84e30fb6 0x61629c80a482eb)))))) (q (q (q (q (q (w 0x149c094812d00dd 0x70c54a81890a6a 0x14541fe80b10f22 0x1be3e089110fd2) (w 0x208c3c189070301 0x61403782df01d6 0x33422780a50002 0xdc27184e10036)) (q (w 0x560ba815f002a 0x221c31285b30ad9 0x18e42ac865f013e 0xfc405280010f82) (w 0xde00a803709c2 0x542037c1cd0369 0xd2c2e440b18002 0x3ac058896d033e))) (q (q (w 0x5d400a803705be 0x13841f880a50ca6 0x19e43ab401589c6 0x29633c871e806f) (w 0x2c603e851502b1 0x49a094c1f907b9 0xb3410f415f864e 0x16dc12381758586)) (q (w 0x6160898b2e8303 0x2de3c580b70eed 0x5020d0c1c90f25 0x6c608981ad833a) (w 0x1f0c3ba81270fe5 0x49e4518775039a 0x6ce0eb81cd0eed 0x1e120dac001024d)))) (q (q (q (w 0x43e141c195ae 0x1df40af880c83bb 0x1f6c19087f283bf 0x7a6258866c83c3) (w 0x182a0f7c52d13bd 0xdcc19b81750be6 0x194c2ed866b091a 0x3c00941f78c76)) (q (w 0x1d52109c00b0022 0x5427942179292 0x68608981a0845b 0x1d543f987db0216) (w 0x78600181e1045a 0x272116c1e50ac5 0x7845968753154a 0x27600a80010006))) (q (q (w 0x7743f981150fb5 0xb20f0c001117e 0x48c3c783b1034e 0x1f0427981d70212) (w 0xb600088bf0f8a 0x1c7c38380b51025 0x70c0a9807100ce 0x48c08a87951272)) (q (w 0x445f84f30212 0x5404e81e1005a 0x1f7455280d6816b 0x22fc0f0802d016a) (w 0xb600a8001013a 0x19e43aa8aa9100d 0x24e40be409d805a 0x1d343a986790ed6))))) (q (q (q (q (w 0x2cb401684f30246 0x117a05ac015013a 0x1d7426085b7031a 0x149c21086291652) (w 0x7dc1c2812102ca 0xfc4329841b0e9a 0x1dac27184e1019a 0x48c27880b50cf2)) (q (w 0x274596875309e6 0x27601680150006 0xd61f880351225 0x25ec05ac5a90ae5) (w 0x2c401a84e081af 0x24e4084800111b2 0x1f4201ac4f303ba 0x1ec3e589070baa))) (q (q (w 0xcdc29385351152 0x1e3c31d81c3034e 0x241c3d0407b8fb2 0x2d443641158f36) (w 0x18fc100842112f6 0x2d61f889a71092 0x108410080d70ce9 0x18ec0be879b022a)) (q (w 0x1ec19280b1016a 0x138427880cd07e2 0x42401a812309c6 0x27433c800109e6) (w 0x1fc201ac015005a 0x6244698643013e 0x138c27881c3019a 0x13cc08481230f22)))) (q (q (q (w 0x401a87c10fb6 0x54016809d0cf2 0x13342db860c805b 0xd5c0f882f6806b) (w 0xb400c84e280f7 0x59c1d383da813b 0x4f427140b185ea 0x65c0d380b1016b)) (q (w 0x48c3a680c31666 0x2cb43ab84f30212 0xb41778015013a 0x4ec33c80038006) (w 0xc16f83590e96 0x5404e8b2d005a 0xb407581b48007 0x14dc007409d8006))) (q (q (w 0x5a41ed82c50152 0x19cc25982f502ce 0xec446881a7032e 0x2a63e2878f0ee2) (w 0x185a058c1b303bd 0x241c0b18b3b0c96 0x2a40c480b109c2 0x13cc084812309e2)) (q (w 0x54000809d05be 0x6cc06c80cd089e 0x276001802d01d6 0x2dc0d9815f0421) (w 0x13cc08481230152 0x3ac0d9809d024e 0xc01680150002 0x17dc4ef409d89c6))))))))) (q (q (q (q (q (q (q (q (w 0x19e4075886a8153 0x2de0a887d88163 0x2124210801d10d9 0x14e408481890836) (w 0x3340008679016e 0x13c4058812300de 0x3ac00a809d09e6 0x70200ec003005a)) (q (w 0x1e2c3be86530842 0x1bc05b8189003a 0x33407580b10246 0x13c433c81090002) (w 0xc04e801509e6 0x3c0504003805a 0x760078032802b 0x200c001c00309c5))) (q (q (w 0x218c0668b18805b 0x202a019ca3d09ca 0x33400d830b045a 0xcc31f88628037) (w 0x6fc3b34033947a 0x2240cd81d70f0e 0x1f5433c88170216 0xb400187ed0002)) (q (w 0x1d9c024895280df 0x16dc045801b10a6 0x211420d842907e2 0xb9c48f857b0066) (w 0x2b5c30b886905ba 0x16fc23485c30b7a 0x43ea88310b82 0x21bc31d8653005a)))) (q (q (q (w 0x6e00187ed00de 0x171c432801704a5 0x218a00bc4e50286 0xce0f2820113fa) (w 0x37c18683870f0d 0x21bc00b863b019a 0xb7417380330cf2 0x205c08c867f0c2e)) (q (w 0x6c19283210ece 0x20c42e0846f0b86 0xc3f680010faa 0xc9400d4017805a) (w 0x1d9c3f680010faa 0xc0168017165a 0x161a000c00300f2 0x23fc48140038bde))) (q (q (w 0xb0c2fa860a802f 0x15ba00dc3370cd2 0x87a016c5d50b66 0x7dc20c4033924a) (w 0x25e4019406f8116 0x93415083370df6 0x1f42da80338492 0x19c39040798402)) (q (w 0x804019409d80e2 0xbac0fd821e8067 0x42050c309060a 0xce2058c5290a6e) (w 0x130400d40b794d2 0x1c403383ee8037 0x1c1c2d98033005a 0x262457440338402))))) (q (q (q (q (w 0x17cc161897e8187 0x175c203857081af 0x4561d9817481b3 0xbd41be85f304cd) (w 0x49e02d87348243 0x5ca09dc431001d 0x25a0a8c5270a6a 0x18942b94097825a)) (q (w 0xa8411441538c32 0x58e263860e82bf 0x183a0b2c1a510f1 0xbd445b41678bb2) (w 0xb041ee417d8396 0x5f60e5817d075e 0x626214842715d9 0x27e2043c395010d))) (q (q (w 0x6361ba82b502ea 0x23ea0d3c2df06b1 0x9c403241b58726 0x6fe29e81ee80cb) (w 0x117a0e0c5e103f1 0x7243c741cb8832 0xf6c4b1836c83bb 0x786249841483bf)) (q (w 0x16942b6856f0056 0xae2aa86390baa 0x181a0f7c2a11641 0xe5c2f582ff13ea) (w 0x103c103857283e3 0x8b610381e08423 0x26fa117c5e50c0d 0x1d9211fc5e103f2)))) (q (q (q (w 0x906000858f03e2 0x101c1e084bf0c1d 0x15bc2b6865506da 0x92e1d3824a849f) (w 0x25b432b862b049d 0x7c2127c5d50c72 0xdb446542518b1e 0x17544b6836f066a)) (q (w 0x94e329858f0f66 0x944129811d0fa5 0x1f02120c0010482 0x1f4a12ac7e90b3e) (w 0x966128825384a6 0x1f42116c22d0ad9 0x15b2015c7b70056 0xb42ea820303c2))) (q (q (w 0x1d8a0f0c6390aaa 0x1f42101c75d049e 0xf7a132c7cb049e 0x99419382d503ae) (w 0x1644000858f0406 0x80e12080010b32 0x181a133c8b30e95 0x99a125c24b0552)) (q (w 0xe041a588a5151a 0x90400085990406 0xcd41d388cc84cf 0x9b61b787510ec6) (w 0xdb407688cd0fa1 0x42c885990b1e 0x99c136836f066a 0x16442cc858f0406)))))) (q (q (q (q (q (w 0x92a076c2410002 0x221c03e8335074e 0x1f8c3a987c1117e 0xdec1b7865f01da) (w 0x16442cc858f0406 0x2076c2410002 0x3b612080ed0b2e 0x93a101c5ab03e1)) (q (w 0x8ac12c42418b62 0xf6a125c0010b32 0x3c389424f8336 0x68212cc0110016) (w 0x164412941a18232 0x9462c7826504a2 0x20020f8c1f10fd5 0x1da129c7f90406))) (q (q (w 0x2d440f840778642 0x42c880ed0b1e 0x25b45a887e884cb 0x99607682650ca6) (w 0x94419089390099 0x13612582650002 0x7c2128c8750fd1 0x94a0f8c5910b1e)) (q (w 0x42c881f110ea 0x1f0406b87e283e3 0xcd40f8825110ea 0x1ffa129c34b06f6) (w 0x94c3e183a7119a 0x42c7833503e2 0xdec1b7834b0496 0x1faa026c0ed009a)))) (q (q (q (w 0x7862c789b703c2 0x7820f8c65706d9 0x168c015859716a2 0x13422380010b3a) (w 0xac03b80ed09be 0x111c00085a30b3a 0x2a2015c4df009a 0x124c4b686070caa)) (q (w 0x2c942b6828304fa 0x18e42ea85550ade 0x167c2cc8813102a 0x6fa026c58f0456) (w 0x23dc3bb4077831a 0x204c2ea896d00ee 0x163c42e88150b22 0x194c02687c50fba))) (q (q (w 0x2052026c02b0002 0x4329859115ae 0xfe400140778056 0x1812054c643043e) (w 0x87c4ef85ef097e 0x17544b686570caa 0x181c22a81ee81db 0x3b419b85ef0c0a)) (q (w 0x1554102856d080e 0x168c2cc880d102a 0x3b62ea863b0b1e 0x183c4ff84590301) (w 0x165c161880d0c0e 0x25b440a833706e6 0x67c2b7862b0aaa 0x175407687c50402))))) (q (q (q (q (w 0x42c780771026 0xae026863b0056 0x15ba026c5951421 0x2d8a03bcb2504fa) (w 0x3b630a82e305c2 0xe2a0c0c5a5156d 0x79c17b418d867e 0x6fe284894e833f)) (q (w 0x160a06cc5b101b1 0x18e401641e1864a 0x79e31f8210805b 0x1b1a0f7c5ab159d) (w 0x1664063420584de 0x42e190810a818f 0x5f203cc32500f1 0xc94019417d864e))) (q (q (w 0x6261f281888067 0x24620b2c11102c9 0xc9401842118432 0x92e2c9893e8063) (w 0x482019c6390065 0xcc01841218702 0xce02f89528063 0x17c418181150ce5)) (q (w 0x94e2d888a0822b 0x16942aa822d0301 0x22a116c5d50c76 0x65a037c06f0186) (w 0x584222416982d2 0x16d441d84cd0baa 0xc9403c806e82c3 0x1e615382be80df)))) (q (q (q (w 0x16c430382a30ce5 0x25b419b85f30baa 0x22bc3ae41978ca6 0x1d4406f877084cb) (w 0x1df407587e284cf 0x75c191828084db 0x1d9406f878484df 0x9ce3f087ca84e3)) (q (w 0x1ecc3e885910fa5 0x9cc2ce87d084eb 0x217413a42738fc2 0x1dc4d642778002) (w 0x175431c80010b1e 0x5203bc2770aaa 0x14d42f8802f0b32 0x1edc26686050a4e))) (q (q (w 0x8b213cc5d50b1e 0x137c13c8077032e 0x2a203bc2770002 0x1faa054c17511fa) (w 0x262116c7e90b22 0x16742c88843022a 0x26603b80010b1e 0x46412883bb0635)) (q (w 0x162c3b1425185be 0x1ffc2cb884104a2 0x2174116809910c2 0x1e8a04cc02b0002) (w 0x42c888010ef6 0x1dec3ff42518056 0x8b404c82510f42 0x266015800110ba))))))) (q (q (q (q (q (q (w 0x60415f823b135d 0x1dc04c85d50c72 0x8ee2e4802c8303 0x8ec01786251481) (w 0xb7c29385350696 0x175431c88011152 0x1f409d81608477 0x4f413688b901d2)) (q (w 0x14d429c84e301d6 0x13b411d85970a4e 0x60404c80770002 0x18142f8815081d3) (w 0x1fac2cb87e3099a 0x2642ea818101d2 0x1d9204cc0010b1e 0x1e0a074c7630b22))) (q (q (w 0x1644421413b8b22 0x165c43041618b3a 0x1e220b0c1611082 0x6ac2bb413b8276) (w 0xac32f85390276 0x442e80e9155a 0x197c29c813a8057 0x2174074802b01be)) (q (w 0x162c037402b8002 0x21740b0406f8a2a 0x137c276802b00de 0xae04c80770002) (w 0x3c008800b07dd 0x14d4315896d0036 0xac100802d0a4e 0x5200dc0770132)))) (q (q (q (w 0x2c2a015c52b0a76 0x238a016c5270a6a 0x1cba03bc5550b4e 0xa8c10f409980b2) (w 0x14c429c877e8277 0xd441af86c48303 0x94602d872e8477 0x24ca11cc2bd0471)) (q (w 0x4944f1426d8232 0x3540738688824b 0xb7c5ae423b8476 0x39e07381f284ef) (w 0x7ce16f82150639 0x7ca13cc1850ee9 0x21fc3f9427d8232 0x1dba141c3930503))) (q (q (w 0xc841eb428d83ca 0xecc56e429185aa 0x177413f860a8527 0x48c08c874c852f) (w 0x96c12e83b68247 0xa7610a897c8537 0x19ca14fc3b115b9 0x6a458742a5875e)) (q (w 0xabe06e8b148553 0x34407088650d11 0x5141cc83950d8a 0x4645a2807b0282) (w 0x108433f407b85be 0x3862fd82a481a3 0x31408042a5866a 0xad643f879c8563))))) (q (q (q (q (w 0x213a15bc67f0ebd 0x1f3414e82c195ae 0x1fec32985310036 0x6c298884d107a) (w 0x13042ee860a853b 0xecc0168175043e 0x1e72165c17b0ce6 0x92c2f282cb1106)) (q (w 0x194c16085310036 0x6c3fd85310036 0x213441e829d0a62 0xb214ec01b0a62) (w 0x175431c88a9054a 0xa96298801b053a 0xcfc151834f0319 0x17c4339860b052e))) (q (q (w 0x22a429c802d0982 0x197c15288890ca6 0x18e42ac801b0a62 0x85409b418d853a) (w 0x1f941c48672826f 0x21443d785e5026e 0x213c3e6884d0b3e 0x14c400d818d0406)) (q (w 0x4de00d85310ff6 0x9045928625004d 0x17840e085b1032e 0x18e42ac865f1112) (w 0x14c400d818d026e 0x4de3bd879c804f 0x1334223889711c2 0x14c400d8027101e)))) (q (q (q (w 0xf0c5ae4197831a 0xb7c0cb875f00f6 0x9c40788511042 0x1ee298801b0f9a) (w 0x5ec0168293069d 0x217442786ff0f3a 0x1f34329807b0fca 0x14c44268027101e)) (q (w 0x14c400d87fb0036 0x18142f8802c804f 0x197c44484cd0b62 0x6c013807b8ab2) (w 0xb2013c18d0a62 0x65e2db82d50606 0x16dc0168115026d 0x6340138197101e))) (q (q (w 0x6c3fd85310036 0xfc40fa41378a62 0x514355804908be 0x33c20d84290cfa) (w 0x6ac0a0867f01b6 0x1fec037875f0232 0x4dc3f285390efe 0x217442785510b22)) (q (w 0x13342db8197101e 0x8ac0c6882109da 0x14c400d884d004e 0x1be0eb8186804f) (w 0x6c0c6807b004d 0x17411c40278a62 0x33e164821e80f7 0x204a06dc5b70229)))))) (q (q (q (q (q (w 0xfb208ac8150b22 0x165c3f141378016 0x7743e2418d8fd6 0x118c01f845a832f) (w 0x776469867e8383 0x8720fac05507f5 0x512101c421105e 0x2d7210ec113033a)) (q (w 0x13da11cc2fb0476 0x140c27b42418a12 0x17b44cd429389a6 0xa7630f84f6852f) (w 0x89a152c20f0e8d 0xb062c38585008e 0x212a164cb090881 0x29dc22842cb804e))) (q (q (w 0x69439742e1828a 0x68c39c41a5835e 0x51a0d1c1a50f2a 0x2c6c3e541a59246) (w 0x20f20d2c1a50e7e 0x13da171c74100b6 0xfdc50e42ff885a 0xc56258860a8623)) (q (w 0x2a5217fc50905fd 0x16423e43298a12 0x292c00d8b0a866f 0x41c041815c8673) (w 0xd2631884f6820f 0x15341a7c4af164d 0x4c409581070016 0x14d428581d712c2)))) (q (q (q (w 0x1102083c5270a72 0x27c21a9c4ad001e 0x13dc0fc83c90c3e 0x15341a9864513a2) (w 0x149c29a850b03ae 0xfb427b4107820e 0x44005835787d6 0x14d42858365801e)) (q (w 0x1408386470a4e 0xfb443b4107820e 0x3c008836787d6 0x14d428584c3077e) (w 0x142c3ac43698a4e 0x137c1b4810686d7 0x2bec083436986d6 0x142c0eb8531005a))) (q (q (w 0xc8c189410786d2 0x4740eb810704de 0x47630c829c820f 0xe74120c6450481) (w 0x2c008800f07da 0x149c08385350652 0x1c09a410783ae 0xa761b182ae84df)) (q (w 0x11e3fa8047057d 0x13da0cfc361033d 0x282157c6290c6a 0x90a050c32105e6) (w 0x1f9a189c32105aa 0x21ec1204329804e 0xda6285854c86c3 0x18b42f884410a01))))) (q (q (q (q (w 0xdbe32286710ce6 0x15321b8c4ad0881 0x4bc27c43738392 0x38c34443758a16) (w 0x18f4275437981a6 0x2a458f437d8a06 0x16b431586590cb6 0x13aa054cad70bd6)) (q (w 0x3f4559437f81f6 0x15402782028703 0x15621c8296809f 0x2b7a101c56b09d5) (w 0x22ea14bcaf50816 0x14bc1a9438781ba 0x13e21c4c54d0a4a 0x17c529438b8962))) (q (q (w 0xe5602f8146871b 0xe6626b86411501 0x58a1bfc40d06fd 0x10b400541638bbe) (w 0xab410f439d873a 0xe961ce84fc855b 0x296a1d3c0070201 0x13240b942b18562)) (q (w 0x106c44843ad8982 0xec449387908767 0xa1c15643b58726 0xab619f860f0c1a) (w 0x2c6a02ec05d018d 0x7443a98735027a 0xef60cd81d703b2 0x15321dfc2e50549)))) (q (q (q (w 0x42444c43c18e76 0xf2617a87728787 0x19ba117c5cd045d 0x89c0b983af0cb2) (w 0x11c5688a570bd6 0x155413d8643072e 0x168c2cc87e30fd6 0x42c7859f04aa)) (q (w 0x23741b442558456 0x1f9c266827b8772 0x17439a436984aa 0xacc1cb82d90fd6) (w 0x1f9c264827a80bb 0x8bc18843d984aa 0x8ac3f585b90f5e 0x181a117c5590fc6))) (q (q (w 0xc7a1f1c5eb0b4a 0xe4c32c8353143e 0x19cc336887b0c16 0x106c4f043e58c8a) (w 0x2c1c2c081730212 0x8541f285e50be2 0x168c2ec83e30fd6 0x19641d643e38fc6)) (q (w 0x1fa41178ad704f6 0x1741ec835507c6 0x1f6c1b487e30b46 0x17612a87e70c8a) (w 0xcac1da83bd07b9 0x8ac02e87530fb6 0xb441aa422f8fd6 0x9543f38645045e)))))))) (q (q (q (q (q (q (w 0x6741e483de845f 0x1e4408881450336 0x96c1d887db0656 0x1f8c02f83550ce6) (w 0x8bc1cb85eb12d6 0x8ac322805d0ea6 0x2a7202ec2550fce 0xcd40f8422f898e)) (q (w 0x191c02a41f1858e 0x9562eb81b680ab 0x9ee59887790881 0xca219ac4cd0319) (w 0x1fc21a7c151069e 0xe421b4c34f0cf2 0xa41ee833f011a 0x1f0416a88bf07be))) (q (q (w 0x95c09f40298fba 0x1d4c09e81a900b6 0xeb429487730052 0x12343f189b70b46) (w 0x1cd42a58547069e 0xda43f287e709a2 0x6fc0b94029899a 0x2a43e0413d897a)) (q (w 0xa409e87e30b46 0xeb2014c48d066a 0xa6014813d8a4a 0xeb409fc52315ad) (w 0x14845848370837f 0xeb432282579662 0x6fe26681bf0a8e 0x1f9219ac87b10ed)))) (q (q (q (w 0x6fc3f38001027a 0x12b419a40298052 0x191411f413d895e 0x1ce0398aa0837f) (w 0x27e1948645013d 0x15211fc5f1164d 0xa42a640558b4a 0xd563228354869f)) (q (w 0x2672131c2d904c5 0x16cc30440fb81f6 0xe46297817286d3 0xe421d3c00d074d) (w 0xd1c09d43918a4a 0x212c11f802c868f 0xb633c8855004e 0x1834336865b02e9))) (q (q (w 0xcfc13f813a875b 0x1d8406e87808277 0xaa439a43bd8fce 0x1832154c0dd0fc6) (w 0x83425682370566 0x11c15f85eb087e 0x197211bc5a50fea 0x18fc55a43c989ba)) (q (w 0xfac2f5858487b3 0x81c208857487c7 0x6c3b043e58c7e 0x250c40d43e78ebe) (w 0x5217bc2f70f92 0x2bea1f9c5250a5e 0x2a43e243f983b2 0x1bd4416889087f7))))) (q (q (q (q (w 0xffe322893a87fb 0x8ba200c6411189 0x134c1be422f8b62 0x100e2ce8a9a86fb) (w 0xe32156c13b0559 0x17c027438d8b36 0x21242cb886c809f 0x21b42c88866881b)) (q (w 0x10462668a1a881f 0x10663fc85971001 0x10763b580e50fe1 0xbc63c580d705e1) (w 0x1fd212ac40704a9 0x3c005841f87d6 0x163c56884238022 0xb02213c5550002))) (q (q (w 0x17ac30485870542 0x109c2eb82550c32 0x155426680010b1e 0x2d2213c13f0152) (w 0x183c2ec821f03a6 0x163c3b880d705aa 0x272c09c84cd0002 0x138a05ac0010b32)) (q (w 0x14a405a842b84e2 0x87a21bc139084e 0xc3431982eb07b2 0x10dc29480b287b3) (w 0x23dc3ee44378cf2 0xaec2cc87c50062 0x1d4a018c757102a 0x176447b821f03a6)))) (q (q (q (w 0x1d4406b82d50c1e 0x14a43b2874b0b32 0xaee266858f00de 0x10dc15d86790061) (w 0xaee21384470002 0xf6221bc92b0115 0x1074178863f0402 0xbc63b580cd01be)) (q (w 0x1f6406b843709c6 0x6c15d886d0b32 0xaee21380010b1e 0xf6640a85990f89) (w 0xb5c06d81a30aed 0x11062c7830305aa 0x206c43a83bb1689 0x8bc10082d50fe2))) (q (q (w 0xbc4220806101b2 0x201c06b84370ed6 0x6c43685990fb2 0xaec21380010b1e) (w 0x43c33f803685e3 0xb5411e845f0836 0x36420380010b1e 0xeee1818b28821f)) (q (w 0x87c0e98b5102e5 0xaec06b830313be 0x163c30785d9045e 0xbc433c84cd0002) (w 0x42c7822f0776 0x2b2c3ee41738576 0x68c2bb8879019a 0x36c15683450c32)))))) (q (q (q (q (w 0x4640ba8673075a 0x1d5c4ef87f30be2 0xaec000858f0cf2 0xbc408782d705aa) (w 0x19ca06dc173099a 0x43e18185f1079e 0x6240f18485002a 0x38c07280d30f82)) (q (w 0x7442c784e30faa 0xaec00080b50cfe 0x109c3e986790f8a 0x38c50540b585e2) (w 0x28c427184670ea2 0x2d433f85790852 0x36c3e187510fa6 0x109c2ac84470002))) (q (q (w 0x43c01740b5889e 0x10ac0e881e30a6e 0x2d443f5867907b2 0x2d411585990eca) (w 0xaec21380010b1e 0x1bc01840b585e2 0x433c8139088e 0xc605a82f1084e)) (q (w 0x42c7801b0f51 0x4841ed40b58062 0xbcc14840d383a2 0x34c3c288f70fd6) (w 0xd42ef85f303f2 0xc413a82d50c1e 0x34e26680010b1e 0x34c01785290855)))) (q (q (q (w 0x3a205ac06f016a 0x4018806f1396 0x21d40da831a81a7 0x2ab43f4811905be) (w 0x34c3c181d10112 0xb5407480b50b22 0xc4000827500de 0x1bc33c811480df)) (q (w 0xc400d8001081e 0x219c2cf87d880df 0x1f142cf88128113 0x22433c8a1b072e) (w 0x125418b40b58b1e 0x163c05a808b0bd6 0xe5c50d408b899a 0x1dac33c875701a7))) (w 0x42c7801b0116 0x36e0378031099a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,9076843046387410395302),(2,16980435151),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,981897982156013608),(11,1130534363924660398),(12,684593876228808725),(13,16979255381),(14,119860593524790),(15,7674638256168252850309),(19,2072663),(20,14027227188),(21,1139527817538895912),(22,14227767361),(23,1035947774888738918),(24,125907570974805),(25,3210062261837581459476),(26,130855374028969),(27,105563317837848),(35,15504023687),(38,486445391383175204),(39,2109625644049759155253443901464585),(42,127008962699471),(46,869293689833685033),(48,1135026966690889852),(50,307041168638452088749129244700),(55,126457326788693),(57,950370032562618505),(59,1040457422299799716),(60,127008962502831),(61,3837251565841264443409),(67,14905446628856175190060),(68,1135032461698236521),(69,9298199470021352300649),(70,125907236135081),(75,9297875169613139968124),(76,5829819668180561502217),(77,797227850733527078),(78,9297920205609078169724),(79,16980017204),(80,9002880402215824334996),(82,864771401797632125),(84,1892521),(86,14497095825),(87,1139516820744904864),(88,13825712275),(89,864776896066879513),(90,9298199470021822185577),(91,16510189727),(96,118760209113233),(97,65289890352963815388422277),(99,463901001410486280),(100,16979419164),(101,7748447747163028619411),(103,102266461061265),(104,463918595274367001),(105,127558852673729),(107,125907571695785),(108,125907840344228),(109,110506757759000),(112,13893116079),(115,454892702778236933),(118,17614380569785721819540063253036343300),(119,106115691421877),(120,55617081739906142700634246),(122,1031441426146336915),(125,73752444949314401802985605),(131,139102650900633),(133,106115020169376),(134,55531042054164),(138,1035953271506542656),(139,238715522013962260),(142,134704671678662),(145,711652309847171095),(146,391843407506776071),(147,6641476425017444212745),(148,869295894964830368),(155,8043730788922128744582),(157,12819341489),(158,118761685917903),(159,1892571),(168,139102046814260),(169,1112516666678870180),(175,126455716831366),(176,126459139653737),(177,1044947826982125741),(178,3136239256746529644569),(179,1044961021591421101),(180,8080529676185585819798),(184,130307497402559),(186,12483698857),(189,1433759),(190,106114214764697),(191,1139516270989172894),(192,16979230748),(193,382836208453361669),(194,391842306719981593),(195,13490192537),(198,1035937877538447412),(200,12819202207),(202,716157013214765198),(203,756693252379574302),(204,13892944031),(207,562979093835259945),(208,869283244607217687),(210,7379454313388203778068),(211,382841706145816605),(214,139627533044989972),(216,391830211957825556),(217,88520954216476),(219,1099008066954502340),(223,139103590604993),(224,8560262142083443753095),(226,106115489849489),(227,1044953874296258756),(229,4706083592785844875715963922743428),(231,8818012098223959105577),(238,69520614136166426740162585),(239,619028357324096065914090545309),(240,8560104494653659881605),(241,106115221594272),(243,8560320698774204096645),(244,137455463948487),(247,1108012517094449353),(248,139103590424753),(249,463901001746030614),(250,3837377671030823395333),(251,139101979713705),(252,12953575596),(257,604185167070210948325499510932),(258,4575283464424686755886),(261,463904850171043881),(264,468430989786751023),(265,981897982155915292),(267,702645110458204181),(270,391830211957825544),(271,12483674284),(274,130618134431408136),(278,1035953270701236276),(279,125907840344240),(280,106115691282591),(283,69823915655410872213643272),(284,2150185501824244315472405742198790),(285,262463237855265752723526688774),(287,16980304079),(288,118211594494150),(293,495452590638293065),(295,869299194305052705),(296,5829819685772747546633),(297,9335151505515361149124),(298,1099005318041018569),(299,74357424394980680718229704),(300,981897982156275784),(303,1112492474403037348),(304,1135011022027219100),(305,130857722978449),(306,7379400274594278998037),(307,6198808653876867432469),(310,86867257270295),(311,711652314142883973),(312,8486204919017993052181),(313,125357748715625),(315,454896551404675113),(316,5755775993855332311065),(317,74357424394980680718205128),(318,3800421122591875735577),(320,7083941572660582326303),(321,7084409959666346795039),(326,90716957892709),(328,869299194305093801),(329,135254360367302),(331,4706086069875033720009534223843460),(332,106115489988767),(333,105565935476894),(334,562980193548083225),(335,13893116063),(338,2150098843603716459575852614696964),(340,60452932457132285111746581),(342,127557309030589),(343,118761685827763),(344,332153477494243710764112797055557597061252),(346,64078898002561989708537909),(347,7822104082230603726903),(351,15504023718),(352,74357719601440902301991080),(354,106115355779217),(356,609136020532996765652872659143),(357,139102583947348),(368,4990005140187646450672698210328584),(369,7822320286348798533641),(372,468430990793433129),(377,106115557138606),(378,106115557081245),(379,9298023790043533295652),(381,454892702778335252),(383,1108003719927685321),(385,127557242003632),(386,846777897163456660),(391,9334921797192333394068),(392,3984965150914137202761),(393,7121258456904314945672),(394,1062963875161890992),(404,139102583685172),(407,105015844151461),(410,130856380981446),(411,184664628830322705),(412,9335034403677772824780),(413,7121298997548305088657),(414,139102650802335),(419,105015240130715),(420,1108010317400170694),(422,135255903707313),(423,118759336706100),(425,8486484173537817460935),(426,14429986988),(427,9076770979991910400132),(428,382841706011574301),(430,7121303501147932459156),(432,130856313757894),(434,9076779987745552056524),(435,972895726811005060),(436,8781713154505847472297),(437,118211460210841),(438,12953534641),(439,8486470657790193090694),(440,1035942826683719814),(441,118761216024735),(442,118210788843673),(444,14942245541958624911366),(446,1031442526463623316),(447,73752444949314405024342149),(448,7859159753297432559769),(449,75867068878839691840135316),(450,16980025517),(451,247727118979670041),(452,8486475168537317531808),(453,1076479072627450006),(454,3800358072196287201305),(456,117111814258740),(458,328785314934104084),(460,972894630655205523),(462,981902929958609095),(465,106115221414045),(466,609132393755537921765214331030),(467,810733705035423879),(470,1108016365787807913),(473,896276805966422117),(474,477902588013335152191271673881),(478,7896017197252722999317),(479,2150098842696874520912291057254404),(480,118761148891296),(481,7969804135060090552343),(482,869295894964846749),(484,74357940935341589365407891),(485,7969822190145161552008),(496,80273342496835),(497,74357498236005664011894916),(498,8707894651364148945029),(499,1139528367697231896),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(505,117111814160424),(508,118761148915857),(509,127006478434344),(510,13503485092948265779270),(511,14430150806),(512,959370087072440467),(513,454910296508121096),(518,1135033563357347945),(519,1135033565236396137),(520,127558852616368),(522,954875284611965060),(523,1026932878649892996),(524,126457259827254),(526,9297969744653746610197),(527,1040457417802956932),(529,1040457422635385036),(535,70126220906302428560302276),(542,65289927286993155009855620),(543,963883583378350214),(545,1035945575462789254),(551,67),(555,118210990121095),(570,112709740839044),(572,113809252466820),(574,139625333820366856),(575,120406322233476),(583,130857454641328),(592,468430992672694351),(613,292751019887214600),(636,118761685827734),(639,7969952822025367494789),(683,15436906723),(696,1062977070777794724),(709,13490184345),(720,454910296507981849),(753,1135037413527748780),(782,125908377215112),(819,1130533811484336284),(825,1949886),(831,47833453879321),(833,1787965337157812228),(838,3837377660034230853670),(864,1783483730447679532),(866,1819512527466643500),(868,32038895664264827462058000),(878,32038895686789422668677150),(880,123616465476724470424158212),(892,125907571515525),(899,1031423831812808851),(902,80273342496875),(904,1026900988382969956),(905,900800198816596040),(909,954843394345042004),(911,864771401797632064),(912,1134987379439861884),(913,963850593599782998),(914,80273342496822),(915,1035908187637710950),(926,657604719426961424),(935,9261130317297867784340),(940,118761216024729),(941,684627416702812184),(966,65289853472986468395065491),(972,711649014467035166),(980,138554036224207),(981,76473671809121789301661864),(983,495452590638030889),(985,126459138875433),(987,126457260343401),(988,900803498021822473),(989,16443564239),(991,3911173669917072728105),(996,1134992872366907445),(1018,15504023750),(1019,8449581680390435315848),(1038,972895730904801415),(1041,391848905400533023),(1043,623990997887383082222459519124),(1045,130857454837965),(1047,463918595274121235),(1050,7969961801733610045575),(1051,46733808017437),(1053,972888033719558280),(1070,2072807),(1082,382838957366747161),(1083,118761685926086),(1085,1949907),(1086,34088551882774),(1087,391847256133115935),(1088,118761685926038),(1090,270245118056046617),(1093,1134995625105424414),(1094,14496768145),(1096,495453140528439366),(1097,977373488384475176),(1101,119307279974472),(1108,139104597409980),(1117,30240126828564),(1118,9297848145814540156980),(1119,833250047998459944),(1124,968384434159108228),(1129,8486403092793753395252),(1130,7896039713597162946600),(1134,810736453880905780),(1135,963858841211682880),(1136,118761215746201),(1137,8560320698775009566884),(1138,16980558062),(1141,4058752127206357917734),(1143,32989040255012),(1146,34088551882790),(1147,5704687645),(1148,8412616123095850721344),(1150,8781695134059420057773),(1151,130857454665901),(1153,16845750444),(1155,6778691657),(1156,810733700538114069),(1158,184665178586136593),(1159,74357940935341591244529842),(1160,8412616116498780954676),(1163,382836208453320729),(1166,9002839869819446468756),(1171,3800308532600386084889),(1172,7895855029175781105673),(1173,1613909),(1174,292764214899236889),(1175,7822122094977765023765),(1178,968391031027835033),(1179,7896107230754913853449),(1180,1220693),(1182,869295895300382880),(1186,9002984003701568995476),(1190,72241914774010535626440844),(1195,73752887558569537844977832),(1197,604180027954741832651149353093),(1198,1026940575633997924),(1199,14497210528),(1202,887266307975430180),(1203,846777897163235461),(1204,126457259827241),(1206,139105000005820),(1207,56630687899670),(1208,846777897163456533),(1209,869299194036617369),(1210,7969952822025031950489),(1216,3837283095438514528273),(1217,9298023808193663434908),(1218,137455463161919),(1220,117658348609669),(1226,954848893111279751),(1227,968380035106078879),(1231,16510337196),(1233,9261364533069014925476),(1235,9298185943824139460677),(1239,129757875667113),(1240,1139545958541377694),(1242,7859141737249454235781),(1244,1135032463845720169),(1245,1040457420756091049),(1251,959376134184804486),(1253,5704491033),(1256,16980304062),(1257,106115690315806),(1258,247715573772001300),(1260,139102650900639),(1261,3837386691973973729321),(1262,972895731106570441),(1263,981897982156210240),(1264,120410953269398),(1267,279253416822431769),(1272,139104597016749),(1281,7121289985949593681950),(1284,247725470584791078),(1293,127558852673712),(1297,1892542),(1298,134702322122836),(1299,127008761372873),(1301,108312969494662),(1302,9335119979764321132676),(1308,1556655),(1311,247725469846462489),(1312,16980558031),(1316,14905446628855839596585),(1317,981902380337037398),(1318,1049465172316979241),(1324,74357424381469331744735432),(1329,65289927187903518518485139),(1333,3136194208104395808793),(1336,9261364504478491115668),(1337,7859182271293690118280),(1338,981897982155816976),(1340,869298094524858513),(1342,574473094970082798742581878982),(1346,118211594469526),(1348,7895918079571503816727),(1349,391847256132993055),(1351,574473697957081921931403395206),(1354,118761148981408),(1359,1067410293070250052),(1361,391848903789715464),(1367,8412679160296561352741),(1372,129757942980784),(1373,14497161376),(1374,14430052512),(1377,73751743860435318383739014),(1378,238708374383042582),(1380,562980193548083220),(1387,2048231),(1388,1108005919353659542),(1389,118761685434515),(1390,1695934),(1391,70126147096801536703266948),(1392,1044953874296242312),(1393,7859141737249454194841),(1397,7969862735735947444372),(1400,1044961021121634473),(1402,8449581680390569533588),(1404,382823562458898454),(1407,279253417023758361),(1409,1040450275608510671),(1410,1076417492459208774),(1411,4058752127205888016406),(1412,1108004270019068039),(1413,981901280825409620),(1414,4612068860133533720601),(1416,138003206561927),(1417,67076786413621),(1418,32989040254996),(1419,4058752127205888040982),(1421,184665178586120209),(1422,591805464962424588981524570308),(1427,16980492503),(1428,981897982155882520),(1433,7121303483549437304856),(1434,954848886466486293),(1438,1556591),(1440,113262583849024),(1442,391847256133115929),(1446,9002961468658854166676),(1448,5704687641),(1450,34088820334630),(1454,454896551270432809),(1455,1949759),(1459,2150098845719447346883892655210500),(1463,851216067862069280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x400d80a90169 0xc60378031099a 0x18ac48182a10b0d 0x16744ae406f8c86) (w 0x130426482590846 0x163c2f5813f11fe 0x1c0128a8e816b 0x7f430784c9082a)) (q (w 0x58416685d9011a 0x163c12d80b50f6e 0x9cc03c8902811b 0x17ac0548ad70ce6) (w 0x2d626084b480f3 0xb7c00d852905ed 0x73401b876a81d3 0x804074818c806f))) (q (q (w 0x19b40a9810f83ca 0x132400784150cb2 0x5843db858f0982 0x19cc0fc80790832) (w 0x137c0008031011a 0xdc0bb4121800e 0x14fc45d80cd01ca 0x8040c680e909be)) (q (w 0x1054049857303ca 0xb5c1a386190c4a 0x18341d682ad0bae 0x6c00381210c0a) (w 0x10640b087b70b1e 0x23433981f900f2 0xde26f80010062 0x24e017859704b1)))) (q (q (q (w 0x183415582d7014d 0x1eda053c4c1096a 0x24c20c8161021e 0x15ca074c0010062) (w 0x186431280e91256 0x29c04986590cda 0x64401b84431056 0x163c276867303f2)) (q (w 0x23403c81610f6e 0xde000803109be 0x29e3be85970f09 0xc32087c00111ee) (w 0x43c0c6863f1272 0x17c404981610a52 0x87c1a2833f00f2 0x137c04680370be6))) (q (q (w 0x7e407480010062 0x23403c80370be2 0x3a6000803109be 0x14a445d80eb014d) (w 0x1edc0f28201031a 0x17c4049841902c2 0x137c0468079006e 0x2a3a049c0010062)) (q (w 0x10540128601000e 0x189404981530ade 0x163c074899f0c32 0x23403c81610f6e) (w 0x17cc018800109be 0x3ac45d4025806e 0x15c40f28201031a 0x175c29b8493014e))))) (q (q (q (q (w 0x1edc0b08419004a 0x163c26f808d00f2 0x1f62012c0310002 0x260a018c8490b46) (w 0x34042403784b6 0x9440840798012 0x28241194093901e 0x3a61b18884814f)) (q (w 0x43e19983310635 0x18e42ea89a312d9 0x5863228b088243 0x14e02980e30285) (w 0x217a071c1b902d1 0x142c0a1c855004a 0x4f42a641698a22 0x626164811c82e7))) (q (q (w 0x29f20d1c4c900c1 0xc7a0dac45b0926 0x2c1c0dcc5e516be 0x94098885e83a7) (w 0xf2c0ae88bd0e42 0xfd4102427382d2 0xf1c2b28563051e 0xd2c0f2884910ce)) (q (w 0xe04571883b104e 0xb7430a82e510aa 0x217c18d831f0002 0x201c09880450736) (w 0x5a408483b90e42 0xe640f28964808b 0x430a885515c6 0x201c433885f1046)))) (q (q (q (w 0x11417687070256 0x70c0e681490f4e 0x5a43f882730336 0x1e3453181428003) (w 0x5a403e814b013a 0x180c30c866e808b 0xe3c17583430616 0x784121827f0276)) (q (w 0xee407c81ff060a 0x784106831e83c3 0x78640d88070736 0x8161cd8b6f0609) (w 0x19b443685e50f5d 0x219c3a7864515ae 0x1f6415e8205040e 0x9442f880703c2))) (q (q (w 0x7543a4819b0212 0x75c40d81c30f4e 0x5a407c815d039a 0x5a40e1815c83c3) (w 0xb5419383dc840b 0x3e40798720840f 0x26bc0b889ba81e7 0x22c20740f985aa)) (q (w 0x209c02280011372 0x262419282ef1036 0x114539400189da 0x5d4078408b864a) (w 0x26d418282eb006e 0x25c096807103fe 0x9442a808b0002 0xdc10f4001864a)))))) (q (q (q (q (q (w 0x32c200891d0682 0x562038c4d705da 0x2894038809d02d2 0x9442a83250002) (w 0x1c40b48aea80e3 0x256a000c3250002 0x1c604b80fb0c6a 0x22e477823b1175)) (q (w 0x18e03680630e41 0xc2036ca2710bd 0x10bc0304097899a 0x95404b85250a1e) (w 0x9442a863d0816 0x21b401880890b1e 0x155403687d90b32 0x224018859910da))) (q (q (w 0x4ac39040318fb2 0x1304030406d8262 0x5a4297852511c2 0x25e15182da8113) (w 0x182c30685690bc5 0x21ec14d84eb012e 0x14442f8888d0ce6 0xc9404480cb8982)) (q (w 0x18432080fd0646 0x32a044c5250a5e 0x14bc030864101fa 0x55a065c1790a4a) (w 0x3f40e1820500e2 0x1c604485110c82 0x32c0eb835d0781 0x14bc030851101fa)))) (q (q (q (w 0x1c43d380890a4a 0x19140f4887680e3 0x217c0eb80370706 0x1140ae40cb8002) (w 0x207456180cb02ae 0x442f893509a6 0x184299808900e2 0x3f428885250a5e)) (q (w 0x186c53840018c82 0x1c630f8b4c808b 0x27439081e102b1 0x2260008855064a) (w 0x217c044812b1101 0x1c40008855004a 0x9442f850b064a 0x2202038c00110aa))) (q (q (w 0x1b439084db0a16 0x9442f807103fe 0x562038c00110aa 0x1c409880670a16) (w 0x442a802510be 0x442a8939064a 0x217c285815a80cf 0x1c60008855004a)) (q (w 0x226285812b15b5 0x15344af813f0345 0xe6c18f821510da 0x217c28587d91036) (w 0xc8c0f1409d804a 0x1e9c403809d0197 0x217c0338109025e 0x2760008855004a))))) (q (q (q (q (w 0x2204316838b0cd9 0x217c322850b013a 0x3c60008855004a 0x20c20183e510cd) (w 0x55441a804900c6 0x61c424808900ce 0x13e420d88810c62 0x2b640788061092e)) (q (w 0x217c2858645013a 0x18e0008855004a 0xfc403883010ae9 0x434272803f10ce) (w 0x212403180cd01e6 0x18c430f84f9030e 0x3c403084971102 0x142c322809d15b2))) (q (q (w 0x442a802510be 0x1b40a581e0807f 0x442a802510be 0x73c4364063807e) (w 0x18b420d8ad710f6 0x1f64018888109f2 0x2154012885f00ce 0x53403140318002)) (q (w 0x217c2858031007e 0x201c0008855004a 0xc60d581468003 0xfe14484990bc5) (w 0x33a031c37909c5 0x186c336406785a6 0x20e30f818880e3 0x238a04ec3790d89)))) (q (q (q (w 0x33e3188adf0046 0x1f9a078c5d906d1 0x3ce20d88d30526 0xd3a07dc3910fc9) (w 0x142c1a7412d8a22 0x4b43f280250fce 0x19e404f87f0825b 0x106c542409f8fba)) (q (w 0x93401e822882ab 0xb342d981fd048a 0x1344093845282af 0xc442e6860b096e) (w 0x49e3f187e91222 0x1f8a0acc1dd0fb5 0x3ec0adc7e9120e 0xb440b3865f0f52))) (q (q (w 0x1f9207dc09f06aa 0x1fa444880f302b6 0xaa2079c7eb031a 0xe440a0877305fe) (w 0xf0c0cd81d103b2 0x1914281834f09a6 0x62a0adc4df09da 0x2d4331809502de)) (q (w 0x6740d8867f0836 0x1e4432483930b9a 0xd3433686730c16 0x14cc2f8829f0ee6) (w 0x46404f80290722 0x1f9c19487f10fb6 0x1f0204ac09f02b6 0xb440ac8035076a))))))) (q (q (q (q (q (q (w 0xe442f8867303f2 0x1f9c04a86430fd6 0x2563ed809f02b6 0x17943f483b30369) (w 0x142401a85b715e2 0xb543f280250fce 0x3ca0acc029013e 0x5443f880fb0b66)) (q (w 0xa432285e50be2 0xd5405487eb02b2 0x1743e080250fce 0x3ce04a809f0fca) (w 0x56407980f1024d 0x2a43f582d506aa 0x1743e080250fce 0xa404f80950fca))) (q (q (w 0x234578822c8053 0x2a404f83550b1e 0xa43f280250fce 0x2543f2805d0f82) (w 0x23740964029813e 0x27c1dc80290ea6 0x17602d847c8053 0x18ec0f8895706d9)) (q (w 0x29a046c2d506f6 0xa7c5254095841e 0x257c525409f8a5e 0x2a5419c40a78a5e) (w 0x279c3cf40a98a4e 0x292a078c3930762 0x14d430280f38be2 0x20fc2ea84cd0a4e)))) (q (q (q (w 0x163c2c8859710ae 0x14544e5876081f7 0x14e429a87810152 0x19aa054c5311096) (w 0x19cc30586190276 0x17c42608a410b9a 0x14d44258a4b0622 0x194c42b85310a4e)) (q (w 0x2a6054883f01f6 0x1304339813b0c15 0x149c29a8a4b0be2 0x3ee32985d512da) (w 0x14093c5351495 0x3ec0548859027e 0x2a60658028800b 0xa2096c9810f9d))) (q (q (w 0xfdc096810b106e 0x1494294884b0f02 0x20fc52587430b3a 0x1334260848d09a2) (w 0x14443b0412d896e 0x14cc3c080e90a9a 0x153401a851681d3 0x292c29f85f102fa)) (q (w 0x3ac564415185aa 0x14dc294815082b3 0x3a442581590f02 0x42c01487fd05be) (w 0x226a074c85f025a 0xdb41e2832b120e 0x3842a686730756 0x14dc2948a4b0be2))))) (q (q (q (q (w 0x54447b878082a3 0x1ff20a8c2ef025a 0x15342888761070e 0x54442585330f02) (w 0x215c074812d155e 0x1442f86791022 0x514287893682a3 0x1e7c0ce81110a9a)) (q (w 0x1494299809f0f02 0x1ff40658761025a 0x3a43e781510052 0x1442f86791022) (w 0x272c3c0409f90ae 0x21620adc84b025b 0x16ac1c9815d924e 0xa7c3d486730f3e))) (q (q (w 0x14dc2948a4b0be2 0x212c483883f02b6 0x32c3fe8761013e 0x3a43e781510052) (w 0x217c33c881110ae 0xeac1b6409f800a 0x3a62f883030ce6 0x26e06c809b045d)) (q (w 0x26c52585290259 0x16642d880e9042a 0x13342d880d310b2 0x23dc17a87808137) (w 0x2bc401481f907b6 0x1f3c08582d501ae 0xf6a04dc5b10136 0xb7c17c834b01e2)))) (q (q (q (w 0x42c16a802901ca 0xec4493879e81af 0x28e417940e98726 0x3a41ee83db0656) (w 0x8dc42c80c70566 0x35c3e785a300be 0x26e09c809b107e 0xa7c07185371495)) (q (w 0x1b040c1868281af 0xe7c1d0811b023e 0x4243c080d70f3e 0x82c18e8159033e) (w 0xb7c412885b042a 0x216206bc0cb0052 0x26c3b080d71446 0x15542d282c081af))) (q (q (w 0x2162071c6430bd6 0xe4c1d780e30416 0x32c014822b01ae 0x7e2065c09b0ec2) (w 0x81c19383af02ae 0x1d8406587cf01f2 0x1e7a04dc7fd0136 0xcac51f87810746)) (q (w 0x1ff417782df053a 0x24a406340cb8ec2 0x29a06bc2b305b2 0x26c42585110a4a) (w 0x217c33c8811013e 0xbcc014409b800a 0x35c06583db014f 0x1d843e787fd042a)))))) (q (q (q (q (q (w 0xbe2065ca2310b2 0xb7c1a582f5077a 0xb5401483db0ffa 0x19cc2f980cb0216) (w 0x1f3c071815c8197 0x1743a140d78ffa 0x2bc4307883f09a2 0x176408880d70b66)) (q (w 0x7e43fe879f06da 0xe4c1d783b10756 0x27c04d87610196 0x1442f86791022) (w 0x1e040cd8af8800b 0x7243cf811103a2 0x1ff400281d70ec2 0x27e298884a8137))) (q (q (w 0x16ac069409b8136 0x27543fe40cb899a 0x237c3b081c90f3e 0x35e002819b0772) (w 0x1904050890d0f9d 0x212c06b80cd077a 0xebc3fe811114d6 0xee446f87610336)) (q (w 0x7243cf81d10f02 0x28600281d90e86 0x14bc339852501e5 0x7443c080df1096) (w 0xee446f87610142 0x66c0a040a1800a 0x7243cf80a10222 0x141dc88df0ec2)))) (q (q (q (w 0x14d442f40a18ffa 0x35e05088110cf2 0x38e56e85271495 0xa446a828d060d) (w 0x217442c80fb10ae 0x8ac45485cd0c52 0x27c40c882d703b6 0x292c52086190a72)) (q (w 0x35c071813b0a4e 0x284408867910be 0x223419640e9800a 0xa407487ab012e) (w 0x1ff42a48781034e 0x290430c853913e2 0x14c442585271496 0x1406b80e30276))) (q (q (w 0x204433c885f01f6 0x53c19640978142 0x29040f287ab061a 0x17340bf8a4b009a) (w 0x215c45485270a6a 0x18ec42e885901f6 0x149c093404d8f9e 0x35e1c2819115ba)) (q (w 0x140cd8b6f0099 0x217c06b879f0736 0x13605088110cf2 0x204433c853110bd) (w 0x241c41f40e38142 0x149c52585f1006a 0x7dc071884b006b 0x25c07d8857009a))))) (q (q (q (q (w 0x284408867910be 0x3ec01a8856809b 0x284408867910be 0x19e442f81f7012e) (w 0x217c04f80a11022 0xa405088110cf2 0x7544968760806b 0x1f3c15e82150e86)) (q (w 0x217442c804d006a 0xa406b879f000a 0x284408867910be 0xd6440840358ffa) (w 0x13601a82df0142 0x6f43b081650f3d 0x20440268781039a 0x27c01a80050142))) (q (q (w 0x204433c885f0ffa 0xdec01440058142 0x136287854c806b 0x25e1bb82cf07b5) (w 0xefa04fc343043d 0x186c0ef40d785ce 0xa9c11440e38c42 0x43c14a806481d3)) (q (w 0x116a032c31d0636 0x125c2f140f18862 0x10b4149853e81e7 0x24ba07cc47308f6) (w 0x58a07dc0291212 0x36c3b0410b85a2 0x943bf40db8ebe 0x94585410f8f02)))) (q (q (q (w 0x14241ab411f9496 0x2164012884e824f 0x53e000876a825b 0x4204dc0270135) (w 0x10e419a41518792 0x37c01841578bee 0x14dc294800a8063 0xd8c07582fc82b7)) (q (w 0x24ac22d415d83da 0x59614385e282c7 0x3de17680f70619 0x113c18d80d7063d) (w 0x59e5a0877681af 0x113c04a81250471 0xcea092c1ed05be 0x2ca077ca7901de))) (q (q (w 0x14c06b41699682 0x35e08c8a8880a7 0x21ec31782030619 0x444265416f8cda) (w 0x4de007813682e3 0xb8c0a2415182a2 0x1dfc0d6879c82eb 0x20a07dc2ef01f6)) (q (w 0x20e30d811d03d2 0x11cc2a681cd0a7d 0x257c00a417d88f6 0x65c0c1c5250a5e) (w 0x12c447241898772 0x134c015864510ee 0x2752015c0270f9e 0x44c02e418b84ce)))))))) (q (q (q (q (q (q (q (w 0x1e3c14f83f28227 0x1ccc28187cf0226 0x63626f88930ea2 0x1e3c0bb821d0ee1) (w 0xeac1d8828702da 0x2b741f9416d83f2 0xe4042802102da 0x2fc05d804900f2)) (q (w 0x34c13185a5007e 0x224c3a8813f0bd6 0xb640ec84d1004e 0x140c3e787cb031a) (w 0x19fc3e1403989be 0x1d4401c87d30842 0x1f2c28188930f9e 0x44402e403989be))) (q (q (w 0x62408987ce81a7 0x75c3a880ad0e66 0x44e3e580390306 0x44c1ff810900b9) (w 0x1ccc0c181d70ea2 0x1f2c01c8189015a 0x1f2c06987c28073 0x25c19583dc80bb)) (q (w 0x86410d809c812f 0x1f4415f87d2813b 0x138c483809d041a 0xe4c4f3831f05ca) (w 0x7643e18111012e 0x1f543e3805d0e66 0xd5416882690f96 0xe43e680250f9e)))) (q (q (q (w 0xddc195405d8272 0x1e3c0cb89970532 0xb441dc813900ba 0x1f3401287cf06aa) (w 0x4fc12b405d8072 0xdac4af84c9002a 0x1743a8850b03ae 0x1f3401287cf0c8a)) (q (w 0x943e640398072 0x14541b581830f9e 0x17601c84cd03ae 0x1f340128abd0f9d) (w 0x1f0a04bc4cd009a 0x66c02e87510316 0x25c0e883b9032e 0x3e41f9409d8072))) (q (q (w 0x25c401440ad8c8a 0x182c43f89d5050a 0x7e41e983cd07a2 0x133456e85f10726) (w 0x2b43e783f30336 0x2743e6850f0056 0x1d4404b819703a2 0xee401c87c300ba)) (q (w 0x2f400f80848057 0xe62d58410803f 0x149c11f85350029 0x1f1200ac6790fb2) (w 0x5600a802b8056 0x1f3a015c6790055 0xac3ec8027002a 0xae23d827a802b))))) (q (q (q (q (w 0x41202ec2ed0051 0x25e299815b0162 0xdaa04ec3230051 0x7ec01440ad827a) (w 0x3e618380288163 0xa2082c30b0051 0xddc01441138612 0x3f607e80288273)) (q (w 0xa209ec30d0051 0xbbc080415b860a 0x3fe07f80288203 0xa20b6c63b0051) (w 0x18fc01441778c82 0x62619080288307 0xa20c5c1ff0051 0x804014418d85d6))) (q (q (w 0x65e177832a8323 0xa20cfc2ef0411 0x259c01441a3927a 0x6b64ba8028834f) (w 0x9820d8c91d0051 0xc3c01441bd85de 0x73e19e80288387 0xa20eac4ff0051)) (q (w 0x271c01441dd8f56 0x78612f802883bf 0xa20bfc17f0051 0x79c01440af815e) (w 0x79e148802883c7 0xa20f4c3130051 0xbbc15841f18732 0x7ee177841c83ef)))) (q (q (q (w 0xa20ffc2ef074d 0x11401440018002 0x33e17780ce808b 0xa20a7c14f0051) (w 0x23401440f781ee 0x8061778296811b 0xa2077c0ef0051 0xbbc04b402982de)) (q (w 0x5be285802a812f 0x63632d818d0c6d 0x816269850513b9 0x2c2409a8ad90749) (w 0x81400842078a12 0x902104c52f0a4a 0x814007800b07d6 0x134c292852f0412))) (q (q (w 0x14242668372840b 0x106c582887a8413 0x83e28484f91102 0x18a431a805d040d) (w 0x14bc29289de840f 0x13e40a681048433 0xc7a082c11d055e 0x4243168b07130a)) (q (w 0x142432284f90482 0x5a208ec599042a 0x814407811d085a 0x12341b5411d8eae) (w 0x86e16383d682d3 0x1fda116c5330f91 0x1ce07a80730a26 0x135424684bf026d)))))) (q (q (q (q (q (w 0xfaa039c07301ea 0x1334231845b00d2 0x144c039837f0b62 0x1a6205863d01ea) (w 0x1ce2d8840b038d 0x4411e84b10c19 0x8c1428101033e 0x189c0a9856d15ea)) (q (w 0x1a4205863d0c4a 0x14bc29284cd0b62 0x441f540f58c3a 0x155403b81ef0046) (w 0x1de26683ac8047 0x1fc2a680b90c19 0x133458e806900ee 0x3d4011840b0b62))) (q (q (w 0x1cc30e85250a5e 0x840678af48047 0x1874011840b00ea 0x1872010c2050b62) (w 0x1c0ff820100d6 0x862d880690042 0x8e00784bf01e1 0x71a010c5330041)) (q (w 0x840f885b107d6 0x131c0e040698816 0x18c40ea40238046 0x8c034406b83c6) (w 0x16c4010806b0816 0x9b406b87fc8043 0x143c29280208047 0x1a6066813c8043)))) (q (q (q (w 0x634487853502a1 0x5fc2f589b10aae 0x290459381cf02da 0x17c3fc406b8c8a) (w 0x1ce0ce814713aa 0x1de0d281a90e7d 0x275417c819d00c9 0x19616f81111176)) (q (w 0x191411f853506c9 0x28203fc5090a4e 0x1fc04d401b8036 0x26004826e80ff) (w 0x26a050c3270029 0x8fc1f340b9820e 0x26a067c5310172 0x35e298879d13b2))) (q (q (w 0x35c03285391669 0x214406783b90cbe 0x6fc00d40d78a62 0x4343d040f181ae) (w 0x3c44ec80f581ca 0x3c606b801b019e 0x1944ea819d0191 0x197c06b80e501e2)) (q (w 0x1e6a064c0cf0772 0xee432f806513b2 0x20f4072801b108a 0x33c298807f0192) (w 0x3262938b0a80cb 0xfc41fb81210e21 0x9640058011001e 0xd2c0f2852709ce))))) (q (q (q (q (w 0x1fc43a80e5122e 0x149c59440cf80ca 0x14d40648065019e 0x19629880b900ca) (w 0x2740e180fd0595 0x19408381d70036 0x1e740ce8180813b 0x5402f814513b2)) (q (w 0x5d205cc75f107a 0x2e4057819b03b2 0x19404d809d0ebe 0x27643ce40b980fe) (w 0x1d7c04d80b90222 0x10f204dc531013a 0x3c0058011026a 0x18344b685b88173))) (q (q (w 0x32627d838b0c46 0x33e4b68a2d0cd5 0x188c332831509ed 0x4f40c483d5019e) (w 0x136c0b680350226 0xf540ee405d80ba 0x13ec311896d0192 0x9443cd40c9806a)) (q (w 0x1d9206bc9d5028e 0x35c3ae87630622 0x32416a860d0b1e 0x188c4b6866b0b9a) (w 0x33406284fb0716 0xd426d8b0300ba 0x130404d806502da 0x2e44af819b07f2)))) (q (q (q (w 0x1fc04e85270a6a 0x4f40c480ce80bb 0x2c4421d82af0226 0xd402e810308f2) (w 0x26c26f806502da 0x149c29a80b90a72 0x23202ec07f013a 0x3a40f4408d87aa)) (q (w 0x6240f3818b034e 0x183430585d50b72 0x13e41c58439011a 0x257c02e80070012) (w 0xd403f80b90982 0x14d42938065013a 0x1ee406f8224806b 0x541098b2914ea))) (q (q (w 0xdcc057895f09a2 0x26c03280350392 0x14e4293807f013a 0x152405740358a6a) (w 0x65202ec03500ca 0x7c03c803b02d6 0xea405182c5017a 0x1d8c4e58782803f)) (q (w 0x1dc3be4065920e 0x7c032875d04ca 0xd42a385490a4e 0x26c02e809d0a72) (w 0x1cc3be401f80fe 0x1943ae82650f36 0x27429c8015003e 0x274403f809b00ba))))))) (q (q (q (q (q (q (w 0x272c109401f837e 0x14d4293801f1652 0x6c04d809d0a72 0x164c188401b8136) (w 0x1fec01287fc803f 0x1761268014806b 0x52032c1d70151 0x28ac22e40738322)) (q (w 0x4c4095850d020a 0x186c317811280ef 0x1fe061841680f3 0x52046c5d90c15) (w 0x10cc1a4409b8492 0xf6a04ec643144e 0x142c05640a383f2 0x2b643d8a848153))) (q (q (w 0x2be0c285330ee9 0x1c9205cc63904a5 0x30e39080bd8036 0x52062c5310e41) (w 0x4bc28040c98b6e 0x14e400940cf8c8a 0x1d6c07281410356 0x2a141ab81090a16)) (q (w 0xce41f683eb0c8a 0x1c6c23c847508fe 0x1c8405e871f018a 0x35e0bb80f6817b) (w 0x86a015c6450055 0x19140b740e9875e 0x2de32280b681e3 0xff2041c6190105)))) (q (q (q (w 0x6ec07140f78b22 0x6c404f807881c7 0x5203cc62f0c36 0x2c400a409f859a) (w 0x40e16a80148163 0x52082c5b30029 0x62400a41078b5a 0x48616b80148227)) (q (w 0x52097c2c30029 0x88400a407d80fa 0x4de11180148263 0x520a8c1fd0029) (w 0x91400a407580ea 0x5ae121801482a7 0x89a00ac2470029 0x8ac0cf416f8456))) (q (q (w 0x5fe115832c82eb 0x65a042c22b0109 0x5dc01441818456 0x2f400d806a8053) (w 0x11d423c847f0672 0x6e39280c50e42 0xc6408d82e516cd 0x1e62035c39b063e)) (q (w 0x15c028806b039e 0x1c3410a8233046a 0x11e423f833907c2 0x79405c871308ea) (w 0x414061871f0aea 0x163c06281b70e4e 0xfbc1f485d50ada 0x6c05e872102da))))) (q (q (q (q (w 0x4d4542401b8e4a 0xd9c28583ed07d6 0x15e33c801a80a3 0x7942ba85d9016d) (w 0x33a035c75b071a 0xe8a05cc3ed07d6 0x56400980b90302 0x2e6392871b0036)) (q (w 0x2e40c1806500d5 0xfbc39280570e3e 0x1c9c028810507d2 0x1ae2d887130b4a) (w 0x25e1be80970201 0x1ae035850306cd 0x2c3443a86dd11e9 0x15cc31e81830e36))) (q (q (w 0x31c0f2826b0422 0xfbc3868215071a 0x1c9400d805f07d2 0xfac067806b0eb6) (w 0x71a05cc79907da 0x2e438980bd8a12 0xfac1f4841f0e4e 0x1cc2b940b980d6)) (q (w 0x8c407140c38306 0x1c7c2b985710bb2 0xd8c1ad81e50026 0x39417c88bb0696) (w 0x25c392871b05be 0x2e406183750eb6 0xfac00d83e907de 0x25e3cc806b08f2)))) (q (q (q (w 0x1c4c2cb87f50e4d 0x1ac1f583e9017a 0xa140ba406b812e 0x1ac0bc8050812f) (w 0x15cc04b856c80a3 0x25e03280a480d7 0x76405d81c50155 0x1c7c01f81650be6)) (q (w 0x197c33c860f0c1a 0x134423c84750036 0x6c08180a48157 0xe4c43f8724814b) (w 0x2e41d887988173 0x1c8c32282928173 0x2840eb83dd0172 0xfac05280570e3e))) (q (q (w 0x19142838356814b 0x8438940b98e46 0x2ee2cf85a30e22 0xbe408b81eb01d9) (w 0x13ac1b180cd05fa 0x108429985110026 0x1ac2d2872707da 0xf84010863d0e26)) (q (w 0x6c1f783e90e1a 0x1ae05c80a50176 0x2ec38681250e49 0x1ac38880b9014a) (w 0x6c04b85330026 0x47c285836680d7 0x1ac23a847f08f2 0x1ac5a8875a80d7)))))) (q (q (q (q (q (w 0x1460288710812f 0x29608383ef07c5 0x3741b18b150e49 0x1ac3ad85330026) (w 0x190c05240b98036 0x2f60128722814b 0x25e05c80970e35 0x8241d88a2306dd)) (q (w 0x4443cc80570e3e 0x1ac3ad81450212 0x49c38940578e4a 0x68c09440b98c8a) (w 0x44c081873d03b2 0x1c7c05c805f00b6 0x1d6c00d80570cf2 0x14202bc09700d6))) (q (q (w 0x2af43894051920e 0x14602b819b00a2 0x1c7c3cc80c10e79 0x4c0d5819d0352) (w 0x14438d85030a66 0x4e035875b00ae 0x2943934051817a 0x14438d80bb0b22)) (q (w 0x3dc370871c80af 0x1144250882f0842 0x10840fa80d1009e 0x294393855107c2) (w 0x1c8c035875b00ae 0x143c0e3404f8026 0x14438d83e90836 0x19fc02787130192)))) (q (q (q (w 0x4c391806b0eb6 0xfc305404f8e4a 0x21452680bf0bd6 0x764268806b0cbe) (w 0x13400d86790e3e 0xdb426881d90156 0x1c6c0bb83ed031a 0x1c7c04b83ef00a2)) (q (w 0x6c388804f0cf2 0xa6409c899e807f 0x1cf419b87990762 0xfb40c6836d007e) (w 0x14438d817707de 0x464388804f012e 0x1d6c00987230e4a 0x6c33c871f00d6))) (q (q (w 0x8540dc87ae8037 0x6c3218727007f 0x1c9408c8711009e 0x1ac3ad80130e46) (w 0xfe08c803e8037 0x1c94068841f0e4d 0x1c6c00d80210e26 0x1d6c009872300a2)) (q (w 0x5dc09e401b80d6 0x16340b78106809b 0x2b5c2f5862b0b0a 0x14608983d6809f) (w 0x15e04f812f043d 0x1ae03e80c908c1 0x175c08181050c1d 0x9c3b540858992))))) (q (q (q (q (w 0x14942978b28814b 0x1740af809a8157 0x29240438b548137 0x12b418a40878572) (w 0x8d402586c88173 0x22c06a82a50d1a 0xbec04a835f06a2 0xb7c073827703da)) (q (w 0x22e1f884e68097 0x1fcc3ab8a6b0f29 0x136c440812b0266 0x213c58b87fa812b) (w 0x2f605881f88177 0xd5401d85d90395 0x1c464800f13c2 0x1e2ff85fd001a))) (q (q (w 0xf410f80b100b9 0xfc0a7400d8262 0x14403886f0f7e 0xf621082e88077) (w 0x8a40fc80b102a5 0x40c08980a700a2 0x14405e815a80bb 0x6f407440bd8226)) (q (w 0x141c0368880817f 0x201c43f87a680db 0xa2c248860a8183 0x4dc00140c38bbe) (w 0x8544754003820e 0x3c0088012818b 0x8fc29a85270016 0x181a009c027000a)))) (q (q (q (w 0xc097854f153e 0x183a001c1070bde 0x9e08285d9013e 0x136402d81af05c1) (w 0x132426880610e92 0x1e2a02dc4c1096e 0x5cc030409f91ee 0x3c404f81cd0a6e)) (q (w 0x4c33c850b0002 0x4c0fd84e2819f 0x48400a40d58cf2 0x34c10680490e92) (w 0x201c3d3892d02e2 0x4140398027016e 0x21a00ac6790026 0xba4063842500c6))) (q (q (w 0x54403805f042a 0x4c33c886f1072 0x21244838866802b 0x12402d80148093) (w 0x1034067876b01aa 0x19e4016886d1092 0x59a00ac0130c8a 0x13040be404991ee)) (q (w 0x414039857080b7 0x21e3228a5880c7 0x23e403180c50fe5 0x19c427085e50726) (w 0x125c043862d10f6 0x16c4ef80490926 0x4c322850b01e2 0x203440a8597101e))))))))) (q (q (q (q (q (q (q (w 0x24e409e4049802a 0xe4c15689e705ba 0x2dc4cf87f30f2a 0x19140828073004e) (w 0x79402240638306 0x1d5c3f9817f071a 0x17c4271866d019a 0x1d5c5a886451682)) (q (w 0x1d5c5a880630166 0x2ce47c84e0808b 0x13240158b410a7d 0x2cc02285470982) (w 0x203c40688150092 0x200ac013002a 0x115c00d402b813e 0x53404d40458df2))) (q (q (w 0x28ac204853f15b2 0x1f421a88c915c2 0x142432280c900d6 0x1260e68089099a) (w 0x73433c802b0059 0xae0098015157a 0x224022815d1025 0x52c20d807680d7)) (q (w 0x133410789db0292 0x1ac40985510fe6 0x2240228abd0366 0x454407881b102a) (w 0x22402280490056 0xae0098015157a 0x1e9c156806913a9 0x2dc4cf8207100e)))) (q (q (q (w 0x1914039802701b2 0x1dac55e819b099a 0x11600985b10306 0x201c174841b02c5) (w 0x133428485b1008a 0x17c41b040458026 0x14dc2948061073a 0x4242a8820e8093)) (q (w 0x66c022814110ce 0x1243c580df157a 0x1e9a022c0130ed6 0x9c05b880713aa) (w 0x37c0228599081e 0x1dac06a80490f16 0x133433c802d10da 0x4c00a8abd0336))) (q (q (w 0x4743f9402d8056 0x1d5c2668063008b 0x1d40458ae08093 0x1ddc06f80950036) (w 0x1ea40da8b41086a 0x66c26685090192 0x1144078013157a 0x2d4440787570092)) (q (w 0xb440788150eae 0x24a00ac0150056 0x4c00a81430cf2 0x104c07980b8802b) (w 0xa6c1db89450546 0x134c03681490057 0x12c4336865b031e 0x199c026402d8c8a))))) (q (q (q (q (w 0x183405c81df0406 0x76c3b58067158a 0x20c0b0878b005a 0x63c0cd84ad0212) (w 0x14cc0b983ff15ba 0x12c4336865b0c5e 0x140c26980870526 0x4c3228015040a)) (q (w 0x524015801a805b 0x63c26981610112 0x140c0b983ff15ba 0xa4c258866d0cb6) (w 0x199c014402b8c8a 0x2b1430680b903be 0xac0ed875700ce 0x196c01686790eee))) (q (q (w 0x66c336818f0a66 0x42425684b115ba 0x584043808302e6 0x140c10283ff0526) (w 0x54009864509a6 0x23841c980c08057 0x14bc03084c115ba 0x400285110a4a)) (q (w 0x54009802b0cf2 0x11630c8070805b 0x41403982ad02b5 0xba43f94049917e) (w 0x108414080fd0092 0x20542cb802b000a 0x144447087950726 0x22fc03f4049802a)))) (q (q (q (w 0x1ea45268283035a 0x238443d87950092 0x14bc2608add0be2 0x4c00a85110432) (w 0xb4406802b000a 0xac0688004805b 0x201c009867910da 0x212405286790026)) (q (w 0x1401680130cf2 0x3443f940498056 0x12440688150eae 0xb60158005005a) (w 0x219c436802b0075 0x149403087a90192 0x54010852f0cf2 0x2a2a01dc013005a))) (q (q (w 0x162c3ca87f3042a 0x32456e8393102a 0x12601082190f52 0x1243ab803f0fe5) (w 0x2054409802b000a 0xec10c87a90192 0x4c01680150042 0x1544158060802b)) (q (w 0x23f4481402b8b4a 0x41c00180570b0a 0x196c31586430bd6 0x1e2c29b80608007) (w 0x7ec075850b00b6 0x2154086814310aa 0x14dc018878a805b 0xc016814f00be)))))) (q (q (q (q (q (w 0xac4d388671372 0x21540a18ad70bd6 0x5409f86791092 0x64c1db40038026) (w 0x163405a8501054e 0x196c00180610872 0x2b5c43d86730c56 0x190c2f5813f0286)) (q (w 0xe33c8013002a 0x10fc25682a7002d 0x11c3fa82bf0056 0x19cc56b813f0b4a) (w 0x14bc03040178bd6 0x5433c8003027e 0x140c0ab402b8026 0x18541168b5c805b))) (q (q (w 0x19c30585cd0ac6 0x17ac0f6807b0e92 0x13044338ad70cb6 0xac00b87a9020e) (w 0x4c42480150006 0x3340d840318cf2 0x664403817f0066 0x402f8aa30f4e)) (q (w 0xb40028031029e 0x212401587a9020e 0x18bc2f580450006 0x5433c801715ae) (w 0x4c00b89b90026 0x19b2000c679002a 0x16ac01c88ff00de 0x17ac0008003899a)))) (q (q (q (w 0x20aa000c0150c86 0x33427340178b4a 0x57409d832f027a 0x2d0424b87770c16) (w 0x132400b88f91026 0x203c40d813f13be 0xfec2f580450ce6 0x456b865b0c5e)) (q (w 0x13a00bc013002a 0x163405a82a70082 0x19cc31580170872 0x190c2f5809315ae) (w 0x86400bc001002a 0x23fc037402b8002 0xa2018c5eb1436 0xedc025803701fa))) (q (q (w 0x205c40486430fe6 0x168c32d85eb0ce6 0x20341fd85330eee 0x2b5c01885a51026) (w 0x13044708001002a 0x5c28880130056 0xcc06680788053 0x5ec3f9817f0096)) (q (w 0x1d5c02f821d0f2a 0xc42d288130052 0xb400285330eee 0xfec2d1802b0982) (w 0x205c404801515ae 0xc00b8001101a 0x600a85eb0c86 0xf6c0cd89d51115))))) (q (q (q (q (w 0x7ec16f82f90696 0x4c42a876b100e 0x552001c0010772 0x5658b82e90212) (w 0x1dac4038aff0f4d 0xa60ec80ee802f 0x19b2015c11100a5 0x12c40ef80e100f2)) (q (w 0x140c149808702c2 0x21a018c64509a6 0x140c14986730962 0x2844b9403389a6) (w 0xe0008003006f 0x5a4078835309f1 0x5c084850b06d6 0xc1c983b110fa))) (q (q (w 0x40c0098143100e 0x3c04b40038002 0x2c4a00bc00b0022 0x1d943aa87630aa2) (w 0x1fec2d087fe8073 0x1dfc2d087828077 0xe401d829d0a6e 0x21c2858017010a)) (q (w 0x19c431686490cb2 0x2b7400180010c8a 0xfe21082b68073 0x140968035004a) (w 0x408180370072 0xa2c047877c8073 0x177c0f2834b06c6 0x196400b88bb05f2)))) (q (q (q (w 0x14322867106aa 0x1d7401280e505be 0xdc01c883d0ff2 0xc000810315ba) (w 0x2a40788016806f 0x1d8c2e6801e8073 0x13042f880270c16 0x5643a58529002e)) (q (w 0x40c3af87650eaa 0xe401b81f90006 0x22c2b840038002 0xec08281510bb2) (w 0x1e7200cc7fb0032 0x6416f89e716a2 0xec41c980390006 0xe000803703f2))) (q (q (w 0x7e3af89070ec5 0xb7c4f380f50f39 0x5a4042801f0032 0x7e41d883930006) (w 0xad2001c001006e 0x660028035004a 0xe200fcaff0eb9 0x1fe43cd801f02d2)) (q (w 0xe4c1d880190006 0x1dd2001c001006e 0x96c16883c511ee 0x60400087fb06aa) (w 0x19c432c8016803f 0x1e8a013c64515ba 0x82c18d87650222 0xb7c01383930762))))))) (q (q (q (q (q (q (w 0xc0008039003e 0x5641e2874a806f 0x4c3b5875f06da 0x18b400a40398002) (w 0x19cc2f286450ce2 0x1d9414e8784802b 0xe4c00a403b90da 0x14dc01d820b0083)) (q (w 0x4c01b8169003e 0xde00189690002 0xd4012803d1079 0x25a401b8005025a) (w 0x29c02840038006 0x69c04040379472 0x56c4ca822902d6 0x2c409c8029078a))) (q (q (w 0x40c03281f9075e 0xdc00180010226 0xee00080030206 0x196401780150039) (w 0x1163228add0ce2 0x17c4306808d1499 0x6741ca40478982 0x14a410b87750093)) (q (w 0x1d543fc89d3003a 0x7e416880470ff6 0xc0328969008a 0x2b2025c03b0002) (w 0xc7c20d85e50212 0x14610a82e9018a 0x213c3b2802b0f45 0xec4134805110d2)))) (q (q (q (w 0x114025839303f2 0x25a4000800300ca 0x674501402b8076 0xe5416881390336) (w 0x1fe410b877506aa 0xc03287fb0eaa 0x401585370076 0x29c1278394808b)) (q (w 0x213c3b2827106da 0x19c400a865b1086 0x403286451472 0x1243c2401592d2) (w 0x210c427876504e2 0xe4c1d880510f46 0xac29b8045002a 0xc032803b12d2))) (q (q (w 0xfc41e40158002 0x140968035004a 0x40018065002a 0x2340fb80308007) (w 0x2a41e883d30012 0x7e41d883710be2 0x58404385330712 0xffc14980330106)) (q (w 0x432284d30a06 0x257c00b40098006 0x1940eb852f0a4a 0x149400b40158a22) (w 0xae001852f15ba 0x2ccc5a280af13a5 0xe4c00480050006 0xc00a802b0002))))) (q (q (q (q (w 0x40c01b402b8002 0x25ba018c0010056 0x1d543fc880104da 0x3600681528067) (w 0xde048894d0cd9 0x1d943ae824b0ec5 0x30c2f281230282 0xcc0068105006e)) (q (w 0x33407f801b0c5e 0x2f406b80f90336 0x68c1e2802903c2 0xec41d781390162) (w 0x44c01881f90756 0x40c00a802b02ee 0x2400280030002 0x1494297801c802b))) (q (q (w 0xf43ae401d8006 0x2c5a014c9690eca 0xba018c119167a 0x2b744b480310a4a) (w 0x14bc00080650052 0x540018add003a 0xc600480050056 0xba019c215063d)) (q (w 0x87429287850a6e 0xcc42187a300be 0x11c00e80290246 0xe4c0fc83b105a2) (w 0x5401580650062 0x40018009000a 0x3c005801a8007 0x123c26080098022)))) (q (q (q (w 0x4fc08381031436 0x288c001400b8bd6 0x16340218a84801f 0x17ac43d8643009e) (w 0x182a008cad70c56 0x2400ac4c90bbe 0x6400884390037 0x7e41d883af05a2)) (q (w 0x4fc000800f0726 0x4200cc0030bd6 0xf442a685170872 0x2b5c142862f01f2) (w 0x17ac26087bb0c16 0x4e416883af00ca 0x3c0fc82d10036 0x17ac09f80010032))) (q (q (w 0x14443ac400f8006 0x2ccc13681448023 0xf7c0cd81d90f72 0x140b280110302) (w 0x1304016860b011a 0x17ac09f8013002e 0x7e416883b10016 0x4001800f1446)) (q (w 0xf44274854c8023 0xa1431780f9009a 0x1eec09c860b15ae 0x5400480110982) (w 0x3c51181f905a2 0x4001813f0bd6 0x940c3875e8007 0x3e0018abd000a)))))) (q (q (q (q (q (w 0x3c008c50f1575 0x14a408f400f8006 0x417a80a30216 0x133430685f30606) (w 0x43a00ac003157a 0x40c01a8015053a 0x400988550192 0x2af4002800f004a)) (q (w 0x9f401a40158006 0x540658017825a 0x2af4002800f0022 0x54a007c0030002) (w 0x1c013822907a2 0x32c1aa810b050a 0x18342f983031572 0x1e06484cd0206))) (q (q (w 0x36c011802501f5 0x7440018007000a 0x400781d70392 0x10142928008800f) (w 0x40c181860d163a 0x143c26680cb0192 0xc0008007040a 0x3c0eb801e800f)) (q (w 0xe2004c001000e 0x3c00081d70302 0x51c4ea8098802b 0x9740048015166a) (w 0x7640e4819b06aa 0x1c0eb8181017e 0x4c000800f03a2 0x1400b80da8013)))) (q (q (q (w 0x75c00180cb0012 0x260038001001e 0x563aa82790f25 0x1e1200bc1f30ec9) (w 0x48c00b827d158a 0x81400280cb002a 0x66c00180070012 0x3c0eb81c903a2)) (q (w 0x265402e40078002 0x17cc05383c5017a 0x324081800b0c1a 0x1940018113099a) (w 0x1cda004c001000e 0x1d543fd82171636 0x16640208050801f 0x7640078765002b))) (q (q (w 0x27455e819b03a2 0x19400480030a12 0x275200bc001000e 0x543d1884f04e2) (w 0x7440ec800f0412 0x142404e8abd0336 0x1c03280090006 0x2ea007c0170002)) (q (w 0x213c10a85990372 0xd401281190196 0x24007800501b6 0x400380650006) (w 0x2c4006805c8013 0x2c7420285e304ba 0x44c287800b0be6 0x2ae4266860d0042))))) (q (q (q (w 0x2410280c90206 0x400180070026 0x1cdc0d0890c8017 0x1400380650eaa) (w 0x7640cd800b040a 0x3600180090002 0x814002812303a5 0x40e4800700ca)) (q (w 0x24008800d042a 0x2aa007c00b0006 0x18bc01b40158be2 0x75414281e101f2) (w 0x14bc43d80f302ca 0x7640e881770a1e 0x4c30580210022 0x242668001000e))) (q (q (w 0xf4c33940138006 0x2400880010026 0x7e41e888ff0006 0x19426680150ce6) (w 0xc0048011000e 0x3c3a240138002 0x48c009814500b2 0x1c03287b3001a)) (w 0x66c0058205000a 0x8400081d90392 0x32c00180090022 0x30002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4058 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,Z924,Z1732,(R u120 Z2889 120)⟩,⟨Z189,(R u85 Z1106 85),(R u101 Z1901 101),Z3319⟩,⟨Z506,Z1328,(R Z2222 u111 111),Z3691⟩,⟨Z736,Z1542,(R (R Z2619 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,Z1773,(R u121 Z2934 121)⟩,⟨Z334,(R u85 Z1156 85),(R u37 Z1961 37),Z3424⟩,⟨Z530,Z1431,(R u110 (R u101 Z2307 101) 110),Z3866⟩,⟨Z780,Z1570,Z2663,Z3973⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,Z1814,(R u121 Z2982 121)⟩,⟨(R u1 Z408 1),Z1213,(R u120 (R u112 Z2045 112) 120),Z3521⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1481 85),Z2395,Z3907⟩,⟨Z809,(R u64 Z1621 64),(R u37 (R u21 Z2719 21) 37),Z4017⟩⟩,⟨⟨⟨Z163,Z4141,Z163,Z163⟩,(R u85 Z1066 85),Z1869,(R u64 Z3162 64)⟩,⟨Z473,(R u57 Z1242 57),(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z3613⟩,⟨(R Z643 u5 5),Z1518,(R (R Z2562 u58 58) u178 178),Z3930⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2797,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1751,(R u120 Z2908 120)⟩,⟨(R Z270 u5 5),(R u85 Z1112 85),(R u37 Z1911 37),Z3325⟩,⟨Z512,Z1337,(R u112 Z2254 112),Z3757⟩,⟨Z744,Z1546,Z2644,Z3956⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z988 u81 81) u91 91),Z1785,(R u121 Z2938 121)⟩,⟨(R Z349 u69 69),(R u85 Z1168 85),(R u37 Z1972 37),Z3471⟩,⟨Z539,(R (R Z1442 u91 91) u124 124),(R u112 (R u110 Z2359 110) 112),Z3892⟩,⟨Z788,Z1582,Z2677,Z3981⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,Z1039,Z1819,Z3105⟩,⟨(R u65 Z447 65),(R u120 Z1218 120),(R u120 (R u112 Z2051 112) 120),Z3545⟩,⟨Z592,Z1496,(R u112 (R u110 Z2474 110) 112),Z3916⟩,⟨(R u112 Z813 112),Z1633,(R u101 (R u85 Z2745 85) 101),Z4021⟩⟩,⟨⟨⟨Z176,Z4148,Z176,Z176⟩,Z1076,(R u37 Z1876 37),(R u110 Z3204 110)⟩,⟨Z477,Z1256,(R u110 Z2156 110),Z3641⟩,⟨Z648,Z1524,Z2579,Z3935⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R (R Z2830 u56 56) u63 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,Z1757,(R u57 Z2923 57)⟩,⟨(R Z295 u69 69),(R u21 Z1131 21),(R u101 Z1935 101),Z3372⟩,⟨Z518,Z1352,(R u112 Z2262 112),Z3773⟩,⟨Z764,Z1551,(R u60 Z2649 60),Z3964⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4091,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,Z1798,(R u121 Z2942 121)⟩,⟨(R Z376 u136 136),Z1180,(R u101 Z1996 101),Z3493⟩,⟨Z547,(R u21 Z1449 21),(R u112 (R u110 Z2367 110) 112),Z3898⟩,⟨(R Z800 u48 48),(R u127 Z1589 127),(R u120 Z2685 120),Z3990⟩⟩,⟨⟨⟨Z151,Z4118,Z151,Z151⟩,(R u21 Z1046 21),(R (R Z1843 u44 44) u164 164),(R Z3129 u63 63)⟩,⟨Z462,(R u120 Z1223 120),(R u120 (R u112 Z2057 112) 120),Z3560⟩,⟨Z611,Z1506,(R u57 Z2490 57),Z3922⟩,⟨(R u112 Z819 112),Z1638,(R Z2776 u56 56),Z4026⟩⟩,⟨⟨⟨Z181,Z4159,Z181,Z181⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z484,Z1294,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3647⟩,⟨Z683,Z1532,Z2590,Z3943⟩,⟨Z901,Z1712,(R u127 (R u120 Z2840 120) 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,Z1763,(R u121 Z2930 121)⟩,⟨Z317,(R u21 Z1142 21),(R u101 Z1941 101),Z3412⟩,⟨Z522,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3821⟩,⟨(R Z775 u111 111),Z1558,(R u60 Z2656 60),Z3968⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1015 u28 28) u148 148),Z1808,(R u121 Z2977 121)⟩,⟨Z396,Z1193,(R (R Z2032 u48 48) u56 56),Z3505⟩,⟨Z565,(R u21 Z1462 21),(R u112 (R u110 Z2371 110) 112),Z3903⟩,⟨Z804,Z1606,(R Z2697 u124 124),Z4001⟩⟩,⟨⟨⟨Z158,Z4126,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),Z1857,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z469,(R u120 Z1228 120),(R u121 Z2102 121),Z3608⟩,⟨Z615,Z1512,Z2541,Z3926⟩,⟨(R u112 Z823 112),(R Z1655 u128 128),(R u120 Z2792 120),Z4032⟩⟩,⟨⟨Z185,(R u21 Z1085 21),(R u101 Z1894 101),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z499,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2218 u111 111),Z3666⟩,⟨Z724,Z1538,Z2604,Z3947⟩,⟨Z908,Z1727,(R u127 Z2850 127),(R Z4053 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4059 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,Z1735,(R u120 Z2892 120)⟩,⟨Z190,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),Z3321⟩,⟨Z507,Z1331,(R u112 Z2250 112),Z3752⟩,⟨Z741,Z1543,(R (R Z2620 u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z1774,(R u121 Z2935 121)⟩,⟨Z335,(R u85 Z1157 85),(R u37 Z1969 37),Z3427⟩,⟨Z531,Z1432,(R u110 (R u101 Z2310 101) 110),Z3868⟩,⟨Z782,(R Z1575 u63 63),(R u60 Z2667 60),Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,Z1815,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u1 Z414 1),(R u120 Z1215 120),(R u112 Z2046 112),Z3522⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2400,Z3908⟩,⟨(R u112 Z810 112),(R u64 Z1622 64),(R u37 (R u21 Z2720 21) 37),(R Z4018 u91 91)⟩⟩,⟨⟨⟨Z172,Z4142,Z172,Z172⟩,(R u85 Z1068 85),Z1870,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z474,(R u57 Z1245 57),(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z3632⟩,⟨(R Z644 u5 5),Z1519,(R (R Z2563 u58 58) u178 178),Z3932⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2804,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),Z1752,(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z272 u5 5),Z1128,(R u37 Z1912 37),Z3327⟩,⟨Z513,Z1338,(R u112 Z2256 112),Z3765⟩,⟨(R Z745 u143 143),Z1547,Z2645,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,Z1788,(R u121 Z2939 121)⟩,⟨(R Z352 u69 69),(R u85 Z1169 85),(R u37 Z1973 37),Z3488⟩,⟨Z542,(R (R Z1444 u91 91) u124 124),(R u110 Z2361 110),Z3895⟩,⟨Z789,(R u127 Z1583 127),(R u120 Z2679 120),Z3983⟩⟩,⟨⟨⟨Z147,Z4114,Z147,Z147⟩,Z1040,Z1822,(R u57 Z3111 57)⟩,⟨Z455,Z1219,(R u112 Z2052 112),Z3547⟩,⟨Z596,Z1500,(R u112 (R u110 Z2476 110) 112),Z3918⟩,⟨Z815,Z1634,(R u101 (R u85 Z2746 85) 101),Z4022⟩⟩,⟨⟨⟨Z177,Z4149,Z177,Z177⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R Z3206 u128 128)⟩,⟨Z478,(R u121 Z1268 121),Z2167,Z3642⟩,⟨(R Z669 u69 69),Z1527,Z2583,Z3938⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R u127 (R u120 Z2837 120) 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4071,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z944,Z1758,(R u57 Z2925 57)⟩,⟨(R Z296 u69 69),(R u21 Z1133 21),(R u110 (R u101 Z1936 101) 110),Z3375⟩,⟨Z519,Z1353,Z2264,Z3774⟩,⟨Z767,Z1553,Z2650,(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1011 u28 28) u148 148),Z1799,(R u121 Z2943 121)⟩,⟨(R Z377 u136 136),Z1182,(R u101 Z2000 101),Z3495⟩,⟨Z551,(R u21 Z1452 21),(R u112 (R u110 Z2368 110) 112),Z3900⟩,⟨(R Z801 u48 48),(R u127 Z1595 127),(R u120 Z2686 120),Z3993⟩⟩,⟨⟨⟨Z155,Z4119,Z155,Z155⟩,(R u21 Z1048 21),(R (R Z1844 u44 44) u164 164),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z463,(R u120 Z1224 120),(R u121 Z2093 121),Z3598⟩,⟨Z612,Z1507,Z2511,Z3923⟩,⟨Z820,Z1640,(R Z2777 u56 56),Z4027⟩⟩,⟨⟨Z182,(R u21 Z1082 21),(R u101 Z1889 101),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z488,Z1296,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3651⟩,⟨Z688,Z1533,Z2591,Z3944⟩,⟨Z903,Z1723,(R u127 (R u120 Z2841 120) 127),(R Z4050 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4077,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z1765,(R u121 Z2931 121)⟩,⟨(R Z323 u5 5),(R u21 Z1143 21),Z1958,Z3415⟩,⟨Z524,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3823⟩,⟨Z777,Z1559,Z2657,Z3969⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1016,Z1809,(R u121 Z2979 121)⟩,⟨Z403,Z1194,(R (R Z2035 u48 48) u56 56),Z3506⟩,⟨Z566,(R u21 Z1464 21),(R u110 Z2372 110),Z3904⟩,⟨Z806,(R u64 Z1610 64),Z2700,Z4003⟩⟩,⟨⟨⟨Z159,Z4127,Z159,Z159⟩,(R u85 Z1060 85),Z1865,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z470,Z1229,(R u121 Z2106 121),Z3609⟩,⟨Z616,Z1513,Z2547,Z3927⟩,⟨Z824,(R Z1656 u128 128),(R u120 Z2793 120),(R Z4034 u91 91)⟩⟩,⟨⟨Z186,(R Z1102 u150 150),(R u101 Z1895 101),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨Z500,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2219 u111 111),Z3668⟩,⟨Z731,Z1539,(R (R Z2615 u59 59) u179 179),Z3948⟩,⟨Z920,Z1728,(R u127 Z2852 127),(R Z4054 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4060 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,Z1749,(R (R u120 Z2906 120) u128 128)⟩,⟨Z191,(R u85 Z1109 85),Z1905,Z3322⟩,⟨Z509,Z1335,Z2251,Z3754⟩,⟨Z742,Z1544,Z2641,Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,Z1775,(R u121 Z2936 121)⟩,⟨Z344,(R u85 Z1159 85),(R u37 Z1970 37),Z3445⟩,⟨Z532,Z1434,(R u112 (R u110 Z2356 110) 112),Z3871⟩,⟨Z783,(R Z1577 u63 63),(R u120 Z2674 120),Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,Z1817,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u65 Z434 65),Z1216,(R u112 Z2048 112),Z3524⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1484 85),(R (R Z2406 u48 48) u63 63),Z3911⟩,⟨Z811,(R u64 Z1626 64),(R u101 (R u85 Z2736 85) 101),Z4019⟩⟩,⟨⟨⟨Z174,Z4143,Z174,Z174⟩,(R u85 Z1073 85),(R u37 Z1873 37),(R u110 Z3192 110)⟩,⟨Z475,(R u57 Z1248 57),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3635⟩,⟨Z645,Z1520,(R (R Z2565 u58 58) u178 178),Z3933⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2806,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z1753,(R (R u120 Z2910 120) u128 128)⟩,⟨Z284,Z1129,(R u110 (R u101 Z1933 101) 110),Z3328⟩,⟨Z515,Z1339,Z2258,Z3767⟩,⟨(R Z748 u143 143),Z1548,Z2646,Z3961⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,Z990,Z1796,(R u121 Z2940 121)⟩,⟨Z370,(R u85 Z1170 85),(R u101 Z1985 101),Z3489⟩,⟨Z543,(R (R Z1445 u91 91) u124 124),(R u110 Z2365 110),Z3896⟩,⟨Z791,Z1587,(R u120 Z2680 120),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,Z1041,(R (R Z1839 u44 44) u164 164),(R u57 Z3112 57)⟩,⟨Z459,(R u120 Z1221 120),(R u120 (R u112 Z2054 112) 120),Z3553⟩,⟨Z597,Z1501,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3919⟩,⟨(R u112 Z816 112),Z1635,Z2753,Z4023⟩⟩,⟨⟨⟨Z178,Z4152,Z178,Z178⟩,(R u21 Z1078 21),(R u37 Z1880 37),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z479,(R u121 Z1271 121),Z2170,Z3644⟩,⟨(R Z670 u69 69),Z1529,Z2588,Z3940⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R u120 Z2838 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z1760,(R u57 Z2927 57)⟩,⟨Z300,(R u21 Z1140 21),(R u101 Z1937 101),Z3384⟩,⟨Z520,Z1355,(R u112 Z2267 112),Z3813⟩,⟨(R Z772 u111 111),Z1554,Z2651,Z3966⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1013 u28 28) u148 148),Z1800,(R u121 Z2944 121)⟩,⟨(R Z379 u136 136),Z1187,(R Z2009 u111 111),Z3496⟩,⟨(R Z559 u91 91),(R u21 Z1456 21),(R u112 (R u110 Z2369 110) 112),Z3901⟩,⟨(R Z802 u48 48),(R u127 Z1599 127),Z2689,Z3995⟩⟩,⟨⟨⟨Z156,Z4122,Z156,Z156⟩,(R u21 Z1050 21),Z1845,(R u121 Z3137 121)⟩,⟨Z465,(R u120 Z1226 120),(R u121 Z2096 121),Z3602⟩,⟨Z613,Z1510,(R u121 Z2516 121),(R Z3924 u91 91)⟩,⟨(R u112 Z821 112),Z1649,(R u120 Z2790 120),Z4028⟩⟩,⟨⟨Z183,(R u21 Z1083 21),(R u101 Z1890 101),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z489,Z1305,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3663⟩,⟨(R (R Z695 u46 46) u142 142),Z1536,Z2592,(R Z3945 u91 91)⟩,⟨Z904,Z1724,(R u120 Z2842 120),(R Z4051 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,Z957,Z1770,(R u121 Z2932 121)⟩,⟨(R Z326 u5 5),(R u21 Z1144 21),(R u37 Z1959 37),Z3417⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2296 37),Z3825⟩,⟨Z778,Z1561,(R u60 Z2661 60),Z3970⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z1811,(R u121 Z2980 121)⟩,⟨Z404,Z1199,(R u112 Z2042 112),Z3517⟩,⟨Z567,(R u21 Z1467 21),(R u110 Z2375 110),Z3905⟩,⟨(R u112 Z807 112),Z1614,(R u37 (R u21 Z2710 21) 37),Z4006⟩⟩,⟨⟨⟨Z160,Z4128,Z160,Z160⟩,(R u85 Z1062 85),Z1866,(R u121 Z3150 121)⟩,⟨Z471,Z1235,(R u121 Z2109 121),Z3610⟩,⟨Z617,Z1514,Z2551,Z3928⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u128 128),(R u120 Z2794 120),Z4035⟩⟩,⟨⟨Z187,(R u85 Z1103 85),(R u101 Z1896 101),Z3317⟩,⟨Z501,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2220,Z3670⟩,⟨Z734,Z1540,(R (R Z2616 u59 59) u179 179),Z3949⟩,⟨Z922,Z1729,(R u120 Z2886 120),(R Z4055 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4063 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1750,(R (R u120 Z2907 120) u128 128)⟩,⟨Z261,(R u85 Z1111 85),(R u37 Z1906 37),Z3323⟩,⟨Z510,Z1336,Z2253,Z3756⟩,⟨Z743,Z1545,Z2642,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z983 u81 81) u91 91),Z1782,(R u121 Z2937 121)⟩,⟨(R Z347 u69 69),(R u85 Z1166 85),(R u37 Z1971 37),Z3470⟩,⟨Z533,Z1437,(R u112 (R u110 Z2358 110) 112),Z3872⟩,⟨Z785,(R Z1579 u63 63),Z2676,Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z1818,(R u121 Z3039 121)⟩,⟨(R u65 Z446 65),(R u120 Z1217 120),(R u120 Z2049 120),Z3525⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1487 85),(R u112 (R u110 Z2472 110) 112),Z3913⟩,⟨(R u112 Z812 112),(R (R Z1627 u28 28) u160 160),(R u101 (R u85 Z2742 85) 101),Z4020⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1875 37),Z3193⟩,⟨Z476,(R u57 Z1251 57),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3639⟩,⟨Z647,Z1521,(R (R Z2567 u58 58) u178 178),Z3934⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),(R (R Z2827 u56 56) u63 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,Z1754,(R (R u120 Z2911 120) u128 128)⟩,⟨Z293,(R u21 Z1130 21),(R u101 Z1934 101),Z3351⟩,⟨Z516,Z1340,(R u112 Z2260 112),Z3769⟩,⟨Z756,Z1550,Z2647,Z3963⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,Z1797,(R u121 Z2941 121)⟩,⟨(R Z375 u136 136),(R u85 Z1171 85),(R u101 Z1987 101),Z3491⟩,⟨Z545,Z1447,(R u112 (R u110 Z2366 110) 112),Z3897⟩,⟨Z794,(R u127 Z1588 127),Z2683,Z3987⟩⟩,⟨⟨⟨Z150,Z4117,Z150,Z150⟩,(R u21 Z1044 21),(R (R Z1842 u44 44) u164 164),(R u57 Z3124 57)⟩,⟨Z460,Z1222,(R u112 Z2055 112),Z3559⟩,⟨Z603,Z1503,Z2488,Z3920⟩,⟨Z817,Z1637,Z2771,Z4024⟩⟩,⟨⟨⟨Z180,Z4158,Z180,Z180⟩,(R u21 Z1080 21),(R u37 Z1885 37),(R (R u127 Z3259 127) u128 128)⟩,⟨Z480,Z1288,Z2188,Z3645⟩,⟨Z677,Z1530,Z2589,Z3941⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R u120 Z2839 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4073,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,Z1761,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z308,(R u21 Z1141 21),(R u110 (R u101 Z1939 101) 110),Z3385⟩,⟨Z521,Z1358,(R Z2273 u124 124),Z3817⟩,⟨(R Z773 u111 111),Z1556,(R u60 Z2655 60),Z3967⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1014 u28 28) u148 148),Z1801,(R u121 Z2945 121)⟩,⟨Z385,Z1188,Z2011,Z3500⟩,⟨(R Z564 u91 91),(R u21 Z1461 21),(R u112 (R u110 Z2370 110) 112),(R Z3902 u91 91)⟩,⟨(R Z803 u48 48),(R Z1600 u91 91),(R u120 Z2692 120),Z3997⟩⟩,⟨⟨⟨Z157,Z4125,Z157,Z157⟩,(R u21 Z1057 21),Z1853,(R u121 Z3138 121)⟩,⟨Z466,(R u120 Z1227 120),(R u121 Z2100 121),Z3603⟩,⟨Z614,Z1511,(R Z2537 u81 81),Z3925⟩,⟨(R u112 Z822 112),(R Z1654 u128 128),(R u120 Z2791 120),Z4029⟩⟩,⟨⟨Z184,(R u21 Z1084 21),(R u101 Z1892 101),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z495,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2217 u111 111),Z3665⟩,⟨Z718,Z1537,Z2593,Z3946⟩,⟨Z906,Z1726,(R u127 Z2849 127),(R Z4052 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,Z1771,(R u121 Z2933 121)⟩,⟨Z331,(R Z1154 u151 151),(R u37 Z1960 37),Z3418⟩,⟨Z529,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2299 u41 41) u46 46) u173 173),Z3854⟩,⟨Z779,Z1565,(R u60 Z2662 60),Z3971⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,Z1813,(R u121 Z2981 121)⟩,⟨Z405,(R Z1206 u56 56),(R u120 Z2043 120),Z3519⟩,⟨(R (R Z587 u44 44) u140 140),(R u85 Z1475 85),(R u110 Z2380 110),Z3906⟩,⟨Z808,(R u64 Z1615 64),(R u37 (R u21 Z2716 21) 37),Z4013⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,(R u85 Z1064 85),Z1867,Z3158⟩,⟨Z472,(R u57 Z1239 57),Z2117,Z3612⟩,⟨Z621,Z1517,Z2560,Z3929⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u128 128),(R u120 Z2795 120),Z4036⟩⟩,⟨⟨Z188,(R u85 Z1104 85),(R u101 Z1898 101),Z3318⟩,⟨Z505,Z1325,(R Z2221 u111 111),Z3690⟩,⟨Z735,Z1541,(R (R Z2618 u59 59) u179 179),Z3950⟩,⟨Z923,Z1730,(R u120 Z2888 120),(R Z4057 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
