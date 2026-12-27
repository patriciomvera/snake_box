import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 1044949476249731208) (lf 1941739)) (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 5436416017) (lf 2023603)) (node (node (lf 117110136283283) (lf 15772418144) (lf 117110136283283) (lf 117110136283283)) (lf 12215287976) (lf 6376087635) (lf 1153060609606975724)) (node (lf 87971467526284) (lf 46734143692805) (lf 53332622835744) (lf 3277107))) (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030841352) (lf 1925327) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 401453) (lf 5704933395) (lf 7852564533)) (node (node (lf 3691175943) (lf 139654889193596) (lf 3691175943) (lf 3691175943)) (lf 434205) (lf 53332555767885) (lf 9445881521099734106302)) (node (lf 53328528777233) (lf 125908377182341) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 15906480269) (lf 1144045712696983758)) (node (node (lf 2951695242168969035784) (lf 1925315) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3959840787) (lf 522464291522641940) (lf 7986798679)) (node (lf 1319061) (lf 8523341879) (lf 6510338139) (lf 3326211)) (node (lf 29140078370853) (lf 118211393167559) (lf 9003074085041038983332) (lf 3318163))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 14966972615) (lf 974899)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 1098977826827436180) (lf 531476438915268630) (lf 17114833147)) (node (lf 1946378261) (lf 516129) (lf 140202833862875) (lf 3195173)) (node (lf 6641602578041397330052) (lf 44535120453641) (lf 8781695141208057757862) (lf 3277179)))) (node (node (node (node (lf 548871) (lf 139647641436176) (lf 548871) (lf 548871)) (lf 127005875298439) (lf 647235) (lf 1941613)) (node (node (lf 13490004101) (lf 139650057355316) (lf 13490004101) (lf 13490004101)) (lf 16040583343) (lf 114912858284177) (lf 1859795)) (node (node (lf 12147925125) (lf 15301697636) (lf 12147925125) (lf 12147925125)) (lf 1007675) (lf 14967070931) (lf 140754468897004)) (node (lf 6375858199) (lf 97926090784102505085681668) (lf 140752589668560) (lf 3309885))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 11342749833) (lf 1679437) (lf 1957999)) (node (node (lf 3154255887) (lf 14228676692) (lf 3154255887) (lf 3154255887)) (lf 401425) (lf 14698586323) (lf 16980549813)) (node (lf 12282159251) (lf 1024029) (lf 53332555702301) (lf 9408965512754617893054)) (node (lf 15100813469) (lf 8412670172895966150788) (lf 522476937181675556) (lf 3260747))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 6376005711) (lf 7449976913)) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 117112082825364) (lf 17114783959)) (node (lf 1269787) (lf 4228341815) (lf 69825498701903) (lf 3227913)) (node (lf 55528088969221) (lf 118210990497927) (lf 531485236082262086) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 14966972559) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 531458844581576742) (lf 122609976533143) (lf 17114816699)) (node (lf 51129505521685) (lf 565315) (lf 140202699612375) (lf 3326245)) (node (lf 25841275035655) (lf 43985364631560) (lf 128108608659657) (lf 9663963152)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 876635) (lf 8389501005)) (node (node (lf 13490266249) (lf 116560447045686) (lf 13490266249) (lf 13490266249)) (lf 3288719401) (lf 123709085556881) (lf 2007157)) (node (node (lf 117108525670533) (lf 15435915366) (lf 117108525670533) (lf 117108525670533)) (lf 16845856923) (lf 16846119067) (lf 572024230805094462)) (node (lf 423372451980951566) (lf 125907840344261) (lf 1153045214564843680) (lf 3227973))) (node (node (node (lf 9463472261) (lf 12080021539) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 6241755205) (lf 8523735119)) (node (node (lf 113811198713999) (lf 15033983072) (lf 113811198713999) (lf 113811198713999)) (lf 97318457376912) (lf 14698569875) (lf 2023543)) (node (lf 14429905047) (lf 8388976669) (lf 68725718556701) (lf 17249042656)) (node (lf 319523) (lf 56630687899719) (lf 130307766132901) (lf 3211601))) (node (node (node (lf 4764917767) (lf 16912769148) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 5302181903) (lf 7382859824)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 3557187621) (lf 134154714382484) (lf 16577650871)) (node (lf 120409073885339) (lf 69823216672815) (lf 6376087639) (lf 3178773)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 135805726957799) (lf 3342701))) (node (node (node (lf 40134925950981) (lf 100067638165556) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 5436465225) (lf 2023669)) (node (node (lf 46731190509573) (lf 126458199326806) (lf 46731190509573) (lf 46731190509573)) (lf 12819292339) (lf 1108003719927611542) (lf 8389615725)) (node (lf 6241361941) (lf 1614019) (lf 1843297) (lf 3309863)) (node (lf 56627600613383) (lf 110514274869385) (lf 128108541542568) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 1794253) (lf 68726792429613)) (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 401455) (lf 1008921229322190992) (lf 958517)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 3959857181) (lf 53332555816989) (lf 141304358887647)) (node (lf 270353) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3162439))) (node (node (node (lf 11074117765) (lf 548899) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 15906513101) (lf 110621361574202983892762670)) (node (node (lf 44533509398543) (lf 15436636262) (lf 44533509398543) (lf 44533509398543)) (lf 3959857203) (lf 51132995624981) (lf 974903)) (node (lf 10134659209) (lf 516155) (lf 105181121517887267174711324) (lf 3227907)) (node (lf 1368227) (lf 56630687883271) (lf 9003074085041039229092) (lf 3277149))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 4058707078566841466894) (lf 958563)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 522446697188851732) (lf 531476438915366982) (lf 8389615675)) (node (lf 119859250954395) (lf 140200551833775) (lf 8523604055) (lf 3326229)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 127008828350631) (lf 3342703))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 5436448841) (lf 2007219)) (node (node (lf 10537312403) (lf 139652339056726) (lf 10537312403) (lf 10537312403)) (lf 9076653868811560468630) (lf 6376104027) (lf 563017031416119388)) (node (lf 720662262378037388) (lf 1613893) (lf 53332555735073) (lf 3244331)) (node (lf 88859811084653856798556166) (lf 1044949476249747652) (lf 893035) (lf 116557896908816))))) (node (node (node (node (node (lf 155653) (lf 9664552976) (lf 155653) (lf 155653)) (lf 100617059360903) (lf 647245) (lf 1958123)) (node (node (lf 92918464454789) (lf 12080472116) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 6510223377) (lf 2056419)) (node (node (lf 10537312389) (lf 138553498501216) (lf 10537312389) (lf 10537312389)) (lf 1531963) (lf 8255168603) (lf 140754468946164)) (node (lf 4228128791) (lf 55530236715013) (lf 53332488618016) (lf 3309875))) (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 26391030824968) (lf 1794243) (lf 139104127393965)) (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 6107619411) (lf 7852433461)) (node (lf 5838659591) (lf 1024053) (lf 68725987057749) (lf 9445881521099733975230)) (node (lf 6509830173) (lf 8412670172896167502018) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 1062963875027648652) (lf 1076488969238724782)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 522468140014665748) (lf 7986798647)) (node (lf 1220745) (lf 516143) (lf 53332690001999) (lf 3350935)) (node (lf 55528357437477) (lf 127007486189767) (lf 1892455) (lf 3162467))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 16040714439) (lf 1007715)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 4353854987594686316566) (lf 16980599003)) (node (lf 51129237069845) (lf 401441) (lf 123710025162959) (lf 3227941)) (node (lf 8412490009117514285188) (lf 44535120437257) (lf 9076843046387410583718) (lf 3309947)))) (node (node (node (node (lf 548883) (lf 10469269532) (lf 548883) (lf 548883)) (lf 6715398561535624495238) (lf 745551) (lf 8389501029)) (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 123709085573265) (lf 1859763)) (node (node (lf 14295408773) (lf 15772450916) (lf 14295408773) (lf 14295408773)) (lf 8254906427) (lf 16846151899) (lf 2089087)) (node (lf 279240770828025870) (lf 97926681079912863791333380) (lf 123709957996704) (lf 3326269))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 15637749925) (lf 5436448837) (lf 8523735143)) (node (node (lf 9961593105863934074886) (lf 14362001475) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 14295916691) (lf 16443547861)) (node (lf 14429642899) (lf 3557138461) (lf 68725987057693) (lf 141304359002337)) (node (lf 123705863938193) (lf 1630279) (lf 522473088689405988) (lf 3293515))) (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 7449747535) (lf 7449747505)) (node (node (lf 7674638256168252850312) (lf 116561655005256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 134154714497172) (lf 17114783927)) (node (lf 1946378259) (lf 69823216705591) (lf 6510338127) (lf 3326217)) (node (lf 55528894341157) (lf 127007083520135) (lf 531485236082262054) (lf 3178861))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 16040714383) (lf 811059)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 531458844581576726) (lf 1108007568553951430) (lf 16846119099)) (node (lf 6241394717) (lf 581699) (lf 140202699579599) (lf 3162407)) (node (lf 56628003282983) (lf 43985364615176) (lf 128108608659625) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 12175328519692063703106) (lf 8389500973)) (node (node (lf 7379454313395251101828) (lf 117659958689846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941189333009) (lf 123709085524113) (lf 1024117)) (node (node (lf 117110136348821) (lf 15772467302) (lf 117110136348821) (lf 117110136348821)) (lf 483381) (lf 1126021967331868826) (lf 572024230804963390)) (node (lf 1318945) (lf 112713432342661) (lf 140752589553824) (lf 3260741))) (node (node (node (lf 11074084997) (lf 12080930868) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 7315497029) (lf 8523735087)) (node (node (lf 113261375783055) (lf 15301640259) (lf 113261375783055) (lf 113261375783055)) (lf 97318323159184) (lf 8043744303020015894674) (lf 1040503)) (node (lf 118209782145171) (lf 11658900732827557789724) (lf 68725718491165) (lf 3162371)) (node (lf 417827) (lf 47833655336967) (lf 134705812644037) (lf 3244369))) (node (node (node (lf 4765048839) (lf 17046986878) (lf 4765048839) (lf 4765048839)) (lf 401453) (lf 7449862223) (lf 7382630448)) (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 3557187605) (lf 1761367) (lf 2056315)) (node (lf 120409073868947) (lf 8523341879) (lf 8523604059) (lf 3227925)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 131407277777095) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 12080144436) (lf 40134926016521) (lf 40134926016521)) (lf 3154436111) (lf 6510223439) (lf 2056437)) (node (node (lf 46732801187861) (lf 14362173526) (lf 46732801187861) (lf 46732801187861)) (lf 12819292327) (lf 1108007568553853078) (lf 8389615709)) (node (lf 88521223397525) (lf 1630403) (lf 53332690051153) (lf 3326247)) (node (lf 56628540203047) (lf 114912455614601) (lf 128108541313192) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 1925325) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 12214689846) (lf 112710479126669) (lf 112710479126669)) (lf 3288703017) (lf 1728595) (lf 8389566565)) (node (node (lf 3691175955) (lf 16913358972) (lf 3691175955) (lf 3691175955)) (lf 8389091381) (lf 68725718605909) (lf 141304358756543)) (node (lf 6509830161) (lf 125908377247941) (lf 15504023779) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 14027432077) (lf 140203773452495)) (node (node (lf 26940249612297) (lf 876611) (lf 26940249612297) (lf 26940249612297)) (lf 3557187603) (lf 51132995510293) (lf 8523800679)) (node (lf 1237141) (lf 8523341883) (lf 1826911) (lf 3252619)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 8707908163813707907236) (lf 3293533))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 892973) (lf 14027448519) (lf 958515)) (node (node (lf 10403094675) (lf 139651399532616) (lf 10403094675) (lf 10403094675)) (lf 12148170917) (lf 423386199232135190) (lf 8523833435)) (node (lf 981886983818403986) (lf 105015844192430) (lf 8523604047) (lf 3293467)) (node (lf 125906229502117) (lf 1646665) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 117659824472116) (lf 110510650499207) (lf 110510650499207)) (lf 4058562945784431820814) (lf 6510223437) (lf 2056439)) (node (node (lf 12147925139) (lf 125359358771296) (lf 12147925139) (lf 12147925139)) (lf 1499317) (lf 6241869907) (lf 141304224768237)) (node (lf 87971467575444) (lf 46734412161093) (lf 53332622934096) (lf 3260715)) (node (lf 88859811120685952352403462) (lf 936859236700815496) (lf 909419) (lf 117657408552976))))) (node (node (node (node (node (lf 548869) (lf 15771762704) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 630851) (lf 1925347)) (node (node (lf 110510650499205) (lf 15772057652) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 101553310987325458780586000) (lf 2056403)) (node (node (lf 12147990677) (lf 139653010145376) (lf 12147990677) (lf 12147990677)) (lf 516155) (lf 6376087579) (lf 140754468946156)) (node (lf 6375612439) (lf 55531042086981) (lf 141302345490641) (lf 3195197))) (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 15637749927) (lf 1925339) (lf 1067481769849749676)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (lf 401449) (lf 5839151123) (lf 16980549861)) (node (lf 5838921751) (lf 368669) (lf 53332555767837) (lf 9445881521099197104318)) (node (lf 6509830161) (lf 7822338331541218279556) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1695823) (lf 1144045712696787118)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 117112149942421) (lf 7986667575)) (node (lf 1319049) (lf 8523341871) (lf 69825498701911) (lf 3178761)) (node (lf 29139809902597) (lf 113812943986823) (lf 56631493189671) (lf 3228003))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 13893165199) (lf 1007699)) (node (node (lf 12013756563) (lf 14227955796) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 122609976631495) (lf 16980598971)) (node (lf 6241361947) (lf 4161142816) (lf 140202833862871) (lf 3260709)) (node (lf 1368103) (lf 43985364631620) (lf 9076870068535266164902) (lf 3342715)))) (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707362447522) (lf 876623) (lf 7315693645)) (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (lf 8781505959783715618958) (lf 123709085556937) (lf 1728691)) (node (node (lf 14295670933) (lf 138553766936676) (lf 14295670933) (lf 14295670933)) (lf 12819325083) (lf 14967070875) (lf 69826438225983)) (node (lf 423372451980984342) (lf 97926681115943859833552900) (lf 140752589668512) (lf 3350935))) (node (node (node (lf 4630683653) (lf 11274616867) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 6241787981) (lf 7449927759)) (node (node (lf 96216999387271) (lf 14362894422) (lf 96216999387271) (lf 96216999387271)) (lf 97318390276241) (lf 14698602707) (lf 16443547829)) (node (lf 12282159239) (lf 8389042221) (lf 68725718556749) (lf 17249059068)) (node (lf 15100813457) (lf 47834058006599) (lf 522476937181429796) (lf 3342667))) (node (node (node (lf 1543626759) (lf 1335403) (lf 1543626759) (lf 1543626759)) (lf 1053944579064430754) (lf 6375989319) (lf 7315529777)) (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 1098995421161226388) (lf 16577781975)) (node (lf 10404369013426366930962) (lf 8523341883) (lf 8523620447) (lf 3211535)) (node (lf 55528894275589) (lf 127008023109831) (lf 531481387455791142) (lf 3260781))) (node (node (node (lf 22541129293831) (lf 138549740404776) (lf 22541129293831) (lf 22541129293831)) (lf 3288719375) (lf 1712209) (lf 679987)) (node (node (lf 46731190509587) (lf 123159664394326) (lf 46731190509587) (lf 46731190509587)) (lf 531454995955236886) (lf 999917328870719638) (lf 2072701)) (node (lf 1946329101) (lf 680003) (lf 1008928926708973774) (lf 3211559)) (node (lf 30239321546759) (lf 114912455614661) (lf 128108608430249) (lf 92368640737296)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 1695949) (lf 7315497005)) (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (lf 3288719401) (lf 1008921229322191048) (lf 958565)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 483357) (lf 53332555817045) (lf 572024230268092478)) (node (lf 270365) (lf 125908377215173) (lf 1859683) (lf 3293509))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (lf 876591) (lf 7315628109) (lf 69826438291535)) (node (node (lf 113261375774854) (lf 15302418532) (lf 113261375774854) (lf 113261375774854)) (lf 1466419) (lf 1744981) (lf 974951)) (node (lf 118209782145159) (lf 1564735) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 811043) (lf 56629748359175) (lf 130307497435301) (lf 3178845))) (node (node (node (lf 9597689991) (lf 98967321215016) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 6375989263) (lf 7248412720)) (node (node (lf 3422740499) (lf 13422649416) (lf 3422740499) (lf 3422740499)) (lf 29140480991253) (lf 52232641470487) (lf 8523849851)) (node (lf 102265051635858) (lf 8523341871) (lf 69825364418639) (lf 3277077)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 53331750412305) (lf 2007267)) (node (node (lf 46732801122309) (lf 15772336214) (lf 46732801122309) (lf 46732801122309)) (lf 100617327796375) (lf 9076798001593970114710) (lf 68727329366109)) (node (lf 88521223397517) (lf 1728707) (lf 53332690051105) (lf 3162411)) (node (lf 56628540137479) (lf 128106595147913) (lf 128108407095464) (lf 13087408144)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 26391030841380) (lf 1695939) (lf 139104127590605)) (node (node (lf 112710479093893) (lf 15772074038) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 5839167571) (lf 8389566549)) (node (node (lf 5838659603) (lf 17046683755) (lf 5838659603) (lf 5838659603)) (lf 8389091357) (lf 51133398294557) (lf 140203773386943)) (node (lf 794657) (lf 117111747289221) (lf 1876069) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1597603) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 15906480325) (lf 140203773452463)) (node (node (lf 44532435656713) (lf 1925187) (lf 44532435656713) (lf 44532435656713)) (lf 3959873587) (lf 522468140014780484) (lf 8523800663)) (node (lf 1319063) (lf 4228309039) (lf 53332690034775) (lf 3260675)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 9003056068993060733092) (lf 3342685))) (node (node (node (lf 10134610055) (lf 109962437656616) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 14966989007) (lf 1007735)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 12148056213) (lf 531476438915366934) (lf 8523833403)) (node (lf 119859250946194) (lf 139650796044462) (lf 105785658228184424664186958) (lf 3326235)) (node (lf 125905692565637) (lf 44535120453701) (lf 9076870068535266394310) (lf 3187075))) (node (node (node (lf 11342520455) (lf 123157382692916) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 6510223433) (lf 2023651)) (node (node (lf 14295408787) (lf 126458870415456) (lf 14295408787) (lf 14295408787)) (lf 1499305) (lf 8255152219) (lf 141304224719085)) (node (lf 87971467575436) (lf 55530505183301) (lf 436900847076114464) (lf 3309867)) (node (lf 127005338443943) (lf 1044945627757707400) (lf 876643) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 876621) (lf 2056427)) (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 12819226767) (lf 123709085573321) (lf 2056371)) (node (node (lf 14295474325) (lf 126459138850916) (lf 14295474325) (lf 14295474325)) (lf 483379) (lf 4501428942933745877018) (lf 139105000128748)) (node (lf 4228079639) (lf 55531042021381) (lf 141302345490593) (lf 3277117))) (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 11879653541) (lf 1053962173398220994) (lf 1135037413930401964)) (node (node (lf 1140973575) (lf 14227767363) (lf 1140973575) (lf 1140973575)) (lf 3288670225) (lf 14430150867) (lf 16980549845)) (node (lf 47832446984199) (lf 1024045) (lf 68725987057741) (lf 9445881518900173848766)) (node (lf 10805813393) (lf 8412634141899923931268) (lf 522476937181675588) (lf 3244363))) (node (node (node (lf 1543577607) (lf 15033720928) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 7674638247921714299016) (lf 17046683715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 134154714497220) (lf 17114783975)) (node (lf 87970997764232) (lf 1040447) (lf 6510338135) (lf 3211529)) (node (lf 55528894308389) (lf 127008023060679) (lf 61029808136231) (lf 3309923))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 16040845519) (lf 1007667)) (node (node (lf 14161240211) (lf 15772319828) (lf 14161240211) (lf 14161240211)) (lf 279253416822489110) (lf 122609976631447) (lf 17114816731)) (node (lf 2214830101) (lf 1597507) (lf 140202833862863) (lf 3309861)) (node (lf 30239724216359) (lf 40136872591368) (lf 9076870067985174806694) (lf 85771570872336)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 745539) (lf 7315693613)) (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 114912724066449) (lf 9224480056518695862450)) (node (node (lf 99516339626117) (lf 139653278580836) (lf 99516339626117) (lf 99516339626117)) (lf 12550824091) (lf 14698569883) (lf 572024230805094494)) (node (lf 423372451980984334) (lf 117111747322053) (lf 1153045214564843680) (lf 3178821))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 7315529805) (lf 7449927727)) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 97318457409704) (lf 14430134419) (lf 16443416757)) (node (lf 14429642887) (lf 8389042205) (lf 51132995575837) (lf 17249059040)) (node (lf 303139) (lf 56630151028807) (lf 130307766132933) (lf 3178833))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 7449731143) (lf 7382859856)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 1098995421161226388) (lf 16577781943)) (node (lf 120407060603027) (lf 4228309039) (lf 69825364451415) (lf 3293455)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 531485236082032678) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 139649252048936) (lf 40134925950983) (lf 40134925950983)) (lf 7449485359) (lf 53331750412361) (lf 4501537042519412064306)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 531458844581478422) (lf 1108007568553951382) (lf 68727732019293)) (node (lf 51129237020685) (lf 811075) (lf 1144037465621479630) (lf 3227943)) (node (lf 56628540153895) (lf 128106595147973) (lf 128108474212521) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 1679555) (lf 68726792429645)) (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 3288719377) (lf 941365585509941392) (lf 958549)) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1024059) (lf 68725987057755) (lf 572022031244836926)) (node (lf 6509830173) (lf 117111478853765) (lf 6913040483) (lf 3342661))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (lf 876603) (lf 14027432133) (lf 69826438291503)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 51132995625029) (lf 974935)) (node (lf 963870385950048390) (lf 4228341815) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 1351843) (lf 56630687948871) (lf 9003074085041039229124) (lf 3195229))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 368677) (lf 7449731087) (lf 1007733)) (node (node (lf 3025491222364862709779) (lf 15772221512) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557072917) (lf 52232641372183) (lf 8389615707)) (node (lf 119857237680274) (lf 140200551866551) (lf 6376054863) (lf 3293461)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 128108608413863) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 109963242962996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243471) (lf 53331750395977) (lf 2007251)) (node (node (lf 10182836931262867980292) (lf 138552827412566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 105015642742935) (lf 1794139) (lf 8389501021)) (node (lf 86322065875085) (lf 1859779) (lf 53332689952801) (lf 3195179)) (node (lf 88858040197222780681601030) (lf 114912455598217) (lf 1925227) (lf 109960827043856)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 22542538801160) (lf 1794255) (lf 139104127590573)) (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 3288703017) (lf 6107603027) (lf 7852564565)) (node (node (lf 47832446984211) (lf 17047576702) (lf 47832446984211) (lf 47832446984211)) (lf 434221) (lf 68725718605853) (lf 9445881521099734106334)) (node (lf 2214830097) (lf 125907840311429) (lf 59930162520133) (lf 3293511))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 13758931085) (lf 131407143362735)) (node (node (lf 2951695242168969052172) (lf 1597547) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3691405331) (lf 522468140014780436) (lf 8523800631)) (node (lf 1237129) (lf 516151) (lf 69825498701915) (lf 3293443)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 9003074083391570215076) (lf 3211615))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 16040730831) (lf 974931)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 531472590289027094) (lf 114248139091603012690067514)) (node (lf 1286173) (lf 516145) (lf 123710025195735) (lf 3178789)) (node (lf 125906229436549) (lf 40136939708425) (lf 9076870068535266394278) (lf 3219847))) (node (node (node (lf 13490004103) (lf 125356405981236) (lf 13490004103) (lf 13490004103)) (lf 11879702671) (lf 53331750363153) (lf 2023635)) (node (node (lf 117108525670547) (lf 15033262176) (lf 117108525670547) (lf 117108525670547)) (lf 1482921) (lf 6241869851) (lf 1153060609606975724)) (node (lf 86321998758028) (lf 55531042054213) (lf 53332622934048) (lf 3326251)) (node (lf 127005875314855) (lf 1044949476249747592) (lf 1007723) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136236fc5ff0dbd 0x150c26c49238762 0x139c2b64925876e 0x139e346850905f2) (w 0xd4c493c6d50e25 0x127426e49298d7e 0x40c08281e09257 0x1be433284bc925b)) (q (w 0x197c3328712925f 0x24ce122815c9263 0x136e270865f09b5 0x1c12270c43f0141) (w 0x13aa382c7090ce6 0xbb2384c6c90ad6 0x136a49ac5cd0cd6 0x153449449378762))) (q (q (w 0x16ec33a85c09273 0x1a0434585de8b77 0x24ee31587108b83 0x24f633f86850e3d) (w 0x5ce0b980db02a9 0x1c4c49fc66705d5 0x198433684dc9283 0x134433b84c89287)) (q (w 0x134634284ca8993 0x4944a2c2b705d5 0x1a9c37086fe928f 0x252e24e84be9293) (w 0x137a4a6c6c909dd 0x19fc279494f824a 0x158c1e084ed89da 0xa04179821089e7)))) (q (q (q (w 0x25462cb85c88423 0x1f324a9c10d0995 0x1b8438147cd8faa 0x255e1e4806892ab) (w 0x16da4acc6690b55 0xf1c2f1495b8bde 0x257e1e384f092bb 0xb624b0c6d50e1d)) (q (w 0x19943874963856e 0x130a4b3c4d912cb 0x25a629284c38d2e 0x13024b5c38f098d) (w 0x1abc4a9496d8d2e 0x25be1e484ec92a7 0x25ba4b8c3410e25 0x1cac4aa49738aca))) (q (q (w 0x25de359871092eb 0x25e6408810d1035 0x944b1c69912c5 0x9cc174497b804e) (w 0xe3c264427784ee 0x25fe304870692fb 0x23aa4c0c6a710f1 0x26024c1c889021a)) (q (w 0x1acc38949818d52 0x1df43e087aa930b 0x13c24c3c2390826 0x115c4b349898936) (w 0xf24010445788a2 0x8e43a1877e92cf 0x262e25384ca8eff 0x1c0a4c6c49d0981))))) (q (q (q (q (w 0x41c43c498f8d52 0x132a4bcc979020a 0xbf443849918d4e 0xbec42b499390aa) (w 0x264e4c982ff132b 0x265e40782fd1025 0x26661fe843707fd 0x226a4cdc53b0b01)) (q (w 0x13224cec86905fa 0x9324cfc38f01fe 0x266c27749a186ae 0x259e1b989669337) (w 0x1c0a4d1c5970b55 0x182438249a58b0e 0x263634b898c934f 0x51a4b7c55f12dd))) (q (q (w 0x1b6c38949a98352 0x26b637185129357 0x8e24d7c66d0981 0x1a9c4ba477d8efa) (w 0x26ce31587169363 0x26d6258814f0a25 0x165c4dbc62b0b91 0x26ee49884dc9373)) (q (w 0x26f61e683c31199 0x13324dfc08d028d 0xd0417449c18742 0xe542de49c38d7e) (w 0x271e0ae817a938b 0xd924e4c1bf0439 0x27360ce89cb868e 0x1ce24e7c6e10e3d)))) (q (q (q (w 0x343bc89d18fb6 0x16f4131862693a7 0x27443d349d58b6e 0x27524e8c413001a) (w 0x1f6c3d349d78742 0x1af42a284d893b3 0x277630e85b693b7 0xba24efc61d0b71)) (q (w 0x278e35f89e1856e 0x1d024f2c54d0b01 0xb1c07447418e86 0x279e373868e8e87) (w 0x12f44f4c6690b4d 0x27b6164868e93d7 0x872375c4ad0dd6 0x1b5437c49ef838e))) (q (q (w 0x278e1a089e293e3 0x12fa4f9c6e30d1d 0x27d6351852501e6 0x225a4fbc1c70b55) (w 0x1b144a349f98c16 0x27ee1528364928f 0x16024fec6e90499 0xdfc25e49ff8906)) (q (w 0x1cec39c800c9403 0x21dc1bf887e8e73 0x225c1bf888e8e77 0x281621986f89407) (w 0xfa20fec1fd0499 0x274c11c4a0788fa 0x282623e83e493a7 0xba23bcc7790471)))))) (q (q (q (q (q (w 0xcd43944a0b8cd6 0x283e33185a6941b 0xf923d3c7a70825 0x1a1c1704a1186fe) (w 0x285615289ee9427 0x2042166c0e50599 0x25c0c04a178a4a 0x286e30f85b89433)) (q (w 0x1c4a50ec3790981 0x148425e4a1f8cce 0x1cd4399800c9443 0x1cd629284be8e67) (w 0x14942bf4a239052 0x289e08c84da944b 0xbba4fec60713f9 0x1c82514c6c5067e))) (q (q (w 0x19841734a2b8dc2 0x149440942e785de 0x28b61d085bc85df 0x1be2517c66d09bd) (w 0x2532518c69b0c16 0xe842644a338a76 0x21842a2886e946b 0x12ac165868e946f)) (q (w 0x32c04d84949473 0x31251dc1a70186 0x1afc4b84a3d8102 0x28fe36284de92e3) (w 0x15fa520c33f13c1 0x129c2774a43832e 0x291e04b8a3c948b 0x1ba410583570e51)))) (q (q (q (w 0x162a524c1b9048a 0x18243284a4b88b6 0x293e30485b8949b 0x29462ac83470e25) (w 0x294e16c866b0b51 0x172252ac2830169 0x1c3a52bc4df0cd2 0x14c425f4a598c56)) (q (w 0x297631e824c94b7 0x13aa52fc56309d5 0x13c2530c4ad0abe 0x298e3688133095e) (w 0x1302532c3790b7d 0x165c2e54a678d3e 0x29ae231864494d3 0x29b631a8637130d))) (q (q (w 0x177a537c6690b99 0x15644944a718b36 0x29d633185c894e7 0x179a53bc48d0b25) (w 0x16b253cc6290756 0x12041f54a7b8c16 0x173253fc07314fb 0x137a540c5970762)) (q (w 0x18a43874a6f94de 0x2a1635989269507 0xde42d54a878ab2 0x2a2e31485dc9513) (w 0x14c424e8693097d 0xbdc031820a951b 0x1c0448d42f78502 0x26ce35989b28e03))))) (q (q (q (q (w 0x178a547c3b109bd 0x1a5c52d4a9180b6 0x24ae35b892a94b7 0x179a549c10d0999) (w 0x179c2f94a958b36 0x2a662ac892a952f 0x2a4a54dc6cd0bcd 0x164a54ec6af094e)) (q (w 0x1d040064a9f8872 0x2a862af84ec8e83 0x16fa551c56509d9 0x1cc1f5425f84be) (w 0x2a9e2408654954b 0x4640988a9911e9 0x2aae15388089553 0x2682556c6bd14a1))) (q (q (w 0x18a439049a186b2 0xf2c1ff4aaf866a 0x2ace2b2894c9563 0x1ca255ac62b0ca1) (w 0x2ae619a8ab78c52 0x173255dc0390301 0x1b4c3834abd8b2e 0x1af436a8a50957f)) (q (w 0x2a063608a8094a3 0x163206fc0df0d1d 0xeac5454ac18a76 0x2b0e01a84cc9517) (w 0x227c562c3291025 0x104c4ec8790958f 0x49444f49d98716 0x2b2e34185be9593)))) (q (q (q (w 0x1c96392867b0e4d 0x1c9e46c837f1219 0x2b3601c826103c5 0x2952270c03b09c1) (w 0x6e417b405f80be 0x29560db8acc85ef 0x191a106c1b90419 0x180c32046478c06)) (q (w 0xf661b983d88c83 0xf5a321c6030c85 0xdcc1ea43d786e6 0xe8e1b883a287ab) (w 0xea2259c3750965 0xdc41d243a986e2 0xe9e1b883a6874b 0x83a105c1b90415))) (q (q (w 0x180c322420f8372 0x189630086248c8b 0x78a313c6010c4d 0x6dc0f041e3836e) (w 0x8460dc821083c3 0x29aa166c30f0599 0x17e430d4a6b8c06 0x7de0d881f68c37)) (q (w 0x7e20fdc1b103f5 0x6cc16141f98362 0x24b60db892c8587 0xe2a1c6c3690719) (w 0xdac1dd438b86d2 0xefe1b583be8777 0x73a1dec36b0779 0xda41c441cf835e))))))) (q (q (q (q (q (q (w 0x18e62fd86388713 0x7422ccc5fd0b31 0x6bc0e941d1835e 0x277e35289de83a7) (w 0x286a4e2c6ab1389 0x69c5234a1b8d4a 0x28b63558a2c948f 0x248a549c6af1525)) (q (w 0x1aec49d49238d82 0x249636089249277 0x28a2566c6a113ed 0x19fc2734a29824a) (w 0x115e2aa845689cf 0x290a4ebc6ab13ad 0x17ec5364a438a56 0x2a3e3608a8e94db))) (q (q (w 0x3239fc73f0019 0x1cf400647378e6e 0x1cf63ba8238801b 0x8e23bac7770471) (w 0x1e0416142398ef6 0xb0e3c182c28eef 0x104a3bdc7a30825 0x1ea420947818f4a)) (q (w 0x1e8e3d584128f07 0x1662209c7ad0825 0x1f242cc47a58f8a 0x1eae3e385988f53) (w 0x1b7a2ccc7c30b31 0x1f9436f47ad8fc2 0x1b7e3f186de8f87 0x1e623b5c7dd0ed5)))) (q (q (q (w 0x1f7439e47998fba 0x1dee3ee877a8e7b 0x1d822ccc7dd0b31 0x1f7c3c247618fbe) (w 0x1ede3ef87b68f0b 0x1dd239bc7df0e6d 0x1f7c3c047758fbe 0x1d263ed87488f03)) (q (w 0x1d8a3a9c7db0ea5 0x1f6c3b747638fb6 0x1e463ed87908edf 0x1e923cec7db0f39) (w 0x1f543b247a58fb6 0x1e4e3ea87928ecb 0x8e2006c7d50019 0x1f543c142398faa))) (q (q (w 0x1d3e3e0874e8f07 0x1d6a3abc7c10ead 0x1f043ca475b8f82 0x1e7e3e0879e8f2b) (w 0x1cfa3ddc7c10f75 0x1f043d1473f8f82 0x1da63c687688f47 0x1dca3aec78d0eb9)) (q (w 0x1e343a547738f1a 0x1d663c687588e97 0x823c5c78d0f15 0x1074010478d9182) (w 0xdd61ba8020883b 0x821b8c3710041 0xd9c01047c1917e 0xdce1b9802086cf))))) (q (q (q (q (w 0x821bbc3770041 0x108c0104417882e 0x1f1642d80208847 0x823e3c8b50041) (w 0x22a401047c9914a 0x1f6e46280208fab 0x823eec8c90041 0x223401047df915a)) (q (w 0x1f8e45c80208fc3 0x823f2c8b10041 0x1fd4010485b90ea 0x8640b80208feb) (w 0x109a00fc01f084d 0x542134817907a 0x6e00d8426802b 0x1e32213c84f102d))) (q (q (w 0x6ec166478d909e 0x1f0642687c0859b 0xdda1b3c83b06cd 0x6d43d44377837a) (w 0x1eae0da87aa8f53 0x1e922ccc1b50b31 0x20bc3e241b5836a 0x1f1642487c68f4b)) (q (w 0x1f523e3c83f0f91 0x21443ed47c99082 0x1f6e42987dc8fab 0x1f823eec8450fbd) (w 0x212c3f147df906e 0x1f8e42387e48fc3 0x1fd23f2c83310b5 0x203401047eb8fd6)))) (q (q (q (w 0x115e35e84568043 0xb623fac0171265 0x71c52948178cd6 0x20f619f8946906f) (w 0xdd241fc1c70b59 0x132c26484ab072e 0xc8c414485b8d4e 0xdc2446c32110eb)) (q (w 0xbaa452c12d0252 0x22b619f88a9824a 0x7fe0ff86cf0bc5 0x22c62b085670035) (w 0x1a9c26586850e05 0x22e61a98946916b 0x1e9245fc0f30981 0x2202460c0fd0216))) (q (q (w 0x1ce2462c8770762 0x137426d84a50766 0x155c2a887a29193 0x294e31588809267) (w 0x2b3e1a3833f1141 0x2042568c2a906c9 0x2b561918ad38652 0x2b5e34986951219)) (q (w 0x13244a984ab06e1 0x2b6e19f888e95b3 0x2b7634a869910fd 0x1e9256fc6a712a9) (w 0x1f92570c12d0252 0x1f9a571c12d0252 0xde42674ae58642 0x2ba615a82ea95cf)))))) (q (q (q (q (q (w 0x1be2575c78f0711 0x2bb634d85a90cc6 0x2746250849f13a1 0x160a577c47d07d5) (w 0x98c3124af188f6 0x7ac0f889d295e7 0x2bde370872295eb 0x15fa57cc6290ca1)) (q (w 0xd4c1754afb8a9a 0x18ac0f785ca95fb 0x14fc4d54aff8b2e 0x11cc23d84129603) (w 0x2c16306864e9607 0x29a2583c68509e1 0x25fc32a4b0983de 0x2c362a0857e9617))) (q (q (w 0x2c3e314853b0e3d 0x2c462fc85fb0ca1 0x2c4e0d881af0439 0xdda58ac5150825) (w 0xf1c2f34377808a 0x2c663eb8638962f 0x1f3e3d187cf0c35 0x130258dc2bf05d5)) (q (w 0x14545864b1d81d6 0x2c8628a84bc963f 0x872591c53f0afd 0x1b2457b4b2583f6) (w 0x2ca60df82e0964f 0x1e1a595c6e50e05 0x2bc23c3c3330472 0x14645914af18a42)))) (q (q (q (w 0x2cb619f83649647 0x10f41708041074d 0x2cc60f785cc965f 0x2cce1a9854d0e2d) (w 0x13c429d81191281 0x2bfa59ac6bf09d6 0xf043844aff8d7e 0x2ce633382e8966f)) (q (w 0x247c00a801b0fb5 0x25c04280cc9677 0x2cfe304864e967b 0x193a5a0c34d0e25) (w 0x182c2d34b438c56 0xdbc45988c3168b 0x148c5764b4786d2 0x152c2c04b498c16))) (q (q (w 0x25425a6cb031697 0xec1d34b4f8d6a 0x6042678b51887e 0x1be25a9c6af0226) (w 0xaf43374b558bfe 0x2d661a1836496af 0x172a5adc6c90e51 0x1c425aec62f03d6)) (q (w 0x12f25afc26b04de 0x1c5a5b0c36d06d2 0xba25b1c26b04de 0x2d7a5b2c4bf0cda) (w 0x2ce613582691672 0x2d9e36683c709d5 0xb41c487410f2d 0x17f42d44b6986d2))))) (q (q (q (q (w 0x2db633585cc96d7 0x2dbe135826905cd 0x87a5aac5f916a9 0x27aa5b8c1b1035e) (w 0x1be25b9c617070a 0x185c2158b75941e 0x2de602885cc96ef 0x2dee137826914d1)) (q (w 0x1a545bec5970b51 0x2e0622985c896ff 0x13c5bc4b83889a 0x2e1619a82e896f3) (w 0x16b25c3c5970b4d 0x1c0a5c4c431086a 0x1c3a5c5c2e10d0e 0x26125c6c5ff0bf6))) (q (q (w 0x169a5c7c33b0dba 0x1aa45c54b91886a 0x2e4e1e385dc9717 0x1bfa55ec6b51579) (w 0x18642d64b958c12 0x1604225870e972f 0x17e45b54b998a92 0x1bbc2d0866e96d7)) (q (w 0x2e6e02083708b43 0x1f125cec02b043d 0x2e7e00a801f0036 0x257a5d0c7310e45) (w 0x1ad45344ba3894e 0x2e9e2a68a84974b 0xbe45d4c1e50441 0x129c08984ce9757)))) (q (q (q (w 0x2ebe19a8712975b 0x13b25cdc1b71735 0x1ca25d8c3ab0a76 0x17f42d34bb38da6) (w 0x1b743884bb58bf2 0x2ee600f8372976f 0x2eee215842f125d 0x2ef6148829b0ef9)) (q (w 0x2c225dfc34506c9 0x6c3ee4b098d72 0x2f0647a801f002a 0x1b441e4813509e1) (w 0x2f1624f84bc9787 0x1c5638b865d0e29 0xbaa38bc6e50e0d 0x129c5b34bc7857a))) (q (q (w 0x2f2e1e383fe9793 0x2e6a5e6c54d1241 0x14ac2bf4bcf8036 0x2f4e00a83a697a3) (w 0x2f562a4853f0f4d 0x2cea590c49f1641 0x1c4259dc91f003e 0x18a438a4bd78d7e)) (q (w 0x2f6e3618b3097b3 0x19525eec6390ca1 0x118c3944bdf8c16 0x13d434485e297c3) (w 0x2f96291889e97c7 0x1a7c291860b13d5 0xf041e48bb897cf 0x250635f89409773)))))))) (q (q (q (q (q (q (q (w 0x10025f4c10106e5 0x1be25f5c48f0726 0xea41fe4bed8dae 0xd044a04bef9332) (w 0x1774142820a9283 0x2145f54bf18bc6 0xffc4cc849897d7 0xffc01a83f897e7)) (q (w 0x2fde21c870697eb 0x273c144c2890c85 0x15c1fd4bf9964e 0x2ff608c82e697f7) (w 0x123c1fd4bff89da 0x13b2042c0850726 0xdd2600c3c9026a 0x26c0c04c03895e))) (q (q (w 0xf942268580980b 0x30263b481ce980f 0x2d62603c46f180d 0x2dbc1b24297852e) (w 0x6cc1764b59867e 0x2dec1b24c0b8362 0x2e061d78b80981b 0x1a6c1be86170b4d)) (q (w 0x185e5b088a686fb 0x2d2a607c43d074d 0x2e0c2c04c1188de 0xeee02983ba9707) (w 0x8b25b9c69b16e5 0x7cc1744c1380d6 0xbb260ac6c3067a 0x111c2e44c1783ea)))) (q (q (q (w 0x2e0e5c18c198896 0x303260dc3ab07c9 0xf944514c0d8686 0x13aa60ec36b06d2) (w 0x9640e74c1f8ad2 0x308e19f82e69843 0x174c612c46307ad 0x30a6070815c984f)) (q (w 0x248a615c1a31449 0x121c2c84c2d8cca 0x30c605280ca985f 0x28aa619c07f0f49) (w 0x14ec4c24c358d96 0x30e629d84d8986f 0xf5a61dc37f07cd 0x13c42b18c3d80b6))) (q (q (w 0x18242dd4c3f89de 0x16602c8a909883 0x169a548c66509b9 0x4c42774c438c12) (w 0x311e08c84dc988b 0x1952624c47d0b01 0x1fc1ba4c4b8906 0x18b41d785c8989b)) (q (w 0x2c7c3b48b02989f 0x31461c381cf0b06 0xf92629c1251255 0x1adc26e4c558762) (w 0x1ccc3c7838a98af 0x18cc36e898698b3 0x136438a8713089e 0x317636e871298b7))))) (q (q (q (q (w 0x317e07c81030f49 0x674630c5470b01 0x280634f8a0098c7 0x13c2632c6bd124d) (w 0x18c43874c67894e 0xeb422b845898d3 0x1aec52c44578c62 0x296634d8b4488b3)) (q (w 0x131a5a2c379098d 0xe542634c6b894e 0x31be09a8c6698db 0x130a638c9e90981) (w 0x1b544bb4c7386fe 0x13e428084be92ef 0x6c40d982e88a03 0xadc35c82ea98eb))) (q (q (w 0x131c01f84ca98ef 0x31ee2cd83d698f3 0x31f6291869d16c1 0xd9a63fc55909c5) (w 0xadc3374c8181b6 0x32161b7836d1907 0x2d8634e853116c1 0x27fa640c10b1901)) (q (w 0xdb426049ff8336 0x1bb45a34c8786d2 0xe5c2644c898d26 0xdac5044c8b8222) (w 0xb5c2d54c8d86d2 0x229c45988730982 0x1a4435386a50d52 0x230c1b7836906da)))) (q (q (q (w 0x25c0d38180991f 0xd9415487f31923 0x53c1b3833f033a 0x130429280eb102a) (w 0xdb445386970c2e 0x32042654c9386d2 0x323c2878c93192b 0x324e11c87ac991f)) (q (w 0xdbc1b486950b4d 0x21cc08482e0992f 0x20541b3832103b2 0x54e187815102a6) (w 0x36c07281d705c1 0x57c190815510e6 0xdb41b5894e81cb 0x30724a7c6b9061f))) (q (q (w 0x205264cc46d0926 0x32642c581ab01ca 0xaa442c81530fe6 0x231c1a08365054a) (w 0x182464b88b312ea 0x22bc28685110e0e 0x162a072c8c3191e 0x64c0cc87f31932)) (q (w 0x143c64a41538a1a 0x22bc0a980e4992b 0x46427740e5991e 0xcfc45682eb1156) (w 0xadc35c850f191f 0x21cc64dc88b0a1a 0x230c07286710d52 0x182c64b40e59116)))))) (q (q (q (q (q (w 0x326e3388c9a993b 0x326c43986ad1911 0x54c1b24c9b81ca 0x1d5c17f8859177a) (w 0x254c45384c101ee 0x323c15e82b710e6 0x22ec41c836d0652 0x143c1b4800b000a)) (q (w 0xcfc34986b90a1a 0x1cb2002c0e51116 0x163418788ab0d92 0x14345b088150352) (w 0x325445386ed0d72 0x3944458c9b000a 0x54e19f8c76800b 0x21cc2778c9b8232))) (q (q (w 0x143c64a89530ce2 0xc3c4554c958a1a 0x31f44538c95061f 0x1ae40728005115e) (w 0x2343f940059116 0x18ec1e185dc81cb 0x28d44594c958d8e 0x12ac1ba8609192e)) (q (w 0x1a9c41d89910e0e 0xbfc42c4c9f8dc2 0x327e6408c9e9943 0x328e1b6836b13b5) (w 0x2052652c94f1115 0x32c3ba8175062a 0x2ac045874d018e 0x160423680b90fe6)))) (q (q (q (w 0x2445d88390812 0x9b40528253051e 0xcfc1b28149031e 0x14e42bf40a5833a) (w 0xc5c18a866f0d2e 0x1edc3ba8309057a 0x216415180ab0e9a 0x63c129826d014a)) (q (w 0x20e41b6840906ca 0x10141b780091176 0xcfc35c8149081e 0x327c45340a5833a) (w 0x2e634986971186 0x30a4188830d1741 0x1b242538c9f129a 0x9b61528ca082eb))) (q (q (w 0xc4c33782691925 0x9b443982b713c2 0x94c0ba88a718fa 0x153446380b906ca) (w 0xcfc0ce80a50a76 0xdbc45d883906da 0x22ac45786b9081e 0x2e6002888b194a)) (q (w 0x323c36a8565118d 0x1a9c15b88c30cde 0x132c43986710d22 0xdb42538c8112a6) (w 0x231a0bac6b906de 0x102629d8565124e 0x1b3446389b7116d 0x1ae41b7836b0d92))))) (q (q (q (q (w 0x1ede2b18a4a8e9b 0x54525c09d0301 0x30a645e836702ae 0x51c640c06b07cd) (w 0x2cd43db8c2901c2 0x323e451836906d6 0x13ac07087b71851 0x231a649c5651566)) (q (w 0x1d3419f8c93191e 0xc843548872991f 0x38446184ef134a 0x5640ab83290622) (w 0x1d3464781a9102a 0x323e0d48156934b 0x25c3f9819915a1 0x323c0ab833f0302))) (q (q (w 0x20ec4d284af06ea 0x1a5c1b4836d163a 0x162a0bac175114e 0x30a24d2c563090e) (w 0x26941b381570206 0x324e0cc89ca9853 0x23442c87f30546 0x2acc0a388c70122)) (q (w 0x30a406d80e701c2 0xcfc568417582ea 0x6b464fc7f31853 0x5d60ba8ca18326) (w 0x4941b6836b18fd 0xda41b58c8098ff 0x329e376872c9903 0x5d44a7c94f1155)))) (q (q (q (w 0x1644580050172 0x2e600f801506cd 0x228a0bac3291029 0xf9a654c0891902) (w 0x13c2655c36906d6 0xda44fb4cad8d9a 0x7824fbc69906de 0x149430b4caf84c6)) (q (w 0x179a659c8151963 0x1b344af4cb58c76 0xdbc1b58b3092bf 0x32de2da84ce9663) (w 0x1c1a65cc3950999 0x2fdc00a4cbb8d4e 0x2fde20083fd08b6 0x40c0c08031028d))) (q (q (w 0x32f632587148063 0x32fe277846109e1 0x28fe1b6836b147d 0xd92660c19d0afd) (w 0xc343914cc38546 0x20f44554cc58622 0x24a44634cc78aca 0x13ba663c53b198e)) (q (w 0x1892664c4eb00ca 0xf3c2764ccb887a 0x333e0ce8364999b 0x1bc42d34cd1867e) (w 0x335603184f099a7 0x335e38f82890e45 0x32e266cc5451251 0x1a9c4b54cb98d56))))))) (q (q (q (q (q (q (w 0x24fa66ec4a719b7 0x14440ad493f8d72 0x41c265415b8dca 0x337e25385118d4e) (w 0xda41b68b1d028d 0x14340ab4ce18d2e 0x321635c8c8482af 0xf24276853b0149)) (q (w 0x22ac0978c8d1146 0x2964458005194a 0x1c0a671cc8d1145 0x231a0adc6a702b6) (w 0x33963958c7f98fe 0x1ae4002801702b6 0x56e05288af1116 0x21cc354897518fd))) (q (q (w 0x229c40a86b901e6 0x56c453898d115e 0x56e052888b06d2 0xdb41b58ac109b1) (w 0x56c0d488af0d72 0x339444580a5115e 0x294457888b0d72 0x187464b88b282b7)) (q (w 0x2a7e54f870498ff 0x338263fc60918fd 0x19c433b84f100b6 0x229c0978c7f0e0e) (w 0x57400d8cdf0622 0x14342b18157191e 0x231a188c017117a 0x323c2c6872b136e)))) (q (q (q (w 0x22dc00b836f06d6 0x31fe09784ed07a6 0x143c3a6c74d1991 0x56c455831118fe) (w 0x22bc44586b9000a 0x664614415b814a 0x143c3a6894e8623 0x414439474d8a1a)) (q (w 0x51c2768cc702ae 0x1fc00b812f0792 0x4340838ad482af 0x55c1874c7f914e) (w 0x5c4618c8f0d72 0x294457815b0e9a 0x22aa0abc88b000a 0x28fe08c812f147e))) (q (q (w 0x32040a38ce118fd 0x5c6478a3f947e 0x230c3a681571146 0x22bc445800502b6) (w 0xcbc40a4005814a 0x12342c540a5820e 0x56e1c883fa82af 0x18ac4bb474d891a)) (q (w 0x22b635c88ac98ff 0x15844558a73118d 0xe542644c8f8abe 0x2162673c10d198f) (w 0x2cc2674c8b71662 0x12bc0744b318d72 0x33ae09580fb058e 0x25be279896f0035))))) (q (q (q (q (w 0x2e2676c4ab0995 0x2cc442c40b98036 0x22f405c4b31916e 0x33360978ccc8173) (w 0x1d344b74cef8ac6 0x1d3603f812f0792 0x25be2f485ef1661 0x253e45e874d129d)) (q (w 0x33a2598c2650c4d 0x1002674c5e90bde 0x222a678c48712de 0x1a0c289496f92de) (w 0x157c1b381df0b7a 0x1ab40028ceb095a 0x222c4a78cf10172 0x2a644634cf392de))) (q (q (w 0x1a3c07486c70232 0xd9c07d82c70962 0x16f44ea81df0dc6 0x33cc45583d90b36) (w 0x22f405c896f07fa 0x229c67886ad000a 0x25be445894f19ce 0x25bc2468ce90801)) (q (w 0xc3a4b7c88b0d72 0xe6454cc36719d6 0x253c35c800512de 0x12ac65c496f9116) (w 0x25bc0448a9899d3 0x222c35c8005129e 0x25be2cd85bc929f 0x32744618ce51169)))) (q (q (q (w 0x22cc35c84a71156 0x26b254cc6af0996 0x43454c49ad8abe 0x321a54cc94f1116) (w 0x229c4a788b30d2a 0x1e1a54cc0eb1532 0xd940f382bd032a 0x20e419f82e705d6)) (q (w 0x46442c82a51176 0xb3c35c814705fe 0xd9c16382e0990f 0x6fc643807f0112) (w 0xda464b860f0b56 0x230c354869506de 0x222c650888b193a 0x253e54c894f1166))) (q (q (w 0x323c65385670171 0x1fcc2c585930136 0x11b424081a902f2 0x145b08c1d102a) (w 0x253c45188a71116 0x1cac4a088c682f3 0x51c2c9853b0232 0x1ac3f981ad0b16)) (q (w 0x30741f3846d0902 0x230c451836906d6 0x5e64a7888b02f2 0x1ae44a984a7061d) (w 0x229a0bcc88b02f2 0x5e4075810d12da 0x2c720bcc36906da 0x21cc34c836906da)))))) (q (q (q (q (q (w 0x158c05c494f914e 0x6a40bd496d8abe 0xdb426080f3102a 0x21cc34c800506d2) (w 0x253e0bc894f114e 0x1a641b4836d117d 0x14083817a9533 0x6ac64f494f929e)) (q (w 0x253e445894f0326 0x2c762b086e70a25 0x253c5b0c3211029 0x1bfa0bcc17910e6) (w 0x10dc21c84c70d0a 0x2241fd494f8d4e 0x323e15b8afc990f 0x325e15484810ca5))) (q (q (w 0x194a64ec4ad1991 0x12bc4af4c9f854a 0xf0e1e183fe9943 0x13b403f845d07f5) (w 0x1fc20e4ca7825e 0x228c51f836699cb 0x4344458cb90742 0x2a740028ceb094e)) (q (w 0x32e603f8146947f 0x13aa0bac1a702e9 0x28fc1874ceb87ae 0xf9423f87f302ea) (w 0xdac1b4888b0d72 0x5e44578ce71146 0x5e463e88ae82eb 0x5d43498b46861f)))) (q (q (q (w 0x5d6461830f114e 0x21cc63e80a5114d 0x5e445788c302ea 0x13241ca8c88814b) (w 0x230c63e88a7014a 0x22bc6718179115e 0x46417640a582f2 0xc3e16b84c082eb)) (q (w 0xc8440a8cdf114e 0xdbc1b4836d0b56 0x1a5465288ab014a 0xcfc1368364947f) (w 0x9b6082817b0326 0x222c51f8873000a 0x22bc25a8cb0968f 0x4344c54c8982f2))) (q (q (w 0x229c5a38cb29963 0x28fc43986a91962 0x5e445788b30d2a 0x28fe65288ab014a) (w 0x21ca5a3c39518d5 0x1a5c34c88a71962 0x28fc3528ca51156 0xa5c11c4cb3814a)) (q (w 0xc7c3f9870b0f5a 0x64c0d3872f0626 0x22ec41c817b0e06 0x1b4c3768005081e) (w 0x3ac54c8815190a 0x2d1c45383690982 0x22bc4458c8d1146 0x28fc05286a502f2))))) (q (q (q (q (w 0xdb46598ca51156 0x322413688148473 0x229c002823910e6 0x222c64688a3168e) (w 0x1a940bc88af1966 0x32944558a3f014a 0x298c67283fc800b 0x22f441d8bb90172)) (q (w 0x25a445340a5800a 0x3ac07c80fd102a 0xd9c45782cb01d2 0x13bc5e1850d12da) (w 0x1b441b480a5095a 0xbe2052c0050262 0x2b441078179866a 0xbf40f081a50476))) (q (q (w 0x16ec1b382cb05f6 0xf241e387f3115e 0xff4247848d0872 0x1436881310802) (w 0xcd45d540a5814a 0x8e615181a506ca 0x22bc5598c93118d 0xb2c25782a30472)) (q (w 0x1fc42c87f306ce 0x2940358091011a 0x29600286d10262 0x25b411cc4ad09dd) (w 0x14368848d0172 0x15a431588c684db 0xdbc35a836b0b92 0x222e0d28ad09073)))) (q (q (q (w 0x13ba45dcbeb0fe6 0x1436884ad1072 0x19e45fb88c29073 0xcd417c83230d0e) (w 0x79441c80b91176 0xdac17d88730b9a 0x1ad4368836f117a 0x9b445783c7116e)) (q (w 0x22420083fd08b6 0x29605280050262 0x1fca05cc19d0b01 0x289423f8815034e) (w 0x64c1b4836b07ca 0x20e617e885884db 0x131a136c26d19c1 0x338a45dc4a70d56))) (q (q (w 0x22fc4c94969814a 0x6a43f9881500e6 0x22bc6558ce1035a 0xb8c1b4836d12d2) (w 0x4c445d88a70d2e 0x320405288a3000a 0x16da052c0a51146 0x19dc34485bd195e)) (q (w 0xdb418782229177 0x33a4453869906d2 0x1fc3f983670546 0x32ac451808d0112) (w 0xbf442c806b0286 0xc3e00282fb10e6 0x6a44b4c547115d 0x4640a3881512db))))))))) (q (q (q (q (q (q (q (q (w 0x137c26c80eb01e6 0xda41b6836b0982 0x2d8251fc6b70d32 0x2d862668a99820e) (w 0xc3c51f88a70d56 0x22ac00282fb10e6 0x42c2644bab814a 0x229c5d588bb17d7)) (q (w 0xbf4439830f147e 0x294455800505f6 0xc3e07e8ce8814b 0x4c445586b709bd) (w 0x28fe1b6836b0232 0x102663e8409115d 0x2acc2f48ce3115d 0x1acc35a88c7116e))) (q (q (w 0x2acc1a388c69757 0x2eac63e8409115e 0x1aac27788c3114e 0x1436886770d4a) (w 0x32640d685908813 0x22bc3f9872b0aca 0x228c6558c8d00e6 0x1ad446388b70bd2)) (q (w 0x298c1b34bab8d66 0x228c1fa874d17ef 0x33840358ca91956 0x22f445f88150352) (w 0x21cc34c836906da 0x9b2640c00505f6 0x3074655857300d6 0x9b625a86171146)))) (q (q (q (w 0x1fcc30bc4831615 0x1fc5fb4c1d834e 0x30746708ca907ea 0x172431588c70dc2) (w 0x9b42f488b7054a 0x320445788bf102a 0xdac19188c31756 0x21641b7836906da)) (q (w 0x21cc34c840905fa 0x229a5d5c00505f6 0x2942048bab18d6 0x230c4ba88ae8813) (w 0xcd41b28323033a 0x14365868d05f2 0x79431588c716c2 0x22dc15285cd0b92))) (q (q (w 0x2941b7836b0bd2 0xbec43982fd10b2 0x1420488ab0d6e 0x6b44b440a58d56) (w 0x25a454c814692d3 0x1ac03987f309b2 0xdac05288a31956 0x21cc17e885906da)) (q (w 0x102445586b705f6 0xb5c11140a5800a 0x51c03582a50fe7 0x130426c80eb12da) (w 0x29445388bf102a 0xdac20488ab0d6e 0xbf442c836906da 0x1417d88730d32))))) (q (q (q (q (w 0x1362052c005147e 0x26da204c8ab0ab2 0xbe24b4c36f06d6 0x27dc42c496d8da2) (w 0x1417d82fd10e6 0x29605288b3136f 0x20e645989f71071 0x25224fbc6a7098d)) (q (w 0xbec43949498e56 0x2a6620c856e947f 0x1417d832310e5 0x2eae3688a4496c3) (w 0x10225fbc53b0b15 0xdac190881519be 0x2d8446186b306da 0x31ae17d80048813))) (q (q (w 0x1024640c975118d 0x230c3538c6b10e6 0x1adc26c440996c2 0x228c1ca883896c3) (w 0x22bc0528005191a 0x10260028a3f0812 0x87241cc5650e3d 0xb8c00481fb05ae)) (q (w 0xda426082fd10b2 0x1417d88730d46 0x1dac1b68409114e 0x18cc30d86508013) (w 0x1acc4b48009045e 0x216415289b7080a 0x1f34640800505fa 0x14dc35287b50f72)))) (q (q (q (w 0x12f420784051186 0x22cc45784c101e6 0xdb43518369136e 0x229c00282fb10e6) (w 0x1dbc0fd40098812 0x21cc1918008880b 0x1382004c00505f6 0x3ac30f8181137e)) (q (w 0x22941528c1d0982 0x20ec64688a30732 0x1a8c4fa8815014a 0xda41b682fb10e6) (w 0x1a9437082fd10b2 0x10244538c7d1186 0x26dc45980050012 0x230c37086a50e0e))) (q (q (w 0x1024453800918fa 0x51a052c9b71166 0x3ac0c981a501ca 0x1a8c13683690982) (w 0x22ac09882fb10e6 0xdac05288c713b6 0x229c004800506da 0x29446389cb0812)) (q (w 0x29613081e08013 0xbf442c82a50011 0x53c0744009800a 0x7c3e440e58962) (w 0x9b6473801b002a 0x102607d81090f91 0x13b427783d31805 0x127426f440f8d9a)))))) (q (q (q (q (q (w 0x1dae36385dc8963 0x177c2f086cd07a9 0x10d427c84128f9b 0x25a63668ba2902b) (w 0x7824dbc6cf13d9 0x166c0ff49ed8082 0x1c5e38b824c83ff 0x27d607780f50e81)) (q (w 0x28fe0e383230c35 0x6a4d6c4ad1359 0x30d25d1c487091a 0x250c1754c039342) (w 0x1aac5a34c1d8d8a 0x1b242568c1e968f 0x11fc0cd8580983f 0x31ae09884ec986b))) (q (q (w 0x7fa640c6210b7d 0x11ac32141ff8bd6 0x14c26f4c858516 0xef2644c12705da) (w 0x12ac2884c8d888e 0x329609884f09933 0x31aa589c2a51625 0x182c5764ca98aca)) (q (w 0x32be2ac84dc9957 0x252a538c20514e1 0x259426e494b8d2e 0x32c63548cb092cb) (w 0x6cc0d8812505d9 0x33860ed8a1a9967 0x31d2605c6b91815 0x31d641a86b9067e)))) (q (q (q (w 0xaa430b4ce385f6 0x2e4e2cd8b928c2f 0xe92672c43307c9 0x15143874ce9887a) (w 0x129c4a94cf18daa 0x33d61ee857a99e7 0x33de2ef846307a9 0x1c5267cc4390b6d)) (q (w 0x9943124cfb868e 0x6043528cfd8882 0x20b267fc7030e0a 0x133a589cb1305fa) (w 0x2440a34d018d0a 0x341622e85929a07 0x2c4e6598b131069 0x14e2659c6db0cdd))) (q (q (w 0x19944ed4d07885a 0x29c25cccb99088e 0x11b42c04a718d9e 0x1adc5894d098a76) (w 0x342e1d583fc9627 0x20d2686c6b91481 0x20d608c81311816 0xbb2605c12b1941)) (q (w 0x20d44214ca18d72 0x1ae44f048359626 0x2c4e02083a49087 0x2d42687c4a71321) (w 0x132c0c084c90d56 0x31d617e8c7496a3 0x34460d584931679 0xa8c40581a70fd1))))) (q (q (q (q (w 0x87441a81470642 0x3ac5b8806b0362 0x1a6463a882d05b2 0x6bc67188310366) (w 0x6c61b787aa835f 0x1ea20d9c36f0369 0xdbc2cc41b586de 0x16662208b3086df)) (q (w 0x2eb2204c10d0811 0x1aac63647a98d5e 0x1fa63688c6e8f57 0x2cca405c5f91029) (w 0x1a8441f48158d7e 0x20c62968b72905b 0x1fd214bc199052d 0x43456c47f5883e))) (q (q (w 0x1f3e2fc87ce906b 0x2ce241fc69f13d5 0x1b245fc49eb8d7e 0x295e3608a5695b3) (w 0x28fa258c6b70961 0x1b146444a3f84ae 0x20de35088369663 0x2eea599c69b16ed)) (q (w 0x1bd42d04b398d3a 0x115e2aa84568b43 0x2e8237ac6bd12c9 0x1a5c45f49658d8e) (w 0xac411d82b2917f 0x178433e85e48563 0x178635d89b88567 0x2cca2f2c6bd19e1)))) (q (q (q (w 0x14b459c49b9885a 0x115e23884569667 0x5f259cc1c712c5 0x2c5425e4b71887e) (w 0x11bc03789d113ea 0x3d41f283e708ee 0x14842094b15835e 0x165c5664b778a2a)) (q (w 0x2e2c3428cb69743 0x44c5d6c7030e0a 0x2f3e00f8bce9777 0x1a141318ccb099d) (w 0x44c4c78b8b0e0a 0x269c4164bf98d4e 0x31d667e818098df 0x2de44e94c898e0a))) (q (q (w 0xb64135830501a2 0xadc4f082ed043a 0x274e0d781ef0d86 0x7bc4e982530439) (w 0x2dee5bd821c93a7 0xadc4e9802505b1 0x1a8410f82e3000a 0x17ec0e3859703de)) (q (w 0x183c3bc49d39612 0xb6265bc1af0bf6 0x6bc62c4ccb839a 0x338e39589ce98b3) (w 0x2dda678c1ef05d9 0x1a8c50084c113ea 0xc1c1744cfd835e 0x172a68ac3051a27))))))) (q (q (q (q (q (q (w 0xec42e44a0b9416 0x23f458488629a2f 0x165c68b4d19912a 0x2e7e4858b9e9a37) (w 0x347637086cb0d1d 0x45a32cc659102d 0x2fa240bc017001e 0x13d25f4c4cb022a)) (q (w 0x12f268fc6c9095a 0xbb2690c4130a36 0x12f2691c11f057e 0x18e2502c52d140a) (w 0x1d4407b4d2584ea 0x74a693c1af0e66 0x151c47c4d2984a2 0x1ae44504d2b8a9a))) (q (q (w 0x1ae44494d2d8d66 0xd4c4dd4d2f8d6e 0x29724ddc1250ab2 0x1b1c2f38a5d8c06) (w 0x3416682858c9a63 0x349a699c5230af5 0x194a69ac11f024e 0x31a269bc26904ea)) (q (w 0x163a32fc6650cbe 0x1f3a634c4870ace 0x34e6327865304aa 0x34ee02b805b09d9) (w 0x16a4219860f130d 0x298269ec1af0b56 0x1c3a69fc6cd078e 0x1c426a0c6db0a9e)))) (q (q (q (w 0x1e841de4d43927e 0x153c2aa89869a8b 0x122c00a4d47835e 0x10b42bf4d498922) (w 0x6bc5364d4b8b02 0x2bd60d78af494db 0x32399c1af0e65 0x6bc39b400d835e)) (q (w 0x27460d789d08e6f 0x1ce23a0c1af0e81 0x6bc39f4739835e 0x1df60d7877c8e7f) (w 0x1de23bfc1af0efd 0x6bc39e4779835e 0x1dd60d787748e7b 0x261a464c1af1191))) (q (q (w 0x6bc5de4987835e 0x1e1e0d78786977b 0x316a5b4c1af16d1 0x6bc4fa4c5b835e) (w 0x27d62378986835f 0x7e2330c661143d 0x227a50fc73f0ee2 0x1e0c3dc4d4d85fa)) (q (w 0x63a683cd071a9f 0x2e4a026c18d009a 0x1cfc3be418d8bd2 0x2ae055818e9727) (w 0x201a6a8c12309b9 0x5fa6a9c8d908fe 0x4401e803902ba 0x5fe39987448023))))) (q (q (q (q (w 0x7446aac73f0ecd 0x1de43b781f69aaf 0x356e23e86529ab3 0x19bc3d685450e29) (w 0x5400d87e28f5b 0x104a6aec901003e 0x19ac2e54d5f8e82 0x13ba6b0c1ef05da)) (q (w 0x358e25786d10266 0x245a6b2c1c705b1 0x6026b3c6b30d6a 0x6e40fe4d6984ca) (w 0x4bc69d814683fb 0x2eae0988baa9ad7 0x35b63bd87b50a69 0x35be20783d709d9))) (q (q (w 0x18c438784490c9d 0x130416b85ac9ae3 0x13626b9c69906fe 0x35d63598555075a) (w 0xec41d981af0369 0x8041e985e29aef 0x3446934d798d9a 0x150c29e87a69af7)) (q (w 0x35fe35e8b009afb 0x162a6c0c9a10e51 0xdec6af4d838872 0x361e2918cc09b0b) (w 0x16e25f5c39717d5 0x180420d85b71626 0x15146324b138c0a 0x362e02d83d49b13)))) (q (q (q (w 0x88a6c6c3791835 0x19c2ee4d8f838e 0x4144134d918bbe 0xef26caca8d1b27) (w 0x36526cbc7a70f3a 0x7bc5404d9581d6 0x366e2f985b69b33 0x36560868d9511cd)) (q (w 0x8826cec1ef05d1 0xadc6ce4d9f83de 0x36860cd85829b3b 0x15ea6d1c1bf14c9) (w 0x314c44e4da58a9a 0x1b24365853b11ea 0x180c30387210e4a 0x36a630989869b4f))) (q (q (w 0x1ca26d5c35305cd 0x1adc4dd4dad8ada 0x36c636387209b5f 0x289a6a2c7411a89) (w 0x1b3c2f382f90756 0x36ce65d891a944f 0x27b62dc89ed0b6d 0x2bf26dac53b1251)) (q (w 0x247a57ec6bf0232 0x18c1054db78e52 0x36ee0ca89ca9b73 0x36e01f80db06e5) (w 0x51c08180f906e5 0xca448d4dbd834e 0x181c35386fe9b7f 0x19841744dc18c02)))))) (q (q (q (q (q (w 0x371625389f69b87 0x371e35384a718f1 0x22126e4c19d1891 0x2a242674dcb8646) (w 0x181c1918db29513 0x15943964db38c02 0x373e16b84c29b9b 0x180c30385650e51)) (q (w 0x374e191891a9ba3 0x3756209811d0e81 0x16a26ebc4d705cd 0x6026ecc25704b6) (w 0x20e26edc03b007e 0x20e630186070d92 0x1dfa6eec279130d 0xffa6efc313063e))) (q (q (w 0xaec57a4de1811a 0xd1c5424de38572 0x270a6f3c53b1bcb 0x2db635d81ef16da) (w 0xbe26f4c3471309 0x91c09982cb06ba 0x2e826f5c6d10496 0x5fc03b4ded86fe)) (q (w 0xee40938a6e82ff 0x364e0d18d9294df 0x1de26f7c329104d 0x146c37c4df18ec6) (w 0xc8c3804df38dae 0x51a380c6010c0e 0x87261ec4f1187a 0x36cc4734df595ea)))) (q (q (q (w 0x2db46eb8dc29bef 0x375e0f783410d76 0x1f6266ac06719a9 0x19c1eb4df98efe) (w 0x37f610982ae9bf7 0x17dc6ffc62f130d 0x33cc4734e01917a 0x183c30689869c07)) (q (w 0x381e23c86549c0b 0x782704c3790991 0x145c2bd4e0b807a 0x16ac61085a69c1b) (w 0x7241c385aa9843 0x7c41dc8abc9c1f 0x384619d8bb683e3 0x384e223865f09b1))) (q (q (w 0x180430386a90e0d 0x385e15f866e9c2b 0x221270cc4930b15 0x7b439c4e1b9c2a) (w 0x374270fc7791c3b 0x7bc4894dd18d92 0x1b5c27c86f89c43 0x389618f8e1a9c47)) (q (w 0x20e2713c6330ef1 0x94c4c348398e56 0x165c1bf8a589c53 0x38b629085829c57) (w 0xc4c717c299130d 0x153448f4e31863e 0x180435285be9c67 0x14c3a04e358c0a))))) (q (q (q (q (w 0x38e63ba876c9c6f 0x193a71dc42d0ca9 0x38f630886f9085a 0x244a71fc44d07c9) (w 0x112471f4e418d9a 0x38e671c81f89c7f 0xcec3be4e438c66 0x29d449d4e45868a)) (q (w 0x385448d4e478c56 0x392624e8a049c2b 0x1c2c725c72d0b19 0x2274494853b0dda) (w 0x37ba726ce1505f6 0x38547268e4f8352 0x7943e689129c2b 0x242c2fa89ef1bda))) (q (q (w 0x21ac30284210c06 0x1a9406f47cd91ae 0x2854035890b028e 0x181c17c81e50442) (w 0x37e16582a50c0a 0x39360818321104d 0x1d0438884531015 0xe1c33382bb0cc2)) (q (w 0x20dc4a5898d05b2 0x1ac024814701d6 0x242c4f781c70446 0x36cc47387070d4a) (w 0xbf443582a5068e 0x1a6445e86010c0e 0x1acc4808e15110a 0x2aa46fb498d9236)))) (q (q (q (w 0x240470a8885131a 0x201415489ca931b 0x24ea554c193035a 0x22e44424df78dba) (w 0x263444e89011c2a 0x37a4c6c9011552 0x4c43688deb05e6 0x1f3206fc2fd10d6)) (q (w 0x22401980351c6a 0x371c72688e7028e 0x1f3643582a50f1a 0x19e466a835d12d9) (w 0x1b4412582470cee 0x37c3e687070262 0x1c2c300860705fa 0x2aa40988e15110a))) (q (q (w 0x1784721871481bf 0x13bc48583ab0a76 0x19c433b86a5166a 0x84c71283130e0e) (w 0x46430085f70c0e 0xadc1a082eb009e 0x385444286b313c6 0x385406f889d0602)) (q (w 0x240448d898d11ea 0x1f3603c814681bf 0x37a4c6c0350991 0x240470a88850646) (w 0x2aa6227841281bf 0x16ea51ac1111469 0x8821f8c3f507e2 0x21ac0f2806b054a)))))))) (q (q (q (q (q (q (q (w 0x242c3568b12966b 0x235c48985f31c56 0xbec1ad4b1391ce 0x37044738da719ab) (w 0x369e12582470e56 0x244c69883f50bbd 0x23440282a31b3e 0x92c42786030482)) (q (w 0x34c21fac06b0c0a 0x213c1208b131b16 0x134c30284210496 0x244a427cb35096a) (w 0x201436382a31b3e 0x2cd4427808d07ea 0x213e435889d00d6 0x36544278e4f028d))) (q (q (w 0x213e17d8da71236 0x87c1f38da31215 0x244c0f783b11502 0xfd446b8d8b0bce) (w 0x181430084210c06 0x87a1fac06b09a6 0x1b1c48981ef1652 0x1ac59a83f50d02)) (q (w 0x22746d3891b1b2a 0x239c357886b05f6 0x393c6ca884f028e 0x38821facda71236) (w 0xcd417b82e70bce 0x181430186070e52 0x308a427c11910d6 0x213c363891303de)))) (q (q (q (w 0x24ac258853b0756 0x46443580df123e 0xf541f784c88963 0x180c2f385df00ca) (w 0x28a21f7c6050842 0xfbc489884f83de 0x19fc26543ef89a6 0x239c3578db907de)) (q (w 0x91c43583f50962 0x22746d3891b1b2a 0x240406f891f05f6 0x180438243ef85fe) (w 0x24044428dd30e56 0xfbe1f780df123e 0x3744125824719a9 0x23d441c891b1b96))) (q (q (w 0x240406f891f07de 0xfbe15289cc81bf 0xbfc43580df123e 0x12c633185ca87eb) (w 0x261a41cc62b08b2 0x2d8c6a589018896 0x318c38a8d7f063e 0x2e3c1a389cd033a)) (q (w 0x151435b88bd0bee 0xfd444280df123e 0x209c51288e687eb 0x181c19a8dac9653) (w 0x1b2c21284210c06 0x37c2b883f509a6 0x10860ce89fa87eb 0x1084435442581be))))) (q (q (q (q (w 0xfd617e83f501be 0x160a59ac1ed1a4d 0x250c4564cd58346 0x35fe2a38943824a) (w 0x22726c5c1270e71 0xfd606f83f51afe 0x172a537c1f514dd 0x179a6cac27104f2)) (q (w 0x1b24394891309d2 0x2bf4176891f03de 0x180c30381191b72 0x1ae44358605048e) (w 0xeac503491f913a 0x7bc48986cd0bce 0x37c302860303ca 0x2ca2503c3f511ea))) (q (q (w 0x37c08681051b26 0x244c3668b1695fb 0x181430181e503de 0xa442918786962f) (w 0xd94512857f04a6 0x2ca643580df0bee 0x64c0d289bf1009 0x2ca47014d9381be)) (q (w 0x21ac58b8d151b26 0xbec44e833f0d72 0x333a57ec88515fa 0x21ac06f8a070432) (w 0x86617d889d067e 0x86468a819d1651 0x227419f86b901be 0x235c701888505f6)))) (q (q (q (w 0x22141fa88f515fa 0xd9412987788433 0x7b40ce80230e72 0x1e3415e82bf03ce) (w 0x4bc09582eb05ce 0x1ae419f82190232 0x22f42fb82fb113a 0x221406f83f511ea)) (q (w 0x86644282ff10d6 0x181c57ec6770e0d 0xcfc6ce4b298c02 0x227448986b11b3b) (w 0xf245e1895f09e2 0xdfc32c8acc8d63 0x38d44858da3838e 0x2ca435888d7074a))) (q (q (w 0x393407c892d0f1a 0x239c20d824101d6 0x2e0c700424190d6 0x244c35a85970b92) (w 0x13c44af890b0756 0x1c1c33886770d4a 0x364c2bf8d4b0a2a 0xfd447a86010c0e)) (q (w 0xc8c48d8313063e 0x86406f8db311ce 0x179c0f28a148d63 0x244c32c8b150756) (w 0x71c1bf8ded159a 0x22f430285f70c06 0x1c1a496c0df0d32 0x18043038acd8d4a)))))) (q (q (q (q (q (w 0x37b4720892c962b 0xfd447a8b151216 0x36cc47383231236 0x1ac2496c86b0432) (w 0x246c1fa88f50482 0x36cc19088270646 0x90649688d70432 0xd6c44e82b7123d)) (q (w 0x92c12382410262 0x90610c83f511ea 0x19c4364872f0e01 0x37c2b883c909e2) (w 0x11bc69b87788d63 0x148425089d10e72 0xdfc6398ccb0982 0x258c0df8e351216))) (q (q (w 0x1ae419f82b713c2 0x235c1d282fd113a 0x2ca43c680450d62 0x106c075810301f2) (w 0xfd447a88bd0bee 0x246c189831f0d32 0x239c19088270646 0x261a20dc0df1b66)) (q (w 0x201423ac29708ea 0x16046a581a70a2a 0x2446c981470afe 0x1ac606f88bd0bee) (w 0x261a380c3810985 0xd9428a846f04d2 0x17dc2bf85811a96 0x27840ce80df117a)))) (q (q (q (w 0xbf444e86b9067e 0xc7c20d86b111ae 0x239c19088270626 0x90410c80df1b66) (w 0x4c40a9889c8483 0x23d410c82410232 0x96c32a421987ea 0x19ac2e689128483)) (q (w 0x13b417483ab078e 0x14ec1fa88f5162e 0x36fa20dc6b90432 0x41416f88270e0e) (w 0x38ca16fc6010c0e 0x12bc163868f0d92 0x23d406f86050c0e 0x25622fbc21907ea))) (q (q (w 0x3884174460186fe 0x1a3c27a82b507a6 0xfd447a86050c0e 0x181635c82190a76) (w 0xe046938d7b1635 0x15346db46b1897a 0x17dc1ad8671100b 0x92c12386030c0e)) (q (w 0x17de10c853b01be 0xf9c250806f1a4d 0xeac1bf8a0118e6 0x19dc35684f51216) (w 0xfd447a88bd0ce2 0x209e44282190a76 0x14ec1fa84ef11e9 0x77c48549138432))))) (q (q (q (q (w 0x1a3424d82e11402 0x244c3668b12923f 0x235c0118827123e 0x23d419f82df0836) (w 0x246c29184b507ea 0x221417d889d1c36 0xb7e0af80df10d6 0x1c40e48a07043d)) (q (w 0x221435688271216 0x22f435884be904f 0x3902358c6b90d2e 0x126c174860503de) (w 0x11441386b10cda 0x57c2fb82df0f1a 0xcfc20d88d70d72 0x246c29183f511ea))) (q (q (w 0x221417d889d1c36 0x246c6f780df10d6 0xcd440242df9c36 0x86429d86030c0e) (w 0xfd447a86d101be 0x17de0d28cc28837 0xc04435841b0849 0x2d6a16fc2df059e)) (q (w 0xfd447a86030c0e 0x106e71982190a76 0x239c253894d1c65 0xfd447a80df05be) (w 0xb7e17e82190a76 0x92c123835b0835 0xb7c06fc21901be 0x86409880de8433)))) (q (q (q (w 0x1ce206fc3f511ea 0x70c3be421981ea 0x14c11042478f46 0x194a125c3bd0096) (w 0x391216fc4530892 0x1446bd43f5864a 0x127435b892b09b2 0x724111441b8012)) (q (w 0x180e0b38364884b 0xb0a302c72b15ed 0x2e4425e4607860e 0x1ddc33746b1870a) (w 0x348211bc5ff046e 0x19ba3bbc7970716 0x1ee429b478d89fa 0x102c29b47838f06))) (q (q (w 0x209e2fe8236900b 0x15fc22385150f4d 0x1adc2c084d91a96 0x17ec6af486b893a) (w 0x22160f78b091a46 0x87c111826903f5 0x22f6226877a913b 0x350246bc053043d)) (q (w 0x8c416148e78d6e 0x1b4c387423183a6 0x8bc0fd42c38e0e 0x227469481d30442) (w 0x1b7e36f866e91eb 0x1cfc3b6876711e9 0x34a410f490b8e6e 0x35143b381ef1b3e))))))) (q (q (q (q (q (q (w 0x34a411049138e7e 0xf7c62c491b843e 0xaa432a491f8052 0xfd61fa8364925b) (w 0x1c524accb8f177a 0x104429b4a078b8e 0x1c5427e8aa89627 0x2aa639f8e45130a)) (q (w 0x181a58ac209144d 0x165c33780d50e7e 0x8cc1178332962f 0x1dc151821d03f6) (w 0x1dcc3a585a3113a 0x1e6c3d0866f0f0a 0x2c5c6a283bd01aa 0x1adc26c80510012))) (q (q (w 0x8740e183328467 0x7bc33782bd177a 0x1cfc6a287890b2e 0x1440048233023e) (w 0x147428d86b709b2 0x127434b840b09fa 0x8ce1bf83871256 0x12fc21880091ba9)) (q (w 0x1274260838700a2 0xbec44f47858d2e 0x113c2238c9e8f13 0x12fc26082330f0a) (w 0x1adc26c892b0d2e 0x113c64f4233893a 0x2c5e03f87d48f0b 0x3411b88851a89)))) (q (q (q (w 0x10442fe866f01aa 0xdfc11985ff081a 0x13042188009070e 0x13640288697097e) (w 0x8ce495849d0d6e 0x1e9c3af876f11e9 0xa9411142378ef6 0x2408e8c58910b)) (q (w 0x19bc172891a9653 0x1d7c3b988f485cb 0xaca3b9c36f036a 0x10c45944b8397b2) (w 0x13f411b4b2980a2 0x242c06a87730cde 0x1d9c27e82e4846f 0x1d0439f8413036a))) (q (q (w 0xf7c1d88237023e 0x2424e8b29075a 0x221211bc0510862 0x8dc172c029005e) (w 0x1adc26c892b0d2e 0xeb46af4237893a 0x8dc26047738702 0x8cc24e8697097e)) (q (w 0x8de1528b108467 0x1d0455442338466 0xedc0f589869553 0x2e4620287789653) (w 0x318a5ecc2fb1141 0xc243374c73888e 0x2417289d89a43 0x178a6a0c5150862))))) (q (q (q (q (w 0x14bc6af4d938412 0x2e726d3c0f10a3a 0xac1114b9d804a 0xd1c5034dad804a) (w 0xa6c3bc876f113a 0xac6d6821f0522 0x263a503c051004a 0x1b8444a898f8e56)) (q (w 0x36de1528dac9b67 0x2fc03b4db98836 0xce40fd8bbd0442 0xeb41db818f0686) (w 0x209c6d3844708a2 0x1cfc00687470eda 0x5a40b781630e6e 0x2434b8db901e2))) (q (q (w 0x1adc26c805101a2 0x19ba0b1c92b093a 0x58a0b4c5ff0bfa 0xb3c0b7c23318a6) (w 0x111c227864e88a3 0x25660ca89589b73 0x3439f82cf104e 0x2435b84d900a2)) (q (w 0xb46bd80d118a6 0x1440048451097a 0x8cc495849d09b2 0x114634b86b7059e) (w 0x1982149c2930ef1 0xbc16c822306be 0x9d43bc4dbf8052 0x1c5416b831f043a)))) (q (q (q (w 0x1ce439f8bbd068e 0x370600480f501de 0xc7c2188dbf1551 0x2562554c6970982) (w 0x245038d7b0e7e 0x314c5c780d100a2 0x136422882331106 0x1146495849d0d6e)) (q (w 0x1de236ec6dd1681 0x104a4acc25316c6 0x1c54389844f0db6 0x19ac6ec891e940f) (w 0x1de40e082d90446 0x1b744ac8a0706aa 0x1a5c25f84c10862 0x136402887410e72))) (q (q (w 0x24495849d0d6e 0x1e0a0e0c6b7171a 0x261438a86db089e 0x24ac08e81c0923f) (w 0x7040018aa88383 0x1440048697097e 0x2e34495849d09b2 0x2e3c6e041c18d6e)) (q (w 0x1adc26c8051171a 0x7060e0892b093a 0xdec3b98d771965 0x2566077849d06fe) (w 0x242a0e0c1c108a1 0x1c52228c02d06fe 0xec444e490b8c66 0x2fc0bf4aa987be)))))) (q (q (q (q (q (w 0x2d061bf8c6e817f 0x227262ec34b18b9 0x87c3bc8b290ede 0x111c0c185809967) (w 0x2e342908b77140e 0x60c2158a069b7f 0x13f4168866e9b83 0x31641d887730362)) (q (w 0x12740e281c70e7e 0x372e02884310012 0xa5c554817f0445 0x1cfc3bc876d177a) (w 0x14400487390e6e 0x102c27f80aa9ba3 0xd7c1b18cb30e9e 0x88c1348bbd0546))) (q (q (w 0xae46e88029043e 0x2418f8dcb05b2 0x1304055c0510862 0x1adc26c8697097e) (w 0xe2a27fc92b093a 0x1ee43bd8793075a 0x1d3e21885370f6a 0xec43dcc7a30361)) (q (w 0xedc1b74cb3875a 0x32cc1c589d90f1e 0x10c43a786f30cde 0x32cc3d186de8e9f) (w 0x47427f46df875a 0x13fe11982371256 0x1f0a6e5c1a91a09 0x374e337831309fa)))) (q (q (q (w 0xbe2589c4071625 0xa543bc4dd58d96 0x146c3d34deb853e 0xa741494def8a5a) (w 0x9a40bf821e8527 0x2439c87790526 0xce41a187788527 0x9cc0bf8220853b)) (q (w 0x5843bc818f0152 0x1ce414e8195062a 0xf7c22840a98012 0xb4c6e941618762) (w 0x35dc00481af093a 0x100c40244518012 0x1714169866e900b 0x2ef46fa42d3843a))) (q (q (w 0x2c4c39f831f0626 0x2c4e00488051a8a 0x1adc34b845105ae 0x3d40d787bd01e6) (w 0xc8c00480d100a2 0xf8469b8a1488a3 0xc7c1898b130ef2 0x2ed45d0889d0646)) (q (w 0x1a5c25d8451038e 0x6bc3de873901e6 0x14407a87370eda 0x2aa2228c00901a2) (w 0x3d439b876d05ae 0xc7c1898dd09553 0x316420382d71627 0x2406880f51552))))) (q (q (q (q (w 0x2dac589440780a2 0x114425e8407038e 0x34407a8697093a 0x9c4139818e880f) (w 0x2fe05f822084e7 0x2457a82930439 0x13fc0e0840688a3 0x24ac24e86b709b2)) (q (w 0x58e0b184bc8383 0x2424e869702c2 0x2aa618a8bbc880f 0xc94004873f0152) (w 0x2420d800d104e 0x1a5c26c805101a2 0x36495849d0d6e 0x101c006802d02c5))) (q (q (w 0x136402884ff01a2 0x24ac24e86b70d2e 0x2405f400d8382 0x1dcc0d8878c8153) (w 0x12fc26081c70862 0x127415b816912c6 0x2fe1d886970d6e 0x58e10e81e70ef1)) (q (w 0x12fc260843118b1 0x13f418487c28383 0x3d40e28962880f 0x2ce405f81c089fb) (w 0x13f439f849d0d2e 0xba4185866e817f 0xc2e33386f88383 0x314c00644fd85d2)))) (q (q (q (w 0x13641ee8c62801b 0x8dc5bb44ff893a 0x13fc25e84c1035e 0x24ac02880090d2e) (w 0x127435b84d9075a 0xaec69086de89ff 0x130424e8cb30ee6 0x14542908b77035e)) (q (w 0x1eb236fc3ad093a 0x1e4c189836106de 0x113c1c585810f1e 0xc15d8925088e) (w 0x136434b80ab1a82 0x1454495849d0d6e 0x2fa055c4bb0a42 0x2aa05fc051023e))) (q (q (w 0x24ac00480bf046e 0x13fc24e86b709b2 0x67443540ab8976 0x2406880f50e72) (w 0x127435b84d900a2 0xb4a1b7c92b017f 0x10340b48d4505aa 0x2434b836f0bfe)) (q (w 0x127435b84d900a2 0xa9407a892b01a2 0x127405584c109fe 0x10ac2bd40ab8d2e) (w 0x12f406880f518b2 0x2434b80ab097e 0x127435b84d900a2 0x2ae00684ff1256)))))))))) (q (q (q (q (w 0x6bc223842b0eed 0x12f45aa857b01ea 0x13fc0558523097e 0x1a5c49584d900a2) (w 0x34004849d0d6e 0x15f2169c16f0157 0x58462c81970856 0x14401680d10012)) (q (w 0x15f40d0817e82c3 0x3164201842b1226 0x106c0b08cf50012 0x12f426c802d00a2) (w 0x1adc34b892b01a2 0x2ac119800d093a 0x323469b40ab85a6 0x1df414987a113de))) (q (q (w 0xae43a0873f08a2 0xe1c1bf825b0576 0x24260883705b2 0xdbc34b81c716d6) (w 0x1adc26c892b00a2 0x127400681c716d6 0x5bc0b0c0ab0d2e 0xe1c615841a82df)) (q (w 0x3434b816f097a 0x12740b082330156 0xdec1d98772801b 0x137c09181ae8157) (w 0x12741bd80ab0826 0x5862ab855101de 0x235a0b7c6e31675 0x68609184df0096)))) (q (q (q (w 0x155c2a88413035e 0x1e0a119c385093a 0x1f3c32a85730642 0x1304280831f0862) (w 0xb7c11b8697097e 0x10cc32a42d3854a 0x27641b7c42b05ab 0x154407a82df02c2)) (q (w 0x1e0c21a8e3a82c3 0x15440b084bd081b 0x58607982df093a 0x16fc01cc0390149) (w 0xb7c27c840c814b 0x2c0c16a8412881b 0x6bc16b81a085ab 0xb7c11b82d50837))) (q (w 0x1adc24e82d3054a 0x106c5bb44518a7a 0x8dc34b8451097a 0x127416982a505be) (w 0x8dc16981610d6e 0x127435b8697054a 0xb0c00d0012 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(6,51682885673001),(8,981886984422400133),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,87971467542661),(28,98967322140813),(38,423372451980984327),(44,9076843046387410083975),(47,13825794191),(66,923348437818286213),(82,604186074244249544311061151885),(84,108902321440319556095613549205903391113220),(85,2150158273491421285300415744196626),(92,6510329936),(95,262472608248006018793879035925),(109,7342691439533838475398),(111,235),(114,8080475631340185878675),(169,3691421718),(171,1013431975708008608),(173,8449545647194900054152),(176,4575242938077166346281),(177,980480549788311002314281656356),(180,531488534885449778),(183,9372085538152712339582),(185,102265387180181),(186,680108418610380838),(188,9076622340864584368191),(191,21763099804354644795244548),(198,9076870067985376272585),(208,4353823459645763911687),(215,15089819494550180372486),(216,222108194734179),(217,218259904036963),(218,224307217989731),(224,292188911736049735178060709926),(231,10773132750418941878276),(232,10773348923201055662084),(233,10773348927599370608644),(240,810742502202318980),(241,1026915284316102788),(248,463926292795170823),(251,10846928735012546469894),(252,10847144907794660253702),(253,10847144912193109417990),(254,8634116660276118233255),(255,1040457421293019305),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(264,126456656355462),(268,119989023840511190087385094),(280,8194816467083355486296141260275716),(281,1315888263220311734383284708291571113030615061),(283,876585),(284,1108007568822427798),(288,5369102381),(291,17614319690372888063741565640026431525),(293,98531217785703672605704233),(303,73752924623199418436657316),(310,981901280825409620),(313,423364206113587226),(315,531454995955310607),(324,131407076245695),(329,17613731421257453758138504710075760644),(331,385041),(334,217710416355372),(344,11879645328),(345,1071984270166769830),(353,76473561164652604528902238),(358,100067639189659),(362,1010191112170163809142515974192),(367,6375989296),(370,4630847493),(371,34088551759894),(375,6715317457704702353462),(379,105014636109975),(389,563013732344234035),(391,125908377215123),(392,450577),(435,80273342496835),(439,5167947824),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368728071),(446,563005485335814217),(452,11953868503918762827780),(453,11953940561512800755716),(454,11953940565911115702276),(465,1026937276964864197),(466,954875284611965060),(467,1026932878649892996),(468,1026937276964839556),(477,12027664488512367419431),(478,12027736546106405347334),(479,12027736550504854511622),(481,8560329696078257004680),(490,963883583378350214),(491,1035941177416278150),(492,1035945575865442438),(503,8523620393),(504,8707894637619850805385),(506,14905541226987331518493),(514,14647174191377277050886),(515,1837537925522219101),(516,99515802632276),(518,307041169819196851096666898460),(519,8523395679379461947524),(521,15053020595190753755202),(523,923326993851793540),(526,932334193106534532),(528,6510067753),(529,986377388634980484),(530,454889953395015685),(531,119860593524899),(555,69824827482185),(556,69827176489054),(570,2150175605558518084890695901216785),(600,554007632735428646),(601,981902380739747986),(609,50583239688212),(612,14295793812),(616,138005085593748),(621,51682885550102),(624,108313439240333),(627,67708074096648892068585638),(630,122060220711062),(633,1013428127551529110),(638,309520677413154764727502954534),(640,522469789684899860),(648,139102516822173),(716,16913375373),(720,309520677154868823049275588645),(733,1062977070777794724),(736,1071984270166614182),(752,69825901404230),(754,572025879535558743),(763,53330475032593),(768,4280099535397795209252),(769,34088081924117),(770,9408979023552627589310),(771,1819483939761709074),(779,1139548161053564945),(781,13429788191944442740780),(786,130307430383788),(787,138554371571884),(796,13503584176538181550126),(800,139654017630414),(801,131407076245678),(802,139654017433774),(803,1144045712428351662),(812,54429382639636),(815,69825297277007),(816,69825297104947),(856,4280099542544755081293),(878,69826907979835),(879,772470551192227011810342507170034688536692214218575224838),(885,74357940935341591244529847),(890,572017632124526614),(896,414377899861377029),(898,17181941996),(900,1148536116574019782),(906,69826371108926),(907,76473561164711432159592610),(914,1153061708313116862),(915,9298185943824139460677),(921,1751936540138848260),(922,4280081520999218257940),(923,1769950938648330244),(924,1787965337157812228),(925,8412616116498780954676),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,7748447747163028619411),(932,3252489),(933,3350793),(934,8634107674520226177159),(935,723424706477507413392299113044679720851556571098286096388),(937,3252501),(939,3318037),(940,3350805),(941,3318043),(942,3350811),(944,3219749),(945,3252517),(946,3285285),(948,3350821),(949,9408911461862038323398),(951,3252519),(953,144294679154210597108698960016868626284550),(954,1769972931565568044),(956,1783483730447679532),(957,14352044320389790793794),(958,1819512527466643500),(959,1842030525603495980),(960,14499618272979467206722),(961,2515281263158786803703400460992540),(962,43985767292969),(963,37480611379034499618013212),(964,138550612820022),(965,3350845),(968,3252549),(970,3318085),(972,3187015),(974,3252551),(975,3318087),(977,14942340130748496445506),(978,756685010740740136),(979,14610298737421724516418),(980,968391031027835037),(981,125908377288905),(987,1013428127551512736),(988,262474119626695511910847709250),(989,3318109),(992,80273342496875),(993,15053110685878018850874),(994,1026900988382969956),(995,900800198816596040),(996,954843394345042004),(998,720658413684662407),(999,307042076661112988414421516332),(1002,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,819735405523927094),(1008,1035908187637710950),(1009,1008886589873487968),(1010,810728206269186100),(1012,968391031162069127),(1013,657604719426961424),(1017,238717171281338376),(1018,113811198795911),(1026,12839492374438441771036),(1029,15053034108739421585474),(1034,69826371133495),(1035,954862087519248519),(1046,486444289657053225),(1048,68726255427661),(1050,959366237304963204),(1051,486444288650321940),(1052,572022030775074854),(1054,5838921781),(1055,486444291267928132),(1057,34088551882790),(1063,56630687752233),(1069,9335011878529454473350),(1077,980480551227332701892322541600),(1082,138548934516764),(1090,2751758344),(1093,6510067729),(1094,16912711733),(1102,88859811120683203371794438),(1106,887309742778802308),(1108,531472588946726962),(1110,5838921778),(1112,9408893443614701092999),(1114,140754468642964),(1116,69824827285557),(1117,70126147096801536703266948),(1118,117571947095157761389420610),(1119,382851052867067933),(1120,959359089606967336),(1122,8486403092793753395252),(1124,982960057972650308992139182084),(1139,69826371084375),(1146,48855051561269917769169213553247305732),(1152,2251609936497483573855380341899308),(1157,69825297104943),(1165,88255274414892394825711620),(1167,172884047579944536523232365190066219761692),(1169,463922444504809545),(1170,463924093772251215),(1171,572025880072405054),(1172,69827377741879),(1173,51682885672982),(1174,7248412689),(1175,4612208495363965493316),(1176,69825297276990),(1177,14942340133497879494722),(1178,4353895510643671613462),(1179,463922444504735766),(1180,69827377766455),(1181,69827176489022),(1182,1153061708313116883),(1183,67624126308374),(1184,69825297047574),(1185,6308945975),(1186,531458844581601302),(1187,47832917008437),(1188,1148557009039925461),(1189,50583374045204),(1190,1148539965200285846),(1191,1153060607123661005),(1192,531485236082286662),(1193,14295908533),(1194,140754603188468),(1195,64987179143083960426365063),(1196,95043462333967462457727414593742225031099345015054342),(1197,73753182891143743537709225),(1198,74357498236005668642955430),(1199,1040449725517078678),(1200,572025880072536158),(1201,30240126828564),(1202,77078319285472674971369662),(1203,7933005284632488460420),(1204,1040449725718405270),(1205,1098995421161300169),(1206,7932955736241568268438),(1207,9003056070092773687460),(1208,69827176415287),(1209,9408852905719019782279),(1210,140204713083105),(1211,69827377872958),(1212,81919253839900),(1213,30240126607365),(1214,117111747322004),(1215,139105000128621),(1216,139104663273524),(1217,1143996227424780340),(1218,69827176415294),(1219,262470492037476332793191841836),(1220,1108003719121911891),(1221,134154848739476),(1222,117107921592453),(1223,1148557009979449525),(1224,139102516822164),(1225,3624304680),(1226,99517077045288),(1227,85765531172892),(1228,1044947826982305928),(1229,74356870952089780981727264),(1230,7181090856),(1231,959379434061930643),(1232,9408893424920318804130),(1233,522474188402360356),(1234,1013428127551529120),(1235,17181941869),(1236,1013396237888684168),(1237,572022030171070526),(1238,1139534415481462938),(1239,522464290582978580),(1240,140204712927445),(1241,69825901346878),(1242,1126021967331434643),(1243,75566866777478066511241399),(1244,68726255394893),(1245,69826907922487),(1246,1040445326731427912),(1247,905311496099233937),(1248,9003042549397011464325),(1249,69822679760934),(1250,8560320698775009566884),(1251,8043618173639522943122),(1252,90712930852902),(1253,8523218976),(1254,8523620400),(1255,9445881522749001547998),(1256,262468981064678267941168398340),(1257,463926290647785513),(1258,623995532908949338447685451972),(1259,623992510520599813130888511621),(1260,2150183033198643116711202311913476),(1261,572010484829143110),(1262,76473561146694288360972484),(1263,9335097462319832735908),(1264,531458844581601318),(1265,69822679785510),(1266,69825498578976),(1267,77078097897519443577815218),(1268,522476937181552708),(1269,69822679752751),(1270,604186074354943536044875022504),(1271,454892702644117542),(1272,572025879938302044),(1273,76473634987712128990462130),(1274,17614238560735380151456110419145769004),(1275,139102516822212),(1276,1026920778988101686),(1277,4161085472),(1278,1148555905367113890),(1279,6510329873),(1280,454914145604223049),(1281,8412616117598292582454),(1282,4612235521359306440781),(1283,8275537590727082831315641160974398),(1284,53331213467716),(1285,4353927053983474966566),(1286,9408965512754617892927),(1287,554006533089566788),(1288,454910296977907782),(1289,1130537659036631188),(1290,55528894308390),(1291,6641530481409864146996),(1292,720662261975359621),(1293,9335097462319832473764),(1294,887272903971323924),(1295,252559716987521837668862312452),(1296,4280081520999218651204),(1297,623968932482111630255734800404),(1298,436900846605959197),(1299,4827785482278566801817606686490711),(1300,5838921766),(1301,9445881522749001547966),(1302,8560320698775009263749),(1303,531472589483565078),(1304,68727664844892),(1305,1148536116573552735),(1306,125908376854661),(1307,9371909852130196578344),(1308,75566940623001156706558099),(1309,554659404659050865896937603208),(1310,7674566190327676371077),(1311,13429720619804935921701),(1312,64874877460518),(1313,68725987065885),(1314,1108007568553975958),(1315,936835043887792261),(1316,631423777755100320911433457798),(1317,923325895078477957),(1318,15905701936),(1319,9003056068993060470893),(1320,8523849815),(1321,1035926878865449012),(1322,125355601207437),(1323,495452589698629654),(1324,68726255534148),(1325,562996688168656916),(1326,9408915964908889538722),(1327,9076811512392852299974),(1328,1108009218089869510),(1329,118210789040275),(1330,9003074083391569952837),(1331,454910297112084500),(1332,531485236082286630),(1333,139654017376430),(1334,314470321470415540720478142508),(1335,531481386717470727),(1336,8781695141208258961583),(1337,69827377684535),(1338,554007632735428678),(1339,1153045213423935648),(1340,9076838540034976899143),(1341,563013731874275364),(1342,40136737955848),(1343,40136738152465),(1344,463926292795432998),(1345,1076430138118160478),(1346,69827377741886),(1347,69827377684542),(1348,604179122219459160635641446436),(1349,9076843046387409870919),(1350,562997787881611284),(1351,463918595878494230),(1352,554007631661555734),(1353,117112082825397),(1354,9076870067985376133286),(1355,609138439011874827515152629926),(1356,1144037465621381325),(1357,8781690634858913120422),(1358,118211795779765),(1359,1153060607928934560),(1360,1013430327111630998),(1361,1148541614467629206),(1362,360328106927792145),(1363,59378527240209),(1364,1819512526862622749),(1365,1143993478645424169),(1366,8523825239),(1367,9445881521099733065791),(1368,8560329696077853819015),(1369,1148541614467727510),(1370,69826236964912),(1371,9408965512753543889007),(1372,9408965512753543241791),(1373,743181909983658117),(1374,56631627399206),(1375,139104597409915),(1376,140752589160543),(1377,9002970490149545255045),(1378,100066028134454),(1379,138550680191030),(1380,1135007169977704471),(1381,9261364533069014925476),(1382,139105000063205),(1383,17047142463),(1384,4161011729),(1385,98966516506676),(1386,12080873597),(1387,16913301621),(1388,77380661434351023514378446),(1389,109963377180735),(1390,15302295669),(1391,140754603188437),(1392,824251100920053800),(1393,824257697989820468),(1394,85771571077136),(1395,1098995421160833093),(1396,806209208646557718),(1397,14315051745353585434628),(1398,563009333827960868),(1399,53331213451272),(1400,53332018831392),(1401,130307430383781),(1402,2150190453584585897409895756611588),(1403,9445881522749001416894),(1404,16039903280),(1405,69825498677280),(1406,139105000063187),(1407,572013784303329321),(1408,572022030372397118),(1409,15053020599039849799746),(1410,60479918178381),(1411,1130538760830238870),(1412,495452590638030889),(1413,1139548161053425712),(1414,53332488708128),(1415,9445881521099733065823),(1416,876592),(1418,4827785482278566801817604606115927),(1419,9298064316948259307644),(1420,14905536726140107472942),(1421,531458844581347347),(1422,1148541614736162970),(1423,53332421550112),(1424,522470889196527684),(1425,572010485097168925),(1426,727939572700668332718904606726),(1427,9445881522747390746814),(1428,144296839210555928168030771995941166981159),(1429,140754468896955),(1430,3691380768),(1431,604186376438693866780447096980),(1432,391858251249369095),(1433,68725181653069),(1434,1338775222962880103470760982626308),(1435,1148536116574019785),(1437,1144034165945630846),(1438,62871559003799854209179781),(1439,15905701968),(1440,77380586962747860722294825),(1441,69826236964944),(1442,134154714497093),(1443,125908511531209),(1444,563005485268770852),(1445,53331683303456),(1446,123314344747334449425301536),(1447,60480052568134),(1448,7859258841283918274708),(1449,68916630976875148285837469),(1451,36876591452319023630868535),(1452,30239724142614),(1453,9408965508355497582782),(1454,531481387455602729),(1455,572024230804594735),(1456,51682885648454),(1457,572022030170726447),(1458,292188911514702318741695545364),(1459,1040453574143393993),(1460,25390246441303524251942918),(1461,63778855886884),(1462,572013782222954537),(1463,30239858483222),(1464,923346236244992154),(1465,563005484933226573),(1466,4612208495364569530436),(1467,123314344747336099095494722),(1468,531481387455406087),(1469,35667112162800148460912676),(1470,522476937315917860),(1471,59380540940324),(1472,4353895526039519092809),(1473,70126220825214540153864254),(1474,860252403705200678),(1475,522476937315917892),(1476,522473088353935396),(1477,1153060604975808660),(1478,69826908086366),(1479,8523595835),(1480,262474118076966323544475885574),(1481,262463237744553761983627837444),(1482,1153060609606975597),(1483,4612208491514063855652),(1484,38387748641262869798314016),(1485,108312969494662),(1486,22542538678277),(1487,1026940575633997924),(1488,463926291520200745),(1489,8634089656273023344775),(1490,60480052568102),(1491,69827377766462),(1492,91812442480648),(1493,122060220833975),(1494,77380587606841781669765268),(1495,860257356004376670),(1496,118207567093831),(1497,9408947493956987895931),(1498,63778855886916),(1499,572022031244574779),(1500,579421832775745762476176982148),(1501,77380587606841781669765277),(1502,1819512527466668073),(1503,69822209974304),(1504,981902380337037398),(1505,968389382095954055),(1506,522468140417458244),(1507,531458844850053142),(1508,1040453574143418569),(1509,8560329699926614810760),(1510,1144052852139499615),(1511,8634058124478226407589),(1512,563003286043754525),(1513,70730573144651400432124101),(1514,119688342092277903713206338),(1515,572024230267830327),(1516,139650124464182),(1517,463924642386993193),(1518,110621361560689984376537134),(1519,68726255386672),(1520,77078245480477032680317118),(1521,609136625549340423124380074134),(1522,9297978721614351212598),(1523,563005485268770884),(1524,73752334255333115228864646),(1525,14295834757),(1526,563013732344234075),(1527,70126110207819738898301060),(1528,609136625549358428175966994566),(1529,70125962606845551457730696),(1530,1044949476249747589),(1531,123709018079327),(1532,9445872501803636400285),(1533,7674750867053080666247),(1534,83017289097254),(1535,8191322751502737924134),(1536,999917328266616967),(1537,633902378470239620021729198242),(1538,923325895078477969),(1539,436892599463739424),(1540,15089670863666976956420),(1541,127008023060627),(1542,531481387656929312),(1543,1067478469435760772),(1544,53331616145440),(1545,8560081976655523119113),(1546,56628540227631),(1547,4353895502396998729735),(1548,531481387455881295),(1549,109406776270916),(1550,423386197889835030),(1551,140202431144134),(1552,722992045518114597826852093956),(1553,3691298838),(1554,1076486768202145926),(1555,1076488417469587590),(1556,3691249681),(1557,53332622876701),(1558,553999385324347465),(1559,9445746397715132653728),(1560,7674638256168252801039),(1561,7416347802642181816360),(1562,53332622778385),(1563,122604070322238),(1564,1004367593928802374),(1565,454910296508121096),(1566,4990042279903893563866238705385620),(1567,609136020865038158979241525385),(1568,1044961020786016365),(1569,1067416890140016708),(1570,1108007568553951415),(1571,680108421227929682),(1572,53332622778400),(1573,59380137852945),(1574,7785431311700773118084),(1575,531481387455864905),(1576,1182076985717114726686936268536857535531229216),(1578,463918595744276548),(1579,51682885648406),(1581,172883050658942744867023392294504266973228),(1582,572022030170808375),(1583,756691059061342248),(1584,53332153073696),(1585,6510272592),(1586,572025878461734974),(1587,1108003720128938134),(1588,9445881507353221210272),(1589,122060220711095),(1590,1099004217455689929),(1591,9445872431974916202537),(1592,4280131069391414001684),(1593,53332153065543),(1594,1067478466751078548),(1595,34088551882774),(1596,134154714497157),(1597,8449631216137508806790),(1598,68725986992195),(1599,69827377815614),(1600,73752924623204367514050724),(1601,36876591452319023630835765),(1602,16040902799),(1603,936859236700815493),(1604,9445872501800079433876),(1605,117111478526085),(1606,12027736547755672788998),(1607,572022027553513494),(1608,86321596080261),(1609,8523218961),(1610,9408884439714182586569),(1611,7382573073),(1612,139102516387987),(1613,10133889077),(1614,1108007568822427783),(1615,7382630441),(1616,30239925518358),(1617,69825498636355),(1618,1108003719927611575),(1619,7933032307332180639879),(1620,1148541614467629239),(1621,68726255484964),(1622,1040449725517054102),(1623,572022029701234710),(1624,139102651064501),(1626,77078097838972647616594086),(1627,14610321265866765189166),(1628,905311496099233927),(1629,139105000063189),(1630,572008835158884401),(1631,1108003719927685270),(1632,6510329948),(1633,34087612186641),(1634,9445881518899099820187),(1635,125908377215124),(1636,1108007568553951367),(1637,4280099517803394138117),(1638,122060220784775),(1639,6510067760),(1640,6510010416),(1641,4612240024960007684164),(1642,53332488618013),(1643,77380661420849021262217422),(1644,572025878663061559),(1645,1139527817807634633),(1646,1139528917520589001),(1647,139102651064477),(1648,9335097462319832539309),(1649,9408979023553500029150),(1650,490936345016475718),(1651,125908377215157),(1652,1067469673342738564),(1653,609136020754357694537387278470),(1654,134154713989267),(1655,123709488226439),(1656,4353895502396998885398),(1657,14430150837),(1659,4990047236500344315685013342699654),(1660,73753035317191154398240964),(1661,8523726942),(1662,144296507045528899218114112860379381407750),(1663,9445872513894707339412),(1664,1130537661184376980),(1665,905316444572663956),(1666,140752589545632),(1667,20605184100368234344513846969725632540),(1668,122609573044256),(1669,1044945627622998087),(1670,3691421734),(1671,139102651064468),(1672,8301940153461960220805),(1673,531458844850053158),(1674,64875145912358),(1675,4353927053985891147849),(1676,69521499588933697965695072),(1677,4353927053986092474441),(1678,77078356151936474907336882),(1679,9408839397120100843670),(1681,531472588476825619),(1682,13503584176538181550119),(1683,19949194611137382822494212),(1684,10773348927599706152964),(1685,139652338819167),(1686,17047142519),(1687,14362787959),(1688,631419243840446821342454792354),(1689,563003286044188752),(1690,215421516141055859897210675204),(1691,5369094183),(1692,307042378892567893171361120322),(1693,122060220211335),(1694,19275956124392777173162765053535305764),(1695,1040455223679312073),(1697,4686004479955556556822),(1699,2576128491667288936085707345477676),(1700,8634089656273022886021),(1701,53332622811168),(1702,138549807513654),(1703,12876304794493026664514),(1704,531476438915366919),(1705,9298059812248247607377),(1706,1319590975911280644),(1707,247607956756593339174915981316),(1708,262460819745340580137078677510),(1709,60479649685552),(1710,1008926177124515936),(1711,262470492037476332790507159556),(1712,4353927053983005089814),(1713,122060220588179),(1714,4280099517803394310164),(1715,17047535735),(1716,1067448230181314708),(1717,999917325514866823),(1718,2150173130585465956269840052797468),(1719,549710364806472495737670254724),(1720,572024230805078095),(1721,3984951630218375274549),(1722,572004986935435337),(1724,8560329705974398263431),(1725,19949194611138482535448580),(1726,119687567288493311217205314),(1727,6510272567),(1728,5172633493308538258687149508755618),(1729,1067476821644779680),(1730,17614096571487847391846150224063021060),(1731,68725987065941),(1732,572025878663061566),(1733,119989097627488584571437060),(1734,109414628065353),(1735,454892702644117512),(1736,9076870068535266394247),(1737,74357498236005667501957255),(1738,531481387455733807),(1739,2150187984958800258232302042628102),(1740,3800484190580187258921),(1741,604186074281156559751379189928),(1742,531481384569970729),(1743,463901001410486280),(1744,53332488618001),(1745,3726625148993387438100),(1746,69825498677328),(1747,2150165700526935801809428260470790),(1748,2535571103424878000936832075251758),(1749,69822679662614),(1750,26391030702085),(1751,8523538487),(1752,9445881521099197178046),(1753,9408978988365301678134),(1754,122604070346807),(1755,2751635461),(1756,7248404551),(1757,8523218973),(1758,60150036978055297937506438),(1759,67793203943233542471120168365641449495),(1760,555361926702991462843680771187019614527511),(1761,4686004471159463534630),(1762,139102651064516),(1763,139102651064453),(1764,6510329929),(1765,140752589545629),(1766,1157563657800638679),(1767,414377899526103077),(1770,9408695262138332397718),(1771,572013783363805225),(1772,63778453209133),(1773,108312634040453),(1774,2251609936497372893390938420232236),(1775,224857241853998),(1776,1044949476249747601),(1777,2150190453584401461496005454520324),(1778,8523849822),(1779,14966317181),(1780,8523825246),(1781,1783483730447704105),(1782,3800484189480675614761),(1783,119688268305299409180672066),(1784,1319612968828518444),(1785,563013732344225877),(1787,69825901084731),(1788,1652879341253935148),(1789,1035941177416278183),(1790,97318457409577),(1791,2251609940426824538008949281472556),(1794,269902968825080357342314709038),(1795,59378795880496),(1796,14295400517),(1797,810742502202318997),(1798,563003286044237904),(1799,4280099542544754745349),(1800,69826908110907),(1801,4686004471161141469263),(1803,36876591452319023630835731),(1804,1013431975439237265),(1806,119988322814690197361541124),(1807,17613609726801645310645872814238875652),(1809,563013732344258651),(1811,14610393324560650289196),(1812,262470492037476332793191866414),(1813,563006585048834121),(1814,436895898468458528),(1815,262470492037476332793191866412),(1816,32039854985043497655377969),(1819,15089756444154457636868),(1820,262474118076930293647676858374),(1822,563017031416135757),(1823,52232104517700),(1826,1819524075560099884),(1827,572022030774878270),(1828,4612235521359440683085),(1829,1144052858918518944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d02169c06f07d1 0xb641c3880b0576 0x71c25f84c1106e 0x106e004849d0aae) (w 0x1a5c20d8b6b0465 0x12740e381a10012 0x35f429b42338d6e 0x8cc25e8b8909f2)) (q (w 0x3bc0d787390f7a 0x68420d80f301ea 0x1a5c0b081c716d6 0x34004849d0d6e) (w 0x8ce08f80d682c3 0xf9a0b0c32302c1 0x173a20dc3b300de 0x155c6f7445183de))) (q (q (w 0x2a3c1ef88f489ff 0x1d0406a83df89be 0xc303457d8716 0x1d9c3b8878f0afa) (w 0x1adc3d1877b0826 0x130421885010012 0x155c24e8697097e 0x8c63b382308c0f)) (q (w 0xe2c226844905a5 0x68411887950f46 0x10c430380070002 0x1a5c25f84c10a02) (w 0x34004849d0d6e 0x35a118c23702c2 0x88a06bc14b023a 0x1d0401780291552)))) (q (q (q (w 0x1e8c209878301ae 0x5a400485570862 0x3428086b70462 0x127434b84bf0982) (w 0xe2c3ca876681af 0x11c02783e91236 0x4226844909be 0x246c02784de8297)) (q (w 0x27643b383b300de 0x52e000814b0f46 0x140425f843101ae 0x1a5c11881690982) (w 0x1274004800d02c2 0x35e00685470d6e 0x34a426f83b90495 0x369c0d0841b0246))) (q (q (w 0x1d9c3cd80ed01e2 0x12743d187810f06 0x14bc20642318976 0x155c11b82a50462) (w 0x8c635b800909f2 0x221a169c12d0fa9 0x52c6af43b38f12 0xf7a1dcc5510aae)) (q (w 0x276406887670ee2 0xb41dc89330296 0xa941b785510aae 0x2435b823706df) (w 0x1a5c24e8231097a 0x151c06b8161001a 0x1dcc6cb40d7801a 0x22b426f81ef057e))))) (q (q (q (q (w 0x127409285571452 0x5ae0b583648463 0x28a40f682370461 0x130421885010d6e) (w 0xf7e24e8697097e 0xf7a303c11f1635 0x180c69347738012 0x7b400482a51b5a)) (q (w 0x1adc19f8a290c0e 0x187c0f047738ee6 0x1e3615286548eef 0x35a3c9c9c90b7d) (w 0x35e00681610ee6 0x275a126c0df0499 0x37c4ea477381be 0x1eb606f89a08f2b))) (q (q (w 0x6a00ac0df0029 0x37c00f401b81be 0x209e06f88b0803f 0x2ee2458c0df17a5) (w 0x37c3a648d781be 0x23d606f8c028e9b 0x1c5a489c0df1745 0x37c6a4471781be)) (q (w 0x275606f8bce9343 0x7f24ebc0df1b01 0xaf40e040df81be 0x7f613786388383) (w 0x74a4ecc2571649 0x151c006425984b2 0x220c17d889a9553 0x13c023891a9627)))) (q (q (q (w 0x1dec3b2844d09be 0x3dc58987510eaa 0x1d5600480070002 0x252a36cc6d916ad) (w 0x543f247658a46 0x2c9617d88949237 0x58400686b706dd 0x1a5c24e84bd0012)) (q (w 0x8742e281b086df 0x1bcc5de81d30cde 0x1e8c3b18317064e 0x34c26f844d1bde) (w 0x1a5c24e8d271af6 0x13e400481610d6e 0x36dc0d8c52d001a 0xdbc27c852d0eaa))) (q (q (w 0x58400686b7093a 0xdbe0b08b130652 0xcfc51486071669 0x1a5c24e84bd005a) (w 0xdbc00481610d6e 0x7b451446f38652 0x1bcc194836f0362 0x137a0d8c2371b6e)) (q (w 0x4743c8857d0e9e 0x1e9c20987670ee2 0x52c2ab89330772 0x13040b086b70012) (w 0x2a343b2800d0a02 0x1a5c0d884bf0a5a 0xb94260414b893a 0x52c24e86970362)))))) (q (q (q (q (q (w 0x1df20a5c1611626 0xf7c0a542e5867a 0x35c00680090362 0x88402384de81af) (w 0x6c65948b7a8297 0x68433780d31a4d 0x140c71185a50b3e 0xf8432a436f8012)) (q (w 0x165c44e43b98442 0x4012802b1c1e 0x6c43be43df81ee 0x1bbc30c866f0582) (w 0x8820d8c5970b52 0x1d245de829700ee 0x2ca43d387a3130e 0x137c22682c19b2e))) (q (q (w 0x15f6004800701a2 0x2ef422681e90295 0x1d443ab877b0e7a 0x15f400480f71a4e) (w 0xc5c1c3832706de 0x12744a58a01097a 0x58400686b70d2e 0xb020a5c0d71062)) (q (w 0x6c40e183170012 0x1e8c08e84df1b2e 0x155c00384f90012 0x3435b8697093a) (w 0xdfc1c3814b1062 0xc5c5de41e981ae 0x48c0f884df0496 0x1e9c3d1879d0e72)))) (q (q (q (w 0xdfc0f485570d6e 0x20c4004849d070e 0x340a584f901ae 0x6c42d085a683d3) (w 0x1bdc2d641b18b2e 0xdbe10b83b88583 0xdbc1108d250ca1 0xb042d08317177a)) (q (w 0x1e8c3eb81b11b2e 0x34406984df089a 0x6c627c86b7000e 0x13fc3a9876f07bd) (w 0x12740f484c10362 0x20c400481610d2e 0x1564006814b01ae 0x5845898329001a))) (q (q (w 0xb062a88d968363 0x2e5a1b7c349130d 0x365c1bf836f0386 0x137c0f381ef089a) (w 0x1c08f8d230c0e 0x2435b8697093a 0x13e406b81b11062 0xdbc45443b9801a)) (q (w 0x6c441880090d6e 0x2e740f3855701ae 0x68430c866b1a4e 0x58435b85ad0b56) (w 0xee400684f90012 0x12740f484c10296 0xf7e34b80d70362 0x3dc26f88bd0ea1))))) (q (q (q (q (w 0x13041ef802b1a6a 0x52c27c83b903d2 0x3435b8697093a 0x6c4418800902c2) (w 0xa4c0b1414b81ae 0xc7419880090e72 0x1e9a0b1c6b70342 0x3441885a51c46)) (q (w 0x3c40b180090e72 0x280425e8a5b01da 0x127434b814b0a62 0x13f20f4c1b101ae) (w 0x59c0b680a904d6 0x79c0f4844908aa 0x3400487390ef2 0x1adc2d186d90386))) (q (q (w 0x3b407881630b4a 0x127425e8a0114b6 0x35c0d8814b0a62 0xc2c59840a98d2e) (w 0x3c40b185a50152 0x296c50084bd01da 0x1a5c24e814b0a62 0x22b2054c0d70362)) (q (w 0x8dc054414b8cd6 0x7bc22682c08153 0x1c08f8d2309be 0x1e00486b7093a) (w 0x242ab85510f4d 0x15441b74163870a 0x70c226824b04d6 0x6840f884df05ce)))) (q (q (q (w 0x1e7439c812703da 0xe1c00386b702c6 0x280425e83850012 0x1e06b849d0d2e) (w 0x1c1c2208d690c49 0x5841d941638302 0x7c3ef416d8152 0x2aa46d941b1802a)) (q (w 0x5b60b68bd905f6 0x18a42c4846d193d 0x222439586cb19c6 0x5b443e888710e2) (w 0x2aa4054853b02c2 0x5860068559001a 0x1ac20b6c01f0fa9 0x1a5c24e87830296))) (q (q (w 0x2aa405480d70012 0x2a600684f902c2 0x35e37086a902c5 0x5400f801b0fc1) (w 0x584003800c8297 0x369c11884c0800f 0x2a430381ed0a5e 0x12742ab833f1452)) (q (w 0x58400486b70d2e 0x8dc006800709f2 0x362f683f8800f 0x6bc054c2b71661) (w 0x7c00d891a82c3 0x5400f87a482c7 0x8c63708cfe83d3 0x1dfa0b0c49d02c1))))))) (q (q (q (q (q (q (w 0x25c021426b857a 0xb06191889e8527 0x181c07b436f90e2 0x104c19f83290eb2) (w 0xcf417343b98d6e 0x349c3a880530e7a 0x1dfc0da43df81ee 0x19bc19e859f0b8a)) (q (w 0xf7c06986071a46 0xc9c1948d3509be 0x155c1dc85031c46 0x181c71b84de836b) (w 0x104c19f81251452 0x22b21dcc5570aa2 0xf7e34b8e490cce 0x1400381b51325))) (q (q (w 0x127425e802d059e 0x1a5c35b83171296 0xb8434585bc88ab 0x215c0eb86ad0bde) (w 0xdec1ef8897111e 0x3ac0038455070a 0x127425e83791296 0x17ac4b741d78d2e)) (q (w 0x75c17f886c88ab 0x6c0b641d7800e 0x75c1b7416d802a 0x13f419181b489fb) (w 0x12fc25e802d000a 0x1a5c35b8317093a 0x6d41ef836e836b 0x17140fc41b583ae)))) (q (q (q (w 0xc4c18f877c86df 0x227c41e888687bf 0x203a0dac1d7036a 0xbec0da41d78652) (w 0x13f4191885489fb 0x13f60da82fd000e 0x13f427fcd4d10d9 0x6d600381b505c6)) (q (w 0x264a27ec4850ca9 0x1b844c7457d800e 0x1c43788630b3f 0x16860da854705fe) (w 0x18922e2c3850771 0x60438380990136 0x46468584de8c33 0x1bce0d4858c8ddf))) (q (q (w 0x2254079872b1026 0x168425f853b10e2 0x151c0da849d0d2e 0x218c39586f28e93) (w 0x12742e2887e8e9f 0xb400286b7107a 0x1a5c2d084bf097a 0x1fba2e2c749093a)) (q (w 0x1d460c981ad1852 0x16842a3887d0e92 0x17bc3778d028eab 0xdec1dc46ef8122) (w 0x21543aa86ef10ee 0x3ac00280070d6e 0x12fc25e802d06f2 0x1d2424e86970b42))))) (q (q (q (q (w 0xee63a4883d0b8a 0x22842e2c83d1111 0x15f21dcc5a10772 0x218a2d0c3b905c6) (w 0x1f9a377c00705fa 0x64c0d481ad15a2 0x1d3e3a7880e8e93 0x252c2d080f305fa)) (q (w 0x6d429d80070a8e 0xbf443741b58772 0x6d600383b9036a 0x2dbc13a86f70ca1) (w 0xbfc43143b9930e 0xee22d0c547000e 0x28a445682bd064e 0x494296855709f2))) (q (q (w 0xee600281b50afa 0xbfc003859f10d9 0xee617d85a10772 0x104c1938d3704d5) (w 0x11b42ab8a29115a 0x21f440881a90b16 0x14ec29185310a5a 0xee443981b509f2)) (q (w 0xee42a3887c84d7 0x8c639582308b3f 0x16322d0c3810981 0x167c39587518ea2) (w 0xee429d826b110e 0x1c17e885484d7 0x9ae1dc826b10e2 0xee607c81030fc5)))) (q (q (q (w 0x151c2cfc6ef1129 0x2b42377c26b107a 0x20a43958af7066a 0x204c3f386cb0646) (w 0x14ec0c981a9035a 0x1d5e191826a8eab 0x227c3acc72b0b19 0x1bbc3aa853b0eae)) (q (w 0x386442e476584d6 0x8c443647678fda 0x10c426080eb05fa 0x1d943ab85570f06) (w 0x13e40038697093a 0x1bbc3aa80090ae2 0x1c4cb81b504d6 0x19ba3aac26b0642))) (q (q (w 0x1cdc3e1876d06de 0x130407a80ef02c2 0x137c1a783490862 0x4944a3878305da) (w 0x1c35b87570aae 0x1bbc2b881b509f2 0x1415b849d0152 0x9ac34b875505c6)) (q (w 0x19bc2d181d082c3 0x1d0439987c30ebe 0xc640b2832b0466 0x14c44b184c1005e) (w 0xadc002816101e6 0x9ac3aa82e30152 0x1c35b8697093a 0x2282054c1b509f2)))))) (q (q (q (q (q (w 0x1c437816185fa 0xbfc43741658152 0x5942e280a9000e 0xdfc36f40a98152) (w 0x1c7a0b2c6b70d2e 0x101c33741b588c6 0x33f2119c7410b46 0x127436f83ad02ca)) (q (w 0x59629186b70d2e 0x130416c8ccb0465 0x7c00d80208467 0x4944c9426b802a) (w 0xd26054892b000e 0x534139862f0b95 0x196415c831f130e 0x6bc260802f05b2))) (q (q (w 0x2c0c39c8d970eba 0x318c08e886b088e 0x13640288009033a 0x24ac24e86b70d2e) (w 0x330429285210a2a 0x1364495805102ca 0x33041a4849d0d6e 0x223a0b2c0090152)) (q (w 0x2a4495427385fa 0xb4c44f434f824a 0xdbe17e889485a7 0x5942cf43ad90c6) (w 0x167e3148c96880f 0x2a44958125080d 0x1c9c0ff8914880f 0x1fb40d489be83ff)))) (q (q (q (w 0x1f9a2d1c80f10ba 0x219a2e2c1a9035a 0x1df41d8830314ba 0xaa414c82a10b46) (w 0x35a447a86290ca2 0x1cac0d487050c12 0x20bc42b886d101e 0x1b7e0d489968cb3)) (q (w 0x25d2377c29707bd 0x8c440947278d4a 0xbf407980eb113e 0x46400386590dbe) (w 0x1cfc07980eb0646 0x24077805101ea 0x127435b84d9024a 0xd2420380a91256))) (q (q (w 0x1b7e190880e8cb3 0xc840d48007132d 0x7a600d81e88eab 0x1d3c42e856714ee) (w 0x1f4c0fe474f8e56 0xf7439b864f0caa 0x13dc3a783b10702 0x1c143048db90f06)) (q (w 0x12fc21880510012 0x1cac34b86590982 0x1364191800710da 0x2a4495849d0d6e) (w 0x59620381650692 0x4740b2815f0dbd 0x2a44958755000e 0x6c20b2c349080e))))) (q (q (q (q (w 0x29dc2b082fd0036 0x9cc3958c690b1a 0x7fc44f41b19a9a 0xbf43938a0283fb) (w 0x6c41ed83b103fa 0x59424e84c10756 0x1adc26c83230eaa 0x127432c84070152)) (q (w 0x355a0b2c6970692 0x258c119802f063e 0x13040b282b7023e 0x1441918659097e) (w 0xd24004892b09b2 0x1c35b8697093a 0x18bc32940a98152 0xcf414c836482cb))) (q (q (w 0x21bc1a781608363 0x1564054c0a9000e 0x7fe30485ac83fb 0x1c42119c3811b09) (w 0x10b41f543498c66 0x116436d8782869f 0x26ec2be4407876e 0x25da2bec0a90d6e)) (q (w 0x18cc32846599c8a 0x3bc07a8b928dbf 0x1d56191857c8e9f 0xd3e5038075069d) (w 0x340c44783470dde 0x1cfc3a081a90e8e 0x3d402888130e6e 0x136407580ef01e6)))) (q (q (q (w 0x127449581190982 0x2a400386b70d2e 0xbf400481fd0afa 0x24ac05f84c08eaf) (w 0x127417e8757112a 0x2fe0fe857d0d2e 0x3d402887411b7d 0x24ac26084d901de)) (q (w 0x1adc34b849d0012 0x1d5e0fe857d0152 0x1d761908347123d 0x1364054843106d2) (w 0x15f40fe849d0d6e 0x1adc26c83dd18c6 0x1c521eec1fd093a 0x1e8c18f8e4514da))) (q (q (w 0x1d961db843106d2 0x1d963b28c731b2d 0x1f0e3aa83dd017d 0x36540fb876f0f4d) (w 0x26cc41c85970a3a 0x226444b83b7080e 0x1441fe85ed0bde 0x15c449584d90756)) (q (w 0x2a400386b7093a 0xda41bc875503fa 0x223c04880bf0862 0x1d92203c2fd0f86) (w 0x14542188369171e 0x24ac26c875580a2 0x12743e18407112a 0x7f42be80a90d6e)))))))) (q (q (q (q (q (q (q (w 0x141a05fc2fd017e 0x8cc5038667030e 0x12f41bd8d7512b2 0x136402881af01de) (w 0x127434b84bf0d6e 0x101e39f86ee830f 0x2252283c1a91a05 0x61c44785071982)) (q (w 0x46407580f31026 0x7f4054892b1296 0x15f405f82fd0012 0x1bbc3a3834e817f) (w 0x6bc39f8737068e 0xf7426080ef01ea 0x15f405486970646 0x1adc26c805110b2))) (q (q (w 0x1c05f892b093a 0x101c2d1434f83fa 0x22fc07580ef01ea 0x46442c86970982) (w 0xf74218875c87bb 0x21642be80a90646 0x127435b84d900a2 0xd3c2b881fd1256)) (q (w 0x168a1a7c0bf000e 0x3d439f81870dde 0x12fc07580ef01e6 0x15f40548697069e) (w 0x1364028811910b2 0x2fc495849d0d6e 0x742079c1fd000e 0xaec3b482d904ae)))) (q (q (q (w 0xe041bf80ab16ee 0x145434b849d1aea 0x2a43ab87550976 0x24ac35b84d910b2) (w 0x1274079886303fa 0x2ae00380bf0afa 0x15fc2bd81af1b81 0x218c05584bd097e)) (q (w 0x15f4054869701e6 0x1adc26c805110b2 0x1c05f892b093a 0x10b41f240ab83fa) (w 0x15f445c80a8817f 0xbfc44140a98156 0x2ae054800710d2 0x127433782b71339))) (q (q (w 0x17f42ff86b70d2e 0x1e05580070152 0x177a054ccf70bc5 0x10c43c140ab94d6) (w 0x61e0ea8a1a81e7 0x29d20e8c5471981 0x149450041d58c56 0x1c4431485de83fb)) (q (w 0xd3e4ef83a48577 0x33a21eecb5f0dbd 0xfe2de85b9007e 0x172a24ec2670499) (w 0x36a2283c62f03e6 0x6b43f7457d8c22 0x1d5634e84bc8b47 0x19423abc6631a79))))) (q (q (q (q (w 0x1e523aec6550896 0x1b1c6714765874a 0xa6436f47698c76 0x1f4e57c85de8f87) (w 0x178241cc6290565 0xde4620486b8762 0x22f631889869153 0x22fe296851b130d)) (q (w 0x20e247ac1cb130d 0xaac12648398756 0x3cc25f42ab855a 0x11b41f240f38982) (w 0x246e1548c4a855b 0x26ca172c33705c9 0x11e43c1491f868e 0x251e1b186549257))) (q (q (w 0x37aa4a5c64912a1 0x227644e82230ede 0x20da119c3690465 0x29545094959934e) (w 0x263e3608d1692df 0x1d5a4ddc6a31905 0x1c5438986330c62 0x1ddc2de47578dba)) (q (w 0x178a3bbc6a50b6e 0x76422a4a0780c6 0x2ac2f14a138732 0x286e33184588157) (w 0x7c00a801b0f8d 0x296e4dd888294ab 0x20e24eec39113b9 0x1cfc1ef483983ca)))) (q (q (q (w 0x29b60f38a1494bb 0x29d637f868313d9 0x1e3253bc42f0f9d 0xe0439f4a8d8c12) (w 0x2bde53b8c9e9553 0x4c0db834f0eed 0x2be63868652869f 0xf7a589c3e1193d)) (q (w 0x18f45384b318532 0xd0c202829c966b 0x2ce63168dfe880b 0xe44247809b0885) (w 0x1242024b558c3a 0x28541118405863e 0x2d5e0e382a506ca 0x57250cc1031431))) (q (q (w 0x143c2594b6f8a1a 0x1bc11040e781ce 0x8c60d4823096f7 0x6325cbc5691a3d) (w 0x1ab45dd418d8d9a 0x2e8e3628d22973b 0x27c25dcc6b312c1 0x1b1430349f18d26)) (q (w 0x2eee0d68e188c0f 0x27425e7c6bf191d 0x2469349d186da 0x300e3508cca97a7) (w 0x275a614c6c11a35 0x1b345f149d78d96 0x5fe004817e97c7 0x1142620c0091af5)))))) (q (q (q (q (q (w 0x1a7c70744518d86 0x29ee34d8a7a9897 0x2fa2283c6c30a0d 0x1a745024be98d5e) (w 0x314e35f8dc2940b 0x15f2537c6c514dd 0x17e4702457d8bf2 0x2ce62fd8b3898b3)) (q (w 0x1ac2634c69f0b55 0x1acc6a146b18d3e 0x2ca61b58b2898e7 0xb52641c4491c25) (w 0x2c4420642d586d2 0x10365b58d3c86d3 0x2fe262dc6bd18b5 0x1af46414b9d973a))) (q (q (w 0xb5658882d497f3 0x1772533c37f14cd 0x1c46af4c8388b6 0x247a659c479191f) (w 0x1b8c3814cc18ab2 0x19ec34382f89997 0x33d603f83fe99d3 0x5267bc25b0ca1)) (q (w 0xf9a67ec48d090e 0x18e2659c3e51966 0x2a2c38a4cff9bf2 0x342e04081469517) (w 0x31d40c0896f0e0d 0x20e438a496f8d52 0x20e62a289db18a6 0xe9268bc6d31559)))) (q (q (q (w 0x136268dc3ed086e 0x2a2e1a385591516 0x297268fc3cb06e5 0x2cac1264d2181ea) (w 0x19d43814b2b8d52 0x4645e74d238d06 0x323427d84d89a4f 0x7ea27dc79f0f46)) (q (w 0x10141b241fb8092 0xf42644405854a 0x1dde4e287771a53 0x34d62cd85e9072a) (w 0x28b244ec1a11139 0x377269ec3a11a52 0x1bd42518931089e 0x2e3c6a584dd09b6))) (q (q (w 0xb0a37ac6b70a8a 0x2efa6a0c6090c92 0x2cc41b24bbf8522 0xd226a2ce451663) (w 0x4440c04d49868a 0x34d44104111812e 0x71439f4d4d9032 0x17a44e24d5787be)) (q (w 0x18cc6ab49c58b36 0x1564333871505b2 0x48c08e8183155a 0x60e15286991396) (w 0x2a4655685591521 0x28b62cd81d91459 0x16ac2d484331a8d 0x19ac16886610692))))) (q (q (q (q (w 0xae616c82b90cce 0xb4618a83250ef9 0x16a66a2822f07bd 0x15142d4847309f5) (w 0x1eb416482f88b53 0x351e1b18b0a9a8b 0x35926abc47d18c5 0x10a44c346a18d42)) (q (w 0x359623e878c9abf 0x20e62a289311071 0xaea6b4c3ab07cd 0xaee33d86830da6) (w 0x1a1c3698a83144d 0x1af45d786bd0d06 0xa8c1114a838da6 0x6c00f8370975f))) (q (q (w 0x35d61d0839b084e 0x22c400f8375099d 0x22c6213801b002a 0x2a0a6bbc3a71a01) (w 0xa941fa4d7b8ab2 0x186404d8d7687eb 0x35de35381810222 0x7a526c2791499)) (q (w 0xd40624d7d936a 0x13726c0c3a70076 0x18547134d858946 0x37ac23c86550ca6) (w 0x48c46446158f4e 0x150c1de4d978e72 0x3443cc8c5709be 0x1dc0bf8745094a)))) (q (q (q (w 0x36b410e82230092 0x1de35b8617054a 0x1e322a1c529130d 0x1bfc2c9860908da) (w 0x24c436d8c5a8f33 0x351c1b08479130a 0x156454189cb18b7 0xbf440782a5063e)) (q (w 0x20ac01088250412 0x3f435383210012 0x207a541c1070216 0x5e415c4da78642) (w 0xc7c35081c7056a 0x1a6417e880f1a9a 0x84412812d0412 0x1b3c35b80091056))) (q (q (w 0x71c69a87c482f3 0x5e269ac7a50f8e 0x42c0838a830642 0x2a420bcc0eb01fa) (w 0x11a42c54a838232 0xe844d088b1147a 0x12a4264839d0076 0x22943e648b18996)) (q (w 0x1f9c2e288b10042 0x203417e880f14fe 0xde426584ab07b6 0x16bc3e947cd8992) (w 0x1fac65d8d770c12 0xdd41528a7f0372 0x1a2434283db0f4a 0x162a3e9c3790956))))))) (q (q (q (q (q (q (w 0x179c2368d7508ce 0x16402d83eb0bea 0x4b4104814700d6 0x13241bc83db0d9e) (w 0x35de01d81809a9b 0x1a243678d4d0fa5 0x1f340d48d7705fa 0x132435384cb0952)) (q (w 0xa9415487ec8f9b 0x1f3619087cc8fa7 0x272c369831f18b5 0xa9462dc559155a) (w 0x1a9c00482fd10c6 0x5e43e6890511fe 0x1a4235826a8f9b 0xf2c1c782090bce))) (q (q (w 0x1b3c40c802100fe 0x34d444287a484d7 0x17d42d78706910b 0x1b3c3538cb900b2) (w 0x51c03588850352 0x1a14264826b0352 0x264425484ab0d12 0xd44d4881884d7)) (q (w 0x9ae264826b17d6 0x236a442ca910fb5 0x4b44428beb1522 0x1adc17e826b0232) (w 0x5e43e689910956 0x1f36235806884d7 0x22d2135c32104d5 0x5e60bc826b0e5e)))) (q (q (q (w 0x9ae1e887cd0bcd 0x36ea3e6c19506c9 0x25e417e8855054a 0x2a2a442c889000e) (w 0x216c1d082fd0bea 0x126c41986cf0fca 0x13244c884ab0d12 0x32e46a688769517)) (q (w 0xcd415283650326 0x82417c899305fa 0x1a3434484a91516 0xb8c35b88851322) (w 0x5e443e88890d9e 0x31e424d8cae910b 0x2224442811915c6 0x5e635b86a702f2))) (q (q (w 0x204a442c3210041 0x32be6d78a8b8642 0x32bc69ac3211055 0x1f6a6a6c107195f) (w 0x2b926bbc7df1172 0x6b40d48acf15a2 0x2b9604381470326 0x9ac00d843d0e0d)) (q (w 0x2b946bb820100fa 0x1a1433f84c90d4e 0x264425484ab0d12 0x2b960bc83011a9a) (w 0x21c2657c1a9195d 0x2b946bbc8891b5e 0x134c09b4ae582f2 0x4de6a689910956))))) (q (q (q (q (w 0x36a621b845f0035 0x137429d8caf0b15 0x19403185e71b52 0x126c34484a9026e) (w 0x35344c884c90cfe 0x2b9408c81790d6e 0x225209bc1791aee 0x4dc43e89051172)) (q (w 0x345c381413782f2 0x19fe0758ae682f3 0x2a0a572c3a713ed 0xd8415c4a838d7a) (w 0x1ac0a380eb080a 0x240e389ef0446 0xae6152831f0d7a 0x2407581831521))) (q (q (w 0x23ac35e82fd10be 0x179a0c1c00711ca 0x16c46587f90b3e 0x1a3a202ccb900f2) (w 0x10143e482cb1af6 0x1ac073822103ca 0x1b3c269814702f6 0x60c5418031054a)) (q (w 0x170c15c88e10b36 0x2a0c171869911ca 0xbf442f881b11d6 0x23820c1c0070642) (w 0x217c0c186a50572 0x1a6447285c305fa 0x1c4758a8305c6 0x60e003813710f2)))) (q (q (q (w 0x23ac0c18daf1121 0x29920c1c007026e 0xc8440d42b98c12 0x21e40c184058352) (w 0x60e003813711be 0x131a35ec1071911 0x33c2532c6a70952 0x19fc4164a83856e)) (q (w 0x126c3348a888cff 0x8ec11f835a9513 0x2b9e1bc882c9523 0x133a657c685098d) (w 0x16aa65cc5bf1c16 0x2b922d5c1c90706 0x179a572c6a718f2 0x18fc1038cf187a2))) (q (q (w 0x18fe22f85dc840f 0x1fb2572c68515c9 0x253c57240c7818e 0xdd2572c6a70e06) (w 0x159c3b44d17884e 0x22b43368a8e8ed3 0x14a42c14a8f824a 0xd926a6c4770a53)) (q (w 0x35de168833d0522 0x1cc5d74d7b8f46 0x51c2558c4c9b67 0x2da46374db78996) (w 0x68406880071a96 0x25640758a8918ae 0x71c35b86950d4e 0x6865f58db681a3)))))) (q (q (q (q (q (w 0x1a545be82151749 0x2a2635b8b98842b 0x2da655a862b0429 0x256235ec6bd101d) (w 0x276a33fc6a70cfe 0x261c27d84a300a2 0x93412786f51c8a 0x219c42b8a27040a)) (q (w 0x11644b883350c52 0x1b4c37287130e1e 0x1c0c69187c30d0e 0x352c6248d411512) (w 0x216435b857f0b02 0x1b965c78869105e 0x1b940c981a30d79 0x134c56f886f146e))) (q (q (w 0x1e8c16846bd8d4e 0x22245ce882b0a32 0x243c463827901a2 0x1c0c30486e10ca2) (w 0x352c62484730e0a 0x8dc353857f0b02 0x1942068c2a506ca 0x151c06846f584f2)) (q (w 0x1e8a068c19d0d7a 0xfd66a583f51646 0x13ec3c3877113b1 0x276c26e80510b52) (w 0x11641fa8d070946 0x1c4c4b8835f1892 0x352c54487030da6 0x1bb45df857f0b02)))) (q (q (q (w 0x328c35e86a7000e 0x15145c786b7171a 0x1362068c19d01a2 0x1c0a1b5c36b06da) (w 0x236c1ca83f5995e 0x16a635385471892 0x311a35ec6d31729 0xa9c32a47718936)) (q (w 0xfd635383f493b3 0x276e353895510dd 0x16a2513c6a71759 0x3440ce86a712aa) (w 0x151435386e481a3 0x34606883ef033a 0xfbe22c86bd1569 0x1a142f983951971))) (q (q (w 0x182437f8a750d06 0x16a635385c3156a 0x194c217832b0f9d 0x1af63158ab511ce) (w 0x1b9637683ef0aaa 0x74a51bc13711f9 0x25544824a75804e 0x1032544c0d10d4e)) (q (w 0x18ac2cb81eb11ce 0x81c55a88fc972b 0x4545958d5d0fc6 0x187433d86e30202) (w 0x348c51386090c3e 0x211c35387050e06 0x4563158d608203 0x1c0c30486850cfd))))) (q (q (q (q (w 0x34443186a70e0a 0xa941a087cc840f 0x2c945ce881f10c6 0x2a2447d820710fa) (w 0x2ad451b420781a2 0xa94544870b0c12 0x1c1406882cf10c6 0x19fc080887c8cff)) (q (w 0x34443182a51512 0xc8442a40d1840e 0x4046bf89948203 0x81e23d85288203) (w 0x203c08381a70c31 0x1b8430b87ed0202 0x1a9c2b880d10e5e 0x232408e8d968203))) (q (q (w 0x14e66a785388a53 0x19fe26587710341 0x1dc6038838315dd 0x25423e6cc751975) (w 0x261a1dbc62d076e 0xd943708707149a 0x11cc3978325062a 0x160428c82a5046e)) (q (w 0x1a9c0d18d4b0afe 0x24080857101a2 0x19fe0d3867e9193 0x71c41b85c700ed) (w 0x1de1528651142a 0x70c5bf84fb1631 0x194413c80770f0e 0x137438380510c12)))) (q (q (q (w 0xd94251830509b2 0x1c37685791a0e 0x11f415280090d6e 0x1b8438586a703a2) (w 0x3443978c63046e 0x11ec08088c90ae2 0x11cc631407798c6 0x2adc328407780ee)) (q (w 0x1de2a380769193 0xbec3d182e5112d 0x74445989090a32 0x21fc1928b0b08e6) (w 0x1a9c0d1832106ca 0x15c4068872f0dc2 0x4060808077054a 0x1ffc08381a70f99))) (q (q (w 0x208437086a70c2e 0x15c4068872f0202 0x11ec631407780ee 0x339c3bb407780ee) (w 0x41c2644101872a 0x16ec2cd85f28eef 0xde430481bf0b7e 0x1cc55286550446)) (q (w 0xf9a459c3db054e 0x248c1d8849b168a 0x123c24481e8932b 0x20ac1ca8776944f) (w 0x151c6244a3791b6 0x14f428c857e949b 0x1dfc3e786f49513 0x11cc1b28325062a))))))))) (q (q (q (q (q (q (q (q (w 0x352c2c082a51606 0x151c46a8a890dda 0x1dc2ce8a4d10ba 0x120c3f546f58012) (w 0xeac1fd808d00fe 0x2fac636849b09b2 0xe5435b858108da 0x1bd4544c547061e)) (q (w 0x87237ac0770d4e 0x1cfc552c5c7038a 0xbec43b83df09f6 0x2354004811d15b6) (w 0x1824328827900a2 0x128c65d84dd09b2 0x23541528d0706ca 0x352c624847310ba))) (q (q (w 0x1c376857f0b02 0x1b8437a80090d6e 0x151c2b880d10e5e 0x67403b86a71512) (w 0x13ee31588e680ef 0x2e344e58b6305a1 0x1e8c0d882d08deb 0x2ade10989929513)) (q (w 0x35fc10983211325 0x19fc4014b0b80ee 0x19fe426882511aa 0xbf44cb81a70fe1) (w 0x4641398091028e 0x19fc29c84a309ba 0x265a139c0090426 0x11cc2418273020e)))) (q (q (q (w 0x352c2c082130d6e 0x35fc6248b0b0afe 0x1dc35380070dda 0x17bc2004077833a) (w 0x362a139c3950122 0x12439c411f823e 0x17e42fd864e8cff 0xf94014838c932f)) (q (w 0x151c03b438d87d2 0xf0e24483c280ef 0x2a22585c7a307bd 0x10d429c4207840e) (w 0x2cae59f85b69633 0xc3c1ca8d1f07f9 0x16da516ca2d0122 0x28b259fc439086e))) (q (q (w 0xdd24e2c9c5036e 0x15646164a2d802a 0x15444914aad955a 0x194423c8b390946) (w 0xc7c38386090f1a 0x22bc35382a50626 0x21f403b88fd0dc2 0x3443978863119e)) (q (w 0x213c5924b4580ee 0x23f44318b4500ee 0x21ac4ed484f80ee 0x17124edc85d10ca) (w 0x1c46ca873f05a2 0x19a42528b7900e6 0x248c49b899506ca 0x16240c9853b054a))))) (q (q (q (q (w 0x8dc3538ae50b26 0x236a5a2c0090d6e 0x2b7c1db8313172a 0x21dc4688a15038e) (w 0x1adc56e8009168a 0x22d24edc84f13b6 0x276e4ed8adf821a 0x1a9c4d8817910dd)) (q (w 0x1e644a7816e82f3 0x5be3538d050b26 0x22240b781a91a69 0x1e661278a7682df) (w 0x16a455a8c9f11ce 0x25d40b7862b08ae 0x167435386ed054a 0x1e620b7c00902f2))) (q (q (w 0x2ad464f88e70aaa 0x236c31583ef0b52 0x5bc42e82a512ea 0x167435386ed0012) (w 0x1f3a0b7c9db109e 0x2b7c0b7417984b6 0x21942f0886e82df 0x378c07586a087df)) (q (w 0x2df41bc860f0992 0x165c0e38ba10b56 0x244878889142a 0xfbc56e8237155a) (w 0x213c0b7872b0762 0x2e543158e108b53 0xa944f781c7076e 0x228c43b88d111b6)))) (q (q (q (w 0x1adc56e85a910ba 0xede427816f0e56 0xedc4878d9917b1 0x5bc39583b107de) (w 0xbec44b45a9909e 0xfbc2d48dd710d6 0x213c0b7872b0762 0x384459443b7876e)) (q (w 0x17842e588e707df 0x18ac5b4860f0c1a 0x235446888db0b2e 0x1cac35b83b710ba) (w 0x1e021dbc84f02de 0x1db455a8653085e 0xd046ac81f70542 0x13c49d833b068a))) (q (q (w 0x295c2e788e70cc6 0x21bc22b862b131e 0xec435b885910d2 0x6b45fb892283ef) (w 0x327c404866908da 0x27da19dcc97131e 0x18241bc85b70d12 0x16a6353878d07ca)) (q (w 0x128c2528b79191d 0x248c49b89950cd2 0x20240d6858b0a76 0x16a423684790902) (w 0x1adc353833b0c5a 0x6b42c5433b8762 0x2411b833a8b53 0x1e6608588ba8677)))))) (q (q (q (q (q (w 0x1cac0fb8aad0675 0x10bc5fc817883ef 0xa944738ab5193e 0x217445188db0c56) (w 0x1cac1db859d03ee 0x213c2f986ed02de 0x7de4d8891682df 0x244445b86a718b5)) (q (w 0x7de46981f7054a 0x1a143468b2f0e0d 0x220408689530992 0x5bc43386a703ee) (w 0x316c44041f7909e 0xa9448888b70d4e 0x219c46989b1122e 0x5ea19dc84f02de))) (q (q (w 0x32c05182af0fea 0x1e40d6848b018a 0x29fc41a8801015e 0xe6c1d08ce11aea) (w 0x132434484a906f2 0x17cc19d810d12a6 0x5bc469884b10ce 0x21ba051c1f7109e)) (q (w 0x1dc43189b11982 0x71c4bf8b7c82df 0x7de47d86950d4e 0x2e1c0138739196d) (w 0x7041bc8ba3043a 0x126c0f78d9f0a0e 0x254c44a8d190992 0x7dc43e82fb021a)))) (q (q (q (w 0x1a540f88597115e 0x1b840b782a50d6e 0x34403b88fb0e5e 0x155450d8c188383) (w 0x18ac35b86bd0ca6 0x1ddc6d3887c83e3 0x7de1ca807719ce 0x702157c32110f9)) (q (w 0x33d20e0c0a303ee 0x17843f283ab1226 0x2b7c4c180fd1996 0x22d4353800717d6) (w 0x3ac353895912ea 0x1b9441041f7916a 0x26c4083887f121e 0x22d415281f715be))) (q (q (w 0x70400485f10d4e 0xf620fbc0a302de 0x10041fe84871226 0x88c1bc806b14ca) (w 0xfba19dc1c71742 0x29a4473860f0c1a 0x22245298ab50bc2 0xede11b82a50d6e)) (q (w 0x1a141bc897f170d 0x1a9c08689530992 0x134c34a833b076e 0xa940e0872b0146) (w 0x22940d0433b82de 0x41c0d48777112e 0xa940f888211bae 0x2e7a0d0cbeb1092))))) (q (q (q (q (w 0x244c1c78cf5078a 0x254c41a84c90952 0x2fac0d0887f021a 0x1cac19d8849121e) (w 0x1a9c376800903ee 0x17c405181c102de 0x7c61ca83f48343 0x28a0fbc321146d)) (q (w 0x7da0f8c1a103e2 0x25fc55a41f787b6 0x7de15286a703ee 0x6c19dc61d0e0d) (w 0x1fc48983fb078a 0x1a9c5f58ce70fca 0x12ac342839514ca 0x1a140fb83b78f56))) (q (q (w 0x6840f8872b0f56 0x5be051816f0382 0x244c67a83c50295 0x132442d84a9071e) (w 0x22020d0c84b1322 0x41c4118321021a 0x23f405185f10342 0x208a0d0c07702de)) (q (w 0xedc3bb81c18642 0x5bc47e81a1072a 0x21f2051c0770146 0x1dc051883d05fe) (w 0x5bc03b836e82df 0xbfc444416f8146 0x28c4d8883d1b5e 0x26c40b041a182de)))) (q (q (q (w 0x5860d0816f0146 0x5820b7c2a11569 0xbf444c41a19982 0x6840b080a31b5e) (w 0x1a043458bf08147 0x37640ca878682c3 0x19ac15e81e706ca 0x1a544568a29067e)) (q (w 0x20f415288ff0dda 0x68603b886311f6 0x1f320f8cdd90f0d 0x64c0ca881f020e) (w 0x1b8447d88ff16ae 0x7dc17d887c83ef 0x28c2e181a1112a 0x7de03b8863120a))) (q (q (w 0x1dc0fb870b0305 0x68444a82fb0146 0x20f443e41a180ee 0x1dc0d0836f00ee) (w 0x7dc17f81a083ef 0x1a9c4ba81368343 0x6840fbc0a300ee 0x43402082e08343)) (q (w 0x1c1a1dbc9530d1a 0x132435383b7181e 0x6844a98685021a 0x1c1c57982e0876f) (w 0x1a1434683b7071e 0x1a9c08689530992 0x1a143e641a18342 0xabe03b82ae876f))))))) (q (q (q (q (q (q (w 0x69c50c820906e5 0x18a43fe85df0bba 0x1c1c3048651154e 0x1f8a1ecc8470b36) (w 0x69c50c853b162a 0x18a43fe868d0e52 0x194455387ad099e 0x1c1c304861f0b5e)) (q (w 0x166c51c8077108e 0x1a9c05186c70342 0xabc40f83d90dc2 0xa9441e88951472) (w 0x6842cd886310fa 0x4dc37086a70d8e 0x207a09bc0a300ee 0x1dc09b8107055e))) (q (q (w 0xabe2da82e0826f 0x65459643d98e0e 0x349449987d687df 0x49419f8a29183a) (w 0x1954328847908e2 0x1c2c3708cbb0c12 0x22bc2e1872f054a 0x4dc592886311fe)) (q (w 0x1dc05180d1119e 0x21f441e836e81a3 0x1de06882ff00ee 0xf62068c3a10b7d) (w 0x254c26486850d1a 0x34209bc6a7021a 0x4dc0fb40d183be 0x1a3a03bc0770342)))) (q (q (q (w 0x166c08041378d9e 0x68405185e9138a 0x1694111407780ee 0x11f41528aef0f1a) (w 0x4064d587568147 0x686437834110ad 0x7e43b683130ee9 0x190a1b7c31f03ef)) (q (w 0x13d414285db08c6 0x1c8c392868519d2 0xdfc5f343d98d96 0x1696098895e87eb) (w 0x178a345c56509d5 0x265a35ec3c70bda 0xdfc63446e588fa 0x13aa3e6c1c70eaf))) (q (q (w 0x8dc4ce484f894e 0x17f42fd85ca90b7 0x1a541bf8bb490d7 0x22d633b84ea9147) (w 0x131a45dc1e71c3d 0xbe23ccc4c90f32 0x19a426c494f8262 0x19424c1cc190892)) (q (w 0x19c10549958c16 0x2b62033c5df0bba 0x5cc021499d8e56 0xdcc11f826504c6) (w 0x332431283ed07e6 0x1c1433886a509d6 0x332a0b9c0e10e06 0x6412642638d4e))))) (q (q (q (q (w 0x1b346fd83d7051a 0xfce20f823909da 0x3840b9824902a9 0x13bc338870282e7) (w 0x106425689ad02e6 0x16340d485890dc6 0x1aa4190887a82e7 0x6a440e8ccb000e)) (q (w 0x19dc3814625800e 0x16340b986249357 0x189666483d682e7 0x106420f81ad092d) (w 0x5ce0b9858d0b12 0x332c4c084050b19 0x21fa0b9c17304c6 0x1a3a131c73b18e2))) (q (q (w 0x29fa202c1bb037a 0x1c43d49c586fe 0x1c3e449db90f2 0x13aa50dc07713ef) (w 0xdfc5c34a378782 0x2ab6258871094d3 0x28da56cc6b311f1 0x18a454b4a378ac6)) (q (w 0x158c6174a978756 0x2bce3688ca495bf 0x9b65e0800704d9 0x13ac58ac6890bcd) (w 0x1a242754b258d9a 0x2cbe3648ce29653 0x2d1622d801b07ad 0x27825abc2b71941)))) (q (q (q (w 0x157c0b94b6986a6 0x22d633888b4971b 0x21e2345c6c90d15 0x2c1a5cac6970d32) (w 0x196c1854b078cf6 0x13c4284856e8617 0x18c438a450989da 0xf343b5465b8a92)) (q (w 0x11a40594b998c76 0x1b242b286048167 0x1c1c370872e8c0b 0x23443b4b9d8e0a) (w 0x35d42634b9f8fde 0x1b4c61b84ee9743 0x87233dc67b0d0a 0x4cc0744ba384ae))) (q (q (w 0x13aa5d2c4af0596 0x1f6a5d6c37306ea 0x2ed619a83410c0a 0x14ac3e487a90041) (w 0x1c44847a98a46 0x22ca5ecc893177f 0x1f4430d48b38902 0x11ec582461b8efe)) (q (w 0x295c58784da8fa3 0x1c03b88de89b7 0x6e40de85e294af 0x2c1642286cd078e) (w 0x2c3e2b5856902c5 0x2fde43d807713b5 0x2a6e0de81b91535 0x10125fcc6d71671)))))) (q (q (q (q (q (w 0x29aa616c4a70d4e 0x1b342ef85e30486 0x4c4288a1b0fba 0x6e40de8019003a) (w 0x211c3958592985f 0x194c6ad819308da 0x22c116828f06ca 0x325c3f581b9036e)) (q (w 0x30de00c8013003a 0x211c2b2872b0b21 0xd946ad846d0326 0x30dc3d282a5193e) (w 0x740098a1b0fba 0xdec30d4c378032 0x193c1f28a110542 0xcf419b847d1ab6))) (q (q (w 0x253c30287df108e 0x30b44208c37066a 0xeac3148c2f0dc2 0x1f7436685e30bbe) (w 0x6e40dd88511436 0x4c3e3884d037a 0x1f7a617c01d0032 0xcd44a78c37867e)) (q (w 0x4c0dd801d188f 0x315e0dc86cd0032 0x284431385bb1091 0x162c23684911a36) (w 0x6dc11e8565035a 0x90c53583ab0dda 0x210464b87eb0bc6 0x6f436685df0c52)))) (q (q (q (w 0x64009801d0372 0xf94454884894d7 0x6dc23e83f50c9e 0x178c1d58a6b108e) (w 0x1b342ef86291082 0x20ca454c1b9037a 0x1f7c17582b712a6 0x15945228bab0232)) (q (w 0x129c00c8013003a 0xa3c609882e94d7 0x11f46ad8c9f07d2 0x1f7a609c1b9036e) (w 0x15945358bab0d72 0x4c3e38c13108e 0x25dc3ed801d0032 0xeac3148c571152))) (q (q (w 0x6e436685e30bbe 0x6400987c7037a 0x22a64258c2f003a 0x6f40dc80190151) (w 0x214c6d787de8153 0x211405486c70d9e 0x64009884b1152 0x1abc17040a9803a)) (q (w 0xca441989791153 0x1f240db81bb0646 0x29ae00c801d0026 0x38ba05fc431017d) (w 0x304e426883b04a6 0x286c0038a6b10a1 0x4c422c845185f 0x1f9262bc01d0032))))) (q (q (q (q (w 0x846798c5b8642 0x1f24535885119be 0x31a600c801d0026 0x2eaa616c6e11859) (w 0x6ec6234c6f8aca 0x212c3668c478372 0x7400c801318ae 0x16fc54687a498e3)) (q (w 0x2a3642485eb0d4a 0x11f432a82b907c9 0x17ac35287a5054a 0x6dc00c8013003a) (w 0xdfc50442b9837a 0x4c00e82b90f8a 0x392a647c8510032 0x14ec423880d0352))) (q (q (w 0x1bb454289390652 0x28445464ca18e16 0x6a42c5846d1a36 0x6dc00c8013003a) (w 0x2a3625a83ab037a 0x27ac1298d5f084d 0x5546dd89ad062a 0x156c2a98a8d0042)) (q (w 0x64009801d0a76 0xf34426883b0492 0x1cfc07885a09947 0x1a5c35981950dea) (w 0x1f143e6836e8b43 0x101435486a50fca 0x16844068a8d09ca 0x198c13a804f0236)))) (q (q (q (w 0x24c462989410da6 0x211c65189850e2a 0x1f7c6508851191e 0x6ec385835d129e) (w 0x20ec12482430372 0x2a6c63483ab109a 0x2a462b884b0d9a 0x7400c80130f8e)) (q (w 0x159459745a198e2 0x1f366e488468deb 0x1ab44194a8d8dea 0x1e3430483230b7e) (w 0x284442485eb0f4a 0x6a42c5846d1a36 0x21446c388470aca 0x64009801d151a))) (q (q (w 0x2a6c1d581bd036e 0x28944234a8d896a 0x65419488510dea 0x4c00e8a8d0042) (w 0xae42fa4a8d8032 0x1ca4423835b05fa 0x92412186e10dea 0x1f1c3668a9b0756)) (q (w 0xae600e80190026 0xd942c18b331825 0x6742a0854b062e 0x28443e24b2f8a46) (w 0x41423682e10d5a 0xc8c0d488330b16 0x6ec00e8329101a 0x211c0db80190026)))))))) (q (q (q (q (q (q (w 0x14ec15c8851165e 0x31c42d087db151a 0x315c54d83ab18d2 0x6400987c71096) (w 0x162a15cc0a9003a 0xca43f585c50922 0x307c2b28427192e 0x64009801d0c76)) (q (w 0x253c3ef45a18c52 0x744bb83350682 0x6e400c80130376 0x182c2f58848951b) (w 0x11f464f864f105e 0x2a343ed85a1108e 0x18a400c8013003a 0x14ec67d45a18ba2))) (q (q (w 0x2cbe1a08c72951b 0x31ac27687df0232 0x64009801d151a 0x18a40548c2710a6) (w 0x1f32546c0190572 0x16323e6c53b0aca 0x2c2a609c72b035a 0x213441d8dc91c7e)) (q (w 0x17ac3e2860d0532 0xbfc3f2864f1096 0x11f464f882f1ab6 0x2c8400e80130032) (w 0x20bc2f587c506fe 0x304c423847d193e 0x1a5c64b87eb0f9a 0x21445468c2d1082)))) (q (q (q (w 0x7400987c70b42 0x174400c8c270c52 0x211442580a90572 0x2a600c8013003a) (w 0x1e9415cc2a51329 0x742f485ed0f8a 0x29aa2d0c0190026 0x212c2d08b05000e)) (q (w 0x311c3ee45a18152 0x174600c801d0026 0x6741ad8605108d 0x92412182e306ca) (w 0x740098a1b0fba 0x1c7427647cd8032 0x1f343ef894f0262 0x17443ee81b90376))) (q (q (w 0x64009801d1436 0x4c46a187de8f9b 0x1acc23384ed0232 0x17443e688530c8a) (w 0xf1c35e87a5054a 0x214450d87dd0d9a 0x6f40dc86290b42 0x64009801d0486)) (q (w 0x2a6a233c0a91096 0x6461745a1878e 0x211235ec013003a 0x212c05484670b42) (w 0x2a600c8013003a 0x119e60c83af07c9 0x29ac4288cdf1109 0x7400987dd0f92))))) (q (q (q (q (w 0x102445445a18032 0x6ec3e485a11066 0x64009801d036e 0x6dc0dd82e08813) (w 0x1cd442345a19066 0x924121835b0c0a 0xca442886970fba 0x64009801d0812)) (q (w 0x1b2437084050936 0x8419488510fba 0x101600c8013003a 0xd045b68bb118a5) (w 0x10143ed473583de 0x1f74054813b0e6a 0x7400c80130fbe 0x1016419810501d6))) (q (q (w 0x20cc20282ff105d 0x1aa41948850880b 0x20cc08284050042 0x101600e80190026) (w 0xeac27885d117f9 0xbfc3d281ef157a 0x19c433b86ad0f8a 0x1f743ef84050b42)) (q (w 0x1af400c8013003a 0x20cc17d80a91066 0x168630e85be880b 0xf04276856b06b9) (w 0x26723e2c2490486 0x108442387cd8aca 0xd7442883350b86 0xbf43d282490486)))) (q (q (q (w 0x4c43e280a90646 0x6ec0dc86d1129e 0x6400e80130fba 0x15a42b584268373) (w 0x6f42f9834e8377 0x37b4424832310a2 0xbf43d281b90f8e 0x4c00e80a90b86)) (q (w 0xb3c20484b50032 0x1c1c30e8c748373 0x924121835a837b 0xd3e35e84050372) (w 0x69c3f5833f1115 0x6400987df110a 0x6a4446435d803a 0xd761ae88470c0a))) (q (q (w 0x1b6c2e4844d130d 0x24ec31589b30cc6 0x1f16426883b0682 0x5f4445809b0fd5) (w 0x1814423815d067e 0x20343e287db06ba 0xc84189831f10a2 0x106421482490646)) (q (w 0x1f7c15b86b5182a 0xd3c00e80190026 0x1af43ee84050372 0x64009801d0152) (w 0x1b2411c8426869f 0x340c180435d8376 0xea42f783008f8b 0x2d42328de107f6)))))) (q (q (q (q (q (w 0x4c249808d0196 0xfcc3f582430032 0x194c08c828f0552 0x214c323862b05d6) (w 0x2d42c5872b08da 0x109c2af8b8d06b6 0x170c1248243047a 0x1f7c5da80a90d6a)) (q (w 0x6a400e80190026 0x13b408c8944847b 0x6a411e85630f6e 0x12d405486b5176a) (w 0x4c3ef82b7059e 0x194a11ec01d0032 0x2c0c578824386c6 0x261c426883b0c56))) (q (q (w 0x1dfc41d83411602 0x211c60a8313063e 0x2144190880d047a 0x2a420486b50646) (w 0x21340dc87df056e 0x7435e87dd069e 0x92620280190026 0x12fc10cc0ef0431)) (q (w 0x4640fa894d0936 0x1a5c35a8c7713c2 0x1f6c36481bb0ba2 0x20ec2228b770492) (w 0x211c60a877f0ef2 0x2144190880d047a 0xadc05484090646 0x213418f81b90fbe)))) (q (q (q (w 0x1af43ee834f0626 0x64009801d080a 0x92431a88148377 0x31dc08c835d10a6) (w 0x8f442387df067e 0xc8c4288321101a 0x102405484050372 0x7435e87dd069e)) (q (w 0x4e0dd80190026 0x12fa00cc3b50e71 0xcbc010401d8942 0x6e622d83d68153) (w 0x2eda0ddc6d1129d 0x8cc1f2423d8696 0xdec308892e8493 0x172c1dd85c88697))) (q (q (w 0xd7628b8bec869f 0x27421d4c5651489 0xbfc3d243bb88e2 0x1f844a287e5022a) (w 0x1f7c69686cd0232 0xdcc6358bad09da 0x1f7a08ac70b0026 0x14ec08c81311282)) (q (w 0x1b3448f87e087e7 0x45429d83f309e2 0x456009837506e6 0x1b241f9c5651759) (w 0x45600981150fb6 0x108c08a819d1ab9 0x4560098417083a 0x1b243ef83410fb5))))) (q (w 0xd1c3ed44058da2 0xfcc6ae4409822a 0x4542028409033a 0x4c20b841d0846) (w 0x22b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,712789),(4,67),(6,8523332621290513662121),(8,981886984422400133),(9,163),(10,119860593524869),(12,119989687954832939647385604),(13,119860593524871),(14,522468140014272531),(15,119860593524883),(16,702641815212294172),(24,87971467542661),(28,98967322140813),(31,604184865318429938479321612437),(38,423372451980984327),(44,9076843046387410083975),(47,13825794191),(51,609138438975003871658447847592),(59,16980287575),(66,923348437818286213),(81,454916893577650184),(82,604186074244249544311061151885),(84,5756041750219114651701),(85,76775866388575340004229286),(89,122607224619151),(92,6510329936),(95,51132458672198),(99,515036255277526834930159779856),(104,73753182891143744342892677),(107,77078356079854138502127764),(109,7342691439533838475398),(111,1040433780048076967),(114,8080475631340185878675),(115,117661972979867),(121,168799329948897488836578025599462247989268),(128,2576158208575793427069293438681124),(136,959354692097417349),(138,968354193227153441),(143,14647106643980540108804),(155,75566866777478066511208626),(165,1035947774888738918),(169,3691421718),(171,1013431975708008608),(173,8449545647194900054152),(176,70126220825223339737153670),(177,981897982156111924),(178,56630217932847),(180,531488534885449778),(181,51131451834397),(182,1135026966690889852),(183,69826236964909),(185,1153060607929073883),(186,680108418610380838),(188,37480722248671019093557314),(191,2656412220204165152772),(193,9372085527155850346583),(195,9335097462319832473769),(198,1071983720276877513),(208,1144014372185038888),(215,15089819494550180372486),(216,3691372576),(217,218259904036963),(218,77380661420849020725223623),(220,1035942826683719814),(221,968378385771675814),(222,76473782561653169834926228),(224,126454307012661),(231,10773132750418941878276),(232,6510313559),(233,10773348927599370608644),(234,572024780560851014),(235,92369446740008),(240,810742502202318980),(241,1026915284316102788),(244,981897982156013608),(248,2515306024982182244268451024977948),(251,262474117892462852910581342214),(252,10847144907794660253702),(253,10847144912193109417993),(254,3726679198787932069917),(255,1067416890139770916),(259,262472608100391523362330116125),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(264,126456656355462),(266,4058770141607484596265),(268,14647097636781151133702),(280,1148557008301170836),(281,262470492295739760873408970758),(283,876585),(284,1108007568822427798),(286,572022031244550199),(288,5369102381),(289,7382630433),(291,17614319690372888063741565640026431525),(292,2150158272886773930571461776523270),(293,98531217785703672605704233),(294,102266259734690),(300,10773389486384832880644),(303,73752924623199418436657316),(305,564561110846464480284282093588),(309,609136323133350497794323972231),(310,981902380739707084),(313,1031441426616492201),(315,531454995955310607),(324,131407076245695),(329,59243416400319521383055493),(331,385041),(334,217710416355372),(341,837766848812695697),(342,114903864623172),(343,73753219784615946695884948),(344,11879645328),(345,1071984270166769830),(348,68726859538473),(349,75868655510490963856244798),(352,138550679355445),(353,76473561164652604528902238),(358,100067639189659),(360,222108462727197),(361,9297839136966555172918),(362,15052980062794107363376),(367,6375989296),(370,1819512527802261548),(371,34088551759894),(375,6715317457704702353462),(379,105014636109975),(389,68726725247027),(391,125908377215123),(392,450577),(413,1139548161054646477),(420,572024230804701231),(421,4612208486567402643529),(423,807172572984494191654445105224),(430,563013732344275035),(435,80273342496835),(436,37480242610808752970268700),(437,64877494984771),(439,32040297594294781580992518),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368728071),(446,563005485335814217),(452,11953868503918762827780),(453,11953940561512800755716),(454,97926681115946059326627910),(465,1026937276964864197),(466,954875284611965060),(467,1026932878649892996),(468,9408947486809692741782),(470,123151745204264),(473,138546787041332),(475,76472970765305636701053076),(476,1008892638194090080),(477,262468981064691778740520271876),(478,12027736546106405347334),(479,12027736550504854511622),(481,8560329695528098078856),(490,963883583378350214),(491,1035941177416278150),(492,77380661294731186580938902),(494,572024230805078063),(495,222108462784558),(503,3691380765),(504,8707894637619850805385),(505,631423777275453436052221509764),(506,563005485268770889),(515,32038969428706079786713092),(518,2353009607533532761802151983169572),(519,8523395679379461947524),(521,15053020595190753755202),(523,923326993851793540),(525,391853304319385607),(526,932334193106534532),(528,6510067753),(529,986377388634980484),(530,454889953395015685),(552,495452588557656105),(554,9003051565391419875492),(555,69824827482185),(556,69827176489054),(563,4353895526038445301828),(570,2150175605558518084890695901216785),(590,102266125434927),(600,554007632735428646),(601,981902380739747986),(609,50583239688212),(612,14295793812),(616,138005085593748),(621,633902378359595112352035946518),(624,108313439240333),(627,67708074096648892068585638),(630,122060220711062),(633,1013428127551529110),(637,69825901322327),(638,831928350939031324429371441168),(639,138546787041320),(640,522469789684899860),(643,56631425949743),(644,76775866352537745550262422),(648,139102516822173),(660,119990241451739539671891972),(668,2515281262251981731506388558430236),(673,17614238568165740544017971682778382365),(702,37782953658532082238308398),(716,16913375373),(719,16039616529),(720,76473561133181838802059428),(721,1013408883009814544),(722,1040449725517078711),(724,123709957996689),(725,4280099542543949438981),(733,1062977070777794724),(736,1071984270166614182),(738,123705862881296),(752,69825901404230),(754,572025879535558743),(763,53330475032593),(768,4280099535397795209252),(769,34088081924117),(770,1148557008301646014),(771,47832917008403),(778,8032148671855894959514784274792489),(779,1139548161053564945),(780,626473226745166350079145181329),(781,307042076882518952194490089516),(786,609136020754357694537387278535),(787,138554371571884),(796,13503584176538181550126),(799,74357498236005668240351430),(800,139654017630414),(801,131407076245678),(802,139654017433774),(812,14905541237436853338156),(813,69825498570814),(815,69825297277007),(816,69825297104947),(829,1130521714037350462),(831,14647012053542475210756),(837,1148541614467727558),(848,454892702778335252),(856,454917444139106381),(876,37783285817029995511898167),(878,69826907979835),(879,69826236514351),(882,7181443145),(885,74357940935341591244529847),(887,222108462784529),(889,140752589668509),(890,1148557009174143191),(896,414377899861377029),(898,17181941996),(900,1148536116574019782),(906,69826371108926),(907,9335151509360161947810),(914,1153061708313116862),(915,140204712960225),(921,1751936540138848260),(922,7932775561465113796649),(923,1769950938648330244),(924,1787965337157812228),(925,8412616116498780954676),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,7748447747163028619411),(932,123705863159836),(933,3350793),(934,1031448024156020871),(935,2150145887743171664255145149112326),(936,9445746397713319518260),(937,3252501),(938,563000536661114948),(939,454917444139032612),(940,1148557008301703328),(941,3318043),(942,7248404528),(944,3219749),(945,3252517),(946,5111771404985539376773186914418820),(947,68010268464384321278771216),(948,1148557008704381135),(949,9408911461862038323398),(951,3252519),(952,454916893577650181),(953,76170886956420413016080517),(954,1769972931565568044),(955,14295793821),(956,1783483730447679532),(957,14352044320389790793794),(958,1819512527466643500),(959,1842030525603495980),(960,14499618272979467206722),(961,2515281263158786803703400460992540),(962,43985767292969),(963,37480611379034499618013212),(964,138550612820022),(965,3350845),(966,7248412713),(968,3252549),(969,604186074244249544302201741350),(970,76171329691790631067287748),(972,73753035317184006700040360),(974,3252551),(975,3318087),(977,14942340130748496445506),(978,756685010740740136),(979,14610298737421724516418),(980,4361203391989789400602839052197981),(981,125908377288905),(982,1148522920622260386),(987,1013428127551512736),(988,262474119626695511910847709250),(989,3318109),(992,80273342496875),(993,8523710511),(994,7416410871730206326932),(996,954843394345042004),(998,9408979014756534509774),(999,307042076661112988414421516332),(1000,60479918317645),(1001,11275468849),(1002,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,819735405523927094),(1008,1035908187637710950),(1009,1008886589873487968),(1010,810728206269186100),(1012,968391031162069127),(1013,657604719426961424),(1017,238717171281338376),(1018,113811198795911),(1026,12839492374438441771036),(1029,15053034108739421585474),(1035,954862087519248519),(1043,1148541615004549255),(1046,486444289657053225),(1048,68726255427661),(1050,959366237304963204),(1051,486444288650321940),(1052,70126220505421030774784055),(1054,5838921781),(1055,486444291267928132),(1057,34088551882790),(1063,1108007568553976006),(1069,876598),(1077,64878367531046),(1082,138548934516764),(1093,6510067729),(1094,16912711733),(1102,19608263125811561378717553368062263304),(1105,58830650777673),(1106,887309742778802308),(1110,5838921778),(1112,604182749107832680338456453253),(1113,9003042524648805048337),(1114,134705074331846),(1116,69824827285557),(1117,2150098843603716459575852614696964),(1118,2576140874392338474293128824471596),(1119,2535563671855448907461402672087084),(1120,959359089606967336),(1122,8486403092793753395252),(1124,77078245480477031538720816),(1131,65894390187793823386845316),(1139,69826371084375),(1146,17614319690372888063741565640496234533),(1152,2251609936497483573855380341899308),(1157,69825297104943),(1161,1013429776953188487),(1165,7248551953),(1167,8523669598),(1169,463922444504809545),(1170,463924093772251215),(1171,572025880072405054),(1172,69827377741879),(1173,20605184107796781495951768475314700316),(1174,7248412689),(1176,69825297276990),(1177,14942340133497879494722),(1178,4353895510643671613462),(1179,463922444504735766),(1180,69827377766455),(1181,69827176489022),(1182,1153061708313116883),(1183,67624126308374),(1184,69825297047574),(1185,6308945975),(1186,531458844581601302),(1187,7248412705),(1188,1148557009039925461),(1189,4353922550386465054790),(1190,1148539965200285846),(1192,531485236082286662),(1193,14295908533),(1194,140754603188468),(1195,64987179143083960426365063),(1196,9445872431973909471252),(1197,73753182891143743537709225),(1198,74357498236005668642955430),(1199,1040449725517078678),(1200,572025880072536158),(1201,30240126828564),(1202,77078319285472674971369662),(1203,7933005284632488460420),(1204,1040449725718405270),(1205,1098995421161300169),(1206,7932955736241568268438),(1207,76472970621166809125200020),(1208,69827176415287),(1209,9408852905719019782279),(1210,140204713083105),(1211,69827377872958),(1212,81919253839900),(1213,30240126607365),(1214,117111747322004),(1215,139105000128621),(1216,139104663273524),(1217,4353895519991265615942),(1218,69827176415294),(1219,262470492037476332793191841836),(1220,1108003719121911891),(1221,134154848739476),(1222,117107921592453),(1223,495452590436966473),(1224,139102516822164),(1225,3624304680),(1226,68726859538480),(1227,876624),(1228,1044947826982305928),(1229,74356870952089780981727264),(1230,77078356088885531173904590),(1231,959379434061930643),(1232,1013429776952729733),(1233,522474188402360356),(1234,1013428127551529120),(1235,17181941869),(1236,1013396237888684168),(1237,140754468946131),(1238,1139534415481462938),(1239,522464290582978580),(1240,140204712927445),(1241,69825901346878),(1242,1126021967331434643),(1243,75566866777478066511241399),(1244,68726255394893),(1245,36876591371247083512586293),(1246,1040445326731427912),(1247,905311496099233937),(1248,9003042549397011464325),(1249,69822679760934),(1250,454910296507883537),(1251,8043618173639522943122),(1252,90712930852902),(1253,8523218976),(1254,8523620400),(1255,9445881522749001547998),(1256,32039670540121858879045636),(1257,463926290647785513),(1258,981897982156251301),(1259,77078245444448234050519202),(1260,59378996944913),(1261,117661972725812),(1262,76473561146694288360972489),(1263,9335097462319832735908),(1264,531458844581601318),(1265,69822679785510),(1266,69825498578976),(1267,77078097897519443577815218),(1268,522476937181552708),(1269,69822679752751),(1270,604186074354943536044875022504),(1271,454892702644117542),(1272,69827377856604),(1273,76473634987712128990462130),(1274,17614238560735380151456110419145769004),(1275,954843394345042007),(1276,1026920778988101686),(1277,4161085472),(1278,1148555905367113890),(1279,6510329873),(1280,454914145604223049),(1281,8412616117598292582454),(1282,563017029335531597),(1283,74357498236005667501695111),(1284,53331213467716),(1285,4353927053983474966566),(1286,9408965512754617892927),(1287,554006533089566788),(1288,454910296977907782),(1289,9003051565391755419781),(1290,55528894308390),(1291,6641530481409864146996),(1292,87971467501701),(1294,887272903971323924),(1295,252559716987521837668862312452),(1296,4280081520999218651204),(1297,623968932482111630255734800404),(1298,436900846605959197),(1299,8043721778971679006760),(1300,5838921766),(1301,9445881522749001547966),(1302,65894242622850079749456006),(1303,531472589483565078),(1304,68727664844892),(1305,1148536116573552735),(1306,125908376854661),(1307,9076811512392852299977),(1308,75566940623001156706558099),(1309,554659404659050865896937603208),(1310,7674566190327676371077),(1311,13429720619804935921701),(1312,64874877460518),(1313,68725987065885),(1314,1108007568553975958),(1315,936835043887792261),(1316,631423777755100320911433457798),(1317,923325895078477957),(1318,53332153016352),(1319,9003056068993060470893),(1320,8523849815),(1321,1035926878865449012),(1322,981897982156275784),(1323,139103254085719),(1324,68726255534148),(1325,445695290734148685590870769719),(1326,32038969428721473016610820),(1327,9076811512392852299974),(1328,1108009218089869510),(1329,118210789040275),(1330,139102919499972),(1331,454910297112125460),(1332,4280131070491999510601),(1334,454893802491338793),(1335,56630687752199),(1336,8781695141208258961583),(1337,69827377684535),(1338,10773348927599370608649),(1339,307042076661112990063823175724),(1340,9076838540034976899143),(1341,68726255288356),(1342,40136737955848),(1343,40136738152465),(1344,463926292795432998),(1345,4353895502397200211990),(1346,69827377741886),(1347,69827377684542),(1348,262470492037476332792990400541),(1349,100066027552821),(1351,56630687899703),(1352,12819284141),(1353,117112082825397),(1354,9076870067985376133286),(1355,609136927596228781012104896583),(1356,1144037465621381325),(1358,118211795779765),(1359,1153060607928934560),(1360,1013430327111630998),(1361,1148541614467629206),(1362,33551491843369857588731909),(1363,59378527240209),(1364,122406875511274444941312006),(1365,1143993478645424169),(1366,4686004479958308077606),(1367,9445881521099733065791),(1368,8560329696077853819015),(1369,1148541614467727510),(1370,69826236964912),(1371,11341840436),(1372,9408965512753543241791),(1373,743181909983658117),(1374,56631627399206),(1375,139104597409915),(1376,140752589160543),(1377,9002970490149545255045),(1378,100066028134454),(1379,138550680191030),(1380,1135007169977704471),(1381,9261364533069014925476),(1382,139105000063205),(1383,17047142463),(1384,4161011729),(1385,98966516506676),(1386,12080873597),(1387,16913301621),(1388,139652338999382),(1389,109963377180735),(1390,15302295669),(1391,9445746393866841956512),(1392,824251100920053800),(1393,824257697989820468),(1394,9445872501803636629704),(1395,887268506998317097),(1396,806209208646557718),(1397,14315051745353585434628),(1398,563009333827960868),(1399,53331213451272),(1400,53332018831392),(1401,118211594469559),(1402,2150190453584585897409895756611588),(1403,2515291170608368254910175734235177),(1404,572009384847597616),(1405,69825498677280),(1406,139105000063187),(1407,572013784303329321),(1408,572022030372397118),(1409,15053020599039849799746),(1411,138003139313814),(1412,495452590638030889),(1414,53332488708128),(1415,9408843898519966613556),(1416,876592),(1417,495436095950233609),(1418,9076870067984168173734),(1419,9298064316948259307644),(1420,2515288693821337065024921461604380),(1421,531458844581347347),(1422,1148541614736162970),(1423,53332421550112),(1424,522470889196527684),(1425,572010485097168925),(1426,8781690632659889864870),(1427,9445881522747390746814),(1428,1108010317802823878),(1429,73753035317191153525047376),(1430,3691380768),(1431,69826370789398),(1432,1819512527735136288),(1433,68725181653069),(1434,9408884439714383716527),(1435,1148536116574019785),(1436,33551491928950896100589612),(1437,1144034165945630846),(1438,62871559003799854209179781),(1439,9003056068993060839629),(1440,77380586962747860722294825),(1441,69826236964944),(1442,8486484173537817460935),(1443,125908511531209),(1444,563005485268770852),(1445,53331683303456),(1446,123314344747334449425301536),(1447,60480052568134),(1448,7859258841283918274708),(1449,68916630976875148285837469),(1450,9335083938325132976273),(1451,30240126844950),(1452,30239724142614),(1453,9408965508355497582782),(1454,531481387455602729),(1455,572024230804594735),(1456,51682885648454),(1457,572022030170726447),(1458,292188911514702318741695545364),(1459,1040453574143393993),(1460,572022027553513510),(1461,63778855886884),(1462,572013782222954537),(1463,122608030015634),(1464,923346236244992154),(1465,563005484933226573),(1466,4612208495364569530436),(1467,123314344747336099095494722),(1468,531481387455406087),(1469,328789163828887559),(1470,522476937315917860),(1471,59380540940324),(1472,4353895526039519092809),(1473,70126220825214540153864254),(1474,860252403705200678),(1475,522476937315917892),(1476,522473088353935396),(1477,1153060604975808660),(1478,1153060607929049303),(1479,8523595835),(1480,262474118076966323544475885574),(1481,262463237744553761983627837444),(1482,14228553845),(1483,1148538315932745878),(1484,9408884439714182652111),(1485,108312969494662),(1486,139104597410016),(1487,810723254305456144),(1488,9003042552145992368334),(1489,26391299301414),(1490,968374535534575763),(1491,69827377766462),(1492,91812442480648),(1493,122060220833975),(1494,74357129229031411410845828),(1495,22542404427784),(1496,118207567093831),(1497,9408947493956987895931),(1499,572022031244574779),(1500,69827377872990),(1501,123709957939345),(1502,1819512527466668073),(1503,116560447070262),(1504,981902380337037398),(1505,968389382095954055),(1506,522468140417458244),(1507,531458844850053142),(1508,1040453574143418569),(1509,8560329699926614810760),(1510,1144052852139499615),(1511,69822679785494),(1512,563003286043754525),(1513,1918587496001439842308),(1514,119688342092277903713206338),(1515,572024230267830327),(1516,117661972742198),(1517,463924642386993193),(1518,110621361560689984376537134),(1519,68726255386672),(1520,77078245480477032680317118),(1521,70126220933327874010955926),(1522,9297978721614351212598),(1523,563005485268770884),(1524,7859258840735571787910),(1525,14295834757),(1527,70126110207819738898301060),(1528,609136625549358428175966994566),(1529,70125962606845551457730696),(1530,1044949476249747589),(1531,139102583685172),(1532,309522188385939315482914406444),(1533,7674750867053080666247),(1535,8191322751502737924134),(1536,999917328266616967),(1537,454892702778163205),(1538,923325895078477969),(1539,436892599463739424),(1540,15089670863666976956420),(1541,127008023060627),(1542,531481387656929312),(1543,1067478469435760772),(1544,53331616145440),(1546,56628540227631),(1547,4353895502396998729735),(1549,109406776270916),(1550,423386197889835030),(1551,140202431144134),(1552,722992045518114597826852093956),(1553,3691298838),(1554,1076486768202145926),(1556,495452590638293065),(1557,53332622876701),(1560,7674638256168252801039),(1561,7416347802642181816360),(1562,53332622778385),(1563,819735405523927103),(1564,1004367593928802374),(1565,454910296508121096),(1566,4990042279903893563866238705385620),(1567,609136020865038158979241525385),(1568,1918587497101152796676),(1569,1067416890140016708),(1570,1108007568553951415),(1572,53332622778400),(1573,454917444138770437),(1574,7785431311700773118084),(1575,531481387455864905),(1576,1182076985717114726686936268536857535531229216),(1577,572008833883758630),(1578,463918595744276548),(1580,32946955232168386186657838),(1581,810728206269186077),(1582,572022030170808375),(1583,756691059061342248),(1584,53332153073696),(1585,6510272592),(1586,572025878461734974),(1587,1108003720128938134),(1589,122060220711095),(1590,1099004217455689929),(1591,1148541614467752119),(1595,34088551882774),(1596,134154714497157),(1597,8449631216137508806790),(1598,68725986992195),(1599,69827377815614),(1600,73752924623204367514050724),(1601,74357719601440902302277839),(1602,16040902799),(1603,936859236700815493),(1604,9445872501800079433876),(1605,117111478526085),(1606,12027736547755672788998),(1608,86321596080261),(1609,8523218961),(1610,9408884439714182586569),(1611,7382573073),(1612,139102516387987),(1613,10133889077),(1614,1108007568822427783),(1615,7382630441),(1618,1108003719927611575),(1619,7933032307332180639879),(1620,1148541614467629239),(1621,68726255484964),(1622,1040449725517054102),(1624,139102651064501),(1625,17614096554155175573891340048665821190),(1626,77078097838972647616594086),(1628,40546241087151246078557398428261122216),(1629,139105000063189),(1630,572008835158884401),(1631,1108003719927685270),(1632,8523669591),(1633,34087612186641),(1634,9445881518899099820187),(1635,125908377215124),(1636,1108007568553951367),(1638,122060220784775),(1639,6510067760),(1640,6510010416),(1641,4612240024960007684164),(1642,53332488618013),(1643,77380661420849021262217422),(1644,572025878663061559),(1645,1139527817807634633),(1646,1139528917520589001),(1647,139102651064477),(1649,9408979023553500029150),(1650,490936345016475718),(1651,125908377215157),(1652,1130507972356915350),(1653,609136020754357694537387278470),(1654,134154713989267),(1655,123709488226439),(1656,74357719596934552620417159),(1657,14430150837),(1658,1044949476249747591),(1659,7382368301),(1660,73753035317191154398240964),(1661,8523726942),(1662,1013429776953188485),(1663,311994441502579288907440308268),(1664,1130537661184376980),(1666,140752589545632),(1668,122609573044256),(1669,720658413684662405),(1670,3691421734),(1671,139102651064468),(1672,8301940153461960220805),(1673,531458844850053158),(1674,64875145912358),(1675,65894242622850078675615876),(1677,954878033323925636),(1678,77078356151936474907336882),(1680,262468980437376362948665163782),(1682,13503584176538181550119),(1683,83021651173429),(1684,117111143047301),(1685,139652338819167),(1686,17047142519),(1687,14362787959),(1688,631419243840446821342454792354),(1689,563003286044188752),(1691,5369094183),(1692,307042378892567893171361120322),(1693,122060220211335),(1694,1044961022799683717),(1695,1040455223679312073),(1697,4686004479955556556822),(1698,631423775873356776761120276630),(1699,1139548161053425697),(1700,69827176611887),(1701,53332622811168),(1702,436891499951816733),(1704,531476438915366919),(1705,9298059812248247607377),(1706,1319590975911280644),(1707,6510272585),(1708,262460819745340580137078677510),(1709,60479649685552),(1710,1008926177124515936),(1713,122060220588179),(1714,59380138057769),(1715,17047535735),(1716,109406306467848),(1717,999917325514866823),(1718,2150173130585465956269840052797468),(1719,549710364806472495737670254724),(1720,572024230805078095),(1721,3984951630218375274549),(1722,1031444175731146949),(1723,14905446623357140467741),(1724,8560329705974398263431),(1725,2150158270771006118240177965236253),(1726,9224371949235441213587),(1727,6510272567),(1728,564563529583925776382690467982),(1729,1067476821644779680),(1730,531476439183843350),(1731,68725987065941),(1732,572025878663061566),(1734,109414628065353),(1735,454892702644117512),(1736,9076870068535266394247),(1737,74357498236005667501957255),(1741,604186074281156559751379189928),(1742,531481384569970729),(1743,463901001410486280),(1744,53332488618001),(1745,3726625148993387438100),(1746,69825498677328),(1747,123155772080181),(1748,1076480171736342663),(1749,69822679662614),(1750,26391030702085),(1751,8523538487),(1752,9445881521099197178046),(1753,40134926172177),(1754,122604070346807),(1756,7248404551),(1757,8523218973),(1758,60150036978055297937506438),(1761,4686004471159463534630),(1762,139102651064516),(1763,139102651064453),(1764,6510329929),(1765,140752589545629),(1766,1157563657800638679),(1767,414377899526103077),(1770,9408695262138332397718),(1771,572013783363805225),(1772,63778453209133),(1773,108312634040453),(1775,224857241853998),(1776,1044949476249747601),(1778,8523849822),(1779,14966317181),(1780,8523825246),(1782,3800484189480675614761),(1784,1319612968828518444),(1785,563013732344225877),(1787,69825901084731),(1790,97318457409577),(1795,59378795880496),(1796,14295400517),(1798,563003286044237904),(1800,69826908110907),(1803,36876591452319023630835731),(1806,119988322814690197361541124),(1809,563013732344258651),(1812,262470492037476332793191866414),(1813,563006585048834121),(1814,436895898468458528),(1816,32039854985043497655377969),(1820,262474118076930293647676858374),(1822,563017031416135757),(1823,52232104517700),(1826,1819524075560099884),(1827,572022030774878270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfce364801307e5 0x1f7c4c386b9178d 0x4c45788b1f0a96 0x312429d84f50232) (w 0xdd41b983670f82 0xa6415086c90026 0xfcc6ae811506ca 0x4c2118417083a)) (q (w 0x13ac68483fa880b 0xdc42028a55011e 0x1fac364837506e6 0xd9415287a51116) (w 0x10741f98d5d022a 0x10160098423082e 0x337c54e8c5b0041 0x4c1b884050f92))) (q (q (w 0xdd41b98ca4880b 0x109e36484098026 0x160c3268e231605 0x1f943bf87a90afe) (w 0xd941508323062e 0xdc41b387c10362 0x1f7c3498013022a 0x10741f98d5d084e)) (q (w 0x1f540098423082e 0x184437c4115880a 0x1b242048c3686cf 0x14b41a54115822a) (w 0x4544a087da8697 0x13c408c81310fbe 0x14ec009837506e6 0x1b344d987e087e7)))) (q (q (q (w 0x4543ed853b07e6 0xbac08c84ec87e7 0x4c1b9893b0cce 0x4543ed86b307e6) (w 0x1b4436687df0fc2 0xd1c00983f3175a 0x133208ac1150fb6 0xa1432243f38d56)) (q (w 0xd3a202c5e30bba 0x1ddc05444098f3a 0xdc426386a70faa 0x2f02054c01306ea) (w 0x108c08a80a913ee 0x2a6009841d082e 0xdc40038a930f91 0x108c08a8bc106ea))) (q (q (w 0x1f940098417083a 0x97412f40a98152 0xcc41ee898684bb 0x97e299851f063a) (w 0x109e2518e2309b1 0x332228fc53d0af5 0x157c664452d8ac6 0x197433284de8a67)) (q (w 0x5ce39581728af7 0x172e1fc8cf90f29 0x174616f86311771 0x18d6722890b0ef9) (w 0x97a323c3310efd 0x182c36a89f11ae2 0x4a409687dc84bf 0x26e43c681ce8c9b))))) (q (q (q (q (w 0x1cf44c386f10ebe 0xc24001800b0f0e 0x122c2488b3a8007 0x1a7c30084bc8017) (w 0x11dc2938582839f 0x149e0208d288613 0x2fc2300c2a50439 0xf3452f46bd940e)) (q (w 0xa2c32246f18d9a 0x85c0ba81468ebf 0x11c4495417580d6 0x1ea62af8238842f) (w 0xc8441585111241 0x198c66947c18646 0xf406e83728f8f 0x1f760cc8cc2807b))) (q (q (w 0x1f862918b330b05 0x523f5c12b09e1 0x132a406c8d70782 0xe6c264481592f2) (w 0x124424581629077 0x211608181469083 0x22fa145c28b0169 0x4ac3f248498c62)) (q (w 0x1b6c22c484d825e 0x1e6c3ce878117aa 0x1026204877890a7 0x26ca442c0850fdd) (w 0x1bc1df48a98682 0x235e23e8a1115de 0x24be09a81330fc9 0x21024a7c1ab0b25)))) (q (q (q (w 0x6ac2c685930abe 0x281e1d5895093ef 0x2df250dc34d117d 0x1a543078ab504a2) (w 0x297e1e987e894ab 0xeac1e385e11101 0x2a3615e88ba94d7 0xd3a54dc02f0e7d)) (q (w 0xa7c32a485390a6 0x2c163558ba0853f 0x374277850b0d1d 0x1aac25384cb01b2) (w 0x213206cc59b0d9a 0x213427840dd97d6 0x142e36687e507a6 0xf5a585cb0f1299))) (q (q (w 0xa2a59dcc1f193a 0x1aac1d3428b88d6 0x1324265843707ee 0x11ae0ce858287ef) (w 0x58a5d6c6d11889 0xbb25dac4871a7e 0x2f1e33684a11176 0x2f561a98a5312ed)) (q (w 0x130a5f6c35312ed 0x24f43844bfd86f6 0x304e1a08870927b 0x24f622f845b1279) (w 0x1e3260cc34117ad 0x31b424a4c278c16 0x12a420c841f0ae2 0x1e441c64c2d8d56)))))) (q (q (q (q (q (w 0x2ce432982990ef2 0x11b44418873062e 0x21dc308861309ee 0x12a4305887f0f56) (w 0x18ac32c438d90f2 0x21ec3d18c1f1112 0xe341d588c5075e 0x184443f87ab10ee)) (q (w 0x220c43986130c16 0x170c43c84a909ee 0xebe1bc8776871b 0x196643c8c5515aa) (w 0x307c58580650371 0x21e4254865910f6 0x11b45a188890b86 0x196620c8877071a))) (q (q (w 0xde43c8c7771021 0x11b42c18a590346 0x2d0e616887f0b2e 0x30b6249892d0fdd) (w 0x11b432c8b4310fa 0x2ce21c6c38d10f2 0x182c4964659862e 0x1eac249887f0fde)) (q (w 0xa846044b4388da 0x309c32a802f0826 0x2df45c3837d189e 0x21cc43f85970c16) (w 0x1ad427b846d1106 0x12a45a188770d26 0x309e19489789813 0x1aac2548c2f8996)))) (q (q (q (w 0x302643c8c0910f2 0xe5443f859714b1 0x14ac408877706f2 0xe34604887d092a) (w 0xe3620c841f10f2 0x391a295c2a91925 0x13b443883ab0682 0x2674444884d175a)) (q (w 0x170c254841f0abe 0x1c0a604cbf70d6a 0x302261bc6e30e5e 0x30265fb8c371b8e) (w 0x125453283ed183d 0x2fdc6048b0f133a 0x170c1c688871302 0xe3620c841f10f2))) (q (q (w 0x1c0c5e4872b0929 0x21e44c08bf7161e 0xfb63738419083e 0x1ddc1d386ab1029) (w 0x12a40af81ab0222 0x106420f8497092a 0xfb44438ad510f2 0x33521c6c38d1102)) (q (w 0x169443843ed88fa 0x106635a86b91102 0x20561a989b31101 0xe144cecdc510f1) (w 0x29961bc888717ee 0xde4443899d17ed 0x1cec535800c933b 0x215432a846d133a))))) (q (q (q (q (w 0x29944c381c304a2 0x294c62c85a706f2 0x21cc08086330c62 0x198c38a8c5d1106) (w 0x2fdc1a987130db6 0x167435f8929110e 0x9465bc8c16801b 0x33ea4cec84d12bd)) (q (w 0x6345294a658a9a 0x284c0544c098c52 0x18c07182f502c2 0x58c2568b970d1e) (w 0x17a42f1863b13ba 0x1a941e3818d0b36 0x38e3708bf70d92 0x4644ab8dbd09d9))) (q (q (w 0x93417581e5050e 0x204418183071a2a 0x1454292808f130e 0x21e42c1885515e2) (w 0x2d1c150864b054a 0x1ca4438833506ca 0x187430f8b0f13ae 0x1b24419888310e6)) (q (w 0x185c3f7862f0c5a 0x1b8435286f510fa 0x220435a8c091112 0x23e5fb8629031a) (w 0x23c0b0c6e10e0d 0x2fdc60488890d4a 0x222437a887d033a 0x23e5fb86291812)))) (q (q (q (w 0x21524eec6a50675 0xf6c5cf44218842 0x284e37086a50c2e 0x194423d847302f1) (w 0x13dc42a82a5193e 0xfec200880d0bde 0x23c2ce883310e6 0x5e63768bf71426)) (q (w 0x16543478bad0599 0x20342e484ad0a26 0x1b8435288330756 0x38c44086b5161e) (w 0x284e5fb808f0d92 0x5e46f085af1739 0x284c60f81630912 0x185c3f7857117ee))) (q (q (w 0x1a9419d86e10d4a 0x2b442d141798dc2 0xa2456f833b8326 0x1bd4302872b066a) (w 0x38c5fb817910fa 0x17a414285e281c7 0x191436683c70b36 0x1fc1fd41798c82)) (q (w 0x22041a38e468513 0x21c22d7c3ab078e 0x13b408c8b2f18d6 0x1acc67d853b0b5e) (w 0x2fdc04780e31112 0x38e6358bf6811f 0x38c43883411a85 0x2fdc27681190d66))))))) (q (q (q (q (q (q (w 0x21fc5fb8a6b0a76 0x91a071ccfb011e 0x21e42d38855070a 0x25a42068c590bda) (w 0x46433186db0566 0x25045c7897103ca 0x21fc441887318a6 0xf1c31886330c52)) (q (w 0xd045fb80e314a6 0x91e0478add10e2 0x294c1c2c3c709d9 0x91c29d8bf701c6) (w 0xb9c0f28b24881b 0x14ec20681190b5f 0x18a44388341048e 0x2fdc0718a53078e))) (q (q (w 0x58c6498884848f 0x21f2206cbf709e6 0x824054840d139a 0x12b442a85e7054a) (w 0x302c2d282fd0d12 0xf1c12386cd0c52 0x4c45fb80e314a6 0x27da071cbf7048e)) (q (w 0x21f440887ef0e56 0x2fdc0ce81950332 0x8b45cd83fc848f 0xa3c15288550bda) (w 0xb9c0f2824706ca 0x4bc4388089067e 0xf1c0988c0b109a 0x464071888917ee)))) (q (q (q (w 0xaf415f8b92881b 0xa6417382eb03ea 0xcfc12383650542 0x4c442688710046) (w 0x22245fb888310e6 0x220435a811901c6 0x3374585440d881a 0x2202320cbf7094e)) (q (w 0x281c4404885969e 0x21fc4af841909e2 0x10345fb86c9011e 0x313220cc0e31112) (w 0x1c6438149698112 0x22124e6c6770dc2 0x273427683ab078e 0x23c43f86290832))) (q (q (w 0x38c444840d17ee 0x160c32583648833 0x1fbc6de88110a4a 0x220435a89510c2e) (w 0xeac1e383c912d2 0x13b433b84af066a 0x21fc41984ef0e52 0x2fdc37086c9011e)) (q (w 0x2224206864110f2 0x2e72047c41901c6 0x2c3c2b883fb087a 0x139433b80e31112) (w 0x2fdc2578969011e 0x10e45ce44199066 0x2c3c2b886770832 0x38c4448bf7011e))))) (q (q (q (q (w 0x1fbc5cf8dbc8833 0x160451284831022 0x14ec20c84f10792 0x1b241ed8833011e) (w 0x2224206864110f2 0x2aca047cbf701c6 0x23c43e872b1356 0x38c44486e117ee)) (q (w 0x38c4448247081a 0x38e20a8a98811f 0x2882206ca0f1309 0xefc1f3441986f6) (w 0xfac02583be89cb 0x17ac6bc464187ca 0x29cc438464b8b36 0x1f4411e8986910b))) (q (q (w 0x18ac2cb8a550a0e 0x26ae1e98cac8a0f 0x2914074850d1019 0xe3c41980dd0fd6) (w 0x132c33c86710992 0x205444440dd894e 0x13c427686c90a76 0xf24438899d025e)) (q (w 0x21dc253800f1786 0x1f9407e84ca81d3 0x26760858ac2902b 0x129c2778671102a) (w 0x204412f887e902b 0xd4443877707e6 0x205442681391b8e 0x1acc253888310e6)))) (q (q (q (w 0x213409c898c806b 0x97e085898c8273 0x3f44c88de5110d 0xd429d825f0fca) (w 0x1cd44384035894e 0x26ac42a87e91102 0xd4097807d00b6 0x4e45594035894e)) (q (w 0xd625380351112 0x2243f280fd01b9 0x13c206ec87701d2 0x132433883791ad2) (w 0x129c3f280fd0996 0x30d212fc0dd00d6 0x1e469d87ef0a76 0x66c4cd473581ba))) (q (q (w 0x26743f7867108fe 0x37439a825f0102 0xd443e40dd894e 0x2b5201ac13901ba) (w 0x53206ec10b1922 0x29c0c8818b0a0a 0xc9c3be875b0e7e 0x3743f78199052e)) (q (w 0xaf415f8ad502be 0x220c439833f05d6 0x29e43886b90046 0x29a06ec541130d) (w 0x29e08c884d0262 0x29c44386a718f1 0x3a2053c84d094e 0x3f408a81971892)))))) (q (q (q (q (q (w 0x21f425a810b12f2 0x129c4a6853b1566 0x38245c340e9814e 0x132c35388870c16) (w 0x3122074c4a701d2 0x1fbc6de8811032e 0xf1c1e98877186a 0xd441980e91102)) (q (w 0x2acc43e86c909e2 0x29c253894d0a76 0x3a4582887e81d3 0x25342b486c9197e) (w 0x2b72074c0a7094e 0x15a407486911742 0x129c364894d197e 0x41c4d440e9814e))) (q (q (w 0x29c01a8ad5022b 0xd45d3887c806b 0xd60748889068e 0x247a09cc6cd09dd) (w 0x22041a38e471762 0x371c4c880fd0a16 0x22243598035110e 0xd605384a701d2)) (q (w 0x144a053c2570b59 0x58a06dc4c701b6 0xd92074c55f0ac6 0x141c69c414d84a6) (w 0x294c23e8c7f0cb6 0x2c04440888310e6 0x1b9c66b418b8d66 0x303412d89868323)))) (q (q (q (w 0x162a12fc6b5170e 0xa1c05a447f8356 0x18ac2588bd68a0b 0x292a283c6c30682) (w 0x61a285c1a90206 0xe920c3c59b0bd6 0x299a1d2c03b087e 0x1a461bf860b13d2)) (q (w 0x1f22223c4471305 0x32ca39ac12d0252 0x110a252c4a3094a 0x1adc56c40a5814a) (w 0xd7634d835c8eb7 0xeca014c0290711 0xa941b282cf067e 0xece03b838990da))) (q (q (w 0x11861ea846117c1 0x1cf61a183390e79 0x1f2636783cb1b25 0x16823f4c4ad13e5) (w 0x1ab40ef8015073e 0x77c1cf85be8b43 0x1ba4698439f8d5a 0x260e0038860902b)) (q (w 0x1c7417c498d90be 0x1b84566471d8bce 0x221a4cec61d1337 0x6643fe49a995aa) (w 0x27a619188f6939b 0x9324f9cd750b6d 0xc8c47449f79a8a 0x281c00389e8940f))))) (q (q (q (q (w 0xf4c507c9db13d3 0x27ce35589f29427 0x166c4f982fb1425 0x266c054801b0c42) (w 0x27dc054801b0c42 0x82400986cf166a 0x45a4cdc0a900ca 0x26c220843f1972)) (q (w 0x161c2c28147018a 0x93414682b10ada 0x1c8433c868d0592 0x1eb467482f90e52) (w 0x6c17d859b0d9e 0xbf4030805b07a6 0x2a410480650026 0x15b2146c99b0ba6))) (q (q (w 0x1c8439483d30e56 0x2a4032820919d2 0xac64cd85d30d9e 0x2941cd8b71022d) (w 0x161c2c2815d028e 0x1c8433c82b10e62 0x1b3c67482f90e52 0xbf402d82fb0b36)) (q (w 0x266c2e9820900ca 0x6c1468621047e 0x34744f440658152 0xe6c25989db05e2) (w 0xf4c17d859b0b66 0x30c40342b18152 0x88c1b280730326 0xbc6152832311b2)))) (q (q (q (w 0x50606181410991 0xbc6178832310d9 0x1fbc43b8db310a9 0x6fc01c814105e2) (w 0x283c35585bf04ba 0xf4c17d859b133a 0xf2c17e806100b6 0xcd415886210152)) (q (w 0x6c4cd828d00ca 0x10ec05240658152 0x32d20a0c441087e 0x97610486cf07a2) (w 0x24a43e18e23130d 0xac61bf883e851b 0xbc607e810b0839 0xea21cdc6671385))) (q (q (w 0x145c4fa43a98d92 0xf466a5857f0b02 0x1cec43f8c590819 0x18c436986db13ba) (w 0xd1c38a89850c66 0x21cc29d80e9171e 0x3a601a8b9510f2 0x103c2c587a91341)) (q (w 0x23c41980e9081b 0x221c528887a883b 0x10bc67244b397ee 0x2582217c0bf13e2) (w 0x2ca2b6cc6504f2 0x4c43264287850e 0x5ce2b081728b0b 0x286201ec1b70079)))))))) (q (q (q (q (q (q (q (w 0x1ab406841b7834e 0x161e35f8c5c81a3 0x1faa299c4ad0a65 0x129c1f945b3895e) (w 0x8f635f823c87e7 0x37ca326c56b1279 0x1a7c53447eb8d3a 0x186e2fc861a927b)) (q (w 0x2ed23e3c6570f8d 0x1a0c40a499b891a 0x205635a886a8d07 0x111a0dec6e10379) (w 0xdfc0e744478d82 0x1b0635d8e46839f 0x14a2435cbeb1161 0x1aac3cc436b86d6))) (q (q (w 0x94636182508a53 0x2f1a3ccccbf1879 0x2dac080436d86da 0x81e0d182068203) (w 0x2d2458c2131165 0x2d606680c504fe 0x22ce3d183490ef9 0x17fc2fe8a5b1135)) (q (w 0xe601c81808bfb 0x6024eec5990301 0xb2c07249f589c2 0x27de00987ac81cb) (w 0x19ba507c0150151 0x27c20b4c1690f72 0x104c2be86470a6a 0x1f7a29ac77b0f6a)))) (q (q (q (w 0xdce1b9837515e6 0x159439588b512a9 0x1ed600388e08c8f 0x1f8a23bc4771c59) (w 0xbaa3dcc12b025e 0x25723efc307060a 0x2576366859b0bd2 0x33223acc5650eb1)) (q (w 0x3412509c6c90aca 0x3fc6764a198e5a 0x2886248814a81ff 0x2916003807711c5) (w 0x29144788cdf11c5 0x30c155830094b7 0x1846b58177020a 0x5de27681b900b6))) (q (q (w 0x5dc09781b70845 0x162c0a88493175a 0x157c4d6850f029e 0x6ac00388f11096) (w 0x5de2458a20829f 0x241c1bc861d0885 0x18c43c18a01097a 0x261438a89310db6)) (q (w 0x10a43768911116e 0xaae46983470d2e 0x31643d882a109f9 0x18cc3188781130e) (w 0x2e3c4c287150db6 0x2dc2b88911116e 0x241c1ed8917068e 0x10a404d82ab16aa))))) (q (q (q (q (w 0x162c29d85630296 0x1d6448b814f02ee 0x23c40d5815f0ae2 0x158c2c540b7800e) (w 0x2dc52d414f8916 0x5de52288f0816f 0x52a155c1a9153d 0x5dc5c682ab1b96)) (q (w 0x2dc29588008297 0x2de0a5872b122e 0x25b20a5c43106cd 0x66c63042ab826a) (w 0x1dc42f419b8906 0x9e42e7436790da 0x19342c8427184e2 0x10c631288b48847))) (q (q (w 0x2112221c1ef0a0d 0xe841f944fd8112 0x141e0ab880c87e7 0x143e08480fb0fa9) (w 0x288a295c8bb1385 0x2c5a2c8c0eb020a 0x1e43ea45cf8112 0x4ac3ea46258102)) (q (w 0x6541d9464d825e 0x23623acc00711d2 0xbfc1c447b194fe 0x20d4413872c8713) (w 0x201c435858b0b26 0x214420a83890332 0x30721c4c6af021a 0x162c47b853b1592)))) (q (q (q (w 0x1e2419f82fb19e6 0x200625489528fab 0xbfc3ea81930765 0x23dc08684c9086e) (w 0x1d6447b43b399e6 0xe223acc2ff19e6 0x6a43ee88070916 0xecc0b687591052)) (q (w 0xcfc17f886d1002 0x2ffa1c4c9030f12 0x23da1d9cb6d0756 0xe243c48d7f19e6) (w 0x6744fd886c8713 0x69c0bd4759867e 0x16044148d53020a 0x1f561c488e91856))) (q (q (w 0x2d643ef82530f0d 0xcfc35c819d06ca 0xf041458b24904f 0x2d452389150ac6) (w 0x124c04b81e503de 0x21b43ee880705ce 0x209c48182ff0352 0x464167891902be)) (q (w 0xcfc3268089025e 0xe24474800711ee 0xbac15f88ba908b 0x21b4192831505ce) (w 0xcfc35c88c31232 0x211441482ff1097 0x23dc08c864d0046 0x21161c488e9000e)))))) (q (q (q (q (q (w 0x24543d1863705a1 0x24c438889ab0ab6 0x230c48c86650936 0x8ca168c3470d66) (w 0x130c25f849f0942 0x22de5b6891490d7 0x13046bb811b1551 0x156c16881951282)) (q (w 0x51c07581051052 0x4bc02288c31232 0xd043ee88070c4a 0x23dc17f886d0d2e) (w 0x5c1c488e9000e 0xb4646c840b0806 0x14bc28e81951af5 0x3ac082886b1052))) (q (q (w 0x201c31282d1028e 0x230c48c88d90fba 0x4bc022801710da 0x1e241a0800711ee) (w 0x23a434b892105fe 0x1b3458a42d18712 0x7bc314891512be 0x14ec629871503ca)) (q (w 0xd0416883c909da 0x1c47b812f0f12 0xbfc1c488e910da 0xf1c58a42d19242) (w 0x18a448a895f0d9a 0x314c38a81e503de 0xeac1e388b68807 0x2114201853b09da)))) (q (q (q (w 0xbfc436800711ee 0x100e1a0838911d2 0xfa4205c481100d 0x4240a3806b0102) (w 0xeac5b68915081e 0x1c47b885109da 0xe2447482ff10da 0x33c312840a90a3)) (q (w 0xfa41f3844b0466 0x13c2205c91900d6 0x102c1d585e70d12 0x18a448a86cd028e) (w 0x1b6c02781e503de 0x26144a08c530e2a 0x1c47b88510a76 0xbfc43682d10a1e))) (q (q (w 0x23641a0838911d2 0x3ca168c9210806 0x7b42a9884b17a6 0x114c5e6866d057e) (w 0x250417582e70046 0xb4408c864d165e 0xb3c46189190682 0x2484359800711ee)) (q (w 0x23a434b82ff10da 0x30aa168c7890712 0x1644414849b1466 0x1a5c00388f7020a) (w 0xfb2201c38911d2 0x13c620440b8a4a 0xe043c387df1a2a 0x12f425f82910536))))) (q (q (q (q (w 0x1ae42bb857306ca 0x1c41f545738d2e 0x4843d382330e72 0x209c2a0854b0236) (w 0x102c46189190ae6 0x1e2420c82cf10da 0xe24474869705fe 0x11b4618818e8ae7)) (q (w 0x1f542c0828f0292 0x17dc403819d06ca 0x13d20c7c2ff10da 0x126c11980711ad2) (w 0x14ec2b9854b13a2 0x63c23b811b0242 0x24640ce8827163e 0xf6c00388f70d92))) (q (q (w 0x21b416887890816 0xb3c1c488e905fe 0x11bc02682328817 0xfa41f3819d163e) (w 0x25340a483ab0a76 0x33c25787430b66 0x100c205806b0c4a 0x1b2448c85f7100e)) (q (w 0xb44436800711ee 0x1361c488e905fe 0x30d44038081031d 0x1c47b864d07b6) (w 0x5261c488e9009a 0x5242a0854b0f4d 0x19b415f87390832 0xb9c175802303da)))) (q (q (q (w 0x246402681190c9a 0x21b400388f71186 0x1a5c17f87890d72 0x1e2419f838911d2) (w 0x367c48a404d9206 0x1ac2e782a31816 0x100c4df8147100e 0x1e2402688d9108a)) (q (w 0x21b400388f71206 0xb4417f838911d2 0x4ac2578ab2809b 0x25cc28781468293) (w 0xb4402681490b9e 0xe24474800711ee 0x4c4422889e831f 0x23a400388f7031e))) (q (q (w 0x6dc403418f8712 0x21b442587dd1052 0x193444f833f0046 0x23dc17f81190262) (w 0x100e1c488e9000e 0x1ac3c482a51b3d 0xf342878915028e 0x159417f886d199a)) (q (w 0xb4402684031546 0xe24474800711ee 0x30ec1cf890c8817 0x35ac03586250126) (w 0x23640a482ff028e 0xeac5598689031e 0x102c0b68d831546 0x159436484030f52))))))) (q (q (q (q (q (q (w 0x23a400388f705a2 0x16fa1cfc04d0712 0x1304486837905ba 0x1a5c1cf80eb14ce) (w 0x126c33b818f11b2 0x5b46c18ab30d12 0x1b2420187a90816 0x1c47b82d10aca)) (q (w 0x136026838911d2 0x201a0b6c33f0fb9 0x1340c981ad15a2 0x1d643c4404d867e) (w 0x134481418f85fe 0x1022026c789031e 0x1a545c3418f9c22 0x299c21a89d085a3))) (q (q (w 0x264a16ec37f0986 0x120c6d043899afe 0x58c1eb8a60873f 0x268c001866e87af) (w 0x235c35a85970c5e 0x1d043ce81fd01a6 0xb7420987a713a2 0xdfc5088b21089e)) (q (w 0x1834307803510f2 0x1dc43c68c9f00de 0x21cc441847d0146 0x134c34a808f10ee) (w 0xb72001c88717ee 0x1c4037814701d6 0x3a444440a380d6 0x2fdc0478c6b1952)))) (q (q (q (w 0x3ac13141fd910e 0x11c403580a3028e 0x7f41d583e51876 0x220c1bf8131035a) (w 0x1a5404788770b3a 0xc43e888717ee 0x98e01a88788147 0x28e4438bf70146)) (q (w 0x100e443803517ed 0x1fbc20189c510f1 0x221c04788770146 0x10740db884c8147) (w 0x65412388111112 0x2fdc366833f06ca 0x18a437a4247835a 0x220457f8b091112))) (q (q (w 0xa94001887d048e 0x21dc1bf8a7f0fde 0x21c44438bf7011e 0x221c5fb82630146) (w 0x1f1c2bc8a308007 0x88413c802906ca 0x1f5c3c78d250c72 0xd7423e87a30ef6)) (q (w 0xa9430588731106 0x28e00189b90896 0x1f1c123c77b15d5 0x2bb451881c90dae) (w 0x309c00144038c16 0x12140c98ad08813 0x1dd43d9858b04f2 0x58c3cd879d0ace))))) (q (q (q (q (w 0x1024213897d0496 0x21dc193831708da 0xca46b684f710fa 0x112c38580a30806) (w 0x1e344dc82a5132a 0x21e401a887b0d6e 0x220c001869b0c16 0x2ea4159424b90e6)) (q (w 0x882201c3ab07c2 0x28c413a87c707c6 0x100c2138d6d130e 0xc9c12583db0bea) (w 0x26e40518329062e 0x26543c686290896 0x21e401a887b0d6e 0x84c2ce88731106))) (q (q (w 0xc440860b0d36 0x103a051c70b054a 0x21f40db8565109a 0xac453f85230fde) (w 0x276c305883306fe 0xc1948811096a 0x266c0d4858a8497 0x276c291887d0aca)) (q (w 0x2ea45924403896a 0x26541fd862900d6 0xa94305883f06f2 0x276c2b2899b078e) (w 0x92c43b8403096a 0x102600183291022 0x18a438f853b1b0d 0x1cc451889950da6)))) (q (q (q (w 0x21dc201840910fa 0x28c19488110496 0xc44086ed0d8e 0x388c6f240a3854a) (w 0x1e3436f89b9130e 0xc9c35983171ae2 0x220c05188890daa 0xc305869b10e6)) (q (w 0x8544ca40a3854a 0x1ddc43c42158c16 0x8544dc8b390fd6 0x2b5418b83270f1a) (w 0x182c43982d106f2 0x2c0a001c0030146 0xbaa051c60b06ba 0x132210ac6c5145e))) (q (q (w 0x8fc4e3424b873a 0x1c7a1aec4c913ea 0x19dc218439d8ce6 0x122c29983d68807) (w 0x16ea1ebc8410922 0x152c4c344098872 0x109e0ce8afa8817 0x10c61e4808d1b79)) (q (w 0x158c635444b89da 0xc43f446f879a 0x1fbc0d6841c8a1f 0x2fdc04788771162) (w 0x2fdc098850f0d4a 0x204220ec8890d9e 0xca46f3872d0de6 0x21f420e88871112)))))) (q (q (q (q (q (w 0x143e10487e4883b 0x109a2b9c77715a5 0x107444488790a46 0x31243868364884f) (w 0x21dc152847d193e 0x1074444819d011e 0x10742138886883b 0x109e01a84b2883b)) (q (w 0xb8c4c98889083a 0x12ce1718992883b 0x2ada2bbcce90e51 0x30e4394457985c6) (w 0x21522c8c6850936 0x58a2e7c5790006 0x17de3558d751902 0x26dc181849b1139))) (q (q (w 0x87c0f286831a62 0x170c17181bf03ba 0x27f44db41dd8b36 0xe542944303849a) (w 0x15e42f489db0a53 0x1362312c5cf10fe 0x106c2528cb30aa2 0x1e543f28379019e)) (q (w 0xf5420a84450ee6 0x1dac2ef83ab0412 0x107436788731106 0x276c355859b10aa) (w 0x21dc35b8bf70af2 0x2704571441b90f6 0x974178846119d2 0x164420d85d70b36)))) (q (q (q (w 0x21fc4ed86ab0756 0x1adc31288330b9e 0x976367841d10f6 0x1ca46d885610e61) (w 0x3c096806519d2 0x175c12e83d5002e 0x107420d8bf70d9e 0x1962e7887f0c4a)) (q (w 0x1b9c2fb82a51391 0x1f942558a390606 0x15e44ed86ab10aa 0x8140f28833083a) (w 0x1b3c03285e70412 0x9762e7887f0b36 0x974085883b02c5 0x106e2e7887f13b6))) (q (q (w 0xe8420d84a9099d 0x276c355825d0216 0x204212ec5cf10fe 0x31243f78197148e) (w 0x11a42b3887d186a 0x1ca20cbc53b08ba 0x1aac1d081971a02 0x1bc6aa81d2832f)) (q (w 0xa9410e822100e2 0x33c2558303049e 0x97417881970fca 0x179c0f282050412) (w 0x1b3c439883300ca 0x21dc2cd8855083a 0x15e431289db0d56 0x27ca032c5cf10fe))))) (q (q (q (q (w 0x28e437381630c42 0x1b3c10485d50fca 0x107431d86ab0b36 0x2c140aa8b1c832f) (w 0x1fbc03c887d022a 0xa9464b87e51ab6 0x8fc0cb8ce91472 0x215436788330606)) (q (w 0x15e44ed86ab0b36 0x18f431485cf10fe 0x21dc20e80650c76 0xbe20cbcae30c4a) (w 0x65c34684ab0a1e 0x65e4ed86cf15c6 0x137c0218b1303b9 0x17546ea8119027e))) (q (q (w 0x12a40b181411a7a 0x220c419868d0936 0x18a4355859b10aa 0x42c43d88770d6e) (w 0x173c43f89db0742 0x65c00783d50af2 0x189420e80650c76 0x65c08583a1099a)) (q (w 0x173c43f89db0d56 0x257c33b85ca80cb 0x17a42cd83c70262 0x23c001887f0732) (w 0x4fe2bc885510ee 0x50627a85db0e51 0x1cc20cbc53b0171 0xf6439481d38dc2)))) (q (q (q (w 0x11f464f8629032e 0x107409f86cf0ae2 0x15e442a80650262 0x1ca42ed81ba827f) (w 0x32a455986850d1a 0x4c409f887d0aca 0x4fe032841d0d9e 0x14ec2b28d8710f9)) (q (w 0x24bc419840e83bb 0x221a09fc065027e 0x312443b808f03ba 0x14ec2b2887d033a) (w 0x98c032841d027e 0x25e40c0406580ca 0xca456a81930132 0xa943ee83650fde))) (q (q (w 0xd45fb8887027f 0x361a102c85510f2 0x2c7c18b87e10816 0xcd4210425d833a) (w 0x58a131c57900ca 0x11bc20787a90a16 0x20cc0ca88110262 0x814003887b0aca)) (q (w 0x15e4032833513ee 0x98c43e841d0d9e 0xcd44fd8854840b 0x196102857900ca) (w 0x11f443b81310895 0x148c1cf85830fde 0x12d44ed8833033a 0x13f2102c3291022))))))))) (q (q (q (q (q (q (q (q (w 0x30043f281310352 0x21f419488111ac6 0x12d44ed81dd040a 0x162c42087ee84c7) (w 0x1ea433b89931162 0xb8c09881a9175a 0x38ac43f88770da2 0x81443e826310ee)) (q (w 0x12d44ed888103ba 0x77603283291022 0x1bd40fe84630f99 0x2e720fec88700ca) (w 0x18a44eb82058c3e 0x284439d8d390d4a 0x1b84439883307ca 0x21dc43e847d032e))) (q (q (w 0x5f2131c887011e 0x2e743f78265034e 0x275c1ab861702ba 0x21f437088330e52) (w 0x18a464f899284cb 0x13d433b84af04ca 0xb8c13183ab172e 0x11dc58f81310da2)) (q (w 0x67423e81971822 0x12d44ed81fd10fa 0x774443808f10ee 0x67423e8583142e) (w 0x12d44ed81fd10fa 0x774443808f10ee 0xeac29d8c6a832f 0x19444086c11366)))) (q (q (q (w 0x276c0cb8889068e 0x40c6854197896a 0x7c62cb81f083bb 0x7f60cb842710f1) (w 0x21e401a8a4d10f5 0xc5c12f4263833a 0x1eac264887f06f2 0x352c28b844712f2)) (q (w 0x220c0e88c631486 0x2fdc443869310e6 0x21e401a887b0a8e 0x22041318877033a) (w 0x98e43e819700ca 0xd45fb8573110d 0x38fc1948d6c84cb 0x21cc441826506f2))) (q (q (w 0x221c27c82630ae2 0x21ec1d880bf17ee 0x22040cb8879006a 0x26044ba426580ca) (w 0x2314427887a8607 0x30bc44343d58756 0x7f444482630606 0x2fe21ecc19710f2)) (q (w 0x165c4a88a3106fa 0x21cc1ec86ab10fe 0x221c19383170d6a 0xf5413288810606) (w 0x1b2c131853b07b6 0x65c43c81fd1112 0x48c6ac426580ca 0x21ec0a5824f0af6))))) (q (q (q (q (w 0x19cc01a824713ae 0x388c5be84c7005e 0x9d43168379062e 0xc52c860b0c52) (w 0x21fc2cb8abd12a2 0xb8c43988830f56 0x221c349826510ee 0x2224131853b0606)) (q (w 0x20cc0cb887903fa 0x91e03288810d6a 0x21541bc809107f5 0x165c0018a591686) (w 0x91c1d587ab10fe 0x194440826510ee 0x22241318303110e 0x91e0cb887903fa))) (q (q (w 0x1eac43f80031325 0x21dc0cb887905c6 0x18a40f28576849f 0x99636585c90b9a) (w 0x19444083b1049d 0x65c43c803510f6 0x128c19386588607 0x21fc18184d912a2)) (q (w 0x159c0b18b050852 0x220435a88730ac2 0x91c0fe888900ca 0x2fdc443887b04c6) (w 0x98e0cb8879006a 0x27dc09f83171ab1 0x1734132862f066a 0x4645bc8327131e)))) (q (q (q (w 0xec449189370cd2 0x22241718883049e 0x98c43d824703fa 0x221c03288810d6a) (w 0x65c43c803517ee 0x6b4420858a827f 0x12a433b88b10fde 0x2b4a001c00310fe)) (q (w 0xc43b8969022a 0x137c29d81190966 0x220435a883309b2 0x221c43d84ab0936) (w 0x21e409f84a717ee 0x17c2001c065032e 0x33d410983fb072a 0x2fac3f284b31226))) (q (q (w 0xc1d588c512d2 0x12a425580651066 0x21e409f84a710f6 0x151c4914003832e) (w 0x21ec24d80651102 0x65c43c813f094e 0x1e420fec00310fa 0x91e43c85471486)) (q (w 0xde41ca825f10fd 0x7441238d4b0a2e 0x24940ce8547062e 0xc43e81fd10ee) (w 0x21ec5fb88870d26 0x21e409f849b094e 0x22044398883032e 0x7642f9400380ca)))))) (q (q (q (q (q (w 0x21c2032c5b70b7e 0x11aa09fc0031272 0xc180419788fa 0x7f623e8da483b3) (w 0x221a123c613053d 0x4fe43e808f027e 0x166c2ee8d8d0b6d 0x93e3148a530d9a)) (q (w 0x34e438886650831 0x21cc2ce86a5049e 0x2c0401a8b9510f2 0x221c00188710d72) (w 0x7f443b424f88fa 0x320fec87d027e 0x21fc00188710a9a 0x21f401a8b95001b))) (q (q (w 0xd4412a861a84bf 0x62c329823d0c9e 0x16742f5818b94a6 0x21e4291852104be) (w 0xc43881d903fa 0x21dc43e847d006a 0x170c0c5425f827e 0x62e23e800310e2)) (q (w 0x5ea131c0031825 0x54422a803d0326 0x58c1bc87e913ca 0xeac1e680df07ca) (w 0x187431485dd0bbe 0x98c32d824f1a72 0x1b34325859b030e 0x1674352818b1102)))) (q (q (q (w 0x221c28a852110e6 0x21e429185251022 0x11f401a81d903fa 0x97c09f887710fa) (w 0x21f401a8b95001a 0x2fdc6c48886801b 0xd4c43e800d10f6 0x21c2006c00310e2)) (q (w 0xf643e80031afe 0x15fc06fc19d10f9 0x21f404788870a46 0xf443d803510f2) (w 0x4fc6e48876827f 0x2ae464b413f90fa 0xb7c16a415195a2 0xe0403a828f0e96))) (q (q (w 0x1841f283e91476 0x11423e83ab079e 0x2bbc01284c0830f 0x46c5bb82330e82) (w 0x1f94022854b104e 0x21cc441849b095e 0x2e540018871027e 0x21e443e85150a46)) (q (w 0x11601e887b006a 0x152c41381210465 0x61c1f287e5019e 0x213402284f50756) (w 0x222436482131106 0x204409f853b001a 0x21dc23e800310e2 0x21e443e85150a46))))) (q (q (q (q (w 0x22c01e887b006a 0x1fbc0db81d90fde 0x148c44386e102a2 0x1b2443b847d0b06) (w 0x4fc29d800d1112 0xf443d803510f2 0x972006c87d1022 0x340478887064e)) (q (w 0x6c443c88731106 0x21ec01a800310e2 0x221a006c87d007a 0x21dc04780458652) (w 0x34292858308fa 0x21ec01a887910fa 0x2e72006c0df007a 0x7bc1d9403d8c46))) (q (q (w 0xd2c45940df8682 0xc74198855b0aa6 0x21cc4418877150a 0x21c41a986d50d72) (w 0x30b41c6413f8006 0x132c355887f0c16 0x11b45fb88870952 0x3443d800710f2)) (q (w 0x3fc0d4835c82a3 0x21fc19486ab1022 0x21dc1548aa70c16 0x58c42084870fde) (w 0x21e4264843702a2 0x221c006887b000e 0x2fdc4d4415197ee 0x1c43c8151020e)))) (q (q (q (w 0x11fc56a415190f6 0x5440068bf7110e 0x54429d894282a3 0x54643d800310e2) (w 0x1fbc001831110e1 0x251a0a8c151030f 0x22220c5c4790c22 0x19fc1f4415182a2)) (q (w 0x29843f283ab0046 0xaf44208779193a 0xc9c3f78d37057e 0xcfc18882e705d6) (w 0x220c4cd88770292 0xc43886b910e6 0x544364800d0aca 0xf5a0ecc46d1112))) (q (q (w 0x544364800d0926 0xc443f741fd9112 0xc43881d903fa 0x64620f819083b3) (w 0x54400685650b51 0x61e0c381d91112 0x1594001875110e1 0x5440c388870e56)) (q (w 0x2aca0c3c889001a 0x21520ecc9550cee 0x1cc2db85bf0456 0x1fbc6c1843710fe) (w 0x21040b18a1107d2 0xeac2c587b708da 0x2a8c11c86770d12 0x1b242b281a91566))))))) (q (q (q (q (q (q (w 0x61c08c83a910f2 0x58e006888902a2 0x21da0fec1a90019 0x141c551416382c6) (w 0x20cc0fe81630472 0x544364800d0aca 0x58e0c381191112 0x61c08c872b03b1)) (q (w 0x114006888902a2 0x294a022c1631022 0x3a41a086290b5e 0x1145fb800d165e) (w 0x221c047800310e2 0x3407484ec82a3 0x221c047804517ee 0x27c20a8c1510232))) (q (q (w 0x36aa0b1c6490976 0x2c9427681e50232 0x18a4022800310e2 0x11400188711b6a) (w 0xc442418782a2 0x61c43d804502a2 0x5445f68044830f 0x2f540018871030e)) (q (w 0x1140a8800310e2 0x114543887a82a3 0x3dc08c8b1a830f 0x1ae40358025028e) (w 0x20440d4800310e2 0xf9a07bc0eb001a 0xeac07b83e902c6 0x162a07bc04502a2)))) (q (q (q (w 0x1b6445f416388da 0x27c432a84b704a6 0x18c431986930d72 0xbac02389d083b3) (w 0x7642be82bd0db2 0x58c1f483e50702 0x6a407b86910366 0x21c435c8633001a)) (q (w 0x2a1429d86930006 0x18c43d387531022 0x11421788731106 0x4fc2a981510756) (w 0xd41e3887910ee 0x170c0a88a85030e 0x21c41a98693008a 0x21c45f680450006))) (q (q (w 0x1302023c0450006 0x168c2c540f793a2 0x114074846d0902 0x221c5fb808f10ee) (w 0xcea09fc00d008e 0xc438800d0682 0x17ac2db4163808a 0x125c458843910aa)) (q (w 0x166c35283790fde 0xeac09f83e50e76 0x21e407481630b16 0x23c43b8045006a) (w 0x221c0a88bf7079a 0x1fa20c3c00d008e 0x61c42089ad059a 0x1a942cd81630b16))))) (q (q (q (q (w 0x3a409f83e50e76 0x21dc01a86cd10f2 0x11c443808f17ee 0xeac022800d0006) (w 0xd4c388400d82a2 0x21c435c85c90cc6 0x22040a883ab0006 0xe006804514a6)) (q (w 0x272c5af834b130d 0x1a4c1938185062e 0x249c2a9855b0daa 0x28144c3400d868e) (w 0xb9c33682bd04ea 0xc9c4bb800d05d6 0x249c2a9855b0daa 0x94c480400d868e))) (q (q (w 0x2c0436e8d4b0b02 0x6741b28a6516c6 0x11342e44035868e 0x15842b38bc0808b) (w 0x14cc296801a808f 0x51c0458300811f 0x4fe03b87b481d3 0x194a0a8c47d1a65)) (q (w 0x2a20b1c3e514f2 0x75422c41879356 0x76607e80a883ab 0x7f625389911b8e) (w 0x2a32115c12f1355 0x1c474424f857e 0x15a40c8425d91ee 0x7cc4f5827a8323)))) (q (q (q (w 0x7ce1a882770c6e 0x1b9c2b489b512cd 0x1bdc57384c884bf 0xf1c14480a884c7) (w 0x1fc05442659816 0x8e213bc4fd028e 0x25f213dc6c90ad2 0x25c05a4289821a)) (q (w 0x4d409980a8853f 0x1adc35a88f0826b 0xc0e00388ea85ab 0x1c40d431d91f2) (w 0x1ea44064331903a 0x4ce368813314c6 0xcee478800711c5 0x23b21aec31b130d))) (q (q (w 0x4fc477437d94ae 0x268c2198028871b 0x117c24a402996fe 0x20dc07582628767) (w 0xeca131c1c715da 0x12442c943b38876 0xf56193877e879f 0x261a09ac135030d)) (q (w 0x1e41ba41879666 0x36121ebc14703ba 0x1a6c5ba43d98a7a 0x36a41ff440b8c16) (w 0xd7220cc3fd0566 0x484690435d865a 0xb8c0028bcf05b2 0x2f8a16cc6a3056e)))))) (q (q (q (q (q (w 0x2f3c4f1811903ca 0x1a4425c8d728837 0x13ba205c60b0816 0x4bc054441d8256) (w 0xbac12782e68843 0x381a127c2e3000a 0x18c46ec898718b2 0x195c33186db0c66)) (q (w 0x142c387130e2a 0x1d3a213c6bf05c6 0x27bc53686a103da 0x1415b8313063e) (w 0x164a219c2a505c6 0x1084207443b95ca 0x1084095840e8843 0x111625484ca8843))) (q (q (w 0x217a223c0591561 0x2fd222ac85d06fe 0x244c516445999fa 0xff222ec48d090e) (w 0x345a02cc3cb00b2 0x75c4364461802a 0x15c031841883af 0x1a3426282ae80af)) (q (w 0x1066194881c855f 0x125600f801b141d 0x11fa1e7c1ab079d 0x1af427644ab8922) (w 0x15ac4e744b79652 0x19ac2d544b98c76 0x383225dc2eb049e 0x6c23044c58a7a)))) (q (q (q (w 0x93c309830a88c3 0x99c055430b85d6 0x2ae2e181e51c72 0x1952266c48d0929) (w 0x1252215c82d0856 0xf3c2c68d050ac2 0x22d40da8402899f 0x10b459c41b58ce6)) (q (w 0x1802201c6510caa 0x36c265442d83de 0x25f206dc6e30d4e 0xa2c06144f5820e) (w 0x143e2b581e88a0f 0x217a296c6731a01 0x10a40f44533800e 0x15541a885348a7b))) (q (q (w 0x2ee44bb823d1c7a 0x155636a869311ce 0xd22b9c3c1194d 0xc0201ac6b30a9a) (w 0x7a22bbc14715c2 0x307c2538b3712d6 0x15ee67980028af3 0x164608283230005)) (q (w 0xc8c2d1c1130005 0xa2d5c6ed03ae 0x15a459d4105820a 0xb1c00145af883e) (w 0x44e0898180858f 0x92a2e5c6731595 0x2d7c329424b8216 0x2be41b245cd8c66))))) (q (q (q (q (w 0x246403b88e48b9f 0x14d423e82468bb7 0x11e41f545f7930e 0x35426f414b8296) (w 0x1ce413884a502d2 0x38f44ca83e107c6 0x2d7c1a485cd0c2a 0x1b5434982350c66)) (q (w 0x1c403786b308ae 0x11e43c640d58012 0x3542be82370bee 0x1de206ac00908ae) (w 0x15b41f0824706d6 0x1044251854f16c2 0x35603886b301aa 0xa086c10d0005))) (q (q (w 0x43c001423585c2 0x45e1678116821f 0xa07dc0fb0005 0x1aa400141098212) (w 0x9c63578002848f 0xa170c6ad0005 0xbec00142ff85fe 0xb6e16d800285f7)) (q (w 0xa162c2c50005 0x77c00141db83b6 0xc06167830083bf 0xa0f0c2cf03c1) (w 0xb3c166436b92a6 0xf8654e8002859b 0xa208c8350005 0x2e2c00144a596a6)))) (q (q (q (w 0x15b6673800289bf 0xa2fbccb10005 0xb3c40b460197d2 0x35e06b80028c43) (w 0x27b2312c96f0005 0xb3c0c1462d859e 0x34606880028307 0xa31cc2cf0f89)) (q (w 0xb3c01c464b9526 0x16862d080028073 0x2922fec2cf0bf9 0x200400140a5859e) (w 0x13602680028c9b 0xa074c2cf01d1 0xabc00142898512 0x14a61678528855f))) (q (q (w 0xa167c2cf0aed 0x26bc60140038226 0x1ac447a4113870e 0x198c49886970202) (w 0x1c5431986310e26 0x1fac1ee835c870f 0xf7636a860b1ae2 0x19d40f28a970b75)) (q (w 0x6fc304865307d2 0x1204458822106f2 0x1cc53e8baf154e 0x15de10983db054e) (w 0xd7232dc1030525 0xd7636a87eb1ae2 0x388c1828b5f1c51 0x25844bb8d710ca2)))))))) (q (q (q (q (q (q (w 0x1b5434986b31c7a 0x1ca40e987248ceb 0xb1434741d38d8e 0x121c266467f8dd2) (w 0x22fc5b98986899b 0x8d2341c60b0fd6 0x129c582469b858a 0x12c632e84b08d53)) (q (w 0x9921eac31707a9 0x1ca2132c3c7190e 0x18ec2f68b2505ee 0x1a2434284ed192a) (w 0x19761e386cd09d6 0x1ab645d8b7b0e7d 0x182c3098df104b1 0x166c36386bc84b3))) (q (q (w 0x1ac62538b368d5f 0x31621b9c01306e5 0x4bc27646bd8ab6 0x2fec63346c58792) (w 0x4c20b46cf8792 0x19c43678beb01fa 0x12341c7897d12d6 0x2a8400d448d894e)) (q (w 0x2a2367c3c909e6 0x2fac24684a7011e 0x4bc36746d781fa 0x1b5c33884c706e2) (w 0x129c5f580fd0026 0x4c1b846d7891a 0x19c404784c9072e 0x123425386d70996)))) (q (q (q (w 0x8e40708512811f 0x28dc047801f0abe 0x1b5c26586710ce6 0x237200fc4a7091a) (w 0x17942aa408f9b5e 0xdc60bc818c81c3 0xd221cbc5650845 0x1efc2ae44238d66)) (q (w 0x1acc6a4448d8f02 0x7b409082ec8aab 0x1096038842485db 0x157613885a31315) (w 0x179603f812f028d 0x105e08180f9082d 0x1b5e191870511ed 0x1ae413a827913c1))) (q (q (w 0x1b7e0ca881c8db3 0xfec1e282f1198d 0x4c1878969072a 0x1ddc30e888c85e3) (w 0xbc4230856d014a 0x1a241ca86ab04e6 0x240a139c30f0952 0x66e47b88070336)) (q (w 0x592178c32f103d 0x147c2be4165852a 0x122423042958dee 0xa9c4c387e70852) (w 0x59414a8655098a 0xc6c196881d124a 0x203c236849b065e 0xbc44cb832f1046))))) (q (q (q (q (w 0x14642a1429588da 0x24940b2831919aa 0x245441489030656 0xa5448c88f710da) (w 0xe5429487770bd2 0x11b4253849b0012 0x12a4009827308ba 0x116c2304165861e)) (q (w 0x17bc4ad83fd0872 0x12a434483950d56 0x9cc187801312d2 0x118421c8cba852b) (w 0x1c1a153c4a90d0a 0xc8440e42f18d56 0xbc634282f08633 0x1dc43089d90ff5))) (q (q (w 0xa9c24482f10c12 0x9cc23684a702ca 0x1eac2b68295061e 0x9ce34986f882cb) (w 0x1c0a14ac5e90d5d 0xd9a153c6e10e36 0xc042bd42f1800e 0xfdc2c9430f85c6)) (q (w 0x23040fe81470e5a 0x92c0ea886714be 0x21bc24a83ab0d66 0x15942b1855f18ce) (w 0x2eac36881310a76 0xc3e253830f10ae 0x36ec42b8c6f10dd 0x203c3f682a90622)))) (q (q (q (w 0xaa618781a9035a 0x75a187c32305f5 0xaa4430831b80ee 0x159c528886e8657) (w 0x2184178832b08fe 0x1042196c48b0552 0xb3c363816300c6 0x219c51a859b022a)) (q (w 0x29f462a886500d6 0x133432a885d0c16 0x6a41bc858b08da 0x159c3e981070eee) (w 0x1fb41958a5110de 0x2184178882f065a 0x1932031c41f0552 0x132421b84950646))) (q (q (w 0x218417880630b56 0x10fc0c041638552 0x162c3968561092a 0x41c3bb81a90b26) (w 0xaa4430806300ee 0xaa4430831b02c6 0x58e0ed823480c7 0x76e031838910c5)) (q (w 0x76e0ed832305e1 0xc8c0ed855d10c1 0xd2154c6ed03ae 0x2182178c85910d2) (w 0xaa443681db19be 0xbc617888628637 0x2eac42b432b80c6 0x152c29d85411512)))))) (q (q (q (q (w 0x21644348d4d1892 0x68c42e81db10c2 0xc6c407806310c6 0x20342b480da80c7) (w 0x1a9c41785790792 0x18c154886d19b6 0x18e0ed8861094e 0x18e031832b10dd)) (q (w 0x35620edc4cd0b11 0xa8467b42a980a6 0x112c13d850e8637 0x6dc3d2432b905e) (w 0x2d54195812f0256 0x148c241886d0fda 0x31242bf858110ba 0x30ac407886f033a))) (q (q (w 0x217c0038861123e 0x53c0f4432b80c6 0x1b245dd81ad0b5e 0x6e4275432d8aca) (w 0x17cc59f86891426 0x1b240d481570b16 0x218c39381d70aca 0x170c48f886f0656)) (q (w 0x133427b86588373 0xec032436790b2 0x317c3d286890302 0x125c5a28ccd0e12) (w 0x184c30883670b5e 0x11b432986550c12 0x6a4196858b0fa6 0x170c0eb81b90292)))) (w 0x1594364872710da 0xcac431891f10de 0x77 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,959354692097376308),(2,1491011),(3,712789),(4,67),(5,9371959419221404950654),(6,314474553264258576676186243127),(8,981886984422400133),(9,163),(10,119860593524869),(12,119989687954832939647385604),(13,119860593524871),(14,522468140014272531),(15,123709488275657),(16,702641815212294172),(20,802220208106179431311551528969),(24,87971467542661),(26,69826102698050),(28,6198849190676393001013),(29,73752924573644424406089768),(30,1139544861177389229),(31,604184865318429938479321612437),(34,4353927053985891213391),(35,9408852910117939150934),(38,16912449588),(43,70126220915305778919956615),(44,74357498236005667703390343),(47,13825794191),(49,14295564328),(51,609138438975003871658447847592),(59,16980287575),(66,923348437818286213),(71,963886877013344311),(81,123315045764147695556632642),(82,4949492320208892321053154259304501),(83,522476937181429805),(84,9798992004),(85,345767763258634889695437556463690940997638),(89,122607224619151),(90,62871743399174749788635270),(91,1139537164662710374),(92,6510329936),(95,51132458672198),(99,515036255277526834930159779856),(104,8707894651364685422644),(106,314474552120461358316315287561),(107,77078356079842593428635700),(108,8523427206779434082451),(109,626464763342024317485643481222),(110,2150175607069564678944540112306220),(111,8191322712472826601513),(112,314474552969110672597083242551),(113,139653010940109),(114,8080498149338322731155),(115,117661972979867),(116,6715335501243961450549),(121,168799329948897488836578025599462247989268),(123,2353021983004473970993484833800196),(125,10000425012),(127,134154714062995),(128,314472437570264761729487978532),(130,10537312308),(132,10000310324),(134,14295408692),(135,86321663090740),(136,959354692097417349),(137,4280099535395781509125),(138,1013427024684040328),(139,7822122130718134927413),(143,14647106643980540108804),(153,68010010372119423368839315),(154,8523364151434700537988),(155,75566866777478066511208626),(156,1040453574143393942),(159,139103522553943),(160,42374213577181429352227435052864430230),(164,140202833797267),(165,4612235521358769496072),(166,4161118240),(167,1013428127551193233),(168,563003286044188745),(169,3691421718),(171,1013431975708008608),(173,8449545647194900054152),(176,140204713083116),(177,9003042530153074950196),(178,15369674953),(180,166077403523367881697326399971855178416178),(181,51131451834397),(182,3691323409),(183,69826236964909),(185,140204712927451),(186,396185547180326756112685899785),(187,139103657705574),(188,9372022475663905243337),(191,2656412220204165152772),(193,9372085527150213128245),(195,20771337592412197324946041076980236332),(197,68724644716577),(198,1071983720276877513),(199,172883050740102097771987683249555702661164),(200,9445881518899636953303),(203,6510313545),(205,1135030265762152572),(208,1144014372185038888),(215,15089819494550180372486),(216,3691372576),(217,218259904036963),(218,633902378212016725990781411528),(219,10537279621),(221,968378385771675814),(222,77078356151924926679589012),(224,126454307012661),(231,454914145604149284),(232,6510313559),(233,9408911461311812714686),(234,572022030775074886),(235,138549740666920),(236,117107988676740),(237,1153045214564925641),(238,720662262109577349),(239,125905155432500),(240,774711505958502453),(241,1026915284316102788),(244,981897982156013608),(248,2515306024982256044755544745295900),(249,4686004476106796056623),(251,262474117892462852910581342214),(252,10847144907794660253702),(253,10847144912193109417993),(254,139102651064454),(255,1067416890139770916),(258,1139544861513089197),(259,32040113293504824629190685),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(264,126456656355462),(266,391851654649405462),(267,2515281263158786803705049527107612),(268,14647097636781151133702),(277,127008023134343),(280,1148557008301170836),(281,262470492295739760873408970758),(282,1098976176620339252),(283,876585),(284,1108007568822427798),(286,69826370822199),(288,5369102381),(289,7382630433),(291,16980549684),(292,2150158272886773930571461776523270),(293,14295867525),(294,102266259734690),(295,292185888093213519860820262916),(296,463924641380319239),(300,309517956960900548364993863684),(302,138552828133500),(303,631415616657173125778357067908),(305,7858875984734096629801),(306,1040449725382860996),(309,609136323133350497794323972231),(310,981902380739707084),(312,16443416628),(313,68727664902236),(315,7416311779893349351570),(317,140202431144086),(323,122608365469839),(324,117111747321908),(325,16040190086),(326,172884213936297819861400088050945768218668),(329,59243416400319521383055493),(330,631419243951140803181335085207),(331,385041),(334,217710416355372),(335,515045321926093596212807647365),(339,1148557009576779967),(340,262464748901864310168371920935),(341,7932955736241568268423),(342,114903864623172),(343,73753219784624744802328628),(344,486444291267928137),(345,1071984270166769830),(348,68726859538473),(349,75868655510490963856244798),(352,138550679355445),(353,76473561164652604528902238),(354,12550823988),(355,12013690932),(358,100067571884085),(359,50780788048525532894502952),(360,59380540940356),(361,9297839136966555172918),(362,15436791927),(364,314468809648900597147781857298),(365,12013838388),(366,2211045120614873819911350741155844),(367,6375989296),(368,16443547700),(370,1819512527802261548),(371,34088551759894),(374,531454995955261447),(375,6715317457704702353462),(376,123156577640488),(379,105014636109975),(381,1499188),(383,1384500),(384,12215189557),(385,139652204838999),(388,563003284903239712),(389,2535593386345658852688934509658116),(391,1499261),(392,450577),(396,117658213859381),(397,901165),(398,139652339761278),(405,8449365447127732043816),(408,117661972529180),(413,126458200227942),(420,572024230804701231),(421,563013730800607305),(423,807172572984494191654445105224),(430,21104030026472490120722861732894515246),(436,37480242610808752970268700),(437,14295908404),(438,19608263083720390231737777557818490884),(439,32040297594294781580992518),(440,9371986446866886279369),(441,968354193227153462),(442,950348591616016516),(443,124804368728071),(446,139103255052384),(450,1040453574143320214),(451,172883050658960077236609901202725342232629),(453,11953940561512800755716),(454,139103523487844),(459,9445881507353758130336),(461,69827243204646),(462,9445881518900643741918),(463,6510313489),(465,1026937276964864197),(466,116561655931021),(467,1026932878649892996),(468,1148541614467752086),(470,123151745204264),(471,14295474245),(473,1076483470271250573),(475,76472970765305636701053076),(476,1008892638194090080),(477,262468981064691778740520271876),(478,12027736546106405347334),(479,12027736550504854511622),(481,8560329695528098078856),(487,1153045213423575185),(488,20771337609746077662833545067477958688),(490,224858517356590),(491,522459663977790119690865098897),(492,531478088451285014),(494,2576175540340806332195509482569781),(495,222108462784558),(496,118211795779636),(502,53332488560669),(503,3691380765),(504,8707894637619850805385),(505,1031442526463230085),(506,563005485268770889),(513,267426181756996974043675885612),(514,76775866388575340004491462),(515,32038969428706079786713092),(516,8560320689428623818916),(517,37783211962492558833647669),(518,4990044758806729446032636395045009),(519,8523395679379461947524),(520,959355790065434676),(521,15053020595190753755202),(523,923326994590113926),(524,117658214178902),(525,574474001885821943895132921909),(526,1108007568553951379),(528,1040453574143000708),(529,69827176153135),(530,454903697760395269),(531,314468810239372058888145133616),(533,3984951625818382401577),(534,56628540153892),(535,572025877320769606),(536,64987179291709346206105745),(537,3911164653921724964905),(541,77380587534781988608737440),(545,69825901027369),(546,134155117174932),(547,74357498236005668173193351),(549,67103315993876210384027793),(552,495452588557656105),(554,7822320299544079278120),(555,69824827482185),(556,8560302679977648242821),(560,981900731069595794),(563,4353895526038445301828),(565,6510313552),(567,1040455223410811063),(570,2150175605558518084890695901216785),(571,436895898267099168),(575,1013431975908974737),(582,2555846082366163931531987982581826),(586,14631420108),(590,102266125434927),(594,68916630976875146876526644),(597,1013431975707648145),(600,67627347927078),(601,12281348136),(603,609136625549340423124380205224),(604,77380661434359820211380431),(605,19608465959815349118050107863574323222),(609,50583239688212),(612,14295793812),(614,123709689569481),(615,9445881507350066733201),(616,138005085593748),(621,633902378359595112352035946518),(623,1153060603834826804),(624,108313439240333),(626,807167736395659413863899660294),(627,67708074096648892068585638),(630,122060220711062),(633,1013428127551529110),(634,117111747322013),(637,69825901322327),(638,905311496569012357),(639,138546787041320),(640,522469789684899860),(642,113262516625542),(643,72239811696543703319511174),(644,76775866352537745550262422),(645,123708816728197),(648,139102516822173),(659,14295539845),(661,21103644531929143198834536181731049476),(662,138003005079700),(665,116559507546152),(666,172884213733444008428458626167940841947182),(668,2515281262251981731506388558430236),(670,981897979739349032),(682,8523825199),(697,968387732828618887),(699,1108011407313805329),(701,14430150708),(702,37782953658532082238308398),(706,100615448461398),(707,69825297080375),(712,10537312381),(716,16913375373),(719,16039616529),(720,76473007717344430653481012),(721,117108525670452),(722,1040449725517078711),(724,123709957996689),(727,9408947489558740263112),(729,135254360244371),(733,1062977070777794724),(736,1071984270166614182),(738,123705862881296),(741,1130533264211607716),(742,572024230804848687),(743,572009384847474720),(744,69827377618992),(749,68176902283348),(752,69825901404230),(754,968384431541878919),(763,139102651064372),(766,6715146326415883518005),(768,7859258840734296490036),(769,34088081924117),(770,1148557008301646014),(771,47832917008403),(778,8032148671855894959514784274792489),(779,1139548161053564945),(780,626473226745166350079145181329),(781,37480722248663321169739820),(784,954848892909838389),(786,76472970562615615721472052),(787,138554371571884),(790,604186074354943536044338118709),(794,14905541226990418739244),(796,7416410860734418944053),(799,74357498236005668240351430),(800,98531217821736868141146180),(801,131407076245678),(802,139654017433774),(803,1148557008301646022),(805,117112082825268),(806,14698586164),(813,7231862353554427674757),(814,9408879931166014693577),(815,69825297277007),(816,69825297104947),(826,4686036005156035575874),(829,1130521714037350462),(831,77078097897519442973646900),(833,2535563674273300546690661021499436),(837,1148541614467727558),(840,4612208491515204935700),(845,1098981124422664244),(848,454892702778335252),(852,1031444175865422030),(854,551275048163643787629194193084654450524164),(856,1148536116775346377),(862,314469716933741282805770829870),(864,69825901150270),(866,122060220735623),(871,8302003219252859027591),(875,1153051261340926005),(876,61026586763311),(878,69826907979835),(879,117658213859361),(882,7181443145),(885,74357940935341591244529847),(887,222108462784529),(888,1040455223410835663),(890,1148557009174143191),(896,414377899861377029),(898,17181941996),(906,69826371108926),(907,9335151509360161947810),(910,42374132410403302446526724839958691990),(915,140204712960225),(921,1751936540138848260),(922,954863736451006548),(923,1769950938648330244),(924,1787965337157812228),(926,213862125658156),(927,1823994134176776196),(928,1842008532686258180),(932,123705863159836),(934,1031448024156020871),(938,563000536661114948),(939,454917444139032612),(941,17047404663),(942,7248404528),(943,139654017433743),(944,3219749),(945,3252517),(946,5111771404985539376773186914418820),(947,68010268464384321278771216),(948,1148557008704381135),(951,3252519),(954,1769972931565568044),(955,14295793821),(956,1783483730447679532),(957,14352044320389790793794),(958,1819512527466643500),(959,1842030525603495980),(960,14499618272979467206722),(961,2515281263158786803703400460992540),(962,43985767292969),(963,37480611379034499618013212),(965,3350845),(966,7248412713),(969,604186074244249544302201741350),(972,609136020496080754006671147156),(974,3252551),(975,3318087),(977,14942340130748496445506),(978,756685010740740136),(979,14610298737421724516418),(980,1108009218089869462),(982,1148522920622260386),(984,9298059801249372774417),(988,1008924524165496928),(989,3318109),(992,1144031417434357813),(993,8523710511),(996,8560329705973458854023),(998,9408979014756534509774),(999,307042076661112988414421516332),(1000,60479918317645),(1001,11275468849),(1005,1143994578694602878),(1006,4161085457),(1007,64875145912342),(1009,1008886589873487968),(1012,76473634987712128990503090),(1013,68726725238869),(1017,238717171281338376),(1018,113811198795911),(1026,12839492374438441771036),(1029,15053034108739421585474),(1030,8043748802220925706402),(1034,7181492262),(1048,68726255427661),(1052,70126220505421030774784055),(1053,125908377247892),(1054,5838921781),(1055,486444291267928132),(1057,34088551882790),(1060,21104030009140724628202379155176013868),(1063,1108007568553976006),(1065,1416257951662916384948123507044762035377733698),(1069,876598),(1077,287234129043011769866463117318),(1082,138548934516764),(1093,6510067729),(1094,16912711733),(1105,58830650777673),(1106,887309742778802308),(1108,69825901346871),(1110,5838921778),(1112,1099004208059064337),(1116,69824827285557),(1117,2150098843603716459575852614696964),(1118,2576140874392338474293128824471596),(1119,2535563671855448907461402672087084),(1124,77078245480477031538720816),(1157,69825297104943),(1161,1013429776953188487),(1165,7248551953),(1167,8523669598),(1172,69827377741879),(1173,20605184107796781495951768475314700316),(1174,7248412689),(1176,69825297276990),(1177,14942340133497879494722),(1178,4353895510643671613462),(1180,69827377766455),(1181,69827176489022),(1182,486445391383535689),(1183,67624126308374),(1184,69825297047574),(1185,6308945975),(1186,531458844581601302),(1187,7248412705),(1188,1148557009039925461),(1189,4353922550386465054790),(1190,1148539965200285846),(1191,1153045213624901777),(1192,531485236082286662),(1195,64987179143083960426365063),(1196,9445872431973909471252),(1198,1040457422434017446),(1199,1040449725517078678),(1201,30240126828564),(1202,77078319285472674971369662),(1203,7933005284632488460420),(1204,950370033166598281),(1208,69827176415287),(1209,9408852905719019782279),(1210,140204713083105),(1211,69827377872958),(1212,81919253839900),(1213,30240126607365),(1214,117111747322004),(1215,139105000128621),(1217,117659019157544),(1218,69827176415294),(1219,262470492037476332793191841836),(1220,1108003719121911891),(1222,117661972627496),(1224,139102516822164),(1225,3624304680),(1228,1044947826982305928),(1230,140204712960205),(1231,959379434061930643),(1232,1013429776952729733),(1233,522474188402360356),(1234,1013428127551529120),(1235,17181941869),(1237,1040449725516660871),(1238,1139534415481462938),(1239,522464290582978580),(1240,140204712927445),(1241,69825901346878),(1245,36876591371247083512586293),(1246,1040445326731427912),(1247,905311496099233937),(1249,69822679760934),(1253,8523218976),(1254,123154966773793),(1256,32039670540121858879045636),(1257,463926290647785513),(1258,981897982156251301),(1259,77078245444448234050519202),(1262,1135037408963960980),(1263,9335097462319832735908),(1264,531458844581601318),(1265,69822679785510),(1267,77078097897519443577815218),(1268,138552828133429),(1271,454892702644117542),(1272,69827377856604),(1276,1026920778988101686),(1277,4161085472),(1278,1148555905367113890),(1279,6510329873),(1280,454914145604223049),(1281,8412616117598292582454),(1283,138552692867125),(1284,53331213467716),(1285,4353927053983474966566),(1286,9408965512754617892927),(1289,1148541614467727495),(1290,55528894308390),(1292,1144052858918396064),(1293,21104029996757394931255398484958101548),(1294,887272903971323924),(1295,252559716987521837668862312452),(1298,436900846605959197),(1299,8043721778971679006760),(1300,5838921766),(1301,9445881522749001547966),(1307,9076811512392852299977),(1309,554659404659050865896937603208),(1310,7674566190327676371077),(1311,13429720619804935921701),(1312,64874877460518),(1314,139103656788055),(1315,936835043887792261),(1316,631423777755100320911433457798),(1317,923325895078477957),(1319,9003056068993060470893),(1320,8523849815),(1322,69825901404205),(1326,32038969428721473016610820),(1329,118210789040275),(1331,454910297112125460),(1335,56630687752199),(1336,8781695141208258961583),(1338,10773348927599370608649),(1339,307042076661112990063823175724),(1341,68726255288356),(1343,40136738152465),(1344,463926292795432998),(1345,4353895502397200211990),(1346,69827377741886),(1349,100066027552821),(1351,56630687899703),(1352,12819284141),(1354,9076870067985376133286),(1357,14942173484365392265222),(1360,1013430327111630998),(1361,1148541614467629206),(1362,33551491843369857588731909),(1363,59378527240209),(1365,1143993478645424169),(1366,4686004479958308077606),(1367,9445881521099733065791),(1370,69826236964912),(1372,9408965512753543241791),(1373,743181909983658117),(1375,139104597409915),(1376,140752589160543),(1378,100066028134454),(1379,138550680191030),(1383,17047142463),(1384,4161011729),(1387,16913301621),(1389,109963377180735),(1396,806209208646557718),(1399,53331213451272),(1400,53332018831392),(1402,2150190453584585897409895756611588),(1403,2515291170608368254910175734235177),(1406,139105000063187),(1411,138003139313814),(1414,53332488708128),(1416,876592),(1420,2515288693821337065024921461604380),(1423,53332421550112),(1424,522470889196527684),(1425,572010485097168925),(1427,9445881522747390746814),(1429,73753035317191153525047376),(1430,3691380768),(1431,69826370789398),(1432,1819512527735136288),(1435,1148536116574019785),(1438,62871559003799854209179781),(1439,9003056068993060839629),(1440,77380586962747860722294825),(1444,563005485268770852),(1445,53331683303456),(1446,123314344747334449425301536),(1448,7859258841283918274708),(1450,9335083938325132976273),(1451,30240126844950),(1453,9408965508355497582782),(1454,531481387455602729),(1458,292188911514702318741695545364),(1459,1040453574143393993),(1460,572022027553513510),(1463,122608030015634),(1467,123314344747336099095494722),(1469,328789163828887559),(1470,522476937315917860),(1471,59380540940324),(1472,4353895526039519092809),(1473,70126220825214540153864254),(1474,860252403705200678),(1476,522473088353935396),(1478,1153060607929049303),(1479,8523595835),(1480,262474118076966323544475885574),(1483,1148538315932745878),(1484,9408884439714182652111),(1485,108312969494662),(1486,139104597410016),(1489,26391299301414),(1490,968374535534575763),(1493,122060220833975),(1494,122060220809399),(1495,22542404427784),(1496,118207567093831),(1497,9408947493956987895931),(1499,572022031244574779),(1501,123709957939345),(1502,1819512527466668073),(1503,116560447070262),(1505,968389382095954055),(1506,522468140417458244),(1508,1040453574143418569),(1509,8560329699926614810760),(1511,69822679785494),(1512,563003286043754525),(1513,1918587496001439842308),(1516,117661972742198),(1517,463924642386993193),(1518,110621361560689984376537134),(1519,68726255386672),(1522,9297978721614351212598),(1523,563005485268770884),(1525,14295834757),(1527,70126110207819738898301060),(1528,609136625549358428175966994566),(1529,70125962606845551457730696),(1530,1044949476249747589),(1534,414377900130246676),(1536,999917328266616967),(1537,454892702778163205),(1538,923325895078477969),(1539,436892599463739424),(1541,127008023060627),(1542,531481387656929312),(1543,1067478469435760772),(1544,53331616145440),(1546,56628540227631),(1548,69827176546359),(1549,109406776270916),(1550,423386197889835030),(1551,140202431144134),(1552,722992045518114597826852093956),(1553,3691298838),(1554,1076486768202145926),(1556,495452590638293065),(1557,53332622876701),(1561,7416347802642181816360),(1562,53332622778385),(1565,454910296508121096),(1567,609136020865038158979241525385),(1568,1918587497101152796676),(1569,1067416890140016708),(1572,53332622778400),(1573,454917444138770437),(1576,1182076985717114726686936268536857535531229216),(1577,572008833883758630),(1580,32946955232168386186657838),(1583,756691059061342248),(1585,6510272592),(1587,1108003720128938134),(1589,122060220711095),(1595,34088551882774),(1596,134154714497157),(1597,8449631216137508806790),(1598,68725986992195),(1599,69827377815614),(1601,74357719601440902302277839),(1602,16040902799),(1603,936859236700815493),(1604,9445872501800079433876),(1605,117111478526085),(1606,12027736547755672788998),(1609,8523218961),(1610,9408884439714182586569),(1611,7382573073),(1612,139102516387987),(1613,10133889077),(1615,7382630441),(1620,1148541614467629239),(1621,68726255484964),(1625,17614096554155175573891340048665821190),(1629,139105000063189),(1630,572008835158884401),(1631,1108003719927685270),(1632,8523669591),(1634,9445881518899099820187),(1636,1108007568553951367),(1639,6510067760),(1640,6510010416),(1643,77380661420849021262217422),(1644,572025878663061559),(1646,1139528917520589001),(1647,139102651064477),(1649,9408979023553500029150),(1653,609136020754357694537387278470),(1655,123709488226439),(1656,74357719596934552620417159),(1659,7382368301),(1661,8523726942),(1663,311994441502579288907440308268),(1669,720658413684662405),(1670,3691421734),(1671,139102651064468),(1672,8301940153461960220805),(1673,531458844850053158),(1674,64875145912358),(1677,954878033323925636),(1683,83021651173429),(1685,139652338819167),(1686,17047142519),(1687,14362787959),(1691,5369094183),(1692,307042378892567893171361120322),(1695,1040455223679312073),(1699,1139548161053425697),(1700,69827176611887),(1701,53332622811168),(1704,531476438915366919),(1707,6510272585),(1708,262460819745340580137078677510),(1709,60479649685552),(1710,1008926177124515936),(1713,122060220588179),(1714,59380138057769),(1715,17047535735),(1717,999917325514866823),(1719,549710364806472495737670254724),(1720,572024230805078095),(1722,1031444175731146949),(1723,14905446623357140467741),(1726,9224371949235441213587),(1727,6510272567),(1728,564563529583925776382690467982),(1735,454892702644117512),(1736,9076870068535266394247),(1741,604186074281156559751379189928),(1742,531481384569970729),(1743,463901001410486280),(1745,3726625148993387438100),(1747,123155772080181),(1748,1076480171736342663),(1750,26391030702085),(1751,8523538487),(1753,40134926172177),(1756,7248404551),(1757,8523218973),(1761,4686004471159463534630),(1762,139102651064516),(1764,6510329929),(1766,1157563657800638679),(1767,414377899526103077),(1770,9408695262138332397718),(1771,572013783363805225),(1772,63778453209133),(1773,108312634040453),(1775,224857241853998),(1776,1044949476249747601),(1780,8523825246),(1782,3800484189480675614761),(1787,69825901084731),(1790,97318457409577),(1796,14295400517),(1800,69826908110907),(1803,36876591452319023630835731),(1806,119988322814690197361541124),(1813,563006585048834121),(1816,32039854985043497655377969),(1820,262474118076930293647676858374),(1822,563017031416135757),(1823,52232104517700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec032c32305c1 0xcac431872710da 0x217c4c1891f10de 0xd14485403b80c6) (w 0x25c08781808373 0xcb619a8c768657 0x16444a281df0525 0xf941bc833f03ae)) (q (w 0x307c13d83ab0232 0x10842c580811342 0x1ae4494886f0aca 0x6b44c686ed105e) (w 0xec433815110c6 0xd16031885f10ba 0x7a41e78dcd0955 0x4c419787a9101e))) (q (q (w 0x53c37686cd05f6 0x15942c54367835a 0x24a41a2886f08da 0x218c0d6836710ae) (w 0x263442f885d02a2 0x546031803b10ce 0x1fb4188830f10ad 0x18c40b4415182a2)) (q (w 0xb0e38382c30da6 0x1e021a2cdc910b9 0x179c3b683cd0a7a 0x18c40f281f90f52) (w 0x46402786db0c52 0x6e44b8871518a6 0x1c9c43781a11282 0x21a4171834510c6)))) (q (q (q (w 0x2634366859b10b2 0x21b401d886700c6 0x24c416141f982a2 0xd1c38986db0cc2) (w 0x7a435984290c3a 0x1c9c237886f0f52 0x1b3434b859d10b2 0x54443686a510be)) (q (w 0x26340fc88570262 0x546031803b10ce 0x21740a88dc910c5 0x7e6031898c82a3) (w 0x1e945f883910265 0x133422c844707f2 0x17a42cd882f1a7e 0x2fc2099c3c70d9a))) (q (q (w 0xb0e366801714c6 0x117c01984090931 0xe645fa83fd144e 0x1646d484468067) (w 0x166c16180330f4a 0xf1c0c686cd0bd2 0x5440fc80338266 0x259202cc03b10ce)) (q (w 0xbd417b868f0d4a 0x15a43738b97052a 0x164256803510de 0x25741e3813310c6) (w 0x166c0a881f90d9a 0x2164434803b10ce 0x14ec25684ea8077 0xec01983c70d9a))))) (q (q (q (q (w 0x356c1b185828067 0x21b4291885d08fa 0x166314806310be 0x21ba099c30f10d9) (w 0x1a5c4f886f91766 0x28220a8c06310be 0x54430485b706f2 0x19c140832305c2)) (q (w 0x17742ef83ab0266 0x166c01d853b00b2 0x148c019885d0d9a 0x166031885f10da) (w 0x2e72033c47d0c9d 0x11f432781338c12 0x15c4019885d0c52 0x9320a8c0590d4a))) (q (q (w 0x29240e98281040a 0xec29d882f10de 0x166c2ef8d910d4a 0x15c402c81510a9a) (w 0x270a02cc6cd0076 0x18740f487e9056a 0x10820a8c6cd0b36 0x1c9c0eb86270a16)) (q (w 0xec29d882f10de 0x544006886c83f3 0x82c35c823b03f2 0x218c42c886910ae) (w 0x217c019885d03ca 0x18cc1ae415180c6 0x7e6359842f0cea 0x187412686eb03d1)))) (q (q (q (w 0x1b342cd882f0c3e 0x114c238864e840b 0x1fac1a581f9091a 0xbec538820510da) (w 0xec42c886902a2 0xcc42e869709a6 0x364402c806310be 0x17741e683ab0bbe)) (q (w 0x54630486cd0b36 0xf9c240806b018d 0x82c13e828307ca 0xeac2ef8d9110ba) (w 0x2e6c68d8d630bba 0x16e41bc83a50082 0xec29d81510b6e 0x36442ee80630066))) (q (q (w 0x2eb2020c6cd0b36 0x10433b803b0a76 0x1ca45b4886e818f 0x215c10586b90502) (w 0x10433982e1018e 0x14ec6c885df03ca 0x106366859b0076 0x19dc1708bad0601)) (q (w 0x16e2063c03b0a76 0x108408189dd0072 0xec29d882f0352 0x31c02c88630b36) (w 0xe6197880f0dda 0x8ec32786090c59 0x53c2c5864508da 0x1c9c64b87ed035a)))))) (q (q (q (q (q (w 0xec29d803910da 0x218c019885d0b36 0x31c020862900b2 0x162c1bc82ac8073) (w 0xeac0ef81ad0b7a 0x325c25b84210fda 0x18a4063803905f6 0x20bc02c88630082)) (q (w 0x1b342cd803b0a76 0x11aa01cc03310ba 0x152c10340418a46 0x69c431880f163e) (w 0x21644348193035a 0x108202cc06310be 0x160c292880f036e 0x18c42f853b105e))) (q (q (w 0xcc42e847d0076 0x6dc0aa40c7833a 0x12b437385130cfe 0x524210858b1342) (w 0x20bc02c80c710c6 0x1b342cd803b0a76 0xcd40e9405990de 0x1fb2063c5711116)) (q (w 0xc0442b80590622 0x16418082e080b3 0x11dc718836480b3 0x5462a0854b033a) (w 0x21bc393836710d9 0x18a40e9415580b2 0x54423b83351a72 0x21a42a0854b033a)))) (q (q (q (w 0xec29d859d10b2 0x11f4031885f05f6 0x218c23e804110c6 0x2174437805902aa) (w 0x106031885f0066 0x108413d850b08c1 0x218c0a48bad08de 0x325c3148131018e)) (q (w 0xc8440780410fda 0x20bc437805905f6 0xcc42e803b0a76 0x19dc6a3886c8083) (w 0x4c45d683230cf6 0x120464b85cf0e1a 0x16629d87ed0fa6 0x1b3409881ad0819))) (q (q (w 0xec29d882f00b2 0xbec020803310ba 0x1642a6886280b3 0xfa202cc0410076) (w 0x38e414680490c92 0x1082063c34b064e 0x31c43687e90b42 0x7942f383ab079a)) (q (w 0x114c17082b5057a 0xbac17384230c52 0x6845978bcf127e 0x216441788690232) (w 0x166c2e1803b0a76 0xcc42e86970d9a 0x1acc385806310be 0x31e02c88570082))))) (q (q (q (q (w 0xf4c1e685a11add 0xad40f287e90bce 0x2f3c17582e70c52 0xec29d882f165e) (w 0x1acc01986cd0b36 0x1640d080c710ae 0x55635280410e16 0x41438285b109bd)) (q (w 0x14fc2a48207101e 0x216443488630e5e 0x16820fcc70b0076 0x13b420787a9079a) (w 0xec29d882f03f2 0x10401c86cd0b36 0xe6063805910ae 0x1f0c2118609157d))) (q (q (w 0x278c02786a506de 0x21a443681550072 0x1640d088570b86 0x21a400680410e16) (w 0x217c019885d10b2 0x215c02086b300c6 0x128470b400d80b2 0x2ec1da80748067)) (q (w 0x130c57783e5004a 0x14841bd84770e8e 0x15f412a8d390eea 0x14fc2a480671ab6) (w 0x217c42c886908fa 0xe6433862b00c6 0x11b424085a90fd9 0x10631582550ca6)))) (q (q (q (w 0xf9401284a10031 0x11e426184bd07d6 0x1dfc30d880b06f6 0x21a42be80410ef2) (w 0x217c34b853b10b2 0x5bc4c3401980c6 0x21a400c864f08f2 0x154c431862b10b2)) (q (w 0x219c2ce803b0072 0x6601d855b001a 0x961a68df710cd 0x1aec2e68d370961) (w 0x1f3c3e140398c56 0x18ac42c847912ee 0x156c2a9822f10ce 0x34012801906aa))) (q (q (w 0x6401c859d0076 0x660068867004a 0x286a012c55b0075 0x31fc30980250aaa) (w 0x2164434862b0cea 0x34433806310be 0x156c20940258daa 0xd543bf80418aa6)) (q (w 0x18ac71e8c7f060a 0x1b5412d885910d2 0x18c42f869713e2 0x34433803b004a) (w 0x198c3cd834e804b 0x1aec5db87110eea 0xe453b87c280b3 0x18ac1a3831b00b2))))))) (q (q (q (q (q (q (w 0x21a401285530ab6 0x134c01d859d10b2 0x6600c800d10ce 0x6943298ab906c9) (w 0x13343f687d310c6 0x1682012c46d144e 0x75a033c61d014a 0x335c03387310a16)) (q (w 0xe6434483c1101a 0x12b433b882f004a 0x6443786c90d0a 0x321c01d853b001a) (w 0xec29d8399004a 0x12b4342886f0d92 0x1b141ba40258032 0x14ec41784af004a))) (q (q (w 0x2ba411a40258076 0x251417081df00cf 0x4ac3d281190206 0x253400688670d6a) (w 0x215c19f86c91992 0x21bc01d853b175a 0x19a052c0250032 0xc8417081df0212)) (q (w 0x215c19f80a5101e 0x1ad409587a5175a 0x1b24664800d10ce 0x21bc012894d0232) (w 0x9601d853b0032 0x21744368523032d 0x19e031885f004a 0x296012819710b9)))) (q (q (q (w 0x46c09085c70491 0xc1c42b82eb05d2 0x5340a8833305f6 0x1e2c3148729066a) (w 0x14842928b771a72 0x1ad405285150aea 0x19c37686e108fa 0x14ec2ce885910d2)) (q (w 0x1b2400688670076 0x9442e801910de 0xec2a5806310be 0x18241708d9a80cf) (w 0x21b434e86f90646 0x21bc03388630e4e 0x18c42f800d0032 0x17cc59540a5804a))) (q (q (w 0x1ad42e485950892 0x38fc1bc844d08a6 0x217400688670076 0x1c9c4368065004a) (w 0x64437806710c6 0x2f4c0a4837680cb 0x16540ef866f01a6 0xe0430480a50b76)) (q (w 0x2f143f5832306f2 0x127c27c85030a02 0x75c1a5815f091a 0x1a7435a80650be6) (w 0x19c431872710da 0x64437802510ba 0x21a4269800d10ce 0xec031885f10b2))))) (q (q (q (q (w 0x36031885f1306 0x251200cc0630a65 0x21aa012c9e1009e 0x215a01dc6a30432) (w 0x2c8c42c8869040e 0x18c42f8a250a92 0xc443b3404f8346 0x215c52581e90abe)) (q (w 0xf6c09581310f4a 0x19662f81a9134a 0x3443283ab0bc1 0x22a442b406790ce) (w 0x19c2768a630a76 0x302c0a4886710de 0x6a403284fd0f4a 0x257c57e886c80cb))) (q (q (w 0x10f435985f107ba 0x21bc489842907f6 0x2fbc58386cf020a 0x1fc2f289731542) (w 0x19400783c9025e 0x217c42c88690352 0x196006886500c6 0xc8c628406785e2)) (q (w 0x148c5f38b49064e 0x2140f440a5833a 0x14ec3f684210cba 0x307c417857f073e) (w 0x4c41804085878e 0x2ee08184fd01ae 0xc0415382091ba9 0x26ac08286770d1a)))) (q (q (q (w 0x1e94210812f0bca 0x21bc052886d0176 0x2164417886900ce 0x194431800d10ca) (w 0x19e605806310be 0x1f444298549123d 0x134c42c88690c56 0x1ad4432859707b6)) (q (w 0x218c006806710ce 0x30cc5f740c780ca 0x34e00680630b66 0xeac4a886490171) (w 0x182c43680bb01a6 0x218c43386b510ca 0x31c43786c900ca 0x2e6033800d0be2))) (q (q (w 0x196c1e48c5f059d 0x6fc3f6808d07fa 0xb445be891b06f2 0x218c00688650d3e) (w 0x546031885f00ca 0xf243d284af0839 0x21b429d80bb01a6 0x21940a8860b0172)) (q (w 0x31c43786c910ce 0x19e033800d0be2 0x41406b80a510d9 0x219442c886900ce) (w 0x217c0328863001a 0x19e063886f00c6 0x246c19c854b18b1 0x1454445829713fe)))))) (q (q (q (q (q (w 0x219442c84830b06 0x1fb4031885f001a 0x218c0338193034e 0x35c4341406580ca) (w 0x1b5419383170f86 0x11f410b40678c16 0xa841588655014b 0x86417d40b98c1e)) (q (w 0x684025877914ce 0xfac1f281b90cbe 0x11c471f8e110e2a 0x1acc38584550c62) (w 0x217c006886510ba 0x2ee434885900c6 0x1b6c5e284f90e1d 0x193c329829918b2))) (q (q (w 0x1d02063c69f1c22 0x9c16e8c2101de 0x1d842ca87570b4e 0x1b343cd87a10bba) (w 0x18a431588670c82 0xf9402583ab018e 0x1a7c42c886907d6 0x2194269806310be)) (q (w 0x1b6c4c240c7801a 0x2e3c0dc8987068e 0x218c3f685a90a76 0x11b423e84790902) (w 0x216443480bb018e 0x217403185f508aa 0x1acc006886500ca 0x72c4b889928177)))) (q (q (q (w 0xac42d686db09f2 0x19c05d860f0172 0x57c34f885910d2 0x2174031885f08aa) (w 0x1acc006886500ca 0x2e6123870680cf 0x1d1c71f8c3500e9 0x3bc10c87370f4e)) (q (w 0x113c1218c068177 0x2ec23e83e505ba 0x34e306869f1642 0x34a0a8c72b0e09) (w 0x34e23e83e50096 0x34c089c0f50225 0x2e40a8886315de 0x1824305886d0dc2))) (q (q (w 0x115434f885910d2 0x19442e806310be 0x19c437800d10ca 0xf9402580ba8173) (w 0x11f45908aef0a42 0x12c11888628097 0x2164434840b10da 0x3ac158806710de)) (q (w 0x169c3348a670056 0x115434f80b90b5a 0x19442e806310be 0x12da05dc00d10ca) (w 0x162c17d846d1836 0x1b242fa85650352 0x24f4433806710de 0x18c42f84550172))))) (q (q (q (q (w 0x34432806510ba 0x69c06b41518176 0xfd448d886d0fda 0x3ac05d815110c6) (w 0x2e42d3866914ce 0x217c34f806710de 0x19442e806308aa 0x1c1a032c00d10ca)) (q (w 0x19e36986631886 0x73a053c25b014d 0xefc61d40b99b9e 0x18c032898c8177) (w 0xeac4a5883e80cb 0x1ad42008de106f2 0x18c42f88670be2 0x234236800d10ca))) (q (q (w 0x21bc098804e81af 0x35c1e3808509da 0x21743f68c2b0a76 0x68c2c1847d0906) (w 0x203c031885f0a4a 0x13e00c886100ca 0x1784315844d031d 0x165c48f8a55181a)) (q (w 0x64006886510d2 0xa6435e40858d66 0x2f1441f8931062a 0xde41a38dbb097a) (w 0x219c69f84cd04ca 0x219434f8859010a 0x203c031885f001a 0x13c43183db00ca)))) (q (q (q (w 0x203c0ca801910c2 0x1940eb40d780ca 0x1cac0b981da82a3 0x21bc2b2815102ab) (w 0x2184027886301ae 0x15940aa40d78032 0x67c042886682ab 0x124c26687ed1a7e)) (q (w 0x21b40aa886f07b6 0x203c031885f0a62 0x13c43180d700ca 0x36ea042c01910c2) (w 0x21bc032880f0fa6 0x21b40aa858b035a 0x203c031885f0a62 0x13c43180d700ca))) (q (q (w 0x216042801910c2 0xd1c0a688bd0e29 0x14ec5c781b9032a 0x21b40aa886f010a) (w 0x35c28e85310a5e 0x18c42f885910d2 0x644308065101e 0x25d2042c04f10c6)) (q (w 0xc840a880d7848e 0x13c4318065101e 0x325c31880c682a3 0x115400c88610902) (w 0x217400685f510ca 0x21bc3598063010a 0x38fc67d416f82a2 0x21841f280c7089e)))))))) (q (q (q (q (q (q (q (w 0x217422a85f50032 0x18c0068865010a 0x360a8886f0d66 0x14ec1a38cbd1b75) (w 0x1fb4006846d0b52 0x218c0a8886f02de 0x36032880f009e 0x664d682cd0fd1)) (q (w 0x13e46a88a31211 0x320a031c0eb14cd 0x187424a406588be 0x14356877c810b) (w 0x1ddc18c40c785c6 0x5461bc837f11ba 0x41c65d86851321 0xc8416e881d11ba))) (q (q (w 0x73416b860911e6 0x54416889a308ce 0x1a6435c859704a2 0x5be1c682ff056e) (w 0x63e02480531875 0xefc0cc80751875 0x9a43a3880506ca 0x2e43d087bd067a)) (q (w 0x63c0d78a1f0e6e 0xc8408980ef1a1a 0x1bb42b882e3000a 0x1c1a05cc69902a2) (w 0x264434282d703fe 0x3ac05c88dd0d4e 0x2e634c81510426 0x6a408383b716a1)))) (q (q (q (w 0x1eec31a831c832f 0x1e0c29b872b1c7e 0x169c30484350dae 0x299c2618669093e) (w 0x2074189819711ba 0x140a880b90642 0xf6c376857105c6 0xe3417f8699063e)) (q (w 0xadc456816f11e6 0xe0c65940b985fe 0x185409384d7023e 0x1419283150976) (w 0x47e2a7860705c6 0x47c19889790c49 0x25d44758457084e 0x176c15283650326))) (q (q (w 0x1a5435c833f0dda 0x1c05c800d071a 0x6a4312411f848e 0x20f408f4127820a) (w 0x23cc219800c823f 0xdb40288c3a82a3 0x2804356873f0436 0xc540b88d77039e)) (q (w 0xb8c002832502ce 0x23cc07880ed0d72 0x14605c800d071a 0x5ac19e8337018d) (w 0x312c3ab81c3054a 0x299c26186690942 0x544093881d00a2 0x47c47988dd06fe))))) (q (q (q (q (w 0x14605c800d071a 0xd92076c1931659 0x23e41a081970dbe 0xa94076843b0e56) (w 0x341ed805100ee 0x25d418e40518172 0x1dc02886a51b5e 0x18ac258893a8173)) (q (w 0xf4460880dc81e3 0x47e5f2889081bb 0x1a2a093c2ef1121 0x18f41ad4151878e) (w 0x1fe400387fa82cf 0x253c236894682df 0x65e0ce88ec82e3 0x24b20b8c60902e2))) (q (q (w 0xbf4449419f8902 0x67c0b887fa8343 0x18620b8c6df0c12 0x169c40e866900c6) (w 0x1a64477837f0642 0x69616b82d880c7 0xda46f441af81de 0x224c17e800d054a)) (q (w 0x1cbc3e18571035e 0x198c45588f311f2 0x23b46b2804a835f 0x19a425e81af0e56) (w 0xc8445588f30dda 0x4da025c0f50d32 0x26ec3378893056a 0x23cc25e82170db6)))) (q (q (q (w 0x14c1f341379156 0x4dc4e88b7b00de 0x1d6c55a81770b36 0xdf423c872b11f2) (w 0xa946b2878d0eba 0x1a6419088f30dda 0x3bc3e181a480a7 0x65e3958196826f)) (q (w 0xbf4449813711f2 0x39c0258053001a 0x23cc07580f502f6 0x67c3fd8063096a) (w 0x64c30486fd0df6 0x12e0b88321103a 0x127c3ae847d1255 0x130c26083631a8e))) (q (q (w 0x23cc37683210096 0x1bf430486991156 0x2612025c1710df6 0x1d744c386db0a02) (w 0xd8c1b08313063e 0x23cc47c87c30d32 0x5c40cb837b1156 0x682029c04b0c12)) (q (w 0x18e479800d026e 0xa943c683e30fe5 0x14c0cb88f900c6 0x12e30481710096) (w 0x14e370872b0dfd 0xfea031c2fb1125 0x9aa09bc43d0872 0x309439441718d12)))))) (q (q (q (q (q (w 0x22541cf87f0832f 0x1f603e800c8343 0x69644b8165111d 0x23b20d7cc0b0151) (w 0x36c40641b99286 0x36e1e484a719ba 0x71c4f781fb0445 0x1de430d81cb8ede)) (q (w 0x75e04c8180839b 0x8445287770e69 0x2732010c129025a 0x1c01041db833a) (w 0x1dc19841df8b0a 0x11b42c741e9903a 0x30ac0f841f98326 0x312444782651132))) (q (q (w 0x1bb444d857b1122 0x10e421e8605112a 0x7c630e88970d2a 0x18240f8853b1191) (w 0xd8437083390686 0x2b3c19a86c906be 0x261c3148cf683e3 0x15fc29d85410e52)) (q (w 0x7ee2c1847308f6 0x7fe449807717b1 0x8162b4856b0929 0x7c432886290e52) (w 0xd7c0ff86c90dc2 0x182419a8acf067e 0x377c5a6898683e3 0x582103c19d063e)))) (q (q (q (w 0x1454103824703e2 0x141af81fb0a42 0x1b8444d83390686 0x181444a819d0d92) (w 0x2b3c19f833503fe 0x36e4189898683e3 0x9bc28a852107ca 0x11f432a82a10c9e)) (q (w 0x85e2e587068417 0x176a02ec05d0a09 0x1594023421b800e 0x7760d381dc808f) (w 0x12e20c8c6c90321 0x1b242d7422f8d8e 0x90e2b5865c8463 0x33fa124c0130841))) (q (q (w 0x9c415742518bf6 0x9635c802484ab 0x44a12dc6c31269 0x6ac26741138d46) (w 0x6d633881b484cb 0x962135c0f51805 0x1a741a542598bf2 0x9f634f869084df)) (q (w 0xf5a0a0c6c70281 0x1aec0ea4283834e 0x19e32b806683ab 0x10aa0f9c6c303e5) (w 0x17ac00642958c1a 0xa9e2f6800c8543 0x32045c08b0019 0x21c00640918122))))) (q (q (q (q (w 0x20e041800c810f 0x32156c2fd0019 0x8040064225844a 0x89e113800c8403) (w 0x32114c2290019 0x8b400642af85fe 0x836109820c801b 0x78a107c213041d)) (q (w 0x84c0f041e38426 0x8b610985f483c3 0x17c215ac2130be5 0x84c04942c38426) (w 0x84e10983008127 0x2c32070c00701c1 0x2e41be42cd8a2e 0x1a5c00e42cf89a6))) (q (q (w 0xb661388234803b 0xb761a086bf05d5 0x15606680550191 0x232a064c06b0229) (w 0x182c13142ef80ee 0x46403e811484c7 0x4561718c770426 0x2a2178c63f0b15)) (q (w 0x5e422f844717ea 0x1b340c685e90b36 0x11146ae4179878e 0xbd613885a312fa) (w 0x97e645825f183d 0x211c12f86b11ab9 0x240c19182f485ef 0x41c4be82f706fa)))) (q (q (q (w 0x357430e821685eb 0x1ca43f1856b0732 0x1cfc35286e1019e 0xc8c1ef806d1206) (w 0x1ac0a381a70ffa 0xa1447d81bf038a 0x285410e822104ce 0x22bc0f28211041e)) (q (w 0x4c413d86c911fe 0x10a036c2ad054a 0x5141c9809d0022 0x2cdc13b87e31aba) (w 0xd640dd868d0596 0x1b4098827b048a 0x93401e8d5c8023 0x19e434682c9166e))) (q (q (w 0xc8c19a89030376 0x4c413d884706ca 0x64c4df81da807b 0x1c7427640438262) (w 0x16941e3868d0d12 0xf204ec1310d92 0xab4152809d0022 0x2e7439840118086)) (q (w 0x175409b803d8e42 0x25a41418bf31aba 0xf1c12186850cee 0xbcc0368c0b0b4a) (w 0x9ec36488470022 0x190c01e40118262 0xf6101820905e6 0xf4155828712ad))))))) (q (q (q (q (q (q (w 0xa0c2b58d5d026e 0x300434286770d1a 0x5c5e183c900fe 0x211c098827b0022) (w 0xc443fe40118d92 0x326c31c403d834e 0x16fa036c8950087 0x8341c8823b03c2)) (q (w 0x1a8447d41458586 0xadc0a285e90377 0xe443c9414585c6 0x225410482c3054a) (w 0x19dc0f28225028a 0x4dc36484f10d12 0x13b42b5801b1332 0xf2403f812f04f6))) (q (q (w 0xb0c247815a828b 0x15ac273809d050e 0x8ec059415b9332 0xfec2df848f03c2) (w 0xadc0dd81370722 0x1a2433b815b112a 0x15ac00d86c909e2 0x255c1e4827b09da)) (q (w 0x2252059c12f00fe 0x6ee6d3815b85f6 0x18a43358b8516b5 0x7bc361845117b6) (w 0xf2c10082b2838b 0x35741c7864a8403 0x80e35884a7183e 0x211c10183c90c01)))) (q (q (q (w 0x2ec43604203894e 0x302c0bc420d9366 0xe841f0420f91fa 0x85e08d8a5c8423) (w 0x7bc06f853b18a5 0xf4c0b8850881bf 0x186a0b8c6cd0456 0x2944481422588f2)) (q (w 0xaba11dc4d306fa 0xbec44a8a2903ce 0x43400388de84cf 0x240c1918266850b) (w 0x258a133c4d306fa 0x38f2016c02f005a 0x2fc139402f84a2 0x76c59642878c22))) (q (q (w 0x2ef41728d128557 0xc9c45d429b8536 0xc8c48142c9862e 0xbce269837d05cb) (w 0x62c3d142f7855e 0xb7c2a882bd0efa 0x6e4456832706ca 0x99c47f88af067e)) (q (w 0x134c1be8903054a 0x1c46f8165119e 0x2cb20c5c8fb05ee 0x62c44a41b9854a) (w 0x2dfa0c5c2f305f6 0x94453782d11536 0x1df430386510eba 0xc5c193836106c6))))) (q (q (q (q (w 0x2abc1b242f38c16 0x1a0434382a50572 0x29ea17bc2d9055e 0x207c17b81bf075e) (w 0xc8c19482f3050a 0x8ec48288ff115e 0x1c46f873104ce 0x134c1be89030316)) (q (w 0xdf4481832302b6 0x7bc505415b89a6 0x5421c87048317 0x8bc1248b8d0b12) (w 0x20c28340158aca 0x284c6754083801e 0xe72117c6c90aca 0x159c24a42678ce2))) (q (q (w 0x32c1d980c2850b 0x18a46428653051e 0x1e8c0c48b3085e7 0x304423b8b1f1892) (w 0x28345984189833a 0x304462487a30a76 0xbde0ce8477163e 0x185c3f8808b05e6)) (q (w 0x2254447889108fa 0x1a94370885b0d92 0xfb440942f38e62 0x49e44a888f024e) (w 0xb4408980d307d5 0xbcc501847d112e 0x216c44a888f1122 0x1f404380a885a3)))) (q (q (q (w 0x1fc42cf82f680fb 0x22641688127034e 0x1b8444a888f1122 0x216c36480090e62) (w 0xab40ff4127855a 0xabc398812705a3 0xbce37288d4824f 0x1e8c59383351661)) (q (w 0x312423b8b1f0a76 0x223c448819d1822 0xab442d8009024e 0xb02093c2d1075a) (w 0x49e09382d1855a 0xaba17bc15b11d9 0x6240a94127824e 0x81a0c4c2e3000a))) (q (q (w 0x2bc458f82fd8626 0x6244698c1505ff 0xbcc15b82e3000a 0x171c05f4189833a) (w 0x202c2a0864f0a72 0x31242c183211bbe 0x1ae4520819d1822 0xadc60a82e3000a)) (q (w 0x62446588e308fa 0x902180c6ed05e6 0xc04093424184a6 0x94c0c48a0684a7) (w 0x2941f54189824e 0x130c2608027093e 0x1407a802d12c6 0x31da129c69905c6)))))) (q (q (q (q (q (w 0xcfc0fa8217842e 0xb8c00286b91482 0xadc1908253182a 0x23f446783230603) (w 0x49c0c488ff11be 0x6d43814127855e 0x159427f872b0dc2 0xc1e30486d68313)) (q (w 0x1cac393838d127a 0x49c003818904ba 0xe5c19a87488313 0xcbe39587cd0c0a) (w 0xc8419789190601 0xcbc4798300865f 0x62609380070312 0x70648a80b70381))) (q (q (w 0x51a0c4c1270312 0xc8c0c443019936 0x1bd422f858e8313 0xcbe2b2872b0f9a) (w 0x992199c0b71045 0x118c32342658e56 0x236419bc7cd0dea 0x6241918007119a)) (q (w 0x12520c4c2af024e 0x154065809b015e 0x12442458494815f 0x6ac56887f88197) (w 0x181419783350326 0xc8c19088e91036 0x6ae0938189055e 0x30a4540862f1ab1)))) (q (q (q (w 0x1a9426d813f0246 0x1b8405c89750ce2 0xc7c18988e90e56 0x23741d888e50646) (w 0x232a05cc8e31196 0x238c2598891151e 0x6ac46e81270172 0x7d412d40b98312)) (q (w 0x2bba091c3b50242 0x47a016c02d12f6 0x1fc40d0888b03e2 0x2ba08fc895034e) (w 0x27fc2c087f108da 0x2a44b384ed0a76 0x18e413d84fd01f2 0x222a093c19d0026))) (q (q (w 0x14ec5ad413f83e2 0x30c041858100ba 0x2cf404b846d0912 0x49c097812b0152) (w 0xd9202ec19d0122 0x174147808383e2 0x204c0ce813f0fe2 0x47c16086e10642)) (q (w 0x2e444a83211026 0x16cc054405d855a 0x47e09b8b9c8187 0x3e44b389890bf9) (w 0xc4c31c84fd040e 0x2c7c5788c770232 0x24009819d067e 0x1252093c6b905c6))))) (q (q (q (q (w 0x13c42b58677023e 0x40c13d896709da 0x1b24009813b01f2 0xadc60a8126823f) (w 0x49e05c86c900ba 0xc4458f880305f9 0xadc60a813b95e2 0x49c0d381930012)) (q (w 0xb8c021412780ba 0x69c0d8813a8087 0x245408f80430326 0x2e404881270646) (w 0xbfa021c05d0012 0x208c60a8825033a 0x10c15b80090642 0x47c481404380ba))) (q (q (w 0x207c01e806d0646 0x2e404880430642 0x2d2a01ec05d05c6 0xce4103404388e6) (w 0x10c3d18b310686 0x10e58f800915e2 0x112a02ec15505a1 0xc4463b88070232)) (q (w 0x4c191888d067e 0xf402e81550aca 0x47c31c403d8172 0x69c18887f880bb) (w 0x206c503889100ba 0xab44488c9b0642 0x17601e80b90122 0x2e402e8155140d)))) (q (q (q (w 0x674021403d807a 0x1b647688f300bb 0x47e01e80b9800e 0x49e191872704b9) (w 0x9940b7413b91de 0x2f6419083110662 0x47c191825d055a 0x20f4448411f807a)) (q (w 0x47c01e88dd055a 0xca42e2403d855e 0x1bdc201411f8622 0x61c32a413f8a36) (w 0x2a20aac7eb0eba 0x1ae444c41878256 0x82c15841898d6a 0x280c0898aef01a6))) (q (q (w 0x223c44d8895112e 0x13c02e40d3800a 0x1d423880ba809f 0x287c3d087451a6e) (w 0x31dc08d87410e66 0x290419f8311031e 0x1d647d81130d72 0xa8402740bb919e)) (q (w 0xa8426985c30176 0x13e00282a101a6 0x2ee44d805d1129 0x177c2f183d30515) (w 0x5340fb405f80be 0xcfc6688269004a 0x1ae4069ca41033a 0x2ec17985c3029b))))))))) (q (q (q (q (q (q (q (q (w 0x235402e418f807a 0x89c3528a4e8343 0xc8c14c89030ca2 0x22c314836f1476) (w 0x79401287fd0bbe 0x17c520833f0622 0x166c47f86b90b86 0x207c363859b1732)) (q (w 0x63c46780750642 0xf42e1804f0176 0xbda027c4d3000a 0x13e156804f031e) (w 0x5202fc85b00b9 0x2b6c63b40158e56 0x6a4081830080eb 0x1f4168832110ea))) (q (q (w 0x15940a48249002a 0x13a045c04f007a 0x27a2093c08b024e 0x2f64466812700a2) (w 0xab402780070116 0x90c4cc8494809f 0xf1c1538091183e 0x2e401e804f0117)) (q (w 0x12bc02b83748173 0xf1c0a88aa308b2 0x13342c940579a7e 0xcc439581730352) (w 0x15c191832104ba 0x4c01e804f054e 0x2242027c2af0172 0xf42e182ad029a)))) (q (q (q (w 0x2e602788df11ca 0xf400a883d11b9 0x13c05c82ad1122 0x13e157804f140e) (w 0x18a464f82250ca1 0xc4c19a834316b6 0x1b843768365063e 0x25fc32840b9854a)) (q (w 0x187c3834127854a 0x4c093862913ae 0x49e02786a50dc2 0x15a424a861d02c1) (w 0x23ec35281270ad6 0x23f444a88cf1bda 0x49e027885b00ba 0xee408181450165))) (q (q (w 0x22540dd801101d6 0x2ce027812700be 0x216c059805d11d9 0x17c17240b3800e) (w 0x8dc02e405f8166 0x367447e40b3809e 0x13c02f86b90166 0x1a141d581c480bf)) (q (w 0x49e36484ef09da 0x201c0ee84ab0ec9 0x37b4414890d0aee 0x51615a88d90642) (w 0x203428583211051 0x12b4009814512ce 0x2eb409886770d12 0x1594364889f1952))))) (q (q (q (q (w 0x17c02783370292 0x46409341458646 0x15940a281279506 0x51602786b500be) (w 0x17c0a283230381 0x18a41838650828b 0x53639582a519c6 0x18a40a8c9a70ca1)) (q (w 0x1b2c39582a51456 0x188c36b4161809e 0x53402381610f5a 0x1b2c02780130e56) (w 0x51402f800713d2 0x4ea0b0c14517b2 0x51419d816113a6 0x17e027805f000e))) (q (q (w 0x19dc33c81411ba9 0x2e209dc609173a 0xd0c1b0829d0396 0x2e618f82a510b6) (w 0x74c314813b0ca1 0xf4c5cb413b8dc2 0x5f41dc80f902ba 0xd5c3d680990302)) (q (w 0x64c0ed81310276 0xc8440f80b906ca 0x17c2e1801300ba 0x13c15280bb10b6) (w 0x2e402e88ce8173 0x2ec098838510b6 0x1c640a840b980be 0x1d745ee41418c52)))) (q (q (q (w 0xa946ef81cd0fb2 0x23ea0a2c313063e 0x368c1e98209152a 0x30120a8c0eb0772) (w 0x71c30d4161834e 0x1ff46d9819f052e 0x546214815102c2 0x4404e82090771)) (q (w 0x207c0a08151119e 0x17418f83130642 0x2ec42d805f0d8e 0x2e42b58569092a) (w 0x2a2008c04f054a 0x17448140b98412 0x46191885b0022 0xc7c189811b018d))) (q (q (w 0x290419f81e718ee 0x94c15282370d72 0x8dc02f8385119e 0x44059804f0642) (w 0x2ee19180111936 0x2cc481899d11f5 0x10cc2b4856b092a 0x2ec191804f046e)) (q (w 0xf4c05440118022 0x1b9c24a8d7d172e 0x79c10b40b3892a 0xadc1768a41067e) (w 0x142c44640bb8d72 0x11bc098827b092a 0x50405d889e8283 0xc8c01180091232)))))) (q (q (q (q (q (w 0x223c2f480568283 0x5040274057912e 0x159402f80150492 0x8c05d40118022) (w 0x1c008806c802b 0x1a9430e805280db 0x3bc203817e80a7 0x2d044ac82230092)) (q (w 0x23bc0e38113142a 0x22ac0a6804700a6 0x1cac152800711e6 0x17c4f486c7009e) (w 0x20a008c01100da 0x225402fc2a5033a 0x13c008804d00db 0x345431787868177))) (q (q (w 0x10b40f7818b04ae 0x33441b288fd032a 0x62405d82a5067e 0x4402782fb046e) (w 0x13c17d806c8177 0xbec02f406d8022 0x17e008804d009e 0x6f419587b90165)) (q (w 0x1a6a059c247020a 0xa04126821d037e 0x166c116411383ca 0x2a4408982b30bce) (w 0x2cc31d83cd03a6 0x90c08282470d92 0x4140de82050166 0xd940c98195103e)))) (q (q (q (w 0x91c00982ab067e 0x4402782a505f6 0x13405d805f00da 0xd0c0fd405f8022) (w 0x1b61b28335060a 0x1be458f83430af9 0x14ec22487230da6 0xd942bf8583066a)) (q (w 0xc5c63e82a50d92 0x552059c5230d2e 0x18bc01380bb84b2 0xa940c5842d1b3e) (w 0x6740594113864e 0x17c376804f0e62 0x5061bc87548167 0x6c419383170175))) (q (q (w 0xc5c08940bb854a 0x2ec1b081138d6a 0x22542168d9f004e 0x23fc45782a505f6) (w 0x43c55d82348177 0x4405d88fc821f 0x2ee059805f009e 0x23ea0a6c01105f5)) (q (w 0x19cc34389fd02c6 0x259430581050c7a 0xcd40aa881f03a6 0xd9419383170652) (w 0x22bc37680130362 0x13c00882a511fe 0x264662849c82a3 0x1bdc0c0817b02aa))))) (q (q (q (q (w 0x25940b3871e82ff 0xb220b3c687058a 0x233c038824f0236 0x88c47d81e512ba) (w 0x23fc4578cab043a 0x62619f82a50d72 0x99c47d86290571 0x6fc0c4418b85c2)) (q (w 0x41418b823502fe 0x76c0b3881f064e 0x1bb436480130652 0x64c15288ff115e) (w 0x54402788950316 0x17c37680110e62 0x2cc0a688950176 0x53619f81128177))) (q (q (w 0xaac40f810502c1 0xa9417d88950652 0x17c05980bb040a 0x13202fc04f0022) (w 0x2c46fe40b381ae 0x25c06681d70163 0x1fc42458081148e 0x125471588970aee)) (q (w 0x22643648231111e 0x35ac054850b05f6 0x2ee0a48565020a 0x87425e84a115e9) (w 0x182c30882590716 0x4fc1ea81550f2e 0xa9414b8317064e 0x75c05880b4819b)))) (q (q (q (w 0x124c52380971a22 0xf6c04480cd0fe2 0x35ac05480230176 0x5242b28697020a) (w 0xbec44c885b0012 0xbec05986ed158e 0x6a4008804f00be 0xbec05986ed158e)) (q (w 0x1252044c01100be 0x25e34286e70de2 0x27e402b82e11161 0xc5c19381550c16) (w 0x2cc42d8009052e 0x224009804f054a 0x1fc4008805f05f6 0x92400882fb0656))) (q (q (w 0x6a402f85650112 0x17c17d80b3158a 0x9fc6fe40578022 0x93c08c80308113) (w 0x2c44011833f064e 0x13c02b86b9054a 0x35ac05480d7009a 0x5242b28011020a)) (q (w 0xc9c12740b180be 0x2ce35c833f046e 0xcfc11b81131045 0x46468540bb8652) (w 0xca418880b30fce 0x2ec12481090046 0x13405885650012 0x17c008804f01ae))))))) (q (q (q (q (q (q (w 0x4406b40b180ae 0x47c02640bb80be 0x17c00880b10176 0xb840b1405780ae) (w 0x2c608c8c2280bf 0x15c008800700c5 0x3361528cd08177 0x2ec02b800711da)) (q (w 0x36b43804109809e 0x13c0dc80ba8227 0x88453a821c823f 0x5543d381e70ec6) (w 0x2d9209fc7eb0eba 0x48408d8c410592 0x54615281130616 0x9f45bd8c4105cd))) (q (q (w 0x55409f81e7084a 0x1bdc0a8413f84de 0xd841938317027e 0xa9400388f31156) (w 0x275209fc6970d72 0x16dc16d839113ce 0x5ec2cc80e70b72 0x166c2f48c950302)) (q (w 0x1b1c08280d705c2 0x88405e848481cf 0x5543bd81e70f5e 0x20c43f5878d0eba) (w 0xc5c07388ef0c16 0x23c409f88cd064e 0x35c12e811f029a 0x23cc455801102be)))) (q (q (q (w 0xa9405d80ed0ae2 0x13c02b80070212 0x9740ca80828023 0x15c15280bb05c6) (w 0x4440e8329009e 0xb0a008c00700ae 0x10c41028de116aa 0x11f431488cb16b6)) (q (w 0x1e3432887f908da 0x4415280131236 0x2c6202bc6e1009e 0x31242c182df09f2) (w 0xa4111408388fa 0x1e3c3e5861b147e 0x1b439e8343086a 0x20c189831f0d32))) (q (q (w 0xa6152832106c2 0x229c472833500ae 0x13c47486e10d92 0x238c190881b0262) (w 0x13c1528ccf0022 0x2740ee80b880af 0x27fc46587f91816 0xd8409d853b1892)) (q (w 0x4415288df066a 0x15c6678131009e 0xa9446f83211036 0x2244027801111d2) (w 0x4444882fb0022 0x1b618480dc80af 0x44448830f00ad 0x19dc4ba8a0680af))))) (q (q (q (q (w 0x22442b282fb175a 0x13a02bc0570022 0x4446f8057019a 0x238c00a82488107) (w 0x159445388e5024e 0x1ae402780110106 0x35c474401580ae 0x27600a80830022)) (q (w 0x8c0ee81190165 0x206c4bc8d6b0152 0x5b43fc8329035a 0x5404185650292) (w 0x13c0088057013a 0x1cfc5528650802b 0x354426c811d0052 0x128c1ec877d028a))) (q (q (w 0x14e418f83130686 0x11cc23d83650642 0xa940e88c63033a 0x239438588e90dc2) (w 0x151c44886cb114e 0x5446e86b7009e 0xa6191801111be 0xa402780cd11bd)) (q (w 0x2242014c2fb0022 0xa9446f802919a2 0x1c9c014c04f0022 0x25640758c8880af) (w 0x206c0d4805711c2 0xa4027872b0642 0x35a02bc2fb0022 0x237402b8891107a)))) (q (q (q (w 0x23a40088029002a 0x1f2405440298022 0x15e2cd84fd0bd2 0x20e17d83230051) (w 0x1544128857d0ca1 0xaf40f381ef089a 0x28a41938215183a 0xa9419f8125115a)) (q (w 0x1c2c0418891013b 0x5446e8029114e 0xef2008c04f0022 0x24ca00acc8d0f0a) (w 0x542718557005e 0x7b41ea877d0f42 0x199c33681e703de 0xc5c09288ad1452))) (q (q (w 0xc9c148806c802b 0xa60ce8cd1062e 0x13bc6648c79030d 0x674624853b005f) (w 0x1a9c2538895111e 0x33240cb404f8e62 0x1b625386c9109e 0x1a9c263843d1975)) (q (w 0x1b408c832c8107 0x1b24041820509de 0x1b63708011094e 0x1b24398804f055e) (w 0x6d4017404f8022 0x129c3648c490a76 0x223c017c19d0022 0xb92059c04f112a)))))) (q (q (q (q (q (w 0x2362017c06d005e 0x13c036802f0646 0x213a017c2af0166 0x1b2466e820501b6) (w 0x13d4446404f8026 0x64424a838f07c2 0xbc358804f0e62 0x227a017c2ad0022)) (q (w 0x46419180b382a6 0x213c2318ce30752 0x445d586c90022 0x2e600884a7045e) (w 0x2e405dc57b0021 0x7c01740b9805e 0x92205cc0110172 0x2f635384a718f2))) (q (q (w 0x259206bc0110172 0x282419a83790a5a 0x36e00882c118ee 0xb9406d8075111d) (w 0x13bc1d5810b0232 0x129c364884f0492 0x35c00880b91792 0x162c236865280eb)) (q (w 0x174c006828f027a 0xcd40f287290c52 0x25c1608c7716ae 0x92403e824b0a4e) (w 0x213c509814903fa 0x46405c84a70d92 0x2eac00880750752 0x2032006c2af0022)))) (q (q (q (w 0x322c12f8967133e 0x180427540758026 0x1b4545407d9992 0x13bc08c80b319be) (w 0xc8c3648011094e 0x13c03a888c80db 0x44364884f00da 0x23647048a08809f)) (q (w 0x213c1d580bd0646 0x2f24124810b0d92 0x240a036c011009e 0xfcc03688fb04c6) (w 0x4405e82490216 0x445d5804f001a 0x1b61318820809f 0x4c25386c900f9))) (q (q (w 0xd941a183d480eb 0x304420987a3177a 0x1f618482cd062e 0x13e02780750021) (w 0x284c30082130019 0x4425386c9109e 0x445d58013009e 0x443708082801b)) (q (w 0x201c0838160809f 0x13c4818c35111a 0x159429d8011094e 0x342b58569092a) (w 0x1d608580a8809f 0x15ec191804f0175 0x31e40ec404f8022 0x8ac46c86a70996))))) (q (q (q (q (w 0xbc19184a70116 0x13c00685650022 0x337c27a88d8805f 0x22e19088188107) (w 0x20c0458cdd1119 0x342b58569092a 0x2342041c011009e 0x22e083883b04c6)) (q (w 0x14ec0458bd11031 0x342b58569092a 0x22e0418011009e 0x20c29d8bd100d9) (w 0x125404584f502ca 0x44006856b0ad2 0x442bd819d005e 0x233c17a8da6805f))) (q (q (w 0x15942b58011009e 0x233c101802f001a 0x342b2804f005e 0x10c475400d8022) (w 0x1b940068c490a9a 0x3e408187da805f 0xbc0d088ca8087 0x17ec60c885a805f)) (q (w 0x674017404f8bfe 0xd4436c8714805f 0x2442d803480db 0x22e02780348107) (w 0x2401a4097800a 0x2e60d389be8167 0x83205bc0b711f9 0x1c1a05dc3411a4e)))) (q (q (q (w 0x158c35440bd8d0a 0x18cc42440d78abe 0x13cc3d4849481b7 0x39e009824c81bb) (w 0x103a084c0131019 0x4c38b410b8026 0x47e0098430823b 0x1042092c0130505)) (q (w 0x4c20b41278026 0x4f600989668277 0x8209fc01303bd 0x2ff44c340138026) (w 0x1e6425781248043 0x48408d8738828b 0xf342b182f08243 0x2f409a41498d9a))) (q (q (w 0x35c5d540bd81f2 0x4d608f84f081af 0x1d20a6c67309a1 0x119451e407581fa) (w 0x49426540fd816a 0x376c355801301fe 0x57c20a84691b02 0x1ddc23f84b50352)) (q (w 0x5944864013820e 0x13ec57b8ab482a3 0x12520a9c2a50c56 0x9471c41558912) (w 0x20a403b881c82c7 0x2cfc032849482cf 0x1a942cd82a10032 0x216c60c891c80cb)))))))) (q (q (q (q (q (w 0x24820bfc5ff0bf6 0x61e269831d00ee 0x7dc0d8818500d9 0xd0416e831f004a) (w 0xe1a036c2b71386 0x1acc36e89850db6 0xda40104189868e 0x352438985530ab6)) (q (w 0x3445040218d66 0x34478418b9126 0x157c24a418f922e 0x248400688f68323) (w 0x23b40068904832f 0x23cc006891c8343 0x6c60ff889e8357 0x2de48a80b71045))) (q (q (w 0x6d64218025143d 0x58e1a0816313c5 0x23ba0dcc4cd1795 0x2e0a0ddc90f001a) (w 0x278c20d81e50a76 0x123c0aa41bd8682 0x233400388ca82ab 0x71610d88f28383)) (q (w 0x2ab20e5c0110639 0x1ad431b81eb06aa 0x1c543318044839b 0xd040278c1900b2) (w 0x16617788cc808b 0x236c482801f11d5 0x25d447c41d1801a 0x2a403d80ae83a7)))) (q (q (q (w 0x3446d407b967a 0x3440e40af919a 0x4447541d99056 0x1ee0aa807a83b7) (w 0xdc40bc84af146d 0x18a411e41798d9a 0x940f280ab0bbe 0x77e1a0831f13c6)) (q (w 0x7ae4de848707fd 0xf2c100875f00d1 0x13f431c80f90152 0x278c5e781e50232) (w 0x1a60d481eb0122 0x277c09d8229028d 0xc8419180b68277 0x24415381b883d7))) (q (q (w 0x73c5c487828373 0x1a20f8c0090d32 0x233440e8091054e 0xab444980510642) (w 0xbdc385832311ee 0xc8c4d888f680d3 0xbdc03488f90022 0x34fc0dc406991e2)) (q (w 0x1e7c37787f08123 0x6fc1d186410526 0x21c285810308da 0x154c124858b03e2) (w 0x280c0c4853b0ab6 0x337c0d48891111e 0x227c44b83211026 0xab4191804f0012))))) (q (q (q (w 0x21e03481eb0122 0x21e043804f00d9 0x626253822b03f9 0x34dc21483bb14cd) (w 0x1ea40da849501d6 0x46408d814f01d2 0x29040128c771012 0x7640d48acf0622)) (q (w 0x624475832104a6 0x6ac0048323032e 0x62c04880af0d9a 0x340c782ad1a5a) (w 0x1a603480870376 0x23fc156806d1129 0x1a603480878342 0xab444988f300d9))) (q (q (w 0x1da40b9808480db 0x4419188f71292 0x1a4478806d11f2 0xf4c274813a80db) (w 0x162c0a48405092a 0x19400c8a8b0352 0x34191889f0d4a 0x166c15686cd0542)) (w 0xa84006804f03be 0x1a4036859b0d9a 0x1983d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,959354692097376308),(2,1491011),(3,712789),(4,67),(5,9371959419221404950654),(6,2089175),(8,2089172),(9,557137400653093492457643155601),(10,171523084509198692255810519932439644962857),(12,68006763285737557625053224),(13,119860593524871),(14,50583239294995),(15,123709488275657),(16,95044010463983698637295105656680589906992878720352276),(18,34088551882759),(20,37782843009590088593498153),(22,436889299720773637),(23,968390481539768373),(24,87971467542661),(25,36876591452319023832162323),(26,69826102698050),(28,69825901232175),(29,8052379083746471807875246555832326),(30,140203169316904),(31,604184865318429938479321612437),(32,15053115179580162408514),(33,1144000627015204990),(34,2576158206762293949616817642520620),(35,1148541615004549206),(37,626469296628808405727343714337),(38,16912449588),(39,1040491),(40,9335079445721493610551),(41,1148557008570163405),(42,7674638256168252833927),(43,571997516569433988858163413138),(44,1139528366891368520),(46,58280626528309),(47,1031422182813761588),(49,117653515976756),(51,1139544854398541892),(52,8412174717555877257256),(54,68009973019206383087034408),(58,14295408774),(59,16980287575),(61,65893873552836427145953425),(62,37782843009590088593383456),(65,8523620406),(67,8264600764966200844328),(68,97318322954281),(69,8523620418),(71,963886877013344311),(73,7379346223155702169641),(75,12214853729),(78,4649142504361413763113),(81,123315045764147695556632642),(82,307041169708493862059672879132),(83,63778452963373),(84,9798992004),(85,345767763258634889695437556463690940997638),(87,109959619199048),(88,10133889062),(89,8523694177),(90,62871743399174749788635270),(91,1035896090862026780),(92,905309846831792273),(93,968343745785684021),(94,5132053815798190604232516204404868),(95,51132458672198),(97,1108003719121780868),(99,17613751703668870946134825588492484612),(100,1013427024684040201),(101,123709689569425),(102,6510010409),(104,8707894651364685422644),(105,35667222847795679075934248),(106,314474552120461358316315287561),(107,1031448024156119223),(108,8523427206779434082451),(109,2576175538225186111841110736715820),(110,9076811512392449597590),(111,7932671965476793278505),(112,38388006954237142650863671),(113,139653010940109),(114,8080498149338322731155),(115,12483674284),(118,10804977712),(120,69825901084710),(121,168799329948897488836578025599462247989268),(123,2353021983004473970993484833800196),(125,10000425012),(126,515043206305855224667444396165),(127,134154714062995),(128,314472437570264761729487978532),(130,10537312308),(132,981902929958609095),(133,1040453574142902404),(134,14295408692),(135,9002812836675400540212),(136,959354692097417349),(137,3394583755666279964677),(138,68009936373437654039453749),(139,7822122130718134927413),(142,1139544861982441644),(143,7933005284632152948881),(144,1787965339640979460),(145,56629748228103),(146,7785233146720233341073),(147,117106982027316),(153,139104597311597),(154,74356870952117822555340945),(155,1067465825119158408),(156,1040453574143393942),(158,968384434159108228),(159,100615448461340),(160,887277852243435602),(162,4990042279903524421795541484208273),(165,4612235521358769496072),(166,16846069908),(167,1013428127551193233),(168,1135024217575620708),(169,2576173059927034513896972019400745),(170,119860794826897),(171,1013431975708008608),(173,15033172055),(176,112710479151249),(177,2576128493781839114672293441536040),(178,15369674953),(179,963887428715642908),(180,166077403523367881697326399971855178416178),(181,51131451834397),(182,3691323409),(183,117661972430864),(184,628943363688165634694890717319),(186,396185547180326756112685899785),(187,139103657705574),(188,9371986446867557441737),(191,2080875),(193,9372085527150213128245),(195,139646433460311),(197,100064014549046),(198,1071983720276877513),(199,126452293746774),(200,1013432526134952140),(203,138546921832534),(205,1135030265762152572),(207,7248355345),(208,123153758814294),(210,959366782899519542),(213,8456593494),(215,1040449724912550020),(216,117659959001142),(217,218259904036963),(219,10537279621),(221,125352782102614),(222,70126220901793326004887605),(224,117661972889672),(226,14362312811),(229,14363033726),(230,69825900961833),(231,454914145604149284),(232,968343195560345672),(233,9335151503315531972694),(234,69825901346886),(235,779210707002622097),(236,85770363387932),(237,14228111444),(238,86321730297989),(240,774709854475821097),(241,1026915284114505769),(244,139102583488540),(249,572013781216280623),(252,1153045214563803169),(262,968356391780409406),(263,76775239163239239089176672),(264,1031442526463107124),(265,12214247465),(268,14647097636781151133702),(269,8322375767),(277,127008023134343),(281,262470492295739760873408970758),(282,1098976176620339252),(283,876585),(284,1108007568822427798),(285,123153825923159),(288,655405),(291,16980549684),(292,127008492937348),(297,307041169413269381391661105157),(298,8744788132365145251892),(302,138552828133500),(309,454910295165779973),(310,981902380739707084),(311,68725181620297),(312,16443416628),(313,68727664902236),(315,7416311779893349351570),(322,1148541615004664012),(323,563017028798586950),(324,117111747321908),(326,172884213936297819861400088050945768218668),(330,454905897119252521),(333,122105861690090742459211814),(335,515045321926093596212807647365),(336,128108608659496),(339,128108608430120),(340,262464748901864310168371920935),(341,123154966437936),(342,1499176),(343,426024),(348,68726859538473),(349,75868655510490963856244798),(355,12013690932),(359,1139463488121937975),(361,9297839136966555172918),(362,15436791927),(364,959364588171853876),(366,69822679760918),(368,16443547700),(371,34088551759894),(374,531454995955261447),(379,15034138720),(381,1499188),(385,139652204838999),(392,450577),(396,117658213859381),(397,901165),(398,139652339761278),(408,117661972529180),(409,1139537164662259740),(413,126458200227942),(420,572024230804701231),(436,37480242610808752970268700),(437,14295908404),(441,968354193227153462),(454,139103523487844),(461,69827243204646),(466,116561655931021),(467,1026932878649892996),(476,1008892638194090080),(479,12027736550504854511622),(481,8560329695528098078856),(487,1153045213423575185),(490,224858517356590),(495,222108462784558),(496,118211795779636),(503,3691380765),(504,8707894637619850805385),(524,117658214178902),(534,56628540153892),(545,69825901027369),(546,134155117174932),(555,69824827482185),(570,2150175605558518084890695901216785),(575,1013431975908974737),(586,14631420108),(594,68916630976875146876526644),(609,50583239688212),(612,14295793812),(614,123709689569481),(624,108313439240333),(626,807167736395659413863899660294),(630,122060220711062),(633,1013428127551529110),(638,905311496569012357),(644,76775866352537745550262422),(648,139102516822173),(661,21103644531929143198834536181731049476),(666,172884213733444008428458626167940841947182),(697,968387732828618887),(701,14430150708),(702,37782953658532082238308398),(706,100615448461398),(707,69825297080375),(721,117108525670452),(736,1071984270166614182),(738,123705862881296),(744,69827377618992),(754,968384431541878919),(763,139102651064372),(769,34088081924117),(779,1139548161053564945),(780,626473226745166350079145181329),(784,954848892909838389),(796,7416410860734418944053),(806,14698586164),(816,69825297104947),(826,4686036005156035575874),(829,1130521714037350462),(845,1098981124422664244),(848,454892702778335252),(864,69825901150270),(871,8302003219252859027591),(906,69826371108926),(922,954863736451006548),(927,1823994134176776196),(928,1842008532686258180),(934,1031448024156020871),(941,17047404663),(955,14295793821),(956,1783483730447679532),(961,2515281263158786803703400460992540),(963,37480611379034499618013212),(966,7248412713),(974,3252551),(977,14942340130748496445506),(979,14610298737421724516418),(980,1108009218089869462),(984,9298059801249372774417),(992,1144031417434357813),(1006,4161085457),(1007,64875145912342),(1018,113811198795911),(1034,7181492262),(1048,68726255427661),(1052,70126220505421030774784055),(1053,125908377247892),(1054,5838921781),(1069,876598),(1077,287234129043011769866463117318),(1094,16912711733),(1108,69825901346871),(1112,1099004208059064337),(1116,69824827285557),(1119,2535563671855448907461402672087084),(1167,8523669598),(1172,69827377741879),(1180,69827377766455),(1181,69827176489022),(1183,67624126308374),(1184,69825297047574),(1188,1148557009039925461),(1208,69827176415287),(1211,69827377872958),(1218,69827176415294),(1239,522464290582978580),(1240,140204712927445),(1241,69825901346878),(1247,905311496099233937),(1249,69822679760934),(1253,8523218976),(1256,32039670540121858879045636),(1263,9335097462319832735908),(1272,69827377856604),(1276,1026920778988101686),(1277,4161085472),(1290,55528894308390),(1292,1144052858918396064),(1294,887272903971323924),(1310,7674566190327676371077),(1312,64874877460518),(1314,139103656788055),(1315,936835043887792261),(1320,8523849815),(1329,118210789040275),(1343,40136738152465),(1346,69827377741886),(1349,100066027552821),(1363,59378527240209),(1365,1143993478645424169),(1375,139104597409915),(1376,140752589160543),(1379,138550680191030),(1383,17047142463),(1387,16913301621),(1402,2150190453584585897409895756611588),(1406,139105000063187),(1411,138003139313814),(1423,53332421550112),(1431,69826370789398),(1454,531481387455602729),(1459,1040453574143393993),(1463,122608030015634),(1472,4353895526039519092809),(1479,8523595835),(1480,262474118076966323544475885574),(1489,26391299301414),(1490,968374535534575763),(1493,122060220833975),(1495,22542404427784),(1501,123709957939345),(1503,116560447070262),(1505,968389382095954055),(1511,69822679785494),(1513,1918587496001439842308),(1516,117661972742198),(1519,68726255386672),(1525,14295834757),(1538,923325895078477969),(1541,127008023060627),(1543,1067478469435760772),(1546,56628540227631),(1548,69827176546359),(1565,454910296508121096),(1567,609136020865038158979241525385),(1568,1918587497101152796676),(1587,1108003720128938134),(1589,122060220711095),(1595,34088551882774),(1597,8449631216137508806790),(1599,69827377815614),(1605,117111478526085),(1609,8523218961),(1612,139102516387987),(1615,7382630441),(1629,139105000063189),(1631,1108003719927685270),(1632,8523669591),(1639,6510067760),(1640,6510010416),(1644,572025878663061559),(1647,139102651064477),(1655,123709488226439),(1656,74357719596934552620417159),(1671,139102651064468),(1674,64875145912358),(1685,139652338819167),(1686,17047142519),(1687,14362787959),(1699,1139548161053425697),(1701,53332622811168),(1707,6510272585),(1713,122060220588179),(1715,17047535735),(1717,999917325514866823),(1722,1031444175731146949),(1727,6510272567),(1735,454892702644117512),(1743,463901001410486280),(1745,3726625148993387438100),(1747,123155772080181),(1751,8523538487),(1757,8523218973),(1761,4686004471159463534630),(1762,139102651064516),(1771,572013783363805225),(1772,63778453209133),(1773,108312634040453),(1790,97318457409577),(1800,69826908110907),(1806,119988322814690197361541124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc7c01283130155 0x1b340d58acf1482 0xab40c5800d1a5a 0x640c782a10b36) (w 0x66043806900da 0x134c032c3230361 0x64156883d00d3 0x196156806480db)) (q (w 0x21604182ad0315 0xab403485c300da 0x170c6bf806c80d3 0x34c036408780d2) (w 0x170c04381ab0d72 0x4e2048c069010f 0x1c5429d8d2b094e 0x13c189816304ea))) (q (q (w 0x31dc08c831f1386 0x1c2c15b85c300da 0x1a604880690682 0xc8c0e280350639) (w 0x170c03680110012 0xf1c0de409180d2 0x24401782a7010e 0x1a603485c300da)) (q (w 0x1a404884d30109 0x31da034c5c300da 0xb432a835f0242 0x1de4383860908fa) (w 0x305447980090626 0x23e437086a7056e 0x1a40c7832311ee 0xb618f883d015e)))) (q (q (q (w 0x67c2c681ad0ff5 0x25240298609008e 0x23e447b80510e56 0x2bc016832311da) (w 0x19c337402d907a 0x14443bb849b06f2 0x23dc353832102ce 0x5940dd85970646)) (q (w 0xadc16a8699005a 0xb6034883d031e 0x192029c2ad0361 0x196528802d805a) (w 0xb403288b90361 0x23cc0594065855a 0x326408a80a880db 0x48401180b311da))) (q (q (w 0x2f3c0b383130ef2 0x241a08321063e 0x7cc19188f711e6 0x194478802d056e) (w 0x8e191805300d2 0x1a4011803d0639 0x8c6d78bd8805b 0x23e2016c2ad005a)) (q (w 0x8c01e802d00da 0x864079406580d2 0x199436d8b810ef2 0x26cc70880450cc6) (w 0x1a64032862b1276 0xc8c47982d50012 0x23c415b81f3063e 0xf447c8341004a))))) (q (q (q (q (w 0xb446e832100d2 0x8e19180530046 0x8c00684a70f81 0xf6004808a805b) (w 0x2ec00c4045805a 0x19601184d300a7 0x19444f8cdf1515 0xb401180450646)) (q (w 0x3448e805c805b 0x3401e88eb0046 0x14c022c02d0046 0xe2029c02309a6) (w 0x14ec154858b08da 0x1b04078831f1c22 0x204c0d4862b123e 0x13c00c8321068e))) (q (q (w 0x134c034800d1ace 0x1140298023112a 0x6ec135873e8073 0x18e4021874d07be) (w 0xadc006891d0012 0x10e0d484d30316 0x94c09083130ef1 0x46c02180af063e)) (q (w 0xcfc17580250232 0xadc60a891d0012 0x23ac19081d90032 0x1a40068d67005a) (w 0xe402281a10316 0xab4191802309a6 0x4f2011c2130033 0x15bc2868beb174a)))) (q (q (q (w 0xb8c04140259756 0x28742b9402d8046 0xee4284849b11be 0x47c09a80eb020e) (w 0x369c3ee87fd0172 0x4c4368800d068e 0xb400c86990046 0x3941e684948073)) (q (w 0x42c1b980e314c6 0x340a3814500f2 0x4c40ee86d105c6 0x8240b84043834e) (w 0xee40a1820d11fa 0x369c3ee87fd0086 0x8c098800d068e 0xb601680390032))) (q (q (w 0x65c012807d015d 0x129c6338511197e 0x4c436880190012 0x134c0ce82e310b6) (w 0x11d2012c00d120a 0x67400485811a96 0x1e8c21481088073 0x14ec2a584ed0472)) (q (w 0xc7c1ef8b1f0072 0xa8c1b283430672 0xbc47580b91012 0x1b4400c8009004a) (w 0x674171885b0262 0x762012c00d120a 0x134c012802f8642 0x41c02e88ea804b)))))) (q (q (q (q (q (w 0x3448282e310b6 0xb4269802f004a 0x2fc25e40258046 0x10433283bf0466) (w 0x1c54388855b0aa6 0x2e443a082750f42 0x8741118af500de 0xc7c189836305ae)) (q (w 0x1acc42d80090d32 0x3d407783470032 0x53c0b08494805b 0x19dc08e40398352) (w 0x13c411f82450882 0x35ac02d8b6f0036 0xe4049801719de 0x5e018818102f6))) (q (q (w 0xeac39681d50665 0x164c29d8a631816 0x13f4266815706e6 0x57c00680dd00fe) (w 0x6a40a387a905c6 0x9401186d10262 0x1f7401c88068087 0x1b443d48019068e)) (q (w 0x6400b83230262 0x4c40a386d10f52 0x9401180430352 0xfc46c781ba802f) (w 0x27c2208a6303c2 0x134c00c80dd04ee 0x4c40a3806b0da2 0x120406040438352)))) (q (q (q (w 0x20240cc8043015e 0x60401c8aab012a 0x1ea400680190062 0x4c40a3806b0da2) (w 0x9401184d30352 0x19843504017802e 0x19dc383890d068e 0x2c1c09b8bc30a76)) (q (w 0x1d34367821318d6 0x4bc00c807f027a 0x1a9445840318152 0x201c39683ce8073) (w 0x3400c83470fba 0x4bc36887a90036 0x187405e404399de 0x8343ff80b70d4a))) (q (q (w 0x324c3fb87f91b46 0x41c0af8571068e 0x1ea400d82a50646 0x3ac677812f0da2) (w 0x6407c81030152 0x57411f8dfc808b 0x31402a817d015a 0x10c02280cb0136)) (q (w 0x1b443d481430036 0x6419180310046 0x9467780eb0352 0x3e408180a9025e) (w 0xc8c0cb4031802e 0x2bf2021c4d30062 0x4f45e18b07026e 0xe40dd40458152))))) (q (q (q (q (w 0x6402280af1b46 0x1b443d4801b09a6 0xe60548cef025e 0x37f433b86230e0d) (w 0x1840568b0709e2 0x2c04d80c500aa 0x6c02180391012 0x8c36887a90286)) (q (w 0x3400c803111d6 0x33bc08380eb0352 0x40c054812f004a 0x2234005c01701f2) (w 0x17642eb89de802f 0x8fc17c882103c2 0x5641868c3b092a 0x2e941d58563187e))) (q (q (w 0x298c6b182cb095e 0x20403c88190152 0x51c4df881b00d6 0x1b443d480191a1e) (w 0x834411401b8262 0x188405a8037035e 0x1ea4065801f09e6 0x35c6078cba803f)) (q (w 0x3e00786211b8a 0x12bc2b18c7b0d1d 0x1b445318d630596 0x3f42348c6a8063) (w 0x45c01b8a3d016a 0x368c41086a50062 0x206400780751036 0x1ea4065867b003e)))) (q (q (q (w 0x6c07581310da2 0xd1c3ee85c50fce 0x6c0a180190642 0xd1c3ee85c50fce) (w 0x8c00b80190642 0x134c01780250016 0x14ec5b3400b8016 0x5e03682f6801f)) (q (w 0x6e00580b305ed 0x1e3200fc00b11e6 0x594466847d0266 0xbdc00c88f70d4e) (w 0x1fec0d386190016 0x1a9c0b381070c2e 0x7c47c86e105ee 0xc8400588f711ba))) (q (q (w 0x1fec64981d2803f 0x14446ed8585024a 0x6a4083877701fe 0x237447b86a70046) (w 0x7c00c800b054a 0x72a00fc00b0632 0x7c25a82f700da 0x15c0bb40258016)) (q (w 0x51c29d80f9123e 0x2c0e58bbb011a 0x2afc010402f8352 0xbc0e0802d0096) (w 0x5bc18981b70b0a 0xd1c64989cb063e 0x23cc01182e30012 0x15c400c82a50396))))))) (q (q (q (q (q (q (w 0x9400f84b50662 0x8600588f70d4a 0x2eec3d3803b0381 0x14ec2ad855306d2) (w 0xd1c649810102de 0xa542b881cb0012 0xa940e382230092 0x12d4008875b142a)) (q (w 0xe3400c86990016 0x2c47b88f30042 0xc8c1908025003e 0x4a464582d2803f) (w 0x41c171808d028e 0x11146ba4021834e 0x2c0cd40258d56 0x846ab88d8805b))) (q (q (w 0x8c00582f7005a 0x2eba016c01f00ee 0x322c0e3813f0192 0x1dc011801902a2) (w 0x1ec40058167003e 0xde400f80770032 0xc600581670eee 0xe9a009c48b0025)) (q (w 0x4c0128c050222 0x1ddc01888070042 0x59c083802d0352 0x7c03b80230016) (w 0x8603c80a88027 0x4e19083230025 0x2394008801b11d5 0x6e00f80070026)))) (q (q (q (w 0x4c0088c9311d5 0x64152801f000e 0x17a41e1829e804b 0xbc0bb812d0e6a) (w 0x5bc249808d1982 0x8c0f481a9004a 0x2c02c801111d6 0x7c003801311d2)) (q (w 0x54a011c3210036 0x60c22b833b063e 0x2c004859d0046 0x23a400888eb0032) (w 0x15c400f80070026 0xd1c080400b8036 0x1a6435b80090ab2 0x23840e3801111d6))) (q (q (w 0x4c00f80070016 0x444758a510032 0x2e00f80070026 0xaba009c34101bd) (w 0xf3406140198016 0x15ea00dc6cd0456 0x95465d401f8016 0xdac0a684c90016)) (q (w 0x8e005804d021a 0x8a012c00b0099 0x6c6ba402d9272 0x129c11580a901b2) (w 0x6e005821107c2 0x125420c81a91431 0x7c476864d1076 0x43438580230dda))))) (q (q (q (q (w 0xb66d7800b005a 0xb8c002862b01c1 0xbac26a8168805f 0xb8c0028535057a) (w 0x153c34986bf0daa 0x135c3ef80d48063 0x2a1401882870296 0x115c01786930daa)) (q (w 0x1407086330d7e 0x14014402f85c6 0x59405781ab05c6 0x2d7406340298046) (w 0x19ac15e82bf064e 0x367c01380ed02ea 0xa9435c81ab085a 0x3446788126804f))) (q (q (w 0x67c110860903ca 0xa940b280af00e6 0x20ec24a863b0b36 0x23e4363864d021a) (w 0x1062018c00b0036 0xc43fd80cb08fe 0x63c00d88f9008e 0x684326883b004e)) (q (w 0x59408680af0052 0x5200dc00b0046 0x9e1718005064e 0xb8c014c0050139) (w 0x6400d80230063 0x2c031401b805a 0xde00582fa805b 0x6c005857b0059)))) (q (q (q (w 0xbdc0ce807c805b 0x6444d84d30012 0xb42ce801b034a 0x138400140398046) (w 0xe005810d024a 0x14ec05080cb0b15 0xc08c84dd0302 0xdac346849b00be)) (q (w 0x6a43bb80ff0742 0x1934086883b05c2 0x1bb401c8ac70016 0xb435b801b0046) (w 0xd40c54003806e 0x33400c401b9136 0x291200dc0050036 0x8e1a08dd71072))) (q (q (w 0x161c23e82410f0d 0x79c2f481a30382 0x29146e1802306ca 0x97410d88a9054a) (w 0x134c0018cd90682 0x2efc181800b0a8a 0x6c2698d2f0032 0x8d2011c0030022)) (q (w 0x2c2d1402d8016 0xe600580fa806b 0x91a01dc00b058d 0x2c13840438016) (w 0x11e00582e0808b 0x1e1a024c00b0949 0x2c5e9404b8016 0x14e0058c40809b)))))) (q (q (q (q (q (w 0x17da02ac00b0511 0x2c32640578016 0x176005810480b7 0xb6202fc00b0d35) (w 0x2c08740618016 0x18e1a0816a8017 0x2022032c0130341 0x4ac01c80b902da)) (q (w 0x51c0ee80208073 0xac4d7402180ba 0x48c39f82e90702 0x88410f829b067e) (w 0x51c010806b019e 0x1b0c058881500ba 0x644124402183de 0x53c02e81b702c2))) (q (q (w 0x1b6c27c89848057 0x1a0401f802c80d3 0xfe00180470cfa 0x8c4678065041d) (w 0x6143ef406589a6 0x12a035c6bf171e 0x88411181e704ae 0x1ce369870280db)) (q (w 0x21ac16e82bf0099 0x25c43188369030a 0x1bc03880731832 0xd94012806b00da) (w 0x57c1a08697054a 0x19439788ff008e 0xc46f80050e16 0x14aa036c0230032)))) (q (q (q (w 0x44c25f801d0cda 0x18c3018325062a 0x19434b806d103e 0x1c2c0028019054a) (w 0xd0447f800311be 0x9bc020401d8046 0x63449488cf07aa 0x25dc47e86290c66)) (q (w 0x141a0801d18fe 0x8c47f800311be 0x2da00ec02305ee 0x8c15280131b76) (w 0xac3fb40138032 0x64c6dd83111032 0x74385817906ca 0x19600c82a50682))) (q (q (w 0x1b63fc802b1035 0x274425e80690149 0x12c120847907c6 0x1be34b86330c62) (w 0xd0459781850e29 0x1c4037806c80e7 0x95c10e822303da 0x65403986330096)) (q (w 0x1f740bf819300d6 0x1c2c002800306ca 0x641528341003a 0x327a009c01300ca) (w 0xd22032c4710c62 0xd0435f81e70736 0x1d61b4886a80db 0x24fc17380331c39))))) (q (q (q (q (w 0xce34b81b30242 0x7e43c686110081 0x18cc29d836507aa 0x25dc3968a850bf6) (w 0x1bb400e870b000a 0x4c00c82a50682 0x10656089288027 0x4038838109c9)) (q (w 0x17ec3d3879d0066 0x24a44bb855b0aa6 0x613786bf06a6 0x1e60098003011d) (w 0x170420085b50059 0x124c046805d0e0e 0x1cc0b783310c52 0xc023816d1b76))) (q (q (w 0xd042f482bb06ca 0x7945d1407d8d7e 0x36ec035807d0096 0x9741a0836511e6) (w 0xa9403688cd0006 0x1c00c844311e2 0x76009801d00f2 0x15f42db849f0281)) (q (w 0xc5c06d82730c12 0x1b544bb85d1064e 0x23c42cd85e9003a 0xd04152844300da) (w 0x1e400388f3119a 0x640098005008e 0xf8c02980f6803b 0x16f40df822300e2)))) (q (q (q (w 0x6046a383a508f2 0xc023833100ba 0x64c152869707b6 0x180c031886a80f3) (w 0x7b415d807900c7 0x1a5c152836503ca 0x166c03283410d7e 0x1e600184430676)) (q (w 0x1c415f8257018d 0x8844e1821d1a2a 0xc94037407d8d7e 0x6fc1118071018e) (w 0x18a415f85df007e 0x1e459782dd0fbe 0x166c1ed86bf000a 0x7b40f284430676))) (q (q (w 0xa94036834100fa 0x4c12e8019003a 0x44c019403f8006 0x9b427b80a50f4e) (w 0x351c05484790fea 0xb407386870076 0x23cc002859d00be 0x5840db80650886)) (q (w 0x22c43fd81810132 0x17412e817b008e 0x6415283650326 0x1afc46e8341003a) (w 0xce00180130662 0x1b4c029807512e1 0x16c4111870700e2 0x140238033037e)))))))) (q (q (q (q (q (q (w 0x1f40f680650046 0x7434b82a500da 0x23cc01f825d0032 0xee001801311ba) (w 0xfe1a0869700c5 0x1f7c111807100dd 0xcc01d81bf165e 0x7b401f86bf000a)) (q (w 0x194036834100fa 0x23744798019054a 0x400e80030026 0xc2ce88dd0886) (w 0x7400c8013000a 0xbc38689708003 0x239412e86d501c2 0xc2ce8007059e))) (q (q (w 0x640098023000a 0x23e2000c001003a 0x56c0d040138022 0x6a401c8276803b) (w 0xfbc0ec402f80ba 0x7bc058802f0067 0x440578179031e 0x6415280030002)) (q (w 0xae0d6802a805f 0x6b434b8021122e 0x22c4010c0331012 0x76c00280470022) (w 0xbc15280030002 0x8c000801d0032 0x1c00180010396 0x6001800103b6)))) (q (q (q (w 0x31fc18d81cd0095 0x18ac15283471b76 0x2262017c62b1c22 0x204c3f8802f0056) (w 0x226c6968dbb1926 0xbe45082a5112a 0x4401180010032 0xc0008bd90006)) (q (w 0x7c4764001806e 0x13aa001c03d11be 0x2fc340868d0756 0x156c0f18783005a) (w 0x6044b880990a76 0xd040348067036e 0x40d3805d0086 0x724176804c8047))) (q (q (w 0x130c0e7866d0942 0x23fc40f8023097a 0x1a5c1a087dd0ffa 0x401288fb06fe) (w 0x1ec0448a468047 0x302c0aa80a903ae 0x2502016c05d0bca 0xb408c84ad001e)) (q (w 0xa32007c05d0172 0x8c053860b1062 0x18c400788cf06fe 0xfbc0358073103e) (w 0x110c47e88fb0556 0xd0415283650326 0x225400c80010d2e 0x1acc002804f012e))))) (q (q (q (q (w 0x8ec00b80370006 0x7c4494003807a 0x18413081e2801f 0xd402281810016) (w 0x2e024868d0002 0x1ffa00bc02f1125 0x23bc410816d0056 0xb72011c0010006)) (q (w 0x3764080866b030a 0x17ec035804b0386 0x1a544e5807300da 0x2dc01182a5068e) (w 0x2400185710886 0xc2b8870b002e 0x6200bc0190d66 0xd1c00b819513f6))) (q (q (w 0xd940c98040802f 0xc1a08019054a 0x5c38586ed0e5a 0xc9c45f88908007) (w 0x3c3198631062e 0x216c4fc89f10cea 0xc00080170012 0xdc0d84003806e)) (q (w 0x5c6d78002802f 0xc528800309a6 0x5e6bf801c8007 0x162a011c00303b5) (w 0x16c02a84cd050a 0x4005402b8352 0x33440c5400b8032 0xc00b402d854a)))) (q (q (q (w 0x5e001801d0036 0x28c1ea8279199d 0x5c44b8bdf0572 0x6c03b8025046e) (w 0x6400282a5003a 0x76c01b80030002 0x9c0c340058006 0xdc45088f90d2a)) (q (w 0x15c40e8891d121e 0x400c8003000a 0x6e0158418802f 0x5e01b8d2d002d) (w 0x640158027158d 0x34bc00d82370006 0x644d88ad7004a 0x15c40e880370002))) (q (q (w 0x5e0018017000a 0xdc1938015111d 0x16434a86b7004a 0x5c46888d5015e) (w 0x142b8800903a2 0x8c00080030032 0x402881b08013 0x23e200ac02500ae)) (q (w 0x5e00181db003e 0x3c076800b0831 0x5c00c82a5001a 0x140ed801507b6) (w 0x225a006c0030012 0x140ed80150062 0x400c800d0012 0xa400a400f8006)))))) (q (q (q (w 0x2b1a00bc0030032 0x5c3f881ad0016 0x1bb41ed82a5154e 0x3c00c80150c16) (w 0x76c0028009001a 0x12d4002c0370006 0x14003802c8013 0x68401b80190006)) (q (w 0x2e0018005000e 0xe42f281b70151 0x20242e281d900ba 0x2bc152831107de) (w 0xc003818b0026 0x3600480050032 0xdfc1528a7f0041 0x4c463818b001a))) (q (w 0x64001890f000e 0xdc0008009000a 0x480110016 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h15 h28 h30 h32 h44 h52 h56 h60 h64 h76 h92 h108 h110 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R Z1870 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1166 85),(R u56 Z2030 56),(R u121 Z2938 121)⟩,⟨⟨Z495,Z4136,Z495,Z495⟩,(R (R (R u92 Z1442 92) u96 96) u124 124),(R u37 Z2287 37),(R Z3206 u94 94)⟩,⟨(R (R Z723 u94 94) u110 110),Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2798⟩,⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 (R u32 Z1197 32) 56),(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨⟨(R u15 Z529 15),Z4167,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u32 (R u30 Z1512 30) 32),Z2340,Z3259⟩,⟨Z792,Z1758,Z2548,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1941 101),(R Z2853 u120 120)⟩,⟨⟨(R Z379 u136 136),Z4094,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u57 Z1254 57),(R (R Z2141 u44 44) u170 170),(R u57 Z3013 57)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u32 Z1560 32),(R u15 Z2386 15),Z3327⟩,⟨Z894,Z1796,Z2593,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1339 u94 94),(R (R Z2195 u44 44) u171 171),(R u121 Z3132 121)⟩,⟨(R u30 Z677 30),(R u32 (R u30 Z1609 30) 32),Z2411,Z3489⟩,⟨Z930,Z1825,Z2643,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3917,(R u1 Z11 1),(R u1 Z11 1)⟩,Z982,(R u37 Z1878 37),Z2753⟩,⟨⟨(R u76 Z182 76),Z4049,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1170 85),Z2044,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z499 76),Z4142,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u30 (R u21 Z1456 21) 30),(R u101 Z2313 101),(R (R Z3210 u94 94) u110 110)⟩,⟨(R u15 Z743 15),Z1734,(R (R Z2482 u108 108) u110 110),Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1029 92),Z1905,Z2806⟩,⟨⟨(R u15 Z308 15),Z4082,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u56 (R u32 Z1202 32) 56),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R u76 Z541 76),(R u32 (R u30 Z1516 30) 32),Z2344,Z3263⟩,⟨(R u76 Z816 76),Z1763,(R (R Z2563 u52 52) u178 178),Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u56 Z2862 56)⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,(R u121 Z1274 121),(R (R Z2165 u108 108) u110 110),(R u121 Z3037 121)⟩,⟨Z618,(R u15 Z1565 15),Z2390,Z3353⟩,⟨Z899,Z1800,(R (R Z2615 u52 52) u179 179),Z3774⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,(R (R Z1363 u28 28) u155 155),Z2214,(R u121 Z3144 121)⟩,⟨Z684,(R u37 (R u1 Z1666 1) 37),Z2420,Z3496⟩,⟨Z942,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2676,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z988,(R u37 Z1885 37),(R u56 Z2767 56)⟩,⟨⟨(R u76 Z187 76),Z4054,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u32 Z1187 32),Z2052,Z2946⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,(R u85 Z1493 85),(R u101 Z2322 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),Z1750,(R Z2486 u108 108),Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3983,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u56 Z2814 56)⟩,⟨⟨Z336,Z4086,Z336,Z336⟩,(R (R Z1233 u96 96) u120 120),(R u121 Z2109 121),Z2999⟩,⟨(R u76 Z548 76),(R u30 Z1520 30),Z2348,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,Z2580,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4106,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u30 Z1293 30),(R (R Z2169 u108 108) u110 110),(R u121 Z3041 121)⟩,⟨Z654,Z1571,(R u15 Z2395 15),Z3412⟩,⟨Z906,Z1810,Z2625,Z3817⟩⟩,⟨⟨⟨Z157,Z4034,Z157,Z157⟩,(R u21 Z1140 21),(R u56 Z2017 56),(R u121 Z2930 121)⟩,⟨⟨Z477,Z4126,Z477,Z477⟩,(R u92 Z1368 92),(R Z2220 u108 108),(R u30 Z3167 30)⟩,⟨(R u30 Z690 30),(R u101 (R u65 Z1692 65) 101),Z2435,Z3505⟩,⟨Z946,Z1848,(R (R Z2695 u120 120) u124 124),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R u101 Z1891 101),Z2771⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,(R u56 (R u32 Z1191 32) 56),(R Z2061 u120 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u30 Z1506 30),Z2333,Z3245⟩,⟨(R u32 (R u15 Z785 15) 32),Z1754,Z2511,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3989,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z2832⟩,⟨⟨Z363,Z4090,Z363,Z363⟩,(R u57 Z1242 57),Z2124,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u76 Z593 76),(R u32 (R u15 Z1556 15) 32),Z2354,Z3321⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2589,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R Z1983 u167 167),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1312 u28 28) u154 154),(R (R Z2191 u44 44) u171 171),(R u57 Z3112 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1597,(R u15 Z2401 15),Z3420⟩,⟨Z925,Z1817,Z2636,Z3825⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4039,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),(R u56 Z2023 56),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z486 76),Z4132,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1393,(R u37 Z2278 37),(R (R Z3179 u64 64) u190 190)⟩,⟨(R Z719 u110 110),Z1712,Z2450,Z3521⟩,⟨Z959,(R Z1865 u108 108),(R u37 (R u21 Z2710 21) 37),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3912,(R u1 Z5 1),(R u1 Z5 1)⟩,Z979,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z179,Z4044,Z179,Z179⟩,(R u85 Z1167 85),(R u56 Z2031 56),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z496 76),Z4139,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1447,(R u37 Z2290 37),(R (R Z3207 u94 94) u110 110)⟩,⟨(R u15 Z730 15),Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1898 101),Z2799⟩,⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1199 32),(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨(R u15 Z530 15),(R u32 (R u30 Z1513 30) 32),Z2341,Z3260⟩,⟨(R u32 Z793 32),Z1759,Z2551,Z3661⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u85 Z1065 85),(R Z1957 u110 110),(R Z2855 u120 120)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,Z1256,(R (R Z2143 u44 44) u170 170),(R u57 Z3014 57)⟩,⟨(R u92 (R u76 Z605 76) 92),(R u32 (R u15 Z1561 15) 32),Z2387,Z3328⟩,⟨Z896,Z1797,Z2594,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R Z2196 u171 171),(R u121 Z3137 121)⟩,⟨Z678,(R u32 (R u30 Z1620 30) 32),Z2413,Z3491⟩,⟨Z932,Z1831,Z2644,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3941,(R u1 Z16 1),(R u1 Z16 1)⟩,Z983,(R u37 Z1879 37),(R u56 Z2764 56)⟩,⟨⟨(R u76 Z184 76),Z4051,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1171 85),Z2046,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z500 76),Z4143,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1462 21),(R u101 Z2316 101),Z3211⟩,⟨(R (R u15 Z745 15) u143 143),Z1735,(R (R Z2483 u108 108) u110 110),Z3604⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3960,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1030 92),(R u37 Z1906 37),(R u56 Z2811 56)⟩,⟨⟨(R Z323 u5 5),Z4083,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R u76 Z542 76),(R u30 Z1517 30),Z2345,Z3293⟩,⟨Z818,Z1765,(R (R Z2565 u52 52) u178 178),Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u56 Z2869 56)⟩,⟨⟨Z404,Z4103,Z404,Z404⟩,(R u121 Z1277 121),(R (R Z2166 u108 108) u110 110),(R u121 Z3038 121)⟩,⟨(R u15 Z619 15),Z1566,(R u15 Z2391 15),Z3359⟩,⟨Z901,Z1801,(R (R Z2616 u52 52) u179 179),Z3810⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,(R (R Z1364 u28 28) u155 155),(R Z2217 u108 108),(R u121 Z3150 121)⟩,⟨(R u30 Z687 30),(R u37 (R u1 Z1672 1) 37),Z2425,Z3498⟩,⟨Z943,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2677,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u56 Z2768 56)⟩,⟨⟨Z190,Z4055,Z190,Z190⟩,Z1188,Z2055,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z504,Z4149,Z504,Z504⟩,(R u32 (R u30 Z1501 30) 32),(R Z2325 u110 110),(R (R Z3234 u64 64) u191 191)⟩,⟨Z777,Z1751,(R (R Z2487 u108 108) u110 110),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u37 Z1911 37),(R u56 Z2815 56)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4087,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R Z1234 u96 96) u120 120),Z2112,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z554,(R u30 Z1525 30),Z2349,Z3317⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,Z2581,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u30 (R u21 Z1078 21) 30),(R u37 Z1972 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u30 Z1294 30),Z2170,Z3105⟩,⟨Z663,(R u15 Z1572 15),(R u15 Z2398 15),Z3415⟩,⟨Z908,Z1811,Z2626,Z3820⟩⟩,⟨⟨⟨Z160,Z4036,Z160,Z160⟩,(R u21 Z1141 21),(R u56 Z2019 56),(R u121 Z2931 121)⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,(R u92 Z1372 92),(R Z2221 u108 108),(R u30 Z3168 30)⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),Z2437,Z3506⟩,⟨Z954,Z1851,(R (R Z2698 u120 120) u124 124),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,(R u101 Z1892 101),Z2778⟩,⟨⟨Z288,Z4059,Z288,Z288⟩,(R u32 Z1193 32),Z2064,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z524 15),Z4159,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u30 Z1507 30),Z2335,Z3247⟩,⟨(R u15 Z786 15),Z1755,(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1935 101),Z2849⟩,⟨⟨Z370,Z4091,Z370,Z370⟩,(R u57 Z1245 57),Z2135,(R u57 Z3010 57)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u32 Z1557 32),Z2382,Z3322⟩,⟨(R u85 (R u65 Z873 65) 85),Z1787,Z2590,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 (R u21 Z1085 21) 30),(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1316 92),(R (R Z2192 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R Z669 u69 69),(R (R Z1600 u79 79) u96 96),(R u15 Z2402 15),Z3447⟩,⟨Z927,Z1818,Z2639,Z3854⟩⟩,⟨⟨⟨Z174,Z4040,Z174,Z174⟩,(R Z1154 u151 151),(R u56 Z2025 56),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z488 76),Z4133,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1423 76) 92),(R u37 Z2281 37),Z3186⟩,⟨(R (R Z720 u94 94) u110 110),Z1723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨Z962,(R Z1866 u108 108),(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3913,(R u1 Z7 1),(R u1 Z7 1)⟩,Z980,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z180,Z4045,Z180,Z180⟩,(R u85 Z1168 85),Z2033,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z497 76),Z4140,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u30 (R u21 Z1449 21) 30),(R u37 Z2291 37),(R (R Z3208 u94 94) u110 110)⟩,⟨(R u15 Z731 15),Z1729,Z2469,Z3599⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1024 92),(R u101 Z1901 101),(R Z2802 u120 120)⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,(R u56 (R u32 Z1200 32) 56),(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨(R u15 Z531 15),(R u32 (R u30 Z1514 30) 32),Z2342,Z3261⟩,⟨(R u32 Z797 32),Z1760,Z2560,Z3663⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u85 Z1066 85),Z1958,(R Z2856 u120 120)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R u121 Z1268 121),Z2152,(R u57 Z3015 57)⟩,⟨(R u92 (R u76 Z608 76) 92),(R u32 Z1562 32),Z2388,Z3351⟩,⟨Z897,Z1798,Z2610,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,Z2207,(R u121 Z3138 121)⟩,⟨(R u30 Z681 30),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2414,Z3493⟩,⟨Z936,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2645,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,(R u37 Z1880 37),(R u56 Z2765 56)⟩,⟨⟨(R u76 Z185 76),Z4052,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1180,Z2048,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z501 76),Z4146,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3231⟩,⟨(R (R u15 Z747 15) u143 143),Z1737,(R (R Z2484 u108 108) u110 110),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3981,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u37 Z1907 37),(R u56 Z2812 56)⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,Z1220,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R u76 Z546 76),(R u30 Z1518 30),Z2346,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R u76 Z821 76),Z1770,(R (R Z2567 u52 52) u178 178),Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u56 Z2875 56)⟩,⟨⟨Z405,Z4104,Z405,Z405⟩,Z1282,(R Z2167 u108 108),(R u121 Z3039 121)⟩,⟨(R Z643 u5 5),(R u15 Z1569 15),(R u15 Z2392 15),Z3384⟩,⟨Z903,Z1808,(R (R Z2618 u52 52) u179 179),Z3814⟩⟩,⟨⟨⟨Z147,Z4032,Z147,Z147⟩,(R u21 Z1132 21),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z466,Z4124,Z466,Z466⟩,(R (R Z1365 u28 28) u155 155),(R Z2218 u108 108),Z3158⟩,⟨(R u30 Z688 30),(R u37 (R u1 Z1677 1) 37),(R Z2430 u79 79),Z3500⟩,⟨Z944,Z1845,Z2683,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R u101 Z1889 101),(R u56 Z2769 56)⟩,⟨⟨Z247,Z4056,Z247,Z247⟩,(R u56 Z1189 56),(R Z2058 u120 120),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,(R u32 (R u30 Z1503 30) 32),Z2330,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u32 (R u15 Z780 15) 32),Z1752,Z2488,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1052 21),(R u37 Z1913 37),Z2823⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4088,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1235,Z2117,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z558,Z1553,Z2351,Z3318⟩,⟨(R u21 (R u1 Z849 1) 21),Z1775,Z2586,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u37 Z1973 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4108,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1296,Z2183,(R u57 Z3106 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1573 15),Z2399,Z3417⟩,⟨Z922,Z1813,Z2627,Z3823⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4037,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1142 21),Z2020,(R u121 Z2932 121)⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,Z1381,Z2222,Z3175⟩,⟨Z699,(R u101 (R u65 Z1703 65) 101),Z2439,Z3517⟩,⟨Z956,Z1854,(R (R Z2699 u120 120) u124 124),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1894 101),Z2796⟩,⟨⟨Z291,Z4060,Z291,Z291⟩,Z1194,(R u57 Z2067 57),(R u57 Z2952 57)⟩,⟨⟨(R u15 Z525 15),Z4160,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u30 Z1510 30),Z2336,Z3257⟩,⟨(R u32 (R u15 Z787 15) 32),Z1756,Z2541,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u101 Z1937 101),Z2850⟩,⟨⟨Z371,Z4092,Z371,Z371⟩,(R u57 Z1248 57),(R (R Z2138 u44 44) u170 170),(R u57 Z3011 57)⟩,⟨(R u92 (R u76 Z597 76) 92),(R u32 Z1558 32),Z2383,Z3323⟩,⟨(R u85 (R u65 Z875 65) 85),Z1788,Z2591,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1328 92),(R (R Z2193 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1603 u79 79) u96 96),Z2403,Z3449⟩,⟨Z928,Z1819,Z2641,Z3866⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4041,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1156 85),(R u56 Z2028 56),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z489 76),Z4134,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1428 76) 92),(R u37 Z2284 37),Z3195⟩,⟨(R (R Z721 u94 94) u110 110),Z1724,(R (R Z2457 u44 44) u176 176),Z3524⟩,⟨Z969,(R Z1868 u108 108),(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,(R u37 Z1876 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z181 76),Z4048,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1169 85),Z2042,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z498 76),Z4141,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u30 (R u21 Z1452 21) 30),(R Z2299 u173 173),(R (R Z3209 u94 94) u110 110)⟩,⟨(R u15 Z736 15),Z1732,Z2471,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1026 92),(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120)⟩,⟨⟨(R u15 Z305 15),Z4081,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u56 Z1201 56),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨Z532,(R u32 (R u30 Z1515 30) 32),Z2343,Z3262⟩,⟨(R u76 Z814 76),Z1761,(R (R Z2562 u52 52) u178 178),Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4000,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z2858⟩,⟨⟨Z402,Z4101,Z402,Z402⟩,(R u121 Z1271 121),(R (R Z2164 u108 108) u110 110),(R u121 Z3036 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R u32 (R u15 Z1563 15) 32),(R u15 Z2389 15),Z3352⟩,⟨Z898,Z1799,Z2613,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1362 u28 28) u155 155),Z2209,(R u121 Z3143 121)⟩,⟨(R u30 Z683 30),Z1659,Z2416,Z3495⟩,⟨Z941,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2646,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R u37 Z1882 37),(R u56 Z2766 56)⟩,⟨⟨Z186,Z4053,Z186,Z186⟩,Z1182,Z2050,(R u121 Z2945 121)⟩,⟨⟨Z502,Z4147,Z502,Z502⟩,(R u85 Z1490 85),(R u101 Z2320 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R u15 Z748 15) u143 143),Z1749,(R Z2485 u110 110),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3982,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R u56 Z2813 56)⟩,⟨⟨Z333,Z4085,Z333,Z333⟩,(R (R Z1230 u96 96) u120 120),(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨(R u76 Z547 76),(R u30 Z1519 30),Z2347,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1771,Z2579,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u37 Z1970 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,Z1288,(R Z2168 u110 110),(R u121 Z3040 121)⟩,⟨Z651,(R u15 Z1570 15),Z2394,Z3388⟩,⟨Z904,Z1809,(R (R Z2619 u52 52) u179 179),Z3816⟩⟩,⟨⟨⟨Z151,Z4033,Z151,Z151⟩,(R u21 Z1133 21),Z2016,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,(R (R Z1366 u28 28) u155 155),(R Z2219 u108 108),Z3166⟩,⟨Z689,(R u37 (R u1 Z1678 1) 37),(R Z2432 u79 79),Z3501⟩,⟨Z945,Z1847,Z2689,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R u101 Z1890 101),Z2770⟩,⟨⟨Z284,Z4057,Z284,Z284⟩,(R u32 Z1190 32),(R Z2060 u120 120),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z510,Z4153,Z510,Z510⟩,(R u32 (R u30 Z1504 30) 32),Z2332,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z781 15),Z1753,(R u57 Z2490 57),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1057 21),(R u101 Z1932 101),Z2824⟩,⟨⟨Z353,Z4089,Z353,Z353⟩,(R u57 Z1239 57),Z2122,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z564 u79 79),(R u32 Z1554 32),Z2353,Z3319⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2588,Z3743⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u30 (R u21 Z1081 21) 30),(R u37 Z1974 37),(R u57 Z2915 57)⟩,⟨⟨(R Z429 u137 137),Z4109,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u30 Z1305 30),Z2188,(R u57 Z3111 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1592,(R u15 Z2400 15),Z3418⟩,⟨Z924,Z1814,Z2630,Z3824⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4038,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1143 21),Z2022,(R u121 Z2933 121)⟩,⟨⟨(R Z480 u12 12),Z4131,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1384,Z2276,(R u30 Z3178 30)⟩,⟨Z702,(R u101 (R u65 Z1704 65) 101),Z2444,Z3519⟩,⟨Z957,Z1857,Z2700,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2797⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,(R u56 Z1195 56),(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,(R u32 (R u30 Z1511 30) 32),Z2339,Z3258⟩,⟨(R u32 Z791 32),Z1757,Z2547,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2851⟩,⟨⟨(R Z377 u136 136),Z4093,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1251 57),(R (R Z2140 u44 44) u170 170),(R u57 Z3012 57)⟩,⟨(R u92 (R u76 Z599 76) 92),(R u32 (R u15 Z1559 15) 32),Z2385,Z3325⟩,⟨Z883,Z1791,Z2592,Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1330 92),(R (R Z2194 u44 44) u171 171),Z3129⟩,⟨Z671,(R u32 (R u30 Z1608 30) 32),Z2409,Z3488⟩,⟨Z929,Z1822,Z2642,Z3868⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4042,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1158 85),Z2029,(R u121 Z2937 121)⟩,⟨⟨Z492,Z4135,Z492,Z492⟩,(R u92 (R u76 Z1434 76) 92),(R u37 Z2285 37),(R Z3205 u110 110)⟩,⟨(R (R Z722 u94 94) u110 110),Z1726,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨Z971,(R Z1869 u108 108),(R u37 (R u21 Z2720 21) 37),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
