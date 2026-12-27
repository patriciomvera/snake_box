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
private def s2743900 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 52232641372183) (lf 3195139)) (node (lf 13490069641) (lf 1024045) (lf 140202699612375) (lf 13087408144)) (node (lf 14429905047) (lf 56630687899719) (lf 2056427) (lf 116560312827956)) (node (lf 56628003282983) (lf 5436465223) (lf 958549) (lf 126458870415456))) (node (node (lf 1409359877) (lf 401425) (lf 1827035) (lf 3195173)) (node (lf 44532435656713) (lf 69823216705591) (lf 106993846205060452603936802) (lf 109961632350236)) (node (lf 144131132739452940) (lf 127008023044231) (lf 7449927759) (lf 126456051843126)) (node (lf 1384489) (lf 16040845519) (lf 974903) (lf 17047576702))) (node (node (lf 2617319431) (lf 12148170917) (lf 16980385997) (lf 3178821)) (node (lf 46731190509587) (lf 581699) (lf 1892455) (lf 548899)) (node (lf 794657) (lf 1044945627757707400) (lf 7382630448) (lf 15436636262)) (node (lf 1532077) (lf 123709085573321) (lf 8389615675) (lf 1532077))) (node (node (lf 1122313) (lf 1482921) (lf 6510338135) (lf 3244397)) (node (lf 14295408773) (lf 97926681079912863791333380) (lf 9076870067985174806694) (lf 11274838056)) (node (lf 1351717) (lf 1794243) (lf 2056437) (lf 139651399532616)) (node (lf 15906250925) (lf 14430150867) (lf 572024230804963390) (lf 15906250925)))) (node (node (node (lf 9518817198302440767492) (lf 1450033) (lf 122609976631495) (lf 3293443)) (node (lf 9887797121270329483268) (lf 11658900732827557789724) (lf 1843297) (lf 126453501706256)) (node (lf 1319063) (lf 98530627489893313900199942) (lf 7315693613) (lf 126455917625396)) (node (lf 56628540203047) (lf 7449731143) (lf 7852564565) (lf 139653010145376))) (node (node (lf 4630814725) (lf 1466419) (lf 14967070931) (lf 3211559)) (node (lf 7674638256168252850316) (lf 140200551866551) (lf 59930162520133) (lf 125354795368476)) (node (lf 6375612439) (lf 1646665) (lf 69826438291535) (lf 139650191573046)) (node (lf 22542538801160) (lf 1712209) (lf 7986798679) (lf 22542538801160))) (node (node (lf 4765048839) (lf 279253416822489110) (lf 14295867549) (lf 3211591)) (node (lf 46732801122309) (lf 1630403) (lf 531481387455791142) (lf 14228414548)) (node (lf 10805813393) (lf 630851) (lf 958515) (lf 1925315)) (node (lf 1925295) (lf 114912724066449) (lf 17114833147) (lf 1925295))) (node (node (lf 9740061023700435124228) (lf 12819325083) (lf 69825364451415) (lf 3342703)) (node (lf 7822230220957683957892) (lf 125908377215173) (lf 128108474212521) (lf 117659019165736)) (node (lf 55528894275589) (lf 5436448837) (lf 2023651) (lf 14227955796)) (node (lf 3288719399) (lf 14430134419) (lf 140203773386943) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 401455) (lf 1108007568553951382) (lf 3211529)) (node (lf 918828892453707908) (lf 8523341883) (lf 53332622835744) (lf 139647641436176)) (node (lf 1269787) (lf 127007486189767) (lf 110016824868412175078228012) (lf 139650057355316)) (node (lf 127005875314855) (lf 4058707078566841466894) (lf 16980549845) (lf 138553766936676))) (node (node (lf 10000375941) (lf 92484965266054652776169490) (lf 16980386011) (lf 3195179)) (node (lf 1543675923) (lf 139650796044462) (lf 522473088689405988) (lf 138548935098396)) (node (lf 279240770828025870) (lf 43985364631620) (lf 140203773452463) (lf 14228676692)) (node (lf 11879653541) (lf 53331750395977) (lf 17114783959) (lf 11879653541))) (node (node (lf 13355786375) (lf 531458844581478422) (lf 1008926177527169180) (lf 3244363)) (node (lf 12147925139) (lf 46734412161093) (lf 128108608413863) (lf 15302156388)) (node (lf 303139) (lf 12175328519692063703106) (lf 1007715) (lf 17047249022)) (node (lf 1417261) (lf 941365585509941392) (lf 2072701) (lf 1417261))) (node (node (lf 11342520455) (lf 483357) (lf 6376054863) (lf 3277179)) (node (lf 3691175943) (lf 125907840311429) (lf 1925227) (lf 11275165736)) (node (lf 125906229469349) (lf 1712333) (lf 2056403) (lf 123159664394326)) (node (lf 7449468967) (lf 63777379336260) (lf 9445881521099197104318) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 3288702993) (lf 1794139) (lf 3227925)) (node (lf 113809185431687) (lf 516143) (lf 17248821457) (lf 98966515908636)) (node (lf 119859250946194) (lf 127007083520135) (lf 1067481769849749676) (lf 116560447045686)) (node (lf 6715398561535624495238) (lf 14027448463) (lf 16443416757) (lf 139653412798566))) (node (node (lf 13221798021) (lf 12282388627) (lf 16980336797) (lf 3326251)) (node (lf 10403111059) (lf 401441) (lf 8707908163813707907236) (lf 12080021539)) (node (lf 270365) (lf 128106595147913) (lf 7449976913) (lf 15033983072)) (node (lf 385069) (lf 53331750363153) (lf 16577650871) (lf 385069))) (node (node (lf 11208417415) (lf 105015642742935) (lf 53332690034775) (lf 3318163)) (node (lf 10537312389) (lf 55530236715013) (lf 9076870068535266394278) (lf 16912769148)) (node (lf 1351843) (lf 1925325) (lf 811059) (lf 126457259802696)) (node (lf 7315234853) (lf 6107603027) (lf 2089087) (lf 7315234853))) (node (node (lf 110510650499205) (lf 434221) (lf 140202833862875) (lf 92368640737296)) (node (lf 12282159251) (lf 8412634141899923931268) (lf 1007723) (lf 100067638165556)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 1728691) (lf 15772336214)) (node (lf 11879702671) (lf 14295802005) (lf 17249059068) (lf 11879702671))))) (node (node (node (node (lf 548869) (lf 12819226767) (lf 531476438915366982) (lf 3227907)) (node (lf 110512261177481) (lf 1024029) (lf 140202699579599) (lf 116557896908816)) (node (lf 118209782145171) (lf 47833655336967) (lf 1941613) (lf 117659824472116)) (node (lf 30239321546759) (lf 6376005711) (lf 958517) (lf 15033262176))) (node (node (lf 2483101701) (lf 97318524493969) (lf 1794259) (lf 3227941)) (node (lf 6493974569610265067656) (lf 8523341883) (lf 15504023779) (lf 116558702215196)) (node (lf 10537312397) (lf 7896134315035445444742) (lf 7449927727) (lf 12214689846)) (node (lf 26940786663461) (lf 14966972559) (lf 8523800679) (lf 139654889193596))) (node (node (lf 4764803079) (lf 12148056213) (lf 15101173917) (lf 3227973)) (node (lf 46732801122323) (lf 680003) (lf 56631493189671) (lf 1335363)) (node (lf 53328528777233) (lf 1044949476249747592) (lf 7248412720) (lf 876611)) (node (lf 1925293) (lf 114912858284177) (lf 8523833435) (lf 1925293))) (node (node (lf 40134925950983) (lf 12215287976) (lf 69825498701903) (lf 3309933)) (node (lf 14295670933) (lf 117111747322053) (lf 128108608659657) (lf 13087604776)) (node (lf 55528357437477) (lf 1925339) (lf 2007267) (lf 117661971955796)) (node (lf 11611185293) (lf 14698586323) (lf 572024230268092478) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 3288719401) (lf 122609976631447) (lf 3326211)) (node (lf 86321394720901) (lf 1564735) (lf 53332689952801) (lf 9664552976)) (node (lf 1319061) (lf 98531217785703672605851654) (lf 8389501005) (lf 12080472116)) (node (lf 56628540137479) (lf 5302181903) (lf 7852564533) (lf 126459138850916))) (node (node (lf 10000343173) (lf 3691421747) (lf 16846151899) (lf 3227943)) (node (lf 7674638256168252850312) (lf 140200551833775) (lf 59930162274341) (lf 126454307012636)) (node (lf 6375858209) (lf 44535120453701) (lf 69826438291503) (lf 13422362691)) (node (lf 26391030841352) (lf 53331750412361) (lf 7986798647) (lf 26391030841352))) (node (node (lf 9597689991) (lf 531458844581576742) (lf 16980287645) (lf 3227975)) (node (lf 10182836931262867980292) (lf 1728707) (lf 531485236082032678) (lf 14362001443)) (node (lf 15100813469) (lf 876621) (lf 1007735) (lf 16912449603)) (node (lf 1532067) (lf 123709085556881) (lf 16980599003) (lf 1532067))) (node (node (lf 9740205138888510980100) (lf 16845856923) (lf 6376087639) (lf 3252619)) (node (lf 1237015) (lf 117111478853765) (lf 128108541542568) (lf 123156577386536)) (node (lf 88253503491431971867082756) (lf 7315529805) (lf 2023635) (lf 15772319828)) (node (lf 4228259887) (lf 14698569875) (lf 9445881521099734106334) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 3288719377) (lf 1108003719927611542) (lf 3227913)) (node (lf 1140973575) (lf 4228309039) (lf 53332622835744) (lf 10469269532)) (node (lf 10404369013426366930962) (lf 113812943986823) (lf 139104127590605) (lf 12214362166)) (node (lf 100617059360903) (lf 14027448519) (lf 16980549813) (lf 139653278580836))) (node (node (lf 11074117765) (lf 12550840499) (lf 15101288605) (lf 3244331)) (node (lf 3422724115) (lf 139650796011694) (lf 134705812644037) (lf 139648446742556)) (node (lf 423372451980984334) (lf 40136872591368) (lf 1144045712696983758) (lf 14362001475)) (node (lf 15637815465) (lf 5436448841) (lf 17114783927) (lf 15637815465))) (node (node (lf 10134610055) (lf 12819292339) (lf 1135030266031079580) (lf 3293515)) (node (lf 14295408787) (lf 55530505183301) (lf 127008828350631) (lf 15436374118)) (node (lf 319523) (lf 1695949) (lf 1007699) (lf 116561655005256)) (node (lf 3288703013) (lf 1008921229322190992) (lf 8389615725) (lf 3288703013))) (node (node (lf 13490004103) (lf 1024059) (lf 8523604055) (lf 85771570872336)) (node (lf 5838659591) (lf 125908377182341) (lf 893035) (lf 15771959336)) (node (lf 125905424130181) (lf 15906513101) (lf 2056371) (lf 125358687682646)) (node (lf 4228243471) (lf 63777379336212) (lf 9445881518900173848766) (lf 4228243471)))) (node (node (node (lf 1597587) (lf 3288670225) (lf 8255168603) (lf 3293461)) (node (lf 113811198713999) (lf 8523341871) (lf 1153045214564843680) (lf 100066027552796)) (node (lf 1286173) (lf 127008023109831) (lf 1135037413930401964) (lf 117659958689846)) (node (lf 8486322024707362447522) (lf 14966972615) (lf 1040503) (lf 16912449643))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 15101239501) (lf 3277107)) (node (lf 12013723795) (lf 4161142816) (lf 9003056068993060733092) (lf 12080930868)) (node (lf 6509830173) (lf 1044949476249747652) (lf 7449747505) (lf 15301640259)) (node (lf 876603) (lf 5436416017) (lf 2056315) (lf 876603))) (node (node (lf 13355901063) (lf 9076653868811560468630) (lf 69825498701915) (lf 3228003)) (node (lf 12147990677) (lf 55531042086981) (lf 8781695141208057757862) (lf 17046986878)) (node (lf 1368227) (lf 1695939) (lf 679987) (lf 13422649416)) (node (lf 892973) (lf 5704933395) (lf 69826438225983) (lf 892973))) (node (node (lf 11342520453) (lf 434205) (lf 123710025162959) (lf 98965710602256)) (node (lf 14429642899) (lf 8412670172895966150788) (lf 1941739) (lf 12080144436)) (node (lf 1368103) (lf 1941709) (lf 9224480056518695862450) (lf 138552827412566)) (node (lf 16040468655) (lf 1098995421161226388) (lf 17249042656) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 16040583343) (lf 531476438915366934) (lf 3252619)) (node (lf 13490266249) (lf 8389042205) (lf 1008928926708973774) (lf 117657408552976)) (node (lf 118209782145159) (lf 56630687948871) (lf 8389501029) (lf 123157382692916)) (node (lf 56628540153895) (lf 7449747535) (lf 8389566565) (lf 15772418144))) (node (node (lf 2483200005) (lf 97318390276241) (lf 2056411) (lf 3309861)) (node (lf 7674566190327676371080) (lf 69823216672815) (lf 8634112179769926238370) (lf 117658213859356)) (node (lf 720662262378037388) (lf 8486430125394151096454) (lf 8523735119) (lf 15772074038)) (node (lf 22542605918217) (lf 16040714383) (lf 8523800663) (lf 22542605918217))) (node (node (lf 2617434119) (lf 1098977826827436180) (lf 16980385949) (lf 3293509)) (node (lf 46731190509573) (lf 811075) (lf 531485236082262086) (lf 1597603)) (node (lf 6509830173) (lf 1044949476249731208) (lf 1007733) (lf 1925187)) (node (lf 1433763) (lf 123709085573265) (lf 8523833403) (lf 1433763))) (node (node (lf 40134925950981) (lf 516155) (lf 6510338127) (lf 3342701)) (node (lf 117110136348821) (lf 125907840344261) (lf 128108608659625) (lf 109962437656616)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 2007251) (lf 123159530176596)) (node (lf 15906218149) (lf 14295916691) (lf 572022031244836926) (lf 15906218149)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 1108007568553951430) (lf 3350935)) (node (lf 95118293082253) (lf 4228341815) (lf 6510329936) (lf 15771762704)) (node (lf 1220745) (lf 98531217821735768159698950) (lf 8389500973) (lf 15772057652)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 7852433461) (lf 15301697636))) (node (node (lf 11074084997) (lf 3959873587) (lf 14967070875) (lf 3309863)) (node (lf 7674638256168252833928) (lf 105015844192430) (lf 522476937181675588) (lf 10469859356)) (node (lf 4228079639) (lf 40136939708425) (lf 110621361574202983892762670) (lf 13423370312)) (node (lf 26391030824968) (lf 5436465225) (lf 7986667575) (lf 26391030824968))) (node (node (lf 10134560903) (lf 531458844581576726) (lf 16980222109) (lf 3342663)) (node (lf 10182981059645083369476) (lf 1859779) (lf 135805726957799) (lf 14362632278)) (node (lf 123705863938193) (lf 745551) (lf 974931) (lf 16913031292)) (node (lf 1925307) (lf 123709085524113) (lf 17114816731) (lf 1925307))) (node (node (lf 9731907719) (lf 1126004372998078618) (lf 8523604059) (lf 3187075)) (node (lf 3691175955) (lf 125907571875973) (lf 128108541313192) (lf 125355600674856)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 2023603) (lf 138552693194836)) (node (lf 7449485359) (lf 8043744303020015894674) (lf 9445881521099734106302) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 3288703017) (lf 1108007568553853078) (lf 3293453)) (node (lf 3154255887) (lf 516151) (lf 6510215200) (lf 10940022812)) (node (lf 120407060603027) (lf 127008023060679) (lf 139104127590573) (lf 13087719478)) (node (lf 127005875364007) (lf 14966989007) (lf 16443547861) (lf 15772467302))) (node (node (lf 13221601413) (lf 12148170899) (lf 16980336853) (lf 3260715)) (node (lf 10134659219) (lf 516145) (lf 9003074085041039229124) (lf 11274616867)) (node (lf 423372451980951566) (lf 43985364631560) (lf 1076488969238724782) (lf 14362894422)) (node (lf 15637749897) (lf 6510223437) (lf 16577781975) (lf 15637749897))) (node (node (lf 11208351879) (lf 12819292327) (lf 1135026967093543068) (lf 3342667)) (node (lf 117108525670547) (lf 55531042054213) (lf 131407143297191) (lf 1335403)) (node (lf 417827) (lf 1679555) (lf 1007667) (lf 117661166649416)) (node (lf 401453) (lf 1728595) (lf 68727664967788) (lf 401453))) (node (node (lf 9731907717) (lf 8389091381) (lf 8523604047) (lf 9663963152)) (node (lf 5838921751) (lf 8412670172896167502018) (lf 909419) (lf 138549740404776)) (node (lf 125905692565637) (lf 14027432077) (lf 1859795) (lf 126458199326806)) (node (lf 7449600047) (lf 522464291522641940) (lf 9408965512754617893054) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 401449) (lf 6376087579) (lf 3326229)) (node (lf 113261375783055) (lf 1040447) (lf 1859683) (lf 10469531676)) (node (lf 1946378261) (lf 118211393151111) (lf 1957999) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 974951) (lf 16913358972))) (node (node (lf 1105927) (lf 3557072917) (lf 16980386005) (lf 3277117)) (node (lf 7748434236364146507923) (lf 1597507) (lf 9003074083391570215076) (lf 12214255651)) (node (lf 270353) (lf 936859236700815496) (lf 7382859856) (lf 15302418532)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 8523849851) (lf 10994736881380318609442))) (node (node (lf 13356032135) (lf 1499317) (lf 6510338139) (lf 3309923)) (node (lf 14295474325) (lf 55531042021381) (lf 9076843046387410583718) (lf 98967321215016)) (node (lf 1466531) (lf 1794255) (lf 4501537042519412064306) (lf 15772221512)) (node (lf 11879686309) (lf 6107619411) (lf 572024230805094494) (lf 11879686309))) (node (node (lf 13490004101) (lf 1024053) (lf 140202833862871) (lf 100065222246416)) (node (lf 12282159239) (lf 1630279) (lf 1958123) (lf 13087703092)) (node (lf 30239724216359) (lf 1679501) (lf 1024117) (lf 139652339056726)) (node (lf 12819226791) (lf 1761367) (lf 3162371) (lf 12819226791))))) (node (node (node (node (lf 548883) (lf 16040452239) (lf 531472590289027094) (lf 3260675)) (node (lf 7379454313395251101828) (lf 8388976669) (lf 1144037465621479630) (lf 123154966773776)) (node (lf 1237141) (lf 56630687883271) (lf 7315693645) (lf 125356405981236)) (node (lf 56627600613383) (lf 6375989319) (lf 8389566549) (lf 138553498501216))) (node (node (lf 4630683653) (lf 97318457409704) (lf 1794203) (lf 3326245)) (node (lf 7674638247921714299016) (lf 8523341879) (lf 1876069) (lf 123155772080156)) (node (lf 4228128791) (lf 8486466157489704943750) (lf 8523735087) (lf 138550679928886)) (node (lf 26391030841380) (lf 8781650092566125265038) (lf 8523800631) (lf 26391030841380))) (node (node (lf 4764917767) (lf 1499191) (lf 16980287693) (lf 3342661)) (node (lf 46732801187861) (lf 1614019) (lf 531485236082262054) (lf 13423108168)) (node (lf 6509830161) (lf 647245) (lf 958563) (lf 1597547)) (node (lf 1532079) (lf 123709085556937) (lf 114248139091603012690067514) (lf 1532079))) (node (node (lf 40134926016521) (lf 483379) (lf 8523620447) (lf 3285391)) (node (lf 117110136283269) (lf 112713432342661) (lf 128108608430249) (lf 116559507521576)) (node (lf 55528088969221) (lf 1679437) (lf 2056439) (lf 126458065109076)) (node (lf 15906218125) (lf 14698602707) (lf 141304358887615) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 3288719377) (lf 999917328870719638) (lf 3178761)) (node (lf 112710479126669) (lf 516155) (lf 6510329888) (lf 138548129792016)) (node (lf 87970997764232) (lf 118211393167559) (lf 68726792429645) (lf 138550545711156)) (node (lf 88859811120685952352403462) (lf 7449731087) (lf 16980549861) (lf 15772450916))) (node (node (lf 13221568645) (lf 3691405331) (lf 15101288661) (lf 3162411)) (node (lf 1204243) (lf 139650796044470) (lf 522476937181675556) (lf 15771861020)) (node (lf 6375858199) (lf 44535120437257) (lf 140203773452495) (lf 14227767363)) (node (lf 15637749927) (lf 6510223439) (lf 17114783975) (lf 15637749927))) (node (node (lf 11208302727) (lf 531454995955236886) (lf 1135030266031145164) (lf 3162443)) (node (lf 10537312403) (lf 1613893) (lf 131407277777095) (lf 15033720928)) (node (lf 15100813457) (lf 745539) (lf 974899) (lf 17046683715)) (node (lf 1053944579064430754) (lf 1008921229322191048) (lf 17114816699) (lf 1053944579064430754))) (node (node (lf 110510650499207) (lf 483381) (lf 69825364418639) (lf 3219847)) (node (lf 47832446984211) (lf 125908377247941) (lf 128108407095464) (lf 126455112319016)) (node (lf 125905692598437) (lf 14027432133) (lf 2056419) (lf 139652204838996)) (node (lf 3154436111) (lf 1744981) (lf 9445881521099733975230) (lf 3154436111)))) (node (node (node (lf 1597575) (lf 401453) (lf 9076798001593970114710) (lf 3178773)) (node (lf 3154239495) (lf 8523341879) (lf 17248821471) (lf 92369446043676)) (node (lf 119859250954395) (lf 118210990497927) (lf 130307497500845) (lf 109963377180726)) (node (lf 127005875298439) (lf 16040730831) (lf 16443547829) (lf 138553901154406))) (node (node (lf 11074183301) (lf 12550856883) (lf 14698586269) (lf 3309867)) (node (lf 12013707411) (lf 516129) (lf 9003074085041039229092) (lf 11275624488)) (node (lf 1318945) (lf 43985364615176) (lf 1144045712696787118) (lf 15033172035)) (node (lf 8560081976655523119240) (lf 6510223433) (lf 16577781943) (lf 8560081976655523119240))) (node (node (lf 13355835527) (lf 100617327796375) (lf 1826911) (lf 3178833)) (node (lf 117110136283283) (lf 46734143692805) (lf 9076870068535266394310) (lf 1925283)) (node (lf 811043) (lf 1794253) (lf 811091) (lf 123158724870216)) (node (lf 368677) (lf 5839167571) (lf 1153060609606975724) (lf 368677))) (node (node (lf 92918464454789) (lf 8389091357) (lf 123710025195735) (lf 10939924496)) (node (lf 47832446984199) (lf 7822338331541218279556) (lf 876643) (lf 139649252048936)) (node (lf 125906229436549) (lf 1679557) (lf 1859763) (lf 14362173526)) (node (lf 4058562945784431820814) (lf 63777379221524) (lf 141304359002337) (lf 4058562945784431820814)))) (node (node (node (lf 1089541) (lf 3288670225) (lf 549490837693284378) (lf 3293467)) (node (lf 113261375774854) (lf 4228341815) (lf 6913040483) (lf 13087506460)) (node (lf 2214830101) (lf 127007486173319) (lf 8523735143) (lf 125356540198966)) (node (lf 8486322024707295297670) (lf 13893165199) (lf 974935) (lf 17046683755))) (node (node (lf 1543577607) (lf 522446697188851732) (lf 15101239453) (lf 3350935)) (node (lf 1220629) (lf 565315) (lf 9003074085041038983332) (lf 12215148598)) (node (lf 6509830161) (lf 8560226109437932765320) (lf 7382859824) (lf 15435874371)) (node (lf 1433773) (lf 101553310987325458780586000) (lf 8389615707) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 1499305) (lf 69825498701911) (lf 3342691)) (node (lf 12147925125) (lf 97926090784102505085681668) (lf 9076870068535266164902) (lf 100066832859176)) (node (lf 1859747) (lf 1925327) (lf 2023669) (lf 138551887888456)) (node (lf 11879686285) (lf 5839151123) (lf 572024230805094462) (lf 11879686285))) (node (node (lf 11342585993) (lf 368669) (lf 140202833862863) (lf 9664225296)) (node (lf 14429642887) (lf 47834058006599) (lf 1925347) (lf 109963242962996)) (node (lf 25841275035655) (lf 1695823) (lf 958565) (lf 125359358771296)) (node (lf 11745419407) (lf 52232641470487) (lf 3187075) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12122e3c4f90b8d 0x15e4214825b0816 0x1e962de85e08817 0x10123d3c5a7054e) (w 0x154c1f847a987ae 0x154c2f047ab8baa 0x120c20647ad8a9a 0x156412747af8b62)) (q (w 0x119c3d347b18992 0x12e42b184be8f67 0x12fe28f85de8973 0x1ed62b585710bd5) (w 0x17843dbc5550499 0x153c2ad84048f73 0x1ef6115824c8f77 0xf5c1f947bf81ea))) (q (q (w 0x1f0e2d884108f83 0x16b43e2c0f5080d 0x15ac20a47c787ae 0x11ec187840f881e) (w 0x39c17583fa882b 0x7f412a819e8f93 0x1f2e24f84c4833f 0x12c23e6c31700bd)) (q (w 0x13a425a47cf8aae 0x1f4e18a84dc8fa3 0x17723eac3150825 0x8ac11f47d78b7a) (w 0x100c2a985dc8fb3 0xfde2c083f68fb7 0x103a3eec5bd0bbd 0xa5c2f047df862e)))) (q (q (q (w 0x1f8e23e87de8fc3 0x1a8a3f2c59b0bbd 0x1f623f3c69901c6 0x7bc12547d98b06) (w 0xa2c15d41f383e6 0x1c44071876e8fd3 0x1fb62cd85e08fd7 0x194a3f7c51f0a81)) (q (w 0x6f41a886370cb2 0x1fce1ea84128fe3 0xe2e1c5838f0fb5 0x18e21c7c3170039) (w 0x1c0231cc1bd0c1a 0x1f6e3f380db01ba 0x1f9e36e825f0df1 0x1f9c130825d0dbd))) (q (q (w 0xd041b783428fcf 0x1bc412f87228feb 0x6442db84de8fef 0x1fee15481ce8ff3) (w 0x12c21c7c2c9071d 0x11dc3ef47fd893e 0x20060a5810e8fff 0xfd2401c5c30bc1)) (q (w 0x18dc0de48058ab6 0x201e28f85e48c6f 0x202624f851f0989 0x15ea202c7ad0809) (w 0x204087480b884a 0x203e17983fa901b 0x20462d382970495 0x69a409c2e90975))))) (q (q (q (q (w 0xa7415d481582c2 0x17aa40cc141102f 0x19ac301481b8b92 0x207e0048633103b) (w 0x12d425d81e50a35 0x2440e86509043 0xbcc410481d86a2 0x209633586509047)) (q (w 0x209e2d2845f0805 0x12da414c5130969 0x8ac125482b8a26 0x182a417c5a7105b) (w 0x155c256460b8c1a 0x15ea418c3f10c1b 0x5940d34833846e 0x20de2de85d4906b))) (q (q (w 0x15ea417c297105d 0x59425845cb8b96 0x20ee282871e9073 0xaea3dfc5ad0f7d) (w 0x173c0e7483d843a 0x21061de8492907f 0x22421c2d507e1 0x1c1a301c6050c06)) (q (w 0x1c5a302c6ff05aa 0x1752422c71f05aa 0xedc19a484786da 0x207e40f81bc9093) (w 0xcc2425c3b90929 0x18cc0de484d876e 0x213e2ac824a8c67 0x12b2428c28b0be9)))) (q (q (q (w 0x19441a848538aa2 0x215616a83308ca3 0x178242bc2cf07e9 0x17f400448598aaa) (w 0x140441f45fd8bfe 0x20fe22b848e8bff 0x216e2d6829504a1 0x926128854f0491)) (q (w 0x101a128c2f30975 0x14142ea485d8ab6 0x115c3e1485f8b0a 0xf9411c857a90c3) (w 0x2ac04783ce90c7 0x292432c1490146 0x169c3f0486780ea 0x21a62d684068fc3))) (q (q (w 0x123a435c2951059 0xf84208486d8276 0x21c6045886690df 0xfea439c503096d) (w 0xa742f0487587c2 0x1564257487788e6 0x7fc04f4879847e 0x21f629881ce90f7)) (q (w 0x103243fc47b0819 0x104a440c3e708ee 0x16e4081888387d2 0x221e16784bc910b) (w 0x131a444c58907e9 0xe7429b488b893e 0x223e2ab84c8911b 0x1e9a448c4a309b1)))))) (q (q (q (q (q (w 0x1544262489388e6 0x225e1dd8336912b 0xc04264489980ce 0x223c203489b893e) (w 0x22762cd87a4911f 0x15f41f9489f88e6 0x1640cc48a187ae 0x201a12cc1fd04b2)) (q (w 0xc0420348078b36 0x229602884dc9147 0x1ea2453c58107e5 0x38c1fd47a98b3e) (w 0x22ae27084ec9153 0x22a2456c5b509c1 0x22457c59907c2 0x11f4207460b8c16))) (q (q (w 0x22ce25188ac9163 0xcda0f0c1e10979 0xeec2a148b580ce 0xaae15587fa916f) (w 0x1fee145851d0bd9 0x1f0a45cc3190685 0x147c29f48bb88fa 0x22fe24f84c8917b)) (q (w 0x21de2d285bd10ed 0x1a6a44dc5a91135 0x230e39388c18506 0x1e5c462c2830d55) (w 0xd444128642918f 0x159c2f9464385c2 0x15443d45f18be2 0x9660ad825880ab)))) (q (q (q (w 0x14ca0cdc15b0335 0xb24193453389fa 0x14d627e8534864f 0x1292192c2c90649) (w 0xb2419144a5859a 0xbd616382f48647 0xbea1f6c2cb07d9 0xb1c17b42fb858e)) (q (w 0xbe616382f885ef 0x6720ccc15b0331 0x13f429b419d82b6 0x146627d85188a6f) (w 0x5e228dc4fb0a35 0x56c0cf417982b2 0x17ce27e888c833f 0x63a288c4f30a21))) (q (q (w 0x54c0c6418f82a6 0x8c60aa8230831b 0xc22170c2bf05c1 0xb0418643098582) (w 0xc2e160830a861b 0xb7a0b5c15102d5 0x13d429642df857e 0x128627b84a08a5b)) (q (w 0x20aa0b6c15102d9 0x165440948258b1e 0x20ae0a488709027 0x22a2128c59504a1) (w 0x168c25f48718b32 0x22362c5883890f7 0x102a42dc0f510b5 0x11bc1c5440b8ad6))))) (q (q (q (q (w 0x208e2ca88228717 0x222d4c5a91145 0x180400446098c12 0x2630380088c03) (w 0x6f2303c62f0379 0x18d40de462f8c62 0x8c631d8230837b 0xd42318c64f06a1)) (q (w 0x19541a846358ca6 0x18ee32d84a086a3 0x1282327c65f0941 0x19c42e344a18cba) (w 0x181e33686068b8f 0x1882318c66d0c61 0x19bc30046218cde 0x18be337862e8c03))) (q (q (w 0x1862309c66b0c25 0x19ac31146198cd6 0x18ae335862a8c47 0x18ea325c66b0c95) (w 0x199c004463b8cd6 0x6f633381bc8013 0x186a30ac6590c29 0x196430f461b8cb2)) (q (w 0x191632c86448c3f 0x18d2304c6590c11 0x18fc31346358cb2 0x187631f861c8c4f) (w 0x7231fc7490039 0xb2c00e435b86b6 0xb1e163801c8597 0x72329c7470039)))) (q (q (q (w 0xb2400e42bd857a 0xb36166801c8593 0x721aac3550039 0x1b8c00e436186c2) (w 0x196639e801c8cab 0x7232dc72d0039 0x1d3400e465d8e62 0x199e3a8801c8cbf)) (q (w 0x72335c7350039 0x1d0400e466d8e2a 0x19c639c801c8cdf 0x72371c6fd0039) (w 0x1a7c00e46818d02 0x6e00d8364803b 0xd9234fc6c506c9 0x5c1b240118022))) (q (q (w 0xd9636b869e802f 0x129231fc6d70c7d 0x1b5432944a582be 0xaf636182bc8ca7) (w 0x193a166c15f0599 0x55c250464f82ae 0x55e0ab863a8943 0x196231dc6b70ca9)) (q (w 0x1b1c32d46558da2 0x196e364865c8cb3 0x199a32ec6d90cbd 0x1b34335465f8db6) (w 0x19ae35f866c8ccf 0x19c2336c6d30cdd 0x1aec371466f8d9e 0x19de33b86808ce3))))))) (q (q (q (q (q (q (w 0xe2a00ec6950039 0x156411f438b8b4a 0x1a0628184bc8b4b 0x1ac234fc2950f7d) (w 0x1b1613d86bf84fa 0x1b1e14a80f50499 0xfd2371c2a70f7d 0x11ac31a46fd818e)) (q (w 0x147c384471588e2 0xa7414a87288e5b 0x1cd611082ba8e63 0x9f439cc2830d31) (w 0x15f42bf87908e7b 0x1d1e14a87168e83 0x1d262bf85830e0d 0x1d3607e80f90ce1))) (q (q (w 0x175216fc64105bd 0x1d462c284af0aa2 0x1efe1ed83d91039 0x125240ec3b7066d) (w 0x61c40f48a3876a 0x17242f7481f8302 0x2326233848e9153 0x200a465c2a70499)) (q (w 0xed41a848cd88b6 0x117424748cf875e 0x13cc27a853e91a3 0x54c0a881a691a7) (w 0x235e18a84e091ab 0x198e31a86630a21 0xfd246cc22f0499 0x116c24748db817e)))) (q (q (q (w 0x237e2d888a891bb 0x91228cc37b0a31 0x6f431e48e182c2 0xa5415d42898512) (w 0x238e0c284c88c7b 0x239615384670bc9 0x1ee2473c3130679 0x1034209845701d6)) (q (w 0xc3c3d748e98b4e 0x23b62aa824a91d7 0x1e8400880170cbd 0x22c03c80ac91df) (w 0xa8e15185e091e3 0x1d42479c5050959 0x119424948f58a0a 0x1f2a47cc8cf11ef))) (q (q (w 0x13e42ea48fb8b3a 0x23fe116855c91fb 0x17d2480c2990575 0x16643e449038b62) (w 0x148c0c084c68f93 0x7ac0f685de920b 0xb0c15f83f0920f 0x7ac0f685e49213)) (q (w 0xfcc2ad824a9217 0x7a44768906921b 0xc5420648ed83d6 0x13dc257490f8b6a) (w 0x244e2ac84c89223 0x24560f581e90491 0x6a247ec4f311f9 0x20c248bc15302a2))))) (q (q (q (q (w 0x175248cc50f05b6 0x214e287836910a6 0x246e0f681e91115 0x15fc48ec49f095d) (w 0xe1c1c684c4923f 0x248e145824a9243 0x1772492c49f0959 0x1fb2493c4f909ea)) (q (w 0x135a494c2910b8a 0x167445f492b862a 0x24462798910917f 0x17ba496c039058d) (w 0xf843ea492f8bf6 0x222e2ce888a9263 0x6aa499c4671139 0x24de12d893582f6))) (q (q (w 0x103a496c1591259 0x24ee075893988ae 0x12b249cc2fd1271 0x177a49ec4f309ee) (w 0xddc229493f8b8a 0x6c164494187f6 0xda41b587aa9287 0x17d412c8416928b)) (q (w 0x82c10a8636928f 0xa6e14d82ba9293 0x6c00880170ccd 0x414209494b8ef2) (w 0xfc24a6c5b9062e 0x152c2f1494f87b2 0x8b4126454b8bca 0x17961f0890e8bc7)))) (q (q (q (w 0x25461fd837705f1 0x24b24a9c4670f45 0x4417c4955802e 0x18d24abc3fb06ee) (w 0x23ba22dc46308b6 0x177a477c7a10036 0x14742a549598b4e 0x25762d588e292b7)) (q (w 0x17d24afc5050a85 0xe4c1e74961873a 0x105c2ba84dc92c7 0x1624282883092cb) (w 0xc3c18b894292cf 0x1ee62d387b89287 0x1f2206bc0d70591 0x16fc2ea496987c2))) (q (q (w 0x5742e5836492d7 0x1ee2166c2cd0592 0x8040cc45cb852e 0x12923dcc4dd09ae) (w 0xbc19d44a589fe 0xbec19d496d8686 0x816102853485f7 0x9224b7c8df1036)) (q (w 0x25ce207897181d6 0x1e417383c90679 0xc5c082840e92eb 0x25e61f482ca92ef) (w 0xeac19883870925 0x83e107890092f7 0x240614a89150575 0x24560a98155049d)))))) (q (q (q (q (q (w 0x12b248dc91b0575 0xb4e2c282d30a1e 0x124a287c3ab11ed 0x12418449219242) (w 0x25f614186a88613 0x6da48cc5851231 0x624125497f80c2 0x13124c0c5ab0526)) (q (w 0xe0649083850702 0x103248dc2991235 0x7640b549218902 0x261614a82489307) (w 0x133c4c3c39d0649 0x262e05c81189313 0x126a4c6c461091d 0x71c159498f8782))) (q (q (w 0x48c04841c7855e 0x2ac0ef803106fa 0x115c3f64123814a 0xabe22b840283bf) (w 0xc92159c2d50665 0x104c23d899180a2 0x140c25c49938822 0x13e02788a4932b)) (q (w 0x124a452c1010821 0x1cc1654997876e 0x234431388ce9333 0x189e16e816b092a) (w 0xb824cdc0f50f51 0x1782320c5fd0c82 0x119c4cb499d8b8a 0x2686230848c933f)))) (q (q (q (w 0x268e06780d90c75 0x210a4d2c4610925 0xf8420948438b12 0xbfc1c58390934f) (w 0x1614479438b8a4a 0x23ce16a83f68723 0x92a3f2c5bd0fc9 0x9324d4c15302aa)) (q (w 0xc924d5c22b0b42 0x161c48449ad8946 0x26c6115855c935f 0x21024d9c2c50586) (w 0xb044264841827e 0x6f42e349b5857e 0xafc2bf84ac837b 0xb043e245c7858a))) (q (q (w 0x26de2d087c58586 0x26aa2e3c5050b8d 0x26ee07589b9852a 0x19fa3e2c7c50e65) (w 0xc4426b49bd8102 0x482188c5af0a5e 0x185430d8089019a 0x1d0c36089490436)) (q (w 0xe1a480070006 0xc003c2610dc1 0x1a7413d82710df6 0x44415d81d50896) (w 0x26dc389400387de 0x3360a0848e8113 0x16043a580030e5d 0x9a449741118afa))))) (q (q (q (q (w 0xc3e1898b04d6 0x50414a85b107c2 0x87400340038e6e 0x15740f481bc800f) (w 0x1bec115882d04de 0xc39789af000e 0x1d3c08882bb03aa 0x504066845708ce)) (q (w 0x1d0c36082c3052a 0x1cdc2d0834f058a 0x109c38980890e66 0x1e03083328007) (w 0x1cd2088c13d102d 0xb040034121852a 0x4415e4007857e 0x160448441bd8036))) (q (q (w 0xd26176833c84d7 0x1d2c1a7c2830d39 0x1cbc30ac43d087e 0x1cba360c0031212) (w 0x15f42c0874b087a 0xcca001c0030d82 0x104a360c2bf0582 0xafc41c47438b6a)) (q (w 0x1cda41cc583058a 0x14bc2704909936a 0x1f562da87d4936f 0x238e16282c111c5) (w 0x1ee24dfc2e907f5 0x25b417d49c189c6 0xe4c1b8801085f7 0x126a4e1c3450682)))) (q (q (q (w 0xe6c20949c5878a 0xb0443449c78822 0xddc1fd48698586 0x272e18d87ae9393) (w 0x10424e6c21b0575 0x103a4e7c40d00b6 0x50415d49d1863a 0x12b24eac29513a7)) (q (w 0x8142f745d38ba6 0x117c3d349d78bd6 0x26fe2ca89be93b3 0x43a3dbc5a10f6d) (w 0x160415f82c311b6 0x26ce2d089b291b7 0x1caa4edc4570199 0xc641a049dd936a))) (q (q (w 0x2786135872e93bf 0x1cf24f1c13d0241 0x279639780e301ba 0x3ac07f88690e65) (w 0x43c46d89e490d3 0xcf2434c869000e 0x279e1e389e585ca 0x1b1a4f4c51f0fc9)) (q (w 0x168447146c78b42 0x8d41f480bc91c7 0x5a4f5c0fb01a2 0x6f23ffc4150ffe) (w 0x238c37041bd802e 0x1d140de48e38e7e 0x274607f89d0837b 0x279c3ff49ed88f6)))))))) (q (q (q (q (q (q (q (w 0x1ffe03980ff062e 0x238e27184e911c5 0x12ea4f3c3e5137d 0x171c3a549ef8946) (w 0x27c630a89e08b8f 0x27ce23b847b0379 0xcf24fac27b0d39 0x8ac46549f780fa)) (q (w 0x8841dd85409197 0x27ee1f389ce93f3 0x1f524fec21d0a81 0xa9c47449ff87d2) (w 0xb04404873f0b6a 0x1d3c18787130b42 0x1cdc4da872b11d6 0x238c1a048e993e2))) (q (q (w 0x384069835b00e6 0x23a439d82e9137e 0x1b0c4da872b061e 0xf844f887370e26) (w 0x23a62238435037a 0x22647480890e65 0x103c03983950679 0x1cc1ad48e981fe)) (q (w 0x3fc07d82bc9403 0x171e04485c69407 0x104450180e1101d 0x1f142ca83e10b62) (w 0x16f43a785a108ae 0x26ce389857d1366 0xea41de89bd0689 0x238c17489b3091a)))) (q (q (q (w 0x171c39d89b50e56 0x2243a589f10e6e 0x21a415e45c78e26 0x1c4c4df82f30e56) (w 0xc4f583e101c6 0x33439b4869915e 0x1cc08748e393e2 0x26ce50182f9057a)) (q (w 0x1b8414a81a50491 0x3ac13084b10d82 0x25a4017872b021e 0xafc434873b1366) (w 0x27ac389857d058a 0xf844e488af0006 0xd3a434c0e30b32 0x1f7c15e434f8292))) (q (q (w 0xee439587c91406 0x4dc24a834f0cfe 0xc1f089eb10d2 0x238c22b89f10e6e) (w 0x1bec38985a10f8a 0xe044874b0b8e 0xfc2044c3250819 0xb0c001872f0b02)) (q (w 0x3ac1274003857e 0x171e11e83f4869f 0x6f44428a010681 0xc3a286c31286) (w 0x34c1fb872e8e27 0xaf411c80bd017e 0xf9c208894d085a 0x4042dc82bf0e26))))) (q (q (q (q (w 0xa2c12d47138006 0x51c0df8735033a 0x8e412e825f02f2 0x19fc39b84b9057a) (w 0xf1c1b98317062a 0x4041a283410792 0x1c4e38980030b72 0x51c15d828b126d)) (q (w 0x4443a747c58436 0x86c3e287371176 0x19fc15e823907d2 0x21404080730dc2) (w 0x16e4080871300c2 0xf9c20847138006 0x120428f874e8f8b 0xb142ce82c1098a))) (q (q (w 0x21a60a387348fbf 0x16e41f387df0821 0x1cfc3a289c30006 0x40403e8341062a) (w 0x124a389c7130006 0x27cc39b87df8282 0x16e41f3841108ae 0x238e1d480030202)) (q (w 0x6f41c98395081d 0x238e001810111c6 0x1bf433f882b0d39 0x1b8437d86c100ce) (w 0xaf40b9858102ee 0xc741cf84bb0e5e 0x15942ba83e107d2 0xafc1618411081e)))) (q (q (q (w 0x1cac00185b90202 0x27cc484431d8e26 0xc76389872b063a 0x1042484c25f0dc1) (w 0xc740de83e70842 0xc2dc810111c6 0x10ec4368736863b 0x374208869d08ae)) (q (w 0x16e41f0859507f6 0x2772471c0030202 0x1bf43f349378e26 0x52c33f869d00ce) (w 0x1cdc36088db029e 0x91c15f82c3126e 0xc74471872f0b02 0x1c4c39580030202))) (q (q (w 0x1e389872b000e 0xafc16185c70359 0x86c4f3872f0b06 0x1f4039867f057a) (w 0x434360872b0102 0x1bec12f86e100c2 0x1cda18ec00304ba 0x1c4e0a585c788c2)) (q (w 0x31c075810f0d3a 0xfd42038403017e 0x160c15f82c30582 0x3744fa48db8b3e) (w 0x1b124d9c3fb126f 0x100c2e3843d087e 0x167c18e88db0e5e 0xb0c160825d0df6)))))) (q (q (q (q (q (w 0x1e00387330006 0x6f218ec0d313cd 0x104c20884210736 0x4042dc83e111c6) (w 0x167c20348db8006 0xb0407581010e66 0x236c39748e38586 0x1fa42fa426b84d6)) (q (w 0xfec0878571026e 0xaf419380e10736 0x1d2a46dc0030b66 0xf8c0de827d088e) (w 0x236c18981bd9366 0x1bec262851d0672 0xc399859f04ba 0x236e162873f0582))) (q (q (w 0x17c19e83990379 0x1fa412d41bd80e6 0xfec0878579026e 0x6f415e807d01c2) (w 0x147c3a785b311b6 0x87426484c502f6 0xb04271831d0e7e 0x97c3708007058a)) (q (w 0x1ccc2cf825d0df6 0x1e2ca800304d6 0x43a0dec14f0b8d 0x19fc20181bd126e) (w 0x1cac360806100ce 0x1b8416182c1000e 0x167c12e86fb04be 0x1e001826b0e66)))) (q (q (q (w 0x18410e823d0359 0x100c05f8713021e 0x1cbc37e869d07ea 0x9ac399859f000e) (w 0x1b8415f82c30582 0x97437d858304be 0x1e00188e30006 0x1b820dec5b904b5)) (q (w 0x97412f86fb1072 0x1e003873b0006 0x9ae39d88391211 0x121a160c25d0df5) (w 0x16e4437439986ae 0x1cac174826a8b8f 0x1cdc0038003136a 0x1e00182c10c2a))) (q (q (w 0x2782135c47d0bd5 0x78c0bc4007800e 0xfac08a80bc83c7 0x4400d865a822b) (w 0x196a160c76b002e 0x25e230ac0d101be 0x16d420784110642 0x1a761eb84068cff)) (q (w 0x24c2360c5af09ad 0x16dc41946fd8b6a 0x30c064860a8e27 0xf041e380168e57) (w 0x16b43dd824c8e77 0x16c41f389208e7f 0xee409f84929067 0x236e080840e9073))))) (q (q (q (q (w 0x14d2471c5170979 0x104a484c207074a 0x87446a49218202 0x24c623e88da91ab) (w 0x1f02448c1951121 0x119c43649378b02 0x54c07a824e92f3 0x168448a49b382aa)) (q (w 0x26d61f089be922b 0x1af42d082951351 0x12524dec25d1353 0x24aa4e1c3bd028e) (w 0xdb4198492b8946 0x13641ce832293bb 0x279e1b984b493c3 0x1ad24f5c29d0a95))) (q (q (w 0x43a46ac8d504be 0x235435e49f1810a 0x170c2ae48d59366 0x22462db88909367) (w 0x27ce22b83a90925 0xd0246ac59f11a9 0x245435e49f585fa 0x27fa35ec0eb0202)) (q (w 0x1af4365491581f6 0xe417b46bd91aa 0x235612f89a88d97 0x26a60a683cd11e1) (w 0x86c34981490ce9 0x69c35e810f04f6 0x2fc48b806102a6 0x160c46a86b5047e)))) (q (q (q (w 0x5444de86b902aa 0x54e16284a082a3 0x193a0aac2c502ad 0x38c30a4157858a) (w 0x12862d388e4858b 0x198a107c13d041d 0x1624418461589e6 0x198e2d388ec8c9f)) (q (w 0x1a7233ac5b112dd 0x161442946938b3e 0x1ad62c389448d3b 0xe2a35cc5b1128d) (w 0x16bc497438b88de 0x136c2b484de8d7b 0x137e2d1880889b7 0x220a1c5c3ad0715))) (q (q (w 0x127c4464809816a 0x214e00d89549063 0x19020b4c169047d 0x17dc40d464182a2) (w 0x23560c2824e9107 0x239613282670495 0x7ac427c84f098d 0x16cc2bd41ed83da)) (q (w 0x151c2d248ed8b92 0x3fc07d865e8a8f 0x4c00580e88b4b 0x35e07380d6922f) (w 0x39e2d883e7082d 0x24be077822f049d 0x32a423c84707e1 0x25160a885fd0c2e))))))) (q (q (q (q (q (q (w 0x12524a3c1d302d9 0x11843be41438286 0x1684394495588ce 0x168438d496f8b36) (w 0x141448e49bd8b3e 0x11cc153840493ff 0x13f443e440581ea 0x251243ec5af09c2)) (q (w 0x1502500c0ef01ee 0x103a501c1e903e2 0x103a502c05900ba 0x1fc2503c04d00a2) (w 0x12c4257836d0a12 0xc544404a0982a2 0x11a42ee4a0b8b6a 0x1edc2ef4a0d8b86))) (q (q (w 0x207e0a8881e941f 0x222fec1510bf9 0x544300400982a2 0x1efe0a887be8c03) (w 0x180a305c1510c15 0x544304460382a2 0x18de0a886368c13 0x18ca31cc1510c71)) (q (w 0x544303463382a2 0x18be0a8862e8c0f 0x25223f8c1510fe1 0x544144494982a2) (w 0x5460a8872a8513 0x6322a7c54f10b1 0x1c9a395c6090c5a 0x1084243485984be)))) (q (q (q (w 0x24aa508c4130736 0x182431b492b89c6 0x64427284d89427 0x17f430741918946) (w 0x285e3048624942b 0x19ba50cc3b70a81 0x1e1400d8011002e 0x287630583509437)) (q (w 0x6141278559098d 0x16e40818410943f 0x59411f4a2187d2 0x288e1b8833c847f) (w 0x289617189c90056 0x289e2cd859d0f31 0x28a607f8a07021d 0x3fc5028a070f99))) (q (q (w 0x171e08085c6940b 0x14942ee83830a79 0x11bc17f84028bbb 0x5440ab4a2b8b36) (w 0x2512516c3010606 0xaac2fa4a2f8162 0x28ce1688a1c9463 0xd6425a86cb096d)) (q (w 0x642365c4ff09f6 0xedc24641918b6e 0x28de0288322946b 0x28e6328864b0615) (w 0x38c3b580bf1141 0x28ee0c2824a9143 0x28ea51ec1850355 0x16f425f4a3b8456))))) (q (q (q (q (w 0x28fe0b08886897f 0x115c3bc899b0e49 0x17b42f885b10b66 0x1fc2520c4fd0a02) (w 0xa9c1244a438a1a 0x291e24285f4948b 0x17b2524c59f0809 0x115c3d34a4b8b5e)) (q (w 0x293e2fa87a0949b 0xb22528c139102d 0x52408780d9019e 0x153e2a7824a94a7) (w 0x1c3252ac4450d5d 0x11f42fa4a5784fa 0x1e7252cc4fd0a02 0x10041244a5b84fa))) (q (q (w 0x75c0ed84ae8803 0x14042d8826a895f 0x9e431c426b89fa 0x2041a14a5d84de) (w 0x115c14e889c94bf 0x614489881094c3 0xb5441849138b46 0x285650a806a9063)) (q (w 0x223e18380f7111d 0x18ca531c2830d5d 0x5ae0b586238c46 0x26462098991021d) (w 0x168c48984010a9d 0x19a2200c185052e 0x68411346698c72 0x299629187f0844f)))) (q (q (q (w 0x1fc2533c45f0919 0x141c3f84a698b7e 0x15c1924a6b8a12 0x12c44c184ac94db) (w 0x61c18388be9307 0xa46148893e94df 0x1572538c5390fc9 0x60c3014a73845e)) (q (w 0x296253bc63314eb 0x6143ca4a598b62 0x1c342cc857a94f3 0x29a62e08a6894f7) (w 0xe42135c5f704d5 0x8ac53d4a7d85aa 0x21bc075824d0452 0x168427f850107c2))) (q (q (w 0x29f624f8a7c94f7 0x1e8253fc2110fe1 0x163c25e4a8188ce 0x182a541c4ff09f6) (w 0x18bc3144a858092 0x2a261c38330950f 0x2a22545c5b50f29 0x2a1c0c64a898706)) (q (w 0x147c44a887a950f 0x2a3613086f2912b 0xa5c09c82bb043a 0x1114357825d0e4a) (w 0x2a3e43b86af8f3a 0x1152548c3d7108d 0xf4453d807514a6 0x16d433f83150642)))))) (q (q (q (q (q (w 0x12fc2fc87950936 0xd8c1af83590dae 0xa5c2e8859b0bb2 0x1de43d38457081e) (w 0x1abc12e8725151e 0x180c140863287a3 0x8b43a284f10306 0x7c42cd824d045e)) (q (w 0x7c14b80eb0492 0x2a3407f80fb0c7e 0x1c9414b85df07a2 0x166c35785bd04ba) (w 0x298a1e8ca8f0ef2 0x1abc1e884558296 0x12fe13d8a5487a3 0x1e743c283d10e1a))) (q (q (w 0x1e141e8870d04fa 0x18410e81aa87a3 0x1b2a278c6f302f6 0x13b453e878f0b2e) (w 0x1abe3b5875d0f2a 0x2904365c25d0559 0x7242fb843d0ed6 0xce426c4a41839a)) (q (w 0x86c51e879510fa 0x13f40e180810d1a 0x18427f81cd0dae 0x1abc51b887c8673) (w 0xd7c0e686d70386 0x13c41f783fd09fe 0x86c51e87948387 0x20419c868d0b5e)))) (q (q (q (w 0x1c9403084f10386 0x115408741c38de6 0x29043ce88a10386 0x28fc3c741c384ba) (w 0xc0444d81a90666 0x28dc2708795030a 0xd7c27e83390eba 0x1841fe84ff09f6)) (q (w 0x61447081a88673 0xce42b685af0f2a 0x1e74450806109e2 0x1bcc12e87251482) (w 0x70c087876b0b32 0x29043ce84551142 0x9242708a788387 0x14042fa828b04b2))) (q (q (w 0x3ac37984ff09fa 0x1e540c289848673 0x115c17e83390b5e 0xf443d087a90d26) (w 0x298a19cc0eb0de6 0x70c19c876b087e 0x9743928a410f3a 0x9843c283d10f42)) (q (w 0x1c3425f8a5a8387 0x1b2a0e1c1c30f0a 0x295c52c81cd0392 0x70c3bc826b0f3a) (w 0x70e3c283d10f42 0x332135c551098d 0xce60e187a108be 0x291a1e8c55f09c1))))) (q (q (q (q (w 0xd7c27e85010516 0xce41fe85b306c6 0x20f219cc1c30912 0x11560e1835f8282) (w 0xce40e1835f0de5 0x51424a433984be 0x3d43dd86c6897f 0x1c9427dc46109e3)) (q (w 0x223a19cc1c30672 0xbf4424468d8316 0x6143ca85b509c2 0x70c27f84fd02f6) (w 0x235a349c3390ef2 0x5ec0c287950b6a 0x70a365c4ff09fa 0x1b5e0e18141091e))) (q (q (w 0x28ea3c2c3d507e5 0x151c44647bb852a 0xfda2a3c16505aa 0x76c2a1484985ae) (w 0x1564264879490fb 0x103c12582fd062a 0x115c19c87790d96 0x1142264c5a10dae)) (q (w 0x12241b1835901b6 0x2a02365c1c307de 0xfa411a857b0b62 0x1de40e184ff0a02) (w 0x2a0a446c6d70672 0x23cc1fb878f059e 0x9341258045145e 0x1c343a282290482)))) (q (q (q (w 0xb543e742418b42 0x5dc3c788430f9f 0x7c120824502c2 0x164c228811b0b02) (w 0xd8c1f783590e1a 0x92a120c1c30912 0x105c114832114f2 0x1de427f85010af6)) (q (w 0x168436b84570672 0x251451788d88453 0x1e1427fc3f105ae 0x16842c0874507aa) (w 0xfbc1ac84510236 0xd660e1848906c6 0x6a42ad832d07e1 0x5840c289130496))) (q (q (w 0x16d412287a10f2a 0xd64114856d0b62 0x2234120863f007a 0x1d742d085810b26) (w 0x1de414a86cb0992 0x293a120c70d0672 0xab42af835988ce 0x72427e8501111a)) (q (w 0x1b5c22b81c3039a 0xf6c031894486c7 0xb5442188f30666 0x165c20b878f05fa) (w 0x1de43a2855f0aca 0x1c3436b84570672 0xce420887788f0b 0x1e3a3cac6d708ae))))))))) (q (q (q (q (q (q (q (q (w 0xf54122884302ee 0x16d435747a18af2 0x7c3c287a10f2a 0xa5436584c90eba) (w 0x1e741f783390ef2 0x1c3412e87250482 0x6a2357c11b0de6 0x1e3c03281670d26)) (q (w 0x1a4e38685970f0a 0x16043a284ff07e5 0x61454544ff8b42 0x156c1ea824b0452) (w 0x18fc01e869309fe 0x168408d83630d5e 0x1de414a84c90eba 0x1c3412e87250672))) (q (q (w 0x9043ce8a630de6 0x1c3412e87250de6 0x140414583588453 0x70c36b845709fa) (w 0x90619c87790b72 0x1152125c1471399 0x8ec13186f30482 0x140448142298452)) (q (w 0x115c19c877909fa 0x2a02120ca810dae 0x8a43b583e10f86 0x115c19c87790386) (w 0x902114c25f0dae 0x70c0e681c9055a 0x72611481c38dae 0x1de40e481010385)))) (q (q (q (w 0x32430141c38672 0x18d40b186368393 0x10c02481aa839b 0xe0c2a042298616) (w 0x11c5174241871a 0xf5c2cf87a90806 0x47c15d430b800e 0xd662fb88a88673)) (q (w 0x13e40dd82310ab9 0x7a40c741bb89ee 0x6a2118c1a9035a 0x167c50643638092) (w 0x6ac0dc818e871b 0x6e6118894702da 0x180430486290c4a 0x6a44a381aa88ab))) (q (q (w 0x128c2d789c08353 0xc1c23486ef0dee 0x1b943208643007a 0xbf437686f10dc2) (w 0x9743934307870e 0x13f6039865c8993 0x287227fc95b09b5 0x234a17fc2d705fe)) (q (w 0x6043f84501843a 0x940d64305860a 0x111434d463f8042 0x1572357c71d0d27) (w 0xa8a365c4f909ee 0x170c1a842a38b8a 0x17162a585e10712 0xb4417f8a2d1365))))) (q (q (q (q (w 0x1b5e06183d705aa 0x115601382d508a9 0x8c619683010461 0x1712379c2a11339) (w 0x6b2093c12706d2 0x25241078231142a 0x180430486330c52 0x1c3602380070c06)) (q (w 0x1aa20a9c63502a5 0x11143504725888a 0xa6431947458eae 0x28540d5475d851e) (w 0x18cc099809503de 0x1d7409c8271023a 0x115204ac0070c06 0x8c2099c301065a))) (q (q (w 0x3243008629047a 0x9e4137870c83df 0x19041a5823d0463 0x1c05880c903de) (w 0x244411841ef808e 0xf5c1f881ef02ca 0x24dc05880c90b02 0x1ea41eb859f0806)) (q (w 0x160409983f083df 0x2522099c00707ae 0x1c304809504e2 0xc2c00481bb04fe) (w 0x100c02380b1000e 0x1ea41eb859f0b02 0x2401383f08013 0x11c49b80b10266)))) (q (q (q (w 0xf5c2cf85810806 0x1752004c1ef0f52 0x266c00440958aaa 0xb4418182fe8013) (w 0x101c07981508267 0xf5c168813306a2 0x4ce238846b0186 0x3cc203804306c5)) (q (w 0x11ac1a881510377 0x7be16d83d708e2 0x8c61b4836d0a85 0x32412081330c86) (w 0x4ce1eb83f108d6 0x229a019c03303c5 0x160410e85010266 0x2400383d70b3e))) (q (q (w 0x1f0448881ee8267 0x167c0b280070b02 0xf5c2c0813307e2 0x18c19941338012) (w 0x61426541e38606 0x16a419681b883df 0x191431241b9880e 0x11419a81a905c2)) (q (w 0xe1c1c18407007e 0x114203423d8002 0x189418180630352 0x411e86350c86) (w 0x8f607e865c8353 0x287217fc4c90e1d 0xc2e23584710352 0x2c4312862d0371)))))) (q (q (q (q (q (w 0xc2c38a81a90c86 0x8c42358471004e 0x1c2cf8501043a 0x242c083d707e2) (w 0x23620d4c9370266 0xce44a241b981de 0x60c003821d0c7e 0x167c14a885b0372)) (q (w 0x14540bc4231926e 0xcb610e85428617 0x6a21a5c8150979 0x73a0d4c1330462) (w 0x70c41141cf8386 0xd8e0e188208463 0x42155c1c30555 0x70c00b40118386))) (q (q (w 0x6e0e1801a802f 0x250a22ac1c312ad 0x70c3ff44cb8386 0x18960e1873a8a2b) (w 0x28c2316c1c310a5 0x7640b641c38386 0x1916230800883b3 0x47608e811f0261)) (q (w 0x19c208fc5c111fd 0x97438e470d8022 0x6ac01f84068e2b 0x101c0f582288e77) (w 0x25c53780f3023a 0x19443f8864b0c06 0x2cc4a240978b3e 0x12ac25481bb0aba)))) (q (q (q (w 0x476003841b12d6 0x2524107806b0355 0x194431a87f10c26 0x101c1c38a39060a) (w 0x1ae00380050162 0x25241c3817f0e75 0x185c30d86310c0e 0x1ac00380cb128a)) (q (w 0x9cc16e8281023a 0xf5c49b884307e2 0x4cc004859f0b02 0x1ae14181a91232) (w 0x1fc2058c46b1471 0x1404035411d853e 0x6141c380b080d7 0x14077892f080e))) (q (q (w 0x16003859f07ae 0x1c238846b0ca1 0x11ac08e40b185b6 0x58c1c3822903d6) (w 0x6ec53784070492 0x192c30180f70306 0xb74002859f0162 0x210c1f882db000e)) (q (w 0x160d483d70b02 0x1ae035813305fd 0x3cc203821d0451 0x1abc060860314de) (w 0x210c1f986450b3e 0x11c4328864b05ba 0x16041eb83f105b6 0x1c004846b0352))))) (q (q (q (q (w 0x27f2058c06b04ba 0x9c404b40ef8752 0x52c34c80c104fe 0x220c28e80ef0936) (w 0x16cc2fb847108d6 0x2c438286f90e22 0x115c003813300d6 0x210c1f986450012)) (q (w 0xf5c1f882db05ba 0x2423981a90b02 0x25e00d865c80d7 0x140403580050011) (w 0x2607b8406800b 0x1ae00d80170e19 0x2c6008801b0c75 0x1be4077c27d0e4d))) (q (q (w 0x3de0a3869081e7 0xa0c30e81b90195 0x4762cf8351052a 0x12430382930491) (w 0x4ce06589450c2e 0x12a4261863902ad 0x6e4497855d0526 0x280420381330166)) (q (w 0x106c4b582810506 0x101a059c471023a 0x3d442d81b9150a 0x11c42358351052a) (w 0x2a442aa86c6823b 0x2cc3f341338b02 0x9c11d8003000a 0x9cc49b83d707e2)))) (q (q (q (w 0x12ea0abc5810b3e 0x165c27482450aee 0x1c7c38b86df02e2 0x55c16d82d10266) (w 0xb3c49b80bf000a 0x55e2c083d707e2 0x1bd20b8c4e513dd 0x55e002815704c2)) (q (w 0x25e0088017012d 0x2ca0bfc15701e5 0x9c001817f04fa 0x9cc1eb83f307e2) (w 0x3ca059c5810b3e 0x2ce0ab80b30266 0x3ce13782790c6d 0x2cc393869f0e1d))) (q (q (w 0xa0c34b40b382ae 0x55e12e80b28267 0x140ab827d0db9 0x1bd20abc0b304be) (w 0x91c0ab817f90b2 0x1b7a059c0050166 0x142cf83d7023a 0xb6c16e8261000e)) (q (w 0x55e2c083d707e2 0x8ec0d4c0050fcd 0xc1c00486408377 0x53c1e6849a8013) (w 0xdb42a182210cf2 0x115c372800906d2 0x1442004c5f7000e 0x147429e8541042e))))))) (q (q (q (q (q (q (w 0x1bbc33085af1106 0xcac18183010c06 0x1400387c70ba2 0x1a5c060800905a2) (w 0xf5c37b86eb088a 0x9c22b80050b3e 0x6ec1f983f104c2 0x16041eb846102ae)) (q (w 0x472004c25d0166 0x27d4203415785b6 0x31c34941bb81d6 0x241f986f90e3a) (w 0x118405983d70b02 0x8a622286ea83d7 0x1a7c1eb81570e0d 0xfc401380030b3e))) (q (q (w 0xf5c2c0800907e6 0x48433d415783d6 0x7ac090c137029e 0xa7e00484610e0a) (w 0x21427481bb13e1 0x1bfc168811c8377 0x167c36e829f0376 0xb3c05f8003000a)) (q (w 0x241f983f1004e 0x55c0f583d70b02 0x6a2004c1eb0d3e 0x1baa08ec009048e) (w 0x19ca0abc00504be 0x4dc0a5814f0e6a 0x97c11486968377 0x118449b811d018e)))) (q (q (q (w 0x2600480b3000a 0x19ba059c2d707e9 0x1c7208ec0cf01b2 0x3d43f3415782ae) (w 0x7ae00487a9000a 0x1c9a114c0090199 0x97c38e423d847a 0x55a180c6eb053f)) (q (w 0x14744fc41578452 0x1ea407a81568453 0x52c40641578012 0xc0e34b86e50cf2) (w 0xc160a5814f0ce5 0xc1e37a84450d2d 0x1c9a195c20f01e5 0xc1c12f80c70d26))) (q (q (w 0x3d4063827d000a 0x7ac0ab80090f52 0x2c600b80b08013 0x16041eb800907e5) (w 0x55e29185408013 0x7ae14982110575 0x28ca183c4730011 0x149c2ef436985ae)) (q (w 0x167c20281a886db 0x149c29f41a98012 0x1554096841e880b 0x28ac36b83690b8a) (w 0x54406183f105a2 0xfcc2cf8403008e 0x27c2096c3d70b02 0x33438e44078296))))) (q (q (q (q (w 0x1a6c0968717080e 0x24dc07580bf018e 0x1c18380090f52 0xc0a203c1a904be) (w 0x324304812d0656 0xfcc05f80c3018e 0x1b840d480090b02 0x167c201804701d6)) (q (w 0x1420387a907ae 0x544093412d860e 0xfc41f9848f091a 0x242c0812d0dd6) (w 0x100c02386e10352 0x101c3d483d70b3e 0x22023c307000a 0x2602381a90dc6))) (q (q (w 0x1437882610e15 0x8ac3fb40478012 0x167c2c083d70aba 0x1400484f709f2) (w 0x278426e4005808e 0x11e0a3884a8013 0xbda093c4610199 0x624263412d904a)) (q (w 0x142c52141478a46 0xc0e0a7867a8353 0xc1e21984430035 0x2822195c58707e1) (w 0x88433d43d78aa2 0x150c1c2853e880f 0xbde17b83628837 0x107e29785af1105)))) (q (q (q (w 0x1aa230c313002d 0x136a238c4310882 0xb3c4ca44738a3a 0x130e1cf833c8953) (w 0x73a239c2fd08e5 0x201a111c2250446 0xae42a145c5853a 0x184e29c87ca8c0f)) (q (w 0x26c21b4c2bf06d1 0x14941eb46178b1a 0xa8c2a585e10a4e 0x12d418584ba8547) (w 0x5cc0b8430b8b1e 0x5c32c417185da 0x1c2a1ebc01b0022 0xb9441444bb8c2e))) (q (q (w 0x11ce0bd84728bc3 0x182230bc60901e5 0x4b4185461b85ae 0x3ca096c00f02b2) (w 0x14c4448461d8422 0x19162908a648c83 0x6aa216c42d0231 0x1204073466180c6)) (q (w 0x1abe2da892a81cf 0x20da36bc59b0fad 0x16b40dc46e38afa 0x1c362d388ca8373) (w 0x2512161c2c30f7d 0x162c0b4473b800e 0x70e2d981c282d3 0x28523b5c5b512c9)))))) (q (q (q (q (q (w 0x1c5174779800e 0x7be2d581ee8f0b 0x211a0a3c5ab028d 0xafc321478f8b0e) (w 0x190e2d3854e857f 0x6a2346c5ad0d19 0x13cc53541a989e6 0x191627a86448f2b)) (q (w 0x12c20f6c18903d9 0x166c50744b18b12 0x1e864888a088f3b 0x22220f6c5ab03d9) (w 0x19450e47a985aa 0x15cc12d47bf8766 0x76c29f47c18ace 0xf1c1e0801083b7))) (q (q (w 0xcc43df83328f8f 0x14b6334852c8f7f 0x1a6a334c075021d 0x11cc2a540c7818e) (w 0x11ce22f88270c86 0x1c323ebc3190591 0x1040c747ff81d6 0xa6e105829a831f)) (q (w 0xb0230ec61d0575 0x204a160c4310882 0x942409c4a309c6 0x1a8a0b9c4a302e6) (w 0x208621e8251888a 0x208e138827f0c6d 0x8de155823704b5 0x8fa414c3b71341)))) (q (q (q (w 0xd9c3f8423f8b16 0x117c3d684728b17 0x20de17e833288e7 0xb1a423c21b0359) (w 0xbbc1b280170036 0x111c035484b85e6 0xbc0524853886a 0x4dc3f4402f806a)) (q (w 0x216613d86a68fd3 0x88610e82210cf1 0x9ec444c44b0d4d 0x13841d2805e911b) (w 0x101c528405f863e 0x223e21e8704880f 0x1a6a448c27b0039 0x9ec359489b84f6))) (q (q (w 0xdbc1cb80169143 0x22a613d882086df 0x2352443c503110d 0x70415648cb8456) (w 0x111c50d48d5837e 0xd9416548d7886a 0x107e23f841e91c3 0x3d4363855b0b51)) (q (w 0x23fe1d884948b53 0x208c149820b0575 0x24be03388469257 0x15fc48e81a31115) (w 0x222e09d86988347 0x22323bcc0410ef1 0x147c50f488d824e 0x19416c881c926f))))) (q (q (q (q (w 0x250e1d789a085b3 0x13b2230c4610679 0x58425e84b90946 0x150c0d682cf0a06) (w 0xca410f8067116a 0x2516069865e916b 0x249c40b890b1045 0x18d40f588229217)) (q (w 0x251e0d087e6924f 0xba404284e90689 0x256e020860292af 0x259627984f50a79) (w 0x249a079c63501e5 0x1f5c1a049959146 0x5cc042831d05d2 0x5a0b9c81302b2))) (q (q (w 0xd041c98327088e 0xba40428957086a 0x1f5e00882ca864f 0x2236093888d0e09) (w 0x1ee24cdc27b0d55 0x1c123dcc56d0aee 0xa7e14f81270d3e 0x8744cec1390c79)) (q (w 0x1c5444481270dd6 0xa7a38ac127111a 0x10f438a8261024e 0xcb425581ac853f) (w 0x1c561db821d103a 0x1b7a151c8030545 0x18ba401c6f7052e 0x6360c6862904de)))) (q (q (q (w 0xe7429a462984f2 0x1f0420b820109aa 0x16cc2f785f10ae2 0x18be16a89668b67) (w 0x1032444c1010fa9 0x139c26e488d88fa 0xedc4b249b1862a 0x12c616a84b092cb)) (q (w 0x1fda4d9c3e10819 0xb5449e47f78a02 0x1594206493d8afe 0x27860be8a769383) (w 0x14fa4f7c10104b5 0x15a41b149f58a0a 0x17dc33a45698abe 0x5740af857a8ceb))) (q (q (w 0x226616a88989403 0x282638080050e05 0xa7c506c0050cb5 0x11ec187840c942b) (w 0xbf428e88aa943b 0x263e23d898e943f 0x1382515c5b91241 0x16d42068a2d8aea)) (q (w 0x28c62d88882945f 0x28ce1c980170649 0x27024e2c47b1389 0x16c444649c18abe) (w 0x16042c18700911b 0x2562a48094946f 0x103c2098429090d 0x21bc21084ca8853)))))))) (q (q (q (q (q (q (q (w 0xc6c36045499012 0xe8c04e4a398a5e 0x16c423e8358813b 0x19ec04086fe86b3) (w 0x16ec0ef84109477 0x2f20efc5670ae2 0x2f61f482390206 0x159e2b685790819)) (q (w 0x28fe16482cb0819 0x1c6c520c0050e31 0x22d61dd88b49487 0x291e31c86650a21) (w 0x1d92169c2d30fe1 0x1372527c005053e 0x16d418a815b02be 0x12040354a558d9a))) (q (q (w 0xa7c5044a578906 0x10cc1b24a598e06 0x57c0ad88ac94b7 0xf842c88a00915b) (w 0x13740e285f294c7 0x285433385b509b2 0x5400c800f0db2 0x1a522f9c15b02be)) (q (w 0x9ec3678a65888a 0x98410486711432 0x56c0ac807f036e 0x3c00c89f90cee) (w 0x17dc24d4a6b802a 0xea409b86cf08fa 0x8744fe82bb1432 0x28543338a6b0c76)))) (q (q (q (w 0x29ae00a8019001e 0x215410b82d1148d 0xedc50c853d0662 0x19ac3678293051a) (w 0x29ac14589ef06b2 0x17cc2e48a630d92 0x137426c82fd0a3a 0x1b6450a86670b6a)) (q (w 0x1b540af815b02ba 0x6400a800f0cb2 0xa4e14a866a851b 0x642f9c28b13de) (w 0x16d400a800f02ba 0x110c52d4a6b82b6 0x296c141801c94b7 0x29be00a800f0032))) (q (q (w 0x57c2da84dd0636 0x12a43684a7782b6 0xedc317853d0662 0xbf453b86cf02b2) (w 0x136428e86c909ba 0x12a60ad815f0b6a 0x2724217884b05f1 0x1aec16288710b32)) (q (w 0x3ac335824d0456 0x6423e886f0b8e 0xf841f78015001e 0x8244bf86b694ef) (w 0xedc50c89fd066a 0x19aa4bfc15b02b2 0x11f453b85c70b42 0x3c32c897f0d9e))))) (q (q (q (q (w 0x1f9432f8019002a 0xc6c28e8a6b0952 0x16d426e84d905fa 0x3c32c815f02b6) (w 0x1b4c1468019002a 0x56c00a8008851b 0x2924335400982be 0x242d785b70db6)) (q (w 0x3c369828d0d9a 0x912004c019002a 0x1aec3ed828d8b32 0x5640ae827d0506) (w 0x5400c800f0cb6 0x1b0c0ea8a7e8953 0x12a436c497f8daa 0x1b34535ca15000a))) (q (q (w 0x6400a800f0d9b 0x164422382cc94ef 0x196c1f084a90db2 0xb3600a8019001e) (w 0x17ca531c5c914c5 0x16d42f9c15b02ba 0x540078a770da6 0x221c1984a798032)) (q (w 0x18ec10e83b70a86 0x3c00c84e50b1e 0x221e0af8159002a 0x221c32a82d51099) (w 0x1b6400a800f0032 0x1b3c52d869494f7 0x2a0e3d98a818506 0x198c0ea858b06c9)))) (q (q (q (w 0x74528843104e2 0x6423a846d088a 0x1b543618015001e 0x314059458b8636) (w 0x166c09c890b0c12 0x1140768a650b02 0x162c3d686430b96 0x2a0c36c8a7b0d9e)) (q (w 0x176415889ef0cd6 0x72c0e2815b02ba 0xc6c16682fd0d86 0x29dc36985b5115a) (w 0x5400786590012 0x28c2059ca790032 0x28d436740c588fa 0x33452d86ce8b17))) (q (q (w 0x1b3a485c8ad0636 0xa0c36c80c5091e 0x64485801d0272 0x13ba485c015001e) (w 0x1b3c156825f110e 0x7142e480c50bea 0x16d445682fd0396 0x6400a800f0cb2)) (q (w 0x125435a897e910f 0x117423282730576 0x221c36c8a810282 0x2cc32f890b08ae) (w 0x22b418d82cd14f2 0x3c3698a770b6a 0x2ce0048019002a 0x19aa166c52f14dd)))))) (q (q (q (q (q (w 0x1f94145829713de 0x54007815d0032 0x1394368488782b6 0x27f429e86b70a0a) (w 0x197c16686cf076e 0x540078019110e 0x27aa166c4cd0a3a 0xa5c3ce488788ae)) (q (w 0x103c33580eb1217 0x3c00c888711b6 0x244c486db002a 0x221e00a80b30a3a) (w 0x162e22b847d0b15 0x10c424d837106c9 0x3ca4bfc5f7029e 0x1b543618a351512))) (q (q (w 0x139432a85070422 0x984338853d0da6 0xedc4fe86b71432 0x253c00c800f002a) (w 0x1adc272865505aa 0x25fc36783b713fa 0x16044fc86770b16 0x221c2978a630d92)) (q (w 0x3c32c82cd0db2 0x133400a851d0032 0x1b3436980090166 0x2600a800f0032) (w 0x18ec059c21d13e9 0x6427184e70caa 0x12a2079c015001e 0x1b4c0798a55000a)))) (q (q (q (w 0x17cc33340f38012 0xb3600a8019001e 0x50415683590d9d 0x72c0e282470576) (w 0x640078a150cce 0x17a420744cd802a 0x133433589ef0202 0xb34333815b02ba)) (q (w 0x540078019142a 0x404507866a899b 0x166c1d0840f01d6 0xb3426686db0a6e) (w 0xc544d8863b043a 0x1b6450a86670b6a 0x57c0ad851d01e6 0x540078019038a))) (q (q (w 0x22b2079c0090da6 0x5453544cd862a 0x1b322c5c00f0032 0x1b4c00480f3099a) (w 0x2600a800f0032 0x12a436c844b1121 0x5400c800f0cb6 0x1aec162828c81e7)) (q (w 0x5640ae865b01e6 0x3ce00a800f0032 0x1aec0ac815d0489 0xf5445380f282b3) (w 0x199c2d885c91402 0x6400e82830db2 0x190a146c015001e 0x61414b89131272))))) (q (q (q (q (w 0xb14146865e858b 0x19ac3338009020e 0x2fc00c8015001e 0x1ada146c6bb01b6) (w 0xa3635d828d04c2 0x742c982830db1 0x3c35d80db051a 0x25c2146c019002a)) (q (w 0x22fc17e8413059a 0x1954130863b030a 0x5642af85650b2e 0x64333866b051a) (w 0x1aec2c58015001e 0x56635d825d0012 0xc3c20784830561 0x19d2146c1cb038a))) (q (q (w 0xd7c36782c588fa 0xac436c828b0982 0x97c31d81cb038a 0x404146800904fa) (w 0x5740ad85b913de 0x5400c800f0cce 0x1204241836482b7 0x57c276812c82bb)) (q (w 0x20c4368827d0db2 0x97c31d815b0cb2 0x3c00c80090982 0x8ec07983ef002a) (w 0x1b642268694825b 0x56e0ac827d04f6 0x5742d887c506c9 0x7164f8826282bf)))) (q (q (q (w 0x233c45182b90a81 0x1fc436a86c30a3e 0x18e43618297119a 0x1b3c4c0826f04f2) (w 0x1b6413d8695088a 0x8ac004859d04fa 0x162c36a812d0cd6 0x56400a800f0032)) (q (w 0x72606181c88397 0x1f0c1ea828d87e6 0x26ac41680eb0316 0x57416685810b3a) (w 0xdfc0e5865f0b62 0x3cc4c086330d86 0x4b4335822b0012 0x56c13786d504f2))) (q (q (w 0x640ac858b0cce 0x1282079c015001e 0x57c36d81cb0a52 0x19ac14a89ab01d6) (w 0x9ec34a84450d9e 0x564096827d0db2 0x162c333815b0012 0x3cc00a800f0032)) (q (w 0x3e1ed83f28013 0x125200ac2850039 0x27ba00cc48d0256 0xa8449f401d8b72) (w 0xb4428587aa81e7 0x131c18484c48257 0x56634085d4825b 0x18ea0adc47d10dd))))))) (q (q (q (q (q (q (w 0x1ef4338893704c2 0x25bc2da80eb0cda 0x236c51f840f0cd6 0x5762ec80090592) (w 0x3ac08085cb0cd5 0x1714336415f88ae 0x115c0af84130b6a 0x2416582c902ba)) (q (w 0x57e23e8a3e82bb 0x240ae865f0b62 0x5740a08a1a82bb 0x241aa835b06c2) (w 0x19ac14b865e82bb 0x197a0e5c5b90b62 0x286a150c15d053a 0x72c150814102be))) (q (q (w 0xd541ad836102ba 0x240af415d8012 0x16842f1415f8b62 0x2344232866b0fe2) (w 0x105c07581011146 0xaf4329899708ae 0x16c400482cb0592 0x57415d8211042e)) (q (w 0xd541ad815f1436 0xcf20e5c00906c2 0xf5c041840d13e6 0xb2c16482c70396) (w 0x18ec43486770b62 0x286c0ae82bb043a 0xd841aa835b02be 0xb2449040838012)))) (q (q (q (w 0x16c414980090596 0x24ec3ce40838106 0x197a0aec51f100e 0x40433580830b96) (w 0xb2c164841301d6 0x19b20afc4570012 0x115c0af85b5100e 0x103a0afc0830cbe)) (q (w 0x21ec2aa824d01d6 0x166c0af80090592 0x19ac33680830cbe 0x57c51f85b90b6a) (w 0x20c32f829d0012 0x57e2ca83fa8107 0x4b20e5c5bd10bd 0xa4e328812d8c96))) (q (q (w 0xa862c8827d0cb9 0x252c50a80dd08a5 0xd541ad83610106 0x5432e42b18012) (w 0xfec158843d087e 0x2415082cb058e 0xa86506894a802b 0xd541b08083002a)) (q (w 0xa8200ac00906b6 0x21c432d42a18106 0x252c16582c7000a 0xd541ad83610106) (w 0x5600a86710012 0x782158c51b0979 0x116424641dd83ba 0xaf623b89ce83c3))))) (q (q (q (q (w 0xb1e19d89e706c5 0xdcc0bc802d067d 0xb61b184b503ca 0x79612085250dad) (w 0xfc2166c0e107f5 0x69a184c5890f9e 0x2534394433f843a 0x1fac18e87d90cbe)) (q (w 0xdc05f83e102c2 0x1e8a1aac76f136a 0x15243598447050a 0x253432f80b501aa) (w 0x1b6c3ec87290b72 0x228206ac0bf07c2 0xd863b787eb01ba 0x1e8c21f82830d65))) (q (q (w 0x1fc21b2c76f087a 0x9fc22e82bb03da 0x1e64359829504e2 0x171c33f81490e52) (w 0xee41d884570d22 0x4dc24a848f0706 0x1d3c3cf86db021e 0xf841fd80390b4a)) (q (w 0xd541b087610b2a 0x7b61b287890ede 0xf841fd82cf1039 0xd541b087610b2a) (w 0x1841b287890ede 0xe6c42541ed83da 0xf8433f84130842 0xe8420743558b6a)))) (q (q (q (w 0x10dc0084365873a 0x262c09243a18892 0x16d418d887e8773 0x11663fe879887af) (w 0x105431644a18faa 0x166413e87108953 0x2542263c43d0f46 0x10bc26389c90952)) (q (w 0x1282254c03907c2 0x1e4c2bf83e102c2 0x121c20844a1859e 0xbe42af835306ae) (w 0xf8425484a112a2 0xbe601c85a50072 0x25121abc57f08b1 0xf842da84130642))) (q (q (w 0x5841ab82f90072 0x1dbc0f682cf0f26 0x1e8a17cc0390b4a 0xfec2c8835791ea) (w 0xf840b0803708b3 0x15fc4ff87a2890f 0x116406a87ea8943 0x1e4c1f08161090e)) (q (w 0x3563b781ed05f2 0x112c1db84bf0d65 0x1e64250843d0f12 0x1694209448782c2) (w 0x10d422388ef0636 0xdc1ab85b507c2 0x121c1f0816107f6 0x116405f8878806f)))))) (q (q (q (q (q (w 0x164438887a30a0a 0xf840b080370b32 0x1e4c06a87610afe 0xde3b781ed05f2) (w 0x2e605a80b90249 0x1e8a06ac4270231 0xdc3be829f0506 0x49c3c441198ede)) (q (w 0x464359877d087e 0x43a01bc76f006e 0x46603081a5069e 0xb320d2c4770f89) (w 0x112c3d141ed85d6 0xb3613e827b0d66 0x273217cc5510ba5 0x1ad424a434f827a))) (q (q (w 0x116607d841286af 0x11de1a9835d08a5 0x121e265830f0021 0x10841ca837100d5) (w 0xf2c1e2806a8943 0x131e06c810e8953 0x19c2103c207013d 0x20aa265c0ff01f6)) (q (w 0x130e03e83c30986 0xa4e45183810525 0x19ea096c12d0c65 0xa5c403438192ea) (w 0x4140818670899b 0x1526221806a8a53 0x5360a68433138a 0x24722c5c2fd0f95)))) (q (q (q (w 0x15fc28488bd03a6 0x142650382ca83a7 0xbf418a84df0e11 0x174e11689e08b4b) (w 0x1aa2f1c0290c11 0x10ac2bd45f38876 0x2d605a80b70822 0x10941aa80bb0af5)) (q (w 0x16541f080b507f6 0x3600684a30b6a 0xc9205aca570f85 0x81a05bc83313f6) (w 0x101c34c4207874a 0x28c422283c50e22 0xd561cb8a590942 0xea4203c1410929))) (q (q (w 0xd561aa842b8e0a 0x10e434c83a9097d 0x11c4382837100d6 0x16e4452435586aa) (w 0x1ac21987388c5b 0xf04505806a8ca7 0x19664d087048cab 0xdc41d4806b0782)) (q (w 0x196e25085e50e06 0x1c0c32d842f0cb1 0x196625083a90bca 0xc5422784230819) (w 0x1438185b50caa 0xdc425086590e02 0xdc4329465986aa 0x22d2329c3550e1e))))) (q (q (q (q (w 0x12ac38384a307a2 0x6b444b854302f6 0x1b7410f80670356 0x84c10c82d287a3) (w 0x150c2a885bf0b82 0x1c0a109c50510be 0x1b042da87111126 0x64427286f909ae)) (q (w 0x1bec10987070946 0xe5c1bf83a90e16 0xf441e2867b0726 0xe5c1c983c50cf6) (w 0xd5438783a90ca6 0x26820c8c6590dfe 0x64438282138752 0xb4e2da89b28433))) (q (q (w 0xd7422782190e06 0x12840c883cf12c6 0x64632c835506e2 0x866153872d0fc9) (w 0xa9c3f243d18e22 0x1be441983d08957 0x10cc39e43d18c5a 0x1aec243842b0ca7)) (q (w 0x10ae1aa870f06e2 0xf04035842307a1 0x644250842b06e2 0x1aa1e8c3550e1e) (w 0x1c4433d88330786 0x1c1424a87b3027e 0x103c08086f907a2 0xdc425083a90856)))) (q (q (q (w 0x1c3a1e8c3550e1e 0x1eba211c3550ca6 0x1cb44fc442b8f6a 0xe5c33d842b0e22) (w 0x108c03584a91466 0x1bfc1b884a10932 0x1be2211c19107a2 0x1c442dc89e9052e)) (q (w 0x113c1f087af081a 0x108c1e7896306ba 0x1c241e883710942 0x6461aa870f0322) (w 0xf460c882130e05 0xf44382843f0e71 0x1438083550e1e 0x10aa0c8c1910e06))) (q (q (w 0x25621aac3970726 0x127c1c843d1852e 0x108e1db84be8723 0x168438488890df1) (w 0x201c384442b8b3a 0x132c3ea444f854e 0xafe01382be8943 0x12fe28e86af0e59)) (q (w 0xfca329c9790e21 0xa4c2ab83f1057e 0x5c400a42939146 0x16405d82570f72) (w 0x1ac1f380e70af6 0x138c26e852f0bc2 0x163c18a86af0946 0x2ee2e48a590b62)))))))))) (q (q (w 0xaec145883f0be9 0x17242d884950a76 0x12fc38880c50e0a 0x1c140a08a590a3a) (w 0x147425f8711018a 0x23ac42940e794b2 0xa4a0b8ca5907c2 0x1a640a28495075e)) (w 0x1c2c37d84190872 0x129c1948a5907fa 0x5c451b870101ce 0x95e05d87090b3a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,712789),(3,67),(4,163),(6,69823915677937124003561619),(7,63777378828307),(8,119860593524869),(10,9798992004),(11,119860593524871),(12,6510215231),(13,119860593524883),(14,968378385771675814),(22,343045172016263484002110704092897055408293),(23,7674732831760427630725),(25,98967322140813),(27,139649050722388),(35,6510157841),(39,9076843046387410083975),(42,13825794191),(47,609136323133350497794323972231),(53,981897982156111924),(65,118207298977924),(68,609136020754357694537387278470),(74,8389492787),(75,1135026966690889852),(78,122607224619151),(88,981897982156013608),(89,68726859538473),(90,77076954046252389009375284),(91,631423777459952433327421112520),(92,720662262176702604),(93,77078356093391328414957620),(94,968374535534575763),(98,1148557009174143191),(99,6715317451105015078933),(102,794718),(106,12483518610),(107,7859209291242790887558),(115,9335083936124700057652),(119,138550679355445),(121,572022031244550199),(123,1143993478645817377),(136,8523218961),(138,8080475631340185878675),(140,396185547180326756112685899785),(142,1008892638194090080),(143,37783285817029995511898167),(144,1013408883009839156),(145,7674566192526900969608),(147,794711),(149,563013730800607305),(150,160631556221815460604990867189361375821868),(153,92369446740008),(161,53331682893841),(163,56631425949743),(166,77379554458542322947858484),(168,15089819494550180372486),(169,262474119626695511910847709250),(170,218259904036963),(171,56630217932847),(172,604183958513249628683049582708),(173,9408947486809692741782),(174,7932991734247227637815),(175,1031441426750668948),(180,454892702778163205),(181,262460819671553603842240454660),(182,10773348927599370608644),(184,9408979005409074774068),(185,8560329707623531749545),(188,810742502202318980),(191,138546787041320),(198,262474117892462852910581342214),(199,10847144912193109417993),(200,14027227188),(204,819750800968704134),(205,1035927981531660455),(206,1035923583082487942),(207,126456656355462),(209,4058770141607484596265),(210,1108009218089869462),(212,37782953658532082238308398),(220,47832917008403),(221,123705863159836),(222,7932955736241568268438),(225,77078245444448234050519202),(226,7416410871730206326932),(227,17047216310),(228,14647097636781151133702),(229,8523849829),(230,17614319690372888063741565640026431525),(231,102266259734690),(233,69825901404205),(236,10773389486384832880644),(237,7382368301),(238,9003042556542897758381),(239,1130521714037350462),(240,53332421566544),(241,391853304319385607),(242,69827377618992),(245,3691372576),(246,1098995421161267333),(247,495452588557656105),(249,531454995955310607),(258,131407076245695),(259,16040190086),(263,385041),(265,14026547287),(268,8486312991666697855028),(272,11275468849),(273,837766848812695697),(275,97318457409577),(276,16039616529),(280,76170886956420413016080517),(283,631423775873356776761120276630),(286,9297839136966555172918),(287,454892702778335252),(288,6375989296),(292,34088551759894),(293,53330475032593),(296,1139534415010627612),(299,631425893043229750084221280308),(300,105014636109975),(309,554007632735428646),(324,37480611379034499618013212),(326,119990167624228098938413062),(328,69826908110907),(329,88308680034539762510948477140125780003478923832213536),(333,69822142816288),(335,16980287575),(336,65894279516338226094719108),(337,2576158208575793427069293438681124),(341,1148522920622260386),(343,1004367593928802374),(344,623995532724454862366916837540),(345,454910296508121096),(350,9076811514592211124359),(352,1139534415011627092),(353,32039670540121858879045636),(354,9408979014756534509774),(355,623995532835148849703019921604),(356,896305396087570564),(357,950348591616016516),(358,139652271947829),(361,1040453574143418566),(364,454916893577650181),(367,14315051745353585434628),(368,11953940561512800755716),(378,1026937276964864197),(379,5111771404985539376773186914418820),(380,563017581171875908),(381,70126110207823587592184006),(383,138546787041332),(384,123151745204264),(385,1013408883009814544),(386,123705862881296),(387,123708883837075),(388,454910296508104740),(389,626467786025566774630070681732),(390,12027736550504854511622),(392,9408884439714182586569),(398,125908377215123),(401,963883583378350214),(402,1035941177416278150),(403,626467786062473783474191409321),(405,68725181661252),(406,7248412713),(412,34088081924117),(415,2751774756),(420,8449545644995674964101),(421,604186074244249544302201741350),(423,4161085457),(424,15053020595190753755202),(426,9445881505704490705103),(427,563003285440143392),(428,1148557008301646014),(429,932334193106534532),(431,6510067753),(432,139647976980564),(433,76171329691790631067287748),(434,131406069620886),(436,262470492295739760873408970758),(438,572024230804701231),(439,1076480171736342663),(448,61964864738179067635204112),(453,69824827482185),(454,69826371084375),(455,7933005284632488460420),(456,68726389776452),(460,1144037465621381325),(464,117111814070405),(476,65893320078454972151398540),(488,69827176546359),(491,1040455223410835663),(502,981902380739747986),(507,5704810516),(512,572013783363805225),(514,69826236514351),(515,794704),(517,67708074096648892068585638),(519,122060220711062),(522,1013428127551529110),(525,7248404528),(527,1148557008704381135),(529,6510157853),(532,76775866352537745550262422),(533,7933045818129854160948),(534,122608030015634),(551,8486312991664617480244),(554,604183655986723406334272274580),(556,1108003719927611539),(557,122408425186410819356295234),(560,65894131933376791251583111),(568,1139534414608760884),(569,70126220505421030774784055),(571,138553499181212),(579,8043748802220925706402),(592,69823399128562964693549108),(594,15436906723),(596,8302016732799110881332),(597,69827377872951),(599,63778453209133),(600,454917444139032612),(604,1062977070777794724),(605,445695290734148685590870769719),(609,7637857377803532640389),(611,720662262109503621),(612,138550612820022),(613,968372886065676340),(614,69825901346871),(621,1071984270166769830),(623,69825901404230),(632,6308945975),(637,6510272567),(638,9298064316948259307644),(639,70126220825214540153864254),(640,876585),(644,67103316038912205919428740),(647,53331616145440),(648,13429788191944442740780),(650,1031448024156020871),(652,15906668716),(653,138554371571884),(660,7932924209393097015348),(662,311994441502579288907440308268),(665,139654017630414),(666,131407076245678),(667,139654017433774),(675,3726625148993387438100),(676,8302016731149843537972),(677,69826371108926),(679,4686004471159463534630),(691,122060220711091),(692,9298271529816292950212),(709,896281204415586405),(722,64987179291719239797088308),(724,56630687899703),(729,77380661294731186580938902),(738,8523669598),(739,122060220833975),(741,69825297047574),(745,2150098842696874520912291057254404),(750,572024230805078095),(753,14942173484365392265222),(754,1040453574143418569),(760,1153061708313116862),(761,8302016734999879254068),(766,1751936540138848260),(767,1148555905367113890),(768,1769950938648330244),(769,1787965337157812228),(770,8412616116498780954676),(771,7248412705),(772,1823994134176776196),(773,1842008532686258180),(774,522476937181552708),(777,4353922550386465054790),(778,307042076661112988414421516332),(779,32038969428721473016610820),(780,3252501),(781,122406875511274444941312006),(782,1819512527735136288),(783,3318043),(784,3219749),(785,1319612968828518444),(786,1013429776953188487),(787,144296507045528895288662382666277475098656),(788,32040297594294781580992518),(789,3252519),(790,122060220809399),(791,68726255427657),(792,14352044320389790793794),(793,1783483730447679532),(794,14942340130748496445506),(795,1819512527466643500),(796,1842030525603495980),(797,756685010740740136),(798,3691380768),(799,26391030702085),(800,9408884439714383716527),(801,572008833883758630),(802,33551491928950896100589612),(805,3252551),(807,59380406591556),(808,14610298737421724516418),(809,1144013267908591645),(810,571996308160240326075376631860),(814,1134987379439861884),(816,328789163828887559),(817,69822679752751),(820,720658413684662405),(821,819735405523927094),(823,1008886589873487968),(824,810728206269186100),(831,8523395679379461947524),(838,56630687752199),(841,1139534412997115932),(846,68726255394893),(847,5838921781),(855,1071983720276877513),(858,68725181653069),(860,5172633490890096238072543470485671),(862,77078319285472674971369662),(863,138548934516764),(864,9408911461862038323398),(866,16912711733),(867,5838921778),(869,531488534885449778),(875,69827377872990),(881,8523849836),(889,572022030170808375),(894,1040449725718405270),(902,69822679785494),(905,75566866777478066511241399),(906,454916893577650184),(914,1139536065150615580),(917,252559716987521837668862312452),(918,1035926878865449012),(920,17047142463),(922,4161011729),(925,1918587496001439842308),(926,12080873597),(927,423386197889835030),(928,16913301621),(929,1040449725517054102),(930,1139520663330553884),(931,109963377180735),(932,15302295669),(934,824257697989820468),(936,68726725320740),(942,217710416355372),(949,70126220933327874010955926),(956,2656506796896321347588),(962,1918587497101152796676),(967,563017029335531597),(970,32946955232168386186657838),(976,2353009607533532761802151983169572),(978,572025880072405054),(979,69827377741879),(980,454910297112125460),(982,69825297276990),(983,1148536116574019782),(984,4353895510643671613462),(985,69827377766455),(987,67624126308374),(989,531481384569970729),(990,531458844581601302),(991,17614096554155175573891340048665821190),(992,1130507972356915350),(993,1148539965200285846),(994,1108007568822427798),(995,1013429776953188485),(996,959382182841196677),(997,531485236082286662),(998,64987179143083960426365063),(1000,73753182891143743537709225),(1001,74357498236005668642955430),(1002,1040449725517078678),(1003,65894242622850079749456006),(1004,30240126828564),(1005,81919253839900),(1006,572025880072536126),(1007,6510329936),(1008,69827176415287),(1009,9408852905719019782279),(1010,69827377872958),(1011,3624304680),(1012,12819111984),(1014,69827176415294),(1015,69825901232176),(1016,262470492037476332793191841836),(1017,1108003719121911891),(1018,1044947826982305928),(1019,876598),(1020,8781695141206178586793),(1021,9445881521099733065791),(1023,83021651173429),(1024,1013396237888684168),(1025,1144014372185038888),(1026,522464290582978580),(1027,69825901346878),(1028,1108003719121903763),(1029,9076897086833690296498),(1030,905311496099233937),(1031,9003042549397011464325),(1032,69822679760934),(1033,1040457422299799716),(1034,90712930852902),(1035,8523218976),(1036,8523620400),(1037,9445881522749001547998),(1038,53331213451272),(1039,2150190453584585897409895756611588),(1040,139103321096220),(1041,222108462727197),(1042,9335097462319832735908),(1043,572010484829143110),(1044,6510272585),(1045,936835043887792261),(1046,531458844581601318),(1047,69822679785510),(1048,3800484189480675614761),(1049,140202431144134),(1050,454892702644117542),(1051,109406306467848),(1052,53332622778385),(1053,1026920778988101686),(1054,4161085472),(1055,14966071328),(1056,6510329873),(1057,55531042127945),(1058,8412616117598292582454),(1059,22542404427784),(1060,46734143291397),(1061,1031444175731146949),(1062,53331213467716),(1063,4353927053983474966566),(1064,9408965512754617892927),(1066,454910296977907782),(1067,887272903971323924),(1068,123155772080181),(1069,5838921766),(1070,531472589483565078),(1071,8389607525),(1072,1148536116573552735),(1073,75566940623001156706558099),(1074,554659404659050865896937603208),(1075,7674566190327676371077),(1076,6510067729),(1077,64874877460518),(1078,6510329885),(1080,117112082825397),(1081,9003056068993060470893),(1082,1098996520874180756),(1083,8523849815),(1085,69827176489022),(1086,5369102381),(1088,1108009218089869510),(1089,9408979023553500029150),(1090,118210789040275),(1092,1040449725517078711),(1093,810733701343641633),(1094,1148541614467727558),(1095,1139527815793475636),(1097,69827377684535),(1098,572022030774878270),(1099,40136737955848),(1100,454910296507883537),(1101,100066027552821),(1102,69827377741886),(1103,69827377684542),(1105,6510190624),(1107,5704925204),(1108,139103321096245),(1109,609138439011874827515152629926),(1111,118211795779765),(1112,1148541614467629206),(1113,8781690636508180562086),(1114,9003042524648805048337),(1115,59378527240209),(1116,8560329696077853819015),(1117,1148541614467727510),(1119,56631627399206),(1120,100066028134454),(1121,138550680191030),(1122,126454307201126),(1123,138553901416550),(1124,8523620384),(1125,4353895502397200211990),(1127,15053020599039849799746),(1128,6510305312),(1129,876592),(1130,12819284141),(1131,1139533865322922080),(1132,531458844581347347),(1133,122060220711095),(1134,69825498669088),(1135,9445881522747390746814),(1136,65894242622850078675615876),(1137,73752924623204367514050724),(1138,64875145912358),(1139,7674777890300112208007),(1140,7933032307332180639879),(1141,1148536116574019785),(1142,77078356151936474907336882),(1144,62871559003799854209179781),(1145,55531042054164),(1146,8389435428),(1147,53331683303456),(1148,123314344747334449425301536),(1149,60480052568134),(1150,8389558379),(1151,53331481927712),(1152,30239724142614),(1153,9408965508355497582782),(1154,531481387455602729),(1155,572024230804594735),(1156,16040902799),(1157,69826370789398),(1158,35667591706096718148059156),(1159,1040453574143393993),(1160,63778855886884),(1161,572013782222954537),(1162,127008023060627),(1163,954862087519248519),(1164,68726255427661),(1165,531481387656929312),(1167,59380540940324),(1169,860252403705200678),(1170,522476937315917892),(1171,262470492037476332792990400541),(1172,8523595835),(1173,14905446623357140467741),(1174,108312969494662),(1175,40134926172177),(1176,1148541614467629239),(1177,69827377766462),(1178,91812442480648),(1180,118207567093831),(1182,58830650777673),(1184,623995532539951397781544075412),(1185,6510272591),(1187,11341840436),(1188,1819512527466668073),(1190,968389382095954055),(1191,63777782014020),(1192,73752887671172173986431108),(1193,1144052852139499615),(1194,139652338819167),(1195,1031441426616492201),(1196,572024230267830327),(1197,14647012053542475210756),(1198,463924642386993193),(1199,68726255386672),(1200,77078245480477032680317118),(1202,7181443145),(1203,68726255427652),(1204,968391031363379333),(1205,68727262249051),(1206,1044949476249747589),(1207,17047142519),(1208,83017289097254),(1209,8191322751502737924134),(1210,923348437818286213),(1211,999917328266616967),(1213,436892599463739424),(1214,125354795573348),(1216,56628540227631),(1217,722992045518114597826852093956),(1218,3691298838),(1219,1076486768202145926),(1222,6510272544),(1223,9445746393866841956512),(1224,4990042279903893563866238705385620),(1225,609136020865038158979241525385),(1226,262472608100391523362330116125),(1227,53332622778400),(1228,7785431311700773118084),(1229,126454307012661),(1230,3691380765),(1231,69825498521632),(1232,6510272592),(1233,756691059061342248),(1234,53332153073696),(1235,1108003720128938134),(1236,8301940153461960220805),(1237,34088551882774),(1238,8449631216137508806790),(1239,8389304387),(1241,1108007568553976006),(1242,1031442526463664276),(1243,77078097838972647616594086),(1244,3691421718),(1245,10133889077),(1246,14362787959),(1247,1031441426750709908),(1248,134705074331846),(1249,794641),(1250,9445746393866841620625),(1251,1108003719927685270),(1252,1098995421161300116),(1253,1148544913002610895),(1255,1108007568553951367),(1256,122060220784775),(1257,6510067760),(1258,6510010416),(1259,77380661420849021262217422),(1260,572025878663061559),(1261,1826913),(1262,490936345016475718),(1263,8560329692229227577479),(1264,2150098843603716459575852614696964),(1265,450577),(1266,8449545647194900054152),(1268,69827377815614),(1269,8523726942),(1270,123709488226439),(1274,68726859538480),(1275,936859236700815493),(1276,7382573073),(1277,1108007568822427783),(1278,7382630441),(1281,5369094183),(1282,999917328266281095),(1283,122060220211335),(1284,117661972725812),(1285,1040455223679312073),(1287,4686004479955556556822),(1288,76775866352542144200851606),(1289,262463237744553761983627837444),(1291,1319590975911280644),(1292,60479649685552),(1293,1008926177124515936),(1294,9076811512392852299977),(1295,609136927596228781012104896583),(1296,122060220588179),(1297,923348437818704008),(1298,73752334255336415106220165),(1299,17047535735),(1300,999917325514866823),(1301,118211594469559),(1302,9076870067984168173734),(1303,8781690632659889864870),(1307,14228553845),(1308,9408884439714182652111),(1309,810723254305456144),(1310,463901001410486280),(1312,116560447070262),(1313,117661972742198),(1314,69822679662614),(1315,307042076882518952194490089516),(1316,8523538487),(1317,9445881521099197178046),(1318,122604070346807),(1319,139103254085719),(1320,8523218973),(1321,60150036978055297937506438),(1323,9408843898519966613556),(1324,139102583685172),(1326,224857241853998),(1327,1044949476249747601),(1328,14966317181),(1331,69825498636368),(1332,309522188201359284755134529580),(1334,1035941177416278159),(1336,572025879468318782),(1337,36876591452319023630835731),(1338,119988322814690197361541124),(1342,563006585048834121),(1343,262470492037476332793191866412),(1347,262474118076930293647676858374),(1348,52232104517700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743900,get4 s2743900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12541d788d10525 0x1ac2268699028a 0xff438586fb04ae 0x1c0407384a70652) (w 0x1c242ce8171146e 0xa4e52c88eb0176 0x13a415fc35f0db9 0x17d41e18a5f0516)) (q (w 0x1aec52b806b090e 0x17244e1867b0b62 0x106652c829307ce 0x69c01380c10ef1) (w 0x229c1f8821d035a 0x12f434c86dd02c2 0x144c172844d0fa2 0xa4c1ea85750832))) (q (q (w 0x163c4e187010652 0x29a060c171146e 0xdf429a81fb1476 0x242433d832906a6) (w 0x14220fdc1910176 0x295c243833d00f2 0xfa41f882cf03f6 0x64412b829307aa)) (q (w 0x19ec3808a590d76 0x3040b88a371386 0x103417e84c480f3 0xc0a060c3d50aae) (w 0x8144c781370e6a 0x3141ac85f70516 0x2ec52c80790e0a 0x138c10084dc80f3)))) (q (q (q (w 0x14dc2da83150946 0x1cc19e40bb8a66 0x1c2414e889482e3 0x1be20fdc2fd062a) (w 0x103c075890b11b6 0x166c4f5845703f6 0x296407380790e22 0x39e46d8a5880f3)) (q (w 0x39c37c8297141d 0x296420780eb0b36 0x1c1c52c85a508ae 0x732073c9eb00f2) (w 0x1c0425686dd05b6 0x1bf43d0879509ce 0x3ac2a885c309b6 0x172c49487e102f6))) (q (q (w 0x1c1c38586fb0c86 0xc5429285270a3a 0xa5c52c80e70e5a 0x73603c87490df2) (w 0x1cb40fdc315081d 0x73422b8a5901ce 0x9240bd8a2e840b 0x115c10280eb04af)) (q (w 0x147437c8297039a 0x2964073872d062a 0x1ac0888380839b 0x1c12102ca59082a) (w 0x65c00a82051032 0xf9c36e84e1043a 0x2454444825f0aea 0xc540e685b50a3a))))) (q (q (q (q (w 0x40452c80e70e5a 0x532073ca59039a 0x1c1434c867b0bee 0x29640a08139027a) (w 0x6dc4968340829b 0x82410e86dd09ce 0x9240bd814d0576 0x3fc37c807d052a)) (q (w 0xc5408089150996 0x3ac073871114b2 0x8b41178a12839b 0x844124824d0316) (w 0xa540a682bb042e 0x40426586f9003e 0x1c4452c870b0df6 0x1c242ce80eb01ce))) (q (q (w 0x23ec38441cd839a 0x10241bb833c840b 0x104c2c58708842f 0x1e438387d50856) (w 0x1c440e68a590b62 0x1f44cc429381ce 0x29640c8821685b7 0xbf418a8204842f)) (q (w 0x1ac16d8217081e 0xd9414983e907ce 0x1e438386bb0a3a 0xaea102c1cd14b2) (w 0x16743e584950a76 0xa2c17e83150e12 0x1e438385f5081e 0x73452c85c90b62)))) (q (q (q (w 0x20fc10280e70e22 0x1c1420a847080f3 0x5340e68a5900f2 0x123a03cc0e70e22) (w 0xd4c1cc40e79116 0x73616883f0829b 0xc32102c30d0665 0x85e19883370086)) (q (w 0x126a149c8930df1 0xc843a143038322 0x115c227871086fb 0x3fc209840f0b62) (w 0x253418b86f90942 0xe0637f83e10016 0x1c3c1ccc43f0e79 0x11c37f4409887a))) (q (q (w 0x132c03a807d0cf6 0x115c22480e6808f 0x1ecc38887c3016a 0x2d432940e787c2) (w 0x1c3c22584470d32 0x1be402383e101ce 0x11c4ed85c6808f 0x11c2048704808f)) (q (w 0x5240c880ac808f 0xaec39e82090116 0x10fc38240e78282 0x1be439e829501ce) (w 0x4c420e811281cf 0x187c3048093026a 0x4f410782810c6e 0x1cf408d80e70cf6)))))) (q (q (q (q (q (w 0xa54126822d045e 0x168400f870b0df6 0x11743f840938df2 0x132c080809281cf) (w 0x1c12049c04701d6 0x112c21e86990846 0x5aa049c0930e1e 0x217c0a385c1095e)) (q (w 0x127c4ae85050ea2 0xcf417e83150e12 0x1c3c0c887070e92 0x1bfc03c89b505d6) (w 0x7c07086f90126 0x11c38584cb0202 0x12bc534885e8127 0x4ec4cb83808227))) (q (q (w 0x3843ed80d30106 0x115c45d870507de 0x20e04983e10f86 0x27242c881130e1d) (w 0x1c2c37d85210106 0x24c1f080b506ce 0x1f2c45f81f1093e 0x16c420982fd0b3a)) (q (w 0x265a041c3e10126 0x19ec52986990276 0xc5419086ff1072 0x11c35d80830e12) (w 0x22ec38285b10826 0x24c1f087c308ae 0xfec43687da8107 0x20c38385951096)))) (q (q (q (w 0x1c142d889c707de 0x1f0c24084571176 0x1c3a041c09307c2 0x2d4041857d088e) (w 0x2002041c09307c2 0x24c023873d01ba 0x11c4998704808f 0x11e0418711053a)) (q (w 0x267a049c5b50821 0x1bfc0418711028a 0x1c3c225869900f2 0x11c387888f008e) (w 0x20e0ea82ba808f 0x27a05ac5cd13ad 0x10bc2f941138406 0x147c13589588263))) (q (q (w 0x1ea209ac5ab052e 0x51e16a85050c1a 0x5ae1ee83df0f7d 0xbfa0c8c58512d5) (w 0x87415d823b052a 0xe6c4b0426b8dea 0xfac40542ff8646 0x5dc17884bc86cf)) (q (w 0x1437442f18b2e 0x17a412d43818dce 0x179c2eb43dd89c2 0xf7e28985c90b1e) (w 0x1384190844707d9 0x16dc476825b07be 0xf7e2c781970946 0x1dea09ec13d0d0d))))) (q (q (q (q (w 0x212c25a43eb84fa 0x8de11b81ce8833 0xfaa20ec27d0ed9 0x28241f5c41d000a) (w 0x1062227c3210857 0x97422744198b2a 0x5c28b84a30832 0xddc1854419802a)) (q (w 0x97c12e84a30832 0x190411b8015002e 0x16c0cb80090b6e 0x125c2424237802a) (w 0xaac3e085f50bda 0x16c00483210b6e 0x8dc2678015032e 0xc842fb84848557))) (q (q (w 0x65c3e085ed0bea 0x133c2db801500b6 0x125c2fd430b846e 0x1f042fa85ed0616) (w 0x133c0cb805b0b6e 0xfaa185c015046e 0xfb4504825311da 0x97425184b305de)) (q (w 0x1a3a177c0150642 0xaec03381370146 0x87413e875f035a 0x29e1b880a687d7) (w 0xfae1f5827d0de9 0x19ec37f892f0db9 0x58401980a707d6 0x10ac2ca84bd03ba)))) (q (q (q (w 0xc8412e84a307be 0xc6412f805700a2 0x94c28b801500b6 0xaac185828b05de) (w 0xce00a8017046e 0x65c2db831f136d 0x16e4b587f080a3 0xd6a053c2d50c9d)) (q (w 0x20420eec0d301c2 0x16c40ad42378aaa 0x264c1f4867082b7 0x404087806d00ea) (w 0x249a129c14f0b72 0x4e42e582d108da 0xf5437c80eb07e2 0xc6c1eb88db081e))) (q (q (w 0x1114238869906fe 0x1c0451b86fb0e16 0x11ec23842ab808e 0x1e437f82ab05a3) (w 0x1b8c1b589dc8557 0x80e101809c85df 0x235a160c43d0581 0x13a40b9430b887a)) (q (w 0xc662d386f282e7 0x116215ec3e70579 0xf840af431f87d2 0x3ce2d380f282bf) (w 0x25aa1aac48306a9 0x13cc523436b8b0e 0xbe62a282f887bf 0xc9a1f5c3c70ca9))))))) (q (q (q (q (q (q (w 0xb54184417382e6 0xc9e2d188948613 0x2642060c54d0181 0x244415143ed938e) (w 0x10660a289948547 0x27a215c1a11169 0x27e05680a503f2 0x29631a836d0c6d)) (q (w 0x13e427b84bb0e45 0x45611c8114889f 0x157222cc0110029 0x1b8a0a9c6cb02a6) (w 0x28ac33544858352 0x93224bc2c90596 0x1f4a133c26704ca 0x12862da84a309c6))) (q (q (w 0x12b62d8847d139d 0x12ce002829f0ecd 0x4140de44bb8eea 0xef409f89a4820b) (w 0x1bd414f86e6837b 0x126e1aa849a897f 0x131a09ac1850269 0xddc17d44c780fa)) (q (w 0xbcc0af433b8676 0x16740c287b082bf 0x133e22184868997 0x13de06f80d10cb9) (w 0xfca284c9e11021 0x1f427e4513817e 0x1d4036865c89fb 0x204c174802c8a2f)))) (q (q (q (w 0x1972016c5950946 0x9aa299c0ff01f6 0x10fc358426b84c2 0x25ca135c26b0272) (w 0x1e1a29bc91305fa 0x3ac133426b84d6 0x11744a987f10f86 0x123c4bd83b108ae)) (q (w 0x22bc1f082cf092a 0xaec3bd82150416 0x1e6c14a814109f6 0x1bd426485a10e96) (w 0xec63af826b04c2 0x14cc125880d0d1d 0xa5427d877b12d2 0x98437a84c90762))) (q (q (w 0x254a1d8c26b01c6 0xf8424784570f86 0x4dc13584fb0ef6 0xec408484c90762) (w 0x50441e86f484d7 0x75414443b1852a 0x50415d890104ce 0x28ba29dc2950b42)) (q (w 0x1e5c23d830f040e 0x5ec0c2809f1056 0x1a3c12483cd0116 0x9840a586f5069e) (w 0x1e6c08d853b0f0e 0x1f407f80eb0476 0x143bd82950a66 0x27822a2c26b0eda))))) (q (q (q (q (w 0x9c4124824d045e 0x1d2c3cd86f504fe 0x9842a6c2950b42 0x14cc00f85450d62) (w 0x1db4002877b01d6 0x14ac411454584d6 0xdf423a87970c6a 0x154c1ea87ad0bbe)) (q (w 0xa742cd874b0f36 0xf641ed83688aab 0x1e5a2abc3f707e6 0x3b430d455d9226) (w 0x4e42e583f51256 0x36c35884750aaa 0x1d2c3cd810f017e 0x1a3c28b80ff007a))) (q (q (w 0x1bd42c08297069e 0x1db4002877b04c2 0xd341a3801304d6 0x2fc2ab43478ebe) (w 0x1a3c28b8347021e 0x1bd43cd875f069e 0x1dec07f803d0026 0x9842648297000a)) (q (w 0x9ac3b685810f46 0x1f542da8a2c807b 0x5ec0c2851d0f2e 0x103c22b86430a96) (w 0x132414b803d062e 0x1bd4002877b01fe 0x1e8c130826b0eda 0x16d418a8a2c807b)))) (q (q (q (w 0x61428e87970faa 0xd1e321854b02f6 0x103c17e83150ab9 0x1dec2a2834708ae) (w 0x1db413086f5000a 0x1a3a1a3c29704d6 0x1d419a834d8776 0x19fc06f810f00c2)) (q (w 0x103c17e89130f2e 0x1bd4002877b0db2 0x1556135876d04c2 0xda405785170699) (w 0x18419a8333070a 0x15d4209434d8f36 0x43c1a682fd09c2 0x61428e87970b6a))) (q (q (w 0x152c2e1804502f6 0x115c3f685cb0c86 0x13dc002877b0aaa 0x1db413086f5007a) (w 0xd1c3af829704d6 0x1cec1f9403d8f46 0x8bc0c183478a9a 0x934124801f0ab6)) (q (w 0xa5c01e80eb0a66 0x166c002877b0476 0x160413086f50f46 0xf6264826b0eda) (w 0x1ac41ea886110d9 0x143bd80db0a26 0xd36135876d0b02 0x99c47280450f09)))))) (q (q (q (q (q (w 0x82c10a82d70512 0x122c15d83f107e6 0xcda10ac5810b42 0x19441b4860300ca) (w 0x117423280ed01e2 0x1d2c3cd82150a76 0x73411d86f50846 0x1db42c082610992)) (q (w 0x20dc20b421584d6 0xb0c1ea836900ca 0x3c422b821508ca 0x234406688ff01da) (w 0x16c43cd81410a76 0x132421180050ef6 0x1db413086f5007a 0x194210ac23b04d6))) (q (q (w 0x734066845d08ca 0x60c2ad822f0c06 0x14cc124824d003e 0x1d2c3cd821501d6) (w 0x168437a80050ef6 0x1db42c082610992 0x1e1c264829504d6 0x245451e8796839b)) (q (w 0x1a3c03084fd0436 0x15141a6880d021e 0x1e1c26481cd0ebe 0x1db437a80050ef6) (w 0x73601e826104d6 0x85607d83e91175 0x13f43f184f7021d 0x1dec01e81cd042a)))) (q (q (q (w 0x86e135876d000a 0x86c08085450e4d 0x9ac3b680050ef6 0x7c2c083468437) (w 0x9340c1855b045e 0x168437a82950492 0x3ac08085330e4e 0x143bd82610476)) (q (w 0x28f21a3c26b0eda 0x43c03084c9043a 0x274418d84f70f2e 0x22c423e82610dea) (w 0x1dec01e81cd068e 0xd36135876d000a 0x21c15982f10f21 0x43c51480610a2e))) (q (q (w 0x86c3af821504c2 0x22c417e88bb0aea 0x6941a6809706f6 0xf423e85b1068e) (w 0x9ac3b680050ef6 0x90c25e4087839a 0x1ea41fa8791059e 0x1d7c2c08087017e)) (q (w 0x15d41ea85650436 0xd3404b837b1176 0xf42d88347034a 0x9ac3b680050ef6) (w 0xa541a7403d839a 0x53c39a868e810f 0xf614a803d026e 0x25e13083b10991))))) (q (q (q (q (w 0x132404b803d0f0d 0x25e148812c807b 0x1f9a096c57f1249 0x274403541cd89f6) (w 0xc94440421b857a 0xb0c421424380d6 0x11c38088550712 0xcb44fe80630a0e)) (q (w 0x1c2c1db871505b2 0x1c3c52c80790dfe 0x43c05f88f284d7 0xb4446d42d980c2) (w 0xaca192c70f14b2 0x53c19282fd05b2 0x296403c86ff0202 0xb6613587050e1e))) (q (q (w 0x296416c80470e01 0x11c52c42d98e1e 0x226438043478e1e 0x1bfc16c867b068e) (w 0x1a6216cc70f00f2 0xa5415d8139088a 0x1c3c10e826b0e0a 0x217a135c2d90df2)) (q (w 0x18c416f42d985f2 0x217c0b385bf05f2 0x27d41c285050ea2 0x1414196869d043a) (w 0xb7e37d870b04d6 0x7c417c832f0355 0xb7c4b587f110be 0xe1434e82730502)))) (q (q (q (w 0x1bec38589f5065a 0x87413585050b0a 0xbe6317826a85bf 0x14740308935145d) (w 0x193c16789f5067a 0xfac18a821d0a0a 0x1bfc1f78a0908fa 0x17aa17cc26b05f2)) (q (w 0x27d42dd851d13b6 0xbe438285fb10be 0x1c242e885af05be 0x16a16fc21d04d6) (w 0x177419684050d3a 0x16f4140859b04e6 0x1bec38582df0e22 0x87413585050b0a))) (q (q (w 0x14140d189f480b7 0x1a740c886448347 0x9cc140832d0346 0x9ac02d85050df6) (w 0x14140c888ce80b7 0x16b442e824c8323 0x9ae2b085ea8347 0xf2c1e282bd0485)) (q (w 0x11943f842438952 0xb7e0a088c8857b 0xbe618b808114a5 0xeac2494347881e) (w 0xc6c23d88da869b 0x1c441558a5886d3 0x1a640a583028557 0x1c441418a610bf2)))))))) (q (q (q (q (q (q (q (w 0xaae38282ab0e1e 0xaae15582df0e21 0x17d21c2c247128d 0xabe2b883d5055e) (w 0xe261c2805b0db9 0x165442588e300d5 0x73c2ff87128757 0x12d41bd83628763)) (q (w 0x2964504859505d2 0xe2438384a309c6 0x1efc235840287eb 0xb3c05781e302d6) (w 0xdfc11883630ce2 0xbf40cb832306a6 0x1bec38586c109b2 0x128c36e82ab0b6e))) (q (q (w 0x29641c28a090b2a 0x5ae38186ff0b3e 0xbfc3e0880f0e99 0x1344251805103ba) (w 0x165417e82af02d6 0x1aec1c487071412 0xaac381859f07ea 0x11e42fd41e38b6e)) (q (w 0xcc3e085f51496 0xc8c009800b01fa 0x29642db84d103c6 0x1c1c1fa82ab02d6) (w 0x87440a40338712 0x218c1d885cd0756 0x165436e867107ca 0x1aec15583851412)))) (q (q (q (w 0x13840cb819502f6 0x1c1c25185b70066 0x5d41d540fd8712 0x5ae35d85cd0bfe) (w 0x2964035843b0bf5 0x65407e816b1496 0x28242db803309c2 0xaac1c487070946)) (q (w 0x3f40b585f50842 0x13840ca8a090556 0x1c1c25185b70066 0x20ac34c40fd8712) (w 0x20e44cb867b0276 0xe541d1847f0e0a 0x5d40ac413b88ae 0x4ec2fa85bb0bfe))) (q (q (w 0x16542be86bb05e6 0x18c50b816c8277 0x8740d381ab00ca 0x2bc1f283b103a2) (w 0x65c07e813b0ce2 0xcc270817b032a 0xaac2db86fb0d76 0x128c52c870f0dba)) (q (w 0xfd450485950dfe 0xce1c48707070a 0x87450c81310e09 0x14741c28a090dba) (w 0x1bfc15580330a5e 0x1594163403387ea 0x128c18a81010faa 0x16c38382ed09c6))))) (q (q (q (q (w 0xe1436e86ff00f2 0x2be22b87de80b7 0x17d407ec5c90bf5 0x27f428e80af0b66) (w 0x16c2db8489076e 0x1b7401981010556 0x135400e405b870a 0x22ec2b885790bea)) (q (w 0x16c382847d1262 0xcc15585b70202 0x11f4066870480b7 0x1aec33f40af88ae) (w 0x2bc019805b0a52 0x1c02019c0330556 0x16e52c870f0732 0x11c02d835f0e09))) (q (q (w 0x332098c6dd0e02 0x23441398357057a 0xa2c15f413b8282 0x15220acc3850066) (w 0x1a640808369034a 0x4c400287030272 0x16dc1c280330516 0x1b72098c1590e0a)) (q (w 0xe14019828b107a 0x4041a340338262 0x19ec1db86ff0263 0x1aec0a089c3092a) (w 0xa0c34c83ef1412 0x4040a584c682b3 0x1a6451089770ce2 0x2bc0ac87050506)))) (q (q (q (w 0x19ea0b5c3ef1412 0x36412987e70856 0x5b637f8033048e 0x5b433884430435) (w 0x16e410a862d0aca 0x5ac37f8a7d0e0e 0x1c2405781590e0a 0xa0c34c83ef1412)) (q (w 0xe7416240af8066 0x1c3c01980c5064a 0x5ae1db849482b3 0x564382816d8282) (w 0x1e437f83ef1412 0x236a057c0af0e1e 0xc9c40382fd08ae 0x1c4414e80330e12))) (q (q (w 0xce1f78a09015e 0x1c0a057c0d90cd1 0xcc3808047024e 0xcc38084090e0a) (w 0x56609387048067 0x1c12016c4e30059 0x5ac37f41958282 0xa0409d416b8e0a)) (q (w 0x1c2c0b580790e1e 0x1be40f587010df6 0x56438180470066 0xa0c38740798e0a) (w 0x1e60ca80788277 0x56614b81850a6d 0x5ae03c80c514b1 0x11d4236812b0149)))))) (q (q (q (q (q (w 0x1bfc44e8277050e 0x16f42d086fb0e16 0x29601986f9054e 0x1e4381800500b5) (w 0xcc4f186f880b7 0x142c30341958cf6 0x52c39e41d18766 0x1c4402d847d0606)) (q (w 0x256c19a41e380f2 0x220433882fd003e 0x8b4254863313f6 0xa0433d8a03045e) (w 0xa544f18249049a 0x1c2c1f586ff042a 0xcc37c85a10df6 0x16c2d8807908fa))) (q (q (w 0x90a118c3a90e22 0x16c2d88079079a 0x278c33d42438e22 0xcc37c82310486) (w 0x2d61ae80b48463 0xec2ba84b705e9 0x1ebc4e0896d0a36 0x98c11281b10366)) (q (w 0x22c41580ad073e 0x1ac338807501b2 0x1cf422184330436 0xcc0238215029e) (w 0x16c2d8807908fa 0x65411885d10e22 0x1be40908302832b 0x1c3c2fb847d0066)))) (q (q (q (w 0x1c4403c805b032a 0x65622280788243 0x6560ca81e30e1d 0xd8c08781b509d9) (w 0xb3c30280bf0636 0x110c19583f300d6 0x1c3c0ad8a370e02 0x11f43e288b10296)) (q (w 0x15d41ea85650b62 0x16c09080eb1176 0x6542fb80790e22 0x1bfc03c87110652) (w 0x1f1426788b080d7 0x1e423e86bb00d6 0x3ac388805b0b62 0xe74238406b8242))) (q (q (w 0x4ec03c871102d6 0x3ac207806b0d32 0x1c4402d847d0242 0x95c396405b80f2) (w 0x242c16882970a3a 0x1be402d8a5900f2 0x103a035c70f0066 0x1c3c52c807905a2)) (q (w 0x1b8a035c06b01d6 0x3ac52241218a72 0x1be4517840f02f6 0x293428e805b0066) (w 0x1ac02d80330df2 0x1ac01982928277 0x4ee09d870300b6 0x4ec03584ab00b5))))) (q (q (q (q (w 0x1be410c80330df2 0x1ae02d806b0066 0x4ee02d889f0e05 0x43c06580eb11b1) (w 0x1be42d080610042 0x1e434c814b0066 0x48419a4021817e 0x16c03582fd0042)) (q (w 0x93401f82c28043 0x1b8c0d4822d023e 0x48419a833105ae 0x149c010814702aa) (w 0x15f401986f90b42 0x1c2c29286510c32 0xbf402d82ef0df6 0x1bfc052846d00d6))) (q (q (w 0x4ec02383150e02 0x16c260806b113a 0xcc37c82a70afa 0xcc37c84ab00b6) (w 0xc6c238402180b6 0x1e4010870f14b2 0xa9c2ef402180d6 0x1be42d084c50aa2)) (q (w 0x1c2403582fd0066 0x86010805b0e5a 0x1fc2019c39f14d9 0x9cc40b89070256) (w 0x16f42be82810252 0xa743d2846d08ea 0x7c43c787f0807f 0x934124855b045a)))) (q (q (q (w 0x16f414087e5007e 0xa743d2846d08ea 0x61411b8958807f 0x6644554047852e) (w 0x1ae07f837c80b7 0x1db203cc22f0ba5 0x2d2052c77b000a 0x198c0fb40cb8902)) (q (w 0xa940f9852b0312 0xc540b88014823f 0x1cc00a4121922a 0x1f1209dc4c7021e) (w 0xe9a0a3c5b10902 0x1dd20b5c30f08f6 0x1dba0b8c59f0b3a 0x6563be8189800a))) (q (q (w 0x66635280050d45 0x1fc20d9c0d50249 0xac1ad41b584ea 0x78e52787708057) (w 0x1d420f9c397079d 0xdd40f941f782ca 0x866140863883e7 0x86e22184330021)) (q (w 0xb2a112c6b50fe1 0x8c608780af00da 0x90e21783d708a9 0xd0426d836f0685) (w 0x3ac0bd876a84a7 0x5212bc70d105e 0x1e4124427781fe 0x1e61238003049a))))))) (q (q (q (q (q (q (w 0x4400b801b0541 0x19fa143c441087a 0x3ec33f427784ee 0x13c45c427784ee) (w 0x1b9416a86e6809f 0xa8622586a48527 0x1f5a155c7c712d9 0xabe1e383c10c4a)) (q (w 0x1bd2008c01111c1 0x16412942bd8266 0xa0c3524059809a 0xafe00b845884a7) (w 0xb1e22183070866 0x206a15fc01b057d 0x42168c52f0906 0x143404a4011802e))) (q (q (w 0x6a204ac24d00f2 0x113415f42ef8a4a 0x111c15f42f58872 0xf1c15f42ff886a) (w 0xc8e0c2833e8607 0x120c3d7839d1035 0x4a43de43258b62 0x28a00cc4950032)) (q (w 0x15c41fd433f840e 0x1437343438ac2 0x11bc152848486b7 0xe3436b87e501e6) (w 0xd7e18788e881e7 0x272451288090c75 0x134511436f87c2 0x2c44d382e306de)))) (q (q (q (w 0x20cc1f088eb0b62 0x10f421f82bc809b 0x396072802086df 0x2da06dc0db0041) (w 0x8205bc35d0902 0xa7c3b44235846a 0x38c010435d8f36 0x916122802081c7)) (q (w 0x82074c23b01d1 0x37c01040d181a2 0xdd62c9802081bf 0x821bec5990041) (w 0x98401043858b2e 0x97612e802084c3 0x82119c2330041 0x8ec131417782ee))) (q (q (w 0x5e611d817884c7 0x821c4c8710041 0x1f24010438d915e 0xeae4b480208733) (w 0x245a06bc0d70041 0x8ec0e243b18476 0xbc61788020838b 0x821e3c23b089d)) (q (w 0x8ec0164021807a 0xb744028168805b 0x5ec50f84b8807b 0x140c2a083350ac6) (w 0x10ac0d582cf02c2 0x225c42388b70776 0x684194821f00ce 0x17d407e85f082d3))))) (q (q (q (q (w 0x1ae426d40fd8b5e 0x14bc3fc856f0aea 0x8ee18d84831472 0x91216ec3c10605) (w 0x9cc10c43038466 0xc544fb81208433 0x28bc12c85f48243 0x103c188852f09ce)) (q (w 0x16d420685750ae2 0x19843044259862a 0x188c0ec433593c2 0x23aa0ecc5050a1a) (w 0x2424b43bb87c2 0xf9623a8794879f 0x1e2a1f5c3910f45 0xfd63cb87990396))) (q (q (w 0x1c9a1f5c3eb0f25 0x1052201c71f0722 0x10ec217801b01f6 0xcf4503802a8037) (w 0xf8417489bf0057 0xae1fc802a880b 0xeec201890b07d5 0xfec1678009080a)) (q (w 0x14741fa83e11382 0xbac00a805302d6 0x16e4202802b07f6 0xf5c50e80eb1382) (w 0x121c1dd841508f6 0xf8400482bf05ba 0x6c21d842f087a 0x10c422084868037)))) (q (q (q (w 0x5ae52487628057 0x126a1f5c0bb0d5d 0x3c412743f588fa 0x4241dc424f8306) (w 0x914181856d138e 0x254422a80350072 0x39421b83e1071a 0x3fc087403586fa)) (q (w 0xa843bd403980e6 0x1dea072c27d04f6 0x9ec13e86a5088a 0x7c40fa882c8543) (w 0x3744df43b98b42 0x12f40f3803a87f3 0x70c131403b82ea 0x1b1421f878682eb))) (q (q (w 0x39414f882704fa 0xdc14f82b083cf 0x16541f781e70efa 0x5d41a982fd07aa) (w 0xb242ca85750076 0xe74189839b03ba 0xb6c4ab82e9067a 0x242b883e1063a)) (q (w 0x5d60bb82448077 0xc4c0ee82c90076 0xb6c19e85790b2a 0xee174831d0012) (w 0xaf446383231185 0x111c1bd84bd02c2 0x15d42ca825d0892 0xec1f1801112ae)))))) (q (q (q (q (q (w 0xb6c174834509c6 0x1b120eec31d0012 0x440ee8449088e 0xee18e83e30076) (w 0x1e1a0eec37108a5 0x79e3bd868f037a 0x142c291845d0369 0x150c2a084910a1a)) (q (w 0x1ba43ba821f027e 0x160c47e8007037a 0x4fc4d08684827f 0xdc2fd85ea827f) (w 0x1504281851f097a 0x1e04343821f0a86 0xb40f3813f0dd6 0xe5c1e18393072a))) (q (q (w 0xfbc1b8801106fe 0x15c42b582e90b2a 0xabc1d483e10aea 0xc741f180090076) (w 0xde14286a6805b 0x6a209fc20d02ad 0xe4c008415783c2 0x13a43e8834106e6)) (q (w 0xf8c2ba82e90b2a 0xec18e800905b6 0xa7c13d86a4836b 0x6d4016844b07c2) (w 0x1e2410e87ee805b 0x3da0dec6eb0f02 0xea40de849514ce 0x147c023871a81ef)))) (q (q (q (w 0x1ba43ba877d04ba 0x92c342404781ee 0x17ec14f81e30dd2 0x11c2f585f50516) (w 0xe4c1ca834109c6 0xdc400883970786 0xec15781b5005a 0x15c41f183e105b6)) (q (w 0xc7417480090ad6 0x11dc14f80e48023 0x1dea016c37107a6 0x150a01dc6a5050a) (w 0xef410f813f02ae 0x1aac34b86731286 0x50a023c28504ea 0x11c34786b1077a))) (q (q (w 0xde01b8786808f 0xc4c17f803b008e 0x1182016c02d067a 0xba4217843b0c4a) (w 0x7b418e801500e6 0x239a023c5950022 0x4dc4c640f78786 0xcf402b8122827f)) (q (w 0xec01b813f0426 0x1c01680f705fe 0x138c4ef402d80e6 0xbfc21081dc806f) (w 0xc5c1af840f067a 0xb401dc07301fe 0x28c0b78090805b 0x71c1368223036e))))) (q (q (q (q (w 0x15dc2fd80b50216 0xd8c2108427084a 0x17402b83d30ad2 0xd0423b837103ba) (w 0x13a412f817312ae 0x26fc1c48009005a 0x11c01d8073006e 0x16540f6831d002a)) (q (w 0x46174801107f2 0x1752016c43d03c5 0x1425f40378afa 0x11e13e825c8077) (w 0x15e1b781cd0dd5 0xee02b827d0075 0x15e2d887b30ded 0x18ec17983990069))) (q (q (w 0xe341f080ff01f6 0x271a01ac03b0dd2 0x97436f803500ae 0xdbc37584370162) (w 0x1ba41f080e31392 0xaf413e837d0076 0x112c37a40358ba2 0xb7c3754057806a)) (q (w 0x171c36f405d86de 0x119422b845d124e 0x1b8437888ff132e 0x514372803b0dd2) (w 0x15c34b836f0dd6 0x24621a848680af 0x111c2c886b7009a 0x1ba402b80350dea)))) (q (q (q (w 0x17437b40358076 0xa2c4d54035806a 0x13601a83808077 0x29ca02bc2cf1099) (w 0x11d41a8405d87b6 0x4241fa40b588da 0x3de06285f706ca 0x1bbc28e817b1165)) (q (w 0x3ac0ae890b0492 0x236c20786df1006 0x1b9c37b80050dd2 0x9744014109806a) (w 0xbf418d86ef064e 0x9ec07b86f70212 0x110421880b108f6 0x1437481330dea))) (q (q (w 0x42601a86e70d2e 0x9f412e803f0dbd 0x1b9c37086f10b36 0x111437a86e5006a) (w 0xd41ad403f8212 0xb3c0bb84b88217 0x140c0d4894f04fa 0x8844fc88b70a46)) (q (w 0x161c13986e10cf2 0x5d2091c0350dce 0xcc13189c10ace 0x48c057882b0202) (w 0x111437a86ef09da 0x85431d89a306fe 0xfd424c847b13a2 0x52c22184330162))))))))) (q (q (q (q (q (q (q (q (w 0x42c374803f0dee 0xe9a019c6e50212 0xda4270805b03fe 0x128c18d8a390a5e) (w 0x16c41fa84990066 0x11ec01f89d10dee 0x2c40a5810b0dd2 0xce08484430866)) (q (w 0x16e41f48103082d 0x20b402287bc807f 0xcc0b686ea808b 0x7242ab40338dca) (w 0x106436f405b8b1a 0x118c46e86e10de2 0xbc2081c145091e 0x114431d837b04f6))) (q (q (w 0x51c4bb8a210aea 0x1a5c01981010c5a 0x123c22b80350702 0x51424482df0dee) (w 0x117420c41098d2e 0x125408483830dbe 0x1bc434b8145091e 0x5d431d41098dc2)) (q (w 0x2c418f856713a2 0x10e422685b1090e 0xcc01a86b70702 0x2752091c0db070a) (w 0xa04139845d14fe 0x122c09186f506ae 0x1b8437884570706 0x1b9c08482df0dee)))) (q (q (q (w 0x101c36f80cd006a 0x103c22684868247 0x9f44dd86f5028e 0xb7c37b80330d6e) (w 0x13409186df0212 0x19e2026c0cd08ae 0x13435b83bd0262 0x276c0198141092a)) (q (w 0x49c374404d8212 0x10cc058404d809a 0x42602686eb0886 0x3ec31d82ed13ed) (w 0x2c4091c3c1082a 0x1adc22084310056 0x1ba402686eb0a2a 0x4c615e80330216))) (q (q (w 0x10cc08484870245 0x1ba428a81310886 0xcc02686eb0216 0xb3c16c40338d6e) (w 0x3ec31d807d067a 0xf0420a847b13a2 0x10cc37a80b1090e 0x1bb435b84450886)) (q (w 0x9f4313404d8066 0x5044b388f50502 0x9644ba80b08213 0x270c22b867904ee) (w 0xc5441986b7091e 0xbd4187833a8163 0x42405886f509d6 0xb7c37b84950752))))) (q (q (q (q (w 0x1b9c37086f10282 0x1bac01986ed006a 0x13ac17d404d809a 0xd4c019803504b2) (w 0x253c3ca4109861e 0xa4429e85410422 0x30c30541238b12 0x12c401188f31306)) (q (w 0x193426b8621093a 0x1bbc10b85b50c92 0xbf4091851d0a3e 0x1b8419b83310086) (w 0xff401a86e70b12 0x1cea091c0330dda 0xcc4021802507b6 0x207447988430612))) (q (q (w 0x1b9c22286eb076e 0x1b9401a82930236 0x1a2012c0330dda 0x19443088a891072) (w 0x23cc06181c90c02 0x10c2838589129e 0xf2021c3b70662 0x2074021803d8192)) (q (w 0x1bd401284450dd6 0x162437086f10a0a 0x1b9401a86e70526 0x29c01986ed009a) (w 0x13437280350dce 0xaca012c0330dda 0x941c0404d861a 0x184c3274025806a)))) (q (q (q (w 0xd1452f82cf05fa 0x1b9c37784eb0b3a 0xea401986ed006a 0x40408140c38102) (w 0xc54058840f0dee 0x19e443684570186 0x12541db83bd0dca 0x1ba40128697028a)) (q (w 0xe1c04b40b18216 0x74c48d84df0a3e 0x1bb4378849f0b8a 0x25e2cd810b0066) (w 0x1eb4138821107c9 0x29441f8894f0c9e 0xb7409082cf053a 0x1b8404b86ef1416))) (q (q (w 0x1b9c01986ed0b12 0xca40128697006a 0x42c37480b10dd6 0x25e01286970272) (w 0x422061c0250579 0xa1c08586e9072e 0x11f406180c50862 0x2c437580970dee)) (q (w 0xa1a04bc10b0dd2 0x1bac061843101ee 0x3de08586e90162 0x154c29c83d10fcd) (w 0xdfc09183f1014e 0xa4c2c4827b09de 0x9434b80970dca 0xd437380330dda)))))) (q (q (q (q (q (w 0x1bdc2cd810b0dd2 0x10c4143402581ee 0x1bac06180250067 0x24f43c640258162) (w 0xcd431b40358eb6 0x1dba04bc2470006 0x12415940b19492 0x107c16040418082)) (q (w 0x30e22281988093 0x12ea07bc1370c79 0x12405841038b52 0x1260818005053e) (w 0x39a058c5190bad 0x2232073c48f0a1e 0x14c41564103862a 0x42e12e871a8213))) (q (q (w 0x48e1bc83730679 0x17d202fc57500bd 0x270c33e4131930e 0x1c401241338e3a) (w 0x1c7c008871680e3 0x50e48a8014827f 0x2420abc4f10ee1 0x63c0d64091888e)) (q (w 0x5763158165106a 0x70404680b90365 0x4f60a0813c8173 0x596352829f0331) (w 0x5be15b8a710dc5 0x1034048843d0ead 0x14740ed417387c2 0x115c22e85f50fe2)))) (q (q (q (w 0x12541d783b5091e 0x1c6c14f8a4282eb 0x120424182be82ef 0x297447c87f0831f) (w 0x5d20ccc14104f2 0xa3c14c8003056a 0x5042d885c90e46 0xa2c0bb83590e3a)) (q (w 0x44a0d9c731052a 0x141ae405380a6 0x2be0a480ae8227 0xb42065c5b10195) (w 0x16c405b41b58b5e 0x6de2418258816f 0x14b20dec00904ed 0x168402241c789ea))) (q (q (w 0xf62c6803c808b 0x7620e4c52705dd 0x161c09541cd89e6 0x74e0a482308257) (w 0x90a08fc5ab023d 0x139401241d98036 0x776273802483b7 0x9203fc07f0049)) (q (w 0x1ec0124085810a 0x1de03b802480f7 0x920f0c25f0049 0x6c401241af835e) (w 0x9613080248363 0x6720cdc1a10335 0x6840bc419d8342 0x7b60d084ee82f3))))) (q (q (q (q (w 0x13aa0ffc1a109d9 0x684131420d8342 0xff402481e28343 0x3e2c0800e8093) (w 0x932109c37d0489 0x2a210bc2970b4e 0x7da025c0ad0096 0x25b400a40a98a0a)) (q (w 0x128c05d8397009e 0xc542da86af09c6 0x2ee24182f4809f 0x9f43c385c90bea) (w 0x16c40cf819d0402 0x23ac17a419d83c2 0xa2c3c3801d0af2 0x4f200ec2bb04fa))) (q (q (w 0x67e0808137101a 0x15e42ba83dd081d 0x4042d88889062a 0x78410e801c83ef) (w 0xdc4090401d833e 0x6dc3378a1b05ce 0x51c00e819d122a 0xbd42fd401d8202)) (q (w 0x65c12a85350bda 0x80c3e641938326 0x74c2418193020a 0x1cc4bb85710af2) (w 0x40400e8013129a 0x1a1a009c5b10d9e 0x71200ec14913c6 0x64e38e81059376)))) (q (q (q (w 0xb940df81790979 0x1dfa0cdc20d0336 0x66c271819d847e 0xd2a0cdc2470456) (w 0x65c106821d05ca 0x5ec0d7819b0e3a 0x16c420985750aca 0x120c00b87f50246)) (q (w 0x1cc07f8147081e 0xf244f2419b862e 0x102c0fb8203041a 0x2720cfc7f50906) (w 0x12f41e48179037e 0x67409182e5067a 0x15940cf871d0456 0x5c2d884130aea))) (q (q (w 0xc5c0a3840f0906 0x1ce07f80730f9a 0x4043c084cb0e39 0x51c17e831501d6) (w 0x272c185409d9066 0xa0c3c3412387c2 0x27405b41238246 0x1c7204ec3e11282)) (q (w 0x120c2e3821d0c7a 0x4e4091809d0616 0x2761be80e30d4e 0x2164091c25d0e39) (w 0x15644918902833b 0x16ac0f7895d0a3a 0x24e4193419f830a 0x245402741af900e))))))) (q (q (q (q (q (q (w 0xbcc1c641bf8f02 0x7de076861683df 0x6140ac84570c85 0xc8402f84288403) (w 0xf7a02fc5b500d6 0x21dc3c342038766 0x92106c3fd03c6 0x97438e885b02fa)) (q (w 0x38c0028764843f 0x1e1c13e821e8443 0x1f6210fc3fd03c6 0xda013c029004e) (w 0x4f431e40298a16 0x9cc14089e08447 0x8fe13e87868463 0x94121c3fd03c6))) (q (q (w 0x18dc0e886348497 0xaec120846b045a 0xa540ab86c70502 0x87410f87830e6e) (w 0x1d5c1fe81e30f0e 0x92c00287650022 0x87431e41578efe 0x9740ab871c83a3)) (q (w 0x178c48f41578486 0x106c0e3868d025a 0xae431b81b90a7e 0x14141398281056e) (w 0x2cc3fd82ba8373 0x942b68573043a 0x5843a842138426 0x9f40dc82210426)))) (q (q (q (w 0x8343c487830e6e 0x143b285fb043e 0x78c3c381570a0a 0x1e1c13e812307fa) (w 0x2c2091c3fd03c6 0x61442740b191aa 0xb6c1a4801482af 0xca0dcc3e9140a)) (q (w 0x1dc19f41b5836a 0x6e4058400b8016 0xc941aa85c91262 0x27040628033074a) (w 0xd64004802b08fa 0x11f425680888057 0x157c13540778b62 0x2ac0f980a28113))) (q (q (w 0x147448485410412 0x18d4097861c8163 0x143c47f88d1132e 0x214430e412f8282) (w 0x143c4cb863508ae 0x6e60a088ff11a2 0x270c33e807f0162 0x16c438e8717076e)) (q (w 0x2c62fd85c90fee 0x1c7438b84230d35 0x1c403d801483c7 0x19f411481b880e3) (w 0x1c5c05881e30292 0x1c2fd85c90e3a 0x1ee0f087f70b62 0x1ec058c1e102ed))))) (q (q (q (q (w 0x1d6a03dc0250bf6 0xa2c30e41b992ca 0x234422b863511be 0x504287899711fe) (w 0x1fdc003807b0e2e 0x1ee058830103c2 0x1ec058c1e101dd 0x78e091877080f7)) (q (w 0x26e203dc07b0049 0x4be1238003025e 0x23440f9c26f0331 0x1d644c082139146) (w 0x8ac1238003025e 0x21f2097c1410372 0x4bc03d41d583aa 0x662d08018825f))) (q (q (w 0x9e064802707ed 0x62c064c1f71355 0xc2d0886b052a 0x8ac0138981048e) (w 0x1e0c3b287810317 0x1ee012807b025e 0x226a00cc0190919 0x31422283650202)) (q (w 0x14150817f058a 0xa2c0dd412f80f6 0x17dc162835907ea 0x5fc3cd818a82ff) (w 0x1ddc0c5417f84f6 0x1ec002812f02fe 0x1e5c222899a825f 0x4be03d812f02ff)))) (q (q (q (w 0x4ba0c5c9bb021d 0xafa097c02504fa 0x12c055808f0132 0xf2c1e282be8097) (w 0x9ec128876c8133 0x1ec097802504fa 0x2ae0a4813280f7 0x124c33e83a90095)) (q (w 0xe3c20784571082 0x51c26380cf002a 0x4be0a08009038a 0x240a099c1b310d1) (w 0x2c249805308ae 0x22c1d483c30146 0x3fc07d801511e2 0x2e0a08085025e))) (q (q (w 0x824029c1b30575 0x504099867d0016 0x3bc2e4827b0d36 0x1c7413d869b0156) (w 0x52005c1e100f6 0x1fcc1e340a3863e 0x131c0cc80cf071e 0x26ac075826f038a)) (q (w 0x50414a88d11146 0x168412380070012 0xe3c05d840e8157 0x2408380cf01b2) (w 0x8ac4c080aa8177 0x2ae03d85b10016 0x278c468868b03e5 0x8ac4c081079146)))))) (q (q (q (q (q (w 0x2ac0a48137000e 0x91c08240ab8016 0x5240f58106820b 0x1e5c05d8105026e) (w 0x1c03d80ab04fa 0x50410940ab8016 0x9ec35589810d5a 0x2c055822b000e)) (q (w 0x9f405d87868157 0x9ec353801d0326 0x2c123807b0156 0x2ae1d788f68017) (w 0x187414c828f0331 0x1c45180ab0c6a 0x17dc01540ab91a2 0xd1a082c0b10057))) (q (q (w 0x278c4d5868f01d6 0x2413e86c5052a 0x2c082802b08fa 0x2ec0e2400b80f6) (w 0x5244f186828057 0x1a8c20e87190056 0x78438c89bb04f6 0x2aa005c00b00f6)) (q (w 0x1dc43bb802b8282 0x2c05dc00500f7 0x9ec06180a4820b 0x2c082810784fa) (w 0x78434f8718820b 0x94082800b0ec6 0x278c14183048017 0x106c1128542820b)))) (q (q (q (w 0x1684390412f86d6 0x10c05341338b3a 0x1c7c422803d103a 0xc38b87230e3a) (w 0xd601a802a8087 0x280c03483ad0099 0x17f4395864d0c1e 0x1044d580ed0c16)) (q (w 0x1684435829513c6 0x1d5c01ec77f007a 0x1040ed80348083 0x10c0ed83fd0982) (w 0x1c7201ac00303b6 0x81a020c7230056 0x15426c84dd0642 0x114041818c8087))) (q (q (w 0x50414a89d503d2 0x1562d0804d90d6 0x2c02081b90982 0x20e3ad802a80d3) (w 0x14fc0d8858f10e5 0x219413e82110f0e 0x136403f851d0c52 0x278c0bd80450d0e)) (q (w 0x1304021886b052a 0x28e425187830b42 0x9ec35385af0946 0x1040348757007a) (w 0xc00584c1006a 0x1a40f1403587fa 0xaa01ac1e1006a 0x17dc0da403d8fee))))) (q (q (q (q (w 0x1a63a389aa8087 0x1afc0a580d90315 0x10c03880b104f6 0x2c23e8215037a) (w 0x41c01a4071806a 0x1fd415f403580e2 0x7740428833036e 0x2ec0058035062a)) (q (w 0xfa402c82ca80e3 0xc5408188b10556 0x107c01940599416 0x21613e80a500ff) (w 0x2c01a81dd00b2 0xd601280710012 0x13040f080550e31 0xd43b287690016))) (q (q (w 0x10c34f876280ab 0x1540f087190016 0x9401a841d006a 0x27f4101853e806b) (w 0xa2c14c89030a3a 0x174415d827904de 0x54202ac21d0b92 0x60433283f30cc2)) (q (w 0x18541ef851107b2 0x27f429f83b3075a 0x20c410e85d10b02 0x1982038c26f04f2) (w 0x16c31940a7830e 0x1c413785230a42 0xd410e80a704f2 0x1fdc01587810eae)))) (q (q (q (w 0x66c039405b800e 0x4c05f811d01b2 0x16c01e871d033a 0xac3b84013806a) (w 0x4e00287f70026 0x4e009803d047d 0x16e01a85010055 0x168402d87bb0f01)) (q (w 0x67a009c0350026 0x1044207857105fa 0x31c1f940718b62 0xe7422280c11262) (w 0x16c444182c50a3a 0x110c17b407388fa 0x1e440b4868f015e 0x1d7c13d88310d62))) (q (q (w 0x9ec35840a783fe 0x2405384870886 0x4042b2857507ce 0x16c439389310c5a) (w 0x4c01a807308fa 0x1c2039c27d0b02 0x1cc053c8cb01d6 0xd42ce801308fa)) (q (w 0x1cc13e817e80e7 0x1415040738026 0xb12009c0730026 0x152039c5f707ea) (w 0xa6415b875d02ba 0x15613c821d0fee 0x354028811d0249 0xfc154808d0946)))))))) (q (q (q (q (q (q (w 0xc6c07e81c303da 0x4f417a852f0476 0x1a9c02a82bb026e 0x1304004802b04f6) (w 0x1042e487f70026 0x1d5a01fc035043a 0x7ec3fb803f0056 0xfe00980410202)) (q (w 0x9ec020c2f50d4d 0xfc24187f70056 0xfc0158786807f 0x25a01fc27d0fee) (w 0x26ac13c826f01da 0x1684435829502fa 0x1d5c013821d0a02 0x16c01a801303f6))) (q (q (w 0xfe01f89bb007e 0x9ec02d80410f0d 0xfe01f827d0906 0x21ac14a817d0191) (w 0x1062d0822b049e 0x51c15f84430d89 0x1c9a028c3690202 0x1c3cd80510082)) (q (w 0x162028c27d003e 0x15638f871709c6 0x10c0de80510069 0xfe01f847d0026) (w 0x1ea020c01f0081 0x4a021c005007e 0x4e01f8043010a 0xfe10e814100a5)))) (q (q (q (w 0x4c01080438e3a 0x148c1444051806a 0x6140ab81d711ca 0xaec3c081390646) (w 0x14410e829513aa 0xd412e85010266 0x97402140518026 0xfa021c013006a)) (q (w 0x4c010803504ba 0x69c0b08302807f 0x1660bd81fd039e 0x136c27084a303d9) (w 0xc6c07e88d500b2 0xdd42d882f50a5e 0x63c17a81b701b6 0xaec09c86a7089a))) (q (q (w 0x87412e8009052a 0xfc0218013006a 0xfe009802100a2 0xa2c132829902e9) (w 0xa640d440438576 0x17bc2dd85d511a2 0x125414584570706 0x8742d882bb091e)) (q (w 0x1462c08273135e 0x8c02cc1cd025d 0x55c1918a3d0a46 0x14202dc281043a) (w 0x174401a85fb0282 0xb3c1954051807e 0xa04139805880f7 0x16a02cc21d03d6))))) (q (q (q (q (w 0xadc02dc59d04e6 0xc8c51e802300b2 0x1cdc10e825d0e3a 0x4c02cc7810f06) (w 0x216028803f006a 0x17aa046c01304b9 0x15cc11986bd0212 0x1e407682308163)) (q (w 0x5ec250875700ca 0x23d40d381ad0efe 0x8742d087830e6e 0x147405940bb852a) (w 0x2261c280890efe 0x36c12281610175 0xa0c05886a70502 0x1c7404485d10b62))) (q (q (w 0x174400985fb006a 0x1440468085007e 0x22614a805a810b 0x23611982350859) (w 0x9141c2862f0efd 0x4840b08757011a 0x4941bb83710176 0xa0406d801d011e)) (q (w 0x1c7414182230d4e 0x1640c7821d04ba 0x4c01f8051010a 0x1fa4039401d806a) (w 0xfe010807f06b2 0x2e4028c09b044d 0x2bc415808b015a 0x5a433e83c500ea)))) (q (q (q (w 0x1c5c15f8a7d0e3e 0x97439085b1016e 0x36c51480150886 0x207a02cc21508fa) (w 0xb840d383f107b6 0x191c282850b039a 0x9cc1408219025e 0x27a042c21d041e)) (q (w 0x22c4d480b900a2 0x21433e83cd1056 0x164194813b00fa 0x36c5148015003e) (w 0x1c10a847d0b02 0x230c12e87210fee 0x97410e803f0ba2 0x52c0098035003a))) (q (q (w 0x87401f85d11186 0x4c00e803504ba 0x173c134890280a3 0x49410d80d50a5e) (w 0x37c10a808b08fa 0x1541c2842a80b3 0xa0409785051076 0x1fdc003820f04e6)) (q (w 0x2401a821d007e 0x4c00e825d00a2 0x4c12e80590cfa 0x7423e8051037a) (w 0x87401f88c10296 0x4c00e803504ba 0x14603f8072807f 0x1e434480eb015d)))))) (q (q (q (w 0xa54280828100b6 0x15600f85a1000e 0x15202cc1f9044d 0x36c5148015010e) (w 0x86a02ac21508fa 0x1e4075840f0636 0x234c00f82950502 0xfc2d08055043a)) (q (w 0x540288021006a 0x11f400980db1452 0x1c202ac01d042a 0x252038c18512e2) (w 0x1ce2d082950a02 0xa54280805b0d55 0x3ac334405b8506 0xa0c4f180730ce6))) (q (q (w 0x16c0de80df003e 0x1aaa02dc47d000e 0x1c614a828300e2 0x144010805500b5) (w 0xfc00e8013006a 0xa2c0ab868880a3 0x3141ac80870a3a 0xd401f85a100fe)) (w 0x15600e8051029e 0x14402a81050041 0x7601f801d0026 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,712789),(3,67),(4,163),(5,140203169316904),(6,69823915677937124003561619),(7,5704417299),(8,15369674953),(9,140201960316981),(10,9798992004),(11,119860593524871),(12,53331683106869),(13,123709488275657),(14,140202162683989),(16,16912449588),(18,426024),(19,46732935602181),(20,8389607501),(21,7114334261),(22,139102583955552),(23,7674732831760427630725),(25,16980385998),(26,17114497064),(27,8389607532),(28,968384431541878919),(29,105007051874326),(30,6510002229),(32,4907311341454817140777),(33,631424986975545373678316683296),(34,34088551882759),(35,1499261),(36,1139463488121937975),(37,539804727765020336780639010951),(38,35667222847795679075934248),(39,9371986446866886238354),(41,139100435120160),(43,108308405493830),(44,97318322954281),(46,36876591452319023832162323),(47,628943363688165634694890717319),(52,7379517324202112098326),(53,127008023134343),(56,631418941461494509793320558633),(57,562980192742719492),(59,77077507516134644034158792),(61,108310284640338),(63,140204712976609),(65,109957672927285),(67,3691323409),(68,309517050155976977837980024873),(72,9335020892328396644514),(73,1040453574143393942),(74,309520677044012697328078209028),(75,17613751703668870946134825588492484612),(76,123709689569425),(78,631417127814501663616423854121),(79,62871743399174749788635270),(81,1108003719121780868),(82,138552828133500),(83,631416523351163985197426712617),(84,68726255165481),(85,58280626266144),(87,86321730297989),(89,68726859538473),(90,15053115179580162408514),(92,6383294111765681569937),(94,968374535534575763),(97,1139534415145893916),(98,1148557009174143191),(101,1153061707776221399),(102,794718),(104,10000425012),(107,7859209280796557885492),(109,10537312308),(113,14295408692),(114,117662039064629),(115,2150175601326982523293919311396896),(116,7822122130718134927413),(119,138550679355445),(121,4686036005154625962039),(123,10804977712),(133,117653515976756),(136,8523218961),(137,8322375767),(138,8080498149338322731155),(140,396185547180326756112685899785),(142,1008892638194090080),(143,572013781216280623),(145,15033172055),(147,794711),(149,68725181620297),(150,59380540940356),(151,2535568627544614908682452840333356),(152,5172633493308243056726681073467526),(154,69825901027369),(157,7416311779893349351570),(159,959366782899519542),(161,1040449724912550020),(166,139653010940109),(169,166077403523367881697326399971855178416178),(170,218259904036963),(171,4353927053983474966569),(172,8191322712472826601513),(173,1148541614467752086),(175,1031442526463230085),(178,139102583488540),(181,963886877013344311),(182,794697),(183,69827377635361),(184,15436791927),(185,626472017007631478548987641928),(187,139102583701558),(188,774709854475821097),(196,139652204838999),(198,262474117892462852910581342214),(199,140202699579596),(200,123315045764147695556632642),(202,139652339761278),(208,12214247465),(209,391851654649405462),(210,1108009218089869462),(212,37782953658532082238308398),(215,968356391780409406),(222,127008492937348),(223,76775239163239239089176672),(227,38085258954455229361668140),(228,38388006958742391747002426),(229,8523849829),(232,3691323424),(233,63776814436899185663033489),(234,655405),(236,604184563050077044725121695892),(238,128108608430120),(239,1130521714037350462),(240,1499176),(241,15034138720),(242,69827377618992),(243,1135030265762152572),(245,3691372576),(247,1031442526463107124),(256,7932671965476793278505),(258,807167736395659413863899660294),(262,123153825923159),(266,140202833797267),(267,69822679760918),(268,224858517356590),(273,123154966437936),(280,309517048790782794649682722820),(282,12013690932),(283,69827243204646),(286,9297839136966555172918),(287,138553498271797),(292,34088551759894),(295,531454995955261447),(297,117658214178902),(299,574474001885821943895132921909),(302,1499188),(307,64875145912342),(324,37480611379034499618013212),(326,119990167624228098938413062),(328,69826908110907),(333,69822142816288),(335,16980287575),(337,314472437570264761729487978532),(345,454910296508121096),(351,14631420108),(353,32039670540121858879045636),(355,15101182109),(358,139652271947829),(361,1040453574143418566),(367,1040481),(380,64987179291709346206105745),(383,16980287694),(386,123705862881296),(387,123708883837075),(388,55531042054180),(389,139102516789344),(392,9408884439714182586569),(396,69825297080375),(401,56628540153892),(406,7248412713),(412,34088081924117),(417,138003005079700),(422,436900846203641888),(423,4161085457),(424,15053020595190753755202),(428,1148557008301646014),(431,968387732828618887),(432,139647976980564),(434,131406069620886),(435,9076897086833690034323),(436,1040455223410811063),(437,68726725238869),(438,572024230804701231),(446,16443416628),(450,16443547700),(453,69824827482185),(454,118211795779636),(455,7933005284632488460420),(456,68726389776452),(464,117111814070405),(469,968391031362986036),(472,954848892909838389),(476,61026586763311),(477,1148536116775346377),(487,968354193227153462),(488,69827176546359),(491,1040455223410835663),(501,9371986446866886279369),(502,609136020496080754006671147156),(507,5704810516),(512,572013783363805225),(522,1013428127551529110),(525,7248404528),(526,138552692867125),(529,6510157853),(532,76775866352537745550262422),(533,1099004208059064337),(557,122408425186410819356295234),(569,70126220505421030774784055),(578,38388006864149755531313198),(579,8043748802220925706402),(594,15436906723),(598,1148541614467727495),(599,63778453209133),(601,139103656788055),(605,139103657705574),(609,7637857377803532640389),(613,463909248217456662),(614,69825901346871),(637,6510272567),(639,70126220825214540153864254),(640,876585),(644,21103644531929143198834536181731049476),(647,53331616145440),(651,1134987380178100348),(675,3726625148993387438100),(677,69826371108926),(679,4686004471159463534630),(683,35062759861416726670508038),(739,122060220833975),(741,69825297047574),(754,1040453574143418569),(769,1787965337157812228),(792,14352044320389790793794),(793,1783483730447679532),(794,14942340130748496445506),(799,26391030702085),(805,3252551),(808,14610298737421724516418),(831,8523395679379461947524),(841,1139534412997115932),(847,5838921781),(855,1071983720276877513),(862,77078319285472674971369662),(866,16912711733),(867,5838921778),(881,8523849836),(914,1139536065150615580),(925,1918587496001439842308),(927,423386197889835030),(928,16913301621),(930,1139520663330553884),(931,109963377180735),(962,1918587497101152796676),(979,69827377741879),(985,69827377766455),(987,67624126308374),(1005,81919253839900),(1006,572025880072536126),(1008,69827176415287),(1010,69827377872958),(1019,876598),(1023,83021651173429),(1030,905311496099233937),(1032,69822679760934),(1035,8523218976),(1040,139103321096220),(1041,222108462727197),(1042,9335097462319832735908),(1044,6510272585),(1045,936835043887792261),(1047,69822679785510),(1053,1026920778988101686),(1054,4161085472),(1060,46734143291397),(1061,1031444175731146949),(1062,53331213467716),(1067,887272903971323924),(1068,123155772080181),(1069,5838921766),(1075,7674566190327676371077),(1082,1098996520874180756),(1083,8523849815),(1085,69827176489022),(1089,9408979023553500029150),(1090,118210789040275),(1101,100066027552821),(1102,69827377741886),(1108,139103321096245),(1120,100066028134454),(1121,138550680191030),(1122,126454307201126),(1123,138553901416550),(1128,6510305312),(1133,122060220711095),(1134,69825498669088),(1138,64875145912358),(1144,62871559003799854209179781),(1151,53331481927712),(1154,531481387455602729),(1157,69826370789398),(1158,35667591706096718148059156),(1159,1040453574143393993),(1162,127008023060627),(1164,68726255427661),(1172,8523595835),(1184,623995532539951397781544075412),(1188,1819512527466668073),(1194,139652338819167),(1199,68726255386672),(1202,7181443145),(1207,17047142519),(1214,125354795573348),(1216,56628540227631),(1218,3691298838),(1225,609136020865038158979241525385),(1230,3691380765),(1237,34088551882774),(1238,8449631216137508806790),(1241,1108007568553976006),(1242,1031442526463664276),(1244,3691421718),(1246,14362787959),(1250,9445746393866841620625),(1252,1098995421161300116),(1253,1148544913002610895),(1255,1108007568553951367),(1257,6510067760),(1258,6510010416),(1260,572025878663061559),(1265,450577),(1268,69827377815614),(1270,123709488226439),(1278,7382630441),(1288,76775866352542144200851606),(1294,9076811512392852299977),(1296,122060220588179),(1299,17047535735),(1300,999917325514866823),(1310,463901001410486280),(1312,116560447070262),(1313,117661972742198),(1316,8523538487),(1320,8523218973),(1338,119988322814690197361541124),(1347,262474118076930293647676858374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x42a01fc0eb1309 0x14600e8013000a 0x1dc402ac21d13a9 0xd4028801d000a) (w 0x1e631f884880b7 0x1f601a81d100a1 0x3b43c282311219 0x87403c809501e2)) (q (w 0x143bb8733056e 0xb1a042c5810b42 0x22e25184e30622 0x195c0d580a1077d) (w 0x106c097863102fa 0x141448c836b065a 0xa04139808b0ee6 0x2243ba80850eaa))) (q (q (w 0x46c22280a500fa 0x12243bb87330026 0x1402d821d00a2 0x14a009c035003a) (w 0x14412380a50272 0xa0c01a801d043a 0x1400e80130d4a 0x87415b80428027)) (q (w 0x17242d8872f0ed2 0x274c00980350eda 0x4c3b28035043a 0x10e47f80e6803b) (w 0x4c38c80470039 0x3141b28032803b 0x1c6412e8101083a 0xd200ec01d0026)))) (q (q (q (w 0x4c3b2801d00aa 0x1d9c02081bc8067 0x11f43978769014e 0x168401a80130066) (w 0x55c3b34041803a 0xd6403f851d0516 0x1684009876d018a 0x11e0198035003a)) (q (w 0x7c05780eb00e5 0x1a8c3ed8a29002a 0x21c3418283029e 0x104019847d042a) (w 0xd4009801d008e 0x740938762803b 0x22a400fc0130eca 0x1a8a019c25d0026))) (q (q (w 0xa5422282bb0272 0x7c10e80330e32 0x4c3b680350026 0xce12e827d003f) (w 0x11ac0e381a90a7d 0x8b40be8185070e 0x216c14081a30e7e 0x87414a80f50d8e)) (q (w 0x176401987190083 0x743b1801f0e5e 0x10a009c0350026 0x275413982810416) (w 0x5b438b401d8282 0x273c098401f8e3a 0xce1f085b11366 0x104401980eb0075))))) (q (q (q (q (w 0xf842d88447031e 0x8fa019c5c90026 0x1d7a01ac03302da 0x7c019803504fa) (w 0x2444d9401f804a 0x242d88447031e 0xe3422486c4806b 0x17ec06582bf05c6)) (q (w 0x4c00f83bb006a 0x171c009401f83c2 0x10e4dc87268077 0x220c0ad80eb04fa) (w 0x16c400989b3073a 0xf8403b80130b8e 0x85400a40478026 0x10fc1c8897d05e6))) (q (q (w 0x38c1be8875059e 0x231400983e1095a 0x11c0108013087e 0x1dc4d9839d1106) (w 0x4c1f085b1003e 0x11c00d801e808f 0x272c17f401f8026 0x4c00f804787c2)) (q (w 0xb3c1a186bc80a3 0x3bc4d5884d0516 0x1a438b40538026 0x384075823f00a6) (w 0x26cc0de841105fa 0x7c2f283e10b62 0xafa028c0510026 0xf841eb843b085e)))) (q (q (q (w 0x4c028801f00a7 0x7e01280130b8e 0x2421b8449090d 0x8d41b3894080a3) (w 0x12941c780d700a2 0x441d589cf081a 0x112c019889a80b7 0xf8420880eb0086)) (q (w 0xce13e85b10026 0xcc01a80510d89 0xce00985b11366 0x1d7c39383b70031) (w 0xcc2f2804704fa 0x2a43c340198026 0x3840af80190efe 0x7c0098047037a))) (q (q (w 0x6600985c70066 0x26cc1c682fd00ad 0xce00c85b10026 0xcc10e874713a5) (w 0x4c019c5c7003e 0x10340488020806b 0x4c1f085b1006a 0x16a01ac0090032)) (q (w 0xdf41f085b10bca 0xa6410c40438012 0xd4431a89490576 0x23fc46882730a1e) (w 0x17440218032808f 0xce00c8013006a 0x132c15f89cb0f01 0x27417e843701d6)))))) (q (q (q (q (q (w 0x26cc07184111392 0xdf400f83e10b62 0xcc38e80130032 0x68400f40198076) (w 0x53c01780148067 0x230c2658689042a 0x56c075833300ce 0xb3c1c9839f087e)) (q (w 0xf5c21e82fd10ea 0xdf421789c9057e 0x26cc256803301ae 0x6400983e10b62) (w 0x1c2017c009003e 0xcc1be843f03b2 0x5cc070815f0ebe 0x12242d88215002a))) (q (q (w 0x1c5c1f084ad003e 0x4c00c801b005e 0x6600985c70012 0x1e1a00fc4470025) (w 0x11f422b801f019a 0x642418481057e 0xbe0708014803f 0x272200fc27d003d)) (q (w 0x7c1be83e101c6 0x642418481057e 0x259405540198026 0xf443fb401f8106) (w 0x7a019c4f909ea 0xee42a5401f8282 0x5244064035854a 0x10e22287808077)))) (q (q (q (w 0x14614b87ff035d 0x15e20a81a5057d 0x3202dc0090cfd 0x2417c400d8012) (w 0xfa400481d280cf 0x3b4301400987da 0x19c209406981e2 0xbe069802e80e3)) (q (w 0x1ce04f839f10cd 0x1e4a03bc3c3057d 0x2a1a03ec7610022 0x12ec3cb407f808a) (w 0x1ac414f86a48107 0x1fdc1e8879e810b 0xd2044c4f909ea 0x1140c681eb0252))) (q (q (w 0x204414b821704f2 0x6439440358456 0x643ba408b8e36 0x643bd408d8f32) (w 0x643c4408f8f46 0x643cf40918ee2 0x5dc39340958eee 0x116c1a686348137)) (q (w 0x2760a288ff11ba 0x10e3cb80430d55 0x20c3c589b50ecd 0x1fc41740838eb2) (w 0x643b9407f852e 0x115c27f40a18f26 0xa5c417825702f6 0x1de1e48076814f))))) (q (q (q (q (w 0x2a63aa80050ea5 0x12a055c0130329 0x12e478801500de 0x1be3aa80190ec1) (w 0x2b635980190d49 0x12a058c0130edd 0xfa450e404b80ee 0x13e2da83eb009e)) (q (w 0x1c9c05bc27b0d25 0xd205dc1e104fa 0x2b205dc0bb0066 0x9f4047827b088a) (w 0xd438e40bb8176 0x2ec048878303c2 0x2ee13e809a806b 0x78434f80c187fa))) (q (q (w 0x78405d40c5806a 0xb7c0f0808a8177 0x30426080c5018f 0x13ec06240c183c2) (w 0x312064c0c10982 0x32404a85a1009a 0x326060804d8982 0x2554049c3e10125)) (q (w 0x1fc0f8854b08ae 0x9e4408803304de 0x130406289ab01d6 0x30414b85d90456) (w 0xb7c0ca407f8192 0x130406280c18026 0xc54053407f80fe 0x1fc00f81dd009a)))) (q (q (q (w 0x31a00fc4c1018a 0x31400f807f07fa 0x1a7c072401f8982 0x1fe2258084809b) (w 0x2ea053c1e10135 0x2c0ca404d809a 0x290a05dc01f009a 0x78405d804d1492)) (q (w 0x154c14686328177 0x160c28f887b0522 0x9e43bb8171000e 0x1143ba822b023e) (w 0x7c005877d052e 0x29c02680bb0ec6 0x64166400b84fa 0x13616f80458016))) (q (q (w 0xff4028c0510069 0x112c44d40a78016 0x13413e80a70e4e 0x1e7c0154045808a) (w 0xae16f800b0032 0x13600583fd00a2 0x13439380b70e39 0x9bc319404d8056)) (q (w 0x93413c802700d2 0x26043cf8007052a 0x1143b780350456 0x22c00f8019144e) (w 0x2c1fe804d0056 0x684005c1e104fa 0x1d9442b835e803f 0x37408e842907aa))))))) (q (q (q (q (q (q (w 0xec0338071017e 0xa7442c834f0d0e 0x7c08085b90032 0x9e16f800b0b06) (w 0x221408a831b057d 0x1b402d83cf029a 0x91c00c810f0012 0x52408080af0b72)) (q (w 0x1e040cb805e8057 0xac08e810d035e 0xa7442c834f0d0e 0x2c00f81010032) (w 0x2b2013c2df004e 0x91c01e402b84f6 0x7c01380190f12 0x4042218056804f))) (q (q (w 0xd6013801f0b72 0x2428b8369060d 0x2c14e834f0d1e 0x52c080810f0b72) (w 0x7c01a844504fa 0x11140474009804e 0x2401383fd04fa 0x69422180168013)) (q (w 0x9c4f6801f0b72 0x33c06c801501fe 0x5e36280098012 0x5e426984d11049) (w 0xafc0e0825b0d52 0x264c08b82690566 0xfa405e82fd08f6 0x544428a210472)))) (q (q (q (w 0x18403a806d0d42 0x10f4087880d0d46 0x4042dc81a50016 0x50c0d786aa806b) (w 0x10541d8809f0062 0x6e0d280990036 0x15ea01ec43d0761 0x8e41f4847b135a)) (q (w 0x1162dc88851442 0x27c03983a311b5 0x114074803110ce 0x1a8c2a386a90b1e) (w 0x6c350803d005e 0x16e40d2809903be 0x19cc01a80bf0202 0x9ec14e834f060a))) (q (q (w 0x19cc01a810d0016 0x9ec14e834f060a 0x2400f80170016 0x241fe802b004e) (w 0x2e22b890e8013 0x2400bc2df03c5 0x1dec03f87628037 0x78a013c27b0012)) (q (w 0x2401383ef0182 0x9c1f780c28057 0x9ec004877b0056 0xbac26183a0804f) (w 0x9e13e80268057 0x43c07c802b0479 0x52406e82470102 0xbe00481e68057))))) (q (q (q (q (w 0xbc01588290ebd 0xa7c00f800903c6 0x24042843f004e 0x1dba00fc27b04fa) (w 0x1400f80130036 0x11140b2401b804e 0x1400f876d0012 0x21dc13d801b004e)) (q (w 0x1400f80130ede 0xa5c1004009804e 0x7e34d86ab0037 0xa5c0c284670a9d) (w 0x38c1f7813f0106 0x9e004801912de 0xa6c019809d1045 0x1c00f8145004e))) (q (q (w 0x7e00480210896 0x28a013c0090049 0xae2da806b0636 0x7c056842300f9) (w 0x64010844b07fa 0x4d43c0401f8012 0x129c00f871d0f12 0xbfc0158027087a)) (q (w 0x641f081ef0042 0x7e004825d0012 0x97404d80550059 0x2400f8021004a) (w 0x860048020803f 0xa5c48580eb035d 0x1ecc00f40258a3e 0x1e0421f88c6805b)))) (q (q (q (w 0x174444e845702b2 0xac425402f852e 0xf840358015001a 0x3600481ef071a) (w 0x94a015c01f005e 0xac3b8802f887e 0x29240168027003e 0xc28f80f28057)) (q (w 0xffc0a9402d848e 0xc242822d049a 0x15f42d385bd048e 0x16f444e802908d2) (w 0x3cc293838b005a 0x72014c2470006 0x1bc04a82470006 0x271200ec01f0022))) (q (q (w 0x642fc8691029e 0xa044828096805b 0x4642ac822d045e 0xc8c51e802301ee) (w 0x8e10e85a1012a 0x8c046800d005d 0x38c037801d0122 0x36004801f0022)) (q (w 0x91c008c0030081 0xac013800d003e 0x22c16f871c801b 0x8e004825c803b) (w 0x8c460401d803a 0x3400f801d087e 0x78c0a08046803b 0x9c39183fd000e)))))) (q (q (q (q (q (w 0x74253800d027e 0x10fc461401d803e 0x7c2e8801d0057 0x22a006c023001a) (w 0x154013401d85be 0x11cc259401d803a 0xa2200fc2970802 0x2a418c83b703aa)) (q (w 0xaec0be84e3028a 0x874259854f003e 0xa5c0528113099a 0x117c1fe800d13b2) (w 0x9c52081890012 0x4c00e83fd137a 0x24068401f801a 0xce004837c8063))) (q (q (w 0xa2201ac0090709 0x2439d403d8012 0x11600487848083 0x242004c00901b5) (w 0x21c34840478036 0xc607d80310076 0x7c3ab8047037d 0x4a4133404787fa)) (q (w 0xf2026c5a71252 0x6ac0d6817d03ae 0x1edc02283f280a3 0x11608d85810aa6) (w 0x155c10b822f0081 0xf443f085250252 0x1440318065008a 0x160410e82bb009a)))) (q (q (q (w 0x11c3c1811b052e 0x9c00687650bb2 0x156c2844045803e 0x9c403c83f3001e) (w 0x114353833904fe 0x9c10e80470b02 0x343b285d90006 0x3e00f82970f06)) (q (w 0x1d5c10c812b0169 0x147429386af0f4e 0x3c4f487e50f02 0x343b28003052e) (w 0x7c0f1801f0f06 0x6c5288042801f 0x6e013801f043a 0x13c00f8a510e89))) (q (q (w 0x9c10e800f0bb2 0xcbc16183f08087 0x149401e81d50766 0x152a022c5810a4e) (w 0x11e14b890b0252 0x60c03280451041 0xf40eb81a7035a 0x13409c80470a4e)) (q (w 0x3c2ec82bb0112 0x10c013821d052e 0x27f200dc01b0042 0xdb2021c3ad0a4a) (w 0xa5c2d3817d046e 0x92402e8a74808b 0x16040aa80690f6e 0xcb428580b480a3))))) (q (q (q (q (w 0x149c15d821902de 0xc3f2889d09ea 0x6c013821d052e 0x11b40e485d48037) (w 0x16f42d387dd0f4e 0xb5c1024055852e 0x192c028800100ca 0x11d423684f50ca2)) (q (w 0x169c15387a70fca 0x340b540018256 0x294406140518036 0x87400680a5001a) (w 0x15e00d800f004e 0x6a425a83d900f5 0x79413980370a06 0x128c27180570b7a))) (q (q (w 0x87409a80450eea 0xd402880050eaa 0xde013801b0006 0x155a028c00d0185) (w 0x8740c180510672 0x10e02182970b02 0x19411781d7012d 0x6ac40881a711ca)) (q (w 0x10c00740518b4e 0xdc10e804500a2 0x3400d80a5004e 0x3400d87630eee) (w 0x129c3b181350002 0x9c00d8003001a 0x176c3f04001806e 0x2942de80f30052)))) (q (q (q (w 0xc00684a70092 0x401b801b003e 0x3e009877c8003 0x4ea00dc1230121) (w 0xa6004814b0062 0xa4018c99d0159 0x13c0468185007e 0x34000801300de)) (q (w 0xb2014c027043a 0xb601882c7088a 0x87400080350856 0x400d80270052) (w 0x3400080ab003e 0x3400080b1000a 0x11142fc89c48003 0x4dc34d867d058e))) (q (q (w 0x1c7440b8a510222 0x9c014c729043a 0x34009801f0002 0x8c00680011486) (w 0x16d450880928003 0x115c169400d87c2 0xc2c075831b0b96 0x72c3c08021001a)) (q (w 0x43bf85d9004a 0xb7c38e87650ee2 0x93c020400d8046 0xc242ad83db02ce) (w 0xb542c083f107ee 0x20aa009c0010efe 0x5405c804b00b2 0xe4406891500ee)))))))) (q (q (q (q (w 0x2c2e540158012 0xec00a80eb07ce 0x4c3ab40098012 0x88c4ce86a70012) (w 0xaec09b81350f02 0x1c740138297043a 0x8c006859b05be 0x2616f820d002e)) (q (w 0x22005c0290e35 0x85a006c0010e4a 0x12bc15185590252 0x13d4026803d02c6) (w 0x15fc40b8047008a 0x1c006821d053a 0x12242ec800b0042 0x26013859b0012))) (q (q (w 0x2409c883d004d 0x9cc02a4009853a 0x42e880070e82 0x20ec37140078012) (w 0x8c00380010012 0x26011809a800f 0xff40048a49000d 0x1e0038877000e)) (q (w 0x22a004c4fb0035 0x22005c21d13aa 0x1c00d801d000e 0x8640fa89d28013) (w 0x1c7c4af80b30322 0xa7c01085010012 0xc10e801b003a 0x8c0038001004e)))) (q (q (q (w 0x282001c0070162 0x82000c0070002 0x4b43cc4009887a 0x1df443a8053059e) (w 0x4058803306c2 0x64017400d800e 0x240008505001a 0x600380030162)) (q (w 0x1c01380110011 0x400485d10056 0x8c00380b10006 0x2a001c3ef0003) (w 0x9c0038001000a 0x400280910046 0x278c0164009800e 0x14045800f043a))) (q (w 0xc0008027000e 0x90046 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2743900 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),Z2188,Z3319⟩,⟨(R u76 Z185 76),(R u32 (R u30 Z1515 30) 32),Z2420,Z3905⟩,⟨(R u76 Z548 76),Z1773,(R u101 (R u85 Z2746 85) 101),Z4039⟩,⟨Z943,(R u37 Z1959 37),(R u60 (R u57 Z2949 57) 60),Z4134⟩⟩,⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1202 32) 56),(R u110 (R u101 Z2304 101) 110),Z3489⟩,⟨Z371,Z1566,Z2511,Z3949⟩,⟨(R (R Z693 u46 46) u142 142),Z1811,(R u56 Z2812 56),Z4058⟩,⟨Z989,(R u101 Z1998 101),(R u60 (R u57 Z3003 57) 60),Z4161⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1316 92),(R u110 Z2369 110),Z3632⟩,⟨Z466,(R u37 (R u1 Z1672 1) 37),Z2594,Z3989⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1868 u108 108),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4090⟩,⟨(R u85 Z1062 85),Z2042,(R u57 Z3112 57),(R u85 Z1062 85)⟩⟩,⟨⟨Z141,(R u92 (R u76 Z1434 76) 92),(R u15 Z2389 15),Z3813⟩,⟨(R u76 Z500 76),Z1735,Z2646,Z4020⟩,⟨Z883,(R u101 Z1898 101),(R u121 Z2931 121),Z4113⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),(R (R Z3234 u64 64) u191 191),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1182,Z2207,Z3325⟩,⟨(R Z270 u5 5),(R u30 Z1525 30),Z2435,Z3911⟩,⟨(R u92 (R u76 Z597 76) 92),Z1787,(R u56 Z2766 56),Z4043⟩,⟨Z954,(R u37 Z1970 37),(R u57 Z2954 57),Z4140⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R u101 Z2313 101),Z3500⟩,⟨Z403,Z1592,Z2547,Z3953⟩,⟨(R u15 Z731 15),Z1818,Z2823,Z4064⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,(R u57 Z3013 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1362 u28 28) u155 155),(R u110 Z2373 110),Z3644⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u179 179),Z3996⟩,⟨(R u76 Z814 76),(R u37 Z1874 37),(R u57 Z2918 57),Z4094⟩,⟨(R u85 Z1068 85),Z2050,(R u121 Z3132 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1487 85),Z2394,Z3825⟩,⟨Z510,Z1752,Z2689,Z4024⟩,⟨Z903,(R u37 Z1906 37),(R u121 Z2936 121),Z4118⟩,⟨(R u21 Z1130 21),(R u121 Z2106 121),Z3257,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u32 Z1191 32) 56),(R Z2219 u108 108),Z3352⟩,⟨(R Z298 u69 69),(R u32 Z1557 32),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3917⟩,⟨Z618,Z1797,Z2778,Z4049⟩,⟨Z971,(R Z1983 u167 167),(R u121 Z2978 121),Z4146⟩⟩,⟨⟨(R u65 Z66 65),Z1256,(R u110 Z2358 110),Z3519⟩,⟨(R u1 Z408 1),(R (R Z1603 u79 79) u96 96),(R (R Z2565 u52 52) u178 178),Z3959⟩,⟨(R (R u15 Z745 15) u143 143),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2850,Z4082⟩,⟨(R u92 Z1026 92),Z2022,(R u121 Z3037 121),(R u92 Z1026 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1366 u28 28) u155 155),(R u110 Z2377 110),Z3665⟩,⟨(R u76 Z488 76),Z1723,Z2630,Z4002⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4102⟩,⟨Z1076,(R Z2060 u120 120),Z3158,Z1076⟩⟩,⟨⟨(R u76 Z175 76),(R u32 (R u30 Z1503 30) 32),(R u15 Z2400 15),Z3870⟩,⟨(R u15 Z529 15),Z1757,Z2700,Z4028⟩,⟨Z924,(R u110 (R u101 Z1933 101) 110),(R u121 Z2940 121),Z4124⟩,⟨(R u21 Z1142 21),(R (R (R Z2138 u44 44) u46 46) u170 170),Z3261,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1198 56),Z2276,Z3415⟩,⟨Z333,(R u32 (R u15 Z1561 15) 32),(R u110 Z2475 110),Z3944⟩,⟨(R (R Z670 u69 69) u79 79),Z1801,(R Z2802 u120 120),Z4054⟩,⟨Z983,(R u101 Z1988 101),(R u121 Z2982 121),Z4153⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),(R u110 Z2365 110),Z3525⟩,⟨(R u65 Z443 65),(R u32 (R u30 Z1620 30) 32),Z2590,Z3983⟩,⟨(R u32 (R u15 Z780 15) 32),Z1854,(R u56 Z2862 56),Z4086⟩,⟨(R u21 Z1044 21),Z2029,(R u121 Z3041 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1384,Z2383,Z3756⟩,⟨(R u76 Z496 76),Z1728,Z2642,Z4014⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R u57 Z2927 57),Z4107⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3211,(R u21 Z1083 21)⟩⟩,⟨⟨Z180,(R u32 (R u30 Z1511 30) 32),Z2411,Z3900⟩,⟨(R u76 Z541 76),Z1761,(R u37 (R u21 Z2720 21) 37),Z4034⟩,⟨Z930,(R u101 Z1937 101),(R u121 Z2944 121),Z4128⟩,⟨(R u85 Z1158 85),(R u110 Z2161 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1169 85),(R (R Z2191 u44 44) u171 171),Z3321⟩,⟨Z186,(R u32 (R u30 Z1516 30) 32),Z2425,Z3907⟩,⟨Z554,Z1774,Z2753,Z4040⟩,⟨Z944,(R u37 Z1960 37),(R u60 (R u57 Z2950 57) 60),Z4135⟩⟩,⟨⟨(R u1 Z38 1),Z1214,(R u110 (R u101 Z2307 101) 110),Z3491⟩,⟨Z400,(R u15 Z1569 15),(R u121 Z2516 121),Z3950⟩,⟨(R u110 Z715 110),Z1813,(R u56 Z2813 56),Z4059⟩,⟨Z990,(R u101 Z1999 101),(R u57 Z3010 57),Z4167⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1328 92),(R u110 Z2370 110),Z3635⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),Z2610,Z3991⟩,⟨Z792,(R Z1869 u108 108),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4091⟩,⟨(R u85 Z1064 85),Z2044,(R u57 Z3117 57),(R u85 Z1064 85)⟩⟩,⟨⟨Z151,(R (R (R u92 Z1442 92) u96 96) u124 124),Z2390,Z3816⟩,⟨(R u76 Z501 76),Z1749,Z2676,Z4021⟩,⟨Z896,(R u101 Z1901 101),(R u121 Z2932 121),Z4114⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),(R (R Z3235 u64 64) u191 191),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1187 32),Z2209,Z3327⟩,⟨Z284,Z1553,Z2444,Z3912⟩,⟨(R u92 (R u76 Z603 76) 92),Z1788,(R u56 Z2767 56),Z4044⟩,⟨Z956,(R u37 Z1971 37),(R u57 Z2955 57),Z4141⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1239 57),(R u101 Z2316 101),Z3501⟩,⟨Z404,Z1597,Z2560,Z3954⟩,⟨(R u15 Z734 15),Z1819,Z2824,Z4079⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2016,(R u57 Z3014 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1363 u28 28) u155 155),(R u110 Z2374 110),Z3645⟩,⟨(R Z480 u12 12),(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u179 179),Z3997⟩,⟨(R u76 Z816 76),(R u37 Z1876 37),(R u57 Z2919 57),Z4099⟩,⟨(R u85 Z1069 85),Z2052,(R u121 Z3137 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1493 85),(R u15 Z2395 15),Z3854⟩,⟨Z512,Z1753,(R (R Z2695 u120 120) u124 124),Z4025⟩,⟨Z904,(R u37 Z1908 37),(R u121 Z2937 121),Z4119⟩,⟨(R u21 Z1131 21),(R u121 Z2109 121),Z3258,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1192 56),(R Z2220 u108 108),Z3353⟩,⟨(R u15 Z305 15),(R u32 Z1558 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3941⟩,⟨(R Z643 u5 5),Z1798,Z2796,Z4051⟩,⟨Z979,(R u101 Z1985 101),(R u121 Z2979 121),Z4147⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),(R u110 Z2359 110),Z3521⟩,⟨(R u1 Z414 1),(R (R Z1604 u79 79) u96 96),Z2581,Z3960⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2853 u120 120),Z4083⟩,⟨(R u92 Z1033 92),(R u56 Z2023 56),(R u121 Z3038 121),(R u92 Z1033 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u92 Z1368 92),(R u110 Z2379 110),Z3668⟩,⟨(R u76 Z489 76),Z1724,Z2636,Z4004⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u57 Z2924 57),Z4103⟩,⟨(R u21 Z1077 21),(R Z2061 u120 120),(R u30 Z3167 30),(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u32 (R u30 Z1504 30) 32),(R u15 Z2401 15),Z3896⟩,⟨(R u15 Z530 15),Z1758,(R u37 (R u21 Z2710 21) 37),Z4029⟩,⟨Z925,(R u101 Z1934 101),(R u121 Z2941 121),Z4125⟩,⟨(R u21 Z1143 21),(R (R (R Z2140 u44 44) u46 46) u170 170),Z3262,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1199 32),(R u37 Z2290 37),Z3418⟩,⟨Z336,(R u32 Z1562 32),(R Z2486 u108 108),Z3945⟩,⟨Z671,Z1808,(R Z2803 u120 120),Z4055⟩,⟨Z984,(R u101 Z1995 101),(R u60 (R u57 Z3000 57) 60),Z4158⟩⟩,⟨⟨Z87,Z1288,(R u110 Z2366 110),Z3559⟩,⟨(R u65 Z446 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2591,Z3984⟩,⟨(R u15 Z781 15),(R Z1865 u108 108),(R u56 Z2869 56),Z4087⟩,⟨(R u21 Z1057 21),(R u56 Z2030 56),Z3105,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1393,Z2385,Z3769⟩,⟨(R u76 Z497 76),Z1729,Z2643,Z4016⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u57 Z2928 57),Z4108⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u57 Z2074 57),Z3231,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 (R u30 Z1512 30) 32),Z2413,Z3901⟩,⟨(R u76 Z542 76),Z1763,(R u101 (R u85 Z2736 85) 101),Z4036⟩,⟨Z936,(R u110 (R u101 Z1939 101) 110),(R u121 Z2945 121),Z4131⟩,⟨(R u85 Z1159 85),(R Z2167 u108 108),(R (R (R Z3316 u96 96) u120 120) u124 124),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),(R (R Z2193 u44 44) u171 171),Z3322⟩,⟨(R u76 Z187 76),(R u30 Z1519 30),(R Z2430 u79 79),Z3908⟩,⟨Z558,Z1782,(R u56 Z2764 56),Z4041⟩,⟨Z945,(R u37 Z1961 37),(R u57 Z2951 57),Z4136⟩⟩,⟨⟨(R u1 Z43 1),Z1220,(R u110 (R u101 Z2310 101) 110),Z3495⟩,⟨Z401,Z1571,Z2537,Z3951⟩,⟨(R Z718 u94 94),Z1814,(R u56 Z2814 56),Z4060⟩,⟨Z992,(R u101 Z2000 101),(R u57 Z3011 57),Z992⟩⟩,⟨⟨(R u1 Z102 1),(R Z1339 u94 94),(R u110 Z2371 110),Z3639⟩,⟨Z477,(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u179 179),Z3992⟩,⟨(R u32 Z793 32),(R Z1870 u108 108),(R u57 Z2915 57),Z4092⟩,⟨(R u85 Z1065 85),Z2046,(R u57 Z3118 57),(R u85 Z1065 85)⟩⟩,⟨⟨Z157,(R u30 (R u21 Z1449 21) 30),(R u15 Z2391 15),Z3817⟩,⟨Z504,Z1750,Z2677,Z4022⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121),Z4115⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R (R Z3236 u64 64) u191 191),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 Z1189 56),(R Z2217 u108 108),Z3328⟩,⟨Z287,(R u32 Z1554 32),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3913⟩,⟨(R u92 (R u76 Z605 76) 92),Z1791,(R u56 Z2768 56),Z4045⟩,⟨Z959,(R u37 Z1972 37),(R u57 Z2956 57),Z4142⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1248 57),(R u101 Z2317 101),Z3505⟩,⟨Z405,(R (R Z1600 u79 79) u96 96),(R (R Z2562 u52 52) u178 178),Z3955⟩,⟨(R u15 Z736 15),Z1822,Z2832,Z4080⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u56 Z2017 56),(R u57 Z3015 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1364 u28 28) u155 155),(R u110 Z2375 110),Z3651⟩,⟨(R Z483 u12 12),(R u101 (R u65 Z1704 65) 101),Z2625,Z3998⟩,⟨Z818,(R u37 Z1879 37),(R u57 Z2921 57),Z4100⟩,⟨(R u85 Z1073 85),Z2055,(R u121 Z3143 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1496 u94 94),(R u15 Z2398 15),Z3866⟩,⟨(R u15 Z524 15),Z1754,(R (R Z2698 u120 120) u124 124),Z4026⟩,⟨Z908,(R u37 Z1911 37),(R u121 Z2938 121),Z4122⟩,⟨(R u21 Z1133 21),Z2112,Z3259,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1193 32),(R Z2221 u108 108),Z3378⟩,⟨(R u15 Z308 15),(R u32 (R u15 Z1559 15) 32),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3942⟩,⟨Z651,Z1799,Z2797,Z4052⟩,⟨Z980,(R u101 Z1986 101),(R u121 Z2980 121),Z4149⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),(R u110 Z2361 110),Z3522⟩,⟨(R u65 Z434 65),(R u32 (R u30 Z1608 30) 32),Z2588,Z3981⟩,⟨(R (R u15 Z749 15) u143 143),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2855 u120 120),Z4084⟩,⟨(R u92 Z1035 92),(R u56 Z2025 56),(R u121 Z3039 121),(R u92 Z1035 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1372 92),(R u110 Z2380 110),Z3670⟩,⟨Z492,Z1726,Z2639,Z4007⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R u57 Z2925 57),Z4104⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2064,(R (R (R Z3179 u46 46) u64 64) u190 190),(R u30 (R u21 Z1078 21) 30)⟩⟩,⟨⟨(R u76 Z178 76),(R u30 Z1507 30),(R u15 Z2402 15),Z3898⟩,⟨(R u15 Z531 15),Z1759,(R u37 (R u21 Z2716 21) 37),Z4032⟩,⟨Z928,(R u101 Z1935 101),(R u121 Z2942 121),Z4126⟩,⟨(R u21 Z1144 21),(R (R Z2141 u44 44) u170 170),Z3263,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u32 Z1200 32) 56),(R u37 Z2291 37),Z3420⟩,⟨(R (R Z350 u69 69) u79 79),(R u32 (R u15 Z1563 15) 32),Z2488,Z3947⟩,⟨(R u30 Z677 30),Z1809,Z2806,Z4056⟩,⟨Z985,(R u101 Z1996 101),(R u60 (R u57 Z3001 57) 60),Z4159⟩⟩,⟨⟨Z88,(R u30 Z1305 30),(R u110 Z2367 110),Z3602⟩,⟨Z455,Z1659,Z2592,Z3985⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1866 u108 108),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4088⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2031 56),(R u57 Z3106 57),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u76 Z1423 76) 92),(R u15 Z2386 15),Z3773⟩,⟨(R u76 Z498 76),Z1732,Z2644,Z4017⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R (R u57 Z2929 57) u185 185),Z4109⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191),(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u32 (R u30 Z1513 30) 32),Z2414,Z3902⟩,⟨(R u76 Z546 76),Z1765,(R u101 (R u85 Z2742 85) 101),Z4037⟩,⟨Z941,(R u110 (R u101 Z1940 101) 110),(R u60 (R u57 Z2947 57) 60),Z4132⟩,⟨(R u85 Z1166 85),Z2170,Z3317,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1171 85),(R (R Z2194 u44 44) u171 171),Z3323⟩,⟨Z190,(R u30 Z1520 30),(R Z2432 u79 79),Z3909⟩,⟨(R u92 (R u76 Z594 76) 92),Z1785,(R u56 Z2765 56),Z4042⟩,⟨Z946,(R u37 Z1969 37),(R u57 Z2952 57),Z4139⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1230 u96 96) u120 120),(R u110 (R u101 Z2311 101) 110),Z3496⟩,⟨Z402,(R u15 Z1572 15),Z2541,Z3952⟩,⟨(R u15 Z730 15),Z1817,(R u56 Z2815 56),Z4063⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2009,(R u57 Z3012 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),Z1341,(R u110 Z2372 110),Z3641⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u179 179),Z3994⟩,⟨(R u32 Z797 32),(R u37 Z1873 37),(R u57 Z2916 57),Z4093⟩,⟨(R u85 Z1066 85),Z2048,Z3129,(R u85 Z1066 85)⟩⟩,⟨⟨Z160,(R u30 (R u21 Z1452 21) 30),(R u15 Z2392 15),Z3823⟩,⟨Z505,Z1751,Z2683,Z4023⟩,⟨Z899,Z1905,(R u121 Z2935 121),Z4117⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),Z3246,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1190 32),(R Z2218 u108 108),Z3351⟩,⟨Z288,(R u32 (R u15 Z1556 15) 32),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3916⟩,⟨(R (R u76 Z613 76) u108 108),Z1796,Z2770,Z4048⟩,⟨Z962,(R u37 Z1974 37),(R u121 Z2977 121),Z4143⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1251 57),(R u110 Z2356 110),Z3517⟩,⟨Z406,(R (R Z1602 u79 79) u96 96),(R (R Z2563 u52 52) u178 178),Z3956⟩,⟨(R u15 Z743 15),Z1831,Z2849,Z4081⟩,⟨(R u92 Z1024 92),(R u56 Z2019 56),(R u121 Z3036 121),(R u92 Z1024 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1365 u28 28) u155 155),(R u110 Z2376 110),Z3661⟩,⟨(R u76 Z486 76),Z1712,Z2626,Z4000⟩,⟨(R u76 Z821 76),(R u37 Z1882 37),(R u57 Z2922 57),Z4101⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2058 u120 120),(R u121 Z3144 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z174,(R u32 (R u30 Z1501 30) 32),Z2399,Z3868⟩,⟨Z528,Z1755,(R (R Z2699 u120 120) u124 124),Z4027⟩,⟨Z922,(R u101 Z1932 101),(R u121 Z2939 121),Z4123⟩,⟨(R u21 Z1141 21),Z2117,Z3260,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u32 Z1197 32) 56),Z2222,Z3412⟩,⟨(R u15 Z317 15),(R u32 Z1560 32),(R u110 Z2464 110),Z3943⟩,⟨(R (R Z668 u69 69) u79 79),Z1800,Z2798,Z4053⟩,⟨Z982,(R u101 Z1987 101),(R u121 Z2981 121),Z4152⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),(R u110 Z2362 110),Z3524⟩,⟨(R u65 Z440 65),(R u32 (R u30 Z1609 30) 32),Z2589,Z3982⟩,⟨Z777,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2856 u120 120),Z4085⟩,⟨Z1038,(R u56 Z2028 56),(R u121 Z3040 121),Z1038⟩⟩,⟨⟨(R u65 Z127 65),Z1381,Z2382,Z3689⟩,⟨Z495,Z1727,Z2641,Z4008⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u57 Z2926 57),Z4105⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u57 Z2067 57),(R Z3206 u94 94),(R u30 (R u21 Z1081 21) 30)⟩⟩,⟨⟨Z179,(R u30 Z1510 30),Z2409,Z3899⟩,⟨Z532,Z1760,(R u37 (R u21 Z2719 21) 37),Z4033⟩,⟨Z929,(R u110 (R u101 Z1936 101) 110),(R u121 Z2943 121),Z4127⟩,⟨(R Z1154 u151 151),(R (R (R Z2143 u44 44) u46 46) u170 170),Z3293,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1201 56),(R (R Z2299 u46 46) u173 173),Z3447⟩,⟨(R (R Z352 u69 69) u79 79),(R u15 Z1565 15),(R u57 Z2490 57),Z3948⟩,⟨(R u30 Z683 30),Z1810,(R u56 Z2811 56),Z4057⟩,⟨Z988,(R u101 Z1997 101),(R u60 (R u57 Z3002 57) 60),Z4160⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1312 u28 28) u154 154),(R u110 Z2368 110),Z3613⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),Z2593,Z3986⟩,⟨(R u15 Z786 15),Z1867,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4089⟩,⟨(R u85 Z1060 85),Z2033,(R u57 Z3111 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R u92 (R u76 Z1428 76) 92),Z2388,Z3774⟩,⟨(R u76 Z499 76),Z1734,Z2645,Z4018⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),(R u121 Z2930 121),Z4112⟩,⟨(R u85 Z1105 85),(R u57 Z2080 57),(R (R Z3233 u64 64) u191 191),(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u32 (R u30 Z1514 30) 32),Z2416,Z3904⟩,⟨(R u76 Z547 76),Z1770,(R u101 (R u85 Z2745 85) 101),Z4038⟩,⟨Z942,Z1958,(R u60 (R u57 Z2948 57) 60),Z4133⟩,⟨(R u85 Z1167 85),Z2183,Z3318,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
