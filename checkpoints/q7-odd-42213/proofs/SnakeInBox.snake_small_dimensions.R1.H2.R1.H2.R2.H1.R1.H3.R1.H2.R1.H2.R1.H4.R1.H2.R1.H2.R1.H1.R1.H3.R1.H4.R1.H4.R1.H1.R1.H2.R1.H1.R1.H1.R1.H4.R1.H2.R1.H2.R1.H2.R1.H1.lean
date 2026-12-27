import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 103916332548268) (lf 7047274537) (lf 1867876)) (node (lf 5704425491) (lf 14832771277) (lf 9445818464107210014928) (lf 5704425491)) (node (lf 125906229469349) (lf 9003002018649834406036) (lf 8523833435) (lf 125906229469349)) (node (lf 12819226791) (lf 12913153249393756520526) (lf 3326247) (lf 12819226791))) (node (node (lf 13221568645) (lf 5704884293) (lf 68727060930637) (lf 125359358771296)) (node (lf 1237127) (lf 14966989007) (lf 811059) (lf 1237127)) (node (lf 1384489) (lf 9076798002144061472918) (lf 9445872513900345131228) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 17114587343) (lf 3260747) (lf 91882494582086001678942224))) (node (node (lf 11208417415) (lf 6912925767) (lf 1080994217999302828) (lf 11208417415)) (node (lf 972878685320413320) (lf 7584096337) (lf 1859763) (lf 972878685320413320)) (node (lf 163831125229612) (lf 6510321755) (lf 9445881521099733975230) (lf 163831125229612)) (node (lf 9002857885867424759972) (lf 15504023779) (lf 3342703) (lf 9002857885867424759972))) (node (node (lf 9731956871) (lf 57179302821896) (lf 132507192058031) (lf 9731956871)) (node (lf 794657) (lf 6107619411) (lf 16443547861) (lf 794657)) (node (lf 15906250925) (lf 139103322218715) (lf 3260675) (lf 15906250925)) (node (lf 499771) (lf 4353927054535982596166) (lf 125355600674856) (lf 499771)))) (node (node (node (lf 1204357) (lf 8523341871) (lf 925801) (lf 2080894)) (node (lf 46732801122309) (lf 15906611405) (lf 9445818464106941382832) (lf 46732801122309)) (node (lf 810742502202318980) (lf 1761367) (lf 16980599003) (lf 810742502202318980)) (node (lf 16040452239) (lf 140202833862875) (lf 3309867) (lf 16040452239))) (node (node (lf 7231862348606289805445) (lf 6778560517) (lf 68726792429613) (lf 139653010145376)) (node (lf 10805764233) (lf 16040714439) (lf 2056437) (lf 10805764233)) (node (lf 468400752277372936) (lf 15101272279) (lf 9335178535360133824700) (lf 468400752277372936)) (node (lf 3557187603) (lf 53332622934096) (lf 3211601) (lf 3557187603))) (node (node (lf 1122313) (lf 127008023109831) (lf 69826572574823) (lf 1122313)) (node (lf 6241394709) (lf 101553901350691461298487312) (lf 958565) (lf 6241394709)) (node (lf 1417261) (lf 53332555767885) (lf 141304359002353) (lf 1417261)) (node (lf 9002857885867424645268) (lf 4280131071041755430980) (lf 3309947) (lf 9002857885867424645268))) (node (node (lf 13892968591) (lf 1695949) (lf 140203773452495) (lf 13892968591)) (node (lf 15100813457) (lf 14295916691) (lf 974951) (lf 15100813457)) (node (lf 12684992653) (lf 139103322218701) (lf 3350935) (lf 12684992653)) (node (lf 8389107771) (lf 9076870068535266394310) (lf 139649252048936) (lf 8389107771)))) (node (node (node (lf 2483101701) (lf 139650796044462) (lf 132506789404901) (lf 131955623329876)) (node (lf 12147925125) (lf 7449747535) (lf 958515) (lf 12147925125)) (node (lf 1324083581899038726) (lf 423386199232135190) (lf 2072701) (lf 1324083581899038726)) (node (lf 7583703087) (lf 15101321431) (lf 3277119) (lf 7583703087))) (node (node (lf 4764803079) (lf 125908377247941) (lf 139104396091621) (lf 139653278580836)) (node (lf 12416360585) (lf 16040714383) (lf 2056439) (lf 12416360585)) (node (lf 6789194545579406164104) (lf 8255152219) (lf 69826438225983) (lf 6789194545579406164104)) (node (lf 1482805) (lf 9445746397716005191888) (lf 3309923) (lf 1482805))) (node (node (lf 9731907719) (lf 126457663250566) (lf 69826572574767) (lf 9731907719)) (node (lf 414364153214615564) (lf 132506252353741) (lf 8389566549) (lf 414364153214615564)) (node (lf 7315267629) (lf 6510321741) (lf 141304291885296) (lf 7315267629)) (node (lf 4228358203) (lf 130307497435301) (lf 126453501706256) (lf 4228358203))) (node (node (lf 1204243) (lf 1679437) (lf 1144046262788145326) (lf 1204243)) (node (lf 55528894308389) (lf 51132995510293) (lf 7986798679) (lf 55528894308389)) (node (lf 4228259887) (lf 1826911) (lf 3326231) (lf 4228259887)) (node (lf 499757) (lf 9076870067985174806694) (lf 125356405981236) (lf 499757)))) (node (node (node (lf 4630814725) (lf 4161241120) (lf 131957033582760) (lf 125358687682646)) (node (lf 1237015) (lf 7449862223) (lf 1007715) (lf 1237015)) (node (lf 127004935774343) (lf 9076798002144061571270) (lf 563017030879117372) (lf 127004935774343)) (node (lf 3288670225) (lf 140202699612375) (lf 3227973) (lf 3288670225))) (node (node (lf 10134560903) (lf 116561924366468) (lf 139104396091565) (lf 139654083887216)) (node (lf 972865490509791368) (lf 62128917192783) (lf 2056419) (lf 972865490509791368)) (node (lf 8560118009301034123400) (lf 9224371956933029675162) (lf 572024230268092478) (lf 8560118009301034123400)) (node (lf 522446697188851732) (lf 9445746397715736690848) (lf 3342701) (lf 522446697188851732))) (node (node (lf 11342520453) (lf 7047094343) (lf 13503584177088541343790) (lf 11342520453)) (node (lf 999903581619536014) (lf 1728595) (lf 7852433461) (lf 999903581619536014)) (node (lf 7315365933) (lf 8389369941) (lf 3187075) (lf 7315365933)) (node (lf 12685107355) (lf 9003056068993060733092) (lf 1376296) (lf 12685107355))) (node (node (lf 3422740499) (lf 6241755205) (lf 508967238281003056) (lf 3422740499)) (node (lf 10773348927599370608644) (lf 522468140014665748) (lf 2056315) (lf 10773348927599370608644)) (node (lf 7449600047) (lf 69825498701911) (lf 3211559) (lf 7449600047)) (node (lf 68723570810925) (lf 7047274597) (lf 139650057355316) (lf 68723570810925))))) (node (node (node (node (lf 155655) (lf 138551150198956) (lf 7584161893) (lf 1884262)) (node (lf 46732801122323) (lf 15906513101) (lf 9445818464107210014896) (lf 46732801122323)) (node (lf 125905424130181) (lf 9002984002601856041108) (lf 8523833403) (lf 125905424130181)) (node (lf 11745419407) (lf 12913288357932669026382) (lf 3162411) (lf 11745419407))) (node (node (lf 13221601413) (lf 6778626117) (lf 68727060930605) (lf 126458870415456)) (node (lf 1761431) (lf 16040730831) (lf 679987) (lf 1761431)) (node (lf 22542605918217) (lf 9076798001593970114710) (lf 9445872513900345131196) (lf 22542605918217)) (node (lf 132503030849705) (lf 1843297) (lf 3293515) (lf 132503030849705))) (node (node (lf 13355901063) (lf 5839052807) (lf 1135039063399170220) (lf 13355901063)) (node (lf 1270064576834265106) (lf 6510223377) (lf 1728691) (lf 1270064576834265106)) (node (lf 1433773) (lf 68725718605909) (lf 9445881521099197104318) (lf 1433773)) (node (lf 9002857885867424759956) (lf 1876069) (lf 3252619) (lf 9002857885867424759956))) (node (node (lf 13892722831) (lf 57179973926920) (lf 140203907735759) (lf 13892722831)) (node (lf 6509830161) (lf 5839151123) (lf 16443547829) (lf 6509830161)) (node (lf 12684992677) (lf 139103053766869) (lf 3293443) (lf 12684992677)) (node (lf 8389107771) (lf 4353927054535982596134) (lf 126455112319016) (lf 8389107771)))) (node (node (node (lf 1204359) (lf 1432213954964701230) (lf 7584161833) (lf 117661971955796)) (node (lf 12147925139) (lf 1695823) (lf 9445818463007429755056) (lf 12147925139)) (node (lf 1368103) (lf 52232641470535) (lf 16980598971) (lf 1368103)) (node (lf 1450033) (lf 15101321435) (lf 3326251) (lf 1450033))) (node (node (lf 1105927) (lf 55531042086981) (lf 13429734148748914294828) (lf 126459138850916)) (node (lf 12416376969) (lf 13893165199) (lf 2007267) (lf 12416376969)) (node (lf 468400752277356552) (lf 15101272277) (lf 9445872510601273245884) (lf 468400752277356552)) (node (lf 1378133375302656018) (lf 53332622934048) (lf 3277149) (lf 1378133375302656018))) (node (node (lf 2751537159) (lf 127007486173319) (lf 62129856897103) (lf 2751537159)) (node (lf 6241624097) (lf 132506252353743) (lf 958549) (lf 6241624097)) (node (lf 3288703013) (lf 68725987057749) (lf 141304359002337) (lf 3288703013)) (node (lf 12416622761) (lf 4280131071041755430948) (lf 92368640737296) (lf 12416622761))) (node (node (lf 7674566190327676371080) (lf 1794253) (lf 140203773452463) (lf 7674566190327676371080)) (node (lf 1351717) (lf 14698602707) (lf 974935) (lf 1351717)) (node (lf 15906349229) (lf 139103053717709) (lf 3227927) (lf 15906349229)) (node (lf 4094074925) (lf 9076870068535266394278) (lf 1474612) (lf 4094074925)))) (node (node (node (lf 4630585349) (lf 4228358193) (lf 128108608659625) (lf 138552693194836)) (node (lf 14295408773) (lf 6375989319) (lf 1007735) (lf 14295408773)) (node (lf 1324114368627269638) (lf 531476438915366934) (lf 563017031416119388) (lf 1324114368627269638)) (node (lf 3288703017) (lf 140202833862863) (lf 3326271) (lf 3288703017))) (node (node (lf 2617434119) (lf 117111747289221) (lf 132507057823949) (lf 138553901154406)) (node (lf 14564139169) (lf 1712209) (lf 2023651) (lf 14564139169)) (node (lf 8560118009301034123428) (lf 6376087635) (lf 572024230805094494) (lf 8560118009301034123428)) (node (lf 270245118056103956) (lf 8302034753247350751392) (lf 3178861) (lf 270245118056103956))) (node (node (lf 92918464454791) (lf 5436399685) (lf 69826438291535) (lf 92918464454791)) (node (lf 414364152811913228) (lf 123709085556881) (lf 8389566517) (lf 414364152811913228)) (node (lf 4094009381) (lf 8389402717) (lf 141304291786976) (lf 4094009381)) (node (lf 8254890043) (lf 9003074085041039229124) (lf 138548129792016) (lf 8254890043))) (node (node (lf 1543675923) (lf 5436448837) (lf 1974385) (lf 1543675923)) (node (lf 55528894341157) (lf 522468140014780484) (lf 17114783975) (lf 55528894341157)) (node (lf 7449485359) (lf 53332690034775) (lf 3277083) (lf 7449485359)) (node (lf 8389107757) (lf 1908841) (lf 126455917625396) (lf 8389107757)))) (node (node (node (lf 9463472261) (lf 4161142816) (lf 1941613) (lf 126458199326806)) (node (lf 152833659912198) (lf 7449731087) (lf 1007699) (lf 152833659912198)) (node (lf 127005338427527) (lf 8191327264458147414166) (lf 563013732344234044) (lf 127005338427527)) (node (lf 7583703081) (lf 17114587355) (lf 3162443) (lf 7583703081))) (node (node (lf 11208302727) (lf 125358017388676) (lf 132507057627309) (lf 139654889193596)) (node (lf 972878685320429716) (lf 6510223437) (lf 2056403) (lf 972878685320429716)) (node (lf 8560118009301034107016) (lf 1810525) (lf 572022031244836926) (lf 8560118009301034107016)) (node (lf 522450545680875540) (lf 9445746396616225063072) (lf 3211631) (lf 522450545680875540))) (node (node (lf 11342585993) (lf 7047094341) (lf 13503584176538181550126) (lf 11342585993)) (node (lf 1318945) (lf 5839167571) (lf 16980549861) (lf 1318945)) (node (lf 7315234829) (lf 8389369933) (lf 3195139) (lf 7315234829)) (node (lf 12819325083) (lf 9003074083391570215076) (lf 116559507521576) (lf 12819325083))) (node (node (lf 14161240211) (lf 7315497029) (lf 508967238012370992) (lf 14161240211)) (node (lf 99517413531813) (lf 121510330671253) (lf 8523849851) (lf 99517413531813)) (node (lf 11879702695) (lf 69825498701903) (lf 3227943) (lf 11879702695)) (node (lf 8389107765) (lf 7584161895) (lf 1736788) (lf 8389107765))))) (node (node (node (node (lf 141838207991812) (lf 1564735) (lf 860261) (lf 1966192)) (node (lf 5704425477) (lf 14832738501) (lf 8892402629997261095088) (lf 5704425477)) (node (lf 125906229502117) (lf 9003002017000365523092) (lf 13946306041455445753914) (lf 125906229502117)) (node (lf 16040452263) (lf 12913288357382577635406) (lf 3244331) (lf 16040452263))) (node (node (lf 13221666949) (lf 6778691653) (lf 62129722466349) (lf 131956428636256)) (node (lf 14429642887) (lf 14027448463) (lf 4501537042519412064306) (lf 14429642887)) (node (lf 468400752277372964) (lf 123709622509781) (lf 9445872513900345000124) (lf 468400752277372964)) (node (lf 132503030833321) (lf 53332690051153) (lf 3342667) (lf 132503030833321))) (node (node (lf 13356032135) (lf 56630687948871) (lf 1135037413527748780) (lf 13356032135)) (node (lf 119859250946194) (lf 7583965201) (lf 9224480056518695862450) (lf 119859250946194)) (node (lf 1532079) (lf 6241869909) (lf 9445881518900173848766) (lf 1532079)) (node (lf 9002839869819446395028) (lf 59930162520101) (lf 3187075) (lf 9002839869819446395028))) (node (node (lf 11745222791) (lf 57179973910536) (lf 140203907735727) (lf 11745222791)) (node (lf 1319057) (lf 14430150867) (lf 16443416757) (lf 1319057)) (node (lf 11611185293) (lf 123709890928845) (lf 3318163) (lf 11611185293)) (node (lf 4094124085) (lf 4353900032388126785574) (lf 131952670539816) (lf 4094124085)))) (node (node (node (lf 9798992004) (lf 17114325179) (lf 7584161833) (lf 123159530176596)) (node (lf 14295408787) (lf 5436465223) (lf 1007733) (lf 14295408787)) (node (lf 56628003282983) (lf 52232641372183) (lf 17114816731) (lf 56628003282983)) (node (lf 3288719401) (lf 123710025162959) (lf 3326257) (lf 3288719401))) (node (node (lf 1543577607) (lf 55531042021381) (lf 13429788193594314162220) (lf 131956697071716)) (node (lf 14563860617) (lf 16040845519) (lf 2007251) (lf 14563860617)) (node (lf 101716705222823) (lf 123159866687700) (lf 2089087) (lf 101716705222823)) (node (lf 12550840499) (lf 53332622835744) (lf 3211615) (lf 12550840499))) (node (node (lf 2751537157) (lf 127008023044231) (lf 62129856897071) (lf 2751537157)) (node (lf 6241624085) (lf 123709085573265) (lf 958517) (lf 6241624085)) (node (lf 4094042157) (lf 6510321749) (lf 141304358904033) (lf 4094042157)) (node (lf 12416614568) (lf 4280113054993776934948) (lf 1179664) (lf 12416614568))) (node (node (lf 7674638256168252850316) (lf 1794255) (lf 131407143362735) (lf 7674638256168252850316)) (node (lf 29140078370853) (lf 14430134419) (lf 8523800679) (lf 29140078370853)) (node (lf 1433647) (lf 1008927827197329612) (lf 3277079) (lf 1433647)) (node (lf 499765) (lf 8781695141208057757862) (lf 117659824472116) (lf 499765)))) (node (node (node (lf 2483200005) (lf 4094042145) (lf 132506789404841) (lf 139652204838996)) (node (lf 14295670933) (lf 7449731143) (lf 974931) (lf 14295670933)) (node (lf 96218610196615) (lf 531472590289027094) (lf 563017031416119356) (lf 96218610196615)) (node (lf 3288702993) (lf 15101321423) (lf 3350935) (lf 3288702993))) (node (node (lf 4764917767) (lf 125907840311429) (lf 132507057823917) (lf 139653412798566)) (node (lf 14564139145) (lf 6510223439) (lf 2023635) (lf 14564139145)) (node (lf 8560081976655523119240) (lf 14967087323) (lf 572024230805094462) (lf 8560081976655523119240)) (node (lf 522450545680990244) (lf 9445746397716005191840) (lf 3244397) (lf 522450545680990244))) (node (node (lf 11342520455) (lf 7047012421) (lf 69826438291503) (lf 11342520455)) (node (lf 855771900466610318) (lf 132506252353681) (lf 7852564565) (lf 855771900466610318)) (node (lf 3020201997) (lf 68725718556749) (lf 141304157569248) (lf 3020201997)) (node (lf 8254906427) (lf 9003074085041039229092) (lf 139647641436176) (lf 8254906427))) (node (node (lf 3422724115) (lf 6241787981) (lf 62129856946225) (lf 3422724115)) (node (lf 55528894275589) (lf 522468140014780436) (lf 17114783959) (lf 55528894275589)) (node (lf 4228243495) (lf 69825498701915) (lf 3309861) (lf 4228243495)) (node (lf 1024061) (lf 62129454243941) (lf 131953475846196) (lf 1024061)))) (node (node (node (lf 10000343173) (lf 4026925088) (lf 68727060930661) (lf 131955757547606)) (node (lf 1237139) (lf 4058707078566841466894) (lf 1007667) (lf 1237139)) (node (lf 95668787273862) (lf 9076798002144061571222) (lf 141304224653501) (lf 95668787273862)) (node (lf 62125695639569) (lf 140202699579599) (lf 3195211) (lf 62125695639569))) (node (node (lf 13355786375) (lf 1630279) (lf 139104127590605) (lf 13355786375)) (node (lf 972878684649324680) (lf 7583965261) (lf 2056371) (lf 972878684649324680)) (node (lf 385069) (lf 53332555817045) (lf 9445881521099734106334) (lf 385069)) (node (lf 103915996881045) (lf 6913040483) (lf 3285391) (lf 103915996881045))) (node (node (lf 112709673787525) (lf 5436383241) (lf 140203907735783) (lf 112709673787525)) (node (lf 270353) (lf 6107603027) (lf 16980549845) (lf 270353)) (node (lf 11879686309) (lf 105181121531399715726983244) (lf 3227907) (lf 11879686309)) (node (lf 1548349) (lf 9003074085041038983332) (lf 117659019165736) (lf 1548349))) (node (node (lf 1220629) (lf 7315628109) (lf 508966138500743216) (lf 1220629)) (node (lf 125905692598437) (lf 9003002018649834406084) (lf 8389615707) (lf 125905692598437)) (node (lf 12819243183) (lf 69825364451415) (lf 3260711) (lf 12819243183)) (node (lf 139100906021045) (lf 7584161895) (lf 1753174) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 8523341883) (lf 7047258153) (lf 2064508)) (node (lf 5704687637) (lf 15906480325) (lf 9445818464107209818288) (lf 5704687637)) (node (lf 125906229436549) (lf 9003002018649834291348) (lf 17114833147) (lf 125906229436549)) (node (lf 16040583343) (lf 123710025195735) (lf 3260715) (lf 16040583343))) (node (node (lf 13221798021) (lf 5704818693) (lf 68726792429645) (lf 138553498501216)) (node (lf 14429642899) (lf 14966972615) (lf 2023669) (lf 14429642899)) (node (lf 468396903785332744) (lf 14564384981) (lf 9445872513899808129212) (lf 468396903785332744)) (node (lf 3959857203) (lf 53332689952801) (lf 3178833) (lf 3959857203))) (node (node (lf 7305658333200028598407) (lf 56630687883271) (lf 1957999) (lf 7305658333200028598407)) (node (lf 4093911061) (lf 62128917192721) (lf 1024117) (lf 4093911061)) (node (lf 12483674284) (lf 8389369947) (lf 9408965512754617893054) (lf 12483674284)) (node (lf 9002857884217955877012) (lf 59930162274341) (lf 3219847) (lf 9002857884217955877012))) (node (node (lf 13892706439) (lf 181425459019852) (lf 132507191861423) (lf 13892706439)) (node (lf 1843361) (lf 14698586323) (lf 1040503) (lf 1843361)) (node (lf 15906218149) (lf 139103322218709) (lf 3326211) (lf 15906218149)) (node (lf 68723570860085) (lf 4353927054535982366758) (lf 138549740404776) (lf 68723570860085)))) (node (node (node (lf 1409359877) (lf 17114325167) (lf 860201) (lf 125358553464916)) (node (lf 117110136283283) (lf 6376005711) (lf 958547) (lf 117110136283283)) (node (lf 56627600613383) (lf 531476438915366982) (lf 17114816699) (lf 56627600613383)) (node (lf 62125695688745) (lf 140202833862871) (lf 3309875) (lf 62125695688745))) (node (node (lf 2617319431) (lf 11953940565911115702276) (lf 13429788191944442740780) (lf 138553766936676)) (node (lf 12416458901) (lf 14966972559) (lf 2007219) (lf 12416458901)) (node (lf 128105521160359) (lf 6376104027) (lf 69827243663455) (lf 128105521160359)) (node (lf 12148170899) (lf 53332488618016) (lf 3318163) (lf 12148170899))) (node (node (lf 2751602697) (lf 117661570228358) (lf 69826572574799) (lf 2751602697)) (node (lf 270233571573268492) (lf 132505178595473) (lf 8389566565) (lf 270233571573268492)) (node (lf 3288702989) (lf 68725987057741) (lf 141304224686305) (lf 3288702989)) (node (lf 1531963) (lf 4280131071041755185188) (lf 125353990062096) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 14631420108) (lf 1080995317645164718) (lf 7674638256168252850312)) (node (lf 29139809902597) (lf 1744981) (lf 8523800663) (lf 29139809902597)) (node (lf 3288719399) (lf 1135028616763703500) (lf 3293463) (lf 3288719399)) (node (lf 8389107765) (lf 9076870068535266164902) (lf 123157382692916) (lf 8389107765)))) (node (node (node (lf 4630683653) (lf 4161241136) (lf 132506789388457) (lf 123159664394326)) (node (lf 117110136283269) (lf 5302181903) (lf 974899) (lf 117110136283269)) (node (lf 127005338443943) (lf 531476438915268630) (lf 563017031415988284) (lf 127005338443943)) (node (lf 7583703085) (lf 17114603743) (lf 3178821) (lf 7583703085))) (node (node (lf 4765048839) (lf 125908377182341) (lf 139104396091597) (lf 138554572243056)) (node (lf 828750302433935496) (lf 7583965263) (lf 2023603) (lf 828750302433935496)) (node (lf 8560118005452542083208) (lf 14698569883) (lf 572024230804963390) (lf 8560118005452542083208)) (node (lf 522450545680990228) (lf 9445746397716005126304) (lf 3309933) (lf 522450545680990228))) (node (node (lf 9731907717) (lf 4765294601) (lf 13503521126143398363182) (lf 9731907717)) (node (lf 999887088542466190) (lf 1080978823360118928) (lf 7852564533) (lf 999887088542466190)) (node (lf 7315234853) (lf 6241820749) (lf 3162371) (lf 7315234853)) (node (lf 12819341499) (lf 8707908163813707907236) (lf 98967321215016) (lf 12819341499))) (node (node (lf 1812127763) (lf 7315529805) (lf 508967238281003088) (lf 1812127763)) (node (lf 10773348923201055662084) (lf 522464291522641940) (lf 16577781975) (lf 10773348923201055662084)) (node (lf 7449468967) (lf 53332690001999) (lf 3326245) (lf 7449468967)) (node (lf 4094074925) (lf 7047274597) (lf 138550545711156) (lf 4094074925)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 62129722662957) (lf 139652339056726)) (node (lf 14429642899) (lf 14027448519) (lf 811091) (lf 14429642899)) (node (lf 126455515504774) (lf 9076770979996205891734) (lf 139104127525053) (lf 126455515504774)) (node (lf 7583703057) (lf 17114587351) (lf 3244363) (lf 7583703057))) (node (node (lf 13355835527) (lf 5839118407) (lf 139104127590573) (lf 13355835527)) (node (lf 972878685320429704) (lf 62128917192781) (lf 1859795) (lf 972878685320429704)) (node (lf 483373) (lf 68725987057755) (lf 9445881521099734106302) (lf 483373)) (node (lf 6936804533563976614036) (lf 194620404039779) (lf 3309935) (lf 6936804533563976614036))) (node (node (lf 112161729912964) (lf 57179973926980) (lf 132507192058063) (lf 112161729912964)) (node (lf 6509830161) (lf 5704933395) (lf 16980549813) (lf 6509830161)) (node (lf 12685025453) (lf 123709890978005) (lf 3252619) (lf 12685025453)) (node (lf 4094124085) (lf 1892455) (lf 123156577386536) (lf 4094124085))) (node (node (lf 3556941843) (lf 14027432133) (lf 141303419363565) (lf 3556941843)) (node (lf 99517145063557) (lf 8117540287063797563540) (lf 8389615675) (lf 99517145063557)) (node (lf 11879702671) (lf 69825364418639) (lf 3309863) (lf 11879702671)) (node (lf 139100905971885) (lf 860263) (lf 1835104) (lf 139100905971885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181231ec241061d 0x72231fc60307f6 0x14da0dfc1bf095e 0xb6c18941c989f6) (w 0x144c24d82f2895f 0x125424d85368c83 0xc5c24a83108c87 0x14ac25485268623)) (q (w 0x13d41ce8318862f 0x14ae12083108a4f 0xf5e1eb84ab07b9 0x14f21eec4490a69) (w 0x8ea322c4b50976 0xbf41808431004a 0xb9c26e85090a42 0xc1c25682fe8c8f))) (q (q (w 0x1374283852085ff 0x192616d82f4860f 0x28c325c4f50639 0x193e27d85168c9b) (w 0x274328c0a10019 0xc6c25a8320813b 0xc862de857c8637 0xc022bec0e7017d)) (q (w 0x10c41834653812a 0x17942f485e70bc2 0x171c2ce45db8bb6 0x195e28385248cab) (w 0x51a32cc0e70171 0x13ec299465b841e 0x197e1c8831c8cbb 0x1986187849b0a65)))) (q (q (q (w 0x148a17cc4cb05f1 0x139432946638a0e 0x19962a586568ca7 0x14d2333c3f70c41) (w 0x81410d466989ce 0xcec20d85288cd7 0x69c299820a8cdb 0x12440d9466f893a)) (q (w 0x2542fd41b38376 0x10c418b41bb8bd6 0x15962b2856e8923 0x15be2fc80950c29) (w 0x168a338c4e70a6d 0x50413385890b5e 0xa5c14d86608ce7 0x5042b4858a852f))) (q (q (w 0x162e17283008537 0xf32330c2db05ed 0xe7c32646758942 0x17740e585ec8c9b) (w 0x15ae2e1856a8bdb 0x17ac33bc1cb0bb1 0x15c62b485708cf3 0x198233dc437062d)) (q (w 0xe4418d46618996 0x19fe28483388cfb 0xbda340c3690761 0x16240a046838946) (w 0x39c1cb83b88b13 0x1a1e224853a8d0b 0x1a261de844907c1 0x1a2e1a981fb0a2d))))) (q (q (q (q (w 0x16ea346c4a3036d 0x115c347c2670caa 0x1a4e10f825e8d23 0x157234ac5070a79) (w 0x142c286978b86 0xf640b384428d33 0x7fc0a3416787a6 0x1a5c2cf469b83fa)) (q (w 0xf2a34bc267000a 0xde4187469d8932 0x76c108469f89de 0x159a108c0d901ae) (w 0x127c1e445678ad2 0x87c1e9456985e6 0x13ec28946a185e6 0x1a9604382f48d47))) (q (q (w 0x1812353c4d9069a 0xeba354c601083a 0x10ec13746ab8582 0x10ee2448483053e) (w 0x1ab624481610901 0x51a222c481088a 0x89417946af8a1e 0x1ace15983ae8d63)) (q (w 0x15762af855d0009 0xbd22afc4d10a2d 0x17c235ac1b90946 0x7bc2af46b7844a) (w 0x170614d85c08d73 0x144a35dc2250c01 0x45c0a346bd84f6 0xb0420682628d7f)))) (q (q (q (w 0x1a6634c81408d83 0x7bc361c49d036d 0x50235cc4d10d72 0x12641e445858b0a) (w 0x167e2cf82668d8b 0xbcc363c49b0a2d 0x1b2e21f83d48d93 0x12366c49d0a6d)) (q (w 0xeaa2abc5590aae 0xdc41d54559869a 0x1b4610f82f28d9f 0x1702369c5070a7d) (w 0x14dc0bc8457040e 0x8dc1ec45c18a66 0x6dc24e85168dab 0x17741bc85e88daf))) (q (q (w 0x1b661a686488bbb 0x98a035c05700d5 0x19542d646db8092 0xe161c2865584ce) (w 0xeda36ec19f0b99 0x11e236fc33b01b6 0xd642af46e18836 0x12841e541fb83f6)) (q (w 0x1922371c1b90abf 0x1b96269808706b2 0x1b9e24482830905 0xc54374c49f07c1) (w 0x12f40ae81c08dd7 0x14ca0aec1610a46 0xd6417a41618892 0x1bbe1cb85408ddb)))))) (q (q (q (q (q (w 0x145a378c3bd07c5 0x1bce26884fb06b2 0x19ca1b7c36f0761 0xf9237ac45308aa) (w 0x7c0e246f7893e 0xf8200fc0910182 0xe441dc46f98932 0xb2c1c683b88df7)) (q (w 0x1bfe20e85148dfb 0x7605f801d0175 0x13c380c2c504c9 0xef412083e48e07) (w 0x1c1e263864e8e0b 0x139c0e447098676 0x90437b830e8e17 0xb6c26382f48def))) (q (q (w 0x10c4291470d86b2 0x1a1e27386868e1f 0x1bb2388c2410629 0x13ac25747138996) (w 0x1c5604a8302895f 0x70238bc3f10831 0x71238cc4ab0982 0x1c52260c4ab0982)) (q (w 0x1238dc4e505ca 0x13c13245678ace 0x1c76162847c84cb 0x1c7e20584070c59) (w 0x1c8627181070389 0x1c8e023823d061d 0x11e2325c38f0c95 0xef41f247258892)))) (q (q (q (w 0x1c1627887048e4f 0x1bb2394c3670601 0xc0a376c4d9010e 0x7d4303472b8042) (w 0x150423286ae8e5b 0x7d4319472f8a8a 0x148425c83da8e63 0x51c10685408e67)) (q (w 0x12c42a247358d5e 0x89431745438a86 0x1c6e193871a8a8b 0x1b52365c4db0d95) (w 0x139438a46d589c2 0x1c161fc87048e2b 0xf7239bc4f10c79 0x136c39943dd89da))) (q (q (w 0x5760ff815c8e67 0x1c4214bc37f052d 0x158c002471189e2 0x156e2ad80048ac7) (w 0x502002c5610009 0x161c0a045618b06 0x6ae2c781aa8283 0x99a2c1c59b04cd)) (q (w 0x168413345878b3a 0x166e2d182668b1f 0xefa133c5a504cd 0x172428243bf8b62) (w 0x15862e285608a0b 0x156a2c1c5c50b05 0x171c2c3455b8b8e 0x15ee2e1857a8b0f))))) (q (q (q (q (w 0x122ccc5c30b31 0x16f40a040058b7a 0x163e2de858e8283 0x166a2b1c5af0ac5) (w 0x16542c9459b8b5e 0x15de2ca85768b27 0x16322c0c5950b01 0x137c0ae458d8b2a)) (q (w 0x9ae135864682bb 0x1c0a14bc4ef052d 0x125c3374595881a 0x168607886e28b3b) (w 0x168e28d841b07b5 0xbfc181833b097e 0x19d40da45a589c2 0x69c34c45af81e2))) (q (q (w 0x6dc07785b18352 0x135c2d740ef8366 0x16f60f6821c8b5f 0x80a2e1c4cf0dfd) (w 0x7141ea81ad086a 0x40427184c1037e 0xb4424045c5882e 0x5ac29245c78866)) (q (w 0xbda323c4410b93 0x24c006466f810e 0x9042f94675811a 0x1bfe11286308dc7) (w 0x1812381c0ff0389 0x18c239cc6010806 0x1014300473b880a 0x1cfe202860e8e7b)))) (q (q (q (w 0x18ba323c6470a41 0x32317c4c70992 0x191a3a0c65305d2 0xc1c28382fd050e) (w 0x1c723a1c36709ba 0x135c0da471d8812 0x3ac1e6474581e2 0xbcc03e849f037e)) (q (w 0x6da3a3c4d505f2 0x43c34c47498d06 0x141c2a04699821a 0x11c623883f08e97) (w 0x19b61d7866d08f9 0x66c10e474d8582 0x1d461a683ae8e9f 0x1d4e2cd85b7085d))) (q (q (w 0xeaa19ec33d05e5 0x13d43a5475586ea 0x1d6628585248eaf 0x8723aac3410ea9) (w 0xa24292475b83e2 0x1d7e19d82f48ebb 0x170a3b0c41b08ed 0x13fc28b476389f6)) (q (w 0x13d42a341e983d2 0x5c40b9853489ff 0x5c40b9853a8ecb 0x160c2d9842c8ecf) (w 0x169e2c185a68ed3 0x1a523b5c1510859 0x15243ab476d8a92 0x1dc60a6851a8edf))))))) (q (q (q (q (q (q (w 0x1dce213822b0ad1 0xf2a3bac03507c9 0xf823bbc4c9077a 0x1dd23bcc2930532) (w 0x117424447758066 0x71c25e85248ef7 0x1dfe14d85b88efb 0x140c338476b8ed6)) (q (w 0x9f41e44781840e 0x1df626f877c8f07 0x1c9a3c2c3bd0ee9 0xa44299472789d2) (w 0x14523c3c37b075a 0xe7c30446c58d8a 0x1dc60a887708f13 0x15042a3845d0aa9))) (q (q (w 0x1bc627486f08f17 0x8723c6c3710635 0x3ac1e7478f83ea 0x9cc13b85688f23) (w 0x1e3611e878c8ad3 0x1a52068c0c301a1 0x10e4331479388c6 0x195a3cac4df03fe)) (q (w 0x190232bc4df0a92 0x145a3cbc27304ee 0x64c2c4479989fa 0x82410d479b831a) (w 0x1e7e2a487948f3b 0x14dc29c84ed08ad 0x1e8e2c8820a8f43 0x16ec10385030f41)))) (q (q (q (w 0xbca281c5870ce6 0x124c29c47a185ba 0xa1411d44938a76 0x23c29cc3010606) (w 0x142c291453b8012 0x1a540c387348f4b 0x148a3cac7950eae 0x1e9e0a3869b0872)) (q (w 0x1cba3d4c3530755 0xdd42cd47ab841e 0xdd42cf47ad86f6 0xb7419e47af86f6) (w 0x1ec620e847c867b 0x1b223d9c2c30759 0xc0a3a3c74703ba 0x61c237408f811e))) (q (q (w 0x323abc7570d2a 0x118c22247b585da 0x10dc1b58306888b 0x1194107853e8f6f) (w 0xbee17d81c68f73 0xad412f82930759 0x109c11586408f77 0x47c09a422b899e)) (q (w 0x109e11e825e826b 0x1d1a320c5bb08b1 0xe6418c4747899e 0x1efe0f785148f7b) (w 0x10aa3e0c2a904a1 0x15b404d47c38b66 0x6c02f4005800a 0x156200dc06d00de))))) (q (q (q (q (w 0x153c290405f81c2 0x1f1e1b382fe8f8b 0x1d1a3e4c4310a41 0x133c3624747844a) (w 0x1f2e11282608d8b 0x197e19480a30cbd 0x100e2f084030bc9 0x2fa3e6c2c10759)) (q (w 0x1f3e02880e50142 0x97a3e8c3ff0bc5 0xe406047d38482 0x13041ec47d58176) (w 0x1c961fd87248faf 0x1f6621a810507a9 0x17923edc34b0e0d 0x135435847dd8812))) (q (q (w 0x1f7e1e083d48d63 0xa723a3c4050e8d 0x113c11f8297852e 0x5862768160853b) (w 0xbe23f0c21f05f9 0x1dc410e47e3844a 0x13ec334477183e6 0xcbc19982f48cd3)) (q (w 0x132c1ac82f28667 0x13161e084c48fcb 0xeaa3f3c0e70769 0xde402f47e981c2) (w 0x1fb623285428fd7 0x1fbe2a1818901b1 0x194a3f8c0870cc1 0x7b40db47f38656)))) (q (q (q (w 0xeda3fbc4cd0feb 0x1fee2a787f985aa 0x1ff60e58101037d 0x1ffe279845d0a79) (w 0x862400c0e10431 0xc9c326480383ea 0xe4c2a1464d85ca 0x21c3fa480588c6)) (q (w 0x202615280d8900f 0xc12405c4f7063d 0xe842a1480d87a2 0x1374394480f88c6) (w 0x204628387b88e53 0xa9e18e82a7063d 0xc7e072805b016d 0xa1618082850605))) (q (q (w 0xc72181c36505fd 0xf52409c3190086 0x136c3e448158862 0x12c425d88128f93) (w 0x3740cf878e902f 0x206606e821c8f1f 0x121a3d2c4310f49 0xf041ec417d82fa)) (q (w 0x19fe1c3867e9037 0xce2387c4db0e1d 0x150a19cc3890a1a 0x148240ec2a10546) (w 0x9fc14182fd0976 0xb1423d481f89ba 0x5ac2214821833e 0x208e17588128887)))))) (q (q (q (q (q (w 0x2042412c19b08f5 0x15243ca48118a92 0x209e07583d68f2b 0x16f2414c4670905) (w 0x118c244482b81c2 0x20be40e8486905b 0x162a418c34b05e5 0xc722c5c095064e)) (q (w 0x7b428d483385d6 0x66c0f68216906b 0x20e606e85bc906f 0x124241dc0db0cd5) (w 0x1524290483d8a9e 0x20fe26d85070862 0x21061b384dd05f9 0x210e1b3854b060d))) (q (q (w 0x211604a84e50389 0x211e01080250179 0xeca424c1990b79 0x22c0e2484b86e2) (w 0x1e4a426c4e30202 0xb2c22247938726 0x1ed2222c54d04d2 0x13dc18d831d049a)) (q (w 0x4040d681c08f6b 0x45c0d18138909f 0x214e16d831490a3 0x99a42ac4f307d1) (w 0x42242bc27d065e 0x5dc0884027804e 0x1b22084c3e107ca 0xbac33f48598696)))) (q (q (q (w 0x76c062467f86c2 0x5ac0eb814690b7 0x6da0b5c5250a42 0xbac3de45b18b62) (w 0x216c06b47bd89ea 0x1a2e27d868a81af 0x12196c32d0175 0x6dc0d981a90032)) (q (w 0xac4237485b85e2 0x25c381485d8312 0x3843d4409789ca 0x192626586488e07) (w 0x1ea626f83670b15 0x1b4a42fc4c30389 0x14a2430c45d09e6 0xcec20d886383ba))) (q (q (w 0x21961d7847d043a 0xb1e0cf82c701c6 0x150a433c27b04bd 0x8e2434c44706e2) (w 0x72c18f486b850e 0x21be223847690db 0x1a92438c59304cd 0xa841dd48738676)) (q (w 0xa3424d869e90eb 0xacc1d6428d8f0e 0x1c9e1fb87268f0f 0xb5607482d50771) (w 0x162a430c54910c1 0xfdc378458b89ca 0x207e140881e8de3 0x21423d2c4db0f49))))) (q (q (q (q (w 0x138c4274851882a 0x21360e5884c909f 0x1a22135c36304d5 0xfdc3bb43f587ea) (w 0x14ee272853a8d13 0x1a2a115c3550455 0x152c3a1468b89a6 0x1d2626c87488e87)) (q (w 0x1dca364c4d10d91 0x13542b4477389a2 0x1b1e24786c68ad3 0x1baa3abc4f50ead) (w 0x13ac42946eb89e2 0x168626b85a08eef 0x1e5a3d3c4df0f4d 0xdfc14e479789a2))) (q (q (w 0x1e2e279878a853b 0xfba337c4cb0cdd 0x21321f6c3ed0966 0x13b41fa43ef835e) (w 0x14ee174853a87eb 0x15a23b9c3550ee5 0xd543cb456984ea 0xa7615b829c8f2f)) (q (w 0x174215bc4f50f29 0xf322e7c5cf07ee 0x17461de80f109ae 0xc5c3be84bb1019) (w 0x103c3e8477d8a4a 0x17461fb85d08f2b 0x1a523e8c4cd036d 0x15343fc480d8a96)))) (q (q (q (w 0x204640887348ff3 0xef4426c24107c1 0x10e40ff831690a7 0xe3c19482d490ef) (w 0xbe017811085ab 0x21e6052809f0019 0x21ee2c385ad0705 0xbae27a82eb0645)) (q (w 0x1af61aa86bd05e5 0x2ea43ec14b01f1 0xeba43fc09f0116 0x182206fc2c301be) (w 0x11ac2a3488189ce 0x221605080b69107 0x10b234ec69d0b85 0x123c1e683c902ae))) (q (q (w 0x21d41da43c9893e 0x10b61928840879b 0x11dc23d81510ea5 0xe401e831a891f) (w 0xe4405387b48073 0xdf429940098012 0xdfc33940a78a02 0x101412f450186fa)) (q (w 0xb4c166826e90eb 0xeb413a83aa859b 0x125e24b86cc85a7 0x1b362c2857b0221) (w 0x3121f6c6bf07d9 0x2e203dc07b066e 0x11da01cc0a50072 0x3162278533051e)))))))) (q (q (q (q (q (q (q (w 0x139c1bf823f061d 0x50c0a28200866f 0x5060a087a2910f 0x1e8e26680f30369) (w 0x22261bb83730b3d 0x1b5a445c17308ad 0xeca36bc359010e 0x201a446c2890506)) (q (w 0x88434b480789b2 0x224601e824e911f 0xfc2449c41107d5 0xb6c352424f849e) (w 0x9c1e946a5899a 0x7d410b402787aa 0x10c01f8210912b 0x225e00283148423))) (q (q (w 0x15741a283570b3d 0x226e070821a9133 0xb94216489d840a 0x227e0f68748885b) (w 0x1b343d1c1eb0f45 0x228e070821c9143 0xf2a452c0990e21 0x144a0a9c15302b2)) (q (w 0xc6a453c4fd0686 0x20c00248a98146 0xc2e18584a49157 0x1f32456c4fb0a29) (w 0x3ac0d948af86f2 0x28c00e87b49163 0xfc12848b381ce 0x22d607583da807f)))) (q (q (q (w 0x14ca45bc34b0e8d 0xeca45cc37b08a6 0x1e8245dc391064a 0x22f611287a18686) (w 0xb221f2c69907c9 0x91c39345a78b4e 0x1e0c1d74699821e 0x144a393c2bb0446)) (q (w 0x19ca3c1c4fd065e 0x54423b414d829a 0x87c33048bf88f6 0xd261a483ae9183) (w 0x8621a8c351075d 0x9d423b48c3840a 0x1622210c4210a26 0xf72462c209040e))) (q (q (w 0x1af237cc4490df2 0x197a35ec4c705b6 0x32410c48c7895a 0x232e14a82669193) (w 0x1b5a466c1f50a35 0x6d236bc1ef099a 0x38416948cf8296 0x234e321873691a3)) (q (w 0xeba46ac04f04c5 0x5e41f148d781c2 0x128c35348d982ea 0x136c1ea48db900e) (w 0x237e044855c91bb 0x32e10d80cb042d 0x11ea470c3450b0d 0x2312471c299051e))))) (q (q (q (q (w 0x1402472c21d03e2 0x11ec23c8569083e 0x107e10382090a62 0x239e10d80c7042d) (w 0x1dda474c54b0e95 0x43c1238129005a 0xc3c14a865c848f 0x89417b48eb86fe)) (q (w 0x1b62476c4cb05b6 0xd0c3cc46d98996 0x10a428a47998996 0x4ac0b7811291df) (w 0xdc093416f824e 0x29e27580a691e3 0x4fe07c813f0355 0x3e4094813d0225))) (q (q (w 0x1292089c16f10fa 0x15d408941ab8a0a 0x14162ad85630af2 0x4a2479c22104cd) (w 0x150a43ec12710fa 0x239410d486f90de 0x6ca47ac79b11cb 0x6ca47bc0f103da)) (q (w 0x232a47cc1eb01e6 0x231433884930662 0x7cc47743318ac6 0x11ac10786d28927) (w 0x153c31c48cb89e6 0x15dc2c0811291df 0x95c120834504ce 0x12bc01a8279047e)))) (q (q (q (w 0x89c16d84eb061e 0x23f628387c891f7 0x1a5a2b2c5650135 0xbda47fc227047e) (w 0xb6c26582f511f6 0x159c19848ed91da 0x74e0e984a48663 0x1244cc0851131)) (q (w 0xc3c01a8073010a 0x23ee25782db09d6 0x3e00780150255 0x1cc00785650f35) (w 0x6ca007c005006a 0x125a00ac0ed03d6 0x6e40d9812b0426 0x201a076c0130032))) (q (q (w 0x5407683310352 0x3b626582f704f2 0x3a044c0891155 0x23b43c08073006a) (w 0x12bc16d84eb061e 0xc3c01a80ec801f 0x132c17a84eb095e 0x21c00740ed85b6)) (q (w 0x1412007c00f01da 0x11a076c017044a 0x23f4302421380c2 0x141630486bb0663) (w 0xbdc13c834511fd 0xc3c01a84cb05ea 0x159625782db09d6 0x904455c59b077d)))))) (q (q (q (q (q (w 0x166c0d548fd847e 0x12920d5c23f11fa 0x7940d543bf877e 0x6dc07886ed068a) (w 0x9e42b281a90372 0xc3c26582f505ee 0x3c47682db09d6 0x90412b80ec801f)) (q (w 0x7960c9875a81db 0xf6a007c8fb001d 0xbca1a2c4db0a3e 0x74c0db456591e6) (w 0x23f447f81a90356 0x152431241ab85b6 0x180419881d38a96 0xacc46a475b8676))) (q (q (w 0x15343fc83b70ba6 0x1d6c313863701ce 0x174e19d8371061a 0x6aa3adc1a70f35) (w 0x174c0d5c3150486 0xbd413c833309d6 0x1a9c26582db05ee 0x22c439945d385b6)) (q (w 0x20f42a786a783ba 0x1a9c24847f98862 0x12e445a46a78862 0x7740d485290372) (w 0x87c19d885b0136 0xb4131483d89b6 0x6ac186883d116b 0x18a41d288890ad6)))) (q (q (q (w 0x18c431c84310ff2 0x9e410f85d30c76 0xbd417b83330676 0x6ae16d84eb0996) (w 0xc36110824311fd 0x6ae00780870355 0x49a018c03111e1 0xc418a8033005a)) (q (w 0x6ac04388f68063 0x201c3ad8216824f 0x6ae2cd88c503da 0xbd417b801504f2) (w 0xdf416d84cb010e 0x49e093800f06fe 0x16b41d281ab0705 0x9e43a9858708fa))) (q (q (w 0xbd417b8333002a 0x21c0cd88e30996 0x49e093800f05b6 0x6da0d5c04b04c5) (w 0x6a42b3438390c6 0x16840dc822d10ae 0x15ae07882f505ee 0x8b40d48293112d)) (q (w 0xb6c17b81b90ad6 0x3c4018808701e2 0xb6c27584cb024e 0x11744494127801e) (w 0x9820dcc4f30782 0x49a116c2430096 0x44a093c2db0dda 0x44e18a871104ae))))) (q (q (q (q (w 0x15fc113856700f2 0x13ac2cd82670aea 0xbd417b82790666 0x5ba12bc2db0996) (w 0x15b400c80130642 0xf8403c809b000a 0x95c1498299062a 0xb6c17b84a109d6)) (q (w 0x15d409f40198996 0xa4c14781aa827f 0x4018813f0b36 0xccc13c80190006) (w 0x13ac26582f505ee 0xe093800f05b6 0x182200cc27910f5 0x23bc314413f8662))) (q (q (w 0x209409fc13f03a6 0xa3c14c86070c02 0x9ba00cc33b0032 0xedc0b7c2d10596) (w 0x18143e480e70a12 0x6ae30085ff0676 0x181212bc0dd11c9 0x66412b43218a9e)) (q (w 0xc8619085fe84af 0x6ae00783710356 0xcc62978449077d 0x9743a981570255) (w 0x66c198882508f2 0x6ac303425d8b36 0xc00c837f04ba 0x9e4007833309d6)))) (q (q (q (w 0xb6c26582f505ee 0xa3c45a83148007 0xcc18a40198526 0x15d4121804b10fa) (w 0x6600080190b36 0xa025c19b10c9 0x4fc30040038db2 0x334064821c827f)) (q (w 0x6ae19d813f0336 0x1cc2ba857f0225 0x1407683148227 0x2042076c01705b6) (w 0xc407583450966 0x18143cf870f01da 0x87c16d850703a6 0x17ac09f80810c02))) (q (q (w 0x3b209fc6090c0e 0x1bbc2798603048e 0x152c04088e7040a 0x182427585070bfe) (w 0x6ac179813f0336 0xdc416d84eb0996 0x44c076413f8c0e 0x5c11080190b36)) (q (w 0x12e41e9411385b6 0xdf427581128357 0x20444c41d386fe 0xb6c179822d048f) (w 0x4fc1bf81d30996 0x4fe0018127001e 0x44a0e9c27311ad 0xbca089c37306ee))))))) (q (q (q (q (q (q (w 0xb6c089825d869a 0xc09f84cb09d6 0x2032001c127001e 0xf4a089c4f308d6) (w 0x66c23e413f8822 0x33606688c88663 0x11f209fc3c1027d 0x63e23b845b031e)) (q (w 0xcce44c85670ac9 0x146c13d801901d9 0xd640fa82f30f32 0x13ac26582db0102) (w 0xc3868127001e 0x6616d86b10007 0xd6428d40ed86b2 0xb6c35841278996))) (q (q (w 0x14be1a68018877f 0x97a2b2c24705ed 0x21ec149828f044a 0x64001832f06ae) (w 0x15922b3c00f0a5e 0x132c16d8545045a 0x6407680030786 0x3b62b3800f06fe)) (q (w 0x3c0cd841f0195 0x1fec30240038006 0x95c07380030b9a 0xdc42ff83570b36) (w 0x64197833b0a5e 0x3b42b3800f06fe 0x105c27187d68007 0x10d41eb400f8202)))) (q (q (q (w 0x168a00cc41701fa 0x138c0df84c103ba 0x1ee439a40cb8202 0x8b610787ec81db) (w 0x12dc0e182578d36 0x137c283879f01da 0xa24408844081db 0x198c29284b701f6)) (q (w 0x141c3fe81c3037e 0x35c06c441f89be 0x1622033c0a100ce 0x1aea050c1e90ee2) (w 0x1f42ec80d7801e 0x1dd40844441843e 0x8740b882188a5f 0x17ac30381ef0142))) (q (q (w 0xe9c2cd80a18996 0xbcc1b9837704e6 0x181a139c4cb05b6 0x235a2b2c5eb106a) (w 0x384050427384e6 0x19dc1b983770b36 0x1812050c1d30006 0xbcc00184410d56)) (q (w 0x38432484cb05b6 0x181c065860083a7 0x110624e81b48197 0xbca0e9c1d304e5) (w 0x74c26582db0142 0x176411280ca8143 0x87c324807d0006 0x32e26582db05e6))))) (q (q (q (q (w 0xb6c179827b1199 0xc33c41d38996 0x206a065c0cb0362 0x104c30142738826) (w 0xa4c14c83d707c2 0x3ac1e3887b0c02 0x1e6424e8499036a 0x15940f7841b0a2e)) (q (w 0x28400185d90bd6 0x13ac06582f3043e 0x2860e984cb05b6 0xbd405080870bed) (w 0x28616d84cb0196 0x1aaa065c4410a2d 0x10c41eb41d381c2 0xc2ec4441882e))) (q (q (w 0x3c0e986048acb 0x15940e5821f0c02 0x192403e82f3077e 0x1d2a007c4cb05b6) (w 0x71434d84b7041e 0x159e08084df0ffa 0x11dc23d8197085d 0x16d4279880d088e)) (q (w 0x90c120855d0bc6 0x362217c51104a6 0x13cc106854310ba 0x1fba2b5c735028e) (w 0x10fc291456d841e 0x39c2b6869b0ad6 0x16862a5850709be 0x179421783150132)))) (q (q (q (w 0xc2f084eb05b6 0x95c38742218442 0x141c2a580810442 0xc2f485df0bc2) (w 0xf6a110c01706e2 0x1ff42b384c10a3a 0x10be0e584df0202 0x26427987110c55)) (q (w 0x39c107856d0dde 0x18842a5841f0d36 0x10be0e58507085e 0xedc05b82b30db5) (w 0x1c4412080e70132 0xf6c209851d0c6a 0x1ff426083d9068a 0x10bc31486310202))) (q (q (w 0xdc416d82210396 0xbcc10f807d09be 0xb6c00783bf05ea 0x220a007c0a10996) (w 0x17aa050c4f3041e 0x3c17a8221810e 0x21ba007c2db0996 0x221c159841b02d6)) (q (w 0x141c33283b70a42 0x15b42b543458a96 0x152412b8656877f 0x10be1a6800e84af) (w 0xa6429087610c09 0x137c2a58257051e 0xd5c303887b0a0e 0xcec1b885ff06b2)))))) (q (q (q (q (q (w 0xd5e217800f065e 0x9ce271810104e5 0x51a1abc3570bd5 0x17fa2b3c1a3034a) (w 0x15ae073842f885e 0x141435d84db0689 0x15ac33786070a96 0xcec1b882db06b2)) (q (w 0x10bc1ab81b1001e 0xaa429e400f8c12 0xcb606d832c8553 0x1a6c2b38465090d) (w 0x1484291828103fa 0xd1626f8507086e 0xd5e08a8065008d 0x22618780350111))) (q (q (w 0x23fa217c00f00bd 0x146c28b827b09fa 0xbd4179807303ea 0x13ac265830f006a) (w 0x19aa282c4af05b6 0xd6428245238316 0xe6c1d0826e8a0b 0x87c06b86048ad7)) (q (w 0x168e20983d881af 0x1ffc3c9838904dd 0x9041a2860309e6 0xd1630386050a0e) (w 0x1ac42f084310b41 0x39c2b6869b0cc6 0x179c26f854b072e 0x13042d186328b43)))) (q (q (q (w 0x151427181010482 0x7fc1df4545843e 0x152c1cb80e7083e 0xe5c07681ff8396) (w 0x16840e585450a96 0xbd4179830f00fa 0xb6c2ff84af0132 0x141400184eb0996)) (q (w 0xc3a076c00f085e 0x10fc1ed83c10dc6 0x87c35b80fd09b6 0x13ac26582db05e6) (w 0x1cd42fb80030bae 0x39c2b686e309e6 0x12bc04c830f072e 0x3b42f785f70a96))) (q (q (w 0x10bc28284eb05b6 0xd1418740ed801e 0x152c2b284eb05b6 0xd1423981fe868b) (w 0x12bc04c85650c0e 0x3c21785050bfe 0x4c40bf872283ff 0x1a6c0068055022a)) (q (w 0x181c26f8665037a 0x2640ff808b0122 0xb6c33c8565095e 0x17fc19d800309d6) (w 0x3c217850501da 0x5fe04380ed8bd6 0xd40ffc1ed10b5 0x132c16d82f705ea))))) (q (q (q (q (w 0x3c25784eb061e 0x182407682db02fe 0x3b602a8884801f 0x5fe04280810665) (w 0x872199c227111d 0xb413043458296 0xbc41238243062a 0x3c1bf84eb05b6)) (q (w 0xc7c16285cc848f 0x264016826301ae 0xdf40bf830d062a 0xbcc2b281cb06fe) (w 0xb6c275800f048e 0x180a06bc0810996 0x16420980b7114a 0xfbc260800d07b2))) (q (q (w 0x39c07684e30202 0x72c16d85ff0d76 0xb6c06b82f7043e 0x159400783790996) (w 0x5fe24c83dc81af 0x91e08c8413026d 0xf9c1ee82090221 0x90408484490932)) (q (w 0x110430282470c06 0x34080802b00aa 0x72c00186bb0c0e 0xbdc10f80910116) (w 0x132c27582db00fa 0x166c2bf870d0213 0x1f432482f704f2 0xdf426582db01ae)))) (q (q (q (w 0x35e2b2800f06fe 0x164006424791f6 0x39c0e580b701da 0x17fc04c800500e2) (w 0xcb41d640ed806a 0x89c12980ed0746 0xc24177824705ee 0x13ac26582db061e)) (q (w 0x72c06b84af0132 0x23842bc40d78aca 0x9e419b870d0212 0xb6c03e82f70c92) (w 0x159406b84cb001e 0x3b63f880d78bd6 0x42629a888b042d 0x14c413184790591))) (q (q (w 0x33c10b802d01ba 0x55c0a58155062a 0x3dc199830d0186 0x201c0d981a9034e) (w 0xc27582db03da 0x16a4178837901ae 0x15dc2c785730b0e 0xdfc1be827904ce)) (q (w 0x3b41128227001e 0x3e3b282168007 0xe00186a501ad 0x6aa061c4cb03fd) (w 0x1f2420b843109b6 0xc3c01a80c2819f 0xc25782db09d6 0x12ba01ac0ed01ae))))))))) (q (q (q (q (q (q (q (q (w 0xbd427580030112 0x35c01a82db0996 0xd613a825e8007 0x1b2a044c0e70175) (w 0x11841f540c381fa 0x68c233848681af 0x1f22076c69b0a3e 0x105c1ea41558a9e)) (q (w 0x1b2c0a341ff8862 0x5ec34d884f0e32 0x32113c1370276 0xf52123c05900aa) (w 0x404113427590d6 0xf54012886a844f 0x12dc0e282c987b2 0x3ec0a3430d8966))) (q (q (w 0x70e0e181bf035a 0x1cd218fc4d105e5 0xb2c076432d8f56 0xcde159842681db) (w 0x105c113c247044d 0x13cc406424787de 0x6042a143bf88d2 0x1a6c2b384650272)) (q (w 0x4e60e5841f03fa 0xa26144833506d9 0xfd2007c209001d 0x21742a3436d8482) (w 0x5ec08f441f81b2 0xd541a18672823f 0x109e3bf842a86ab 0xeea217c2cb1121)))) (q (q (q (w 0x15ec44444af85a2 0x55425c81fe8967 0xb44137450589b6 0x13be277863c8a3f) (w 0x15161b0836904dd 0x1d2a2b2c2c304c9 0xab6283853f055a 0x1b22b6c4f11099)) (q (w 0x136c40a416582ca 0x100e38f84028aff 0x168610f88b107b1 0x11ac1f545a38cc2) (w 0xa2614486628b53 0x1c3c19d84b90d41 0x16b626d84310922 0x16a22dac33b0d4d))) (q (q (w 0x16a627981470d7e 0xa2e9c4050005 0x8340a345e3881e 0x6140bd84828bcf) (w 0x120e106865a830b 0x1b4a2f7c4110fbd 0xe6c137446f88de 0x18ce0d386728bef)) (q (w 0x11ba141c2830c8d 0x75c10042ad855a 0xa0e141852083af 0x1a40328189049d) (w 0x1a61cc82ea80cb 0xb520c4c54b0f25 0x139c32e424f8a9a 0xbae26386a285ab))))) (q (q (q (q (w 0xada0ffc4db03fd 0x5443b542b7873e 0x18f6278885288df 0x22f2324c4ed1171) (w 0x134c3df44d589aa 0x19ae26988348cb7 0x2162123c1cb048d 0x136435a466f89a2)) (q (w 0x1a8627886f68cef 0x19a351c3911165 0x129c186400b8016 0x1960c1806480cf) (w 0x3b20c1c4c70a2d 0xfe431e40ed8a9e 0xfe619486a2861b 0x5aa005c26d0015))) (q (q (w 0x1e9a089c74b0226 0x13434b463d841a 0x87c0d585288d2f 0x18f443041ab8676) (w 0x1a8e2a485071196 0x6e2352c75d0cc5 0x15c05c41818302 0x70e34d81c28d57)) (q (w 0xb6c33081ab05e9 0x6ae265800307e6 0x1ac620784050bc1 0x103c3ee46b58006) (w 0x1afe13f82388d6f 0xfcc04381ed0b45 0xe2c1da45a38006 0x12c406b46cb86c2)))) (q (q (q (w 0x1a6c19d81850f92 0xf4c10f85ad05e6 0x61621884db0782 0x87c12e840f0bbd) (w 0x132c16d83c107a6 0x10c426d800307e6 0x97600187950d6a 0xf042f78163004d)) (q (w 0x136c1f98795004f 0x6143ca41638862 0x9742a785ad02c6 0xfcc26582db0d6a) (w 0x136c2d141638006 0x58c35b41858782 0x10ec2d441638006 0x1cec001425d8ace))) (q (q (w 0x18c41fb86348877 0x168e33386228963 0x18022d4c3ff0c55 0x6142f545ad8ba6) (w 0x1acc24541858b5a 0x11022e9c21d0316 0x77410f81b301d6 0x132c16d81ab05ee)) (q (w 0x21c21884db02c6 0xffc2f941ab8b5a 0x6ae00181850356 0x6aa0e1c4df0385) (w 0x4e2220c43b0d46 0x38c1b885cf00b6 0x122415983af0752 0x72c0e181a308ca)))))) (q (q (q (q (q (w 0x168c1a682f500fa 0xb6c22084b10a92 0x58c00183f30996 0x101431041398356) (w 0x91c09c80030fd6 0x51a09cc1ab02c6 0x110626f869b0eb2 0x1d7a258c4050b51)) (q (w 0x10bc24445a38996 0x68c230885107da 0x21dc2208145828a 0xfcc16d83090b46) (w 0x6ac0e581390a9e 0x5121f6c00302c6 0xfb403e81c30286 0xfcc18481cb0962))) (q (q (w 0x153c0d581630006 0x3b413741458272 0xd841b484b90e1e 0x514080850503fe) (w 0x58c0d581390a9e 0x3b439c800281db 0x51620485f48273 0x3b400181850c7d)) (q (w 0xfbc0e5822681db 0x4e40b1800307e6 0x3d42d840ed81da 0x3d626b88f90366) (w 0xeec1e6881f04dd 0xdac13741398d96 0xc1a0c2c36302c7 0x6ae26e85070b92)))) (q (q (q (w 0x3d20ffc18d0f39 0x18c06c40f583da 0x7840f88588844f 0x152c1cb811287db) (w 0x84a089c50709e6 0x69c0db405380a6 0x7ac1a281b28427 0xd16118826e83d7)) (q (w 0x1b821f7c597045d 0xe840b1442f82f2 0x1ffc3dc816b0736 0x13cc283854910c2) (w 0x7660ec820082c7 0x4be1f8812f07d1 0x20aa230c4a30369 0xabc1d944d78336))) (q (q (w 0x8c166826f00d6 0xc0417382ff0466 0x67c2e540238656 0xac4023406b8336) (w 0x14a023c24b07e2 0x9fc12f82d7047a 0x87c00583b30566 0x125c27c83828017)) (q (w 0x3d430040538a6e 0xd1414380530412 0xdc41ca838b04de 0xcac1b384dd0016) (w 0x844238400b8056 0xae4468529110e 0xc3c11e835708e1 0x11c137802b06e2))))) (q (q (q (q (w 0x12ec16c84bf05ce 0x137400582fd096a 0x102408c832b06ce 0x343048605099a) (w 0x23404980b1015e 0x2e0e684eb00fa 0xae19580590cb1 0xac00680550cb1)) (q (w 0x2c195872905d2 0x20e42e6400b839a 0x1f3c2be805500d6 0x2340498605001a) (w 0xcac00580890656 0x24c328400b8bd6 0x4bc0e6402b811a 0x8413780c10546))) (q (q (w 0x8f41d9827f001a 0x13ac189831506e2 0x1f1c04c836701ce 0xba425f82d9096a) (w 0xcac015872905ce 0x9fc151826e808f 0xdc407383b280a7 0x1041f880530626)) (q (w 0x12fc17380470086 0x1ca43e384b505b2 0xcac1b384eb0056 0x2e2ff800b0132) (w 0xeec1e6826b0a3d 0x39c2a7832b06ce 0x17fc005c00b0057 0x11e07685fb0087)))) (q (q (q (w 0x9e2188411004d 0x14e2ea82cf090d 0x203a035c2fb07b5 0x57c2434089841a) (w 0x14241a2408d8872 0xbfa057c7c9019e 0x13741838647050e 0x1f435340b18a0e)) (q (w 0x1ffa067c4dd060a 0xe8411640f58712 0x4be25d87f28233 0x51a0cfc4470619) (w 0x142c06185671052 0x30e20b84310972 0x1f1c26180970475 0xcac3f980950396))) (q (q (w 0x30c057409786ce 0xcac04a80b0815f 0x1fcc0ec40b186ce 0xd9c33282e70672) (w 0x1fcc0eb40c389ba 0xec4151881d0c8a 0xfc20ecc3930656 0x46e236811b0496)) (q (w 0x141c141832b0d09 0x9ba106c36709ba 0xab2061c0c303b2 0x19940d581d7110e) (w 0x1da20ebc36709ba 0x1d14344822302a6 0xef420280f10ba2 0x7661c983be82a7))))))) (q (q (q (q (q (q (w 0x179a108c8770881 0x1162111c80f0232 0x1cdc2dd810d0ef2 0x5c2ad8705061a) (w 0x1d140d984a300ea 0x1a2420d866303ba 0x14b407886990ba2 0x11cc2ec83bd09d6)) (q (w 0x137430083df0f2a 0x1e6c018856280eb 0x128c0d381a9002e 0x3c43a285af0366) (w 0x176400bc4eb080e 0x218410281ed042e 0xc630080750c06 0x1d62a1822d0c79))) (q (q (w 0xd8c3d3808904dd 0x17cc2b58257045a 0x2260b187b70a0e 0x67c283856b00e9) (w 0x22401887b70bd6 0xc6300803109ba 0x128c170845302a5 0x1d62668737061a)) (q (w 0x11543c284a31141 0x1c14186852b0e6e 0x226275878107ee 0x3840f680170b79) (w 0x18241bc808901e3 0x3c607885e88113 0x16ec3d184570b39 0x163c2c386730b22)))) (q (q (q (w 0x1d5410c8767056a 0x7b42de83ad05a6 0xde4239878101c2 0x166c3cd410d89d6) (w 0x4340784153856a 0x85a044c0310112 0xc340f68531002e 0x18a4023862300ea)) (q (w 0x11cc28880890bbe 0x54a00bc1b10062 0x16f41d682d30eaa 0x18c41bc878101c2) (w 0xc400b86210bc2 0x1d615d8350802f 0x2263aa859b11e9 0x3c61d682d3056a))) (q (q (w 0x43607083790f02 0x1a7a0a9c5d70bf2 0xf3c1e58253093e 0xfb410e846f0296) (w 0x21dc220816d0ce6 0xeac15a833b0b36 0x3843aa8075075a 0x14442f485dd0f02)) (q (w 0x101426484730612 0x3841bc80f08297 0x43430440f18f02 0xc400b81530296) (w 0xfb410e410d8bfe 0x8443cd816d0297 0x1d5415a833b0b36 0x1e0416983ad0756))))) (q (q (q (q (w 0x17c4318837901c2 0x5c08686210bc2 0x46431e40178062 0xa32018c507101e) (w 0xb4c044810d89d6 0x17dc12b4089875a 0x1e6c0a540318062 0x1b40b4801a8233)) (q (w 0x1cdc09184608037 0x62c037406d8d42 0xe9c10e80e500c6 0x1754159804900da) (w 0x9042b2825f04c2 0x121a036c4cd0c6a 0xeb410e82b30316 0xa8404e80d880df))) (q (q (w 0x2341004123854a 0x111c03780db0246 0xde43388533040a 0xd143ca85d900da) (w 0x9c067821f046e 0x20fc27584dd0362 0x142c27c84bb0862 0x12440ee87c90a12)) (q (w 0x1ccc0de8304804f 0x664029408d89ba 0xd14233821d0316 0x17e410880e1011a) (w 0xf0c23985110bb6 0x142425d883f0862 0x14e24881dd0f92 0x14cc22380e100dd)))) (q (q (q (w 0x1f2427c843109d6 0x14c1bc849103ba 0x203a013c0ed004e 0x17a40c280e11186) (w 0x1754072801a80a7 0x121c13784630562 0xebc0c581990566 0x14c07081dd043a)) (q (w 0xdac1b1843103ba 0xf6a00dc0270676 0x1b410f80e502ca 0x117c23383f3028e) (w 0x1754243848b00c6 0xebc0c581990566 0x9bc07081ed043a 0x1e9433184b90bd2))) (q (q (w 0x10c426e801b0e1e 0x9c19d836b06c6 0x14e1bc87e88037 0x6e013833b0036) (w 0x8640c58205105d 0x17e41378463043a 0x1a6a031c1dd0862 0x1acc243406d88ce)) (q (w 0x1b4037c21d0316 0xcec218806304de 0x6c0ee836b06c6 0xaec3394063804e) (w 0x7841d583af06e6 0x5b4233806f03e2 0x1ac1458105028e 0x12e425e826f0bf2)))))) (q (q (q (q (q (w 0x18c38787a50cc6 0xcec21884dd01c2 0x6c013836b06c6 0x5c013833b00a6) (w 0x66c30240178bfe 0x5c0ee85d9043a 0x166c1f6401b81c2 0x106c23c81790682)) (q (w 0xb4c19d82b9062e 0x86c10e83ab075a 0x166c08c40278336 0xcc423c82bf02f2) (w 0x14e0cd83170836 0x11e420d86630c11 0x66c26e867302f2 0x18e1bb8373057e))) (q (q (w 0x1d4c339817908f1 0x7440f8806280d7 0xdcc029833b075e 0x86c0e8802706ee) (w 0x100c302819b043a 0x1762013c0e10bb2 0x9c1bc87810112 0x9e00b801b01c2)) (q (w 0x14e0b0849b09dd 0x166a031c0170c09 0xeb41698755021a 0x87410c8193118a) (w 0xcec0e9406d86f2 0x13742f485070a4a 0x11e443483aa80df 0x198c292841b0676)))) (q (q (q (w 0x13743be40898a0e 0xdcc15f806a811b 0xcec1d583af06ee 0x7c42fc856f011a) (w 0xf0c076851109ae 0x66c102808903a2 0x66c10d874f09ba 0x6c013806f01c2)) (q (w 0x5e00b86b700c6 0x18c00b80e1115d 0x157c3d140178bfe 0x5c423788c501e6) (w 0x13240f685bd0432 0x9e08683ac8037 0x5c031c5490c11 0x1764078806b8746))) (q (q (w 0x10bc339406f8c0a 0x78410d85070a52 0xae42a981dd03e2 0x1bc239874f0336) (w 0xeac1d6833b0682 0x5c26e80e105a6 0x1be2ec84070746 0x1ae037837900d5)) (q (w 0x384203804b0c09 0xb04302404b8a0e 0x137403585530096 0x12e2ec83a3002e) (w 0x1d32035c21f10e9 0x140a037c74f03ba 0x9c0f881ff0eaa 0x1b6070837900da))))) (q (q (q (q (w 0x152431884730bb2 0x22602583a3002e 0x2342046c379004d 0x1524318808906f2) (w 0x22602583a3002e 0x141c26e80e100dd 0x66c1d180170aa6 0x100c2ec804b0c5a)) (q (w 0x5e422b404b8112 0x1be24d86430a66 0x1b0412f804d045d 0x4f43a9404d8582) (w 0x134120818f08b6 0x160c2c385970b76 0x1062026c2c1091e 0x3ac1ed83d70782))) (q (q (w 0x11f4095821f0836 0x2260ce804f04ca 0x33e2cd85bf00dd 0x90416c87e104c1) (w 0x20fc30240f18e6e 0xc42079c7cd0096 0x1cdc120849f0a5e 0x17640368608821b)) (q (w 0x1b603a87cd01e6 0x20fc2ec804d0c09 0x12c1e180ed0a22 0xdcc1bb837900ea) (w 0x1b41bc860900da 0x18242a486048097 0xebc1d582c106f2 0xe8c00b804b0676)))) (q (q (q (w 0xdcc1a083aa802f 0x5e07080168097 0x5c026c40f0bb1 0x1b617080ce802f) (w 0x8040e788710415 0x137428381ab0a4a 0x16f410c81710c12 0xb4c0d8804b03da)) (q (w 0xeac19d83ad056a 0x17aa025c0e100c6 0xcec30487b70062 0x12c07083ab00c6) (w 0x166c00d86008063 0x9c3c084730eaa 0x19242cf401b85a6 0x43424d82e10af6))) (q (q (w 0x38400d404b8e6e 0x17340dd886c8037 0x1bc18980990bd6 0x11cc3aa85870b76) (w 0x12c169802709d6 0x13ac1d682d30586 0xc400d80e10242 0x6e00b80ed0a22)) (q (w 0x6c013c7cd0c09 0x1674467401b81c2 0x8640b8888b0342 0x17ac26681ed0b7a) (w 0x16042c685bb021a 0xd0413385870b26 0xeac16982b50586 0x91c09084eb075a)))))))) (q (q (q (q (q (q (q (w 0x6c00b80e108e6 0x6c07080268037 0x161c0bb86408037 0x9e03a830d0e0a) (w 0x1c3c19d81dd0ba5 0x10c4283883f0a92 0x97c009822e8063 0x9c301404b84c6)) (q (w 0x11cc2a487ff0c02 0x12cc01740278a0e 0xef422682630e4e 0xb04120830d0e0a) (w 0xf141858874805f 0x7540d381b5078e 0x86422d867308ee 0x16f40f68191032e))) (q (q (w 0x133427585870b76 0x5c090802f00ea 0x6c1b9837706f2 0x181430082c1099a) (w 0xddc1bc8371004e 0x70a013c01b06e6 0x152411685eb0376 0x180a031c1210cf2)) (q (w 0x180405084c9005e 0x141c2f580950386 0x18c30281210cf2 0x6c1b8802701da) (w 0x6c1bc8609002e 0xbe20b8030804f 0x9e402585991111 0x1d4247404b84be)))) (q (q (q (w 0x104c27983e9088e 0xf0c28886030782 0x12c11e82410582 0xdcc1bb80ed075e) (w 0xbc30282c10786 0x5e00b80270036 0x6c00b83790c11 0x6e1ff801781c2)) (q (w 0x5c1f980310961 0x62c3c38488804f 0x1ffc10283710436 0x1524013845d10c2) (w 0x9e283801707e6 0x5c017c4090c09 0xc3a013c0270063 0xeb4169825900da))) (q (q (w 0x13ac3048379011a 0x11cc00d8027002e 0xffc30140178062 0x5e07080168037) (w 0x17fa013c3ff0c69 0x17fa018c0170056 0x39c09c404b802e 0x18e025832b06ce)) (q (w 0x12c031854b0c11 0x1b41b6860080db 0x161a036c0310c0a 0x15e4392847b04ee) (w 0x8243668111032e 0x126401983dd040e 0x15b437583e7014e 0x17942f4829d0892))))) (q (q (q (q (w 0x1cda037c24109d6 0x127c15980e91096 0x20842b688250baa 0xf4c25f8840811b) (w 0xcc412f841b043e 0x1dd434b40a189ba 0x3c424f82e105c6 0xecc1b887370a56)) (q (w 0xaf416285d501d2 0x23422580a10566 0xd9c27584dd0656 0x34a046c6390482) (w 0x26c1ae807300ee 0x15c42d5815902b6 0x43c133858f0ea6 0xf9c053882504ee))) (q (q (w 0xa7422487250dd6 0x1bc04686050336 0x13ac07685110482 0xf0c2a586b7002e) (w 0xc420c806300da 0x75a031c6030096 0x152c3a180b1096a 0x1be25088d880db)) (q (w 0x1822039c36d0c09 0xc4025832b00da 0x1b4039860080db 0x2bc0aa406d8062) (w 0x152c061407386ce 0x10f41b384dd0cca 0x182403bc843087e 0x1ca046c06d0096)))) (q (q (q (w 0xacc45f40738a9e 0xdc401983b30d9a 0x112402986eb07ce 0x90410482070c0a) (w 0x1fd2029c32b0242 0x1c44016800500f2 0xbfc420807d05b2 0x98c12f821f0026)) (q (w 0x234c1b883b30566 0x14c19583670482 0xd9c26684eb01ce 0x1b40258073011a) (w 0x1094392400580c6 0x1b342bc81970b0e 0x1bac1f380330222 0x29c2758241053a))) (q (q (w 0xb610482070892 0x217a019c17f0ad9 0x17e439481010396 0x14e19584dd0ade) (w 0x181401684490065 0x484076807700a6 0x12c03983ff000a 0x832002c06300da)) (q (w 0x14301402d8a96 0x87c3c881c6800b 0x194c17f841b0986 0xce04a84dd0a52) (w 0x2a029c209042d 0x1400b802b005a 0x27406a400b8096 0x1ec0328023040a)))))) (q (q (q (q (q (w 0x1a6c2e680e7042e 0xcc2ca81dd03fa 0x1764300819b0992 0x137418480310c0a) (w 0x12fc25d84b5000a 0x1f1c10f83670fe6 0x12c195800b012a 0x3407387d48047)) (q (w 0x25c29d87c70466 0x1f1421b80968057 0xd9c097836709ba 0xaa016c00b0096) (w 0x12c19580950396 0x1ce2005c0230016 0x2e00586b1005a 0x8e29483d1038d))) (q (q (w 0x1400b80770085 0x46c34d40178016 0x8dc1a28023001a 0x12ec26182e905ce) (w 0x2543f987c7096a 0xd9c1e084dd0656 0x14005804b002e 0x2e07187b2800b)) (q (w 0xbd200bc4ad0631 0x106c32d40238d1a 0xe5440483b28057 0xc613d842a805b) (w 0xfac1f480450239 0x10e2a587568067 0x942025c3610fcd 0x21c44f40639026)))) (q (q (q (w 0x1b606e884880cb 0x1ce11e84470e2d 0x203203bc1f701ed 0xa7c137407b89ea) (w 0x12e1c3804a811b 0x146a00bc4a7002d 0x1f4a04bc519091a 0x92442a409b87fa)) (q (w 0xe3c47440a188d2 0x106c04b40a789ea 0x12dc2618318815f 0x17f407685fa8163) (w 0x33e16280888187 0x34e170837d0e6d 0x3ac24e802b07ad 0xae0f781b3036e))) (q (q (w 0x35607680050c19 0xd206ec1ef042d 0x19541c0403584f2 0x1ee1c7807a81c7) (w 0xf1c17f833b012d 0xd643a340f1843e 0x3de0f787da81e7 0xed2041c08311bd)) (q (w 0xd7c1da410d8502 0xd643638712821f 0x466172865e8223 0x46e19480a30cf9) (w 0xbf208ec39f0645 0xdcc1d44123864a 0x97442a412f8582 0x105425c850d0a1e))))) (q (q (q (q (w 0x4e62a687ff08ba 0x4f640380870d05 0x52e076834b0c75 0x23a0a9c49d0b85) (w 0xd94257408f89ca 0x5640a8821c82ab 0x23e174808e82a3 0x56e0cc81f51031)) (q (w 0xbdc17a821f0b69 0x15343bd416189b2 0xd2c3cb83ae82c7 0x5a6118830282cb) (w 0xfa0b6c8790f69 0x208c128403f8556 0x191429341778f7a 0xf820bfc2a3053e))) (q (q (w 0xb6424f8319047a 0x10e1c780428317 0x118c1ce84f50ed9 0xdec15a83a8831f) (w 0x67e126880a832f 0x22b2049c0930e55 0x15243db41a1898e 0x5ac0c386948353)) (q (w 0x14ba0b5c5070a82 0x61e188830f093e 0x1f62014c0b50051 0xd141e940b589c6) (w 0x18dc372861c8357 0x13840d541b58c22 0xa6419786908357 0x19c429a817308ea)))) (q (q (q (w 0x196c13e84e7042e 0x131c0f7864f09f6 0x6ee1b2826e82e7 0x9dc33941bd86be) (w 0x87410c851b02e2 0x17120e1c77103d2 0xf0427181010592 0x1a3a0e3c4150396)) (q (w 0x1c1c28a810904fa 0xcbc27d84e7098e 0xa6426384fb0a2e 0x1312084c6690e16) (w 0x8a412f41cb89c2 0x166c14e82910856 0xbac13b8866839f 0x22d42ae4035806a))) (q (q (w 0xb8c33981cf0522 0x1974188830f05c2 0xa6c2c285010b72 0xe740bf41cf8b12) (w 0x75626888a682ff 0x32a0ebc4050f95 0x13b437c40cb89a6 0x62e24a818a83c3)) (q (w 0x222067c121019d 0x23040154089881a 0x7c6265800307e6 0x19ac065841b104d) (w 0x32e0f7821f05e2 0xca0fbc2db0fc9 0xce24283eb02f6 0x3d62a6850d01e9))))))) (q (q (q (q (q (q (w 0x12e4357817b07d5 0x5bc356417b89e6 0x15341f9845d01ea 0x1c010813482df) (w 0x3f424582d10472 0x12c40d284350032 0xfcc0a1816f0f2a 0x60435740078a9a)) (q (w 0x4e43ff85430d62 0xe5c00d854d08ba 0x1e00182ef000e 0x6617784090369) (w 0x512010c4090c6d 0x18fc07682730032 0x1c18486b70e72 0x7dc01040198006))) (q (q (w 0x87c001800701da 0x1b4413940078032 0x1ce435b86d7028a 0x129200cc3590c7e) (w 0x132c00c40fd9156 0xb6c00180ed0042 0x9cc08082748033 0x1f0a010c3c109c6)) (q (w 0xbac0c1855702b2 0x13ec1ac80850102 0x3f403c83328103 0xbd412a83430eee) (w 0xb6c26584eb0cc2 0x1e600184050d7a 0xc20781fb0cf1 0x84110408589f6)))) (q (q (q (w 0xbbc03e80b700b2 0xfcc07380850e1a 0x16b43bb80990006 0x90c3048003009a) (w 0x13ec03c4021800e 0x13627582db11d6 0x71c2fc808703e1 0x17a400c80ed05de)) (q (w 0x1c2d68003081e 0x11cc040804c800f 0x13ec35e83c307be 0x642d68021000e) (w 0xa003c0ed0c0e 0x145a003c0070036 0xd22010c4fd065e 0x1afc019404d8576))) (q (q (w 0xf0427b81070202 0x138c208813f0bde 0xe4408686fa8067 0xa4c14a82d480f3) (w 0x31c06487068103 0xa4414782d4810b 0x5d40bc83e68133 0x31e1c5810e816f)) (q (w 0xee2064c17f0771 0x5a07ec3b50502 0x130c00f406380c6 0x12b442f401f8126) (w 0xb7416f83328127 0x184a086c2f905ea 0xbb4325410f869a 0x18a04fc329013e))))) (q (q (q (q (w 0x133c2494063895a 0x4e615a83ac826b 0x16e4133842b03a9 0x51628385548287) (w 0xeba0acc3790e05 0xa3c1a981f50386 0x860fa8021075e 0x5be1e084110169)) (q (w 0x7320bcc54f0d01 0x16e05c80bb00b6 0x7a0c0c0a5033d 0x7e27280ad0152) (w 0x2a600280ed0c21 0x2b627a83991065 0x186a054c0a90c6d 0x182a0cfc4eb09d2))) (q (q (w 0x55c0d941b58dae 0x70e0fc81a102af 0x9ba06ac0d50c2d 0x127432d41c7846a) (w 0x133c34e41d5836e 0x8fc0e741f1883a 0x3c40f841cf8b82 0x1a52078c41d0d8a)) (q (w 0xfba0f8c469073a 0xaa403141f78b06 0x5e1c784a9002e 0x1b140db82f1012d) (w 0x9a41b7406389a6 0x54c03141fb84da 0xb6c4184063883a 0x8061a282fc82a7)))) (q (q (q (w 0xee41dd83930379 0x9bc1c483b48417 0x55410582cb037a 0x5e61688178837b) (w 0x5f6232817d0a7d 0x1aaa105c39f0659 0xe640bb420d81ca 0x6bc2f5417784da)) (q (w 0x7ac31981b6835f 0x5c610c821d02e2 0x17aa07dc0fb0bd5 0x7142f541c18382) (w 0x25604a85ea838b 0x17aa0dfc1bf0bd5 0x2442f5408b8116 0x84626f85ea8123))) (q (q (w 0x17aa10dc4e50bd5 0x3fc2f5422189c6 0x6b60d685ea81ff 0x17aa0fec1fd0bd5) (w 0x4142f541018202 0x41e08385ea820b 0x17aa0e6c1b10399 0x1c542f542298ca6)) (q (w 0x8be38d85ea845b 0x17aa0aec15d0bd5 0x1c842f542338d36 0x8e638c85ea846b) (w 0x17aa11dc4c10bd5 0x1e7c2f5423f8e82 0x91e15b85ea8487 0x17aa124c6570bd5)))))) (q (q (q (q (q (w 0x1ea42f5424b8a76 0x94642285ea849b 0x17aa129c58b0bd5 0x1d1c2f5425590fe) (w 0x97645b85ea84b3 0x17aa12bc2570bd5 0x6c4023406780ce 0x23e04785ea808f)) (q (w 0x17aa05ac0b50bd5 0x24c2f540338066 0x3ce07985ea8127 0x17aa02dc1b100b5) (w 0x5bc2f5401f803e 0xae266802a82df 0xeda0bbc32902ed 0x4aa059c3b10166))) (q (q (w 0x38a095c40b033a 0x13ec29a81c90532 0x42c03983d681c7 0x106c23d82630956) (w 0x33c094821f01d6 0x1c04095871d058a 0x1024239819d009e 0x9fc1eb404f8242)) (q (w 0x532039c4330916 0x11e43c181d10eca 0x197433481a1018a 0x13ec26384e70842) (w 0x151c0a28542818b 0x138410040cf89e6 0x22a2085c32505ca 0x794462412b873e)))) (q (q (q (w 0x516070859b1002 0x14f20a6c4d303a9 0x67627a850d0732 0x7120d8c0ed0c0d) (w 0x3220e4c4a7096e 0x136401140c9871e 0x74617485388047 0x1ae40f780cb0cdd)) (q (w 0x13cc0e540cb8696 0x756173826e8397 0x41621a810507ad 0x144a057c0af07ad) (w 0x1ba41874201898e 0x9961bb844b048a 0x20120dec0e70379 0xdc36642698a9a))) (q (q (w 0x201c2518160806f 0xfc06c4161810e 0x1364041810c84d7 0x43646288008107) (w 0x19ea136c34d03a5 0x129c027427386d2 0xa5a027c1210112 0x22604c845306fe)) (q (w 0x43a031c1ef00c5 0xd342fd410f86a6 0x1854076861e84eb 0x17f400c85fa81db) (w 0x9de36b85fa8033 0x9e618f849b0401 0x17ec13fc0070bf9 0xa2146c5ff0507))))) (q (q (q (q (w 0x4f2014c235020e 0x89a09ec2250992 0x4ec2ec422781ca 0x3ce07986208277) (w 0x712080c1010bb1 0xeaa147c08b035e 0x6c2148c04d070a 0x102c001415382a6)) (q (w 0xa561fd80028527 0x1762013c0270005 0x4dc2ec405580aa 0x14fc29186e6826f) (w 0xa6611b85a4852f 0x1a92139c54f04e5 0x14061429d8a0e 0x28c08e40c38bfa))) (q (q (w 0x2ac00f411d89ea 0x2ae27981f0803f 0x5da0f8c4d10f41 0x13d4105417789ea) (w 0x5e27a80168417 0x532132c4f104c9 0x13ec007429f83de 0x2261228088801f)) (q (w 0x17620c3c4f1030d 0x3ec2ec41a5834a 0x91620b85d881f7 0x1762150c4130bb1) (w 0x68c2ec42a3882a 0x4b609685d88347 0x176202cc0590bb1 0x4542ec40ff81fe)))) (q (q (q (w 0x45e08b85d8822b 0x1762081c1030bb1 0x4c42ec41338266 0x48609081cc8263) (w 0xf62027c473009d 0x19ba0e6c2210202 0xeaa112c22503ea 0x11ac06740218042)) (q (w 0x68c0a340cf841e 0xb9409141a5834a 0x83e02a800c8247 0x170c03e86c30129) (w 0x40c36a42a581e2 0xc6a154c2a10782 0x1e340f0426b84d6 0x8dc11741e18d0e))) (q (q (w 0x2fc09080908557 0x24411a42ad8172 0x24407f81be846b 0x6bc08081c481ff) (w 0x92e10d86790496 0x47e09d811f026d 0x9ba0f3c1e70425 0xa040be42138732)) (q (w 0x10dc14e85210466 0x5aa0bec2110a0e 0x13740d481850426 0x1882109c4f5031e) (w 0x354109860d027a 0x84c30681610c4e 0x4ea06ac62701aa 0x45401d814701f6)))))))))) (q (q (q (q (w 0xa8c08b80d68077 0x1514463816a81af 0x2ae1c784f50156 0xf5a07dc2cb03f5) (w 0x171a0b0c2450202 0x1ab40bd41fb8822 0x4ca0b1c45d02c6 0x1bf4137403b8076)) (q (w 0x5ee46d85fa8267 0x17fc302827503a5 0x15402c800c8427 0x17ec00185fc8503) (w 0xabe1a581d2853b 0x12ec40b87c10631 0xac627a85410a86 0x8215bc2470185))) (q (q (w 0x236c15b86070696 0xade07084cb0426 0x9ba12cc2590c31 0x11fc27f42b982fa) (w 0x41425c820b0906 0x9141cf81cd02c2 0x73615b85fa820b 0x8607083530041)) (q (w 0x356313854901a9 0x87c082420b8dae 0x3cc0fa83590d92 0x82c33c82470c0e) (w 0x188c1ff80030c2e 0x3ce10981cd0c1a 0x152c021817f0d09 0xe8c14683290c0e)))) (w 0x5fe36b810581e6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,16980287575),(3,15100207189),(4,1040455223477985427),(5,6510329873),(7,572025880072126511),(10,29140078370836),(11,77380661398322226696749271),(12,16107880660),(13,1884265),(14,972878685320429701),(15,959349742952816692),(16,8389558369),(17,414377898989232148),(19,1144040757645729877),(20,567042129450343658537599672372),(21,8560320682276428357652),(22,68010194893606654997430422),(23,1966185),(24,13429734148748914237484),(25,596759038729724023150615363636),(26,572025879132741702),(27,2619698892536864374823),(28,8191327264454791561351),(29,574460400068223070638363279400),(31,15436669071),(33,77078356133924276428005582),(35,9372085527150213128245),(37,9445872500154771898583),(38,53332018831392),(39,1031386442443857937),(41,69823015288879),(42,9195020328),(44,9195003944),(45,7969714098256210960437),(47,6510329941),(49,4612194982366664106037),(50,5704810549),(51,74659729681894428019818548),(52,1148538315932745878),(53,108308673986630),(54,3557105681),(55,4353900032385777819695),(57,77380144830940816575168676),(58,6510190624),(59,88255274455431388676268036),(60,9445746394417134674080),(61,1148557009174143191),(64,69827377619015),(65,14647129172425581174790),(66,69827377242133),(68,572025879065714767),(69,10000425012),(70,119860794851527),(71,972894630654926900),(72,10000310324),(73,950360687451996212),(74,14295408692),(75,68726725247036),(76,69827377635407),(77,508963388580823108),(78,1237124),(79,140202833797267),(80,9408884439714182652111),(83,1148557008301646014),(84,131949717749847),(85,9445881522747994808535),(86,1148538315999994006),(87,70126147029229946415054908),(88,999917878962077875),(89,9445746397716005126329),(90,8892375604550803234868),(91,4353900032386247680047),(97,2072790),(98,4686036006805437251688),(99,9445746396066469290144),(100,77380661308242536896782496),(101,8560320643241886785589),(102,6241632277),(103,9408920468511067455663),(104,698225990771489792647470661644),(105,69825901322327),(106,9408924968255692210229),(107,9076883578784056729640),(110,68723637919792),(111,6510313489),(113,314474553264213543429564104766),(118,1144053407936053374),(119,287220224957064504802296365062),(120,534854477731978015660810477628),(121,1148544363850793000),(122,1148550411634614491),(123,572025878663045173),(125,633901471333094497890808266959),(126,9445746397715736666272),(127,846777893941313576),(128,125905154768936),(129,125905155432488),(130,9408920467960505532456),(131,125905155432500),(132,4686036006255144190012),(133,69219305198682468769243342),(134,1819524074956095532),(135,138552692973661),(136,68725181480980),(137,9408979022453518639324),(138,96218475716648),(139,127005338427432),(140,135255031472341),(141,15101255878),(142,140202162667718),(143,70126183868674899044253736),(144,12415574057),(145,9003024538847128756420),(147,68726725189692),(149,140202229817542),(150,101716705206312),(151,508960090381574231),(152,6789194543930004275240),(153,633898146196763218805878522016),(154,68727664844845),(155,8560118003803140194344),(156,53332622827552),(157,8560118009300698333224),(158,6778691637),(159,9003096605238333579460),(160,567488191557648428),(161,1010196855121254340687550840876),(162,38386973846481628467527721),(165,9371513496330056687701),(166,563009331076177940),(168,7315234848),(169,522470888928092228),(170,77380144799408472895103136),(171,490925348289355796),(172,69827377766487),(173,8388943889),(174,9445872477611964604468),(176,8892393618947298459688),(177,633902378396466153429483135184),(178,563003285440143392),(179,623995533130310267332200071364),(180,8449622214436684669076),(181,77380661434359821083853020),(182,1040453574210543748),(183,1085494519158644788),(184,287229292823183934992303783956),(185,572025878998401077),(187,1148544363917959383),(188,9335137992517187469517),(189,14227873845),(190,77380661434359820882386996),(191,77077876473532458704740392),(192,1040450275608510599),(193,68727664771132),(194,139103053717710),(195,88859885128365020432351272),(196,9408979023553701355727),(197,609133602681357481412095959123),(199,1148557009375387855),(203,69825498677327),(206,1153061708313092311),(207,15436791927),(208,69827377856572),(209,132503030849576),(210,132503634845736),(212,1148557009375371469),(213,71335183677961896652873934),(214,12550823988),(215,12013690932),(216,8322211925),(217,32988905898004),(218,963886876879142965),(220,1148550411634647206),(221,1013431426824708302),(222,9445881516150522314965),(223,846777896022474804),(224,9002857885867223318580),(225,572025875709927444),(226,9002839868169239298100),(227,1031444175261311109),(228,1112490274037334068),(229,77078245412926886963200178),(231,95044101807852368031282544596712211345976393707405356),(232,73752887684684618646315140),(233,7584096348),(234,117112150016204),(235,55531042029576),(236,1148557008704381135),(240,534855082268683806469490794558),(242,3020234784),(243,563013729055580180),(244,68727262117947),(245,29140078297108),(248,68725584339012),(251,30226466282644251840389124),(253,77380144857963515462033613),(254,139100906020916),(255,69822142816288),(256,68727664902236),(262,972859992817410181),(263,80273543823400),(264,16980549684),(265,16107962580),(269,16443416628),(272,16443547700),(273,1153061708514320556),(274,68726255525973),(275,999912929481638033),(276,990910679573217332),(277,68726255427661),(278,972894631594852404),(279,118211795779636),(281,139100905914420),(282,1031425481684066356),(284,1022420481855488052),(285,1022418281489924148),(287,8117540287058696765492),(289,1148557009375043636),(290,132506789388328),(291,1148557009375387700),(292,9408979020803512696884),(293,7969952787936882098216),(294,1139534415213010996),(295,1148550411231879313),(296,959367887646392372),(297,120960709206068),(298,7969961814928219332660),(299,9408979020803647176756),(300,564565342234447607676690669620),(302,6788964824610383765556),(306,4169432591650964299855),(307,224306412503116),(308,1148550411231813822),(309,69521425955105634350530710),(310,7584096341),(313,1139543211977056444),(314,14227873885),(315,14228103221),(316,563009333223923780),(319,15101247573),(320,9799016488),(321,15101247700),(322,9002984002601856114836),(324,5192928284428424283132887354212540),(326,14363033696),(327,1098979475155214388),(328,311990209745647764845791658016),(329,62128246136873),(330,62129319895125),(331,5192928283521803781967651052036128),(332,4645206653714554904503728015835196),(333,224854020571180),(334,14363033704),(335,68726724927508),(336,128108608659496),(337,132506789404712),(338,534854476883387255873524768828),(339,9076770979996205965462),(340,1040457422299242536),(341,1031442526463107124),(342,7969714098255405555753),(343,68727060832341),(344,77380661330763833635692734),(348,633902378470275652669387948084),(355,76473782561602588541460497),(356,73753035317191154599231637),(362,69827377872990),(373,69827377856604),(383,990910679573102740),(395,1153060608667254972),(397,999917878962077846),(400,141304223629408),(411,114912320618564),(414,522470889196527684),(426,37782363340203724858834988),(484,901257829432703996034072281156),(486,9445746396616225054880),(498,19608222563471558257229542987000856580),(502,27112480814),(506,572019281996062790),(508,127008694263992),(527,5172633493308612027649046307143830),(531,33853944789819433645621292),(534,1139534415213011140),(541,1144039658134102101),(545,1135039063399170237),(546,77078319244940828349309135),(583,2515298598550983041090666382344268),(618,68726255476821),(640,38386900045993434027507756),(655,1085491219885859022),(668,73752887684684622807072900),(673,1153061708313116862),(674,139103322218702),(684,53332622876704),(688,213858904293420),(692,468429892288651341),(695,1143996227424780340),(699,3350821),(702,1013428675763421320),(703,9335137996365948010660),(707,216060075294796),(711,220458121805900),(717,222657145061452),(720,604184865318429859854844076052),(723,33853465129440271045066768),(734,3557163040),(753,5839167529),(758,963872030854643752),(791,16913301621),(799,16108011625),(805,9408852906269715611798),(806,17114521813),(813,68727664902197),(815,135255031472338),(820,69827377872958),(822,42041906573270440252408935167459459104),(823,563003285440069692),(825,3320765255823988736044),(826,14295408774),(827,414377898519330836),(828,12415565864),(831,1139534415481462938),(835,572019281996005438),(837,69827377766453),(841,108308875313222),(852,131956697178221),(861,15301517381),(868,563000536661000252),(871,122602056810528),(875,8389304373),(878,9664602161),(879,9445746397715198877729),(888,60480052568102),(889,69827377668156),(890,38387490413869084560539692),(893,9445746394417134698656),(895,1144039658134085701),(896,508963937061052424),(899,69827377725500),(900,121504558719036),(918,2064445),(919,77380661402831873436532908),(920,138553900974141),(924,16107995241),(925,139653278580841),(926,1867881),(927,125358553505876),(932,382843355748802580),(933,9445881522749001416894),(936,53332018855968),(938,69825498669088),(945,572025879736918076),(951,9408979020803647135934),(953,563007134804648013),(964,14967038078),(965,77078319285472674971369662),(967,8389533713),(982,1824027674583752780),(983,1783495277937418316),(984,4612194982366664065072),(989,468427692862636064),(999,118759605018759),(1000,32988906012692),(1002,972878685320413319),(1009,55531511914516),(1019,3557179412),(1023,9445881521099398504670),(1025,8389115936),(1030,9408979023553500029150),(1041,9076798003793396162695),(1046,77380661380308926557970608),(1051,62126568153129),(1053,12819111984),(1059,972885833756622981),(1081,995359295028215861),(1082,55530706485316),(1088,2080887),(1098,8389115952),(1101,6510067760),(1102,12818587696),(1105,6510051376),(1117,8302025743299115614368),(1122,222109872152620),(1131,6510313552),(1132,4353900032388126728239),(1133,6510256181),(1134,9335115478367811158180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x30405d80590139 0x444073807d039b 0x5fc0fa86790652 0x1c2fe80f3020a) (w 0x9ba082c5fb01e6 0x624194817702f2 0x41427a838f0c0e 0x3cc00385fd01e6)) (q (w 0x10e42a2831682ff 0x19fa105c54d031e 0x1194137814703b6 0x1ec0c782730416) (w 0x1b5c0bf407b814e 0x76e123860682ff 0x200a0bfc17f020a 0x81413780fd01b6))) (q (q (w 0xca40bb82b101f6 0x3cc1c781050a9a 0x20b207dc17f0a22 0x404039826f0596) (w 0x9fa039c54d048a 0x5aa079c0f301f6 0x3cc2fd40fb8a8a 0x3f646d85fe81e7)) (q (w 0x4160f38427053d 0x5020bbc6d70c0d 0x1be0f381b700de 0x1074093c1f5024d) (w 0x1b2410f80ae82ff 0x11408f40af83ea 0x18fc14e4045826e 0x91e27486028417)))) (q (q (q (w 0x2b425681c707b1 0x152c05540ad8c96 0x40c05180ac8157 0x3f41c7832902da) (w 0x3cc1e082a10142 0x181c0318600815b 0x2b430287390156 0x6600c80fd01e6)) (q (w 0x12e40b180a10a3d 0x3d42a6838f0ffe 0x6415180fd04fe 0x974300401981e6) (w 0xa1c22181be80c7 0x8841ea83d90592 0x2861e082a10202 0xf6420d821f04f1))) (q (q (w 0xf04080822107aa 0x5f40ce826e8157 0x712056c18f0a92 0x35c1648147035a) (w 0xf040b781010442 0x17fc03180d78546 0x117405686070cf2 0x3cc00c821309e6)) (q (w 0x2b60d681c080c7 0xd64055c2a10155 0x17f20b7c01901e6 0x235a0bec0630362) (w 0xd2c0a9800304b6 0x17b412c41538996 0x641a580ab02a6 0x17fc0be80f300c6))))) (q (q (q (q (w 0x8440ec80fa80c7 0x3ee1c784f30a96 0x64079867907f1 0x1514089415380c6) (w 0x64079821103b2 0x5bc303411380c6 0x5fc30c416f8226 0x44c303861d02de)) (q (w 0x44e031800702a6 0x54e2a681890571 0x6e4039812d01ad 0x49a039c0f509e6) (w 0x153416884810836 0x181c039844504de 0x117415180f502a6 0x6407984f30226))) (q (q (w 0x110a00cc5fb00c6 0x62c4394063850e 0x203400b844702d6 0xca41c784f50a96) (w 0x3f400c84010c0e 0x20da00bc6d70996 0x5c3014073840a 0x152c039874a802f)) (q (w 0x5e00b820a80e7 0x10e2a580c90085 0x3f400b812107f1 0x236c30b40c98032) (w 0x3f600c82930192 0x64279839700e5 0x5e07e801702ee 0x5c039c5e30c39)))) (q (q (q (w 0x107a00bc0190192 0x1e2405180e5113a 0x14b42ff82c70b9a 0x181c108850709ea) (w 0x64205819b002e 0xb04070866c8193 0x17fc3c480cf0466 0x66c10885070a5a)) (q (w 0x32400b80190816 0x3262ff82af0c0e 0x3ec053883b0085 0x1732021c3290c0e) (w 0x2e40ad800d00ae 0x1cb4088807d0072 0x10c28880e70146 0x27c1c780190336))) (q (q (w 0x5e00b80c90652 0x181201cc2390591 0x28c1064017802e 0x6414985fc8087) (w 0x6400b8073002e 0x103c00c40178bf6 0x5c3b780c280e7 0x7b445180d4813f)) (q (w 0xa2412440c9802e 0x84404f821d03ba 0x17fc30380e10a92 0x27e10280c9002e) (w 0x87c01540c98dae 0x1740e380288057 0xbb4006826f0122 0x47409580690986)))))) (q (q (q (q (q (w 0x39406c803f00c2 0x28c06f85cd044e 0x7cc21480968053 0x18041de88d90282) (w 0x81430182470052 0xca014c52d0f12 0x89428986010836 0xa422e878b09f2)) (q (w 0x7a42888205002e 0x14b43c4834b0996 0x64207809f0192 0xce207829c8053) (w 0xa62ff80290032 0xd2c3378031012d 0x81405386068063 0xa400385fd0052))) (q (q (w 0x87436f8516807f 0x80419d80b280bb 0x3e42bb85b90856 0x4a407580110382) (w 0x78c0a08175024a 0x14b402e81dd03de 0xfc00c84cb08e6 0x9c427c84bd0952)) (q (w 0x1504286826f05a2 0x9a42a6838f09ea 0x4600b8029040a 0x5040ba86f10e61) (w 0x1444265805d03c6 0x1174137801105a2 0x150c27c850d088e 0x14b427a838f0a82)))) (q (q (q (w 0x5c01482690a9a 0x1c2fe803f040a 0xe3c39740118052 0x524146854d09ea) (w 0xa41d180730022 0x226c008c017040a 0x1ec30340298bfe 0x4400b821703ba)) (q (w 0x225400185fd0052 0x50a008c0730022 0x8540b283af056a 0x158414d85b30062) (w 0xa6265834b03d2 0x5c2ff88db03b5 0x63411280288063 0x6401885ff0326))) (q (q (w 0xa74008801708e6 0x1732014c019081e 0x5c0088199049e 0xa2008c0190052) (w 0x462fd80110506 0x153407a81fb04dd 0x1934008401988ba 0xc6193816c8053)) (q (w 0x8201fc07d053d 0x18bc010405d899a 0xc9c04a828480c3 0x1852034c21b05ca) (w 0xd3430a407391b6 0x1ce014807280f7 0x1f8c33b80770045 0xe940418001010e))))) (q (q (q (q (w 0x166c3d785750ea2 0x1cc1ba837b009a 0x9d41d740238ab2 0x1fc0a780d0809b) (w 0x5c41d28207118a 0x7b42de804d0432 0x1eb41bd858f0ae6 0x1854266875500ea)) (q (w 0x9d41d5404d8052 0x8e0708023009a 0x42a026c2a107a9 0xe340dd8387071a) (w 0x1de102826a80e7 0x1fe00680a5054d 0x28c1c880e704d5 0x1bec03c808c8107))) (q (q (w 0x13203cc0e70236 0xc02026c3c109c2 0x744006408d83aa 0x7bc0158748813f) (w 0x13e162804e8057 0xf8a053c33f025d 0x64423a83e1006e 0x108c250806f01ba)) (q (w 0x1343004037836e 0x106c20e80eb0c06 0x1be0f7829f0366 0x1bd433980b70cd1) (w 0x22406980350386 0x79c12084e907fe 0xa430440b3899a 0x682064c5fd016f)))) (q (q (q (w 0x1f42067c1f90852 0x181a068c1df034e 0x55c0a640c38186 0x4e42cd40d583f2) (w 0x38403a87550f5a 0x3760f6810d01b3 0x109c2808405039d 0x332075c4fb09d6)) (q (w 0x1c1c059859b118a 0x904044803501a6 0x25a066c1ef07fe 0xaec1a7825f04f6) (w 0x21604280b2812f 0x3c103827d01d5 0x13ac08481a10e0e 0xa841e088dc801f))) (q (q (w 0x187401486388167 0x3e600880ec81d7 0xda07dc0110c29 0x7bc266829f01a2) (w 0x354082403787f6 0xfc07840d5899a 0x46201fc1ef083a 0x58c3ff40fd89ee)) (q (w 0x2414080b8820b 0x2619480a301ce 0xaa4018838700e5 0x1ce02580788063) (w 0x3f4300813d0bf5 0x2603e800880f3 0x1e630180790bf9 0x206040809910e9))))))) (q (q (q (q (q (q (w 0x1d8a03cc0790bfd 0xe4c082409983de 0x2401540fd8596 0x168403240098542) (w 0x181c26d81ed010e 0xf0415085fb0012 0x180c03c85fd0062 0x33c00740098bfe)) (q (w 0x181c00481ef0c02 0xc241468009000a 0x11c303402b8012 0x7bc35481a08063) (w 0x24002860708e6 0x26401840478056 0x11c30780090a5a 0x242ff80070056))) (q (q (w 0x58c06d82968057 0x111413782d102aa 0x3d42a684f308ba 0x3ec19582a30c12) (w 0xac07d80050c0a 0xc600485ff000e 0x30c3008739007d 0xcac01884730612)) (q (w 0x17fc003802b01f6 0x1f4046402b8012 0x4fc06a802d0462 0x106c13e80e7013a) (w 0xcec10282090cb6 0x13ec0f7870702e6 0x13841e183090186 0x242ff84730656)))) (q (q (q (w 0x6aa016c02b0552 0x106c07380c7079a 0x7bc38381a10676 0x154419583090186) (w 0xa84016852d000a 0x242ff802b0782 0x153407e8018805b 0x87200cc2a10c12)) (q (w 0xc606d80e90dba 0x16c02487010b99 0x87c018809d0172 0x1bc03e816902ce) (w 0x30c017860503de 0x138400283c10542 0xb400c832b0552 0x24184802b0bfe))) (q (q (w 0x180c0048309051a 0x1734072805a8033 0xc741b8800b0057 0xb940c086750146) (w 0x642fe84f7064e 0x174061400b87be 0xf7c00c800b0612 0xb602e80188017)) (q (w 0x181c1f980cb0e75 0x1854076861f0006 0x3dc2fd40038022 0xc1ef80190016) (w 0x30c1ef80190016 0xf7c00c800b0046 0x2e08182988007 0x8e2a6832b0379))))) (q (q (q (q (w 0x7bc15286090c0a 0x272018c4cd0656 0x173403e805b0016 0x8c302878f006e) (w 0x182419581ef099a 0xffc018860101ce 0x67c016805d0bfe 0x1a2c005c0c30006)) (q (w 0x3340428150805b 0xb400c81ef0342 0x161a005c0c30016 0xd40c3857901a6) (w 0x6c16a824108a6 0x6600183790c06 0x1852005c00b0bf9 0x641464027804e))) (q (q (w 0x2c07980270186 0x2c0da40198006 0x2dc005c0c30032 0x65403e802a8033) (w 0x38410e80dd03d6 0x2c19380a303da 0xcdc45d40278032 0x10b410f811b01ce)) (q (w 0x1a4c091402b86ce 0x22ec11e84a70566 0xb9408d80e70cbe 0x7bc2ff87070676) (w 0xac2ff402d8016 0x2c013802d0c0e 0x9e0bd80198032 0x784015c32100e5)))) (q (q (q (w 0x39c1c8826b040a 0x181c2ff83290146 0xc2401380090006 0x2c18480c90016) (w 0x2400c82768013 0x24001801a8013 0x3840f280dc8007 0x17fc18480c90006)) (q (w 0xc0c680528013 0xc00a84cd01de 0x6603680028017 0x1c400084a107c9) (w 0x34400a87f70c06 0x1f40f6800d0016 0x15f405d801d007a 0x28c194812107f2))) (q (q (w 0x2408d823d01ce 0xc24064800309ce 0x30c000c003081e 0x15c04e400980ba) (w 0x1f3c33a805b0182 0xcac00c85cd01d2 0xc09080090bfe 0xc2078001053a)) (q (w 0x19e411d857e8003 0xe0008101048a 0x364004c3ed0289 0xebc15d81ff0eaa) (w 0x614145833b01c2 0x430382530017 0xc0148609002b 0xe0008607012a)))))) (q (q (q (q (q (w 0x19e412581c900fd 0xb9419380950202 0x17fa00cc0010556 0x4303824d0006) (w 0x540e986388007 0x401482530676 0x6412680030bfe 0x43038253030a)) (q (w 0x181c00285fc8007 0xcd441140038006 0x724147826f001a 0x6419382530556) (w 0x40411080950cf2 0x5600080690002 0x412280b50405 0x4c402080bc8033))) (q (q (w 0x8dc0af800d00aa 0xa3c11681ad0406 0xcac0df8093038a 0x144411080950cf2) (w 0x6e00081010006 0xa84026806307b1 0x40400185110442 0x4c0fb40278002)) (q (w 0x904131809b012e 0x180c1608265014e 0x640138605005e 0x8ec2ff81ad03ba) (w 0x19e400d8251037e 0x144417783c3012a 0x17f400081010006 0x1cb43844013802a)))) (q (q (q (w 0x428880c90452 0xb940018327002b 0x842ff40198bfa 0x9e00184c70037) (w 0x98412081cb0c05 0x60c10f860909f2 0xba40d7808f0e0e 0x15c11f800d0676)) (q (w 0x4001804900a2 0x2740838298805b 0x1734074802d0172 0x9c195872d02b6) (w 0x131c2888095081e 0x400c80130006 0x4e00086788007 0x68c01d808b0019))) (q (q (w 0x8ec11981fd004a 0x10c42bf81610472 0x6600082450202 0xb2425f86cf0645) (w 0x69407081ad038a 0x154052813b008a 0x19c06b83530442 0x400182450202)) (q (w 0x3402c811e804b 0xb60578614804f 0x19c06b8025004d 0x4040018221051e) (w 0x643038001048a 0x51a012c5fd0026 0x57408a8233015a 0x402a813b026e))))) (q (q (q (q (w 0x4dc08b82328063 0x34013805901fe 0x9e000828f0062 0x1d5403a82c1091d) (w 0x18140cb844901c2 0xc1e182750c06 0x18e403d81d28063 0xfcc15080030062)) (q (w 0x4041108607004e 0xe8c01285530026 0x1cb438340318002 0xc41a980c90a22) (w 0x960128003002e 0x22018c0210c0d 0x36403a875503fe 0x32413a819701c2))) (q (q (w 0xb2004c0250006 0x64303810f02b2 0x4408082450026 0x6600080090006) (w 0x6418480030065 0x6c42fd40198012 0x18d2012c1590006 0x52c30382950156)) (q (w 0x9407c86150c72 0x400180110612 0x17ec1498604804b 0xc0048019004a) (w 0x88401c81be8013 0x24200cc0010006 0x410d40258002 0xce0008220805b)))) (q (q (q (w 0x90a01ac001045d 0x412940378002 0xee00082548073 0x15ba01ec00104ad) (w 0x404a403f8002 0x7e000801e8083 0x402022c0010499 0x414740478002)) (q (w 0x1460008234809b 0x62000c0010141 0x2cc15080270a3a 0x6601980470026) (w 0x600180130001 0xaa013c72d0de5 0xae00485ff0652 0x17ec01580270c0d))) (q (q (w 0x24001828d0006 0x9c0088608804f 0x14400640278006 0x8f418d80b1014a) (w 0x14d41b8849907c2 0x20a006c4490d0e 0x94021402b840a 0x11cc00c8000804b)) (q (w 0xac0064001804e 0x32401780010c06 0x4c02680111102 0x9c2398033008e) (w 0x17fc19483090006 0x1dc0f040018012 0x940b6400d87be 0x13c2e6800d0c06)))))))) (q (q (q (q (q (w 0x28c1c886090652 0x9c000840d01ce 0xc00b80090bfe 0x24146802708e6) (w 0x211c29c40018006 0x10401a83270146 0xe00082e5005a 0xc009800b0071)) (q (w 0x2400a86068013 0x17f42fd82e5064e 0xf2417940098bfe 0x15a42cd85b70d76) (w 0x1d5402f83af06f6 0xc4288827501c2 0x2426582ef0c02 0x2e000873d0002))) (q (q (w 0x3626a822b01c5 0x24136800b0bfd 0x2e0ac80098bfe 0x2400bc3090185) (w 0x1802004c5ff0016 0x1142fe400b8002 0xc9400a40198c0e 0x6400ac5fd05ca)) (q (w 0x7410740198012 0x39c051803b017e 0x2400ec3290026 0x153c0258132804b) (w 0xca41c880e702f2 0x181c2fe86050012 0x241d1800c804f 0xe8c012828c801b)))) (q (q (q (w 0x32012c0190012 0x7c4133400d89ce 0xa6c35d87730102 0x17ec0068209040e) (w 0x6400084fb026a 0x2c0128407004e 0xab402481d6801b 0xcac02081cc8033)) (q (w 0xc2414e802581ce 0x9e00680130012 0x2400380250e7d 0x3400980270002) (w 0x9e00b800c800f 0x22417f85a700d5 0xcec1ad83470482 0x1cb40ad8707001e))) (q (q (w 0x241d1832b0082 0x3427d81350a22 0x1e00380270016 0x1f5405d801f013d) (w 0xcac02080e70182 0xa32007c001005a 0x2418483a3000e 0x4c0124007801a)) (q (w 0x180c00c816c801b 0x46c2fd823d07ea 0xca4022801d0146 0x18042fe839101ce) (w 0x400380090c0e 0x7cc1aa85fa8033 0x54228844f03c6 0x1cf417580c50342))))) (q (q (q (q (w 0x1c23980090d52 0x2600b80010032 0x11cc354872d0341 0x40048511000e) (w 0x181c00280c9000f 0x9bc1cd803c8013 0x152401b8223030a 0xc07d40158352)) (q (w 0xe00380130c3e 0x1ec07087bb0521 0x132400e85ff067a 0x1c177861f0c62) (w 0xc39d86ff0002 0x6a001c001000e 0x3ec002863b001e 0x1c00986310992))) (q (q (w 0x1c21d400f8002 0xe001800f0002 0x3e00180290bf9 0x842ff800d0021) (w 0x3c00286070c5e 0xe00080030022 0x2a2006c00701f5 0x10c2ea400f8042)) (q (w 0xe429c833b01be 0x1c01682e5064e 0x1401840138002 0x18a426480130c3e) (w 0xfc00080070c62 0x540184013800e 0x401486190992 0x140308606802b)))) (q (q (q (w 0x400985ff002a 0x3aa002c00701f6 0x13240074013800e 0x1431280130c5a) (w 0x1c30440058002 0x3c011800c801f 0xa002c605000a 0x7d4078400d8816)) (q (w 0x343d886008027 0xc00282c10336 0x3ec2ff80090002 0x1140614001800e) (w 0xcac00940038c0e 0x2c001800d0082 0x1c07d8001000a 0x44007400185de))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h32 h36 h44 h60 h64 h76 h79 h91 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1547 u78 78) u96 96),(R u60 Z2656 60),(R (R Z4057 u27 27) u91 91)⟩,⟨(R u14 Z466 14),(R u101 Z1933 101),Z2906,(R u14 Z466 14)⟩,⟨Z924,Z2166,(R u57 Z3117 57),Z924⟩,⟨(R u85 Z1166 85),(R Z2404 u15 15),Z3506,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1723 36),Z2767,Z4133⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 Z1986 101),(R u57 Z2927 57),(R u79 (R u76 Z543 76) 79)⟩,⟨Z989,Z2221,Z3205,Z989⟩,⟨Z1205,(R u79 Z2428 79),Z3666,Z1205⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1773 36),(R Z2802 u117 117),(R u65 Z128 65)⟩,⟨(R u76 Z617 76),(R u36 Z2028 36),(R u121 Z2943 121),(R u76 Z617 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u14 Z2333 14),Z3260,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1336,(R u121 Z2516 121),Z3825,Z1336⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2839,(R u79 Z331 79)⟩,⟨(R u32 (R u14 Z793 14) 32),(R u57 Z2076 57),(R u121 Z2980 121),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1106 85),Z2358,Z3323,(R u85 Z1106 85)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z2615 u179 179),Z4026,(R u32 (R u14 Z1503 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1562 32),(R u60 (R u36 Z2664 36) 60),(R (R Z4064 u27 27) u91 91)⟩,⟨Z479,(R u101 Z1939 101),Z2910,Z479⟩,⟨(R Z930 u81 81),Z2170,(R u121 Z3137 121),(R Z930 u81 81)⟩,⟨(R u85 Z1171 85),Z2411,Z3524,(R u85 Z1171 85)⟩⟩,⟨⟨Z87,(R u36 Z1728 36),Z2771,Z4140⟩,⟨(R u76 Z596 76),(R u101 Z1996 101),(R u121 Z2931 121),(R u76 Z596 76)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u76 Z2256 76),Z3209,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690,(R u57 Z1245 57)⟩⟩,⟨⟨Z141,Z1808,Z2811,Z141⟩,⟨(R u14 Z684 14),Z2035,(R u60 (R u57 Z2948 57) 60),(R u14 Z684 14)⟩,⟨Z1076,Z2340,Z3292,Z1076⟩,⟨Z1340,(R Z2562 u178 178),Z3871,Z1340⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1889 101),Z2849,(R u79 Z346 79)⟩,⟨(R u76 Z821 76),(R u121 Z2100 121),(R u60 (R u57 Z3001 57) 60),(R u76 Z821 76)⟩,⟨(R u85 Z1110 85),Z2369,Z3328,(R u85 Z1110 85)⟩,⟨(R u14 Z1510 14),Z2641,Z4033,(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1601 u91 91) u96 96),Z2674,Z4120⟩,⟨(R u76 Z499 76),(R u37 Z1961 37),(R u57 Z2918 57),(R u76 Z499 76)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2192 u44 44) u171 171),Z3158,(R (R Z957 u17 17) u27 27)⟩,⟨(R u32 Z1191 32),(R u79 Z2415 79),Z3610,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z92 1),Z1755,Z2790,Z4147⟩,⟨(R u76 Z605 76),(R u101 Z2000 101),(R u121 Z2935 121),(R u76 Z605 76)⟩,⟨Z1036,(R u37 Z2284 37),Z3231,Z1036⟩,⟨Z1288,Z2482,Z3773,Z1288⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1814 u97 97) u100 100),Z2815,(R u76 Z172 76)⟩,⟨(R (R u14 Z695 14) u142 142),Z2051,(R u57 Z2952 57),(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1080 21),(R u14 Z2344 14),(R (R Z3312 u96 96) u124 124),(R u21 Z1080 21)⟩,⟨(R u21 Z1449 21),Z2586,Z3911,(R u21 Z1449 21)⟩⟩,⟨⟨Z406,Z1905,(R Z2856 u117 117),Z406⟩,⟨Z898,Z2135,(R u57 Z3013 57),Z898⟩,⟨(R u21 Z1131 21),Z2382,Z3430,(R u21 Z1131 21)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z2646,Z4042,(R u32 (R u14 Z1514 14) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2698 u100 100) u124 124),Z4125⟩,⟨Z512,(R u37 Z1972 37),(R u57 Z2923 57),Z512⟩,⟨Z972,Z2217,(R (R Z3182 u64 64) u190 190),Z972⟩,⟨(R u32 Z1199 32),Z2420,Z3635,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1760 u97 97) u100 100),Z2794,Z4164⟩,⟨(R u76 Z613 76),Z2019,(R u121 Z2939 121),(R u76 Z613 76)⟩,⟨Z1040,Z2325,(R (R Z3235 u64 64) u191 191),Z1040⟩,⟨(R (R Z1312 u28 28) u154 154),Z2486,Z3817,(R (R Z1312 u28 28) u154 154)⟩⟩,⟨⟨(R u76 Z181 76),(R u36 Z1824 36),(R Z2830 u53 53),(R u76 Z181 76)⟩,⟨(R u79 Z775 79),Z2064,(R u57 Z2956 57),(R u79 Z775 79)⟩,⟨(R u21 Z1085 21),(R u14 Z2348 14),Z3318,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),Z2591,(R (R Z4018 u27 27) u91 91),(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1910 37),(R (R Z2881 u64 64) u184 184),(R u1 Z420 1)⟩,⟨(R Z908 u17 17),(R (R Z2143 u44 44) u170 170),Z3105,(R Z908 u17 17)⟩,⟨(R u21 Z1144 21),Z2388,Z3500,(R u21 Z1144 21)⟩,⟨Z1518,(R u36 Z2650 36),Z4049,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1550 u78 78) u96 96),(R u60 Z2658 60),(R (R Z4058 u27 27) u91 91)⟩,⟨Z469,(R u101 Z1934 101),Z2907,Z469⟩,⟨Z925,Z2167,(R u57 Z3118 57),Z925⟩,⟨(R u85 Z1167 85),(R Z2406 u15 15),Z3517,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1724 36),Z2768,Z4134⟩,⟨(R u79 (R u76 Z545 76) 79),(R u101 Z1987 101),(R u57 Z2928 57),(R u79 (R u76 Z545 76) 79)⟩,⟨Z992,Z2222,Z3206,Z992⟩,⟨Z1215,Z2435,Z3668,Z1215⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1774 36),(R Z2803 u117 117),(R u65 Z129 65)⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z2029 36),(R u121 Z2944 121),(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1060 85),Z2335,Z3261,(R u85 Z1060 85)⟩,⟨Z1337,Z2541,Z3854,Z1337⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2840,(R u79 Z335 79)⟩,⟨(R u32 Z797 32),(R u57 Z2080 57),(R u121 Z2981 121),(R u32 Z797 32)⟩,⟨(R u85 Z1107 85),Z2361,Z3325,(R u85 Z1107 85)⟩,⟨(R u32 Z1504 32),(R Z2616 u179 179),Z4027,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1579 u15 15) u27 27),(R u60 Z2665 60),Z4114⟩,⟨(R u76 Z488 76),Z1958,Z2911,(R u76 Z488 76)⟩,⟨Z936,Z2181,(R u121 Z3138 121),Z936⟩,⟨Z1182,(R u79 Z2412 79),Z3525,Z1182⟩⟩,⟨⟨Z88,Z1729,(R Z2776 u53 53),Z4141⟩,⟨(R u76 Z599 76),(R u101 Z1997 101),(R u121 Z2932 121),(R u76 Z599 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u76 Z2262 76),Z3210,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u36 Z151 36),Z1810,Z2812,(R u36 Z151 36)⟩,⟨(R u14 Z687 14),Z2045,(R u60 (R u57 Z2949 57) 60),(R u14 Z687 14)⟩,⟨(R u21 Z1077 21),Z2341,Z3293,(R u21 Z1077 21)⟩,⟨(R u76 Z1434 76),(R Z2563 u178 178),Z3900,(R u76 Z1434 76)⟩⟩,⟨⟨Z401,(R u101 Z1891 101),Z2850,Z401⟩,⟨Z883,(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60),Z883⟩,⟨(R u85 Z1111 85),Z2372,Z3425,(R u85 Z1111 85)⟩,⟨(R u32 Z1511 32),Z2642,(R (R Z4034 u27 27) u91 91),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1608 32),Z2677,Z4122⟩,⟨(R u76 Z500 76),(R u37 Z1969 37),(R u57 Z2919 57),(R u76 Z500 76)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z2193 u44 44) u171 171),(R (R Z3179 u64 64) u190 190),(R (R Z962 u17 17) u27 27)⟩,⟨(R u32 Z1193 32),Z2416,Z3612,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1756,Z2791,Z4152⟩,⟨(R u76 Z610 76),Z2011,(R u121 Z2936 121),(R u76 Z610 76)⟩,⟨Z1037,(R u37 Z2287 37),(R (R Z3232 u64 64) u191 191),Z1037⟩,⟨(R (R Z1309 u28 28) u154 154),Z2483,Z3810,(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨Z173,(R u36 Z1819 36),Z2823,Z173⟩,⟨(R (R u14 Z696 14) u142 142),Z2052,(R u57 Z2953 57),(R (R u14 Z696 14) u142 142)⟩,⟨(R u21 Z1081 21),(R u14 Z2345 14),(R (R Z3315 u96 96) u124 124),(R u21 Z1081 21)⟩,⟨(R u21 Z1456 21),Z2588,Z3916,(R u21 Z1456 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1906 37),Z2859,(R u1 Z408 1)⟩,⟨Z901,(R (R Z2138 u44 44) u170 170),(R u121 Z3036 121),Z901⟩,⟨(R u21 Z1133 21),Z2383,Z3446,(R u21 Z1133 21)⟩,⟨(R u32 Z1515 32),Z2647,Z4043,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2753,Z4126⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u37 Z1974 37),(R u57 Z2924 57),(R (R (R Z533 u12 12) u15 15) u27 27)⟩,⟨Z981,Z2218,(R (R Z3184 u64 64) u190 190),Z981⟩,⟨(R u32 Z1200 32),(R u79 Z2424 79),Z3661,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1761 u97 97) u100 100),Z2795,Z4167⟩,⟨(R u76 Z614 76),(R u36 Z2022 36),(R u121 Z2940 121),(R u76 Z614 76)⟩,⟨Z1041,Z2329,(R (R Z3236 u64 64) u191 191),Z1041⟩,⟨(R (R Z1314 u28 28) u154 154),Z2487,Z3820,(R (R Z1314 u28 28) u154 154)⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1830 36),(R Z2832 u53 53),(R u76 Z184 76)⟩,⟨Z777,(R u57 Z2067 57),(R u121 Z2977 121),Z777⟩,⟨(R u21 Z1086 21),(R u14 Z2349 14),Z3319,(R u21 Z1086 21)⟩,⟨(R u85 Z1487 85),Z2592,Z4023,(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1911 37),(R (R Z2884 u64 64) u184 184),(R u65 Z450 65)⟩,⟨Z920,Z2161,(R u57 Z3106 57),Z920⟩,⟨(R u85 Z1156 85),Z2390,Z3501,(R u85 Z1156 85)⟩,⟨(R u14 Z1519 14),(R u60 Z2652 60),(R (R Z4054 u27 27) u91 91),(R u14 Z1519 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1553,(R u60 (R u36 Z2661 36) 60),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u14 Z477 14),(R u101 Z1936 101),Z2908,(R u14 Z477 14)⟩,⟨Z927,Z2168,(R Z3129 u53 53),Z927⟩,⟨(R u85 Z1168 85),(R Z2408 u15 15),Z3521,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1726 36),Z2769,Z4137⟩,⟨(R u76 Z547 76),(R u101 Z1988 101),(R (R u57 Z2929 57) u185 185),(R u76 Z547 76)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2250,Z3207,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1221,Z2437,Z3670,Z1221⟩⟩,⟨⟨(R u65 Z130 65),Z1782,(R Z2804 u117 117),(R u65 Z130 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z2030 36),(R u121 Z2945 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1066 85),(R u14 Z2336 14),Z3262,(R u85 Z1066 85)⟩,⟨Z1338,Z2548,Z3866,Z1338⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2841,(R u79 Z343 79)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u121 Z2093 121),(R u121 Z2982 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1108 85),Z2366,Z3326,(R u85 Z1108 85)⟩,⟨(R u14 Z1506 14),(R Z2618 u179 179),Z4030,(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1595 79),(R u36 Z2666 36),Z4115⟩,⟨(R u76 Z489 76),(R u37 Z1959 37),(R u57 Z2915 57),(R u76 Z489 76)⟩,⟨Z943,Z2188,(R u121 Z3143 121),Z943⟩,⟨(R u32 Z1187 32),Z2413,Z3551,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z90 1),Z1732,(R Z2777 u53 53),Z4144⟩,⟨(R u76 Z600 76),(R u101 Z1998 101),(R u121 Z2933 121),(R u76 Z600 76)⟩,⟨Z1020,(R (R Z2270 u100 100) u124 124),Z3211,Z1020⟩,⟨(R u121 Z1268 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752,(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 Z157 36),Z1811,Z2813,(R u36 Z157 36)⟩,⟨(R u14 Z690 14),Z2046,(R u60 (R u57 Z2950 57) 60),(R u14 Z690 14)⟩,⟨(R u21 Z1078 21),(R u14 Z2342 14),Z3298,(R u21 Z1078 21)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z2565 u178 178),(R (R Z3902 u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩⟩,⟨⟨Z403,(R u101 Z1895 101),Z2851,Z403⟩,⟨Z894,(R u121 Z2106 121),(R u57 Z3010 57),Z894⟩,⟨Z1129,(R Z2377 u78 78),Z3427,Z1129⟩,⟨(R u32 (R u14 Z1512 14) 32),Z2643,Z4040,(R u32 (R u14 Z1512 14) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1620 32),Z2680,Z4123⟩,⟨(R u76 Z501 76),(R u37 Z1970 37),(R u57 Z2921 57),(R u76 Z501 76)⟩,⟨Z968,(R (R Z2194 u44 44) u171 171),(R (R Z3180 u64 64) u190 190),Z968⟩,⟨(R u32 Z1196 32),(R u79 Z2417 79),Z3613,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z103 1),Z1757,Z2792,Z4153⟩,⟨(R u76 Z611 76),(R u36 Z2016 36),(R u121 Z2937 121),(R u76 Z611 76)⟩,⟨Z1038,(R u101 Z2304 101),(R (R Z3233 u64 64) u191 191),Z1038⟩,⟨(R (R Z1310 u28 28) u154 154),Z2484,Z3813,(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u76 Z175 76),(R u36 Z1821 36),Z2824,(R u76 Z175 76)⟩,⟨(R u79 Z771 79),Z2057,(R u57 Z2954 57),(R u79 Z771 79)⟩,⟨(R u21 Z1082 21),Z2346,(R (R Z3316 u96 96) u124 124),(R u21 Z1082 21)⟩,⟨(R u21 Z1462 21),Z2589,Z3917,(R u21 Z1462 21)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1907 37),Z2863,(R u1 Z414 1)⟩,⟨Z903,(R (R Z2140 u44 44) u170 170),(R u121 Z3037 121),Z903⟩,⟨(R u21 Z1140 21),Z2385,Z3495,(R u21 Z1140 21)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z2648,Z4046,(R u32 (R u14 Z1516 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2764,Z4129⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1983 u167 167),(R u57 Z2925 57),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z983 u81 81) u91 91),Z2219,Z3199,(R (R Z983 u81 81) u91 91)⟩,⟨Z1201,Z2425,Z3663,Z1201⟩⟩,⟨⟨(R u65 Z118 65),Z1765,Z2796,(R u65 Z118 65)⟩,⟨(R u76 Z615 76),(R u36 Z2023 36),(R u121 Z2941 121),(R u76 Z615 76)⟩,⟨(R u21 Z1044 21),Z2330,Z3258,(R u21 Z1044 21)⟩,⟨Z1331,(R u57 Z2490 57),Z3823,Z1331⟩⟩,⟨⟨Z286,(R u36 Z1831 36),Z2837,Z286⟩,⟨(R u32 (R u14 Z791 14) 32),(R u57 Z2070 57),(R u121 Z2978 121),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1103 85),Z2350,Z3321,(R u85 Z1103 85)⟩,⟨Z1500,Z2593,Z4024,Z1500⟩⟩,⟨⟨Z459,(R u37 Z1913 37),(R (R Z2885 u64 64) u184 184),Z459⟩,⟨Z922,Z2164,(R u57 Z3111 57),Z922⟩,⟨(R u85 Z1157 85),Z2394,Z3503,(R u85 Z1157 85)⟩,⟨Z1533,(R u36 Z2653 36),(R (R Z4055 u27 27) u91 91),Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1557 32),(R u60 Z2662 60),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u14 Z478 14),(R u101 Z1937 101),Z2909,(R u14 Z478 14)⟩,⟨Z929,Z2169,(R u121 Z3132 121),Z929⟩,⟨(R u85 Z1170 85),Z2409,Z3522,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1727 36),Z2770,Z4139⟩,⟨(R u79 Z551 79),(R u101 Z1995 101),(R u121 Z2930 121),(R u79 Z551 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u76 Z2253 76),Z3208,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),Z2444,Z3689,(R u57 Z1242 57)⟩⟩,⟨⟨Z139,Z1785,Z2806,Z139⟩,⟨(R u14 Z683 14),Z2031,(R u60 (R u57 Z2947 57) 60),(R u14 Z683 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u14 Z2339 14),Z3263,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1339,Z2560,Z3868,Z1339⟩⟩,⟨⟨(R u79 Z344 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,(R u79 Z344 79)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u121 Z2096 121),(R u60 (R u57 Z3000 57) 60),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1109 85),Z2367,Z3327,(R u85 Z1109 85)⟩,⟨Z1507,(R Z2619 u179 179),Z4032,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1599 79),(R u60 (R u36 Z2667 36) 60),Z4116⟩,⟨Z495,(R u37 Z1960 37),(R u57 Z2917 57),Z495⟩,⟨Z946,(R (R Z2191 u44 44) u171 171),(R u121 Z3144 121),Z946⟩,⟨Z1189,Z2414,Z3560,Z1189⟩⟩,⟨⟨(R u1 Z91 1),(R Z1737 u33 33),(R Z2778 u53 53),Z4146⟩,⟨(R u76 Z603 76),(R u101 Z1999 101),(R u121 Z2934 121),(R u76 Z603 76)⟩,⟨Z1024,(R u37 Z2278 37),Z3225,Z1024⟩,⟨(R u121 Z1271 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756,(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1813 u97 97) u100 100),Z2814,(R u36 Z160 36)⟩,⟨(R (R u14 Z692 14) u142 142),Z2047,(R u57 Z2951 57),(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1079 21),Z2343,Z3304,(R u21 Z1079 21)⟩,⟨Z1447,(R Z2567 u178 178),Z3910,Z1447⟩⟩,⟨⟨Z404,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2855 u117 117),Z404⟩,⟨Z897,Z2117,(R u57 Z3011 57),Z897⟩,⟨(R u21 Z1130 21),(R Z2380 u78 78),Z3428,(R u21 Z1130 21)⟩,⟨(R u32 Z1513 32),Z2645,Z4041,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2686,Z4124⟩,⟨Z505,(R u37 Z1971 37),(R u57 Z2922 57),Z505⟩,⟨Z969,(R (R Z2195 u44 44) u171 171),(R (R Z3181 u64 64) u190 190),Z969⟩,⟨(R u32 Z1197 32),(R u79 Z2418 79),Z3632,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z104 1),Z1758,Z2793,Z4163⟩,⟨(R u76 Z612 76),(R u36 Z2017 36),(R u121 Z2938 121),(R u76 Z612 76)⟩,⟨Z1039,(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191),Z1039⟩,⟨(R (R Z1311 u28 28) u154 154),Z2485,Z3816,(R (R Z1311 u28 28) u154 154)⟩⟩,⟨⟨(R u76 Z178 76),(R u36 Z1822 36),(R Z2829 u53 53),(R u76 Z178 76)⟩,⟨(R u79 Z772 79),(R Z2060 u100 100),(R u57 Z2955 57),(R u79 Z772 79)⟩,⟨(R u21 Z1083 21),(R u14 Z2347 14),Z3317,(R u21 Z1083 21)⟩,⟨(R u85 Z1475 85),Z2590,Z4017,(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1908 37),(R (R Z2880 u64 64) u184 184),(R u1 Z417 1)⟩,⟨(R Z906 u17 17),(R (R Z2141 u44 44) u170 170),(R u121 Z3039 121),(R Z906 u17 17)⟩,⟨(R u21 Z1142 21),Z2387,Z3496,(R u21 Z1142 21)⟩,⟨(R u14 Z1517 14),(R u60 Z2649 60),Z4048,(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,Z2766,Z4132⟩,⟨(R u76 Z542 76),(R u101 Z1985 101),(R u57 Z2926 57),(R u76 Z542 76)⟩,⟨(R (R Z988 u81 81) u91 91),Z2220,Z3204,(R (R Z988 u81 81) u91 91)⟩,⟨(R u32 Z1202 32),(R u79 Z2427 79),Z3665,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1770 36),Z2797,(R u65 Z127 65)⟩,⟨(R u76 Z616 76),Z2025,(R u121 Z2942 121),(R u76 Z616 76)⟩,⟨(R u21 Z1046 21),Z2332,Z3259,(R u21 Z1046 21)⟩,⟨Z1335,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3824,Z1335⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2838,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z792 14),(R u57 Z2074 57),(R u121 Z2979 121),(R u14 Z792 14)⟩,⟨(R u85 Z1104 85),Z2356,Z3322,(R u85 Z1104 85)⟩,⟨(R u32 Z1501 32),Z2594,Z4025,(R u32 Z1501 32)⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1932 101),Z2887,(R u14 Z465 14)⟩,⟨Z923,Z2165,(R u57 Z3112 57),Z923⟩,⟨(R u85 Z1158 85),Z2399,Z3505,(R u85 Z1158 85)⟩,⟨Z1544,(R u60 (R u36 Z2655 36) 60),(R (R Z4056 u27 27) u91 91),Z1544⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
