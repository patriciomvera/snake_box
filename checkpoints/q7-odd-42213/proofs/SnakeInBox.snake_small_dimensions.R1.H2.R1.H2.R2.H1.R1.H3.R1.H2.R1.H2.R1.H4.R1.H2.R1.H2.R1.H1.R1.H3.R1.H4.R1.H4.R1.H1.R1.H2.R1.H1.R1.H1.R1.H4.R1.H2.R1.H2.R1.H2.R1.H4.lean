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
private def s2703023 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228358203) (lf 15638233256) (lf 14227955796)) (node (lf 2951695242168969035784) (lf 6912925767) (lf 679987) (lf 2951695242168969035784)) (node (lf 811043) (lf 101553901350691461298487312) (lf 3326247) (lf 811043)) (node (lf 7315234829) (lf 69825498701915) (lf 1597603) (lf 7315234829))) (node (node (lf 1409359877) (lf 499757) (lf 68726792429613) (lf 15772418144)) (node (lf 46732801122323) (lf 1695949) (lf 8523833403) (lf 46732801122323)) (node (lf 99517145063557) (lf 522468140014780436) (lf 3342661) (lf 99517145063557)) (node (lf 7449600047) (lf 53332622934048) (lf 11274838056) (lf 7449600047))) (node (node (lf 1105927) (lf 4228358193) (lf 69826572574767) (lf 16108052592)) (node (lf 118759605043336) (lf 7315628109) (lf 69827243663455) (lf 118759605043336)) (node (lf 22542605918217) (lf 6376104027) (lf 3309933) (lf 22542605918217)) (node (lf 97318524493969) (lf 4280131071041755185188) (lf 123157382692916) (lf 97318524493969))) (node (node (lf 11342520455) (lf 5704884293) (lf 141303419314353) (lf 11342520455)) (node (lf 122056529363086) (lf 14966989007) (lf 3326211) (lf 122056529363086)) (node (lf 483373) (lf 8389402717) (lf 116557896908816) (lf 483373)) (node (lf 522450545680990244) (lf 57731273498665) (lf 835651) (lf 522450545680990244)))) (node (node (node (lf 548871) (lf 12685107355) (lf 909419) (lf 14228111444)) (node (lf 7674638256168252850316) (lf 13826056386) (lf 958549) (lf 7674638256168252850316)) (node (lf 29140078370853) (lf 132506252353741) (lf 3260715) (lf 29140078370853)) (node (lf 12684992677) (lf 69825364451415) (lf 15033720928) (lf 12684992677))) (node (node (lf 4630683653) (lf 8389107765) (lf 139104396091621) (lf 15301656676)) (node (lf 46732801122309) (lf 1695939) (lf 68726792364093) (lf 46732801122309)) (node (lf 6641602578041397330052) (lf 120960776315028) (lf 3260747) (lf 6641602578041397330052)) (node (lf 16040452263) (lf 123710025179345) (lf 123156577386536) (lf 16040452263))) (node (node (lf 2617434119) (lf 4161241120) (lf 110621361578709332567638062) (lf 1925246)) (node (lf 12550627475) (lf 15906480269) (lf 69827176415294) (lf 12550627475)) (node (lf 468400752277372936) (lf 1810525) (lf 3285391) (lf 468400752277372936)) (node (lf 132503030833321) (lf 1062977070777794724) (lf 15772057652) (lf 132503030833321))) (node (node (lf 1155085) (lf 6778560517) (lf 8892402629997261095088) (lf 1155085)) (node (lf 1318945) (lf 1712209) (lf 3227927) (lf 1318945)) (node (lf 1925293) (lf 8389369933) (lf 9664512016) (lf 1925293)) (node (lf 846777897163456660) (lf 860263) (lf 1597547) (lf 846777897163456660)))) (node (node (node (lf 1335429) (lf 499771) (lf 1958123) (lf 876630)) (node (lf 1543675923) (lf 5436383241) (lf 8389566517) (lf 1543675923)) (node (lf 55528088969221) (lf 5839167571) (lf 3326257) (lf 55528088969221)) (node (lf 15906349229) (lf 15101321435) (lf 1335398) (lf 15906349229))) (node (node (lf 11074084997) (lf 103916332548268) (lf 139104127590605) (lf 138553766936676)) (node (lf 12147925125) (lf 1925339) (lf 563017030879117372) (lf 12147925125)) (node (lf 56627600613383) (lf 52232641372183) (lf 3211601) (lf 56627600613383)) (node (lf 7583703087) (lf 9445746396616225063072) (lf 15771959336) (lf 7583703087))) (node (node (lf 11208351879) (lf 1597507) (lf 62129856946257) (lf 11208351879)) (node (lf 6241394709) (lf 6376005711) (lf 17249042656) (lf 6241394709)) (node (lf 128104984289447) (lf 68725718605909) (lf 3187075) (lf 128104984289447)) (node (lf 1080961229026328744) (lf 495453140528414790) (lf 14227767363) (lf 1080961229026328744))) (node (node (lf 11745239183) (lf 125908377247941) (lf 958563) (lf 11745239183)) (node (lf 1319057) (lf 6510223437) (lf 3277083) (lf 1319057)) (node (lf 1417261) (lf 139103053766869) (lf 9664708624) (lf 1417261)) (node (lf 12819308711) (lf 860261) (lf 16912449603) (lf 12819308711)))) (node (node (node (lf 1597575) (lf 8389107771) (lf 62129722662957) (lf 1032278)) (node (lf 10335977619) (lf 57179973910536) (lf 8523849851) (lf 10335977619)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 3350935) (lf 88255274378863047984037892)) (node (lf 4228259887) (lf 53332690051153) (lf 16107462768) (lf 4228259887))) (node (node (lf 13221601413) (lf 8523341871) (lf 69826572574823) (lf 16107044966)) (node (lf 152833659912198) (lf 6241787981) (lf 140754468831420) (lf 152833659912198)) (node (lf 11342766215) (lf 51682885550102) (lf 3318163) (lf 11342766215)) (node (lf 3288670225) (lf 59930162274341) (lf 12080144436) (lf 3288670225))) (node (node (lf 2751537157) (lf 811075) (lf 508967238281003056) (lf 2751537157)) (node (lf 270233571573268492) (lf 5302181903) (lf 3252619) (lf 270233571573268492)) (node (lf 8560118005452542083208) (lf 68725987057749) (lf 92368640737296) (lf 8560118005452542083208)) (node (lf 11289668610479358230546) (lf 1908841) (lf 15033172035) (lf 11289668610479358230546))) (node (node (lf 13892968591) (lf 1026937276495052932) (lf 1007699) (lf 13892968591)) (node (lf 1335331) (lf 7584096337) (lf 3211559) (lf 1335331)) (node (lf 4094009381) (lf 139103053717709) (lf 12080930868) (lf 4094009381)) (node (lf 1515701) (lf 7584161833) (lf 14227783764) (lf 1515701))))) (node (node (node (node (lf 155653) (lf 8254890043) (lf 16108036264) (lf 15772319828)) (node (lf 114910844559503) (lf 5839052807) (lf 549502932790951986) (lf 114910844559503)) (node (lf 1351843) (lf 132506252353743) (lf 3162411) (lf 1351843)) (node (lf 11879686309) (lf 53332690001999) (lf 14228414548) (lf 11879686309))) (node (node (lf 2483101701) (lf 8389107757) (lf 110016382146554406048989228) (lf 131956428636256)) (node (lf 3556941829) (lf 1679555) (lf 114248139091603012690067514) (lf 3556941829)) (node (lf 125906229469349) (lf 522464291522641940) (lf 3162443) (lf 125906229469349)) (node (lf 11879702695) (lf 53332622835744) (lf 13087604776) (lf 11879702695))) (node (node (lf 1543577607) (lf 4228358177) (lf 69826438291535) (lf 16912449643)) (node (lf 118759605141640) (lf 14027432133) (lf 69826438225983) (lf 118759605141640)) (node (lf 26940786663433) (lf 8255152219) (lf 3342701) (lf 26940786663433)) (node (lf 132503030849705) (lf 128108474179749) (lf 125356405981236) (lf 132503030849705))) (node (node (lf 9731907717) (lf 6778626117) (lf 132506789224625) (lf 9731907717)) (node (lf 122058542678170) (lf 16040730831) (lf 3350935) (lf 122058542678170)) (node (lf 876603) (lf 68725718556749) (lf 9664380944) (lf 876603)) (node (lf 522450545680990228) (lf 7584161895) (lf 1597542) (lf 522450545680990228)))) (node (node (node (lf 548883) (lf 12819325083) (lf 876643) (lf 15033172054)) (node (lf 7674638256168252850312) (lf 5436399685) (lf 958517) (lf 7674638256168252850312)) (node (lf 55528357437477) (lf 123709085556881) (lf 3309867) (lf 55528357437477)) (node (lf 11611185293) (lf 69825364418639) (lf 15301640227) (lf 11611185293))) (node (node (lf 4630814725) (lf 8389107757) (lf 132507057823917) (lf 15301697636)) (node (lf 12147925139) (lf 1794255) (lf 563017031416119388) (lf 12147925139)) (node (lf 8412490009117514285188) (lf 118761551593620) (lf 3293515) (lf 8412490009117514285188)) (node (lf 1450033) (lf 8302034753247350751392) (lf 125355600674856) (lf 1450033))) (node (node (lf 4764917767) (lf 34088887386144) (lf 132507191861423) (lf 138554572243056)) (node (lf 119859250946194) (lf 8707854109071898083468) (lf 69826371108926) (lf 119859250946194)) (node (lf 468400752277356552) (lf 53332555817045) (lf 3309935) (lf 468400752277356552)) (node (lf 132503030833297) (lf 127558718357668) (lf 131953475846196) (lf 132503030833297))) (node (node (lf 112711552868493) (lf 55531042086981) (lf 9445818464107209818288) (lf 112711552868493)) (node (lf 270353) (lf 6510223439) (lf 3277079) (lf 270353)) (node (lf 1925295) (lf 105181121531399715726983244) (lf 15771762704) (lf 1925295)) (node (lf 103366442524836) (lf 7047274537) (lf 1925315) (lf 103366442524836)))) (node (node (node (lf 1597573) (lf 8389107771) (lf 1941613) (lf 1925206)) (node (lf 3422724115) (lf 57179973926980) (lf 7852564565) (lf 3422724115)) (node (lf 29140078338053) (lf 6107603027) (lf 3309875) (lf 29140078338053)) (node (lf 15906218125) (lf 15101321423) (lf 1925155) (lf 15906218125))) (node (node (lf 13221568645) (lf 138551150198956) (lf 139104127590573) (lf 15301853284)) (node (lf 14295408773) (lf 1053962173398220994) (lf 563013732344234044) (lf 14295408773)) (node (lf 10846892702916925472774) (lf 51682885648454) (lf 3293521) (lf 10846892702916925472774)) (node (lf 3288703017) (lf 6913040483) (lf 131952670539816) (lf 3288703017))) (node (node (lf 891803995215036551) (lf 565315) (lf 62129856946225) (lf 891803995215036551)) (node (lf 6241624097) (lf 7449747535) (lf 17248944352) (lf 6241624097)) (node (lf 128105521225897) (lf 6241869909) (lf 3219847) (lf 128105521225897)) (node (lf 1080961229026328720) (lf 495453140528414758) (lf 14228676692) (lf 1080961229026328720))) (node (node (lf 13892722831) (lf 125908377182341) (lf 958547) (lf 13892722831)) (node (lf 1843361) (lf 7583965261) (lf 3227941) (lf 1843361)) (node (lf 3288703013) (lf 123709890928845) (lf 11274616867) (lf 3288703013)) (node (lf 1564857) (lf 7047258153) (lf 16913031292) (lf 1564857)))) (node (node (node (lf 1335443) (lf 4094074925) (lf 68727060930637) (lf 125359358771296)) (node (lf 1220629) (lf 647245) (lf 8389615707) (lf 1220629)) (node (lf 88255274414894044026257412) (lf 1744981) (lf 3178821) (lf 88255274414894044026257412)) (node (lf 7449485359) (lf 53332689952801) (lf 16912769148) (lf 7449485359))) (node (node (lf 11074183301) (lf 1432213954964701230) (lf 62129856897103) (lf 16912449638)) (node (lf 101165808386184) (lf 7315529805) (lf 140754468700348) (lf 101165808386184)) (node (lf 783718705347707014) (lf 15101272277) (lf 3342687) (lf 783718705347707014)) (node (lf 7583703081) (lf 4280131071041755430980) (lf 13087703092) (lf 7583703081))) (node (node (lf 2751602697) (lf 1614019) (lf 508967238012370992) (lf 2751602697)) (node (lf 414364152811913228) (lf 7449862223) (lf 3260675) (lf 414364152811913228)) (node (lf 8560118009301034123400) (lf 6510321749) (lf 98965710602256) (lf 8560118009301034123400)) (node (lf 1482805) (lf 62129454243941) (lf 15033983072) (lf 1482805))) (node (node (lf 927837190414786694) (lf 5839118407) (lf 1007667) (lf 927837190414786694)) (node (lf 303139) (lf 6510223377) (lf 3227943) (lf 303139)) (node (lf 3020201997) (lf 1135030266232520908) (lf 548899) (lf 3020201997)) (node (lf 1515689) (lf 860201) (lf 123159530176596) (lf 1515689))))) (node (node (node (node (lf 548869) (lf 4501284810151336230938) (lf 1925227) (lf 131955623329876)) (node (lf 6493974569610265067656) (lf 56630687948871) (lf 1024117) (lf 6493974569610265067656)) (node (lf 1368227) (lf 123709085573265) (lf 3195179) (lf 1368227)) (node (lf 12685025453) (lf 69825498701911) (lf 704547) (lf 12685025453))) (node (node (lf 4630585349) (lf 1024061) (lf 110016824881924623630434348) (lf 138553498501216)) (node (lf 5704425477) (lf 1794253) (lf 2072701) (lf 5704425477)) (node (lf 125906229502117) (lf 522468140014665748) (lf 3195211) (lf 125906229502117)) (node (lf 12819243183) (lf 53332488618016) (lf 116559507521576) (lf 12819243183))) (node (node (lf 2617319431) (lf 4228259873) (lf 69826438291503) (lf 16913358972)) (node (lf 972878685320413320) (lf 14027432077) (lf 69827176546398) (lf 972878685320413320)) (node (lf 468400752277372964) (lf 6376087635) (lf 3211631) (lf 468400752277372964)) (node (lf 132503030849681) (lf 129757943210180) (lf 12080431156) (lf 132503030849681))) (node (node (lf 11342520453) (lf 6778691653) (lf 9445818464107210014928) (lf 11342520453)) (node (lf 122058542678158) (lf 14027448463) (lf 3293449) (lf 122058542678158)) (node (lf 10994736881380318609442) (lf 6241820749) (lf 123154966773776) (lf 10994736881380318609442)) (node (lf 522446697188851732) (lf 7584161895) (lf 876611) (lf 522446697188851732)))) (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 1007723) (lf 15301640278)) (node (lf 7674638256168252833928) (lf 4765294601) (lf 8389566565) (lf 7674638256168252833928)) (node (lf 29139809902597) (lf 132505178579089) (lf 3326251) (lf 29139809902597)) (node (lf 15906218149) (lf 12913153249393756520526) (lf 15302156388) (lf 15906218149))) (node (node (lf 9463472261) (lf 139100906021045) (lf 139104396091597) (lf 15772450916)) (node (lf 14295408787) (lf 1925327) (lf 563017031416119356) (lf 14295408787)) (node (lf 1368103) (lf 120960574849172) (lf 3342667) (lf 1368103)) (node (lf 3288719401) (lf 9445746397716005191840) (lf 11275124776) (lf 3288719401))) (node (node (lf 4765048839) (lf 4161142816) (lf 131407344681134) (lf 16107159664)) (node (lf 2214813717) (lf 1695823) (lf 141304224686305) (lf 2214813717)) (node (lf 97318121824421) (lf 68725987057755) (lf 3342703) (lf 97318121824421)) (node (lf 132503030800529) (lf 129757741613220) (lf 138550545711156) (lf 132503030800529))) (node (node (lf 112161729912964) (lf 55531042021381) (lf 9445818463007429755056) (lf 112161729912964)) (node (lf 794657) (lf 7583965263) (lf 3293463) (lf 794657)) (node (lf 1925307) (lf 123709890978005) (lf 131951059927056) (lf 1925307)) (node (lf 103366442524820) (lf 7584161893) (lf 16107044931) (lf 103366442524820)))) (node (node (node (lf 1204359) (lf 4094124085) (lf 68727060930661) (lf 16107044950)) (node (lf 1812127763) (lf 57179302821896) (lf 7852564533) (lf 1812127763)) (node (lf 55528894341157) (lf 5704933395) (lf 3277119) (lf 55528894341157)) (node (lf 1433647) (lf 123160269373646) (lf 1335403) (lf 1433647))) (node (node (lf 10000375941) (lf 1564735) (lf 8855504637150434525356) (lf 876646)) (node (lf 14295670933) (lf 1679437) (lf 141304224522429) (lf 14295670933)) (node (lf 10847144907794593103878) (lf 51682885648406) (lf 3277149) (lf 10847144907794593103878)) (node (lf 3288702993) (lf 106993846205060452603936802) (lf 138549740404776) (lf 3288702993))) (node (node (lf 1122313) (lf 581699) (lf 62129856716849) (lf 1122313)) (node (lf 6241624085) (lf 6375989319) (lf 3195139) (lf 6241624085)) (node (lf 6789194545579406164104) (lf 8389369947) (lf 3309947) (lf 6789194545579406164104)) (node (lf 3959857203) (lf 468430992672604198) (lf 704579) (lf 3959857203))) (node (node (lf 113811198713999) (lf 954875284410613892) (lf 958515) (lf 113811198713999)) (node (lf 15100813457) (lf 5436448785) (lf 3309861) (lf 15100813457)) (node (lf 4094042157) (lf 139103322218709) (lf 11275624488) (lf 4094042157)) (node (lf 12752191654) (lf 7047258153) (lf 1032259) (lf 12752191654)))) (node (node (node (lf 1597587) (lf 499765) (lf 68727060930605) (lf 15033221216)) (node (lf 3556941843) (lf 647235) (lf 8389615675) (lf 3556941843)) (node (lf 99517413531813) (lf 51132995510293) (lf 3227973) (lf 99517413531813)) (node (lf 4228243495) (lf 53332555735073) (lf 1335422) (lf 4228243495))) (node (node (lf 13221666949) (lf 1564859) (lf 62129856897071) (lf 1032294)) (node (lf 118757994430600) (lf 6241755205) (lf 139104060407996) (lf 118757994430600)) (node (lf 1384489) (lf 15034163412) (lf 3309923) (lf 1384489)) (node (lf 7583703057) (lf 4280131071041755430948) (lf 116560312827956) (lf 7583703057))) (node (node (lf 9740061023700435124228) (lf 1630403) (lf 508966138500743216) (lf 9740061023700435124228)) (node (lf 414364153214566412) (lf 7449731087) (lf 3293443) (lf 414364153214566412)) (node (lf 8560118009301034107016) (lf 68725987057741) (lf 9664225296) (lf 8560118009301034107016)) (node (lf 29140480991253) (lf 7047274597) (lf 15301640259) (lf 29140480991253))) (node (node (lf 1187857) (lf 6912860231) (lf 811091) (lf 1187857)) (node (lf 319523) (lf 7583965201) (lf 3260711) (lf 319523)) (node (lf 7315234853) (lf 1826911) (lf 1597475) (lf 7315234853)) (node (lf 12416622761) (lf 132506789388457) (lf 125358553464916) (lf 12416622761))))) (node (node (node (node (lf 155655) (lf 12819341499) (lf 893035) (lf 138552693194836)) (node (lf 7674566190327676371080) (lf 56630687883271) (lf 958565) (lf 7674566190327676371080)) (node (lf 1351717) (lf 132505178595473) (lf 3244331) (lf 1351717)) (node (lf 11879686285) (lf 69825498701903) (lf 1335382) (lf 11879686285))) (node (node (lf 2483200005) (lf 68723570810925) (lf 110016824868412175078228012) (lf 15033417824)) (node (lf 5704687637) (lf 1925325) (lf 68727731888189) (lf 5704687637)) (node (lf 125906229436549) (lf 120960776315076) (lf 3244363) (lf 125906229436549)) (node (lf 11745419407) (lf 123710025212113) (lf 11274993704) (lf 11745419407))) (node (node (lf 4764803079) (lf 4161241136) (lf 110620845065368920025317422) (lf 1032299)) (node (lf 1270064576834265106) (lf 13758931085) (lf 69827176546366) (lf 1270064576834265106)) (node (lf 468396903785332744) (lf 14967070875) (lf 3260783) (lf 468396903785332744)) (node (lf 97318390276241) (lf 129757943210148) (lf 12080472116) (lf 97318390276241))) (node (node (lf 11342585993) (lf 5704818693) (lf 9445818464107210014896) (lf 11342585993)) (node (lf 122058542629006) (lf 16040714383) (lf 3211543) (lf 122058542629006)) (node (lf 1433773) (lf 8389369941) (lf 125353990062096) (lf 1433773)) (node (lf 522450545680875540) (lf 62129454243881) (lf 1925187) (lf 522450545680875540)))) (node (node (node (lf 1106053) (lf 4094124085) (lf 1941739) (lf 835670)) (node (lf 1204243) (lf 5436399625) (lf 8389566549) (lf 1204243)) (node (lf 55528894308389) (lf 132506252353681) (lf 3309873) (lf 55528894308389)) (node (lf 12684992653) (lf 12913288357932669026382) (lf 835619) (lf 12684992653))) (node (node (lf 10000343173) (lf 139100905971885) (lf 139104396091565) (lf 131956697071716)) (node (lf 117110136283283) (lf 1794243) (lf 563017031415988284) (lf 117110136283283)) (node (lf 56628003282983) (lf 990910679573102740) (lf 3178833) (lf 56628003282983)) (node (lf 62125695688745) (lf 9445746397716005126304) (lf 11275165736) (lf 62125695688745))) (node (node (lf 11208302727) (lf 4026925088) (lf 1974385) (lf 16912466044)) (node (lf 4093911061) (lf 5436465223) (lf 17249042672) (lf 4093911061)) (node (lf 92919941079177) (lf 6510321755) (lf 3252619) (lf 92919941079177)) (node (lf 797232803100295312) (lf 61029808136231) (lf 12080627764) (lf 797232803100295312))) (node (node (lf 9731956871) (lf 97926681115943859833552900) (lf 1007733) (lf 9731956871)) (node (lf 6509830161) (lf 5436465169) (lf 3326231) (lf 6509830161)) (node (lf 1053944579064430754) (lf 139103322218715) (lf 138548129792016) (lf 1053944579064430754)) (node (lf 101167217803412) (lf 62129454227497) (lf 16107724912) (lf 101167217803412)))) (node (node (node (lf 1335431) (lf 68723570860085) (lf 62129722662989) (lf 16912449622)) (node (lf 3422740499) (lf 57179973926920) (lf 7852433461) (lf 3422740499)) (node (lf 55528894275589) (lf 6107619411) (lf 3326271) (lf 55528894275589)) (node (lf 3288719399) (lf 1843297) (lf 1925283) (lf 3288719399))) (node (node (lf 11074117765) (lf 8523341883) (lf 1957999) (lf 1925222)) (node (lf 954862087049461892) (lf 5436448837) (lf 140754468831452) (lf 954862087049461892)) (node (lf 11745435815) (lf 47834259308566) (lf 3211615) (lf 11745435815)) (node (lf 7583703085) (lf 1876069) (lf 11275321384) (lf 7583703085))) (node (node (lf 2751537159) (lf 680003) (lf 508967238281003088) (lf 2751537159)) (node (lf 6241624077) (lf 7449731143) (lf 3227907) (lf 6241624077)) (node (lf 8560118009301034123428) (lf 53332555767885) (lf 10939924496) (lf 8560118009301034123428)) (node (lf 3557187603) (lf 495453140528185382) (lf 1597526) (lf 3557187603))) (node (node (lf 13892706439) (lf 1026932878448541828) (lf 1007715) (lf 13892706439)) (node (lf 15100813457) (lf 62128917192781) (lf 3326245) (lf 15100813457)) (node (lf 7315267629) (lf 139103322218701) (lf 12080021539) (lf 7315267629)) (node (lf 12416622761) (lf 925801) (lf 1597566) (lf 12416622761)))) (node (node (node (lf 873787397950718084) (lf 8389107765) (lf 68726792429645) (lf 15033262176)) (node (lf 5704425491) (lf 12175328519692063703106) (lf 8523833435) (lf 5704425491)) (node (lf 125905692598437) (lf 522468140014780484) (lf 3293509) (lf 125905692598437)) (node (lf 7449468967) (lf 53332622934096) (lf 98967321215016) (lf 7449468967))) (node (node (lf 13221798021) (lf 1564847) (lf 69826572574799) (lf 16107044971)) (node (lf 118759605141652) (lf 7315497029) (lf 1153060608667254972) (lf 118759605141652)) (node (lf 26940786663461) (lf 1794139) (lf 3178861) (lf 26940786663461)) (node (lf 91882494582086001678942224) (lf 4280113054993776934948) (lf 12080300084) (lf 91882494582086001678942224))) (node (node (lf 9731907719) (lf 1613893) (lf 141303419314385) (lf 9731907719)) (node (lf 104464343318670) (lf 4058707078566841466894) (lf 3318163) (lf 104464343318670)) (node (lf 385069) (lf 6510321741) (lf 13087408144) (lf 385069)) (node (lf 270245118056103956) (lf 7047274597) (lf 15302418532) (lf 270245118056103956))) (node (node (lf 44533509398537) (lf 5302181895) (lf 811059) (lf 44533509398537)) (node (lf 417827) (lf 62128917192721) (lf 3309863) (lf 417827)) (node (lf 7315365933) (lf 53332690034775) (lf 1335363) (lf 7315365933)) (node (lf 1531963) (lf 16108036324) (lf 14227914836) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca251c40d0945 0x126426446518502 0x195618883348ca7 0x195e2558479063d) (w 0xce232cc4790991 0x10e4263465b8502 0x10a401e82768cbb 0x9de25b83270652)) (q (w 0xc8219ac4810669 0x1264257465f8622 0x13f62a484fc8cc3 0x172c2e684290b85) (w 0x199607980c28cc7 0xca2333c3b307a1 0x154c2924669816a 0x169419d85a88cd7))) (q (q (w 0x19be1f1845a8cdb 0x1312338c4990989 0xc92339c33308f2 0x18b40b743258912) (w 0x19d6081811d0246 0x2e233bc3dd0c35 0x8d4126467989ce 0x754262823a8cf7)) (q (w 0x11d40ef467d88f6 0x2d42cf41df83ce 0x10a425f41e78b4a 0x137e26f84ec88eb) (w 0x13b62e780b50c11 0xa7c28585390a55 0x2bc0f6467f82ca 0xb6416e86728d03)))) (q (q (q (w 0x594271850c85b3 0x143609c81f485bb 0x14a339c3110645 0x11fc1df46838272) (w 0x13a62a784e88d0b 0x1a1e0fc81fb0b3d 0x5ba277c4e309dd 0x4dc0fa46898306)) (q (w 0x1a361d983be8d17 0x19ca347c413097d 0x7ec33246738912 0x1a4e24083228d23) (w 0x132a285c50b02c9 0x10e41e846958872 0x12ba34cc3b30d2f 0x1a761b0869b8452))) (q (q (w 0x78234fc10f03bd 0x12040f146a18452 0xa7c33585448d47 0x153c26b46a5888e) (w 0x1aa600685070d4f 0x1aae116822f02dd 0xa7c00686a70a4d 0x1ab61c283328d4f)) (q (w 0xeea270c4e309c1 0x512271c31f08fa 0xfbe1f786af821e 0xc82358c4990955) (w 0x125c1ad86b3814e 0x43c1fa83be8d6b 0x1ae610f824e8d6f 0xc7a35dc41d0959))))) (q (q (q (q (w 0x135c00646bd84ca 0x9942e144d789b2 0x1afe16e854c89b3 0x9e2360c2bf0955) (w 0x1aa40b246c3807e 0x1b1617c82928d53 0xa7a283c50702c9 0x11e425745278a4e)) (q (w 0x1b260dd83ee8d8f 0xf1a365c18903d9 0x97c19146cd8866 0x1b4623d84c88d9f) (w 0x1afa369c35b0741 0x13240d08447046e 0x105425546bf898a 0xfd40a346d5891a))) (q (q (w 0x11ec25746d7821e 0x16da36dc1e30db3 0x197a36ec5a7070a 0x19c04546df86b6) (w 0x107411384ac8dc3 0xa7c33585368dc7 0x1ee0d3807a8cd7 0x93a372c18702dd)) (q (w 0x62411946e78372 0x1b860e686e08313 0xef2374c25f065d 0x1bb60f286eb88fe) (w 0x124405383670cbd 0xcdc23e83d08ddf 0x1bce038808a8de3 0xc8237ac4390989)))) (q (q (q (w 0xecc1e946f786ce 0x12641b384ae8df3 0x111433f46fb891e 0x11f41ea46fd8886) (w 0x1c0621b83d68dff 0x12b2381c47707a1 0xbc05f4705882a 0x81c0c4402f8186)) (q (w 0x12ea0c4c1ef03da 0xf52383c31f0692 0x1c2e1d987098502 0xcca386c4850cc1) (w 0x1c3e14086ff8dfe 0xd9c18884850641 0x121424486068e23 0x1c5621484b88e27))) (q (q (w 0x17fa38bc4b90c89 0xcda38cc6050872 0x694344471b8502 0x1c7605a832a8d13) (w 0x1b238fc4390ce1 0x138400642c98592 0x1c8602d829889c3 0x1bea391c12703dd)) (q (w 0xd2432f4725841a 0x1b2e36581ee8e4f 0x4b4394c23503e9 0x1cb621c84588e57) (w 0x1cbe0dd81b90ad9 0x198237dc2250df5 0x69c0724731844a 0xf520d3c23f03ea)))))) (q (q (q (q (q (w 0xa0414a47338766 0x1cde21c83d68e6b 0xdd419447398502 0x125c05386f68e77) (w 0x1cf620784b68def 0x4aa39fc2650c61 0x1ea3a0c0370316 0x40c3a0407b80a2)) (q (w 0x1136208844c8e83 0x9d212ec25d0511 0x96c13c427584b6 0x4ee082813a84f3) (w 0x4aa144c40f0869 0x40c094412b8206 0x10d612d86c28253 0x109a344c1030d11))) (q (q (w 0x101c2124427880e 0x108e2038422884b 0x4d2099c0fd0265 0x3fc0ec413581fa) (w 0x9be129826e83b3 0x111a224c4090891 0x102c1da44478812 0x46607d8118876b)) (q (w 0x1c2a08dc0fb0235 0xabc13b46c387be 0xb661c582d884ef 0x3237ec4090df9) (w 0x135400644dd89ba 0x3626d800c89ab 0x59226dc50302c9 0x14240b245038a0a)))) (q (q (q (w 0x76628981d882cb 0xa7a282c523053d 0x14a414f45098a4a 0x148e295829e8a27) (w 0xed214fc52d053d 0x155425143b58a7a 0x136e2a884da8947 0x1352282c5510a09)) (q (w 0x154c28144d58aa6 0x14262a985088a07 0x13ea279c54f09e5 0x153c28e44fb8a9e) (w 0x14962a485468a3b 0x592006c5490019 0x152428941658a92 0x139629c84e48a27))) (q (q (w 0x14ca28fc5390a3d 0x14e426e45298a72 0x148e29c852289bb 0x13da28bc5190a2d) (w 0x146428044f78a32 0x144628c85108a03 0x7a28cc5eb003d 0x96c00f42a98552)) (q (w 0x14ae2be801e84b7 0x7a296c5e9003d 0xa8c00f425184a2 0xabe157801e8547) (w 0x7a299c5a3003d 0x174c00f45398bbe 0x151e2f9801e8a7b 0x7a2a4c5f7003d))))) (q (q (q (q (w 0x175c00f454f8bde 0x154e2f1801e8aa3 0x7a2aac5db003d 0x157c00f457d8b76) (w 0x7600e82b2803f 0xaca2afc5810565 0x6415940138026 0xace2cb855e8033)) (q (w 0x14aa28cc5970a31 0x165429640f981f2 0x9462bf82508a57 0x14ca1dac1010769) (w 0x163429c452d8aea 0x14e62c1853c8a67 0x152229ec59b0a8d 0x16642a745478b3a))) (q (q (w 0x153e2c385508a93 0x15522a8c5910aa5 0x15e42be45538b12 0x7e2ab801e8aab) (w 0x1bb213bc2a504ed 0x1a140f042a5821e 0x7543544557821e 0x78c086855f83ae)) (q (w 0xc4095457d83be 0x155a2c0c1ef0d96 0x8741274557892a 0x165e24687048b07) (w 0x7b22d1c12303dd 0x29c19145bb8466 0x2b4059852c8ba7 0x176e14085c48baf)))) (q (q (q (w 0x170a2efc3f10bf9 0x7822f1c4870916 0x7aa2f4c10f092a 0xc4c35345eb8076) (w 0x41c1df4313862a 0xc7c04d847d03d2 0x78a18ac493064a 0x4c435445ef8d26)) (q (w 0x15404645f3825e 0x1a4e0dd824e8bef 0x1a9e203840908b1 0x1aa62918541084d) (w 0xe82376c09b0645 0xd2e1a587058702 0x1b2382c34f0e09 0x884127470b858e))) (q (q (w 0x4c00c85468e87 0x12b432147458c92 0x165a3a3c407081a 0x26c19445978932) (w 0x1d2e20684aa8e93 0x8643a6c49d095d 0x6640cd84c68433 0x95c129831e8e9f)) (q (w 0x6640cd84ca8ea3 0x141429f84248ea7 0x1d5e0bb8755880e 0x10923acc5050a5d) (w 0x102c1de442582ee 0x1d2e203874a8eb7 0x138a3aec1750965 0xf523afc41f04d6))))))) (q (q (q (q (q (q (w 0x65c37c47618096 0xecc1de47638336 0x1d823b3c4870ecb 0xecc1dd47618092) (w 0x1dae17585268ed3 0x1db615e82c10781 0x101c21282dd0a85 0x103420484c4884b)) (q (w 0x8dc25084c88edf 0x1dce16083ba8ee3 0x12da3bac3b30ec1 0xb4c26247778826) (w 0x1d6a3bcc3870746 0x8dc124475b880e 0x1df601f825a8ef7 0x4c00e80190a65))) (q (q (w 0x1d760bb875c8eff 0x93a3bec1030ef9 0xaec2714781844a 0x102c1dd44e3856e) (w 0x12842634783880e 0x148c2a084228f0b 0x1e2624d84ae8f0f 0x142a3bdc2130ef5)) (q (w 0x9323c5c1ad0366 0x642a7478d8472 0x1e3e309801d0026 0x19fa11dc5150475) (w 0x10bc25c47918ee2 0xe823c9c16f0d56 0xe04291479586c2 0x743a24381870e)))) (q (q (q (w 0x17ac0f647458c92 0x1e5e0c180848bd7 0xeea3ccc7630499 0x1e6e2468263083e) (w 0x195a3cec7510ba1 0x195e246841f04d6 0x1e7e16982cf07a1 0xa4a3d0c5450891)) (q (w 0x12b23d1c25504a6 0x13ac05c47a5843e 0xb403647a7801a 0x1b4a016c0890116) (w 0x4b40fa46d381da 0x1eae036808c8f53 0x12f23d6c4cd096d 0xdd419747278e4e))) (q (q (w 0x1ec621484b68f5f 0xa523d9c2810b59 0xbe41d147b584ca 0x31603180c48f6f) (w 0x1ee602f80f10185 0x4aa3ddc3e90b59 0x4aa1e1c03f0786 0x10cc25e47bd8d96)) (q (w 0x1efe1f1872c8867 0x8d40fa812d0dfd 0x1bfe14083e90ca6 0x1af23e0c3f70b65) (w 0xba423546bd8926 0x1f160be87548f87 0x9ec16cc2d905bd 0x97c19342df887e))))) (q (q (q (q (w 0x39e06580e68f8f 0xef23e4c375097d 0xe823e5c3b307b6 0x1d7412747cd86fe) (w 0x1264263475d8446 0xd041a283208f9f 0x1f461b3831e868b 0xc8a3e9c0ed0741)) (q (w 0x1f56053825304ae 0x19a2339c0a70ce5 0xfdc36247d78676 0x78a362c25304aa) (w 0x1f6e24587d9843a 0x1f76266830f075d 0x1ab23efc07901c9 0x9223f0c25704aa))) (q (q (w 0x89412447e381da 0x95c12a83368fcb 0xcbc01980bc8fcf 0x1fae2e985b88fd3) (w 0x1f623f6c4850e61 0x15414a47d9814e 0x17c41ba85d08fdf 0x3923f8c4850912)) (q (w 0xfec14a42e585ca 0x1ada3f9c25304aa 0x1ade245825904a6 0x17823efc3930fbd) (w 0xc8c2e847f58e66 0x3c403380ba8fef 0x1fee1b9832e8ff3 0x9323fec09b03c5)))) (q (q (q (w 0x3ac12447ff81d6 0x3ac0de87809003 0x200e21c87ce8f03 0x93a402c2e90f45) (w 0x95414a480781d6 0x202e02a880984a6 0x16e4406c48b0fa9 0x204619985d4901f)) (q (w 0x204e12b825506fa 0x116a35dc2230d75 0x116a40ac1bd05fa 0x3b42c148178376) (w 0x206e09e84009033 0x2076030806504a1 0x3023fbc0b50fed 0x41c1e540c18dda))) (q (q (w 0xcac04d821d03be 0x16e4376c80d0ba2 0x874259480d83f2 0x95435685f4903f) (w 0x208e2ea882184ae 0x26c3fb48258bb2 0x15723fbc25304ae 0x3dc12785a10372)) (q (w 0x2fc106812301d2 0x16e43fb81ed03de 0x1bb6412880d0dda 0x122c2e8871d0b71) (w 0x302376c6ed0912 0x94c12b880900aa 0x3dc2ae40c18912 0x874123480d8186)))))) (q (q (q (q (q (w 0x1e8c17e855c904f 0x30c36285d901ee 0x174419580ad103a 0x20342ec40c18182) (w 0x2024362805500b6 0x3061ec80c10b42 0x16c06180f10ab9 0xff42d0880900aa)) (q (w 0x1bb41ec80c10bda 0x20360fc880e8183 0x1782407c235048d 0x8740ef814107aa) (w 0x157407880bd0136 0x9543f9805500b6 0x168437683d904b2 0x3040fc85b903f6))) (q (q (w 0x96412a86968183 0x3a433d414187d2 0x11d22aec0bb03ea 0x17c42ec8475899a) (w 0x934106821f073a 0x20421cec349048e 0x19ee12b82550986 0x15741ce81f90b71)) (q (w 0x17427284fe873b 0x140a1807f0266 0x19ec1ce80058012 0x1e8c04d812d033e) (w 0x1e7419183d507a2 0x95c12a880900aa 0xc6c1f4825904a6 0x17d40a085ed0912)))) (q (q (q (w 0x1fe0cf844880bb 0x1b1429283d507a2 0x95419b80b909d6 0x2c0048257053a) (w 0x175435683e904b2 0x1742e8833b0bb2 0x3040a0c25704aa 0x4b43fa40c18bc2)) (q (w 0x7760ee8482853b 0xe7606083f10bb9 0x202a272c4870fa9 0xdd41934525873a) (w 0x1adc34885a08abb 0x177441185d90a4a 0x13942e845258182 0x208c2ec85250676))) (q (q (w 0x7ba272c0c10bba 0x41c0f74525816a 0x96412987f7077e 0x7e406085dd090e) (w 0x3061ce84e50b72 0xd243f886610be1 0x8342fa87d70e76 0x160a1cec0b503da)) (q (w 0x3cc2ec44e58372 0x19ee12b82550d5a 0x155a348c80b0186 0x16e42d0821f07e6) (w 0x1a5e12981f903f6 0x67c002880f03e9 0xf441ea87a3025a 0x9541ec85e11012))))) (q (q (q (q (w 0x95414e400584b2 0x8d40d58246853b 0x41c14e81f502ae 0xfc412c8253077e) (w 0x123435b85a1000a 0xcec1ce40058d2e 0x16e42ea88210bb2 0x161128697000a)) (q (w 0x17841f481410d21 0x142ee85f50baa 0x5061f485e0800b 0x176414ec37d0755) (w 0x1ab4199867b0692 0x9542fa85d50e1a 0x1e8c174821f04ae 0x16e40fd85a107f6))) (q (q (w 0x93a1cec00503f2 0xe6c26f82190f16 0x1f9c19980b90732 0xe7419d85d90baa) (w 0x124410f83fb0f46 0x7e40fd85b90b42 0x15ec12b8255000a 0x1600580090bca)) (q (w 0xeaa004c33b1049 0xdd400480f3100a 0x209400285f11026 0xd2425e40058282) (w 0x48c05581ee8013 0x174402e85e08017 0x10d40f7405d800a 0x1402e8279007a)))) (q (q (q (w 0x94c12b87eb0182 0x203400285d10912 0x4a2002c0050ba2 0x7dc0f6405d8316) (w 0x5060fb85a28183 0x64009801d0a71 0x2c429c42798c06 0xc4419b439b8156)) (q (w 0xb041a0829e873b 0x15ee01f8128886b 0xf441ea819f0265 0x28405484e08bcb) (w 0x2be05780988cf7 0x8f4355843302dd 0x82c0654433847e 0xfa41fb86388197))) (q (q (w 0x644103816e8d23 0x78a0c8c4bb096e 0x32c070455f8abe 0x1a5e24c869c8197) (w 0x1e9a34ec33d017d 0x78c0ef81d70056 0x5f425946b7863a 0x2ea362c22703c2)) (q (w 0x5042c546ed81e2 0x162e1f583dd0ae6 0x3f608080fd0e11 0x1e52080c3850dfd) (w 0x3f42c246ff81da 0xf642c2c58f01fb 0x1e561a4832c8e13 0x56c0ac823d0d11)))))))) (q (q (q (q (q (q (q (w 0x3e409c806103ea 0x1c242c980ab0162 0x162c07e40f983ee 0x7d207cc0f90b1e) (w 0x56e09b80fd847e 0x3e607c83fb0ae5 0x22a2b9c4890cbd 0x16122c5c30f01ee)) (q (w 0xafc14940f981f2 0x12641c284c48b0b 0x164e0fe87f88b1f 0x1ba232fc0610175) (w 0x8742bb46898136 0x122c07d81e101f2 0x3e607f80f90aee 0x1bca04cc0c90131))) (q (q (w 0xb841d840fb8382 0xb3c23c86ac81ff 0xf7439941c18ef2 0x10dc209846485c3) (w 0x96612c83b48aef 0x1be21cdc0b50735 0xf743ba43b587ba 0x10d620384348dd3)) (q (w 0x197a005c1fd0015 0xdc413b46f983f6 0x1a661ed869884ef 0x195a384c3dd0ecd) (w 0x124434b465786c6 0x17be24b85ee8d2f 0x1d7a354c4070d51 0x124c271448f891e)))) (q (q (q (w 0x11ce23986c689c7 0xb7a152c4950549 0x12242e942df8716 0x123e1b1848e8ba7) (w 0xb7a271c2b909c5 0x12541df42df85da 0x1eea363c3b3021e 0xf74363473387f6)) (q (w 0x127c0ee83228ebf 0x8c02287550626 0xa4c14a82bb02fa 0xeec1df869905c2) (w 0x77607c83dd0766 0x7923b3c48b03c5 0xba414b4779822e 0x1e8e14083d08f3b))) (q (q (w 0x18b43bf47a78766 0xcdc02483d68eff 0x138412c82830872 0x11f416f829f0a46) (w 0x11c419047bb81f2 0x114099447188fa 0x5400780b68fab 0x142429b838e8fcf)) (q (w 0xd8c360831e8fd7 0x1fc60b9811a8d83 0x1492062c0b10189 0xeb23dec0b50f7a) (w 0x67c22d40ff81fe 0x5dc35447f3832e 0x12ba3fac45708b6 0xe2426247f78446))))) (q (q (q (q (w 0xe2c33f4805893e 0xe82404c0f90712 0x1afa405c3a30572 0x3e437e46bf81f2) (w 0x15f607c857c8dfb 0x322f9c0f90be5 0x3e426a400d81f2 0xc4e07c831289ab)) (q (w 0x135a270c0f909c1 0x3e426e44d781f2 0x142e07c850a89bb 0x141a16ec0f905b9) (w 0x3e426d450781f2 0x140e07c850289b7 0x1e420b2c0f902c9 0x3e433f479181f2))) (q (q (w 0x1e2e07c878a8cff 0x1ada212c0f90849 0x3e42af46b781f2 0x3e607c867a8abf) (w 0x18e233dc2eb0cfd 0x4ca406c43f0886 0x2443b084dd09fe 0x141c27d8132901f)) (q (w 0x4c00c85529023 0xa7a409c621003a 0x43c0f2481d89c2 0xe2c13d83329043) (w 0x19e626a86789047 0x7820b2c1650475 0x7aa11dc48b022a 0xdfc293482583ee)))) (q (q (q (w 0x66c22348298706 0xd9c05386da9057 0x2c40fc87228db7 0x1f6624b87d88e47) (w 0x1c42416c2611039 0x103c25c482f8136 0x122c18886b29063 0x20d620e867e9067)) (q (w 0x5a41e3857b0789 0x2c428c457b881e 0x14407348378156 0x3dc06140e7802a) (w 0x1ef60fc87bc9073 0x149a41dc679066d 0x20f626b835306ca 0x17ba41fc0ed0f6d))) (q (q (w 0x210613285ef843a 0x204411dc21b0475 0x211623b87a29087 0x212621c88478cba) (w 0x734320884b87c6 0x1ffa426c6370ad6 0x1ffe309884d0356 0x8d4427c1fb03e9)) (q (w 0x1c9c32247ff8ffe 0x26c05a82250c06 0x83420781fd03da 0x1ffe3ff864890a3) (w 0x5e60bc817f0779 0x5b40b4823303d5 0x7540eb85f290a7 0x9941e2862c90ab)))))) (q (q (q (q (q (w 0x14c4180829304be 0xccc36083890a12 0xcec30183111046 0x179c20784050502) (w 0xfac24284990c42 0x78242bc6130c6e 0x19e42e4821f021a 0xc640fa81f90ec2)) (q (w 0xccc11a848108fa 0x12142f386530672 0x1fb242cc63707d6 0xdf41d587ed8692) (w 0x3c40e8830f10b2 0x5ac0b481cf0b62 0x215c31b86130502 0xc3c23284cd0c8a))) (q (q (w 0x113c3108411081e 0x5a40e7807d03a2 0x215e3ff85b102d6 0x18b2363c2650d8d) (w 0x4340a54859821e 0x7e402c85c910b7 0x7d442ec5e70cf2 0xc6432c8761046a)) (q (w 0xa04328833908fa 0xfac42b8613070a 0x1ffc2d886370356 0x3b431047ff8c92) (w 0x83410f871690af 0x34c2b94717881e 0x7b404d80b50c06 0x6ac1268247041a)))) (q (q (q (w 0x7e40fa82350c26 0xdd4330864490bf 0x215c19d83b10692 0x19240d5824f01d2) (w 0x218e050867890c3 0x4c423880a110b9 0xebc1eb83d10692 0x1c6c199837d0986)) (q (w 0x18dc1ec81ab0502 0x16c4324846308c2 0x184c18887ff02a6 0x7d4430860310ae) (w 0x91c127823501d2 0x6ac23084630e2e 0x1ffc42f85c90916 0x54c394884c88c7))) (q (q (w 0x118c0e981d100fa 0x19243ff816b02d2 0x8c425e407d8c26 0x5341e3415386ea) (w 0x74603e840f02a2 0x41c0f881eb0b91 0x144072820d043a 0x4ec07a8247028a)) (q (w 0x130c31085b1039e 0xccc35681d106fa 0xf541eb862d08fa 0x5ac0b482810d86) (w 0x192403e812d0356 0x146309863707d2 0xf2203ec2dd0a99 0x184a0a6c151029a))))) (q (q (q (q (w 0x41c0f041518502 0x74624c84ac839f 0x16ea0e9c3850f6d 0x7c60b68169016a) (w 0x105e20c84170cfd 0x1312231c1d503c1 0x14fa238c3870886 0x108c3a784db89b6)) (q (w 0x12b412782c102ee 0x1dec24c84050e1a 0x17cc1ea45bb890a 0x1ffe26e878a8e2f) (w 0x42e08581b30295 0xb823acc7590601 0xe92426c131050e 0x215e17882630ee6))) (q (q (w 0x91a42ec2370f09 0xd04255485f8376 0x85c25648618936 0xd7433f449d893a) (w 0x1cf61ba873c90cb 0x219e1a4820d097d 0xe92434c40f0799 0xae422b486b86be)) (q (w 0x142a22bc41b0956 0x392436c239046e 0x11ac18783a700f6 0x1cdc32084cd0f5a) (w 0x4b431b86130502 0x104411a80f303ea 0x7e4028840f055a 0x1cde39c8636874f)))) (q (q (q (w 0x1c0e21c87030cb9 0xe9c39cc8490c6d 0x834400856a9093 0x13342358831061e) (w 0x103c20888490c82 0x191430983a700a2 0x7d40968736874f 0x8d439c473783f2)) (q (w 0x130c19947378e6e 0xa041ea83d708fa 0x8d40fa812d0c6e 0x164c09d473983f2) (w 0x394073807b106e 0xab40b6816b03ea 0x108a03dc1f90562 0x52c1db84ad0366))) (q (q (w 0x1542c0820d0a7e 0x1b0405d81ed0a0a 0x179c2028311105e 0x39e2d881f9090a) (w 0x41c07381f10c05 0x3cc0fc84a510a6 0x1794374839c81cf 0x10d43eb85010c06)) (q (w 0x198425683b30692 0xa0442988510cea 0x5ac073813d0c6e 0x1cdc0fc85e702da) (w 0x194c1c4838b0932 0xe9c25284850e72 0xc4436040e78c26 0x18b436386368277))))))) (q (q (q (q (q (q (w 0x15ea0f8c5b102d7 0xcec30181f10806 0x7c622781fb0b92 0x26c2b982310011) (w 0x26207816d02d2 0x52408681090be5 0xe762f384050296 0x2f405680090c05)) (q (w 0x23c31b839d00aa 0x18b2004c1bb0b92 0xf4434821d0d3e 0x216201ec09b0076) (w 0xc4019814b10d2 0x146401e80bd00aa 0x17240dd81f10012 0x18da004c1fb0b62))) (q (q (w 0x15ac02d82970502 0x133423582e9061e 0xce028840f0822 0x9d4301886902d5) (w 0xf62d882a70676 0x54c31080e7016d 0x39c207816d02d2 0x15aa05bc6450c42)) (q (w 0x2dc05e805f05fa 0xf431b843908b6 0x2400a800f0252 0x19040dd8169046e) (w 0x39c2e486450066 0x209c0fd85b10c42 0x16c401986410376 0x188407385c903f6)))) (q (q (q (w 0x1ca432e40098c8a 0x1e8c1eb8477025a 0xf631b843902a2 0x1e8c36183cf03b9) (w 0x18dc1d9882304ca 0xff4301862d0622 0xcc233873d0b62 0x103c2028411099a)) (q (w 0x172424580510bce 0xf2019c64501ce 0x188401986410012 0x26309862101e6) (w 0x131421f8355053d 0x8e411b880905ba 0x12642f38405048e 0x131c11b88088067))) (q (q (w 0xcc0d88453098a 0xb042f384050d76 0xce24c84ad0cc2 0xf619d86ef0c05) (w 0x180a05bc0e70b92 0x54624580ad0db6 0x91c11b839d0c6d 0x16ec1db840082a7)) (q (w 0xeac1be8653048a 0x6e42b5830f08d2 0x54405e805502a6 0x103c2088519011e) (w 0x87c330834900a2 0x39c2e4848b01e6 0x15f2028c5b10c82 0x10140a9c1df0212))))) (q (q (q (q (w 0x3440b4c48b0bce 0x10412782470472 0x26c02f80bc82d7 0x1d3c0dc857d0ad6) (w 0x144020816b0366 0x198424c85e7080a 0x172424580f3043e 0x7ec2d880b701ce)) (q (w 0x180c05987e882db 0xd2405b816d0db6 0x122c079821f0cc2 0x2205bc0e70b92) (w 0x188407385c9007a 0x5ac3a78168807b 0x2fc028809b0082 0x12642d8803d005e))) (q (q (w 0xcc05b80f30cc2 0x39c2e4848b043e 0x1462028c6210012 0xbc05f806102a2) (w 0x2dc028803d0186 0x87c24580f30066 0x188407380090b92 0x34412440098c26)) (q (w 0xf616b829e8067 0x1460fa812d07ad 0x87c05bc48b0db5 0xfa4004864881cf) (w 0x5460b981e08013 0x2ea004c0090c6d 0x194431b41698b02 0x5b611a816b8cb2)))) (q (q (q (w 0xab41cb839500f6 0x2432483850562 0xe8c17d856a80f7 0xe1403d80e901e2) (w 0x202a03dc0090c92 0x196432841b181da 0xe84433824e83bb 0x240768009081e)) (q (w 0x1b8c21f886483e3 0x87c2c78661069a 0x8e40f886450932 0x113c0dd84d3104e) (w 0x122c1cb85e7080a 0xe143b8807b0b92 0x7c62d880090c92 0x1afa122c0ed0011))) (q (q (w 0x19fc24f83170ca2 0xbac10e824f0366 0x8e412283a31016 0xe143b885e7080a) (w 0x17242d881f10012 0x5aa03dc64900f6 0x192403d8009070a 0x5ae23b83d280f7)) (q (w 0x18da0f8c4390dea 0x5b4427812d0e1e 0x192403d8009070a 0x6740d083d28013) (w 0x26004861280f7 0x1ad20b6c13f03c1 0x18da122c7d90902 0x91a004c00907d2)))))) (q (q (q (q (q (w 0x116a153c24d01a6 0x21b2156c2db05a2 0x2022158c24f0442 0x116c22c84e30832) (w 0x1a9c11b82390986 0x9ac3b9831e872b 0xe9e1328322873b 0x1b7a202c4890622)) (q (w 0xd443c4440f8912 0x138c1d244118912 0x138e21084ac88a7 0xe9a135c26b063d) (w 0x65c09a45198912 0x51a29fc1470296 0x5840ec456b809a 0x57c09a457b8236))) (q (q (w 0x14fc3f8811b0292 0x57e15b83a48237 0x46a251c4a30905 0x135426e84f909ea) (w 0x163e130829e8b03 0x16c60a387f10291 0x1e2c158c2b10499 0x172610e81de8b77)) (q (w 0x13740ec45e7821e 0x86c08a81de83b3 0x132c1a1803c8c07 0xf626e886d0992) (w 0x19321a1c22309c5 0x140408d44e3899a 0xa041a9829f09ee 0x12c15e827b051a)))) (q (q (q (w 0xc441998655000a 0x13a405c461384ce 0x137c05c44e98a4e 0x99c13d881c89bf) (w 0xc8430983228c43 0x101620283110912 0x191a309c1bb0d4d 0x1016202862d8ede)) (q (w 0x120a01ec4e10079 0x29441e42038406 0x1405286788c6f 0xc44199804b0122) (w 0x9c0a546418caa 0x137c3c540218042 0x19e402580910042 0x10342058482804f))) (q (q (w 0x1916320840489bf 0x1912324c4f90a7d 0x86c0ef464583b6 0x90436846598212) (w 0xac0f281df0296 0x75c3ec4241804a 0xaf432c8241007a 0x218a01ec4890646)) (q (w 0x9a120c0050152 0x1dc4048804b000a 0xccc32284050b8e 0x52a013c6550622) (w 0x1433c464582ee 0x12c002803c8ceb 0xc843b786550666 0x9a01ec3110912))))) (q (q (q (q (w 0x9e013803d014e 0xf601482650b01 0x14a265c4410995 0x804264458180de) (w 0x43433c44a18942 0xd4c31046a7800a 0xc8419182bd000a 0xc44199804b0912)) (q (w 0x148c12c46b58caa 0x128a35fc27b0502 0x128e13d86bf0a46 0x128a12cc2590905) (w 0x43c37b8353042a 0x1ad40eb81e503c6 0xc8419182bd000a 0x191c18883330912))) (q (q (w 0x118a013c027080a 0xa3401e4215842e 0x6cc3a1403d8502 0x118e0488674880b) (w 0x4d2013c641004d 0x9ec140829f0a02 0x163e2c7831e8907 0x75c251820303c5)) (q (w 0x80e18886bf0c42 0x80a251c1d50f15 0x10a43d642038506 0x1adc10684bc8d6b) (w 0xa5a35fc349000a 0xcc435f86c18086 0xcc410183368663 0x10a435a86270732)))) (q (q (q (w 0x191c32786330c9a 0xc8c1a28349057a 0x1418884890642 0x98414186208407) (w 0x9c05382028663 0x11e023856a8407 0xcdc0248043028d 0x29c2f34047808e)) (q (w 0x128c12342038406 0x148c436821d0fb2 0x18fc35a86428947 0xaf4251861f0c56) (w 0xc8419186590692 0x141888489014e 0x9c1c58389070a 0x1db4135456b8406))) (q (q (w 0x2a405084e1053e 0x43c2f3875b008e 0x80c1c4838b0ad6 0x9c00283110912) (w 0xe64251838e8407 0x1aa4284845d0a6e 0xc8c1a28659057a 0xab430984890642)) (q (w 0xdc02e426b8376 0xe3e10d824680bb 0x1418880a704d5 0xa5a101c203004e) (w 0x75c270426b80ae 0x79413684350947 0x43c1908323054a 0x75c16a883a854b))))))))) (q (q (q (q (q (q (q (q (w 0xc8c0f282a504da 0x29c08780050622 0x1224101810f008e 0xcda101c0270622) (w 0xa7c27582d50172 0x1418880f9001a 0xa52006c0a10152 0x80a050c28300ae)) (q (w 0x46a054c3110dee 0x3e619b871b051a 0x13fc13384e1012e 0x14291829f09ea) (w 0xc8419182bd068a 0x14fa08dc3110912 0x13ac015802509fa 0xf4404b80b90cf2))) (q (q (w 0x46c16a82db066e 0xc44191847f000a 0x13d42bd411b8912 0xb54168826a8407) (w 0x402382030a46 0xd1415e811b000e 0xc4424483210646 0x1e0548027000a)) (q (w 0x187c35a86130c7d 0x1224190834906b6 0x1c31586430622 0x46e15e87ea800f) (w 0x189a101c7b10c99 0x205c101c20309c6 0xb4416d864f0c66 0x46e1a480050236)))) (q (q (q (w 0x201a135c663096d 0x8342b3826d8372 0x186c07984bb0fba 0x10cc072428d8c5e) (w 0x242cc82a580de 0x20406b824e886b 0x1cbc2b680eb00b6 0x15241d782e9086a)) (q (w 0xd243d8872301e6 0x2043d886228103 0x2061a4826b051a 0x35e2e084cd0b95) (w 0xac2135c0090549 0x1cbc2b6828d81d6 0x3cc391854904d6 0xa9626685990c5e))) (q (q (w 0x202146c1b90519 0xaf414f84e1011e 0x21b43c24081800a 0xcdc0d9878b079e) (w 0x2e429f814b028e 0x13fc001802b004a 0x3143dc85528007 0xcf42b281f901e2)) (q (w 0xc6c04080d7054a 0xa341a480a906fa 0x139c00184e1011e 0xa7c18885230a12) (w 0xaf400280270716 0x130421c82588057 0x1aa40be814a8103 0x20440b84590522))))) (q (q (q (q (w 0x31626f85230376 0x22c11e823f0dc9 0x17c037808701ca 0xc3c391853d002e) (w 0x18942b7864b01e6 0x31401585cd0c62 0xa3400184e1011e 0x148c284829f09ce)) (q (w 0xdf4002811b0716 0xd1400384df0152 0xc8419182bd004e 0xe00483110912) (w 0xb5416886c1066d 0x16c402483368057 0x148c27a828300ae 0xc000c0010056))) (q (q (w 0xc841918345057a 0x14188848909be 0x103c00380a9004e 0x187c35a863e8007) (w 0x3161018632800f 0x46e06a80d1049d 0x3161a480c50376 0x24427a84ff01f1)) (q (w 0x19e401e833681f3 0xf601480050622 0x7e40f78107008e 0x173c04f809b0622) (w 0xc4424480c5063e 0x3e401e40c58c9e 0xa413080010a46 0x156a07cc0050622)))) (q (q (q (w 0xebc3ee82e90e42 0x35c07c831f0692 0x171c1be83110b96 0xc7a101c5c101e6) (w 0x46e0dd80f90236 0xc4424485c70406 0x80e062838b0712 0x7640f78107008d)) (q (w 0x58c26f81f90126 0x3e4049c09b000a 0x1224188802902c7 0x18da0ecc3890716) (w 0x41c0238259813e 0x28412c429183de 0x1c31542a5800a 0x76418f8349054a))) (q (q (w 0x3141c583110912 0x184c08d40078406 0xe241888489000e 0x18ea003c0c50716) (w 0x2ec02a80f90e6a 0x173431281f901e6 0xe241c580070c86 0x2a4013809b018a)) (q (w 0xe142e740078006 0xe0c1888162818b 0xc7a07cc02906fe 0x31418880f906b6) (w 0x9c00180070912 0x6ec22e40038152 0xce06a8032800f 0x1aaa062c00902dd)))))) (q (q (q (q (q (w 0x2400940f98012 0x6600480188027 0x1e4a00ec0090039 0x24219411b8012) (w 0x26004819082c7 0x1384076815f053d 0x171a0afc029000a 0x13842c740938126)) (q (w 0x1ea40a3416f8c6e 0x1fdc09d867e8323 0xf20ecc4890432 0x104425982bf0002) (w 0xd9c1128093063e 0x1224188809f014a 0x600280a9004e 0x1c4201ec1f903d9))) (q (q (w 0x1af4000c0030002 0x24e1b380038622 0xa101c3110d79 0x96419142a586b6) (w 0xb4413282928563 0xd9400287eb05aa 0x26c14843cf8682 0x2148c0050622)) (q (w 0x9c1528003079e 0x1cfc05082b0879f 0xedc00284890622 0xe2c00180930002) (w 0xa9a049c3cf004e 0x1401381bb072a 0x7e40b442a78002 0x7e414883a682d3)))) (q (q (q (w 0xc00084890622 0xa461e780270716 0x172c14687dd0ab5 0x3cc1b282a70a46) (w 0xe2c04982910b82 0xc1a48341079e 0x9c1be80050152 0x7429e4003854a)) (q (w 0x7400c8550804f 0x9943c140938026 0x624480010006 0x29404f828709ad) (w 0x123c1908527066e 0x7ba001c4890622 0x10ac1e440a98206 0x14b2143c3fd023e))) (q (q (w 0x392146c013003a 0x142a03bc0770196 0x1792065c2190eba 0xee408c42918ec2) (w 0x20a40f086c509e6 0x12cc25782bf08f6 0xa962da859f043e 0x32c12781990491)) (q (w 0x11ec0f040cb843e 0xc374815e854f 0x504319863d013e 0x26c000864f0b6e) (w 0x1d44188831f0ae6 0xe1c1837f0912 0x32c3fc80ef0ae1 0xa9404d864f0b9e))))) (q (q (q (q (w 0x1d442b980290006 0x12240008311063e 0x148c15f881e8197 0x7ec065864f0b9e) (w 0x1d440148003054a 0xe0c1bf8573063e 0xe00084890622 0x9e0098019004d)) (q (w 0x32e107821b0a15 0x18ca0afc0010b6d 0x26c0af81410406 0xa9c257415f8ae6) (w 0x3401587ea8407 0x207c10f82bf0822 0x340af85ce801b 0xc442b9831f0ea2))) (q (q (w 0x1732001c0030912 0xc44001815f0d66 0x10a41e440038912 0x8fc427400d87fa) (w 0x2a407c85b7026e 0x42b9809b03da 0xf12001c00303f2 0x1acc2e7402b87fa)) (q (w 0xe24483110006 0x84c124415f86b6 0xa9e1b38002854b 0x312158c3410fd5) (w 0x20921cac1c30392 0x8f406243a78246 0xecc2f243cf847e 0x57c2fa82b0881f)))) (q (q (q (w 0x3e20afc00306ca 0x4b41d3884f047e 0x167433383d70c66 0x16dc31e82d505b6) (w 0xa9c327815f0002 0x11fc3b0863c854f 0x8742e987d90d6e 0x173c0af82d5066e)) (q (w 0xc2448311054e 0x3a434e40038bea 0xccc025824082bf 0x17040a0861a8483) (w 0x92e3b1824a854f 0x9e182830b004d 0xa32158c21d0d6d 0xa0431e428d8032))) (q (q (w 0xc18883330823 0x10ae11a80e48007 0x27e052809f02dd 0x296001872503d9) (w 0x16d40f681a701f1 0x3cc1be8575014a 0x400183850b52 0xc4438d85ac814b)) (q (w 0x1564040881482df 0x16ac23a826b0b66 0x69c04b80f904ca 0x3cc1be85750172) (w 0x16d4273816f0082 0xd941b385230a12 0x15cc191852d0692 0x29404d80ab0162))))))) (q (q (q (q (q (q (w 0xe242d084890622 0xc1c285a90716 0x99c41640a58002 0x434380a482df) (w 0x2943d98332814b 0x93a052c0010622 0x1104263426b82e6 0x994436842306cb)) (q (w 0xc743fb81d90d62 0x122409d85230a82 0xc443e8813b8932 0xc002838b0712) (w 0xa520ecc7110912 0x10ce14183370086 0xe2c188831d04b2 0x30212cc0050006))) (q (q (w 0x1cfc07981a701f2 0x7f40548141054e 0xe141be81a784ca 0x96418f81d9014a) (w 0x96624483110006 0xc8a21ac3cf109d 0xc440ec8259034e 0xc1c2837d0912)) (q (w 0x3e41d341a7814a 0x76631485910c76 0x55412cc185079d 0xe9c030850d0272) (w 0x166c318853d0246 0x4741e7445d83fa 0x14cc07c850d104a 0x2c405581fd0b1a)))) (q (q (q (w 0x10e411a884688eb 0x3e40828599109e 0x11d409183a7001a 0x2ac058845d03b2) (w 0x97c13281fd02b6 0x1224188809b0646 0x69c082c09b0e22 0x19040d3c0a50006)) (q (w 0x1940a0853283b3 0x3cc0fe80bb0cbe 0x9541538679011e 0x57c1d142a78096) (w 0x99414582a7072e 0xc6c0ec832304ce 0x195424483110666 0x57e05281fd034e))) (q (q (w 0x2940af81050005 0x4161d9839c814b 0xe242dc8433013d 0xc19180a50716) (w 0xaa04fc4890622 0xa5c17e85cb0cc6 0x1942aa808f0662 0x2ec37c855b00aa)) (q (w 0x16e404d813b0ff2 0x136412f838b0712 0xe142e080f304ca 0x42cf80030d0e) (w 0xeba015c09f014a 0xa5c17482fd01ae 0x1942aa808f0662 0x2ec37c855b00aa))))) (q (q (q (q (w 0x170407985b90ff2 0x1eec3b085c48277 0xa5c17483af01ae 0x17042dc816f0086) (w 0x9941308267014a 0x35e1888003066e 0x116421a84130299 0x156c04681ab038e)) (q (w 0x2043fa881505d2 0xd401d800d0b96 0x23c04b855500ca 0x1f9c2ed833701ae) (w 0xd241b385cd0276 0x994291802b0ae6 0x1a1c07984d904c2 0x16e424483110636))) (q (q (w 0xdf42bc80010b3e 0xe142e0838b0712 0x27c12f80a50006 0xc442ed83328057) (w 0x19cc015c02b014a 0x2060be81e0806b 0x130c14b84590601 0x364123804301d6)) (q (w 0x5f40b9817b066e 0x4640b78331018e 0x1f640ef81d703aa 0xac0008311043a) (w 0x1424298831d070a 0xa7c27b851309e2 0xc1c58389057a 0xd4132826704a6)))) (q (q (q (w 0xe11a80508003 0xaa021c74f048d 0x1162000c0011066 0x122415840978882) (w 0xc44199804b04a6 0xd401580010caa 0x41208654806b 0xd418884890642)) (q (w 0xae414940018056 0x10243d186348057 0x2fa000c0010816 0x3e40c4403581e6) (w 0x47c366404b83da 0x10a41fe83c6813f 0x31e0308546814b 0x29206bc41b1069))) (q (q (w 0x8e402140d98246 0x46614086988087 0x19fa09dc0610a65 0x108a0a6c36306a2) (w 0x13ec414415f89b6 0x47c0e3815482df 0xa4a0bdc067086a 0x2942cc418985d2)) (q (w 0xfcc30d41a78206 0x26c36741c78b52 0x9061a487b083b3 0x1bca129c3f10001) (w 0xf843b24261838a 0xa9e1e787a884cf 0x11fc0eb81d50e2d 0xae626e80ca8563)))))) (q (q (q (q (q (w 0x15f218ec52310d9 0x19f40f043318472 0xd8e15d86a886a3 0x8c21b3c1d50cfd) (w 0xd8c40b4207840e 0xe7608481e086c7 0x1c2a1d7c0570291 0x7ec28643e18072)) (q (w 0x10ce24286b08817 0xc4a22ec3f90c25 0x5dc212425784ae 0x109624a87788627) (w 0x1da23ac4910f49 0x7ec0bd4015802a 0x35e20380d680ef 0x12ba0bdc407082d))) (q (q (w 0x124c1df4417890a 0x12e054804a891f 0x1e9a054c2830905 0xaac00a448387be) (w 0x2a612a80a8802b 0x116212ac0591039 0x12433a42ab82fe 0x7b226cc6f107ae)) (q (w 0x122439344db81f2 0x16a41f5861c89bf 0x16a41fc862289c7 0x13ae1fd87c089cf) (w 0x18f2278c7330001 0x1872279c63307ba 0xfa431444f58cee 0x94e000825309ef)))) (q (q (q (w 0x97c0ef81070019 0xc4426f8323041a 0x29c21484f10912 0xfa42e2400d84a6) (w 0x36000800d09bf 0x12ea279c4f30001 0xfc427b44fd81f2 0x3406c825289ef)) (q (w 0x36000869109e2 0x180c0ef81170abd 0x11409a4253892a 0x86c0ce850309f2) (w 0x6ec34f824d041e 0x13c618283aa826b 0x1e3201dc03b065d 0x13343134503835a))) (q (q (w 0x14de11c83648a1b 0x14fe1c9807301c9 0x157e1b7837704f1 0x142a2b3c1b710d9) (w 0x93a108c2110442 0x1a122b3c2490ace 0x45e08b842504d2 0x11ec0eb83650571)) (q (w 0x90e0ef81e50486 0x77a15cc1d503c5 0x2082135c21b04d6 0x3d43ee4365892a) (w 0x15ae0dc814a884b 0xacc00c801d04b5 0x19222b6c27304e2 0xadc14a457389aa))))) (q (q (q (q (w 0xe8c382876a8af3 0x6ec40c457b9016 0xd7e1af867e8afb 0xcc632c8331048d) (w 0x78c0a9847b0a6d 0x2b4059855282a7 0x166607983aa8b1f 0x74159825b0ab9)) (q (w 0x9dc18480190026 0xcec1ba83b101fe 0x9de07980ff899a 0xace08786eb0bd1) (w 0x43c2ab868903bd 0x174e05685488b63 0xcd619a874903c5 0x11ac2f2c3070ac9))) (q (q (w 0x1492301c1ab0372 0x7e43de87af007e 0xefa309c0b50676 0xfd4088c11104d2) (w 0xdc41bc8812877f 0x98c0bc87548c43 0x43c3af85e90e12 0x13720bcc3b307e2)) (q (w 0xa43c584dd808e 0x77c24081d503ae 0x43c3ad85e90aae 0x5e231bc48b07e6) (w 0x120c24083170886 0x5e2320c48b0ca2 0x5e61c4829f0946 0xf3c06f834701c9)))) (q (q (q (w 0x72c041830d0e8a 0x16c2b880f1060e 0x119c23281ab0296 0x120c38484370826) (w 0xf742db859d021e 0x1dd424088428107 0x120c32d8651088a 0x1dc43b783dd0d86)) (q (w 0x87431b8582861b 0x1f84186834781da 0x20e2008083070a 0xc362db85f5068d) (w 0x151411d84470cf9 0x144c284867f0a2a 0x1c14124875305d6 0x8742c183a31016))) (q (q (w 0x113c3b8876f01da 0x1e2a232c7e1070a 0xc32233c2eb0a46 0x91a041c08308ca) (w 0x120c10e84c30c6e 0x16a4313861d0c82 0x113c25280830bb2 0x202c38284668107)) (q (w 0x1dc407685830746 0x17742d58633070a 0x20e041861b0c56 0xc360b381c50059) (w 0x16ea232c2f110d5 0xbac233c7050a46 0x171c251c3a31016 0x3b42dc83850ee2)))))))) (q (q (q (q (q (q (q (w 0x1ab228ac59f0b9e 0xf041de828b08fa 0x844127831302e6 0x148c27e81950cfe) (w 0xe8c1d082eb0692 0x1dc4076870508ca 0x15d42d785b70dba 0x121c22784a50b42)) (q (w 0x120c31e428b87e2 0x13f41e0c1950892 0xd241a785090a8a 0x113c1d183a105d6) (w 0x11942ce8647000a 0x113c1e0457581da 0x2d407881688783 0xbec2ddc57102d3))) (q (q (w 0xf0427e8349074a 0xe0c1bf85090a8a 0x167407684650aea 0x128a1e0c0050c8e) (w 0x1dc40768385000a 0xa2c1e083850ede 0x15aa145c0830a2a 0x159408383c180b6)) (q (w 0x16a40fc81690a4a 0xa2c2e081c702d3 0x84412741c78106 0x148c27e878b032a) (w 0xe8438282eb0692 0x3b43b8880b0746 0x16ac2e18633070a 0x186c315858d0bba)))) (q (q (q (w 0xed2041c083038e 0x4fe2438267027e 0xe8c40581c108cd 0x2240c7802c838f) (w 0x81c10480de8113 0x3c404440df8462 0x1d141738571040f 0x6ac0dc82e908d6)) (q (w 0x3b4106824f074a 0xde41b884290b6e 0x8c638a87b10692 0xd2411883850fa5) (w 0x312118c0830f62 0x1ec404141c5838a 0xb8c17382068517 0x6ac0dc86030aca))) (q (q (w 0x61406f42078b06 0x159418380730112 0x170410380e901d6 0xc32044c5a90852) (w 0x3a40758565060e 0x112c3018079049e 0xde4310808901f2 0x20c214820d0516)) (q (w 0x1c5411885a90b12 0x10e409f40798106 0xbe432640838f7e 0x16dc0dd864c8113) (w 0x1e410680df849e 0x2014291413f81da 0x616127856708aa 0x7040c284670b65))))) (q (q (q (q (w 0x1dbc3f083a31016 0x4fc07683850ee2 0x20fa09fc079041a 0x16ea0c2c5b30dba) (w 0x81e2be85cf05fe 0x1aa433f81a108b1 0xd2410383a48463 0x3b40c2864d0976)) (q (w 0x1f840e38184840f 0x81c1c287710ede 0x61603c813f01da 0x71e37a84790ca1) (w 0x1dc431f85ed08cd 0xe141d181c11016 0x3b403c864d0b66 0xdfc17b8230840f))) (q (q (w 0xd241d083a50706 0xedc25282210976 0x140dd820108ba 0x8860d081648403) (w 0x6ec12682010d25 0x4fc0c285b701da 0x4fe03c84eb040e 0x81c09f80ed03a5)) (q (w 0x61605a832c827f 0x1efa0e9c13f0c4d 0x4c427042018eee 0x19640a2809d0146) (w 0xaec14f86a90212 0x10e43df880508b6 0x6ec100861c840f 0x1e431181d30b52)))) (q (q (q (w 0x71c30e4201827e 0x1872118c0e506fa 0x1cc1184207840e 0x8d407480eb0aca) (w 0x8043108247049e 0x16a410681d30376 0x8c603c813f0c46 0x75c01485f30c39)) (q (w 0x155c0ef841903aa 0x187c2ec82b30bd2 0x874087848707de 0x139c2d486230376) (w 0x7aa145c079027e 0x12e4144818d03f2 0xa2c2e0820106f2 0x4fc03c82310c36))) (q (q (w 0x104c3df861c8403 0x16a431181bb03a6 0x81a144c079027e 0xa2425f8621059a) (w 0x139c30f85d9094a 0x188c0dd81d30462 0xedc09f85a900f2 0x2d401e40798402)) (q (w 0x4fc11880790b82 0x454375823a807b 0x9240cc831310da 0x1e6243821d0b06) (w 0x4fe292803f0659 0x167c0f386870f7a 0x74c1f8807883a7 0xe8c22781c10a46)))))) (q (q (q (q (q (w 0x1c1426987711016 0x3425285b7070a 0x16bc2d08397007a 0xe820e9c0ed0b56) (w 0x3b40e983490dba 0x34c06881de83a7 0x79e02f80ba81a7 0x80621d82850ccd)) (q (w 0x1b0a0e0c1c10745 0x151431e848300fe 0xd3c405807f8a12 0x191c00280ed0742) (w 0x81e07683a305d6 0x8c63b881c108cd 0x81c076880b0ede 0x134a103c1d3000a))) (q (q (w 0xe5c01e8207089e 0x8ee22e863e840f 0xd243de81f9027d 0x14323807e827f) (w 0x173c09f83a505e2 0xe14006844f09da 0x3b4103837f0706 0x134c0e98005068e)) (q (w 0xc3203fc397007a 0xe14118413f80e2 0x18ac0e9820781da 0x74e03f86330bba) (w 0x6c2118c3850381 0x18cc0e981b1870a 0x134c01e407f80fe 0x13140d0844683a7)))) (q (q (q (w 0xa043e382948513 0xf4409784488517 0x1944140870f08fa 0x11f414883388567) (w 0x16b4148c6510502 0x81c159863c85c7 0x148c27f854b05c6 0x1edc1a782eb0c5a)) (q (w 0x119400283a10746 0x7540b683d68567 0x160c0d6878b0892 0x5b62a5848b043a) (w 0x654096844907ad 0x7b40b180f903ea 0x5b427685cf03f2 0x1674323800d0502))) (q (q (w 0x113c291863d0a96 0xdfc26986dd0c8e 0xf415983850706 0x1194002807f072e) (w 0x9340d6821080ff 0x3c407282350492 0x1d142b8852300e6 0xe141bf86dd0c8e)) (q (w 0xe8417d82eb06fa 0xd241b88379074a 0x1fe002846500fe 0x58e1bf834f0741) (w 0x1fe39980ed00fd 0x45a0b6c1b1040d 0x10e440241178146 0x13ec148863c832b))))) (q (q (q (q (w 0x4f40b1862d0a4e 0xbac405800500fe 0x18a20d8c0ed0746 0x148c27d80790522) (w 0x113c09e87050af6 0x202c0e087710ede 0x13ec238852680f3 0x19441488479062e)) (q (w 0x3b403c41c18ede 0x2d42c94079800a 0xbec0e085c50ad2 0x4f400283a31016) (w 0x12940d8807901da 0xa4431c407980fe 0x58c0d8c52709f6 0x4f43db82eb0c7e))) (q (q (w 0x202c03c800500fe 0x113203cc0ed0746 0x19c37080fb00e6 0x54207dc46901e2) (w 0x66441581bf0cfa 0x122c10e85830492 0x14442a282910b8a 0xa7c28485170a02)) (q (w 0xbac17d834f0c5a 0x4f41d183a11016 0x3b422780d9000a 0x6c203cc07900fe) (w 0x1edc175834f0c7e 0x4f41d183a11016 0x1fc03c80ed000a 0x3660e680fa80f3)))) (q (q (q (w 0x3ee20484830c69 0x1b0c284819f0f41 0x9ba07dc0fb0906 0x54614b8293004a) (w 0xa5c42b816f0fa9 0x120c36183b3087a 0x215a0b7c2f90502 0x113c31e80fb0766)) (q (w 0x5bc31e41b1800a 0x18cc24381b10c9a 0x1403f813d0c8e 0x1e41bf8383070a) (w 0x54428e882882df 0x6c61d28293057a 0xba417d80d90ae1 0x10a431e82810362))) (q (q (w 0xedc002800d07fa 0x6c206cc3850c8e 0x1400680d90112 0xe142088647076e) (w 0x3b403c807f02de 0x1e2044c69100f3 0xfa431e40d989ee 0x5cc21b835082df)) (q (w 0x1d4c436851708d2 0xa7c29182e90356 0xe8c405824f0492 0x3b410e81630462) (w 0xe143b787e10916 0x1e41ec84df02de 0x55a0d8c0d90852 0x8b407c8395026e))))))) (q (q (q (q (q (q (w 0x6c40fb8123074e 0xf6403f80d9034e 0x1e6044844f00f2 0x1904134838b02f1) (w 0xafc426861f0bb2 0x1d7c245810f04ce 0x1fe03c844f094a 0x194432d83190ce9)) (q (w 0x1bc04785528113 0x8d426180e509b2 0x1c04234408f86fa 0x23c12381ab0286) (w 0x16402d85650112 0x284149829505d2 0xf14140825f04e6 0x1e403f861b0852))) (q (q (w 0x31410480e2811f 0x22c0c78071079e 0x15941be8071811a 0x15402c805b0112) (w 0xa042c480a1052a 0x1d8435381e081b3 0x196c240847d0632 0x216a071c48b0ca2)) (q (w 0x1474180826f0372 0xadc28485270a62 0x1c42b24179852e 0x3640bc805500b6) (w 0x34047846108be 0x162430f85d9089e 0xe2c1be828100fe 0x143410680e30712)))) (q (q (q (w 0x6e42b2407180f2 0x1c407480f1049e 0xa52038c079041a 0x1c425e408f82f2) (w 0x16a403f861b0852 0x1e401e85c10a1a 0x3940e583ce80e3 0xc1c039808b01b3)) (q (w 0x15402d856501e2 0x38c1be8389011e 0x1c431082cd043a 0x187c2ec844f001a) (w 0xa042d4807f0b12 0x1e401e850d0b82 0xe2c1c4808e80e3 0xf0c0c4846880ff))) (q (q (w 0xcb40d181a904be 0xf3c25a80f903ea 0x5a436581ed0852 0x16240fc80b50a4a) (w 0x1c41408079007a 0x9dc03c861d09c6 0xc5c3cf808e807b 0x1c603f865108fa)) (q (w 0x193203fc03d03a5 0xa0400685cb00e2 0x23e0fc852480e3 0x16cc2d586990b6d) (w 0x1d5c1c7875481c7 0x98c40683890986 0x1d7c241864104ce 0x172c317864d021e))))) (q (q (q (q (w 0x26c1b240e58bc6 0x97c20c87af10aa 0x43c3af811104ce 0x173c19d86c90766) (w 0xeaa088c0050c66 0xdf407982e90676 0x44421c81c7102e 0xdd4252800501ca)) (q (w 0xa0407185e30476 0x184c03f803d09d6 0xaec28440e380fe 0x6dc27c87bf08b6) (w 0x8dc11c88110266 0x201423b80490cba 0x10e43d186f107ae 0x16bc2d985b705be))) (q (q (w 0x1942072c2810b42 0x11f417480f7053a 0x20543d188170ae2 0x104c12f83c48223) (w 0x952003c0070526 0x11f418b83190ec2 0xdf4328865b0516 0xbf42b880f70756)) (q (w 0x10ec00382e905e6 0xa041ba833b0222 0x446002823b0c9a 0x4ce149825f0ab9) (w 0xdf404441698676 0x1c41d5805900ae 0xdd403c816905d2 0x1411d8281076e)))) (q (q (q (w 0xd2038c0f30676 0xcec03880b503f2 0x36a038c4eb01ca 0x2e41b58091012a) (w 0x13bc29a817f0302 0x4c414f85130d52 0xf5c40288170576 0xb7c21c87bf0de2)) (q (w 0x1408880710376 0x129414080e50476 0xedc2758079001a 0x1fc01e840301c6) (w 0x18a410e855680e3 0x26c12181348123 0x15c048825f0f5e 0x1abc087814b00b2))) (q (q (w 0x18f40dd86350bc2 0xcec31c8629090e 0x24430985c48123 0x13ac03f80710b5a) (w 0x842314091807a 0x91c26183350662 0x205c0038283043a 0xdd40dd848b0676)) (q (w 0x1e2f0863d0c6a 0x1ac1e480370251 0x24c2b684310596 0xeac2b483930722) (w 0x3cc00382e905fa 0x2441ba84030b8a 0xf427585ad0c72 0x1f5c03f80710676)))))) (q (q (w 0x22003c07f06ea 0x1b0c096884f047e 0x1792004c0790b12 0x724124846b01d6) (w 0x7d421a8235085e 0x120c3618437025a 0x188410e81fb0b12 0x10d2004c0790012)) (w 0x136c0b386c3025a 0x242e080b503fa 0x1e430d80790b12 0x13))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,6788897272265643180095),(2,67),(3,139102516478039),(4,5192923329040899386952040479252567),(5,125906229469331),(6,16979255381),(9,119860593524869),(10,122059683528839),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,468400752277233669),(19,9298172442926566744188),(21,468425493705179204),(22,62871669684270893737582734),(23,118759605141637),(25,6241632277),(26,123709555146900),(29,8117540287062857785477),(33,69827176136751),(35,3837314625581896466439),(37,860288696045650068),(40,7010591470821185478726),(46,98967322140813),(59,1031417234541789329),(60,139102515896407),(61,468430992672546863),(62,1652879341253935148),(64,4280135550448905371693),(65,4685981960860659916841),(68,463922444504186884),(71,14295670948),(75,4685981960860726591535),(76,12550570131),(79,1139538264442904745),(80,468422194566078471),(82,1139543212245196964),(84,32039855025575894637199399),(87,117110136324243),(91,68725181481013),(96,103366241099924),(98,102266259734690),(99,761188610569437310),(101,1819512527668027438),(105,51130847756321),(107,309519165997544756919495245870),(108,72845971783376340041998478),(111,1080956278001860640),(115,8389304373),(124,1139514621721690274),(125,2555860939762476901350322098241602),(126,12349464742),(127,1139543211977121952),(128,6788973845004180791383),(130,35062686155517870314504269),(133,468429889603969032),(139,522474738158051333),(140,572019281996062807),(141,77380587593307341140115618),(148,810742502202318980),(149,1026915284316102788),(153,76472860098353089078755398),(157,8412476486222124974180),(159,8892267504412428337297),(160,125906229469332),(166,2535563671855448907461402672087084),(168,97926828761958442332684358),(169,21103847472406050924073307610544242694),(173,12349464745),(175,277331515939669825596911108140),(177,53332421566496),(178,4649056922773817245740),(181,554003234286264358),(182,4685950429614880342057),(183,1032297),(189,279807395833728110513388732462),(194,120960574849205),(200,7010591467518422188040),(202,572019281995980887),(226,8892168410377017901201),(227,572019281996005463),(231,743157714217508914),(232,572025879938302012),(236,887291047993581650),(238,572013783833829438),(239,32988905898004),(243,828750302299693191),(248,4685981958661636603942),(256,4169432591651232735311),(257,4612208486565724725284),(264,222108462850094),(266,563013729055580196),(268,68727262117947),(272,4649079464411789738028),(280,572010484829118496),(288,1153060609002872925),(290,6510256181),(293,31435871794157193961791520),(296,80273342496835),(297,262473816140686350512724017158),(299,32039670540121858879045636),(300,105016045478050),(301,887298196832829572),(302,1687751),(304,8892267488468502978696),(307,4280131070491999150116),(309,29140078297108),(310,4026867729),(311,11953940565911115702276),(314,116561924366468),(315,139104395993301),(316,981901280825409620),(323,1085493417432424617),(324,906210496653181138927253831743),(326,981897982156013608),(328,10847153946333620658216),(335,15053020595190753755202),(337,923326993851793540),(338,68723637968928),(339,101166613807143),(340,932334193106534532),(341,4169459613796068098093),(342,508963938873499696),(343,986377388634980484),(344,17614380569785721819540063253036343300),(348,522450546083667988),(356,130303671771268),(364,38387453479846891496267846),(366,1842030525603495980),(367,69826572378191),(368,56631627399206),(370,999914030134444192),(393,37480832969660160073408558),(394,465521072037195040879723323460),(398,314468809833471633322033012780),(402,50583239688212),(417,563017031416061997),(418,522469789684899860),(421,572010485097603104),(431,2150175606465544500002193808932908),(433,168798831569560898580547595256961442349097),(435,2150158270771006118239079124811820),(448,122408425186410819356295234),(458,1085469776657326242),(461,99515802632276),(462,4279914870218672152617),(467,125906699329705),(471,468400752277372935),(474,60480052568102),(479,522473088689184773),(480,57177356402705),(487,12819202210),(496,13221855373),(514,3020234784),(517,12752068743),(519,88859885128368867581952006),(523,68727664771132),(529,13429734148748914294828),(530,9335137992517187502225),(531,13429788191944442740780),(533,122056529264703),(537,69827377856604),(538,94569342746786),(548,13503584177088541343790),(553,31435797989182994966487072),(555,37783433390990833404936269),(561,12645793054724),(562,6510190624),(569,68725651431484),(570,68727664902197),(577,60480052568151),(583,3837377684775725727780),(590,563013732343963701),(592,69825297096763),(613,572019281391763503),(618,1769950938648330244),(619,1787965337157812228),(621,9334881263145949872276),(622,8214633407304260020702206515888132),(623,12080455732),(624,1842008532686258180),(626,29139809861649),(628,262470492037476332790842802182),(629,16107503721),(630,81922072674356),(632,68010268698602297288294545),(633,125352781996117),(634,125359358812256),(635,1867881),(640,3350823),(641,69822142816288),(642,14352044320389790793794),(643,1783483730447679532),(644,14499618272979467206722),(645,1819512527466643500),(646,1157564208629399648),(652,55531042127892),(654,3252549),(655,3318085),(657,14942340130748496445506),(658,117110337872036),(659,14610298737421724516418),(660,3318097),(661,80273342496875),(662,756685010740740136),(665,1026900988382969956),(667,69827176570927),(668,954843394345042004),(670,1134987379439861884),(671,1013423728363831441),(675,80273342496894),(676,1080944183911415920),(679,80273342496854),(680,80273342496870),(681,1008886589873487968),(682,810728206269186100),(683,3837377668281373466665),(687,9335065932723455115348),(694,1031444175731146949),(697,2109623158496576760461501847879684),(699,9445818460806795092077),(700,468418896635412488),(704,891803995416363143),(705,3557163040),(706,490949539357368390),(709,8892344050210917433480),(711,1008923424519667808),(715,572025879736918076),(716,1013431976714764496),(721,1031425481885687956),(728,544758907138607916221928480809),(740,3557064724),(745,8855396504023824629872),(747,959359089606967336),(749,98961885552692),(751,125358553505876),(755,55528894308372),(756,454896551270432809),(757,103366442524805),(759,46733808017428),(763,7674638256168252833801),(802,4021858607171692167176),(808,56631157776466),(809,69827377741886),(811,68726255427661),(812,29140078370836),(813,56631157776406),(816,572025879938170940),(818,123709555146888),(819,495453140528439366),(820,120960776315061),(821,12950091770787864870978),(822,977373484559269928),(823,508967237945262128),(824,69827377872990),(826,12645591728132),(829,2150175605558518084890695901233196),(831,262470492037476332793191841836),(832,959370087072440467),(833,891805644482478215),(835,12415565864),(837,104465954103465),(838,4280113056093489889316),(839,1153060607593250925),(841,62126433837088),(842,572019281996005438),(843,69827377766453),(845,563017031415988277),(848,563013728652902436),(849,522463190534496276),(850,2271904730338006202848682145497134),(852,307042076661112988414421516332),(854,572010484829143110),(855,3837377660034230853670),(858,1139543212245655772),(860,68723033899040),(861,563017031416160301),(864,468418346409451527),(865,56631627538470),(869,101167217877140),(873,6510329941),(874,563017031214735452),(875,454892702174330888),(876,563013731270230067),(883,32988100558865),(886,101165003055240),(893,8523849813),(894,314470321470415540720478142508),(895,8389402718),(897,4685981958661636407358),(898,69825498669088),(899,77380587354578071539302468),(902,69827377725500),(903,468430992404308006),(905,16913170549),(906,1153060609002873020),(908,1080980467325198420),(909,56630687973398),(910,118761551593653),(911,572025879736934494),(913,15369412741),(917,12348547111),(918,4685981960860727042096),(920,69827377922140),(921,1376361),(925,1139534415280119956),(928,125355601207437),(930,119860593524862),(931,138546250604604),(933,68727262240860),(934,563013731270230075),(935,69827176046639),(938,307042983687519092713074475052),(940,2271892347914856037619194541916176),(942,563013731270107168),(943,463926291520200745),(944,468430992672219143),(947,32988906012692),(948,4280131071041889673284),(952,8523595835),(955,140754468700269),(957,69827377455136),(958,108312969494662),(959,1026940575633997924),(960,8389533713),(963,2271899778577775274351287710793772),(965,1819512527466668073),(967,119860593524822),(968,2576128491365168170659189658861612),(970,117111142907997),(971,52292129844532700460974216),(972,3837386693622704234528),(973,563007134804754509),(974,114905944997896),(975,468430992672694351),(977,495453140528414807),(981,515044718053547161498277707908),(984,1153060609002873052),(986,468429892288561160),(988,118759605018759),(991,572019282331623472),(993,9445818464107209556049),(994,307042983687519092713074475045),(996,9445872506202488479932),(997,4280153591239049781284),(998,436899747497435168),(999,69827377872958),(1002,1324083581899038729),(1003,123709823819957),(1004,5704687666),(1005,3557179412),(1007,1013423728363954336),(1009,6510067772),(1010,8389115936),(1013,311992929976338370547801489474),(1014,14832099453),(1015,75323526398020),(1017,508963937866604583),(1019,563017031415988269),(1020,101166412365969),(1021,8302007727800557535380),(1022,671100120179580978),(1023,262463237744567271133242507268),(1025,572025879736934462),(1026,69826371084375),(1027,4026925073),(1028,2576128491667288936085707345477676),(1029,53332622811168),(1031,17282053276049279143041953820531924996),(1032,32038674249289998237229062),(1033,1008926177124515936),(1034,62129789796369),(1035,508967238012370985),(1037,15638233129),(1038,262470492037476332790507159556),(1041,69824827506767),(1044,119687567288493311217205314),(1052,1013428675763380360),(1056,55531041890324),(1058,554003234286264407),(1061,572019281995948094),(1063,12752068774),(1066,2150190453584401461496005454520324),(1070,8523726907),(1071,62126568210473),(1072,563013732344258651),(1078,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703023,get4 s2703023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da414982bb0ea9 0x9240668204807b 0x1bf406581d503c6 0x130401e82630a46) (w 0x8d40b881dd0712 0x110c096884f086a 0xa0424186c3033e 0x129424385890c3e)) (q (w 0x186c004850d089e 0x56c26d400980f2 0x7ec00485c1016a 0x189a004c0790b12) (w 0x1400486230232 0x1e427a861b000e 0x31a01ec2770013 0xd401780c3015a))) (q (q (w 0x1ae0fd833b01e6 0x1522038c009000e 0x30c05680610232 0xcec0798035005e) (w 0x2b409d407f83f6 0x3cc01a802f0186 0x1c419d807f03f6 0x260048007007a)) (q (w 0x189a01ec3750d69 0x19c41c407180f2 0x1c203fc1fb0676 0x1df2035c00700d6) (w 0x27c1e280c50132 0x102c345858f014a 0x7ec21483fd0b12 0x97c3f7815c80e3)))) (q (q (q (w 0xf3c1ca8287023e 0xff40fd8071047a 0x1c603c82810b12 0xf5c2b2812d00ed) (w 0x1c43118439102a 0x1c03c85890502 0x174a038c06b0012 0x1de19d8035005e)) (q (w 0x102c03b843900a1 0x14611a828103f6 0xdf41d582e90265 0xcec1ba828103ba) (w 0xf403580f300a2 0xfa4003800900e2 0x2b403085508013 0x3cc01a80c3005e))) (q (q (w 0x187419d800703f6 0x91a003c00900f2 0x3a41d540098472 0xf6132848e805f) (w 0x171a028c359082d 0x3bc373406b88ea 0x1de351832080e3 0x1e61c8836d0755)) (q (w 0xeaa048c39309e1 0xcca049c39305ca 0x2563cf82d108fa 0x162c10581cb0189) (w 0x98429f807301c2 0x17ba04cc0f70606 0x3ac272409f814e 0x16f400685be814b))))) (q (q (q (q (w 0x1c00685388173 0x32e1328768818f 0x3363c7800d04f1 0x36e258846f0965) (w 0x38611182131011 0x8ca071c2270739 0xeaa057c0af0192 0x91c1a481430f3a)) (q (w 0x150c21340c9895e 0xe2432840e585ba 0x1c2fd40ef862e 0x12143504111801a) (w 0x16fc00380b8823f 0x4c610f82468173 0xcca099c3490e61 0xaa09ac3170682))) (q (q (w 0x19ac1c6402b857a 0x56e11285968277 0x6fa0aec103078d 0x3a419d80eb0192) (w 0xa942878589048e 0x148c1be83850986 0x111422187910dfa 0x120c08c86c30842)) (q (w 0xb04209815d0a66 0x126438684ad026a 0x89414085950afe 0xfa424280010a72) (w 0x6c00b80c70b36 0x6c00b85470022 0xbe43f540c98022 0x152c28d844902a2)))) (q (q (q (w 0x67c16d85230a0a 0xac3d183d50666 0x11dc23c84990936 0x16542bf84ad01b6) (w 0xfa424280010502 0x6c00b80c70b36 0x130c2a3415d8022 0x50c02c82470112)) (q (w 0x11442a483fd0a5a 0xa5402282930192 0x57420983cd04be 0xa042c68103044a) (w 0x31c2cd859107d2 0x16600d80170022 0xdf42c4833b0b31 0x105c19983490732))) (q (q (w 0xba41e8847708fa 0x104c1e6825f0526 0x1634081822502ba 0x166c1f480010a72) (w 0x4400d8017018e 0xe643ac40898502 0x105c199805b026a 0xff423b847d0a5a)) (q (w 0x114402c854907aa 0xa5415d80950112 0x104c1e6825f0526 0x15fc081858d02ba) (w 0xfa411282810b2a 0x164406480c70b36 0x16600b80110036 0x21b419d802f0549)))))) (q (q (q (q (q (w 0x148c07d85890dfa 0xd2409a83990842 0x16542bf8417095a 0x120c0008539044a) (w 0x25417483b30f36 0x31c2cd83e9090a 0xa04008801b002e 0x126c07d402f86fa)) (q (w 0x1e4407d40898932 0x12b401781350842 0x15fc04a8089082e 0x1e6c11282810b2a) (w 0x120c361819f0766 0x31c2cd83e9090a 0xbe008801b002e 0x22608181fd0a49))) (q (q (w 0x13e419b831909a9 0x155412987d5101e 0xa4c01280450112 0x4f4227802f052e) (w 0x1b0c20083ff033e 0x1641db83b30906 0x429c82250192 0x31c2cd828107d2)) (q (w 0x4400d85950afe 0xa4a012c591002e 0x2152017c79f04fa 0x942a740598052) (w 0x4600b801b0022 0x23200bc2d50cfd 0x6e13a82c70586 0xe32012c36d0759)))) (q (q (q (w 0xeea044c2dd0a76 0x32623e83490d1e 0x3ee3b3847b082d 0xcca081c4390f45) (w 0x15420a1c31710c2 0x20a428e81510502 0x1b54255839f0836 0x424282510a56)) (q (w 0x1e3c063853d07ee 0x4415782a30552 0x31c29e836105f2 0xabc15182a90f1e) (w 0xcec193415d8022 0x429c815d1026 0xa8c154878f07ee 0x59e008825b055e))) (q (q (w 0x15540b383490d35 0x574409833b0e3a 0x429c848504b6 0x1e3c063853d07ee) (w 0x4415782a30552 0x1dfc0e783cc82bb 0x8a406d8413082a 0x31c29e848504b6)) (q (w 0xabc15182a90f1e 0x36e0ae847b0022 0xcb40b3c33b06f5 0x36c2aa871d016a) (w 0xfdc000853904b6 0xa8c154878f018e 0x1e5406dc011055e 0x1e3c1fb80010a72))))) (q (q (q (q (w 0x96c15782a30552 0x6142aa87fd0022 0x11ec06d8349094e 0x4242853902ba) (w 0x1e3c06383f70a7a 0xabc12d82a90546 0x3cc00a40c78022 0x4e40aa40158726)) (q (w 0x10fc33840db83ee 0x132c285415d855a 0x2c42a7416990da 0x2d40f640b18156) (w 0xcec13285f882f3 0x18c02f854e8303 0x184032854e80c7 0xecc03d824a8313))) (q (q (w 0xecc03d8798831f 0x68e36c85e8833f 0x69e182830b0e89 0x6a6178835d0749) (w 0x4c201dc03f0075 0x5dc127403f8376 0x2bc2a3413182fe 0x13b408e81210182)) (q (w 0x182430c80070b9e 0x59409884ac815f 0x2bc08f81d508f6 0x93c0cc81070c8e) (w 0x121412482350816 0x182430c80070c9e 0x1824003864f044a 0x77c27640af8c32)))) (q (q (q (w 0x19fa060c1070136 0x58c37f821905a2 0x12141b083a508ca 0xb3c16883328243) (w 0x17da0bfc2bb0602 0x9ec1db82970e82 0xb742a1867f0846 0x49402a87aa8363)) (q (w 0xafc3198299024e 0x5fc0d882b50f36 0x126c2e7878b0a52 0x11cc10c84b308ee) (w 0x17d432384170406 0x6b40d583fb020e 0x6e42b884850366 0x62c1f0417f8b6e))) (q (q (w 0x51c05482948317 0x97c0c5808d00aa 0xd241b48355065e 0xcec07b830f02fe) (w 0x15c406081210c4e 0x6ac0dc81ad0366 0x37c22783fb049e 0x191c11280af0b6e)) (q (w 0x1c32781070bea 0x5fa046c6090c32 0x6ec1a4836d034e 0xfec056814b0652) (w 0x154018805f0a8e 0x193c11285b7020e 0xc6313833b000e 0x21c0c1803700d9))))))) (q (q (q (q (q (q (w 0x1d140d380730116 0x1e5a01bc37306da 0x151c02e812900de 0xec05e80ad016a) (w 0x189c19d8031006e 0x182407580ed0ae2 0xc604680e90c32 0x3b42b8807f0c4d)) (q (w 0x1824046803101d6 0xde11288068063 0xee24b82410641 0x1760ba817303bd) (w 0x1fea039c6ff0b99 0x5cc3e5407f84e2 0x23624384190f7e 0x2a62df80010b79))) (q (q (w 0x14740a840af8676 0x37e14484c88183 0xbac26282d70525 0x1cac0f84121870e) (w 0x12140e841298d2a 0xe4163827482ff 0x25616780948073 0x124435d847b01c5)) (q (w 0x12840d0807c81c7 0xe24402865301be 0x1c2e8407d8932 0x31c2a440df8be2) (w 0x60e1128692818f 0x62e1b683730519 0x19fa03cc0f300f1 0x92425981990576)))) (q (q (q (w 0x69e3ae8219049e 0xe841d1834d0cf5 0x9a414941b19016 0x148c16f82d30846) (w 0xaec2c241bf8812 0x135a0e0c02b0866 0x19fc0df82d30d82 0xce419983170632)) (q (w 0x141c40485430ce2 0x19c20dfc50b05ba 0x157a0e6c6530342 0x3d429f41cf86ea) (w 0x74e248849c83a3 0x32a0f8c3f10f69 0x101c07240cb8926 0x40e1f2810281cb))) (q (q (w 0x45a082c4930209 0xe4c04c4117892a 0x68e24681a28133 0x18ea0d3c74b034d) (w 0x101c03541f787d2 0x5040ec83c880d7 0x104c0bf41418246 0x5061d38141041a)) (q (w 0x1ccc0a080e709bd 0x122418883d909ee 0x40b7800d03ee 0x766115817e8283) (w 0x7f62ff83eb0b49 0xe240bf853701ad 0x12ba101c4990716 0x17f2102c49b0682))))) (q (q (q (q (w 0x5cc1de4207801a 0x82626687c882e7 0x183c00680070bfd 0xb5416b86708417) (w 0x33c068870c8427 0xb4c1688670819f 0x16d400385a48447 0x6740d083d68457)) (q (w 0x181c0a086168343 0x961c880248467 0x1cb211dc3730761 0xdb43eb423d87ce) (w 0xcec05a80348483 0x1c3a121c1f90c4a 0x7761c281dd0e56 0x185c327863b03ee))) (q (q (w 0x79a121c24303f2 0x90c11941e781e2 0x121c1ee87688487 0x146416082568497) (w 0x732126c265064a 0x15e414b41cd870a 0x70422184e884a7 0xc6418b828107d2)) (q (w 0x7160e581c484ab 0xe8a0e5c48d0685 0x8940bf425785d6 0x2e41c2807284c3) (w 0xc6c05440738b7e 0x8dc42540a989be 0x16e411281c70406 0x171405c85cd0b7e)))) (q (q (q (w 0xdc18041c78b96 0x146c297817702a2 0x704404850503b2 0x8e426f85db0906) (w 0x19c440284c70716 0x17142dc85c710ba 0x2e42e684990b7e 0x2a40e38397089e)) (q (w 0x11f43b0825483b3 0x16e42e3865b0ca2 0x1b0c02d87d48407 0xc3c0a882970ab6) (w 0x2bc07983ab05d2 0x198427f851b0692 0xe2407085230a0a 0x176c0e0820306fa))) (q (q (w 0x12142dc85c709be 0x2a42df80b90b9a 0x7642e28443088a 0xe1437f40a9838e) (w 0x1cc05485c0815f 0x1f3417581a680e7 0x25414f40a9874a 0x8940d383a48173)) (q (w 0x1cc2e740e186c2 0x64e0c982c880e7 0x8141d282d101c1 0x1b4c30540e1844a) (w 0xdbc1bb878e834f 0x7660038206838f 0x80e003800d0c09 0x192a0d1c3490345)))))) (q (q (q (q (q (w 0x8a40bf42038406 0x39e07385f8840b 0x81e3c7814104f1 0x17fa027c04f03e9) (w 0x1ca12ac60f0282 0x5f40ef411b8236 0x9c6113817f04d3 0x1832088c1110c15)) (q (w 0x11ec23a41d983b2 0x9d6006860a84e7 0x16c213cc27303c5 0x9ec0df41a38346) (w 0x9d613a85fa84fb 0x16d2141c31500e5 0x61c0364287844a 0x4ea0c3c08b010e))) (q (q (w 0x2042564289893e 0x1ca040c491044e 0x4c4404428b8bd6 0xa5616080eb0ef6) (w 0x3ac098827d0f21 0x198416082950ee2 0x1cc10f84750086 0x16dc19f82410932)) (q (w 0xc24187828d0ab2 0x19b42d785a10756 0x16d4242818b0636 0x9062d480f301fe) (w 0x6fc334808100e5 0x126441182130902 0x1a9427c8290837f 0x16841aa82138a12)))) (q (q (q (w 0x3fc2da844f0b5e 0x98213ec2b501e6 0x194403e41bf837e 0x9f418b870d0fee) (w 0x16bc2d081bf0426 0x8e415a8499089e 0x12143388653046e 0xa3407980ff0b6a)) (q (w 0x9041be83910b6e 0x16a40c5831b0cda 0x6fe252828680fb 0x78a109c38304ad) (w 0x93c0cc826b06ce 0x120404041998492 0x11043a7845a8103 0x190c00386008483))) (q (q (w 0x9f60be87be84c3 0x1ca08ec11d00e5 0x7bc03941eb83d6 0x7b60f6807283df) (w 0x1ca05ac0b500e5 0x2ac03941e983d2 0x7e60fc80728157 0x1ca116c22d00e5)) (q (w 0x49403941238246 0x49e0938072824b 0x1ca117c22f00e5 0x3e4039428d8d96) (w 0xa462d1807281f3 0x1ca14ec7d700e5 0x2c03942a58736 0xab639180728017))))) (q (q (q (q (w 0x1ca025c04b00e5 0x5e403942b3874e 0x6160c2807282f3 0x1ca06dc0db00e5) (w 0x76c03542b58d02 0x76e121807280d7 0x1ca047c08f00e5 0x101443640738162)) (q (w 0x2c607685230fc6 0x9e2121c80b0f21 0x5dc0b942798922 0x1de24b807682e7) (w 0x108a084c1090c89 0xe040d842b78582 0xafe083803c8363 0x158a160c10703dd))) (q (q (w 0xb0e0d581b9010a 0x79c2b183fb0781 0xad408381270a9e 0x158a093c0b503d2) (w 0x3cc078860b00e2 0x49c10680b5017e 0x51c39587e283cf 0x158c07880bb00aa)) (q (w 0xcec30583fb00e2 0x83405a810703ce 0x1c605a81ef024e 0x2d403882910b4d) (w 0x49e10681ec80e3 0x1ee419e801504b9 0x16c09685630b02 0x41c0a5814500aa)))) (q (q (q (w 0x8340f5807307f6 0xcf20a5c12700e2 0x18c03787b90b16 0x6ec0dc86150ac6) (w 0x1cc055814b0356 0x169a031c071024e 0x18e10680630566 0x49e12382350815)) (q (w 0x1cc09381ab01b5 0x2c0c4812300c6 0x51a005c12303de 0x36e05d80550582) (w 0x64c03681250799 0x214045801b058a 0xa3415380da8037 0x158c2c3805f00e6))) (q (q (w 0x169c30783eb04da 0x61a036c0630016 0x217a042c2a1060a 0xc3c1d486150856) (w 0x51408383cc81b7 0x21c0d580390326 0x14c09680db0116 0x183c1f5808504ba)) (q (w 0x1a416140398186 0x3b41ad824f01ba 0x1cc03780390c16 0xab403680bb0136) (w 0x169c13685630bf2 0x3c403880630016 0x2c2d3826d0ac6 0x43c15b400b80c6)))))))) (q (q (q (q (q (q (q (w 0xe60b0821503a6 0x169c2d482870151 0xd3c1af4053890a 0x168402985b480c7) (w 0x16d41b085a901da 0x5041154053872e 0x24c399807c80d3 0x198411a834901e6)) (q (w 0x16a403484850ca6 0x1bfc2db831b0cda 0x16da036c069044a 0x2441a482870e1a) (w 0x3dc2d38069000e 0xda41aa831c80e3 0x9240da85b70e1a 0x16bc14380eb006e))) (q (q (w 0x1a400382cd0b42 0x1c603885590b4e 0x10c18782950ab1 0x105c07983ab02fe) (w 0x1264143806d06fa 0x1a400385a10b5e 0x16dc038818b0b4e 0x9ec011881c80db)) (q (w 0xc9c12f82930532 0x78c1b4835503ae 0x2d402080fb03be 0x16bc04d81bf0bae) (w 0xca4174818b0b42 0x1b427580710316 0x8e2d38069090a 0x62c07b84cf0761)))) (q (q (q (w 0x1564003802300e2 0x16cc2d380690f02 0x14a011c33b00da 0x169c01185a9000e) (w 0x7840be84588047 0x2042029c21b036e 0x126c20b4069809a 0x5aa036c67f029a)) (q (w 0x1c621c82410fe6 0xea03ec0a700ed 0xee05387d90902 0x2163a7819702d5) (w 0x8c2d281410b4d 0x142c22287ce8047 0x21b43f1408790da 0x24e1fd83ae8117))) (q (q (w 0xa8401680750189 0xa0c0648706805b 0x1340f8407584ca 0x10e440a404d808a) (w 0x217411c88088153 0x10e4401871f08ae 0x302064c4990d76 0xb62060c5270eb2)) (q (w 0x36e11184430716 0x32a06ec2b30045 0x3430c40cb87be 0xfd40d140f18c12) (w 0x15840068562824b 0xec22580f8824f 0xc0c12781ab08d6 0x13342148587038e))))) (q (q (q (q (w 0x13342fc87b1041a 0x1f407c414581fe 0xc0c0758563027e 0x1ad41a48377038e) (w 0x161c0a280ff0bf2 0x2a03ec0f3041a 0x133401d814583f2 0x10a403e82090bf2)) (q (w 0xf408287c48077 0x127c1d985d50196 0x204411c84c708f2 0x4f442e83b5009a) (w 0x11b42358401086e 0x32c01e841302fa 0x1334252844f0c22 0xf741d98303059a))) (q (q (w 0xf601d860d0416 0x17e405388410c19 0x1dda026c03b01fe 0x82c01e824b038e) (w 0x1864132824f0356 0xfc40fc8075041a 0x121c13b85f9099a 0x12da01ec03b0c1a)) (q (w 0xb409f81c7085a 0x3ac2b1830f038a 0x8b407c822f007a 0x121c2c381f900ea) (w 0x9dc2fc80f307e2 0x134266803b0c1a 0xa4430d402d81e6 0xee1fd83f10046)))) (q (q (q (w 0x7ba01ec1230045 0xfe4000404d8156 0x1f60b7800080eb 0x8a030c0610045) (w 0xaec07240ab82b2 0x158c0a085608197 0x12c05a80eb01cb 0x7e402f804f047e)) (q (w 0xefc017824c8097 0x18341d981810776 0x1ccc24486110016 0xbe011814104aa) (w 0x194400d837d01b1 0xf5c2fe847d0e32 0x7f414082e107aa 0xbc2fc84ed0bfe))) (q (q (w 0x1bc2c08683025a 0x26c05a80eb01ca 0x97402580bb0186 0x3a40078041002a) (w 0x1ca007c01103f2 0x2ec00dc2a50282 0xf3c0c8402f83f2 0x12e0f7828d020e)) (q (w 0x3943fc802307f6 0x6c01a833b01d6 0x3a4007802f00aa 0x12a007c01103f2) (w 0x7e400880550076 0x7e405d87f90046 0x3c07480eb0aca 0x9d437d81da8037)))))) (q (q (q (q (q (w 0x189c00d80b50bf6 0x96a007c0ed001e 0x1c2a7401b8022 0x50406f402f8a7a) (w 0x12e0a082608077 0x1aa02fc3db0401 0x124410a406b881a 0x24607a809080df)) (q (w 0x1e1a06cc40702bd 0x66c04240df880e 0x39610f8278810b 0x36a021c4990085) (w 0x72401140db850a 0x3fe08e802281eb 0x8a082c3fd0045 0x19c011411d8386))) (q (q (w 0x196032802280cf 0x8a091c1fb0045 0x53c0114137826e 0x4e609c8022827f) (w 0x8a0a3c1570045 0x4f4095402382aa 0xaa415780cc8257 0x14f401780110546)) (q (w 0x89c084817e805f 0x42634b8546819b 0x47a09ec1050795 0xba08fc41304e6) (w 0x41c08f41098212 0x31c082813d078a 0x153a063c02f0036 0x15442a381230202)))) (q (q (q (w 0x88c0cc411f805e 0x7c14c80eb0a8e 0x19c20f83b906aa 0x77c07280fb00aa) (w 0x94401a809b0cca 0x121409182290a56 0x154c19d802f07e2 0x7e0638533023e)) (q (w 0xac2063c2290249 0x77c0f18659021a 0xcec19582290136 0x154414081090aa6) (w 0x121400d852b04a2 0x153c00f83fb005e 0x42602b87fe803f 0x61208fc1f902f1))) (q (q (w 0xa8c157832b02ce 0x6c00f80b50022 0xa8c103802f094a 0x6e00882a9055e) (w 0x77c23f84a90779 0xe8200fc49103ca 0x474062402f81c2 0x6940fa40c581ea)) (q (w 0x42435740e1826e 0x186207ac3f50dae 0x35a084c61702fe 0x4e40fa40d786aa) (w 0x49603380c2823b 0xe21c80030e05 0x1dec10c8039001d 0x72c01b80c0827b))))) (q (q (q (q (w 0x150409e80870f16 0xa0407781c10a46 0x32406d80010932 0x1894242861f0bb2) (w 0xf404740378222 0x186c06f81770d72 0x3143e140878bb2 0x1bf402281ff052e)) (q (w 0x120c0e5840f086e 0x11614084990d86 0x11406080eb010d 0x1624112817f0826) (w 0xa7c28084d10bf6 0xa040e080db01de 0x17640648623006e 0x189400084850c3e))) (q (q (w 0x7ba01bc3e90222 0xdc30e4045807a 0x21e03380ba806f 0xae201bc0370c4d) (w 0x9bc05040c5842e 0x19c403d80168143 0xecc37e84c70cce 0x4541de40178932)) (q (w 0x179a03dc4910842 0x7400d405980b2 0x6a009c0130032 0x7aa00cc06100ca) (w 0x76343822f01fe 0x190a032c0370c15 0xd84017406b80d6 0x3fe07685d1005f)))) (q (q (q (w 0x392005c6870015 0x1852072c0c501b2 0x36006820b07c6 0x19208ac0ed02c5) (w 0x9fc14b413d848a 0x1d3202bc2ed00ae 0x147c0a8414b842e 0xbe076802e829b)) (q (w 0x37c0e9414f8916 0x2cc00d415582c2 0x205c110803e8167 0x147c137812082af) (w 0x17a42a0810d01be 0x74c10b803900de 0xd7424c816103aa 0x3dc0924121869a))) (q (q (w 0x3e600880f8824b 0xf3a08dc0110235 0x4404c41598022 0x4600882588133) (w 0x52200cc0ad0031 0x1f7a042c12f010a 0x4fc05d412f847e 0x2b605680b2827f)) (q (w 0x3cc01a80190185 0x25a00cc33b0246 0x8f204bc6a9035e 0x6ec21c819506c6) (w 0x42c42a85e88167 0x42e0ba82aa8187 0x1faa0afc20b0c75 0x25c33f4161862e))))))) (q (q (q (q (q (q (w 0xbcc1448694812f 0x1c411c853705da 0x9f40ef407187ee 0x1a41e9405d80ba) (w 0x42c02e406987a2 0x122c0a9405d8872 0x19fc0d087ce82a7 0x3bc0e082710dfa)) (q (w 0x31414083e901b6 0x58419c40c58916 0x24c1478463066e 0xbb4179819d0292) (w 0x38c002815702ca 0x860dd8021007e 0x526113842102fd 0x58610781d50ecd))) (q (q (w 0x58e113826904f1 0x1c141c082570a45 0x87404580ed08ca 0x1ee1d9807a8117) (w 0x314291886d0065 0x36c0e080ef0e1a 0xce10f83e90502 0x20624c80810d59)) (q (w 0x52a062c0cf0189 0x142c1fd848b0242 0x33e1fd8001039a 0x55402d80850cfd) (w 0x2161fd81c10182 0x214087806f002d 0x36c0e08523019e 0xa041fd800101de)))) (q (q (q (w 0x5440a180b8810b 0xa04245800101b2 0x53205cc2dd0a42 0xe406f8541012a) (w 0x52c0e9802b026a 0xa041fd848b0002 0x20402d80c08073 0x704042807b019a)) (q (w 0xfec00080ef01b6 0x1124422405b8502 0xa6c015854d095e 0x122c01c80b905ba) (w 0xae02d828107f6 0x1d7c36180590bd1 0x12c308402b8056 0x122c0b180e48073))) (q (q (w 0x194016861680b3 0x16e19d8078805b 0x183c01b801904a9 0x1ee002814e80f3) (w 0x64032408180f2 0x193a042c07b0033 0x25630c8085000e 0x5fc01980c50261)) (q (w 0x6409181008067 0x62040c0950102 0x57c091809503ba 0x66003808103ee) (w 0x26c2b180670dd9 0x22c2c1826b036a 0x184404a800501da 0x158a040c0190246))))) (q (q (q (q (w 0xcec09286150152 0x254040860b005a 0x183c1f480850246 0x1f430440198032) (w 0x14407f407d8032 0x126400c848b043e 0x14019405180fa 0x1e40a0821f0c02)) (q (w 0xce03e801900a2 0x14609183e903b9 0x1e6019815f00fa 0x93c12481b510d9) (w 0xbbc291821d01d6 0x19c14b812705ea 0x3bc01c800500aa 0x1f40af828107d2))) (q (q (w 0x19e00c80330466 0x12433a81131021 0x1e8c1ea871b088a 0x1f6c23f848103ae) (w 0x58414083e90b92 0x3cc03380bb0136 0xe40af807d0246 0xcc11980790222)) (q (w 0x6407340338032 0x9142fc40498066 0x222033c0190066 0x29c16a834500ba) (w 0x122c03880030252 0x217430885f9000a 0x48c01686150872 0x1864307804900ce)))) (q (q (q (w 0xb2001c0190066 0x17e4001800d048a 0x12400c82330066 0x3b4202808a8007) (w 0x22006c003000a 0xa004c003035a 0xb430a4019814a 0x194308800c805b)) (q (w 0x1040a9400d8c32 0x1439d809b015a 0x185c19d86110006 0x8741cb802d0bf2) (w 0x4f4006c619001a 0xaf41a980968067 0x54c04f807700ae 0x8740ea85e70cb2))) (q (q (w 0xe5c01687d9014e 0x3418d80f10066 0x184400180050c2e 0x1832019c07b001b) (w 0x1fc3c74041818e 0x164048805b0136 0x1c34021834906d2 0xedc19d800d0452)) (q (w 0x19400c8563061e 0x10430c86150066 0x19419d800d0006 0x5840b440418066) (w 0x3441aa813b0a46 0x1c340ae841b083a 0x1430c8109049e 0x3411484a50c22)))))) (q (q (q (q (q (w 0xcc02080030376 0xcc05b85f88067 0x282006c00d0452 0x2740ea84e10bd2) (w 0x66433f851d0146 0x84c0d6829f0a4e 0x1ac2c18465080a 0x1408a821d01da)) (q (w 0x1c001848b0002 0x362019c00d00ca 0x16406884050ef6 0x814386804306d2) (w 0x35a020c2290006 0x1c34021815d046e 0xfc1148005040a 0xc9a024c0030376))) (q (q (w 0xcec009856d06e6 0x2b40f9803480af 0x16c02b801503a2 0x642b7830f0676) (w 0x56019800d000e 0x11c02a80c30ae5 0x12040ea80bd01ea 0x179c2f4809b013a)) (q (w 0x54318810f022e 0x6410e856f01ee 0xcec0038003000a 0x192c01c800d0066) (w 0x18f200ac00d000e 0x91c0b881ad0056 0x1d1c002823502b2 0xcec0d18041000e)))) (q (q (q (w 0x122c00682290066 0x15c0e880150006 0x15c4319830f00b6 0xcec0d180410032) (w 0x5400182290066 0xac020864c8057 0x8a4019833b0346 0x4a00ac003002a)) (q (w 0xcec01280270476 0x3a411a81d1099e 0x874349885f0ade 0x3400380030032) (w 0x4e00a844f0066 0xe5c07d814b0041 0xc11487470066 0x124245800d000e))) (q (q (w 0x135a010c0150026 0xbb40ce85270126 0x1f6c0ab816503ae 0x34c068810d02c2) (w 0x124010835506d2 0x1401f81bb0d26 0x8a43a3801501c6 0x3400380030026)) (q (w 0x18c1d040138916 0x3b400484050462 0x1dc43008005043a 0x18240018065070a) (w 0x2600680010026 0x1f6c3b080a30ce9 0x196c240847d0632 0x94a00ac00d0ca2))))) (q (q (q (q (w 0x3040e7809900aa 0x541be838b084a 0xa040778019024e 0x182400283b704aa) (w 0x4c30286070c02 0x241cb800d0002 0x99c1878576802b 0x95440d81270906)) (q (w 0x542fe810f0782 0x122c3028009099a 0x400986070006 0x11fc0294009801a) (w 0x95438c81030166 0x122c00283b705be 0x400986090006 0x56004844f001a))) (q (q (w 0x542fe811904a9 0x400986090012 0xedc0204009801a 0x400986090012) (w 0x75c26e4015801a 0x1bc28580290902 0x5242ab85e9003e 0x10c3008005021e)) (q (w 0x182424c821f095e 0x122c00680010026 0x5200cc0090006 0x2400c85fd0092) (w 0x3400080130c12 0x2c2001c00307f6 0x1c0a240098422 0x1c52006c00303b6)))) (q (q (q (w 0x2a009c003045a 0xc0a2400b8006 0x140178064802b 0xc200cc00d090a) (w 0x83414e83490e1a 0xc18d808f023e 0x362006c00d0032 0x1dec386817f06d2)) (q (w 0x13a00cc1b3035a 0x1a1c0a380ab0022 0x7aa008c0030272 0xc0f6401f8006) (w 0x9600180f88043 0xa2a013c0030235 0xc15640298006 0xce00182b48057))) (q (q (w 0x23a01cc0030169 0xc0ed403f8006 0x10e00180728083 0x7e2023c0030549) (w 0xc0f740498006 0xf6001803c809f 0xa72007c003001d 0xc02640538006)) (q (w 0x15600180dc809b 0x47a022c0030089 0xc00e40578006 0x11c08280108007) (w 0x15401e800d0c0a 0x6a00ec123008a 0x48c01e802b009a 0x41ec80110057))))))))) (q (q (q (q (q (w 0x60058055007a 0x384011400b803a 0x48c01e802b00c2 0x4602a8025026e) (w 0x18241f187130191 0x17fc2fc85d10c02 0x3400580110c0e 0x42c06540018002)) (q (w 0x140c42e866f047a 0x6ec00783b70d26 0x2e21c800107ce 0xe1411881150485) (w 0x9c09781ce8023 0x3cc26680130d6a 0x140c20280110bf6 0x18143008015001e))) (q (q (w 0x93a008c00d0002 0x4411982250032 0x400683b70c12 0x540a08005001e) (w 0x2c24280c88023 0x1824000801107ce 0x3430085d10bfe 0x400a8075002a)) (q (w 0x6c428540018022 0xa400d400b8352 0x2c189400d8066 0x1a341de817304c6) (w 0x9240c7824f046e 0x184430783dd0766 0x183424385d5001e 0x15c106803f020e)))) (q (q (q (w 0x94006400b8002 0x5640fa81370272 0x17e2006c1230006 0x102005c60b0016) (w 0x8343498597001a 0x4306800f00ae 0x2e00585f9001b 0x82008c35708a5)) (q (w 0x4dc09c80250086 0x104001815903ea 0x17540248489005e 0xe1c1c080088027) (w 0xfcc2818011034e 0x184430685d50026 0x4305800f0696 0x1440af40098016))) (q (q (w 0x2e00480af0012 0x46091813701f9 0x102009c1230239 0x5b2003c009000e) (w 0x50400386010ba2 0x22003c0090016 0x18c2003c007015e 0xda005c00103b2)) (q (w 0x1832003c009000e 0x48c01a40098002 0x5601c80070676 0xe419d80490069) (w 0x1c0a085fd0033 0xb2004c0010012 0x1fb4029401b872e 0x12e200ec0070036))))) (q (q (q (q (w 0x1a011c007099a 0x3c3f2401b8036 0x10c09f804e804f 0x9c11a801303ea) (w 0x6c091800701e6 0x110c112806c804f 0x7d4307812d076a 0x1dec32b87e5046a)) (q (w 0x17e400780490a06 0x1401381cb0c22 0x6c24c801d0012 0xcec01c80be8037) (w 0x4c023401d81e6 0xc01281590042 0x952001c0110466 0x1c341b48355002e))) (q (q (w 0x8943bd81cb0023 0x180400780030932 0x1c0a08005003a 0xe00d80090246) (w 0x1c0a0801d0bbd 0x6c09180030002 0x4ac0c680228007 0x9241068029003e)) (q (w 0x1b0c0af40178002 0x5c11a81f5025a 0x240208049001e 0x6400340178036) (w 0x1dec11280108033 0x1400c8601001e 0x5c24c81cb0282 0x6c004800307e6)))) (q (q (q (w 0x80c09980528007 0x5043028009090e 0xe001801b000e 0x1618f80d50645) (w 0x1400f847d057d 0x21a002c265041a 0x4c07985630086 0x1a4c1278235037a)) (q (w 0x121c2fc80050492 0xc00383f7001a 0x43068049001e 0x23442e8068800b) (w 0xc21c83b3033e 0x21740bd8082800f 0x67c003805f032a 0x2c1f6804b0076))) (q (q (w 0x1400780030872 0x542fe400782be 0x56c00080050282 0x3c0c180070006) (w 0x1864001c0070006 0xc6c018803e800b 0x13cc30440078006 0xc0008005000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h60 h64 h76 h79 h91 h96 h100 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u91 (R u79 (R u76 Z544 76) 79) 91)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2703023 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1449 21),(R (R (R Z2697 u100 100) u115 115) u124 124),Z4118⟩,⟨(R Z379 u136 136),(R u36 Z1773 36),(R u57 Z2928 57),(R Z379 u136 136)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2035,Z3506,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1086 21),Z2385,Z3992,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z37 1),(R u32 (R u14 Z1514 14) 32),Z2771,Z4136⟩,⟨Z469,(R u101 Z1889 101),(R u57 Z3118 57),Z469⟩,⟨Z923,(R (R Z2140 u44 44) u170 170),Z3641,Z923⟩,⟨(R u21 Z1144 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4020,(R u21 Z1144 21)⟩⟩,⟨⟨Z88,(R u32 Z1608 32),Z2815,Z4155⟩,⟨(R u76 (R Z615 u75 75) 76),(R u37 Z1913 37),Z3225,(R u76 (R Z615 u75 75) 76)⟩,⟨Z992,(R u37 Z2278 37),Z3816,Z992⟩,⟨Z1214,(R Z2567 u178 178),Z4041,Z1214⟩⟩,⟨⟨(R u76 Z175 76),(R u36 Z1723 36),Z2903,(R u76 Z175 76)⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 Z1986 101),Z3327,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1046 21),(R u14 Z2345 14),Z3907,(R u21 Z1046 21)⟩,⟨(R (R Z1310 u28 28) u154 154),Z2651,(R Z4089 u115 115),(R (R Z1310 u28 28) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),(R Z4123 u127 127)⟩,⟨Z403,(R (R (R Z1812 u100 100) u107 107) u115 115),(R u60 (R u57 Z2949 57) 60),Z403⟩,⟨Z894,Z2051,Z3522,Z894⟩,⟨(R u85 Z1107 85),Z2394,Z4000,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u14 Z1519 14),Z2790,(R Z4141 u115 115)⟩,⟨Z479,(R u101 Z1894 101),Z3178,Z479⟩,⟨Z930,(R (R Z2166 u105 105) u122 122),Z3666,Z930⟩,⟨(R u85 Z1168 85),Z2466,Z4025,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2830,(R Z4161 u127 127)⟩,⟨(R u79 Z656 79),(R u101 Z1941 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z656 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2329,Z3823,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1221,(R Z2590 u113 113),Z4045,Z1221⟩⟩,⟨⟨Z247,(R u36 Z1728 36),Z2908,Z247⟩,⟨Z777,Z2011,Z3425,Z777⟩,⟨(R u85 Z1064 85),(R u14 Z2349 14),(R Z3911 u115 115),(R u85 Z1064 85)⟩,⟨(R Z1335 u89 89),(R u60 (R u36 Z2655 36) 60),Z4093,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 (R u14 Z1503 14) 32),(R u101 (R u85 Z2742 85) 101),(R Z4127 u107 107)⟩,⟨(R u1 Z408 1),(R u36 Z1831 36),(R u57 Z2953 57),(R u1 Z408 1)⟩,⟨Z899,(R u57 Z2067 57),Z3551,Z899⟩,⟨(R u85 Z1111 85),(R u79 Z2412 79),(R Z4004 u115 115),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1547 u78 78) u96 96),Z2796,Z4146⟩,⟨(R u76 Z499 76),(R u101 Z1901 101),(R (R Z3182 u64 64) u190 190),(R u76 Z499 76)⟩,⟨Z946,Z2188,Z3690,Z946⟩,⟨(R u32 Z1191 32),Z2487,Z4029,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z126 65),Z1659,Z2862,(R u65 Z126 65)⟩,⟨(R u14 Z684 14),(R u37 Z1960 37),(R (R (R Z3313 u96 96) u124 124) u127 127),(R u14 Z684 14)⟩,⟨Z1022,Z2335,Z3866,Z1022⟩,⟨(R Z1230 u96 96),(R (R Z2615 u59 59) u179 179),Z4081,(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1755,(R u57 Z2916 57),(R u79 Z334 79)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z2022 36),Z3446,(R u79 (R u76 Z808 76) 79)⟩,⟨Z1076,Z2361,(R Z3917 u127 127),Z1076⟩,⟨(R u91 Z1372 91),(R u60 (R u36 Z2661 36) 60),Z4099,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u14 Z1510 14),Z2766,(R (R Z4132 u107 107) u127 127)⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z3106 57),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨Z906,(R u57 Z2080 57),Z3613,Z906⟩,⟨(R u21 Z1131 21),Z2437,Z4010,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1562 32),Z2811,(R Z4150 u115 115)⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u37 Z1907 37),(R (R Z3206 u122 122) u125 125),(R (R (R Z533 u12 12) u15 15) u27 27)⟩,⟨(R u91 Z970 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756,(R u91 Z970 91)⟩,⟨(R u32 Z1199 32),Z2560,Z4036,(R u32 Z1199 32)⟩⟩,⟨⟨(R u36 Z157 36),(R u37 (R u1 Z1678 1) 37),(R (R Z2881 u64 64) u184 184),(R u36 Z157 36)⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 Z1971 37),Z3322,(R (R u14 Z692 14) u142 142)⟩,⟨Z1039,Z2341,Z3900,Z1039⟩,⟨(R Z1256 u27 27),Z2647,Z4085,(R Z1256 u27 27)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1762 u100 100),(R u57 Z2924 57),(R u79 Z346 79)⟩,⟨Z830,(R u36 Z2028 36),Z3500,Z830⟩,⟨(R u21 Z1081 21),Z2372,Z3984,(R u21 Z1081 21)⟩,⟨(R u91 (R u76 Z1423 76) 91),(R u60 Z2665 60),(R Z4114 u107 107),(R u91 (R u76 Z1423 76) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1456 21),(R (R (R Z2698 u100 100) u115 115) u124 124),Z4119⟩,⟨Z389,(R u36 Z1774 36),(R (R (R u57 Z2929 57) u59 59) u185 185),Z389⟩,⟨(R u85 (R u65 Z862 65) 85),Z2045,Z3517,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1103 85),Z2387,Z3996,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1515 32),Z2776,Z4137⟩,⟨(R u14 Z476 14),(R u101 Z1890 101),Z3129,(R u14 Z476 14)⟩,⟨Z924,(R (R Z2141 u44 44) u170 170),Z3661,Z924⟩,⟨(R u85 Z1156 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4021,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1609 32),Z2823,Z4158⟩,⟨(R u76 (R Z616 u75 75) 76),(R u101 Z1932 101),Z3231,(R u76 (R Z616 u75 75) 76)⟩,⟨Z995,(R u37 Z2284 37),Z3817,Z995⟩,⟨Z1215,Z2583,Z4042,Z1215⟩⟩,⟨⟨(R u76 Z178 76),(R u36 Z1724 36),Z2904,(R u76 Z178 76)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1987 101),Z3328,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1057 21),Z2346,(R Z3908 u107 107),(R u21 Z1057 21)⟩,⟨(R (R Z1311 u28 28) u154 154),(R u60 Z2652 60),(R Z4090 u115 115),(R (R Z1311 u28 28) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1487 85),(R u37 (R u21 Z2719 21) 37),(R Z4124 u107 107)⟩,⟨Z404,(R u36 Z1819 36),(R u60 (R u57 Z2950 57) 60),Z404⟩,⟨Z896,Z2052,Z3524,Z896⟩,⟨(R u85 Z1108 85),Z2399,Z4001,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u14 Z1520 14),Z2792,Z4142⟩,⟨(R u76 Z488 76),(R u101 Z1895 101),(R (R Z3179 u64 64) u190 190),(R u76 Z488 76)⟩,⟨Z932,(R (R Z2167 u105 105) u122 122),Z3668,Z932⟩,⟨Z1182,Z2483,Z4026,Z1182⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2842,Z4163⟩,⟨(R (R Z669 u69 69) u78 78),Z1957,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2330,Z3824,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1224,(R (R Z2591 u113 113) u122 122),Z4046,Z1224⟩⟩,⟨⟨Z289,Z1729,Z2909,Z289⟩,⟨(R u32 (R u14 Z791 14) 32),(R u36 Z2016 36),Z3427,(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1068 85),Z2350,Z3913,(R u85 Z1068 85)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u60 Z2656 60),Z4094,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1504 32),Z2753,(R Z4128 u107 107)⟩,⟨(R u1 Z414 1),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2954 57),(R u1 Z414 1)⟩,⟨Z900,(R u57 Z2070 57),Z3560,Z900⟩,⟨(R u85 Z1112 85),(R u79 Z2417 79),Z4006,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1550 u78 78) u96 96),Z2797,(R Z4147 u127 127)⟩,⟨(R u76 Z500 76),(R u101 (R Z1904 u69 69) 101),(R (R Z3184 u64 64) u190 190),(R u76 Z500 76)⟩,⟨(R Z957 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3694,(R Z957 u27 27)⟩,⟨(R u32 Z1193 32),(R u57 Z2490 57),Z4030,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z139 u75 75),(R u37 (R u1 Z1666 1) 37),Z2863,(R Z139 u75 75)⟩,⟨(R u14 Z687 14),(R u37 Z1961 37),(R (R (R Z3315 u96 96) u124 124) u127 127),(R u14 Z687 14)⟩,⟨Z1033,(R u14 Z2336 14),Z3868,Z1033⟩,⟨(R Z1232 u96 96),(R (R Z2616 u59 59) u179 179),Z4082,(R Z1232 u96 96)⟩⟩,⟨⟨(R u79 Z335 79),Z1758,(R u57 Z2917 57),(R u79 Z335 79)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z2023 36),Z3491,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1077 21),Z2366,Z3981,(R u21 Z1077 21)⟩,⟨(R u123 (R u91 Z1374 91) 123),(R u60 Z2662 60),Z4100,(R u123 (R u91 Z1374 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1511 32),Z2767,Z4133⟩,⟨Z459,(R u37 Z1873 37),(R u57 Z3111 57),Z459⟩,⟨Z908,Z2117,Z3632,Z908⟩,⟨(R u21 Z1133 21),Z2444,Z4014,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1579 u15 15) u27 27),Z2812,(R Z4152 u115 115)⟩,⟨(R u76 (R Z612 u75 75) 76),(R u37 Z1908 37),(R (R Z3207 u122 122) u125 125),(R u76 (R Z612 u75 75) 76)⟩,⟨(R Z985 u115 115),(R u76 Z2262 76),Z3757,(R Z985 u115 115)⟩,⟨(R u32 Z1200 32),(R Z2562 u178 178),Z4037,(R u32 Z1200 32)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 (R u65 Z1692 65) 101),(R (R Z2884 u64 64) u184 184),(R u36 Z160 36)⟩,⟨(R (R u14 Z696 14) u142 142),(R u37 Z1972 37),Z3323,(R (R u14 Z696 14) u142 142)⟩,⟨Z1040,(R u14 Z2342 14),Z3901,Z1040⟩,⟨Z1288,Z2648,Z4086,Z1288⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1770 36),(R u57 Z2925 57),(R Z349 u69 69)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2029 36),Z3501,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1082 21),(R Z2379 u78 78),Z3989,(R u21 Z1082 21)⟩,⟨(R u91 (R u76 Z1428 76) 91),(R u60 (R u36 Z2667 36) 60),Z4115,(R u91 (R u76 Z1428 76) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1470 u157 157),Z2700,Z4120⟩,⟨Z400,Z1782,(R u60 (R u57 Z2947 57) 60),Z400⟩,⟨(R u85 (R u65 Z868 65) 85),Z2046,Z3519,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1104 85),Z2388,(R Z3997 u107 107),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 (R u14 Z1516 14) 32),Z2777,Z4139⟩,⟨(R u14 Z477 14),(R u101 Z1891 101),Z3158,(R u14 Z477 14)⟩,⟨Z927,(R (R Z2143 u44 44) u170 170),Z3663,Z927⟩,⟨(R u85 Z1157 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4023,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1614 32),Z2824,Z4159⟩,⟨(R u76 Z617 76),(R u101 Z1935 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u76 Z617 76)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z2287 37),Z3820,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1218,(R (R Z2588 u113 113) u122 122),(R Z4043 u115 115),Z1218⟩⟩,⟨⟨(R u76 Z181 76),(R u36 Z1726 36),Z2906,(R u76 Z181 76)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1988 101),Z3357,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u14 Z2347 14),Z3909,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1312 u28 28) u154 154),(R u36 Z2653 36),Z4091,(R (R Z1312 u28 28) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,(R u37 (R u21 Z2720 21) 37),(R Z4125 u107 107)⟩,⟨Z405,(R u36 Z1822 36),(R u57 Z2951 57),Z405⟩,⟨Z897,Z2053,Z3525,Z897⟩,⟨(R u85 Z1109 85),(R Z2404 u15 15),Z4002,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1533,Z2793,Z4143⟩,⟨(R u76 Z489 76),(R u101 Z1896 101),(R (R Z3180 u64 64) u190 190),(R u76 Z489 76)⟩,⟨Z936,(R (R Z2168 u105 105) u122 122),Z3670,Z936⟩,⟨(R u32 Z1187 32),Z2484,(R Z4027 u115 115),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2858 u115 115) u127 127),(R Z4164 u127 127)⟩,⟨(R u14 Z672 14),Z1958,Z3304,(R u14 Z672 14)⟩,⟨Z1016,Z2332,Z3825,Z1016⟩,⟨Z1227,(R (R Z2592 u113 113) u122 122),Z4048,Z1227⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1732,Z2911,(R (R Z298 u69 69) u78 78)⟩,⟨(R u32 (R u14 Z793 14) 32),(R u36 Z2017 36),Z3428,(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1073 85),Z2356,Z3914,(R u85 Z1073 85)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u60 Z2658 60),Z4095,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u14 Z1506 14),Z2764,(R Z4129 u107 107)⟩,⟨(R u1 Z417 1),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2955 57),(R u1 Z417 1)⟩,⟨Z901,(R u57 Z2074 57),Z3610,Z901⟩,⟨Z1129,(R (R Z2429 u107 107) u127 127),Z4007,Z1129⟩⟩,⟨⟨(R u65 Z66 65),Z1553,Z2802,(R Z4148 u115 115)⟩,⟨(R u76 Z501 76),Z1905,Z3200,(R u76 Z501 76)⟩,⟨(R Z962 u27 27),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3746,(R Z962 u27 27)⟩,⟨(R u32 Z1196 32),Z2511,Z4032,(R u32 Z1196 32)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z2869,Z141⟩,⟨(R u14 Z690 14),(R u37 Z1969 37),Z3319,(R u14 Z690 14)⟩,⟨Z1036,(R u14 Z2339 14),Z3871,Z1036⟩,⟨(R u57 Z1242 57),(R (R Z2618 u59 59) u179 179),(R Z4083 u107 107),(R u57 Z1242 57)⟩⟩,⟨⟨Z336,(R Z1760 u100 100),(R u57 Z2918 57),Z336⟩,⟨(R u79 Z812 79),(R u36 Z2024 36),Z3495,(R u79 Z812 79)⟩,⟨(R u21 Z1078 21),Z2367,Z3982,(R u21 Z1078 21)⟩,⟨(R u91 (R (R Z1388 u75 75) u89 89) 91),(R u36 Z2663 36),(R Z4101 u127 127),(R u91 (R (R Z1388 u75 75) u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u14 Z1512 14) 32),Z2768,(R Z4134 u115 115)⟩,⟨(R u14 Z465 14),(R u37 Z1878 37),(R u57 Z3112 57),(R u14 Z465 14)⟩,⟨Z920,Z2135,Z3635,Z920⟩,⟨(R u21 Z1140 21),Z2450,(R Z4016 u127 127),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u79 Z1591 79) 91),Z2813,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u76 (R Z613 u75 75) 76),(R u37 Z1910 37),(R (R Z3209 u122 122) u125 125),(R u76 (R Z613 u75 75) 76)⟩,⟨Z989,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3773,Z989⟩,⟨(R u32 Z1202 32),(R Z2563 u178 178),Z4039,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z162 u12 12),(R u101 (R u65 Z1698 65) 101),(R (R Z2885 u64 64) u184 184),(R Z162 u12 12)⟩,⟨(R (R u14 Z697 14) u142 142),(R u37 Z1974 37),Z3325,(R (R u14 Z697 14) u142 142)⟩,⟨Z1041,Z2343,Z3904,Z1041⟩,⟨Z1296,(R u60 Z2649 60),Z4087,Z1296⟩⟩,⟨⟨Z353,(R u36 Z1771 36),(R u57 Z2926 57),Z353⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2030 36),Z3503,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1083 21),Z2382,Z3990,(R u21 Z1083 21)⟩,⟨(R u76 Z1434 76),Z2686,Z4116,(R u76 Z1434 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),Z4122⟩,⟨Z401,Z1785,(R u60 (R u57 Z2948 57) 60),Z401⟩,⟨Z883,Z2047,Z3521,Z883⟩,⟨(R u85 Z1105 85),Z2390,(R Z3998 u107 107),(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1518,Z2778,(R Z4140 u127 127)⟩,⟨(R u14 Z478 14),(R u101 Z1892 101),Z3168,(R u14 Z478 14)⟩,⟨Z929,(R (R Z2164 u105 105) u122 122),Z3665,Z929⟩,⟨(R u85 Z1167 85),Z2463,(R Z4024 u107 107),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2829,(R Z4160 u127 127)⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1938 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z644 u5 5) u15 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2317 101),Z3822,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1220,(R (R Z2589 u113 113) u122 122),Z4044,Z1220⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1727 36),Z2907,(R u76 Z184 76)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z2000 101),Z3424,(R u79 (R Z776 u75 75) 79)⟩,⟨(R u85 Z1060 85),(R u14 Z2348 14),Z3910,(R u85 Z1060 85)⟩,⟨(R (R Z1314 u28 28) u154 154),Z2654,Z4092,(R (R Z1314 u28 28) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1501 32),(R u101 (R u85 Z2736 85) 101),(R (R Z4126 u107 107) u115 115)⟩,⟨Z406,(R u36 Z1825 36),(R u57 Z2952 57),Z406⟩,⟨Z898,Z2057,Z3550,Z898⟩,⟨(R u85 Z1110 85),(R Z2406 u15 15),(R Z4003 u115 115),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1544,Z2794,Z4144⟩,⟨Z495,(R u101 Z1898 101),(R (R Z3181 u64 64) u190 190),Z495⟩,⟨Z943,(R Z2169 u122 122),Z3689,Z943⟩,⟨Z1189,Z2485,Z4028,Z1189⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2859,(R Z4167 u127 127)⟩,⟨(R u14 Z683 14),(R u37 Z1959 37),(R (R (R Z3312 u96 96) u124 124) u127 127),(R u14 Z683 14)⟩,⟨Z1018,(R u14 Z2333 14),Z3854,Z1018⟩,⟨(R Z1229 u96 96),Z2613,(R Z4049 u127 127),(R Z1229 u96 96)⟩⟩,⟨⟨(R u79 Z331 79),Z1737,(R u57 Z2915 57),(R u79 Z331 79)⟩,⟨(R u32 Z797 32),(R u36 Z2018 36),Z3430,(R u32 Z797 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2358,Z3916,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2660,Z4096,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1507,Z2765,(R Z4131 u107 107)⟩,⟨(R u1 Z420 1),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2956 57),(R u1 Z420 1)⟩,⟨Z903,(R u57 Z2076 57),Z3612,Z903⟩,⟨(R u21 Z1130 21),Z2435,Z4008,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1557 32),Z2806,(R Z4149 u115 115)⟩,⟨(R Z510 u78 78),(R u37 Z1906 37),(R (R Z3205 u122 122) u125 125),(R Z510 u78 78)⟩,⟨(R u91 Z967 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3752,(R u91 Z967 91)⟩,⟨(R u32 Z1197 32),Z2541,(R Z4033 u127 127),(R u32 Z1197 32)⟩⟩,⟨⟨(R u36 Z151 36),(R u37 (R u1 Z1677 1) 37),(R (R Z2880 u64 64) u184 184),(R u36 Z151 36)⟩,⟨(R u14 Z691 14),(R u37 Z1970 37),Z3321,(R u14 Z691 14)⟩,⟨Z1037,Z2340,Z3899,Z1037⟩,⟨(R u57 Z1245 57),(R (R Z2619 u59 59) u179 179),(R Z4084 u107 107),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1761 u100 100),(R u57 Z2923 57),(R u79 Z344 79)⟩,⟨(R u76 Z821 76),Z2025,Z3496,(R u76 Z821 76)⟩,⟨(R u21 Z1080 21),Z2369,Z3983,(R u21 Z1080 21)⟩,⟨(R u91 Z1422 91),(R u60 (R u36 Z2664 36) 60),(R Z4102 u127 127),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1513 32),Z2770,Z4135⟩,⟨(R u14 Z466 14),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),(R u14 Z466 14)⟩,⟨Z922,(R (R Z2138 u44 44) u170 170),Z3639,Z922⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4017,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u79 Z1596 79) 91),Z2814,Z4154⟩,⟨(R u76 (R Z614 u75 75) 76),(R u37 Z1911 37),(R Z3210 u122 122),(R u76 (R Z614 u75 75) 76)⟩,⟨Z990,Z2276,Z3810,Z990⟩,⟨Z1205,(R Z2565 u178 178),(R Z4040 u107 107),Z1205⟩⟩,⟨⟨(R u76 Z172 76),Z1712,Z2902,(R u76 Z172 76)⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1983 u167 167),Z3326,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u21 Z1044 21),(R u14 Z2344 14),Z3905,(R u21 Z1044 21)⟩,⟨(R (R Z1309 u28 28) u154 154),(R u36 Z2650 36),Z4088,(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨Z372,(R u36 Z1772 36),(R u57 Z2927 57),Z372⟩,⟨(R u21 (R u1 Z847 1) 21),Z2031,Z3505,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1085 21),Z2383,Z3991,(R u21 Z1085 21)⟩,⟨Z1447,(R (R (R Z2694 u100 100) u115 115) u124 124),(R Z4117 u115 115),Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
