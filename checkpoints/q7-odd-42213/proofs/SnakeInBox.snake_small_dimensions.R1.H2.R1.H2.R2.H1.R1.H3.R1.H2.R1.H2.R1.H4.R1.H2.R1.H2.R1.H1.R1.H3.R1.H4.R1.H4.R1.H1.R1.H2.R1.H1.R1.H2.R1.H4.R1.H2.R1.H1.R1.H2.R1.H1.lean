import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 56630687899719) (lf 1062977070778040516)) (node (node (lf 11342585993) (lf 13423370312) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 7315529805) (lf 1957999)) (node (lf 14295408773) (lf 4228177943) (lf 14698569875) (lf 8255135803)) (node (lf 423372451980984334) (lf 516143) (lf 14832804045) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277372936) (lf 127007486173319) (lf 9076870068535266394278)) (node (node (lf 113809185431687) (lf 17047249022) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 5436465223) (lf 16040960233)) (node (lf 117657878806662) (lf 4501284810151336230938) (lf 51682885648454) (lf 69827243663423)) (node (lf 12953329809) (lf 106115691421873) (lf 8523604059) (lf 3178833))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 114912455614661) (lf 15638257893)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 12953460881) (lf 8781650092566125265038) (lf 958547)) (node (lf 1946378259) (lf 33538661785629) (lf 6376087635) (lf 3227907)) (node (lf 29139809902597) (lf 811075) (lf 53332690051153) (lf 3285391))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 876623) (lf 1941739)) (node (node (lf 29139004465157) (lf 15772467302) (lf 29139004465157) (lf 29139004465157)) (lf 522450545680990244) (lf 14027432081) (lf 1859795)) (node (lf 3394345040695296950284) (lf 12685058221) (lf 53332555767837) (lf 3309861)) (node (lf 125906229502117) (lf 125907840344261) (lf 123709823778976) (lf 116557896908816)))) (node (node (node (node (lf 548871) (lf 15771861020) (lf 548871) (lf 548871)) (lf 1035923583082487970) (lf 56630687883271) (lf 1062977070777794724)) (node (node (lf 7379454313395251101828) (lf 14362894422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 14027432133) (lf 13503516619794991923246)) (node (lf 117110136348821) (lf 4161060886) (lf 522468140014780484) (lf 2056379)) (node (lf 4362346513) (lf 140200686117039) (lf 8265136760400524181660) (lf 3293509))) (node (node (node (lf 4630585349) (lf 15302156388) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 113261375774854) (lf 125357748158536) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783081) (lf 7449731143) (lf 16040927409)) (node (lf 10805764233) (lf 12819325083) (lf 423386199232135190) (lf 69827176415294)) (node (lf 1335331) (lf 106115557171361) (lf 8523604047) (lf 3195229))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 114912455598217) (lf 15638257833)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 53331750395977) (lf 1007667)) (node (lf 120409073885339) (lf 106115557187741) (lf 14832853147) (lf 3326211)) (node (lf 55528894341157) (lf 1859779) (lf 436900847076114464) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 12885450816) (lf 40134926016521) (lf 40134926016521)) (lf 12684992653) (lf 1679555) (lf 1941613)) (node (lf 10182836931262867980292) (lf 101716973740197) (lf 8265082710607389065360) (lf 958565)) (node (lf 103914654638235) (lf 1564735) (lf 12839352759550854397980) (lf 3162411)) (node (lf 8412526037914533249156) (lf 125907571875973) (lf 15504023779) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 118211393167559) (lf 56631493189671)) (node (node (lf 112709673787525) (lf 15302418532) (lf 112709673787525) (lf 112709673787525)) (lf 12819226767) (lf 14832738501) (lf 16040911023)) (node (lf 188435) (lf 12416622761) (lf 121510330671253) (lf 16846266557)) (node (lf 53328528777233) (lf 35738221944865) (lf 6510338139) (lf 3293511))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123428) (lf 40136939708425) (lf 57731273498665)) (node (node (lf 114910844690577) (lf 139651399532616) (lf 114910844690577) (lf 114910844690577)) (lf 11879702673) (lf 16040730831) (lf 130857723298000)) (node (lf 12416458889) (lf 9224227824150620029082) (lf 999917328870719638) (lf 1148555360443678910)) (node (lf 811043) (lf 869299194305118368) (lf 140202833862871) (lf 3309923))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 12013723795) (lf 15033262176) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 14027448521) (lf 549502932790951986)) (node (lf 981886983818403986) (lf 12685107357) (lf 14698569883) (lf 3326217)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 123710025212113) (lf 3342715))) (node (node (node (lf 110510650499207) (lf 117660629778496) (lf 110510650499207) (lf 110510650499207)) (lf 3288719399) (lf 1794255) (lf 15906676941)) (node (lf 12147925139) (lf 101716973625493) (lf 5704933395) (lf 7852564533)) (node (lf 8117288054694580748428) (lf 532543) (lf 121510733455517) (lf 3309867)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 55531981545509) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 118210990497927) (lf 468430992672604198)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 14832738445) (lf 140203773452495)) (node (lf 712727) (lf 4228358203) (lf 990909030104334484) (lf 16779018428)) (node (lf 12953329821) (lf 292768064666468384) (lf 69825498701903) (lf 3244363))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 3837283095438648967176) (lf 7047258185)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 13893165199) (lf 130857454665904)) (node (lf 101165137297544) (lf 33539064504349) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 1859747) (lf 1597507) (lf 1008928926708973774) (lf 3309933))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 647245) (lf 893035)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 123709085556937) (lf 2023603)) (node (lf 33537319477269) (lf 106115557073053) (lf 53332555817045) (lf 3293461)) (node (lf 125905692598437) (lf 55531042021381) (lf 1013431976714698912) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 12885778496) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 1053962173398220994) (lf 15906480301)) (node (lf 10537312389) (lf 828761849185206420) (lf 14698586323) (lf 16577781975)) (node (lf 4228128791) (lf 8523358271) (lf 123709890928797) (lf 3244337)) (node (lf 6912598055) (lf 1630279) (lf 4280131069392286416932) (lf 13087506460))))) (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 47833655336967) (lf 1062977070778040484)) (node (node (lf 13490069641) (lf 14227767363) (lf 13490069641) (lf 13490069641)) (lf 4058562945784431820814) (lf 6241755205) (lf 69826438291535)) (node (lf 14295670933) (lf 4161159206) (lf 1744981) (lf 13946306040904549089338)) (node (lf 1318945) (lf 8523341871) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 468400752277356552) (lf 127008023044231) (lf 8781695141208057757862)) (node (node (lf 95667176464518) (lf 116561655005256) (lf 95667176464518) (lf 95667176464518)) (lf 35737416572945) (lf 6376005711) (lf 16040960209)) (node (lf 10805764245) (lf 12819341499) (lf 51682885648406) (lf 69826438225983)) (node (lf 15100813457) (lf 106115691421857) (lf 69825364418639) (lf 3211601))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 7084346957107568115856) (lf 1712209) (lf 958515)) (node (lf 3959660571) (lf 11658630518499585654812) (lf 8255168603) (lf 3252619)) (node (lf 55528894308389) (lf 1614019) (lf 53332690051105) (lf 3309935))) (node (node (node (lf 22541129293831) (lf 12080472116) (lf 22541129293831) (lf 22541129293831)) (lf 12684992677) (lf 745539) (lf 1958123)) (node (node (lf 46731190509573) (lf 139653412798566) (lf 46731190509573) (lf 46731190509573)) (lf 522450545680990228) (lf 15101206729) (lf 1859763)) (node (lf 3394471143134332092428) (lf 12685058205) (lf 53332555702301) (lf 3326245)) (node (lf 125906229436549) (lf 112713432342661) (lf 1859683) (lf 117657408552976)))) (node (node (node (node (lf 548883) (lf 139648446742556) (lf 548883) (lf 548883)) (lf 1035923583015338118) (lf 98530627489893313900199942) (lf 1892455)) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 14832771277) (lf 13503584176538449985582)) (node (lf 117110136283269) (lf 34088216215574) (lf 522468140014780436) (lf 17114816731)) (node (lf 6509830161) (lf 105565935583406) (lf 1826911) (lf 3342661))) (node (node (node (lf 2483200005) (lf 15436374118) (lf 2483200005) (lf 2483200005)) (lf 101716705222821) (lf 1646665) (lf 1908841)) (node (node (lf 44533509398543) (lf 126457259802696) (lf 44533509398543) (lf 44533509398543)) (lf 11879702697) (lf 7449862223) (lf 16040730801)) (node (lf 12416458903) (lf 16845889723) (lf 122609976631495) (lf 69826371108926)) (node (lf 303139) (lf 106115557105825) (lf 123710025195735) (lf 3277149))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 53331750363153) (lf 811091)) (node (lf 102265051635858) (lf 12953559227) (lf 14967070931) (lf 3350935)) (node (lf 55528357404677) (lf 1613893) (lf 53332622934048) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 13087801408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906349229) (lf 1794253) (lf 1639370194860933196)) (node (lf 10182981046450943836164) (lf 99517816152213) (lf 1728595) (lf 958549)) (node (lf 103914654638229) (lf 4362592315) (lf 123709890978005) (lf 3195179)) (node (lf 8412526040113556504708) (lf 125908377247941) (lf 8634112179769926238370) (lf 15771762704)))) (node (node (node (node (lf 1335429) (lf 12885426211) (lf 1335429) (lf 1335429)) (lf 57727112241189) (lf 127007486189767) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 15906480325) (lf 17114718415)) (node (lf 5838659603) (lf 12953526441) (lf 120960574963908) (lf 15906611389)) (node (lf 53330676293661) (lf 292768064666468384) (lf 53332690001999) (lf 3342663))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 57729796874311) (lf 7047274569)) (node (node (lf 6493974569610265067656) (lf 117661971955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 14027448463) (lf 130857723297968)) (node (lf 828750302433935496) (lf 1548349) (lf 1108007568553951382) (lf 1148555360443547838)) (node (lf 1351843) (lf 869299194305052832) (lf 140202833862863) (lf 3342691))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 1044945627757707400) (lf 15638012073)) (node (node (lf 12013756563) (lf 15772418144) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 15101206735) (lf 2056439)) (node (lf 119859250946194) (lf 106115557138605) (lf 16846119067) (lf 3293453)) (node (lf 88255274414894044026257412) (lf 46734143692805) (lf 123710025212065) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 123158187999296) (lf 11342520455) (lf 11342520455)) (lf 4228259887) (lf 1925327) (lf 15906676909)) (node (lf 14295408787) (lf 103915996881045) (lf 6107619411) (lf 7852433461)) (node (lf 8117414157133615939732) (lf 8523358271) (lf 14832853149) (lf 3326251)) (node (lf 2751782919) (lf 8412634141899923931268) (lf 4280131071041755430980) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 57727649128485) (lf 127007083520135) (lf 495453140528185382)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 15906480269) (lf 140203773452463)) (node (lf 5838659591) (lf 4094124083) (lf 120960574849172) (lf 137454792966332)) (node (lf 15100813469) (lf 35738289045536) (lf 6510338127) (lf 3260747))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 468414498119122952) (lf 7047258153)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 16040845519) (lf 129757943038128)) (node (lf 101165808402568) (lf 35738221977645) (lf 6376104027) (lf 3162371)) (node (lf 1351717) (lf 565315) (lf 1144037465621479630) (lf 3342701))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 630851) (lf 909419)) (node (node (lf 29139004465171) (lf 15772450916) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 14027432137) (lf 2056419)) (node (lf 51129505521685) (lf 12953559213) (lf 53332555816989) (lf 3326235)) (node (lf 99517145063557) (lf 97926090784102505085681668) (lf 123709958095008) (lf 105562780467216))) (node (node (node (lf 11342520453) (lf 15772155968) (lf 11342520453) (lf 11342520453)) (lf 3154436111) (lf 1679437) (lf 15906676941)) (node (lf 12147990677) (lf 846776247694688404) (lf 14295916691) (lf 2056315)) (node (lf 6375612439) (lf 516155) (lf 15101305037) (lf 3244349)) (node (lf 6912532487) (lf 47834058006599) (lf 4280131071041755185188) (lf 109961632350236))))) (node (node (node (node (node (lf 548869) (lf 126454307012636) (lf 548869) (lf 548869)) (lf 127005338427527) (lf 56629748359175) (lf 1044961022799544484)) (node (node (lf 110512261177481) (lf 14228676692) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 7315497029) (lf 69826438291503)) (node (lf 99516339626117) (lf 4161159190) (lf 51132995624981) (lf 2089211)) (node (lf 4362346525) (lf 1040447) (lf 14832803997) (lf 3227973))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 7896134315035445444742) (lf 9076843046387410583718)) (node (node (lf 113259362508934) (lf 117661166649416) (lf 113259362508934) (lf 113259362508934)) (lf 11215841098488869093392) (lf 7449747535) (lf 16040960177)) (node (lf 10134659209) (lf 12685107355) (lf 47834259308566) (lf 69827176546398)) (node (lf 15101075617) (lf 106115691323553) (lf 6376054863) (lf 3293521))) (node (node (node (lf 1543577607) (lf 123156577386536) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 128106595147913) (lf 128108608659625)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 53331750412361) (lf 1007715)) (node (lf 10404369013426366930962) (lf 11658617006051033448476) (lf 14967087323) (lf 3260675)) (node (lf 55528088969221) (lf 1630403) (lf 53332555735073) (lf 3342703))) (node (node (node (lf 40134925950983) (lf 15772057652) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 46732801187861) (lf 17046683755) (lf 46732801187861) (lf 46732801187861)) (lf 522446697188851732) (lf 14027399313) (lf 1728691)) (node (lf 88521223397525) (lf 12684992669) (lf 51132995575837) (lf 3211559)) (node (lf 6641602578041397330052) (lf 125908377215173) (lf 6913040483) (lf 123154966773776)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 98531217785703672605851654) (lf 61029942616135)) (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 15906513101) (lf 17114718439)) (node (lf 7822230220957683957892) (lf 106115288703145) (lf 522464291522641940) (lf 17114816699)) (node (lf 6510092321) (lf 139650796044462) (lf 53332690034775) (lf 3211591))) (node (node (node (lf 4630683653) (lf 1925155) (lf 4630683653) (lf 4630683653)) (lf 97318121808009) (lf 44535120453701) (lf 7047274597)) (node (node (lf 44533509398537) (lf 13422649416) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 14027448519) (lf 15906709713)) (node (lf 10805747849) (lf 12550824091) (lf 122609976533143) (lf 140203773386943)) (node (lf 319523) (lf 7121298999747529801888) (lf 140202833862875) (lf 3342685))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 1044949476249747652) (lf 15638241481)) (node (node (lf 12013707411) (lf 125359358771296) (lf 12013707411) (lf 12013707411)) (lf 483379) (lf 12396576851988690042896) (lf 811059)) (node (lf 119857237680274) (lf 103916399665309) (lf 16846151899) (lf 3178761)) (node (lf 55528894275589) (lf 46734412161093) (lf 53332622835744) (lf 3277179))) (node (node (node (lf 9740205138888510980100) (lf 109964048269376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488437388) (lf 1925325) (lf 1639370194860736556)) (node (lf 10182981059645083369476) (lf 103916265447589) (lf 5839167571) (lf 958517)) (node (lf 121508719763613) (lf 69823350956091) (lf 15101305051) (lf 3244331)) (node (lf 1368103) (lf 117111747289221) (lf 1876069) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 113812943986823) (lf 495453140528414790)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 13758931085) (lf 17114718383)) (node (lf 188423) (lf 105565532881064) (lf 120960574963860) (lf 16779149532)) (node (lf 53330676293649) (lf 35738289143856) (lf 69825498701911) (lf 3162443))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 8560118005452542083208) (lf 468418346611163204) (lf 7047274537)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 14966972615) (lf 1071986469257216176)) (node (lf 87970997764232) (lf 35738222026805) (lf 1108003719927611542) (lf 1148555359906676926)) (node (lf 1368227) (lf 869299194036617376) (lf 140202699612375) (lf 3178861))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1044949476249747592) (lf 1049465172316979368)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 123709085573265) (lf 2023651)) (node (lf 1286173) (lf 106115557138589) (lf 9224371956933029675162) (lf 3211535)) (node (lf 99517413531813) (lf 55530236715013) (lf 123709890896033) (lf 10939924496))) (node (node (node (lf 13490004103) (lf 125357211287616) (lf 13490004103) (lf 13490004103)) (lf 3288719375) (lf 1794243) (lf 1941709)) (node (lf 99516339626131) (lf 846777897163571364) (lf 5839151123) (lf 17114783975)) (node (lf 8117414155484147122316) (lf 4362592303) (lf 123709890928845) (lf 3178801)) (node (lf 6912548903) (lf 8412670170696942895236) (lf 4280131071041755430948) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 468400752277372964) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 1171471) (lf 1925315) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 8707854109071898083468) (lf 131407143362735)) (node (lf 14429642899) (lf 8254890043) (lf 1761367) (lf 15839494332)) (node (lf 106113677893777) (lf 35738154827808) (lf 8523620447) (lf 3293515))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 468418346611163144) (lf 57731139051561)) (node (node (lf 1204243) (lf 15772319828) (lf 1204243) (lf 1204243)) (lf 12953460905) (lf 14966972559) (lf 1007733)) (node (lf 101165808386184) (lf 35738221977629) (lf 6241869907) (lf 3187075)) (node (lf 29140078370853) (lf 581699) (lf 1144036915530088654) (lf 3211631))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 647235) (lf 876643)) (node (node (lf 46731190509587) (lf 139653278580836) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 15101206733) (lf 2056403)) (node (lf 51131384602653) (lf 12953559197) (lf 51133398294557) (lf 3178789)) (node (lf 125906229469349) (lf 97926681079912863791333380) (lf 1013431976714698912) (lf 9664225296))) (node (node (node (lf 13490004101) (lf 139650862661696) (lf 13490004101) (lf 13490004101)) (lf 7449468967) (lf 5436448837) (lf 15906676909)) (node (lf 14295474325) (lf 846777897163456660) (lf 14698602707) (lf 8523833435)) (node (lf 6375858209) (lf 8523341883) (lf 123709890863261) (lf 3277117)) (node (lf 88859811084653856798556166) (lf 56630151028807) (lf 128108474179749) (lf 116558702215196))))) (node (node (node (node (node (lf 155655) (lf 10469859356) (lf 155655) (lf 155655)) (lf 783718705347707014) (lf 56630687948871) (lf 1062975421309026468)) (node (node (lf 13490266249) (lf 14362001475) (lf 13490266249) (lf 13490266249)) (lf 12819243183) (lf 7315628109) (lf 69826438094895)) (node (lf 117108525670533) (lf 3355754518) (lf 51132995510293) (lf 2056411)) (node (lf 6509830173) (lf 140200686117051) (lf 14832738461) (lf 3260741))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 8486430125394151096454) (lf 9076870068535266164902)) (node (node (lf 113261375783055) (lf 123158724870216) (lf 113261375783055) (lf 113261375783055)) (lf 11215908654132681342992) (lf 6375989319) (lf 16040927441)) (node (lf 12416376981) (lf 16845873339) (lf 51682885550102) (lf 69827176546366)) (node (lf 1008911880453062800) (lf 106115557171377) (lf 8523604055) (lf 3178845))) (node (node (node (lf 2617319431) (lf 125355600674856) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 128107132035269) (lf 15638257865)) (node (node (lf 3025491222364862709779) (lf 14362173526) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 434227) (lf 53331750412305) (lf 1007699)) (node (lf 120407060603027) (lf 106115557187765) (lf 16846135515) (lf 3293443)) (node (lf 29140078338053) (lf 1728707) (lf 53332622934096) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 1695949) (lf 2056427)) (node (node (lf 46732801122309) (lf 17047576702) (lf 46732801122309) (lf 46732801122309)) (lf 522450545680875540) (lf 15101206673) (lf 1126035161941164210)) (node (lf 88521223397517) (lf 7084401006900703232156) (lf 12839366271999406604316) (lf 3309863)) (node (lf 8412490009117514285188) (lf 117111478853765) (lf 106993846205060452603936802) (lf 125353990062096)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 98531217821735768159698950) (lf 61029942616103)) (node (node (lf 86321394720901) (lf 15301640259) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 14027432077) (lf 16040911055)) (node (lf 1237015) (lf 12953526453) (lf 522468140014665748) (lf 16846119099)) (node (lf 35736342732817) (lf 1581121) (lf 69825498701915) (lf 3227975))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 57729259987013) (lf 57731273498697)) (node (node (lf 88520417992841) (lf 15772221512) (lf 88520417992841) (lf 88520417992841)) (lf 12953460911) (lf 14966989007) (lf 15906513073)) (node (lf 12416458901) (lf 16845856923) (lf 1108007568553951430) (lf 1148555360443678942)) (node (lf 417827) (lf 869299194305118384) (lf 123710025162959) (lf 3318163))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 936859236700815496) (lf 15638241449)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 123709085573321) (lf 679987)) (node (lf 119859250954395) (lf 12685107381) (lf 14967070875) (lf 3211529)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 53332488618016) (lf 3309947))) (node (node (node (lf 9731907719) (lf 116561118134336) (lf 9731907719) (lf 9731907719)) (lf 1433647) (lf 1695939) (lf 1941733)) (node (lf 10537312403) (lf 103916265447573) (lf 6107603027) (lf 7852564565)) (node (lf 6936696433977169445004) (lf 4362592303) (lf 14832853205) (lf 3260715)) (node (lf 3154452519) (lf 125908377182341) (lf 59930162520101) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 57727649128487) (lf 127008023060679) (lf 495453140528414758)) (node (node (lf 112710479093893) (lf 876611) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 15906611405) (lf 16040714415)) (node (lf 5838659591) (lf 1531963) (lf 117112082825364) (lf 16779149500)) (node (lf 10805813393) (lf 35738289143840) (lf 6510338135) (lf 3195211))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123400) (lf 360328107062231048) (lf 57731273269289)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460909) (lf 16040714439) (lf 130857723101360)) (node (lf 101165808402580) (lf 35738222026781) (lf 1108007568553853078) (lf 1148553160883421374)) (node (lf 1466531) (lf 869298094524989600) (lf 140202699579599) (lf 3244397))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 4094009381) (lf 1044949476249731208) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837768498751226002) (lf 14027448465) (lf 2023635)) (node (lf 51131384569883) (lf 12953559221) (lf 1810525) (lf 3178773)) (node (lf 95119098552453) (lf 55531042086981) (lf 123709958095056) (lf 92368640737296))) (node (node (node (lf 110512261111943) (lf 126456722931776) (lf 110512261111943) (lf 110512261111943)) (lf 7449485359) (lf 1925339) (lf 1941677)) (node (lf 117110136283283) (lf 846777897163571348) (lf 14430150867) (lf 17114783959)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 15101305045) (lf 3211569)) (node (lf 56627600613383) (lf 8412670172895966150788) (lf 4280113054993776934948) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 13423108168) (lf 1597587) (lf 1597587)) (lf 468396903785332744) (lf 118211393151111) (lf 9076870068535266394310)) (node (node (lf 9961593105863934074886) (lf 17046683715) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605737) (lf 1695823) (lf 9372022478413690945710)) (node (lf 14429642887) (lf 8254906427) (lf 52232641372183) (lf 2089087)) (node (lf 123705863938193) (lf 106115691421881) (lf 6376087639) (lf 3342667))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 468418346611146760) (lf 7047028777)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 16040714383) (lf 958563)) (node (lf 1269787) (lf 35738221912093) (lf 8255152219) (lf 3195139)) (node (lf 55528357437477) (lf 680003) (lf 1843297) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 745551) (lf 1007723)) (node (node (lf 46732801122323) (lf 15435915366) (lf 46732801122323) (lf 46732801122323)) (lf 270245118056103956) (lf 123709085556881) (lf 2056371)) (node (lf 51131384569877) (lf 103915996946589) (lf 53332555767885) (lf 3227941)) (node (lf 125905424130181) (lf 117111747322053) (lf 123709957996704) (lf 13087408144))) (node (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 6241787981) (lf 15906480301)) (node (lf 12147925125) (lf 3422871575) (lf 14430134419) (lf 8523833403)) (node (lf 423372451980984342) (lf 8523341883) (lf 15101304989) (lf 3326269)) (node (lf 96218610196615) (lf 43435608825863) (lf 130307497435301) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe5a381c65f0e05 0x23ae0c288e986e2 0x1482476c4010a41 0x148a477c4070b26) (w 0xe2412648f189da 0x1b1c3944387870e 0x1146325845091e7 0xbda24ac4950131)) (q (w 0x23de1aa88f5861e 0x23e637b85b70a5d 0x23ee30c86cd060d 0xc0a47ec4010a4d) (w 0x74411d838303de 0x1cf43a1875d0eda 0x23fe006873b0e82 0x11e404d80a10169))) (q (q (w 0x1b5c36e872e9203 0x19bc01f83f29207 0x1c1c38a85130a2a 0x32c0a5490589f2) (w 0xc940a9416582ca 0xc12483c17102ee 0x242e39489098d92 0x1452486c6cf0a45)) (q (w 0x244638a890f8dba 0x464489c2c70609 0x245e3828714922b 0x14ca48cc4ed0a15) (w 0x464292491b8dee 0x14c436b8536923b 0x14de2d784110a63 0x247e08583e70a2d)))) (q (q (q (w 0x22da490c66f10bd 0x1b4c38a49238cde 0xc441878838924b 0x24a62f28614924f) (w 0x1452495c7050e31 0x19bc48b492d8206 0x21f4498c875125f 0x213c49788469267)) (q (w 0x24de3e58796926b 0x24aa49cc4e30bad 0x106402f493b86ae 0x24fe36585f6927b) (w 0x18024a0c66f0c01 0x105c29a49438ca2 0x251e16382e4928b 0x143a4a4c6c70e49))) (q (q (w 0x252e2b0850f8dd6 0x1c5a4a6c3df0a25 0x1064298494f8e0a 0x254e1b9872892a3) (w 0x1ff24aac62d1199 0xbda4abc7f30206 0xacc12649598db2 0x1fd418987f092b7)) (q (w 0x22f41c388be92bb 0x1bb44a3495f9042 0x9fc13d8302928f 0x9fe1ef851a84f7) (w 0x17824b0c2bd076d 0xda41cd496389c6 0x259e334871a92cb 0xb7e17386c305bd))))) (q (q (q (q (w 0xb9e451810310ad 0x1c5a361c66f0e39 0xc4c41b49698dbe 0x22fa4b5c92710a2) (w 0x1ca24b6c8670206 0x1ebc3ce496f8df6 0x25c611d84650ee2 0xbda4b9c6950499)) (q (w 0x25de07b897585a6 0x824bcc2bd075d 0x1a54359497b8832 0x1c624bfc66f12fb) (w 0x1d2c3b9498186ae 0x13dc28a47738476 0x261602e82349307 0xeba4c3c4ed0a19))) (q (q (w 0x26261ab81d5070e 0x1c624c5c6cd0bed 0x1c24126498d86c6 0x3ec07e8858931f) (w 0x161428a495792ae 0x114c24484549323 0x265612e824c9327 0x161c4cbc6750e39)) (q (w 0x266e1b9839a9333 0x267642e81a510a1 0x21ba4bdc3c512f5 0x21c24cfc8b5034a) (w 0x8e24d0c8c1034a 0x26960ee89a3857a 0x21ca4d3c5e50bed 0x8d24d4c19b0332)))) (q (q (q (w 0x1c724d5c1b3036a 0x1bac4c349ad8cd2 0x25462d58950930f 0x1ca24d7c19b0269) (w 0x19bc35849b18dfa 0x26d631689a69367 0x1c624dbc7070aa9 0x15ec2eb49b98af6)) (q (w 0x26f6367850c9377 0x8da3b8c7710475 0x26324dfc64b0406 0x124423c49c18afe) (w 0x177c2f084b50a8a 0x14040a385549387 0x19dc15a86ba938b 0x27264798522938f))) (q (q (w 0x272e0cc80fb0279 0x194c4e6c2bd046d 0x6641ae83b6939f 0x107420988a493a3) (w 0x9fe2c1827e93a7 0xe722c1c0830269 0xfbc28b49d58306 0x27661b8839493af)) (q (w 0xeb24edc3730605 0x4e24eec28b050a 0x4f24efc10f01b2 0xf9430249e181f2) (w 0x1c3e38786e693c7 0x1ef24f2c6cf05c5 0x24de3448465126e 0x276c4f3c6c912a5)))))) (q (q (q (q (q (w 0x6344cd49e98b2a 0x27b6382872e93d7 0x1db44f7c7c70e81 0xd8412649f1801a) (w 0x27bc3cc49f3869e 0xb824f7c465001a 0x1f1c3cc49f5858e 0x27e62ca852093ef)) (q (w 0xbda4fdc67b0c01 0xb1c18149fd8666 0xd441b2824c93ff 0x28062ce85cc86cb) (w 0x17ca3a4c74b0e91 0x280e284874b8d96 0x281628483cb0c01 0x8724bac0f512e9))) (q (q (w 0xdcc4ff4a078386 0x282e38386e69413 0x1584506c0e50a15 0xe143944a0f8de6) (w 0x70c31e85f69423 0x21d41e8886c9427 0x285e19983b2942b 0x286635c82610d61)) (q (w 0x8a61428229040d 0xe7250dc70d0499 0x287e35c8a1d8532 0x173a510c3d10a11) (w 0x1d040064a238986 0xa141d747418e86 0x1b3c28547438516 0x13f43874a2585ca)))) (q (q (q (w 0x215c1e8885e944f 0x28ae3b987c49453 0x932516c0d90a1d 0x27c411d4a2f8402) (w 0x28c626585ce93e3 0xc0a3b6c76d0475 0x1e642324a338d9a 0x28d61a3824c8f33)) (q (w 0xd7e1af834d0499 0x28de37989bd05c9 0xb5a51cc26305ed 0x23c0bb42d781a6) (w 0x28f633e86029477 0x142251fc6c90e51 0x1cec0064a418abe 0x1584285473b8e7a))) (q (q (w 0x290e2b085ca8e7b 0x172a50dc6671435 0xdc41844a458b16 0x29263828730948f) (w 0x28aa114c1b50451 0x1ca4140868906da 0xb1c1834a2b8e4a 0x29361f786049497)) (q (w 0x213a527c6cf0a49 0x2462528c8430b2a 0x294e07286f30ac2 0xb8a52ac0810171) (w 0xdc44ff4a5781ca 0x296e0c385ca94b3 0x4f252ec4f70a65 0xa8c1ce4a5f810e))))) (q (q (q (q (w 0x28d61a98a3494c3 0x176252ac2bf14a9 0x13dc28b4a63895a 0x299e0c1839694cb) (w 0x17d2534c5a712a5 0x29b61728a6b8d9a 0x29be35c848d0d65 0x1c5c36f825d05e9)) (q (w 0x138c2274a7184c2 0x29d634d824c94e7 0x14ba53bc5af0a5d 0x143253cc4fd0b56) (w 0x29ee37783d1127e 0x29f61db825d05f9 0xd261a483590499 0x143253fc3cb0c0d))) (q (q (w 0x179430b4a818dde 0xb440f382f49507 0x1a144b84a85847e 0x1b2c30c4a878d06) (w 0x2a2e2f486209513 0x4ea546c54902a1 0xabc1da4a8f80a6 0x15ec26c85e09523)) (q (w 0x2a5621685089527 0x177a54bc6690e2d 0x16bc2ef4a9989a6 0x1f44f04a9b89a6) (w 0x2a7e1fc8628953b 0x2a8609d8033026d 0xbf2551c5570a35 0xa141da4aa581f6)))) (q (q (q (w 0x2aa636f82f6954f 0x14342ab80d90e32 0x100430c4aab8a12 0x2a242924aad8bca) (w 0x2ac61e585f6955f 0x2ace019803505f9 0x2a262008a890a41 0x2ad631f86351155)) (q (w 0x2ade1458059040d 0x149255cc66f0e2d 0xa1c4ca4abb8802 0x2af602a8624932b) (w 0xbdc17e82d11329 0x40c28b4995876e 0x2b0636d8730957f 0xbd2561c6f50c52))) (q (q (w 0xf2c21f4ac58dc6 0x2b2637182f8958f 0x2afa565c6f90c51 0x12342f04acd89ee) (w 0x1d263a4800c959f 0x14c2568c6f50c41 0xa4c35b4ad38b56 0x189256ac2af076a)) (q (w 0x2b5e2f486410df2 0x1ae256cc069087d 0xfe42904adb89a6 0x2b7e20d845495bb) (w 0x246a51cca3905f1 0x3c0904ae18b62 0x179430c4ae38022 0x2b9e37d871a95cb))))))) (q (q (q (q (q (q (w 0x1cc2574c2670e39 0xf940f34aeb9436 0x1152576c2f90a2e 0x1452577c4e30c8e) (w 0x162c2ed4af18aee 0xd6c1a5824c95e7 0x2bde2f4861e95eb 0x145a57cc6810c51)) (q (w 0x106c5774afb806e 0x14941fc844e95fb 0x1ccc34a8a1a95ff 0x27dc3c24b018e6e) (w 0xeda3c2c3dd08ca 0x181a4fbc353056e 0x2c1638a8b038db6 0x265436f86610e2d))) (q (q (w 0x26561ab83b105ee 0x1cd639a86d30e6d 0x79a39bc2d30241 0x1252132c03904ca) (w 0x6d455b44958076 0x9960d98264956f 0x1a7a104c1b50411 0xf14214469f8cc6)) (q (w 0x109e1e284268853 0x10922f5c3c90bd5 0xf0c1fb4425878a 0xfc61e183f087ef) (w 0xfd21f9c3c307e5 0x6d410343f58786 0x82e0da820a840f 0x7920f3c1b303cd)))) (q (q (q (w 0x6cc0f441e58366 0x7ae0d981ea83d3 0x23da16bc32d05ad 0x1964335432d81f6) (w 0x19b632c866c8cd7 0xf720fec1ad03f9 0xef420543dd8776 0x103e1de840e8817)) (q (w 0x73a206c3bd0819 0x196c34541cf8356 0xf6e1dd83da8d17 0x179a344c65b0d11) (w 0x6ac0e845e78cba 0x74e0d581d283a3 0x26fa47bc30f1395 0x18bc55649bf80ee))) (q (q (w 0x284e3788a129397 0x29c2523c119148d 0xf0c4e14a7186c2 0x2a161248a849387) (w 0x2a1a482c4751209 0x6cc4c44a878cb6 0x240600d89009313 0x3247fc1ab11fd)) (q (w 0x1cfc00647478e8e 0x363a2800c8e7f 0x8ea3a2c7690475 0x1dbc11d47698ed6) (w 0x1dae3ca84648477 0x11923b7c79708c9 0x1e7423247958f36 0x11963cf84648f2f))))) (q (q (q (q (w 0x179a3cdc7b30bcd 0x1f3438145e78f62 0x1e7e3e887028f3b 0x1d12381c7cf0e05) (w 0x1f243b547458f92 0x1ea63e587a88ed7 0x1da239fc7cb0e7d 0x1f2c3b747698f96)) (q (w 0x1d7e3e3875e8edf 0x1e1a3c7c7c70f1d 0x1f0400647878f82 0x8ee3e0823a801b) (w 0x1d4a3cac7c10f29 0x1ebc3ac47538f5e 0x1e263d787888eb3 0x1e923c8c7af0f21))) (q (q (w 0x1ebc3a347a58f5e 0x1e5e3d787968e8f 0x1d6a3b1c7810ec5 0x1e043a8475b8f02) (w 0x1dfe3c0877e8ea3 0x823c0c89d0041 0xf1c010446f88de 0xf0e1e18020878f)) (q (w 0x823d7c8190041 0xee401047b19136 0xf161e280208773 0x821e4c3c90041) (w 0x11d4010446988d2 0x1ece41e802088eb 0x823e0c8910041 0x221401047c79102)))) (q (q (q (w 0x1f2e43580208f93 0x823e6c8a10041 0x225401047cf9112 0x206644680208fa3) (w 0x8241ec8550041 0x1fe401047df8fbe 0x7e00f84788043 0x11e23fcc81d08f1)) (q (w 0x6c23c4015802a 0x11e641887f88037 0x17aa3c0c8310f01 0x6dc16b45eb8372) (w 0x1ebe0d487ae85af 0xee23d8c82f0f61 0x6e41e443b99036 0x1e6e0d8879a8793))) (q (q (w 0x1eca0d8c1b10bcd 0x20a43e045e7901a 0x1f0640f87c68f67 0x1f2a3e3c8210f91) (w 0x20d43e647c9902a 0x1f3641287ce8f97 0x20623e7c82b0fa1 0x204441e47d1904e)) (q (w 0x1f563ea87de8ff3 0x2412010c7ef0041 0x63450047df88d6 0x207618689889033) (w 0xb9241ec00f1201 0x70c53648558d9a 0x6c00a83c690d7 0x13ec48186931103)))))) (q (q (q (q (q (w 0x22261b88914910b 0xb82446c1c30bf5 0x22560e188919316 0x19d444285b31101) (w 0x244427d84f90cc2 0x2bf2440c5770a2a 0xf9c1e3488580ea 0x15dc28a851b09f6)) (q (w 0x18fc31d88a89137 0xb2c16489f0913b 0xb7c17181c11143 0x19341f284569203) (w 0x22563788894920b 0x193427183e908ad 0x262e08c83049313 0xad41b34a6d86e2))) (q (q (w 0x1c7438a86bb0e12 0x1ac2556c64f0cde 0x6a57ec67109ba 0x1c62583c5ad0b66) (w 0xe1448a4b0984d6 0x2c3616382e29617 0x179a587c379072d 0x1152588c0f30202)) (q (w 0x2c562718b138ca6 0x22da58bc33d161d 0x25c258cc6eb0dd2 0x17dc32c8255090a) (w 0x10044304b1b8bea 0x1a343594b1d90ae 0xe2a590c649163f 0x1c144f687330526)))) (q (q (q (w 0x23741e888b09647 0x2c9e0ed82f8964b 0x2ca6458863911b9 0x2cae45b86391145) (w 0x16cc596c4d30bad 0x2cc627d83c2965f 0x2cce37486ed10bd 0x2cd642b863910bd)) (q (w 0x169c59bc11911e1 0x2cee19e88ea9673 0x2cf60e186f105c1 0xc1259fc3cb0a31) (w 0xa440594b41858a 0xf417a4b43850e 0x2a1654282d1168b 0xec45388287049a))) (q (q (w 0x5da5a3c995076e 0x27ba5a4c2fd04ca 0x17da4f7c4f109de 0x1b2c17e8b4b8376) (w 0x1bbc287850901b2 0x2d3e4de82e2969b 0x1c7438c8261131d 0x263e382873284c3)) (q (w 0x79a5a3c357168d 0xbd417b803d04ce 0x1c7438c86df16a3 0xb4454282f696a7) (w 0x2d562ce85ca950b 0x26c25abc3850609 0x1b7429a49b18b1e 0x2d6e0fa8a8296b3))))) (q (q (q (q (w 0x18a25aec5910b95 0xb3c1824b5f882e 0x2d8e06c850c96c3 0x14225aec55916b9) (w 0x163c2e54b658ab2 0x263a5b4c55916cf 0x155c4d64b6b8dee 0x2dbe030822296db)) (q (w 0x1df25b8c7090e31 0x2d9a1a2c3450476 0xdc41cd4b678ab6 0x2dd619f839c96e7) (w 0x17945bbc1f50c31 0xe142ce872a96f3 0x3dc08583b896f7 0x162c087890a96fb))) (q (q (w 0x14525bfc52f0a6a 0x23e25c0c5850212 0x16044a64b838822 0x6c00f87c8970b) (w 0x1b241814b87802a 0x2e2e08785329713 0x1f2a5c6c1f3060d 0x2e3e47380150036)) (q (w 0x1c6c5c8c5570a15 0xdfe1bf87289727 0x17ea5cac6ff0b3a 0x166c2e64b978dd2) (w 0x2e6e06c85149733 0xe6a5cec2cd0da1 0x1bdc39c4b9f86ea 0x9cc13b87269743)))) (q (q (q (w 0xefc1dd85089747 0x9cc13b872a974b 0x1c9c34086b6974f 0x1e8c5ae876e9753) (w 0x1ed433647a3899a 0x9545d5c6590ed6 0x9c45c48ba2975b 0x1d143ba4b8984e6)) (q (w 0x1e82153c2a70eeb 0x14ba3d0c4cd0ed6 0x19b25d1c6f9082e 0x1d243c54baf84aa) (w 0xf6e1dd802d07b6 0x17d23c5c68d13d9 0x132c4364bb18cba 0x198c14789f29767))) (q (q (w 0x1b3430c4bb5836a 0x9cc1388308976f 0x2eee13983029773 0x2a0a5dec04d0c31) (w 0x17d25dfc27704e2 0x2f0e3748bc18bca 0x142c28783d713dd 0x12ac30a4bc5974a)) (q (w 0x2ef25e4c4a7178f 0x1d043bc4bbd8096 0x2f362408bae9797 0x17ca5e7c68d0d71) (w 0x27cc17d4bd18bca 0x2f561ab894e97a7 0x2f5e24184870bf5 0x2f6617d86df0e31)))))))) (q (q (q (q (q (q (q (w 0x1eea5edc4871759 0x2ebe32c8baf0ee6 0x2f7632f865b0e49 0x1ca25efc6c50e49) (w 0x2f8e1b68be18dfe 0x2f9643c893b11c9 0x1cd25f3c4870be5 0x105c30f4be98d1a)) (q (w 0x2fb6346864717d7 0xe5a5f7c5e51779 0x12943924bf18666 0x2ec25f9c5990b9a) (w 0x1041e14bb18cb2 0x2fde265843e97eb 0x1eca5fcc02b043d 0x2fee00a801f0036))) (q (q (w 0x189a5fec4f71289 0x54a5ffc6f70d1a 0x9940f381750022 0x2fd60d98bf482eb) (w 0x2e1a600c58b0a61 0x6ec2fd4b8790f6 0x30162c887989807 0x280a603c59d117d)) (q (w 0x3002604c47d0902 0xb043f64c0187f2 0x196432e85f29817 0x303e37f8726981b) (w 0x253a608c69313d9 0x30561b08c138cee 0x2d5260bc01f0789 0x1e3c3cc4c198aae)))) (q (q (q (w 0xa6c14f87709837 0x307e1bb839a983b 0x7c00a801b0f99 0x1b8430f4c219192) (w 0x191c20b868d0a72 0x2adc36d87389847 0x1a345ff8c230c3e 0x2bb255bc4170df2)) (q (w 0x247c16980f71472 0x2ffe27b853895db 0x1c6a611cbe312e1 0x279c1824c258e12) (w 0x309e1c38b0093cf 0xadc157838715d5 0x30a60fa821e95d7 0x2ada615c7c30d11))) (q (q (w 0x240c2974ab78c8e 0x2d6c2548618985b 0x30be0fa85e50c62 0x30c6323868d14dd) (w 0x2e8a619c68d15d6 0x5c0544c3589ee 0x30e620b8454986f 0x12441f94c3b8c8e)) (q (w 0x3dc61ec5150a2e 0x1c2438b4c3f8022 0x310e34886269883 0x9344f986770e2d) (w 0x311e1e5843a988b 0xfca624c01b17e9 0x145c2488c4b802a 0x163c3cb4c4d8a2a))))) (q (q (q (q (w 0x274c313458f8b32 0x13bc5b249d38d1e 0x239c00f8b8e96cb 0x313e340872a971f) (w 0x1ce2628c5570b95 0xabc1264c53896e 0x132c2e64c55856e 0x199c39788e698af)) (q (w 0x6dc0d982f498b3 0x31663318c5898b7 0xe1a62ec4cb0fc1 0x1b7c17c4c5f982a) (w 0x318e62a83ae98c3 0x319629c86e10c49 0x305a633c4230a69 0x17ca60bc4110832))) (q (q (w 0x13dc48f4c6988fa 0x31b61f1845698d7 0x31be4c983f708a5 0xf140db8a0b08f1) (w 0xdcc4f34c718792 0x187c147820693cf 0x139422a4c738c4a 0x19942f5407180e2)) (q (w 0x115401b844c8bd7 0x31de1fb844c98eb 0x8725a2cb4505ed 0x43c1844c7983ea) (w 0xccc54b4c7b8a62 0x31f627f83c6952f 0x245a63fc6950e61 0xbea640c6750b02)))) (q (q (q (w 0x144417d4c838dca 0x318e5428c62990b 0x1b4c36c8b510e2d 0x10d425385cc96a3) (w 0xa745cf4c87898a 0xdc45dc839a853b 0x6b40d78306973f 0x2efe5df839a9773)) (q (w 0x220a5e3c3fd178d 0xfe42974c89974a 0x323624983f29917 0x17325ccc4c51731) (w 0x13c2054bc99792 0x1dd63ba82a4991f 0x32461b781f90605 0x1852649c1fb060d))) (q (q (w 0x2f2464ac4a50942 0x2efe1ba8bbe9793 0xef41dd843510fd 0x32662da852e992f) (w 0x2fb264dc259039d 0x12dc2134bed8dee 0x172a30ec61d193b 0xc404d4c9f8b2e)) (q (w 0x290a018c0b70172 0x3ec17b40b78326 0x328e26785de9943 0x329603e80ff0279) (w 0xd4e1c3835314f9 0x1c6253ec58b0e51 0x15dc28d45d38ba6 0x32a63378714994f)))))) (q (q (q (q (q (w 0x4ec08680170111 0x254a655caa1026e 0x1a345754cad8b16 0xf4421d4caf8dea) (w 0x16bc02a84269963 0x2af2659c5330a6a 0x19c435d4abd80a6 0x2be657c872a996b)) (q (w 0x179465bc6690be5 0xebc352894e9973 0x1a96524869515ea 0xf1a65dc0790279) (w 0x12d42134cbd80ea 0x162c5214cbf8a66 0x27dc1c383b09983 0x33162cb88f09987))) (q (q (w 0x331e41f86331091 0x4f2664c59d1485 0xf72665c13700a2 0x79a3c1c73b0f06) (w 0xd743f84a399472 0x6342cb85cc999b 0x28863778a20999f 0x14d2668c5e90c05)) (q (w 0x3d42f34cd389ee 0x42c07b85e681eb 0x1a9662f86a499ab 0x24aa66bc4c30d6d) (w 0x2eaa66cc35d0b0a 0x33762fb8cdb84b2 0x144a66fc75f0f31 0xf442fb4ce189ee)))) (q (q (q (w 0x33961f2851299c7 0x1aea673c5770e39 0xf442874ce989c6 0x3d608280f499d7) (w 0x142a082c4e30bbd 0xc0a2a0c53b0a82 0x2582676c1ad035e 0xfc28a4cef861a)) (q (w 0xb4c5fa4cf18a26 0x14a2679c2fd05ee 0x32c1dc45298b4e 0x33de16386d099eb) (w 0x172a67cc3c1077e 0x165405b4cfb8326 0x33fe34a873499fb 0x1bb41638b9b05c5))) (q (q (w 0x33d60808cf49a03 0x1fdc5078d011105 0x1c641df833306ba 0x34062a485510aa6) (w 0x154c680898110a5 0x165c52d4d018a92 0x20ec4d2888e9a07 0x18ac31f863900c2)) (q (w 0xeec1de8435086e 0x15242a785da886f 0x2696680888b034a 0x340608383e70a35) (w 0x1bb4171833d0fed 0xee44298107058e 0x41e06c80cb16fa 0xdac128823b0f39))))) (q (q (q (q (w 0xb841ce836f06e6 0x205c19e8193072e 0x2df61638463112e 0x223c37486390be5) (w 0xf041dd86690cde 0x41e08385149a0b 0x1fc10082ab0465 0x51c0a483b9049a)) (q (w 0x6ec3fb88931076 0x21fc315862d0c76 0x34142f985f90ac2 0x19bc33b888f1912) (w 0x220c37587150cd2 0xeec44c881b020e 0x15242a885530782 0x52619988e8820f))) (q (q (w 0x341e2a485530e32 0x24761df83bd1239 0x1f74684c4e70bb9 0x153c68381830312) (w 0x21a4083888b0a92 0xdc44894107934a 0x247444349a5821e 0x342e209861e9a0f)) (q (w 0x582686c63b0bed 0x1d4c3ac808d01da 0x225c40b8c1d0546 0x2e22d800b000a) (w 0xbdc16882d302a1 0x214c005883b0622 0x16143fb833d066e 0xccc129892b0aae)))) (q (q (q (w 0x140c09f83970736 0x77417e400b99ea 0x1a34397408d8622 0xef44fc40ed8dea) (w 0xcdc3fb4161877e 0x2d405c876902ce 0x1f7404f80810eaa 0x11742e684c30156)) (q (w 0xa640048897102e 0x9d404e839704a6 0xdc41cd813f0302 0x15a42e540ab831a) (w 0xb3419b86d10dd6 0x1d543d48769063a 0x2ac41d82a3013e 0xe6c0c0825304ea))) (q (q (w 0x205c1df845d072e 0x116c1e08009112e 0x6341b8813f08c6 0x1bac0058882813f) (w 0x6341b8800a8157 0x24aa005c8691116 0x2c64481678aae 0x227c05583970666)) (q (w 0xdc40c6809f0b3a 0x2e72005c8691116 0x2ae1e083bf063a 0x1452005c1070015) (w 0x1c5213ac4f719ea 0x117643f86d31a0a 0x241a231c5af14c5 0xee40a68015012e))))))) (q (q (q (q (q (q (w 0x17a444740979132 0x10ec37d86390dce 0x4d42c580610e52 0x25c06780d30a66) (w 0xef45bf8463084e 0x25a3a9c87f0776 0x2b8429780cf08c6 0x1d4c44f47558b62)) (q (w 0x1d4e22e83710eaa 0xcbc06785d30a65 0x66c0a7814d064a 0x5322e9c45d0ea6) (w 0x134c2ec47538336 0x1d4c04b85af0eab 0xefc5b185d309fe 0x9d444186eb0776))) (q (q (w 0x16bc26785d884eb 0x53407c80968ba7 0x2faa2e9c5d30772 0x6244cd45d98df2) (w 0x20ec3ee82a30eb3 0x4d444f80870106 0x32c06a80cf15c2 0x7a2e9c2750ba6)) (q (w 0x33c1928537132e 0x174c0cd8753029e 0x14a213ac89904ea 0x14a608c83bf077a) (w 0x174e21d863f1075 0xeec1de806100f6 0x2c13a8d068f53 0x1cd213ac10710d2)))) (q (q (q (w 0x298e34989078b66 0x2e7600f80150771 0xcf41714d0f89a6 0xb1c689c0e51a23) (w 0x2e9268bc6eb1a2b 0x346e3758d198aae 0x15dc4414d1d9106 0x9d468ccd191a3f)) (q (w 0x1bac68f4d218016 0x2c13a8d211a3f 0x18404085d28017 0x132c3ee81a10266) (w 0xc3c1dd83bd086e 0xc941aa815084eb 0x20ec3748d0c886f 0x6ec0f181db111e))) (q (q (w 0xeec1dc843705fa 0x10de1878cf50782 0xbdc1968325029d 0x33d4187843701a6) (w 0x167448d889e81a7 0x221a21bc5cb0b16 0x6944458437193e 0x10de2ab81370306)) (q (w 0x18d444781c3134d 0x111424b88930c12 0x14d400f84170886 0xeec44c86f71706) (w 0x35421b44438dda 0x1ea443f40d5819e 0x532222c07d086f 0x2fdc44545d38332))))) (q (q (q (q (w 0x20ec0a6863f0af2 0x1f403d87dd10fe 0x174c09e806100f2 0x33d41dd80d50772) (w 0x356083800b1a3a 0xee42e984450269 0xef431f843a888b 0x1be429a47a98776)) (q (w 0x16044498c171a43 0x227c1c289ff03ea 0x53c11f81e50886 0x13dc41d88991036) (w 0x21fc42985850022 0x110e41d80610f52 0xf041dd81c31a19 0x1a43d44d0d8dda))) (q (q (w 0x145c1f28d2390fe 0x6843ee8d0d111e 0x20ec4298443026a 0x17a4639444389ee) (w 0x224c44786f9082e 0x18fc31a863b10fe 0x110a692c83b0c56 0x145c1f783b9019e)) (q (w 0x347427b80d319ea 0x110c686888e8887 0x41c68e80d310a6 0x2c06a83131076) (w 0x110e13381e481ab 0x1c7206ac0d51a0d 0xaf44e84d1d86ba 0x24744c188869a4f)))) (q (q (q (w 0x21c09c4cf599ea 0x174c03e813c9a53 0x15846444d2b8772 0x222c697c7f71a5b) (w 0x34c644181a50332 0x33c1dc8d2b086d 0x18a221bc137027a 0xe1420e889f0d32)) (q (w 0x25e06786f9012e 0x17a404b8525110d 0xc1c0f681f51126 0xefc1de810f060a) (w 0x251637c8944812f 0x34ae1e083bd16ed 0x1112699c35d0e31 0x17a437c86e709fe))) (q (q (w 0x221c6928d2b1126 0x223c37d8097123a 0x20ec1638d0d0da2 0xc3c189885305ae) (w 0x34c41e083bf086e 0x2c08380d519ea 0xefc67a888316c6 0x2e7204bc0d50776)) (q (w 0x176c28d8489095e 0x35644c81a50bc2 0x214a16bc4dd1a1d 0x1bac376888301a6) (w 0x2e083800b012e 0x25e0ee830d05f9 0x145a069c5ff0a31 0x161438d410787ca)))))) (q (q (q (q (q (w 0x1116682887e886f 0x19d463bcc7518ed 0x343e67484e319eb 0x19f4382835b0e2d) (w 0x2ac12983449a4b 0x2ae1cd83971712 0xf041df86fb0da1 0x34de26a85de9a6b)) (q (w 0x34e629984b50a69 0x34ee1df83bd0a49 0x34f629a84b50b75 0x2040994d3f8a66) (w 0x145424885169a83 0x18de31b8d2a9a87 0xe6a6a2c18d0b95 0x226416b4d478546))) (q (q (w 0xcbc194873285af 0x35262ba851a865f 0x352e297805b0a65 0x5326a6c41f0a61) (w 0xe6a6a7c0170afe 0x354e1b88d51831a 0x180a6aac4af0035 0x16429a4d578cde)) (q (w 0x356e0cd85da9ab3 0x35761f984930e29 0x6a6afc66f1919 0x17842a784af09ba) (w 0xc4c11b4d618bb6 0xb1c6884d6380e6 0x359e27b8b849acb 0x546384855302a1)))) (q (q (q (w 0x26422a9c59d013d 0x35ae27b8d6981fa 0xeec1df8b630269 0x153c0a64d6d8dd6) (w 0x5c20c85311adf 0x4dc2a485d29ae3 0xc3c27b8103125a 0x47c6b48d709ae7)) (q (w 0x162c04f4d7189ee 0x1c541928a8c813f 0x35c443f8d050e2e 0x1bb467c86fb1ad6) (w 0x47c00b8d7310a6 0x1d4222871c951b 0x3643fb813506ba 0x143469885570ac2))) (q (q (w 0x2a3444186eb174a 0x111608f83bb077e 0x154c44f809f1235 0x111443484f7023e) (w 0x4dc0398314813f 0x2c1b181691ada 0xeec375850d01b2 0x32b444f4553877e)) (q (w 0x1b4c37d87051a96 0x1b7438c4a8d8e32 0x47c2a98a8d195b 0x21a45d285570016) (w 0x2e942b087f70dd6 0x111404f88830dd6 0xc3c4ca409f8016 0x154e0d080b8888b))))) (q (q (q (q (w 0x1cd204fc09f1a0d 0x130c2e34a8d8d26 0x34c6192814a974b 0x1c62294c529113d) (w 0x27c44585771a62 0x546005801702a2 0x14a2698c0171a61 0x220c68d8d311256)) (q (w 0x14820a8c00b02a2 0x15fc1df83bd15e6 0x27c44581510336 0x176c2498d5482a3) (w 0x2aa294c7150bc2 0x2ae1b98897102e 0x346e36986dd1a95 0x3582567cacf0e39))) (q (q (w 0x153c6b787530afe 0x3582698c0171132 0x5c44c87531a9e 0x353e0d285da8ea7) (w 0x352a6aac6ed1ac9 0x1d4c2a8854908ba 0x47c69885310832 0x222c0058151110e)) (q (w 0x34ec443400b813e 0x20ea04fc10f023e 0xc3c08641518c6e 0x113a22ec13b026a) (w 0x1aea2a8c4d907c2 0x77417c4637857a 0x34c669a87148ea7 0x1ac269dc1dd1aad)))) (q (q (q (w 0x27cc6748d618512 0x206c27186c30cde 0x1f746918d6d9132 0x34ec691c83b0346) (w 0xb5e00d82d69a77 0x178438384dd09a6 0x35be44c866f0e2a 0x35c608183e50a35)) (q (w 0x325a69dcd3b1add 0xbe26b7c5e10986 0x348c18881dd16c6 0x35b443f86331ade) (w 0xefc49688830dd6 0x224c37086e30776 0x1782691cd3b0bd2 0x1a426187dd0346))) (q (q (w 0x1ea643f87a9192e 0x193c449815110fd 0x348c0a8c6410c9a 0x224c695883a9a47) (w 0x188269dc6470ca6 0xb0c14282871582 0x1bd43468a190d72 0x1f74151899b113e)) (q (w 0x60c0d281a310d2 0x224c2f082c39076 0x35a3eec83b1a56 0x47407882d309fe) (w 0x14dc4a8801a9583 0x35b62d885d692a3 0xaac3a283170499 0x73c35a875d056a))))))))) (q (q (q (q (q (q (q (q (w 0x19a412c868104fa 0x17dc2f986150c32 0x18b4695883b0ca6 0x24744438c3b1126) (w 0x205c44c881b077a 0xf041dd8005112e 0x35be27186e905b2 0x35ce691888f010e)) (q (w 0x35cc41d863b0fb9 0x348c4478d6f0896 0x191c161444b89c6 0x20ec31d8d2b1126) (w 0x21c22b42c389c6 0x112c16187dd8ca6 0x348c44784e30bc2 0x1d8c3dd866c8587))) (q (q (w 0x1ea40e7444b88b6 0x17dc2f982590896 0x1ba4161887f0c72 0xeec0028d23111e) (w 0x3462161c2d90782 0x3152161c2c31a3e 0x6c5ce444b8e12 0x2e763378c408f53)) (q (w 0xb5e269889905ad 0x1ada3d4c8990f51 0x47c6a64c41850e 0x262268fc5af1a33) (w 0x15444a8498980fa 0x154603a811f0832 0x18124a8c4fb020d 0x16ac4db4d238bd2)))) (q (q (q (w 0x35be03081349a9b 0x35ce1dd83bd0875 0x1bb41dd83bf16c5 0x17825b1c88310a6) (w 0x18222bec4dd0afa 0xe44478d758cde 0x125404c86390c56 0x138c273887f192e)) (q (w 0x17840b982690986 0x1fdc0cd81710afa 0x3224286855701ca 0x1bb400583bb077e) (w 0xb0c5b1888310a6 0x2661b983948073 0x162c2d58521110d 0xef467c86fb0aaa))) (q (q (w 0xb5c27c800b077e 0x66c2be85790bc2 0xe416188530dda 0x16b4385855482e3) (w 0x12bc258873484d3 0x69429480d485af 0x36428d8af109f2 0x226438c833305c6)) (q (w 0x35637d86ed058e 0x33e406a8b3b10d1 0x5c43fb80390dda 0xe42bb82c310a6) (w 0x35608783048073 0x144c0b8c6dd0e29 0x113a161c489091a 0x105c313449580fa))))) (q (q (q (q (w 0x6942ef45298df2 0xb1c1b983048afb 0x35de27e8d4a96c7 0x2ea6bcc4ff1289) (w 0x1b0a6bdc4e1012a 0x35fe2ab8d7d86c6 0x360638283631571 0x1dd26c1c4d10d71)) (q (w 0x2dfa3bac897102e 0x205e44986f9070a 0x134432683e50899 0x6ec3044b7f8822) (w 0x3644a381511b0b 0x13dc566851710a6 0x362634b86b29b0f 0x21a455c8af5055e))) (q (q (w 0xb1c67c8d3516fa 0xe444588991036 0x33ec4344b7d8cde 0x27c29882750b16) (w 0x2df44298ac108de 0xe4445800b1036 0x14c42c58a10813f 0x214c560846f023e)) (q (w 0x206c04f86bd0dda 0x27e47c889f0016 0x27c25b84ad0d61 0x361c1f7851102a2) (w 0x155c3378b7f10fe 0x1ea427b85850fee 0x1ac204fc5810ade 0x12dc256887f1a0a)))) (q (q (q (w 0x34ac40b41518822 0x19b43dd875100d6 0x17dc64b82590996 0x10ac31c85f31ae6) (w 0xf041dd8009000a 0x1ba401c888b08b6 0xee213ac8f9113e 0x34344298c751582)) (q (w 0x115403a80871076 0x54413a887f09a2 0x18ac69d41518016 0x2df61068654902f) (w 0x35cc265841d00d6 0x205c43f8c9704ea 0x96433687bb0ea2 0x54431585f30bee))) (q (q (w 0x13dc04f888f0dd2 0xf041dd8009000a 0x1ea401c888b08b6 0xe5a002c5810ade) (w 0x1468340098326 0x1d4257844e800b 0x275a04fc11f0a62 0xb5c35b41518202)) (q (w 0x220c375850884eb 0xeec1df8557000a 0x66407d8172800b 0xeec31685f288b7) (w 0x276c44f48178782 0xc4c2aa88690b6a 0x189c11c84fd03da 0x134435186af0f52)))))) (q (q (q (q (q (w 0x19d404384171876 0x18ac31c86f910fe 0x1bec41d88930376 0x343440b85f90be6) (w 0xf041dd83bf0da2 0x247444380050016 0x17e633482c70dd2 0x34c2357c18d072d)) (q (w 0x17e416386e9000a 0x1ea60c188e88bf3 0x60c49580ab113d 0x5541b180fb02e6) (w 0x214c37480050016 0x140c69640ab8bf2 0x260a40bc0391116 0x116c43448938206))) (q (q (w 0x1400583630156 0x220c69785f910a6 0x1ba42fc88531126 0x1401c888b111e) (w 0x1fda005c91d110e 0x220c64488171afe 0x247444380051126 0xb1c69840398016)) (q (w 0x19bc002803910a6 0xf94670400b8016 0x220c44988528073 0x221c00286eb0dda) (w 0x115a002c00b123a 0x13f4299400b89b6 0x116e37086008157 0x110e30284430c01)))) (q (q (q (w 0x138c22b45f98dc2 0x275e19e8396902f 0x4ea4a8c0f312a1 0x15dc2894c8980ea) (w 0x33862bb8916992f 0x4e267cc10305f1 0x16ea67dc037007e 0x61458b4d0588d6)) (q (w 0x34ae2ab871a9a0f 0x34b60ee80f105f1 0x1cba697c0870275 0x16cc6084d318b62) (w 0x34d631986149823 0x1f1a69dc90d060d 0x22f400d8015003e 0x3c407f87c69ae7))) (q (q (w 0x14cc2118c7c9aff 0xbd263ec6f90a62 0x256a6c3c1dd05a2 0xaac359495b8552) (w 0x362e38e83650d22 0x363610082ab046d 0x144601f851107ed 0x10926c7c6f50c3d)) (q (w 0x364631086230df2 0x189a5fec6f917f9 0x25c26c9c68d0dea 0x7926cac37d0706) (w 0xd8c3fa4d978082 0x9341b28c249b33 0x37c07387489b37 0x15b427e8d4c9b3b))))) (q (q (q (q (w 0x133c26c801a9a9b 0x368648683049b3f 0x1c5413583230499 0xcc117426b8e32) (w 0x22841714da3807a 0x1bdc27e8c989143 0x36960c585cc9933 0x15d44a64da78996)) (q (w 0x46c5c681d0929b 0x1dc43b687470ebe 0xc1c02785249b53 0x12842064dab8236) (w 0x36be27d8d689b5b 0x149a6d8c4ed1575 0x42c5934db387f2 0x2c9e0c283968217))) (q (q (w 0x2c3a6dac59d11e5 0x6145874db78666 0x2b5a6ddc3331b73 0x34ac2844dbd882e) (w 0x246637589189a57 0x296a6dfc56114b5 0x370e2b08dc18b3a 0x371627381a30171)) (q (w 0x148a6e3c47d0f41 0x17a45f649499292 0x6bc0d689da9b93 0x373633a894e9b97) (w 0x23aa639c6f918e5 0x15dc4494dcf8666 0x374e08c83069ba3 0x1eba5dcc1191771)))) (q (q (q (w 0x1ebe00a801b003e 0x242a6eac1e11479 0x13dc083490b870a 0x376637a8a489baf) (w 0xdc46764ddb8d1a 0x318a6eec30f1026 0xd5c1d78ab9057a 0x318e6ee882d0352)) (q (w 0xda463183711025 0x377e67688330e0a 0xeba6f0c36919d9 0x20b40d48c630896) (w 0x112e6f083571bba 0x377c2258dcb1025 0xc2e1c2830a8897 0xe6a5f5c5e917d5))) (q (q (w 0x372e14c8c638306 0xed26eec49307e1 0x18d430b4ddf834a 0x378e030821e9bc3) (w 0x14e2621c2011885 0x13ec5764de5821e 0x188c2568d9095db 0xc341a38d869b23)) (q (w 0x28d41c38a909bcf 0x8da4fbccc313ee 0x327a51ac2bd0c92 0x1a4c6c14a918aae) (w 0x80c20d8624993f 0x360e19989ac9987 0xb826f4c6dd0a31 0x1a5457a4deb8666))))))) (q (q (q (q (q (q (w 0x37be04381349bdb 0x32b62bb8cad15e1 0x172a6f8c4af0bc1 0x1b1c4fc4df38b2a) (w 0x17326facbf30942 0x1ec09e4df78986 0x20b43d74df98626 0x37ee3168ae48f5f)) (q (w 0x35e25b6c33316d9 0x37343d74d79823a 0x1a5434985b515ea 0x20b40d48a4916d6) (w 0x20cc37b8bb91046 0x2ee44118369070a 0x112c40781ad13fe 0x19d46f5894e8353))) (q (q (w 0x6bc2db85b50f5e 0x1bb45dc88230356 0x20ca0d5c44b101e 0x33b40d581ad86f2) (w 0x6b20d5c1a91026 0x6a4409836916d6 0x2ee441181ab19da 0x6ae02083f08353)) (q (w 0x1aea0d6c1990765 0x2b3a0d7c67509ba 0x139c2ef444b8af6 0x13dc57847af8346) (w 0x204e1ae8998901f 0x6c2411c0d9128d 0xf043cd41b18782 0x144624885108783)))) (q (q (q (w 0x2a0a3cdc1031afd 0x18b45f7482d8c5a 0xb0e24582c29067 0x34b2541c6491b19) (w 0x19246214acf8622 0x1f7e2b787de9773 0x2f0a446c6f11119 0x745764bc38c5a)) (q (w 0xa760c4829c95db 0x30ca5a7c6f3169d 0x1bbc5014c338dea 0x30263778c089407) (w 0x362a435c6f110d5 0x1b543134c438c92 0xb4c56746238c46 0x2b3e3188b5a8c4f))) (q (q (w 0x2c325adc4fb187d 0x11b46194b0d8dda 0x302623f8c089867 0x30fe229803f18dd) (w 0x33b631a863b11ad 0x1192696c1c3128d 0x17da6bfc5590abe 0x362e2f281c30de2)) (q (w 0x31226bec57f1af9 0x243c4c64c49803e 0x331a487c5850212 0x18b46c54cc7956a) (w 0x28845b6888c9b17 0x27c25b6c639112a 0x9cc18c80bf177a 0xc1c10e82e505c2))))) (q (q (q (q (w 0x6a40fa82c713fe 0x87412982e093e3 0x27c60fa82c713e2 0xb1c4f8802505c9) (w 0x1bc44f8c21f000a 0x70c2f281f50c62 0x1a2a6c6cacf0cb6 0x73417247bf8f7e)) (q (w 0x1e0e0d487829bd7 0xc1a6fecb910e29 0x15fc3fa4dff83ea 0x1c1c2b9898c9c03) (w 0x3816249871c9c07 0x2f2a703c4910355 0x1dd60d482a50eea 0x2f2e18c831b0605))) (q (q (w 0x9cc519ca330c2d 0x17f41f9427784ee 0x18522fecd430082 0x382e2f28e098802) (w 0x1c725fdc8db17f5 0x1eba706c67706c2 0x1afc42a4e0f8b62 0x21561888ca08d7f)) (q (w 0x328608f811d0f95 0x432708c63b109d 0x173a709c017001e 0x13f429c4e158aae) (w 0xb3c1834e178dee 0x3a270dc1131c33 0x38760d4873b0eae 0x32ea0e9c25103a5)))) (q (q (q (w 0x3c409b4cbb81fe 0x28e467c4e1f823a 0xd5c17e4a398206 0xc3c08181db1c43) (w 0x38960c885ce9c47 0x232a713c2bd045d 0x172c714c59d0b2e 0x27261c289c89c57)) (q (w 0x3882716c1190b4e 0x1cda710c30f0206 0xd5c17b8cf3159a 0x40c113813900b2) (w 0x273a113ce21061e 0x145c1e183f300e6 0xbdc37282d31a86 0x6cc711830f0206))) (q (q (w 0xd5c1138e2103ba 0x61c0c587d2844f 0x18a43318a748e6f 0x9643364a758dea) (w 0x1b2c36085f70be6 0x5400f87d48d83 0x176a710c7eb0036 0x15fc38d4df19be2)) (q (w 0x1bdc2d885389c47 0x16402e85309c5f 0x14402a85309c63 0x1be420b8a789c67) (w 0x38de48487269c6b 0x10d271cc7930819 0x135400a4e3b8c72 0x11fc2e54e3d89be)))))) (q (q (q (q (q (w 0x6a45154e3f8b9a 0x2a1e0d48a869457 0x2c6a480c1a91201 0x6a439d4b1b8352) (w 0x360d4800c8e77 0x27ba39fc1a90e7d 0x6a43a449ef8352 0x1d060d487408e93)) (q (w 0x1dc23a3c1a90e8d 0x6a43b947718352 0x1db60d4876c8ee7 0x1da23a2c1a90e89) (w 0x6a411d47698352 0x2f160d48bc48477 0x25c2611c1a91845 0x6a460e49718352))) (q (q (w 0xa9e0d482a6983b 0xf6a1a2c1a90689 0x6a45d743db8352 0x36560d48d94975f) (w 0x3672450c1a91141 0x6a46d44d9d8352 0x36a626289708353 0x1d9e3a3876703f9)) (q (w 0x1aba720c7950f55 0x15142dd4e4386f2 0x2fae3218bea9c8b 0x25c2723c7470ee1) (w 0x210a150c7a10542 0x8ba724c8c30386 0x7b41174e4b8102 0x393e6ce84649c9b)))) (q (q (q (w 0x3946133825d0d69 0x1d823a6c73b0e99 0x1f42729c1d10e8e 0x234c00f80150036) (w 0x19d426d86b09cab 0x39663a484649caf 0xe5c1ce836b1839 0x6760ce83b29cb7)) (q (w 0x397618386cd0c2d 0x1622702c4911c09 0x397e38b871d0e0e 0x2922730c1c305c9) (w 0xd41184ded9bda 0x1b7c38a4035846e 0x39960d285e09cc7 0x188c517c1b5145d))) (q (q (w 0x38c4719893c9ccf 0x109c2984e69823e 0xac7294e6b98fa 0x1482729c2e105c6) (w 0xf022d1c5a307f6 0x39b620084031b3a 0x39be37681c905c1 0x1be410184230c49)) (q (w 0x39ce05f8e1c9ce3 0x173c28584c513dd 0x1e6273ac3cd07a6 0x344a2c6c5930b1a) (w 0x1bdc62c4d138de6 0x396273bc015171e 0x40428d4e79879a 0xcc2274e7b87ce))))) (q (q (q (q (w 0x2a7a73ec3e70a36 0xaf44264a9f83da 0x1ac2740c63b1cff 0x3a0e330866309c6) (w 0x3a1633086670e2d 0x3a12743c10f026d 0x7b431043a18742 0x3a2e31f8e7e9d13)) (q (w 0x1092746c3691229 0x1a41114e8f80aa 0x3a4e32086209d23 0x187a74ac1c30445) (w 0x202274bc62100ba 0x1e3c2064e9981f6 0x2cdc4644e9b8f32 0x3a7e0fa89ca9d3b))) (q (q (w 0xc0a750c58b166d 0x7d41104ea383ea 0x3a9e1638ea29d4b 0x3aa609d80c90279) (w 0x39fa755c18b0b9d 0xf943004e7f8c6a 0x22ba756c6650cc2 0xb0471082991d22)) (q (w 0x6ec236847708e6 0x3abe33086650c06 0x644758c5610b9d 0x11b42398e551012) (w 0x112447b88bd08ee 0x130c7578e831d5a 0x180430186b11b2e 0x199433086630482)))) (q (q (q (w 0x11cc1608e21109a 0x3a9247bc46d08ee 0x23dc32688af00d2 0xb04710884d0532) (w 0x39fc236847708e6 0x39fe2ce85c691ef 0x1e02741c3cb0a1d 0x3ab6754813b023e)) (q (w 0x3a7247bc8f711b5 0x1cc439a86f70b16 0xbd274ec6630cce 0x70c432830f06ae) (w 0x7d414c821d0376 0x213431887310db2 0x23dc33386630742 0x7d41c283088743))) (q (q (w 0x1847524eaf821e 0xeac7424eb3909a 0x3abc14c8eb30276 0xe8447388f70c62) (w 0x7d450343a1909a 0xe8418788651d5f 0x213447b86310532 0x23de48f8a388743)) (q (w 0x3a121d0c2bd0741 0x1bd43984eb386ae 0x38e63a48e389d6b 0x22bc5fd80691d29) (w 0x11b431586470c82 0x236a74ac47708e6 0x3ade0dd81c30c06 0xa6474580690446)))))))) (q (q (q (q (q (q (q (w 0x21341608e210cc2 0x11cc23b8665057a 0x365c3004e8b88da 0x19841208eb98c06) (w 0x38b44734ebb8cca 0x232431086f51d7b 0x199474588af0bb2 0x17661d088e10cc6)) (q (w 0x17640f68eb70439 0xaf442686610532 0x3aec46d45d98cca 0xb6415e85d91d02) (w 0x3a061638dd28bb3 0xa641608e951c41 0x238423b847308da 0xe8642685d90742))) (q (q (w 0x2c322ecc10f16ad 0x44c2914e8b81b2 0xe8615e83a09d2b 0x3ade07880ff0f01) (w 0x81a75dc0f30789 0xf4446d4ebf80b2 0xe8475988649d83 0x2a3e02c8a8e8743)) (q (w 0x4e2761c1851335 0x149a762c11d01e6 0x4644f34ec78232 0xfc06583c49d93) (w 0x3e407783c49d97 0x3a12766c197026a 0x199c38a4ecf8666 0x28fc1814ed18cc2)))) (q (q (q (w 0x3b4e37a89ec947f 0x33c276ac4f7192d 0x39ba76bc57709ee 0x2ac428c4e6f8676) (w 0x3b6616e850e9563 0xc2276dc57f0e39 0xac0e74edd8a3e 0x3b861628a6c9dbf)) (q (w 0x3b8e12b825b0be9 0x198c33386f71a61 0xcd419d87729a63 0x3abe3188eae9dcb) (w 0x2e92773c08308a9 0x2edc4ed4ba58aae 0x1d243c94ee983ea 0x1b2776c40b1dd7))) (q (q (w 0x46c557474d8e9a 0x64c74c4aaf8812 0x3bbe07787809d33 0x2ede0fa8bb70605) (w 0xe54778c3330e2d 0xdc414c86610cce 0x27a21d0c3a110f6 0x1b6417a49e983ea)) (q (w 0x3bd62c58a3e9de7 0x28fa77bc1f5147d 0x7d41b98ee91dba 0x3be60c4839c9dbb) (w 0xb826acc05d1ab1 0xdcc3954efb8376 0x3bfe0dd82de9dfb 0x32ec3c0806f1d59))))) (q (q (q (q (w 0x202265dc1a11c3e 0x3f409b4e1f86aa 0x199c2bf87149d5b 0x1bc09d4f018cc2) (w 0x2a8e1e58aa29e07 0xb8a782c03d03c9 0x2d2c11c4f078666 0x17dc64d85f29e13)) (q (w 0x3c2e16683029937 0x1ed2786c8330e8d 0x1d1c60e4f0f8e8a 0x6fc14f82229e23) (w 0x7141ec85f69e27 0x7dc2048dfa9e2b 0xf3c5f385ce9e2f 0xdb46074f198992))) (q (q (w 0x199c1b18e229e37 0x7cc3a04e238cc2 0x3c7e1838f1d8eda 0x2382790c1f51a75) (w 0x15dc7684f2383ea 0x3c96199871c9da3 0x239a793c55f0b9d 0x19843034f298b3a)) (q (w 0x13c3a44f2b8cca 0x3cbe3b487649e5b 0x3cc625184a70869 0x1dc2797cf2f03f9) (w 0xe5a799c37706da 0x139c19987eb031e 0x198433186b71d0a 0xde471188090742)))) (q (q (q (w 0x169c7644e2390f6 0x388e7598e229d0b 0x3b263208ec10875 0x202279ac3331d15) (w 0x3b4445e8d131e02 0x388c432887b058e 0xdc28d4f0191a6 0x3ce62bf8d1c9e6f)) (q (w 0x3cee7118b0d10c9 0x3cec199838d0765 0x22f479c880901ca 0x198412582471da2) (w 0x388c432871f0742 0xe147534e23834a 0x3cf637c8a5c9e77 0x388e4698e231e01))) (q (q (w 0x3b4445e838b1d39 0x291a74ec24b048e 0x3a744694ed183ea 0x3a767598e2311ce) (w 0x21ea780c17b072d 0x3cfe74e88651112 0x23846e9c1f51ba5 0x198c3338e8d1d6a)) (q (w 0x3a341da4f41858e 0x6947a0884d0626 0xe8474e88651e7e 0x3a7671188e711a6) (w 0x239c74e8d311191 0xb82469c8d31c46 0x198c3594d3184a2 0x388e31583a10cc2)))))) (q (q (q (q (q (w 0xa7c14d8e3f1b51 0x3a7626587ea9b53 0x25c279fc6c50c2d 0x36cc53a4f41894a) (w 0x20c412081ed0602 0x29b2120c6650496 0xc062cb8119121a 0x8e411786490415)) (q (w 0x234c180887a9063 0x7d412088e09b67 0x46469d890d060a 0x90675e88d30b2e) (w 0x22f4662c1191989 0x36cc120884d044e 0x34ea120c8d310ca 0x16e439a4db38232))) (q (q (w 0x16fc23b84730cc6 0x3af428e8e8d11a6 0x7ec55742418482 0x9e41408616955f) (w 0x3d0e35788d29d7b 0x35ba7a2c1010271 0xdc47a14d6f81b2 0x83c1704f4390f6)) (q (w 0x3d1e163839513fe 0x60c0c88e1f0759 0x387e18788d30742 0x387c7a4ccd70b99) (w 0x234c1d086610cc6 0x387c65d87ea9c3f 0xc3c12088c91977 0x160c0c587ea9c3f)))) (q (q (q (w 0x3c7a7a5c18311a6 0x37c1bd838102f2 0x5e616388990cae 0x181c1fc8061188d) (w 0x22f427b8535026a 0x60c332866102f2 0x232406c8f4b115e 0x35bc75241798482)) (q (w 0x23841be8383054e 0x5e437b86f911ce 0x60c432884d0cae 0x10fa0bcc2411192) (w 0x5e4265806914fe 0x19943308f4b115e 0x5e606c884d11a6 0xe8433086630d6d))) (q (q (w 0x234c0bc85cd0986 0x5e61b48e1f071e 0x1ce4470852d0c51 0xc1c47381f50dee) (w 0x199c0878ebf0bb2 0x213433282470cc6 0x6f40bc88da8bb3 0xb840dd81c10386)) (q (w 0x1bb41638b0d0bb2 0x3d0c1b48e1f10ca 0x5e642682411192 0x90446483691975) (w 0x17667a181790626 0x22bc0408da70fd5 0x60c7a581330e73 0x350253fc0d911a6))))) (q (q (q (q (w 0x22bc26587eb0342 0x234c53f85cd1a52 0x8ba53fc0d90626 0xc1c3c081ed00f6) (w 0xe84087811f023a 0x2c3417081bb14fe 0xc4c12088c9058e 0x21943768f4302f2)) (q (w 0x53c56041798bb2 0x1d403e81990f02 0x11dc1258139026e 0x190446d45d9861e) (w 0x18841fc8ec894ff 0x7d447086f90c52 0x2324332866303da 0x3acc7a14c478482))) (q (q (w 0x189c760843e9977 0x1cc3f587810996 0x234c030807b0102 0x1be453f86208fd7) (w 0xb840f688e10386 0x198c16389ff1d4e 0x1bb412088c90cca 0x32ec432884d02f2)) (q (w 0x34a439c822e94ff 0xb8406c81ed0376 0xe841638b0d13fe 0x2194376817911a6) (w 0x3d0c53f83131976 0x29fe08789128e73 0x32ec43281790e72 0x238437c8b5e82f3)))) (q (q (q (w 0x199433181ed03ea 0x2d7e2ab8d448e73 0x198433384eb1725 0x32ee1b88ea69727) (w 0x70c1e886bf1425 0x5e676781788d7f 0x284e3a087b70cd9 0x278a6a0c64f03d5)) (q (w 0x17944f849e38c9a 0x66475649f18386 0x1b3430c88e09adf 0x14c418183f9082e) (w 0x162c12088c90e72 0x162438d473982f2 0x11b433380fb05de 0x140c2df866108ee))) (q (q (w 0x1bdc79442ef91a6 0x199c27f82d30dce 0x90446488d30cca 0xf2c7954e1f82f2) (w 0x39cc675850f11b6 0xba418283030096 0xba64328899058a 0x288449fc3d1127d)) (q (w 0xbec0dd81e311b6 0x155c375802305d2 0x219438d858902aa 0x140c23686670cc2) (w 0xba646985bf08ee 0xb142118f230605 0x199433386e70a72 0x5e42c582411192))))))) (q (q (q (q (q (q (w 0x38747398b6091b7 0x13ac5c9850907a6 0x5542ab86eb1132 0x199c330871b0b12) (w 0x16fc23b850308da 0x10c42844b9391a6 0x3ba4181821f0d9e 0x239c47081bb03ea)) (q (w 0x1b6437b86f905f6 0x1e040218b9311b6 0x1c6c2ab8e1f05d2 0x22bc37586610cce) (w 0x23241b882ef0e72 0x21ec42688650482 0x64c1b1880885d3 0x21944698333072e))) (q (q (w 0x318c09942ef86e2 0x22bc6238061042a 0x3c4210ac3710e72 0xb34167806500ce) (w 0x854181821f043a 0x226432b82fd0376 0x236e1b88739115e 0x10c2b08e750a1d)) (q (w 0x3ec75b8e991012 0xbbc17488db01b2 0x21941b88739115e 0x1bac42688990cae) (w 0x3bba174c8d310f6 0x6546a342ef81f2 0x344c3678a0e8caf 0x1be421186288e73)))) (q (q (q (w 0x7b410a88e105de 0xc541b889ff1d4e 0xba416c87391012 0x2324332866310f6) (w 0x856469884d0482 0x60c0d08e9d0b9d 0x199c5d042e991a6 0x162c12088c90cc6)) (q (w 0x234c794866382f2 0x3acc10a466582f2 0x1be42ce8c58842b 0x23241b48ea711c2) (w 0x234c0bc858b0482 0x854432884d0cca 0x13dc48d8f28842b 0x234c10a884d917a))) (q (q (w 0x5e42c582411192 0x239c1c58662842b 0x5e412582470b3a 0x132c70a466391a6) (w 0x1fae3f5813290f7 0x66469788af01f6 0x226610a86630626 0xda445ec1ed13fd)) (q (w 0x6ec1d6822f11b7 0xb1c17189470666 0xe8406c82ef00e6 0x219409b81990626) (w 0xc4c37581991132 0xe32177c2150cc6 0x36428584eb1236 0x904464824b048e))))) (q (q (q (q (w 0x19942b081790b16 0xbbc40488d30dd6 0x22bc17487ea848f 0x90446482470bb2) (w 0x158410a86630626 0x85646982ef1012 0xb1c17183330e35 0x162437586610cce)) (q (w 0x16fc23b850308da 0x85443280e511a6 0x234c42682ef1012 0x5e42c582411192) (w 0x1e042c58e76842b 0x11b4239811f023a 0x234c0bc859d08ee 0x5e612088c9042a))) (q (q (w 0x5e210ac0e70e81 0x6ec4a341799c46 0x12402782208483 0xcfc7994247881a) (w 0x3bac6d6424b873a 0xf5c5f3850885d3 0x37ec254868a85df 0xeb629f86d08743)) (q (w 0x11b63ca87ab0acd 0x148222fc45f0acd 0x30242e744739b5a 0x17661eb850888ef) (w 0x2b3c70d865b1cb1 0xd5c6cc466183ea 0x1996027821e8cc7 0x199e38d86fb0e49)))) (q (q (q (w 0x1e0646e8d7d11a9 0x21f43cac3631255 0x1c1440547eb8fea 0x20263618ca906c6) (w 0x202a381c7030da1 0x74c110484d8f02 0x10c43c14865843e 0x92c1cd40298052)) (q (w 0xcf416f424b983a 0xd0c11d877c9133 0x1fe23bec2530477 0x72416f48af803e) (w 0x5445748c98676 0x138c22648af9b3e 0x191c22648d38c8e 0x3ec1aa8b4891c3))) (q (q (w 0x193435d48e7861e 0x313c3114b498cde 0x1e0c017821e9727 0x2e86014840103ea) (w 0x2f9e1e983fb1cb1 0x1b42623c357076d 0x26344014c59863a 0x239a631c705125e)) (q (w 0x159472c48e78332 0x2fe22aec0e30aba 0xac1114bf9804a 0x19743684d7d804a) (w 0x191c6c94d998cbe 0xc3c0d28c469b3f 0x6f419d82de988f 0xdfe37f837e9b5b)))))) (q (q (q (q (q (w 0x113270ac6910c51 0x2db270fc4e30c9a 0x6f447f4b6d87a2 0x1ca2711c1c3058e) (w 0x87273ac6ff0632 0x17a46c74e7784a6 0xf7274cc6410d1a 0x1eac3b5878707f6)) (q (w 0x1e1e24185670f4e 0x10043d5c7970361 0x1e5c3814e9d87f6 0x37c2381c3fb1d3a) (w 0x66c4b14ead8336 0x23342bf88029d67 0x19bc32686089d6f 0x380670088729d7f))) (q (q (w 0x21cc43a8e1f10d9 0x116622c845e9d83 0x2dd222fc337072d 0x6c41d64b75853e) (w 0x14340e1848317ce 0xb1c6cc89470a16 0x3b2620086eb09da 0x3b3e4ff8211087d)) (q (w 0x142c28684830f05 0x14fc18e879e9dd7 0x3c7e1ae83b29ddf 0x3c8e07381c1128d) (w 0x1e7c23f831f1d9d 0x1eb4283853f0ace 0x9cc110453f81ca 0x1c040d481ef13fe)))) (q (q (q (w 0x142421883cd08ca 0xb1c27681bd0a7e 0x10c4111453f87f6 0x3bbc1a1850904a6) (w 0x13b429f82e1063a 0x39b436880e5058e 0x1dec27682c71b32 0x235449d885c863b)) (q (w 0xc0c18f86d08863 0x14fe5f28862863f 0xb2c3818c5905c5 0xb2e2768e9d17ce) (w 0x1c06433892f10bd 0x5e4428881517a5 0x2f4e18782fc8ef7 0x2c12165c4030595))) (q (q (w 0x19bc36183331dfe 0xf342018be697cb 0x27b4191897298b3 0x6cc13186d51602) (w 0x19bc3268ebf0c02 0x25ce0bc87051572 0x119429281171b39 0x37c27683cd18b2)) (q (w 0x3aca736c5a50b3e 0x1243324e9d8afe 0x3472332c1170a4a 0x45c2924ecf8cde) (w 0x3bfe03082209ddf 0x1e9c29281130e75 0x1e1e24185670f0e 0x6c2063c113018d))))) (q (q (q (q (w 0x7bc36884ab0c36 0x6a43ce8ec908ca 0x1d1c77587491c46 0xce40ab80c7001a) (w 0x15046d58d991e46 0x143424182c705c6 0x6f427686eb0a16 0x44c292400d928e)) (q (w 0x16343c287410596 0x343c385930b2a 0x142c28685410906 0x36ac3758d991e46) (w 0x38e2006c4ed058e 0x149418381b183ea 0x13b408c85a51cda 0xb1c6cc80df058e))) (q (q (w 0x6c2165c00509da 0x4642928307063a 0x1d046ce82c709da 0x142422c85a701be) (w 0x39437588890596 0x2cdc0068d9d0f5a 0x13b41638dab1e46 0x1a3475a400d800a)) (q (w 0x2cdc2cb800c8363 0x2f5c29d8566801b 0xc741658508863b 0x1eb407281c309da) (w 0x1762165c0051b3a 0xb2c2c9858d1afe 0x251c06f8d9d0e82 0x36646d5800d0386)))) (q (q (q (w 0x13b437582c71e46 0x3a4a006cb37000a 0xb2e37a85e90d1a 0xc7620180650875) (w 0x31a2b3c1f50c35 0x100c77741418282 0xf743c487608b1b 0x114025843d10ca)) (q (w 0x425384a30a4a 0x21940258524808b 0x1e143b0840300ca 0x11600080450f2e) (w 0x74c2928409048d 0x1574332831d022e 0x1d843c680dd01c6 0x13b43cb876f08da))) (q (q (w 0x11472c41178a0e 0x1ac20e9c59f0b4a 0x1b6c300431d896e 0x102606e855c87bb) (w 0x7d41678be71d35 0x16945238a6d0a4a 0xe6a2c9c4ed0232 0xb3c0a045d982ba)) (q (w 0xb2c472414183a6 0x164c3b0c8df11b2 0x291c0f681f303ea 0x142c28684830a82) (w 0x1e1e2d384ed0dd6 0xc1e98ba10819 0x11b43b781410f1a 0x14943c3853f008a)))))))))) (q (q (q (q (q (q (w 0x150408c85a70b4a 0x142c28684830aae 0x27b2001c4ed0dd6 0x1164f986f50d36) (w 0x2d820a0c6410c01 0x11443b440d8226 0x5e449d892b102a 0xe0028002808b)) (q (w 0x217c43382cb10c1 0xb462c8e388a7f 0x1024631884c8a83 0x1d842a085090aae) (w 0x7b40f981f50a7e 0x1bac1b88a47081a 0x13b408c8525000a 0x177c26788ae8a7f))) (q (q (w 0x1fcc06e8c5910ae 0x353c2bd857f0ada 0x1fca3b0c17910c6 0x45c38c856506ba) (w 0x1c143b085090aae 0x218c4338851133a 0x1d8600284ed10ba 0x235443e81a50889)) (q (w 0xdec3814445906a 0x74c3c280c1081a 0x14942cf85a50b4e 0xec20e9c02d0232) (w 0x5e418781a506a6 0x99c36c8c2686a7 0x316c4a782fd05ee 0x11147608357061e)))) (q (q (q (w 0x1b644c7470382f2 0xd5c187838705ee 0x233441388731a4a 0xf34381478782f2) (w 0x1d841fc800503a6 0x1bac27681190a4a 0x169c2d2859f0a7e 0xf2c2c5800301b2)) (q (w 0xd4e1ab835283a7 0x1faa381c82f10f2 0x155c08b893b0aca 0x1e1c38181d30a12) (w 0x1bac29f8761088a 0xc06c858b000a 0x14942cf85a50b4e 0xe5a001c4ed0232))) (q (q (w 0xa08bc15f02b6 0x219a001cb37001a 0x17a40a041d3888a 0x217c43089210283) (w 0xe1e0bc83868a7f 0x20f2126c1790499 0x5e44e1470382f2 0x1e1e0bc881c8ec3)) (q (w 0xd7a1b2c17906c9 0x5e41a4435f82f2 0x1e260bc8af48693 0x523cec17913e5) (w 0x5e45a3401582f2 0x9860bc82608f4f 0x7a00dc1790035 0x5e4583401f82f2))))) (q (q (q (q (w 0x20760bc8aea8fd7 0x313241ec1791889 0x5e4613484d82f2 0x270e0bc8c4a915f) (w 0x3152352c1790d49 0x5e44fb49f382f2 0x2bae0bc8c5e93ef 0x305a57ac179195d)) (q (w 0x5e42a84b0782f2 0x9ae0bc826a8aa3 0x310a4adc17912b5 0x5e46cd4b4782f2) (w 0x2e860bc8e3c96c3 0x399a5f3c1791891 0x5e45174c1782f2 0x5e60bc8dec945f))) (q (q (w 0xa18fc2cd063d 0x1e2a001cb370b2e 0x309e47288df0dea 0x20a441a82cb1055) (w 0x6944004c43836a 0x543fc4c458332 0x312e1b787709893 0x25c2626c59f1d35)) (q (w 0x1b345364c5586f6 0x7d42538c4c98bf 0x1c0898e1b0a4a 0x1e9a626c00509da) (w 0x32be1ab87a798b6 0x142d2859f0f31 0x167c62a4d9b87ae 0x6fc253824704e6)))) (q (q (q (w 0x199478b85250612 0x1e3c3a0811b03e6 0x141ec8c4d1b36 0x1bac510850907ae) (w 0x91e59b800309da 0x2cda218c43110e5 0x331421881a515e6 0x199600682470aae)) (q (w 0x3c5c1778f150cc1 0x1bac27685e5185e 0x21f2330c003000a 0x343328851008a) (w 0x14ec33085570b16 0x2cdc2d38b37048e 0x17662ec8394801b 0x11b4330cc5f05dd))) (q (q (w 0xc00286eb09da 0x2cdc29d8cc5001a 0x7c00d87ce8ccb 0x164c2864af3802a) (w 0x10340f985650aba 0x16941b88a470cca 0x3400286eb09da 0x3659b82470a76)) (q (w 0x2cdc2c58acf184d 0x169c006865b0006 0xb1c6d54003966e 0xe1a123cd9d001b) (w 0xd661da83b706b2 0x194c40b455d857a 0x19961e58593810e 0x309e00f801b1891)))))) (q (q (q (w 0xec41db82b3070d 0x26740728c449893 0x2c84039820a989b 0x76433982390462) (w 0x217c408864f070e 0x31561c482bd0626 0x256a6cdc51d1c51 0xbf417b878705a2)) (q (w 0x25e23c3c35718b6 0x7c2f34dab95d6 0x256c1da4ded802a 0x31241ad834b070e) (w 0xd5c62d8daa9893 0x312270dc3131b57 0x38f61898811133a 0x24aa733c1a51891))) (q (q (w 0x1fc4736c35d0afe 0x3641a9883701ca 0x13b440688450a16 0x821a9c0030dd6) (w 0x4c00c88271cda 0x31340728c49003a 0x386c2858e3d0626 0x1bac276859706a6)) (q (w 0x5cc194895a86a7 0xd742bf89d10762 0x3640e980e51016 0x23540d28313106a) (w 0x3a7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(2,67),(4,436884902144081949),(5,1044947826982289544),(6,47834259169287),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,247610980067397176060280905734),(24,515044718053547161499015979150),(26,8560118009301034123397),(28,1031445275377049801),(34,9408839397667574169664),(56,1044945627757289607),(70,1031427680908943508),(75,8449478083853298245780),(76,69823350931504),(79,7933032307332180639879),(85,1108007568822427798),(91,436900846606229533),(99,3210102791484442050579),(105,71637304411861567680061588),(106,10133946418),(118,140204511650014),(122,6678478045741919027240),(130,123709957939360),(131,1031441426750709908),(133,7859141737249454235781),(139,418870503634346005),(160,129757876101316),(164,12684107808),(168,125908377288837),(176,69825498636355),(178,102265387180181),(179,17114300509),(184,15839494355),(186,37887460549781589250162963966414004372),(188,9408947469215828779170),(206,7121298999746992775313),(212,144296340689158281091032394228289358675972),(213,954875284611965093),(214,869299194305052829),(215,127558449995952),(216,140204511649982),(231,10773132750418941878276),(232,10773348923201055662084),(233,628931876863336588755574718485),(242,810742502202318980),(243,1026915284316102788),(244,1026919682362613892),(245,1026919682631049348),(254,10847144907794660253702),(259,95668787273862),(260,126455515512999),(261,126455515504774),(266,119989023840511190087385094),(275,117110941851817),(276,101716705206406),(285,32038895677780574146494492),(288,11073396756),(291,123615875171915711308537877),(293,1000293939048362536085582250013),(294,102266259734690),(304,990895283994214562),(306,125355601207437),(308,9408852908469007302810),(309,1126020865940897954),(314,9408911464059450671280),(315,468430989384081446),(317,3355828239),(319,959379434061930644),(334,4362461201),(336,144294679032498808326202026140991415001134),(339,32038895664264827462058000),(353,14295900365),(357,140203236565158),(363,140201759989950),(367,32988905898004),(371,900801844728102964),(372,252564251418715710793019604996),(375,35062686146509021792321613),(384,6510272577),(389,69822344118294),(398,1062977069368598727),(399,522471438348148774),(406,106115020243101),(407,1148553159809392795),(418,32038784983802034472189980),(420,869298643609600157),(425,631407754543691005935793905728),(428,77076142272404161106804893),(431,851279847053607069),(434,103915527094429),(447,8523595835),(451,1148524020670759074),(464,110621361574201334557949990),(470,4280086028997496553522),(476,80273342496835),(480,224307217989731),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(493,25390246441303524251942918),(494,1130533264413204676),(504,954875284611965060),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(516,262471398990104467994314973190),(517,12027664488512367419398),(518,5838979091),(519,12027736550504854511622),(530,963883583378350214),(531,1035941177416278150),(532,1035945575865442438),(536,8265132206215576158260),(539,1126029663510429853),(545,70126147164355531113824388),(546,9371761222349323239488),(549,123708816982176),(552,69823140833611887920095368),(556,1567305453124837404),(557,1062977070777917636),(558,524944913231458390017005650052),(559,292768064599228445),(561,8302025743298712887456),(562,15053020595190753755202),(564,923326993851793540),(566,262472305979671133941301526556),(567,932334193106534532),(569,807167736690847856388574085126),(570,986377388634980484),(571,31435797989182994966487072),(572,119860593524899),(586,936859236700815493),(647,50583239688212),(648,125359158239381),(660,8781695141207319584934),(664,122060220711062),(667,1013428127551529110),(671,882804489857040436),(672,1182078345683406502083690742530483288358928390),(680,1031448024156020871),(681,7674714826158011170952),(686,77076142272400312816107677),(691,495453140528185385),(702,123709957996737),(705,905311496099233937),(710,47834259333127),(711,122408425186410819356295234),(713,123708548612265),(721,572004986935435337),(745,981890832444645522),(748,418870503634501661),(755,756685010740740136),(757,15436906723),(764,70126147096801536703266948),(766,70427788251393435828002964),(782,1076488417469587590),(785,1071984270166769830),(787,125906229469331),(795,1062977069368484009),(811,436884902143926289),(816,287233524912152366926797578305),(817,103915996053532),(818,123708548390981),(819,8707854098071546609758),(821,200118431940684),(822,200118431744044),(836,1648378493358686254),(837,1648386740299874350),(847,1144045712428351662),(850,9408947469215426060450),(855,53330676531260),(863,3726625148993387438100),(864,13429698115552707969092),(865,15369732284),(896,990890882524545076),(897,4422080338314117699579800034803847),(903,9076816018191502762162),(922,140203706269886),(923,85771571437601),(924,436895897461628957),(925,1751936540138848260),(926,4280081520999218257940),(927,1769950938648330244),(928,1787965337157812228),(929,869298094524981415),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(933,4280131071041755308100),(934,21763099804354644795244548),(936,3350793),(937,8449437547608159887508),(938,1013431976714690720),(940,69823350833169),(941,3350811),(943,3252517),(944,1013424278723928224),(945,3350821),(947,252559716987521837668862312452),(948,1769972931565568044),(949,14352044320389790793794),(950,1783483730447679532),(951,14499618272979467206722),(952,1819512527466643500),(953,1842030525603495980),(954,1176501089039917271056484411686916),(957,58035007166108946034851892),(958,32038895677780574347837468),(959,3350845),(960,9371761227297125597280),(961,247610980104290664207699984388),(962,2150183033198643116711202311913476),(963,9408708773487171674260),(964,106115557081250),(965,140204243214558),(967,3252551),(968,3318087),(970,140202497974429),(971,14942340130748496445506),(972,14610298737421724516418),(973,99515802632276),(974,103915996954786),(975,1837537925454839866),(976,262470492148165809933201719312),(977,17614238548355979832402798062946484240),(978,3318097),(979,68915893008024212008665248),(980,10805059644),(981,262474119626695511910847709250),(983,15101313169),(984,80273342496875),(985,1026900988382969956),(991,1783494729120989230),(992,900800198816596040),(995,954843394345042004),(996,864771401797632064),(997,1143994578694602878),(998,963850593599782998),(999,1035908187637710950),(1000,1008886589873487968),(1002,657604719426961424),(1006,114362699776169),(1007,14698586312),(1013,1148541615004549255),(1020,810728206269186100),(1028,1031445273094635548),(1031,123709488275604),(1033,13758898333),(1035,1044958822098567304),(1036,69825498579009),(1038,9408947493955041632418),(1041,9999654948),(1046,60480052568102),(1048,55617081739906142700634246),(1049,56631627014151),(1054,1126002173572137122),(1062,68916815457832183499653268),(1066,846776247694729373),(1074,722988418703555085364703068164),(1077,3984965149811403989012),(1085,995348848862035985),(1088,1148541614333116564),(1090,127008694149255),(1092,5839003701),(1094,3984965149812410720297),(1096,35062686146492527439945764),(1097,120960709206197),(1098,3837377668281373466665),(1100,292763115253374996),(1101,8301994210401719582854),(1102,125357748199465),(1104,19275956037725488262696618093675855876),(1111,9408947485158948569250),(1118,11207688245),(1124,454899300049461268),(1129,1040455222471213252),(1133,12819161141),(1136,1040445876622377156),(1139,8412706195644597207197),(1140,4362567712),(1141,4362567709),(1142,463922444504809545),(1143,463924093772251215),(1144,51682885672982),(1145,69825297276990),(1146,869298094323679380),(1147,564565040962565720007884816552),(1148,1148536116574019782),(1149,468430990793293846),(1150,463922444504735766),(1151,172881056695185275556332245608118544809988),(1152,19275956037725488262696618095085256710),(1153,140203706269907),(1154,1031441426616492168),(1155,1148548761964372158),(1156,8254898198),(1157,8523595798),(1158,51682885394454),(1159,14295670941),(1160,129757137772692),(1161,4161183766),(1162,5838979125),(1163,17114693852),(1164,50583374045204),(1165,1148539965200285846),(1166,712771),(1167,959382182841196677),(1168,130304208306228),(1169,130306355789908),(1170,16577822940),(1171,101716972797992),(1172,495453140528439366),(1173,17114562748),(1174,120960574963893),(1175,17114636508),(1176,1148538864144252992),(1177,990897479594311744),(1178,990884285454778408),(1179,274854729019115366590001463342),(1180,123709958095049),(1181,140202498072757),(1182,64987179143083960426365063),(1183,35062686146501874832449572),(1184,127558718603460),(1185,8707894651363880632489),(1186,1040449725517078678),(1187,3557064724),(1188,572017632124526614),(1189,436895897662758932),(1190,1013427028241260745),(1191,17114693820),(1192,125908377215123),(1193,69827176415297),(1194,1026943867390058592),(1195,81919253839900),(1196,1112492474403037332),(1197,869296994543542434),(1198,833251697265803292),(1199,7822288786995836600404),(1200,869298094524932256),(1201,123709823721632),(1202,105007722922016),(1203,137453718962285),(1204,15839232179),(1205,101709120962600),(1206,1143996227424780340),(1207,137997232881726),(1208,262470492037476332793191841836),(1209,1148543813960671428),(1210,846777897163399315),(1211,959370087072440467),(1212,869299194305118377),(1213,7933005284632488460420),(1214,1148547662922252463),(1215,1148545463697670319),(1216,137453719003317),(1217,120960709206164),(1218,70125040170545079710187655),(1219,47834460618772),(1220,125909182521477),(1221,5838979122),(1222,137453718904989),(1223,140204243140798),(1224,117112082505876),(1225,1044947826982305928),(1226,7121271974299998355604),(1227,14765629628),(1228,13758857373),(1229,69823350833184),(1230,810736450055700532),(1231,954851638131720256),(1232,963858837386477632),(1233,8560158546095726952584),(1234,10133970997),(1235,4280113056093489889316),(1236,88521222914112),(1237,1044936279962443912),(1238,14765490285),(1239,1013396237888684168),(1240,69825498669118),(1241,130857454837968),(1242,522474188402360356),(1243,999920078253867162),(1244,137454054645948),(1245,123709957996749),(1246,522464290582978580),(1247,8523301086745796616327),(1248,137454054449309),(1249,8412697195593711812805),(1250,9224371956933029240979),(1251,127557308883113),(1252,69825297309718),(1253,463926292795432998),(1254,8560158546095726968968),(1255,7416460413525734768776),(1256,106115221553309),(1257,74357498235995219993215048),(1258,88515048603696),(1259,292768064196575261),(1260,4362567728),(1261,69823350849574),(1262,7121289990348647751840),(1263,101164196749333),(1264,828750302903599237),(1265,1031448573777617060),(1266,522463190534496276),(1267,69825297129494),(1268,4685936918815998222377),(1269,69825498456112),(1270,140204243271902),(1271,262468981064678267941168398340),(1272,287234129485814705071826739238),(1273,106115355779234),(1274,63775701377060),(1275,9408708773487171616928),(1276,572010484829143110),(1277,1044961022799618244),(1278,828761849185075261),(1279,4161183782),(1280,69825498578976),(1281,3984965149814021595204),(1282,584377824689863801297129087058),(1283,3837377660034230853670),(1284,69823350874150),(1285,1108009767845642418),(1286,4280059003001081602077),(1287,436895898602479645),(1288,8523825246),(1289,32946032786859614732861444),(1290,8412616123095850721344),(1291,869299193499615293),(1292,130857454665901),(1293,1148555905367113890),(1294,97311141625888),(1295,8781695128552868380704),(1296,454914145604223049),(1297,114905475416096),(1298,4280059002999135305748),(1299,9076816018191838306482),(1300,8412616116498780954676),(1301,314473646127153998484904353836),(1302,81919790981188),(1303,1040433780048076967),(1304,436899746289025041),(1305,495453140528119846),(1306,8523265057948307865736),(1307,382843355278901268),(1308,68916630859771112412479620),(1309,66497856775238581375606917),(1310,1044961022799356068),(1311,69825297104934),(1312,4280081520999218651204),(1313,436900846605959197),(1314,122602056810528),(1315,5839003686),(1316,140204243271870),(1317,3557081110),(1318,8560320698775009263749),(1319,47833453846550),(1320,9371909852130196578344),(1321,436896998315434013),(1322,936841641964216462),(1323,4280027464057848479773),(1324,4362510374),(1325,53332622934045),(1326,1108007568553975958),(1327,905324691513933972),(1328,292766963879641105),(1329,140202833731774),(1330,118211795779732),(1331,88515048620092),(1332,69827176357953),(1333,4280131071041755045924),(1334,5839003698),(1335,130857454641328),(1336,101167217909933),(1337,1013420430366113928),(1338,631419243840446821342454792354),(1339,9076811512392852299974),(1340,1108009218089869510),(1341,3837377677628094578708),(1342,122604070322238),(1343,10133946421),(1344,454910297112084500),(1345,1040432680737775752),(1346,8412562077158187901096),(1347,314470321470415540720478142508),(1348,3837386689776091471910),(1349,9076870068535266418854),(1350,140202632405182),(1351,101166278246535),(1352,121502545141792),(1353,123708817088672),(1354,35062243352584862363623495),(1355,16778108989),(1356,123709957988512),(1357,123709488226464),(1358,905324690909929605),(1359,9076870067985173766183),(1360,101165808402565),(1361,117107921231941),(1362,846777897163456669),(1363,7121298997547902492832),(1364,1130506872912519316),(1365,56826302738922006259580996),(1366,69219120677184240144949404),(1367,57181517570055),(1368,4462657538734169353754090167615524),(1369,846777897163235461),(1370,126457259827241),(1371,9408879931166014644392),(1372,16779092156),(1373,463918595878494230),(1374,9076843046387410083975),(1375,117112082825397),(1376,118209647952019),(1377,9408911461310067622054),(1378,1022420481855627428),(1379,887266306565939208),(1380,1022418282630906004),(1381,8781690634858913120422),(1382,118211795779765),(1383,60480052568105),(1384,9408911461862038323366),(1385,1013430327111630998),(1386,8707800057628622971040),(1387,1040457422433992870),(1388,3837283095438514528273),(1389,1071984269764190384),(1390,109407715909714),(1391,8560329696077853819015),(1392,1148541614467727510),(1393,14362534021),(1394,468430992873930790),(1395,129757137567867),(1396,120958896939173),(1397,1148524020670832802),(1398,7859218300092588294291),(1399,1040455222471213192),(1400,123709354033300),(1401,1035947774888738918),(1402,1148544911525945506),(1403,9076870068535266418886),(1404,609136323133309965396133789758),(1405,959382179284066437),(1406,1071984270032773325),(1407,62871559093858647918919702),(1408,9408947485158747242658),(1409,1130533264211607716),(1410,1062975420906373284),(1411,65894390187793823386845316),(1412,137454860075181),(1413,8523538485),(1414,4026966036),(1415,69823350931488),(1416,959359089606967336),(1417,936859236700594312),(1418,1013420430365892744),(1419,571992890360987677),(1420,15302557813),(1421,157908300264026684373581145366796356141092),(1422,8486403092793753395252),(1423,1148547662922703024),(1424,1148547662855143593),(1425,1148553159809433786),(1426,9371972920119111884869),(1427,35738289143837),(1428,1144039663100477545),(1429,1026937276695650388),(1430,123709958095055),(1431,140202833838287),(1432,7859263343234412232836),(1433,15302295669),(1434,1026930678283706420),(1435,6308946005),(1436,8523538517),(1437,4362510365),(1438,454896551270432809),(1439,990909030103941189),(1440,12012994582),(1441,7047444454062500708488),(1442,846777897163571333),(1443,8707903655262452727965),(1444,125908041670832),(1445,6087948019062310453316),(1446,465521072037195040879723323460),(1447,382843355748802580),(1448,9113718496494001496232),(1449,8412706192896019570856),(1450,69825498677280),(1451,8523235350),(1452,1130538760830238870),(1453,1026937826452086931),(1454,53332421550112),(1455,121502545199169),(1456,8707854090377985540253),(1457,69823350874134),(1458,522470889196527684),(1459,572010485097168925),(1460,572010485097603104),(1461,140202632470718),(1462,3726625153942532038697),(1463,617050326775963684),(1464,14765490363),(1465,4362469408),(1466,292758717542432797),(1467,468430992672604201),(1468,468430992873930793),(1469,8523726945),(1470,1049465172316979241),(1471,1031442526463713481),(1472,117112082702493),(1473,1148536116574019785),(1474,117112082899145),(1475,981897982156210240),(1476,8523227183),(1477,1108007568553951255),(1478,27490542338055),(1479,1144034165945630846),(1480,995359295028215828),(1481,70126220825214540153864254),(1482,8523620411),(1483,486445941139210276),(1484,53331616145440),(1485,120960574963733),(1486,15369470139),(1487,35737282281494),(1488,1013429776952729733),(1489,1040453574143393993),(1490,121510061416542),(1491,69825296998447),(1492,8707800048278948495422),(1493,4021795574921199894572),(1494,4021795574921199894577),(1495,4021732513529488326700),(1496,522476387627212836),(1497,7379562373944026071057),(1498,131404324577447),(1499,468430990793490473),(1500,1108012515215138985),(1501,27491079413798),(1502,468430992672219143),(1503,3837386693622905561120),(1504,4280131071041889673252),(1505,59380540940324),(1506,2353021987840693798823959604543492),(1507,3837386691975651647561),(1508,3837386691975785865248),(1509,4094124070),(1510,200118431785009),(1511,1148545463832150192),(1512,4280131071041889673284),(1513,869298094323564692),(1514,140203571814581),(1515,4280113054993441464356),(1516,990895284262568084),(1517,4021809092317285990449),(1518,8523702366),(1519,69826371149918),(1520,69825297104955),(1521,69825297129531),(1522,1031445274100670484),(1523,981897982156251301),(1524,140203236507838),(1525,9076870067985376272585),(1526,1148544913740849353),(1527,468430992873545735),(1528,103908211408928),(1529,572024229395554336),(1530,108312969494662),(1531,3837359656632179630088),(1532,468396903785209861),(1533,1026940575633997924),(1534,1040449725718405270),(1535,9076798001594171441302),(1536,118207567093831),(1537,6087948021261535060036),(1538,119687567288493310613225538),(1539,1144030860094988372),(1540,468429892288651341),(1541,1144020420103487504),(1542,522476387627212868),(1543,69826370846779),(1544,140204243165391),(1545,17114300589),(1546,17114243245),(1547,71939646596761015184359593),(1548,121504558489632),(1549,12064648055249806393410),(1550,14905446628855839596585),(1551,571992890025566240),(1552,981902380337037398),(1553,21103644601263457654040081686669410348),(1554,129757137567931),(1555,981897982156111924),(1556,468430988847120392),(1557,1819515279198765102),(1558,9408947493956988100806),(1559,56631627472937),(1560,1148544912331448496),(1561,9408879921819226218658),(1562,1040453574143418569),(1563,113261375807631),(1564,8560329699926614810760),(1565,1040449725382860936),(1566,8412674679794329354372),(1567,70126110207819738898407560),(1568,1071986467646464175),(1569,89618654216292),(1570,106113677393948),(1571,123708011618480),(1572,9408708773486366310560),(1573,14905446628856175214636),(1575,131400163115070),(1576,121502545199136),(1577,77078245480477032680317118),(1578,77076142303931557990924340),(1579,436900845800652817),(1580,2150158273491421285300415744196626),(1581,103366442524835),(1582,7822068058931142991945),(1583,6644490305),(1584,1130504673687797908),(1585,1148538863406055452),(1586,609136625549340423124380074134),(1587,9076838533990616055943),(1588,35062833733974060490694733),(1589,968391031363379333),(1590,8560226111637156855941),(1591,70126110207819738898301060),(1592,609129975534914265385565995140),(1593,70126220951342272520454278),(1594,1044949476249747589),(1595,70126110207823587592184006),(1596,468430989316923428),(1597,999917328064299046),(1598,8523395679379461947524),(1599,1148555360443285679),(1600,17114505421),(1601,950362887616233620),(1602,66801010733996155004666020),(1603,3837359659931050475552),(1604,905324690909872263),(1605,1108007568553951303),(1606,1067478469435760772),(1607,12027664488512367419431),(1608,56629211316271),(1609,56628204453895),(1610,468430992672694351),(1611,123709354033348),(1612,140202431144134),(1613,5922750837791199965689772211765252),(1614,1076486768202145926),(1615,1148545462221480112),(1616,1144032512986611838),(1617,1013431975842226336),(1618,905324692319240325),(1619,123709353918612),(1620,16779092188),(1621,4300366067607097568818963196067984),(1622,123709353853076),(1623,8412584593506855878816),(1624,3837377677628094857224),(1625,609136020865038158979241525385),(1626,1044961021591658672),(1627,8744279165676485886020),(1628,8744279165676620128324),(1629,56629211340841),(1630,7785431311700773118084),(1631,609136020496080754009288392838),(1632,1004356048922083357),(1633,74357498236005667703169159),(1634,6510272597),(1635,126457260343401),(1636,572010484694515741),(1637,101165808386183),(1638,869298643205947420),(1639,53332153073729),(1640,1062977070912282788),(1641,1108003720128938134),(1642,7859128219301800099880),(1643,130857722839121),(1644,140202028310685),(1645,4021795574921199894565),(1646,19276016979050135353452984489724117058),(1647,10810269458237556883522),(1648,140203572076757),(1649,35062686146509021792247844),(1650,1031445275242807497),(1651,129757473317052),(1652,1062977070509400240),(1653,454914145604149268),(1654,126459138875433),(1655,869298094323605664),(1656,120960574963845),(1657,7268863942938726662278),(1658,71637415128354257066598598),(1659,549502932790951989),(1660,959367887847833764),(1661,108314244595845),(1662,4685909891720541642781),(1663,140202632265903),(1664,990909029500035205),(1665,53332488675357),(1666,1144037465621381325),(1667,69823350874141),(1668,1013431976714305681),(1669,74357719601440902302261449),(1670,55529833930793),(1671,70126110266372581569904816),(1672,4279937388216808874004),(1673,382841706011574301),(1674,522464290381668381),(1675,46733606690845),(1676,122060220784775),(1677,138003609215111),(1678,129757137608861),(1679,123709488226439),(1680,1040449725517054102),(1681,1044962122512498852),(1682,140203102052525),(1683,106115221495965),(1684,905324691513852052),(1685,75566571435857621652488260),(1686,55528894308372),(1687,905324691513933974),(1688,4279914870218672185389),(1689,137453719003293),(1690,495452590436851782),(1691,1013431975841890449),(1692,1108003719927685270),(1693,51682885287958),(1694,628947897160025246942979834006),(1695,76775866352539395421782166),(1696,8596993480850920480900),(1697,117112082899092),(1698,53332622934081),(1699,292768063391268881),(1700,1013427027905642644),(1701,1108007568553951367),(1702,123709756727450),(1703,123709958095041),(1704,53330676531248),(1705,6510092336),(1706,35737684910100),(1707,127558718603428),(1708,1108003719927357575),(1709,123709958095005),(1710,9224398978529518723204),(1711,130305551278212),(1712,1062977069368352943),(1713,8560158541697680457863),(1714,522453294459887636),(1715,118211795853513),(1716,14295908509),(1717,14430150813),(1718,1148541614803312848),(1719,959372835851313302),(1720,1031445275242733749),(1721,981901280825409620),(1722,127558718357668),(1723,1108007568822427783),(1724,127008023060627),(1725,7563957791726800871560),(1726,468400752277233669),(1727,123314344747336099095494722),(1728,140203101954205),(1729,14764843069),(1730,1062977070777794597),(1731,8449455565305607004329),(1732,1062977069301235887),(1733,463926291520200745),(1734,56631627259945),(1735,9408911461862038323398),(1736,589329584920792349826102902918),(1737,1148545463832068262),(1738,314468809833471633322033012780),(1739,887308094182588581),(1740,63778855731250),(1741,139644487065687),(1742,15089819494550180372486),(1743,1148544912062988454),(1744,51682885484566),(1745,6789194545579406041221),(1746,53332622835729),(1747,53332622778385),(1748,1182071540700742918530658710458490007455080480),(1749,1148524020201070761),(1750,292763115857453076),(1751,14295474323),(1752,463918596079820822),(1753,6308945958),(1754,69825498603582),(1755,103912372183072),(1756,69823350931485),(1757,103912372183069),(1758,1040457422434017446),(1759,53332622876701),(1760,69825498677277),(1761,69825498619933),(1762,1013406682913554568),(1763,262470492148165807733977137168),(1764,1148544913942175945),(1765,97317584117822),(1766,17114439868),(1767,12684107805),(1768,123709488275637),(1769,56630687711273),(1770,1044961022799421613),(1771,1031442526463664276),(1772,140203706343614),(1773,17114652862),(1774,1067469673342738564),(1775,1013416031782633648),(1776,495452590436589606),(1777,617050326306177060),(1778,9076798001593970114583),(1779,1031430430090764457),(1780,1130524467044843668),(1781,4280099517803394138117),(1782,8043708269822064246824),(1783,905316444572663956),(1784,123709823770784),(1785,572010485164728352),(1786,4685909891720273322016),(1787,114905475432480),(1788,869287647553683589),(1789,56631627399206),(1790,9224434950144214581268),(1791,56628204609558),(1792,995401077208121372),(1793,14698324125),(1794,13758931132),(1795,995412079304810661),(1796,4058752127208774099017),(1797,4058752127208975425609),(1798,14765433005),(1799,140202833797265),(1800,1144006672785416293),(1801,954862087519248519),(1802,9076838540037124907174),(1803,9408839397120100843670),(1804,2550317075),(1805,140200686035113),(1806,19949194611137382822494212),(1807,1031448023216472260),(1808,981897982155816976),(1809,21103644531929143125007023640412209156),(1810,436899746758762513),(1811,7121271967703197057160),(1812,139652338819167),(1813,1144031959606591520),(1814,1040471),(1815,9408852905719624155286),(1816,122060220457095),(1817,122060220211335),(1818,1040455223679312073),(1819,69826370846742),(1820,252563344724350999821138575364),(1821,454907547729051716),(1823,53332622811168),(1824,12876304794493026664514),(1825,69825498456124),(1826,1144037465621504206),(1827,262463237744553761983627837444),(1828,8412679160296561352741),(1829,6789194545579406164113),(1830,6789194545579271716903),(1831,2150158272886700134584118252052486),(1832,1071984268623061157),(1833,19275834343267866352692088810019897350),(1834,1008926177124515936),(1835,130857454641353),(1836,262470492037476332790507159556),(1837,14905446628855973748768),(1838,495453140527923222),(1839,8707872125669363646620),(1840,4280099517803394310164),(1841,15839494323),(1842,123709823779009),(1843,9408852893623251181730),(1844,999917328266281095),(1845,549710364806472495737670254724),(1847,454899300049502253),(1848,8560329705974398263431),(1849,19949194611138482535448580),(1850,69825297096763),(1851,3837197511650619736100),(1852,17614096571487847391846150224063021060),(1853,120960574890117),(1854,8117526773515532419205),(1855,69825498677328),(1856,5838905382),(1857,108308070047764),(1858,8523538497),(1859,101165808386071),(1860,9076870068535266394151),(1861,9999712309),(1862,12818505781),(1863,963883583378350217),(1864,3837251556495415607313),(1866,51682885648403),(1867,9076870068535266394247),(1868,140203236565190),(1869,2150187984958800258232302042628102),(1870,15101141149),(1871,463926292795433001),(1872,14965989461),(1873,56629009989673),(1874,468430989316923400),(1875,56629010014249),(1876,101165808377992),(1877,53332488618001),(1878,123709823770781),(1879,463926290513526825),(1880,436895898468089885),(1881,123709823721629),(1883,1026942217787015196),(1884,71335183677961894102401192),(1885,7859209280796557885572),(1886,468430992672546863),(1887,125907571867812),(1889,69823350833181),(1890,968391030222250120),(1891,6308945990),(1893,7342691439533838475398),(1894,60150036978055297937506438),(1895,125908846911645),(1896,56630687834153),(1897,140203706343646),(1898,123709488275652),(1899,123709488275589),(1900,3394583752918373408805),(1901,129757473112221),(1902,4685941425714160476201),(1903,10773132750418941878293),(1904,12013199425),(1905,4280113054993776877613),(1906,15089914069593136472110),(1907,1044949476249747601),(1908,4685941425713019625513),(1910,212949263467218831024366600196),(1912,16779149373),(1913,1112492474403037348),(1914,122604069830694),(1915,572013783833624617),(1916,35738154827793),(1917,743157714217508914),(1918,69826371108929),(1919,617050326775963686),(1920,427877702889340951),(1921,828750302433910919),(1922,810742502202318997),(1923,851244104804614164),(1924,38551344276935608183937848676646142020),(1925,4161232934),(1926,122407539720160235898421252),(1927,1643872141999194156),(1928,2150098845719447346883892655210500),(1929,3837377666631099293704),(1930,35062686146509021791985669),(1931,463926292795170823),(1932,287233524912201913119432843296),(1933,69826370871355),(1934,2150098843603384418182525842767876),(1935,869299193499615389),(1936,463922444504473622),(1937,46732801286149),(1938,15839494205),(1939,436895898468458528),(1942,15089756444154457636868),(1943,262474118076930293647676858374),(1944,468426593351049284),(1945,14905541226988472623148),(1946,12684795957),(1947,990909025943101573),(1948,129757473153181),(1949,69825901010985),(1950,1040453574143418518),(1951,554003234286264358),(1952,2251609936497483573855380341899308),(1954,959367885767114885),(1955,4279937393165282484265),(1956,8781713125361339580448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a626c35719dd 0xd4c4278d9b03a6 0xd4e00186eb09da 0x366e36c82d11645) (w 0x15ec2ea83f715fd 0x36c443680871272 0xd3c59186f510ee 0xbe417b81dd03b6)) (q (w 0x13b428181191b36 0xc41c88730b16 0x38f66cd82f695ff 0x46437a8db110ed) (w 0x21b471e834f1646 0x20e42c58aff14be 0x176a57fc0d90006 0x3943fa8e011352))) (q (q (w 0x162c57f88511cdb 0x165c43e891910e6 0x39b4285491986a6 0x165c439891912d6) (w 0xc37584ed06a6 0x13b412343538b16 0x10347968524848f 0x11941b88119148e)) (q (w 0x2bfe2d2859f1233 0xe52736c6451a45 0x3a4e1708e5304a2 0x1dc20fec61103f9) (w 0x2c5275ac3350676 0x193c6ba4ec1810e 0xd4c2768afe9aeb 0x6cc17c4ec9800a)))) (q (q (q (w 0xf647644eeb836e 0x1bac276850907ae 0x7746cd82f89d93 0x1fc46e78ab89ddf) (w 0x211442387051382 0x3bba794c003109e 0x373c4014eef8622 0x3bbc46689c11c7a)) (q (w 0x3cae188838f0e0a 0x23740ee8ee105f1 0x162c79483111e56 0x165c764850b01b2) (w 0x3b261a986eb09da 0x13b442f83d715fd 0x142401680051112 0x1bac1a98ec90a16))) (q (q (w 0x387c42b4f2989da 0x2bfc29283cd07f2 0xb41e580050232 0x1bac1a9850b0a12) (w 0x165c42e8f2909da 0x1a0439a4ec99d92 0xd4c4448ec89e53 0x3b261b2871c86a7)) (q (w 0x20e2674c65319d1 0x1e544004f2b9276 0x194411a4f2d8aae 0x229c466808703ba) (w 0x38c2868c5907b2 0x2bfc206852503da 0x15942188371148e 0x211418881191e5a))))) (q (q (q (q (w 0x155c00186eb09da 0x142cb83530a76 0x39b60ee8e6c8863 0x263419988eb0fe1) (w 0xc79587051256 0x318a795c3530aae 0x13b423687f50cc2 0x21b2330c5570dd6)) (q (w 0x1160228db11272 0xcfc4754c63834a 0x316474d81f912e2 0x13c16680e30a1a) (w 0x29b42068aff0a4a 0x318c57fc371148e 0x6940cd86610aca 0x155c2c586eb09da))) (q (q (w 0x4642d283530a76 0x24ec3fa4661800a 0x3bbc4544c598f2a 0x941778a5f087e) (w 0x13c3668e1d01b2 0x29b4206850d0a4a 0x31641c78371148e 0x13b4236847f0906)) (q (w 0x46400285570dd6 0x24ec022440d8622 0x1984206856515fe 0x169421881191e56) (w 0x162c37584ed000a 0x165c1a9853b0aae 0x1142cb885c808b 0x10c61fc8ec0881b)))) (q (q (q (w 0x4640768525163a 0x1986001883709da 0x102452fc3d30a19 0x163429d86eb1232) (w 0x1982204c56509da 0x114206858b0e0a 0xaac15a824c808b 0x16363298233081b)) (q (w 0x26a4330c3131891 0x209c4008a6d10e6 0x16943cc4919858e 0xbc0ab80c70e82) (w 0x15944a382e30a1a 0x34163891901ca 0x13b40028597108a 0xd4c29d80030dd6))) (q (q (w 0x1d740e84919808a 0x6940cd87f495ff 0x1d940fe86d098b3 0x37c123873f0f3e) (w 0xdec241850d01ce 0x11b418385250702 0xc2d28119122a 0x24642df83530a76)) (q (w 0x1416384ed001a 0x7420fec0450dd6 0x1e7c3ae86d10be2 0xd0406387490e76) (w 0x1434017833902ae 0x7f4072894705c6 0x11400682c7000a 0x14ec00186eb09da)))))) (q (q (q (q (q (w 0x10c4458404586a6 0x169408c84090a4a 0x6940cd887d1016 0xc427835309da) (w 0x1142cb88d5113e 0x215436f89c0818f 0x313443e415786c6 0x10244b188b083fb)) (q (w 0x23540ab880b113e 0x31c0fe83530aae 0x114001884f0b2e 0x3c1c1d841fd8b4a) (w 0xda443e831303a6 0x219c163891514da 0x213c2cb80c703fa 0x11600186eb008a))) (q (q (w 0x263c52484bb0b71 0x74e2b98b86818f 0x2cda0fec65308a5 0xa243ce4045808a) (w 0x395c38b86bb06a7 0x1ada204c67509b6 0xd3c3ce840d0d2a 0x19d438a87170916)) (q (w 0x6c01044318e0a 0x376a292c015003e 0x4d22d2cd9f11b6 0x98c38e45f18102) (w 0x1e7e14c89648ecb 0x215627186530d71 0x236e0cd81a30fa5 0x202a48cc01b1bd9)))) (q (q (q (w 0x19a42fa49658ac2 0xd5c554898098c7 0x19444ad82389553 0x17ea6d8c1dd1bce) (w 0x1cc1174ded8cd2 0x350411b4eef83fe 0x193c3594d41845e 0x39e2783c85f1242)) (q (w 0x60c5874e7987a6 0x3cb6128839c9e57 0xbba1cccee30731 0x7746914f438bca) (w 0x11671680449a47 0xf727a5cbb904d5 0x3d36654864f0cde 0x1fea7a7ca870e55))) (q (q (w 0x10d2693c86d1a4e 0x94c698447f88fe 0x3d464f983b29a63 0x237c1e88e6d11b1) (w 0x212c32e865b1c12 0x38261e58003008a 0x143446c80d90ea5 0x164c4684753981a)) (q (w 0xf2c70488ad0b2e 0x218c001884b0ea6 0x197432f86d1058a 0xc4427686eb008a) (w 0x114001884b10c6 0xf6469188d89cdb 0x237c4568e390c96 0x1d4c30b83cb1c12))))) (q (q (q (q (w 0x1b4416282ff0a42 0x13b447881130236 0x196c230865f0dd6 0x39b418888970cba) (w 0xc022884b10c6 0x13b432f8cf68007 0x114001865d0dd6 0x116241846c8007)) (q (w 0x188217fc1d91479 0x65451844618d22 0x194c15582388ea7 0x33de2cb8d44912f) (w 0x1ada691c4e70bc1 0x1c4c1558e098d2e 0x193c3014e6d8f3a 0xd8c5524f538cde))) (q (q (w 0x3d5633e824c954b 0x26127abca3d0499 0x26160438ec10ca6 0x16f27acc1a51899) (w 0x175c1fb84b508d6 0x11ae2c98ec109c6 0x164c235857b07ed 0x192c20d8c3e88d7)) (q (w 0x164c21883f69eb7 0x361c5628f568863 0x8d411c82850f3a 0x77404386511b0f) (w 0x3ec1af82fc9eaf 0xd3c1ab8b229ebb 0x3d7e17c86d905fa 0x3d8639386810c41)))) (q (q (q (w 0x361e0ee89ab1b0d 0x1814301803f1bb9 0x1b5436c82f91bbb 0xb440ea824c9ec7) (w 0xd7c7b2c2f705fa 0x3d9e0fc861686bf 0x3da63f9835d10a1 0xfc27b5c27d0d11)) (q (w 0x134c7364f6d83be 0x1ec03983c89cdb 0x189c3278d871ea6 0x2b8c67d4d8783ba) (w 0x3b4e34c8ed29edf 0x3dc633883e10c11 0x16227b9c5e91ea5 0x2b146ee4f758a8a))) (q (q (w 0x28bc2304097812e 0x3dde36d8709049a 0x3c1a7bcc4150035 0xd441b2840d0d2a) (w 0x15ec6134f7b9022 0x1a043114f7d8ada 0x77c1f486089eff 0x100c72c4f818ca2)) (q (w 0x39660178b4e8807 0x18627c1c6d50c09 0x82a7c2c43b008e 0x1d842c94f87850a) (w 0x171a7c4c4e31d82 0x134c747447388e6 0x3e3626e85e09f17 0xd260cc8349076d))))))) (q (q (q (q (q (q (w 0x3e3e0d981b50461 0x391a2aec1990ab9 0xfe47bf4e4783f6 0x3e4636d82fe9eff) (w 0x35fa7c9c4c30869 0xdac6254f959b3a 0x32a436d8f529897 0xd942068d889f2f)) (q (w 0x13745f3435186a2 0x2ab47a6870709a6 0x8ea7cccca91f2e 0x3e7618c8f9b84ae) (w 0x202a7cfc06b087d 0x161c0e94fa181ca 0x3e8e0d98f5283a7 0x982711c1c11c45))) (q (q (w 0x132c56c4fa5850e 0x17940e185f49f4f 0x3eae69283869f53 0x263a354c6a91039) (w 0x3eb638287310976 0x39e27d7c56d1231 0x15146134e798776 0xb7c6c1886a9f63)) (q (w 0x360e347862290d7 0x7927d9c677070d 0x3ecc4a74fb584c6 0x1a3c35c4fb79bb6) (w 0x3eee34786b09f73 0x365c1f8835b1c09 0x190430086030082 0x26527dec5e90cde)))) (q (q (q (w 0x397a7dfc19901f6 0x188a7e0c60107c2 0x3ecc3594fc3850a 0x3f1657a868d1bb6) (w 0x3f062f4866f1f81 0x3f1e1f481e30c09 0x78c7e4ce0507e1 0x3f3634086b29f97)) (q (w 0x142c2398d9d0f25 0x1aea239c6eb09da 0x27cc1f08be709a2 0x3f3e30186010e0e) (w 0x3f4641f8fbd1139 0x3f4e422863b1199 0xedc4e881a51f82 0x355c4144fc18c56))) (q (q (w 0x6cc0dc880d0c76 0x256c11b4fd58c56 0x1b6c7e74fd79356 0x3f3e3378ab9173a) (w 0x6944028a0f119d 0x384670888dc9fb3 0x3f447ea8fcf1f8a 0x19bc46e4fd18c56)) (q (w 0x213c348863b0d66 0x3f544f98fc50f12 0x37627edc34b0c56 0x3f6c7e84dd98d36) (w 0x3f6e66288d49fa3 0x3f761db8fc5034a 0x18ac18982bd1f1e 0x207c04389aa9fbf))))) (q (q (q (q (w 0x1bd434d86209fc3 0x7ac04385e91162 0x28bc01a8231046e 0xd6c1a5878912b6) (w 0x3f441898fe11fbe 0x3f7e16c862b0a06 0xd2c3c489f312f9 0x18ac676866f1572)) (q (w 0x31224bec7051056 0x2124189855d1fb2 0x3f7c471882b12fa 0x3f6600184ed1672) (w 0xc3c4b5863b10bd 0x217c31d88369fbf 0x150625485409fc7 0x37cc0d28fc1114d))) (q (q (w 0x2d4c0c189f30aae 0x3f7c7f187a7150a 0x215a3d3cfd50a06 0x3f3c30186011f96) (w 0x3f543d385e90cde 0x3f64001862b0a06 0x27cc34886b28f4f 0x20447f187890cde)) (q (w 0x18ac3d3834b06ae 0x340a3d3cfd90006 0x1fcc4ce8d038ac2 0xaf418989d1076e) (w 0x4b47ad80209f83 0x2aa469380ff01e2 0x140c6f985570ac2 0x3c417b4f5b8306)))) (q (q (q (w 0xe340ed82d10fa2 0x21c4df8a830472 0x311c7df8f5b114e 0x3f044938cef075e) (w 0x1c7c7ec80030c56 0x3d6e3d382bd041a 0x3dca7efc3131f1d 0x3f7c7e08f5b03ba)) (q (w 0x3f64001862b057a 0xc4c7f04f5b8f4e 0xc4c0438fd69ee7 0xd2c1ab8a2f10ae) (w 0x18ac3d38f5b06b6 0x33b23d3cfd90006 0x3d6e415862b1f9e 0x233c2b081871be5))) (q (q (w 0x20147ad88491eb2 0x21841878fbf06ae 0xc3d3882b1156 0x18ec46e47a79fb2) (w 0x3f14458884f1f9e 0x3f441878c5b0c56 0x238c4be88489be7 0x3f441ab8df292fb)) (q (w 0xaf47ee497d92fa 0x21826f9c62b0626 0x36ae18988e31b56 0x28bc42b8087046d) (w 0xd6c1a5835712b6 0x3dcc1898dab1be6 0x140c7ec87a712fa 0x3f2a3d3c0030c56)))))) (q (q (q (q (q (w 0x3ef4301860106ae 0x211c4bec5e90cde 0x18026d5c62b198e 0x3d4c33781df1f92) (w 0x18ac7e28b290bd2 0x37ce2818b391886 0x68424584b109d1 0xedc35d86b3034a)) (q (w 0xaf4189866f0d86 0x36ac3158df311ae 0x140c215863f0c72 0x12b46b1842489d3) (w 0x1e2434886b9182e 0xd6c51782bd1fbe 0x238a6b1c51d0696 0x19bc35986951672))) (q (q (w 0x20ac46b82bd0f12 0x18e46d584e91ac6 0x140c3d3842b0c7e 0xba2274c0030c56) (w 0x171c05f80e3009a 0x13b428589f911e2 0xba62b085950dd6 0x211a3d3c68116f5)) (q (w 0x23c641f880d1f9e 0x1b0c72f848b0d75 0x290c4664d638cde 0x6942d38d631006) (w 0xaf44e883b70306 0xc4c001862b0a06 0x37ce07282409b57 0x2bac0438c550472)))) (q (q (q (w 0x358c46e88a91006 0x27441db83af034a 0x36ac1898503057a 0xc31588f11ee6) (w 0x13a400186350c5a 0xb1c52b895c91e3 0xa3c3594a578666 0x1e243378c559fae)) (q (w 0x349c401895b010e 0xd741a587f10fde 0x1acc33788cc9ac7 0x21c7eb828f10aa) (w 0x3d667f0880c9b57 0x1bac478835d14ad 0x295e27480030c6a 0x25fe423897f109d))) (q (q (w 0x36ac4538e671161 0x18ac4f9897f14a6 0x1e24001862d0c6a 0x295c6b18f590696) (w 0x18d431588f11672 0x25fe27480030c5a 0x21c3c4895b18a9 0x204441b896b1242)) (q (w 0xd5c1a5897f10ae 0x18b431a862b11e2 0x2812478c4e90006 0x1b0c55c85570db6) (w 0x18cc001495b8cde 0x3f12274c4e911e2 0xe1c6ec48f18c8e 0x3f3a4bfc78906b6))))) (q (q (q (q (w 0x138c5a44a058c9a 0x5400d87c094a7 0x155c5f24a57803e 0x1acc34887889693) (w 0x358e5ce89f298ab 0x25e18681dd012d 0x1acc383868f170d 0x98c12e8e051572)) (q (w 0x17a43018eb90c02 0x18d443a88770cde 0x36ae315820d0c76 0x3b26c1c4131b05) (w 0x3a863828dd99d42 0x3d662748b3910fa 0xd4640a835103a5 0x155c1a88a0d0fe9))) (q (q (w 0x21d4498866f1572 0x13b47ac88770c5a 0x20e4428862b0dd6 0x2ce443e87051b56) (w 0x27ea1a8c4e90006 0x1444228493187c2 0x26fc31186ab04c2 0x3c43e4841b0406)) (q (w 0x21c5418f6501fe 0x98641c8815124e 0x1aea228c4d11f71 0x2e1c26d86ab8cea) (w 0x1c1c384840d08a2 0x17b413049bf902a 0x18ac31d862d10ee 0xc31c886d06a2)))) (q (q (q (w 0xba4439426189d2 0x198c34882ab10aa 0x205443482610f3a 0x21b431d883906a2) (w 0xc31688770c72 0x376443e426189d2 0x21b443b89bf04c2 0x18ec31c862d1072)) (q (w 0x98627480030c56 0x2e1c34884d10d61 0x2ae45ce8707049a 0x3f0a174c66f102a) (w 0x1a4435886b30882 0x18041f082e90f3a 0x21b443b85e91baa 0x18ac40a863f0c6a))) (q (q (w 0x11242c642e98cde 0x21b435986bb176a 0x1e741a786330556 0x1b6c2f48ab910ee) (w 0x20e40ee8d750c06 0x98443a866f05d2 0x13a4001862b102a 0x1a3c5c7426186a2)) (q (w 0x19dc12643518d1a 0x16363478d0a89d3 0x2e3a4dfc2850d65 0x18c45e049fb8cea) (w 0x2ed634b86b0941b 0x1b2147c28f137d 0x974301406d832a 0x15cc38d49bf9d72)))))))) (q (q (q (q (q (q (q (w 0x7b47bf4bc18e0e 0x37665498fae9a17 0x3ad2668c64119a1 0x1c247aa4f598e8e) (w 0x19ec2c387149eab 0x1c5436d8eb89eb7 0x3ebe71182e09eff 0x1c72164c2c912e1)) (q (w 0x3d561b287191eaa 0x28f27dcc32306cd 0x4ca3b2c67d0eca 0x15fc7aa4a3d832e) (w 0x28ee07c8a3a9eab 0x8822a7c54f02a5 0x16d470b422180ca 0x2fae37c8bea9c2f))) (q (q (w 0x360a7b8c64d1ee1 0xc343c34d838c8e 0x3e8e0dc8fa28f0f 0x27ba2c6c6470b19) (w 0x9545d749ef877e 0x38760028e1c975f 0x1e0a6f5c6f11bd5 0x18d475247838776)) (q (w 0x319637c8c649d4b 0x39ca3a6c0050e99 0xef471c4e73800a 0xa61de80289c73) (w 0x36c278ac6ef1e29 0xc447ab4db1861a 0xd7e775835e9eaf 0x361a2aec3130ab9)))) (q (q (q (w 0x316c7b24d878622 0x28963798a249ecb 0x3a6a3c2c3bb0f09 0xeec0224e9b877a) (w 0xeee5298d0e808b 0x17da13bc1f904ed 0x1bbc1774d0f8dde 0x3ea63188fa885df)) (q (w 0x2f12174c2e91b55 0x2f745154bc58dde 0x38f61888e3c9457 0x25d26fec6f31bf9) (w 0x1b9428a497586c6 0xd8c084858505ee 0x382e3178e0a9f7f 0x3ea2014c0490051))) (q (q (w 0xd8c7bd4fa98de2 0x1e1e3c38e3c9ef7 0x187a540c3d11501 0x1c242744e3d895a) (w 0xd94274c7190e3a 0x134434b86b89f83 0x3f261b48ea69f87 0x155c1e583dd0e35)) (q (w 0x3f2e326894087bb 0x527e7c07508a9 0x1e7226cc4d9099e 0x137470286b10d22) (w 0x334430081e307e2 0x3f4633786410bd2 0x10c62188f6f0b25 0x81a1a9c3530d61))))) (q (q (q (q (w 0x191c6c18451050a 0x4f4288844e9faf 0x3f662d98ca28a23 0x10a27eec2991c99) (w 0x2c54271866f063a 0x3dbc235431d8ca2 0x3d5c21844298b26 0x1a0456744318622)) (q (w 0x2c561a78a8488d7 0x162414385450e69 0x19bc32684090d66 0x1e7434a8d811952) (w 0x159a204c7051572 0x99c0ba4f578d02 0x380c38e8bd90e12 0x1fec072885682eb))) (q (q (w 0x380e7d0886697b3 0x3f7e42f80e51005 0xd8c2bf81751319 0x6941878cae82eb) (w 0x3d963ce8f64995f 0x20fa214c4310851 0x18b44244431913a 0x142a7f2cced108e)) (q (w 0x18ac276898707ba 0x233a1eec6eb0006 0x211a7f3c8450c6a 0x10c644e84310c72) (w 0x3fa6427863511c5 0x11cc2af85591d35 0x11ce2768523009a 0x3a6e0018ea11fc9)))) (q (q (q (w 0x27e451f8d0b0e55 0x2ce47084ea18b2a 0x261a74dc0031d36 0x24c45c78bc11c06) (w 0x213c31f88b10b1a 0x3ae413186010796 0x33442f480030c56 0x12a45154feb8cde)) (q (w 0x13b42ca89f90cce 0x199e38d86fb04c2 0x17a42c689311ca9 0x28ae37d8a689263) (w 0x1b4c383858d171d 0x19bc3758d2a9fdb 0x110424483f09a57 0x81411486b50883))) (q (q (w 0x93434884610c3e 0xbb469586d30e12 0xf2c02083151baa 0x140c2f48cd10c02) (w 0x9841c7862b09da 0x3a6c33780031faa 0x3fbe3068efc8453 0x138c3ce86950d61)) (q (w 0x19bc38284091572 0x34ac2a083dc8813 0xd8c4d8872b0df6 0x20141b989530226) (w 0x1345ee8cfd0cde 0x9842ca852313f2 0x27e42a0cfef09da 0x1400184ed0b2a)))))) (q (q (q (q (q (w 0xd4c4ad4cfd84c2 0x33f47f384e314a6 0x331c18a84091fd2 0x140c74d866f0452) (w 0xe3c31586eb09da 0x8a60018fd504c2 0xd4e2c58add1b1d 0x3faa56ec3731d41)) (q (w 0xc31589bf163e 0x2c7e74d85e90cde 0x2c7c13186d31a55 0xf2c66884ed1d72) (w 0x3a6c33785e90c02 0x118258fc0030c56 0x155c1478ca90da6 0xf2c4ad85090f3a))) (q (q (w 0xa3e33785e90c02 0x2c7a67ec63f114d 0x18ac37584ed051e 0x3fae74d80031faa) (w 0x2fc026847d0f05 0x162c29185210b8e 0x142401683cb12e6 0x10ac49785570a16)) (q (w 0x3fac6638fe71fd2 0x17b4375800309da 0x24c467e47839d36 0x199c3698707108a) (w 0x182c12782631a56 0xf2c284855719a2 0x3a6c33785e90c02 0x1e0c27680030c56)))) (q (q (q (w 0x18ac56e46678dd6 0x25ce13084ed0006 0xd8c5e089591261 0x25cc1b981171002) (w 0x36437585090452 0x1e0c30083cb130e 0x19bc2f486671d72 0xc31582611d36)) (q (w 0x33f4422422989da 0x1e0c001822912e6 0x183423988608453 0x199e1de80030952) (w 0x27e4663842b1dfa 0x8a47f3859517ba 0x13b413087830006 0x16544fc83bd0a82))) (q (q (w 0x13b43c182291fce 0x8a674d82610006 0x1a4c57986351231 0x24bc358856d0af6) (w 0x18ac6638fe909c6 0x15b41a843bd8cde 0x10247f686b10e2a 0x18047e883e109c6)) (q (w 0x140c1de85e9163e 0x19bc0018fd50c56 0x3ae21a8c2291d36 0x98e2f48cd104c6) (w 0x294c1dec2990131 0x19bc3158263198e 0x358452945418666 0xa3c3ce8cc709c6))))) (q (q (q (q (w 0x8a41a8895b0a82 0x1bac2768e9b0cde 0xc7ea82610c56 0x148425084728453) (w 0x219c7148639199e 0x147446e88e5113e 0xa3e46a800309da 0x1c14346835301d9)) (q (w 0x18ac13084ed051e 0x38e21a8c60b0006 0x2fc217802d093e 0x151428585090b72) (w 0x1345dc826b0aae 0x162c291852107f2 0x6e41478ddb01da 0x14741a886d50db6))) (q (q (w 0x8a4130800309da 0x380a147c6eb0c16 0x19944c343519d3a 0x8a40018b2906a2) (w 0x9ac4ff8f7c86a3 0x364c5dc81ed036a 0xda42c5852107f2 0x376c07686f51822)) (q (w 0x13b414783510e0a 0xa3e11480030c56 0xd4646e862d11c5 0xd4e42f862d10c1) (w 0xd4a217c955119d 0x984001828f1112 0x894590428f9672 0x3f6c3378cd10596)))) (q (q (q (w 0x89659c8229051e 0x3e8c337857f168d 0x2f9c2718fba88e7 0x3e642b6857b07e2) (w 0x18040ef822508e6 0x18ac28185e919a2 0x8a4130838f0006 0x35fa112c28f0cde)) (q (w 0x239447188ef048e 0x261c2848557125e 0x14112828f09da 0x39c7ac42478dd6) (w 0x324417080df07e3 0x238c1638947001a 0x1437584ed11ca 0x150619989f488e7))) (q (q (w 0x35d40dd8473129e 0x8a437582470796 0x984112828f0cde 0x11ce77d8f52848f) (w 0x263a3c1c55719ed 0x162c36a8b230646 0xb1c59b833308e6 0x1bac12388d5129e)) (q (w 0x19bc1148261071e 0x288c35d4247851e 0x64c477c39d0532 0x3dec2ab83330fe6) (w 0x219c380885d129e 0xc3158261048e 0x8a4147866f0bda 0x1cac2198666848f))))))) (q (q (q (q (q (q (w 0x27e45ee8379199e 0x98400184ed0b2a 0xb7c0dd8d748867 0xf7428683330796) (w 0x19bc11486eb09da 0x1cac306852087bb 0x10cc46783790b4e 0x894130800309da)) (q (w 0x1c146fe4247848e 0x2bcc36a8c108867 0x15b42bd833308e6 0x238c497894f058e) (w 0x345c40544738cde 0x22c452982ab1eaa 0x98423986331f46 0x8a41478225048e))) (q (q (w 0x10ca306c0030dd6 0x3de418e44338cde 0x10cc5ec8ec1010e 0x24bc2b6857b0afe) (w 0x147423986330c1a 0x8a400186eb09da 0xc761238225051e 0xdcc163800d1d25)) (q (w 0xf7406f895b0666 0x1bac276831d000a 0x834001862b04c2 0x3614785ed0452) (w 0x3df418ec4b71d81 0x1ac41558f551f32 0x18cc42b84e314a6 0x894123800d10c2)))) (q (q (q (w 0x18ac147866f1f46 0x8a4130838f0006 0x2a0c07d835e801b 0x158418880871016) (w 0x13b446a8b290a16 0x3d2a112c6eb0006 0x142c290855707f2 0x376c11486eb09da)) (q (w 0x1c14076858b0dea 0x6d40dc8620848f 0x1a3437a8247051f 0x8a4006862b044a) (w 0x2a0c7b242258006 0x20d45948311010e 0x3640018229001a 0x12d47474247844a))) (q (q (w 0x3d945418bb9010e 0x34114851d0622 0x1bd438280ed01b2 0x91c34686f5051e) (w 0x896001862b044a 0xc1128301085d 0x8a46c38b3904c2 0x2dc41264225801a)) (q (w 0x18b441542478f3a 0x18b445542619052 0x18cc46b428f8c72 0x2b42147c28f1152) (w 0x6d40dc88350d1a 0xf763758b9086bf 0x1a445418e8f182d 0x18e47f04433848a))))) (q (q (q (q (w 0x3e2a239c62b1052 0x2a0c60b86b910aa 0x91c12282ab0d22 0x13b428e83dd1c1a) (w 0xc4423982250c56 0xf760018229001a 0x10ca214c3110851 0x8f4155869115b6)) (q (w 0xa3c1ee80d91eca 0x147418884730852 0x8a4001862b0a06 0xf221eec225001a) (w 0x10a600d801f002a 0x15ec36d8ab91cda 0x3e8c7cb8f530ada 0x3411283dd03ba))) (q (q (w 0x1b6c38c400d8452 0x8a60e1886a844b 0x232416f81cd1141 0x98c36143dd8de2) (w 0x2462219c6410cde 0x3472239c56f0b02 0x25fc49544ed8b0a 0x1c1458489168c1b)) (q (w 0x21ae14d8c1e8ccf 0x23262b6857b1ae5 0x24c61d88fa5076d 0x8c401a826703d5) (w 0x99e143824c806b 0x25562f481df1499 0x256e2bb857f0ff9 0x25ce36d81b904d5)))) (q (q (q (w 0xf724c3c4930a25 0xcfc3b843dd9d6a 0xd043b84ad1866e 0x12241f94adb8672) (w 0x19d40b88b8495bb 0x2526685894882e3 0x2c2619d8f2d05bd 0x25c258fc6f11cc1)) (q (w 0x23cc7504b2188f6 0x13c2934b378b2a 0x3d8259cc11b060e 0x2d1e36986db0df6) (w 0x11e400d801f0785 0x14625b8c3ef07d6 0x544e1801f078e 0x100a4e1c4790036))) (q (q (w 0xf3e21f843d079e 0x70c0d4c1bd0351 0x287e1998a1e8807 0x100e00282c70805) (w 0x2e162b78581184d 0x3aa5c8c32506cd 0x3ae002873b0eae 0xb8227ac4f51d29)) (q (w 0x7bc4ff4bb98d9e 0x158c4b84c178706 0x694716887c983f 0x2e3608d8b8c99ef) (w 0x2c3c1998a2b0e31 0xf0c64b4cfd8306 0x5400f8479078e 0x37c43ef84dd0036)))))) (q (q (q (q (q (w 0x342e2bb89630bc2 0x33de685888919ed 0x19a40e18a6b1679 0x29ae6548715119a) (w 0x8a444a80d9167d 0x36c0708746967f 0x33dc58588d49a57 0x342c742899c99ef)) (q (w 0x33de67b886710ba 0x2b6a6b0c3f3192d 0x2c2c45f4d2b9a56 0x35d60068cf710b2) (w 0x112c4ad8df11ae5 0x2cf26c9c333067a 0xccc59e4dfd858e 0xedc14587889c07))) (q (q (w 0xeac7044e39876a 0x23da1d5c7890e26 0x41a47bc6d70db2 0x19bc1f2864d08b6) (w 0x39860f382fa88b7 0x39b636b86d9123e 0x3eda747c0e11bd5 0xb1c6ff497f92fe)) (q (w 0x12f477780a49d27 0x1a5414b81bb0e6a 0xebc199878905c2 0x34ec48a81ed06d2) (w 0x68415e8119058e 0xeba052c3131892 0x29214bc94f1f66 0x31a44b840a58dda)))) (q (q (q (w 0x1844279884b108e 0x7d40fc85c9080e 0x19a469d85270a46 0x2ae44a785571fca) (w 0xccc1a083391256 0x31a600286ed0e0a 0x20fc0e4845b108d 0x1d1c200884b0ee2)) (q (w 0x149c0fa81f906f6 0x1469d8915155e 0x116c7f24aaf8232 0x36c0708aaf198e) (w 0x31a458682e101b2 0x165c0c38119014a 0x235a557c2c70dda 0xccc6958ab9163e))) (q (q (w 0x3840d44c6991be 0x31a459e8b0d05c2 0x2e3427a81ef06f6 0x2944248d3b122a) (w 0x2abc46f81190b2e 0x1416386ed0e0a 0x29479087f081c3 0x38440285970232)) (q (w 0x23f440f40a599b2 0xc4c15e82310ca6 0x38641581b50366 0x4640708f211019) (w 0x296052882b0b2e 0x336a070cf731019 0x17242f985f70ac6 0xf2c1f284c310ea))))) (q (q (q (q (w 0x1fd42298455030e 0x21b46b480870ca6 0x100430884eb09e6 0x149c29183f9080e) (w 0x4642cb80051a76 0x2ae479a845a8353 0x18b4319887510da 0x6a47908838880f)) (q (w 0x1bb42cb8119080e 0x6a638280a510ee 0x155c3898cd70b91 0x19a41e58bd0880f) (w 0x1c4c13a85b888b7 0x225a13ac7350ade 0x145464681eb025a 0x24bc48b851319e2))) (q (q (w 0x5e434a86d704ea 0xa5c1d1835b0f12 0xa5e15e83131892 0x18a432384b50849) (w 0x640da81b906be 0x13ce7468dda8747 0x21c4e746118352 0xc4c1d748978626)) (q (w 0x190413148fd857a 0xf3a634c66f155f 0x17241ea83fb0ab6 0x1a42658fa7087a) (w 0x1a5c20343cf8c7a 0xfee2b78581171e 0x146c27d8f6f078d 0x6ec77783fb0a2a)))) (q (q (q (w 0xb1c17182e101b2 0x147471488350dda 0x202c0c383130666 0xaf441a835d0f12) (w 0xfec74688fc87f7 0x101e08c8f2087f7 0x148c17184eb1735 0x101c4274b9b921a)) (q (w 0x147471488e307f6 0x1acc337803487f7 0x335e3248a2f0626 0x3a563f684d70d6d) (w 0x3a6e3f484cb1155 0x25fc34683a301d9 0xe8e37a87050e3e 0x2ac627586cb1561))) (q (q (w 0x3982750c4f310ed 0x20444a786771c36 0x116a730c1b70026 0x245c2898b3306a6) (w 0x9d436b892f0e02 0x9341c3869502f2 0xd2c408886113e6 0x116e1d1835706b6)) (q (w 0x16fc2038297106d 0xc3c5a847018a3a 0x31c3808e1b1df7 0x15bc3828ab9070e) (w 0x116c4a786771256 0x3352380c51d0b7e 0x20447308e1b080e 0x116c55c87010032))))))))) (q (q (q (q (q (q (q (q (w 0x1c06382851d0b7e 0x386c5758efb018d 0xe8c38088611056 0x24ac2b787051572) (w 0x165c28e85bf08b6 0xaf418683ae818f 0x91c3698e1488b7 0xd5c4c08e0d044a)) (q (w 0x101c113884e8e03 0x1fb40d083b299ab 0x360c45883cf1816 0xda42b78581171e) (w 0x7b41fc83050e02 0x34ec293890d09ea 0xd5c44f88e5106a 0xf3e433890f1016))) (q (q (w 0x1acc6ea86910499 0x17a43208d63173a 0x213c1e788dd0cde 0x46466a88e3044e) (w 0x202c0c38357106a 0x24b21e7c867121e 0x147452482750dae 0x101c41c82ab0d2a)) (q (w 0x3682380c8150f3a 0x16fc3808c0b86d2 0x1c0642881190b2e 0x335643b8c0b1bb5) (w 0x1c0608c85970e02 0x2f0c0dd89271de5 0x249c6058a48924f 0x253c3348119080e)))) (q (q (q (w 0x1a4c3828ab910ea 0x2144495856f170e 0x4643808cd51902 0x321430344078b2e) (w 0x8f411f838c8e03 0xd6c1c38178924f 0x11e427c86e682f3 0xe2a605c1b70372)) (q (w 0x2ae2642c23d047e 0x2a5c59e4cd58db6 0x34ca54bc2c71f52 0x1c1c5b84d338b0a) (w 0x32a270acca91e9a 0x1a4c13a4e618e0e 0x15bc1cf83a71caa 0x3204497894f19c2))) (q (q (w 0xea468542758cde 0x147413a88d519ce 0xeac56a42758cde 0x39541268fab05ae) (w 0x33842b7834b104e 0x3204692892f129e 0x69468543a78cde 0x2cfc36e8a6a8753)) (q (w 0x14641e5888c8757 0x1c74535c6dd0cd2 0xeac1998ad58e32 0x1c521d5c22901b2) (w 0x2cf436e86cd18c6 0x2cfe0e18577167e 0xccc6738a6b0e31 0x15dc11480d9167e))))) (q (q (q (q (w 0x29ae36e85128453 0x8a259fcb0b10b9 0x3645f24c638c76 0x12ec35b4be58a32) (w 0x14623aac4d30eaa 0x3822779c6071e0a 0xd2e1a5878913e6 0x1f7a782c8891071)) (q (w 0x8a446e85ad1272 0x3c1659985771e0a 0x3f94790c5ad01d9 0x1c463888f051c22) (w 0x318e5fd8c631231 0x213a782c577165d 0x3cb646e8e110452 0x19d43888c631e0a))) (q (q (w 0x245c79647119666 0x1c463888b330aee 0x1fb4631c1a31a15 0x2f941e5843b00d2) (w 0x213c47188b10802 0x10cc663892f10ce 0x15dc65486dd19ca 0x395477d8fac9e0b)) (q (w 0xd5c49d8aeb0ade 0x17ca77dcc81104e 0x40c28c83cb18be 0x245c3348c5f8dd2) (w 0x3d2e08c8da09e5b 0x29247a6c58b06d2 0x1a5479686d71206 0x3b2796c8270f3a)))) (q (q (q (w 0x3a7c4678ddb1e9a 0x3b444674f4d8e0a 0x229c26886b10c8e 0x15bc3898e551e9a) (w 0x209c3ce86951e5a 0x320c55f4f2d9902 0x17cc2fa83cb0376 0x1152641c1030bca)) (q (w 0x367c3238fd700a6 0x27b425a8c83119e 0x19a437481031cda 0x3d3445384d1129e) (w 0x23347e98c150d26 0x24ac2b78e55108a 0x3bec4398f2d1902 0x30564668fd3108a))) (q (q (w 0x23d24e4c1191391 0x2ae436f88f58206 0x40c4404c8386ae 0x302a736c80d109e) (w 0x302e2bb8881165e 0x302c43e8a610fd9 0x1b5c36e84930666 0x32b448881830346)) (q (w 0x40c685892d194e 0x39b67368c0b8aee 0x18f40e283d50bed 0x209c28e829687ab) (w 0xa5c59f88d4852f 0x13a63c484e8852f 0x3bee439888910b9 0x317c6d0858b1205)))))) (q (q (q (q (q (w 0x91c34a89170cd2 0x2a0a62fc667104e 0x18e421788a7010e 0x4641b88c5f119a) (w 0x199c77d8311048e 0x2a0e43988cd104e 0x21c62fc4d108a9 0x18e421788a70826)) (q (w 0xe4a796c8cd0c56 0x6ec36682cd1636 0x1e1c7af8a6d0666 0x1ba46d0858b0b3e) (w 0x4641888f6504de 0x3bec081818506e2 0x200472a849f1e5a 0x222c54185850ade))) (q (q (w 0x320443988cd104e 0x160472a439391aa 0x1e1e70a859f8ade 0xbfc2068d890499) (w 0x193c33786db0e12 0xaf46c487889507 0x24ac4fd8ce69b13 0x19d44e149fb8aee)) (q (w 0x3a2c4e1c7df1222 0x15dc3ef89fb0666 0x22043f58eba93f7 0x3684444887c9b43) (w 0x3b042c98e7b07be 0x164e4fd85771272 0xd9c27c832504d1 0x32044958667184e)))) (q (q (q (w 0x15dc4338d0b0336 0x175a2c9c59313f7 0x270a745c5bd09ba 0x24b24e1c5770206) (w 0x6bc34a8b8f09f2 0xaac4e1865310aa 0x3aee2bb8e0d048e 0x15dc3ef8e8b170d)) (q (w 0xf12745c71f0a3a 0x1454079812f130a 0x39ec2de81eb09f2 0x24e44e389859d82) (w 0x3a2c27189630ca6 0x205438f85770a3a 0xcf408c8b9a9d17 0x202c43e88670b16))) (q (q (w 0x342c0cd8b2f0bae 0x2e6e59984d30aee 0x329c372810b07e5 0x15dc49681030622) (w 0x2e6e2338b9b0217 0x2e6c49c84b51d81 0x33c46b04b9b8aee 0x2c2c4284d618aee)) (q (w 0x2a0c70a4efb9736 0x3a060fa8e809507 0x7c64bc3c7192d 0x1fac5b88479002a) (w 0x19ec2bb8d4f0b5a 0x35a45c847eb99c2 0x24ac27c8269125a 0x6946f842698aee))))) (q (q (q (q (w 0x24b47dc4b918aee 0x66c25882d71206 0xb5e2d98df10bae 0x1a7410284210c51) (w 0x108626785d6840b 0xf1a34ec2991dfd 0x16cc7694eff88f2 0x29b43678aba9da7)) (q (w 0x38341234abb8232 0x3d367e88fbc9e5b 0x3d4e38a867b1ae5 0x27c2733c3131ccd) (w 0xabc3c449f183ea 0x3d7e0d28f889eab 0xe8c1c781a91089 0x6a44674f618a3a))) (q (q (w 0x3dbe28e83a3071e 0x23b413e8bc70f7d 0xf6c3a08e0b1396 0xb7c36780c1005a) (w 0x19a44a78333167a 0x3c5c6c585f5090a 0x3468685e50386 0x2332060c6ed0e3e)) (q (w 0x3d847b780c10352 0x14741d18cc7071e 0x121660a885c87b7 0xf6e38f83db018e) (w 0x36ac43c86ed13e1 0x3a8441c887505b2 0x101a3dfc88907b6 0xc043df848507b6)))) (q (q (q (w 0x27c21edc7bf090a 0x213a3dfc1c31762 0x16144054bc79616 0xe042918d2b1562) (w 0x247458589150232 0x247606c86ed1762 0x18ec0e18d2d167a 0x14747148b39178e)) (q (w 0x1df46be4ab1858e 0x2ac46ba477d81d6 0x2372558c3db05b2 0x2ac61ed8ab11616) (w 0xcf4405858515a9 0x34b459e80d90666 0x2b56163884f1c22 0x333c4f589b11b51))) (q (q (w 0x16545ee8379031a 0xf3a59cc59517c6 0x21f41e7c51d1c52 0x2ac41ed8e2d178f) (w 0x333e71688d4982b 0x396a60acc1507b6 0x158c2e74d0d95a2 0xa6c1cd4d7d8992)) (q (w 0x36ae6868da986de 0x92e5b387970495 0x20dc4298b3910cd 0x10b436589f89c17) (w 0x2ebc12885fb0bea 0x9bc4b88ad1073a 0x155c3cb8e0d048e 0x35f42e685cb098a))))))) (q (q (q (q (q (q (w 0x1fc45f1819316ce 0x2034425884f14a2 0x18e4374851d1076 0x91c1378d0c93f3) (w 0x155c2ad87971c1a 0x142e685cb098a 0x64c6be883511ca 0x27e428e880b1c52)) (q (w 0x27e40028b39121e 0x2ac460a8e0b121e 0x37d412549f987b6 0x1fec0c98e3f0b9a) (w 0x22c4487859517c6 0x21fc456883f10ae 0x305455883db13f2 0x1da40338f128497))) (q (q (w 0x9f434487bd0e7e 0x23cc3958a3f0b46 0x279c1b984f50236 0x23444458be31d3e) (w 0x117a2d1cfd3108a 0x169c2d1436d86da 0x305412588a711aa 0x38b446e424b87b6)) (q (w 0x31a125c3db0496 0x213c1edc8f10352 0x117e7168839101a 0x70c31d86111239) (w 0x2cf45c685971a5a 0x31c42845a3858e 0x117c2d1891d978e 0xb64063840688bf)))) (q (q (q (w 0x117c2d1c2d9178e 0x237222fce2d0496 0x38b443a882907b6 0x233a1edc24b08be) (w 0x92c47884850182 0x3f4c4668845104e 0x3061ed8873199e 0x83c41643db8602)) (q (w 0x121222fc6e9141a 0x121606083db1112 0x114453787071ca9 0xa6432386910e32) (w 0xe5c1cd88cf0666 0x217479683731dba 0x2114413824b0756 0x30446686e91fa6))) (q (q (w 0x23c61ed848511aa 0xa64228c64708a1 0xdcc76e839b119e 0x211412588f10b3e) (w 0x121446a80c11fa6 0x614400424b87b6 0xeac42e890f090b 0xeac2c284848757)) (q (w 0x23347e986e90496 0x30606083db108a 0x20e44278f61018d 0xd2c2008f928497) (w 0x2dc4315883f0757 0x3dfc42483cb07ca 0xd6c1ab8c691de6 0x1b0c36d86dd0e0e))))) (q (q (q (q (w 0xf6e406866f1952 0xf6c242c55714b5 0x13b43f8824b0b2a 0x92e060866f1072) (w 0xf945b883ab1161 0x3bcc4718fe90796 0x1c1c1ad835718d2 0x1b0c41a86db0dba)) (q (w 0x17b4499892f1952 0xf6e54883ab8cde 0x19bc4a78c690351 0x13b60c3880a8353) (w 0xf6c1d585850352 0x3eba0d4c5a3123a 0xb1c5c684f506fa 0x2f740b086ed0757))) (q (q (w 0x1bec39486c30666 0xf6e0d485951952 0x1adc42b8b1d1f25 0x3bcc4f9864d0796) (w 0xd6c63488111efe 0x1b6c361866f06ae 0x168e65487090dba 0x146435b84d716e1)) (q (w 0x6443ed81030562 0x19345d987da91e3 0x130c35b86b10562 0x3cb433188f10b9a) (w 0xf6c2d1881510a2 0x1bec38387250d02 0x19bc65486c30dba 0x388a1edc1a90b2a)))) (q (q (q (w 0xeac1708b8d17c2 0xccc5ee82c709ea 0x1f520b0c1610b2a 0x4c00c87ef0322) (w 0x1adc1608d63003a 0x2ae437d87250d02 0x16142ca866f02c2 0x6460c387f482c3)) (q (w 0x5862c286ed02c2 0xd5c408834b184d 0x6cc38088108757 0x1c9434086b71ac6) (w 0x2ae436d86df0df6 0x16042b7866f0756 0x171c26181610322 0xf6c2ab85850b96))) (q (q (w 0x3ae21d5c1a90b2a 0x1b0c36d835b06ae 0x5821edc66f1952 0x16542e585c70986) (w 0x98c43041618aae 0x1aca131c66f06ae 0x358c6638a570d1e 0x16040b08263140a)) (q (w 0xba47ea83db0ade 0xeac31586350c7e 0x304337824b0352 0x24d4528895282c3) (w 0x2ee20d4c6fb0a3a 0x38a454488ed0422 0x238c45884010876 0x6a472186ed0a3a)))))) (q (q (q (q (q (w 0x2f941e583e5198e 0x24bc2f682d918d2 0x1b0c1998ca90dba 0x2c1417985188353) (w 0xa641518e948497 0x92c5b88697073a 0x20d479688090326 0x19bc2f6893510ce)) (q (w 0x32a438386dd125e 0x32a2125c6c30666 0x1e0c0d4824b1456 0xe9a0b0c0c102c2) (w 0x320c59f88d504ea 0x20020d4c1610182 0x253c2c2824b9b9e 0x21cc060866f125e))) (q (q (w 0x932131c1610352 0x29a443942758562 0x58413188d50352 0xba60608ca90df6) (w 0x16144008dbb10e5 0x98c46a81a905d2 0x28ac55c42e982c2 0x21cc13188d505d2)) (q (w 0x30606081610352 0x3da20b0c1870fe5 0x20c22741a98cc6 0xba6535871884c7) (w 0x3021d3cc5b1021 0x39042b443ab8b7e 0x1466037813287b7 0x1a222b4cbdd11c9)))) (q (q (q (w 0x13a22d1c7250502 0x130c2ab86b90d22 0xfea331c5cd0b96 0x31c1e740a5814a) (w 0x202c0c38662818f 0x29432483a306be 0xaf44e8851d018e 0x207a052c3ab0626)) (q (w 0x292063c1b5112e 0x56c58640a59392 0xa443c4415b82ba 0x57605c83b7076a) (w 0xe8e180840710f9 0x294180861110f9 0x2964e480a50746 0x2b421d1c0f30f95))) (q (q (w 0x2f74587899b174e 0x21c32884568757 0x392c3ea43cf87ca 0x4c00c81b3036a) (w 0x3cba1fdc2bd003a 0x244c183836f06d6 0x155c19988ee880f 0x19bc382892f1572)) (q (w 0x1842331c8670c23 0x1b6c31446898c9e 0x2962cb80a48e03 0x1e0e24684890c01) (w 0x21d2404c6d51f59 0x21b2477c8770c5a 0x200a478c8750c72 0x18cc436491d8c72))))) (q (q (q (q (w 0xf24300493590ee 0x7c5b880150036 0x1acc3ef82c30962 0x272633782bd0c6e) (w 0x27e647186331161 0x28ae430863310ad 0x267441c822910e9 0x29465998d0b0752)) (q (w 0x40c5978e2d0889 0x29442bb80a51386 0x3f94222c0a50182 0x23344f8885c94b7) (w 0x29a646888cf108a 0x1c444958ad511b9 0x342c2bb838f19fa 0x217c74f885694d7))) (q (q (w 0x29a4535883710c2 0x29ae7f280a51666 0x1a5c6568183143d 0x270c0818d0b09a6) (w 0x15dc7968a6b0182 0x1a5e52d8a6b0182 0x287e0528a510181 0xabc3838fc30b79)) (q (w 0x28fa528c9811276 0x21dc60581f5070a 0x3cb45288a5b9072 0x15dc49c858b143e) (w 0x1a5c7f2851d0182 0x20dc59d87f094a3 0x2224768886094d7 0x2ccc5348e9d14d6)))) (q (q (q (w 0x16f2534cfe5014a 0x220427c8fcf082a 0x138c081892d1136 0x304535c5771272) (w 0x147434b8a5114d2 0x11540988a388d2f 0xfe440f84e312c6 0x8a440886191d3e)) (q (w 0x15dc37485e503ea 0x209c40688291056 0x29434b81b70026 0xea452d41319fca) (w 0x3042bb89390b16 0x3f940988655143e 0xe3c5878e6c8453 0x60c0818cad0666))) (q (q (w 0x29a42bb89630d2f 0x30409886550452 0x4c47168f048263 0x1c5436e892d0182) (w 0x3042bb81310cde 0x19d408083f28263 0x8a66738cad05d2 0x15dc0b84a398666)) (q (w 0x1fae5c887ea82e3 0x19ec16b8269170d 0x15dc670892b0cce 0x275619989d48ccf) (w 0x17e2528c0d9163d 0x1fac33345f98202 0x21cc11382968ccf 0x1fae0988297814a)))))))) (q (q (q (q (q (q (w 0x205477d8e8b0b25 0x42c23389c294b7 0x296e1d48a5b1387 0x271c25a8da11309) (w 0x24e47608e7b14d6 0x296c32984e302e2 0x14741d48d0b102a 0x1fac0988a5b8aee)) (q (w 0xe3c74283928fd7 0xcf45934393814a 0x4c41c987ea94d3 0xdc451c83968727) (w 0x28e668581830aee 0xfe4535c58b1d8d 0x15dc51c8ec11272 0xe4e1c987eb0262))) (q (q (w 0x3aea2c9cb9b0b25 0x522c9c5931736 0x24ca3f5c4d109b6 0x15dc3618e151b12) (w 0x3e8c337864f0bda 0x1e1c6c4894e9267 0x193c499887311aa 0x1e1e4448fa30cde)) (q (w 0x3e8c2bb8a831951 0x9a45b88ca69267 0x19f42bb892b05ae 0x11e464b4a3999c2) (w 0x3cc080801b16e2 0x24ac51c82d704d2 0x338433e867b0aee 0x4c4052878684d3)))) (q (q (q (w 0x92a16bcb0b0726 0xc4417e88731f7e 0x21740ee82270206 0x294098839305ae) (w 0x4c609883931266 0x1092125c2970181 0xa5e30f862100ba 0x1b941e58c0305f5)) (q (w 0x1c6c496851b0cd2 0x222412542d78206 0x27f21c9c0a510ba 0x1e1e53688eb058a) (w 0x30412581030622 0xc447df424b8726 0x2941c9824b1002 0x1c444fd40c18182))) (q (q (w 0x3b4c2bb892b0e3e 0x29467b81310182 0xddc1ca424b871e 0x92e1258a1e8727) (w 0x92c388ca5b0181 0x164c3ef847893f7 0x4c438f8ed31902 0x287e6ba89fd8182)) (q (w 0x164a51cc38f014a 0x304098871f06be 0x28e43258d750b27 0xe3c1258131014a) (w 0x9241b3424b93f6 0x271c38389850e32 0x138c76084b50b7a 0x15dc68589391d3a))))) (q (q (q (q (w 0x1b5c3258cc286cf 0x8145c349858dc2 0x1e7422283df1136 0x205443a86e905ae) (w 0x1b5c0818ca70262 0x1b744c084f90dc2 0x3041258577125a 0x92c34b8d0a85af)) (q (w 0x91a16bc2d70182 0xb5a123c79d15d2 0x91479644458e22 0x1e1c40546978492) (w 0x40c188815713fa 0xe3c16b824b0182 0xccc5334711888a 0xde42d38c4e8f0f))) (q (q (w 0x1cc09c805b0c52 0x1b841f684690402 0x329c7758f650dae 0xc44496810b16b6) (w 0x92c06081310aee 0x40c388844505ae 0xc44775405b8496 0x40c57889851136)) (q (w 0x92c16b805b0217 0x287a02dc0c10262 0x10c406080a50752 0x10c406089c300b6) (w 0x18e440f424b80b6 0xf1457742d79052 0x221444d80f3025a 0x15dc73d8fd512c6)))) (q (q (q (w 0xea42c9836687db 0x92c1f6862b0a3a 0xd9e09880c100b6 0x16c1b3810b07d9) (w 0x16e09880c10496 0x1c6a075c0bf01d5 0xbf436f86e501a6 0x34e1ab830f11ea)) (q (w 0x33da085c18516e5 0x92e02d80a50cce 0x1e743bd85ff0e35 0xfbc3e48b87040a) (w 0x13ec27c881507d6 0x329c36b86dd0dca 0x17a4081892d01a6 0x30412582d90aee))) (q (q (w 0x33da069c13100b6 0x29602d80a504d2 0x15dc49686dd1951 0x16c069838f014a) (w 0x34ac59e405b8182 0x65462b40a5963e 0x34e2d8852e8183 0x81646c81c31761)) (q (w 0x1852125c3d11a1d 0x7c3d842698c6a 0x14ba1b3c01b002a 0x65453043ed89ee) (w 0x197432d8de0888b 0x1ba41e88c0c8b27 0x199e3478af68b4f 0xd9e2b6857b06cd)))))) (q (q (q (q (q (w 0x34d2388cc750785 0x142a32ec65d0cb6 0xcc44f9477b93ca 0x7bc78e489b875e) (w 0x50e0a1832091eb 0xc8628d85f90a25 0x188430f805d040d 0x26161458aa68bf3)) (q (w 0x33c19281690295 0x270e27187de82d3 0x109a4e3c56d1271 0x5a40a58531002e) (w 0xc224f2c719064a 0x285421a49fb86f2 0x2cd24fdc9fb10da 0x296443349fd9496))) (q (q (w 0x7b44fe89fb10fa 0x1a5c35686a31b22 0xfe40a582250e3a 0x352c08780cf02d2) (w 0x1be407680ab0a5e 0x130c27e8d4d13ca 0x176c654819b1a9e 0x15b438384710bae)) (q (w 0x2f4446240cf938e 0x19a465488c301da 0x2c3c46541698e2a 0xf4438c833302d2) (w 0x21c445288c30c72 0x1c1c6a78ca9019e 0x342b685db0306 0x1c62067c9c70dd6)))) (q (q (q (w 0x270c3fe886f1b9e 0x176c3838d4f0336 0x33e067856d0bae 0x5a6437805b10e1) (w 0x270e0db81b90dcd 0x1c724e3c8e910f9 0x216a4f2c67706b6 0x1f1a4fdc859001a)) (q (w 0x287e02d89fd801a 0x4c00c8a39904a 0x16bc2104a5b803a 0x29861e88bd08843) (w 0x299e7ea8f4d198d 0x234a541c5af1945 0x5457983c3160e 0x230a544c01b003e))) (q (q (w 0x35ca548c8430c76 0x4f2553cc21001a 0x18a2558c10d0112 0x1be42978ad58dc2) (w 0x2bbe37b89ec95d3 0x4745588a9b0029 0x15ec0d28cab023e 0x109a558c56d0afe)) (q (w 0xc2a57bc4ad0036 0x246457982c703ea 0x15b42bd8f7d171e 0x14c454d830b821e) (w 0x15b40d285df15ee 0xe7c6094b1d8af6 0x2ac458e8b6b070e 0xc2c044845c873f))))) (q (q (q (q (w 0x16c400d801f002a 0x15ec0d2839f0b5e 0x2e3a1cfc56d0afe 0x14bc08785b116ae) (w 0xf141e382c708ba 0x6c00f80150112 0x15fc2bd81a51efa 0x2261cf86f90ada)) (q (w 0x2221cfc38513fd 0x35ca044c1a51536 0x16ac6f88e6509ba 0x3f7a558c1a50bb6) (w 0x2cf42468489160a 0x3940dd87f10a4a 0xb1c3798b0d05c2 0x2fea244c33306ba))) (q (q (w 0x38843378ad907a2 0x1c742258a571232 0x12262618df10912 0x39942448a670861) (w 0x2ac40d285db0b56 0x299e26e8c268913 0x176c6f885ab0912 0x2260d280891cca)) (q (w 0x39944088c2709be 0x6942ed85ab1be2 0x7b437c8af895b3 0xe147538a3f15e6) (w 0x2e3c23c83c50792 0x2e8400d801f1232 0x16c456c848909be 0x176c6f8858b0b56)))) (q (q (w 0x122628181a51cca 0x14bc37b86f90615 0x11e41e283c71cd6 0x17445d0801b003e) (w 0xc2e2b6857b09aa 0x7cc088833911fd 0x6f44ff8305161a 0xe1451281c10386)) (w 0x14945c782c701ca 0x16bc2d883671232 0x155c0d280050bbe 0xd9e2b6857f0af6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,67),(4,436884902144081949),(5,1044947826982289544),(6,712789),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,3689691127350883926025),(24,515044718053547161499015979150),(26,586853704731351957705168593062),(28,1031445275377049801),(34,32040076413534073967386652),(45,1744983),(54,653661659850430338636724617220),(56,1044945627757289607),(68,4564074539118966565404863647465616),(70,1031427680908943508),(75,574473397053909698367259582633),(76,69823350931504),(79,7933032307332180639879),(82,2150185501824244315472405742198790),(85,1108007568822427798),(91,436900846606229533),(96,436900845800923153),(99,106114214813768),(103,15101313243),(105,9408947486809692717254),(106,10133946418),(112,1044941227361370152),(117,3099179117818564100100),(118,140204511650014),(122,6678478045741919027240),(130,123709957939360),(131,1031441426750709908),(133,4362469405),(139,418870503634346005),(152,15436783703),(160,129757876101316),(161,4501284810151336230941),(164,12684107808),(168,125908377288837),(171,123707206213789),(173,51130847731741),(174,515041393802709141946427908232),(176,810733701343641633),(178,102265387180181),(179,17114300509),(180,117660629762112),(184,123709353992393),(186,8412728707044791787668),(188,1148553157863252130),(200,864776896872185889),(206,7121298999746992775313),(212,103908144218140),(213,954875284611965093),(214,869299194305052829),(215,127558449995952),(216,140204511649982),(231,10773132750418941878276),(232,10773348923201055662084),(233,995408780232728640),(242,810742502202318980),(243,1026915284316102788),(244,1026919682362613892),(245,1026919682631049348),(254,905332389907341448),(258,8412237773999182356521),(259,95668787273862),(260,126455515512999),(261,126455515504774),(266,119989023840511190087385094),(272,3837251556495415623687),(274,15235514556),(275,117110941851817),(276,8412728728488288780476),(285,32038895677780574146494492),(288,11073396756),(291,990891435502117026),(293,3837377684775725768740),(294,102266259734690),(304,126459139350633),(305,936859236700815505),(306,125355601207437),(307,860289795288826018),(308,495452590436827177),(309,1126020865940897954),(314,837766849014022289),(315,57181517258799),(317,3355828239),(319,959379434061930644),(327,126459139653737),(331,609138438975003871660595593416),(334,4362461201),(336,144294679032498808326202026140991415001134),(339,32038895664264827462058000),(353,14295900365),(356,2150158270771006118239079124811820),(357,140203236565158),(363,125357748674665),(367,32988905898004),(371,900801844728102964),(372,120960574849212),(375,3837377684775725842509),(383,1044961022799356073),(384,6510272577),(389,557139818762996145946979795089),(398,1076484019892854953),(399,522471438348148774),(400,70126147137343280272277672),(406,106115020243101),(407,1148553159809392795),(418,32038784983802034472189980),(420,7121271971552024608925),(421,8707800065325808459938),(424,1144040764491153513),(425,1035953270701236276),(428,77076142272404161106804893),(431,127558852305022),(434,103915527094429),(435,557139818762991638498255740981),(438,571992890763640861),(447,8523595835),(451,1148524020670759074),(457,571992890830880815),(460,2353017036080757928150957761601568),(463,8523259942),(464,110621361574201334557949990),(465,9371905338087692075134),(467,103366442377268),(468,15101239489),(469,14905541220391402602525),(470,4280086028997496553522),(476,80273342496835),(477,8560302676679113359536),(478,97315302416444),(480,224307217989731),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,1031441426616492201),(490,4280099542543949438981),(493,262471399174598936929398964252),(494,8194355953691415560143200380420102),(502,1108007568553976006),(504,17613995112394178188941906138840055814),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(509,869295894494994448),(513,2150150837085292667578302660231172),(515,2150187977402091431328198667976710),(516,77077581321123687510220962),(517,12027664488512367419398),(518,102266461036706),(519,12027736550504854511622),(528,1013430876867518665),(530,963883583378350214),(531,1035941177416278150),(532,124809201172684),(535,1035953273654026336),(536,125357748715625),(537,1040457422769389736),(539,1126029663510429853),(544,954878033323925636),(545,70126147164355531113824388),(546,436884902009708561),(549,123708816982176),(552,127007486189744),(556,1567305453124837404),(557,869299194305093801),(558,524944913231458390017005650052),(559,4058770141607484596265),(560,9076843046387410395302),(561,8302025743298712887456),(562,15053020595190753755202),(564,923326993851793540),(565,131398552559657),(566,262472305979671133941301526556),(567,932334193106534532),(569,995412629463040040),(570,986377388634980484),(571,31435797989182994966487072),(572,119860593524899),(575,3837341644433029382212),(578,121502545199133),(580,557139516531500706044749086805),(586,936859236700815493),(620,1013429776953188485),(628,120959232491682),(630,1144000075715584033),(633,140203235401781),(634,6308945939),(647,50583239688212),(648,564567458740417980668178595976),(652,6789122477538799657095),(658,981897982155915292),(660,8781695141207319584934),(664,122060220711062),(667,1013428127551529110),(671,882804489857040436),(672,103911633887268),(679,122608030015634),(680,1031448024156020871),(681,7674714826158011170952),(686,1148524019194282141),(691,495453140528185385),(692,17046528094),(702,123709957996737),(705,905311496099233937),(710,1108012517094449353),(711,122408425186410819356295234),(713,58830784634918),(719,1008927826861736032),(721,110621398517228527652814911),(722,1148544912062988341),(723,481942341511979081),(745,981890832444645522),(748,418870503634501661),(755,756685010740740136),(757,15436906723),(760,761196308023378065),(764,74357719601440902301991080),(766,70427788251393435828002964),(774,1148544913338015906),(776,9408884438606012751904),(782,1076488417469587590),(785,1071984270166769830),(787,125906229469331),(795,1062977069368484009),(811,436884902143926289),(814,58830784897094),(816,1148524019194282144),(817,574473395872984758492609282080),(818,123708548390981),(819,9076843046387611984070),(821,200118431940684),(822,200118431744044),(836,9408870894821781807136),(837,1648386740299874350),(843,14765482165),(846,797212457570738214),(847,1144045712428351662),(850,9408947469215426060450),(852,9408947491206262562978),(853,127557309145264),(855,53330676531260),(863,3726625148993387438100),(864,13429698115552707969092),(865,15369732284),(896,9261373541367915528358),(897,4422080338314117699579800034803847),(903,9076816018191502762162),(904,574467049787519346940505636998),(922,140203706269886),(923,85771571437601),(924,436895897461628957),(925,1751936540138848260),(926,4280081520999218257940),(927,1769950938648330244),(928,1787965337157812228),(929,869298094524981415),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(933,4280131071041755308100),(934,2656412220204165152772),(936,3350793),(937,436899746289295377),(938,8707876633667238756512),(940,69823350833169),(941,3350811),(943,3252517),(944,1013424278723928224),(945,3350821),(946,1044961022799741101),(947,252559716987521837668862312452),(948,1769972931565568044),(949,14352044320389790793794),(950,1783483730447679532),(951,14499618272979467206722),(952,1819512527466643500),(953,1842030525603495980),(954,1176501089039917271056484411686916),(957,4280059002999605207060),(958,1182081066944954317904660119170084953718407174),(959,3350845),(960,9371761227297125597280),(961,1044961022799651021),(962,262473514794756239832910438404),(963,103914653884478),(964,106115557081250),(965,140204243214558),(967,3252551),(968,3318087),(970,140202497974429),(971,14942340130748496445506),(972,14610298737421724516418),(973,99515802632276),(974,103915996954786),(975,105015239254048),(976,262470492148165809933201719312),(977,17614238548355979832402798062946484240),(978,3318097),(979,16040058977),(980,10805059644),(981,262474119626695511910847709250),(983,15101313169),(984,80273342496875),(985,1026900988382969956),(991,4280113056093489766441),(992,900800198816596040),(995,954843394345042004),(996,864771401797632064),(997,1143994578694602878),(998,963850593599782998),(999,1035908187637710950),(1000,1008886589873487968),(1002,657604719426961424),(1006,114362699776169),(1007,14698586312),(1013,119860794826885),(1020,810728206269186100),(1028,140202967949502),(1031,123709488275604),(1033,13758898333),(1035,1044958822098567304),(1036,69825498579009),(1038,9408947493955041632418),(1041,9999654948),(1046,60480052568102),(1048,55617081739906142700634246),(1049,56631627014151),(1054,1126002173572137122),(1062,68916815457832183499653268),(1066,1071980419862626473),(1074,722988418703555085364703068164),(1077,571992889958408224),(1085,995348848862035985),(1088,1148541614333116564),(1090,127008694149255),(1092,5839003701),(1094,3984965149812410720297),(1096,35062686146492527439945764),(1097,120960709206197),(1098,3837377668281373466665),(1099,110513871986854),(1100,292763115253374996),(1101,619028357324096069213833412762),(1102,125357748199465),(1104,19275956037725488262696618093675855876),(1111,9408947485158948569250),(1118,11207688245),(1124,1013431426421997652),(1129,1040455222471213252),(1133,123705862881296),(1136,1040445876622377156),(1139,8412706195644597207197),(1140,4362567712),(1141,4362567709),(1142,463922444504809545),(1143,1035953271506542656),(1144,1026930679089012800),(1145,69825297276990),(1146,262463237744544753136515039236),(1147,74659582035878196991664296),(1148,1148536116574019782),(1149,468430990793293846),(1150,106115624304809),(1152,19275956037725488262696618095085256710),(1153,140203706269907),(1154,1031441426616492168),(1155,1148548761964372158),(1156,8254898198),(1157,8523595798),(1158,51682885394454),(1159,14295670941),(1160,129757137772692),(1161,4161183766),(1162,5838979125),(1163,17114693852),(1164,981897982156013608),(1165,1148539965200285846),(1166,1026906483994468380),(1167,959382182841196677),(1168,130304208306228),(1169,130306355789908),(1170,16577822940),(1171,17047216301),(1172,495453140528439366),(1173,17114562748),(1174,120960574963893),(1175,17114636508),(1176,8117436690526727585952),(1177,125909182619817),(1178,1035937878343753792),(1179,274854729019115366590001463342),(1180,123709958095049),(1181,140202498072757),(1182,64987179143083960426365063),(1183,35062686146501874832449572),(1184,127558718603460),(1185,8707894651363880632489),(1186,1040449725517078678),(1187,3557064724),(1188,574473998380395573308752715798),(1189,436895897662758932),(1190,1013427028241260745),(1191,17114693820),(1192,125908377215123),(1193,69827176415297),(1194,8560329707623531487365),(1195,81919253839900),(1196,1112492474403037332),(1197,123709889871900),(1198,833251697265803292),(1199,7822288786995836600404),(1200,869298094524932256),(1201,123709823721632),(1202,9371648620262064889941),(1203,137453718962285),(1204,15839232179),(1205,101709120962600),(1206,1143996227424780340),(1207,137997232881726),(1208,262470492037476332793191841836),(1209,124809335267502),(1210,101167217746067),(1211,959370087072440467),(1212,869299194305118377),(1213,7933005284632488460420),(1214,70126220964851422269546664),(1215,140203236270242),(1216,137453719003317),(1217,120960709206164),(1218,869295894897680544),(1219,1067474072261771469),(1220,125909182521477),(1221,5838979122),(1222,137453718904989),(1223,140204243140798),(1224,117112082505876),(1225,1044947826982305928),(1226,7121271974299998355604),(1227,14765629628),(1228,13758857373),(1229,69823350833184),(1230,810736450055700532),(1231,954851638131720256),(1232,963858837386477632),(1233,8560158546095726952584),(1234,10133970997),(1235,4280113056093489889316),(1236,88521222914112),(1237,1044936279962443912),(1238,14765490285),(1239,1013396237888684168),(1240,69825498669118),(1241,130857454837968),(1242,522474188402360356),(1243,999920078253867162),(1244,137454054645948),(1245,123709957996749),(1246,522464290582978580),(1247,71335183677961894102442152),(1248,137454054449309),(1249,137455463973027),(1250,9224371956933029240979),(1251,1144019866924580896),(1252,8560320691627311505577),(1253,463926292795432998),(1254,8560158546095726968968),(1255,7416460413525734768776),(1256,106115221553309),(1257,74357498235995219993215048),(1258,103914653884464),(1259,292768064196575261),(1260,4362567728),(1261,69823350849574),(1262,7121289990348647751840),(1263,101164196749333),(1264,828750302903599237),(1265,1031448573777617060),(1266,14765531309),(1267,69825297129494),(1268,4685936918815998222377),(1269,69825498456112),(1270,140204243271902),(1271,32039670540121858879045636),(1272,35062759946998865365213225),(1273,106115355779234),(1274,63775701377060),(1275,9408708773487171616928),(1276,1144040762612105321),(1277,117661972725812),(1278,954843394345042007),(1279,4161183782),(1280,69825498578976),(1281,3984965149814021595204),(1282,1031434828539986082),(1283,3837377660034230853670),(1284,69823350874150),(1285,1108009767845642418),(1286,4280131070491999150116),(1287,436895898602479645),(1288,8523825246),(1289,32946032786859614732861444),(1290,8412616123095850721344),(1291,869299193499615293),(1292,130857454665901),(1293,1148555905367113890),(1294,97311141625888),(1295,80273342496855),(1296,454914145604223049),(1297,114905475416096),(1298,414377898519330836),(1299,9076816018191838306482),(1300,8412616116498780954676),(1301,1035937877538447412),(1302,81919790981188),(1303,1040433780048076967),(1304,436899746289025041),(1305,495453140528119846),(1306,8523265057948307865736),(1307,382843355278901268),(1308,963859940253941892),(1309,8117414157133615865989),(1310,6789108966739917545608),(1311,69825297104934),(1312,4280081520999218651204),(1313,436900846605959197),(1314,122602056810528),(1315,5839003686),(1316,140204243271870),(1317,3557081110),(1318,8560320698775009263749),(1319,47833453846550),(1320,671091873372586025),(1321,125909182521520),(1322,936841641964216462),(1323,981897982156275784),(1324,4362510374),(1325,1753251),(1326,1108007568553975958),(1327,4280027476153818316805),(1328,35062833733975160203681865),(1329,140202833731774),(1330,118211795779732),(1331,8302016732800855998516),(1332,35738289086493),(1333,14965989446),(1334,5839003698),(1335,130857454641328),(1336,101167217909933),(1337,1013420430366113928),(1338,631419243840446821342454792354),(1339,9076811512392852299974),(1340,1108009218089869510),(1341,3837377677628094578708),(1342,122604070322238),(1343,10133946421),(1344,454910297112125460),(1345,1013428127551529120),(1346,8412562077158187901096),(1347,314470321470415540720478142508),(1348,557138912068617926376649146470),(1349,9076870068535266418854),(1350,140202632405182),(1351,101166278246535),(1352,1026938374059794518),(1353,123708817088672),(1354,35062243352584862363623495),(1355,1125956538469883945),(1356,123709957988512),(1357,123709488226464),(1358,905324690909929605),(1359,9076870067985173766183),(1360,101165808402565),(1361,117107921231941),(1362,101167217803421),(1363,981902380739707084),(1364,990898033243103380),(1365,56826302738922006259580996),(1366,69219120677184240144949404),(1367,8707903660211597377704),(1368,8302025743299048382548),(1369,846777897163235461),(1370,126457259827241),(1371,9408879931166014644392),(1372,16779092156),(1373,56630687899713),(1374,9076843046387410083975),(1375,117112082825397),(1376,118209647952019),(1377,9408911461310067622054),(1378,1022420481855627428),(1379,887266306565939208),(1380,1022418282630906004),(1381,8781690634858913120422),(1382,118211795779765),(1383,60480052568105),(1384,14905446628856040898589),(1385,1013430327111630998),(1386,9076870067984168173734),(1387,1040457422433992870),(1389,14905446626656480772125),(1390,1026935627428962436),(1391,8560329696077853819015),(1392,1148541614467727510),(1393,14362534021),(1394,468430992873930790),(1395,129757137567867),(1396,8781690632659889864870),(1397,1148524020670832802),(1398,7859218300092588294291),(1399,140203706269911),(1400,123709354033300),(1401,1035947774888738918),(1402,1148544911525945506),(1403,8486484173537817460935),(1405,959382179284066437),(1406,1071984270032773325),(1407,14315123785353289572356),(1408,9408947485158747242658),(1409,1130533264211607716),(1411,65894390187793823386845316),(1412,292763115857379348),(1413,8523538485),(1414,4026966036),(1415,69823350931488),(1416,959359089606967336),(1417,936859236700594312),(1418,1026923531727184040),(1419,571992890360987677),(1420,15302557813),(1421,157908300264026684373581145366796356141092),(1422,42207654377520040064732382119121551528),(1423,454892702778335252),(1424,507587455961990950708201242668),(1425,1148553159809433786),(1426,9371972920119111884869),(1428,1144039663100477545),(1429,1026937276695650388),(1430,123709958095055),(1431,140202833838287),(1432,7859263343234412232836),(1433,15302295669),(1434,1026930678283706420),(1435,8560329651540653170750),(1437,4362510365),(1440,12012994582),(1441,7047444454062500708488),(1442,846777897163571333),(1443,9261310487120478986302),(1444,1031432073048924180),(1445,6087948019062310453316),(1446,465521072037195040879723323460),(1447,382843355748802580),(1448,9113718496494001496232),(1449,8412706192896019570856),(1450,69825498677280),(1452,1130538760830238870),(1453,1026937826452086931),(1454,53332421550112),(1455,121502545199169),(1456,8707854090377985540253),(1457,69823350874134),(1458,522470889196527684),(1459,572010485097168925),(1460,572010485097603104),(1461,140202632470718),(1462,3726625153942532038697),(1463,617050326775963684),(1464,1031444175731146949),(1465,4362469408),(1466,292758717542432797),(1467,468430992672604201),(1468,468430992873930793),(1469,8523726945),(1470,1049465172316979241),(1471,1031442526463713481),(1472,117112082702493),(1473,1148536116574019785),(1474,995412629463138356),(1475,981897982156210240),(1476,8523227183),(1477,1108007568553951255),(1478,47832111587335),(1479,1144034165945630846),(1480,123709354008769),(1481,70126220825214540153864254),(1482,8523620411),(1483,486445941139210276),(1484,53331616145440),(1486,15369470139),(1487,35737282281494),(1489,1040453574143393993),(1490,121510061416542),(1491,69825296998447),(1492,8707800048278948495422),(1493,4021795574921199894572),(1494,4021795574921199894577),(1495,490934144717955118),(1496,522476387627212836),(1498,1062977069368598703),(1499,468430990793490473),(1501,27491079413798),(1502,468430992672219143),(1503,3837386693622905561120),(1504,129757070459037),(1505,59380540940324),(1506,262473817100029646078455365636),(1508,3837386691975785865248),(1509,4094124070),(1510,200118431785009),(1511,1148545463832150192),(1512,4280131071041889673284),(1513,869298094323564692),(1514,140203571814581),(1515,4280113054993441464356),(1516,7379508363184359145493),(1517,4021809092317285990449),(1519,69826371149918),(1521,69825297129531),(1523,981897982156251301),(1524,140203236507838),(1525,1071983720276877513),(1526,1148544913740849353),(1527,468430992873545735),(1528,103908211408928),(1529,572024229395554336),(1530,108312969494662),(1531,3837359656632179630088),(1532,468396903785209861),(1533,1026940575633997924),(1534,1040449725718405270),(1535,9076798001594171441302),(1536,118207567093831),(1538,119687567288493310613225538),(1539,1144030860094988372),(1540,468429892288651341),(1543,69826370846779),(1544,140204243165391),(1545,17114300589),(1547,69822545518633),(1548,121504558489632),(1549,12064648055249806393410),(1550,14905446628855839596585),(1551,17614238568165740544017971682778382365),(1552,981902380337037398),(1553,21103644601263457654040081686669410348),(1554,129757137567931),(1555,981897982156111924),(1556,468430988847120392),(1557,1819515279198765102),(1558,9408947493956988100806),(1559,56631627472937),(1560,1148544912331448496),(1561,9408879921819226218658),(1562,1040453574143418569),(1563,113261375807631),(1564,8560329699926614810760),(1565,1040449725382860936),(1566,8412674679794329354372),(1567,70126110207819738898407560),(1568,1071986467646464175),(1569,89618654216292),(1570,106113677393948),(1571,123708011618480),(1572,9408708773486366310560),(1573,1819512527936544812),(1574,106115020169376),(1576,121502545199136),(1577,77078245480477032680317118),(1578,71335183686950952019296418),(1580,123705863176220),(1582,7822068058931142991945),(1583,1044948926493933704),(1584,1130504673687797908),(1585,15101239441),(1586,70126220933327874010955926),(1587,9076838533990616055943),(1588,1040457420689014952),(1589,968391031363379333),(1590,8560226111637156855941),(1591,70126110207819738898301060),(1592,609129975534914265385565995140),(1593,70126220951342272520454278),(1594,1044949476249747589),(1595,70126110207823587592184006),(1596,468430989316923428),(1597,999917328064299046),(1598,8523395679379461947524),(1599,1148555360443285679),(1600,17114505421),(1602,12886466733),(1603,3837359659931050475552),(1604,905324690909872263),(1605,1108007568553951303),(1606,1067478469435760772),(1607,12027664488512367419431),(1608,56629211316271),(1609,56628204453895),(1610,468430992672694351),(1612,140202431144134),(1613,5922750837791199965689772211765252),(1614,1076486768202145926),(1615,1148545462221480112),(1616,1144032512986611838),(1618,905324692319240325),(1619,123709353918612),(1620,16779092188),(1623,1026944423052091560),(1624,3837377677628094857224),(1625,609136020865038158979241525385),(1626,1044961021591658672),(1627,8744279165676485886020),(1628,8744279165676620128324),(1629,56629211340841),(1630,7785431311700773118084),(1631,609136020496080754009288392838),(1632,1004356048922083357),(1634,6510272597),(1635,126457260343401),(1636,572010484694515741),(1637,101165808386183),(1638,869298643205947420),(1640,129757876101284),(1641,1108003720128938134),(1642,15369789628),(1643,589329281287204736637259317417),(1644,140202028310685),(1645,4021795574921199894565),(1646,19276016979050135353452984489724117058),(1647,10810269458237556883522),(1649,35062686146509021792247844),(1650,1031445275242807497),(1651,129757473317052),(1652,1062973220607885481),(1653,454914145604149268),(1654,126459138875433),(1655,869298094323605664),(1656,120960574963845),(1657,7268863942938726662278),(1658,71637415128354257066598598),(1660,959367887847833764),(1661,108314244595845),(1663,140202632265903),(1664,990909029500035205),(1665,53332153114653),(1666,1144037465621381325),(1667,69823350874141),(1668,1013431976714305681),(1669,15101239456),(1672,4279937388216808874004),(1673,382841706011574301),(1674,522464290381668381),(1675,46733606690845),(1676,122060220784775),(1677,138003609215111),(1678,129757137608861),(1679,123709488226439),(1680,1040449725517054102),(1681,123709823385745),(1682,140203102052525),(1683,7379526384728821727260),(1684,905324691513852052),(1685,262463237855265752723526688774),(1686,55528894308372),(1687,905324691513933974),(1688,522446697188958253),(1689,137453249241245),(1691,1013431975841890449),(1692,1108003719927685270),(1693,51682885287958),(1694,628947897160025246942979834006),(1695,76775866352539395421782166),(1696,455616342612931225477283119236),(1697,117112082899092),(1698,53332622934081),(1699,292768063391268881),(1700,1013427027905642644),(1701,1108007568553951367),(1702,123709756727450),(1703,123709958095041),(1704,53330676531248),(1705,6510092336),(1706,35737684910100),(1707,127558718603428),(1708,1108003719927357575),(1709,123709958095005),(1710,9224398978529518723204),(1711,130305551278212),(1712,8412728724639796789448),(1713,1031430430157840546),(1714,522453294459887636),(1715,118211795853513),(1716,14295908509),(1717,14430150813),(1718,1148541614803312848),(1719,959372835851313302),(1720,1031445275242733749),(1721,981901280825409620),(1722,139650057109591),(1723,1108007568822427783),(1724,127008023060627),(1725,7563957791726800871560),(1726,436891499951816733),(1727,123314344747336099095494722),(1728,140203101954205),(1729,127007486189734),(1730,1062977070777794597),(1731,15369412777),(1733,463926291520200745),(1734,56631627259945),(1735,9408911461862038323398),(1737,557138911957730230371707494453),(1738,314468809833471633322033012780),(1739,887308094182588581),(1740,63778855731250),(1741,1148539963656544435),(1742,15089819494550180372486),(1743,1148544912062988454),(1745,6789194545579406041221),(1746,53332622835729),(1747,53332622778385),(1748,35737282355232),(1749,14905446628854698606621),(1750,292763115857453076),(1751,14295474323),(1752,69218419633349396719222920),(1753,6308945958),(1754,69825498603582),(1755,103912372183072),(1756,69823350931485),(1758,1040457422434017446),(1759,53332622876701),(1760,69825498677277),(1761,69825498619933),(1762,1013406682913554568),(1763,262470492148165807733977137168),(1764,1148544913942175945),(1765,97317584117822),(1766,17114439868),(1767,12684107805),(1768,123709488275637),(1769,56630687711273),(1770,1044961022799421613),(1771,1031442526463664276),(1772,68010231742055506131550248),(1773,17114652862),(1774,70126147164364328548991125),(1775,1013416031782633648),(1777,617050326306177060),(1778,9076798001593970114583),(1779,1031430430090764457),(1780,1130524467044843668),(1781,454892702778163205),(1782,8744279165676485640228),(1783,905316444572663956),(1785,90715413979165),(1787,114905475432480),(1788,869287647553683589),(1789,56631627399206),(1790,55529364168745),(1791,56628204609558),(1792,995401077208121372),(1793,851235858467405865),(1794,13758931132),(1795,995412079304810661),(1796,1062963875161702575),(1799,140202833797265),(1801,954862087519248519),(1803,1148538315932745878),(1804,2550317075),(1805,140200686035113),(1806,1918587496001439842308),(1807,1031448023216472260),(1809,2576128482901506729126833940480006),(1810,436899746758762513),(1811,7121271967703197057160),(1812,139652338819167),(1813,1144031959606591520),(1814,1040471),(1815,9408852905719624155286),(1816,122060220457095),(1817,122060220211335),(1818,1040455223679312073),(1819,69826370846742),(1820,7121271971551554846880),(1821,454907547729051716),(1822,74357719601440902302277839),(1823,53332622811168),(1825,69825498456124),(1826,1144037465621504206),(1827,2150190453584585906418744278794244),(1828,8412679160296561352741),(1830,6789194545579271716903),(1831,2150158272886700134584118252052486),(1832,1071984268623061157),(1833,19275834343267866352692088810019897350),(1834,1008926177124515936),(1835,130857454641353),(1836,3136216737647807332357),(1838,495453140527923222),(1839,8707872125669363646620),(1840,15369732315),(1841,15839494323),(1842,123709823779009),(1843,1148541612990996642),(1844,999917328266281095),(1847,454899300049502253),(1848,8560329705974398263431),(1849,1918587497101152796676),(1850,69825297096763),(1851,3837197511650619736100),(1852,262470492295739760873408970758),(1853,120960574890117),(1854,8117526773515532419205),(1855,69825498677328),(1856,56630687735849),(1857,108308070047764),(1858,8523538497),(1859,101165808386071),(1860,9076870068535266394151),(1862,12818505781),(1863,454892702778236933),(1864,3837251556495415607313),(1865,56628405936150),(1867,9076870068535266394247),(1868,140203236565190),(1869,8486403073003550941265),(1870,15101141149),(1871,463926292795433001),(1873,56629009989673),(1874,56628070391816),(1875,56629010014249),(1876,101165808377992),(1877,53332488618001),(1878,123709823770781),(1879,463926290513526825),(1880,436895898468089885),(1881,123709823721629),(1882,14905446628856040955950),(1883,1026942217787015196),(1884,71335183677961894102401192),(1886,468430992672546863),(1887,125907571867812),(1888,123708548628649),(1889,69823350833181),(1890,968391030222250120),(1891,6308945990),(1892,1062970470016762013),(1893,7342691439533838475398),(1894,60150036978055297937506438),(1895,125908846911645),(1897,140203236532431),(1898,123709488275652),(1899,123709488275589),(1900,3394583752918373408805),(1901,129757473112221),(1902,4685941425714160476201),(1903,10773132750418941878293),(1904,12013199425),(1905,4280113054993776877613),(1906,15089914069593136472110),(1907,1044949476249747601),(1908,4685941425713019625513),(1910,212949263467218831024366600196),(1911,6789194548878142374023),(1912,16779149373),(1914,122604069830694),(1915,572013783833624617),(1916,35738154827793),(1918,69826371108929),(1919,65894242622850078675615876),(1920,427877702889340951),(1921,828750302433910919),(1923,8781460923787038720052),(1924,38551344276935608183937848676646142020),(1925,4161232934),(1926,122407539720160235898421252),(1927,1643872141999194156),(1928,2150098845719447346883892655210500),(1930,3837377684775725506565),(1932,287233524912201913119432843296),(1933,69826370871355),(1935,869299193499615389),(1936,1148555359436939483),(1937,46732801286149),(1938,15839494205),(1939,436895898468458528),(1940,140202632265839),(1941,88519209394236),(1942,120958427185314),(1943,262474118076930293647676858374),(1944,468426593351049284),(1945,14905541226988472623148),(1946,12684795957),(1947,990909025943101573),(1948,129757473153181),(1949,69825901010985),(1950,1040453574143418518),(1951,554003234286264358),(1952,2251609936497483573855380341899308),(1953,35062686155517870314504269),(1954,959367885767114885),(1955,4279937393165282484265),(1956,8781713125361339580448),(1957,6308945982),(1959,2576121063724932449364843182899244),(1960,7121298999747663904928),(1961,75566313325611861411479636),(1962,106115557105826),(1963,1076417492458979369),(1964,2150098845719558045365482201071620),(1965,137454323081373),(1966,6789217066326187851933),(1967,123708548587689),(1969,611612505554079163135789801636),(1971,495453140528414767),(1973,1648378493358686247),(1974,69218825511269061470003365),(1976,125907840344228),(1978,8265145769249046364316),(1979,75869172023864364499280034),(1982,1013431426019131444),(1984,1062975419631083653),(1985,1112516666678870180),(1986,31435871780652443064893447),(1987,126455716831366),(1990,123709823754400),(1991,1044936280432255139),(1992,1130531065188163753),(1994,2150175606465360032561456377667590),(1997,32038895677780574146437148),(1998,32038895686789422668619804),(1999,5354813651073422274213364413546500),(2000,9371648620261259255829),(2001,15369314467),(2003,3837359656632179826705),(2004,486445391383273513),(2005,1148543812014432418),(2006,140204243017918),(2008,8228243265655498244148),(2010,851279296895164548),(2012,7084410015749225414812),(2015,117110337872029),(2016,120957957324957),(2017,1044948926493753519),(2018,1148545463832027298),(2019,8560320698774204096645),(2020,105010273099817),(2021,125909249630404),(2022,129757942775919),(2023,1044949476249747591),(2026,11275624553),(2028,1148541613930782880),(2030,6789163017631221293095),(2033,1026919682362122292),(2034,126459139391593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c45778ae91639 0x2240da8479095a 0x15ec28185d10616 0x3df2185c4890ada) (w 0xc2c2ef83670b5e 0x222185c1a50912 0x232441085af1a6e 0x22618581a50aee)) (q (w 0xc2c0448d0b1561 0x16bc69b4089834a 0xd5c1d38d628617 0xb646238caf061e) (w 0x2b4c00f40898112 0x384c0868125084e 0x31341d48d4119ae 0x27444c28245047a))) (q (q (w 0xc4c15483b50526 0x10e21b3c1a50112 0x2c3442b88591452 0x1b6c310862b0c8a) (w 0xedc1998985189a 0xc4c15483b50526 0xfe438a84c3034a 0x18449285351966)) (q (w 0x43408e8ea909fe 0x15ec73282c3091a 0x274462680d906ce 0x69404483130552) (w 0x47448987f886cf 0xd9c09b8ccb021e 0xaa41da8369189a 0xd9e0d280890626)))) (q (q (q (w 0x26141b38da31bf1 0x22418981a50552 0x10e62d580ce86cf 0x2084244c0e51619) (w 0x1e2416188110fde 0x112c732833306ba 0xb0e0d28c4d0af6 0xb0c23c878912c1)) (q (w 0x694189843906ce 0x69454d40898112 0x244a044c0890587 0x1bdc0694367870a) (w 0x7d41cf8c2681a7 0x387c5448919195e 0xf0c0698b8f1ebe 0x7c00d83c7160e))) (q (q (w 0x2a4c5418479002a 0x2260d284390112 0x34e37586ed10b1 0x1c5426ac6d316b1) (w 0x14d42a585ba89bf 0x10746c7454b8a62 0x72c2fa45d18d32 0x216c00189568397)) (q (w 0x29e25e80a691ff 0x258637b85b1131d 0x26163ec808310ad 0x2a4e74c805d0595) (w 0x2ac65b885750a25 0x29f42994ad994ae 0x29f636986dd0df6 0x14ba57cc6491eed))))) (q (q (q (q (w 0x14ba582c6d90dca 0x1f2a58ec3c5078e 0x2c9e340868d0e4e 0xda41b989610f95) (w 0x2cf647587c89673 0xccc59fc3710d5d 0x21c25acc7c916af 0x2e6e0b48b8f8006)) (q (w 0x22d25d0c33d1c85 0x389a5d9c00d00b6 0x6e43124bb9861a 0x209437c8417036a) (w 0x16dc2da8c26978f 0x1c425f0cab717bb 0x1be46bc844d1ab2 0x16c4fd4711882e))) (q (q (w 0xaf47c74be590b6 0xc7e18f87689807 0x302e20589ef0f1a 0x6fc50682550439) (w 0xc1c166876884ab 0x302c3458bbd0f7a 0x3bb2506c0030dd6 0xc241818049018a)) (q (w 0x7d413b8ebd1d4a 0x31a606ca0d1817 0x6d45654c158856 0x19bc6684acb8372) (w 0x338c1088cb0989f 0x1b1427b89db1042 0x2d1c59389c30d92 0x64009801d06e6)))) (q (q (q (w 0x1be431283f90c42 0x3f5437481b9036a 0x313c3d988350bce 0x740d98a1f0f9a) (w 0x1fba62bc0190026 0xe6c3e3818f1ad6 0x20414c8cb10faa 0x1f344d58f8f00c2)) (q (w 0x7400c8013143e 0x316e27b89c29357 0x38ec79885c108d9 0x344c1e88a2105de) (w 0xc443fc8c5b1042 0x1b2436286c71356 0x1cac5a38b270a86 0x1ecc62b82d706e6))) (q (q (w 0x206c0d98835189e 0x18941fc87c1105e 0x1f3437c86210d02 0x6400e8013143e) (w 0x188434681b50372 0x6d450f87cd0df2 0x7400c80130372 0x6400987c91056)) (q (w 0x120c23f4543803a 0x3646aa87f888ff 0x842c08d431126 0x1f1c27b8d6b18e2) (w 0x189600c801d0026 0x1f224d5c70518b5 0x6400e80130c4a 0x4c1b887c88c4b)))))) (q (q (q (q (q (w 0x308a593c01d0032 0xe5c1cd886b04a6 0x1b0451085c50b82 0x1e5c32487b90bce) (w 0xf4421a84c51812 0x744d886410f66 0x20bc40d80190026 0x15fc2ed4b478c56)) (q (w 0x2c8423c4c578336 0x35341b68b8904a6 0x52c0c28ec311d6 0x16a42d08c570042) (w 0x64009801d0b16 0x1074417881b0492 0x1d1c0718a5e8297 0xeae37581850756))) (q (q (w 0x1fbc62b852b1385 0x1bec02581110756 0x1ca44798a3f13ce 0x206c5a388270296) (w 0x107431283f90f92 0x296c41586f91596 0x6400987c10a86 0x2bba0a5cb27003a)) (q (w 0x16d423c43ab8b62 0x1abc19980ed1332 0x107438283ab104e 0x290c413452b9596) (w 0x14ac01081850756 0x14ae00c8013003a 0x14ac2c586f913d9 0x1894593814b0f96)))) (q (q (q (w 0x296c37c8acb083a 0x64009882b0f92 0x162c77e414b803a 0x18961b98e368a57) (w 0x20d42958531021e 0x52c34085430c3a 0x64009801d0f92 0x28e4415814b0d1a)) (q (w 0x52e00c8013003a 0x287c295c647178d 0x20ac00c8013003a 0x7450f414b8296) (w 0x10d22a1c0190026 0x27624f3cc9507fa 0x2cec0104a398532 0x4c3e38a5f9ad6))) (q (q (w 0x1f243e68019003a 0x2c8600c8013003a 0xbec5ac8577104d 0x2c84408879b1126) (w 0x1f340d981b70f8e 0x2c8600c8013003a 0x82593c6351dd1 0x4c00e8019167a)) (q (w 0x2d664758020968f 0xc0a5a3c333168d 0xd8c5a34bc786e2 0x20440d981b705f6) (w 0x258439e882698af 0x1f3412482430716 0x4c00e8b210dd6 0x1c144e184eb0032))))) (q (q (q (q (w 0x7401087cd0dee 0x28fa121c0190026 0x7d41b98b271802 0x92412187ca8493) (w 0x52c5a383a7024e 0x6400987c90f9a 0x204407d80d9003a 0x640098b3c824f)) (q (w 0xc441d38333003a 0x3ec0108127101a 0x4c00e80191022 0x181a093c54318ae) (w 0x6e40d983e10cf6 0x16d42db84788487 0x270e3828ab88e7b 0x6e40d9866f0c0d))) (q (q (w 0x52c65d85e6964f 0x7400c80130f92 0xcf44cc87ee967b 0x29625a3cb0d0666) (w 0x206c75a874703f6 0x20cc1834c01905e 0x1d7c3a081d103f6 0x315e417881b0eda)) (q (w 0x1d040c487790549 0xdac4ff839703f6 0x83440d825118ae 0x39c60089f5167a) (w 0xb1c6488b4701be 0x2c8437587c90296 0x640098543024e 0x39c60089d9003a)))) (q (q (q (w 0x52c6488b4701be 0x150c1638b210f92 0x49c00e80190026 0x1bdc05584788ef3) (w 0x37bc18a49d98e7a 0x43c2f84b3d826e 0x3647538305101a 0x60c0c487d5161a)) (q (w 0x1f240a58371072e 0x7400c8013058e 0x10e423c45f1824e 0x118c53f8530968f) (w 0x15fc0cd8b470b5e 0x6400987c91672 0x302440c4463803a 0x20347d187b304c2))) (q (q (w 0xdcc4d88ea712e2 0xcd419d860b1036 0x1fbc23188271922 0xb1c0a58b21067a) (w 0x1f343bc85f1105e 0x4c00e87c90a86 0x852130c1270032 0x13ac285821581be)) (q (w 0x27fc08781fb1236 0x1cf41b886eb1226 0x127c6bf82610f96 0x32443b9876d1036) (w 0xcf43f78463104e 0xcec163814b1642 0x1de42f88335105e 0x1f2409385430f9a))))))) (q (q (q (q (q (q (w 0x206600c8013003a 0x20d4130868316f5 0xdc4489810f13b2 0xcf43f78463104e) (w 0x1de40a581270be2 0x743e485430f9a 0x49e40c80190026 0x25c20a5c4f10a15)) (q (w 0x206c36584ef1d7a 0x1dfc1a14261905e 0x984507850b1afe 0x2c34172831904ae) (w 0x1bcc163882f1036 0x118e319843c84c3 0x17c60dc81b313c5 0x18cc070c63501c1))) (q (q (w 0x1de609380030c56 0x1f1c30581311049 0x4c600c801d0026 0x20660da81b31c4d) (w 0x4c4417c6f71355 0x6400e80130f8e 0x209c6d383fa9357 0xfee09383130112)) (q (w 0x209c21384ad0af9 0xfec2c5859d0a62 0x31c09380190856 0x3a9c182880d021e) (w 0x4c44d58835070a 0x4c6163860b024e 0x5f62e3817d0b9d 0x3dc44ec873d1519)))) (q (q (q (w 0xe1408788290f96 0x3a9c18387bf06d2 0x225c2f381f50c6a 0xb1c09381b50366) (w 0x4c43bc87cd0dda 0xfee00c801d0026 0x1b7434984270a71 0x15f637b87330e6a)) (q (w 0x98407288130fdd 0x16c439e882708f6 0x182c1c7810f0afa 0x1f2c1b487c10c66) (w 0x4c00c801d070a 0x2c34072802084c3 0x23f41da83330332 0x7d44068313057a))) (q (q (w 0x49c1b48261060e 0x4c43bc87cd058e 0x6400e801307f6 0x7240e68a1284c3) (w 0x2984671843f0902 0x1ecc03085e507a2 0x300c15e864f045e 0x203408881150626)) (q (w 0x6cc1308ea7060a 0xb1c093881b036a 0xfec3e086330262 0x6400e80130dda) (w 0x7d460a880c8263 0x49c1c2859d147e 0x49c31580e084c3 0xfee256842681c3))))) (q (q (q (q (w 0xe9e4088357074d 0x4c42bec811061e 0x98440f4131824e 0x1fbe1d3812684c3) (w 0x21c69783a5045d 0xc14753810f101a 0x49c0da81b306d2 0x1efc3d9481b858e)) (q (w 0x1cf406382430bce 0x1f3437b881b131e 0x3843f786ed143e 0x7413087cb103e) (w 0x38609380130032 0xed2121c59b0b8d 0x1f541b481a10582 0x20642f380691d4e))) (q (q (w 0x4c00e846300c2 0x3841fe84c50032 0x2092070c1270262 0x3841d342618ef2) (w 0x129c5ef40e1824e 0x1a0c0fa85670c2e 0x150c04487cc874f 0x4c00e80e1104e)) (q (w 0x4c2070c1270032 0xc4c2f38635074e 0x74009812701c2 0x98441043a78032) (w 0x20a47b885f113b2 0x6cc1838c2f021e 0x179c0fa8131093e 0xc3c3fc82c70626)))) (q (q (q (w 0xe9c3e5812701c2 0x207c0098019003a 0x138433886b684c3 0x1f343ea89d90582) (w 0x1b2c21e852100d2 0x20a434084a50956 0x30bc30d8619021e 0x1f2c13083fd060e)) (q (w 0x7d431a82c7074e 0xc4c18785e70ff2 0x74098849f01c2 0x38609380190026) (w 0x1f3a098c5b10bbd 0x323c30a426181c2 0x15e428d43a78c2e 0x118e2d88a5c887b))) (q (q (w 0x12ae2d5856b0bb5 0x6400e801304c1 0x6dc1878cf884c3 0x26b42f941b78366) (w 0x2c72290c6cb0aae 0x352a2a1c6f70b62 0x16ac6a546178b5e 0x1de6625839a8e7b)) (q (w 0xf223f7c1010a2d 0x14cc6a5811d02a2 0x1f320a8c6e10daa 0xbda40cc0f101fe) (w 0x1ec3e6481b8206 0x3944de482980e6 0xa8c77c49ab9a26 0x17943188bc8935b)))))) (q (q (q (q (q (w 0x1bbc49f850893b3 0x278e20e8666927f 0x2ca2fec5fd0a2d 0x25b2059c0bb0966) (w 0x12ce06c81bb128e 0x2722509c8bf1bae 0x12cc5784a5d8c9e 0x238a546c8bf09ee)) (q (w 0x7b40fa83f915ae 0x213c31f821f0876 0x4dc09a831300c2 0x22c451887ec9643) (w 0x6ec59081830342 0x328428a85570796 0x22c427b85170082 0xe6c13b89709643))) (q (q (w 0xdc419b833f0b22 0x271c47189f91016 0x162c3f68c7d032e 0x172c25184cb0992) (w 0x20d409a81830b9e 0x14542ab889f11ca 0x13dc28b80411942 0x12cc590887d1162)) (q (w 0x2a3446a88bf1426 0x12ec2a28be6938f 0x130c1fc86b50a62 0x88c21f843b0532) (w 0x350c28a81bb109e 0x32842ff83cb0bfa 0x22c427b85170082 0x18445f8a130966)))) (q (q (q (w 0x2fdc3f645fd938e 0x145c1e585fd0102 0x284c25988b109ee 0x18454688d5117e) (w 0x12d45b845fd938e 0x17fe63e85350a8a 0x32842fe89f90df2 0x20d428b85150082)) (q (w 0x12cc50988bf09ee 0x1be427b85fe8bfb 0x12dc25d85308bff 0x1be420e8a76906b) (w 0x284e4d388e2938f 0x25144718351134d 0x237437484f70376 0x10427b8c3d0796))) (q (q (w 0x284a53bc0411942 0x108c1d14a138dd2 0x10427b86f90a6a 0xd4450943a394ee) (w 0xf2c46e81bb0746 0x10465088bf0bfa 0x17f60c385ce8747 0x3e32509cca10a69)) (q (w 0x12cc28b4a778aea 0xe8e45f83a309ee 0x54a259c3691225 0x128c26641538a92) (w 0x232a266c5cf0b96 0x16c4654a8d8602 0x202a1d1c8bf0746 0x3db40a04b2191d6))))) (q (q (q (q (w 0xf2c5a44b39989e 0x2d1e379850d0a16 0x8c25a4c5ab0155 0x234a186c30d057a) (w 0xf9c3f748d3882e 0x2f7e2b885148fdf 0x2f9e19e8d691015 0x2cc221ec0fd0879)) (q (w 0x332c09e8515006e 0x15e60cd8579087a 0x14d2598c1891a8d 0x104400a4bf7823a) (w 0x122c6134b07960e 0x3522600c545095e 0x15ac6134c1587d6 0x316e07c813498af))) (q (q (w 0x348a14ac2950151 0x4743fc4c718346 0x13843554c83823e 0x323e4798a208d57) (w 0x309a64bc6c11501 0x10e454d8f7d1f1a 0x299e2698a669947 0x32ae2ed85e10b56)) (q (w 0x315a656c51d17c9 0x32ae6558a9b14ee 0x32be3ec80691d49 0x32ce35882af0d3d) (w 0x216a661ccb70d65 0x23d2667ccad0112 0x6641ac4cd7859a 0x32ce65986ba86b3)))) (q (q (q (w 0x3f32670c3f90acd 0x30c45f04cf78cd2 0x9a25f0c81115ea 0x33d442f83f90bca) (w 0x29bc35d86810ce2 0x216c5f088610a06 0x9a626d820d001a 0xe3c42e899d0261)) (q (w 0x18646178c0c9863 0x179412a8f15159e 0x11ec134864d10be 0x10ac375886310a6) (w 0x2f84430863503ea 0x834006885b10ce 0x1a041fc8c2c84d3 0x7d437b8acf1bf6))) (q (q (w 0x1a046708c98981b 0x19cc64f86b3184e 0x18d4606885f0c9a 0x22bc1068be110c2) (w 0x3442d86f717ba 0xadc4574c0d9022 0x1bdc4088bdd181a 0x217a606c00d10b6)) (q (w 0x1a040dd882d1ee2 0x9a414c881d043a 0x21840fa8635181a 0x1bdc106881117c2) (w 0x9a6006885b10ce 0x2bd41608caf10c1 0x30da5f0c8110532 0x320c35b845d0d2a)))))))) (q (q (q (q (q (q (q (w 0x2e404a80910936 0x1f640d084e10176 0x216c281806100d2 0xc0a048c467001a) (w 0x219204ac2cd06f6 0x1d7c7d383d107a6 0x94404a876d054e 0x7d4752821f04ee)) (q (w 0x25631f838f10c6 0x10fc26186750d6d 0x1a3453786411452 0x2f84048809510c2) (w 0x30c2048c8570c7e 0x216c048885d09ba 0x2464338269001a 0x19545678cf714c1))) (q (q (w 0x17b442b820d10c2 0x215c31f86eb0f16 0x1a3432086b2812b 0x2bdc6f2830888bb) (w 0x240c35b83690e16 0x126e37b87350e5e 0x309c08783f91c2d 0x1a043498e5d0c36)) (q (w 0x117443081f50936 0x2f7442b863f0ce6 0x117404a885e88bb 0x2f840488bdd115e) (w 0x1bdc408826910ae 0x246006885b10ce 0x32d204acc950b91 0x1e246b1426989b6)))) (q (q (q (w 0x19c47d8445d855e 0x3e0c3048d4b1a72 0x3cc64181e50ff2 0x13dc28b83210202) (w 0x21744ce8caa8937 0x38d41ef8c268b93 0x186e27b89c711a6 0xe45bf894d18ad)) (q (w 0x186e27b861b06a6 0x14523afcab1184d 0x1d7c2b58b490192 0x20dc73889550ff2) (w 0x18fc37c85e9138e 0x186c42b8a2b166a 0x1b9a30dc62b09ee 0x32406685330a9a))) (q (q (w 0x17fc06886e6819b 0x33428a85170a8e 0x3362f486f909ee 0x502068c6f913c5) (w 0x3446138b710ce2 0x39c44aa87f9019a 0x28ac31f85e9106e 0x151e315881110ae)) (q (w 0x30d420b8c010899 0x15c471287f28a9b 0x139426d87d9184e 0xe45bf85570986) (w 0x218431a8837079e 0x151c1f280390a9a 0x21c61d43cf8c56 0x153673d8c828a8f))))) (q (q (q (q (w 0x130c2728da50fb1 0x3f8c61a858b0a8e 0xf3e1e78b3506a6 0xf3e1e7861b10b9) (w 0x1fe42118c830a69 0x2dc428b45478df2 0x33627b80f3019a 0x204473889550ff2)) (q (w 0x15c632080d10bd2 0x320c0668c6708e9 0x13dc40883ef16e2 0x19cc24d40cd8df2) (w 0x15c406686410282 0x2482066c64101a2 0x2f7448d449b8bda 0xccc58788508ae3))) (q (q (w 0x2dc41f287de8bff 0x32646bb84268c37 0x12bc57b85308ebf 0x1b543018eb91ca2) (w 0x320c24d8d39106a 0x33427b861b08e2 0x126e1f283eb07de 0x1ad4116822b1d89)) (q (w 0x12b43fc89210c06 0x126c2f688351a32 0xfbc641853102a2 0x1c6c0c98bf082a3) (w 0x2e1438387f310ba 0x219c1b98d6b1266 0x2dc427b83eb0ae2 0x8ae1f7849b1906)))) (q (q (q (w 0x126c11589c910a1 0x8ae2f6892107ca 0x214414c81930735 0x35ac4e486b50fe6) (w 0x12bc42e83851242 0x8ac41a81510b5e 0x13dc641857110ce 0xf941f583ef0bda)) (q (w 0x12fc14a41518936 0x2f942ea8ca28457 0x155c2618e7e845b 0x219a116c22d10ba) (w 0x2f94258822d15de 0x130c2fe422d9802 0x309c2b987f30aae 0x8b47be885d0916))) (q (q (w 0x19bc59c8836845b 0x215c5158b350c7e 0x3a645498424852b 0x13c447a830687d7) (w 0x1be41f6449b8d9e 0x12fe0c6885087db 0x12c4256890311f1 0x186e1b987268bfb)) (q (w 0x217c43085e51e11 0x219609d81a7057a 0x2c3c4aac3330e31 0x3bdc41b886512d6) (w 0x21740c3838509ca 0xf3c5998c270b56 0xf2c1ef8449088e 0x144c43380fd12ae)))))) (q (q (q (q (q (w 0x162c25786f70a2a 0x14c429a84d510c2 0x8b401c854d128a 0x21c58984f70a06) (w 0xf2c66e85f2888f 0x38fc25285570a26 0x1fcc0c385cd0b96 0x214c6b584f7079e)) (q (w 0xf3e5f28b3310be 0x2eac33686871e1d 0x11262f985f704b2 0x171c42c8ed510b9) (w 0x2f94241847d07ae 0x3dac51f44838796 0x1ef43ee88371dee 0x214c26184a50ede))) (q (q (w 0x1064766454d90c6 0x28ec272844f1906 0x1fcc0d487d9130a 0x15840c1818d0316) (w 0x15342e385cd0aae 0x1ca437e872b1022 0x21422a6cbe5070a 0x94442a8099057a)) (q (w 0x3bdc54388371dc6 0x153442e88d310c2 0xdfc4298a2907a2 0x1a0439486fd0d8a) (w 0x17b45f283850e56 0xf3c42e46878796 0x1bf4362872b1daa 0x1f765f283850e52)))) (q (q (q (w 0x218442acef7106d 0x1ac446988658ca6 0x17d442e866909c6 0x28a41e886870a9a) (w 0x1b141e587dd10b2 0xe1439586810e52 0x214c22485ed17ca 0x1b14395837f10c6)) (q (w 0x11261c287290dfa 0x21742a6c5770e29 0x19a424084870b8e 0xbbc24188590be6) (w 0x1b1437d88f30892 0x2142177c3850e52 0xccc1a587f311d6 0x2ae4116857f1efa))) (q (q (w 0xe1439486fb1952 0x324a1a5c66f1022 0x2f740764449977a 0x120e64189448903) (w 0x1202343c7891409 0x18ac382868d1cae 0x62c50047dd97ca 0x130c27287d9130b)) (q (w 0x3b04043845510ba 0x2f9420b8fe30c56 0xd4e1a987dd10ce 0x8b43eece61184d) (w 0x1a1c13486bb1f86 0x18ac408845d0d0f 0x1f724e4c3530cde 0x9a435d822d09a2))))) (q (q (q (q (w 0x9a61a9866f0c56 0x21823eec59d1df9 0x20dc4df86350bd2 0x6541cd49e38c56) (w 0x2f9421c885c9403 0x28041b986629457 0x2c1c7604a01832a 0x28ac654857b1022)) (q (w 0x278c206870910ba 0x2f9440883530cde 0x266c3314ab184d2 0x1f645008ab08cc7) (w 0x9a414c89e3057e 0xd4c33789c910a2 0x14dc7be42698c56 0x21721a9cbe51952))) (q (q (w 0x1c2442883531402 0x103415e8c830fb2 0x2f944088f81057e 0xd4e14c864d0cde) (w 0x9a429a83f916ed 0x634331440d97ca 0x1034641898910ba 0x10365f288370c9a)) (q (w 0x2f9401c8b7f1709 0x17a420688608073 0x26fc36a86e10bc6 0xa64326866f06a6) (w 0xd4e408845d10a2 0x294c42e864d0cc5 0x63442e440d86a6 0x1f72331c35314a6)))) (q (q (q (w 0x17345d382a1094a 0x218c4298be31c7e 0x219c5b4840d0856 0x2174331864d0c22) (w 0xe442c835314a6 0x103634083a68073 0x1844433859d0071 0xd4c529885d0cc6)) (q (w 0x1a1c42840398c9a 0x19bc32683530072 0x370443340399022 0x198e6df87f286a7) (w 0x14c2343c3f90c29 0x359c2b849bf882e 0x32f24e4cbe509ee 0x167443349e380fa))) (q (q (w 0x161c0b085ca9403 0x2ac62338d0482c3 0x21742718f7d0bad 0x2c1c76589b695ef) (w 0x216427b8d670a26 0x260c5f284191022 0x290c2e588590aae 0x2ccc13482ee936f)) (q (w 0x162c177c03910be 0x17fe2ff871c9627 0x204c4cc814910a1 0x21640c58a430fe6) (w 0x16c45ee89c910ba 0x162c2968b1310ce 0xe624e4c7d917ca 0x17344d88a870542))))))) (q (q (q (q (q (q (w 0x16741bc837f1c7e 0x1a0413e8aef10ce 0x214c4948bc90c32 0x2ccc134842b10c6) (w 0x105c43085e507f2 0x2bdc0c5803910be 0x1f645f284111392 0x1c1c2b987188543)) (q (w 0x5540d48813160e 0xa844288be51022 0x219c2ce89b68543 0x9a4494868115de) (w 0x21841fc803910be 0x272457b818b082e 0x1fcc3ec8be50822 0x194c31b42a18542))) (q (q (w 0x2d2c1194399906e 0x186604282bf0ca6 0x179430c81ed15c9 0x194c04284570796) (w 0xe4599885f04d2 0x139420b886107f2 0x2dda042cbe50542 0x21842f283f904d2)) (q (w 0xe442f8be5082e 0x2c3a042c085106e 0x15ec2ff42a19e4a 0x328c0c18675199e) (w 0x1ada2ffcbe510ba 0x2b4414c8791081a 0x29ca30ccb0f1d86 0x2f4426083cb015e)))) (q (q (q (w 0x2cc433486a10fb2 0x214443583790c32 0x20dc43081a50bca 0x31dc3f986530c8e) (w 0x16bc21085770afe 0x218c2ff8c27093e 0x217c134842b0a3a 0x28ac04280391666)) (q (w 0x2174651818309c6 0x16c457b40af97ca 0x2bc43386f71822 0x113a057cbe510ba) (w 0x309c27f849113c6 0x2144088c990a5e 0x9ac1168be50dee 0x2bbc5b582931022))) (q (q (w 0x1086433870517ca 0x266461385731f81 0xe622ffc81106ca 0x3b243f943998122) (w 0xa242e58a430aae 0x136c40886bb1cae 0x2f946b388590cea 0x3c942224619815e)) (q (w 0x2d742e687a10aae 0x20dc43089d90b96 0x63430c86530c8e 0x359c42c839910a2) (w 0x2f7423d84db0cea 0x214c43384210b16 0x217c2158be510c6 0x2ba1ccc0af0072))))) (q (q (q (q (w 0x1b0428644218b3a 0x18666048e7e888b 0x111c41b46378abe 0xbbc1cc47a19dee) (w 0x676160819c85df 0x2bc1cc859d05dd 0xe663498aee85df 0xbbc1cc842110cd)) (q (w 0x219463a442197ca 0x14c42978c830df2 0x219c2688085070a 0x10845f282ef0732) (w 0x194c2238c768733 0x2144308ef7106e 0xe142c584d108ce 0xe642db88670072))) (q (q (w 0x274a1cccbe505de 0xe6437c86470e22 0x10ac5f2851d1022 0x2f421ccc2ef09a2) (w 0x16dc577442199ba 0x2d9421044478d26 0x3d0c4f1844f0796 0x163442c88610bca)) (q (w 0x13ac37084ff09ee 0x127c26883990dae 0x2ccc04280af05de 0x214c134803910be) (w 0x3d3a01ccbe51022 0xf34520408597c6 0x34632080d0815f 0x1bfc42883770ee5)))) (q (q (q (w 0x1fcc39587251a3a 0x10d42ab85610952 0x166426287bb0b8e 0x218c4298bab0cda) (w 0x18dc334803910ae 0x2d9467185f304b2 0x9a601c88570c72 0x1704177c5a30e51)) (q (w 0x3a4003840f086a 0x1dbc3ab878f0f7a 0x10d21bbc76b0f32 0x131439283998952) (w 0x103c21d44218b32 0xddc3c78001004a 0x2a042b084210f32 0x1b2c2f280af1442))) (q (q (w 0x28a45b282690d8a 0x2f9428e886310a6 0x215c599885f0c72 0x61c5b340018072) (w 0x279c2fb82591756 0x11ec43085e517a2 0x255c1e583f30a8e 0x14542898cf101e6)) (q (w 0x442c84f7170a 0xe442b863910a6 0x9a65998be510be 0x309c0c186750541) (w 0x3df421c8ca310a2 0x2f94134885d0112 0x33c53385d684d3 0xa865f28f7d0b62)))))) (q (q (q (q (q (w 0xccc0bc8b3f10a1 0x1bdc40886750e3a 0x219c150885d17ca 0x2f743af437784d2) (w 0xe41bb8c270902 0x219c3828be50dee 0x5845ee437784d2 0x155c4338be50b16)) (q (w 0x5e460988ae82c3 0x2f9437b881110a2 0x2d9466d448190ce 0x128c2648a03127e) (w 0x64c254c5cb0b9e 0x1a542ff87f30902 0x2164514816115de 0x21741bb8557170a))) (q (q (w 0x214c13488670542 0x217c01c88570c72 0x103a0b0cb3317ca 0x9a621a843f0092) (w 0xdde2cc84c50b8d 0xc4c1c7899d151d 0x151e1898a8e8903 0x215c6d3858b1c61)) (q (w 0x151c0d087d90072 0x23fa240cbe50902 0x151e09d813d1906 0x6642a3862b1399) (w 0x1cc189800f0fe6 0x47c09d45478902 0x168e039831317ca 0x2e142898b711ab9)))) (q (q (q (w 0x1c1427b85b70b6a 0x13dc29a84191236 0x47c37b8139021a 0x1cc189800f002e) (w 0x151e5f2854702aa 0x16744e78da710ad 0x1cc189854710ce 0x1f641c7899d0902)) (q (w 0x22ba240c5a30342 0x5e460945478dee 0x17fe37b85a38a8e 0x1e8231bc4231a41) (w 0x1bdc2c58867070a 0x47c43085350a62 0x13dc00784190906 0x333c42e448390ae))) (q (q (w 0x1fe40798af08ee7 0x1e860808afa8f1f 0x320a3c7c4f70f1e 0x49479b48659dae) (w 0x333c42841259906 0x18dc41b88610492 0x13dc3c7811f00e6 0x219c4328ae08493)) (q (w 0x3aaa124c4f70492 0x1f6442b878f8996 0x49403c807d0aae 0x15c41a940799906) (w 0x13dc6b585810fe6 0x260c03c81258aae 0x1f403cc7f901e6 0x369a1a9c8570906))))) (q (q (q (q (w 0x1bc71987d90b16 0x1e8403c435386a6 0x217203cc4f706a6 0x25c203cc0790492) (w 0x111c50042498b22 0x155c5c281870b96 0x3b5c3f98cf110ba 0xd4e64184f71ad6)) (q (w 0xd4c37b8d3902c1 0x255a241c5ed09ee 0x2dc428b8513090a 0x34e4281848310be) (w 0x162c570885d0dee 0xd4c27b891b0b6a 0x121634385308907 0x544430864f10a9))) (q (q (w 0x4941e78513019a 0x1b14395835309ee 0x219c1c287290dfa 0xd2c6ae40cd8906) (w 0x217476b85771daa 0x1ca437d8039019a 0x3362418867070a 0x28c43ec41258b16)) (q (w 0xf3e07e89ae82a3 0x23ac19985770e31 0x21742e483cf0fe6 0x14cc36980cd0b3a) (w 0xd4c03c84f7024a 0x17ea03cc48310ce 0x3b2c2aa40cd84ae 0x2e9c1cd41258a26)))) (q (q (q (w 0x94c1cd43539e66 0x9ac14989ec8907 0x195a135c7050e66 0x65c04d457186e6) (w 0xbfa05ac0b50172 0x2a0217fc5e90c8a 0x97c13345c98e96 0x3a743fe425f8646)) (q (w 0x12d46294267916a 0x14043874425884a 0x195e0d98c4e8a03 0xbea343c4fd1415) (w 0x1c6a387c1e106c2 0x34421474b8b02 0x1f9242ac8410f43 0x2dc430048658312))) (q (q (w 0x255e1e88a0291ff 0x26762b585751231 0xf141e1864708a5 0x26de1ef800a935f) (w 0x313a4e4ce2d117d 0x273633781411c0e 0xdb61b68d7d12e1 0x154a4e9c6c913b5)) (q (w 0x1a426187d50582 0xf44658843500c2 0x107440f880d0152 0x2fb4315864907f2) (w 0x310c1af868d1596 0x7438f80e11056 0xe240dc80190026 0x245441787cc80d3))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c4af81b71022 0x64009801d06d2 0xd7c13040a9870e 0x1a441280030c56) (w 0x1a61c3871f0152 0x2a6337864d0c05 0x118a0dcc1b90366 0x15dc46444638dee)) (q (w 0x167e2bb859e8aa7 0x28ea40fc5ad019d 0x6cc123482f832e 0x4c60d28130848f) (w 0x1cf2333c6410ccd 0x13fc5fb473d89fa 0x17f62db85fc9193 0x32c24ecc1b51c71))) (q (q (w 0x1bbc5304a018c72 0x28a63698af89417 0x1022515c6ef1e85 0x18d42b344098c9a) (w 0x11e623c8a889463 0x952388c1b50e21 0xf4449f42558c62 0x1efe31887be927f)) (q (w 0x126a4f8c63113e1 0x26443843bf877e 0x138c5e7449b9196 0x379c517830c9477) (w 0xc362f48dd503ba 0x17e2517c1a50209 0x290635a8621050a 0xe6a530c70b1e41)))) (q (q (q (w 0x2f3a544c3690312 0xa143104acb95ea 0x2b9637a86db1436 0x201257bc4d30981) (w 0x1b4257cc7fb0c66 0x10c2368cd990f56 0xf8423c47ab857a 0x182c46980d11c6a)) (q (w 0x22e431a884091a7 0x13742698bfa95f7 0x2cce00688b69627 0x13247934b399186) (w 0x21bc00688709693 0x2dfe5dd821c9697 0x181632183e90c09 0x190e08e811f0fa1))) (q (q (w 0xc6e18d83190609 0x2ae25c2c0ff17a5 0x2902581c66f1606 0x187c0f181dd0882) (w 0x50466885e90df2 0x63c6a344418c82 0x3402d88b8831f 0x67c2bf8d229483)) (q (w 0x2eee52088c4833f 0x2c3a5eec19b0895 0xccc1ae88770312 0x1fa42d888e317ba) (w 0x15fc6ad8bbb033e 0x67c7568af2833f 0x67e5dd857f0872 0xf140a3811d01ad))))) (q (q (q (q (w 0x4f20a3cb070832 0x2f7618780830206 0x177a5f0c05b1081 0x1f462d4be38bfa) (w 0x2fde3b0881697e3 0x300631a81f511f5 0x29d2606c6ed13e9 0x11f43c24425884a)) (q (w 0x27d469589468f0b 0x105c7734a758dda 0x30b63d38bea9827 0x30c627c856b1259) (w 0x30de77483f918f5 0x3a8a18dc10f0635 0x94c1a24c438d9e 0x2c605881a698a7))) (q (q (w 0x142c27784f11cf1 0x47c6444c578a1e 0x1be420b8ad498b7 0x1b8429a4ad5928a) (w 0x2dd41b64c678c52 0x2dc0c9859910d6 0x2cfc62989ea86db 0x322618789f698a7)) (q (w 0x2b8608e84ff15c1 0x2f42649c3711661 0x38aa64fc6e90c5a 0x121c4f74cab8306) (w 0x121e1e8850f1502 0x4f2288c64d0a21 0x293c1824caf81fa 0x9d615c8274949f)))) (q (q (q (w 0x31b215cc59b12e1 0x106458387f909b6 0x14c405584ff13c6 0x1732299c8110a66) (w 0x3c6c4b847f9898a 0xdb40c98b669963 0x93c49b8cb086db 0x313c1e58d97190e)) (q (w 0x21ac5a48b690a7e 0x834305885310c6 0x17b401c885710b2 0x24638f80909963) (w 0x16bc2c5834b02c1 0x2121a5c5b110ce 0xde44f58e4304a6 0x111c4978160810b))) (q (q (w 0x214c042886713d7 0x172c2ab8b4916ba 0x194c2994085831a 0x132c01c88568a67) (w 0x2f9265ac1950b9a 0x167477b4cbd80f2 0x31a44308385199f 0x24443380010d86)) (q (w 0x1ada66ec83710b2 0x8b4337845d0f4e 0x219c4088cdd0002 0x217441b88590122) (w 0x1e9e1b787448123 0x218437c86411515 0x186c0f681f50d02 0x2a2e36786c713b6)))))) (q (q (q (q (q (w 0x3a40fa82cf13b5 0xf2c1e987570a7e 0x2bc28585090ed6 0xdb400085ed1516) (w 0x26c4431885310b2 0xe442b837706e6 0x7d45e540e981a6 0x32c414f8861068a)) (q (w 0xdcc435839b072e 0xe442b863f06da 0xdb6431885310b2 0x1bec4308c690e35) (w 0xdb42e189531dee 0x4074866f0aae 0x20dc4fd885906e6 0xccc55c816081d3))) (q (q (w 0x219c3828447167e 0x24442889fb01d2 0x2172048ccbd10ba 0x1ed433540e99b6a) (w 0x17b407480af0ed6 0x216442988630002 0x26c401c885706ee 0x2be42e807901a6)) (q (w 0x3a605f8bbd1cf1 0xc140fd82cf1cf1 0x18cc2f180e90612 0xf2c327853f0c02) (w 0x142c284885f1242 0x216404888631442 0x944f740e981a6 0xdb621a843b0992)))) (q (q (q (w 0xfe43098ad710c1 0x11ec49b43d383da 0x214c43182950c66 0xf4c42f453f90ae) (w 0x315c29f895706da 0x1c9c13e804b1cf2 0x1b1c2788303060a 0x216443180e90d9e)) (q (w 0x26c401c885706ee 0x2bc42e807901a6 0xdfc62940af870a 0x214413788630b3a) (w 0x21742b087f31a3a 0x2bc2ab807910b2 0x2d847c8871a81d3 0x24440880e906ca))) (q (q (w 0x2bc2b087f30aae 0x442e807910b2 0x2be03c885d10b2 0x2074c66f0001) (w 0x216407480af0c9e 0x2f9403c885d0122 0x27ac1168bce8003 0x217465a87d9057e)) (q (w 0x44338cad10b6 0x198a057c0910c92 0x204405788510aba 0x216400088670122) (w 0x32b442d807910ba 0x2164042885c815f 0x215c656885b00f2 0x21605788610072))))) (q (q (q (q (w 0x2be0c3855d0fe5 0x369c3ec81a10cc1 0x443380911022 0x214442e803910ae) (w 0x1a240b04085810a 0x44338091088e 0x3a642e8cad10b6 0x219c04888110ab9)) (q (w 0x12e461341618002 0x216c37b80ab0a62 0x162c0008867195a 0x3a4428422d810a) (w 0x5863f9816106db 0x219c116849913d5 0x2954656885b0002 0x24404082bf0176))) (q (q (w 0x834074896a845b 0x6841b643d38122 0x14cc048422d845a 0x219c656885b0dee) (w 0xdb6042858b0002 0x5842b0822d02a1 0x32b442d807910b2 0x288c1b6885710ba)) (q (w 0x1e442c81610ac2 0x54642e8cad10b6 0x320c03d81d71061 0xaf42a3823d02a2) (w 0xf4c07488510902 0x443380911022 0x2142c58cad10b6 0x217440880ae810b)))) (q (q (q (w 0x21400088670122 0x642e8085097e 0x45f284470541 0x3c1c3348956810b) (w 0x24601c88570d6e 0x1a0441a810f1c6d 0x175c2ab8f7d0122 0x266c14c80cf14ce)) (q (w 0x1e442c83730002 0x13742bd8aac8123 0x401c8295166a 0xe41a580908073) (w 0x2144042886700f2 0x2f94000819b0306 0x46518be48073 0x1ebc3ec40398072))) (q (q (w 0x3442d8c930696 0x32f441b800110b2 0x30da01cc8510072 0x1e61b981f50c6a) (w 0x8c411c80530415 0xad432781d9010b 0x16fc3b980388123 0x12946ca40018002)) (q (w 0x2c3447987250682 0x143c36384ef08fa 0x15842e380e5141e 0x23046df87fe8073) (w 0x2e4247809a815f 0x26e11e82ad1686 0x33e22e8a8513e5 0xc3c1ab8c47189a))))))) (q (q (q (q (q (q (w 0xd5c06740e9834a 0x32ac1db40cf857a 0xebc57580e91182 0x20941878357019e) (w 0x5863618b5282a3 0xd5c0b0855702a1 0x290c4594151861e 0x60c7148151044e)) (q (w 0xebc1db87ff15d6 0x3a406788c113a2 0x546187882506ae 0x38fc2e682531e81) (w 0x1f745d389b106fe 0xde40c6839b161e 0xa560f78b7e845b 0x294a150c5b31531))) (q (q (w 0x3f6455342ad88ba 0x97c35b434b903e 0x16cc34984d30e6a 0x2ae42b6857b1842) (w 0x1c144128ca90cde 0xf4e644800086db 0x1a342f486410bf1 0x342c459447d8dea)) (q (w 0x2c34240c7ff01ca 0x2312247c33306ba 0xecc4e683691d4e 0x117415686c319ce) (w 0xab624788250cde 0x22921d9cde91a65 0xecc45983d11d66 0x3ce4334888d0796)))) (q (q (q (w 0x2c7c06c84810afe 0x210c15688c31522 0xc4c1db42ad858e 0xab6156848f057a) (w 0x18521d9cddb1189 0x191c5654481894e 0x15ec610448f89c6 0xd5c00044a78ada)) (q (w 0x16b42d98c208973 0x7d44e98726897f 0x185c00d453386e6 0x19046ea453f8e7a) (w 0x16c59945f98bd2 0x198e08f86368c2f 0xeda335c2cf19ad 0x82a344c357019e))) (q (q (w 0x9dc141420b8516 0xe0c13d868503f2 0x7e45c4828284ef 0x9ee1c1827b0d0a) (w 0x244c18382791c8d 0x43c1b34279858e 0x1bdc2da80aa8507 0x1cf66798a648d27)) (q (w 0x9340348a1b0661 0x3c408e8d288eaf 0x191c20b8c748ee7 0x10442d784c08fb3) (w 0x177c2a285e08983 0x232c00688be8fbb 0x20461e58d848fe7 0x20c63ff800d0ff9))))) (q (q (q (q (w 0x20de462800d1171 0x1ae435b86710ca9 0x214e66488b090a3 0x1aea41ec83d0001) (w 0x215e320866f08ba 0x230a42ccbb31181 0x273465446178c2e 0x7a17fc2ff1452)) (q (w 0x54c0b745018a02 0x5be2718bf682a7 0x35ca42dcda70fc1 0x188a42ec5730b0e) (w 0xbea42fc68f083a 0xfc207bc2d301ee 0x2d8c17082e5022a 0xfc637982c7000a))) (q (q (w 0x282408781ed18c9 0x19ac184486196c6 0x241a335c005060a 0x44447a48638d32) (w 0x22dc689880290cf 0xa545c680a4920f 0x2960e182c7000a 0x239ec73d0001)) (q (w 0x13e45ef4921969a 0x27ae55e8ade93a7 0x21024fdc2710729 0x1ffa50dc83f07a2) (w 0x136463a4a238b0a 0x28a600a8efe89b3 0x1a6634c85b713d9 0xc1433586cd07a9)))) (q (q (q (w 0x28a600d8a2887ab 0x9c47974a558a02 0x2a1619a8f2e94cf 0xf0a16ac2d50a01) (w 0x144c67885550196 0x14061b587a68197 0x24622c2c5851a01 0x49428a47a78b56)) (q (w 0x1c62092c7070ade 0xd540004a8b88e6 0x2a662da891886ab 0x1c72556cb710a25) (w 0x2af62ab8561199a 0x16dc47c84b713d9 0x5e454548f98dee 0x210c37b84f711f2))) (q (q (w 0x2a2e406870500b6 0x3dd42ff4acb909e 0x20345ea893b092e 0x2e2c48945ff8b7e) (w 0x263c507836909d6 0x61c37b8a430b16 0x340c42185ff0002 0x5544278acb1082)) (q (w 0x15cc22389188bff 0x336442a8adf8b0e 0x19d454c88ae9667 0x2ccc38e84470cee) (w 0x215437b835d101a 0x9fa457c7f119b2 0x5ec4894b3381fa 0x22ba0bdc5cf02fa)))))) (q (q (q (q (q (w 0x20bec84f0bfe 0x16cc4ce45ff968a 0x176a457c5df0bc2 0x134c4ce89190b5a) (w 0x3262457ca77115e 0x24645308d7707f6 0x6940988a9b09ba 0x3442185b10dee)) (q (w 0x5f44228acb1082 0x22bc42a43fb909e 0x138c42781a50262 0x5f60be884507f6) (w 0x210c1fdc00d17c1 0x138c6ec85e0933b 0xb0e4ce82c3034a 0x171c284818b1b8d))) (q (q (w 0x72c4234acb8b96 0x20e5c7490cd2 0x260438c89831e6a 0x1ca45f086fb1086) (w 0x155c1c2884102fa 0x5f416188450b3a 0x414181349307 0x1f5c07e8bdd0106)) (q (w 0x60c0c3818b0fe2 0x167442089830b96 0x260e0be82c3108a 0x18ac30785291091) (w 0x14a259ac1ed0d02 0x72c54345298c8e 0x157c6bf8abd1952 0x21243418acb0aae)))) (q (q (q (w 0x12c0888b350a52 0x1bec362890903da 0x26c44798a3f0d02 0x1e841c28b7b0e52) (w 0x16744c186eb06fe 0x2114215884b1076 0xec20e5c17d0586 0x2462161c3b51eaa)) (q (w 0x104404f49838872 0x136671a84d8813f 0x2b2e66380d10861 0x2cd642080031085) (w 0x17043b787bd05dd 0x16741164b43898a 0x9ac6408a98845b 0x2a6637b880d088e))) (q (q (w 0xc825a2c00317c1 0x191c51d432187ca 0x42608480009477 0x2a6c48c857b1f19) (w 0x26ee26e89ba969b 0x2d4e2d884471232 0x2dfe3378b710281 0x2e2e34a8c410e61)) (q (w 0x1d7a07dc0fb0001 0x23afc4710b6a 0xb2417142d385a6 0xe5c1ce82731612) (w 0x2e9e02d88ba8593 0x19ec42e85531ee9 0x253c37a8fad131e 0x38b445f8fab1276))))) (q (q (q (q (w 0x20840698b1906ae 0xf521abc00300b6 0x3eac12788b70232 0x376c4108369070e) (w 0xd5c001805b174e 0xd5e001805b1392 0x21647168e67117d 0xe1e02d88210a3a)) (q (w 0x6843f085971b4d 0xe1c02d88210cc2 0x27240018357168a 0x1ff21abc00300b6) (w 0x3f240004387830e 0x1984644819d168a 0xd74410818b0fc2 0xe1c0068e2d117e))) (q (q (w 0x258c451419d801a 0x258a1eac00d06ae 0x233dc00d12b6 0xaf46778f1f1d1a) (w 0x19ec4518e9f168a 0x3ce449183d51172 0x1474418895b06ba 0x3d5c35b43d5801a)) (q (w 0x248c261851f08ba 0x172c2e783070c2e 0x14740ce81f50f7e 0xb1c069800d1042) (w 0x25fc45f40d38002 0x14740698bbb1c5a 0x34e2ab800d1042 0x185c4918aaf1409)))) (q (q (q (w 0x18fc57d863b1146 0x3442088210a3a 0x215c6e988b8833b 0x256c26980a50c2e) (w 0x67406988590aa6 0x22ec28e8001058e 0x34e00688411042 0x2084069830f0d11)) (q (w 0x21644cf8963001a 0x34e1c7800d0a3a 0x25a0cec30f0001 0x17f409840978c8a) (w 0x147e08f8bfc861f 0xbc611982f1046d 0x20eac1d50001 0xbe400042f585ea))) (q (q (w 0xbde17b800085f3 0x21a3c3470001 0xbec00041038206 0xbf617e800085f7) (w 0x2086c2d90219 0x3fc00040f181e2 0xc46188800081ff 0x20edc1db0001)) (q (w 0xb4400042eb85d6 0xd361a6800085a3 0x21a7c34f0001 0x78400041dd83ba) (w 0x78e0f1800083c3 0x79218ac2d90629 0xb640f441e585b2 0x7ae16c81ea83d3)))))))) (q (q (q (q (q (q (w 0x2176c2ed0001 0xd8c00042f385e6 0xd861b0800086c7 0x22fec92d0001) (w 0x2acc000467b931a 0x215e55f80008f7f 0x242ecacd0001 0x29c4000492d9556)) (q (w 0x1e763ce800092b7 0x24c6cac50001 0x2e040004a719592 0x26564ca80009557) (w 0x2557cb5b0001 0x247c0004ab395da 0x24ee49d8000923f 0x24e0c9c10001))) (q (q (w 0x2d4400046a58d4a 0x2b166528000957f 0x24fbc9f70001 0x35c40004ac995d6) (w 0x3d607a8000959b 0x2046c08d0001 0x33cc0004aeb99de 0x26064c0800095db)) (q (w 0x2560cac10001 0x1e6c0004afb9ba2 0x2d166c080008f37 0x25a8ccf90001) (w 0x224c0004b5b98d6 0x189e31380009127 0x2113c2270001 0xb64709490f921e)))) (q (q (q (w 0x1e063c080009703 0x25decc470001 0x366c00048e791ce 0xcb6196800097bb) (w 0x25efcdb10001 0x1e54000415782ae 0x2aa655480008f2b 0x24acc9590001)) (q (w 0x3d740004be19c36 0x2fde7b1800097cb 0x2552caa50001 0x3efc0004c279b0e) (w 0x5d60ba8000986f 0x2221c2d90885 0x2c54000497592ea 0x2f6616c8bd8962b))) (q (q (w 0x2620cfc70001 0xb647dc44098812 0x116e22d8000988f 0xd2626c2d91ae9) (w 0x23dc000403585b2 0x91e123800091ef 0x234bc6970001 0x2ee40004c539e5a)) (q (w 0x6de0db80009773 0x2cf25e9cbd30001 0x206c0004b3d85b2 0x319616c8fb49037) (w 0x24bbc9770001 0x1c3c000430d861a 0x30c661880008e1f 0x2219c2d90865))))) (q (q (q (q (w 0x318400044418882 0x2e165c2800098c3 0x2344c6890001 0x206400040e981d2) (w 0x5460a880009033 0x207bc0f70001 0x2f5400040cf819e 0x5860b0800097ab)) (q (w 0x23b9c7730001 0xb6419045f98bf2 0x25e04b800085b3 0x37aa000c2f10001) (w 0x257a178c3d9137a 0x1152190c8b31c5a 0x69427189630a22 0x144623e88c487b3))) (q (q (w 0x364072819d1329 0x2094479850b137b 0x20c42ab88b30dd6 0x133c2ef858b0afe) (w 0xd2c3f984a7070a 0x3b4c462434b8af6 0xc1c1c281fb0fe6 0x142c3678115060a)) (q (w 0x127c1a588a518ae 0x1bac4638557094e 0x22cc41289bd1166 0x18121a5c57f1062) (w 0x67449846058bd2 0x20941a582ad0972 0x1a7409942ad834a 0xe043b8434b876a)))) (q (q (q (w 0xb7a34ec74706f6 0x388a16fc0e71cb2 0xb44373493186fa 0xd3417d470d8e1a) (w 0x15240a7434d85a2 0x152627b8aac829f 0x1d1a4dec6f717fd 0x2e0a110c8f50442)) (q (w 0x2dd47994aad89ee 0x2dd60c987970012 0x13dc29f812514f1 0x49671a85ab1056) (w 0x32c20c811f0a61 0x20ac09286d30a2a 0x32e27b8e350b56 0x1894092c08910ed))) (q (q (w 0x1f3c02b84c10d02 0x43c73e85150192 0x133c4e3841111c6 0x32627b8aad0a6e) (w 0x359c06480cb08f1 0x32e27b894c8193 0x106429b8ad30035 0x38428983c3023e)) (q (w 0x32427b8e7b01e6 0x15dc27b85150196 0x15b42bd8b068193 0x34ec4a485268197) (w 0xc0c3668b7688f3 0x7d431a88a30802 0x376c1c288be8983 0x3d7c069452786d2)))))) (q (q (q (q (q (w 0xbfc42040d38b7e 0x34c4518b2b0c7e 0x228a17fc8b91042 0x22cc17f835701a6) (w 0x257c1d742ff9172 0x18965f089c88a7f 0x225c2ce81ed147d 0x22fc1b4838f133e)) (q (w 0x12e45f0845b15d6 0x155c60385ca88b7 0x58445a81830d4a 0x6740748689157e) (w 0x12e44108a0508b6 0x9cc18b8bae81d3 0x3abc1268ea71f52 0x22e434a8bd5116e))) (q (q (w 0x5e452486751572 0x11ec41087051bb6 0x257c2da85b71ae6 0x22fc37b88210a8e) (w 0x1c2c2da872e84e7 0x357c76a445b8dee 0x1cbe0648ce71dae 0x21d2158c2b10d6d)) (q (w 0x184c63d482b91a6 0x1b6417c48d387f2 0x25362d88be29293 0x20545838c5f170d) (w 0xc0c224869c92bf 0x113a4e3c6cf09e2 0x3ca42b349c98fd6 0x24fa53ccbb706d2)))) (q (q (q (w 0x1bcc3bd463d8c7a 0x7cc08a83068ef7 0x4c42458d4e955b 0x193430041318b62) (w 0x4d2569c3e10ce2 0x11a25c1c075023e 0x1eea5eac0f901de 0x2f8e33683430efe)) (q (w 0x2822511c33d1445 0x5444384bff83ea 0x13242c8879698d3 0x1f8a635c5cf0b96) (w 0x60c0d085cf0996 0xcf476d87fe98f7 0x140457f4c838666 0x39c35789f50a03))) (q (q (w 0x292412f86b295ff 0x210c1628dfe9913 0xd8c07d82f69947 0x32ae41289f6994b) (w 0x32ac1b48e871225 0x32b66928e489957 0x22cc07289470cc2 0x3122658c7ff104a)) (q (w 0x14445484c49904a 0xb92288c8430c6a 0x1bb41638c49195a 0x32ac06c80690206) (w 0x20947d58e489523 0x20a41174cad928e 0x27fc0f68cad0566 0x32c44a380ef0376))))) (q (q (q (q (w 0x32ac06c806906d2 0xace41289f71522 0x2a4613e828113fd 0xd2a624cc491195) (w 0x7d406c8a4b021e 0xccc28888c5161a 0xed41d882af15ea 0x232c42182b3104a)) (q (w 0x232c41289f71892 0x189c414813c855f 0x2cfc46042b38206 0x31a408188250af2) (w 0x1ffc4758c688697 0x43c28c434b8696 0xdc459883050fc6 0x25dc0f182c50f9a))) (q (q (w 0xd2c19982fd05ee 0x31a408182b31086 0x40c0a4808c8567 0xed6159818318d2) (w 0x31aa288c3330695 0x15bc4608b71093e 0x231c3ff8ad115e2 0x1f8a28cc557110e)) (q (w 0x2dc60cb89f79926 0x31a442b85190a29 0x2dc40818107114a 0xb44126826f0696) (w 0xbf417b81e10dca 0x60c1da88430a22 0x20940818c690566 0x43c0378138820f)))) (q (q (q (w 0xdc464983050fc6 0x78c16282d30f9a 0x23417e82f71086 0x371405084a6811b) (w 0xe6c3f182990d86 0xe6a050c3711926 0xb141b883031fba 0x20640ee807305ea)) (q (w 0x23407d87ff030a 0x230471480ae8567 0x1f8c03780a11386 0x210c3ff81851926) (w 0x23407d88190566 0x23619981071166 0x1ffa050c2d305ed 0x60c0c2813301f6))) (q (q (w 0x189c414808d11d2 0x16451c822e820f 0x189c41481070242 0x2302083c08d03ba) (w 0x1f8c14c818d1b8a 0xdc44d68395072e 0x1092028c05700a2 0xda41b988cb06c2)) (q (w 0x328c46282d1104a 0xc14162830703da 0x1f3465188c50c0a 0x252463082fd021e) (w 0x206417c82c514e2 0x234083884300a2 0x14440c82f905a6 0x15e0838843011a)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,70124191552762044386181172),(1,6980034645),(2,67),(4,436884902144081949),(5,1044947826982289544),(6,712789),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,3689691127350883926025),(24,515044718053547161499015979150),(26,586853704731351955505675550773),(28,314468810091798112895806906397),(34,32040076413534073967386652),(40,64683102874126154188947497),(43,567041222313194041047549222964),(45,1744983),(52,140200686117036),(54,653661659850430338636724617220),(56,1044945627757289607),(60,8191322712472826683433),(66,70126183868681498664444068),(68,15101255873),(70,69218899208110682738761780),(72,8486533699387809702057),(74,257522661627212913174414745632),(75,571997516975338937817461235764),(76,69823350931504),(77,3914977999496187675971710406951044),(79,968387732828618887),(80,846777894948724788),(82,32040371597466399393783837),(83,122607224619151),(84,125909249630372),(85,1108007568822427798),(87,8265105201110352314453),(88,8265082702908995412124),(89,7637744768020833730696),(90,515044718053547153251739172996),(91,436900846606229533),(96,436900845800923153),(99,106114214813768),(100,123709488275657),(101,8302030246897937604770),(102,35062833733974058477264941),(103,869295895031857204),(104,127008962699471),(105,1013426477881368663),(106,10133946418),(112,1335399),(116,954873634873835572),(117,3099179117818564100100),(118,140204511650014),(120,10000425012),(122,6198813155830515793960),(123,959370085729984564),(125,10537312308),(127,10000310324),(129,14295408692),(130,123709957939360),(131,69218899208156313880633396),(132,117108525670452),(133,4362469405),(134,7822122130718134927413),(139,418870503634346005),(146,1035951623782580288),(147,1573027),(152,1148541614467686593),(160,129757876101316),(161,4501284810151336230941),(163,35727262197876672828555502083728638084),(164,12684107808),(165,522468140014272531),(167,121508518396059),(168,117660696887348),(169,547226323740569426758552666252),(171,123706400809012),(173,51130847731741),(174,515041393802709141946427908232),(176,990895284463927348),(178,102265387180181),(179,17114300509),(180,117660629762112),(183,8560302670631664877704),(184,123709353992393),(186,8412728699897227935796),(188,1148553157863252130),(189,436901396831928373),(190,106114147401768),(199,292768063391244305),(200,864776896872185889),(206,12953526324),(207,126458937974886),(212,103908144218140),(213,954875284611965093),(214,869299194305052829),(215,127558449995952),(216,140204511649982),(219,117110941704244),(220,15369576611),(229,110513871978536),(231,10773132750418941878276),(232,10773348923201055662084),(233,995408780232728640),(234,95119098552372),(237,92919806599220),(238,125905424130100),(240,125905692565556),(241,125905155432500),(242,774711505958502453),(243,1026915284316102788),(244,1026913085091250229),(245,1026915284114505781),(254,905332389907341448),(258,8412237773999182356521),(259,95668787273862),(260,126455515512999),(261,126456656355462),(266,14647097636781151133702),(272,551275048792415818920908291244568434851844),(274,15235514556),(275,117110941753396),(276,8412728728488288780476),(277,16040190086),(278,572015433302425665),(285,32038895677780574146494492),(288,11073396756),(289,53332488618063),(291,120957957349428),(292,2150175607069564678944540112306220),(293,3837377684775725768740),(294,102266259734690),(298,4280108551390592573478),(303,105016045478050),(304,1884323),(305,936859236700815505),(306,125355601207437),(307,954873628364275740),(308,807168341448901064183173947460),(309,1148553159809663138),(313,64987585093062865529241641),(314,102266460979345),(315,572014334193319983),(316,2150190453584585937943940529537028),(317,69825900986415),(319,959379434061930644),(321,10134478901),(327,126459139653737),(330,468401852191678500),(331,609138438975003871660595593416),(334,4362461201),(336,140202833731744),(339,32038895664264827462058000),(342,1013427578131193942),(343,7896075759441578803286),(344,1071986467646333073),(348,2150175607070007400802309141545004),(353,869299194036502688),(356,157908632347869603129126486432674708979732),(357,140203236565158),(360,12550823988),(361,12013690932),(362,9076816011044274528403),(363,125357748674665),(364,70126147137343280607723573),(367,46733271146501),(371,900801844728102964),(372,120960574849212),(373,98417364869172),(374,103916265316404),(375,13503588686185123004494),(376,4280099535395781509125),(377,103914923008052),(378,846777896962129972),(379,846777896961998900),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(383,8301998720050740904020),(384,6510272577),(389,1013428127551193233),(390,8560329707622189310004),(391,1148541614467702977),(392,12416524340),(394,105565532782645),(397,10133938235),(398,1076484019892854953),(399,973055933638228861789749477414),(400,7896161332784381919316),(406,106114818744372),(407,1148553159809392795),(418,32038784983802034472189980),(419,106115557187636),(420,7121271971552024608925),(422,842263300809064500),(423,12685107252),(424,1144040764491153513),(425,1000293939048493144323469443104),(426,106115556941876),(427,1040437623774699593),(428,9408708773486836072605),(431,127558852305022),(433,12684861492),(434,103915527094429),(435,8523259926),(438,1148543814162104406),(443,572010485164662857),(447,8523595835),(451,954848889419759649),(457,571992890830880815),(460,4095645602710534299716),(463,8523259942),(464,110621361574201334557949990),(465,139649050722388),(467,807170154911494033511581073480),(468,15101239489),(469,140203706294487),(470,4280086028997496553522),(473,1148535565475168342),(476,80273342496835),(477,8560302676679113359536),(478,97315302416444),(479,262468981064588178354757353476),(480,224307217989731),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,1013427024684040328),(489,1148524018724503604),(490,68009899642092839919869980),(492,8301940165559004364936),(493,262471399174598936929398964252),(494,8194355953691415560143200380420102),(501,9408879935014238273736),(502,1040453574143418566),(504,314468809648945633144055562258),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(509,11275001896),(513,2150150837085292667578302660231172),(515,2150187977402091431328198667976710),(516,9408870918468261920820),(517,12027664488512367419398),(518,807209142769176605302465347656),(519,12027736550504854511622),(528,38387896246746154290192452),(531,1035941177416278150),(532,124809201172684),(535,1035953273654026336),(536,125357748715625),(537,1040457422769291317),(539,1126029663510429853),(540,15101288663),(542,123709353918621),(544,71939794170730649237487668),(545,70126147164355530308223029),(546,901255411285903342000925081620),(547,17114521807),(548,468430992672440327),(549,123708816982176),(552,127007486189744),(556,1567305453124837404),(557,140203706245335),(558,125907034841250),(559,4058770141607484596265),(560,9076843046387410395302),(561,1148541614467752086),(562,15053020595190753755202),(564,923326993851793540),(565,131398552559657),(566,262472305979671133941301526556),(567,932334193106534532),(569,995412629463040040),(570,986377388634980484),(571,31435797989182994966487072),(572,8560329651540451844118),(574,1148544913941840040),(575,468425493705203782),(576,4058752127208774164559),(577,292768064733552672),(578,67103315764164038528655458),(579,2211045120614873819911350741155844),(580,46733271146525),(583,9408879932814342496418),(586,936859236700815493),(589,9371909865323597627440),(595,1013431426556215382),(596,19275915559573267712185518842930806816),(597,1013430327111753888),(601,12818227222),(604,12953559092),(607,9408852910117939150934),(608,64080447601123426092695593),(614,101553347930352102320373776),(618,138003139313814),(620,70126220946838673094656133),(623,1062970472768520342),(628,120959232491682),(630,1144000075715584033),(633,140203235401781),(634,6308945939),(640,262473513872351464558688509956),(647,50583239688212),(655,1040449725718405255),(656,56823793634942564652703812),(658,981897982155915292),(659,127007820775487),(660,1071983719337238694),(661,127007083225174),(664,122060220711062),(665,572017632728326185),(667,1013428127551529110),(671,524944914264602173229702824020),(672,103911633887268),(673,77077323003628769311244420),(675,9408839394919600980130),(676,8449599697538193727694),(677,76775866352537745550262422),(678,137454793007317),(679,122608030015634),(680,1031448024156020871),(681,123709890871380),(686,1148524019194282141),(691,495453140528185385),(692,17046528094),(696,572010483352412177),(700,8301994201055870820500),(702,12953346100),(705,905311496099233937),(706,117111478526085),(710,1108012517094449353),(711,122408425186410819356295234),(713,58830784634918),(719,121510330744928),(721,9408947485160425136290),(722,1148544912062988341),(723,481942341511979081),(740,287234733948715496392408727572),(744,9408884439714182652111),(745,981890832444645522),(748,418870503634501661),(755,756685010740740136),(757,15436906723),(760,125908377215139),(764,127008962355252),(766,120960574963764),(767,846777896961876020),(774,1148544913338015906),(776,9408884438606012751904),(779,15302574180),(780,38387232150448702736736333),(781,69827176546369),(782,1076488417469587590),(785,1071984270166769830),(786,7822288774895504097332),(795,1040449725516660871),(798,3726656680789190975524),(801,1008924524165496928),(811,15504023715),(814,58830784897094),(816,1148524019194282144),(817,127008023134343),(818,123708548390981),(819,1108012517295775942),(821,3910988990995329368068),(822,200118431744044),(829,137453718708276),(835,1108009767845683378),(836,869295894025207860),(837,1648386740299874350),(841,140202431144086),(843,14765482036),(844,1148553160413601999),(846,32038969473756369778688004),(847,1144045712428351662),(850,9408947469215425904692),(852,9408947491206262562978),(853,127557107581073),(855,53330676531260),(863,3726625148993387438100),(864,13429698115552707969092),(865,15369732284),(872,20273079947803985136043448682431397938),(896,9261373541367915528358),(897,4422080338314117699579800034803847),(902,9408947487359112798260),(903,1031422182813761588),(904,70126220901799928511668391),(919,123709488275644),(922,140203706269886),(923,85771571437601),(924,436895897461628957),(925,1751936540138848260),(926,64987621964039613358063668),(927,1769950938648330244),(928,1787965337157812228),(929,869298094524981415),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(933,1126029663510569148),(934,2656412220204165152772),(936,3350793),(937,436899746289295377),(938,8707876633667238756512),(939,631407757643117854173751951514),(940,69823350833169),(941,3350811),(943,9408947489558740263112),(944,1013424278723928224),(945,3350821),(946,1044961022799741101),(947,252559716987521837668862312452),(948,1769972931565568044),(949,14352044320389790793794),(950,1783483730447679532),(951,14499618272979467206722),(952,1819512527466643500),(953,7933005276386621022260),(954,1176501089039917271056484411686916),(956,14905446628855168466976),(957,414377898989232148),(958,1182081066944954317904660119170084953718407174),(959,3350845),(960,9371653123861893611572),(961,1044961022799651021),(962,262473514794769751731304177668),(963,103914653884478),(964,106115557081250),(965,140204243214558),(967,53332488560657),(968,3318087),(970,140202497777716),(971,14942340130748496445506),(972,14610298737421724516418),(973,81922609545268),(974,103915527094324),(975,105015239254048),(976,117659019157544),(977,17614238548355979832402798062946484240),(978,3318097),(979,68010305569566948811145256),(980,10805059644),(981,1026930679156711529),(983,15101313169),(984,80273342496875),(985,1026900988382969956),(991,846777894210412596),(992,900800198816596040),(995,954843394345042004),(996,864771401797632064),(997,1143994578694602878),(998,963850593599782998),(999,1035908187637710950),(1000,1008886589873487968),(1002,657604719426961424),(1004,1040449725382860933),(1006,123709756670112),(1007,14698586312),(1013,119860794826885),(1015,117112082866309),(1017,139652339761278),(1020,436900846203641888),(1028,140202967949502),(1031,123709488275604),(1032,1062977070776754213),(1033,13758898333),(1035,1044958822098567304),(1036,963852242866847796),(1037,959370087072415796),(1038,9408947493955041632418),(1039,17114603739),(1041,9999654948),(1045,69823768085962437826478144),(1046,60480052568102),(1047,990895282651799685),(1048,117661972529180),(1049,56631627014151),(1050,131406069620886),(1051,126458200227942),(1054,1126002173102276660),(1062,68916815457832183499653268),(1064,71939572706205778146885800),(1065,76774168680054334345707549),(1066,117661972627496),(1067,117112082825268),(1068,15034138720),(1069,7822068058931814105161),(1070,118211795779636),(1071,1044962121573064870),(1072,574474001885821943895133003829),(1073,1148544913673674942),(1074,1008885487811174433),(1075,262463237744544753136515080196),(1077,571992889958408224),(1085,995348848862035985),(1088,1148541614333116564),(1090,127008694149255),(1092,5839003701),(1094,3984965149812410720297),(1096,35062686146492527439945764),(1097,120960709206068),(1098,3837377668281373466665),(1099,110513871986854),(1100,292763115253374996),(1101,619028357324096069213833412762),(1102,125357748199465),(1104,19275956037725488262696618093675855876),(1111,9408852904617293643816),(1118,11207688245),(1124,135254360244371),(1129,8191322703676733710398),(1133,123705862881296),(1136,1040445876622377156),(1139,8412706195643724701748),(1140,4362567712),(1141,4362567709),(1142,463922444504809545),(1143,1035953271506542656),(1144,1026930679089012800),(1145,69825297276990),(1146,262463237744544753136515039236),(1147,74659582035878196991557684),(1148,140202162667727),(1149,468430990793293846),(1150,106115624304809),(1151,71335183677961896652873934),(1152,19275956037725488262696618095085256710),(1153,140203706269907),(1154,1031441426616492168),(1155,68916593840137637621833778),(1156,8254898198),(1157,8523595798),(1158,51682885394454),(1159,14295474228),(1160,129757137772692),(1161,4161183766),(1162,5838979125),(1163,17114693852),(1164,981897982156013608),(1165,1148539965200285846),(1166,1026906483994468380),(1167,959382182840803380),(1168,465521069196382937781298036788),(1169,130306355789908),(1170,16577822940),(1171,17047216301),(1172,495453140528439366),(1173,17114562748),(1174,56826302446170987848826932),(1175,17114636508),(1176,2576128482901691196567571035996166),(1177,125909182619817),(1178,1035937878343753792),(1179,274854729019115366590001463342),(1180,123709958095049),(1181,140202498072628),(1182,64987179143083960426365063),(1183,3837377681477190885412),(1184,127558718603460),(1185,8707894651363880632489),(1186,1040449725517078678),(1187,3557064724),(1188,1112490274037334068),(1189,436895897662758932),(1190,1148541614467702944),(1191,17114693820),(1192,125908377215123),(1193,69827176415297),(1194,16779018301),(1195,3984965149814021595209),(1196,1112492474402766900),(1197,101166949441588),(1198,833251697265803292),(1199,574470072618604241376110510144),(1200,140202833797310),(1201,123709823721632),(1202,9371648620262064889941),(1203,137453718962285),(1204,15839232179),(1205,101709120962600),(1206,1143996227424780340),(1207,137997232881726),(1208,262470492037476332793191841836),(1209,124809335267502),(1210,101165607051316),(1211,959370087072161844),(1212,869299194305118377),(1213,7933005284632488460420),(1214,70126220964851422269546664),(1215,140203236270242),(1216,137453719003188),(1217,8302003220352572129320),(1218,69825498578961),(1219,1067474072261771469),(1220,125909182521477),(1221,5838979122),(1222,1022420481855488052),(1223,140204243140798),(1224,117112082505876),(1225,1044947826982305928),(1226,7121271963854503575604),(1227,14765629628),(1228,13758857373),(1229,69823350833184),(1230,14362673192),(1231,954851638131720256),(1232,963858837386477632),(1233,8560158546095726952584),(1234,10133970997),(1235,4280113056093489889316),(1236,88521222914112),(1237,4280027468456700321821),(1239,69822882403525879189782660),(1240,69825498669118),(1241,130857454837968),(1242,522474188402360356),(1243,1044952225297277064),(1244,137454054645948),(1245,15101313229),(1246,9408839394920943370390),(1247,1040453574143320214),(1248,137454054252596),(1249,17114636476),(1250,9224371956933029240979),(1251,17614380569794185001388756693380546564),(1252,8043685748527271575685),(1253,463926292795432998),(1254,1040457422836760776),(1255,7416460413525734768776),(1256,106115221553309),(1257,120410818715796),(1258,103914653884464),(1259,292768064196575261),(1260,869295894964789408),(1261,69823350849574),(1262,7121289990348647751840),(1263,101164196749333),(1264,828750302903599237),(1265,950370033166598281),(1266,14765531309),(1267,3837386691974577856580),(1268,4685936918815998222377),(1269,74357498236005668173193351),(1270,140204243271902),(1271,32039670540121858879045636),(1272,4280122063292744507433),(1273,106115355779234),(1274,63775701377060),(1275,963849490866380841),(1276,1144040762612105321),(1277,292768064666460199),(1278,954843394345042007),(1279,4161183782),(1280,454910296508121096),(1281,3984965149814021595204),(1282,1031434828539986082),(1283,3837377660034230853670),(1284,69823350874150),(1285,3984965150914137202761),(1286,772460822341068900767429617575910729557109185769000714244),(1287,436895898602479645),(1288,8523825246),(1289,76775866312002599587446910),(1290,8412616123095850721344),(1291,869299193499615293),(1292,130857454665901),(1293,7822320299544079278120),(1294,97311141625888),(1295,80273342496855),(1296,454914145604223049),(1297,66801047699485813583093813),(1298,414377898519330836),(1299,9076816018191838306482),(1300,981900731069595794),(1301,3837386693624248025165),(1302,81919790981188),(1303,123709957939393),(1304,60480052314153),(1305,495453140528119846),(1306,8523265057948307865736),(1307,382843355278901268),(1309,1148544913673625776),(1310,6789108966739917545608),(1311,69825297104934),(1312,15435874391),(1313,436900846605959197),(1314,122602056810528),(1315,5839003686),(1316,140204243271870),(1317,3557081110),(1318,8560320698775009263749),(1319,47833453936662),(1320,671091873372586025),(1321,125909182521520),(1322,609134811680946110720869097650),(1323,981897982156275784),(1324,4362510374),(1325,1753251),(1326,1031441426079555753),(1327,64987621774860940143501365),(1328,140203236532443),(1329,140202833731774),(1330,118211795779732),(1331,262474118076943804446558969862),(1332,35738289086493),(1333,14965989446),(1334,5839003698),(1335,130857454641328),(1336,1022418281489924148),(1337,1013420430366113928),(1338,32038969428721474224758790),(1339,123709353992352),(1340,9408839333890665005097),(1341,3837377677628094578708),(1342,1130521714037350462),(1343,10133946421),(1344,454910297112125460),(1345,1013428127551529120),(1346,17614339910880350967769306588158156806),(1347,314470321470415540720478142508),(1348,105007722922001),(1349,1148535015921221672),(1350,1144031961552789569),(1351,101166278246535),(1352,7449518127),(1353,140203236565127),(1354,35062243352584862363623495),(1355,1125956538469883945),(1356,9408830387721688383528),(1357,123709488226464),(1358,905324690909929605),(1359,9076870067985173766183),(1360,101165808402565),(1361,117107921231941),(1362,101166076895284),(1363,981902380739707084),(1364,990898033242832948),(1365,117112082505780),(1366,3355779079),(1367,1026937826451808308),(1368,139653010940109),(1369,7859218300091715706932),(1370,126457259827241),(1371,9408879931166014644392),(1372,16779092156),(1373,56630687899713),(1374,71333744557133643148599336),(1375,9113718496494001389620),(1376,118207835955252),(1377,9408911461310067622054),(1378,905324690909732916),(1379,887266306565939208),(1380,1148524020670677044),(1381,968387732761280617),(1382,1031445275242733620),(1383,60480052568105),(1384,14905446628856040898589),(1385,125909249663177),(1386,8781690628810659381398),(1387,1040457422433992870),(1388,567044548113797287115417518152),(1389,14905446626656480772125),(1390,1026935627428962436),(1391,9408834891318295765032),(1392,140202833797267),(1393,14362534021),(1394,631425288912419899384035377314),(1395,129757137567867),(1396,8781690632659889864870),(1397,869298093518225460),(1398,7268863942936511954996),(1399,140203706269911),(1400,123709354033300),(1401,1035947774888738918),(1402,1148544911525945506),(1403,8781663611061588770958),(1404,1035937875927834652),(1405,123709488275508),(1406,1071984270032773325),(1407,157908632550740743607182213245514581082133),(1408,9408947485158747242658),(1409,125907236257956),(1410,122060220711091),(1411,8043748802220925706402),(1412,292763115857379348),(1413,8523538485),(1414,4026966036),(1415,69823350931488),(1416,959359089606967336),(1417,1026944424730042468),(1418,1026923531727077428),(1419,571992890360987677),(1420,15302557813),(1421,157908300264026684373581145366796356141092),(1422,74357129229031411410845828),(1423,454892702778335252),(1424,1144000075715321916),(1425,1148553159809433786),(1426,9371972920119111884869),(1427,15369535651),(1428,1144039663100477545),(1429,1026937276695650388),(1430,123709958095055),(1431,140202833838287),(1432,35738288988177),(1433,117111747322013),(1434,963886879764971560),(1435,8560329651540653170750),(1436,125358688600164),(1437,4362510365),(1438,7416455896730692649013),(1439,6510092348),(1440,12012994582),(1441,172883715272960446481429991568464832700482),(1442,140203101757492),(1443,1031371049415385108),(1444,436895898267099168),(1445,117661972824128),(1446,8302016736096840581160),(1447,382843355748802580),(1448,959367887646392372),(1449,9408852907369226895400),(1450,69825498677280),(1451,12684369985),(1452,5756041750219114160188),(1453,968391031362986036),(1454,53332421550112),(1455,121502545199169),(1456,8707854090377985540253),(1457,69823350874134),(1458,522470889196527684),(1459,572010485097168925),(1460,572010485097603104),(1461,140202632470718),(1462,3726625153942532038697),(1463,617050326775963684),(1465,4362469408),(1466,172881056634397473912851360449038502928413),(1467,468430992672604201),(1468,468430992873930793),(1469,8523726945),(1470,1049465172316979241),(1471,1040457422635442382),(1472,954848892909838389),(1473,968384431541878919),(1474,869298093182459956),(1475,981897982156210240),(1476,8523227183),(1477,9408965512754483560623),(1478,47832111587335),(1479,963875880353570880),(1480,123709354008769),(1481,70126220825214540153864254),(1482,8523620411),(1483,486445941139210276),(1484,53331616145440),(1485,117660629925952),(1486,15369470139),(1487,35737282281494),(1488,572010483352510493),(1489,1040453574143393993),(1490,121510061416542),(1491,7181361236),(1492,8707800048278948495422),(1493,4021795574921199894572),(1494,4021795574921199894577),(1495,490934144717955118),(1496,522476387627212836),(1497,15033172055),(1498,1062977069368598703),(1499,468430990793490473),(1500,7121204412059384610868),(1501,15436791910),(1502,123708011577396),(1503,3837386693622905561120),(1504,129757070459037),(1505,59380540940324),(1506,262473817100029646078455365636),(1507,4362485798),(1508,3837386691975785865248),(1509,4094124070),(1510,200118431785009),(1511,1148545463832150192),(1512,4280131071041889673284),(1513,869298093182582836),(1514,923326994590113926),(1515,4280113054993441464356),(1516,7379400237759766896661),(1517,4021809092317285990449),(1518,1148539963656527924),(1519,69218419633342799179481140),(1520,140200685936692),(1521,32946032777861764011622428),(1522,6789185535631103860788),(1523,76774648804329548205760565),(1524,140203236507838),(1525,1071983720276877513),(1526,1148544913740849353),(1527,468430992873545735),(1528,905311496569012357),(1529,572024229395554336),(1530,108312969494662),(1531,611612505554079163135789662260),(1532,468396903785209861),(1533,1026940575633997924),(1534,1040449725718405270),(1535,572013781887393833),(1536,56629546786838),(1537,1044941228771451043),(1538,119687567288493310613225538),(1539,1144030860094988372),(1540,468429892288651341),(1541,141574580437445222013958393585373624475652),(1542,4026966052),(1543,69826370846779),(1544,140204243165391),(1545,8560329699926614810769),(1546,1031448024021835924),(1547,69822545518633),(1548,121504558489632),(1549,12064648055249806393410),(1550,14905446628855839596585),(1551,17614238568165740544017971682778382365),(1552,981902380337037398),(1553,21103644601263457654040081686669410348),(1554,129757137567931),(1555,15369314356),(1556,468430988847120392),(1557,1819515279198765102),(1558,8523427204579470598241),(1559,56631627472937),(1560,123709756710964),(1561,9408879921819226218658),(1562,1040453574143418569),(1563,117110337675316),(1564,8560329699926614810760),(1565,1040449725382860936),(1566,8412674679794329354372),(1567,70126110207819738898407560),(1568,8560320698774203703348),(1569,56630419374121),(1570,106113677393948),(1571,7084410015748688412725),(1573,1819512527936544812),(1574,139644419891253),(1575,15504023716),(1576,121502545199136),(1577,120957957324852),(1578,71335183686950952019296418),(1579,287234129043011769866463117318),(1580,123705863176220),(1581,968384433152589959),(1582,7822068058931142991945),(1583,1044948926493933704),(1585,15101239441),(1586,851272699623800885),(1587,74357719596928504702484630),(1588,117653516058676),(1590,8560226111637156855941),(1591,70126110207819738898301060),(1592,15101296785),(1593,70126220951342272520454278),(1594,1044949476249747589),(1595,70126110207823587592184006),(1596,468430989316923428),(1597,64684652517727985229021257),(1598,8523395679379461947524),(1599,1148555360443285679),(1600,17114505421),(1601,71334925355913894225748021),(1602,12886466733),(1603,3837359659931050475552),(1604,77078097870503344243974306),(1605,1108007568553951303),(1606,1067478469435760772),(1607,38387121438456313838903358),(1608,56629211316271),(1609,4362412049),(1610,468430992672694351),(1611,901251784397691971129102073876),(1612,140202431144134),(1613,5922750837791199965689772211765252),(1614,1076486768202145926),(1615,59380540940356),(1616,1144032512986611838),(1618,101167016419380),(1619,123709353918612),(1620,16779092188),(1623,959367886438375560),(1625,76775497453693314849685697),(1627,8744279165676485886020),(1628,8744279165676620128324),(1629,56629211340841),(1631,609136020496080754009288392838),(1632,1004356048922083357),(1633,589329582891155048028036677700),(1634,6510272597),(1635,126457260343401),(1636,572010484694515741),(1637,101165808386183),(1639,572013784034951209),(1640,129757876101284),(1641,1108003720128938134),(1642,15369789628),(1645,4021795574921199894565),(1647,10810269458237556883522),(1650,1031445275242807497),(1651,129757473317052),(1652,1062973220607885481),(1653,454914145604149268),(1654,126459138875433),(1656,120960574963845),(1661,108314244595845),(1663,140202632265903),(1667,69823350874141),(1668,1013431976714305681),(1669,15101239456),(1672,4279937388216808874004),(1673,382841706011574301),(1674,522464290381668381),(1675,46733606690845),(1676,122060220784775),(1677,138003609215111),(1678,129757137608861),(1679,123709488226439),(1681,123709823385745),(1683,7379526384728821727260),(1685,262463237855265752723526688774),(1686,55528894308372),(1688,522446697188958253),(1692,1108003719927685270),(1694,628947897160025246942979834006),(1695,76775866352539395421782166),(1697,117112082899092),(1698,53332622934081),(1701,1108007568553951367),(1702,123709756727450),(1704,53330676531248),(1705,6510092336),(1707,127558718603428),(1712,8412728724639796789448),(1714,522453294459887636),(1716,14295908509),(1717,14430150813),(1718,1148541614803312848),(1719,959372835851313302),(1723,1108007568822427783),(1724,127008023060627),(1725,7563957791726800871560),(1726,436891499951816733),(1727,123314344747336099095494722),(1729,127007486189734),(1733,463926291520200745),(1734,56631627259945),(1737,557138911957730230371707494453),(1738,314468809833471633322033012780),(1742,15089819494550180372486),(1743,1148544912062988454),(1746,53332622835729),(1747,53332622778385),(1748,35737282355232),(1749,14905446628854698606621),(1750,292763115857453076),(1751,14295474323),(1753,6308945958),(1755,103912372183072),(1756,69823350931485),(1758,1040457422434017446),(1759,53332622876701),(1760,69825498677277),(1761,69825498619933),(1764,1148544913942175945),(1765,97317584117822),(1766,17114439868),(1767,12684107805),(1771,1031442526463664276),(1773,17114652862),(1774,70126147164364328548991125),(1775,1013416031782633648),(1777,617050326306177060),(1778,9076798001593970114583),(1781,454892702778163205),(1782,8744279165676485640228),(1785,90715413979165),(1787,114905475432480),(1789,56631627399206),(1790,55529364168745),(1792,995401077208121372),(1793,851235858467405865),(1794,13758931132),(1796,1062963875161702575),(1799,140202833797265),(1803,1148538315932745878),(1804,2550317075),(1806,1918587496001439842308),(1809,2576128482901506729126833940480006),(1812,139652338819167),(1814,1040471),(1815,9408852905719624155286),(1817,122060220211335),(1819,69826370846742),(1821,454907547729051716),(1822,74357719601440902302277839),(1823,53332622811168),(1826,1144037465621504206),(1828,8412679160296561352741),(1830,6789194545579271716903),(1831,2150158272886700134584118252052486),(1833,19275834343267866352692088810019897350),(1834,1008926177124515936),(1835,130857454641353),(1839,8707872125669363646620),(1841,15839494323),(1842,123709823779009),(1843,1148541612990996642),(1844,999917328266281095),(1847,454899300049502253),(1849,1918587497101152796676),(1850,69825297096763),(1851,3837197511650619736100),(1852,262470492295739760873408970758),(1853,120960574890117),(1855,69825498677328),(1856,56630687735849),(1857,108308070047764),(1858,8523538497),(1860,9076870068535266394151),(1862,12818505781),(1863,454892702778236933),(1864,3837251556495415607313),(1865,56628405936150),(1867,9076870068535266394247),(1868,140203236565190),(1869,8486403073003550941265),(1870,15101141149),(1871,463926292795433001),(1874,56628070391816),(1875,56629010014249),(1880,436895898468089885),(1882,14905446628856040955950),(1883,1026942217787015196),(1887,125907571867812),(1889,69823350833181),(1890,968391030222250120),(1891,6308945990),(1895,125908846911645),(1897,140203236532431),(1900,3394583752918373408805),(1902,4685941425714160476201),(1903,10773132750418941878293),(1904,12013199425),(1905,4280113054993776877613),(1906,15089914069593136472110),(1907,1044949476249747601),(1910,212949263467218831024366600196),(1911,6789194548878142374023),(1912,16779149373),(1914,122604069830694),(1915,572013783833624617),(1920,427877702889340951),(1921,828750302433910919),(1925,4161232934),(1926,122407539720160235898421252),(1928,2150098845719447346883892655210500),(1930,3837377684775725506565),(1932,287233524912201913119432843296),(1937,46732801286149),(1941,88519209394236),(1943,262474118076930293647676858374),(1949,69825901010985),(1950,1040453574143418518),(1951,554003234286264358),(1954,959367885767114885),(1955,4279937393165282484265),(1956,8781713125361339580448),(1957,6308945982),(1960,7121298999747663904928),(1961,75566313325611861411479636),(1964,2150098845719558045365482201071620),(1965,137454323081373),(1971,495453140528414767),(1978,8265145769249046364316),(1986,31435871780652443064893447),(1987,126455716831366),(1994,2150175606465360032561456377667590),(1997,32038895677780574146437148),(1998,32038895686789422668619804),(1999,5354813651073422274213364413546500),(2000,9371648620261259255829),(2003,3837359656632179826705),(2004,486445391383273513),(2018,1148545463832027298),(2021,125909249630404),(2023,1044949476249747591),(2034,126459139391593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc47583630ffd 0x15c0f187cd05a6 0x210c04680511032 0x2344744051820e) (w 0x1440c1813680af 0x2360c287fe80a3 0x14602b805101f6 0x31a202bc1890fc5)) (q (w 0xccc4e1405180a2 0x2fe40de869c820f 0xb1c3768b0d05c2 0x363408888c3020e) (w 0x18d47538a4b155a 0xb1c44388c703ea 0x25fa090c8430766 0xda475388c5104a))) (q (q (w 0xabc18988430242 0x48638f882507a6 0x11f40f78e4914e9 0x231c1b483890606) (w 0x376c1638843110e 0x54442182c7155a 0x21c409081990ffe 0x6f40e0869c8567)) (q (w 0x2ab41c0811114ea 0x5441638ea71496 0x231c15988c503ea 0x4840cc87ff110e) (w 0x3f12159c84310e2 0x1a721a5c8250c92 0x27fc52583618222 0xd42fa81ed0392)))) (q (q (q (w 0xd637686b30cd2 0x162c4f280690e69 0x132c63d85cd0aae 0x112401a8653114a) (w 0x230c31685e51d1e 0x6843f18887118e 0x54416382bd0626 0x6643ff834b118a)) (q (w 0xd643881831342 0xd4327866f0d65 0x23f201ac871057a 0x21403481bb0a82) (w 0xaf4189864f0122 0x2461a581510dda 0x2142ab86a1122d 0x29d445281bb18f6))) (q (q (w 0x11240f681f9112e 0x230c31685e5105a 0xd434086950122 0xaf4163834b118a) (w 0x1ffc159831302a2 0x231c09089a10332 0x241201ac871110e 0x2164a885f113c6)) (q (w 0x24624584d11451 0x4864a884f9010a 0xb62159c55b183d 0x28a2090c1210c9a) (w 0x250c229848d095a 0x13e437083e50ca2 0x2144a885f113c6 0x24456641218242))))) (q (q (q (q (w 0x254427c80850242 0x113403a83c4810b 0x15bc00d409188ae 0x1344672848b0243) (w 0x25443f7864d0122 0x2461f280850be2 0xf2422980870885 0x1fbc3268091078a)) (q (w 0x17c44a8808510ae 0x1a44bc408587ca 0x13ec27c8a288123 0xd2e463822c85b3) (w 0x22021dacbb50f39 0x213c45784630246 0x2c5c41c43d3901a 0x2bec68580890306))) (q (q (w 0x26746b587f107a6 0xf96024874887a7 0x8b2212c22d1071 0x213c221c83b1096) (w 0xfec6b58842889b 0x2a64223847288c7 0x11f63768d1088e7 0x12361e984431089)) (q (w 0x210c2468473109d 0x34f46a544fb87f6 0x32a46464511823e 0x2c4428886d3124a) (w 0x13dc28a851319e2 0x13ec41c87df1516 0x14461fd884307a6 0x144428cc5571b81)))) (q (q (q (w 0x1fc427d883902fa 0xf4e1e9884508c6 0x118e1fd84731085 0xf4c0e5848d1071) (w 0x2d321e9c463109e 0x1b0c21c83331e56 0x344218443108a 0x1e9a231c3d31082)) (q (w 0x39942ed8a9b09ba 0x182c6638b35034a 0x118c41c83d30396 0x12366e087f088e7) (w 0x20e43378d1d157a 0x211427dc3d31082 0x213a231c46308e6 0x118e2318473925e))) (q (q (w 0x26cc219828918a5 0x17a43208783035e 0x3442180d11306 0x21241e98841101a) (w 0x8b427d443388c6 0x20ec4258433108a 0x9444fa443388e6 0x162c27e852e88c7)) (q (w 0xc0a239c4170df2 0x1e3413444fb870a 0xf3426484348a23 0x120e24183968ab7) (w 0x2d1a2edc0e50ef5 0x17c60728d130d9e 0x16862d085a908c9 0x1da4362878d074d)))))) (q (q (q (q (q (w 0x25322facc0f0e4e 0x25841b483970306 0xf4c420800d1086 0x18146dc884e8c0b) (w 0x10cc2bd856d1232 0x22442146058fe2 0x189e1e98841001a 0x179c372812b0bfd)) (q (w 0x2b8447c8835129a 0x19462d78d190756 0x1b4c36e84b70a5d 0xa6455c866f0d6e) (w 0x16bc0c185d51336 0x10cc2bd856d1232 0xf4c420800d1086 0x210c219856d169a))) (q (q (w 0x213c1e98841001a 0x1814199833d0ca2 0x15b448c86271072 0x1fc400688430af6) (w 0x12de21983d31082 0x315a2eac1e305f5 0x212c06c80f50086 0x337a07ac3d31082)) (q (w 0xbc0e884ef079a 0x27fc025891283a3 0x10cc2bf84b68097 0x19bc5c5879c879b) (w 0x64c2e784c31572 0x155c4068b450fe2 0x1c141e688450866 0x210400688430dee)))) (q (q (q (w 0x1c7c0be883907a6 0x39419e877a896f 0x5f441c83d31082 0x2b7c3f846058e3e) (w 0x10cc2ab84b70c0a 0xf4c420800d1086 0x1bcc10a8c56896f 0x19462ab8e7e8c0b)) (q (w 0x12dc42783cd108a 0x117435b46a18866 0x1a84261822d1072 0x20ec406884b0d02) (w 0x213c1e688450cde 0x2a5430a46a1896e 0x167439286c50d8e 0x19441e988410de6))) (q (q (w 0x21142ab8acb0d42 0x344424883f079a 0x10cc2b985871232 0xf4c420800d1086) (w 0x74230ac4b7109e 0x95c507850f06ee 0x1fc40728a250ef6 0x17b441d884b0c2a)) (q (w 0xf3442284330aae 0x213c1e98841107e 0x155c24641d1896e 0x213c1e688450866) (w 0x6644ca448d896e 0x113441c896b0c2b 0xddc0e880f5101a 0x21041e688450dd6))))) (q (q (q (q (w 0x20fc25b884f07a6 0x3d6219848d0aae 0x20343f88d170811 0x2104221884f01ea) (w 0x17542f341d187a6 0x24644648b051a32 0x161c1b186f7160e 0xf4c40688550ae6)) (q (w 0x162c07d80f50866 0x35140e88443109e 0x2c1a1e6c4330aae 0x269434985310b0e) (w 0x213c07a8433101a 0x26741e681d10886 0x10cc2ab8d450b16 0xf3651682fa83a3))) (q (q (w 0x3d40e881cb1071 0x179c1f4849483a3 0x24642678537023a 0x20342bd856d0196) (w 0x74442285510866 0x3d607a83fb1086 0x74654e83150f29 0x1b8421484db0e21)) (q (w 0x32646cf8bed0b6e 0x10a63238417156e 0x20ec42581cb0849 0x179a212ce9d108a) (w 0x1bdc2da8d77138a 0x26645c583648867 0x2464221c4db0cea 0x1c1422381d10866)))) (q (q (q (w 0x1094427817d0dee 0x1e3420641d1901a 0x157c2c5876f15de 0x20ec42585cf0b9a) (w 0xf4c4208bc90a3a 0x103607a88470bca 0x1ef4212c68b074d 0x11363b784338f1a)) (q (w 0x2d745e4840d1812 0x21247f285e5053a 0x1f5c116884f0852 0x60c0cc81971072) (w 0x210441d884b03a2 0x147407a884707a6 0x74674e88450856 0x131c14e8b5d0899))) (q (q (w 0x3f942f285cf1812 0x8b442784291092 0xf4c420883b1096 0x10ac28e80f5108e) (w 0x302464a87a2853b 0x20ec4258fe50b9e 0x21242f283d31082 0x213a206c0f5108e)) (q (w 0xa74116840d0852 0x10ac41d884b031a 0x155c14ec1cb1072 0x74674e884503a2) (w 0xbc2206c76f0a21 0x15cc48c42f181ce 0x20e45ab892b1332 0x10a6223871f02fa))))))) (q (q (q (q (q (q (w 0x1d7421f80490e75 0x73c226cc090ab6 0x96c01584f11756 0x280c1bb893f1442) (w 0x17ea0e7c6ef16ca 0x35fc5d587631dbe 0x1c6a246c55f0dde 0x125637d86c5196e)) (q (w 0x1112066c25b0199 0x10843b5848d0f6a 0x2d942ab855f092a 0x111637780cd0666) (w 0x73e22281cf0a1d 0x1082222ced9127d 0x17ec2fb8bab0d8a 0x10845d585f2891b))) (q (q (w 0xb7428686c70d96 0x73c222855f091a 0x73e3778b65019a 0x1e343628b4304d1) (w 0x2eac3b78a0b0be6 0x1eda134c55f0dde 0x17cc1ff866d042a 0x108426286c5086a)) (q (w 0xffe2af86ef04d2 0x280c1bb86191755 0x2d3c44881c907fe 0x2d9428e883b1096) (w 0x210407a88470dde 0x113464d43ff87a6 0x17bc5d5802b09e2 0x280c1bb850f1442)))) (q (q (q (w 0x1082226c6ef16ca 0x11342ab8269092a 0x1032134c6ef16ca 0x157c206c4211686) (w 0x282c2f989570d8a 0x9a2210c6ef16ca 0x1b14206426984b2 0x17dc4d3893f17ae)) (q (w 0xffc1b1842104d2 0x212c2188b65039e 0x286c28e86ef1076 0x210441f80f5108e) (w 0x744214884f07a6 0x74621c8b4c839f 0x3d421842698336 0x10fc2508a0087ff))) (q (q (w 0x73c1348844881b 0x73e1e988410f42 0x14dc53e89b91231 0x9a61fd88430872) (w 0x48c214cb4105ed 0xccc134810f0256 0x73c3f88b0f162e 0x20e40e883790306)) (q (w 0x9a61fd88430396 0x9a4427843916a5 0x2952134c3fb1086 0x17ac3868a270af6) (w 0x2f743468b2304d6 0x16c437b8c110756 0x5f441c89ab0863 0x1fc4377880d109e))))) (q (q (q (q (w 0x286c1fd8843039e 0xf4c42080f5108e 0x2ebc2e4448d84d2 0x1594629826f022e) (w 0x1c5a137c6ef0aae 0x2484334812b14fa 0xccc19b826f12ae 0x60c1bc8b0f1d86)) (q (w 0x189c41c89ab03a2 0x20fc50d83ff091a 0x211c377880d04d2 0x1fc41e9884101ea) (w 0x7461fd8843039e 0x20fc50d83ff0951 0x3d442386ef1076 0x64c1e988410ac2))) (q (q (w 0x210a134c1cf0fe2 0x21042b083fb053a 0x9a40e787f107a6 0x1132134c1d1108a) (w 0x24fc675825901ca 0x20fc50d83ff0842 0x9a441c81cb02fa 0x212c0e888450ac2)) (q (w 0x211c1e988411076 0xfec0e787f101ea 0x5f62bd899681eb 0x72e281800d0559) (w 0x232c0068d0b117d 0x22ca0e7c089034a 0x2240e583a901a6 0x74649383ae81a7)))) (q (q (q (w 0x1fca134c31301e9 0x20841568e671c5a 0x23b2137c0890396 0x29e436587f30e46) (w 0x3d42608a3116ee 0x10043198a6b04de 0x72c15688a305fe 0xa765c880d30112)) (q (w 0x2b6452b87ab035d 0x16c45284f70872 0x22445243d38c56 0x34c1e988a3001a) (w 0x72c17f43d3853a 0xfee1e986330112 0xfec04489330c2d 0xf4c31f863901ea))) (q (q (w 0x22b42d388d887a7 0x29d449887f287f7 0x44c08d8923122e 0x2edc60080a50502) (w 0x9bc20080f51462 0x154c17f88bb1146 0x6940e582ad07aa 0xa7406980050112)) (q (w 0xc82052c3a907a6 0x26541d8895b0206 0x72c2be819d177a 0x29425c8089034a) (w 0x46e2588e3c81a7 0x1dc20e5c1bb1605 0xe32137c0050442 0x76c50f42818526)))))) (q (q (q (q (q (w 0x1e6c17b82fd05a6 0x3cba14ec00d0622 0x291c5cf833f066e 0x46447581851576) (w 0x24b214ec29d0086 0xbfe1e889210a42 0xa72190ce85117d 0x20c417f88b31176)) (q (w 0x1ba431c831102ae 0x34c1068b4b1672 0x1c6436e85fc82af 0x20c20abc1570aee) (w 0x34c02d816911d6 0x55c00683630666 0x21c447587fe853b 0xd8c19980d3053a))) (q (q (w 0x11f43ff415782ae 0x22cc653843d01b2 0x264214ec3cb07a2 0x22cc07e84370dba) (w 0xb8c24387ff0666 0x19a446386ed08fa 0xf4e2bb89108753 0xe540c48bcd1f3d)) (q (w 0x1cfc1b5874f072e 0x85406f87bb0eda 0xb741e988b31b3a 0x19a40e683a901b2) (w 0xa7464f89a713ce 0x142f28c910892 0xb1c3768e6f041a 0x34c31c8b9b02ae)))) (q (q (q (w 0x28021d4c8c70c2e 0x27ea023c047009e 0x14023876706de 0x6240358a00809f) (w 0x1d3c22c839b081e 0x1e4c3d6836f04e2 0x36743b3873f088a 0x37c52c8047009e)) (q (w 0x16fc0028d1705e2 0x18e45cd86ed053a 0x1c6a023c2c701a6 0x1ae19982dd1bda) (w 0xdcc138804b0ecd 0x308476988cb0936 0x2e6c002854d0926 0x101a1e9cbbb01a6))) (q (q (w 0x1e1638007017e 0x27d400381cd07a5 0x1b7427c8a5900d6 0x22cc2bb8ca715e2) (w 0x39bc10680d9008e 0x2e6c376829d118e 0x1e16380d30c72 0x320a023c19b1a15)) (q (w 0x2a0436585f30cd2 0xb8c3ff80471166 0x1bb414e800708fa 0x18e45cd8157058e) (w 0x29b41d4861701a6 0xb1c30b86391736 0x8a2003c0d302ae 0x3b4c19040478aee))))) (q (q (q (q (w 0x5d2035c00d0aa6 0x162c7a5415781f6 0x63c3f081a31a12 0x2e6c03581571062) (w 0x3a7c5dd852701a6 0x1c07a863f0c2e 0x34c5cd8889001a 0x1ae00380f50c7e)) (q (w 0xcd45eb8baf04dd 0xbc4446829501be 0x1afc7378dfd088a 0x231c07a82c71c92) (w 0x134500417587a2 0x8843a38219077e 0x57c6d5893f1442 0x1419f8159066e))) (q (q (w 0x23ac07180dd0c7e 0x18fc5cd8617118e 0x136069800701ea 0x17641b7836b04dd) (w 0x2f6c10c840c82b3 0x92c2f981bf02b2 0x1b2c27884ef1e2a 0x1ffc0268a810a1e)) (q (w 0x22cc1e8817502ae 0x1ba4002806b118e 0x3d431f8b9b0c2e 0x1f8a026c0d3000e) (w 0x11a035c2a318c6 0x16c0358d0b13aa 0x18fc5cd842b009a 0x1e069800701ea)))) (q (q (q (w 0x3d4a023cabb1775 0x1c1440f8ed30aa6 0x340b4805b0642 0x5a4003804701a6) (w 0x2452023c0d3001a 0xcc532404d86f6 0x1ae3178a0a8067 0x10fc21a802507c9)) (q (w 0x55e18989a2804b 0x27d20acc63b1671 0x11c42c441758de2 0x376c465418f88ce) (w 0x13c4ff8a0906d2 0x1b2c54080df05ba 0x22342fd85f31776 0x18e41e882f100d6))) (q (q (w 0x19a4376866f1186 0x1b0c6db88ca809f 0x6fe2bb8183125e 0x1c25f89391149) (w 0x8662bb892f1902 0x8860698db710e1 0x308464f858d1775 0x19a436987070796)) (q (w 0x339c112871905d2 0x258c0b881830442 0x15dc4618007114a 0x342a0b8c2191196) (w 0x34c4388171037e 0x32a437d895282e3 0x34c438836d1196 0x2362bf808c837f)))))))) (q (q (q (q (q (q (q (w 0x162c0698871037e 0x86614c899a837f 0x232c0698b0f10e1 0x1772110c33306da) (w 0x6fe11084dd037e 0x30843aa827500ad 0x32a43838709037e 0x19bc0698871104a)) (q (w 0x21c4110808d0442 0x60c110405781a6 0x8645d4405780ae 0x1ffc269818506f2) (w 0x2ae42bf84a70df6 0x19bc46580570d86 0x15e069887106da 0x209413a87590fc5))) (q (q (w 0x13c452408d8532 0xd944e08e9d0e3a 0x209476187ff0afe 0x23438482450532) (w 0x2eea027c0d310e2 0x18ac31686b90d1e 0x162c0d185dc811b 0x155c59887290fc6)) (q (w 0x17cc4ab80f50d8a 0x1ae41e886690c92 0x114434788a50d6e 0x13c04683790dd2) (w 0x21c402b88c309a6 0x12f401841bf81a6 0x1f8c0d181051d3a 0x229432980f51662)))) (q (q (q (w 0x119c33486771416 0x134c027808d06f2 0x6fc5dd80d310e2 0x412018c0571186) (w 0x2cc432a87e30346 0x15c0698871041a 0x92c5158cda820b 0x179444388a500d6)) (q (w 0x33a408280f48433 0x12ec36386fd0432 0x127c01886b71752 0x134c027808d06f2) (w 0x6fc5dd80d310e2 0x306a018c0571186 0x327c37e83a707ae 0x1a0433487271416))) (q (q (w 0x179401886b90d76 0x13c04681bf1776 0x21c444388c706f2 0x127c02b88c301a6) (w 0xc74358403189a6 0x17ca027c65309a6 0x13c33486e90cca 0x276a027c0571186)) (q (w 0x1a3c31188cb03da 0x17945dd8ed30826 0x230c329804f0d9a 0x13e069887100ae) (w 0x23602b80071149 0x129c6108675122d 0x13c07a4105903e 0x2eec3f1862d1926))))) (q (q (q (q (w 0x4142d98ed30f5e 0x13e04680571186 0x232c0468f2b12c5 0x16f43838955009e) (w 0x23427184a70bae 0x5c44594105809e 0x13c46581050062 0x13e01a88ca8063)) (q (w 0xf0c321841919a5 0x23dc559891f0192 0x6dc0ce8227010a 0x2bb2082c4f710ba) (w 0x67461e800f0972 0x41442e84f70206 0x53c560410582a2 0x2bb41e18355068e))) (q (q (w 0x67442e8893036e 0x12e44ac41bf8206 0x47c09c805519a6 0x41210cc103033a) (w 0x217410c81bf07de 0x12e4214410582a2 0x67409c810f070a 0x1bdc35241bf81fe)) (q (w 0x4c0df88d50443 0x8e407a41bf833a 0x6fc25c87be844b 0x26520dfc151033a) (w 0x4c07f81bf034a 0xc343d941bf833a 0x18fc31c87cf01ea 0xbda114c62b0c66)))) (q (q (q (w 0x3c416982398972 0x54404487d10497 0xfda0dfc19d037e 0x391468d426f8c9a) (w 0x233213ac6c31572 0x1bac20f827505fe 0x260213ac6330e3e 0x14c426a8ab11eea)) (q (w 0x108c13a88ce853b 0x12e438f88b5053a 0x106414e4275914e 0x47c0ce871f04ea) (w 0x253a13ac38f1352 0xba625c893b092e 0x14c429a85b71452 0x9d446a86930dee))) (q (q (w 0x3d2186c017023e 0x9743ab82a91d22 0x1b7c17a81bb0532 0xb444f9431d833a) (w 0x6741d7831d1136 0x2eda18ec8cf0c66 0x75411743218c66 0x1a41d2832101ea)) (q (w 0x233c25c831d06d2 0x108c02a805d114e 0x174c18683f90832 0x67413a88d50d26) (w 0x6fc08f8019002e 0x6843f2810502a2 0x3d404b88cc802f 0x18cc31f8639119e)))))) (q (q (q (q (q (w 0x9d637182f6812f 0xc3625c819d0761 0xa218ec2bd01e9 0x2a04286821f0aca) (w 0xbd406c81bb18ae 0xa637588d105ee 0x1b3c014832d1001 0xc2418180c5058a)) (q (w 0x3d40fa832107fa 0x316c453804315d6 0xd22014c369033a 0x6ec03082230532) (w 0x67407d8be50266 0xeda062c11f0032 0x4cc03082230532 0x91a196c11f033a))) (q (q (w 0x1b9c275850b0aae 0x17a40f0824d0656 0x3641758a7b119a 0x1bac00c81bb065a) (w 0x67462d88a70df2 0x26343208ddc848f 0x27bc108840c85d7 0x1b3c0e285650606)) (q (w 0xf445408a7b1242 0x2f4c06c82eb119a 0x10c0628801048e 0xa4467836911a2) (w 0x67462d88a7012e 0x28d2062c8b5061a 0x31407a80730406 0x25c1868029119e)))) (q (q (q (w 0x22d40ce8c5b114e 0x1be42118c668053 0x30a407a40c5823e 0x3d2108c06100e6) (w 0xc84466824783ba 0x17c06c83f914f6 0x8460dd82110266 0x7d418182c505e9)) (q (w 0x233c1088eef01ea 0xa4c1488287018a 0xda408f802913ba 0x316c4538097061a) (w 0x6fc00b88b5033a 0x5e25c8151020a 0xa644e8ad71569 0x5e0a88089002d))) (q (q (w 0x25e07882d305f1 0x173a062c52b135d 0x15843e9410598ba 0x6fe1e889211f4e) (w 0x84646e8dc31005 0x6fc143c8530ff5 0x3d40ce87370422 0x54a0dfc0170972)) (q (w 0x25d455288e704ca 0x2c540df80fb0332 0x18520a9c4b9033a 0x6fe2be819d01f6) (w 0x2734245828110a1 0x2e740b08e5f075e 0x54c0df80cf0cde 0x12e400b85bf033a))))) (q (q (q (q (w 0x92a0a9c5030afa 0x68434441bf833a 0x54e2be819d02a6 0x6840c181051145) (w 0x40c10c873c820b 0x155c0824211833a 0x5c0ce868902c2 0x54425c82110afa)) (q (w 0x7d429488b8820b 0xe3451f87430526 0x33c50283af162a 0x3d40ce859d070a) (w 0x12e410888bf0afa 0x15f40ce86888433 0x54410c81048497 0x2f0c4714105802e))) (q (q (w 0x1c5c3348b5511ba 0x2e142ff81bb0dbe 0xa4c7348529163a 0xe3472287430522) (w 0x2c5455f8557031e 0x33c5028161075e 0x12e41088199037e 0x15f412581830b7e)) (q (w 0x25f455a40cf833a 0x33c0a9862b113a 0x84407a8017020a 0x15f411081510972) (w 0x532067c151033a 0x25ec63741058b6a 0x31c0ab8bdf03b6 0x10ac3b980870ca6)))) (q (q (q (w 0x2f8406740c7833a 0x54e48e87fa829b 0x173c265893f0fc1 0x332446e41618c72) (w 0x349a0c7c8b71006 0x58445188b11992 0x2744063838f031e 0x60c1138c27057a)) (q (w 0x6742be86890342 0x1c1c69f40c78376 0x260409186d30dba 0x20f2091c19d1552) (w 0xbd414586df05a2 0x48c2ab80c7045e 0x12e42be8689075e 0x5c2df8151033a))) (q (q (w 0x31e06782bd029a 0x15f40df83c50539 0x16fc11381990252 0x1a22091c07b00e6) (w 0x5440ce81230afa 0x31c0a680cf002e 0x228c2b087fa802f 0x28607880a0818f)) (q (w 0x3bba067c1a11e05 0x1b7c17b41238552 0x2460ea80908253 0x262a0a6c19d0471) (w 0x27cc1d78369058a 0x6cc0a6819d05a2 0x22d20a6c01717a6 0x12e40a641518b2e))))))) (q (q (q (q (q (q (w 0x5c31a8002829b 0x53408180e901ea 0x40c312801682c3 0x5c0068161029a) (w 0x2ee4179809082c3 0x272c07a81ed00e6 0xb9c00b819d1d3e 0x2460a6879b02c2)) (q (w 0x40c25c8923129d 0x216a048c091029a 0x22fc2ca86890342 0xb9c070819d0122) (w 0x53408188b502c2 0x55a048c01701a6 0xa3c663807303ba 0x5c3e080030c56))) (q (q (w 0x182c0a680f101fe 0xc319809102c2 0x235a048c0170122 0x55c00081dd0406) (w 0x1cc048814d057a 0x18e431f822901ea 0x18ac0a680f101fe 0x38600680168003)) (q (w 0xd5a039c07301e9 0x22e400b82e70002 0x3840a681030122 0x53408180e101d2) (w 0x5e26e8e648003 0x15e2048cdfd1199 0x19cc35b40e181fa 0x8f40f5812281d3)))) (q (q (q (w 0x8d407a41238002 0x59412284e8829b 0x64249801b0aaa 0x4e468d8d190e2a) (w 0x55e289811f0276 0x5863f48da71155 0xe147538a5d01e9 0x369c45841658002)) (q (w 0xfcc0b081650fda 0x5862c586631562 0x16dc00d8493122d 0x69406781610d26) (w 0x55c289811f0276 0x167c4c3891682c3 0x59634985b71caa 0x107c25e88bd00bd))) (q (q (w 0x23541c287df0b76 0x47c09d81a502ca 0x31440b041658002 0x4ec0c1858b02ca) (w 0x16040904161823e 0x4860b08d1902ae 0x17c07a8123014d 0x28fc08881ed1c46)) (q (w 0x400283851216 0x251c2b4858b0086 0x3640678b0d0672 0x14c42c58001010a) (w 0x3b144bd8cd30dee 0x17e08f81390032 0x27fc5258e8f06c1 0x24f458681ed0682))))) (q (q (q (q (w 0xb1c0028123014e 0x4e406c80cf0086 0x3b144bd8531010a 0x29e000811f0032) (w 0x23740538b1f01e9 0x364163805f11ca 0x334c37b8001010a 0x4e400c8ec512f6)) (q (w 0x273c07a405f823e 0x28fc77b80a783da 0x17c4058805070a 0x1bdc298858b1ade) (w 0x64762897b19a6 0x17e3318121023e 0x33e1638a5114c9 0x3d2090c10f1495))) (q (q (w 0xf142298653019e 0x1ecc06282610786 0x40428ec500be 0x35e406240cf8a3a) (w 0xf140fe40c58a3a 0x12b435c41238786 0x3a6434683eb15ea 0x122c35b41578c82)) (q (w 0x59633f89e502c3 0x292422380691caa 0x116c4138af50dee 0x1b6c076418f8d1a) (w 0x20cec5b70ba2 0x63c4608369122a 0x2b0c0f68db28367 0x6cc5f4858b096a)))) (q (q (q (w 0x16e40c788c10d1a 0x6cc398870b17d2 0x6ce0c7868d0dea 0x229a0dfc48b0d61) (w 0x29ba0eec8cd0c72 0x22520fec7310f3e 0xf4435f8505088a 0x3d431d821196da)) (q (w 0x88615b826c8433 0x89e2a284971841 0x2192075c02b01d5 0x343f04229831a) (w 0x6343e842358fc6 0x138c32689b28473 0x92e3278940848b 0x31ca091c0870245))) (q (q (w 0xee411642658c8e 0x8643e0426d8f62 0x5d426a8ef08503 0x3ea45258669021e) (w 0x295c1328af303ea 0x287c3e683c90432 0x11a423a846f078a 0x5d607a87b30386)) (q (w 0x1f1c28b82c714a1 0x1ecc1e183c702ea 0x324c3ea417581ea 0xf141e18a730106) (w 0x5d400087c901ea 0x98e27282628433 0x302c51585711419 0x2b3c5bb8c2f138e)))))) (q (q (q (q (q (w 0x8643e882551e2a 0x442e87c90f8e 0x14741dc87b102ea 0x3d431a81f50856) (w 0x1ba41e182630faa 0x99457987b30bca 0x11d423783c9078a 0x14ac130421988d2)) (q (w 0x99628e82638786 0x18843b086a319a1 0x9840d286f915ae 0x6d45fa83c9024e) (w 0x190413041b58786 0x39920dac3c3036a 0xfcc1e181270aea 0x9940da8add07ea))) (q (q (w 0x99602d87cc836b 0x6d43e689fd036a 0x27f413183f4836b 0x192444a80f484c7) (w 0x381435583330972 0x300a149c3cb0582 0x98409386490626 0x3e9c14987d4853b)) (q (w 0xfcc16b829d01ea 0x49c130852b0f82 0x6d43e883c30796 0x16c13141b58f66) (w 0xa7407a41b5836a 0xf0c32b826084c7 0x121c03541b5836a 0x296c4118a648527)))) (q (q (q (w 0x2c9c3d981b70386 0xa7441080f5036a 0x14ac14041b7824e 0x1ecc0008261053a) (w 0x6dc00681b5164e 0x39344ff4127824e 0x23f41db8369025a 0x251c0dd82e30666)) (q (w 0x49c0ba82bd0626 0x36400082c70dda 0x19bc1208606836f 0x1f3453280d9036e) (w 0x6d41e4800100b6 0x6dc52f87c8836f 0x217413241b784ca 0x8620dbc1b5036e))) (q (q (w 0x11d40db8aa70246 0x3f2c093846f08d2 0x3d2091c3c9036a 0x48c52b42198ca6) (w 0x49c237846908ea 0x3d412587b284c3 0x6d41e4863f0c72 0x13a45d280e884cb)) (q (w 0x1ec4116859d0f92 0x181c12e81270772 0x8f433781b50792 0x270c11e87cb0d3e) (w 0x181c0a08c6503ca 0x6d41e4824b0cde 0x5d2074c12708de 0x820bac0e9024e))))) (q (q (q (q (w 0xc4c15e89d11b86 0x6dc3e3826d0f92 0x3304010424b82ea 0x19842ae81830a5e) (w 0x1bdc3e383c7078a 0x11a423a81b7154e 0x1432136c12708de 0x17ec360839705ba)) (q (w 0x1e5c5d587b91896 0xf445b28b49190e 0xa061638e6f0de6 0x1f2c13687c90472) (w 0x3a43d981750496 0x6dc3e383b90f62 0x3a62df826104ca 0x11a423a8543154d))) (q (q (w 0x1f440db812708de 0x1ac3e7417581d2 0x137c37c87b30cd2 0x15fc29a84d51952) (w 0x345c5b18021021e 0x34c3e481750f96 0xf1c1e280e90fa2 0x11d40db8aa70f8e)) (q (w 0x984093846f08d2 0xccc0b389568043 0x120c5a487cb1756 0x8b41b88b99167e) (w 0x1ecc1dc87b10472 0x3a63e881b70f8e 0x49a0b3c00d174d 0x6e4502401d803a)))) (q (q (q (w 0x5d637a8698824f 0x31fa0dcc6f70ebd 0x21420442398712 0x98606483ba8497) (w 0x24da136c63912ad 0xa4404d429d8cb6 0xa4637982f08137 0x2f8a154c0e71bd5)) (q (w 0x1c4c1da425b84b6 0xaf635e8494856f 0x1a72160c1c10805 0xad407a42d7800a) (w 0x75e0eb80f4856b 0x3d20eac1d501e9 0x193c07a42bb8576 0xbae32280f485cf))) (q (q (w 0x3d2178c64901e9 0xafc07a42f38c96 0xaae15580f4857f 0x3d2040c08101e9) (w 0x1ec07a4087810e 0x1de03b80f480f7 0x3d20edc1db01e9 0x80407a41ff83fe)) (q (w 0x80e10180f48403 0x3d20ecc1d901e9 0x1fc07a41df83be 0xbd618880f480ff) (w 0x3d2118c23101e9 0x8dc07a422f845e 0x3d611980f4846f 0x81a104c20d0411))))))))) (q (q (q (q (q (q (q (q (w 0x8340f34207841a 0x79610681e483cf 0xc520f4c20d03d1 0x1bbc17f420d841a) (w 0xccc1b18b588467 0x155c64742f78042 0x68c3d78d230b16 0x8cc17a8c930faa)) (q (w 0x10c43e5837105ee 0x11a42378475154e 0x6dc3e387b3003a 0x99401080010f92) (w 0x3a2119c1230f82 0x43e486ef16ca 0x6dc3e383d10042 0x48c3e082650f66))) (q (q (w 0x11bc23a82331caa 0x2074c01d08d2 0xb3478840218042 0xdc418483030222) (w 0x87c03380650247 0xee43d881f5043a 0x181c0dd8fcb0f82 0x1f3c17380210f92)) (q (w 0x19bc300862b0282 0x8607483c9036a 0x21ba074c08708a5 0x6de43a886d010a) (w 0x4b6096812f0449 0x3d9a097c26906b1 0xa2c10342339522 0xd7c1e2861e84cb)))) (q (q (q (w 0xbc43e583c90d1a 0x2162145c7cb0dea 0x52a166c51d008e 0x138c61c414b8dd6) (w 0xa4e1fe829285ef 0x187c314820705e1 0xbfe076868d0db6 0xad615a82ab0499)) (q (w 0xc36043821908a9 0x1212188c05b1145 0xc4e087858b0d8a 0xf3a02fc07300bd) (w 0x244c106810f00e6 0xcae040813a862b 0x14c2196c0e70ecd 0x209c5838e550b6e))) (q (q (w 0x122c38e43478d26 0x106c10186228693 0xd5e03d8f4486ab 0x29321afccbf19a5) (w 0x77e17585e903be 0x1aec35b846b0431 0x13dc134805e86c3 0xafc114405f801e)) (q (w 0xf84326800a86db 0x39545838c5e8017 0xfbc42e4389904e 0x4ec10680fe871b) (w 0x4447ac43a5826a 0x7d477a8078874f 0x3fc0ed82fc80f3 0xd7e27b835e8753))))) (q (q (q (q (w 0xbe2019c0370065 0xbd455782d3048e 0x8947c3814c806f 0xed604081328763) (w 0x251a1dcc085114d 0x2016c02f005a 0x8a45b9402f9d02 0x30746258f0a8453)) (q (w 0x63c46743bb853e 0xee20c7c8d510e6 0xee6467842f0c66 0x19d43588c890691) (w 0x3b434685b51caa 0x5d438286f5104e 0xd262f48fca82eb 0x14521dfc5b51ca9))) (q (q (w 0x72a1e1c4f70b3e 0x397c0728a251c0a 0x1b0c2ab866f116a 0x9a44e841cb9002) (w 0x18c15343c5863a 0x36c47a8a07043e 0xa541a0833914ea 0x3a3c6fe81c3163e)) (q (w 0x1bdc0bc4063858e 0x3a9c55682d6854f 0x7045fc89468793 0x122c5c542d785ae) (w 0x19d46e687150f3a 0x2e742f543cf8e0a 0x2c8c3438b6b0646 0x39542da80ed17ba)))) (q (q (q (w 0x111c3828827079e 0x233a191c8590dee 0x2dac07683691d4e 0xf4e38288590b6a) (w 0x22640e185f11199 0x395464088b501ca 0xf5642c844707a6 0x26647ad83330121)) (q (w 0xf4c72a83d51002 0x111c38288730646 0xbc40ba409190b2 0x16d42b9826a82eb) (w 0x1ac45343238dee 0x8543db84db0cda 0xccc1b28b0d1716 0x320433a8999116a))) (q (q (w 0x39bc1918e5508f6 0x222c40082c70892 0x1bdc2238705104e 0x5d446785e510e6) (w 0xf0a0bac8590122 0x345c58688b501b2 0x9aa1e1c33d10b2 0x209c640859f077e)) (q (w 0x5d21dfc6f7088e 0x216422388cd0786 0x1a541b2417590e6 0x17c41738c891002) (w 0x209c0ba866f1386 0x22d404886f710e6 0x17aa0bac859077e 0x1a5422d43bf9386)))))) (q (q (q (q (q (w 0x1bdc1e7879d170e 0x21ba1e1c2a7088e 0x155c2b783d38bb6 0x24bc0e987f50666) (w 0x270c1e182a7088e 0x2e1c64083d287ab 0x1fd4199855707aa 0xa9c223892f03a6)) (q (w 0x721e1c9c30786 0xfda009c0130032 0x662488b870ade 0x13fc2da811d1235) (w 0x109c0438456803b 0x285428743d39192 0x182c37b83d287ab 0x864675886c87a7))) (q (q (w 0x122c43780e507a6 0x745c38c81079e 0x4c1e188750dee 0x111c0e987f50aae) (w 0x2e1c33a81be87c3 0x21dc34682f108b6 0xf0c223801907c2 0x1c7200cc0210026)) (q (w 0x116c5c386751912 0x111c37b868d05e2 0x8474183d287c3 0x21bc3fa856101ca) (w 0xf4c26d83d487a7 0xd943fa80e50ac2 0x21dc2238c890d2a 0x21bc37b83cf0cea)))) (q (q (q (w 0x61c0b143d39902 0x1fd404580e50ac2 0x1a543538365093a 0xccc640886f0cea) (w 0x58e072894a8117 0x2d946ce89e708c9 0x4fc0bf8b4f022a 0x58c3fa8bd501ae)) (q (w 0x1adc27087db0316 0x22c524836904be 0x285408e85390b16 0x864436842707ea) (w 0x1c74731833307a6 0x320433a83cf10de 0x13fc22386f708f6 0x1ba443c88690042))) (q (q (w 0xf8443b85e50c5a 0xcbc1c5408b90ea 0x116c5b585550d2a 0x22c5c3813f8b6a) (w 0x111c37b87050032 0x4c1e1802109fe 0x3942b08a248033 0xccc6fe408b8386)) (q (w 0x21bc04587f51332 0x745c38c81079e 0x111c37b88750032 0x6601080130786) (w 0x20145e1825b1bf9 0x1a41268ddb062e 0x4c0f481c30442 0x279c5d541639006))))) (q (q (q (q (w 0x24fc5018b650392 0x1fec0bfc3d10bca 0x1a343158219100a 0x58c18e86b70d76) (w 0x1c1411c88030fee 0x2c64174881308f6 0x126424585571902 0x14ba0b1c6750e3a)) (q (w 0x9a437b83af0e5a 0x1adc35d82190c3a 0xb6c1e44239863a 0x1dec1a08a250382) (w 0x39404588d911ae 0x376c2ab80bd02c6 0xba40f4822100d2 0x8433a871d0932))) (q (q (w 0x8e40f4822104e6 0xba438e848b0932 0x13fc1e18c810cea 0x1bdc00982a70042) (w 0x7400f40198032 0x6622380210032 0x7608784b316d5 0x541f1807d1391)) (q (w 0x111c00e85b50a5a 0xcc40958f50803b 0x204c4b481051136 0x19d45b58705054e) (w 0x279c7ca8292817b 0x179449481fb02fe 0x21dc437886d142a 0x320405e887910ea)))) (q (q (q (w 0x16d4340801508f6 0x292c1b48b6b1492 0x4c00e828f060a 0x8c00884470dee) (w 0x43c16380050dda 0x86403f84568023 0x151c0eb80f4817b 0xa3c477831d00fe)) (q (w 0x21da082c62b19da 0x37341538875152e 0x1bdc38280ab002a 0x5fc436412b888e) (w 0x155c43a887710de 0x11ec6e6826b054e 0x109c4de8e17002a 0x1bb422386f70026))) (q (q (w 0x543f58c6c82c7 0x1ec0b182190156 0x2dac10581050256 0x1422386f70026) (w 0x1aa475388768157 0x4161b4872d0d6e 0x235c409808b1009 0x1a042b388771172)) (q (w 0x33b41fc81051492 0xf8c05e89c908ae 0x320437b807d0fd6 0x111c2da80150cea) (w 0x269c4f38cda817b 0x1dea082c5e500d6 0xbc40df412b8666 0x1fd4623808b0e3a))))))) (q (q (q (q (q (q (w 0x380c1f041638cea 0xb1c0b185871332 0x376c43a886f190a 0x1bdc1e78c810d1a) (w 0x2bd40b0871c82c7 0x6c33a8163054e 0x586223868d08b6 0x7345e2859b0129)) (q (w 0x2560c385e5144a 0x136c3368a1517a1 0xd9400d8b8b08f6 0x8543fa87b70646) (w 0x27d458684890392 0x1bdc382871d0666 0x23bc37488690086 0x111c43a816110ee))) (q (q (w 0x13f409f417f8026 0x1c140bf86750036 0x1db209fc4470dee 0x52c19c87410466) (w 0x251c15481c90ef6 0x5fe07285e5058e 0x74c3fa80e50129 0x21e4021813f0aae)) (q (w 0x21d40b0887711de 0x25600984470786 0x4fe10c868d06a9 0x14c12681d50449) (w 0x4ac1d7416183fe 0x6fe1ad81d08257 0x8dc118807b03d5 0x27320e6c9ff03da)))) (q (q (q (w 0x31540e8c6c3024e 0xda409541d78cde 0x3e842b081d7039a 0xbc41e2880b0a06) (w 0xc7413481bf0002 0x27640968c3c8257 0x8c427b808700f6 0xe8c45f8c4f044a)) (q (w 0x4ac1788269063a 0x23741e58b028257 0x1dec675850f0666 0x4b645889470376) (w 0x86404382410449 0x47d08561025a 0xf144058269063a 0x21c3f780ce83d3))) (q (q (w 0xd5a067c4f704d2 0x8bc01081ed0242 0x2b1c53241219d8a 0x843f680f30996) (w 0x484030807b0102 0x17c06789f91162 0x4ac0f483a3117e 0x33e000831d04d2)) (q (w 0xccc1ae84891015 0xda40d68fa08243 0x238c2ab8ea7025a 0x11740e881270d86) (w 0x4ae00081210a06 0x4b622e864103ad 0x6ec72f8e051605 0x19bc3bd8a250666))))) (q (q (q (q (w 0x22c2b080e511ba 0x80423041ad8a06 0x6ec11841d185e2 0x7a60fa8a3283af) (w 0x5400d801f0041 0x7e2bd856d002b 0x18046ab81af0355 0x32a419386db056a)) (q (w 0xb9c33780130d86 0x7fe1518ea48357 0x330a100c5af1659 0x1a440e882ab0bc6) (w 0xa34051420b85e2 0x2bdc3d78d1915d2 0x21ba051c5af083a 0x13745c3422181a6))) (q (q (w 0x2edc46981e88467 0x33546ab4239870a 0x1d9402081e48483 0x97e337844084b7) (w 0x6e46b68b2f0465 0xb9c12386088467 0x26242a88020851b 0xaa63208afc8527)) (q (w 0x2f3c16dca1915c9 0x9a46ef42e98d1a 0xc3c0dc8014862f 0x240c71741b98262) (w 0xc241fc8681021e 0x16c40fa8a7903d2 0x5860b08230861f 0x8c62b585ad0bb9)))) (q (q (q (w 0x2f3c53784d30029 0x1a3453082f1063a 0x18a402c8e2e864f 0x1a3448186f505fe) (w 0x1662d880ed0db6 0x5426e86790d6d 0x5a02cc059083a 0x298443180150aea)) (q (w 0xbfe53b8014802f 0xbfa197ca9b0029 0x334217fca9b0956 0x52198c1d90ce6) (w 0x2a0c3ee85e1092e 0x19f40ec86028683 0xd5603d802083b3 0x3641da407380e6))) (q (q (w 0xd765c7886e86b7 0x9606f85070049 0xe2e1bd83810475 0x14ba1dac1111ca5) (w 0x1cd436e8d1b193a 0xefa1e4c6f70e66 0x2f7459186e7069e 0xf3c00a85b509fa)) (q (w 0x1bdc1318705088e 0xf4e5b28104877f 0x9c419a8b9912e1 0x27fc1cb84830736) (w 0x263c497836907f6 0x1d4c2c5853b0aae 0xf565a480050182 0x65c1f0cd7b0029)))))) (q (q (q (q (q (w 0x1f9c19182bf0102 0x98c1fd82811006 0x18421f1c447000a 0xf541f143e585ce) (w 0xf5637b8d1707ca 0xc8c00a81491331 0x98c22383d50ff6 0xa0446141499a2e)) (q (w 0xc0028149114a 0xf4a0a4c3e507f6 0x22944618b4907a2 0xf940a483bf118a) (w 0x52600186eb000a 0xc8c15f808107c1 0x5260c681488503 0x355c1b488090029))) (q (q (w 0x6ec3578f5b0ae6 0x1bac68b89f515f2 0xccc49787050c56 0x1421e9c28f1386) (w 0x341e982f5077e 0x520a4c149051e 0x14f41d643d3879e 0xdac08b83dc875b)) (q (w 0xeb44b8879707b6 0x2f421eac2c71cde 0xe6c2168335175e 0x1a041b48929072e) (w 0x172c2c58aef131e 0x3c6422483d50b9e 0xf9445b85e51792 0x1bb437b88831176)))) (q (q (q (w 0xf5631982c71922 0x64c3f082810ff9 0x111c1ea8183032a 0x22e441088a3077e) (w 0xd5411241958292 0x2f941a682ab02c2 0xbd404b82e701f6 0xc044594281848e)) (q (w 0x5260a48195069b 0x47c1df80110031 0x156c5c383f91c2e 0x21d45b2810508f6) (w 0x1c7c22383c3142a 0xd74375881510d2 0x21b443788770c66 0x131412140118292))) (q (q (w 0x5260bd85c6820b 0x5d20bdcf0d04f1 0xc46083bf0c66 0x22d445388cf0c66) (w 0x67c40240118022 0x14617a8050832b 0x90e1358c11003d 0x4437b85b10026)) (q (w 0xd56008800d0062 0x111c33b801f0e39 0x9341948d4c877f 0x5f41df8695002a) (w 0xca64b083ab088e 0x15c00343bf8666 0xf6e006803087ab 0x90e37b85b10485))))) (q (q (q (q (w 0xf761aa80111042 0x22e41ee8abb1165 0x90a1aac3551146 0xd540088b4b102a) (w 0x4540fd88fa8023 0x36fc40241fb880a 0xd561e188028487 0x173c62b842d0cb9)) (q (w 0xd5407285610a1e 0x2d245cc8bab00d6 0x1a40c1824f16ba 0x1bac1c783af076e) (w 0xa9c1d783690096 0x201474d8eb080d7 0x22a41eb82b887bb 0x2c342878a430672))) (q (q (w 0x1fec06383c316ba 0x7e403588ad17b2 0xedc0c1838f07ba 0x1a4127836913fe) (w 0x5fa035c2a7075e 0x18cc4f288cd0aae 0x234446788a70396 0x684025806b188a)) (q (w 0xebc1db836900d2 0xd640028001054e 0x4418e826304d2 0x4c153832880d7) (w 0x440dc806a82ff 0x279443d87e080d7 0xa9c1db853f0342 0x1ff40c388210e3e)))) (q (q (q (w 0xc744108269025e 0x1ac45a88a30022 0x2782035c0110372 0x3401a412f8332) (w 0x6e60358011071e 0x228c20081511d8d 0x1ac0dc88b91166 0xc74746831682a3)) (q (w 0x1ac0088151055a 0x52008c0110002 0x1c1422383230886 0x546009806b8dee) (w 0x44475a82910e8d 0x244c0258397120e 0x32440c6837107ca 0x1468b8805100e))) (q (q (w 0x2f405541b9858e 0x2541e18019003a 0x4438f81510372 0x760ba80198026) (w 0x10bc00589a5068d 0x21c00e801910e6 0x32c18640198022 0x7a00ec4e31272)) (q (w 0x4c00e4095888e 0x64055c5b1003b 0x1ea459e40198022 0x21bc4d28b0d01b2) (w 0xcf403587fc817b 0x4405e886f0026 0x5ec57f40198032 0x37c00286ed1896)))))))) (q (q (q (q (q (w 0x1092035c6af06d6 0x3ad477287910f8a 0x6342f28bbf1792 0x2cfc19989c31186) (w 0x2314008842b0e3e 0x2f600188c1118e 0x27d412888c700d5 0x1bb41ce800d161a)) (q (w 0x230a035c18d05be 0x1ac199800d1386 0x2f442c8bbb0c5a 0x2d2c00c83db0032) (w 0x2224459406b8032 0x1ac00c886f017b 0x1ae5ee86868033 0xf3c2f580150b6a))) (q (q (w 0x4c37b84470496 0x60c1998a1c8197 0x64065801082a3 0x7b45e58b1a8197) (w 0xe5c11282370376 0x354c1b88b5d0532 0x2f243758003110e 0x179417a88c1177e)) (q (w 0x231400180511186 0x64043818d0006 0x32c10c835d1182 0xf320bdc0110006) (w 0x182430183cb0dc6 0x5ec05580108373 0xc018835c8157 0x230a055c17b0156)))) (q (q (q (w 0x4c140417b8c5a 0x2eec125817a8397 0x640088013001a 0x21ba055c0cb0156) (w 0x32c05588b5069a 0x53402e83b08197 0x2c644da88b680bb 0xf2c02e81bb048e)) (q (w 0x32c2718817061a 0x21c10c80ab1172 0x6600c82f50022 0xc1a055c5b50029) (w 0x6ec0f6894713be 0xb1c0438225046e 0x44134831d0432 0x5bc1ec40118032))) (q (q (w 0x8640438269034a 0x6400880008197 0x12c2418a848023 0xdc46a98b3f04e2) (w 0x31200cca59031a 0xbcc04380e907d2 0x5be6de8203082e 0x7f20bdc9cd125d)) (q (w 0x116c00a8a6f06da 0x1a3437a8705088e 0x420fcc01105e2 0x116c5c341fd82f6) (w 0x58e346844702c6 0x4c0fc887303fa 0x32643f541f98022 0xbc40438711018a))))) (q (q (q (q (w 0x105c3468529027e 0x4fe0fc8bed0dc2 0x25cc14b41f98022 0x1ae435984d7044e) (w 0x82c06087e3057e 0x162c46183d10c72 0x22946ed89ed02f6 0x1bac37a800d1182)) (q (w 0x7e400882f10d1a 0x24ac19986ae8183 0x104c41880150ae6 0x395c1b485a51a2e) (w 0x1a3400688c11bb6 0x7e4060801105e2 0x52060c1f91696 0xba42e8817b89ba))) (q (q (w 0x29842d880ed0db6 0x7e4006808c83f3 0x2a243f141fd8026 0xba414c82bf0e62) (w 0x1bd40fe84e31476 0x3040fc800d0d1a 0x2d2c009801105e2 0x4c17880c103f2)) (q (w 0x67400a40c18022 0x3f120cec68d08b6 0x304008801305e2 0x93434d8e968183) (w 0x9d416881d50516 0x32944ba8aa50752 0x1bd438f836301f6 0x116c00a41d585ea)))) (q (q (q (w 0xbe20fec447079e 0x7446ee824d05a2 0x4c2f485f9048e 0x1a340fe420385e2) (w 0x30400986f5044f 0x754057424b8022 0x3438280ed0b16 0xbc412580c10026)) (q (w 0x29bc0ce41d58022 0x92e18e868d05e2 0x98e5308c1107a5 0x30400886f50026) (w 0x92c09f40c183aa 0x29b4459413f8022 0x4fe06082c7027e 0x4c09f8fc510dd))) (q (q (w 0x4fe060801105e2 0x21bc17881f90179 0x4c008813f064e 0x443740bd8182) (w 0x1bd405e8226827f 0x22d41a680130022 0x2f437a82630182 0x2f409f80130022)) (w 0xbd8182 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581108),(1,6980034645),(2,67),(3,125359426814025),(4,436884902144081949),(5,125907840344200),(6,712789),(8,140203169316904),(9,163),(10,14631420108),(11,9408879932815147802814),(12,3911169164119093190696),(13,119860593524871),(14,1013431976379097128),(15,15101305038),(16,9798992004),(18,8295763047532366175352370523185173),(20,7933000780483373375529),(22,4630945797),(23,106109785006121),(24,123709420126273),(25,118211795296389),(26,140202094542912),(27,7859213776699468972072),(28,314468810091798112895806906397),(34,32040076413534073967386652),(35,123709420134473),(37,4161183751),(38,5838954549),(39,117656200593472),(40,1031441968183803944),(43,125909182627926),(44,5172603778213643898598333277913261),(45,1744983),(46,70126183936239890450153512),(47,968391030826131496),(49,262474724126350174289821769757),(52,140200686117036),(53,631423777312378480737744584756),(54,653661659850430338636724617220),(56,1044945627757289607),(57,9799016488),(59,110510113611816),(60,7932671965476994662441),(61,9195003944),(63,110510113595432),(64,9731907624),(66,15369674953),(67,13490004008),(68,15101255873),(69,3726679198785985650717),(70,123709421060182),(72,1148541063167475753),(74,140202833846487),(75,101166076813364),(76,69823350931504),(77,477902587829124472164515381380),(79,968387732828618887),(80,103366442246196),(81,1071983720008442063),(82,15101075509),(83,7416460413523519143975),(84,125909249630372),(85,1148540514956067020),(87,8265105201110352314453),(88,8265082702908995412124),(89,7637744768020833730696),(90,515044718053547153251739172996),(91,436900846606229533),(94,17114497064),(98,8523364146483743998084),(99,7822320292946741272648),(100,123709488275657),(101,123708548587560),(102,4280113054991763611693),(103,76774722514764444681904168),(104,127008962699471),(105,1843393),(106,10133946418),(112,1013427026496077981),(116,1044945627757707304),(117,3099219652964123844614),(118,140204511650014),(120,10000425012),(122,8560081975006121230376),(123,959370085729984564),(125,10537312308),(127,10000310324),(129,14295408692),(130,53332488609865),(131,17114636349),(132,117108525670452),(133,4362469405),(134,7822122130718134927413),(139,418870503634346005),(141,9076843046387410673871),(144,9371815288084839964725),(145,262463238002821688166518407172),(146,1035951623782580288),(147,125907571843260),(148,1130506872912248884),(149,76775239023598508549251113),(150,1040457422232625314),(151,869295893689467013),(152,1148541614467686593),(160,129757876101316),(161,4501284810151336230941),(163,35727262197876672828555502083728638084),(164,53332488618037),(165,50583239294995),(166,8560118003803140194344),(167,121508518396059),(168,103915728412737),(169,1026930676673093660),(171,77077544427636639535734946),(172,1026938377012584489),(173,51130847731741),(174,515041393802709141946427908232),(176,4705979597358883394684320961953832),(177,631419243914310362128821526592),(178,1071969424209477805),(179,876631),(180,117660629762112),(183,1040457422434017320),(184,123709421166678),(186,9408848389468498690101),(188,1148553157863252130),(189,123709689569486),(190,15101173948),(191,140202833797313),(199,8265109688217842221120),(200,864776896872185889),(202,126458937524252),(206,1148545463832207564),(207,126458937974886),(212,103908144218140),(213,8449622216635640774696),(214,5152286683617880119418765911072797),(215,127558449995952),(216,140204511649982),(217,1148544913606451296),(218,108311694327940),(219,864746109674258496),(220,584377824689692690899568074804),(223,1144020420573659309),(229,125904617898024),(230,574473093789329028637845266472),(231,139653077803134),(232,1108012517094187048),(233,995408780232728640),(235,8560118009300831764517),(236,1044961022799355944),(237,90718635196456),(238,1026943873765417056),(239,1040457422299242536),(240,125905692565556),(241,125905155432500),(242,774709854475821097),(243,1026915284114505769),(244,495453140528119849),(245,1026915284114505781),(252,9408884439714115543202),(253,57181517455367),(254,9408947493956517904436),(255,463906498498666504),(256,123709823836367),(257,609136323244053498928696819752),(258,8412237773999182356521),(259,95668719894569),(260,126455515504681),(261,609136321251372740621709639720),(262,105565531840553),(264,3837377677628094717993),(266,14647097636781151133702),(268,15638011944),(272,123709285892160),(274,8560118009300698333224),(275,9408947490108227207220),(276,123154966519856),(277,16040190086),(278,572015433302425665),(279,6789194543930004275240),(280,9408852907918848819360),(281,631418941572197524674342027328),(282,117661972430864),(283,8560118009300832550952),(284,8191322712472894103593),(285,32038895677780574146494492),(288,127558718292132),(289,8486204891529866887253),(290,130857253478601),(291,125905154768936),(292,2150175607069564678944540112306220),(294,102266259734690),(298,4280108551390592573478),(301,574473397570508606621153140777),(303,8781690636508180676660),(304,8560302678328380801200),(306,105014568730665),(307,954873628364275740),(308,12953526312),(309,1148553159809663138),(310,486444291267928137),(311,8597137613633330126980),(313,64987585093062865529241641),(315,572014334193319983),(316,2150190453584585937943940529537028),(317,69825900986415),(319,959379434061930644),(321,10134478901),(323,76774168945773310303076384),(326,1062975419294580776),(327,126459139653737),(328,55531041890309),(329,1031448024156020882),(330,468401852191678500),(334,33551455035463848864268334),(336,140202833731744),(340,1071983720276959437),(341,11879702568),(343,7896075759441578803286),(344,1071986467646333073),(345,2150175606465101724096830399414301),(346,102266460979240),(347,70125851935391606386212916),(349,106114751537192),(350,8117414136789093621828),(351,11879456808),(352,262469584605138265085242023954),(353,869299194036502688),(356,157908632347869603129126486432674708979732),(357,140203236565158),(358,6443163721),(360,12550823988),(361,12013690932),(362,9076816011044274528403),(363,2150192928557785636018736511205382),(364,117112150016204),(365,631425288912419899386115793058),(367,46733271146501),(371,15638241320),(373,128108608659496),(374,103916265316404),(375,13503588686185123004494),(376,15638257704),(377,128108608430120),(378,12415565864),(379,8560329705424642711688),(381,846774597487591476),(382,846777896022474804),(383,123709488275616),(384,6510272577),(389,1013428127551193233),(390,114362699792424),(391,77077323003596880587767849),(392,109957001936968),(393,64984301198781591218544663),(394,557137400062698579264413351989),(397,10133938235),(398,12953460776),(399,973055933638228861789749477414),(400,463910898491703337),(405,828750302433910824),(406,16949381114498092921570285866442702854),(407,1013429777355866272),(408,127008962355240),(416,8744770119065946103968),(418,32038784983802034472189980),(420,127008962584772),(421,7895778474032449994817),(422,963886875000078401),(423,12685107252),(424,1144040764491153513),(425,1000293939048493144323469443104),(426,77076953830053213247111196),(427,959367885767090216),(429,6789122477538597470229),(431,74357424376964631934189702),(432,8707800062026132021349),(433,12684861492),(434,103915527094429),(435,8523259926),(443,572010485164662857),(447,8523595835),(451,954848889419759649),(452,574471886118063669007902376032),(453,3910998008641286930460),(454,1031442526463107124),(457,571992890830880815),(460,4095645602710534299716),(463,8523259942),(464,110621361574201334557949990),(465,139649050722388),(466,7084270382717347078185),(467,2150098845719558045365482536615940),(468,846777893941313576),(469,140203706294487),(470,522471439086608434),(472,70126183868674899044253736),(473,1148535565475168342),(474,19275834343267866352692088810019938310),(476,1035951073892573280),(477,14905446628855235551270),(478,97315302416444),(479,1148541614467334205),(480,224307217989731),(481,1148543813490589760),(482,12953296936),(483,950348591616016516),(484,9408875427566387265726),(487,1148553158668337204),(490,123709420126281),(502,1040453574143418566),(504,314468809648945633144055562258),(507,1026937276964839556),(509,1026930673384751189),(517,12027664488512367419398),(535,1035953273654026336),(537,7951016556957226502676187510800430),(540,15101288663),(542,123709353918621),(544,71939794170730649237487668),(547,17114521807),(548,468430992672440327),(549,123708816982176),(556,1567305453124837404),(557,140203706245335),(559,4058770141607484596265),(560,9076843046387410395302),(561,522450545680982061),(562,15053020595190753755202),(566,262472305979671133941301526556),(567,932334193106534532),(569,1040451924875878495),(571,31435797989182994966487072),(572,8560329651540451844118),(575,468425493705203782),(576,4058752127208774164559),(577,35738289020960),(580,46733271146525),(583,9408879932814342496418),(614,101553347930352102320373776),(618,138003139313814),(620,70126220946838673094656133),(628,120959232491682),(630,1144000075715584033),(633,140203235401781),(634,6308945939),(637,8523235366),(640,262473513872351464558688509956),(647,50583239688212),(652,121504558489629),(655,1040449725718405255),(658,981897982155915292),(664,122060220711062),(665,572017632728326185),(667,1013428127551529110),(672,103911633887268),(675,9408839394919600980130),(676,8449599697538193727694),(677,76775866352537745550262422),(679,122608030015634),(692,17046528094),(705,905311496099233937),(706,117111478526085),(710,1108012517094449353),(711,122408425186410819356295234),(713,58830784634918),(719,121510330744928),(720,15053115179580162408514),(721,9408947485160425136290),(757,15436906723),(762,172881721430971722680908198335741566500908),(764,127008962355252),(766,120960574963764),(770,8052379083746471807875246555832326),(774,1148544913338015906),(779,15302574180),(781,69827176546369),(795,1040449725516660871),(798,3726656680789190975524),(801,1008924524165496928),(817,127008023134343),(819,1108012517295775942),(821,3910988990995329368068),(829,137453718708276),(837,1648386740299874350),(843,14765482036),(865,15369732284),(872,20273079947803985136043448682431397938),(896,9261373541367915528358),(897,4422080338314117699579800034803847),(903,1031422182813761588),(919,123709488275644),(922,140203706269886),(924,436895897461628957),(928,1787965337157812228),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(933,1126029663510569148),(934,2656412220204165152772),(936,3350793),(937,436899746289295377),(941,3350811),(947,252559716987521837668862312452),(948,1769972931565568044),(950,1783483730447679532),(952,1819512527466643500),(954,1176501089039917271056484411686916),(956,14905446628855168466976),(958,1182081066944954317904660119170084953718407174),(959,3350845),(960,9371653123861893611572),(962,262473514794769751731304177668),(963,103914653884478),(964,106115557081250),(965,140204243214558),(967,53332488560657),(968,3318087),(971,14942340130748496445506),(972,14610298737421724516418),(974,103915527094324),(978,3318097),(997,1143994578694602878),(1004,1040449725382860933),(1007,14698586312),(1013,119860794826885),(1015,117112082866309),(1017,139652339761278),(1020,436900846203641888),(1031,123709488275604),(1032,1062977070776754213),(1033,13758898333),(1037,959370087072415796),(1038,9408947493955041632418),(1041,9999654948),(1045,69823768085962437826478144),(1046,60480052568102),(1047,990895282651799685),(1048,117661972529180),(1049,56631627014151),(1050,131406069620886),(1051,126458200227942),(1062,68916815457832183499653268),(1068,15034138720),(1070,118211795779636),(1071,1044962121573064870),(1072,574474001885821943895133003829),(1075,262463237744544753136515080196),(1077,571992889958408224),(1090,127008694149255),(1094,3984965149812410720297),(1097,120960709206068),(1102,125357748199465),(1104,19275956037725488262696618093675855876),(1124,135254360244371),(1133,123705862881296),(1136,1040445876622377156),(1141,4362567709),(1143,1035953271506542656),(1144,1026930679089012800),(1145,69825297276990),(1146,262463237744544753136515039236),(1151,71335183677961896652873934),(1152,19275956037725488262696618095085256710),(1156,8254898198),(1157,8523595798),(1158,51682885394454),(1159,14295474228),(1161,4161183766),(1162,5838979125),(1168,465521069196382937781298036788),(1170,16577822940),(1173,17114562748),(1175,17114636508),(1176,2576128482901691196567571035996166),(1178,1035937878343753792),(1180,123709958095049),(1182,64987179143083960426365063),(1183,3837377681477190885412),(1186,1040449725517078678),(1187,3557064724),(1188,1112490274037334068),(1193,69827176415297),(1198,833251697265803292),(1199,574470072618604241376110510144),(1202,9371648620262064889941),(1203,137453718962285),(1205,101709120962600),(1206,1143996227424780340),(1207,137997232881726),(1210,101165607051316),(1211,959370087072161844),(1213,7933005284632488460420),(1215,140203236270242),(1218,69825498578961),(1220,125909182521477),(1222,1022420481855488052),(1225,1044947826982305928),(1228,13758857373),(1231,954851638131720256),(1236,88521222914112),(1240,69825498669118),(1243,1044952225297277064),(1245,15101313229),(1247,1040453574143320214),(1248,137454054252596),(1249,17114636476),(1251,17614380569794185001388756693380546564),(1254,1040457422836760776),(1257,120410818715796),(1259,292768064196575261),(1260,869295894964789408),(1261,69823350849574),(1268,4685936918815998222377),(1269,74357498236005668173193351),(1271,32039670540121858879045636),(1272,4280122063292744507433),(1274,63775701377060),(1275,963849490866380841),(1276,1144040762612105321),(1279,4161183782),(1283,3837377660034230853670),(1284,69823350874150),(1286,772460822341068900767429617575910729557109185769000714244),(1288,8523825246),(1289,76775866312002599587446910),(1290,8412616123095850721344),(1291,869299193499615293),(1296,454914145604223049),(1297,66801047699485813583093813),(1303,123709957939393),(1307,382843355278901268),(1309,1148544913673625776),(1310,6789108966739917545608),(1311,69825297104934),(1312,15435874391),(1313,436900846605959197),(1314,122602056810528),(1315,5839003686),(1317,3557081110),(1319,47833453936662),(1321,125909182521520),(1324,4362510374),(1328,140203236532443),(1329,140202833731774),(1330,118211795779732),(1331,262474118076943804446558969862),(1332,35738289086493),(1334,5839003698),(1336,1022418281489924148),(1338,32038969428721474224758790),(1339,123709353992352),(1341,3837377677628094578708),(1342,1130521714037350462),(1343,10133946421),(1347,314470321470415540720478142508),(1350,1144031961552789569),(1351,101166278246535),(1352,7449518127),(1353,140203236565127),(1357,123709488226464),(1359,9076870067985173766183),(1360,101165808402565),(1361,117107921231941),(1362,101166076895284),(1365,117112082505780),(1366,3355779079),(1368,139653010940109),(1370,126457259827241),(1372,16779092156),(1376,118207835955252),(1378,905324690909732916),(1380,1148524020670677044),(1383,60480052568105),(1384,14905446628856040898589),(1385,125909249663177),(1386,8781690628810659381398),(1389,14905446626656480772125),(1392,140202833797267),(1393,14362534021),(1395,129757137567867),(1399,140203706269911),(1402,1148544911525945506),(1404,1035937875927834652),(1405,123709488275508),(1408,9408947485158747242658),(1409,125907236257956),(1411,8043748802220925706402),(1412,292763115857379348),(1413,8523538485),(1414,4026966036),(1415,69823350931488),(1417,1026944424730042468),(1420,15302557813),(1424,1144000075715321916),(1426,9371972920119111884869),(1428,1144039663100477545),(1429,1026937276695650388),(1432,35738288988177),(1433,117111747322013),(1435,8560329651540653170750),(1436,125358688600164),(1437,4362510365),(1438,7416455896730692649013),(1439,6510092348),(1442,140203101757492),(1444,436895898267099168),(1445,117661972824128),(1448,959367887646392372),(1451,12684369985),(1453,968391031362986036),(1454,53332421550112),(1455,121502545199169),(1456,8707854090377985540253),(1457,69823350874134),(1458,522470889196527684),(1459,572010485097168925),(1460,572010485097603104),(1461,140202632470718),(1463,617050326775963684),(1466,172881056634397473912851360449038502928413),(1468,468430992873930793),(1469,8523726945),(1470,1049465172316979241),(1471,1040457422635442382),(1472,954848892909838389),(1473,968384431541878919),(1476,8523227183),(1478,47832111587335),(1481,70126220825214540153864254),(1482,8523620411),(1483,486445941139210276),(1484,53331616145440),(1486,15369470139),(1488,572010483352510493),(1489,1040453574143393993),(1493,4021795574921199894572),(1494,4021795574921199894577),(1496,522476387627212836),(1497,15033172055),(1501,15436791910),(1503,3837386693622905561120),(1504,129757070459037),(1507,4362485798),(1508,3837386691975785865248),(1523,76774648804329548205760565),(1525,1071983720276877513),(1527,468430992873545735),(1528,905311496569012357),(1529,572024229395554336),(1531,611612505554079163135789662260),(1533,1026940575633997924),(1534,1040449725718405270),(1535,572013781887393833),(1536,56629546786838),(1538,119687567288493310613225538),(1539,1144030860094988372),(1540,468429892288651341),(1542,4026966052),(1545,8560329699926614810769),(1546,1031448024021835924),(1547,69822545518633),(1548,121504558489632),(1552,981902380337037398),(1553,21103644601263457654040081686669410348),(1554,129757137567931),(1557,1819515279198765102),(1558,8523427204579470598241),(1559,56631627472937),(1560,123709756710964),(1561,9408879921819226218658),(1562,1040453574143418569),(1563,117110337675316),(1565,1040449725382860936),(1566,8412674679794329354372),(1567,70126110207819738898407560),(1568,8560320698774203703348),(1569,56630419374121),(1574,139644419891253),(1575,15504023716),(1579,287234129043011769866463117318),(1580,123705863176220),(1588,117653516058676),(1591,70126110207819738898301060),(1592,15101296785),(1594,1044949476249747589),(1595,70126110207823587592184006),(1596,468430989316923428),(1597,64684652517727985229021257),(1598,8523395679379461947524),(1600,17114505421),(1605,1108007568553951303),(1608,56629211316271),(1609,4362412049),(1611,901251784397691971129102073876),(1615,59380540940356),(1616,1144032512986611838),(1618,101167016419380),(1620,16779092188),(1623,959367886438375560),(1625,76775497453693314849685697),(1628,8744279165676620128324),(1629,56629211340841),(1634,6510272597),(1636,572010484694515741),(1637,101165808386183),(1639,572013784034951209),(1640,129757876101284),(1641,1108003720128938134),(1654,126459138875433),(1661,108314244595845),(1663,140202632265903),(1667,69823350874141),(1673,382841706011574301),(1674,522464290381668381),(1675,46733606690845),(1676,122060220784775),(1678,129757137608861),(1679,123709488226439),(1681,123709823385745),(1685,262463237855265752723526688774),(1686,55528894308372),(1688,522446697188958253),(1692,1108003719927685270),(1697,117112082899092),(1704,53330676531248),(1705,6510092336),(1707,127558718603428),(1712,8412728724639796789448),(1714,522453294459887636),(1716,14295908509),(1717,14430150813),(1719,959372835851313302),(1724,127008023060627),(1726,436891499951816733),(1727,123314344747336099095494722),(1729,127007486189734),(1733,463926291520200745),(1734,56631627259945),(1737,557138911957730230371707494453),(1738,314468809833471633322033012780),(1742,15089819494550180372486),(1746,53332622835729),(1747,53332622778385),(1748,35737282355232),(1749,14905446628854698606621),(1750,292763115857453076),(1751,14295474323),(1758,1040457422434017446),(1760,69825498677277),(1761,69825498619933),(1764,1148544913942175945),(1765,97317584117822),(1767,12684107805),(1771,1031442526463664276),(1773,17114652862),(1777,617050326306177060),(1778,9076798001593970114583),(1781,454892702778163205),(1785,90715413979165),(1787,114905475432480),(1789,56631627399206),(1790,55529364168745),(1792,995401077208121372),(1796,1062963875161702575),(1799,140202833797265),(1804,2550317075),(1806,1918587496001439842308),(1809,2576128482901506729126833940480006),(1812,139652338819167),(1814,1040471),(1817,122060220211335),(1819,69826370846742),(1821,454907547729051716),(1823,53332622811168),(1826,1144037465621504206),(1831,2150158272886700134584118252052486),(1835,130857454641353),(1849,1918587497101152796676),(1850,69825297096763),(1851,3837197511650619736100),(1852,262470492295739760873408970758),(1853,120960574890117),(1856,56630687735849),(1858,8523538497),(1860,9076870068535266394151),(1862,12818505781),(1863,454892702778236933),(1865,56628405936150),(1868,140203236565190),(1870,15101141149),(1874,56628070391816),(1875,56629010014249),(1882,14905446628856040955950),(1883,1026942217787015196),(1887,125907571867812),(1889,69823350833181),(1895,125908846911645),(1902,4685941425714160476201),(1904,12013199425),(1905,4280113054993776877613),(1906,15089914069593136472110),(1907,1044949476249747601),(1910,212949263467218831024366600196),(1914,122604069830694),(1920,427877702889340951),(1930,3837377684775725506565),(1937,46732801286149),(1943,262474118076930293647676858374),(1949,69825901010985),(1950,1040453574143418518),(1951,554003234286264358),(1955,4279937393165282484265),(1956,8781713125361339580448),(1964,2150098845719558045365482201071620),(1978,8265145769249046364316),(1986,31435871780652443064893447),(1997,32038895677780574146437148),(1998,32038895686789422668619804),(2023,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30617288110a1d 0x228209fc0df0295 0xe9c7a341d5842a 0x29641b881ef1226) (w 0x38620f7c2c7155a 0x153a125ce1d1ce6 0x29d2131c2d105a6 0xb5a13ac2c7052a)) (q (w 0x3a9c74981f50222 0x1e5a140c2c7155a 0xa2e5ae8b491732 0x2ad214acddb119d) (w 0x33b214bc0bd1bb6 0xf0c153c0bd1bb6 0x2b4c00a42ad8026 0xb4606f88f48573))) (q (q (w 0x2dac22383cf0155 0x3c5450640ab8dee 0x30bc2f28dfb04aa 0xb5e37581f5159e) (w 0xdec55681d50ed9 0x75616380050702 0xba600983c311b1 0x2f479186eb03a9)) (q (w 0x756006803505d2 0x3942b0814b0e8d 0xe04556838b0ee2 0xc641638f23000a) (w 0xd405e82e903aa 0x2ec416841d5801a 0x70c6968a070632 0x1bac00281d51bfa)))) (q (q (q (w 0xdc40068035055a 0xb4605e8f2306d2 0xba6009899906a9 0xf442e5818b0e99) (w 0x5417480cd0a0e 0x37c072833303e6 0x88c2c585b70b6a 0x2c044a38c0d043a)) (q (w 0x3c8c168824f037a 0x1bdc37580bd0026 0xdc40068035055a 0x3401a80ab06d2) (w 0x3361b883690026 0x2fe16780bf060d 0x270a06fccc50069 0x1bdc0ba88cd02f2))) (q (q (w 0x2304055863513e2 0x2f4009800d052a 0x21620bac8d10dd6 0x5e645388cd1b92) (w 0x18d431f863b119e 0x3340ba421d817a 0x9740f240cd86d2 0x28ec32382da8447)) (q (w 0x6c6271868d0362 0x2b8443a82930791 0x5439a868d0262 0x16c437b87330e16) (w 0x976006803514c6 0x2f4567813110ed 0x5439a868d0d02 0x16c437b87330e16))))) (q (q (q (q (w 0x974531800d006a 0x3361b480cd06e2 0x2ad436d870b0571 0x16c40fc873319da) (w 0x298c05e80130dee 0x6c445241318c56 0x18d431f8131106e 0x5d2098c0bd0026)) (q (w 0x204c12141b19aa6 0x3a9c6ed824390ee 0x16dc00a858b017a 0x5d45b580ab0b6a) (w 0x443b425d8026 0x3340d8825c852b 0xb2c54982648363 0xe3c6a9809084cb))) (q (q (w 0x168c43b42ad817a 0x2f475386f70026 0x7a215cc6f70f16 0x443b8aef0d02) (w 0x4c15c8227017a 0x20740b242278dee 0x90c132816300d2 0x2f437b80131d4e)) (q (w 0x16d4396801503fa 0x4c113858b0b6e 0x6c406680698dee 0x3a9c5644163855a) (w 0x58c439818f02cb 0x4c38f81b1055a 0x23020b1c0cd017a 0x3340b180351aa2)))) (q (q (q (w 0x63404841638006 0x33405e838f0736 0xd4034825c831f 0xefc1ca40698006) (w 0xc40b180cd0026 0x8ca0d8c00302c6 0x5fc04a80ed1272 0x25601a85b10e0a)) (q (w 0x58e0b180030362 0x5fe14b8dc9054d 0x84c4fa8333024d 0x2ad467686eb13fe) (w 0x33443b8001024f 0x63c05e81630c6a 0xb2c4bf88748363 0x33400989ff03da))) (q (q (w 0x63c05e81630c76 0x19c40ce40cd8362 0x21d20cec68d0882 0x18ec315819d0002) (w 0x33406f819d817a 0x58c10e818f0362 0x2ad45708292819b 0x2f431a883719da)) (q (w 0x230a06fc0cd02c6 0x37c0fc818f84ca 0x18ec066800d0262 0x2f400981630c56) (w 0x54396806a819b 0x111c05583cf03fa 0x37e65d80bc80d7 0x3c8c06f88df03dd)))))) (q (q (q (q (q (w 0x37e05e86eb000a 0x270c0fe86950f39 0x4c06f81318dee 0x1bac00281ee81bf) (w 0x6c605e81639e46 0x196c46c845f11bd 0x3340d881f98cb2 0x37c2f5806b017a)) (q (w 0x1ae1c780130dee 0x43c06c816d026d 0x8347498b0d0ffe 0xccc1c780031a2e) (w 0x162c1b48cfe81bf 0x1e743ff80af0012 0x24bc19980df168a 0xc05e80131386))) (q (q (w 0x1ef44e3831e81bf 0x2b3c2f2868b1e2a 0x7d406f88c3185e 0x24403588c5118e) (w 0x1c7c1c7829b053e 0x2f43758005019a 0x34c40ea40df8006 0xf0a0b6c6eb019a)) (q (w 0x37c00180350026 0x22c129838a8363 0x334163816d1bfa 0x6c40fc80ab017a) (w 0x334009806906d2 0xc06f8035017a 0x5d41b48164806b 0x4c01a88cf0122)))) (q (q (q (w 0x15040984035817a 0x33b400688c51386 0x4c01a86350436 0xd606686eb017a) (w 0x3d1c33a83911e91 0x116c1b4858b002a 0x111c6ed81fd15de 0x2ae34686f50532)) (q (w 0xd406680df8026 0x19ea0b2c0bd0dd6 0x58c2c580af16be 0x594463870501da) (w 0x2be05e8003006a 0x2bc03483691bb5 0x6cc0484069806a 0x1a601a80bd00d2))) (q (q (w 0x24632384e51825 0x2be305818f0765 0x37c1b489ff0339 0x1bac00680af02fe) (w 0x1a410b863b006a 0x18ec0bc80bd019a 0x2f401a80690c7e 0x1ac34683aa806b)) (q (w 0xf5c65c4069806a 0x28ec41b82d706c2 0x56459c84e7114a 0x231c11a805707aa) (w 0x1c7c151829b00d2 0x3406682990dd6 0x162034c0bd006a 0x16611e868d14c2))))) (q (q (q (q (w 0xd400680690129 0x16c402c8546806b 0x7a434081fc80b3 0x1bdc009837114b2) (w 0xd445c80bd03ea 0x1ae1dd877880d3 0xd445a80690699 0x4c0558d5280d3)) (q (w 0x2f40348035116a 0xd445a834d0dda 0x1a340fe88b2812b 0x4c04a80690dea) (w 0xd445a8301006a 0x291c18788b280d3 0x1a401a81f506e2 0x1c040764095817a))) (q (q (w 0x2434527858b07f2 0x291c536811903da 0x324c3f08e0f1166 0x1bd405e806906e2) (w 0xd404a88b90d1a 0x22dc6e4834c80d3 0x22e431f88a30c76 0xd405e80690c6a)) (q (w 0x29841548014812b 0x25445a40ab8d1a 0x22dc74c84130156 0x18fc31d88b91146) (w 0xd405e80690c6a 0x22ec140800080d3 0x1c7c139824f0c6a 0xd4034886f017a)))) (q (q (q (w 0x1a4017886e812b 0x25445980bd006a 0x2bba017c0351172 0x13843f040958d1a) (w 0x19e445186b71b4e 0x162c2db80151866 0x1a3422d801315ea 0x2f438f8273012a)) (q (w 0x1a4437802f116a 0x13cc0004095806a 0x22cc017806910de 0x37f204ac035012a) (w 0x267c0008e8d142e 0x22dc45985bf10de 0x123c57a805902ae 0x21bc0098095005e))) (q (q (w 0xbe05e803500d2 0x124c58683330e95 0x16046a1851301b2 0x1662b78014806b) (w 0x1bdc640844704d6 0xd2034c013005e 0xbc27b802f0e0a 0x1a42db85b5002a)) (q (w 0x2ae0808020812b 0x54057c5811125 0xbc03485b70b6a 0x35ac4004069812a) (w 0x21c4db4095867a 0x105c47040bd8432 0x37e0c68190819b 0x202a061c0c30289))))))) (q (q (q (q (q (q (w 0x40643e88bf0e72 0x1f2a0a2c965117d 0x37020abc0ef01f2 0x228a0acc7fb018e) (w 0x9c44ff4165850e 0xb2475a83750736 0x1a447287970dda 0x5d61e2887c82db)) (q (w 0x157c6bf802502da 0x166c03488e50b9e 0x12a0bcc5cf0a76 0x9a443e817f86e2) (w 0x181402181570266 0x328447285910f32 0x65c15f80bb011e 0x13142e087ed0102))) (q (q (w 0x1a40bc84c30996 0x5fc6ce408f9692 0x15646bf817502da 0x23c2e685cb098a) (w 0x1a447288bf1692 0xf1443c408f800a 0x55e2ce808e8177 0x5b63cb83531845)) (q (w 0x1b3417784051f09 0x141c12882e10d92 0xcec584839d1b3a 0x1f0c23285cb02da) (w 0x2da42e684c50f2e 0x2c320b6c6ed1692 0x6020bcc9471f36 0x2741c2890b0186)))) (q (q (q (w 0x2040cb82bf0172 0xf145ca81550fb6 0x5b42e684c316d2 0x132c26284650eb6) (w 0x2d240ab85690b9a 0x23c002806916d2 0x2e645d822c813b 0x27405c83c510dd)) (q (w 0x21b2047c005011e 0x22b443f83c5045a 0x23e04780691162 0x40404ec013019d) (w 0x23c2ce80c380d2 0x4060d0815c819f 0x1fd44ae8081057e 0x5b426184cb0fa6))) (q (q (w 0x33c2b485cd1486 0x23c03480050186 0x1a460340cf8026 0x22fc5d087fc82af) (w 0x9a4080415d80d2 0x20415f815d10de 0x173426184cb0fc2 0x23c067801302ae)) (q (w 0x23e034808f02ca 0x33e034818d02e9 0x40632f865b0c35 0xd0a0abc18d011d) (w 0x94586894704ae 0x2a4439540258efe 0x5960bc815d8706 0x12c088832d02f1))))) (q (q (q (q (w 0x242c5488683147e 0x35fc1bf8b7b070a 0x15a4012c37f004a 0x55403485c50b86) (w 0x55c04780cf000a 0x26c40258e4e82db 0x13240bac38502f2 0x171c1bf815d02ff)) (q (w 0xddc00281550b3a 0x23c0b680bb019e 0xf1443640bb82ae 0x2ee04780bb031a) (w 0x33e2e1837f02c9 0x5e43f0810f06b5 0x22ec0c1818b1216 0x21bc134815d06fe))) (q (q (w 0x554047818d0b3a 0x2ee03480bb117e 0x16740b2c06909d9 0x920b6c08f0176) (w 0x56c2e285c3100e 0x5940ab8005018e 0x5fa012c08f0176 0x5742e387fb098a)) (q (w 0x5b42b4803906fe 0x594012800500d2 0xe1c04780bb02ae 0x2d82012c08f0176) (w 0x273433781d903a2 0x2ee0ec8b60811f 0x17a404740c78cde 0x1a44fc8b290df2)))) (q (q (q (w 0x23e00980250c56 0x23c0abc1010459 0x74c063408f800a 0x1be40e880d10026) (w 0x18ac47889350bd2 0x28fa047c025011e 0x2dec1c286811d12 0x23a063c5e90b3a)) (q (w 0x30e061808f878a 0x3020adc00502ad 0x2be42b080e50cde 0x30631586ed051e) (w 0x18ac0638dc302a5 0x1be406182c70182 0x94163808f0182 0x30644180b8811f))) (q (q (w 0x18cc45c86f9018d 0x23c45f88a31656 0x9603480250c56 0x22c2047c0050459) (w 0x70c49f40c382b2 0x1940fb821e818f 0x16fc0d6880a80cb 0x6ec1998b0282a7)) (q (w 0x37043fa41598796 0x5b647281ee82cb 0x140c0c6ed00d2 0x140ab80251e46) (w 0x141c26283988317 0x2dec5ca817902ea 0x27bc36841758abe 0xdf45f98ea70096)))))) (q (q (q (q (q (w 0x1bb40bc80cf0dfe 0x157c2ac8f23058e 0x305c0ba40cf982e 0x48436188dc82eb) (w 0x21e2090c87d0422 0x4840ba83fb1d9e 0x1403485570316 0x602090c155004a)) (q (w 0x60600281571e46 0x31c46e812b10f9 0x522063c0690026 0x4ae1bb8b9502fe) (w 0x5fe0aa80c7182e 0x31c0bf865b16f5 0x9400281210302 0x3c8c37681ee818f))) (q (q (w 0x33e69680ce8243 0x19a4337888d1151 0x21b406785071a3a 0x55400285570242) (w 0x33e03488b1115a 0xdcc7a3804b1eb1 0x30aa090cc170dda 0x5243a38ea7094a)) (q (w 0xb1c5568b7b070a 0x22c4067813f182e 0x3c8c0028069018e 0x201c0b140c7804a) (w 0x158440381750ac2 0x940028069028a 0x40409040cf818e 0x305c6e0812a8243)))) (q (q (q (w 0x4ae791813f0242 0x12244a381590a1d 0x4ac40383fb01ca 0x1403480cf02a6) (w 0x31c06180c7004a 0x30445f40c380d2 0xb8c7ce82e48183 0x19bc2f480ba818f)) (q (w 0x1c6a05dc01305e2 0x65c2c140cf8dbe 0x4fe14282088257 0xbfa0a4c19f119d) (w 0x54e407872f02d6 0x26ec21c82010029 0x5660d1832a82ab 0x58e2d585af0a91))) (q (q (w 0xd920b5c0130499 0x4c3c441758026 0x606009879c82ff 0x11ba0c5c013078d) (w 0x4c583418f8026 0x6760098c7c8323 0x13a20cfc0130c19 0x4c0a341ad8026)) (q (w 0x6c600982c2828f 0xada070c01301c1 0x4c4bd41b38026 0x74e00982b48387) (w 0x4b20b0c01302c1 0x4c098412d8026 0x15dc0b181548027 0x15fc0a981aa8263))))) (q (q (q (q (w 0x6bc0c8826082a7 0x105c26c41638872 0x7a6079807283ab 0x8bc0bf803d0135) (w 0x27640d883b70266 0xf618e81a10102 0x1ca04dc68f0145 0x28e09d813701de)) (q (w 0x4ce26884110619 0x5fe08a81110e81 0x119c33384d118ed 0x275c3fd41b18c8e) (w 0x63c08f8d3883ef 0x68c185801e831f 0x7ac571835683f3 0xb0417041eb837e))) (q (q (w 0x44e163811306fe 0x3f3a0fec4c91b29 0x86405e82d9082a 0x2ae07980aa817b) (w 0x3ce1708d2b05c9 0x82109c08511ad 0x237203fc07f00ee 0x3cba10bc8b1010a)) (q (w 0x30c45f421b8096 0xb1c0638ea6843b 0x16c3ff40c78dda 0x8be0698870844f) (w 0x8ce28e805b0fe5 0x8d645a80251165 0x22fc46a80c31195 0x341c43b4243805e)))) (q (q (q (w 0x238c03488c4849b 0x6ae4e681aa84bb 0x812130c0c31171 0x1a443842058dda) (w 0x1a446a426590fa 0x3b8c4fa426b9182 0x906173824084e3 0x9ce463806911c9)) (q (w 0x2d9c2c787f90f2d 0x95c4a342859afa 0x64c1424257961a 0x23fc2b781ac850b) (w 0x3442f4866f03a2 0x37920d6c6f905e2 0x7b435c8a4b095e 0x1be442f868f083a))) (q (q (w 0x6b60d6812c850f 0xdcc5b18f0112a5 0x1bb42318098852f 0x29f401a40998676) (w 0x13dc1b981311ac2 0x4c60688b7e806b 0x19bc0a0801f04b5 0x3442f48641189e)) (q (w 0x1662c080588283 0x230212dc1491009 0x88445a422f845e 0x1a40e788d4854f) (w 0x375c45c41cf845e 0xaa64558bbb11ae 0x86e1b9821b1411 0xab646e80691185)))))))) (q (q (q (q (q (q (q (w 0x29643680a5114d 0x21840f6858b1725 0x27fa15ac3731412 0x3445142b78c1e) (w 0x59c46342b9914a 0xb0e01787f282cf 0xb2643680d3114d 0xb2e006805b0441)) (q (w 0x12020e7c1cf04c9 0x186c2fa872b0d8a 0x22d2167c3730202 0x54c45442d18772) (w 0xc4445241538ff6 0x7c479f872485af 0x1a445841f18d0a 0x1a43ff42db914a))) (q (q (w 0xbc45f42e99016 0x18ec415887685df 0x5f400a42f98c6a 0x10e42bf81750402) (w 0xc1e0bf876c82eb 0xc2e45286391185 0x4cc0628e451cf5 0x1a428f8c3505ee)) (q (w 0xc4117430f810e 0xa0c4a2431190b2 0x264c135838909fa 0x18ac188841705ee) (w 0x372c2f04317810e 0x7c00a84dd035e 0x23c421c83730136 0x1a4594862b0112)))) (q (q (q (w 0xc5c0ee83170616 0x22e468a825a83bb 0xa3c06580c910ee 0x1bb40ee88cf118a) (w 0xc2e0b7831083bb 0x2ac0108c1505a9 0xcc427b816b0cc6 0x17a40e880d103be)) (q (w 0x1c6a0d5c1ab0df2 0x27d41998095139a 0x5ac43981bb0e12 0x19bc0d681d9189e) (w 0xc4437c81ab03a2 0x18ac37685e90616 0x22412641d183ba 0x76612e88c504b6))) (q (q (w 0x820e8c1d1119e 0x47408f8073025e 0x21c17b40738146 0x2ac40740a385e2) (w 0xef2097c4f70cc6 0x7760be81af0666 0x5f40d781510bc1 0x26c00a801f09ba)) (q (w 0x1fd20a8c2f10872 0x5f40ba83330912 0x21d450a80150416 0x4bc11080890872) (w 0x28c37c86ed0136 0x4be18881d102a2 0x49412e8d0704b5 0x572092c311025e))))) (q (q (q (q (w 0x4443b387490b42 0xf4471d82911812 0x105c6b588a7046a 0xad4025880107f2) (w 0xdcc5048d0716c6 0x9ac17888d1000a 0x732097c8cf03a2 0x9a418e81bf070a)) (q (w 0x2334178812f10e6 0x1a4092826b119e 0x9a403941258622 0x7640b781aa80e7) (w 0x2ea097c1250622 0x7b46b58461139a 0xbac6838a091002 0x1be4135816f0bd2))) (q (q (w 0x4bc0928859119e 0x21640d688ce8177 0x4bc05d8873024a 0xbba092ce2d0177) (w 0x494006812f80b6 0x7a409d41258176 0xbcc1874151826e 0x182c180812482bb)) (q (w 0x6600c812482eb 0x5d6305817504e6 0x1bb417080eb05c5 0x162c79e8e2881d7) (w 0xcd410d827d0e56 0x276c025810101d6 0x244c0878ba10132 0xb1c281860b024a)))) (q (q (q (w 0x5d60ba83730e3e 0xb640c5811b13d5 0x36bc2c286d70dc2 0x46e1138b331ad2) (w 0xabc0cf855718f5 0xec059418b9196 0x328404081a10576 0x1643c78d390fda)) (q (w 0x2ac53285150aae 0x13dc02f80690df2 0x5d413282690316 0xee16d860b024a) (w 0x5d401d815d009d 0x2060cc8cae8077 0x38b401dc05b0075 0x1ce0cc80728167))) (q (q (w 0x198c05585190a29 0x21c46b584f70fea 0xec0ba860b024a 0x2ac42641758166) (w 0x17c0d682870fbe 0xc741e2822709ee 0x46a0c5c17505e2 0x46e0c5815d05e6)) (q (w 0x158c5cc827d0539 0x37040c389ff1362 0x14452838516f6 0xa1c4264187824a) (w 0xc7417881ad0fbe 0x61c02f80ab09ee 0x182c01d80b30236 0x7ac11240b382ea)))))) (q (q (q (q (q (w 0x21c1798269063a 0x5d4059808502ba 0x1fca01dc03b0e3e 0x140b38b4b045a) (w 0xec3058125005e 0x239400c887c8167 0x66305803b005e 0x2e8c087858b1215)) (q (w 0x31dc3f584fd128a 0x5bc0438c6f1326 0x2cc01282f3082e 0x6430581250076) (w 0x22fc66288ca8033 0xec3058125005e 0x20c458581868167 0xec3058019078a))) (q (q (w 0x7b41cf411b8166 0x2cc134831d046e 0x46c00c808705e6 0x10418e82248167) (w 0xbcc20b80e918de 0x2cc012816f010e 0x182c092801904d2 0x288c49540198076)) (q (w 0x16c59f88cb0666 0xee02d88710622 0x16c01d838f009d 0x23a059ce2d0077) (w 0xc540da40e9918e 0x2304070843d1b5e 0x1db40bf8023011e 0x12c11380eb066a)))) (q (q (q (w 0xdcc683809916c6 0x231c281800510e2 0x231401d82c704f6 0xf208dc0190166) (w 0x369c48587e3021e 0x9a411783c51c52 0x1c7c452811b071e 0x2f201ec0b30076)) (q (w 0x274c0108c2109a2 0x161413f8daf1ad2 0xec683822701fa 0xc1a05ec0b3007a) (w 0x3a3c5ca890b0392 0x2043ff8e2914ea 0x2f4438822f04d2 0x18b42f2827b0892))) (q (q (w 0xf404280871186 0xec38f8005058e 0x2cc00c88c5118e 0xec00887f28077) (w 0x232a01ece2d0032 0xec008803d01d2 0x20601e83110032 0x167401c83c51061)) (q (w 0x22cc00888cb000a 0x8bc5a58019118e 0x4601d803d0102 0x9e42808bef0e8d) (w 0xe741b582510ee2 0xba40c9800901b6 0x324447280051ad6 0x2c3401588e3058e))))) (q (q (q (q (w 0x13dc1328be713ea 0x1474376801900d2 0x203c13540098022 0x2f9c58680d90012) (w 0x1a428e84f704ca 0x71c3a040098022 0x2a1c0888a750f32 0x2d9c71f804b0d06)) (q (w 0x16745bd8b951216 0x35ac3fa80df070a 0x21dc43c82c704f6 0x2400c8011000a) (w 0xae004800502ae 0x36458683330e5d 0xd201dc873101e 0x2540648b63021e))) (q (q (w 0x341c5b1804b01d6 0x4428182c706e6 0x24008802b0076 0x39c0dd8a368013) (w 0x8643a380f5005a 0xa640f681111d6a 0x2964182804b072e 0x141b88d53031a)) (q (w 0xb1c64888e5010e 0x64008806911c6 0x94034815b117e 0x38fa015c0090022) (w 0x367459e84650306 0x1a0c0bc810f01b2 0xc1402589b10072 0xe142ce8b7b172a)))) (q (q (q (w 0x21bc43c8025000a 0x21f416382770012 0x44034802b10ee 0x395c292402b8032) (w 0xd674e82190872 0xe607584391b25 0x3d414c82bf0451 0x14dc01a403b8432)) (q (w 0x99c1f881bb0076 0x10ac04382cf0d02 0x26468381010012 0xac05d82c704ee) (w 0x28240f6810f0a3a 0xd60088b630222 0x10ec36386130c35 0x1d1c01680270a1a))) (q (q (w 0x143768eb505ba 0x1bfc0c48774807b 0xa5c16f8b0f072a 0x22d40cd80388103) (w 0x20201cc2c70ffa 0x4441b9804b0132 0xa440a9408196c6 0x3ad401e8747114e)) (q (w 0x282468380050102 0x4441f883730096 0xb1c13b810116c6 0xe4008851d0176) (w 0x2d8c6838009006a 0x441b9804b0056 0x2a6c0bd85e0806b 0x10e462c8e010073))))))) (q (q (q (q (q (q (w 0xa4443a403d90e6 0x2b6c0dd82410e8e 0xf42448a750666 0xe14182804b0222) (w 0xb1c13b8879000a 0x21bc008851d0176 0xd60158009006a 0x15fc0cd84390071)) (q (w 0x22fc68b82e90073 0x9ac03482650012 0x4428e80350056 0x12c19983b48013) (w 0xe245e0809916c6 0x10bc400866f0016 0x18ac00c80050dda 0x2ec3168373058e))) (q (q (w 0xae04380110a3a 0x2c21c81910619 0xac74e880309c6 0x2405d862d010e) (w 0xae0ad80110a3a 0x18b40158153114d 0x14740ad80bb0c66 0xae68380090022)) (q (w 0x21dc1c282b716f5 0x10e443940358032 0x4cc0058015006a 0xac4778935010e) (w 0xae00480110032 0x344c1748b571781 0xb1c008851d0cde 0x16ac00f8154806b)))) (q (q (q (w 0x4cc00a803504d6 0x21404388bf0016 0xac132835113f2 0x1a428e80190012) (w 0x29c4ff40098022 0xae0438269070a 0x35c0a783251571 0x8436c8515187a)) (q (w 0x1bec1ab8d6f06be 0x16741828729021e 0x13dc1638019070a 0x9402f80ab04d2) (w 0x96004802b0022 0x27201ac0730021 0x94004801100d2 0xf60448800804b))) (q (q (w 0x29d418e82e703ad 0x2ac0d288d1187a 0x13dc02f835702a2 0x17e1348011000a) (w 0x1d1c1208deb1199 0x6ec04488d115b6 0x1224072833305ca 0x43c088805f054e)) (q (w 0x27fc182804b03da 0x9dc1c78005070a 0x1bb428e80bb058e 0x4401a803d0056) (w 0x8946f982d08057 0x9a400c80870196 0xf4052831d0c56 0xac3198035071e))))) (q (q (q (q (w 0x73c008851d0176 0xe3c008851d004a 0x2ffc40240098012 0x6da008c0090fea) (w 0x24002833d00c6 0x3f41028011161a 0x10ac0048503010a 0x9bc227401981b2)) (q (w 0x2ac42e684c308aa 0x3e40e185310b16 0x60c09c806901de 0x96004820d0276) (w 0x1e12015cba110dd 0x143c2cc8879005a 0x290c39c8b690b9e 0x44015808b0ac2))) (q (q (w 0x60c2158019004a 0x83409c80d90276 0x95c14040118012 0x1a400888e311ca) (w 0x24106813901b2 0x665fe80248023 0x43467d8df7089d 0x4ec0c181390032)) (q (w 0x35e45fe8009041a 0x444df858b082e 0x113c2578e448023 0x105c61a83e71cf6) (w 0x23940f782648033 0x47c010802306ce 0x14008810f023a 0x2437680690a3a)))) (q (q (q (w 0x56c79d88768023 0x846bc80258012 0xae008807d00ea 0x238c13281ff0fd9) (w 0x1d40108d790056 0x44030808300fa 0x4600480690a3a 0x22d43b682151a59)) (q (w 0x36f45fe8335119a 0x7b40f988cf1e8e 0x305c5ff83730506 0x21cc46880991412) (w 0x1474002801104d6 0x10ea008c0090dda 0x1840c185cb1546 0x4e409b858b07f2))) (q (q (w 0x2ac37c8f3d19a6 0x21b414184f70cc6 0x94004820d02b6 0x2e443740258022) (w 0x4400280250186 0x13dc5f38b3e804b 0x147401282650486 0x112008c01100d2)) (q (w 0xf042868459075a 0x48469684f10296 0x22d43d68f23042a 0xcd404a8ee50eda) (w 0xdcc68381f31e8e 0x2645048c1717fe 0x9ac43988d1058e 0x24376851d000a)))))) (q (q (q (q (q (w 0xa6c1c940118022 0x1437689010012 0x5b2012c0091b5a 0x474010802316c6) (w 0x83409b8ccb021e 0x1a400480050dda 0x6a015c0110336 0x4ec71985ab0896)) (q (w 0x47c68f819b041a 0x10c08080250666 0x3bc07c80090042 0x6e008802b01b2) (w 0x4ec649806f0fd9 0x66c0348009041a 0x3e4010811f0022 0x6e00d802b01de))) (q (q (w 0x236c0e08823026d 0x341c1bc8b3103de 0x29fc00486ed000a 0x24080820d06f2) (w 0x2cec17440258022 0x6e00d851d004a 0x251c2c58e751c45 0x2a8406c819d161a)) (q (w 0x43c0888877026e 0xe1455683051d4e 0x21e4002820d058e 0x24034801b10fa) (w 0x4400d85bf1352 0x1bfc19c81428023 0xc1413a81111c46 0x141638385155a)))) (q (q (q (w 0x21f443c80258012 0x6c00887f500d2 0x1d402980288023 0x8b200dc00900aa) (w 0xa646788e311be 0x1154257854b0df2 0x1a400284190a62 0x47c00486350c56)) (q (w 0x3442a5402b8036 0x2ad444e86f90846 0x47c03480090056 0x18dc1098ab48057) (w 0x2431a863b09ee 0x66c015402d823e 0x4ec09c802d1702 0xa200dc11f0036))) (q (q (w 0x8b44664029800a 0x114c1f482ad11b2 0x14740028029082e 0x18d431d862b00d2) (w 0x8b2015c0110012 0xb645382db115a 0x18fc28e80050056 0x33b2015c0090022)) (q (w 0x2431581d50526 0xd41b881f6806b 0x474010802b0336 0x18fc09e81390306) (w 0x44004820d0036 0x846bc8028806b 0x2431a806900fa 0x18fc28e8005005a))))) (q (q (q (q (w 0x34540ca403d8012 0x1f40108d791172 0x2431a86ed0192 0x2272022c01b007a) (w 0x11455a80538282 0x83400d8035007a 0x8201ac0110012 0xb2022c07d1af2)) (q (w 0xf4014802b018a 0x18fc034851d000a 0x24106801b0c6a 0x75406240298022) (w 0x5246b288048057 0xb600486350dda 0x14c015c0450055 0x18ac01485bf005a))) (q (q (w 0x44004820d0036 0x21f200dc03501b2 0x18ec43a8069185a 0xbe4439863510ee) (w 0x24008863f10da 0x36943f640118036 0x1354654401b80d2 0x193422a84af1c8a)) (q (w 0x47c298806900ea 0x3cec46740298832 0x3472016c00904d6 0x113c04f86ad1c8a) (w 0x2e0c07e8c6f07ee 0x1d400780110332 0x106408f85311562 0x200a01ac02900d2)))) (q (q (q (w 0x29941e58d8b004a 0x94063403d8012 0xe3c01e80d90012 0x7c401485690022) (w 0x14c42c580690012 0x152a01ec419023e 0x113c04f86ad124a 0xf463783f71eea)) (q (w 0x2ac403a800f006a 0x1a420c811f0a62 0x3634156403d8052 0xa4004851d007a) (w 0x9401a88048053 0x162c2b4802911c6 0x1a420c811f0a62 0xd601288048053))) (q (q (w 0x27d201ecf3b0011 0xa040fa81bd1cee 0x1bb4034803d11ca 0x94c5b740538012) (w 0x27d4077823b026a 0x6645f88e230042 0x2014025810f0222 0x941c28c171216)) (q (w 0x238c46f859d172a 0x14016802900a6 0x1a4008838f0a3a 0xfda014c0090dda) (w 0x2ac425d809f17d6 0x47c28f819d0a96 0x12e20b86f9001e 0x1be40d882830a95))))))))) (q (q (q (q (q (q (q (q (w 0x35e40108019082e 0xa4034804b008a 0x1fac239801a8033 0x235461d84c309ca) (w 0x12c02280210032 0x22403480291af2 0x49c45c40198022 0x1a44718213070a)) (q (w 0x2400c86350c76 0x2614466401b8022 0x13941f487e7055a 0x1143ec84530986) (w 0x35e420b804b0042 0x18ac034851d0036 0x6e00480190c76 0x32cc014c8850055))) (q (q (w 0x28bc27185af0682 0x64315801b034a 0xd200cc01100d2 0x13dc6b4803d11be) (w 0x2479d82608037 0x224016801b0032 0x29d200dc0110a3a 0x2ab41408381037a)) (q (w 0x8747538d6b05d2 0x6c47281cf11c6 0x441c7851d000a 0xb1c00480690032) (w 0x3cf472285148037 0x2ac37c80691a72 0xae00d84f70cc6 0x2912016c5bf0506)))) (q (q (q (w 0x16420e83ed09da 0xb46b585150aae 0x13dc33180ab00d2 0x224015402d8036) (w 0x14740e782830022 0xae0168011071e 0x244c088877d01d5 0xe145568b9502f2)) (q (w 0x2460b82c7004a 0x87406188bb004b 0x1a400c8011071e 0x4b4466402d8056) (w 0xe3c16482110112 0x6c00480190022 0xb4153802d0056 0x6e008838f0056))) (q (q (w 0x19bc09687df11fd 0x2ad444e80d10bd2 0x6c00c80110c56 0x8b401240118012) (w 0x440b44019800a 0x24ac04788ca8037 0x38442c40258022 0xccc5118227004a)) (q (w 0xdc47a38a6d14d2 0x440b380090dda 0x24106801b058e 0x140c00c401b8a06) (w 0x1df2012c01102ce 0xb04606894701e6 0x1342cb838109ea 0x2400286ed122a))))) (q (q (q (q (w 0x13c163801102ce 0x240088aad004a 0x6c1c782c70a06 0xe3c585822e804b) (w 0x5c5dd402b8022 0x2448a8e8106d2 0x8bc01582330022 0x6c1c7802510b2)) (q (w 0x9c430b40178022 0x1b140968e2311ea 0x244c3948bbb0222 0x3c8c5a58ea713fe) (w 0x8b41c28b950b3a 0x1bb40028aad0032 0x59c42c82c70012 0x5c01780110fe6))) (q (q (w 0x313400883108033 0x5c01780190b7e 0x660748858802f 0x5200dc0850c2d) (w 0x139c1508a770462 0x6c16b40258346 0x5c31d863f0022 0x219a00dc5030012)) (q (w 0x7944ff8913049e 0x3c8c1c28b9507d2 0x144598349189e 0x5c31a8bbb02ce) (w 0x24008801b0586 0x3cc127823a8057 0x24c41f481e50226 0x13d41bf847906e6)))) (q (q (q (w 0x2cdc5c68349189e 0x1bb460b802b0b2a 0x2eec0b3862b000a 0xb0c00480170c6a) (w 0xae16380110036 0x2624627822314a5 0x445dd802b10b2 0xae00480170c6a)) (q (w 0x2400b863f0571 0x185a00dc0110036 0x2400b863b0056 0x355a004c01b0022) (w 0x91c17382f514e2 0xdcc03c40118012 0x333a00dc805002f 0x140c154802b86e6))) (q (q (w 0x2dd2016c0090206 0x4045b3828515a2 0xb42e784c910d6 0x35ac002801b0326) (w 0x224c02c849f0aae 0xac40c0401b8012 0x132c36c87ed05f6 0x173c69c88350986)) (q (w 0x85c1d18ca10326 0x40c281801b05d2 0x155c6b584f70a3a 0x24034889300b2) (w 0x6c0b2887c8037 0x17b433781310022 0x35ac1c680010206 0x1a4449856f0aae)))))) (q (q (q (q (q (w 0x25240c740118012 0x40c12382f5006e 0x241c684f7010a 0xb600b88ce8037) (w 0x4c4008887311aa 0x6c034856f15f6 0x24000889300b2 0x107446480208023)) (q (w 0x23a00dc6f90cc6 0x40b4831102ce 0x24008805b0a06 0x232c0838b3e806b) (w 0x40b48311006a 0x24008805b0a06 0x2aac37282fa8023 0xd6004810906c6))) (q (q (w 0xde004834f1739 0x201ec00900a1 0x100460040458012 0x293c54f8308809b) (w 0x14e155816080a3 0x8202ac00905e9 0xfc155816101e2 0x26345388181069e)) (q (w 0x91c3378d57051a 0x2a3a01fc00905ce 0x5341d88071034e 0x91c0b7808700ba) (w 0x17600481cb05ce 0x17e010807b0761 0x8201fc055007d 0x17a46bc8c410096)))) (q (q (q (w 0x31e2031c0090c9a 0xac45c406f8c6a 0x51c509402b917e 0x1b6c36e81e315a6) (w 0x33c38d82fb0da6 0x155c0a280fb06c6 0x1c6004866f0022 0x6e419983631641)) (q (w 0x1ce004864d0cde 0x2d435a84190455 0x1fb400584e51dce 0x87c14c82a300c2) (w 0x6ec0f081e300de 0x18d40fa807100e6 0x44015815704ba 0x16fc031864d0cde))) (q (q (w 0x302015c0050012 0xa146d540718022 0xb145e340738326 0x2407d836305f6) (w 0x64c1458daa80f3 0x7d447280791016 0x19c091407985b6 0x6ec0378065043e)) (q (w 0x18fc47281f500f2 0x30940b5407b85b6 0x17e434882ed00fb 0x444e6825f189e) (w 0x972040c0090cde 0x204038815700f6 0xbc01f80050056 0x47c29a402b8022))))) (q (q (q (q (w 0x1b841f480210386 0x25c0548ebf0daa 0x70c22a40718012 0x1fb409c84e501e2) (w 0x87c65082a300c2 0x18d40fa801700de 0x8b412e407b8012 0x78c03d808391be)) (q (w 0x18c32680710376 0x242df8011005e 0x164c1164071800a 0x3040fa807900f7) (w 0x201203cc011005e 0x237c12e88ab00e6 0x19bc6688aa500f2 0x28f43f640738012))) (q (q (w 0xb1401089db023e 0x2407d8ca512ea 0x1ee0fa807a80f3 0x19c3a380bf0295) (w 0x1ec0a282db00ca 0xa8c1dd806100f2 0x7d40378593043e 0x20c55a802f0182)) (q (w 0x1a440c0807c80f3 0x78c03c89cd04be 0x19bc03981bb03c2 0x240388011000a) (w 0x232a015c03f0056 0xac463802f045a 0x172015c0050022 0x25ac2df80090002)))) (q (q (q (w 0x14c02f405d8012 0x263404b8181069e 0x1745fb82031aae 0xb9c4b582470022) (w 0x413240538012 0x14c01e405d8012 0x6ec6f1895e807b 0x2f0436d82fb15a6)) (q (w 0x1fd438d80cf01f6 0x19342ab85610352 0x44000886f0cde 0x2c4af40538012) (w 0x2f040dd821f00c2 0x19340d487f50372 0x24008886f0cde 0x18d40fa80531b82))) (q (q (w 0x16fc000806310ee 0x1740048011005e 0x15840d486c28017 0x4008886f0aae) (w 0x7d427d40538012 0x334417d8877058a 0x1fd407d81a90cde 0x92a02fc0090002)) (q (w 0x19410f8c5700ce 0x1c62030c00903ea 0x21dc04089cd0252 0x3ec02f81bb00c2) (w 0x4443781a90fea 0x14c000887910da 0x1c84181405f8012 0x17a030c6c91e7e))))))) (q (q (q (q (q (q (w 0x18fc02983771b82 0x4437886d0dd6 0x4402e803d0016 0x24634400b8012) (w 0x2e015800b007b 0x3b74015cb371481 0x18d4015405386e6 0xae1b9864d00a6)) (q (w 0x18fc520864100a5 0x4401582b913d2 0x147401f82c30a3a 0x21ba015c00b0022) (w 0x240088001001a 0xf52005c02b0016 0x91445182cd002e 0xbbc01f85330d02))) (q (q (w 0x4437800b116a 0xae2015c0090022 0x97c1228031008e 0x4401b816b0d22) (w 0x22e4018c0090bf2 0x22d4000886f0056 0x6004800b0022 0xbf2015c00905f5)) (q (w 0x2407840478012 0x17600480fe80a7 0xd8a02fc00905a5 0x242fe40658012) (w 0x1c6004896a80cf 0x602039c00910b9 0x2449040798012 0x1f6004834480f7)))) (q (q (q (w 0x2b02040c0091589 0x245a840838012 0x2260048b5a810b 0x3872045c0091125) (w 0x24487408f8012 0x25e0048780812b 0x2a9204cc0091381 0x244b6409d8012)) (q (w 0x2960048696813f 0x25da053c0091035 0x2438740a98012 0x2ce00481028157) (w 0x3da05ac0090881 0x242fc40b98012 0x2f60048c368177 0x30c205fc00915f5))) (q (q (w 0x2407d40c18012 0x3160048ca48187 0x282063c0090365 0x2409440a18012) (w 0x33e00481da8197 0xea2068c00904bd 0x2400940d78012 0x36600482948027)) (q (w 0x98a057c009015d 0x2ac0b540098012 0x17e144805f00a6 0x2ae55c83f909a9) (w 0x294c122805f0525 0x36e77a823880bf 0x2c1888635070a 0xfc0fa8001001a))))) (q (q (q (q (w 0xccc08780aa81c3 0xdc447583090642 0x25c02f82e905b6 0xc4400988d510fa) (w 0x2c01b800d0bda 0x114000803f03ea 0x1e4573401381c2 0x273434086910e4e)) (q (w 0xdcc008866f01a2 0x21cc017826b00c6 0x233c42c8bb3008a 0x17e009800b0022) (w 0xccc3f481f90d85 0xc412d88eb1926 0x2d4348816a8063 0x21da008c0110176))) (q (q (w 0x15c01b80110062 0x34337803f01a6 0x4009805f0016 0x2e0bf866a8003) (w 0x4637e853b0e51 0x38da009c1f501b5 0xc639587270626 0x232a01bc04510dd)) (q (w 0x2ecc135403f805e 0x17e11688b480af 0x82409f823d0e05 0x2e0c03a893d034e) (w 0xc940f380b880c7 0x22c041814f047e 0x12f403140758002 0x1d4010811f1a32)))) (q (q (q (w 0x2bc059808909a2 0xac26b80c680c7 0xd7c1d286d9034e 0x1cc020800f16fa) (w 0x1640318c3d0066 0x2cc27b808b0ade 0x1fc11b400f8002 0x37c60c808a8067)) (q (w 0x163400a40419ad6 0x1041a5887080c7 0x8c00d4041800a 0x234400b800b119e) (w 0x35c61e401b86e6 0x1db400d80550266 0xccc19f83371712 0x167c40088eb0216))) (q (q (w 0x13dc059808b1ad6 0x104460887311a2 0x21ba00dc001000a 0x1400d88bb00be) (w 0x2840e18c6e8037 0x4043805501ae 0x30fa02fc2190083 0x4e4029805d0386)) (q (w 0x14e0008219010e 0xc2406781ed0075 0x21c029810f0c86 0x259c5cb403b80aa) (w 0x1ec06581bb0aae 0x14e0618065013a 0x1ed42b28117192d 0xccc19b874500f6)))))) (q (q (q (q (q (w 0x3b0c4758b8904a6 0x229c1e880531002 0x233428180550076 0x176000837311a2) (w 0x322a016c0910059 0xac23f86d90dca 0x162c2d481e708da 0x20bc0bb89530126)) (q (w 0xdcc2ab8011057a 0x40cb80650186 0x714556808e8023 0x143c31e86cf09e2) (w 0x234440080110a12 0x1bac1b98b310fca 0x4600088cd07a2 0x2c07181c514f5))) (q (q (w 0x2e2414f83370eda 0x229c0088ec311d6 0x17459887e5005a 0xdcc46888cd000a) (w 0xec45340118002 0x140c00886390c76 0x56c0008373119a 0x157c23b40118036)) (q (w 0xee0588224805b 0x47401080cf0139 0x30c0438139023e 0x2854029405d80e2) (w 0x21d4038805d11e2 0x7b456a405d8002 0x4c340810f01b2 0xe145bd890b147e)))) (q (q (q (w 0x1c600088750c76 0x1ce2ab82bd1421 0x24fc12c81fd11e5 0x9b451085c706ee) (w 0x28545b2806500e6 0x21cc43c807110da 0x21d402e863b0dde 0x21cc002859d0002)) (q (w 0x332202ec0110036 0x1743fa887301be 0x21c2008c01b0022 0x11a008c0110032) (w 0x2a40598021019e 0x38b402280108033 0xac11e81e68023 0x6e7e780c7040e))) (q (q (w 0x1646c1841309a2 0x1b5c36c85150fde 0xf7c031402b8002 0x19c28d86e109f2) (w 0x1b8c63a801a80bb 0x360c209858d09a2 0x4015805d00b2 0xae00086168037)) (q (w 0x4cc10c81dd17f5 0x4421c80d310ea 0x2b43f340598002 0x39e421a843b1d86) (w 0x444309880302b2 0x24240308099021e 0xdcc46c86fb0dfa 0x21d40fd868300aa))))) (q (q (q (q (w 0x176000801101a6 0x37456880e30e8d 0x155c75b839718ae 0x162c2ef81550306) (w 0x22a40fd805d12a6 0x2c4c341868500b2 0x5c01888b71632 0x223c2df80bf0872)) (q (w 0x34c43a837311b2 0x446180010022 0x16bc00f80a48063 0xa3c0b1801d03a6) (w 0x44018862b19da 0x76000860b1186 0x2c4c2f0878702f9 0x26c21c801f17f6))) (q (q (w 0xdcc00e88d70002 0x230c00880d310ea 0x1474015401d8002 0x191c014401d803a) (w 0x1cbc3c382fe8053 0x240b9403182e2 0x314061819b02aa 0x2602a857f00ca)) (q (w 0x28400a8d1f0041 0x10e402a817d01ae 0x1f4c00f8d2280b3 0xe5c0c181891536) (w 0x2402c833311d6 0x17600883730013 0xccc2258439065d 0x6543f488eb0346)))) (q (q (q (w 0x5f46e787d280c3 0x26c00f801518e2 0xe421c8b3100c2 0xdcc008801700c3) (w 0x442df831100ba 0x1c4c2698e08802f 0x1c5202ec079003e 0x5439486750df6)) (q (w 0x1740aa82010b16 0x10e402c80790556 0x25bc38a40598022 0x540aa86750b16) (w 0x4c43b809b003e 0x10e41c280590c76 0x5c01e8011008a 0x567428013803a))) (q (q (w 0x5400982cb0021 0x14240af850c8023 0x56034802a8027 0x5e008800111ba) (w 0x7600883a11059 0xaca00fc2190065 0x7c16d87531732 0x1ef4152801d03da)) (q (w 0x2efc14c87690eee 0xcdc19f80a91aa6 0x18b417488eb0666 0x634008800504e6) (w 0xdc4018826a803b 0x5c02a80bd003a 0x4e200ec05b0022 0x2cc05382c501aa)))))))) (q (q (q (q (q (w 0x7e02a801900ee 0xccc64f805f1649 0x120c1cb8b5d1756 0x15c0c6802d1792) (w 0xb0c2f280050012 0xdc400b862d005e 0x4008801d05de 0x5e00884328013)) (q (w 0x5a00ec333003d 0x2d5c02b40178ed2 0xe8c04f80bf008e 0x4402a88cb05de) (w 0x204032803a803f 0x11546378041019e 0x28c04382f3082e 0x10c533402b8002))) (q (q (w 0x1b3c01080318606 0xccc19b80130142 0x614475810b0906 0xccc06b403386e2) (w 0x14c17488eb0066 0x140c0158b29164a 0x238c472838f003e 0x232c46e86e90012)) (q (w 0x7e000801100aa 0xbbc1d18ee10109 0x7c006801100aa 0xdc400e88ea801b) (w 0x15401780bd05d2 0xb14018401d8022 0xccc19b80a70032 0xdc44758d530906)))) (q (q (q (w 0x7404680570326 0x2413980bd05d2 0x34017806900aa 0x34017805b0022) (w 0x36022887c8013 0x4ba00cc0110012 0x64034804f0022 0xba004c0110012)) (q (w 0x2600c80090a06 0x3284010804b001d 0xd4465808900ea 0x44004804500b6) (w 0x4445888bf0746 0xc24419840a801f 0xdc45bc8c2f0f22 0x1ba40c9825500d6))) (q (q (w 0x18c413288c705d2 0x16c008800903ea 0x440348057008a 0x2cc323801a8033) (w 0x16c00488c5114a 0x5404a80690032 0x44177400f801e 0xdbc1b58016802b)) (q (w 0x3e0078014802f 0x22c406482331195 0xc4200cc011001e 0x16c034800f0b7e) (w 0x3012007c0150032 0x173c2e5800b0992 0xdc40c681050906 0x22c61e85570046))))) (q (q (q (q (w 0x227c472842b09ee 0x2e00080110012 0x2a3200ccda90011 0x27c00888d50016) (w 0x3c008800d0022 0x35f412485ca8017 0x24ac3ff8557066e 0x2e6400c8333012a)) (q (w 0xdc40c68b3f0906 0xc0403488c7000a 0x2c007801100ae 0x1a402d804e800b) (w 0xbbc002800b0022 0x2fc46540058022 0x1474003400b8022 0x1400788bf0016))) (q (q (w 0x27da003c0010022 0x16c0048069004a 0x1e0028007002a 0x142005c0110019) (w 0x3b439a86db06d2 0x2132006c68d0dea 0x162c2d9852309d6 0x4640268877001a)) (q (w 0x11405980c104ca 0x24000800b0856 0x3c00380370022 0x1b40354005800a) (w 0x102c3c987910ea2 0x2de461780270092 0x7d403782551d4a 0x2415686e904e6)))) (q (q (w 0x12003c0010022 0xc6c095400b8a06 0x120c00c87ed00fa 0xdc40c68c93072e) (w 0xc47282e90186 0x2400888dd0c76 0x972006c001000a 0x2d9400383cb019a)) (q (w 0x128c26687970546 0x173c01687a50986 0x158405b81931b56 0x10ac31d80030dde) (w 0x3400480050022 0x4446e889f11ca 0x78002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,6980034645),(2,84),(3,1144032516341768257),(4,40),(5,213),(8,127),(9,4280027476153483108381),(11,17614380569794185038259730142607171628),(20,127008694264009),(23,2089172),(28,15101255837),(31,117661972283478),(34,193),(48,8302003163168638484521),(298,4280108551390592573478),(309,123153758814294),(325,122407650382620728362549280),(365,109959619199048),(372,85770363387932),(477,14905446628855235551270),(1141,4362567709),(1426,9371972920119111884869),(1444,436895898267099168),(1458,522470889196527684),(1468,468430992873930793),(1483,486445941139210276),(1484,53331616145440),(1494,4021795574921199894577),(1559,56631627472937),(1569,56630419374121),(1705,6510092336),(1910,212949263467218831024366600196),(1930,3837377684775725506565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753348 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0xeec5d6820f172d 0xa2c6a98b991692 0x23940028009031a 0x2c945b288b1113e) (w 0x18ec377887d000e 0x24002801111ba 0xc01f826b0002 0x2c00288dd0c76)) (q (w 0x1e00080090022 0xc2408881151dd9 0x2de478a8255002e 0x238c2f28c2f03ea) (w 0x1bbc44f88e50052 0x14004801111ba 0xc01f82db0002 0x2400888dd0c76))) (q (q (w 0x3600580050002 0x23ac0308c430025 0x2446e86ef06e2 0xba40008011000a) (w 0xf4431d80030072 0x4008800511ba 0xc01f800d0012 0x2400888dd0c76)) (q (w 0x21f4000800b000a 0x2c0178011000e 0x8a 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h64 h76 h91 h108 h120 h122 h126 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,Z1773,(R Z2588 u122 122)⟩,⟨⟨(R u76 Z184 76),Z4080,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2806⟩,⟨(R u76 Z500 76),(R u27 Z1358 27),(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨(R (R u15 Z748 15) u143 143),(R u27 (R u15 Z1570 15) 27),(R u126 Z2372 126),Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1014 u28 28) u148 148),Z1810,Z2642⟩,⟨⟨Z333,Z4102,Z333,Z333⟩,Z1196,(R u37 Z1959 37),(R u120 Z2886 120)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1470 u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3226⟩,⟨(R u76 Z820 76),Z1634,(R u15 Z2398 15),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),Z1845,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1228 120),Z2009,(R u57 Z2917 57)⟩,⟨(R u15 Z619 15),Z1517,(R u37 Z2287 37),Z3321⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2437,Z3823⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u85 Z1106 85),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z476,Z4149,Z476,Z476⟩,(R (R Z1310 u28 28) u154 154),(R u120 Z2053 120),(R u121 Z2942 121)⟩,⟨(R Z693 u142 142),(R u126 Z1544 126),Z2342,Z3495⟩,⟨Z927,Z1750,(R (R Z2487 u108 108) u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3956,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z984 u91 91),Z1785,(R Z2593 u122 122)⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,(R u85 Z1159 85),(R u101 Z1932 101),(R Z2829 u56 56)⟩,⟨Z504,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2138 u44 44) u170 170),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u15 Z785 15),Z1588,Z2377,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z1817,Z2646⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4106,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1213,(R u37 Z1970 37),(R u120 Z2892 120)⟩,⟨(R u76 Z596 76),(R u85 Z1487 85),(R (R Z2196 u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z830,Z1644,(R u15 Z2402 15),Z3743⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),Z1857,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),Z2022,(R u57 Z2925 57)⟩,⟨Z654,Z1529,(R u101 Z2311 101),Z3327⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),(R (R Z2457 u44 44) u176 176),Z3866⟩⟩,⟨⟨⟨Z160,Z4065,Z160,Z160⟩,(R u85 Z1110 85),(R u101 Z1890 101),Z2753⟩,⟨(R Z480 u12 12),Z1316,Z2059,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z700,Z1553,(R Z2354 u62 62),Z3517⟩,⟨Z933,Z1754,(R u121 Z2516 121),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z1796,Z2610⟩,⟨⟨Z286,Z4088,Z286,Z286⟩,(R u85 Z1169 85),(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u76 Z1434 76),Z2161,(R u126 Z3193 126)⟩,⟨Z792,Z1620,(R u15 Z2386 15),Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1037,Z1822,Z2651⟩,⟨⟨Z399,Z4113,Z399,Z399⟩,(R u120 Z1218 120),(R u101 Z1987 101),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u76 Z608 76),Z1496,(R Z2218 u108 108),(R Z3259 u128 128)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u128 128),Z2414,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z1867,Z2689⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),(R u120 Z2043 120),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R Z669 u69 69),(R u126 Z1536 126),(R u101 Z2320 101),Z3359⟩,⟨Z906,Z1726,Z2463,Z3872⟩⟩,⟨⟨⟨Z174,Z4069,Z174,Z174⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨(R u76 Z488 76),Z1328,(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨Z719,(R u27 (R u15 Z1559 15) 27),Z2362,Z3524⟩,⟨Z943,Z1760,Z2551,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,Z1800,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,(R u101 Z1940 101),Z2849⟩,⟨(R u27 (R u15 Z531 15) 27),(R u21 Z1449 21),(R Z2168 u122 122),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨(R u76 Z815 76),(R (R Z1630 u64 64) u160 160),Z2390,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R Z1841 u164 164),(R u60 Z2661 60)⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,(R u120 Z1224 120),(R u101 Z1997 101),(R (R u120 Z2910 120) u128 128)⟩,⟨(R (R u76 Z615 76) u108 108),Z1506,Z2222,Z3263⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,(R Z2430 u79 79),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,Z1288,Z2048,(R u121 Z2938 121)⟩,⟨Z683,Z1540,Z2330,Z3418⟩,⟨Z922,Z1732,(R Z2483 u108 108),Z3901⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4073,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨(R u76 Z496 76),(R Z1338 u122 122),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R u15 Z730 15),(R u15 Z1563 15),Z2368,Z3547⟩,⟨(R u27 Z954 27),Z1765,(R Z2566 u178 178),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,Z1774,(R Z2589 u122 122)⟩,⟨⟨(R u76 Z185 76),Z4081,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1154 u151 151),(R u37 Z1910 37),Z2823⟩,⟨(R u76 Z501 76),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2117,(R Z3129 u62 62)⟩,⟨Z777,(R u27 Z1571 27),Z2373,Z3632⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R (R Z1015 u28 28) u148 148),Z1811,Z2643⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4103,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1199,(R u37 Z1960 37),(R u120 Z2888 120)⟩,⟨(R u76 Z592 76),(R u85 Z1475 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u76 Z821 76),Z1635,Z2399,Z3690⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u85 Z1065 85),Z1848,Z2676⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1229,Z2011,(R u57 Z2918 57)⟩,⟨(R u15 Z621 15),(R Z1524 u62 62),(R u37 Z2290 37),Z3322⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),Z2439,Z3824⟩⟩,⟨⟨⟨Z147,Z4044,Z147,Z147⟩,(R u85 Z1107 85),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z477,Z4153,Z477,Z477⟩,(R (R Z1311 u28 28) u154 154),(R u120 Z2054 120),(R u121 Z2943 121)⟩,⟨(R Z697 u142 142),(R u126 Z1545 126),Z2344,Z3496⟩,⟨Z929,Z1751,Z2488,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3960,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z988 u91 91),Z1787,Z2594⟩,⟨⟨Z247,Z4085,Z247,Z247⟩,(R u85 Z1166 85),(R u101 Z1933 101),(R Z2830 u56 56)⟩,⟨Z505,(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R Z2140 u44 44) u170 170),(R u121 Z3143 121)⟩,⟨(R u15 Z786 15),(R (R Z1600 u79 79) u91 91),Z2382,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1026,Z1818,Z2647⟩,⟨⟨Z363,Z4107,Z363,Z363⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u120 Z2895 120)⟩,⟨(R u76 Z597 76),(R u85 Z1488 85),Z2207,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,Z2409,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),Z1860,Z2683⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),Z2029,(R u57 Z2926 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R u126 Z1530 126),(R u101 Z2313 101),Z3328⟩,⟨Z902,Z1712,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4066,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R (R Z2774 u56 56) u62 62)⟩,⟨(R Z481 u12 12),Z1322,Z2064,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z709,(R u27 Z1554 27),Z2356,Z3519⟩,⟨Z934,Z1755,Z2537,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,Z1797,Z2613⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u120 Z2840 120)⟩,⟨(R u27 Z528 27),(R u76 Z1437 76),(R (R Z2164 u108 108) u122 122),(R u126 Z3204 126)⟩,⟨Z793,(R (R Z1627 u28 28) u160 160),Z2387,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,Z1824,(R u60 Z2655 60)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,Z1219,(R u101 Z1988 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u76 Z612 76),Z1500,(R Z2219 u108 108),(R Z3260 u128 128)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1656 u128 128),Z2416,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R Z1868 u108 108),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),(R u120 Z2045 120),(R u121 Z2935 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1537,(R u101 Z2322 101),Z3378⟩,⟨Z908,Z1727,Z2465,Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4070,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1131 21),(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨(R u76 Z489 76),Z1331,(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨Z720,(R u27 Z1560 27),(R u126 Z2365 126),Z3525⟩,⟨(R u27 Z944 27),Z1761,(R Z2562 u178 178),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,Z1801,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,(R u101 Z1941 101),Z2850⟩,⟨(R u27 Z532 27),(R u21 Z1452 21),(R (R Z2169 u108 108) u122 122),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R u76 Z816 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2391 15),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1842 u44 44) u164 164),(R u60 Z2662 60)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,Z1225,(R u101 Z1998 101),(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R u76 Z616 76) u108 108),Z1511,(R u37 Z2278 37),Z3317⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R Z2432 u79 79),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u37 Z1874 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z465,Z4143,Z465,Z465⟩,Z1293,(R u120 Z2049 120),(R u121 Z2939 121)⟩,⟨Z684,(R u126 Z1541 126),Z2333,Z3449⟩,⟨Z923,Z1734,(R (R Z2484 u108 108) u128 128),Z3903⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4074,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1141 21),Z1905,(R u126 Z2796 126)⟩,⟨(R u76 Z497 76),(R Z1339 u122 122),(R u121 Z2100 121),Z3105⟩,⟨(R u15 Z731 15),(R u27 (R u15 Z1565 15) 27),(R u126 Z2369 126),Z3601⟩,⟨(R u27 Z956 27),Z1770,(R Z2567 u178 178),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3954,(R u1 Z7 1),(R u1 Z7 1)⟩,Z981,Z1775,(R Z2591 u122 122)⟩,⟨⟨Z186,Z4082,Z186,Z186⟩,(R u85 Z1156 85),(R u37 Z1911 37),Z2824⟩,⟨Z502,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2124,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u15 Z780 15),(R u27 (R u15 Z1572 15) 27),(R u126 Z2374 126),Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,Z1813,Z2644⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4104,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R Z1205 u56 56),(R u37 Z1961 37),(R u120 Z2889 120)⟩,⟨(R u76 Z593 76),(R u85 Z1481 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z822 76),Z1640,(R u15 Z2400 15),Z3694⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),Z1854,Z2677⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2016,(R u57 Z2923 57)⟩,⟨(R Z643 u5 5),(R Z1525 u62 62),(R u101 Z2304 101),Z3323⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),Z2450,Z3825⟩⟩,⟨⟨⟨Z151,Z4045,Z151,Z151⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,(R (R Z1312 u28 28) u154 154),(R u120 Z2056 120),(R u121 Z2944 121)⟩,⟨Z698,(R u126 Z1546 126),Z2347,Z3500⟩,⟨Z930,Z1752,(R u57 Z2490 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1788,Z2600⟩,⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R u120 Z2837 120)⟩,⟨Z510,Z1431,(R (R Z2141 u44 44) u170 170),(R u121 Z3144 121)⟩,⟨(R u15 Z787 15),(R (R Z1605 u79 79) u91 91),Z2383,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1027,Z1819,(R u60 Z2649 60)⟩,⟨⟨Z372,Z4108,Z372,Z372⟩,Z1216,(R u101 Z1985 101),(R u120 Z2897 120)⟩,⟨(R u76 Z602 76),(R u85 Z1490 85),Z2214,Z3257⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,Z2411,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1865 u108 108),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2034 u56 56),(R u57 Z2927 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1532,(R u101 Z2316 101),Z3351⟩,⟨Z903,Z1723,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3870⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4067,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1128,(R u101 Z1892 101),(R (R Z2777 u56 56) u62 62)⟩,⟨(R Z483 u12 12),Z1325,(R u57 Z2067 57),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z713,Z1557,(R u126 Z2358 126),Z3521⟩,⟨Z936,Z1756,Z2541,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,Z1798,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z1442 u91 91) u124 124),(R (R Z2166 u108 108) u122 122),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2388,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1039,(R (R Z1839 u44 44) u164 164),(R u60 Z2656 60)⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,(R u120 Z1221 120),(R u101 Z1995 101),(R u120 Z2908 120)⟩,⟨(R (R u76 Z613 76) u108 108),Z1501,(R Z2220 u108 108),(R Z3261 u128 128)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1657 u128 128),Z2420,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R Z1869 u108 108),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),Z2046,(R u121 Z2936 121)⟩,⟨Z671,Z1538,Z2325,Z3384⟩,⟨Z920,Z1728,Z2476,Z3899⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4071,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1132 21),(R u101 Z1898 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨Z491,(R Z1336 u122 122),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨Z722,(R u15 Z1561 15),Z2366,Z3545⟩,⟨(R u27 Z945 27),Z1762,(R Z2563 u178 178),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1011 u28 28) u148 148),Z1808,Z2626⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,Z1190,Z1957,Z2851⟩,⟨(R u76 Z542 76),(R u21 Z1456 21),Z2170,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨Z817,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2392 15),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R (R Z1843 u44 44) u164 164),Z2663⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,(R u120 Z1226 120),(R u101 Z1999 101),(R u57 Z2915 57)⟩,⟨(R (R u76 Z617 76) u108 108),Z1512,(R u37 Z2281 37),Z3318⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R Z2434 u79 79),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z466,Z4147,Z466,Z466⟩,Z1305,(R u120 Z2051 120),(R u121 Z2940 121)⟩,⟨Z687,(R u126 Z1542 126),Z2336,Z3488⟩,⟨Z924,Z1735,(R Z2485 u128 128),Z3904⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4078,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1142 21),(R u37 Z1906 37),(R u126 Z2797 126)⟩,⟨(R u76 Z498 76),(R Z1340 u122 122),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R u15 Z734 15),(R u27 Z1566 27),Z2370,Z3602⟩,⟨Z959,Z1771,Z2583,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z983 u91 91),Z1782,(R Z2592 u122 122)⟩,⟨⟨(R u76 Z187 76),Z4083,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1157 85),(R u37 Z1913 37),Z2826⟩,⟨Z503,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2135,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u15 Z781 15),Z1583,(R u126 Z2375 126),Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,Z1814,Z2645⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4105,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R u120 Z2891 120)⟩,⟨(R u76 Z594 76),(R u85 Z1482 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z827 u79 79),Z1643,(R u15 Z2401 15),Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),Z1856,(R u120 Z2679 120)⟩,⟨⟨(R Z429 u137 137),Z4127,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 (R u27 Z1239 27) 57),Z2020,(R u57 Z2924 57)⟩,⟨Z651,Z1527,(R u101 Z2310 101),Z3325⟩,⟨Z900,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨Z157,Z4049,Z157,Z157⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,(R (R Z1314 u28 28) u154 154),(R u120 Z2057 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z699,Z1547,(R Z2353 u62 62),Z3505⟩,⟨Z932,Z1753,Z2511,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,Z1791,Z2601⟩,⟨⟨Z284,Z4087,Z284,Z284⟩,(R u85 Z1168 85),(R u101 Z1935 101),(R u120 Z2838 120)⟩,⟨Z512,(R u76 Z1432 76),(R (R Z2143 u44 44) u170 170),(R u121 Z3150 121)⟩,⟨Z791,Z1606,Z2385,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1036,Z1821,Z2650⟩,⟨⟨Z384,Z4109,Z384,Z384⟩,(R u120 Z1217 120),(R u101 Z1986 101),(R u120 Z2901 120)⟩,⟨(R u76 Z603 76),(R u85 Z1493 85),(R Z2217 u108 108),(R Z3258 u128 128)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u128 128),Z2413,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R Z1866 u108 108),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2042,(R u57 Z2928 57)⟩,⟨(R (R Z668 u69 69) u79 79),(R u126 Z1533 126),(R u101 Z2317 101),Z3352⟩,⟨Z904,Z1724,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3871⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4068,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1129,(R u101 Z1894 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨(R u76 Z486 76),Z1326,(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨Z718,(R u27 Z1558 27),(R u126 Z2361 126),Z3522⟩,⟨(R u27 Z941 27),Z1758,Z2548,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z996,Z1799,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,Z1180,(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨(R u15 Z530 15),Z1447,(R (R Z2167 u108 108) u122 122),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨(R u76 Z814 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2389 15),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1040,(R (R Z1840 u44 44) u164 164),Z2657⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R u120 Z1223 120),(R u101 Z1996 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R (R u76 Z614 76) u108 108),Z1503,(R Z2221 u108 108),(R Z3262 u128 128)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1658 u128 128),Z2425,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1081 21),(R Z1870 u108 108),Z2700⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R Z1282 u91 91),(R u120 Z2047 120),(R u121 Z2937 121)⟩,⟨Z681,(R u126 Z1539 126),Z2329,Z3412⟩,⟨Z921,Z1729,(R (R Z2482 u108 108) u128 128),Z3900⟩⟩,⟨⟨⟨Z177,Z4072,Z177,Z177⟩,(R u21 Z1133 21),(R u101 Z1901 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨Z495,(R Z1337 u122 122),(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨Z723,Z1562,(R u126 Z2367 126),Z3546⟩,⟨Z946,Z1763,(R Z2565 u178 178),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1013 u28 28) u148 148),Z1809,Z2641⟩,⟨⟨(R Z323 u5 5),Z4101,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1193,Z1958,Z2858⟩,⟨(R u76 Z547 76),(R u21 Z1462 21),Z2188,Z3211⟩,⟨Z818,Z1633,(R u15 Z2395 15),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R u57 Z2916 57)⟩,⟨Z618,Z1514,(R u37 Z2284 37),Z3319⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),Z2435,Z3821⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,(R u85 Z1104 85),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,(R (R Z1309 u28 28) u154 154),Z2052,(R u121 Z2941 121)⟩,⟨Z690,Z1543,Z2340,Z3491⟩,⟨Z925,Z1749,(R (R Z2486 u108 108) u128 128),Z3905⟩⟩,⟨⟨⟨Z183,Z4079,Z183,Z183⟩,(R u21 Z1143 21),(R u37 Z1907 37),(R u126 Z2799 126)⟩,⟨(R u76 Z499 76),(R u27 Z1355 27),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R (R u15 Z747 15) u143 143),(R u15 Z1569 15),(R u126 Z2371 126),Z3604⟩,⟨Z968,Z1772,Z2586,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
