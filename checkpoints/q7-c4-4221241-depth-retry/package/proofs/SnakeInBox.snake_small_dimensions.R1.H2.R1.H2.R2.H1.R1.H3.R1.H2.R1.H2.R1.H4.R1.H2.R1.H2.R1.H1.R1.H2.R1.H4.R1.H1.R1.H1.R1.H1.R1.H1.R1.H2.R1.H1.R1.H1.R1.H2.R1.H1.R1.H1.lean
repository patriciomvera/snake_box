import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2739497 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 8707709976289488437388) (lf 139103322218653) (lf 3309867)) (node (lf 113810124972175) (lf 828762948696850582) (lf 128108608413863) (lf 3359079)) (node (lf 1253401) (lf 1468216364308684806) (lf 958515) (lf 123155906297886)) (node (lf 2214797329) (lf 16040714383) (lf 141304358887615) (lf 2214797329))) (node (node (lf 11074084997) (lf 7583703087) (lf 15101321423) (lf 3277117)) (node (lf 10403094675) (lf 1548349) (lf 7584194605) (lf 3482023)) (node (lf 828750302635262088) (lf 12101460473106039078920) (lf 1024117) (lf 2064508)) (node (lf 368677) (lf 132505178595473) (lf 17248952545) (lf 368677))) (node (node (lf 11208417415) (lf 3959873587) (lf 53332689952801) (lf 3342663)) (node (lf 99516339658901) (lf 139100906021021) (lf 69826572574767) (lf 3383707)) (node (lf 51131384569877) (lf 1679437) (lf 8523833403) (lf 51131384569877)) (node (lf 56628540137479) (lf 14161600663) (lf 3547567) (lf 56628540137479))) (node (node (lf 110510650499205) (lf 846777897163571364) (lf 843875) (lf 3244381)) (node (lf 100615582834835) (lf 860289795624386718) (lf 62129856946225) (lf 100065759117336)) (node (lf 122606218076311) (lf 8707854109071898083468) (lf 141304224768221) (lf 122606218076311)) (node (lf 1433773) (lf 16846119067) (lf 3522841) (lf 1433773)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 1135028616763637916) (lf 3424565)) (node (lf 927837191354310790) (lf 12416639129) (lf 1071984270166999206) (lf 3539303)) (node (lf 10330573011789929414664) (lf 15503794375) (lf 1007715) (lf 139648580960286)) (node (lf 88521357631641) (lf 53331750395977) (lf 1153061709118423230) (lf 88521357631641))) (node (node (lf 11074183301) (lf 401425) (lf 123710025097375) (lf 3440961)) (node (lf 15944596496403) (lf 68723570860085) (lf 8389500973) (lf 3252619)) (node (lf 10404368998033204142098) (lf 1044949476249747652) (lf 8523800631) (lf 138553498501216)) (node (lf 3557138469) (lf 132506252353741) (lf 3195139) (lf 3557138469))) (node (node (lf 1140924423) (lf 12148170899) (lf 12986944728738600452128) (lf 3457353)) (node (lf 810733704834072708) (lf 139100905906333) (lf 13503584176538181550126) (lf 3539327)) (node (lf 103914386186381) (lf 5436448781) (lf 16980598971) (lf 103914386186381)) (node (lf 127005338427527) (lf 14899789974) (lf 3457297) (lf 127005338427527))) (node (node (lf 900799099506311300) (lf 846777897163456660) (lf 1603345246266867780) (lf 3375457)) (node (lf 10671562903) (lf 21475328032) (lf 1657386792661942320) (lf 126454038577176)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 1153060609606779068) (lf 8191210140627843072142)) (node (lf 1417261) (lf 53332555816989) (lf 3490077) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 69825498701903) (lf 3359031)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 16175145191) (lf 3211631)) (node (lf 101715094462613) (lf 13893165191) (lf 111830139851395718072385586) (lf 123157516910646)) (node (lf 123705863954585) (lf 62127843385361) (lf 141304359002353) (lf 123705863954585))) (node (node (lf 4764803079) (lf 132503030849681) (lf 17114587343) (lf 3547567)) (node (lf 29138736029701) (lf 4094009373) (lf 132507057627309) (lf 3375485)) (node (lf 120407194837147) (lf 1044949476249731208) (lf 2097336) (lf 138554572243056)) (node (lf 12080947332) (lf 123709085524113) (lf 3260675) (lf 12080947332))) (node (node (lf 40133852209157) (lf 11363464594523139899412) (lf 141302345490593) (lf 3195211)) (node (lf 17044108140551) (lf 1135011022027194524) (lf 140203907735727) (lf 100065222246416)) (node (lf 8117414157133615939724) (lf 7315496973) (lf 2072701) (lf 8117414157133615939724)) (node (lf 3288653861) (lf 6376104027) (lf 3211543) (lf 3288653861))) (node (node (lf 9887797121271134789636) (lf 1396146124410372118) (lf 1603345246266621988) (lf 3514795)) (node (lf 100615985488019) (lf 1613893) (lf 141303419363537) (lf 100066027552796)) (node (lf 2214846489) (lf 7449862223) (lf 14093884496544902529118) (lf 2214846489)) (node (lf 7315365933) (lf 12839492374438441861148) (lf 3408169) (lf 7315365933)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 69825364353055) (lf 3506487)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 131957033582792) (lf 3375473)) (node (lf 720660063086346376) (lf 40136939708425) (lf 1859795) (lf 123158724870216)) (node (lf 123705863938193) (lf 132505178595529) (lf 141304358904033) (lf 123705863938193))) (node (node (lf 10134560903) (lf 1466419) (lf 9371954918371161129118) (lf 3342661)) (node (lf 86321931657363) (lf 68723570810909) (lf 69826572574823) (lf 3473789)) (node (lf 981886983818403986) (lf 1695949) (lf 8523849851) (lf 981886983818403986)) (node (lf 3691307015) (lf 8855446076609906966672) (lf 3416479) (lf 3691307015))) (node (node (lf 84122371432583) (lf 93091568025196665124454420) (lf 9445746397716005126304) (lf 3342667)) (node (lf 30238650327047) (lf 105015642808479) (lf 1080995317645164718) (lf 131951059927056)) (node (lf 10551960966121102950414) (lf 14027432077) (lf 14020088513050675216444) (lf 10551960966121102950414)) (node (lf 162730271342600) (lf 16846135515) (lf 3408153) (lf 162730271342600))) (node (node (lf 112710479093893) (lf 1396180759362191382) (lf 13208400242012121219110) (lf 3424613)) (node (lf 10671546503) (lf 112713432342661) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 2214830105) (lf 16040730831) (lf 1720444884563640414) (lf 2214830105)) (node (lf 11611185293) (lf 123709890977949) (lf 3522857) (lf 11611185293))))) (node (node (node (node (lf 1106053) (lf 1433647) (lf 139103053652125) (lf 3326251)) (node (lf 113811198713999) (lf 855784546461073558) (lf 127008828350631) (lf 3408231)) (node (lf 18143619768341) (lf 1468229558850871302) (lf 1007735) (lf 126454441230366)) (node (lf 53328528744465) (lf 1712209) (lf 141304358756543) (lf 53328528744465))) (node (node (lf 13221568645) (lf 7583703087) (lf 17114603743) (lf 3350935)) (node (lf 10403111059) (lf 4094124085) (lf 68727060930637) (lf 3539313)) (node (lf 32437673631771) (lf 128106595147973) (lf 8389566517) (lf 2080894)) (node (lf 3557072901) (lf 123709085556937) (lf 1157564759124345056) (lf 3557072901))) (node (node (lf 13355901063) (lf 3691405331) (lf 53332555800609) (lf 3375433)) (node (lf 99516071190661) (lf 103915996946589) (lf 69826438291535) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 5436448837) (lf 8255135803) (lf 85837127663781805736280084)) (node (lf 10847144912193109417990) (lf 14899888326) (lf 3383707) (lf 10847144912193109417990))) (node (node (lf 110511187370117) (lf 846777897163571348) (lf 1884387) (lf 3277149)) (node (lf 10268893331) (lf 1144019321196232862) (lf 62129856716849) (lf 109961363914776)) (node (lf 7010483411371519295630) (lf 1695823) (lf 141304224768189) (lf 7010483411371519295630)) (node (lf 1532077) (lf 9224371956933029675162) (lf 3244315) (lf 1532077)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 1826911) (lf 3473717)) (node (lf 1187857) (lf 12416622745) (lf 1044962122311188646) (lf 3178861)) (node (lf 10330573015638421454856) (lf 13490512007) (lf 1007667) (lf 100067638165556)) (node (lf 88521357631633) (lf 62128917192781) (lf 1153061708313116862) (lf 88521357631633))) (node (node (lf 13221666949) (lf 925745) (lf 140202833862815) (lf 3473729)) (node (lf 29138736029715) (lf 4094074925) (lf 13429788193594314162220) (lf 3449251)) (node (lf 10404369013426501148690) (lf 936859236700815496) (lf 7986798647) (lf 131956831289446)) (node (lf 3557072901) (lf 123709085556881) (lf 3219847) (lf 3557072901))) (node (node (lf 1677795335) (lf 12282388627) (lf 12986944728738332016672) (lf 3490121)) (node (lf 1237015) (lf 851282596235411612) (lf 140203907735783) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 6241755205) (lf 17114816731) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 122059885166742) (lf 3490065) (lf 127005875298439))) (node (node (lf 900803497552822404) (lf 1499191) (lf 1603345246266867748) (lf 3408225)) (node (lf 100615582834823) (lf 175925887369248) (lf 1657386792527724592) (lf 131951596797976)) (node (lf 8191210140077751713934) (lf 5436465167) (lf 1139548160517701820) (lf 8191210140077751713934)) (node (lf 4094042157) (lf 68725987057741) (lf 3522847) (lf 4094042157)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 53332689936415) (lf 3408183)) (node (lf 7674566190327676371080) (lf 8254873627) (lf 132506789404873) (lf 3285391)) (node (lf 101715631349911) (lf 15503777927) (lf 2056419) (lf 131953610063926)) (node (lf 123705863954577) (lf 62128917192721) (lf 141304359002337) (lf 123705863954577))) (node (node (lf 2617434119) (lf 132503030833297) (lf 14966972575) (lf 3178821)) (node (lf 29139004465157) (lf 8389107757) (lf 139104127393965) (lf 3391869)) (node (lf 120409073885339) (lf 745549) (lf 1900728) (lf 139654083887216)) (node (lf 1368103) (lf 132505178546321) (lf 3293443) (lf 1368103))) (node (node (lf 1677860873) (lf 11363716799950764785700) (lf 1153045214564942032) (lf 3244363)) (node (lf 30238650343447) (lf 105015911309471) (lf 140203773452495) (lf 109960827043856)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 68726792364093) (lf 8117414157133615890572)) (node (lf 3288653833) (lf 6241869851) (lf 3277079) (lf 3288653833))) (node (node (lf 86321394720901) (lf 1396180759362289702) (lf 1892455) (lf 3539297)) (node (lf 10671546515) (lf 5167980613) (lf 8892402629997261095088) (lf 109961632350236)) (node (lf 53328528793625) (lf 6375989263) (lf 1720444884832141422) (lf 53328528793625)) (node (lf 11879686309) (lf 12839492372788972978204) (lf 3424553) (lf 11879686309)))) (node (node (node (lf 78582687194285503361908741) (lf 16040452239) (lf 15101321435) (lf 3522871)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 1941613) (lf 3408241)) (node (lf 828750302635278484) (lf 48933166948361) (lf 1859763) (lf 1835104)) (node (lf 123705863905425) (lf 114912858284177) (lf 17249050865) (lf 123705863905425))) (node (node (lf 11208302727) (lf 3691421747) (lf 1843297) (lf 3211591)) (node (lf 99516071190675) (lf 95509714816837451367415836) (lf 62129856897103) (lf 3506557)) (node (lf 981886983952621714) (lf 1794253) (lf 8389615707) (lf 981886983952621714)) (node (lf 6912663591) (lf 6107586579) (lf 3449251) (lf 6912663591))) (node (node (lf 110510650499207) (lf 11363716799950764670996) (lf 1153045214564843680) (lf 3293521)) (node (lf 10256524826167014998022) (lf 140200551833775) (lf 1144046262788145326) (lf 85772107743256)) (node (lf 88521357615255) (lf 13758931085) (lf 14020088513050138345532) (lf 88521357615255)) (node (lf 162730942447624) (lf 14832853147) (lf 3424537) (lf 162730942447624))) (node (node (lf 9961593105864873598982) (lf 105015777091735) (lf 13208400238163494748198) (lf 3457381)) (node (lf 12282224791) (lf 13691822212) (lf 974965) (lf 138548935098396)) (node (lf 53328528777241) (lf 14966972615) (lf 141304358985951) (lf 53328528777241)) (node (lf 15906218149) (lf 139103053766813) (lf 3195179) (lf 15906218149))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 1135030266232520908) (lf 3375413)) (node (lf 113810124955783) (lf 101717107974297) (lf 131407143297191) (lf 3424615)) (node (lf 10330320810210796666888) (lf 13893181639) (lf 974947) (lf 131951999451166)) (node (lf 6509830169) (lf 53331750412361) (lf 1153061709118554334) (lf 6509830169))) (node (node (lf 11074117765) (lf 401453) (lf 15101321375) (lf 3375425)) (node (lf 7748434236364146507923) (lf 4094124061) (lf 68727060930605) (lf 3391859)) (node (lf 50029859676187) (lf 128107132035271) (lf 958517) (lf 126458870415456)) (node (lf 434213) (lf 132505178579145) (lf 3162371) (lf 434213))) (node (node (lf 13356032135) (lf 12282405043) (lf 106389051217826615441096736) (lf 3408201)) (node (lf 99516339626117) (lf 139100905971885) (lf 69826438291503) (lf 3441023)) (node (lf 85837127663781805736230924) (lf 6241787981) (lf 17114833147) (lf 85837127663781805736230924)) (node (lf 100617059360903) (lf 14899888278) (lf 3293453) (lf 100617059360903))) (node (node (lf 110511187435657) (lf 828761849185206420) (lf 6644342821) (lf 3293533)) (node (lf 87421443301511) (lf 175925887369248) (lf 1657386792662171696) (lf 1245208)) (node (lf 8191075032088930599054) (lf 5436465223) (lf 1153060609606910172) (lf 8191075032088930599054)) (node (lf 1532079) (lf 1810525) (lf 3277083) (lf 1532079)))) (node (node (node (lf 872488965) (lf 12819243183) (lf 69825498701915) (lf 3506485)) (node (lf 82209907429036952849072136) (lf 101717040857240) (lf 1071984270166769830) (lf 3309933)) (node (lf 10330573015638421438472) (lf 127007083520135) (lf 811059) (lf 1474612)) (node (lf 123705863954589) (lf 62128917192777) (lf 1148555359906676926) (lf 123705863954589))) (node (node (lf 7231862348606289805445) (lf 7583703057) (lf 17114587355) (lf 3506497)) (node (lf 15944596496389) (lf 4094074909) (lf 139104396091597) (lf 3187075)) (node (lf 87421711769747) (lf 1044945627757707400) (lf 17248886969) (lf 138553901154406)) (node (lf 99517413499013) (lf 132505178579089) (lf 3227907) (lf 99517413499013))) (node (node (lf 40133852209159) (lf 1482805) (lf 12986944727638820388896) (lf 3539273)) (node (lf 17044108140563) (lf 1135011022429913244) (lf 132507192058031) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 7315497029) (lf 17114816699) (lf 8117288054694580748428)) (node (lf 100067236438150) (lf 53332287234073) (lf 3178773) (lf 100067236438150))) (node (node (lf 900803498022609030) (lf 30239992635415) (lf 1603340847549022244) (lf 3440993)) (node (lf 10268893319) (lf 21475229728) (lf 132507192107241) (lf 139648178307096)) (node (lf 1318945) (lf 6375989319) (lf 1153060608667254972) (lf 1318945)) (node (lf 7315267629) (lf 53332555702301) (lf 3211559) (lf 7315267629)))) (node (node (node (lf 1409392645) (lf 16040452263) (lf 69825498701855) (lf 3424567)) (node (lf 7674638247921714299016) (lf 11585104750433446281242) (lf 15638257865) (lf 3309935)) (node (lf 101715094462601) (lf 1035941177416278150) (lf 2056403) (lf 138550679928886)) (node (lf 88521223381137) (lf 101553901283135817486237712) (lf 17249067249) (lf 88521223381137))) (node (node (lf 4764917767) (lf 97318457409680) (lf 17114587295) (lf 3227973)) (node (lf 10182728842672787832836) (lf 8389107741) (lf 131957301805228) (lf 3416479)) (node (lf 120407194820755) (lf 745551) (lf 17181769912) (lf 120407194820755)) (node (lf 3691372583) (lf 132506252353681) (lf 3326211) (lf 3691372583))) (node (node (lf 4899086345) (lf 11363716799950764785684) (lf 1013431976714698912) (lf 3260747)) (node (lf 30238247673863) (lf 140200551866551) (lf 140203773452463) (lf 1179664)) (node (lf 1302559) (lf 14832771277) (lf 14020088513050675347548) (lf 1302559)) (node (lf 3288637449) (lf 8255135771) (lf 3326231) (lf 3288637449))) (node (node (lf 95118293082253) (lf 1396180759362289686) (lf 61029808136231) (lf 3375461)) (node (lf 12282159251) (lf 4899512325) (lf 9445818464107209818288) (lf 1277980)) (node (lf 2214846481) (lf 14027448519) (lf 1720444884832141406) (lf 2214846481)) (node (lf 12685025453) (lf 12839492374438441746460) (lf 3457321) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 1450033) (lf 140202833862875) (lf 3359035)) (node (lf 1543675923) (lf 16845856923) (lf 8389533805) (lf 3441009)) (node (lf 828746454143238280) (lf 12101460469257547055112) (lf 1728691) (lf 1884262)) (node (lf 725166411895472272) (lf 132506252353743) (lf 17249050849) (lf 725166411895472272))) (node (node (lf 13355786375) (lf 3959857203) (lf 53332690051153) (lf 3227975)) (node (lf 99516339626131) (lf 103916399665309) (lf 62129856897071) (lf 3539325)) (node (lf 1286173) (lf 1794255) (lf 8389615675) (lf 1286173)) (node (lf 6912532487) (lf 1794259) (lf 3457285) (lf 6912532487))) (node (node (lf 110511187370119) (lf 103916265447603) (lf 1153045214430625952) (lf 3211609)) (node (lf 10256632915856606773254) (lf 140200551833759) (lf 1144045712428351662) (lf 86871619387416)) (node (lf 105014166282391) (lf 15906611405) (lf 14020088509751603462204) (lf 105014166282391)) (node (lf 162730942431240) (lf 14967070931) (lf 3473689) (lf 162730942431240))) (node (node (lf 113809185431687) (lf 855785096552530086) (lf 13208400242012120989734) (lf 3506533)) (node (lf 12282159239) (lf 1630279) (lf 1007733) (lf 139648446742556)) (node (lf 2214830097) (lf 16040714439) (lf 141304358985919) (lf 2214830097)) (node (lf 12684992653) (lf 139103322218701) (lf 3244331) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 7449485359) (lf 1008927827197264028) (lf 3391797)) (node (lf 927837190414786694) (lf 12416639157) (lf 1071984270166999238) (lf 3457383)) (node (lf 10330573015638421454868) (lf 127007486189767) (lf 974899) (lf 138549069316126)) (node (lf 6509830161) (lf 62128917192783) (lf 1153061709118554302) (lf 6509830161))) (node (node (lf 13221601413) (lf 7583703085) (lf 140202833862863) (lf 3408193)) (node (lf 1220629) (lf 8389107771) (lf 8389501005) (lf 3539315)) (node (lf 32437539397651) (lf 128106595147913) (lf 8523800679) (lf 131956428636256)) (node (lf 303109) (lf 114912724066449) (lf 3187075) (lf 303109))) (node (node (lf 1122313) (lf 12550840499) (lf 12986944728738600517664) (lf 3424585)) (node (lf 702645114753925252) (lf 139100905971869) (lf 13503521126143398363182) (lf 3506559)) (node (lf 103914654638235) (lf 7315529805) (lf 16980599003) (lf 103914654638235)) (node (lf 127005875364007) (lf 14094483606) (lf 3211535) (lf 127005875364007))) (node (node (lf 684626317392527492) (lf 846776247694688404) (lf 7315431461) (lf 3318163)) (node (lf 100615985504407) (lf 21475328048) (lf 13577312605488510795824) (lf 123155503644696)) (node (lf 8191210140627843104918) (lf 6376005711) (lf 1153060609606910140) (lf 8191210140627843104918)) (node (lf 12483674284) (lf 68725987057755) (lf 3326235) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 16040468655) (lf 53332690034719) (lf 3522869)) (node (lf 82209907429036952849055752) (lf 1531963) (lf 1071983720075411622) (lf 3342701)) (node (lf 88520954929301) (lf 15503843527) (lf 679987) (lf 1490998)) (node (lf 88521357598865) (lf 53331750363153) (lf 17249067261) (lf 88521357598865))) (node (node (lf 1105927) (lf 7583703057) (lf 14967070879) (lf 3522881)) (node (lf 29139004497941) (lf 8389107765) (lf 139104396091565) (lf 3219847)) (node (lf 102815008792731) (lf 1044949476249747592) (lf 2097384) (lf 139653412798566)) (node (lf 11544076420) (lf 132506252353737) (lf 3252619) (lf 11544076420))) (node (node (lf 1677795333) (lf 33538661720085) (lf 141302345490641) (lf 3162443)) (node (lf 30238247673875) (lf 1135011022429847708) (lf 140203907735759) (lf 86871082516496)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 1144052860663316666) (lf 8117414157133615939732)) (node (lf 126455515504774) (lf 189122443157576) (lf 3277077) (lf 126455515504774))) (node (node (lf 900803498022609028) (lf 65424633159703) (lf 1603345245595533348) (lf 3490145)) (node (lf 12282175639) (lf 175925887369248) (lf 132507192074417) (lf 86871887822876)) (node (lf 2214846493) (lf 7449731143) (lf 2089087) (lf 2214846493)) (node (lf 7315234853) (lf 68725987057693) (lf 3375401) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 12819226767) (lf 69825364451359) (lf 3473719)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 16175145161) (lf 3342703)) (node (lf 6789122479188201341064) (lf 1646665) (lf 2056371) (lf 1638472)) (node (lf 123705863938201) (lf 123709085573321) (lf 17249067233) (lf 123705863938201))) (node (node (lf 4765048839) (lf 131953275027628) (lf 140202699514015) (lf 3293509)) (node (lf 10182836931262867980292) (lf 68723570810925) (lf 1957999) (lf 3441021)) (node (lf 837756402579759250) (lf 181425459019852) (lf 2056315) (lf 837756402579759250)) (node (lf 6912598055) (lf 8855378520966094717072) (lf 3350935) (lf 6912598055))) (node (node (lf 4899151881) (lf 11363716796102272647188) (lf 1153045214564941984) (lf 3293515)) (node (lf 30238650327059) (lf 140200551866527) (lf 131407143362735) (lf 123154966773776)) (node (lf 10551960966121102983190) (lf 15906513101) (lf 14020088513050675347516) (lf 10551960966121102983190)) (node (lf 162730942447652) (lf 14967087323) (lf 3375385) (lf 162730942447652))) (node (node (lf 112710479126669) (lf 11437512780695877238806) (lf 13208400242012121219142) (lf 3391845)) (node (lf 100615985488007) (lf 1459208065542299652) (lf 9445818464106941382832) (lf 123155772080156)) (node (lf 6509830175) (lf 14966989007) (lf 1720444884832075870) (lf 6509830175)) (node (lf 12684992677) (lf 139103322218715) (lf 3506473) (lf 12684992677)))) (node (node (node (lf 10000343173) (lf 401455) (lf 123710025195679) (lf 3391803)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 7584194637) (lf 3457393)) (node (lf 828750302635278472) (lf 12101460473106039095304) (lf 137454121795762) (lf 1966192)) (node (lf 1351717) (lf 123709085573265) (lf 141304224686305) (lf 1351717))) (node (node (lf 11208351879) (lf 3557187603) (lf 53332690051105) (lf 3293511)) (node (lf 86321931657349) (lf 139100906021045) (lf 69826572574799) (lf 3359103)) (node (lf 33537050976269) (lf 14631420108) (lf 8523833435) (lf 33537050976269)) (node (lf 56628540203047) (lf 1728659) (lf 3514795) (lf 56628540203047))) (node (node (lf 84122371432581) (lf 103916265447589) (lf 1859683) (lf 3178845)) (node (lf 87421443301523) (lf 140200551768223) (lf 1974385) (lf 98966247473176)) (node (lf 122608365609119) (lf 14832738445) (lf 141304224768237) (lf 122608365609119)) (node (lf 163831125229612) (lf 14967070875) (lf 3490073) (lf 163831125229612))) (node (node (lf 96217938927759) (lf 855785096552530070) (lf 131407277777095) (lf 3539301)) (node (lf 6715326495144419672198) (lf 56629748359175) (lf 958563) (lf 1294366)) (node (lf 6509830173) (lf 16040845519) (lf 141304358887647) (lf 6509830173)) (node (lf 15906349229) (lf 123709890863261) (lf 3260715) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd62ed86ab0cd9 0x91413f4737888e 0x1cee29c85748e73 0x1ad433b473d8a52) (w 0xf0a39fc69b0cef 0x1b0430847418862 0x1cf23a2c5d70e87 0x1ad43594747882a)) (q (w 0x12c02780008e93 0x21e10d80868e97 0x16123a6c4b90ae5 0xa6409d474f8a2a) (w 0x9d23a8c14d02a6 0x15923a9c5750a16 0x3a41e247558a8a 0x1d6636086be8eaf))) (q (q (w 0x1d6e21083050791 0x1d523aec0af04a9 0x1ad431347558b1e 0x1d8635786508ebf) (w 0x19a23b1c5450ad1 0x1d9622586bf0d82 0x18223b3c58f0a5d 0x1d0c30246098d56)) (q (w 0x1dae16e827e8ed3 0x18b4337c6710cdd 0xbac3b7c44b0edb 0x1dce3af86068ee3) (w 0x4aa3bac25105ca 0xf1a095c3d50526 0x10941e242938612 0x1dde2a2856687ab)))) (q (q (q (w 0x10d43bcc30b0791 0x1df636086248ef7 0x96a3bfc7430c49 0xb9428086290c12) (w 0x125c29a42e58eea 0x1e060c481648eeb 0x9423c1c61104e5 0x1a62128c25b0a02)) (q (w 0x13a4340825b8d82 0x1e163bf82ec8d33 0x195a2dfc5bf0bd1 0x77c19b86010cce) (w 0x1e1e12482628bd3 0x180a3c4c30b0011 0x11ba301c1df0b6e 0x10d43ab478b8a1a))) (q (q (w 0x1e36060870c8eaf 0xd4c197478f8dea 0x16dc2ea4791865a 0x1e4e0f981e68bab) (w 0x15b23cac6b50c0d 0x1e662018797895a 0x98a3cdc30b078d 0xb540f3479d858e)) (q (w 0x1df63be86be8f3f 0x126c2b647a185da 0x1e9621283c88f47 0x19d43d3c6c10d01) (w 0x1eae29f85748f53 0x11ea3d6c51d0501 0x151c1f147af8f52 0x1ece1fe84528f63))))) (q (q (q (q (w 0x1afa300c60103bd 0x1ed62b9825b84b6 0x1ede293877d0e99 0x1e720a2c3ef0289) (w 0x1dfc174479d848a 0x182630486b68f73 0xfbc15c855904aa 0xb923ddc523015e)) (q (w 0x1562172c1a50456 0xc2438b47bd87de 0x47a3e0c3cd0f7f 0x69412947c380ca) (w 0xbb431385b90c0e 0x1f1e38f822b0f8b 0x1f1a3e4c7430d61 0x1d1c38687230b2a))) (q (q (w 0xba431285c30d7e 0xabc29186ff02ee 0x14542c647c78e1a 0x15623e5c4350eae) (w 0x189435882e90886 0x14a413986110d82 0x1f1c3e587230a72 0x1c843868523055e)) (q (w 0x9ca221c6e50516 0x14e429485590f92 0x1f26145870c8f8f 0x110c11d87cd8dca) (w 0x6cc13581cd0422 0xa1c3704443808a 0xa2c38547cf8dbe 0x1c3a385c7cf0512)))) (q (q (q (w 0x110c3e7c6e50512 0x1f460d281d68887 0x9cc30885c30bde 0x1c8c38f85290456) (w 0x1c3438787d38476 0x163c0d982890516 0x14cc22186e50b36 0x2fc05c80088887)) (q (w 0x12143e084428fab 0x1ee413944438902 0x1d7c35947c18a52 0x14ba3ebc2e90ebf) (w 0x17c2221c4810886 0x75c3ecc6070d6a 0x1f6e0d2822b04a6 0x1f762f986ab0c51))) (q (q (w 0x1f7e115849d09d5 0x1a423f0c1770db9 0x1d8626383370ec2 0xbb23f1c19f03ad) (w 0x1aac32347e582ee 0xc7c336c66d0c8f 0x15142c247e78896 0x1b1435586148fd3)) (q (w 0x1fb62ba82730fd7 0x16b23f7c0550d95 0x42fe87f18d52 0x1fd616281e68fe7) (w 0x1a743fbc6ab0be5 0xafe15f87f48ff3 0xcdc00087f10ca5 0x29414e854e8fe3)))))) (q (q (q (q (q (w 0x94a14ec2490a3e 0x1424235454f8476 0x1fee12282648feb 0xf8e09883fb07c5) (w 0x24a3fec23b04e5 0x14a43fe47ff80ee 0xb0416481e69003 0x20160d2846e9007)) (q (w 0x79a2dac5b70b69 0x99413182d303ee 0x222dbc2450e72 0x20260628807817a) (w 0x16ec36284c70ae5 0x1fb413984110c2a 0x2f43c346158a52 0x1b7c38587388f0f))) (q (q (w 0x93414646df8dc2 0x14a420a87ec8e17 0x1204297480b8a72 0x111c3b682e8901b) (w 0x203e10881cc8edb 0xba2408c7d70ab1 0x205612a88138ee6 0xbb240bc38d0899)) (q (w 0x82c0e648198456 0x20762a681e69037 0xbbc40fc75f0aad 0x192a410c2af0a46) (w 0xc7c2fb864b8ce2 0x8ac1c681db1047 0xabc29187c4904b 0x17862e085e08f8b)))) (q (q (q (w 0x2411c82303b1 0x1e0a413c5af0b5a 0x1cdc08647838b86 0x209602b88248e6f) (w 0xc72414c12f02cd 0x180c34b482b80ae 0x13ca34bc2b3054e 0x11342aa83830936)) (q (w 0x16a2358c6690d62 0x131c00086910d5e 0x15d42b980d50822 0x14ca416c52904f2) (w 0x914130482f8902 0x17e62e085f89063 0xc7a30dc5c10c35 0x17043074833871a))) (q (q (w 0x183e3f981de8b83 0x11323f9c2870ff5 0x17f40ef47fb8cda 0x20d628582728bfb) (w 0x79a329c653066d 0x157215ec2c3057a 0xa1c29948378ebe 0x20ee31382ec9073)) (q (w 0xbb234fc6a10d3d 0x76c2f985bb0c52 0x20fe02b810a907b 0x1762420c2fd1049) (w 0x434421c6070d6a 0x211e11587d0908b 0x98a424c6770be1 0x7dc131484b8052))))) (q (q (q (q (w 0x213e2948272909b 0x214613085630a3d 0x1e16294878504e5 0x1774324c6a10c91) (w 0x15d242ac10d10a7 0x1afc13988578a16 0x19a42e188598c22 0x216e29481850896)) (q (w 0x21761c683930da5 0x20ca42fc2871061 0x113242ac05710aa 0x1ce2430c10d0e6a) (w 0xab41724863850e 0x14a4069827890cb 0x21a62cd852e90cf 0xa7242cc52910b1))) (q (q (w 0x241df81350142 0x844416816b0016 0x142c2b782030426 0x9e406582730486) (w 0x2005c1b30a52 0x201a050c5a70b4a 0xaf442f82630052 0x17d209ac245050e)) (q (w 0xa762ee816b8d42 0x42a09ac1c70269 0x1d2c00085a581aa 0xcfa2d3c5af0b5a) (w 0x1aac2ed45ad8262 0x161a2edc6290b5f 0x141c13845f58a8a 0x694411427184f2)))) (q (q (q (w 0x1d2e41287be84f3 0x110c0d987bf85fa 0x1b94406859b0e3e 0x5060a08446900f) (w 0x42a271c4e30895 0x120441c48238bb6 0x1f042808810905b 0x14e4416870f10d7)) (q (w 0x209438f85950e46 0x6cc17e83090e2e 0x1b940c2880d0886 0x201c39082b507de) (w 0x20b629c886a904b 0x21642b98411098d 0x140435885c30d7e 0x17ec2d586910c2a))) (q (q (w 0x20b415982a703be 0x165439185390a52 0x6cc23987bf0e3e 0x203422184850902) (w 0x1b940c288070e42 0x102c00586fe8b57 0x184435f885910ce 0x1dc2d6400b8366)) (q (w 0x1b540c58153029e 0x29c15082290dfe 0x43417482ed01a6 0x170c2eb86250216) (w 0xc3c38b80570016 0x137c2ca87230612 0x2034221848308e6 0xf943728185100e))))))) (q (q (q (q (q (q (w 0x734101820b0b56 0x209437a81350e1e 0x1d2c38f400b808a 0x110c0d982fd0016) (w 0x2c4086400b8dca 0x120e4208716826b 0xbf4279838304f1 0x6940ec42798e2e)) (q (w 0x1acc2dc85f109e7 0x148c0d9849b0aae 0x1c8c29c82af00ae 0x17cc27945ab8b2a) (w 0x87417786290b76 0x61415785ab04f2 0x6cc02b84830e3e 0x1b9422184850902))) (q (q (w 0x1c84406800b0e1a 0x2e1848717100e 0x156213cc7b90ff9 0x181c35982550a16) (w 0x214c08544438b72 0x16ae11980968907 0x2a2dcc05709e5 0x16ee24085330f92)) (q (w 0x20ba2e1c2890a65 0x1fb22f9c00b0512 0x185611d86078a52 0x1844358c6c10bdd) (w 0x6cc3e987ce8c23 0x14bc2c7859b0202 0x16ec00584810a66 0x204c12946b38e42)))) (q (q (q (w 0x1d2e24e85548d7f 0x17cc0d986150e1d 0x1f022f9c6b30a72 0x844157816902da) (w 0x1f3c0e6823b0426 0x102c37f85330512 0x120402281b30be6 0x17ce359800b0202)) (q (w 0x17cc00580e90dfd 0x1c3c11d880a8be7 0x6cc2f985330512 0x1c8c359800b0902) (w 0x185611482ee8be7 0x1f123dcc7cf0a65 0x1f2c37f81770456 0x1ee4135880f0476))) (q (q (w 0x165408080450e3e 0x2c24284810be6 0xa2c299400b8d66 0x16ea2f9c70d090b) (w 0x7dc167400b8016 0xb340f182d08b77 0x1204005852e859b 0xbb43bf82708017)) (q (w 0x1ace24d84e485a3 0x1c6a3dcc5f903ad 0x203439187bf8b2e 0x5e417747c58016) (w 0x39c13f47cb856a 0x143423547d38512 0x432403c2570fdb 0x202e02b81db053a))))) (q (q (q (q (w 0x1392406c05703b5 0x12e42b847b58f6a 0x48c09285e8901f 0x96e12d84e8824b) (w 0xb8a409c6ab0d89 0x79a412c1e103c6 0xa5c167482f89aa 0x210601480c51062)) (q (w 0x217a429c4210785 0xf0a425c2451096 0xf1a42cc3bd0836 0x1b4a435c0f5077e) (w 0x982369c05700a6 0x21b60f18247035e 0x21be02180450501 0x17a2438c40908a5))) (q (q (w 0x14ca262c4c3098a 0x1aac34e4873892a 0x73a34ec68509ca 0x14743d6827f0422) (w 0x1a7634e847890eb 0x47a43bc0e90791 0x1cfc27248798076 0x21ee28484768e7f)) (q (w 0x19f233cc6ab0cf1 0x204c342467d8ce2 0x1a1e35086868d0b 0x116a355c42508b5) (w 0x1172409c39d0842 0xfe422b487d87fe 0x1ac4340487f8836 0x1ac624b871e8d03)))) (q (q (q (w 0x3ac0e748818e2e 0x220e13e827f0416 0x19ea442c49d0aad 0x7c08d467b8d42) (w 0x124429a401f823e 0x16ea443c5a10a6b 0x16ee1328263052e 0x9f2444c0c104d1)) (q (w 0xbf423d41c7838e 0x4be097829e9117 0x1c72446c2f108dd 0x1e4a447c71f0972) (w 0xd5c22e4793841a 0x16d62da800086af 0xa02448c4230791 0x1fc0b448938396))) (q (q (w 0x225e14b82e2912b 0xa023cfc2db0f3d 0x84612287390422 0x12e4175877d0af1) (w 0x226e23084789133 0x225e39c8211112d 0xf12426c84d04c9 0x8ac44c489d8846)) (q (w 0x227e25c84e49133 0x228611582290db1 0x13aa317c6310c5d 0x16dc44b48a38722) (w 0x229612282630422 0x177a453c5390ab1 0xfc048467d8cfa 0x165c29848a98076)))))) (q (q (q (q (q (w 0x1c00180c69157 0x22be020827c915b 0x1274175c83705d5 0x17ae31885ea906f) (w 0x162c2c484d11039 0x914073876a8c63 0x79c16b85888ed7 0x7e40d748b1903a)) (q (w 0xe040434025804a 0x7e6142876a810f 0x1dea3b5c5a10ee9 0xa1c425477581f2) (w 0x212e293874c8ef7 0x2012459c5290ae9 0x148441b48058a4a 0x22662938898906f))) (q (q (w 0x22dbc2110b6d 0x16a400045b38b66 0x62d880008b53 0x77a00dc5bd0035) (w 0x17fc0ef45b18bf6 0x16f630e829483bf 0xcda14ac61f0529 0x194419b45fb8c9e)) (q (w 0x187632a83368bff 0xcda30fc657066d 0x1a9428843378cb2 0x144635385108c9f) (w 0xa522dec6c10b79 0x1ad432742958d6a 0x172635085c88c9f 0x172a00dc6a10035)))) (q (q (q (w 0x19c42ef45cb8ce2 0x17ee35685fa8bbf 0x16c22d4c6af0b51 0x1abc2ff45b18d5e) (w 0x18d635486348bff 0x231ec6a90c79 0x1a4c0ef40018d26 0x1876349861c83bf)) (q (w 0x18da2e2c6670b89 0x199c31f46378cce 0x1946333865a8c7f 0x16ca32ac6670cc9) (w 0x199c30f45b38cce 0x179e31185e68c3f 0x201a311c5250fb5 0x1e2c1294657834a))) (q (q (w 0xabc37d4659834a 0x840d7465b855a 0x1962332c265109a 0x196629287950cee) (w 0x170433c87ed04a5 0x12742ab86bd0d6e 0x2212333c523034a 0x109c19f46718a42)) (q (w 0x7fc2b44693883a 0x1e7c13f46a1896a 0x8bc24e88a284ff 0x1a8635085648d4b) (w 0x11a2353c39d08a5 0x1fe427546a985e2 0x182c33d846a8d5b 0x149433382530a12))))) (q (q (q (q (w 0x199c285849d034a 0x1abe45482808ccf 0x205a35ac7dd03ad 0x242360c185079a) (w 0x98237dc20d042e 0x21b412380298052 0x69c31982f684c3 0xe1c23584690bf6)) (q (w 0x142429d83eb071a 0x1a7c338855d09d6 0x189c31586770e92 0x8ac24e852105de) (w 0x1e2e31782ec8c67 0xc823edc38d0641 0x61431947ed8ff6 0x6dc0de860e8ff3))) (q (q (w 0x201e2a285888ff7 0x11e240bc0cf104d 0x21b623084b90376 0xcda442c40d0f55) (w 0x15aa451c3870716 0x99c25a88b58a2e 0x54c012807500ee 0x22e628a83c6916f)) (q (w 0x111a45dc1bb1135 0x91c097440f881e 0x1fc606787f0825f 0x9cc0d382410c1d) (w 0x8ac177460f83b2 0x10bc1de83e2917b 0x3cc05243e38a8e 0x2f40968249077e)))) (q (q (q (w 0x37400085d2814b 0x13c02585b48ba7 0x9040678274917f 0x6e40da86030b6a) (w 0x7740ed81a70342 0x33c12182749183 0x90c45f88c08487 0x23062068446917f)) (q (w 0x76c13684650c9d 0x12d2136c10b03ba 0x77c310446586ba 0x42e741df8576) (w 0x5c05b80d50577 0x43408581dd0486 0x173e2fc85e10c36 0xf0a1f4c3e91181))) (q (q (w 0x6ec23d4621886a 0x22fa460c4610c9f 0x1d4a461c61b0bf2 0xf0c1e3840b0196) (w 0x14a443648c58a52 0xd761ae856890db 0x16ca463c3050e81 0x1a6443648c98152)) (q (w 0x149c23b46998972 0x13aa465c4610972 0xc84466c1dd08ce 0x26a467c057071a) (w 0x205a04dc07300c2 0x3e43bc481781aa 0x1b242f581568ef3 0x23463ac875282af)))))))) (q (q (q (q (q (q (q (w 0x19a633986690c36 0x1c84469c5390ce1 0x1e6e07c879a91ab 0x156246bc4330791) (w 0xcc0ec48d98a7a 0x17e42f0804b0216 0x17ec34584aa91b7 0x64238468b83da)) (q (w 0x237e0f684aa91bb 0x238617b85b50c71 0x16443f448e38032 0x42c0e9827691cb) (w 0x4320e9c5e10c36 0x143423d48e78032 0x236615388d891d3 0x11ea05bc2bb016d))) (q (q (w 0x81444d42bb806a 0xdc423b4207840e 0x15c17b48eb86da 0x16d405b8639021a) (w 0x239e02788e6816f 0x434085809d0b69 0xaea0eac1d5034e 0x69c46e42bb8066)) (q (w 0xd2c1a7847091bb 0x198c05483f291db 0x23be329861d104e 0x143447387f103a5) (w 0x23b4345846b08e2 0x1a3a0e9c5e111b6 0x11a2345c8df0c06 0xa84174468f869e)))) (q (q (q (w 0x112c1b485708fe3 0xa9c17445718822 0x169602585a491b7 0x77246fc01703b1) (w 0xc0a473c1a7009e 0xa740ee463f8c7e 0x15c2478c10d11db 0x3ec14145718a12)) (q (w 0x23d62a0857291e7 0x1dda47bc4cf0fd1 0x194a162c2c5095e 0x1cd408548f98c7a) (w 0x87c11286008e6b 0x112c336832091f7 0x15dc29384c68cdb 0x23f631287590aea))) (q (q (w 0x236646c875f11b5 0x20f247fc62f05d1 0x33c0944901836a 0x16f42d7810b01a6) (w 0x90417486250c52 0x230a481c2a70a7a 0x179c326890311f6 0x10f430f83370642)) (q (w 0xfac1f785290822 0x6a21ec05707ce 0xd240d3804f11ba 0x169422688270686) (w 0x178433c866f0486 0x1adc35c86bb0c36 0x17a425385550d7a 0x148410f82250bfa))))) (q (q (q (q (w 0x22fc25383368037 0x1d0c3a487f70aaa 0xbb431286270c52 0x14e4208840d0036) (w 0x6e29088d90a52 0xd0e18580fd078d 0xfcc15288fd05d1 0x17a4348865f0a82)) (q (w 0x23ba1a4c5ff0bf6 0x43447381db0066 0x18a42d787f70216 0xba22f3c05705da) (w 0x169a2fdc5af0c52 0x186c2f086530486 0x1fb433982f505e6 0xd222d3c057089a))) (q (q (w 0x15da1a4c225043e 0x1df42bbc5790a06 0x16cc47d457985da 0x197e34285768bff) (w 0x2342348c5291176 0xbb431286b98e86 0x1fb629588ba8d77 0xc8245fc68103b5)) (q (w 0x762468c5dd0c92 0x11840dd846f1092 0x10441e685a69093 0x15d22d3c529081a) (w 0x6ec0ec48d98eb2 0x175c3a1827091bb 0xdbc23d48ef8216 0x6ec29584611176)))) (q (q (q (w 0x240e069827091fb 0x1692482c2fd0791 0x1fac3a349078bc2 0x15c38b474790ce) (w 0x24262cd853090cf 0x22c23ebc7d7114d 0xb1440387e90432 0x1d163a28242858b)) (q (w 0x236c17682430bfd 0x1cec364862f0c36 0x19f408645ff8a52 0x1dec31487f08cfb) (w 0x3d408580090b5e 0xb8a3f8c0cb01fa 0x844452889704c2 0xb8e3f8826190c6))) (q (q (w 0x217a3f8c2870a61 0x764174819f0542 0x17742d7816b0c52 0x6cc2db80a7021a) (w 0x3ec12282870502 0xa1c2ca85308b6f 0x225c14382e2912f 0xb8e433870f0b6e)) (q (w 0x132c2c285130911 0x1d4a2dbc4910b2a 0x16dc3918529082a 0x9c40d981bb0e3a) (w 0x42c2eb87430eb2 0x144c243475381a6 0x16dc265800b0b0a 0x1a22265c5950922)))))) (q (q (q (q (q (w 0x226c13985138c36 0x161428f84b70472 0x169405b45b78a56 0x17dc3a185df0486) (w 0xb7c31848978bde 0x242e16182bd05bf 0x225c0ec819f04ce 0x2042486c24d027a)) (q (w 0x183a408c3ef056a 0x175c01787430486 0x87c112810d0012 0x24340ed80a7018a) (w 0x93417a82f3112e 0x222c1e5402f8dea 0x242eb80f90f4e 0x99c05380c5021a))) (q (q (w 0xbc424819f1216 0x14dc40886f5014a 0x1c8429085b70a2e 0x6ec2958461058a) (w 0x169410f860e805f 0x17842fc82ed0486 0x1a240f4862f0c36 0x12dc268889b1162)) (q (w 0x14ac0dd802f0e9e 0x1654265871d08c6 0xba2017c7530dfe 0x103430f42c5903e) (w 0x241c36444cb8822 0x132c2dbc5750bfe 0x119c16282a711f6 0xbcc44b81db03b2)))) (q (q (q (w 0x14e4408852905ea 0x10f400d41db8a42 0x169431f831c8037 0x17842e7864711f6) (w 0x1b2436283850482 0x6c2ba885b0c0e 0x14e4408852903b6 0x1fac121443d8a42)) (q (w 0xcdc26385b50ae6 0x132c208840d0d2a 0x14a417a82f30bfe 0x154c22345d78a72) (w 0x19dc33782e908e2 0x1b0c36381a70c5e 0x6c2ba85ff0d92 0x10f40da81b90bae))) (q (q (w 0x10f629c85210a52 0x212400d81a70b6d 0x14e421e81bb03b6 0x76200dc5290a42) (w 0x17e446185a503aa 0x87c48041d58bc2 0x1044206865283b7 0x17e447d826c887b)) (q (w 0x140428782410bc2 0x221430386c90d86 0x216c1c286530a7e 0xbcc40b85b3087a) (w 0x354067852905ea 0x894307426d91de 0x19342e7861b0bf2 0xe242d3832107da))))) (q (q (q (q (w 0x35406781db0a52 0x1f02287c26d11de 0x11b428084ab03e2 0xc7418184611092) (w 0x7540d3864d0cfe 0xcdc346863d102e 0x103428784cb087a 0x23bc06a85290822)) (q (w 0x68430741d584da 0x186c2fc867708de 0x1b2436185010a1a 0xc7629485750c0e) (w 0x1f043c281eb0bd1 0xc7428585410a7e 0x75442d83850712 0x23bc06780d504da))) (q (q (w 0x1d1408541d583b6 0x2da136c817104e 0xba4121810d0282 0x18bc30d85e10cde) (w 0x1f9a05bc6c90d8e 0x15dc329836f070a 0x9b421e80b7110a 0x2de29482f505e6)) (q (w 0x230c3ac88f511f5 0xc0c415864d0c86 0xcdc34a863d098e 0x104429484cb087a) (w 0x13fc2364141881a 0x173c33b81d103a6 0xfb41a7864d0c8a 0x5041c485a70642)))) (q (q (q (w 0x76c2948411081a 0x7540dc80b70376 0x17a41f481de8283 0x79c363828f0cde) (w 0x12bc25b84cd0aee 0x7ac10e84f909ee 0x179a0e9c2e905da 0x19bc44284470692)) (q (w 0x74c312862d0eb2 0x19b41c183850712 0x1c7424880b70282 0x76c0ea81bb0372) (w 0x14a400d87210b36 0x93438b802f0e46 0xbe171886709be 0x15ca05bc7830bdd))) (q (q (w 0x10d437f41418a52 0x6c0ea41d38e46 0x23bc06981d30e2e 0x14ba0eac4df049a) (w 0x77e2ca81db8922 0x204210ec7230e3a 0x21a4390426d8a72 0x1c5c38e801b0922)) (q (w 0x7540dd821d049a 0x1d6439d401b89be 0xb8c433801a83ab 0xb1c3cc401b805e) (w 0x22fc23d402f8b36 0x876230852b0376 0x6c147c3cd0e2d 0xb8e2c787768037))))))) (q (q (q (q (q (q (w 0x233a14ec29d0215 0x18ac3fb86470d3e 0x1c7c11582ed0c52 0x6e147801b0e2e) (w 0x6a18ec313078d 0xc1419f401b830a 0xfa6295864e8693 0x1fe2136c52104d9)) (q (w 0x940a543ed856a 0x1654391426784ce 0xe54328860088db 0x90425384a906d6) (w 0x9d40ac85550892 0x186c2f587490cde 0x6d436486c30d8e 0x148429c87470e7a))) (q (q (w 0x56629480d3082a 0xca422f85530d51 0x19dc184848b05d2 0x1b24361871d0c5e) (w 0x1cf40ac81b30376 0x105418b85210e8e 0x1b520acc4df0e42 0x11b438781590766)) (q (w 0x1bfc29682870b36 0x1a5c26441598036 0x6ec0da8633070e 0x1a7c13884eb09ca) (w 0xbb4312862b0e86 0x1c7c1b5c22b093a 0x1c3c390838781a6 0x1aea1cac56f0b1e)))) (q (q (q (w 0x34c20a871f0456 0x1126391870f0a52 0x1bfc1438159072a 0x18943a1827482b3) (w 0x12ae29486b888db 0xfb638a83ed0e25 0xcc2263c5290cd1 0x10141d3c3a705f2)) (q (w 0x1cc0a581530262 0x2940048061018a 0x18cc37882a10316 0x1c5438986d107da) (w 0x165438f43ed8876 0x6ec25d869c880b 0x1c7419b84610a56 0x132624e83eb07ce))) (q (q (w 0x1336065856f06d5 0x11ec27bc78b0d11 0x1cb4230852b0376 0xf0c17e8309099a) (w 0x13361158435078a 0x228c264853b0aa9 0xc2447384eb0b6a 0xf243a487f70d3e)) (q (w 0x35431386290c56 0xdac17680cb019e 0x1274290822b0ade 0x13e621a87210993) (w 0xbae15984a505d5 0xfb4202858f09f1 0x1dd42c782870a5a 0xfb600d81590b2a))))) (q (q (q (q (w 0xf22202c75f05dd 0x10cc1e144f98612 0xe6c19744ff860a 0x22dc201833f060a) (w 0x142e1638061018a 0x143e3c882fb0659 0x222a9c2870e1d 0x16961e3855581e6)) (q (w 0x169e1d98061065d 0x122c24382150399 0x242d386d48b6f 0x8c415e814a8b4f) (w 0xcfc0c5809b0262 0xac01383b30dea 0xecc030833105f2 0x169c18280090daa))) (q (q (w 0x26e05286f4804f 0x9e21d85a3004e 0x1b540c583e30a15 0x10bc1e141318dea) (w 0xe9a198c519067e 0x4c400443a780c2 0x14b4013859b0136 0xcfc02d8790804f)) (q (w 0xf241de84330daa 0x26e18580f90f36 0x1c8a098c3bf0b49 0x9b62cd872104da) (w 0x1a62098c1310011 0x1c8c38f871d0456 0xe6c19885b70767 0x1841d3832f0706)))) (q (q (q (w 0x12e434841318262 0xcc6391871f0e3a 0x13dc436450b8816 0x1c7c27bc71d0456) (w 0x1b5409883090e46 0x154c04d802704da 0xa1c00d815907da 0x1e441dc40278a5a)) (q (w 0xddc197409b865e 0x19c287409b8136 0xcbc01183288263 0xef421c83990047) (w 0x1407f83c70792 0x87438e41598262 0xbf418480530452 0xfb617d832884db))) (q (q (w 0xef421c83390732 0x143c01c83c70792 0x165413681590006 0x566045843b0202) (w 0x1bfa136c3950dfd 0x56413683958892 0x14b4143801b0aa6 0x18941764159804e)) (q (w 0x32c39184ab0893 0x16961e183c70816 0x169e38e81bb1079 0x16942e7c3bd067d) (w 0x8c1cc83a50452 0x169604581010262 0x175e02982290b4d 0x143c28c803b0916)))))) (q (q (q (q (q (w 0x16962d280030f36 0x16542d283090bad 0x1c84264871e8b4b 0x2312264c4350b1e) (w 0x146431287430eb2 0x1c8c1d985b705da 0x40409880230706 0x102c24583308263)) (q (w 0x143c1e485190076 0x4c400180f90f36 0x169a045c2290116 0x8a4264808b0612) (w 0x14c0ac85530b4a 0x6c143852d004e 0x22e20a8578804f 0x1cb4098c1bb05a1))) (q (q (w 0xcc6115871e82b3 0x2431982a10ef5 0x218a1d9c0fd0e42 0x1c7a264c3c90b06) (w 0x21ac2c784970766 0x9c00d84c90a66 0x1fcc3fb87e28767 0xb3c17780c50c52)) (q (w 0x240f0877b0542 0x9f407a81b3039e 0x15ec2a6857d078a 0xb3e2c782450a3e) (w 0xb3a264c3c110e9 0xc2c26484630662 0x14cc24a84970766 0x22167c01b004e)))) (q (q (q (w 0xcc628f85630ef6 0x1c7439184151131 0x1dec150871f0dfe 0x125c24a886b0012) (w 0xece13080fd0a66 0xecc07a83c10661 0x1254231826101fa 0x125c21d85a3048a)) (q (w 0xb1c06343318a66 0x15aa1d9c7f31062 0x7ec19f80c70806 0xecc0d781f7109a) (w 0xf2428a83bd0866 0x11400380030686 0x3ec1088281039e 0x91416785a30662))) (q (q (w 0x125424b843b0202 0x7de00d80270a66 0x9c299849704d9 0x98a0fdc1f70036) (w 0x18cc39040298052 0x2401482a10e3e 0x1332136c51d077e 0x125c38f870f0b1e)) (q (w 0x9c29981f703f6 0x14cc24b826d0036 0x7ec3ba858f004e 0x8e401441fb8036) (w 0x186c174884f0542 0x1ac429942398c5e 0xcfa136c01b004e 0x94191832506c2))))) (q (q (q (q (w 0xf1c2b085470abe 0x924079851f10a2 0x168c27f879b0012 0x142c1e442cf8876) (w 0xefc004830b01f2 0x1a22167c463059e 0x1c8c0dd886d0472 0x125438782cf0e3a)) (q (w 0x125c0fb81fb072a 0x9b400d80270a66 0x1c1c0698158804f 0x7de069813082b3) (w 0x1fa40fdc21909b1 0xd741714239900e 0x9c2a9853084db 0x5641c386fe859f))) (q (q (w 0x13340acc22b0ade 0x14bc24a84970e3e 0xc8e167801b004e 0xf24192c0cb04e1) (w 0x136434483050c36 0x162425b82191176 0xe1c38284350e9e 0x1cac398852b0376)) (q (w 0x564198c5150ade 0x6ec1b5872c82b3 0xf243a180cb04e2 0x136417683050c4a) (w 0x10d43a785890432 0x15bc198822b02b2 0x125424b83230a2a 0xb3c00d80270a5e)))) (q (q (q (w 0x10b4136833e82b3 0x147c11c825d0647 0x125424b8531118e 0x14ba12ec5450a5e) (w 0xd7600d83318d62 0x125438e81f70dfd 0xb3c1ae822b0a5e 0xb8a0fbc0270036)) (q (w 0x18ac163869f0d66 0xce417686a1080e 0x10d43f48239096e 0x10ec1ae822b03ee) (w 0x9741de8545092e 0x14bc24a846302b2 0xbb20acc01b004e 0x9c20fbc5390f6e))) (q (q (w 0xcc212ec47b0a26 0x1c8a198c01b004e 0x564167833109ee 0x6c013852f092a) (w 0xc2c07e83c88037 0x5661df8008804f 0x6a167c2fb0655 0x1fc04b401b830a)) (q (w 0x168c298430b8462 0x16542974331892e 0xbcc253846886bb 0x23ac225436b8a42) (w 0xde01b8300870f 0x16cc40b81c104ed 0x11da0e0c6010bfa 0xe1c1b2c36906ca))))))))) (q (q (q (q (q (q (q (q (w 0x26400e809686d3 0xe1e209844a803b 0x7021cac42d0785 0x1f1424441c18a56) (w 0x155a1d9c56f090e 0xdf418a43c1855e 0x112a231c47f0827 0x116a0c1c183071e)) (q (w 0x129e214847f872e 0x1ed2264c59d0a61 0x482266c49d0a72 0x159227bc0630186) (w 0x118c2c2450b8b3e 0x147e02f812088c7 0x153607787ad078d 0xf1c1e2837b0629))) (q (q (w 0x39408f437b877e 0x15da02cc059031e 0xe409045538972 0x2c244455f8236) (w 0x82c048400b890e 0x22bc431448980fe 0x149c4074561848a 0xca618483288ac7)) (q (w 0x9822bdc6850ae5 0x21bc07e83c9084a 0x1184235457d848a 0x169e1d7845a8b4b) (w 0x114a2ebc2af0ccd 0xed422c43af875e 0x17ae03c87508bcf 0x17fe26784270b15)))) (q (q (q (w 0x162a307c3090659 0xfb221bc4cf086e 0x1ee433f43ed8046 0x100421284568c67) (w 0xa2c298463f831a 0x19161cf845a8c87 0x98a326c5c10cfd 0x125c1ae464f8516)) (q (w 0x19a624a852e8ca3 0xbb2346c46d05d1 0x6ec3fe46918452 0xc2424a87908d2b) (w 0x9e615782788d2f 0x19fa34cc5970a5d 0x1684297469d8c5e 0xf0c02183c48d53))) (q (q (w 0xc4618883c88087 0x121c0e4837f09b5 0xddc2e746b18916 0xcbc3c883c70792) (w 0x1ac2359c03b0082 0x10444883c90d52 0x1622358c3130916 0x111a35cc58503f6)) (q (w 0x145402146bb82e6 0xd5e1ab856c8d87 0x114a362c17105d1 0x3b418846c78846) (w 0x1b4620d87b08623 0xf0a38ac3bd0085 0x13a2396c48f0a32 0x1acc24547318456))))) (q (q (q (q (w 0x1ace24a83090b6e 0xcba3a2c7650aed 0xddc1954747860e 0xcae07683c900ba) (w 0x47a3a8c3bd0789 0x1d96075875380ba 0x15323bac58f0a61 0x10e22a6c03b007a)) (q (w 0x199408e47778676 0x1e2e21388f68f07 0xba23c8c2dd0505 0xb5c09747b1855e) (w 0x2ec0618008825f 0xf14189815885af 0x1dc0a641598792 0x10fc30347b587fe))) (q (q (w 0x10fe29c87c10f8e 0xcda303c20f09b5 0x1b3a3dbc34f07a2 0x1f823dcc18702ee) (w 0x13ec13a47c5830a 0xef436845018a02 0xa6c09c46d187ee 0xa6e1d1833e8273)) (q (w 0x1e7c2fa47c7872e 0x1f8e14b81e68fc3 0x7fe2b4856503fe 0x155c00b85b50f6d) (w 0x1596129855904aa 0x5921cac3bd0729 0xae43de41398272 0x3bc1e441658a72)))) (q (q (q (w 0x86c1c084d88f6f 0x1c61a880708f7b 0x1eda1a8c5fb020d 0x167429745fb8846) (w 0x197e32f84788f6f 0x1e8a1c7c38f0899 0xa2426447a38542 0x1fe61bb845c8fcf)) (q (w 0x14d2407c34507e5 0x186c3fe45358b2a 0x1aae1da86aa903f 0xd5a415c4af0ad9) (w 0x1a142b1435787fa 0x158614385608ac7 0xdea342c1990f69 0x1514136437b800e))) (q (q (w 0x60e1e6818284db 0x20420b2c52302c9 0x5dc04547b582fe 0x195e29286568117) (w 0x982175c22705d5 0xc0374261850e 0x163c136406d80da 0x9b6143857c80df)) (q (w 0xae196802b0a1d 0x2012196c5270cbd 0x2b4464450f88c2 0x1b4c3f786e2815b) (w 0x6ec295881e8afb 0x81c05b81d68cbf 0x16ca05bc1bb0a56 0x9dc00c82bb013a)))))) (q (q (q (q (q (w 0x19dc3a1825708de 0x14942f885ef0f2a 0x69429584610476 0xd3417b42078376) (w 0x11bc23580130632 0x81c0ec865f0cfe 0x11ec29286010c6e 0x2dc230852b0376)) (q (w 0x1442009c1a50476 0xbda05bc5430776 0x81e1a686530c6a 0x4c10380b711c1) (w 0x11ac18c834d03da 0x149432f867f08de 0x76401881d711fa 0x118429581bb08f6))) (q (q (w 0x2de0d582568063 0x12e0de804b03b1 0x179a0d5c5930fd1 0x193423742078b32) (w 0x9ca13bc52504ae 0x30c28f42918522 0x38c05d811a8633 0x14463fa86708777)) (q (w 0x10fa247c82f091d 0x10fe11d82af0a46 0x13a228fc7f908ad 0x195a104c2050412) (w 0x11b417345438cee 0x1f8a236c5290476 0x5340a7821703fa 0x36a0b3c1670f02)))) (q (q (q (w 0x36e13a82730066 0x179e02080450791 0x18d601c803d0791 0x1421280f302b1) (w 0x96e12d85768c6f 0x11ac1a684a10bd1 0xc2442c446f88de 0xc02d82ce8cbf)) (q (w 0x1af431782e680b7 0x1b8e1cf833e8da7 0xd1422347818756 0xe142f447e38896) (w 0x141e28388568fdf 0x1fd6390859b0e3d 0x1fe625f84c30e55 0x203c30ec61d0cc5))) (q (q (w 0x5dc0d286be8cc7 0x15d427e88058a0e 0x1054402480f882a 0x1b2227dc80f09f6) (w 0x13ee0bb84fb11fe 0xcb623084b90659 0x96a402c1a504ad 0xe34274480f871a)) (q (w 0x100c1fd833e9023 0x20be05786f4903f 0xf22424c2850421 0xb2a427c159062a) (w 0x16320f2c1e103ca 0x6940ee48518f3e 0x216e0dd890290af 0x13323a6c5390e99))))) (q (q (q (q (w 0x105c262486d8972 0x11f2262c5730e76 0x12942f4447d920a 0x21be2938694894b) (w 0x11aa445c5ef0e86 0x222c0eb46338c66 0x7743ec82529117 0x225e29281a50476)) (q (w 0x21e20e6c0410399 0x1f5408c48798082 0x1eb41e24899832a 0xa8c15586028f5b) (w 0x1dce3b982e68c07 0x222e0dd81a51115 0x22be11e823f0ff5 0xdbc18085b50c81))) (q (q (w 0x22de144853086df 0x9ca45dc18505d9 0x77245fc7a711d2 0x11418a48c380ae) (w 0x231e25e85e8918b 0x226a127c24f05dd 0x4a340c7d10d02 0xaa40d285a50f52)) (q (w 0x148c24e8667056e 0x1ea6115888a856f 0xf141e4804510e9 0x127c2f447d18f5a) (w 0x1b4c33848758942 0x21b6293886c8da7 0x23260d2852504a5 0x772467c6270f2a)))) (q (q (q (w 0xb9a470c2ef0fba 0x1d36293874d0efa 0x94a474c8cf05cd 0x8940ee48eb847a) (w 0xd2c22648ef8342 0x1132190c3890642 0x1a3e1c482f30d1e 0x17f62fe81b9104d)) (q (w 0x1ec247bc22b05cd 0x21ec42548fd830a 0x23fe0d9827090f7 0x94a480c50908f1) (w 0x170417387fd03a2 0x18020e8c62f0c36 0x13a230fc61f0342 0x201a1b3c37106ce))) (q (q (w 0x84c0e749058b26 0xb74483c169007e 0x1bba485c18d0f22 0x1e4637886fd0f22) (w 0x155a485c42b1215 0x8140e144a98952 0x7720e1c1d903ba 0x14f42ab41d980a6)) (q (w 0x6941568250840b 0x12a615984a8921b 0x243e06082850f39 0x122a488c2850501) (w 0x3c46f49138396 0x237e1228910801f 0x15d20e1c5ed0385 0x100437945ed8a82))))))) (q (q (q (q (q (q (w 0xaa447547198e32 0x23ae01f81ce8553 0x228c19b834d09d5 0x1bbc0fc86fc869b) (w 0x8ac27546f18de2 0x21409c81688dfb 0xaac300408581ca 0x60436640e58546)) (q (w 0x1d403b84b48273 0x1d8a03bc1530ad6 0x79a451c5931006 0x59a488c2d905a6) (w 0x202436d412d825a 0x65c0cd86cc82cf 0x37e06f812c8337 0x4b607880f70011))) (q (q (w 0x20a6488882903cd 0x245607381910235 0x31a48bc1970235 0x246604f800301d6) (w 0x4ba3b1c58f0ec5 0xe3a097c1e7103a 0xb1c444438f830e 0x30415e82689113)) (q (w 0x247631786a29237 0xcfa252c4a30949 0x24861fc891f87fe 0x11ba491c91d05d9) (w 0x2344085446f8a12 0xb7e16f88b091a3 0xcfa203c3d7080d 0x24961fb88b187fa)))) (q (q (q (w 0xbb23e9c2dd0fa5 0x8ec13a4927845e 0x228e20088a29253 0x19d42fc87a70061) (w 0x11840d2846b0cfe 0xdfc40346758476 0x20422c3c5450b0e 0x23b408448078d3e)) (q (w 0x9443d186568213 0x130425f846e8caf 0x1e8e2f685770aea 0x942476c0410915) (w 0x12bc0f3492b9086 0xb2426887e0925b 0x1df428344d19006 0x5a2283c7c105d2))) (q (q (w 0x1354401477d9222 0x1a6c27244d58fc2 0x135616484d48f83 0x16922fac4d90be9) (w 0x18443fe473f8e7e 0x21523f0c1b5108e 0x66404c4855830a 0x24c60cb845c925f)) (q (w 0xb2a2fac5870be9 0x88c07242cb852e 0x12ee25d88c68447 0x4ea463c17905c9) (w 0x1dcc12a43df87be 0x164c3c547738476 0x24a629489288f17 0x2da0f6c1ed0d15))))) (q (q (q (q (w 0x14ac34a40b78a4a 0x4be15e812e8d17 0x1d2a1e0c5230781 0x164426846958a42) (w 0x216003808489a3 0x1592018c1a50061 0xcf404245658a46 0x37e05c80de810b)) (q (w 0x19a233ac5250ce9 0xa2c439474b8b3a 0x15b42a4892c9267 0x1a2a496c8030ad2) (w 0x5ac01849358ed2 0x145c14149378f4e 0x244444a88289273 0x109e213847e9053))) (q (q (w 0x22560bf81850db5 0x116249dc05f0231 0x21d42344459831a 0x24fe2cd81da927b) (w 0x1e724a0c61b1251 0x24a23cec6db02ce 0xa8c0f649438196 0x1e5433b865683db)) (q (w 0x1e542a14657834a 0x151c35045438f82 0xba411182ec8d43 0x1f0620086f48447) (w 0xac615282b10c01 0x70a402c5251009 0x93c0ee41c38b52 0x1e662688798849f)))) (q (q (q (w 0x93e31785f9049d 0x28605085cd0169 0x1dc205ac1b50ff9 0x9422e6c38d0456) (w 0xcfa3b8c1dd0fb2 0xab41ab87c10a3e 0x8ec46447d98542 0x251e15088c8928b)) (q (w 0x238a009c7a70025 0xc2471c251047e 0x5ac34388050166 0x8ec30986170f2a) (w 0x12bc0fa84f48167 0x7840f182e083eb 0x1704007880483c3 0x19d42d2867f0bf2))) (q (q (w 0x6ec11d8525034a 0x12be495810c801f 0xc7a33ac2ad015e 0x144c3f6431f8906) (w 0x94632682508907 0x19360bc81a50ce9 0x15f6450857d03b9 0x79a33ac21f05d9)) (q (w 0x18741f942318462 0x232447186588c3b 0x13c09a4659834a 0x7f60fe81e691c7) (w 0xac21cdc39b0e8d 0xe9419f40ad815a 0x8b40ec42b18732 0xe66007872e83b3)))))) (q (q (q (q (q (w 0xe96156817f0d7d 0xe3411588cd0fb5 0x192634f864902d6 0x1d1e0bf81870d99) (w 0x5fc15688cf05dd 0x1e8e3d587a28fb7 0x15da3d5c4230785 0x121a3d6c7ad0816)) (q (w 0x6d42fe48cd892a 0x15cc27083c08bfb 0x18142e087590d7a 0x148c11d82550ee6) (w 0x1f6a1e0c5290a72 0x59439044e18456 0x164c11c47738e36 0xa640a38136919f))) (q (q (w 0x139a09bc15b0146 0x4dc2b44147923a 0xfdc22b85470ea2 0x247437e41378da2) (w 0x6040b886ce82b7 0x11fe210847e8533 0x1912273c375067d 0x106c09b46458842)) (q (w 0x156c27e855c8da3 0xf1c1ee84388ab7 0x12fc2bb43dd8792 0x3d400444398822) (w 0x23822aec0fd01eb 0x24ae0c282250566 0xf0a482c4231209 0x64c35549498a3a)))) (q (q (q (w 0x252e2d081da8d57 0x982369c5390da5 0x179c43c858302be 0xa04431853105ae) (w 0x986144824501de 0x984426879f1149 0x91414480ef10c6 0x160e46c862484c3)) (q (w 0x1c7c48488870ee5 0x17040b586bd108e 0x1f4c391890d0c16 0xa040d982610e1a) (w 0xab427d45e78512 0x1f4e2eb871e8ee7 0x1dd429a88d98e42 0x14d614482610e1a))) (q (q (w 0x1c8438f82b90ccd 0x1dcc38d87e7110e 0x179c37f85350e46 0xa040e587d50dea) (w 0x29c130870d0512 0x96430488d48397 0x96629285510572 0x12440b688650e3d)) (q (w 0x1c3414485c3003e 0x98409e80c904c2 0x3260e5824b014e 0x1f540e5851d0639) (w 0x1c82064c0c90dea 0x1c8c3ba81cb8bae 0x1c7c14482610e1a 0x19e4235424b8922))))) (q (q (q (q (w 0x19c412c86b70a1a 0x149429c849d0572 0x1f9c3b9871a84b3 0x69412582590e42) (w 0x98438684910e3e 0x1bd407386ff014e 0x14cc06480eb0faa 0x62437a40c98512)) (q (w 0x1f9417786ff055a 0x5b40ee816b0c56 0xa2408e811b008e 0x1c6c11581a50192) (w 0x1c342eb87210fce 0x3bc248871f04c2 0xabc27d40c98b86 0x8a402a88e081cf))) (q (q (w 0xa243fa85308497 0x168445b425989be 0x47c2a680088a6b 0x10140b2454d803e) (w 0x62436a86f50452 0x1bfc2a6816d031e 0x1c8c1bd82af09f6 0x14c42998595092e)) (q (w 0x1c6c12c870d0512 0x98406480ef0a6a 0x96620587d082cb 0x1c5c0b687c30da9) (w 0x96c40785790726 0x1c8c44782590456 0x1c843f387750e36 0x59438f80c90512)))) (q (q (q (w 0x1c7c130870d0bae 0x8ac3a640c982ca 0x32607780c882cb 0xcfa12cc1810c29) (w 0x10fa12dc431085a 0x24d42a742618376 0xabc1734393834a 0x6ae21181aa85cf)) (q (w 0xf2a21fc3ab08a9 0x162c28a84cf062a 0x248c40845358b12 0x23e4180454d8456) (w 0x11e401b84768a9f 0x181449b860a806f 0x152c35c44778476 0x8bc0c082ee8b87))) (q (q (w 0x182607d88288bcf 0x1a3230ac0e90f49 0x136a333c23b055e 0x121e2458487042a) (w 0x21621481910109 0x4da021c41b0085 0x107414d44298b26 0x165c22b851f08ba)) (q (w 0x156c3af88bc8537 0xfb2245c2b502f2 0x1132183c495060e 0x18ca28fc38907d6) (w 0x75a2adc1bb08c2 0x10bc3a846338456 0x148c15786be8cf3 0xb9e11582e68d6f)))))))) (q (q (q (q (q (q (q (w 0xdfe1be837f0791 0x42a3a6c05711b9 0x16da019c04d0066 0xa7427945b791da) (w 0xc3c429429d80ae 0x9de23082768ebf 0x1dce04f80a30295 0x37a1edc3db0275)) (q (w 0x5f417740df8312 0x69413b47a5856a 0x1f0e20d875084ef 0xe761ce85a108a5) (w 0x1eba3e8c3cd107d 0x1ebe230850f0376 0x23243d782f508ed 0x21a223bc52b0476))) (q (q (w 0x2bc40a47af892e 0x213a3eac23b02f2 0x5d4348480f884a 0xce41bc83068d23) (w 0x17aa183c8cd090e 0x46219dc33b07fe 0x86c0444487817e 0x149c2bd87ec8113)) (q (w 0x1a9448e86908af7 0xf243a183248bd7 0x116a192c2fd0bde 0x2474272469182ba) (w 0x14a441a857a9023 0x1fb4344861b0376 0x13940db88748af7 0x1d6434f889b11ea)))) (q (q (q (w 0x18ac20b84190f4e 0x5c417685790c4a 0xc2a20bc22b0a4e 0x3e42aa430b875a) (w 0xea419f43ad82b2 0x1fb60b882ec8aab 0x209a044c3810111 0x1d02026c051009a)) (q (w 0xde41ba83818e9e 0x1e9c3ac887a86eb 0x108c46747418972 0x1dde19c87769053) (w 0x1e617c807906c1 0x20d6267843111c9 0x1aea304c18b0c11 0x8643f446bb882a))) (q (q (w 0x7fe2a2858903fe 0xe1a3f4c19908a9 0xefc07f4387870a 0x3fe21183c31122) (w 0x20fe06680d1104d 0xcce1fa833307e1 0x244a1f8c2b50de9 0xeac49743f58626)) (q (w 0xb6062802c909f 0x1bba411c8231179 0x3f4449485382e2 0x213413f88a490d3) (w 0x165c3f8427f848a 0x81e0cc820690f7 0x111c22583e70fdd 0x106c22d44478fc6))))) (q (q (q (q (w 0x10a620e84288fc7 0x10a2f6c5290bd9 0x10c41ba4043877a 0x16002833a86eb) (w 0xc219dc4310701 0x149c3a040318476 0xef61e688548703 0x1962331c3450cc5)) (q (w 0x107c22c46598f2a 0x1e7c318441f87f2 0x14ec1e8855888b3 0x148c15c875c8c63) (w 0x1d7607680088e83 0x157c09080210011 0x115a3f7c19704d2 0x203a42ac4230b26))) (q (q (w 0x64400f811f007a 0x1e0201ec0e90c2a 0x100408fc45d10fe 0xe8c18a41918332) (w 0xce422986c30786 0x190c38646158a2a 0x1aa624b86a890ff 0x116a443c22b0fd9)) (q (w 0xd5422d489386ea 0x8ec40a435588ae 0x22de0c089269137 0x1ac635885190639) (w 0x17f2031c063090d 0x121e11588e711de 0x232612182750482 0x9c2466c4b90af5)))) (q (q (q (w 0xc2308c80d0c22 0x184c3ca88050162 0x233e30b868702d6 0x20f246ec7e101c9) (w 0x68c2da48e18452 0x1d4e07687528347 0x1cda472c2450501 0x1e9239bc3cd00ae)) (q (w 0x1254194422f845e 0x12f40db84788653 0x1a7634e88bc897b 0xa9e15382410d19) (w 0x21f2118c2330461 0x14b423147a5831a 0x14ac0dd825c88c7 0x1014254425d88c2))) (q (q (w 0xace29082b3044a 0x24ea202c0750b55 0xcf42e144a9817e 0x150412082948b57) (w 0x170e2cf87b2852b 0x2823d9c28504fd 0x1a3400b80d701b2 0x4fc00a807090fb)) (q (w 0x10b42d5401583e2 0x8ec467868a80e3 0x7c640b843c827f 0x2221ec42d0ea1) (w 0x13de27b83bb0ea6 0x8a3a8c42308b1 0x1c32249c4930612 0x106c1d74753905e)))))) (q (q (q (q (q (w 0x106e1f786f4875f 0x23b602b81711079 0xba20a3c14705dd 0x1b92177c67501ca) (w 0x167436848ef8192 0x8b435681d891eb 0x18943ac87a2845b 0xcea356c6270cee)) (q (w 0x117219dc4d3061e 0x45404d47a38756 0xc2428c83c3078e 0x14642db409b8d66) (w 0xc3c210875f0792 0x23e62eb870c8b6f 0x1bea489c8ef0e1d 0x18a43fb857d0332))) (q (q (w 0xa8415e81c711ee 0x98c332819f004a 0xa1c43982450fe6 0x944348808804b) (w 0x175c3868287048a 0x9648981010e1e 0x5ac31587cb0de9 0x67c13e81b303ae)) (q (w 0xa1c2a887f30b76 0x23920e3c22b048a 0x109407d83c90902 0x1c5c47686fe83af) (w 0x209442044818456 0x75c24081b304fa 0x71c12285511072 0x244c012828710e6)))) (q (q (q (w 0x1c3c14388ab0e1e 0x20f40bc86f483af 0x31c04f82810366 0x71c38b805703ae) (w 0x9448981010456 0x1c3c1438873048a 0x1e0422e402591f2 0x23d42f8857d0332)) (q (w 0x10ec38c86f30cae 0x215a04fc1a50b3a 0x1f0411586570be2 0x27e2ce809f00ae) (w 0xbbc11685c50029 0x6041c885e7011e 0x5ac36a85cb0c56 0x15c42b81910bee))) (q (q (w 0x27c3a987170456 0x1f9c386859d034a 0x1c8438788ef0e96 0xa1c2644015804a) (w 0x1c843878015011f 0x1d4c4634015804a 0xab4477870d027a 0x1c3c00a808f0e1a)) (q (w 0x5638f80250e42 0xc1a012c22b1075 0x1612047c4950612 0xee204fc43109a6) (w 0x3ec03083770eee 0xca443583c30012 0xc241a182930c1e 0x22ea063c519092a))))) (q (q (q (q (w 0x15c32481c78c56 0x22320ebc22b079a 0x1c5c04780c708be 0x23e0d2852503ae) (w 0x15a41fd809f067d 0x163c2a284d500de 0x540128677011e 0x1c7c38782870e1a)) (q (w 0xb8a012c913030a 0x1bd2047c2a10936 0x614012875310ca 0x1c3c143870d0e3e) (w 0x236438640259226 0x963878025050e 0x5dc20a876f0fc9 0x31e4228804813f))) (q (q (w 0x75e43981d70e2d 0x1c7a116c01b0e19 0x96012891303ae 0x75e11e82a311d1) (w 0x148433b87490a21 0xf6c0a5423d893a 0x54012871a8297 0x9628c8292802b)) (q (w 0xd0e38d894b0029 0xdde3f1891f08b9 0x19d422383210995 0x15c0c2892b05de) (w 0x76e0ed80148643 0xee62ef862d11f9 0x15c27980330385 0x70e17c83288067)))) (q (q (q (w 0x6942ec85f10065 0x19bc315832085f3 0xcc2fb816b0c96 0xbe43ca82a90772) (w 0x69425780ab0162 0x148c02b83cd030a 0x11cc00d870d055e 0x1c5c38788ef0686)) (q (w 0x76c2cd87208067 0x21ca019c033002a 0xbe6019870f050e 0xcfc27881c30011) (w 0x1464219800b07ea 0x3ec14986790792 0x21ac39080e70dfe 0x1c3c1a184910612))) (q (q (w 0xcc00a81db0b36 0x165439182f90e1a 0x16f2005c01503b6 0xeb200ac1290a7a) (w 0x1fac4944033886a 0xf1c20580cb0aee 0x123425b81298786 0x24f20e1c00b0612)) (q (w 0x142429f84c1097e 0x1d6445985770bda 0x76e31386770c4a 0x8be117891d0d49) (w 0x23a20e8c23b03a1 0xd3c1b88761043e 0x155c39e857307a2 0x74435e86c9114e))))))) (q (q (q (q (q (q (w 0x56406187828527 0xab437a42f98a3a 0x65c115823b11d2 0xd5c3e086a08643) (w 0x23a415082ad0fb2 0x24fc38f83210456 0x2c2ce887f0476 0x14a429c82928643)) (q (w 0xa4e29182af0476 0x1c7a1a1c75d02b1 0x1fba1abc71b1296 0xad41f887870f1e) (w 0x93411586d30542 0x1c6c190872106ae 0x250c08d43718dca 0xb1435e816d0c36))) (q (q (w 0x148c29c849d0ce2 0xf6e15783c1014e 0x200425f81b90ac9 0x1d0c3ca873d0282) (w 0xdc41ed870c8283 0xc84390800b06ae 0x5021b8c6e50e36 0x189c35e86c9013a)) (q (w 0xb9c0e8846d0c4a 0x8ec29c85290456 0x50615783c10a46 0x2c1b8828b0e1a) (w 0x1c6c190872106ae 0x2742fe41d18dca 0x140c29e87fd04ea 0x190c47c43718476)))) (q (q (q (w 0xd5c0e887230b2e 0x1b9438d83210e42 0xc8611d894683a3 0x5661a180e302b1) (w 0x1a5c28c8115078d 0x2c13586b30612 0xd0e07488d6822b 0x1ada1abc64f0e19)) (q (w 0x221edc23b034a 0xeec06083190abe 0x1bbc3dc88f90516 0x5fc0b686dd0e0a) (w 0x50439143bb83a2 0xfc600580330283 0x19a428c86210b45 0x2c13586b30612))) (q (q (w 0xfd62a881d10876 0x190c00f80330b45 0x23e437280e90516 0x5b42a881d10876) (w 0x190c149870c888f 0x12a401987230b46 0x1bac37c86d901d2 0x5fc0c383bb088e)) (q (w 0x10ec005847302da 0xbe2019c55103a2 0x190c2d18757086a 0x15440e8843b0516) (w 0x106c41b42f981d2 0x74400f81890456 0x7e074870d055e 0x8ac42e849d028d))))) (q (q (q (q (w 0x22f20a3c2af031e 0x29c12a87950c4e 0x5a4043805f0232 0xecc25b8581028e) (w 0x8ec07481d10a5a 0xc29182af0016 0x21e3ab8519086a 0x7c04384630a5d)) (q (w 0x1d5c28a80030e1a 0x50407484350792 0xbe4386871f07e2 0xcc37f800b07ea) (w 0x32c47f401f8dca 0x1562019c3c7091a 0x1adc00b82eb06e2 0x18943a1823b102a))) (q (q (w 0xabc17486270e92 0xfbc05040878a46 0x5c04e80d9010e 0x8ec15788150d6e) (w 0x19c2043c1770a46 0x1d2404386670a06 0x1c3415782e90c4e 0x74400f81770016)) (q (w 0xe340ad82ec810f 0x21cc24e87170456 0x7440bb86e50516 0x1aca00fc01f010e) (w 0x96005826b004a 0x1b9200fc01f0e3d 0x21e00f8491090a 0x1c8a04ec1df003d)))) (q (q (q (w 0x21c386809d0526 0x7c26f800b08e6 0x10b438a8462803f 0x7c3904087872a) (w 0xcfc2018754813b 0x11a4043833b0936 0x1d9c3ba85450b1e 0x24a413a87230a0a)) (q (w 0x28600585010476 0x506391841503b5 0x1404050887f0b1e 0x2c04e81d10196) (w 0x189c33b86250e86 0x147418e80688143 0x47413181950042 0xa2c16388890236))) (q (q (w 0xb040e4848e80d3 0x146403788030592 0x10f4189831d067e 0x189c3ca8320828f) (w 0xcfa0adc17705da 0x163c21e806f0676 0x1c34292815b0282 0x5dc17680a100d2)) (q (w 0x1bfc04e800b03a2 0xf4430e406f8456 0xc6c1c3844d0896 0xbcc37e846703ba) (w 0x2860bb822b071a 0x1c8c0a0c58f03fd 0x56e0e8840b082a 0x1a7c33780a10e2d)))))) (q (q (q (q (q (w 0x18a4315862d0fee 0x7c0e8817705da 0x1bc37f822b027a 0x7e04e893f0e3e) (w 0x1be04e893f0e3d 0x10e405a88850bd1 0x127c17187230a52 0x1d6435186fd0936)) (q (w 0xa8415582a30e86 0x215c44b85ef0bf2 0x7441c6800b0456 0x1c34023806f0e2e) (w 0x3a40c480690232 0x36a00fc09d003e 0xa542ea8123024e 0x21d419b8241054a))) (q (q (w 0x1a7c44286fd093e 0x189c31587430eb2 0xbb426084bf0c4a 0x14a437a817f0a9a) (w 0x2c43f858f0e46 0x11e11581d1071a 0x11c11d84e10de9 0x1bc0e8809d0016)) (q (w 0x1bba00fc717003e 0x11e17687e502fe 0x13ac235838b0c3d 0x17b443a84fd0a12) (w 0x19dc34f88851166 0x18ac26084bf0eb2 0xbb42bc86250c4e 0x1bd2034c5290456)))) (q (q (q (w 0x1bc0e8806902fe 0x1f6c37a40a18016 0x564061870d0476 0x7c00580a10816) (w 0x286037822b03a2 0x221421c846f1165 0x181430587590cf6 0x75c3f088050816)) (q (w 0x56411d8525034a 0x28406080bf0e1a 0x7c053800b0a52 0x286037822b03a2) (w 0x2e405f81470011 0x163c19d87750222 0x21fc11d87db0dea 0x8ac05087230b1e))) (q (q (w 0x1bc00f809d0016 0x24a200fc6e503a2 0xa8406582530ed2 0x65403280770232) (w 0x1be1fd85470476 0x24fc0e8843b0135 0x2c1358533051a 0x27400f8495049a)) (q (w 0x1bc08a833e80ef 0x1d9c391893f0a4a 0xa3403b80650736 0x7c24a809d0a66) (w 0x1be126800b04d6 0x444015830d1131 0x694037402b80ca 0x14cc14680770056))))) (q (q (q (q (w 0x1254126800b04d6 0x56c356402b803e 0x1bbc02383c307ae 0x3a41158519067e) (w 0x1acc1848025022a 0xac0d283a50df2 0x14a403b80650736 0x24fc3b3828d0e46)) (q (w 0x12540e8826b0a66 0x8ec126809d003e 0x53a015c5250016 0x1e6c0b0881f1012) (w 0x22543e282c709fe 0xf0c205806902da 0x1acc18480250a32 0x1c8c38689330dd6))) (q (q (w 0x27449f87670056 0x9ac0e8801f092a 0x2024133401f8016 0x1c040b6879b02c2) (w 0x8ac31287ed05da 0x7c00d87270956 0x1c8c49f86690b3a 0x32c28d84950ece)) (q (w 0x14641e1840b004a 0xc24005826b0d66 0x5e4224402b858e 0x1c9c37b84ab0456) (w 0xf0c205802b0036 0xc2401285190196 0x7c005826b0d66 0x1c8c49f86690b3a)))) (q (q (q (w 0x138a015c4950ece 0x1f1c0114047898e 0x19624a83ec8047 0x168c00482b10925) (w 0x10d407c80f3085e 0x13c430d803280df 0x1ddc39e80650d92 0x102c24a87230b46)) (q (w 0x14641e1806f0e42 0x94184826b0d66 0x6cc16840338016 0x15fc393848d0456) (w 0x1c040b8803303be 0x32c24a801f00de 0x1acc28c83c3004a 0xce184800b04d6))) (q (q (w 0x25a037c01b003d 0x1de30384db0436 0x73440d8213012d 0xe40338077091a) (w 0xca4197806506b6 0x16dc22784510046 0xcc4a586990cbe 0x9428c83c300de)) (w 0x9ac01586b30612 0x19a400f81010016 0x11c70d092a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(2,68009641239055924328562821),(5,1892406),(7,59380540563509),(9,15237474507535237423148),(10,68627115231416724575880019206012633106),(13,12147499033),(14,7674638256168252850309),(15,1892376),(17,15503794228),(19,122059281064071),(20,846777897163571333),(22,59244043621148172366184581),(23,1139543210634682525),(24,13209201878894280876036),(27,886463599936557923091402571848),(30,8301962684656048660633),(33,15101288583),(35,21103786620222760761970151770900660246),(37,1333122116966621191),(38,1787969185918369801),(44,828749752879423623),(45,7674764379501364387975),(49,7416311779893550694533),(52,4685981954812741607456),(54,109961364504713),(56,1153061708447400155),(60,71334740861516989435453573),(66,8301967165713808564359),(67,9408965505606517063865),(68,131402243891334),(69,572017632325533727),(71,140204711977021),(79,4685909892269961773087),(82,99516473909395),(86,2250709958520020836358),(89,1400676112652476445),(91,1387137825643855877),(99,26598323611591230288461832),(100,1499289),(111,8191345248066774179987),(114,222105442885678),(115,572025878662783007),(122,100615448477828),(127,77077322927078571567677574),(132,26598139081096249917734920),(143,9445746396612466548881),(146,23576857594774246954082331),(148,7748524293510601826357),(149,1270082716897075218),(150,100615985488004),(151,9408654724793481027741),(152,463901001410412566),(154,84628054238689389224984581),(155,1153060607929073883),(156,702640708921819161),(159,56628540252185),(160,140204712902876),(162,703187724824897537175839735820),(165,4482878044082744748514611005898892),(171,14130629316420755996694),(178,572025879736934460),(179,6678405983748827086872),(181,3481897),(193,12986944728737324933137),(200,1153060607928541329),(205,1013398437112283152),(209,1842001387135844358),(213,140204713033953),(224,51509674068472335329081600336944316420),(225,70126220879276979753312309),(227,233102975041561),(229,16912359477),(233,14966308894),(234,1860056473481953374),(235,3959857200),(236,1333127614524760081),(239,17114734823),(240,105015575683230),(242,103915929854108),(246,307042983687456032970898808878),(248,314466089934835922396606816260),(250,77380587593335930254500013),(251,4686036006804966998048),(252,1148518522441425049),(253,1080995317645164735),(254,103916332499085),(255,1153061709319749852),(258,14020088509751603200059),(259,77077913344508114605678737),(260,1657386790648406055),(264,828762948898250902),(270,463909248217513992),(273,1819630178901860384),(278,6509985817),(279,563012080727466001),(280,132503634845841),(284,77380661434356521609445582),(286,1878069771674026020),(289,1396180759362084883),(293,328795760563060753),(295,15975119085003149058056),(296,1607818055877165076),(300,175925887180817),(301,17114587340),(302,56629546901526),(304,4686036001307006263349),(310,1144038012692635783),(312,170427993604118),(315,463908148571684884),(316,4612217473423544467488),(319,828762948898046100),(327,109957673066521),(328,11437512783995016241190),(330,15385156547615750807578),(332,86871082541081),(333,1148541614803198112),(334,26599061494868276557324310),(339,4612217475622701891606),(340,11363757363134139375652),(344,132505782591689),(345,68727664386080),(347,563012082740944949),(349,13208400238163494363143),(350,103915996954781),(351,139100905971886),(354,4612235521360849764384),(357,860291444757594268),(358,138551150149788),(359,7674764379501364314244),(363,99516071190662),(367,9445881516150320627871),(370,508939746798731284),(371,175930249977909),(375,222122824081440),(387,76775645027646455489831110),(389,72845344585069535083765900),(392,122059683471495),(396,6789217058628868120709),(399,217901628124159125295114403848),(401,77380661434362018697691324),(402,1337691139884900390),(405,7637857378905661579399),(406,572019281996005414),(408,9372081024658688254136),(409,1567320846489067548),(411,224306412503116),(413,140754603008207),(417,113812742332569),(420,119860459282631),(422,1010270297401675909507230244912),(424,3246897190544387260436),(426,1153045214564819104),(427,846774596749393972),(430,17114734824),(434,13208400238163494838351),(435,1657386791655301168),(436,7261974183562067068803485467795488),(437,1603350193397932105),(439,4095501482570561929220),(442,140754602827983),(443,9445746390018483814557),(445,126457260195987),(447,16040714390),(448,1860056472676524102),(451,106389051190797869844267039),(455,12986944727638820331537),(457,522474185650790453),(460,9371981886635228192821),(462,1085491220154384591),(467,1044947826981871749),(470,127008492478596),(471,9445818456959310586057),(476,1265580221277839385),(478,4169401049959085842452),(480,38388006967722650617946132),(490,123709152288918),(493,68723168157728),(494,9371954909023969722518),(495,1004404982089474194),(497,139102919057565),(500,1612345298024710199),(514,72845455256526777952116878),(515,1008928926910218396),(519,106389051208818866430148639),(521,1076486768202145926),(523,4685981961960170971161),(525,85770296369245),(527,9445746396065931976861),(531,9445881507353221210272),(532,140204712927451),(539,9445881516149314142367),(543,8302034753246612160657),(545,126035128903311657187844116),(548,27649245216),(556,9445881516150320717996),(561,631424986496452501952418750598),(562,131957301944492),(571,3800358080443899633717),(574,108207051885482860851552294),(575,1153045213558153376),(577,170981440938039),(579,732894657551419267986434965512),(580,52896666541324006669254792),(581,4612194984565082923033),(594,37783101318059662709833774),(595,9445746389468392456351),(599,217895582757038166813528195080),(605,34156250045217882449068076),(606,13208400243661388660783),(610,63473212974271283106039457286317244447),(612,16980385976),(613,1824027674583752780),(614,4686036009554417664048),(616,9408979020801432281245),(627,119860794851527),(633,162731277991944),(635,905324692319240345),(636,127008492822678),(637,572010483016966175),(643,4685896366076239069216),(645,9335178533710866424028),(647,195719982514229),(649,2941239),(655,106390084249003342296588320),(666,5192928280801130306435090243305606),(673,4169459615994554482708),(679,3320765255824928464902),(681,1720444884228038750),(682,1085491219885859022),(685,4280131070488912199716),(686,12282159236),(687,828750302635262087),(688,104465887043719),(689,13245334269153927553118),(696,7748752016770343659936946055667744),(700,572017632124207136),(701,69826371182647),(705,1445725307562541150),(707,1153061709319626942),(722,1603345246266908708),(723,9445818456959444656288),(724,216055242866692),(725,9445881515601102094555),(726,927853684095951003),(727,3449113),(728,216057927548972),(729,222652312633348),(730,224851335888900),(731,1044962122244153526),(732,1333105625433161753),(735,3514653),(736,3547445),(737,9335137992517187403981),(740,3481873),(742,34155733495850322222350368),(743,14161658060),(745,1992383480595044417540),(747,8389533749),(749,2629913),(751,3514649),(752,3547417),(756,3320765255823988736044),(757,563012080727482385),(758,1720444882952609847),(761,15570509876),(762,77380661434356521609183406),(764,3547433),(765,1148541613326655641),(767,9445881516150522241214),(768,222105241501740),(769,224854221955118),(772,8191178622027521302673),(776,2693472359131929321494),(778,77380513756812893629415629),(781,3547447),(782,4575211414528572620828),(785,508939746798878758),(791,3547457),(792,14020088509750731038780),(793,162735304523812),(794,14899290247),(795,127008693805203),(798,3252551),(799,1153060607928557725),(801,17181352089),(802,1153045213557817489),(803,3449161),(806,396345906213101576),(808,17114734793),(809,217709342736460),(810,3318109),(811,15385737618081358192660),(812,15384926870631891771398),(813,138548934582325),(815,127008694296777),(817,4575211414528773963804),(819,4612217473423544418326),(822,240188780625112002195844497416),(823,3514721),(824,1711436586065731644),(826,21475221536),(827,3416421),(828,14698143894),(830,13171371602989692387336),(832,4353927053982870929446),(834,8301958157414907936913),(835,3481959),(837,170431214968885),(838,4353701847613021880342),(839,7221409363750116346198991114412064),(840,77379554490082915784056983),(841,140202833862860),(842,1711436586065731676),(844,17114661089),(846,196270409351200),(847,3481969),(850,1657393389932978193),(851,9445818456959444811983),(852,16175079625),(853,1153054010858791057),(855,3732416506929978754610264835981447),(856,1044962122243686535),(858,176474837794852),(859,562979093835186208),(860,77380661420845722727334094),(861,106390158035981836895903769),(863,4279914870218672078880),(864,12987016787981905764377),(865,16846143623),(866,175925887229977),(867,1153061707440685264),(872,140754468741339),(879,7010447377619986317336),(881,1013429776953213073),(888,54709649410832983379918876),(901,101717040627765),(918,1071983719806976166),(920,202317723713616),(922,13023797650400015990792),(923,29319919527911914922516500),(924,855785096552554646),(925,1720444885033467998),(927,35063018228440243976405028),(928,11363757328498918924313),(929,3383607),(930,38387453493361539205955616),(931,85771571437601),(932,3416445),(934,10920936402533539414041),(935,1153061708313116883),(936,9445881516150522044588),(938,140204713017564),(940,3383679),(941,123708951306390),(943,127008694223055),(945,140204712886460),(946,7416419880578728534151),(947,17114833128),(949,132506252288184),(950,3579091739248066789408),(952,2213848006016091979784),(953,6936696433976968110220),(954,17114833080),(955,1144037465621373086),(956,122059280867463),(957,103366375415941),(958,67102135271650004401569934),(959,2629943),(960,123709689569425),(961,6789217068524472811668),(962,4685720720192743718944),(963,846777897163399315),(964,110514274451588),(965,1148557009375469775),(966,86321931657268),(968,440756830163169145189180882972),(969,105015844151461),(970,3416373),(971,9445872508950931939516),(972,77380661434357069687218333),(974,626453277218428258123119820824),(975,140200551833772),(976,25703088160),(977,9445746396615486472337),(978,9445746390018416697501),(979,3383655),(980,572019281995685941),(981,140202833756358),(982,115459204999266212640710766),(983,16980517065),(984,175930249486368),(985,824258247879999636),(986,563017031416029213),(987,16980443361),(989,37783433305389451108917273),(990,131957436235919),(991,17249067104),(992,139103322218524),(993,15101288598),(994,86871619936289),(995,123709689569481),(996,12416393268),(998,12415565848),(999,12415582232),(1000,10330613570575525945366),(1001,16107151413),(1002,4279914871318384975897),(1003,4686036008453496340512),(1004,77380587521267337878020149),(1006,2629929),(1007,202318529044560),(1008,531486882128109615),(1010,175928370397215),(1012,8302034753246813462673),(1014,175925081923609),(1016,17181368501),(1017,100617461989524),(1018,17247993968),(1019,3449129),(1020,1080990362929848399),(1021,3800290512154428325892),(1023,62871706505693199774892168),(1024,1396185707164639270),(1025,139100905914525),(1026,169328347856916),(1027,15680241429890661425200),(1028,99516339626118),(1029,26599061472350278420471828),(1030,1333105625097617433),(1031,68009678312688606128423044),(1032,1445717610175758384),(1033,1153054010859184288),(1034,4279914870218672046100),(1035,1787959290313760772),(1036,21475762208),(1038,140204578291884),(1039,139103053660317),(1040,4612235516959112167456),(1041,34155401301303818572709896),(1042,139650795937950),(1043,218254266122244),(1044,9408979020254428274894),(1045,9445872508950931800237),(1046,38388006873147058443042848),(1047,85765463941141),(1048,846777897297813668),(1049,99136086609457797950652424),(1050,140204713058511),(1054,26390829465608),(1055,1787946096174227460),(1057,2531609),(1059,162735304646694),(1060,824258249356419222),(1061,1720444884832100455),(1062,828761849185280148),(1063,68009641311112967805321352),(1064,9408965508355497320620),(1065,711654505246326809),(1066,1148557008301686944),(1068,15101288646),(1069,1396172513024925721),(1071,103366375415972),(1072,240188176162202172338382995464),(1073,104465887043734),(1075,13421977609),(1078,572025879736934448),(1079,1396185710385881141),(1080,633901470742785174533660311708),(1081,15503794360),(1082,4169455102501000265774),(1083,122059079540889),(1084,828754151395762311),(1085,140202833535157),(1086,19607330018592245484896797764691886101),(1087,17181122612),(1088,15637282888),(1089,69520245219352135872159897),(1090,1720444884563533915),(1091,175929443999769),(1092,9334881263145278742681),(1093,572013781216305200),(1095,131956831412335),(1096,140202833658006),(1097,9445881507354227892384),(1098,85772108308513),(1101,4279914871318385000468),(1102,140202833756310),(1103,13577375657532561612848),(1104,16107307057),(1105,1148557008301310109),(1106,9371774752393350267028),(1107,14020097521899197399100),(1108,6494006103054195196039),(1109,17114603704),(1110,85772108734599),(1111,3800267998004917886980),(1112,1139534415615705294),(1114,1139540462862303411),(1115,175929443950609),(1116,16845947030),(1117,175928370397209),(1118,175929444237344),(1119,124833028388017547787034662),(1120,1612353544697462839),(1121,1333105625097601049),(1122,1035941177416278183),(1124,6288279873302755667058028852723720),(1125,1612358493171146822),(1126,69826572509239),(1127,11474338714849087209497),(1128,217901628124150118095859662856),(1129,1711437685778686012),(1130,1711506405389639740),(1132,16913399861),(1133,175930249535520),(1134,14905500698439848484917),(1135,824258248752439446),(1136,20892868550664),(1137,10330573027183763333125),(1138,828762948898177174),(1139,162730942341125),(1140,32988906012720),(1141,126455515504783),(1143,1499160),(1144,26598139081100098409758728),(1145,855784546461073567),(1146,16980386011),(1147,21475762236),(1149,27112456241),(1150,1441220606745288729),(1152,13208422764408774385702),(1153,1396146123605008409),(1154,140204712927422),(1155,69521425837985653746557078),(1156,16980517048),(1157,631418941572030871144412455062),(1158,169328347684884),(1159,1139511323186667673),(1160,105015642783903),(1161,442392),(1162,8301863596116719902868),(1163,8301863581822666064020),(1164,824244503850426503),(1165,6789217066326187810969),(1168,123709890871453),(1170,139103322218702),(1174,9445872508950931685533),(1176,9445746396615687774361),(1180,1130507972356915350),(1183,16980517095),(1184,1950128461331210262),(1186,169328817659957),(1188,14899790003),(1189,16175128801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739497,get4 s2739497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c34012c01b0e35 0x22c40ff402b803e 0xce211859711ea 0xbb4315869f0fbd) (w 0x114c22b838302da 0x122c37a40658456 0xf9419f849d07fe 0x19c1ec808680cf)) (q (w 0x7c019872100ca 0x108c2cb833b1156 0x6643d140658e3e 0x1de0cc811e80df) (w 0x7c1fe80670e41 0x21e1d587e880cf 0x10fa04dc5ad0299 0x102c19f819300ce))) (q (q (w 0x34c2f687c30dfe 0x90c46484870196 0x18a43a187590fee 0x15c176883d0c4a) (w 0x8ac0058529003e 0x314039809a80cf 0x248421283ad010e 0x5e40b886f50dfe)) (q (w 0x1c7c00f806702da 0x126c40882ec80cf 0xafc322856702da 0x135c26687210b3a) (w 0x18440d9872d096e 0x108428a83c90196 0x7c033875f061e 0x1c7c115800b0a52)))) (q (q (q (w 0xdcc2e3807a80cf 0x2342d485ed01a6 0x90c47384871192 0x1d0c3ac87f70b92) (w 0x18a431581b9036a 0xe4445b883d0c4a 0x8ac03386d50302 0x19439185290e3e)) (q (w 0x2c00f871700ae 0x196015870d0046 0x19c36a822f0de9 0x1ee39087230e3e) (w 0x16b40a68073076d 0x54c12f802c811b 0x21c1a9835900da 0x20240c68455011a))) (q (q (w 0x16dc212807b1242 0x404005826b0d32 0xc38b8533003e 0x18dc07c8009005b) (w 0x1b600f801b0e36 0x19c36a85eb0dfd 0x1b4033c71f0e46 0x6c390871b0d32)) (q (w 0x8c0328717003e 0xb4407406d8e1a 0x168c03385b70d62 0x2c13587210a5e) (w 0x6c03687bf0e2e 0x194297801f0046 0x1674015401b8e1a 0x6e032801b0a5e))))) (q (q (q (q (w 0x6c00f894b0049 0x163c191401b8e1a 0xab43ea40238a8a 0x4d442180b6804b) (w 0x15c063402b80a2 0xae058802a805b 0x14606a81b90539 0x17c43ca80e51289)) (q (w 0x1442d9805709e6 0x8ec015802d0156 0x19600f801b0016 0x149413788dd0d7d) (w 0x16cc0d2893f0e3e 0xb4055802b00a2 0x7c00d800b0476 0xdb41f9844480cf))) (q (q (w 0xc0c1798673066a 0x1f4418f88d10bc2 0x8840e3406d80ae 0x19c279806502d6) (w 0x16d4330864100da 0xb40558051104e 0x8ec239802b00ae 0x7c00d85510016)) (q (w 0x24fc38f838d027a 0x1e12015c01f030a 0x6cc20580cb008e 0x70c09483c3078e) (w 0xc1c3918519030a 0x1c5c24a83090ece 0x6c005823b0056 0xae49f871f003e)))) (q (q (q (w 0xa3c023c28d10e5 0x934005826b0056 0xae00d801f0202 0x2c135828d0a61) (w 0x6c126801f0202 0xac01286f480a3 0x6c292801f0016 0x1c6c2ce8050804b)) (q (w 0x9ac0234025804a 0x6c12681010016 0x4ac3dd402b803e 0x35400680010bca) (w 0x5140a180d3019e 0x177c2df810d020e 0x1d0415c83ef0c1a 0x6c057800b0476))) (q (q (w 0xa3c390801f02f6 0x600f802b004a 0x3600f802b10cd 0xac34c84631155) (w 0x11c4698722808f 0xc28a894b0e3e 0x10941d683d50792 0x7c06580d30dfe)) (q (w 0x5e408240478016 0x1af4006871b008e 0xae430685c10bbe 0x8ec00087210e82) (w 0x7c05780250016 0x9439040018036 0x11e0c283da801b 0x14608580ab0099)))))) (q (q (q (q (q (w 0x6c00f80470015 0x40c4a0400d801a 0xf0446a82c50d7a 0x252c157871f093a) (w 0x148c00f800b0a72 0x2e00d80250e42 0x1c7c36a869f0d49 0xabc174862b0e2e)) (q (w 0x248422b807702da 0x165c211833b03be 0xac00d800b0e46 0x1c6c01287210dea) (w 0x2482000c001001a 0x2e2cb829b084e 0x6ac1ba869106fd 0x21c2006c4231052))) (q (q (w 0x1ae42c2833906f2 0xd1425d401b8b56 0x208200fc4e509d6 0x3cc1e240258a72) (w 0x5e409c402b877e 0x12840d4873e80cb 0x6ec3194067844e 0x1be1ff806e80db)) (q (w 0x1de000841d0b55 0xd0a014c0290e19 0xc14195407b860a 0x26400e806a810f) (w 0x2362cb864280d7 0x3fa04dc4210739 0x170a02dc19d00b6 0x10d416f409d8752)))) (q (q (q (w 0x29e29184428143 0x1892026c04d0269 0x218c38640b583aa 0x2e6124870c816f) (w 0x1c3205fc595086d 0xb0c38640c18ef6 0x3560d6870c818f 0x1c3206dc2650e19)) (q (w 0x98c38640f38e72 0x40e143870c81f3 0x1c32083c2690e19 0x2f438640c5818a) (w 0x2ee05d870c817b 0x1c32061c0c30e19 0x914386410b850a 0x456123870c8223))) (q (q (w 0xb3208fc24d0361 0xb1c3864127849a 0x4ae418870c8253 0x1c3209ac85f0e19) (w 0x1fcc3864139857a 0x51e0fc870c828b 0x1c320a6c84d0e19 0x844386414f857e)) (q (w 0x296052870c82b3 0x1c32017c02f0e19 0x9b4386415b8ac2 0x5ee16b870c82c3) (w 0x1c320d4c7830e19 0x212438641ad8632 0x6d612681e48363 0x1c320dcc90f0e19))))) (q (q (q (q (w 0x229438641c391be 0x59e0b3870c838f 0x1c32097c12f0e19 0x246c38641c98de2) (w 0x746444870c839b 0x1c320eac7870e19 0x93416541db8f3a 0x7963f8870c83bf)) (q (w 0x1c320fcc87b0e19 0x239438641ff84fe 0x86e27b870c8423 0x1c32110c7b30e19) (w 0x438e408d811a 0x118425c8036844f 0x4e00985ee806f 0x11fc1be88a300b5))) (q (q (w 0x6ac10c8339072e 0x16e4828829001a 0x2414414827b0eb5 0x16c2648001045f) (w 0x16e00085970e42 0x3fc0018635059d 0xe5c19c800d0846 0x6ac2c9882906fa)) (q (w 0x1842ae400d920a 0x83c10a80950506 0x1863de81fb09b2 0x1842c5827b0789) (w 0x6c45585170a2a 0xe8c1af83390002 0x165c2a880770812 0x136410a88f280c3)))) (q (q (q (w 0xce40ce82dd0b16 0x114c22d840900c2 0x42a8801b0a2e 0x108c2cb80770f8e) (w 0x189c3a4869480c3 0x108c22983e51032 0x2562cb80770f8e 0x254395825d0e25)) (q (w 0x227417e80cb0002 0x6c28a85370f56 0x165c00085510846 0x116a030c05b00c2) (w 0x1f1c030816d0846 0x20f2030c59700ee 0x1b5445081bb00a6 0x1f4c0fc82270e1e))) (q (q (w 0x184005816d0332 0x240a005c05b0dca 0x197c2d5405b8efe 0x108c22d85a70f8e) (w 0x256281890080c3 0x20b207fc43510ed 0x42c079419d8376 0x8561a582f681e7)) (q (w 0xd22120c5390989 0x1f62121c3f707fa 0xe4c05982290336 0x14940dd88011116) (w 0x1d543c589248167 0x126c36880b30e46 0x167c43f859f001e 0xf2408980da8167))))))) (q (q (q (q (q (q (w 0x168443f419b9292 0x91e2118892848b 0x4620a5c14b02a5 0xc202ec05d01da) (w 0x8ec402850f0032 0x4662ca887e8063 0x22f205cc0b901f1 0x16642ff41538542)) (q (w 0x9363e384528493 0x10e42c80430629 0xf0c229861509cd 0xcf402142538a2a) (w 0x10a412640438002 0x1e5a126c4230b26 0x20bc372425587fa 0x17d40da856884bb))) (q (q (w 0x158c465425f8a8a 0x159c232856884c7 0x238c2d982ee84cb 0x1d6404a884a84cf) (w 0xcb204ac4b90f4e 0x15447042698366 0x9ec3a783c480ab 0x9b62cb88ab0846)) (q (w 0x9b413d837f03f5 0xdda0fdc0011156 0x6642d083b50c8a 0x106c39041998dce) (w 0x2c402784ae84db 0x17e4025826684df 0x177213ac62f0bc2 0x202c0868475100e)))) (q (q (q (w 0x6141158057077a 0x55e0ab857484ff 0x2e2142c51307d1 0x3bc0d840b98176) (w 0x45608a829e850f 0x38e00080e306f5 0xba2145c1a50ee1 0x242146c6750c06)) (q (w 0x84c004807300be 0x220c13e80eb01c2 0x5340ff81390f3e 0x724367878d06ae) (w 0x44413581470216 0x8424440eb8ade 0x534004812f00e6 0x9f40b380f1028a))) (q (q (w 0x444081815b016e 0x1f14365889505ba 0x5fc0bb818701d6 0x241c14140eb82da) (w 0x44421582dd01f6 0x3c607586e702da 0xa02097c26b0dbd 0xb6c0e781c98206)) (q (w 0x1aba097c111025e 0x1d409a810303e6 0x7ce088879f018e 0x1a4c0a883e10b19) (w 0xeac49084d9067e 0x22a40498233073e 0x7fe01f803b00ea 0x9241da87ff067d))))) (q (q (q (q (w 0x213c37180988467 0x4540998233046e 0x4e40ff881d03ce 0xa0c01d803f038a) (w 0x1b6c088812f03e6 0x5d436580fd007f 0x1b9c07886dd02de 0x52a08ac16d01d6)) (q (w 0x78c06380750ee6 0x152c20e8850825f 0x83c1cf83ab067e 0x8da099c0910126) (w 0x2440498133076a 0x24403980f48123 0x3d401081448123 0x24609786e70122))) (q (q (w 0x152c40e8083067d 0x14041c42310a2 0x28c3428082800b 0x24404480050012) (w 0xfc08a8167025e 0x1b6c07586e702da 0x1b740ba86cb02de 0x1142fd400581e2)) (q (w 0x3bc0d881c3039e 0x51c075816f0e02 0x3bc002403f800a 0x1e342fd86f68107) (w 0x73c01d8045022e 0xfc04181b10386 0x5b407580050216 0x5a403f88ea800b)))) (q (q (q (w 0x1bbc3c8842b05ba 0x5b4088826b00ca 0x140bc81710ade 0x73c16d80b68077) (w 0x4d201fc1110392 0xe7c03e80970f26 0x31c1fc83ff067e 0x165c2d5404580ea)) (q (w 0x5441ef813b040e 0xb540638075008a 0x1c088890b0f3e 0x242c14c803f016e) (w 0xec002816d0222 0x1c0416e80b6800f 0x140b88185000e 0x140b886ff01f6))) (q (q (w 0x5e40b786dc800b 0x1c42986da800f 0x1c040b886e6800f 0x5dc377403b8f8a) (w 0x4002403f82fe 0x5f402f86ce800b 0x1b32022c6ef0012 0x5bc0ba800900be)) (q (w 0x157c09080e1008a 0xa02022c16d0236 0x1140bd891910f2 0x116085816d0222) (w 0x5b404287650079 0x245201ec0450216 0x42c022803d02f6 0x1e340858916807b)))))) (q (q (q (q (q (w 0x1bda01ec0ef007a 0x7343a386d702fa 0x45c02f80210362 0xf4085816d0186) (w 0x1e34110404581de 0x1408581c680bf 0x164004406581de 0x1b5c03280bb00b3)) (q (w 0x1c0402f86f702fa 0x114077803d0216 0xfc02c874680bf 0x114085878d0176) (w 0x42c002805f038e 0x1e340e3403f81de 0xfc0b781770dee 0x14085803d01de))) (q (q (w 0x1b2c0c286d6807b 0x6040c386e6807f 0x4d43c988a8808b 0x2f409c80750012) (w 0x56448882d3018a 0x44405b81c70502 0xfc01d800502da 0x9f202cc03d008a)) (q (w 0x244409c80210912 0x53407c80db00e6 0xfc02c812d018a 0x5b4088803b008a) (w 0x3f40044021807a 0x1aa01dc0c103aa 0xed43b580990072 0x85c10681650e0a)))) (q (q (q (w 0x14384803d02da 0x1e0201cc0010e06 0x3d400e83b10086 0x56c13e820b0426) (w 0x4e409487210072 0x4440b8803b0542 0x760b6802101f6 0xa840b281990dd5)) (q (w 0x59c0ed80f90e42 0x1ba421d813d0222 0x7437680fd0002 0x76002803d0042) (w 0x1b2c0ba80fb0db9 0xa6201cc01d007a 0x7600e803901f6 0x31405e81610011))) (q (q (w 0x740108005038e 0x1445681c6803b 0xf400e800701ee 0xa040ac81ce800b) (w 0x1400080fb0222 0x40c01e801d000e 0x762cf8254800b 0x1b92010c5990d8d)) (q (w 0x165c03b4039851e 0xf629182a88077 0x1d4201fc0010d71 0x149403340458b32) (w 0x17e1e6827e80b3 0x902032c4b9082d 0xf9c20740678a4e 0x1a2c3bf87e480d7))))) (q (q (q (q (w 0x16443cc40738456 0x169c021833e80eb 0x1de2d083551026 0x1f6055823f04ad) (w 0x19dc0b586870061 0xc630986170f2a 0x73a041c2890e21 0x1d0c45f4027804e)) (q (w 0x1262042c1bb0a56 0x4940a140898002 0x68400f409182de 0x8f424582050a76) (w 0x8ac290849d0ce2 0x18ac34f86270e92 0x7e15a8179117a 0x1eb420581b308f9))) (q (q (w 0x12e43d387590aa6 0x1429380fb0892 0x1e842b940938206 0x2663858908812f) (w 0x128c01e81a3066d 0xa5c132403d894a 0x1a9a051c2e103c2 0x8d427a40b78842)) (q (w 0x28a05dc4dd03ea 0x6ac10c85450bf6 0x934121889102ba 0x1162030c061120a) (w 0x12c427a40a39056 0x104c1e140bd8752 0x16242c585150d86 0x31609382008183)))) (q (q (q (w 0xcfa04ec09d067d 0xfec05140c7895a 0x1d4268833f085a 0x18203ac591106a) (w 0xbf404240618b26 0x91c41440a38792 0xdfc01940db8b26 0x3bc07940338356)) (q (w 0x1e2c09b809c81c3 0xf2a04ec4230b32 0xcfa020c8c50082 0x58c21981490616) (w 0xb2416c807f0c12 0xf8c0c580fb1006 0x1014219877c80ff 0x62c07d83a10102))) (q (q (w 0x110414683368103 0x1d12075c40d0712 0x3c620883850986 0x1a24364857106d1) (w 0x31a079c5270ce6 0x20d43aa8141085a 0x97c25981de818f 0x5043b1858f04b6)) (q (w 0x3d606380010eaa 0x226c295887d0d6d 0x3de29182af0476 0xd4207ec0d30d19) (w 0x13441f405180a2 0xe1c3298051019a 0x18a431685af0cde 0x1360c282af11fa)))))))) (q (q (q (q (q (q (q (w 0x7c2028c0b511f9 0x226c33380510162 0x61429182af0a52 0x8ec29580fc816b) (w 0x7042f18014822b 0x5c0df8743102e 0x9e440a8625019e 0x148c3d886670d6e)) (q (w 0xabc08a852b0476 0x824055803c802b 0x4342758367006a 0x16bc34f8833101a) (w 0x18ac3ca86470fee 0x22f42e686270c52 0xabc115838d1046 0x143a00bc18500ae))) (q (q (w 0x1bfa01ac1a504a2 0xf638b828f009a 0x14d428a80411271 0xb7407d80bf0b12) (w 0x1c3a020c5950002 0x1c8c0e98041008e 0xa3c00b871f02aa 0xaea00bc3e70e2e)) (q (w 0x2ac2e982750d12 0xee4257826f0fa2 0x2d429381a508c2 0x1c5c1478057002e) (w 0xabc01e8155044e 0x5e0c283eb07ce 0x175c01ec6510e3d 0x2fe0738723008f)))) (q (q (q (w 0x146293840b00a1 0x1b5424d82290049 0xd241d382b100f2 0x1de401583c90012) (w 0x19e43e9849700a2 0x1c8c05a870f01f6 0x89c05f86ff008e 0x15440c2801704da)) (q (w 0x3da00bc3e507d6 0x11dc38b402582ee 0x18c3c4404785fa 0x3a407f80df008e) (w 0x9437f81d30312 0x23bc38782610e46 0x5c13682270dca 0xf942a883ef055e))) (q (q (w 0x961278672802f 0xe1432a88fb013d 0x19b2023c61d07e6 0x11e02386630696) (w 0x14631785e104cd 0x55c36480d1019a 0x11c29f83d3110a 0x61427d82a301e2)) (q (w 0x11e20a852700ae 0x17602e80630011 0x694292869d0b49 0x126c0e982a102ee) (w 0x1c8c3aa81410ec6 0x1fec34040638e3e 0x149c11581d700b2 0x2c405580798972))))) (q (q (q (q (w 0x18c3d4870f11de 0x5c1f287210e3e 0xbf4131409f844e 0x39429b88b90996) (w 0x126c1a781b70ad6 0xb942a186810542 0x614115852707ca 0x1c3c37f88ef01f6)) (q (w 0x223c11587a90116 0xf9439080630e3e 0x89c00b809f0002 0x1c84063872280c7) (w 0x60c03f86d48117 0x187424d840d0ada 0x19fc079868f0b4a 0x9d438786ff0ce6))) (q (q (w 0x614055813f008e 0x4f41f286e50072 0x14940d287170e42 0xd3c0f6404788c2) (w 0x1f3c007888b0726 0x149402381010a62 0x24b410187af0116 0xf9439084df0fea)) (q (w 0x27e3d7828e808f 0x8fc02b821504ed 0x27c13388e3021a 0x614025828d0c72) (w 0x17c42ec8627034a 0x11c390859b0cae 0xf9400b822700c6 0x184c437409f8dca)))) (q (q (q (w 0x1fd406486570e1e 0x22c26f809f0e42 0x89c031804707ca 0x15c3264047802e) (w 0x1b9437a87170072 0xe4a045c7210f5e 0x242437a87cf055a 0x22c39081010a4a)) (q (w 0x18c1138017008e 0x10621a8040802f 0x64436a81810495 0x1c6c38b86e501ca) (w 0x24b40d282030f5e 0x2cc38740478b36 0x438e80c90e36 0x1f741114047808e))) (q (q (w 0x64436a818103b2 0x1c7c38d86e50b3a 0x21543914063834a 0x1c6c38781970f52) (w 0x1c7403180c90e3e 0xccc32a80470002 0x4f400b83e50aa2 0x16841d78042808f)) (q (w 0x5ac31587ec80c7 0x1b54114805303ba 0xea43d2806f0dfe 0x16840d28063067e) (w 0x14e38d86e50136 0x24c4045c0630aa9 0x14c38d809b0b42 0xdd4129803e80a7)))))) (q (q (q (q (q (w 0x165c01d842308a6 0x1c8402987d2813f 0x11e00b83e5008e 0x1a8c2b4862f02a5) (w 0x5b41c1873104a6 0xba2029c45708a6 0x404f40b38b06 0xd842a481fc813f)) (q (w 0x74178850b036a 0xcfc01a84ad0752 0x1b9441788f50136 0x102c3ac8552816b) (w 0x223c45e80530c4a 0x1c8c00080b50e3e 0xab447a859d01ea 0x1c6c37286f502f2))) (q (q (w 0x1cea029c721044e 0x1d64391840b0a4e 0xea4302802108a6 0x1684031833f121a) (w 0x7dc39140218136 0x8438f809f0456 0x1bd4372882f02f2 0x8602982270e36)) (q (w 0x79c26e82310179 0x142c0da80bb0a92 0xcfc25683a9003a 0x167407a80010136) (w 0xe74045405391ea 0x165c211809f08a6 0x5c1f280208117 0x1ea41134021808e)))) (q (q (q (w 0x132402987cf0e3e 0x149c38e409f8202 0x1174205816d0166 0x18c19f83a908a6) (w 0x18e000809b0b42 0x1ea4059c0c90e1d 0x1c7429c80630e3e 0x404f87210cb6)) (q (w 0x1c6c04587230e36 0x5c1f280470042 0x143c02b867c802f 0x11e04487b68043) (w 0x18e15785230fad 0x2262ef862d0f61 0x61428f806b0099 0x5cc39a86ba809b))) (q (q (w 0x19cc068805080d7 0x1460c286bb00d6 0x3aa035c679067d 0x8ac012409f8bb6) (w 0x1c740c286c100be 0x96000871f00ae 0x1b9202fc4990ecd 0x9638b8017004a)) (q (w 0x11e01280470e35 0x438e82af02c9 0x11c390871f0e46 0x17e000805e808f) (w 0x1c2a012c0250e35 0x165c060853103f6 0x11c01280010846 0x89c3d48722804b))))) (q (q (q (q (w 0x1c7c01280478166 0x2ee15b8728816b 0x189447b82af0e41 0x1bfc07484350146) (w 0x17c38e80bb00e6 0xca02fc0b30002 0x91a019c0db0226 0x14dc00d803f032e)) (q (w 0xb9c31387490ab2 0xcc3908523055e 0x17c21185970a62 0x5c05a871f0002) (w 0xd34238401b804a 0x180c33b869f10ea 0x189c3158411081a 0x1f8403481d711d2))) (q (q (w 0x61445d81a50a4a 0x8ec11587a90dd2 0x4fc39540258a52 0x9601280338dd6) (w 0x211c31182910025 0x233c0dd852b0942 0x1bb439787330732 0x9601280138476)) (q (w 0x1ea439284c90395 0x4c01280330002 0x4e000826b0e16 0x6dc30084cb0af1) (w 0x1cfc02c8681093e 0x6140d2852503ae 0x1b9411584b90a4e 0x96391871f044e)))) (q (q (q (w 0x1a6c01b83650e61 0x118425c85270d06 0x3741e781088067 0x1e40328019009e) (w 0x1e5433b807d0a1e 0x174431d865d0066 0x1a040db81bd0b62 0x69429281d700b2)) (q (w 0x438e85270972 0x941158013062e 0x1c8c38f86e50036 0x6638587748027) (w 0x96385877511b1 0x10c42c3827b0791 0x12c38e4033860a 0x18a40d286590fee))) (q (q (w 0x61400088bd0c4e 0x8c1a082a11102 0x1c40198239067e 0x42c787670eea) (w 0x8e46c8025062e 0x1c9438882b70e4d 0x6438587211156 0x8bc38d40198002)) (q (w 0x8c00c80010eea 0x2c39340198396 0x4c37280230032 0x5dc034400b8036) (w 0x11c0054013882a 0x17bc42340198e3e 0x6ec07484350146 0x23c3834023844e))))))) (q (q (q (q (q (q (w 0x8c2eb800f0c46 0x89c11d81bb00e6 0x23c39040238166 0x8ec2eb800f0c46) (w 0x20a007c2270376 0x175c390877500c2 0x6438f8023001e 0x16e2005c01b0016)) (q (w 0x7ac2ee88af02d6 0x23c4086802d05ea 0x15c0d28021095e 0x432007c6ff02e6) (w 0xf340c28737013e 0x614430838500ae 0x18c390401980ae 0x264005401b830a))) (q (q (w 0x20440f856c8043 0x169436a849b00fe 0x9d4339867f071e 0x1440d285250dfe) (w 0x61400c882f0156 0x4010871d00ae 0x2c2cd8039002e 0x1c8c00b801b0e2e)) (q (w 0x74150824a8033 0x2dc36a8299067e 0x1bd43e081910c7e 0x64c04886fe8037) (w 0xd8c40986d50b7e 0x87c11282290c1a 0xa2c486892505e6 0xab40578053006a)))) (q (q (q (w 0x1c740d2801b027a 0x402b871b0086 0x1bfa00dc7170b36 0x1c6c2d086d50d56) (w 0x1af431782590d8a 0x1c8429182af114e 0x2c00c87230036 0x3f200cc6e5002e)) (q (w 0x61439086ff055e 0xabc44d401b8476 0x189c3a48630803b 0x2bc47e876d002a) (w 0x1c8429282af003a 0x7a40504015830a 0x1c3c295801b002a 0x19ac02640158072))) (q (q (w 0x23ea00dc2af014e 0x16cc317824f11b6 0x1f4402680d10ce6 0x6c04480b10156) (w 0x15c0c287210dfe 0x1c5c007871c8037 0x84020807504ba 0x2c00c80390002)) (q (w 0x54020801a801f 0xe400787170e3a 0x2c00c85950002 0xd7c062400f802e) (w 0xc19f811f07fe 0x118c27684cf09de 0x227444885150e9e 0x274385804504f6))))) (q (q (q (q (w 0x108c1ae80c10a62 0x3c38d80430116 0x2c00c85950002 0x18c39140038dca) (w 0x3e3d78721030a 0x5c00786a90e35 0x1944372800b0006 0x1a2a001c00b0006)) (q (w 0x4387871d0062 0x1aa001c0030192 0x1f92005c0e900f6 0x5fc0ce400f8d6a) (w 0x15200ac3ef056a 0x3b41e34017830e 0x11e200cc0090f12 0x1434008847b06de))) (q (q (w 0x1e9c3fb827300da 0x18a406c80d70e86 0x1f94098883d0c4a 0x6ec295822b02ee) (w 0x157c0d680088023 0x6e001878d032a 0x3e200ec00301a9 0xc08340218006)) (q (w 0x9600180c28047 0x4aa016c0030221 0xc3e640318006 0xd600185f28067) (w 0x29201bc003029d 0xc01740398006 0xfe001822c805f 0x21fa014c0030051)))) (q (q (q (w 0xc0d440418006 0x11e00181b8808b 0x792025c00303a1 0xc0fc404d8006) (w 0x1460018210809f 0x5ea029c0030435 0xc08540558006 0x17e001810280b3)) (q (w 0x1f22030c0030119 0xc3c640638006 0x1ae001819a80cb 0x2e2036c0030489) (w 0xc00240718006 0x1ce0018118800b 0x24a03ac003050d 0xc07040798006))) (q (q (w 0x107c253833e8007 0x48c14a407b831a 0x16e02d888680fb 0xc0203dc7a500f5) (w 0x194c0f7863d1186 0x227c27483470bd2 0x1fdc34f84bd037a 0x10643d380950702)) (q (w 0x18ac284853f0a82 0x25c2bc86250c52 0x12e4293822b0fda 0xe4032805c80ff) (w 0x14201cc18901d2 0x16403a84f9004e 0x1b6c00a86e0804f 0x18c01f87210dd2)))))) (q (q (q (q (q (w 0x9c200ac05f0002 0xf0c06582fd050a 0xca02cc1bb078a 0xcc4299405d807e) (w 0x3a032c56f00ba 0x1c4c0cf88a10376 0x11c0258705032a 0x1bac031803900a6)) (q (w 0x1943d7872b007e 0x1ebc375400f8002 0x560318015007e 0x1e24087831107b9) (w 0x147401480210012 0x12d2010c07100b2 0xa401188b5003a 0x21c2e7401d804a))) (q (q (w 0x7400482fb0032 0x1c40108777080e 0x1c1420a85070542 0x1be40bf84610ade) (w 0x6ec01f86eb00a6 0x429984970e56 0x214442854e8013 0x20f431280490eb2)) (q (w 0xd0445086d905da 0x1fe4004800b031e 0x14c42d181bb0af6 0x439585270ade) (w 0x1bac02986f902fe 0x542998497007e 0x20940d74009801e 0xdc012815f0062)))) (q (q (q (w 0xc03a8045004e 0x24389802d01de 0x168c01f86eb00a6 0x542998531092e) (w 0xe38b856f001e 0x6c0dd80170da9 0x438e831701c6 0x1b92004c1011226)) (q (w 0x174004800b807e 0x1ed437a40098006 0x166c39085210a72 0x401a84990082) (w 0xc004800b062e 0x233437440038e36 0xc9c012811c8013 0x3a443b802b0f12))) (q (q (w 0x4c03487030816 0x1264029816d119a 0x4004803500c6 0x102c134400989be) (w 0x2e077802700a2 0xfc00180091225 0xd400584988013 0x2e02f84df0002)) (q (w 0x1b9c03f80790e01 0x233438880050016 0x2439280030456 0x43c1e440038002) (w 0x1b4001400580d6 0x1cac447857a8013 0x9a004c0090002 0x1264077805308a2))))) (q (q (q (q (w 0x10401a80630e26 0xc004800100da 0xbc04d833e8013 0x2e35480430802) (w 0x1b92007c3250439 0x1aa400140098012 0x2b403e88fa8027 0x87c17f80a90b66)) (q (w 0x20344608105034e 0x5ac34385df0e9a 0x15c30986170c32 0x1c5c37a885b0376) (w 0x34c0b88529044e 0xc390800b0026 0x8a4007880c8017 0x6ec02b81930daa))) (q (q (w 0x1094113871700ee 0x2c35486ff001f 0x1c3a005c0030012 0x1c842cf8013809a) (w 0x19a005c00b0006 0x186c33b86c906d6 0x216c06982a70c26 0x89c37f82b308c2)) (q (w 0x2438b85290a72 0x204c037833e802b 0x2400a816d0532 0x1aa402185a10016) (w 0x5400540178006 0x5c00380030d52 0xa003c0090202 0xc3548007001e)))) (q (q (q (w 0xc2d080130012 0x89c46680078e3e 0x1c842ce804d0e1e 0x21b438e40038006) (w 0x400180070456 0x1c8c01e87168007 0x1cc37240078006 0x1c6c01f80030e46)) (q (w 0xc39140098e3e 0x4e03086e48017 0x120a00ac0090016 0x1bfc3a78903096e) (w 0x6ec211800f00b2 0xc5c113870f08c2 0x2c2cc8015000e 0x24005804f0012))) (q (q (w 0xc9c08e40078e3e 0x1de400280e900aa 0x440e980530dfe 0x67c38d80350e2e) (w 0x1484113849d0ab6 0x1b9401987750e42 0x244c003822b0e46 0x4c39140058006)) (q (w 0x1c6a002c003000a 0x1bfa004c005007e 0x7c02d86f500f6 0x1c3c0dd800d0e42) (w 0x165c01d804f0f8e 0x89c38b80010012 0x137c00281010e46 0x1b92002c003000e))))))))) (q (w 0x126438d803f006a 0x137c00283170002 0x1a643914009800e 0xc5c00084990012) (w 0xc00384df000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h20 h28 h31 h32 h42 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2739497 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1128,Z2371,Z3524⟩,⟨Z335,(R Z1391 u123 123),Z2630,Z3784⟩,⟨Z565,(R (R Z1787 u33 33) u43 43),(R u57 Z2918 57),Z3972⟩,⟨(R u32 Z794 32),(R u101 Z2000 101),Z3246,(R u32 Z794 32)⟩⟩,⟨⟨(R u65 Z64 65),(R u20 Z1189 20),(R u107 Z2413 107),Z3602⟩,⟨(R u65 Z437 65),Z1500,(R u50 Z2766 50),Z3830⟩,⟨(R Z617 u108 108),(R Z1844 u52 52),(R u57 (R u50 Z2951 50) 57),(R (R Z4122 u42 42) u106 106)⟩,⟨(R u50 (R u20 Z896 20) 50),Z2047,(R u124 Z3307 124),(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),Z2444,Z3651⟩,⟨Z497,Z1536,Z2815,Z3881⟩,⟨Z690,Z1905,(R u57 Z3118 57),Z690⟩,⟨Z956,(R u107 Z2211 107),Z3339,Z956⟩⟩,⟨⟨Z180,(R Z1336 u122 122),(R u57 (R u50 Z2490 50) 57),Z3745⟩,⟨Z541,(R Z1600 u96 96),Z2863,Z3924⟩,⟨Z763,Z1957,Z3187,Z763⟩,⟨(R u85 Z1060 85),(R u101 Z2322 101),Z3439,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R Z2380 u106 106),Z3566⟩,⟨(R Z352 u69 69),(R u124 Z1430 124),(R Z2642 u123 123),Z3792⟩,⟨(R Z589 u28 28),(R u107 Z1799 107),(R u57 Z2923 57),Z3980⟩,⟨Z804,Z2022,(R Z3260 u123 123),Z804⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u20 Z1199 20) 32),Z2417,Z3616⟩,⟨Z460,Z1507,(R u50 Z2771 50),Z3854⟩,⟨(R Z640 u5 5),(R Z1865 u108 108),(R u57 Z3012 57),Z4139⟩,⟨(R u50 Z901 50),Z2051,Z3319,(R u50 Z901 50)⟩⟩,⟨⟨(R u20 Z147 20),(R u121 Z1271 121),(R Z2459 u64 64),Z3656⟩,⟨(R Z510 u106 106),Z1546,(R Z2832 u53 53),Z3886⟩,⟨Z705,(R u37 Z1909 37),(R u121 Z3138 121),Z705⟩,⟨Z981,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3395,Z981⟩⟩,⟨⟨(R Z190 u84 84),(R Z1340 u122 122),(R (R u50 Z2562 50) u52 52),Z3758⟩,⟨(R u107 Z545 107),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2884 u52 52) u64 64),Z3933⟩,⟨Z775,(R u37 Z1961 37),(R Z3207 u122 122),Z775⟩,⟨Z1076,Z2333,Z3456,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),Z2390,Z3572⟩,⟨Z400,(R u21 Z1452 21),(R u124 Z2678 124),Z3820⟩,⟨Z594,(R u107 Z1809 107),(R u57 Z2929 57),Z4056⟩,⟨Z810,Z2030,Z3292,Z810⟩⟩,⟨⟨(R u1 Z92 1),Z1218,(R u107 Z2425 107),Z3620⟩,⟨Z473,(R u32 Z1514 32),Z2795,Z3873⟩,⟨Z648,(R Z1870 u108 108),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4163⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),Z2055,Z3323,(R (R (R Z933 u81 81) u84 84) u114 114)⟩⟩,⟨⟨Z156,(R Z1309 u28 28),Z2471,Z3663⟩,⟨Z517,(R Z1552 u96 96),Z2841,Z3902⟩,⟨Z721,(R u37 Z1915 37),Z3158,Z721⟩,⟨(R u20 Z990 20),(R u37 Z2278 37),Z3424,(R u20 Z990 20)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1362 u28 28) u31 31),(R (R u50 Z2567 50) u52 52),Z3763⟩,⟨Z550,Z1712,Z2893,Z3945⟩,⟨(R u32 Z783 32),(R u37 Z1972 37),(R Z3232 u64 64),(R u32 Z783 32)⟩,⟨(R u21 Z1085 21),(R Z2352 u42 42),Z3509,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2402,Z3578⟩,⟨Z404,(R u85 Z1481 85),(R (R Z2696 u84 84) u114 114),Z3826⟩,⟨(R Z613 u108 108),Z1822,(R u121 Z2942 121),Z4105⟩,⟨Z818,Z2043,Z3298,Z818⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2432,Z3641⟩,⟨Z486,Z1519,Z2811,Z3877⟩,⟨(R Z669 u69 69),(R u101 Z1889 101),(R u57 Z3106 57),(R Z669 u69 69)⟩,⟨(R u20 Z944 20),Z2061,Z3331,(R u20 Z944 20)⟩⟩,⟨⟨Z172,Z1313,Z2485,Z3670⟩,⟨Z529,Z1596,(R Z2855 u117 117),Z3914⟩,⟨(R Z749 u31 31),(R u101 Z1935 101),(R Z3181 u64 64),(R Z749 u31 31)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z2310 101),Z3433,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨Z291,(R (R Z1366 u28 28) u31 31),(R Z2616 u52 52),Z3778⟩,⟨(R u107 Z556 107),Z1751,Z2911,Z3957⟩,⟨(R u32 Z789 32),(R u101 Z1987 101),(R (R Z3236 u31 31) u64 64),(R u32 Z789 32)⟩,⟨(R u85 Z1108 85),Z2359,Z3515,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1129,Z2375,Z3525⟩,⟨Z336,(R Z1393 u123 123),Z2636,Z3786⟩,⟨Z566,(R (R Z1791 u33 33) u43 43),(R u57 Z2919 57),Z3974⟩,⟨Z795,Z2011,Z3247,Z795⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1191 32),(R u107 Z2414 107),Z3613⟩,⟨(R u65 Z443 65),(R u32 Z1501 32),Z2767,Z3832⟩,⟨Z621,Z1847,(R u57 Z2953 57),(R (R Z4123 u42 42) u106 106)⟩,⟨(R u20 Z897 20),Z2048,(R Z3314 u96 96),(R u20 Z897 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),Z2448,Z3652⟩,⟨Z499,Z1543,Z2823,Z3882⟩,⟨Z694,(R u37 Z1906 37),(R u57 Z3124 57),Z694⟩,⟨(R Z962 u17 17),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3341,(R Z962 u17 17)⟩⟩,⟨⟨Z182,(R Z1337 u122 122),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3746⟩,⟨(R u107 Z542 107),(R Z1603 u96 96),Z2869,Z3928⟩,⟨Z771,Z1958,Z3188,Z771⟩,⟨(R u85 Z1062 85),Z2325,Z3445,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),Z2382,Z3568⟩,⟨Z353,(R u124 Z1436 124),(R Z2644 u123 123),Z3810⟩,⟨(R Z590 u28 28),(R u107 Z1800 107),(R u57 Z2925 57),Z4034⟩,⟨Z805,Z2025,(R Z3262 u123 123),Z805⟩⟩,⟨⟨(R u65 Z70 65),(R u32 (R u20 Z1200 20) 32),Z2418,Z3617⟩,⟨Z462,(R u32 Z1511 32),(R Z2777 u53 53),Z3861⟩,⟨(R Z644 u5 5),(R Z1866 u108 108),(R u57 Z3014 57),Z4150⟩,⟨(R u50 Z903 50),Z2052,Z3320,(R u50 Z903 50)⟩⟩,⟨⟨(R u20 Z149 20),(R u121 Z1277 121),(R Z2460 u64 64),Z3658⟩,⟨Z512,(R Z1547 u96 96),Z2837,Z3895⟩,⟨Z718,(R u37 Z1910 37),(R u121 Z3143 121),Z718⟩,⟨Z982,(R (R u107 Z2222 107) u123 123),Z3397,Z982⟩⟩,⟨⟨(R Z191 u84 84),Z1341,(R (R u50 Z2563 50) u52 52),Z3759⟩,⟨Z546,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2885 u52 52) u64 64),Z3936⟩,⟨Z776,(R u37 Z1962 37),(R Z3209 u122 122),Z776⟩,⟨(R u21 Z1078 21),Z2343,Z3467,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),Z2391,Z3574⟩,⟨Z401,(R u21 Z1467 21),Z2679,Z3823⟩,⟨Z597,(R u107 Z1811 107),(R u121 Z2939 121),Z4061⟩,⟨Z812,Z2031,Z3293,Z812⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R u107 Z2426 107),Z3632⟩,⟨Z476,(R u32 Z1515 32),Z2799,Z3874⟩,⟨Z654,(R u37 Z1875 37),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4164⟩,⟨Z936,Z2056,Z3325,Z936⟩⟩,⟨⟨(R u20 Z158 20),(R Z1310 u28 28),(R Z2482 u108 108),Z3665⟩,⟨Z518,Z1591,Z2849,Z3906⟩,⟨Z723,(R u101 Z1932 101),Z3178,Z723⟩,⟨(R u20 Z995 20),(R u37 Z2285 37),Z3427,(R u20 Z995 20)⟩⟩,⟨⟨Z284,(R (R Z1363 u28 28) u31 31),Z2594,Z3764⟩,⟨(R u107 Z551 107),(R u50 Z1724 50),Z2908,Z3949⟩,⟨Z784,(R u37 Z1973 37),(R (R Z3233 u31 31) u64 64),Z784⟩,⟨(R u85 Z1103 85),(R Z2354 u42 42),Z3510,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1171 85),(R u107 Z2409 107),Z3579⟩,⟨Z405,(R u85 Z1487 85),Z2753,Z3827⟩,⟨(R Z614 u108 108),Z1833,(R u121 Z2943 121),(R (R Z4115 u42 42) u106 106)⟩,⟨Z821,Z2044,(R u124 Z3301 124),Z821⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1239 57),Z2435,Z3644⟩,⟨Z488,Z1525,Z2812,Z3878⟩,⟨(R Z670 u69 69),(R u101 Z1891 101),(R u57 Z3111 57),(R Z670 u69 69)⟩,⟨(R u20 Z945 20),(R u57 Z2083 57),Z3333,(R u20 Z945 20)⟩⟩,⟨⟨Z174,(R Z1314 u28 28),(R Z2486 u108 108),Z3694⟩,⟨(R Z534 u43 43),Z1597,(R Z2856 u117 117),Z3918⟩,⟨Z751,(R u101 Z1938 101),(R Z3182 u64 64),Z751⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z2311 101),Z3434,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z1373,(R Z2618 u52 52),Z3780⟩,⟨(R u107 Z557 107),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2914 57),Z3959⟩,⟨Z790,(R u101 Z1995 101),Z3240,Z790⟩,⟨(R u85 Z1109 85),Z2365,Z3519,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1130 21),(R Z2376 u106 106),Z3563⟩,⟨Z344,Z1423,Z2639,Z3787⟩,⟨(R Z586 u28 28),(R u107 Z1796 107),(R u57 Z2920 57),Z3977⟩,⟨(R u32 Z796 32),Z2016,(R Z3258 u123 123),(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 (R u20 Z1193 20) 32),(R u107 Z2415 107),Z3614⟩,⟨Z455,(R u32 Z1503 32),Z2768,Z3835⟩,⟨Z622,Z1850,(R u57 (R u50 Z2955 50) 57),Z4134⟩,⟨(R u50 (R u20 Z898 20) 50),Z2049,Z3317,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),Z2457,Z3653⟩,⟨Z502,Z1544,Z2824,Z3883⟩,⟨Z697,(R u37 Z1907 37),(R u121 Z3132 121),Z697⟩,⟨Z979,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3378,Z979⟩⟩,⟨⟨Z185,(R Z1338 u122 122),(R u50 Z2551 50),Z3747⟩,⟨Z543,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2881 u52 52) u64 64),(R (R Z3929 u42 42) u106 106)⟩,⟨Z772,(R u37 Z1959 37),(R Z3205 u122 122),Z772⟩,⟨(R u85 Z1066 85),Z2329,Z3446,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1157 85),Z2385,Z3569⟩,⟨Z378,(R (R Z1441 u84 84) u96 96),(R Z2645 u123 123),Z3816⟩,⟨(R Z591 u28 28),Z1801,(R u57 Z2927 57),(R (R Z4039 u42 42) u106 106)⟩,⟨Z807,Z2028,(R Z3263 u123 123),Z807⟩⟩,⟨⟨Z87,(R u20 Z1201 20),(R u107 Z2420 107),Z3618⟩,⟨Z470,(R u32 Z1512 32),Z2793,Z3866⟩,⟨Z645,(R Z1868 u108 108),(R u124 Z3096 124),Z4152⟩,⟨Z926,Z2053,Z3321,Z926⟩⟩,⟨⟨Z150,Z1288,(R Z2461 u64 64),Z3660⟩,⟨Z513,(R Z1549 u96 96),Z2839,Z3896⟩,⟨Z719,(R u37 Z1911 37),(R u121 Z3144 121),Z719⟩,⟨(R (R Z983 u81 81) u84 84),Z2241,Z3412,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z1355,(R (R u50 Z2564 50) u52 52),Z3760⟩,⟨(R u107 Z547 107),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2886,Z3939⟩,⟨Z777,(R u37 Z1969 37),(R Z3210 u122 122),Z777⟩,⟨(R u21 Z1080 21),Z2344,Z3500,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1168 85),Z2392,Z3575⟩,⟨Z402,(R Z1470 u31 31),(R u124 Z2681 124),Z3824⟩,⟨Z599,(R Z1814 u97 97),(R u121 Z2940 121),Z4063⟩,⟨Z814,Z2034,(R u124 Z3295 124),Z814⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1229 u84 84) u96 96),(R u107 Z2427 107),Z3635⟩,⟨(R Z481 u42 42),(R u32 Z1516 32),(R (R Z2802 u114 114) u117 117),Z3875⟩,⟨Z657,(R u37 Z1879 37),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z657⟩,⟨(R u20 Z941 20),Z2057,Z3327,(R u20 Z941 20)⟩⟩,⟨⟨(R u20 Z160 20),(R Z1311 u28 28),(R Z2483 u108 108),Z3666⟩,⟨Z520,Z1592,Z2850,(R (R Z3907 u42 42) u106 106)⟩,⟨Z724,(R u101 Z1933 101),(R Z3179 u64 64),Z724⟩,⟨(R u20 Z1001 20),(R u37 Z2296 37),Z3430,(R u20 Z1001 20)⟩⟩,⟨⟨Z287,(R (R Z1364 u28 28) u31 31),Z2613,Z3775⟩,⟨(R u107 Z554 107),(R u50 Z1728 50),Z2909,(R (R Z3950 u42 42) u106 106)⟩,⟨(R u32 Z785 32),(R u101 Z1985 101),(R (R Z3234 u31 31) u64 64),(R u32 Z785 32)⟩,⟨(R u85 Z1104 85),(R Z2355 u42 42),Z3512,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1182,Z2411,Z3589⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),(R u50 Z2764 50),Z3828⟩,⟨(R Z615 u108 108),(R Z1842 u52 52),(R u121 Z2944 121),(R (R Z4117 u42 42) u106 106)⟩,⟨(R Z824 u96 96),Z2045,(R u124 Z3302 124),(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2437,Z3645⟩,⟨Z491,Z1532,Z2813,Z3879⟩,⟨Z671,(R u101 Z1895 101),(R u57 Z3112 57),Z671⟩,⟨(R u20 Z946 20),(R u121 (R u107 Z2102 107) 121),Z3334,(R u20 Z946 20)⟩⟩,⟨⟨Z176,Z1315,(R Z2487 u108 108),Z3726⟩,⟨(R Z538 u43 43),Z1598,(R Z2858 u117 117),Z3919⟩,⟨Z756,(R u101 Z1939 101),(R Z3184 u64 64),Z756⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z2313 101),Z3436,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨Z333,(R Z1389 u123 123),(R Z2619 u52 52),Z3782⟩,⟨(R u107 Z558 107),Z1765,(R u57 Z2915 57),Z3960⟩,⟨(R u32 Z791 32),(R u101 Z1996 101),Z3241,(R u32 Z791 32)⟩,⟨(R u85 Z1110 85),Z2369,Z3521,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R Z2377 u106 106),Z3564⟩,⟨(R Z349 u69 69),(R u124 Z1424 124),(R Z2641 u123 123),Z3789⟩,⟨(R Z588 u28 28),Z1797,(R u57 Z2922 57),Z3979⟩,⟨(R u32 Z797 32),Z2019,(R Z3259 u123 123),(R u32 Z797 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1197 32),Z2416,Z3615⟩,⟨Z459,(R u32 Z1504 32),(R u50 Z2770 50),Z3841⟩,⟨Z624,Z1854,(R u57 Z3010 57),Z4137⟩,⟨(R u50 (R u20 Z899 20) 50),Z2050,Z3318,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),(R Z2458 u64 64),Z3654⟩,⟨(R Z507 u106 106),Z1545,(R Z2829 u53 53),Z3885⟩,⟨Z700,(R u37 Z1908 37),(R u121 Z3137 121),Z700⟩,⟨Z980,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3384,Z980⟩⟩,⟨⟨(R Z188 u84 84),(R Z1339 u122 122),(R u50 Z2560 50),Z3756⟩,⟨Z544,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2883 u64 64),Z3931⟩,⟨Z773,(R u37 Z1960 37),(R Z3206 u122 122),Z773⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2332,Z3449,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1159 85),Z2386,Z3570⟩,⟨Z379,Z1447,(R Z2646 u123 123),Z3817⟩,⟨Z592,(R u107 Z1808 107),(R u57 Z2928 57),(R (R Z4054 u42 42) u106 106)⟩,⟨Z808,Z2029,(R u124 Z3291 124),Z808⟩⟩,⟨⟨Z88,(R u32 Z1202 32),(R u107 Z2421 107),Z3619⟩,⟨Z471,(R u32 Z1513 32),Z2794,Z3868⟩,⟨Z647,(R Z1869 u108 108),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4153⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2054,Z3322,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u20 Z155 20),Z1305,Z2469,Z3661⟩,⟨Z515,(R Z1550 u96 96),Z2840,Z3897⟩,⟨Z720,(R u37 Z1913 37),(R Z3155 u117 117),Z720⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R Z2244 u42 42) u43 43) u60 60),Z3417,(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨(R Z193 u84 84),Z1361,(R (R u50 Z2565 50) u52 52),Z3762⟩,⟨(R u107 Z548 107),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2892,Z3940⟩,⟨(R u32 Z780 32),(R u37 Z1970 37),Z3211,(R u32 Z780 32)⟩,⟨(R u21 Z1083 21),Z2345,Z3508,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1169 85),Z2398,Z3577⟩,⟨Z403,(R u85 Z1475 85),(R u124 Z2690 124),Z3825⟩,⟨Z612,Z1818,(R u121 Z2941 121),(R (R Z4103 u42 42) u106 106)⟩,⟨Z816,Z2042,(R u124 Z3296 124),Z816⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1230 u84 84) u96 96),Z2428,Z3639⟩,⟨(R Z484 u42 42),Z1518,Z2806,Z3876⟩,⟨(R Z665 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3105,(R Z665 u69 69)⟩,⟨(R u20 Z943 20),Z2060,Z3328,(R u20 Z943 20)⟩⟩,⟨⟨(R u20 Z161 20),(R Z1312 u28 28),(R Z2484 u108 108),Z3668⟩,⟨Z524,Z1595,Z2851,Z3909⟩,⟨(R Z747 u31 31),(R u101 Z1934 101),(R Z3180 u64 64),(R Z747 u31 31)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z2304 101),Z3432,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨Z288,(R Z1365 u28 28),(R Z2615 u52 52),Z3776⟩,⟨Z555,(R (R Z1734 u33 33) u42 42),Z2910,Z3952⟩,⟨(R u32 Z787 32),(R u101 Z1986 101),(R (R Z3235 u31 31) u64 64),(R u32 Z787 32)⟩,⟨(R u85 Z1107 85),Z2358,Z3514,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u20 Z1187 20) 32),Z2412,Z3591⟩,⟨(R u65 Z434 65),Z1496,(R u50 Z2765 50),Z3829⟩,⟨(R Z616 u108 108),(R Z1843 u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4120 u42 42) u106 106)⟩,⟨Z883,Z2046,Z3304,Z883⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2439,Z3649⟩,⟨Z496,Z1533,Z2814,Z3880⟩,⟨Z688,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3117 57),Z688⟩,⟨Z954,(R u121 (R u107 Z2106 107) 121),Z3337,Z954⟩⟩,⟨⟨Z178,Z1325,Z2488,Z3742⟩,⟨Z539,Z1599,Z2859,Z3923⟩,⟨Z760,(R u101 Z1940 101),Z3186,Z760⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2317 101),Z3437,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z334,(R Z1390 u123 123),Z2626,Z3783⟩,⟨Z559,Z1775,(R u57 Z2916 57),(R (R Z3970 u42 42) u106 106)⟩,⟨(R u32 Z793 32),(R u101 Z1998 101),Z3245,(R u32 Z793 32)⟩,⟨(R u85 Z1111 85),Z2370,Z3522,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
