import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2752312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597620) (lf 57349) (lf 57349)) (lf 57727649128487) (lf 22817570836) (lf 3178773)) (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 97318390276241) (lf 57731273482279) (lf 3195211)) (node (lf 17044108140563) (lf 140200551833759) (lf 62129856897071) (lf 3391859)) (node (lf 8191210140627843104910) (lf 1695949) (lf 17249001705) (lf 1278048))) (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 14967070931) (lf 3326245)) (node (lf 95118293082253) (lf 99517749035156) (lf 8781695141208057757862) (lf 3408215)) (node (lf 100615985504407) (lf 1614019) (lf 9372026984762365821102) (lf 3441023)) (node (lf 88521357598865) (lf 12249124497688531337228) (lf 17114816699) (lf 10604019742))) (node (node (node (lf 2617319431) (lf 1597547) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 53332689936415) (lf 3227955)) (node (lf 97317584773263) (lf 105015642742935) (lf 13282160193960214593576) (lf 3514795)) (node (lf 119307280507029) (lf 56630151028807) (lf 9445818464107210014928) (lf 9664495632)) (node (lf 95119098552453) (lf 13893165199) (lf 9445881521099733975230) (lf 13423108168))) (node (node (node (lf 13745036271623) (lf 15435874390) (lf 13745036271623) (lf 13745036271623)) (lf 11745419407) (lf 1585320401457250336) (lf 3506497)) (node (lf 14161240211) (lf 1126004372998078618) (lf 1007723) (lf 3211625)) (node (lf 981886983818403986) (lf 12101532530700077023300) (lf 2023651) (lf 10201333784)) (node (lf 100617059377319) (lf 132505178595529) (lf 3449251) (lf 17046986878)))) (node (node (node (node (lf 9518817198302440767492) (lf 1474660) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582308) (lf 1540282755446259734) (lf 3408153)) (node (node (lf 110512261111943) (lf 16107044971) (lf 110512261111943) (lf 110512261111943)) (lf 797232803100295312) (lf 61029808365639) (lf 3342667)) (node (lf 30238650343447) (lf 516153) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 18144022437905) (lf 1695939) (lf 17248887001) (lf 16107405424))) (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 876591) (lf 14832845004) (lf 3375401)) (node (lf 9961593097067841052678) (lf 1098977826827436180) (lf 1908841) (lf 3539287)) (node (lf 711652314142883974) (lf 1613893) (lf 62129454063665) (lf 83572547584016)) (node (lf 319523) (lf 14832738501) (lf 25502367852) (lf 131951999451166))) (node (node (node (lf 4765048839) (lf 17046683715) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 69825364418639) (lf 3408183)) (node (lf 6493974569610265067656) (lf 1107986125593821334) (lf 15638257865) (lf 3375461)) (node (lf 119307280490633) (lf 56630687883271) (lf 9445818464106941382832) (lf 139647641436176)) (node (lf 810742502000967812) (lf 53331750412361) (lf 17249067249) (lf 1335392))) (node (node (node (lf 13745036271621) (lf 17046683734) (lf 13745036271621) (lf 13745036271621)) (lf 8781505959783715618958) (lf 6913040483) (lf 3227973)) (node (lf 1677893637) (lf 8523341879) (lf 2056427) (lf 3342701)) (node (lf 720662262378037388) (lf 119311039013063) (lf 2056371) (lf 15771828248)) (node (lf 127005875314855) (lf 114912724066449) (lf 3547567) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 16107602032) (lf 1597573) (lf 1597573)) (lf 89464347826477860678565896) (lf 14564262040) (lf 3522841)) (node (node (lf 110511187370117) (lf 139654083887216) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 13208337187768711561254) (lf 3342673)) (node (lf 47832447000599) (lf 466993) (lf 132507192058063) (lf 3416479)) (node (lf 6509830175) (lf 1925339) (lf 135256306680024) (lf 92369580261406))) (node (node (node (lf 13221568645) (lf 1597526) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1826911) (lf 3506473)) (node (lf 96217938927759) (lf 34638307680279) (lf 62129454243913) (lf 3211615)) (node (lf 13745439023113) (lf 4899512325) (lf 13577312605488242360368) (lf 10939924496)) (node (lf 1368227) (lf 7449731143) (lf 1720444884831944766) (lf 1474595))) (node (node (node (lf 11208302727) (lf 13422592072) (lf 11208302727) (lf 11208302727)) (lf 4228243471) (lf 105785658223678075989245982) (lf 3522871)) (node (lf 7674638256168252833928) (lf 3825655833) (lf 16175145129) (lf 3506533)) (node (lf 972861642219094152) (lf 127007486189767) (lf 811059) (lf 10939990040)) (node (lf 56628003282983) (lf 62128917192781) (lf 3227907) (lf 15436374118))) (node (node (node (lf 40134925950981) (lf 1925216) (lf 40134925950981) (lf 40134925950981)) (lf 3288719377) (lf 59930162274341) (lf 3293511)) (node (lf 99516339626131) (lf 69823216672815) (lf 7584194637) (lf 3375473)) (node (lf 105014032031887) (lf 7969930299079227113608) (lf 9224480056518695862450) (lf 1277987)) (node (lf 6715398561535624495238) (lf 941365585509941392) (lf 3178761) (lf 11275108392)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 14967087323) (lf 3293473)) (node (lf 110512261177481) (lf 12148170899) (lf 127008828350631) (lf 3473749)) (node (lf 84023517546408279781031942) (lf 1597507) (lf 140203773452495) (lf 3539325)) (node (lf 6509830161) (lf 7315529805) (lf 1040507) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 1597540) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 53332690001999) (lf 3260715)) (node (lf 44533509398537) (lf 11437233557518980268054) (lf 62129454227497) (lf 3408225)) (node (lf 10330428900450345598996) (lf 112713432342661) (lf 141303419363505) (lf 13087408144)) (node (lf 55528088969221) (lf 16040730831) (lf 141304358953199) (lf 548899))) (node (node (node (lf 13355901063) (lf 131954818023496) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 122610177917086) (lf 3375425)) (node (lf 10134659219) (lf 12819325083) (lf 1925227) (lf 3424615)) (node (lf 155037179559963) (lf 1035941177349128326) (lf 2007267) (lf 10201096216)) (node (lf 30239724199943) (lf 62127843385361) (lf 3318163) (lf 1925283))) (node (node (node (lf 40134926082057) (lf 876644) (lf 40134926082057) (lf 40134926082057)) (lf 7583703057) (lf 13134568224772871192612) (lf 3424585)) (node (lf 99516339626117) (lf 140200551866551) (lf 130307833036972) (lf 3482023)) (node (lf 122608365592719) (lf 8560262142083443753096) (lf 2023607) (lf 12215091254)) (node (lf 1384489) (lf 14698569875) (lf 3293455) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 13423247432) (lf 286725) (lf 286725)) (lf 31339370061861) (lf 22817570836) (lf 3227925)) (node (node (lf 110510650499207) (lf 15772467302) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833321) (lf 61029942616135) (lf 3244363)) (node (lf 30238247673875) (lf 140200551768223) (lf 69826572574799) (lf 3506547)) (node (lf 8191210140627843072142) (lf 1679555) (lf 17249001689) (lf 1278052))) (node (node (node (lf 2483101701) (lf 12214689846) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 14967070875) (lf 3227943)) (node (lf 112710479126669) (lf 134152566751396) (lf 9076843046387410583718) (lf 3424599)) (node (lf 100615582834823) (lf 1630403) (lf 1974385) (lf 3473791)) (node (lf 88521223381137) (lf 14027432133) (lf 16846119099) (lf 126454441230366))) (node (node (node (lf 4764803079) (lf 1925315) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 69825498701855) (lf 3277107)) (node (lf 114909770817679) (lf 855784546461073558) (lf 16175145191) (lf 3539297)) (node (lf 119307817394327) (lf 56630687899719) (lf 9445818464107210014896) (lf 126453501706256)) (node (lf 99517145063557) (lf 16040714383) (lf 9445881521099197104318) (lf 704547))) (node (node (node (lf 22541666164743) (lf 876630) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 1585320401457250336) (lf 3522881)) (node (lf 7748434236364146507923) (lf 1564735) (lf 1941739) (lf 3228009)) (node (lf 981886983952621714) (lf 12101532526851584983048) (lf 2023635) (lf 10201366552)) (node (lf 96218610196615) (lf 114912858284177) (lf 3457285) (lf 12080971816)))) (node (node (node (node (lf 1106053) (lf 15436513382) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 188022797295638) (lf 3424537)) (node (node (lf 84122371432581) (lf 16108052592) (lf 84122371432581) (lf 84122371432581)) (lf 1080961229026328744) (lf 61029808136231) (lf 3457357)) (node (lf 47830836387863) (lf 516145) (lf 110621361578709332567638062) (lf 3219847)) (node (lf 2214846489) (lf 1794255) (lf 1153056760913527000) (lf 17046929534))) (node (node (node (lf 78582687194285503361908741) (lf 13422362691) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 163834346455074) (lf 14832844956) (lf 3408169)) (node (lf 9961593105864873598982) (lf 134152566636692) (lf 62129454243941) (lf 3359067)) (node (lf 819738705199775878) (lf 5167980613) (lf 13577312605488510992464) (lf 10470162448)) (node (lf 417827) (lf 6376005711) (lf 2089087) (lf 139648580960286))) (node (node (node (lf 79187223900077411688054791) (lf 17047249022) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7449485359) (lf 52232641437727) (lf 3424567)) (node (lf 7674566190327676371080) (lf 1107989974220062870) (lf 15638257833) (lf 3391845)) (node (lf 720660063086346376) (lf 98530627489893313900199942) (lf 9445818463007429755056) (lf 10470227992)) (node (lf 1368103) (lf 62128917192783) (lf 17249059056) (lf 819235))) (node (node (node (lf 22541129293829) (lf 819296) (lf 22541129293829) (lf 22541129293829)) (lf 1450033) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 1243006692703223812) (lf 4228243487) (lf 1941613) (lf 3211631)) (node (lf 990879889489084564) (lf 119310502125705) (lf 1859795) (lf 131951596797976)) (node (lf 127004935774343) (lf 132505178579089) (lf 3358983) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 17047126142) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 1794139) (lf 3244315)) (node (lf 110512261111941) (lf 1378131176212152338) (lf 13208364209916567142438) (lf 3375445)) (node (lf 47832446984211) (lf 466977) (lf 132507192058031) (lf 3441021)) (node (lf 2214797329) (lf 1053962173398220994) (lf 140753999036632) (lf 12080889886))) (node (node (node (lf 11074117765) (lf 786499) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 53332690034775) (lf 3522857)) (node (lf 113810124972175) (lf 34638307581975) (lf 62129454243881) (lf 3318163)) (node (lf 18143619751945) (lf 6778626117) (lf 13577312604388730732592) (lf 92368640737296)) (node (lf 1466531) (lf 7449862223) (lf 1720444884026638398) (lf 1474723))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 140202699612319) (lf 3277119)) (node (lf 1543675923) (lf 31339772715033) (lf 132506789159081) (lf 3539301)) (node (lf 972865490711134344) (lf 127007083520135) (lf 203417839222834) (lf 92369177608216)) (node (lf 30239321546759) (lf 53331750395921) (lf 3252619) (lf 876579))) (node (node (node (lf 22541666230281) (lf 16107044960) (lf 22541666230281) (lf 22541666230281)) (lf 7583703087) (lf 13134568226422340206660) (lf 3342663)) (node (lf 86321931657349) (lf 69823216672799) (lf 7315693645) (lf 3408241)) (node (lf 122606218076303) (lf 8560226109437932765320) (lf 2007221) (lf 1335452)) (node (lf 8486322024707362447522) (lf 1080978823360118928) (lf 3211529) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 12214517814) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 14832853203) (lf 3178789)) (node (lf 110512261243017) (lf 12550856883) (lf 131407143297191) (lf 3490133)) (node (lf 87421443301523) (lf 565315) (lf 140203773452463) (lf 3359103)) (node (lf 10625756950164884619280) (lf 5436448781) (lf 1007707) (lf 109961766567966))) (node (node (node (lf 7231862348606289805445) (lf 15435874371) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 69825498701911) (lf 3309867)) (node (lf 82209907429036952849072140) (lf 11437260579666835849238) (lf 57731139051561) (lf 3440993)) (node (lf 10330428896601853558792) (lf 112163408068740) (lf 141303419314385) (lf 109960827043856)) (node (lf 1315073083908046852) (lf 14027448463) (lf 141304358887615) (lf 1597475))) (node (node (node (lf 13356032135) (lf 139651399532616) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 53332689952801) (lf 3408193)) (node (lf 14161191059) (lf 16845889723) (lf 893035) (lf 3457383)) (node (lf 87421711769747) (lf 1646665) (lf 2007251) (lf 13087473688)) (node (lf 56628540203047) (lf 62128917192721) (lf 3326211) (lf 16107044899))) (node (node (node (lf 79791760533807327459983364) (lf 1925220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318524493969) (lf 13134568226422339960868) (lf 3457353)) (node (lf 702645114753925252) (lf 140200551866527) (lf 1957999) (lf 3506545)) (node (lf 7010483411371519295630) (lf 745549) (lf 17114783975) (lf 1597596)) (node (lf 26940786663461) (lf 119860928987282) (lf 3326223) (lf 139649252048936))))) (node (node (node (node (node (lf 155655) (lf 1474646) (lf 155655) (lf 155655)) (lf 57727649128457) (lf 52232641372183) (lf 3277079)) (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 132503030833297) (lf 61029942616103) (lf 3260747)) (node (lf 47830433718291) (lf 1144019321196298414) (lf 69826438291535) (lf 3252619)) (node (lf 8191210140077751713934) (lf 1794253) (lf 17248985321) (lf 15436316774))) (node (node (node (lf 4630585349) (lf 15772074038) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 14698569883) (lf 3309863)) (node (lf 95118293049477) (lf 134152566751380) (lf 9076870068535266164902) (lf 3473751)) (node (lf 100615985488019) (lf 1728707) (lf 62129856946257) (lf 3506559)) (node (lf 1335331) (lf 14832771277) (lf 1144052309766652090) (lf 10604077086))) (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 69825364451415) (lf 3309875)) (node (lf 114908697043081) (lf 1107989974220161190) (lf 132506789404873) (lf 3228003)) (node (lf 119307280507017) (lf 47833655336967) (lf 8892402629997261095088) (lf 15771762704)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 9445881518900173848766) (lf 1335382))) (node (node (node (lf 40133852209159) (lf 1925206) (lf 40133852209159) (lf 40133852209159)) (lf 16040583343) (lf 193520556703776) (lf 3547567)) (node (lf 1220629) (lf 4228309039) (lf 1958123) (lf 3342697)) (node (lf 121506840682651) (lf 12101532530700077023240) (lf 2023603) (lf 126454038577176)) (node (lf 127005338443943) (lf 132505178595473) (lf 3482023) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 1474667) (lf 1204357) (lf 1204357)) (lf 89464347826474012186542088) (lf 188022327394326) (lf 3473689)) (node (node (lf 110510650499205) (lf 17046683755) (lf 110510650499205) (lf 110510650499205)) (lf 1080961229026328720) (lf 13208364209916567371846) (lf 3178833)) (node (lf 30238247673863) (lf 516129) (lf 110621361574202983892762670) (lf 3375485)) (node (lf 53328528793625) (lf 1925327) (lf 140753999134952) (lf 10603487262))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 121510666272924) (lf 3424553)) (node (lf 87420906365063) (lf 1499191) (lf 57731273498697) (lf 3391835)) (node (lf 1253401) (lf 55530505183301) (lf 13577312605488510992432) (lf 86871082516496)) (node (lf 811043) (lf 7449747535) (lf 1720444884832075870) (lf 11274616867))) (node (node (node (lf 9597689991) (lf 13422477384) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 69825364418591) (lf 3473719)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 128108608430249) (lf 3424613)) (node (lf 7969714099905612644488) (lf 98531217785703672605851654) (lf 1007715) (lf 86871619387416)) (node (lf 30239724216359) (lf 53331750412305) (lf 3162371) (lf 1335396))) (node (node (node (lf 22541666164741) (lf 15435874400) (lf 22541666164741) (lf 22541666164741)) (lf 3288719401) (lf 1053968771877191842) (lf 3211591)) (node (lf 86321931657363) (lf 8523341871) (lf 7584194661) (lf 3285391)) (node (lf 990879889489035404) (lf 119311039013001) (lf 1859763) (lf 139648178307096)) (node (lf 127005875364007) (lf 132505178546321) (lf 3383707) (lf 11274993704)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 8255168603) (lf 3277083)) (node (lf 92919001391241) (lf 12282405043) (lf 128108608413863) (lf 3391829)) (node (lf 47832447049751) (lf 3825606689) (lf 140203907735759) (lf 3473789)) (node (lf 53328528744465) (lf 1679437) (lf 140753864818904) (lf 100066161770526))) (node (node (node (lf 11074183301) (lf 1597536) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 69825498701915) (lf 3162411)) (node (lf 927837190414786694) (lf 11437260579666835947558) (lf 57731273269289) (lf 3342687)) (node (lf 31338296188949) (lf 6778560517) (lf 132507192074449) (lf 12080775184)) (node (lf 1859747) (lf 14027448519) (lf 141304358985967) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 13422649416) (lf 11208351879) (lf 11208351879)) (lf 91277957943850287122137102) (lf 140202699514015) (lf 3326271)) (node (lf 1812111379) (lf 3825541145) (lf 15638012073) (lf 3359079)) (node (lf 972865490711117960) (lf 1035941177416278210) (lf 2023669) (lf 12080840728)) (node (lf 56628540153895) (lf 62128917192777) (lf 3260675) (lf 1925155))) (node (node (node (lf 40133852274697) (lf 17046683744) (lf 40133852274697) (lf 40133852274697)) (lf 3288670225) (lf 13134568226422340206628) (lf 3375433)) (node (lf 99516339658901) (lf 11732696719070564040734) (lf 13429734148749317144652) (lf 3441009)) (node (lf 105014031999119) (lf 8560262138234951729288) (lf 2089207) (lf 11275567144)) (node (lf 8486285992611741450374) (lf 1080978823360086160) (lf 3326217) (lf 11275165736)))) (node (node (node (node (lf 873787397950718084) (lf 12214599734) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 16846135515) (lf 3227941)) (node (lf 147335631970308) (lf 12282388627) (lf 9076870068535266394310) (lf 3539285)) (node (lf 100615582834835) (lf 581699) (lf 140203773255855) (lf 3383707)) (node (lf 88521357631641) (lf 7315497029) (lf 8523833435) (lf 10603905054))) (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 53332690001951) (lf 3326251)) (node (lf 82209907429036952849055752) (lf 11437260579116744491030) (lf 62129453998121) (lf 3473761)) (node (lf 10330428900450345598984) (lf 1630279) (lf 141303419314353) (lf 9664380944)) (node (lf 1315106069256880132) (lf 14966972615) (lf 9445881521099734106334) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 786518) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 193520556818512) (lf 3440961)) (node (lf 10403111059) (lf 12550824091) (lf 909419) (lf 3506535)) (node (lf 102815008792731) (lf 57729796874311) (lf 2007219) (lf 109961363914776)) (node (lf 56628540137479) (lf 101553310987325458780586000) (lf 3350935) (lf 16107462768))) (node (node (node (lf 79791760605864921497911300) (lf 16107044964) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849705) (lf 1892455) (lf 3490121)) (node (lf 810731505810817156) (lf 105015642808479) (lf 69826572574823) (lf 3539313)) (node (lf 8191075032088930599054) (lf 745551) (lf 17114783927) (lf 13423050824)) (node (lf 31338833174565) (lf 2785348) (lf 3522833) (lf 12215287862))))) (node (node (node (node (node (lf 286727) (lf 1474656) (lf 286727) (lf 286727)) (lf 89462576903014139050622984) (lf 188022797295686) (lf 3375385)) (node (node (lf 110511187370119) (lf 139653412798566) (lf 110511187370119) (lf 110511187370119)) (lf 132503030800529) (lf 57731273252903) (lf 3293515)) (node (lf 17044108140551) (lf 1144019321196232862) (lf 69826438291503) (lf 3449251)) (node (lf 1318945) (lf 1925325) (lf 17248985305) (lf 1925276))) (node (node (node (lf 2483200005) (lf 131953610063926) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 9224371956933029675162) (lf 3326247)) (node (lf 918828892453707908) (lf 1098977826827436180) (lf 9076870067985174806694) (lf 3490135)) (node (lf 100615985488007) (lf 1859779) (lf 62129856716849) (lf 3539327)) (node (lf 303139) (lf 15906513101) (lf 1007725) (lf 15771877406))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 52232909938719) (lf 3359031)) (node (lf 114910844559501) (lf 1107989974220161174) (lf 132506789404841) (lf 3342691)) (node (lf 119307817394325) (lf 56630687948871) (lf 9445818464107209818288) (lf 131951059927056)) (node (lf 774711505958748292) (lf 1712209) (lf 9408965512754617893054) (lf 786467))) (node (node (node (lf 40134925950983) (lf 16107044950) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 1859683) (lf 3178821)) (node (lf 1677893651) (lf 4228309023) (lf 1925347) (lf 3178861)) (node (lf 121506572181645) (lf 12101532530700077006856) (lf 2056419) (lf 10201423896)) (node (lf 100616656707719) (lf 132505178579145) (lf 3514795) (lf 11274838056)))) (node (node (node (node (lf 1335429) (lf 1925300) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582280) (lf 14564270233) (lf 3490073)) (node (node (lf 92919001325701) (lf 17047576702) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 13208364209916567371814) (lf 3211601)) (node (lf 47830433718279) (lf 4228325409) (lf 140203907735783) (lf 3391869)) (node (lf 2214846481) (lf 1794243) (lf 140753999134936) (lf 10940039198))) (node (node (node (lf 11074084997) (lf 704579) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14832730268) (lf 3457321)) (node (lf 113809185431687) (lf 31339772698647) (lf 57731273498665) (lf 3440987)) (node (lf 18143619768341) (lf 6778593349) (lf 13577312605488510795824) (lf 9663963152)) (node (lf 1351843) (lf 6375989319) (lf 1720444884832075838) (lf 11275624488))) (node (node (node (lf 10134560903) (lf 13422559304) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 105785658228184424664121374) (lf 3506487)) (node (lf 7674638256168252850312) (lf 3825655849) (lf 16175145161) (lf 3457381)) (node (lf 972865490711134356) (lf 98531217821735768159698950) (lf 1007667) (lf 10200834072)) (node (lf 25841275035655) (lf 53331750395977) (lf 3187075) (lf 15435874339))) (node (node (node (lf 40133852209157) (lf 876640) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688745) (lf 59930430971973) (lf 3227975)) (node (lf 99516071190675) (lf 8523341855) (lf 62129722662989) (lf 3342703)) (node (lf 1302559) (lf 8560262142083443769540) (lf 1728691) (lf 10604478494)) (node (lf 127005875298439) (lf 1080978823360118984) (lf 3408135) (lf 11275075624)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 1558312547588464666) (lf 3293467)) (node (lf 110511187435657) (lf 12550840499) (lf 131407143526599) (lf 3424597)) (node (lf 47832446984199) (lf 1441185969377509408) (lf 140203907735727) (lf 3506557)) (node (lf 6509830169) (lf 5436448837) (lf 2056315) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 819267) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 53332690034719) (lf 3244331)) (node (lf 1187857) (lf 11437260579666835947542) (lf 62129454227529) (lf 3375457)) (node (lf 84626873552489231146975240) (lf 97926681079912863791333380) (lf 141303419363537) (lf 100065222246416)) (node (lf 1351717) (lf 14966989007) (lf 141304358985919) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 15772221512) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 139652943790286) (lf 3350935)) (node (lf 10109040946669330530323) (lf 12819325107) (lf 1080992019110232232) (lf 3408231)) (node (lf 155033153003538) (lf 927851487757353094) (lf 2056437) (lf 100065759117336)) (node (lf 56627600613383) (lf 53331750363153) (lf 3293443) (lf 1335403))) (node (node (node (lf 40134926016521) (lf 15435874404) (lf 40134926016521) (lf 40134926016521)) (lf 7583703081) (lf 13134550210374361710628) (lf 3408201)) (node (lf 99516071190661) (lf 105015911309471) (lf 132507057627309) (lf 3457393)) (node (lf 122608365592727) (lf 8560262142083443769480) (lf 2023655) (lf 1474716)) (node (lf 8486322024707295297670) (lf 1080978823225868432) (lf 3293453) (lf 15771959336)))) (node (node (node (node (lf 1089541) (lf 12214632502) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 14832853147) (lf 3309861)) (node (lf 86321394720901) (lf 12550824083) (lf 9076870068535266394278) (lf 3359063)) (node (lf 87421443301511) (lf 811075) (lf 8855513644349823500462) (lf 3408255)) (node (lf 88521357631633) (lf 5167947789) (lf 17114816731) (lf 10603986974))) (node (node (node (lf 1543577607) (lf 1925187) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 69825498701903) (lf 3522863)) (node (lf 114908697059469) (lf 100617327796375) (lf 13282160193960348811304) (lf 3490145)) (node (lf 10330428900450345582600) (lf 47834058006599) (lf 141303419117745) (lf 9664462864)) (node (lf 99517413531813) (lf 16040714439) (lf 9445881521099734106302) (lf 13422362659))) (node (node (node (lf 1122313) (lf 819286) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 193520556818464) (lf 3473729)) (node (lf 14161207443) (lf 16845856923) (lf 876643) (lf 3539303)) (node (lf 120407194837147) (lf 44535120453641) (lf 2056439) (lf 10201251864)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 3416479) (lf 17046683683))) (node (node (node (lf 84122371432583) (lf 17046683748) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849681) (lf 57731273482311) (lf 3162443)) (node (lf 1237015) (lf 140200551833775) (lf 62129856897103) (lf 3359091)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 16577781943) (lf 1278038)) (node (lf 22542605918217) (lf 2785300) (lf 3522835) (lf 1474627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a449c343080d 0x2244ac3470872 0xdfa44bc113022e 0x119422f83d10866) (w 0xb0c2b282ca9133 0x182c38386ba8587 0xa842ae82aa8597 0x226e07c81c50543)) (q (w 0xa8244ec295058d 0x16c244fc0f90386 0x228e17988a18b32 0x1b3c2f2869907f9) (w 0xcbc25b847b0bcb 0x24400e48a589da 0x1c4436548a7810e 0x1022454c6f30d97))) (q (q (w 0x4f430385ed0d3e 0x22b621e84089157 0x191a457c71d0d3d 0x22ce30388b18e3a) (w 0x1c3a45ac4431145 0x16a435c88b78e22 0x1b400448b988be 0x99c05a48bb80c6)) (q (w 0x15942b6849e917b 0x23060888138917f 0x181a461c4fd0b5d 0xada462c40b115e) (w 0x193c463c5b10a9e 0x1a9c2f085e70e42 0x3dc00e48c98d46 0x1c7438d48cb81de)))) (q (q (q (w 0x5a2467c70d119b 0x72468c15b01e2 0x1032469c11b023e 0x22dc37948d5822a) (w 0x236629585a911af 0x236e14e829b02c1 0x1232456c10b1159 0x103c42748dd88d2)) (q (w 0x1c7434948df8ec2 0x15542c948e18d3e 0x1c2c34045958b2a 0x239638e86b691c7) (w 0x1bfc2a948e78e36 0x1be435246ff8bda 0xc0416148e98db6 0x23b626a859491d7))) (q (q (w 0xb1a477c7e51032 0x1a52478c57d0602 0x23d635c88f38e22 0x101c472c8e50d3d) (w 0x1afe36086be91ef 0x1c1c34b48f98cc2 0x23f614a88f091f7 0x196247fc2e90b61)) (q (w 0x22c432c49018e3a 0x241618b82b51207 0x1e4a483c19d02f5 0x52a484c19d01ea) (w 0x103c401490b833a 0x243e0ce817c921b 0x1bc2488c57510d1 0x245636a89138e3a))))) (q (q (q (q (w 0x118a48bc903062d 0x1acc34349198d6e 0x246e115837f0c76 0x163a48ec1e70591) (w 0xa64152491f8af2 0x248e26a85909243 0x18f611585dd0c79 0x1192492c57d058d)) (q (w 0xa7416349278d72 0x24ae0ce814c9253 0x1e42496c55d0591 0xa54152492f833a) (w 0xdd41d183769263 0x24ce11d82388747 0x1a6249ac40f1099 0x100449bc6cf0df2))) (q (q (w 0x119249dc4771273 0x15fc252493d91ea 0x784161493f83d2 0xbe617c82389283) (w 0x1c6a4a1c4ed0ec5 0x100a4a2c3171202 0x1b0434d4947927a 0x252e0ce879e9293)) (q (w 0x1b244a6c71d0da9 0x25462ce85b0929f 0x158e2b1856f0591 0x8aa4a9c57d0591) (w 0x244c38d49558c76 0x892489c5af0e37 0x2566266895783d6 0x724adc3010305)))) (q (q (q (w 0x1e723c7c78f0f32 0x1e663e2883111a6 0x2576091811d0039 0x1c4a4afc84b1052) (w 0x172443349618e0e 0x259627c854492c7 0x724b3c2e90569 0x18aa4b4c0f301da)) (q (w 0x3cc0aa496b8e22 0x4744ae88a712db 0x53c07688a692bb 0x1972453c95d02a6) (w 0x115a4aec62d0e0e 0x5ec1de896f8846 0x6443a649718306 0x179c353840692e7))) (q (q (w 0x10ec4bac2b50c9e 0x1c1c351497785d2 0x101c4bdc72112f3 0x25dc2a788ff12fb) (w 0x1c1c33c49778876 0xd944bfc6bb0cf3 0x192e383864a9303 0x1c142e849838e42)) (q (w 0x261e0048637130b 0x18b2120c241044d 0x2614341462d8e0e 0x236a4c2c37f0012) (w 0xb1c0c18185033e 0x15c42db82c691b7 0x1c1434145b7853a 0x262e14a82a69313)))))) (q (q (q (q (q (w 0x19da4c6c43b080d 0xd844c7c6950e22 0x264619784b707fa 0x16c24c9c2e9062d) (w 0x110c231899591ce 0xb64182499785de 0x176a16cc18302fa 0xa6407145db8bba)) (q (w 0x26660cc89468bbb 0x266e2ef869507f9 0x3e44cec0f10039 0x1d2c4cfc295054a) (w 0x1afc22e49a18eaa 0x15cc3aa49a38e4a 0x269e36086a6934b 0x25d43ab49a98c9e))) (q (q (w 0x153c4d0830d0626 0x1c3422f89430b52 0x25d619e83230d6e 0x26ae2f6869f080d) (w 0xcf44d2897592ea 0x26be0d889a0935b 0x1a0c1bf83330ec5 0x103444b85d10ba6)) (q (w 0xffc01489af0eae 0x178434f869707fa 0xc8c38687130bda 0x1d9c3a7805b067a) (w 0x1d7c21984390eb2 0x226c4ce82a0912f 0xbec0f88239037e 0x171c3aa874b04be)))) (q (q (q (w 0x6c42d485971342 0x1d3444b89430ed2 0xc8c2e589ad087a 0x269402d81cb0362) (w 0x1d7c3b585770936 0x250e0788920912f 0x8e24cec89f003a 0xc3445049a18536)) (q (w 0x178435b872108be 0x101c34f86a30bda 0x1db44d6c43b0d47 0xcf43af88970b92) (w 0x26be06a8156912f 0x17243b686a30ebd 0x1a8e44b8431067a 0x16c0e581b112e9))) (q (q (w 0x1dac3af88970862 0x1a8e4d2833d0d46 0x1d5444bc5730b19 0x1a8e35184950aee) (w 0x117a4bac5770b19 0xb4415d48f791ee 0x101c35385e70c9e 0x10c419e88050222)) (q (w 0x16342b987fd05c6 0x269624a81cb0aee 0x117a4d8c8f508bd 0x177c4d9c6b9032e) (w 0x209a4dac3ff0d2a 0x219a4dbc81f09da 0x16324dcc85f09da 0x26942df89bb8aae))))) (q (q (q (q (w 0x1a8c24d84950aee 0x26f61ea8464934b 0x15dc4d289bb0b79 0x20224d2c49b092a) (w 0x15024ddc5a909da 0x117a11ec549047a 0x63445689bf91ca 0xc043c988051383)) (q (w 0x15cc2de85bf0862 0xcf44d2858d0aae 0x1a8c24d84950aee 0x150411e84f8934b) (w 0x27162d082389387 0x18224e3c9a90571 0x1b0433e49c9916e 0xd9610783650c62))) (q (q (w 0x19f613b84bd07aa 0x118a308c5e90c21 0xb443fe49cb87b6 0x15dc2c68573139b) (w 0x20124e7c1e9092a 0x1ff40e5833d12ee 0xff24e8c57303d2 0x274440949d3865e)) (q (w 0x15dc2c689cf0ae6 0x23ec38949cf892a 0x179c34d83fe93a3 0x1744004469b8e2e) (w 0x23844c649d58ba6 0x15024ecc3ff13af 0xe9c27c49db87e2 0x83227cc5430a92)))) (q (q (q (w 0x4d4099846f08e2 0x1c341fe845f0b52 0x17b431486930d6e 0x10ec4ec898d0d3e) (w 0x204c4048599100a 0x72c19e85730fc6 0x21442768858826b 0x16a42a782b893bb)) (q (w 0x273c09a858c93bf 0x12542bb86a3134a 0x2696039813c826b 0x17844e7c69707f9) (w 0xcbc40449e18e26 0x18f437749e39006 0xf1c275854493cb 0x1adc38684650b52))) (q (q (w 0x207c197881893cf 0x27ae1ce85a893d3 0x19644f3826b062d 0x27b6072840293cf) (w 0x1cd24f7c2950545 0xb6c2b849f187ae 0x18ce2f4863293e7 0x72328c5e90ca1)) (q (w 0xa9444f89f58532 0x27e60f2823893ef 0x8aa4fdc2d112cd 0x25fc2324987930e) (w 0x27fe16a867c93fb 0x171a500c6370455 0x153c2cb82b505c6 0x178432387130b52))))))) (q (q (q (q (q (q (w 0x280e34986970bda 0xffa34dc69b0b51 0x153c34d4a058d26 0x28262a68472940f) (w 0xdfa505c4bb10f9 0x70c4fa4a0d8d06 0x1bda155c2ab054a 0x27d635e86f78df2)) (q (w 0x171a507c4650a66 0x284e1718a118862 0x2856232897f06c1 0x285e1ea832f096e) (w 0x286619784b706c1 0x167c229815f084d 0x27fe03c89fe9437 0x18aa50ec6cb0ced))) (q (q (w 0x17a437e4a1f8d96 0x17a61ed86630a66 0x27ea510c0350549 0x19ea48bc2e9122e) (w 0x3040bf467b8df2 0x27c0b640c1830a 0x289632e83169447 0x27ee4fd854f0b61)) (q (w 0x22513c8f30c11 0x18ba2e6c5cf0b9a 0x183630685cf8df2 0x1022317c9c70819) (w 0x17b4478869f01fe 0x117c4e086b70f26 0x171c1808792938f 0x204c4e38431087a)))) (q (q (q (w 0x15dc19e8197135a 0x15cc2ae85570936 0x20124e3c573100a 0x17244094a298ae6) (w 0x16a427689771022 0x1c3432782b90a9e 0x1a7c35385ed0bce 0x1ff44048111081a)) (q (w 0xcf42b989c71452 0x136c48d49c78396 0x6ac2a782e50b52 0xc6c21c8433072e) (w 0x117c23282b90576 0x1adc386864f07fa 0x1a9c2f685e70d26 0x65c088840d0d3e))) (q (q (w 0x18c4fb87e48bcf 0x1744004810f027a 0x22643bc86830ba6 0xf2c07280e701d2) (w 0x1ae434b846507fe 0x1c4c2ef85e10c12 0x1ed440a81b10e1e 0x10c447b48999046)) (q (w 0x7c412f8a298b8e 0x16a42cb8779133a 0x1ff441389b71132 0x16c0d885770646) (w 0x72c2f381970936 0x16da44cc5c9067a 0xd400e80db01b2 0x16de14a89ef054a))))) (q (q (q (q (w 0x27124e0c43d1381 0x6c42db49c589d2 0x28ae38789ba8b6f 0x2445d810f0095) (w 0x1a5c1ff80e701d2 0x9444dd87130bc2 0x177c2f7865b062e 0x174431d822b1456)) (q (w 0x1a0c34385d30bb2 0x167c1c9839506fe 0x10e421985c70b2e 0x200c1a888f70862) (w 0x1f8c13b830113fe 0x1ec440788110f26 0x7a42db87ff101a 0x15dc19185c91132))) (q (q (w 0x126424d805b0396 0x65c19e89c1138e 0x20a44cf878a8bb3 0xc8c2f385d91026) (w 0x16c0e581b1067a 0x289c09c45d9938e 0x289c1ff45e787fe 0xcf44d685d88bdf)) (q (w 0x259c45889e68bb3 0x18ee43485cb05d2 0x18ec2e489b90d35 0x10c422f463b832e) (w 0x177c4dc86b91406 0xffc43486950b92 0x196c4c946838b32 0x17242ef826b10d2)))) (q (q (q (w 0x13ac4dc86950a8a 0x1a0c31d8a0707fe 0x16442088369032e 0x126c24a81cb0aee) (w 0x1a8c09a85d9138e 0x1a8c09a85d91036 0x177c34a83fe86d3 0xda44cf877e8c77)) (q (w 0x271c02d81b10646 0x1a8c09a85d9100a 0x1a0e0d8899e86d3 0x1a5e0d889f703e1) (w 0xf1c27585451371 0x191c35d846513be 0x181c30585ed0bc2 0x22ec004810d027a))) (q (q (w 0x8ac31b85d30ba2 0x218c3e1882f0e1e 0x43409e45e1832e 0x174445d80091133) (w 0x182411586370ba6 0x1fb40cb85e10bbe 0x1a5c122825703ca 0x3a43bf86831036)) (q (w 0x20141b480e501ce 0x176441787c310c6 0x16c0e58323138e 0x4d4351849b092a) (w 0xb444ce8778826b 0x6c419189cd0ae6 0xb543f2436980b6 0xda61b485d185a2)))))) (q (q (q (q (q (w 0x17b42e9c69f0819 0x177e1ff86930bb3 0x1f8c2b986830ee9 0x4d41b481e905aa) (w 0x4d6351805b0646 0x19741b4c7070c15 0x182e18b81390bc3 0x263231bc2e70575)) (q (w 0x1e52341c43b137e 0x279428446978216 0x1a8e2d685b104a6 0x172a45dc9010d3d) (w 0xa942b485c712ca 0x174a480c5730b1a 0x6c44ce45d38222 0xc042e349658ae6))) (q (q (w 0x17b432382b89327 0x102447284628bdb 0x6140b281828c8f 0x1fb421d87fa82cb) (w 0x267e0ad80e2933b 0x11924dcc2fb0b8d 0x26ee18b88f991f2 0x19f24dfc08b0195)) (q (w 0x1c7431449c180ee 0x277e2078594938f 0x16a24f3c43d10d1 0x103c2c849f789da) (w 0xb7c16e857093ff 0xb7e472845c85bb 0x23da46ac43d11aa 0x28b621e8a038322)))) (q (q (q (w 0x11441bf88e30d61 0x1c1c19489ce91c7 0x28be13080c8939f 0x26e2518c09f137d) (w 0x23c00e49b98b42 0x2d2519c14b02b6 0x26c0aa4a3584c2 0x103c4534a37881e)) (q (w 0x1dbc4b4816a914f 0x171c22984190846 0x33c1f483930b3e 0x8d412b826104be) (w 0x7c2211c0970362 0x6c44b488a7146e 0x5f2453c05b0646 0x28c400e88d302b6))) (q (q (w 0xc8c1de83b50782 0x26a64d4840c91a7 0x25a45194a39857a 0x5d42ab85c692d3) (w 0x25c20781530b22 0xf0405a83570342 0x2d602d832304c2 0x33a519c5730b21)) (q (w 0x1cd402f87930342 0xf544e0867d11aa 0xcf41ab8803076a 0x28aa33ec8050646) (w 0x10c438885c70b2e 0x66423288f70d72 0x108c39a48d587b6 0x23dc0c381910332))))) (q (q (q (q (w 0x16442ab85c70862 0xb3c33e8351081e 0x7940f687e30ffa 0x72c12b826104be) (w 0x204424d805b0646 0x4d44d688130b92 0xcf44028577092a 0x229c469835683db)) (q (w 0x1e4c3bb873504c3 0x6c40c381910332 0x982211c05b0646 0x98602d83230362) (w 0x60c0c0811b02c1 0xe2c1de83c11372 0x16442ab8a2882c3 0x9840b08357081e))) (q (q (w 0x201402d8323067a 0x235439a41618342 0x1e4c4d6881302c2 0xcf421188f7087a) (w 0x6744b44161900a 0x103407f8777121e 0x119435b871d0d3e 0x8fc064426187b6)) (q (w 0x6841408095044e 0x7c405a82610e6a 0x5844dc83010472 0x23dc218843d0f26) (w 0x172440881ed0846 0xcf40d889ad1026 0x203c24d805b0646 0x20142bb8495026a)))) (q (q (q (w 0xc8c2bb85b6816b 0x5862b9849900b6 0x71412b825f1201 0xa6414a801d03e2) (w 0x6c415582a1054a 0x37c1fd41c58ae6 0xef41da81c483db 0x103c1ab838d0702)) (q (w 0x6c405a88cb1466 0x125402d83230aee 0x201205ac1350936 0x16f4409833d135a) (w 0x155c2078357077a 0x15dc44b858d0b26 0x126c24a805b0646 0x14b205ac0b5026a))) (q (q (w 0x21aa09ac5ad0e36 0x240c15d41c593ee 0x15cc4034261862e 0x2d424a85770b1a) (w 0x126605a88748847 0x201c2b988cb0555 0x7a440e82d10ec2 0x2d402d83230362)) (q (w 0x201c0b0881c8557 0x2d415587ef059e 0x1262155c4230932 0x2d4403842302c2) (w 0x164e319820882c3 0xe041de83b51201 0x232c519840f06ae 0x8b412b825f100e)))))))) (q (q (q (q (q (q (q (w 0x15dc0d8816103e2 0x126c24a805b0646 0x125605a81f910e2 0x1c34317854f0389) (w 0x217408885d30e3a 0x207424a8761067a 0x172443982ab02c2 0x2d421184990396)) (q (w 0x201c4b2878082c3 0x5843f7805b0646 0x10442c84161816a 0xaae38e86c8838b) (w 0x16c2211c19d146d 0xb1a24ac44d05de 0xe9c2a144998242 0x244c29643a78a92))) (q (q (w 0x210c0f685708937 0x7b6274839109ce 0x16de00c80150251 0x16b22e9c0b1019d) (w 0x1c1c390467d89fa 0x8b411783068e37 0x340058128845b 0x15cc16287fc801b)) (q (w 0x146c11c48a78aba 0x234e4c783669197 0x15742b982c90ff9 0x24064b086cc91ab) (w 0x240e14a8a2113dd 0x244e20588e107fd 0x10324b0c0e50549 0x25ac387496591d2)))) (q (q (q (w 0xa5c0e382a28e1f 0x1c4436b4969845e 0x16402d82c892d7 0x27060db82a09373) (w 0x246a510c3bf0a41 0x1bd2514c5050a0e 0x123c36c852d0e0e 0x177e1a185de8deb)) (q (w 0x11a427e84ed0de9 0x55401782a69457 0x11344514a3b81ee 0x28f64a784749147) (w 0x22a623a88a90a59 0x154436086dd0921 0x1a9e2068a390d4e 0x222a366c7070d99))) (q (q (w 0x1b6236ec857099e 0x1be436d471b8e36 0x1a564b586948db7 0x25ae1ad89e30801) (w 0x7d236ac9c70da9 0xb1c0d882570246 0x2444b649c7858a 0x72c07f82c89473)) (q (w 0x1b3e37c86ce947f 0xb82520c0f50541 0x25ec20542e182ba 0xb401782a09487) (w 0x291e07289c0948b 0x2926433834310b1 0x103423b82ab0d3d 0xaae2348343065e))))) (q (q (q (q (w 0x228a34fc2591265 0x228e08a844d1486 0x14ca499c0530945 0x16a246bc5a911ae) (w 0x16fa525c3fd13a2 0x176c0044a4d8ace 0x293e03b83668bb7 0x14aa0f7c1ef0591)) (q (w 0x2b40674a518de6 0xbe617f82f894a7 0xa5444e825f0591 0x2956234848e85ff) (w 0x14ca331c6650cc5 0xbe444e43d987b2 0xd0c234849094af 0x1134521849494b3))) (q (q (w 0xa2a52ec59914b7 0x15f452b4a5f8476 0x298605983c494af 0x298e02880550191) (w 0xb12532c0db0ae1 0x1c1c36c4a6780ae 0x1c1e090814e8db3 0x1252534c5990b5d)) (q (w 0x145c4e24a6b8b32 0x1702536c5c50b82 0x165c15b8a6f85c6 0x26243344a718a9e) (w 0x23c2334c33706fe 0x29ce14a89898242 0x157e2e1855f0b89 0x28d22e1c3c31179)))) (q (q (q (w 0x6c40f945c580aa 0x169627485a483e7 0x147a1acc32306b1 0xc8c1aa451f89ca) (w 0x11b6193846c86ab 0xfea1abc32306ad 0xc8419d43fb864a 0x7c60d881f08677)) (q (w 0x7d20fbc1b103ed 0x139429041f58362 0x71e0d781c68a43 0x27ba0e4c1af0391) (w 0x15e444e48bd8ae6 0x262e2b9898a946b 0x1a7a53ac579112d 0x1394510469f835e))) (q (q (w 0x13d626d84f49443 0xa4a0efc1a903bd 0xc6c19b42938356 0xd2e18e834a866f) (w 0xd321a7c31d069d 0x69c0dd434d863a 0x142e26e850a8377 0x1422286c4dd0a19)) (q (w 0x137c235450989ba 0x6f60d381bc88d7 0x257a4acc08912b1 0x15e424c495f8fc2) (w 0x28c60d18a308933 0x18da52cc4ad14b1 0x15544534a77822a 0x23562aa88d4914f)))))) (q (q (q (q (q (w 0x28aa11bc23712d1 0xb4448b49698956 0x28a626e8a28922f 0x222ebc5d70011) (w 0x178c01540098baa 0x12e2f5804a8057 0x8aa06bc5ff01ad 0x18e411545d58c6a)) (q (w 0x95631f82548457 0xa4a2f1c6410525 0x191414945eb8c86 0x17fe33f837e8527) (w 0xdfa31ac68106fd 0x1a1c1bf46398d0a 0xdfe344837e8c7f 0x105a1d0c68b0741))) (q (q (w 0x1ab420b46418d56 0x105e35784168c87 0x11aa322c6c508d5 0x1c042a9446b8d8e) (w 0x154e38185528cff 0x1902025c71d0095 0x1c4432146418e3a 0x19fe388867e8c87)) (q (w 0xe82015c6f90055 0x1b0430743a18df2 0x17f633285fc8c1f 0x95206bc66501ad) (w 0x1c242ea42558cca 0x17fe38485fe8bab 0x180a31ac70b0c69 0x1c1430e46038e0a)))) (q (q (q (w 0x188e38286228c3b 0x1b8a332c7050cdd 0x1c142f1466f8e0a 0x191638286448bc7) (w 0x8aa004c6ed0011 0x1bb431c422b8dda 0x17de35985f68c73 0x185a2fcc6b30bf1)) (q (w 0x1acc30c46178d66 0x19c635986708c33 0x18fa2ebc6b30bad 0x195c32a463f8d66) (w 0x17ee32b85fa8cab 0x189a310c6570c41 0x195c2fa46278cae 0x195e421801c8beb))) (q (q (w 0x721c4c3890039 0xc8400e4325864a 0x1a063dd801c8643 0x72342c8410039) (w 0xc8c00e43198632 0xc9e193801c8647 0x721c1c3830039 0x1fa400e438f871e)) (q (w 0x1a2641c801c8d0f 0x72345c82d0039 0x211c00e46ab9096 0x1abe418801c8d5b) (w 0x72359c8170039 0x1d6c00e46c1907a 0x1b1e41a801c8d8b 0x72371c8010039))))) (q (q (q (q (w 0x1dec00e46ed8e72 0x6e00d8392803b 0xe4a008c0110725 0x1f6432b4017802e) (w 0x11b60da846c8727 0x1a1232bc1a50d01 0x1ef418c46818fae 0x6d60da83268633)) (q (w 0x11aa193c5731205 0x6b4322446b835a 0x1a163d786868c8b 0x1a2a343c7cd0d11) (w 0x1f8435546898f82 0x1aae3ee86ac8d17 0x1aca356c7c50d5d 0x1f4436046af8f6e))) (q (q (w 0x1b063a886c48d67 0x1b8a362c7c90d8d 0x1cc437646c78f66 0x763b9801c8dc7) (w 0xaaa376c191132d 0x15fc25142ab895a 0x96414646f983d2 0x88c11d81c88e03)) (q (w 0x1c1617c89248e07 0xf6613c84ed07b1 0x1c2640183431015 0x1c2e22584470c7d) (w 0x1c4640884fd1015 0x1c7643f832f10b5 0x158e2b181e70649 0x1b1a398c8c90815)))) (q (q (q (w 0x11d239cc123023a 0xa3c15b475b8d9e 0x1dee0cb89bc8ee7 0xa5c3ddc0350545) (w 0x15342d44237846e 0x1ef636588b708ea 0xc5c29682530c79 0x166c33186f706fe)) (q (w 0xd9a3e0c69d0d32 0x289c20147d787aa 0x27f41b347d9827e 0x13bc1e88a0e8fbb) (w 0x1fa62f7813e89df 0x281c1ff87c10dfd 0x13b413b84b9140a 0xa5c11b82a48f83))) (q (q (w 0x200608189d4846f 0x11a427e81d5091d 0x20b621a8950902f 0x20c61e583d106fd) (w 0x117a41ac1d514a9 0xa5c1704839886e 0x4f4159820e907b 0x136c26e852c8567)) (q (w 0x6a40d382089083 0x18cc30882b29087 0x46400486048567 0x83c07480e7008a) (w 0x210c308813f027a 0x4342ed41198c66 0x4fc09e80e901ce 0x40c07381388c0b))))))) (q (q (q (q (q (q (w 0x1b403185da908f 0x181642386051097 0x20b4481c8e708bd 0x73431e482d886a) (w 0xa4415b4925841e 0x24924cbc10312a3 0x117a425c9971096 0x40409c4925886a)) (q (w 0x18ec35c410181ce 0x179a4fec45f0c77 0x6dc1544a2b8212 0x71a53cc0e50553) (w 0x7542484a7b8476 0x14ca53fc46914fb 0xf541b3821108e2 0x153c15a447180f2))) (q (q (w 0x27c04680d09503 0x2a1627e848c9507 0x2840644a8788d2 0xf442324a89815a) (w 0x18c083813c9517 0x6b423a87ca820f 0x4344004a8d834e 0x2a3e03c813c9003)) (q (w 0x231a548c8cd0c0d 0x1adc32888c7919a 0x13b42394a938d86 0x2a5618d831f106e) (w 0x11942cd863d1061 0x13b43de4a978b52 0x2a6e27085a89533 0x74437a4a97952e)))) (q (q (q (w 0x2a7e2a68501153b 0x2a86124824b0b5d 0x832551c31b07f9 0x1844031813d008a) (w 0x2a045504aa58c66 0x11ea124c249048e 0x17fc3464a818052 0x2802346c3df0bff)) (q (w 0x136c54d45e38bc6 0x6a40d3820c9537 0x2aa6199899a954f 0x13cc1cb8a090b51) (w 0x2ab602384909557 0x91e125824714a9 0x92e03680e9027d 0x2ab2025c04b0c0d))) (q (q (w 0x11a42394aad808a 0x2a060dc8a80955f 0xdee1be837b07bd 0xdf627084dd0b59) (w 0x10fc23183ad0b59 0x2ace01c83209563 0x18c5528a79027d 0x18c44c4a798c22)) (q (w 0x6c00b86869133 0x1b41084aa58022 0x18341084ab58372 0x6bc5594ab7827e) (w 0x2ae61cb899a9567 0xc5a55dc43f0b61 0x2a0c19d4abd85d6 0x2b061cb83fc957f))))) (q (q (q (q (w 0x20e408381011309 0x1bbc28449858496 0x41c08089869587 0x2b1613686110496) (w 0x20e456083ab1235 0x1a74361846508be 0x261a562c26d158a 0x92c083810105d6)) (q (w 0x1b0c3318611062e 0xe6448d4ac788be 0x166455885a908ca 0xb2c09e4ab1924a) (w 0x2b2e13689549593 0x2b3618b82ed1235 0x6c00880170d59 0x25fc1b34acf90ca))) (q (q (w 0xbac48d497f88c6 0x26141b4865d062e 0x194c17a48e391c6 0xc5c4ae820e8ca7) (w 0xb9c35a8450930b 0x196c30483170c0a 0x11941d588e31552 0x734172898488a3)) (q (w 0x1b4540802a8d6b 0x27541cb839b0372 0x1afc4cb889908ca 0x1c5c32886110d9a) (w 0x16a438c87130e2a 0x9b4500891b09e6 0x212c279837e8057 0x22c445b862d0b52)))) (q (q (q (w 0xc5c32c865b0cba 0x166421f84350056 0x240c47f402b85d2 0x2604232439b8056) (w 0x238e46685b29097 0x231a4c0c6110495 0x1b5410748c79162 0x11dc50f820c8dab)) (q (w 0x11ca50fc46903aa 0x2a061cb85a91202 0x2a02568c0e90fb1 0xec42484a8189e6) (w 0x75423484af106a 0x131428783a695a7 0x13161788954874f 0x2b4c24886730695))) (q (q (w 0x1adc308894d0c0a 0x2b4e0ea84690d86 0xd2c55c86d70921 0xdec33984690d1a) (w 0x39c2f7437b8d22 0xdee1bd85db0c0a 0x1b0c56986111131 0x2ae65628ac68d23)) (q (w 0x13cc2d44ac78886 0xff423785a895ab 0xc5c32d88f3116e 0x2b5e2cc82e9040a) (w 0xac56cc9031141 0xdea015c2e915ae 0x117a1bdc1d5095e 0x2b4c232837b0756)))))) (q (q (q (q (q (w 0x22cc4cb437b895e 0xdfc4ea860515a7 0xc9c0e34605941a 0x129256bc57313de) (w 0x92c4ea4adb8a26 0x1ada080c1070202 0x10d449281570c82 0xf3c4aa891b0c2e)) (q (w 0x1f643ee80e70792 0xff2083c4bb0b32 0x41c13681190d3a 0x159c24f41078976) (w 0x172428785bd0233 0x159c24e46418986 0x190428780b50b7a 0x1b7a320c5c90986))) (q (q (w 0xa3c52a82b50ca2 0x2b762de857109f6 0xaea35ac26d0d69 0x2832459c13d1166) (w 0x4f256fc43f086a 0x280440089d515a6 0x2b4e459810d066a 0x2b8619a83330c09)) (q (w 0x16a407484f30c09 0x2b842cc87d913c2 0x181641688b3021a 0x27ea3ecc8e30d6d) (w 0x282a471c8b1119a 0x183409e49e1897a 0x72c07f89fb841e 0x282e14a82c5113a)))) (q (q (q (w 0x11c2570c4ed0a65 0x197c31686790dee 0xacc18b44718cba 0x2b961df85c695c7) (w 0xa8a573c3d308c9 0x11ca574c1b3035e 0x16641cd4aeb8d96 0x6c00b86aa8737)) (q (w 0x27942864aed9116 0x14b40ea81cd0796 0xaec54688410a66 0x197c45886cb0dee) (w 0x13b418b86590cb6 0x11824f2c4b904ee 0x16a2577c53313ea 0x20c1bb4af18b36))) (q (q (w 0xe8c19d837495e7 0x231e17488c68747 0x128c24e826303e1 0x28961b48a2484c7) (w 0xe6c459813d0402 0x11b257ac2e90056 0xc41b7446d89ce 0xcec1b74af786ee)) (q (w 0x231c32c831695f3 0x1eec1524afb85d2 0x2bf6132851e8f77 0x14b257fc4fb14a9) (w 0x1bdc23a8a5503f6 0x117c47385ac9603 0x2c0e2cc85ac91cf 0x96e065825b14bd))))) (q (q (q (q (w 0x271411c82fb0b7d 0x2b72582c28504fe 0x4b42084a6f94de 0x282c159881a95bb) (w 0xc5c29982e30dfa 0xf5413b847109da 0x1e40cb85c910ce 0x163a238c5750976)) (q (w 0x15d42b9812d0822 0x11c642f884d08e2 0x15be2b4856f14dd 0x282e0cb84bb0735) (w 0x65c1978ac7020d 0x218c41787c300f2 0x11c4434885f109a 0x218c41787c31416))) (q (q (w 0x11c4434885f109a 0x1f042a6869a820f 0x13bc07283cb08e3 0x9dc27682a5141e) (w 0x15cc53a85c910ce 0x65c431882f0f86 0xf2c3e04a0b852a 0xa9407284ef141e)) (q (w 0x218413b84ed08d2 0x282c26784c910ce 0x218c41787c30ae6 0x29d23e0c295032e) (w 0x258e25484b912c6 0x1f02505c0e50fd1 0x15cc49847c192c6 0x1194555868c92c7)))) (q (q (q (w 0x23ec36786b90e26 0x10d41ff869911e6 0x258c07289fd087e 0x20bc53a85cb0a46) (w 0x21a41ad819710c6 0x217c083881b0f82 0x2a643794a6f80e6 0x13f44b4852d03fe)) (q (w 0x219c430827709da 0x21a453784cf0992 0x217c083881b0f82 0x1c4c56a8acc94df) (w 0xffc34e88fb0cc6 0x3944fe843f086a 0x15cc53782051262 0x65c431882f0f86))) (q (q (w 0x206c3e088690b32 0x24c2102c85f020e 0x81440d81971416 0x1afc22842058ae6) (w 0x2b1418b84370cc2 0x20bc3e182e71572 0x10d62d5819710c6 0x218221bcb050a91)) (q (w 0xfb421b850f06f6 0x1b403180730e7a 0x20bc3e187c510ca 0x1146291835b10c6) (w 0xe9c331826b15c5 0x114c22f8acf0d86 0x65c320843108aa 0xdea3e0c5c90aea))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c3088a790496 0x9d42a484fb106a 0xf1c291886304d6 0x1f0c417869108ca) (w 0x1b7c57f437b832e 0x261417182b30abe 0x15bc1bd42b383aa 0x1a4422f84310566)) (q (w 0x1f04430846d03aa 0x11441ad882f0f86 0x17242b984350f3a 0x65c08382050aea) (w 0xb944c342b390be 0xc5c12588471132 0xe9c331861104d6 0x114c22f8acf0d86))) (q (q (w 0x2184320843108aa 0x10d43ce82b3095e 0x218c41787c30b92 0x217c1028107032e) (w 0x13b423842b38aea 0x27941728a0086f7 0xdec073813113aa 0xf2c277806d00c6)) (q (w 0x65c13b84ed141e 0x27242d441318972 0x3a4400859b027a 0x1ad43f48a011236) (w 0x13bc50783cb0262 0x219c25c827709da 0x20bc3e185ab0566 0x217c102819710c6)))) (q (q (q (w 0x2b4c56885d68567 0x65c13682011596 0x734302420185d2 0x22dc35f8abb1562) (w 0x196432d8661119a 0x40c0868201062e 0x65c57a802b0736 0xacc43482e90b32)) (q (w 0x814431882f0f86 0x1c3c54b402b90be 0x14040988691041e 0x11a40ea86f512d2) (w 0x219c430827709da 0xac25484cf0992 0x65c431882f0f86 0x217c102810706b6))) (q (q (w 0x15d42e4858a8057 0x4c61dc8520820f 0xd84100c3af08c5 0xd7c09e42058792) (w 0x91e12383168567 0xcb619684f308e5 0xd821bdc61d0375 0x1241a5434f869e)) (q (w 0xe9e2f284728737 0xff221ac39709e6 0x11bc45c44518666 0xb940ed82b488e3) (w 0x15be0ee82b889df 0x17c0e5826b0449 0x1a46375850a8c0b 0xc7418d83611055))))) (q (q (q (q (w 0x1b7e2798a4a8d6b 0x18da220c44108c5 0x3a420146378212 0x58424f46eb866a) (w 0x1c3e2ba85ab093a 0x1f0602c83bd06ad 0x1a1206fc0df07f5 0xe1421548479476)) (q (w 0x10f43c8442b885e 0x25a621e87ec885f 0xa924c2c1150815 0x1f8c3ba89c981ea) (w 0x4d24f2c5650aaa 0x126a09ac4fd0b32 0x55224dc4ed0b32 0x1a12505c09101ee))) (q (q (w 0x15c251dc11b023e 0x1c942d94a4b87f6 0x10341578a5894df 0x7be2bf81ee855f) (w 0xd5a49cc93908e5 0x1444994a79876a 0x2a5e472840a9267 0x10bc3f64ab188be)) (q (w 0x2ae60458154885f 0x2aee47989d30fe1 0x14ca562c5c90b29 0x15cc3f14ac787b6) (w 0xcbc04387ea959b 0x1ae4522899b0d0a 0x1e4414c896908be 0x5440c3819d054a)))) (q (q (q (w 0x1f8c07a87ef029e 0x283a4b4cacd0fe2 0x13b4568c27907b6 0xf5c4cd892695a7) (w 0x1fe426787eb065e 0x1a12493c4a915a6 0x13c152808b0532 0x2b4e07a81a302aa)) (q (w 0x64449389e50b21 0x47c2b2884693cb 0x1e442c8819d0236 0x1f8c0cc89e5124e) (w 0x2b344b48ad30e66 0x211e3f187ef0fe2 0x684493c11f02a5 0x211c3ba496980fe))) (q (q (w 0x282c08d8684908f 0x14c44fa846493cb 0x53c027815493eb 0x2b4e1e38372959b) (w 0x199e2e68667066d 0x1e422e1c5c30b8d 0x1fb44ce843d14e6 0x2b8e05080d095ab)) (q (w 0x170a423c40f108d 0x2d424f45c38ad2 0x269c5374af5893a 0x2462537c89309fa) (w 0x224c53788af061e 0x10f4231491987aa 0x23844e94aff8322 0x1fcc3f88b059126)))))) (q (q (q (q (q (w 0xd0c4d64b078986 0x15d43f987fb1613 0x1b5c1574b0b8aee 0x1fc4197899b0d42) (w 0x1fb442387eb0686 0x2b545018790855f 0x1fec15787e514e6 0x211c3f58343135a)) (q (w 0x1fcc3f187ef0fda 0x3cc045814a855f 0x2c412b80c89407 0x12dc5704ad583e2) (w 0x1bcc23283150fe2 0x19043fc83d50d72 0x2c2c21882af133a 0x1fbc42387eb0fda))) (q (q (w 0xc5642387eb1576 0x1fec28785c9086d 0x1fe43c88b071142 0xf540c8830f0e66) (w 0x117422f83c707ae 0xc5455d86b90e3e 0x1fac3f68b0b055e 0x1ebc3fb87ef108e)) (q (w 0xabc4d98752855f 0xc5607283fe861f 0xa5418788f3054a 0x1d4c3f185730ba2) (w 0x299c51a430f855e 0x7d2423c2950af2 0x265422f49b380ae 0x299e474848c932b)))) (q (q (q (w 0x1a1255dc8e90921 0x23c44238125064e 0x17443f182950602 0xc3c21782af0ea6) (w 0x10be197893a855f 0xabe18782af1339 0xc3e15081b70f79 0x1fba38dc71b0b5d)) (q (w 0xcbc20142af855e 0x11a425584748807 0x2c362198ab0960f 0xaec4cb81db130d) (w 0x2c46088840c961f 0x28624b6c08f12d9 0x23cc5514a198cf6 0x4e2589cb110d42))) (q (q (w 0x1f9a58ac2d1032e 0x130c268883b14fa 0x12a41b083d5108a 0x19ec18f831b063a) (w 0xc745884b178db6 0x2c6e04d81509633 0x2c7618f831d14f9 0x2c7e28a84550abd)) (q (w 0x263257bcaf715f1 0x275c4174af9915e 0x275e18d831d07fa 0x1b4a590c4c91075) (w 0x133c08345938b26 0x68404a814a9647 0x2c9e0c8845e964b 0xa92594c275062d))))) (q (q (q (q (w 0x133c2ca4b2b8ae6 0x12dc41b4b2d8b92 0x2cc62cc88fe965f 0x162e2bb84c30b15) (w 0x2c72599c6630da5 0x11ca4a7ca95129e 0x7ac25145a78b4e 0x2cd62b987fe963b)) (q (w 0x2a52589c31d1625 0x211434c84b70d9e 0x1c3c41b850f1546 0x287454a4b378ab2) (w 0x20dc25b83611673 0x2cee1ea831b063a 0x170203ac0750279 0x15d457ec5bd15fa))) (q (q (w 0x21144a787e6967b 0x253e25484cf09aa 0x212459fc43b1661 0x21244c6897b0b92) (w 0x19f24bdc31d0b92 0x2d0e21d8b418b32 0x2c82491c40f1245 0x132c2c8494f929e)) (q (w 0x20ec2588a849643 0xc742ba85771092 0x253c40a4a85863e 0xf5459c86b4968b) (w 0x20cc2548b451056 0x2534542858c9673 0x2cbc35a4a859672 0x20ac1ea8a850cea)))) (q (q (q (w 0x1c9458146759066 0x10ec40a8b19134e 0x15d442484fd1066 0x2ce42c685771076) (w 0x1ad44ef87588d6b 0x1d6233acb390cea 0x19d441746b59626 0x16ac2e54675966a)) (q (w 0x19d633a8523150b 0x164435ac40f0d69 0x2cd440a894f102a 0x19d633a88490aea) (w 0x20cc33a8b3b1055 0x1ad440a4675905e 0x26b442446b5905e 0xc7435a8b2d129f))) (q (q (w 0x20bc33a88451066 0x10ec17488c88d6b 0x2c4e21d88929193 0x2114417897b0b19) (w 0x2cd440a88330cea 0x20dc34c89d28ceb 0x20ac4198675162e 0x253a33ac8150d6a)) (q (w 0xc7441786750aea 0x28c06846759066 0x2bac35046b587d6 0x25ee21e845e902b) (w 0x88a575c1eb0445 0x24dc5514b1783d2 0x2cd42c84a95952a 0x20ac2078a950952))))))) (q (q (q (q (q (q (w 0x2a5633a85791676 0x3fc0e588eb0f2d 0x2a8a3cbc849087a 0x1e5c2484aa38d26) (w 0x25344c68407081a 0xc7c18e8aa3115e 0x17244a747978cea 0x1f9c20788ed129f)) (q (w 0x1e5c25684af1056 0x253c2ca4797863a 0x253e41d84c3063a 0x21242e48b370b19) (w 0x253c207882b13ae 0x15e43cb883b0986 0x20dc33a8a95108a 0x7a41644797905e))) (q (q (w 0x1e5e3cb88329057 0xc6018803702a1 0x253e37c856d0591 0x264a4ebc09b02a5) (w 0x24c11149938afa 0x20f2551c4cd152b 0x8e441ec9c505f6 0x148258cc28504fe)) (q (w 0x9f41124b2d84ba 0x15fc1624b2f83ca 0xd0c0ff8362966b 0xbc448d4b3794b2) (w 0x2cee2cc88b89673 0x239a530c3e314c1 0x6443964b458b32 0x65c4b94b478332)))) (q (q (q (w 0x5c00d86c092e7 0x102a5a4c7690022 0x2bb25a5c8af0222 0x1a72576c88b0022) (w 0x4441ff82b70ca2 0xd4016821e969b 0x24ae08f892a843f 0x147a5a7c0f70549)) (q (w 0x102a133c2670786 0x269c2054b518876 0x6b40d5843b0aa6 0x2d5645287ca96a7) (w 0x2d5e0d3840f0f7e 0x9dc18b895d1085 0x2d4e2cc8b5292bb 0x3fc51a82e315b1))) (q (q (w 0x2d4e0cb843b16a6 0x11b4532c2db14c9 0x79c0f482390cae 0xa543ea81a5037e) (w 0x195a5acc5790ae6 0x1e343b8812701f2 0x179a5adc0d90316 0xa8c0df87ad05aa)) (q (w 0x1f0c52e87df05f2 0x195c09388470f1a 0xa543ea81a501f2 0x36407280ff0ae6) (w 0x12425adc77116b6 0x2d6c152496592ca 0x212a5adc573052a 0x183c09f4b5d87aa))))) (q (q (q (q (w 0x39403c8aa70c62 0x25743ed4aa785aa 0x12a455387bf099e 0x8fc531495d85aa) (w 0x3c411c869f0cae 0x1e343b8872f05ee 0x6940c3818b0326 0x25743d641a58faa)) (q (w 0x2ccc546423f842e 0x9dc27684b9062e 0x2d4c01546578f96 0x1f6c2e487c70fbe) (w 0x8fc2c682d50cae 0x2d643d682e3034a 0xa9419382a30592 0x15e417f8573052a))) (q (q (w 0x1f2a0d2cb5b146a 0x8fe26187cf160a 0x10f411f8b550fb5 0x163c20787c30f7e) (w 0x15e42b981a714ea 0x6943a78a730f1a 0x6945ab874e847f 0x195e11f85c90fb6)) (q (w 0x6b40d483430921 0x1f2c27684748e5f 0x69c57f86b90d96 0x1dc61ea84a9035a) (w 0x17cc31a859b0dfd 0x14cc1e883db00f6 0x13fc31986f30416 0x1bd436986c90d96)))) (q (q (q (w 0x1f3c2768277151a 0x248c26487cb0f5a 0x12a43e187710f7e 0x17243ed86570b22) (w 0xc0d581a9047e 0x1ee40d681a7000e 0x1e342bc85730fa6 0x1f1c0d2874f14e6)) (q (w 0x1e19784768007 0x6960d681a70d96 0x1bfc49886930629 0x16642b981ad0356) (w 0x38a001c0030fbe 0xb4111420b8ab6 0x9dc421423f8386 0x1bbc2fa807a862b))) (q (q (w 0x1d3c2078a328be7 0x1dc62e4858c8caf 0xb4415c478d89a2 0x6ac33f47b98222) (w 0xb3c18a47d3835a 0x13b423a86d30c66 0x1eb43ed87cb062b 0x6b40d384d5099e)) (q (w 0x1f5625480030f6a 0x1ed40d681a70629 0x69436b43158006 0x1f6c26187cf0e5e) (w 0x1efc25487cb062a 0x1cba0d2c7c30faa 0x1f2c3e784ed147a 0x1eb426884cb0fb6)))))) (q (q (q (q (q (w 0x12a43ea87bf034a 0x6963e181ad034e 0x1f3a397c1a71149 0x15d42bb87df1686) (w 0x248c3dc874e8fab 0x233439787bf0faa 0x11d436986c90ca2 0x69c0d581a909da)) (q (w 0x15cc00187b5035a 0x1ee20d3c7c70f86 0x1f2a0d6c1ab0352 0x10ec2d641a7834e) (w 0xc543e5472f8b32 0x16320d3c1a70f5a 0x148c0d285730b96 0x1f4c38f43158b56))) (q (q (w 0x166418a87d50f5b 0x1f2a18ac7c70f86 0x2b4a0d3c1a7096e 0x4f4232832900be) (w 0x183c35f833d07fa 0x1924327862f11e6 0x4440d682d1032e 0x195c0d4c1ab0352)) (q (w 0x1f7c2ba81a70f7e 0x1f0c00187b5062a 0x23fa0d3c1a50f8e 0x1f7c2cc843b0f5a) (w 0x1ed420781070357 0x6943e185730006 0x6b63e381a70fb6 0x1ed40d681a90e9d)))) (q (q (q (w 0x6943e387c30006 0x1f7c58487ce8353 0x6aa0d6c5750aee 0x1ed40d6858d0b92) (w 0x6943e185730006 0x6a43df81a70fb6 0xf5c23240038f8e 0x69e0f28ada834b)) (q (w 0x127c0d4c3bf06ad 0x48c042814a8357 0xc562ac849e835b 0x1c3a32bc18d12f5) (w 0xc3d8474f8a1e 0x1eb62bc85908007 0x143c2c685590e1d 0x1d3a3d8c5c90986))) (q (q (w 0x1e5c3ac474f8986 0x191618f86448eb3 0x1ec218fc31f08d5 0x15ec320446b8af6) (w 0x1e5e2bb8af48c83 0x2cba31bc2d10c6d 0x131c0d347b1898e 0x131e2598816834f)) (q (w 0xf623dac4ab150d 0xb4c44c43d9896e 0x1efe17488e28f73 0x287a137c26f153d) (w 0xe041fa47c3895e 0x158425243f587ee 0x12bc41a43f78942 0x9be259826e8943))))) (q (q (q (q (w 0x2462252c43b14dd 0xdc1d145618876 0x28a432247c786ea 0x22842d682531402) (w 0x19fc32187251536 0x102c35089a7116e 0x19d4148811301aa 0x280206ac003055a)) (q (w 0x2a6c45085ad04a6 0x1a844d388b70e4a 0x17341a28117081a 0xab433a86010c06) (w 0x131445046038006 0x269c45b87251536 0x3aa262c0030d42 0x105a301c6030222))) (q (q (w 0x13d4281863f02ae 0x16b417885d50dce 0x185c54d85a91142 0x25e426288b70e4a) (w 0x180c20586a1134e 0x228c156867501aa 0xc1958331065e 0x176c18f86fe81ab)) (q (w 0xd141a181130562 0x2334203840b1142 0xc1568675115e 0x1a4c06a83fe882f) (w 0x3561978331082e 0x1bbc18f84ed0a11 0xac417885530c7a 0xdf42d4833f0686)))) (q (q (q (w 0x101c20588a10b5a 0x252445788cd0e2e 0xc06a83fd0d26 0xac646983fc81ab) (w 0xc333431f865e 0x13162bc858c882f 0x11da284c69514b1 0x253433d86cf166e)) (q (w 0x11a44e986930d32 0x191618085c08c07 0x177a333c8c50271 0xd0c24646958222) (w 0x4ea3e5c4690dcf 0x21ec55247cf8222 0x2140f382228fa7 0x18d4358844e8fab))) (q (q (w 0x1ac61a1840c889f 0x1f6e08982910571 0x22dc47989eb07f9 0xff401489868fbf) (w 0x205e00188f307fe 0x3aa41ac24f0a19 0x3ae00185cd0c02 0x279a300c0f71571)) (q (w 0x10ec3d548438886 0xfda421c8430f3a 0x16d42b848998a36 0x146c2e345b58b72) (w 0x234e47284088b73 0x238e08f811b0d89 0x15ec25384e51195 0xf6c1eb8858894f)))))))) (q (q (q (q (q (q (q (w 0x246654b845c9197 0x444089811701d5 0xbcc08a82ba92bb 0x42c223840a92f7) (w 0x261e339834c888f 0xc22284491235 0x27ae0c5813c93cf 0xc3514a1f8216)) (q (w 0x28a60018a288d47 0x222e6c0030b99 0xc2ed40098006 0x275600189d48bb7) (w 0x25522ebc0030bad 0xc31e49558006 0x28060018a008c7b 0x8aa2eac0030ba9))) (q (q (w 0xc48d422b8006 0x178e00185e29237 0x40251ec0031595 0xc40041018006) (w 0x29be0018b0e9003 0x21da001c0031671 0x15dc4104a878996 0x2a5e3d68591151b)) (q (w 0x12142eb862503bd 0x189626a87ac890b 0x221254fc5d712a9 0x134426584d51492) (w 0x2a9e1ea884c954b 0xb2255cc4cb0f59 0x26c1134acb917e 0x17342f84adb89aa)))) (q (q (q (w 0x20a203ec07d0be3 0x2bd6262858d0aea 0x27f2587c3d50a61 0x10cc4fe4b2f8876) (w 0x10be234842e9667 0x2cde2ba8577110d 0x1b1259cc1110ccd 0x21c400d8011002e)) (q (w 0x34c02380ea9687 0xff4203840b0052 0x1c84479897907fe 0x10ec3ac872f0e3e) (w 0x2d562ed837e96a7 0x2d5e1e4833f06c1 0x253415c8551091d 0xbc1104b598ca2))) (q (q (w 0x90c0b64221844a 0x27e60d889f88487 0x28325adc0d301d5 0x26825afc4390866) (w 0x1c16161870503c2 0x2d524d0c2f90b8d 0x15fc4154b618656 0x2d8e169802a9057)) (q (w 0xe4a5b2c05306ad 0x1eec152857101b6 0x1da23ddc4e709d2 0x19941a64b6781ea) (w 0x10ec06a4b69941a 0x3640aa4b6b8b32 0x28a42d74b6d82a6 0x126e27e849a96df))))) (q (q (q (q (w 0xf720c4c1890279 0x15d42df43dd8bfe 0xcf456945ff911e 0xb144d982c695a7) (w 0x164e2c98474858f 0x26ce52c88e91125 0x2dc62c7840f10ae 0xd825b9c43b0269)) (q (w 0x15ec2df4b758686 0x261e2ed898696ef 0x21c25bcc1130815 0x13942658b7b8f2e) (w 0x130c5bd4b7d89ce 0x13941188b7d0516 0x25725bdc4e7046a 0x1e9a5bec3fd0052))) (q (q (w 0x10c421e85c70602 0x2bea5bfc4e509d2 0x2bee21d81970222 0x53407980ed0645) (w 0x2d9c3c34b818346 0x65c40782a116cf 0x2e1601381ba9707 0x15d45c3c897101d)) (q (w 0x10cc129891a9713 0x1bcc18b845f0a5a 0x6dc54c865b0d72 0x215c04c88650446) (w 0x283c21a83d50796 0x21ec23484ab09da 0x9ac41f84d9032e 0xa344458b7b1106)))) (q (q (q (w 0x8c411a8b890b92 0x103c45288569717 0x6dc4078a3310f6 0x2e2c3b480950446) (w 0x2e242e4888b051a 0x21c42ba82350462 0x15c406f82c89713 0x20944078573052a)) (q (w 0x139c1c884e905a2 0x2e265c4857501bf 0x222c34c83d51431 0x225c43d85c913a6) (w 0x215c1a1880f0aea 0x2e243b4840f10ca 0x28664388b7b1106 0x16445c4c573101d))) (q (q (w 0x215a50cca190aea 0x220c20788651612 0x7b41644b8b96f6 0x1da20f6c2950ae6) (w 0x28644478b8b01be 0x222c14389da81bf 0x1da420788570ac2 0x160c412886505a2)) (q (w 0xe1c27280df0af2 0x2dec44184e3071a 0x37e4388a19111e 0x21920f6c57903d9) (w 0x2e2c438456195f6 0x276c2b0876893b7 0x203a2b0c87104d6 0x15840f6c82503da)))))) (q (q (q (q (q (w 0x37e50c888f01be 0x1eb22b0c9db0ed1 0x2bec43849db9712 0x2e36168826b10ca) (w 0x209224dc4ab0935 0x223c06f89db171a 0x70c1114a199432 0x3d43c34b8d811e)) (q (w 0x16442b2880f054a 0x37c50c87691712 0x28662ae82c481bf 0x1da442b809706ed) (w 0x25dc57d833d0686 0x165429f887110ca 0xa245bd888304d6 0x75411a82310516))) (q (q (w 0x1fdc1678b7b1106 0x2e3c4ed8824971f 0x2bec0f649db81be 0x2e2c3b482d510ca) (w 0x37c4ed87f704d6 0x17c403d49db90e2 0xd2408b840c8be3 0x10c4449886495f7)) (q (w 0x2e2e4578b7b1106 0x16f4218845d0d6e 0xf1c27284e90aea 0x139427185c90a82) (w 0x17242a083ed10ae 0xa2c4ed888f10e2 0x139411880df0512 0x116206fc4e3046a)))) (q (q (q (w 0x16fc1c8838d0602 0x139427485750b7a 0x203c52087868513 0x276e1358209036e) (w 0x65c18b8b8b0cb1 0x2e3e171826b05aa 0x754167862913b5 0x1da414488251716)) (q (w 0x15d42df85bd171e 0x2dec44184e509d2 0xc5a144c0df0952 0xa2436e49db832e) (w 0x8c40fc828b0a46 0xe4a144c0df046a 0x1e1c0a58a3101da 0xd5402e81970ed2))) (q (q (w 0x6443d3817702f2 0x16fc10e8b7b030e 0x139427485750b7a 0xfbc1188235051a) (w 0x1fdc26a838709a2 0x5de1c680df0512 0x118c35e86f715c1 0x222c21883d502ee)) (q (w 0x134443d88570b7a 0xa243fb84d50aea 0x12a413584e509d2 0x13b443d417781be) (w 0x14f426a828a82f3 0x8d411880df02ee 0xf540bc8a0e8513 0x12a4135828910ae))))) (q (q (q (q (w 0x37c0bb853d1116 0x25a44b683928513 0x46c592435596da 0x16241aa496d81da) (w 0x6443b487a70f0e 0x8741448187032e 0x5dc29e828d0516 0x21c4118823501be)) (q (w 0x754167897682ef 0x1b741a1887103da 0x8d4118828b0a46 0x5dc44787f701be) (w 0x7b64328b7b1106 0x25343788b0f10e1 0x215c254826b0dce 0x13f443d846909aa))) (q (q (w 0x37c0f684d11116 0x2dec4418177111e 0x159415140df90ca 0x1e410841778aaa) (w 0x87602d835883db 0x866028821903e9 0x1bba144c8af1125 0x140448d428b8c7a)) (q (w 0x15c406d83fa86ab 0x7dc2bc82951316 0x139c1c8823509d2 0x37c2b9821316f6) (w 0x14f60cb8b6681b7 0x72c13589170ac1 0x14f406d81e7104a 0x15cc151828f0b22)))) (q (q (q (w 0x86c109887102ee 0xfbc065456181be 0x3d42078147014e 0x37c10c838d070e) (w 0x8c411a828d16f6 0x1da41688904814f 0x158444785c9014e 0x15400581cb04d6)) (q (w 0x14f406d81e7104a 0x15cc151828f0b22 0x84c4388177112e 0x2ce210cc0df0436) (w 0x29c218876905a2 0x223c43285c90b8e 0x164410c82e305d2 0x39429e8177112e))) (q (q (w 0x2c2b984e509d2 0x36c0f3882500aa 0x37c10d821310e2 0x203c06f82130542) (w 0x36e25a8602814f 0x203c2b982951495 0x4c273839109d2 0x29c0f9857903ea)) (q (w 0x4e5bd80df046a 0x13a417182e90bfd 0x44401540a789ca 0xc5c32c88b10576) (w 0x102a06fc277032e 0x290c39741f392f2 0x219427e843b0222 0x101a109c575111e))))))) (q (q (q (q (q (q (w 0x15d42de843105be 0x220c1a184a5111e 0x219442b879707aa 0x139c274840f10e2) (w 0x139400985431116 0x2e1a10cc59509c6 0x139c3cb88830426 0x139400985431116)) (q (w 0x29c10c876909c6 0x29d440740a790e2 0x2092053c0a7104a 0x232420542138af2) (w 0x86e21d81110433 0xf541a1899110f5 0x28cc207886510ae 0x139c27287971106))) (q (q (w 0x15d405385c91116 0x2cc41094235901e 0x1adc20788cd0b22 0x26b41a1845d10ae) (w 0xf1c27387971106 0x4c05385cb0a8a 0x219421d84e309ca 0x203c11a888f0ae6)) (q (w 0x6dc113421390e2 0x3941878648846b 0xc3e0888b4d056e 0xe1e1478961140d) (w 0x4441878a131561 0xe1c43284e509d2 0x1da443881970aea 0x222c25584ed0426)))) (q (q (q (w 0x1c3c44180a70b92 0xfea187c4e709ca 0x15c4152838781e2 0x13a41878825052a) (w 0x1e1c2ba84e70722 0x1e1a187c80f10f6 0xa542b88931070e 0xc3c1688825101e)) (q (w 0x139c1c884e90aea 0x2dba187c2130ed2 0x211c3dd4387905a 0xb8c1748825052a) (w 0x1adc55488cd070e 0x15141e384650d72 0x1e5c0cb85cb1106 0x20fc27384e309ca))) (q (q (w 0x84c3b480a70026 0x21c4187888f0b32 0x862053c80f10f6 0xb4410d42198876) (w 0x20944328871070f 0xc3c44780a70af2 0x29e5c482130ed2 0x18f4218883115dd)) (q (w 0x2c3417182e50b8e 0x1b34580421381be 0x1c343898715129a 0x10ec22e430f88d2) (w 0x14b418588c2894b 0x253436d86f10e46 0x139e2cc84fd09da 0x14f62398a1d06c1))))) (q (q (q (q (w 0x11a42548343065e 0x21ec42b888b07aa 0x220c0bc887110ca 0x134444584d50996) (w 0x26ca0bcc0a70fee 0x1164180882503aa 0x15d42df85bd0862 0xe441c684e509d2)) (q (w 0x219443d86dd02f2 0x29c44584c31106 0x117457c86b68a8b 0xf1c2a2888f0876) (w 0x4c27184e50a8e 0x220c36e88650686 0x21c4053888b0986 0x220c58486dc8027))) (q (q (w 0x172444788710986 0x2194053888b0026 0x37c5b887688027 0x754167880f0ae6) (w 0x11641718301104a 0x15d459e85bf0862 0xe441c684e509d2 0x220c009852302f2)) (q (w 0x2194053887b0992 0x37c5b9888e81bf 0x4c13b84a909da 0x21ec264888302f2) (w 0x2bba06fc865014e 0x444109438d8862 0x203c56b882503aa 0x13a411882d5032e)))) (q (q (q (w 0x12a441f84d909ca 0x21940bc827703f2 0x13b42c084c91106 0x4c053887b01be) (w 0x166c137891a8427 0x2bbc45c83d10796 0x8c6276883f09b2 0x25a451c8b6d0725)) (q (w 0x1d143d38787012e 0x9be0c381990322 0xad2118c4a90461 0x6dc15188b1051e) (w 0xc5c2c9880f0cb2 0x209417181d5059e 0x8c42188b7f0b8e 0x13b4109876904de))) (q (q (w 0x9dc25484e509d2 0x21ec234801302f2 0x1604264888310ca 0x29c06f85890b0a) (w 0x4c29180df0b96 0x12a42768a0e81bf 0xf540bc8277014e 0x84e00980df10ae)) (q (w 0x1bcc3de81b71705 0x29c25484ed0a66 0x215c1ea817904ee 0x21ec109801301be) (w 0xba408887308027 0x16a44e889d2814f 0x5e64be867c81bf 0x4e2009c01310e1)))))) (q (q (q (q (q (w 0x14142d642138206 0x187c0dd4231887e 0xe462eb8a3c84df 0xe4e0dc833508ed) (w 0xd9a26cc3cf08c9 0x74c4ea44e380f2 0x43c2ed44e59402 0x9cc4aa44e9820a)) (q (w 0x151602189d48a0b 0x25522b0c0431621 0x1fc495458185da 0x17fe21e89848b5b) (w 0x2752301c43306fd 0x94c24746dd822e 0xa744cf46e7849a 0x1d160cc8b288e47))) (q (q (w 0xd340218049041d 0xecc1d58530869b 0x3e407886868a63 0x1e1e021807c8ed3) (w 0x13a42ed83490819 0x1eee27885328f4f 0xec458147f79582 0xd62407c449080e)) (q (w 0xdcc06783c1015a 0x2096024820c8783 0x204a41fc52b1111 0xa4a42bc79311e2) (w 0x1f7c1bf42938bae 0x219622284490b32 0x1e6a0fdc1fb14a9 0x1ea2438c81914e6)))) (q (q (q (w 0x84243dc82714e6 0x254a441c021004e 0x137c37f488b852a 0x2b402e488f89c2) (w 0x23262be82cc9187 0x2aa482c2eb1401 0x153c2d440ab84a2 0x232402a81f4922f)) (q (w 0x157c2b485170a1e 0xc040c1857d0b82 0x10c41240558242 0x11401f820c8a2f) (w 0x14ca01fc517081a 0x116418837f073a 0x8360d981b10589 0x8e21cec11312a1))) (q (q (w 0x4c27c42398026 0x145e00989c289f3 0xbe22afc0130d3d 0x4c52b42f98026) (w 0x4600980108d3f 0x6a00bc013002d 0x4c21b401b8026 0x20960098b18886f)) (q (w 0x27e2464c0131341 0x4c382492b8026 0x1c1600886c68027 0x1e2a4a8c1270585) (w 0x25de3bc876f14e6 0x25524c2c2770a65 0x6c357499f85ca 0x6ec54c49a18022))))) (q (q (q (q (w 0xece1d988dc9367 0x1c12470c8e10d61 0x60a382c01b002e 0xc044788b250b86) (w 0x170e2be81ad0242 0x270e008801b0d09 0x170a4e8c3030471 0xebc58845c3833a)) (q (w 0x284e1a2840c93f3 0x28760d981af054d 0x16e62bd83030b71 0x1e02509c1171425) (w 0x6843954a439296 0x68c3964a4b833a 0x1dd2525ca4b0ede 0x13b423d492f925e))) (q (q (w 0xd0c234853c94af 0x254e0f3895295c3 0x8e2577c0b10191 0x8e257cc27d0506) (w 0x257a17ec2fd05ee 0x20a414a882b113e 0x4e17c801292bf 0x5aa580c1bf13dd)) (q (w 0x3e43604b0382b6 0x190a584c74b01e2 0xa544a946438b36 0x2c6604a874092a7) (w 0x270a59ec29d1055 0x5c4d049c3802e 0x2d3614a882a9343 0x1334415856d0df1)))) (w 0x16cf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,314468809833471633322033012791),(3,13134550210374361751588),(4,1805979735667294212),(6,86871620378757),(8,119860593524869),(9,9408663730893022838934),(11,119860593524871),(13,119860593524883),(14,85771705958532),(21,6678158251129471049753),(24,972885831676248197),(31,846840451219166201878174531591),(34,555401969594952438438998576675246869856304),(37,84929621543246900267909127),(42,5192928280800834982871931223793817),(58,84627500849877976820662289),(62,178283314408939000453610389508),(83,4685896380919713292313),(85,9961593115210722435078),(90,127006949040225),(96,67102393548584484380786833),(106,4686022485559650885687),(107,15975105562108967944211),(109,3800484190580187365417),(111,67077457879113),(117,2435078315666797805572),(128,983009018435187404163063734297),(131,1148552061573202136),(140,9261373541367982907558),(152,1144046262788169902),(154,38387564223371075929227312),(176,127006949040254),(178,67103537305263849730130062),(187,16577372324),(188,38387896287281850478157894),(196,84626873547985631519580168),(210,1585320400047570961),(211,9076883578782177681577),(212,131405062922374),(213,609136625549358429276619456646),(214,6752269527285920596103),(218,124804368744580),(221,160531382312964),(222,160535408844804),(226,1108019664322625688),(227,94569275629700),(228,98967590576260),(239,10847144907794660253702),(246,732891938021731965830582009881),(247,1040432131183132807),(248,819750800968704134),(249,231453506592790),(250,1035923583082487942),(251,1035927981531652230),(253,886398317425758372751909134373),(256,12986944721041146568736),(258,871608923411475773052359835680),(261,9039706321523815121043),(262,135252682399907),(265,84626873656075871068520467),(268,4685909891718595403798),(269,4685909891718595403801),(270,126457663250599),(271,792726454291046533),(272,1044931881915957381),(277,26911522862),(278,139650795937950),(280,14093884496543895789647),(282,1044931881915711525),(283,134152969429160),(284,102266259734690),(286,9445818464106941382829),(287,8560104494653659848837),(288,8744801622820511883400),(289,8744747577974843482260),(291,7261894951168312449306245093253152),(292,115463853326510728799461423),(293,10330428905398617710597),(298,130870278536229392593764366),(301,4868293341433909987079714912698504),(304,18740416487087378012569622),(305,609136625549358428175966994566),(307,131957436235919),(311,222104033468420),(324,1860043277261791305),(325,24629821486),(329,2435213440148293337092),(336,12148048020),(340,1098977826827304997),(341,3800484190580187103254),(343,11274756136),(344,468418346611146760),(345,693270905441204571307908472854),(353,104465886920854),(355,74357424264358147099312296),(357,2892057),(364,628940642055360348704992313486),(366,9076897086833086128283),(367,188572754493520),(368,9224227823600260079773),(380,1148522920622260386),(382,860288145685758111),(383,1107986125795221654),(391,943344466148634024904693162025),(394,9076901597031260020902),(396,80273342496835),(399,468429891953041416),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,12282404997),(406,13134550210374361784393),(411,11953940561512800755716),(413,13691822212),(421,12027664488512367419398),(422,54172044679000361373051270024059551785),(423,54504960150234700186573878032471719942),(426,279808000481163911958102638658),(427,113263121064070),(428,126457663250566),(434,2109568691251538389299769932824584),(436,3449113),(445,218255742771204),(446,210015244607582),(447,15053020595190753755202),(449,923326993851793540),(451,572010484828921881),(452,932334193106534532),(454,552155413660648863493387583520),(455,986377388634980484),(456,32038969410704325728059396),(457,13134550210374361489413),(461,12027664488512367419431),(462,11437373172956122243091),(464,15680218895398507937804),(465,8560262138234951237764),(467,486445941139456068),(473,108202698242202936055291974),(480,38552277347015212295478140490153599112),(492,1657386792057905169),(494,2150173129678439523142843855552528),(506,131955422724240),(507,1071984270166769830),(509,14631461010),(513,186923755315220),(523,247610980104290664207699984388),(529,7416352313389977116820),(533,1810588),(535,3837386693623442341908),(538,468429893161066573),(539,42540468488705584999613937695572877457),(544,12986944721041146249247),(547,1540281106178498585),(551,2555846082366163931527589801771038),(552,22817841229),(565,17114734823),(566,1884387),(568,36876111769418563821543456),(578,2251607453362558651177463149805572),(586,1720444884831887391),(588,855784546461016217),(589,4685981958111746310192),(592,13208364209366676987945),(594,1585336894333050960),(595,631419243840446821342454792354),(610,140753864818871),(611,108203546837467422882455593),(620,1585320400316342304),(625,99135754491495030840434713),(626,262463237633873295893512470532),(627,13245334264205521248357),(628,15089828501747556081668),(631,11437445227251558137903),(634,1639371844329701452),(636,9445818464106941120684),(642,222108932980785),(644,12581143384562709635110),(645,13503584177088541343790),(646,13503584176538181550126),(651,9445818464106941382860),(655,1080995317645164718),(656,1144046262788145326),(664,13577312602189103489072),(670,267426484283635819374929559620),(674,14647034586384019038212),(681,235303676428338),(687,105015844151461),(688,12617964789823162097671),(689,63777589254200074196631684),(695,93695551301644764265496583),(704,222109872504895),(709,1153055661200564440),(713,2190757759251544524219286053765156),(714,17181769944),(722,139654822838458),(723,13134635780416750764100),(726,65287861030954679141539975),(730,77682892848727232232439986),(731,89620802109591),(732,9408965504507206557855),(737,631416522170802078854182805652),(738,113260906021007),(742,1751936540138848260),(743,3481897),(744,100066832883737),(745,62870636662092569238446216),(746,26106216494),(747,1823994134176776196),(748,227054990180374),(749,1842008532686258180),(750,7748447747163028619411),(751,463918595274096660),(752,2629913),(753,477411250738151442),(754,2924612),(755,252219172996694036),(756,97020466474680590499446801),(757,219905949851666),(758,15237262836703147900950),(759,2301972),(760,178283313818643190094904737796),(761,110921600388884028708667396),(762,3350793),(763,3318029),(764,3318031),(765,3350799),(766,3547409),(767,1540284404713578527),(768,7969808679346279424133),(769,1010191112170186332089059213378),(770,1044928025571155977),(773,18740416455553383655456788),(774,2433305),(775,3514649),(776,3547417),(779,3318043),(780,3318049),(782,3252517),(784,3350821),(785,3252519),(786,1098997069824581801),(787,3350823),(790,3449129),(791,26296719373020322945351702),(793,3547433),(794,14499618272979467206722),(795,1396146123605008409),(796,14794766178158820032578),(797,2891796),(798,27448393774),(799,14942340130748496445506),(800,1148550411634589793),(801,229254483370010),(802,77380661420849020725026975),(803,29319919505397767626555414),(805,3449143),(808,3547447),(809,14757962747158930505758),(810,3350847),(811,1585320400987086873),(817,3547457),(818,3252551),(819,28412966746631784064270356),(820,2150183033198643116711202311913476),(823,3252585),(824,3318087),(826,1491011),(828,3449161),(829,3481929),(830,14093884496544566927454),(831,229256362475570),(832,80273342496875),(833,572010484829044768),(834,756685010740740136),(835,80273342496868),(836,900800198816596040),(837,1143994578694602878),(838,2271892346101135253292025345753104),(840,14462814868921438027822),(842,3800421132487614472212),(843,6715326459403781218327),(845,8188166164),(847,9408663735841026490518),(849,945824577910313309923586064462),(851,257522661221262928768196198422),(853,1080944183911415920),(854,80273342496854),(855,819735405523927094),(856,1540287703248609302),(857,1035908187637710950),(858,72845344589573134576918664),(863,3514721),(864,684627416702812184),(866,80273342496864),(867,98965845491844),(869,3416421),(870,3449189),(871,3481957),(874,108504929485408270180204552),(876,3449191),(877,3481959),(878,119989097627488584571437060),(879,67076987920452),(881,657604719426961424),(883,13208337187768711503919),(885,186923754921989),(886,572024229395562527),(890,279807698323500495343442067494),(891,3481969),(892,8560329705973257527465),(895,227057339220018),(896,1080968925809049744),(897,70124339162745081489850500),(898,119860593524916),(899,7969817686545936883860),(900,1035937877538299975),(901,122407650373614628820762655),(903,1148548762434330850),(904,1080990366486749295),(909,1616862093402554430),(910,139651399532613),(913,63475357754257671850197139),(919,1720444884026662999),(920,38386863152497589892866070),(924,824257698124193924),(930,11806353090426586865681),(935,140203907670242),(940,548888),(941,15680218908594258329636),(948,815237854217158756),(952,1148553161286230248),(953,11437787504121840328726),(957,1585329197751541785),(963,178284826525543290864759021572),(966,1148553161286230185),(967,711649014467035166),(971,1071984270166999137),(972,689133764974657566),(979,1012738319093439244299231444996),(982,134155989614775),(984,1085494515534733448),(986,13208440776058035019846),(988,10330424401798990340103),(989,13577312602188096839728),(990,1878060425221546020),(991,15237582613717503492121),(992,122608969900183),(993,255046175978743031858834210824),(995,8560262138234951344264),(997,108202919607636520111628361),(999,84628017358724685071810568),(1001,119860593524836),(1002,8560113501852780404871),(1003,99136086640987943144554504),(1004,1589840494832894014),(1005,11437373169657520111635),(1006,31435650338658765123092488),(1007,27985395789),(1012,252219172996677640),(1019,13578334924252922880048),(1024,14647012062339038109700),(1031,1720563082667417679),(1034,12654952880505891864644),(1035,15385061975321238192134),(1042,631422264494694302494345109649),(1045,1040432131183288470),(1046,572010485097414688),(1048,123314603042287727034376258),(1050,13503584176538181550119),(1052,1585320401255530527),(1054,631405943996115999699363946653),(1055,111230030337156604477898832),(1056,1657386792460812336),(1057,139648580722783),(1059,104465887043719),(1061,31435650338658765257310216),(1067,6752319076777224814622),(1074,126045569810004671625617474),(1080,77076400513297743734030366),(1085,77077876252823643182514206),(1089,89464347826477860678443013),(1093,1148518522441482390),(1095,27716837426),(1097,1540287703718486089),(1098,1540287703919812687),(1099,140753999036597),(1100,9408884439712303276198),(1101,99517413433477),(1102,1107989974220185750),(1103,99517144998021),(1104,210015244501054),(1105,69824827285535),(1106,62129185562660),(1107,134702926446646),(1108,279807698323500494243930439716),(1109,232759024105024499357919133704),(1110,12618009843414641926169),(1111,3383639),(1112,3383607),(1113,153521491862174761383691993096),(1114,1720444883153903647),(1115,3416445),(1116,549498534677430304),(1117,2810177),(1118,12282405028),(1119,1071984270166614182),(1120,84628017358724685541613588),(1121,59847953106111429574983815),(1122,154487692648470),(1123,15237582613717570740246),(1124,631424986976139917556459077794),(1125,1080973868241920017),(1126,3383679),(1127,3137917),(1128,6678442018044948668556),(1129,1589822351347335190),(1130,134701315702838),(1131,4501514520123631337520),(1132,4501514521223411597392),(1133,4990022473769221389124531729342606),(1134,13208364209916567396422),(1135,119303454654488),(1136,1535784103621238806),(1137,716156463525953632),(1138,2892119),(1139,4686022494356415168544),(1140,2941271),(1141,1148518521434792086),(1142,140751985516713),(1143,9445705843319192862760),(1144,1148518522240098454),(1145,3416405),(1146,2892117),(1147,436900846740488224),(1148,176478126473248),(1149,3449173),(1150,1148518522441425046),(1151,1720444884831944759),(1152,3121509),(1153,210562987048992),(1154,217710416355359),(1155,57429843203460139597349006),(1156,725165861938307102),(1157,5866771764703841648776),(1158,119309092462664),(1159,67101249760377172994998414),(1160,16576921686),(1161,51682885156884),(1162,3023207),(1163,25502253107),(1164,436900846740570134),(1165,3911115110478942584878),(1166,9076622340864785694855),(1167,140753864687799),(1168,134152566505619),(1169,1108019662241996953),(1170,1585336894333083680),(1171,7969714103204348756103),(1172,1107989974219931795),(1173,1040433780048076967),(1174,1108020210789826710),(1175,756693258352263198),(1176,134152700993684),(1177,9076843046387410083975),(1178,119307279974472),(1179,2924885),(1180,3984965149814424109076),(1181,3837377684774584614932),(1182,187473242751008),(1183,8781695141206178586793),(1184,855784546259771542),(1185,134152566579347),(1186,1724912745901850656),(1187,436893148883714068),(1188,3514709),(1189,725165861937872926),(1190,3383655),(1191,609136625549232319139190980758),(1192,855784545655709831),(1193,9408663735840825065607),(1194,27112849454),(1195,8560329678483520290951),(1196,1040442026653720711),(1197,77077212179048040338997390),(1198,3210030736638981873668),(1199,628943362101538473825409155126),(1200,134152566751253),(1201,12282405012),(1202,31435871780660139646042134),(1203,11437553313642615029798),(1204,972864940955279495),(1205,186929056915476),(1206,6235715655576511996049),(1207,139652943691931),(1208,76774132205442189797539982),(1209,86871619936289),(1210,140753864818919),(1211,6678424000345823166494),(1212,3449175),(1213,93696436884972440863948831),(1214,210562785665094),(1215,257520848090832965900827885576),(1216,15975132591953740505093),(1217,3137847),(1218,13577312604388730732585),(1219,252563344724350999821138575364),(1220,1148518522240098457),(1221,100617461989524),(1222,1540300898059345990),(1223,2793801),(1224,508962288599375942),(1225,9408965508355497320607),(1226,4686022487209387999264),(1227,11437260579666835742739),(1228,436893148883615761),(1229,3416132),(1230,1144006670839177256),(1231,222108462866487),(1232,981897982156128310),(1233,210562987049040),(1234,84626873593025476285349905),(1235,3514711),(1236,170979897163798),(1237,227055460081734),(1238,69825498636358),(1239,155033153003541),(1240,187473242865696),(1241,126041290102328077117095940),(1242,53332622385172),(1243,131953610039350),(1244,1107994922022486151),(1245,3579028672358461603872),(1246,1585329197751541792),(1247,62870046267194771252543621),(1248,12147916837),(1249,981897982156013608),(1250,1148555905367113890),(1251,609136019573621941037767655577),(1252,1098977826827378841),(1253,12987016787982039646225),(1254,100067638190105),(1255,3449029),(1256,9408699767386824523935),(1257,22817841225),(1258,1787965337157812228),(1259,7969898756287098986646),(1260,572010484829044756),(1261,11806353090426586923033),(1262,131954817998920),(1263,140753059258521),(1264,131948442361897),(1265,13423247429),(1266,35893233098708137563563738014480908328),(1267,38387305910397901178683438),(1268,109963377156150),(1269,10330428899900589785096),(1270,22818234436),(1271,134152700993700),(1272,810727104274112585),(1273,74357940935336641831592114),(1274,34156213156237183216386080),(1275,208915397484645),(1276,12618000836215991361561),(1277,2109509262572796326225276819390472),(1278,53332622442516),(1279,1108019664322633881),(1280,26575978542),(1281,5903665252851260727429),(1282,3375124),(1283,7248175124),(1284,13134635782615975370820),(1285,7969898762884168753285),(1286,14610298737421724516418),(1287,34156139369260888378179616),(1288,9408965512754617630815),(1289,1540278906215915527),(1290,31435650338658765257605152),(1291,4169419077551936552992),(1292,1108020211259728038),(1293,9408830389920510238877),(1294,134152566628500),(1295,10330568525233336295432),(1296,1144046262788087982),(1297,8117288054694178070661),(1298,1265545583910060064),(1299,2793753),(1300,4685972950911753486402),(1301,2066283051829241782292),(1302,53332152991775),(1303,53199193175658590463164552),(1304,7674552683927042113669),(1305,135255501242549),(1306,104465887043734),(1307,905316444572688532),(1308,7969898751339095335045),(1309,6198822165229935296552),(1310,222108462751785),(1311,1107986125592780823),(1312,99516809453721),(1313,88520954478622),(1314,12147826821),(1315,12147007509),(1316,1080973869248733255),(1317,88520953937936),(1318,9445881518900173889726),(1319,99135754491495030840434705),(1320,15348200036564627947600),(1321,62870636594538024132477063),(1322,13208364209916567396390),(1323,13134590744420476813348),(1324,13208332683068834390054),(1325,572024228724072470),(1326,69824827088918),(1327,1080961229026295973),(1328,71939277553794800009076881),(1329,6494006103054195196039),(1330,609140252142192199291855085715),(1331,12654961887705280823366),(1332,210015244632126),(1333,210015244443679),(1334,633902378211998707192077582498),(1335,421967749342159460831624699596527418523652),(1336,6288180879510229744508012237086742),(1337,1148518522441425049),(1338,140753059111093),(1339,11437373169657520111647),(1340,114912388505734),(1341,97318054699140),(1342,108202698242201285109932073),(1343,108202698242202934377373737),(1344,4501473983878291660877),(1345,62871559003799854209179781),(1346,17248944255),(1347,128104446869604),(1348,435807185773826451725500874887),(1349,1585329197751574560),(1350,135801900679222),(1351,84627500849882925092773910),(1352,3137817),(1353,106692389477358200485765142),(1354,8560194566646207381637),(1355,1099005866923573302),(1356,1878063174000615460),(1357,3113067),(1358,2292184664666116057853477416984617),(1359,3911007006491806842884),(1360,1720444884831576111),(1361,8523301078498788278405),(1362,128104446951495),(1363,900782054391332945),(1364,27985223757),(1365,14021128834667986427981),(1366,13208337187768711176199),(1367,13134568226422474448964),(1368,436900846740176918),(1369,108312969494662),(1370,732891939054749633958316810245),(1371,2109509262572796317218077564633096),(1372,1099005317168423081),(1373,12654934865557425012774),(1374,11806168435144679227423),(1375,515044718975996963971539378321),(1376,22817677389),(1377,15053047628335000698926),(1378,140203907678424),(1379,111225344855152483302244369),(1380,13023653535211940134920),(1381,74357719601440899416244374),(1382,972865490711117959),(1383,119860593524822),(1384,4169450606599229145105),(1385,8560194581487600410695),(1386,3691814546196360548097185681571974),(1387,100617462055080),(1388,572010485298741280),(1389,905320293467455641),(1390,14564261913),(1391,119688342092277903713206338),(1392,267426484357436310317410361412),(1393,62870636653085369849487496),(1394,77078245480477032680317118),(1395,1585320400316006417),(1396,16376045731),(1397,8560329674634894049415),(1398,1080983771162443888),(1399,53199193144132843315757192),(1400,25502253147),(1401,70125667467947571359654023),(1402,1153055660595724342),(1403,8560262142083645120710),(1404,1085469776657326242),(1405,1540287703248461831),(1406,633902378359595187678180262094),(1407,1585320400987488287),(1408,1098978926540464297),(1409,8117288055794293702803),(1410,463926293265309769),(1411,13134590746619634556964),(1412,815235105438089240),(1413,9113448230482069757992),(1414,436899197472735254),(1415,111225344864159682557190192),(1416,1540278906014588953),(1417,12618144960201368461385),(1418,10330613560679451508756),(1419,8560329682331811217544),(1420,761192458859872272),(1421,7969898756286629200020),(1422,74357498236005667501842567),(1423,9445881516149314142367),(1424,1108019664255647913),(1425,1148552061573071049),(1426,6235715653377287422097),(1427,193520556818463),(1428,11806195461140087308305),(1429,12148162708),(1430,1144046262788145329),(1431,572010484828733460),(1432,210015244501047),(1433,436899197472735252),(1434,1040435979809603750),(1435,16576921702),(1436,28412966746644428917776404),(1437,572016532814282784),(1438,1040432130579153043),(1439,1720444883154165815),(1440,1720444884228038750),(1441,119860593524832),(1442,572017632325910560),(1443,86871083065377),(1444,981897982155882520),(1445,1860038328989442073),(1446,1040432131384615062),(1447,1098977826827346053),(1448,1540300898059345942),(1449,572017632325853208),(1450,262470492037476332790507159556),(1451,99135754568063921825587268),(1452,8783305930102920443747412010647574),(1453,2435078316766510759940),(1454,34155991763769906499420168),(1455,119687567288493311217205314),(1456,2150158270770895451292580360273924),(1457,6678158251129403940889),(1458,113263121064073),(1459,8523301094442847772822),(1460,2150187984958800258232302042628102),(1461,572010484829069367),(1466,99135754595085519656919108),(1467,9445881521099197178046),(1468,1540282755446136851),(1470,12544177819577651224597),(1472,4381493223491685054086858595696774),(1474,160531382312981),(1478,8560104494653659881605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752312,get4 s2752312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c1ce824d03bd 0x10ec097845e96db 0x1acc26686f896df 0x2dce0f48b3496e3) (w 0x8924a8c1e712a1 0x47c0a54b7b95f2 0x2b344f24b7f810a 0x93c0ef49e5829e)) (q (w 0x2d861988b6083bf 0x2e0e09281270d89 0x2e1e07380e90bb5 0x2dc60da8b710d11) (w 0x2dea5c4cb7f0d11 0x2d9c415836b0536 0x1f425b3c4d303d2 0x1eca3e8c1b31056))) (q (q (w 0x201a5bdc1af1316 0x23a452c4b8b92c6 0x2e464018b8f8d62 0x6ae26581ab0945) (w 0x2e2e21d80e51715 0x2374474c8e90d61 0x2e4e1ad880b0e12 0x205623488150d61)) (q (w 0xee4049832906e5 0x200c36b899b077e 0x13ec5c78a550a3e 0x171c40485c90b0a) (w 0xee640585570b82 0x147a2c2cb8f1011 0x15c42e383fb0716 0x1c4c4e7803a971f)))) (q (q (q (w 0x27144fb81c1014a 0x20242368b8f0b2e 0x24c57a85c91022 0xee42c2880309aa) (w 0x7840f486c71016 0xb1407f81250396 0x15e45bd82ad10ae 0x204c3c9830112a2)) (q (w 0x1adc38485d88b0b 0x273e1ad877b0356 0x88c12e823b0471 0x200c26a80930442) (w 0x15e407f82bf139e 0xa74363829b0ada 0x9e41ed89f4857f 0x99c1c588db0e6a))) (q (q (w 0x23ac4a081e90a3e 0x172427d8811057e 0x16142b485c10b8e 0xc043aa8951032e) (w 0x15e421e87930b86 0x2dec4b18813100e 0x39449842bf8862 0x1ddc2c2c5730a3f)) (q (w 0x170e0728b8b057e 0x141c35c80d3102d 0xd245a2845f1562 0x1c2420340d3935a) (w 0x65c090875491b7 0x3fc52e8ab10f26 0x65c51b87549283 0x202c38480d3030e))))) (q (q (q (q (w 0x34e4d687ff01ca 0x34c26581e9129d 0x15e44d6833d1282 0x6644f1897e81a7) (w 0x2c940a5873500be 0x102a4a0c803033a 0x253e4d386bf16de 0x16142e180d3100d)) (q (w 0x25fe235881081a7 0x64455849cf9016 0x3fc0908793146f 0x200c4868b1a96df) (w 0x2c9c40586b70512 0x15745b788571056 0x23cc4f183fc8513 0x2c6e3c98b270d72))) (q (q (w 0x2dbe2bc89230242 0x200c59289f11281 0x1c2450b88089283 0x2dbc4a08b1a942f) (w 0x15e407282891246 0x42c42b4289900e 0x1adc457840b01fe 0x20424a0c55d08be)) (q (w 0x164426884cb142e 0x285e40388030822 0x9cc4d987f7082d 0x27542e68a010c36) (w 0x1bdc1fe8ab1021e 0x117c35c86bd11e6 0x135457a85c91022 0x65c4a08a1706b6)))) (q (q (q (w 0xa243aa80e701d2 0x1ffc15681f9100e 0x34c2c285791026 0x13b440840d38b86) (w 0x161406987768513 0x170e0858a5c81a7 0x27222e6cb0105f9 0x25062b987f7852a)) (q (w 0x1e7c50bc197165d 0x2c24093874c9603 0xf1c21d89189637 0x10bc34483731706) (w 0x7a410b82150d66 0x2acc1918687058a 0x3fc2bc812705fa 0x297458d8b01036e))) (q (q (w 0x2ba40df80ff052a 0x258c07880f9117a 0x8564a0857301a6 0xc1c2b181b513e5) (w 0x24c42e680f101f2 0xbfc16481b103ce 0xa542d58215146a 0x271210ac5730af2)) (q (w 0xc94162857103c2 0x49c17e868b036a 0x89429f85ca842f 0xca426a837315ea) (w 0x11a4217893b10b6 0xfdc29c85ca860f 0x221c2658af5044a 0x13c17c887f060e)))))) (q (q (q (q (q (w 0x4a442381e71372 0x22f40db81bf042e 0x15cc2bc8295055a 0x83210bc0f901e2) (w 0x85c3f085b70602 0x6fc34f420d8af2 0x6c40f3868b117a 0x3c407c820d0592)) (q (w 0x34c4a0821512c6 0x72106c579052a 0x85606c812301ee 0x36410a832701f5) (w 0x7207dc20d12c6 0x1e0210ac0f701de 0x24c410a874b142e 0x34c07d82c903ce))) (q (q (w 0x8342b98579052a 0x8e4532868a841b 0x22f40df846d0026 0x6c40f382a5064e) (w 0x2d3451a82ff0592 0x15e42b9820d01f6 0x2e4c40440fb852a 0x23944e5420d9006)) (q (w 0x10ec0cb87350816 0x1354110880704f6 0x8364088711041a 0x132c45f825d0441) (w 0x10ec489420d841a 0x60210bc807042b 0x2e44404430784ce 0x9f4110437389aa)))) (q (q (q (w 0x2a52106c20d09a2 0x26b4403422189aa 0x8840d5842f8e12 0x1b1c10682390382) (w 0x1e4c09081270eaa 0x3fc2bc87b314ba 0x83614d829d0ada 0x244a236c0ff042d)) (q (w 0x3ec069846d057e 0x177c405446d81fe 0x88411188030996 0xbf407e81c1005a) (w 0x8343c982c50242 0x3fc2bc87b314ba 0xd4551420d81b2 0x8322b1c0fd0822))) (q (q (w 0x83623680fb01a6 0x244c2dbc43d100d 0x229c18085cd8f26 0x200a3f0c0ff055a) (w 0x3f42ef80350442 0x244c2db87930242 0x158a2dbc0d901fe 0x36426585910282)) (q (w 0x158c2db880a8ac7 0x34c10688130fc2 0x83623680fb0af2 0x15e448984310771) (w 0x2b4c23243b981fe 0x23cc45786b9081a 0x10440cb83ff0d26 0x204c1dc8591100e))))) (q (q (q (q (w 0x3cc1b98755042e 0x1b1c405802d006e 0x7840f381e90582 0x11b406c820d0396) (w 0x3ec2bc80d301fe 0x6b60ce81ac805b 0xa0c5b38b650449 0x99451083bf0472)) (q (w 0x132c45f86f90b22 0xb2414d856d0586 0x285c40341e18af2 0x3ec06981ad0eaa) (w 0x704110842e835b 0xa7417e81ad0d8e 0x78416185790592 0xb415688d50b56))) (q (q (w 0x236a0d6c0fb0f66 0x1c843aa89791246 0x1e4c535844d0b86 0x16ac0f08579035a) (w 0x1ecc01682ad11aa 0x248c21741ad81f6 0x204424d8808841b 0x1ecc10f826b15f2)) (q (w 0x85c10680fc842f 0x16ac0f0880b035a 0xa7415688d50f66 0x3ec2bc82c90536) (w 0x6b601682c305c6 0x248c3848a2d100d 0x1e4c2e6810b0eaa 0x22fc2dd84c4841b)))) (q (q (q (w 0x204c475820d0996 0xb2416188d5035a 0x3ec2bc80d3055a 0x14244b541ad805a) (w 0x103c4eb420d9012 0x285c4fe8755030e 0x83440188070876 0x83440142179016)) (q (w 0xb40698216841b 0x3ec0d681e90396 0x10f431d8b26842f 0x87e2ae8857100e) (w 0x32a106c20d1015 0x294049819f04ce 0xa7407e87350b8e 0xf1c1ed83010ad2))) (q (q (w 0x1e4c42b8431057e 0x1ae432b845f08ca 0x65c40883ff11e6 0x13143aa88070b92) (w 0x87c10684d51246 0x7a410b88130026 0x34c01681ad0396 0x1ddc07d85790f66)) (q (w 0x132c4ba401381f6 0x10045098b86805b 0x193c4798865134e 0x1c9459840a58c92) (w 0x34e21d840b134e 0x2aa44d389f9089d 0x294207dc6490c9e 0x122c2278aa9086a))))))) (q (q (q (q (q (q (w 0x113a07ec4ed075e 0x1a9455486db0766 0xae407e8b110d42 0x20f411c40fb81f6) (w 0x16e428d811881fb 0x4660f2857b099a 0xc5c50f860514ed 0x1aa432c86070ca2)) (q (w 0xb44088840b1696 0x11920d6c18b05ce 0xb440cb8b110566 0x6640d2420d8222) (w 0x85e55d8b10834b 0xa9210fc43d146d 0xa64078815b0416 0x88608a821e8417))) (q (q (w 0x24f2159c1db1235 0x1cc215fc9d307aa 0x274a1b9c115089a 0x20454443b391c2) (w 0x10be2668aea8773 0x1aba21ac11316c1 0x28244fb446d8236 0x158e41389b70a13)) (q (w 0x11ac4af843b0d45 0x11dc2a684691042 0x2d5c38f8a41036e 0x158c291899b0cee) (w 0x1a6436789490e2e 0x20743bc801313a6 0x158e009881913d2 0x2dfc362811b0415)))) (q (q (q (w 0x70c07a894b0f3e 0x1a222dbc8a316d6 0x34c5bf80ff0416 0x16dc3cd884f033a) (w 0x158c4518a410386 0x146c38745b781ea 0x229443945cd8996 0x15cc43a85750f1a)) (q (w 0x134428987968bbf 0x2212289c891110e 0x8e4289878d0b9a 0x11a459b82a5052e) (w 0x1a64367847708ce 0xcbc2ef88a513a6 0x144e2b980f5143a 0x102c07e843d0f35))) (q (q (w 0x214c233895d0b9a 0xff45838475066a 0x1a6c38988fb0d9a 0x177e54c86a113ee) (w 0x1a243cd819d16fd 0xa942058299087a 0xffc1fe833512ba 0x153423a86d11292)) (q (w 0x277454c86a10bbe 0x213c2ba878d10b2 0x6fc0e1851310b6 0x28742db8a41036e) (w 0x15cc009867501ea 0x2dac3c045138ac6 0x1c5c28445b78efa 0x142634c89490d9e))))) (q (q (q (q (w 0x1e3443989d309da 0x177e19788750aea 0x2be411380850d15 0x2baa302c4d10f1a) (w 0x1aac44280850996 0xa5c37f84690c0a 0x2ba40bb82a3051e 0x1c5c349857313ee)) (q (w 0x1d220bbc9d31292 0x2212302c78d050e 0x88c30286ab03d6 0x2cdc5198149044e) (w 0xd8c1eb8343154a 0x18840dd8023063e 0xcb423b837f09da 0x5dc2a6859b08e6))) (q (q (w 0x7e415080ef01ee 0x1b3c2b980130cea 0x19dc5ab89d30d32 0x1e2a0a4c32f1336) (w 0x11a459b87890f1a 0x5240db88a508ee 0x177c4e986990d9e 0x176a0a4c573065e)) (q (w 0x5de44a837f15f6 0x144c2db81490ef9 0xa5c4e441498ac6 0x46c3d041bb8472) (w 0x2dac42843638d0e 0x66447b451390d6 0x9ec2e387410862 0x212a2b1c25d04b2)))) (q (q (q (w 0x16de02f8b190332 0x159c19e8563044a 0x21dc2e681e51132 0x1e3443e83d5150e) (w 0xd8a2b1c5730aea 0x1e822efc0ff043e 0x61c0ce88f7087a 0x87c5bf87a08c0b)) (q (w 0x52a2efc0ff0bbe 0xd0c30285df0b6e 0x21f41ea80f50ac6 0x21ac2b985750f1a) (w 0x6fc0e181bb10fe 0x15cc07a8a1d1482 0x4c40f851310a2 0x5260a487830292))) (q (q (w 0x7da0ddc33b06f1 0xa9c12b87c700b6 0x26c26a8adb0446 0x248c2bb8565081e) (w 0xed40dd433b8ae6 0x2cda0ddc3a30702 0x24ec234886d0d06 0x172c29f83790652)) (q (w 0x61c2bb8575081e 0xa940a980e50f06 0xd6402d8059044a 0x70c1d1833d0376) (w 0x16544e4833b036e 0x26c20785650aee 0x4c0a484d51246 0x10cc21a41498ae6)))))) (q (q (q (q (q (w 0x224c44a86b106c2 0x1bf219dca130686 0x25244e944358cc6 0x11a423b85138da2) (w 0x179423b453f865e 0x158e47a89d288ef 0x2b822dbc387109d 0x26dc413882107aa)) (q (w 0x177e40c89e9103a 0xd0c1ea84ed0a79 0x1d943b5876108d2 0x17961d988848a7b) (w 0x20544368197057d 0x14f408885e509da 0x394150453d865e 0xb440cb85e70c0b))) (q (q (w 0x14f43ae884f0222 0x23943bd453d8bbe 0x2a1c08886218d62 0x207c435876310fa) (w 0x1344265853d10a2 0x15cc00984110b22 0xd0c588463b8292 0x1d8c34a88768e13)) (q (w 0x1c3e0728851103e 0x20a440e8b13152d 0x1d84384886c8fc3 0x2cdc34a876c902b) (w 0x1f8440a857516d6 0xcbc2008693115e 0x216a34ac5770aea 0x1a5440c875d0b6e)))) (q (q (q (w 0x1c3c208853d09a2 0x15d42bb82a701ca 0x15cc009863b0aca 0x14fc3b2453d8292) (w 0x18ee5c3837e8b6f 0x44415588a51109 0x1244c346958b6e 0x194445782bb1622)) (q (w 0x1c3e08886d30d92 0x15443de8649056d 0x39c074870f08ea 0xccc23b470f8222) (w 0x20565c3837f0fc3 0x29415b828f0549 0x11a423b40a58222 0x29a41ec32f1042))) (q (q (w 0x39416882e9014a 0x16bc0ef82bc814b 0x13cc1bf80030c4e 0x102c23d833f088a) (w 0x23343678a131622 0x1a642a88651115e 0x100449d869d0d26 0xaac59b8599014a)) (q (w 0x19d441e85b70222 0xcbc2bb81b70ae6 0x132c34a85de8007 0x7e4001859109a2) (w 0x14f40db85730026 0x2052001c1490822 0x2c34234889515f6 0x65c42986a10bce))))) (q (q (q (q (w 0x21642658a9905a2 0x216c2ba878d0b22 0x1d74427811101a6 0x4c33a80031032) (w 0x104429e81b70ae6 0x188454340038292 0x15d43c6859110fa 0x1d8c5b5811110fe)) (q (w 0xc428881f10d6 0x5242b980130822 0x2962bb8b208007 0x13b407282a90e1d) (w 0xd240ee86a683bf 0x261c19a899a8553 0x26b459883b10e3e 0x2d4c08b81130876))) (q (q (w 0x2cc440b871e857b 0x44c08b82bd0a0e 0x19d4069843b16a6 0x4c3ab800306b6) (w 0xaf60a487610ec6 0x173411c81bf0541 0x1d44595856d052e 0x16de044842e8a7b)) (q (w 0x1b3c23a81b71612 0x1a6c1ff854d0d32 0x1dac276853d01ca 0x14f62b985750f1a) (w 0x246c14b82450471 0x1c544fb859b054a 0x1a843678333112a 0x6fc54c8b0708ee)))) (q (q (q (w 0x1d440728605036e 0x15d43c6876b09da 0x14f43b284690ae6 0x52400986750006) (w 0x87c30a815888ef 0x225408980d70c72 0x22bc199833502ee 0x281c49c859b0d3a)) (q (w 0x11dc34d83ff140a 0x13b429e876508d2 0x1db42ba878d0ed6 0xc2b98675057a) (w 0x1d8c00987570ec2 0xbb445040d78292 0x41446688170293 0x2ac435c86b7021e))) (q (q (w 0x207421d819708be 0xdac0d341598cea 0x6fc11c41778f62 0xaf615282a1052e) (w 0x11de2bb81770149 0x219415386490ee5 0xaa440a8b87036e 0x1cc4222844908d2)) (q (w 0x172a29ec0e50222 0x14f4436802d08ee 0x16ac2b980e5057a 0x14e41fb453d8f92) (w 0x177e0f5895906a6 0x1cfc04c83ed0ba5 0x179c13e81870326 0xa1c1f68a528c0b)))))))) (q (q (q (q (q (q (q (w 0x179c0c381930e7e 0x227c07886c50112 0x1f242b98605057a 0x1e0417483730f3e) (w 0xdce08882d10432 0xdcc43984ed0d35 0x86443585990a7a 0x56408882d105d2)) (q (w 0x35c00180130cea 0xdce01e85d682b3 0xa6444f89550d8a 0x91407480e712c2) (w 0x1e043e480e5057a 0x9ec11a453d8ae6 0x1b2c39f8b070132 0x102c59c86a10326))) (q (q (w 0xee211ac2d10222 0x3f439f83b98502 0x8d43cf81870326 0xb443e481ad1672) (w 0x62c2cd80fa835b 0x6b42f3869b140e 0x1e0444f89430d8a 0xb44088887508d2)) (q (w 0x13ec45440fb89da 0x128c1fb81b708ce 0x25641a9842f04d6 0x250c362808903d6) (w 0x3ec4368781113e 0x1e3443984ed0a7a 0x207443588750aea 0x3ee26a85730cea)))) (q (q (q (w 0x117c0d6ca8b0c05 0x1a8435c88950f4e 0x6dc0f28a991042 0xaf413d8227044a) (w 0x19d407280e701d2 0xdec5af42358f6e 0x11d422f8a8b066a 0x153436786b91272)) (q (w 0xffc34d869911e6 0x2b4439b8099046a 0x172441389b7032e 0x7e440f8af51052) (w 0x3ec26a85730cea 0x4c00180d702b2 0x78c06e86b2846b 0x60c1128181013e))) (q (q (w 0x67c13d80b10192 0x13b456887430132 0x1e3415e88850606 0x221c59b87a30f0a) (w 0x3262b98a1d09aa 0xa8448d81b70fc1 0x11a45588439161a 0x175c137881486f7)) (q (w 0x11a41bd82e50552 0x2c3407480e701ca 0x4440cb8ab10872 0x171c17181de84df) (w 0x146c3d485670ada 0x11dc2e581190b9a 0x225c168835b0ae6 0x158409e41df89aa))))) (q (q (q (q (w 0x3240ef82bc8553 0x19d40fc826f166e 0x87c2b980e5143a 0x65c55884390862) (w 0x56407d82350222 0x326009800301ae 0x250c4aa83730d0d 0x1e0c15e8245113e)) (q (w 0x39c00986750192 0x39450e80d701d2 0x77455d40c98ae6 0x191a0efc7a70692) (w 0x10e41e5826f868e 0x65c06485e686e7 0xc0ac80fb05a2 0x35c11a81110026))) (q (q (w 0x3260c68ab08007 0x35e28081db091d 0x1de207dc4f11235 0x1b1a0acc6af01e2) (w 0xf5419d42358236 0x134426588111016 0x13ec58788108677 0x95c0fb87970e9e)) (q (w 0xdee111822704d6 0x2294405874f1021 0x2964405442f8a7e 0x88c1bd81cb03d6) (w 0x2544f8831e86f7 0x6dc1bd447780be 0x25345b58813085e 0x1a6433d833b0dee)))) (q (q (q (w 0x1ff44e98693115e 0x1d5423b80130cea 0xa24239433b8006 0xcec2ac84670f1a) (w 0x204c34c85750d9e 0x1ff44038b6b13a6 0x278c40488030026 0x2c0e442898006)) (q (w 0x88c112823b0356 0x201a19dc5590aaa 0x1ae4106437b8006 0x1a4c4798611115e) (w 0xa241bd89d30d3a 0x200c00987fd1012 0x24243bb420d8006 0x228c07f815302a2))) (q (q (w 0x1c0c112428981a6 0xed41ac800b00b6 0xe9c194837906ea 0x202426a880b08d2) (w 0x13b428483fc86f7 0x1bcc0db8a98885f 0xf1c0b0852b0446 0x10bc194837906ea)) (q (w 0x13b41bd879709f6 0x204c2e488111012 0x248c2ac84d50b2a 0x201c14488130aea) (w 0x4c3fe890d0136 0x586106835b0006 0x170457d82e314dd 0x1944457880b0aae)))))) (q (q (q (q (q (w 0x1a4c235878d0b92 0x10bc1fe88110d3a 0x34c40985750cea 0x179c0748ab10862) (w 0x1ff4088819705a2 0x5843aa88070026 0x11a40ef420d8006 0x182435082a883bf)) (q (w 0x202c23588111366 0xdfc30e89d503be 0x3a4106833316be 0x2ac42f3843901ce) (w 0x7e40cb82d1161a 0x201c06988130cea 0x1ff40b087550222 0x322009c0030026))) (q (q (w 0x4c40440c9887a 0xeb429640038006 0x9420040138a66 0x4f20b0c13b01a7) (w 0x9cc18b41df944a 0x42c47887a8841b 0xcbc1d3428981fe 0xeb620788ec86f7)) (q (w 0x2cc2217c5750f19 0x119e224833f12fa 0xdd41bc83b506b1 0x14260f481e088ef) (w 0x1426284855d1055 0x4ea0d5c1e90355 0x47c236452b8c12 0x47c08d868a88db)))) (q (q (q (w 0xb0c2dd88be8a7b 0x2c9a29fc1e91056 0x6645684603887a 0x185638d8a548c0b) (w 0x14fa30ec9b90645 0x1014248453f8996 0x7de12b81f68c43 0x224a313c2270446)) (q (w 0x1a6a16fc3d505be 0x11742cc872f0a4a 0x1a4c47988cd0d72 0x1534533452587fe) (w 0x149621d85248c73 0x1a560ca83db08c9 0x6aa2a5c3e70a95 0x62c09c41ab8af2))) (q (q (w 0x6ac499833a8d4f 0xb42ac857903d2 0xd0c516402d8996 0x11ac414433b8f42) (w 0xdac11247039042 0x2d52387c1e90df2 0xc5a38dc349068e 0x8e23a8c19904f2)) (q (w 0x2b1a3b9c28104f6 0x18e4203478d84f2 0x5e627e834302f2 0x208231cc10b0d4d) (w 0x16362c689750af2 0x293a353c56308b9 0x6a413147b187ae 0x1f860ca89a48353))))) (q (q (q (q (w 0x1faa40ac31b16c1 0x127a40bc753081e 0x5c344483d8a36 0x20f2425c01b0022) (w 0x15ee2bd82391256 0x2b2a13fc27f0ba5 0xbec4e845d38afe 0x209c207891e85f7)) (q (w 0x54a41ec8590ed6 0x1a8401f48658242 0x91448d403f8c56 0x228e22989c29127) (w 0x54a454c0630279 0x1ce60d18a390e72 0xbf411c829b0931 0x236e5a5860691ab))) (q (q (w 0x288a1aac4ff06a9 0x10941fd48e181e6 0x1bdc4c240e181c2 0x1096090846c87f7) (w 0x105a075c75901d5 0x12ac27344178636 0x139e2be88c888db 0x2d6a2f8c7590be1)) (q (w 0xc744c348c98eb2 0xaf650e82bc91cb 0x2da2334c31b0cd1 0x133438748eb863a) (w 0x3ee26d80fa899b 0xd5218ec31d0e35 0x166406a435589ba 0x5ae0ce816a81ab)))) (q (q (q (w 0x2db2053c2d1014d 0x12c40bc470f800a 0xc3e259830e82f3 0x1121bec37d0d45) (w 0x12b43e540458636 0xee60cf83b88637 0x2c0a06dc32f01b5 0x42c06446a381da)) (q (w 0x11642080448193 0xe8238dc0790f9d 0x13f4472409d813a 0x146453043a18a06) (w 0xa2c286450388aa 0x14360af817e8517 0x18ba28cc1970e95 0x85e08882170aa2))) (q (q (w 0x77e039819303bd 0x6641ed88f90ea1 0x102c45d83168f97 0x10f40c882e7022a) (w 0x21064c182ba8f9f 0xaa245dc10b14b5 0x196432e88af06d2 0x23e6139863c91eb)) (q (w 0x13ec16682e30b65 0x3fc25183f70ada 0x23344c6840b067a 0xb3621d857f115e) (w 0xaf22d9c1270d15 0xa6c2bd490981ea 0x7a417c8b350ada 0x8d608f82349227))))))) (q (q (q (q (q (q (w 0x246615782d50ea9 0x4e2495c26d1235 0x6c416449338596 0xec447241b18366) (w 0x24e604f868a8763 0x2cc0c183b7019d 0x14fc3e881e09277 0x1be20f0c1e908fa)) (q (w 0x6ae26581ab00b2 0x1be2115c22b0ca5 0x1c3a329c1b50646 0x188e50085d70c46) (w 0x2392387c1e90599 0x43c45447d18086 0x132c0f084c49153 0x216425c885083c3))) (q (q (w 0x12f4271493d93c2 0x103421c87d089c7 0x44434b47d18816 0xe041c284588d2f) (w 0x250608e8b3c88b3 0x32a380c22d0e01 0x18f456140cb815a 0x5ec4b781829297)) (q (w 0x17fa49dc0b11276 0x15e454645ff915e 0x102451f8a5892bf 0x10261a188af129a) (w 0x25ae0ea8343042d 0x89231cc8db0c71 0x12d44b548db850e 0x9b6136831692d7)))) (q (q (q (w 0x454398496f85ca 0xbb4136411585e6 0x6e403587c284db 0xbce03f814a80d7) (w 0x23aa398c87b1021 0x1f0e203840b008e 0x21ee1f483e31385 0x200a4bec08b0d11)) (q (w 0x44c36e498390e2 0x261e02089d48dbb 0x269626e831b1101 0x136e26d84dd107d) (w 0x296431a824f0d21 0x16ca127c9a50636 0x9423d431b824a 0x1b742b740238046))) (q (q (w 0x964cf8a010bae 0x11ee08783490bb1 0x1c222d9c8e90921 0x6643954691915e) (w 0xb3c16a87568e13 0x113408a472b855e 0x1136197899a822b 0x10a241fc1c31481)) (q (w 0xf5426d48e9883e 0x24b457a44db9112 0x14fe0f484cb0a7e 0x247a496c2d50055) (w 0x132424e491f8ae6 0x26ce2768b3a934b 0x2b12272c1cd09c9 0x12e429649c589a2))))) (q (q (q (q (w 0x26e41ab49cb89da 0x144624f84a30a22 0xbc617881db0c29 0x127c24e805b03e1) (w 0xc16132830480b7 0x2aba24ec5551431 0xcbc55746158d96 0x62603981889373)) (q (w 0x4fa4e8c5791399 0x1b0c30880e901a6 0x2dd2069c6b911e6 0x8409c49d78962) (w 0xd2410b4021827a 0x842ed421783ba 0x19744588369132e 0x2e423149dd8cb2))) (q (q (w 0x2d2c30386b7027a 0x261c09e49e18222 0x18444cb82bb0042 0xdfc57386c30ca2) (w 0x280431e89e10872 0x444586831704e2 0x2b9c0208b54930f 0xaec21c8021027a)) (q (w 0x2d2c1b486bf132e 0x196432e86611162 0x261e0888b0d130e 0xa161f6828501a1) (w 0x1b2c36c81fb08e9 0x13f409a871f0e42 0x4d627684691682 0x7ee39a80971005)))) (q (q (q (w 0x244396811b0dc5 0x46c4be46d9812e 0x2b3436c879b0e76 0x1a3236cc155029e) (w 0x5e2346c27104e6 0x36409441798876 0x132c53a802c8253 0x1b8e26887ac805b)) (q (w 0x2c5a28fc51f027d 0x23c329472d8996 0x25040f482230faa 0x14242d5853e8fab) (w 0x133c4ef453f8afe 0x6cc2b982a292fb 0x17244be41af835e 0x540d786c68367))) (q (q (w 0x4d2007c019001e 0xf543534015895e 0x6be19583fc826b 0xa8e247839b0919) (w 0x16a21cdc54d0eb5 0x19454f475b89e2 0x192c09e8021132e 0x3a42eb464b86d2)) (q (w 0x1324131497d81ce 0x2786050816893bf 0xffc34d839b0d31 0xdd404c83f28737) (w 0xc8429189e986de 0xe3c42584d50646 0x27c600783830712 0xb442f380e50579)))))) (q (q (q (q (q (w 0x128c08881e5032e 0x1acc5b885770d5e 0x1b0400186870956 0x15cc4f8840f1686) (w 0xc8c34081b509aa 0xe241c7884b159e 0x27c6363800f0706 0x75435984c90945)) (q (w 0xd52251c1b50396 0x1b6c23984a10666 0xc64324864d0d96 0x6e4012447389da) (w 0xad413b82e50b26 0x2b3c18c86810fb6 0x277c35986850946 0x212c4f882ad0aea))) (q (q (w 0xc8c1c18389071e 0x11cc16781b5001e 0x13b42a7854d0b36 0x277c35986850d0e) (w 0x212c4f882ad0aea 0xc8c1c18389071e 0x2a7a012c1b5001e 0xd240dc82cf0fb6)) (q (w 0x1b34280849108ea 0x1c4c1878651129a 0x11a44fb87190e1a 0x128c4ef86b3004a) (w 0xc8c18c86810aea 0x1a1c27689f10d0a 0x2b3c15681b51096 0x3c1c783830712)))) (q (q (q (w 0x1acc2bb89de804b 0x27dc386894d098e 0xab4012868b0b32 0x1a1c4f886850646) (w 0xe0c1c4838f1096 0x25d2012c1b5001e 0x11ce4d284c90b6a 0x6dc4c580e50d35)) (q (w 0x169423986b3160e 0x27dc38986cd046e 0x15e414a85710b2e 0x1a1c27680250d5e) (w 0x212c1928323036a 0x3c1c18389071e 0x1b1c2b989f10d8e 0x9425c87d2804b))) (q (q (w 0xe241c789f10d0a 0x1f4a012c00f0706 0xe0c1c4838f096e 0x1f4a11bc025001e) (w 0x289c201432589da 0x37c34344738e36 0xe3c1c18389064a 0xe9a23ac025001e)) (q (w 0x1a1c19784750a9a 0xe3c0128237064a 0x8de00783890706 0x275a192c3d51321) (w 0xdea1c1c3fd131e 0x267c18b437b8a9a 0xdec2d44389947a 0x3bc07b86ac871f))))) (q (q (q (q (w 0x11d60918952874f 0x128e08e81230d59 0x131e045807f0d59 0x91e23486e7048d) (w 0x2bda2b8c0830195 0x255a2d2c4c906a2 0xc6c16440818102 0x10e419f88aa8b6b)) (q (w 0x75423485928d03 0x7541a1862e8b27 0x10e41e486468c5f 0x36406e81688c8f) (w 0x58e20f816281bb 0xd3238dc3af11d5 0xd36205840d0a62 0x169a351c19d0d45))) (q (q (w 0x95c461454d8a9a 0x95e05689711276 0xc5a2d3c18f1651 0x324402484b920a) (w 0x272c4bf88129157 0xc5c12982ed1016 0x22bc37b8a01112a 0x1adc35e837f0cc6)) (q (w 0x105c22f86430d86 0xff40cb82d516be 0x20344be8a3d170e 0x23cc1ff80e713aa) (w 0x2aa440444178ffe 0x184c0ab84171187 0x22ac1ff80e713aa 0xd6c3ff88051152)))) (q (q (q (w 0x23cc16a81970496 0x105e361861102af 0x152a309c12d0822 0x105c35c44f789ee) (w 0xe041c5842c882f 0x152e04c8734885b 0x6640cb81fb0ea9 0x152e2a583789157)) (q (w 0x10641db83a50e09 0x10661658a8e876f 0x1ff417184990f25 0x166447f85b114d6) (w 0x202406d880a8b63 0xf6421a85a691ff 0xc7e03b831e886b 0x133c40580db1005))) (q (q (w 0x167433e45a78986 0x19b4332863515be 0x6e40748ab68b3b 0x162c2ac874e8cdb) (w 0x254e25b88089277 0x235a09ac1351011 0x12f4452837b0406 0x2d7a101c4ed07aa)) (q (w 0x12ac55749578dba 0x29343cb497189da 0x2d64386497f8aea 0x38416e498f8e32) (w 0x254c25689ce81c3 0xb7640680031012 0x37a47fc46b11fd 0x15642c8437b86f6))))))))) (q (q (q (q (q (q (q (q (w 0xa8a4c8c5770f2e 0xa8e4a688cd0b3a 0x38a2cec4c90b29 0x1944ea49a5853e) (w 0x11c46449cf80de 0x101c205802913bf 0x23cc45783ff07fa 0x10ec22e86b90d6e)) (q (w 0xc1e18385c693e3 0x4443c983010ff9 0x132457e49f38216 0x15d42de853507de) (w 0xe941c5841d0b2a 0x65c4c34535876e 0xb7616e87e2930f 0x103c1f7880511fe))) (q (q (w 0x29c24fcc3a5121a 0xc043fe89cd0222 0x11bc2d480c90f26 0x2014406800307fa) (w 0x23cc45b86130fc6 0x119436186b90ca2 0x20244fc8755032e 0xf1c2ba85c10a6a)) (q (w 0x10741c58807076e 0x184e17485ae8a6b 0x61406185c50585 0xb8c5a880ff02fe) (w 0x1e4c45788cd1142 0x29c37686b70ffa 0x65c402843b08c2 0xe2c40383b7078e)))) (q (q (q (w 0x14d44098599083e 0x11844f8880488c3 0x201c1e385351026 0x204c59f87fc88c3) (w 0x10a229ac5750af2 0x244a230c3a508c2 0x204c11286ed8476 0x1ecc38781e9162e)) (q (w 0x99c0cf81808e1f 0x148c4c9830107e6 0x2aa42cc84c11026 0xdfc37287930fbe) (w 0x202c44a87a70192 0xa407380030e1e 0x107c1fe83ff0fc6 0x105c1c58413083a))) (q (q (w 0xd6c1b684290856 0x20343ff858915ba 0x1ff423083a5076e 0x1adc45786b911e6) (w 0x201c0cb83c708ca 0x27a45b9835884cf 0x1e4c2e48301024e 0x1664064881310ae)) (q (w 0xff423783290b52 0x1574001838b1012 0x203426a87ad0852 0x91c44a891a86db) (w 0x20242098aa9095e 0x105e40687ff0852 0x202420ec4ed1309 0xf1c254853b1022))))) (q (q (q (q (w 0x246420b446f88c2 0x22dc1b687e3025a 0x22bc4a6826711e6 0x1ae436186630d6e) (w 0x1ff40cb83c708ca 0x105e23083a5100e 0xb8c3c985c50309 0x166424a82cd01fe)) (q (w 0x204c3f08745083e 0xf8432087350e0a 0x198c1d283b707da 0x1adc46686c30c22) (w 0x119435e86f708de 0xb364038197078e 0x204440484b90839 0x246420b880b059a))) (q (q (w 0x11841d2836d0fc6 0x22dc479812d0ffa 0x119435e86f70d72 0x99c4038197078e) (w 0x10b40cf895a859b 0xfbc1fa85cb0776 0x594216436d874a 0x30c0bf41658776)) (q (w 0x1c141f8841f030a 0x10ec45082e302ca 0x1e4c1b685c91026 0x1e45478a1f01fe) (w 0x11841d283b705aa 0x1adc46686c30c22 0x201c0cb83c708ca 0x102440440c39006)))) (q (q (q (w 0x204c2ae880b0876 0x271437185371322 0x15e4230880709a2 0x5fe1c5842882cb) (w 0x30c3f1816507de 0x1adc13382cd1006 0xe941e3819708ca 0x5fa061c7fd100e)) (q (w 0x25c39c4165874a 0xfcc207842b030b 0x204a133c3a507de 0x59413385c913e2) (w 0xf1c3fe80c30eaa 0x2cfa061c461100e 0x1b620b2c43b1346 0x1c7c47983ff01ca))) (q (q (w 0x99e20780b706b6 0x3b407980ad0049 0x960cf814d121e 0x103c0128a390469) (w 0x20440cb88ab0eaa 0x960cf835b0b92 0x28405f82fb0301 0x23cc1ff80e502d2)) (q (w 0x67c01284650d72 0xedc3d982210f26 0x17241f783f3083e 0x30c38281651026) (w 0x201c1d28461078e 0x20141d2817f0856 0x2fe556856e804b 0xff41ff80290cd1)))))) (q (q (q (q (q (w 0xcc401384008187 0x1fc0654027837a 0x30e21980c28197 0x253419682b30921) (w 0x12b435c86b70d96 0x1854379416588d2 0x1d60ca8074837b 0x6564ed82eb1235)) (q (w 0x1482159c2e90e89 0x6f429642cd84ca 0x3d43ae41bd8956 0x100a196c8030efa) (w 0x8fc4c5436d91e6 0x8fe0e181e90996 0x93a1d2c3e90ae1 0x25446d424f88fa))) (q (q (w 0xd5c1de8ae4876f 0xeee11b86aa86af 0x129a1dec0f90075 0x48c0f743ef8b42) (w 0x3c407c83ba87e3 0x1cfc0c7879e87e7 0xa6e14d855e8803 0x100e2b385a10af5)) (q (w 0xaea179c11f05e5 0x602204c1111352 0x172449d441782ba 0x107e0d188e0883b) (w 0xeda215c2d312d5 0xab429f43b789a2 0xfbe2b383ee885b 0x18e2230c4dd1295)))) (q (q (q (w 0xe042d2446f85a2 0x125619f86468923 0xaca169c2d308e5 0x9d40ef42b3859e) (w 0x8a6114868c83bf 0x1442239c4af0b25 0x1b433644c18afe 0x8a6114891a8a23)) (q (w 0xdfa290ca9b1401 0x4442748293111e 0xaf2149c10f020a 0x15fc37c81a70ab2) (w 0x1c8409781f2834f 0x10ec27e867d11ce 0x4f40868b86825f 0x2e1c10941f3827e))) (q (q (w 0x7cc03780650bb6 0x65c0888ab080df 0x1ae44798b7c83e7 0x84e22f89fd1562) (w 0x213a29bc59913ed 0xce4474453b8856 0x27c1de816d02d2 0x28c1d2433981f2)) (q (w 0x2c4438d840a874b 0x3a429543bd8222 0x23ac47287df00da 0x1a843ef891a8a57) (w 0x7540e9852b1622 0xaec2248445039a 0x14ae08882e9014e 0x113c506818b0201))))) (q (q (q (q (w 0x23044be83888a7f 0x15be30886631152 0x1b603680e90275 0xadc15d829109c9) (w 0xab433a82e90af7 0x65c20c877a8aff 0x674286441985aa 0x129e1ab84a68a1b)) (q (w 0x130214ec29d0931 0xa1224cc1e9099a 0x260434e42858142 0x116428b44c189d2) (w 0x39c3e84593886e 0x1b458a813d151e 0x16860cb8111059e 0x16962bb84c913fd))) (q (q (w 0xc1e2cf815f060d 0xaec2eb86e712a9 0x754458894d0fb6 0x45c4b245c588d2) (w 0x143c4bf41178692 0x114c2e045db8b92 0x6fc2db46158b3e 0x18e615e80fd07e6)) (q (w 0xbca12bc45504ad 0xd6c56e46478342 0x2014496885c8cd3 0x1dc25d87dc8cdb) (w 0x1d7c49a83d7065e 0x19f60cc885f125a 0x13a4031804b1151 0x179a025c0e9170e)))) (q (q (q (w 0x94402583ff0982 0x246c51e89db049a 0xb540cb837f0c7e 0x1912025c4330872) (w 0x17242ba87fd0b2e 0x20442b788130b52 0x1e4c218843b0732 0x195c22f84651516)) (q (w 0x23cc4a486b90e2e 0x65c3ff880d0d3a 0xccc404425185aa 0x946402825107fa) (w 0x81a0abc1571005 0x55c03c89d3004e 0x276c22f824d0d72 0x187c4aa8a3d16be))) (q (q (w 0x18cc454897d13aa 0x1ffc40686630c22 0x39c12882d5032e 0x9e40283ff01d2) (w 0x246c12989cb0185 0x198440889db0832 0x22a4405860f0c82 0x27543d384e9147a)) (q (w 0x2d7c409837f0c7e 0x10c421d84390866 0x1aa436186fd08be 0x65c3ff880d004e) (w 0x3a4073825105aa 0x4e2013c80507fe 0x10cc202837f170e 0x22a422f804b0872))))))) (q (q (q (q (q (q (w 0x23cc33186110d72 0x203412880270d3a 0x201416a81970ffe 0x117c21c81ac804f) (w 0xff44fb83368097 0x2a2c4de8831082a 0x2034125845f08ca 0x23cc33581970ffe)) (q (w 0x19741b4865b116e 0x201a0abc6610d7e 0x24342ce41ad87aa 0x246440382031006) (w 0x80c401420783f2 0x80e101880684a3 0x1e4c37d86bf0c05 0x13ec4c489cb100a))) (q (q (w 0x13242d289910aba 0x172c1018803121a 0x9dc4038523040e 0xb3c3fe81f91232) (w 0xccc1aa8a548407 0x25345578af103fa 0x1bc436588b71532 0x7f627684b90de6)) (q (w 0x2b1c39a81850eed 0x13b425c87ff03fa 0xb3c3fe8277100e 0x246420782031016) (w 0x7f6403825103f2 0x1bca101c35315e5 0x13b425c8533089a 0x6b613b8803035a)))) (q (q (q (w 0x201a0e7c1cf13f5 0x9463aa8207804e 0x3fc4cd86a10819 0x2e04402833d0652) (w 0x7ec101837706f2 0x201c1ed87770e6a 0x1ecc1e38251081e 0x202c0d684c906b6)) (q (w 0x9420f82348407 0x3941bc814d0f26 0x61c45581910e6a 0xd6c507860507fe) (w 0xca429986f311e6 0x201c46b87770a9a 0x1b2c0d684c9081e 0x12e413b85330de6))) (q (q (w 0x65c232414d89da 0x8d6080884a835b 0x201a128c1011209 0x1afc0a68755035a) (w 0x9dc10185330df6 0x53640584ed0972 0x102a101caf111d5 0x94e457859b0526)) (q (w 0x272c19bc5010c79 0xe662cd84b9008a 0x29f420ac1850ff9 0x53423486db0eee) (w 0xca41b8833d0e6a 0x200c1e3878d03f6 0x13b44c283d5121a 0x27da1b8c8070972))))) (q (q (q (q (w 0x20341b887150732 0x26141e58277029a 0xdc640384b909da 0x83c0dc804300f5) (w 0x11a40ea847314fa 0x2bc41bf85f5082a 0x1b3c319894d0e2a 0xdc455786d30d92)) (q (w 0xf5439a8803121a 0x26143c683cb07a2 0x53425c87ff101a 0x201c3bb8277025a) (w 0x171203dc1fd09da 0x1ff440280ff017e 0x7ec0d1818502a6 0x11a43ff880d0e6a))) (q (q (w 0x1bc44a686fd0ca2 0x245c4868b070372 0x1b2c0fe87771006 0x22dc25c84ed029a) (w 0x201c302807b0de6 0x2abc19784b909da 0x53403d86f30d96 0x246a03dc4b909da)) (q (w 0x123a05fc39715e2 0x18fa0e8c50103a2 0x160457883af0eb6 0x1c4424d8015061e) (w 0x1ffc40685990f6a 0x53423e84ed0a46 0x140405f41fb84ee 0x1bc44c289cb09fe)))) (q (q (q (w 0x12e436b894d116e 0x11205fc27709da 0x1c5c37b86bf1072 0x1160cb82770e2a) (w 0xc3e2768af11061 0x13b457883d106a9 0x9dc0cb8a0e86e3 0x7ea20ac3d50eaa)) (q (w 0xd2a0fdc14d08da 0x19c4187804b0402 0x7440eb89550c7a 0x22dc0cb88dd0dea) (w 0x2fc37d86bf0de6 0x12e42768469037a 0x272c0a6880d0ffe 0x201c03d875504ee))) (q (q (w 0x1a6c3dc897c817f 0x2abc1cc80450456 0x1c5430886cd0dee 0x13b425c87190e26) (w 0x255431e819704ee 0x165c1c685c6808b 0xb8c022837113ee 0x140431e815713b6)) (q (w 0x15d405f84fb09fe 0x1ffc4068807032e 0x53403d875504ee 0x204c25c81fd09da) (w 0x1054403404583f6 0x12e4276807b008a 0x2fe27980de808b 0x37e40880451011)))))) (q (q (q (q (q (w 0x44445987870811 0xa0c27b8704829b 0x172458f8a6d0c2a 0x55e26a85750f66) (w 0x1adc30888af0551 0x18f44be804b0d86 0xb940ab8811133e 0x1f8c1c3881305c6)) (q (w 0x3243c985e7040e 0x4440cb82130862 0x1ffc40687fd139a 0x12c0208ac8837b) (w 0x746500863d13aa 0x276c47285d90cb1 0x74413981db03b2 0x10e407380e9029a))) (q (q (w 0x65c4c382130bce 0x277402541d18222 0x98433081d90d7e 0x65c088827313b6) (w 0x1aec32581d083af 0x65c103863d0096 0x1ff44e681d70222 0x23d20e8c80d0ffe)) (q (w 0x25f40b041d98222 0xa44500895513aa 0x7740ed84810cfe 0x25f44aa416191e6) (w 0x1eb40f4831483f7 0xf1c2a541fd8996 0x64422189948403 0x14844cf820c8507)))) (q (q (q (w 0x39c03289cf0bae 0x184445b8b15027a 0x26f436186b90cc6 0xbbc141406585a2) (w 0xe3c48089b8841b 0x190c4d789fc8507 0x1ae42c08a290c2e 0x166422f8995168a)) (q (w 0x1c9c33182b28523 0x37e26780de8553 0x8320bfc38102fd 0x1a5410042b38b32) (w 0x1f8c26a8329035a 0x24a2100c807040e 0x4443a887fd05c6 0x4f4363873501fe))) (q (q (w 0x17c04480990126 0x11da187c807032e 0x1ff4180870f12a2 0x22b458888130f26) (w 0x65c1ba833d0d06 0x81c3f184d50652 0xc564578805100e 0x14bc40584fb03f9)) (q (w 0x9e440484ed0956 0xc3c39a89cd07b6 0x1bdc29a83150132 0x1af43318611119a) (w 0x201c10086c30d6e 0x81c3f188050006 0x10ec2384201901a 0x271440988090b32))))) (q (q (q (q (w 0x20140018807032e 0x204440682070fc6 0x229a100c9e30402 0x7f40f485cb0b76) (w 0x1f8c55c802d03fb 0x19e44eb880b09c6 0xab42bc89bd0d76 0xd6c1008805032e)) (q (w 0xb6408880707aa 0x267c2fb809d0c7d 0x3ec1ea89bd0d7a 0x65c010807505ca) (w 0x12543ff880d06d2 0x201c0cb8111161a 0x1d435d877a80eb 0xb43fe89cd03a2))) (q (q (w 0x20441008805100e 0x201c0de81d0805b 0x200c4088075900a 0x7f4476409d805a) (w 0x6f62bc82ad0c4a 0x6f440489711015 0x204410086cd013a 0x81c3f1802d1006)) (q (w 0x20342558002813b 0xc3e172863c83fb 0x202c0de87fd03a2 0x1f8c016880303fa) (w 0x204435d804b040e 0x27440687ff032e 0xb64048807100a 0x204c21d89b107f9)))) (q (q (q (w 0x20144038197138a 0x1f8a016c02d0402 0xb6403802d004e 0x1ddc3c987c70845) (w 0x16644d6820d067a 0x201c402802d0eaa 0xd40e4409d89aa 0x2d411282230476)) (q (w 0x1dda01ac4d50f8e 0x8843c980350846 0x12ac40581bd0ffa 0x27440981b31022) (w 0xc0168755100e 0xd6404880d100a 0x17c42eb899f0e89 0x75457d83930fb6))) (q (q (w 0x10744058469095e 0x23343678b3f1026 0x1a643318651115e 0x20341fe869d0d26) (w 0x201c1ad802d0ffe 0x20240228811100a 0x17c01a87e3059e 0x286c2ad8106813b)) (q (w 0xf9c4d687051026 0xde419e8025076a 0x1e4c04e832906ea 0x37c40288070442) (w 0x20243bb80451022 0x9602f80350fc6 0x66421d89030b61 0x6cc2ae87351026)))))))) (q (q (q (q (q (q (w 0x943fe87ad030a 0x202402288110eee 0x201c01a87e301be 0x17c0168755100a) (w 0x1ddc0ce8864804b 0x1d542cc820d0f26 0x116403805f005a 0x20144e288ff0fc5)) (q (w 0x2764a9800280bf 0x2022083c805101a 0x41c3f1807b80f6 0x114409805f1022) (w 0x200c01687550ffa 0x1ec3aa4045804a 0x2743f14107805a 0x200c402880d020e))) (q (q (w 0x17c408409d804a 0x1145b58813013a 0x944018805100e 0x1161548b3e804b) (w 0x6cc03dc07b1021 0x277a04ec02d0eaa 0xff41ff840b066a 0x1c844d688f312f2)) (q (w 0x1d542ae85b10e3e 0x2014403843b005a 0x68c4bd8266820f 0x11439387350ca2) (w 0x1ff429a81d5059e 0x16943d685911016 0xb43aa8807020e 0x27440980df0eee)))) (q (q (q (w 0x27640488051006 0x2743f1809b0069 0xb601687551006 0x1f5c3f185a71021) (w 0x14d42c884a90006 0x1a4c34c88cd0cf6 0x9440689e313a6 0x201c402802d06b6)) (q (w 0x12dc15840359012 0x204c02f881107aa 0x202401a89e3020e 0x201c016835b004a) (w 0x10f44698602804b 0x200c47f807a805b 0xa44644035900a 0x25e41ff83fd0816))) (q (q (w 0xdf438f872111e6 0x4d41a2833f0686 0x200c2cc843b135a 0x17e4028807025a) (w 0x17c409803505b9 0x9201ac803100a 0x1ae426c405f8822 0x9cc17289da80f7)) (q (w 0x34c03288011402 0x65c4de86c30cc6 0xd601a805e80cb 0x285202fcaa900f5) (w 0x23da03dc3c90682 0x13d4578409d8866 0x204a06fc6e906fe 0x15d44e887fd0436))))) (q (q (q (q (w 0x1d5440288070af2 0x41e0128035081e 0x10ec4d684831689 0x1bfc4618252826b) (w 0x3a407380090bd6 0x27f40f986b90d6e 0xd240cb87ff08be 0x1f8c001847f068e)) (q (w 0x201c2078755004e 0x20340128035100a 0x14bc4be85048013 0x1af447986f707fe) (w 0xf442788a8b0d72 0x95448d4185832e 0x1a5429480a90612 0x23cc2f386b9035a))) (q (q (w 0x30c2fd8b870d3a 0x10cc0cb818506fe 0x532054c0c90956 0x179c4c380e901ce) (w 0xb8c18087fd139a 0x1014054881102ae 0x121c24180090862 0x1e4c3ff8349068e)) (q (w 0xc09a88130192 0x65c40680270fc6 0xd6c402840f0eaa 0x264038025006a) (w 0x19443088a7102c1 0x273435486a10812 0x27cc180840d0ffa 0x1ffc2e4815705c6)))) (q (q (q (w 0x204c0648793020e 0x9c3f18003026a 0x2447b8431101a 0x20142078755032e) (w 0x264038025006a 0x2440884ab1011 0x1d5401387e30006 0xd44028807081e)) (q (w 0x1ff2004c80d004a 0x1ecc07f8111085a 0x1d5401387e3100a 0x201c0128035081e) (w 0x1d52054c0091016 0x9401a840f00ea 0x1b1c0e08aa280eb 0x10b44898951024a))) (q (q (w 0x13543d9830103d2 0x2440580270fc6 0x1d540cb86831026 0x2a40168793081e) (w 0x201c0128035100a 0x30e21886408153 0x1ff403a81f31022 0x201434188130152)) (q (w 0xd42078755032e 0x244058807004a 0x204406188128153 0x1ff403a838703e6) (w 0x2014403840f0eaa 0x244058025006a 0x204c21d8b4480eb 0x13ec26282c50b76)))))) (q (q (q (q (w 0x1be449f85590ada 0x2a419e807503d2 0x135408380091016 0x1d5401381970fc6) (w 0x9401a840f100a 0x4045064009900e 0x9e17285d4804b 0xd6230824500b5)) (q (w 0x16e4cb89cf1401 0x68c18b85e90e79 0x156c4984075830e 0x5bc08f83628153) (w 0x1f4c12b86868203 0x5740af815b0472 0x67c3e689070306 0x41e05180a10202))) (q (q (w 0xbec40f8b3f10fd 0xf1209ac7cd05fa 0x31c1e240c5818a 0x31e43f851d04d2) (w 0x28d2029c0530189 0x65c0048ab101fe 0x1f340f9881f05fa 0x21ac42f84310142)) (q (w 0x1a1c0288106818b 0x235414e80b10586 0x40405087cd05fa 0x55e04f80c50ec6) (w 0x41c0ad807f0d0d 0x1d8c080819f02f6 0x2692083c09f018a 0x8e4343842101da)))) (q (q (w 0x2c405681730fa6 0x28c05087cd0166 0x27c06287630202 0x207c4ae840a818b) (w 0x25e4218883702ae 0xffc1fe80290e42 0x41c09a871f11e6 0x217c43580a1018a)) (w 0x18b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,92915846938711),(3,13134550210374361751588),(4,180),(6,86871620378757),(7,163),(8,119860593524869),(9,13577312604388730724400),(10,4685981958111746572329),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,10330428900450345598981),(17,13134568226422339477509),(18,381133865048005235161100188365071239602201),(19,213862125658167),(21,6678158251129471049753),(22,436896997308620822),(24,972885831676248197),(26,334877398289169073951541065751365101076558),(31,125732122554532722414747655),(34,4685909891718528180241),(37,1010265461698437987236072407072),(41,589326561720434769307691458695),(42,5192928280800834982871931223793817),(45,51509734952842672451425120469928583177),(47,454916893846347808),(50,279806488991712879160425111577),(53,255046175978743031858834055173),(54,10330428905398147923973),(55,1012719579636335992036730863641),(58,219167933499990125896837544464439698718768),(61,31435871776152142173732896),(62,178283314408939000453610389508),(64,8560329678483520364679),(78,436899197473046560),(82,134155922505897),(83,572008835561480217),(84,116010759135380),(85,9961593115210722435078),(90,127006949040225),(95,67076987920457),(96,67102393548584484380786833),(97,1148550411633565791),(98,8227964015536606650468),(99,302205139616571861888276806125631069732964),(100,53332152672281),(101,62870046294220767264604295),(105,1589801456935051269),(106,572008835561627703),(107,108203030288100962167349295),(109,463926292795433001),(110,720662262176702604),(111,1010273924142281803141539790914),(112,1108019663919866011),(117,108097937136992260),(125,4169455102501000331310),(126,77075699505508196780597405),(128,716156463525953636),(138,572004985190408223),(139,31435871780660138639409159),(140,77077544396104293640642719),(148,711652314142908550),(151,314473646385412920766336540693),(152,1144046262788169902),(164,210015244501039),(166,7947718069658779240211842315573733523209156952068),(172,6715430076285440786486),(177,995397782834733202),(178,58654335504473576759444285134914207799),(181,8117283551094953418900),(187,74357830277394046672822441),(188,4685981958111478079561),(191,1810639),(196,84626873593024926529536017),(202,435579043897361967706576557381414954459161),(210,193520556646417),(211,596757225156378516391005069460),(212,4990064567963310287396450707243142),(213,8523413685533043662999),(214,193520556703769),(215,22817644617),(216,135252212474006),(217,140203907424409),(218,124804368744580),(221,8560262141533687447684),(226,1108019664322625688),(227,94569275629700),(231,17281099878998161003847354090466115591),(235,18777495616066587975021076346650877977),(236,97019507009774634582351879),(239,2287648489260783419409),(240,1099005314953715862),(246,732891938021731965830582009881),(247,1040432131183132807),(248,819750800968704134),(249,436900846740365337),(250,1035923583082487942),(251,1035927981732978822),(253,3911007006492276727814),(257,7707583076476418110140600786935814),(258,871608923411475773052359835680),(261,815238954265788563),(262,69827176439839),(265,3579091736497811284000),(266,572010484828651540),(267,31435871731103500307996679),(268,4685909891718595403798),(270,126457663250599),(271,53332152672278),(272,53332152868895),(276,262470492148165809933201719345),(277,4649056922773548810270),(278,139650795937950),(280,14093884496543895789647),(282,53174799168548895054646778881290526745),(283,80273342496881),(284,102266259734690),(286,9445818464106941382829),(287,1040432131384615045),(288,8744801622820511883400),(289,8744747577974843482260),(291,886461786031288140784051019808),(292,115463853326510728799461423),(293,10330428905398617710597),(295,487305287043602413890328299680920874065986),(296,5679337152260396784942299029430297),(301,4868293341433909987079714912698504),(304,18740416487087378012569622),(305,609136625549358428175966994566),(310,11806488195116269117472),(311,255044968012293734397450125334),(319,72845455265533977341075592),(321,486445941273698377),(322,72845197002109746018394248),(324,631421962337030851238893395991),(325,4649079464414407147566),(328,2576128494085509591266731273486366),(329,8376858021812225864543237105180676),(333,860288146155643045),(336,12148048020),(337,309054892152831567086397611950091439056867654382452802),(341,3800484190580187103254),(343,11274756136),(344,468418346611146760),(345,8523620383),(350,1098977826559041684),(351,508962289740226592),(353,104465886920854),(355,74357424264358147099312296),(357,2892057),(358,1144046262788145343),(361,30528587007531224242790420),(364,628940642055360348704992313486),(367,4169428084752600719433),(368,9224227823600260079773),(376,314473646274736963223181254703),(377,5903674260050381250695),(380,1148522920622260386),(381,1148522919883980959),(382,860288145685758111),(383,1107986125795221654),(386,1144045709810942134),(387,42374132432687432042684275709155991709),(391,224857241935927),(396,80273342496835),(397,9371770235597569949822),(398,262474421489161483201370275844),(399,3837377674879315550225),(400,887298196832829572),(401,896305396087570564),(402,508962289740226630),(403,12282404997),(406,109961162588184),(411,1842034377451454567),(412,497706605737313150918110281861),(413,5829635053035929133129),(422,33618351529817106048159559575465636209210639589398),(423,54504960150234700186573878032471719942),(426,4169464116847886041154),(427,77078245480464937515466886),(428,126457663250566),(434,2109568691251538389299769932824584),(436,3449113),(438,229254952984596),(441,34155954870289456265691158),(445,59380608049225),(446,115457101795692542446780494),(447,15053020595190753755202),(449,4169428079254102941764),(451,572010484828921881),(452,122113314174697071276531744),(456,32038969410704325728059396),(457,13134550210374361489413),(461,486445941138948116),(462,11437373172956122243091),(464,314470926228392185669124931588),(465,8560262138234951237764),(466,61964864567030738534408327),(467,815235655193903190),(470,140750978621593),(472,33551454954395203388096516),(473,463926292795432982),(475,1085460430070161553),(476,6383334645262242160775),(477,131951194325124),(478,56826647007790112698937377454725210118),(480,38552277347015212295478140490153599112),(492,1657386792057905169),(494,2150173129678439523142843855552528),(503,77078282306397989200248994),(504,1040432131183157383),(505,1080963426908545158),(506,131955422724240),(507,1071984270166769830),(509,15680241428791619616809),(512,86871083057185),(513,77078282310919730769502370),(523,67102393593621030745907342),(524,4169401049957139685398),(526,140203907670232),(527,990878239953133701),(530,716156463525953590),(533,3800421132487614603289),(534,1040432130579251350),(535,140204109078697),(538,279804976948945100241432207377),(539,42540468488705584999613937695572877457),(544,12986944721041146249247),(547,1540281106178498585),(550,27985223753),(551,2555846082366163931527589801771038),(552,22817841229),(556,14966956190),(560,504464188006580270),(563,572004986734059575),(565,17114734823),(567,3468379729263627280404),(569,267426182051991750787713015844),(570,9408663735840825090183),(571,70126184012810432111771782),(573,1860043276791521287),(578,2251607453362558651177463149805572),(584,1040450275138724041),(588,4888635188482085977066728710340777),(589,4685981958111746310192),(590,134702926586022),(592,13208364209366676987945),(593,824242854582845526),(594,1585336894333050960),(595,2843685336058022055623225140603224601492996230),(610,140753864818871),(611,689131017068421206),(614,69823804988457783896965289),(620,1585320400316342304),(621,13577884560991651110985),(626,32038969437725924901666820),(627,77078245444448234050519202),(628,15089828501747556081668),(631,11437445227251558137903),(636,9445818464106941120684),(641,77077544328550300773507217),(644,9371986421575031472278),(645,13503584177088541343790),(646,67103463518287554891948182),(648,257522055614555898145398792197),(649,23958691913),(651,9445818464106941382860),(652,85772108308513),(655,693320173227132959621889859592),(658,572019281593294868),(661,3456788389487519510238759801040748155297275922),(664,13577312602189103489072),(667,208915733028965),(669,60450091442404039577640985),(670,9371662145907978174590),(671,3122275847721433683508483148507025452130705433),(674,14647034586384019038212),(681,235303676428338),(687,105015844151461),(688,12617964789823162097671),(689,23690256457),(695,8782545827966073593255171086090265),(696,62871558931741709610090631),(701,6287809440369910004180266334208004),(703,767561211662670510358633037828),(706,12282404885),(709,1153055661200564440),(710,1153055660595527734),(713,42540468488705584999613945944997118097),(714,17181769944),(720,846835615442145820106281000985),(722,134155922383001),(726,65287861030954679141539975),(729,257522661627167865631792218134),(730,628947895647189542324503871614),(731,1040442026183917703),(732,9408965504507206557855),(737,69824827088921),(742,1148544913740521641),(743,3481897),(744,100066832883737),(745,8781695141205171814550),(747,1823994134176776196),(748,227054990180374),(749,9408924972660920139873),(750,7748447747163028619411),(751,77682376285845573111980167),(752,2629913),(753,477411250738151442),(754,72544035183610346317881366),(755,252219172996694036),(758,15237262836703147900950),(759,2301972),(761,110921600388884028708667396),(764,3318031),(766,3547409),(767,1860039978256883743),(768,7969808679346279424133),(769,193520556761119),(770,508966138500882449),(773,18740416455553383655456788),(774,2433305),(775,3514649),(776,3547417),(777,1720444884832075831),(780,3318049),(782,74356280534697629862477956),(784,886396504000112941366606348311),(785,4516322870451773115206901499046063506146246660),(787,70126183859670450447646854),(790,3449129),(791,255041944922841821394422276118),(793,3547433),(794,14499618272979467206722),(795,1396146123605008409),(796,347128560581578966596517353839139484852381),(797,262470492037476332790977044486),(798,27448393774),(799,14942340130748496445506),(800,1148550411634589793),(803,716156463324733575),(808,3547447),(809,574474000446768720772995268740),(810,3350847),(817,3547457),(818,3252551),(819,28412966746631784064270356),(820,14563221529),(822,5771698201),(823,3252585),(826,1491011),(829,3481929),(830,8006702132854585106449),(832,1967609157000026101533576614035464),(834,756685010740740136),(835,80273342496868),(836,900800198816596040),(837,1143994578694602878),(840,15237474523479364001817),(843,819741999438700567),(845,8188166164),(847,9408663735841026490518),(849,990879339733262483),(851,454916894987255881),(854,80273342496854),(855,819735405523927094),(856,1540287703248609302),(857,1035908187637710950),(858,72845344589573134576918664),(863,3514721),(864,684627416702812184),(866,80273342496864),(869,3416421),(874,108504929485408270180204552),(876,65287897906425674170875920),(877,3481959),(878,14647106643980540108804),(879,67076987920452),(885,186923754921989),(886,631419546256301606794429767842),(890,279807698323500495343442067494),(891,3481969),(892,8560329705973257527465),(896,9372026958370261155984),(897,1085467574210969654),(899,7969817686545936883860),(900,85771571437601),(901,122407650373614628820762655),(910,139651399532613),(913,63475357754257671850197139),(917,100066833662009),(918,1040432130579267720),(919,1720444884026662999),(920,9408920425622596403230),(930,11806353090426586865681),(935,140203907670242),(940,548888),(948,815237854217158756),(952,1148553161286230248),(953,837766848812695697),(967,711649014467035166),(971,1071984270166999137),(972,689133764974657566),(979,1012738319093439244299231444996),(982,134155989614775),(984,99135754568056224505733137),(988,10330424401798990340103),(989,13577312602188096839728),(990,1878060425221546020),(991,15237582613717503492121),(992,122608969900183),(993,6936846558568276579038940359131208),(997,508960088368021521),(999,3579060194257251205151),(1000,6936836653536546685960891316379652),(1001,119860593524836),(1002,70126220757662197494333593),(1004,1589840494832894014),(1005,11437373169657520111635),(1007,27985395789),(1012,252219172996677640),(1019,1098978926540333209),(1031,1720563082667417679),(1034,32039854985041848588976134),(1035,977373482948296728),(1042,631422264494694302494345109649),(1045,1040432131183288470),(1046,572010485097414688),(1048,123314603042287727034376258),(1050,13503584176538181550119),(1052,1585320401255530527),(1054,77380255547369725494738968),(1055,815244451823952005),(1056,14130485214428430385174),(1057,139648580722783),(1059,104465887043719),(1080,77076400513297743734030366),(1085,8043721778971679006760),(1089,89464347826477860678443013),(1093,1148518522441482390),(1095,27716837426),(1097,6456837856842102702146),(1099,140753999036597),(1100,9408884439712303276198),(1101,99517413433477),(1102,1107989974220185750),(1103,99517144998021),(1104,210015244501054),(1105,77077249176143169047486504),(1106,62129185562660),(1108,84628017358716988960219143),(1111,3383639),(1112,3383607),(1113,153521491862174761383691993096),(1114,1720444883153903647),(1115,3416445),(1116,549498534677430304),(1117,572024228724072473),(1118,12282405028),(1119,1071984270166614182),(1120,84628017358724685541613588),(1122,154487692648470),(1123,15237582613717570740246),(1125,1080973868241920017),(1126,3383679),(1127,3137917),(1128,6678442018044948668556),(1129,1589822351347335190),(1132,4501514521223411597392),(1135,119303454654488),(1137,716156463525953632),(1138,30830486416546749686530052),(1140,14832730267),(1141,262474119257666047147497807878),(1142,140751985516713),(1143,9445705843319192862760),(1144,1148518522240098454),(1145,3416405),(1147,436900846740488224),(1148,224857712050225),(1149,3449173),(1150,1148518522441425046),(1156,9002826355171669549209),(1157,5866771764703841648776),(1160,16576921686),(1161,77077581330114941900103842),(1162,3023207),(1165,3911115110478942584878),(1166,9076622340864785694855),(1167,140751985369269),(1168,134152566505619),(1169,1108019662241996953),(1170,1585336894333083680),(1171,7969714103204348756103),(1173,32039854985043497655345193),(1174,815204864639705113),(1175,756693258352263198),(1176,134152700993684),(1177,13023653535211940134932),(1178,119307279974472),(1179,2924885),(1180,76772582480773367045603454),(1182,131954817966121),(1183,8781695141206178586793),(1184,1040432130579177619),(1185,134152566579347),(1186,1724912745901850656),(1187,436893148883714068),(1188,3514709),(1190,3383655),(1191,129661980063564547953467413),(1194,27112849454),(1195,2150175607069896720337866682720260),(1196,1040442026653720711),(1199,16576725046),(1200,134152566751253),(1201,12282405012),(1203,11437553313642615029798),(1204,972864940955279495),(1206,6235715655576511996049),(1207,11806168438992969998368),(1208,1603343596663906372),(1209,86871619936289),(1210,140753864818919),(1211,6678424000345823166494),(1214,1823994134646661126),(1217,9408740281634817228830),(1218,13577312604388730732585),(1219,2150175604651270254801620190830609),(1220,1148518522240098457),(1221,100617461989524),(1222,1540300898059345990),(1223,943343559232885840658659852310),(1226,4686022487209387999264),(1227,11437260579666835742739),(1228,436893148883615761),(1229,3416132),(1230,1144006670839177256),(1231,222108462866487),(1232,981897982156128310),(1235,3514711),(1237,227055460081734),(1238,69825498636358),(1241,4685981957011966509088),(1242,53332622385172),(1243,131953610039350),(1245,3579028672358461603872),(1247,62870046267194771252543621),(1248,12147916837),(1249,981897982156013608),(1251,609136019573621941037767655577),(1252,1098977826827378841),(1255,14647043593583743614985),(1257,22817841225),(1258,1787965337157812228),(1260,572010484829044756),(1261,11806353090426586923033),(1264,6383294111765882896529),(1266,4381498180994645698677214113071144),(1267,38387305910397901178683438),(1269,10330428899900589785096),(1270,22818234436),(1271,134152700993700),(1274,34156213156237183216386080),(1275,208915397484645),(1278,53332622442516),(1280,26575978542),(1281,5903665252851260727429),(1282,3375124),(1283,7248175124),(1285,7969898762884168753285),(1287,34156139369260888378179616),(1288,9408965512754617630815),(1289,1540278906215915527),(1296,1144046262788087982),(1299,2793753),(1300,4685972950911753486402),(1301,2066283051829241782292),(1303,53199193175658590463164552),(1304,7674552683927042113669),(1305,135255501242549),(1306,104465887043734),(1309,6198822165229935296552),(1310,222108462751785),(1312,99516809453721),(1313,88520954478622),(1314,12147826821),(1315,12147007509),(1316,1080973869248733255),(1317,88520953937936),(1323,13134590744420476813348),(1326,69824827088918),(1327,1080961229026295973),(1329,6494006103054195196039),(1332,210015244632126),(1337,1148518522441425049),(1338,140753059111093),(1340,114912388505734),(1341,97318054699140),(1343,108202698242202934377373737),(1344,4501473983878291660877),(1345,62871559003799854209179781),(1346,17248944255),(1349,1585329197751574560),(1351,84627500849882925092773910),(1352,3137817),(1353,106692389477358200485765142),(1355,1099005866923573302),(1356,1878063174000615460),(1357,3113067),(1358,2292184664666116057853477416984617),(1360,1720444884831576111),(1363,900782054391332945),(1364,27985223757),(1365,14021128834667986427981),(1368,436900846740176918),(1369,108312969494662),(1370,732891939054749633958316810245),(1374,11806168435144679227423),(1375,515044718975996963971539378321),(1376,22817677389),(1382,972865490711117959),(1386,3691814546196360548097185681571974),(1387,100617462055080),(1388,572010485298741280),(1389,905320293467455641),(1390,14564261913),(1391,119688342092277903713206338),(1393,62870636653085369849487496),(1395,1585320400316006417),(1398,1080983771162443888),(1399,53199193144132843315757192),(1400,25502253147),(1403,8560262142083645120710),(1407,1585320400987488287),(1410,463926293265309769),(1412,815235105438089240),(1413,9113448230482069757992),(1414,436899197472735254),(1416,1540278906014588953),(1418,10330613560679451508756),(1422,74357498236005667501842567),(1423,9445881516149314142367),(1425,1148552061573071049),(1426,6235715653377287422097),(1427,193520556818463),(1429,12148162708),(1430,1144046262788145329),(1431,572010484828733460),(1433,436899197472735252),(1439,1720444883154165815),(1442,572017632325910560),(1443,86871083065377),(1444,981897982155882520),(1446,1040432131384615062),(1447,1098977826827346053),(1451,99135754568063921825587268),(1454,34155991763769906499420168),(1455,119687567288493311217205314),(1457,6678158251129403940889),(1461,572010484829069367),(1465,1040435979809603753),(1467,9445881521099197178046),(1468,1540282755446136851),(1470,12544177819577651224597),(1471,6235720160275651002503),(1473,824246153117728864),(1474,160531382312981),(1475,1842008533156143110),(1476,4056900392826512081655089433968712),(1478,8560104494653659881605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1c2d1829f05c1 0x2c405687d30472 0x28c05087cd0166 0x86406340ed813e) (w 0x207c42f82d110d6 0x1d8c093805900ae 0x3fc08087d30d0e 0x60c0af815b0472)) (q (w 0x1f340768181082e 0x27c05180a1033e 0xe1c42f4057818a 0x31e43581010ec6) (w 0x14c06783b500ba 0x8e4182825f04b2 0xbec43f82fd103e 0x31c16c40538f9a))) (q (q (w 0xbf440f80530466 0x14e3e682fb10fe 0x57c02ec0c702f9 0x28c0cf80530fa6) (w 0xbf440f80c5013e 0x28402b82fb10fe 0x56c02e40538f9a 0x27c0cf80530d0e)) (q (w 0x21fc17e881f018a 0x1f34050805705f6 0x38c0b3842680a7 0x1a1c1fc82db05ae) (w 0x2b40b887d30472 0x14c0ba80b30162 0x28c04f80c500ae 0x22029c7cd0142)))) (q (q (q (w 0x15e029819f11a2 0x249a02ec80f0f85 0x46c1dd40c5810e 0xa9407783ba818f) (w 0x3b60d581e081c7 0xdac59686ed0e59 0x1be424f84cd077e 0x7a4265800f0aee)) (q (w 0x13142dd85ca8203 0x1eb4080856d16e6 0x244c2e541078996 0xdac39682250476) (w 0x1eb42628107127e 0x41e0f484cb001e 0xefc47685bb0599 0x127437c849f0202))) (q (q (w 0x132c2bb81070ab2 0x6ac415410183d2 0x3b2083c5590aba 0x16ec076c2c50ada) (w 0x132c26281e90aee 0x7a42bb80ec826b 0x41c20887ac81db 0x26fa0abc4cb0202)) (q (w 0x89432987010066 0x4840a181450246 0x20ac0ab87d51282 0x4c41e186f90ada) (w 0x4d413282cd1442 0x132c3d681e9001e 0xce080810701da 0x40408385cb0989))))) (q (q (q (q (w 0x250420841318996 0x41c3d6800f0646 0x1f5209ac1010996 0xc0409a800d0382) (w 0x1642b3813109ce 0x24fc24f85d30f82 0x40408380ed0066 0x132c007857703d2)) (q (w 0xb60168794801b 0x2e3421240339036 0x406469845e81db 0xa64083c0d90549) (w 0x16401980ed0256 0x132c05a833d0ae6 0xa3407080c08067 0x171c08c84970472))) (q (q (w 0x100c17d81010862 0xdac11282230476 0x206c19e800f0822 0x15cc40e8757032e) (w 0xcc2658577016a 0x21c2019c00d103a 0x15cc40f85a5064a 0x207419e816f0066)) (q (w 0x206c016800d104e 0x172c006881d067a 0xb62658577112e 0x1e52019c1e51131) (w 0x10443ab86390192 0x206c40e800f1392 0x5642b68b1c8183 0xcc15e80c1113e)))) (q (q (q (w 0x132c2bb85730ef2 0xb42e580e1801a 0xb62658577112e 0x3b627684b706f5) (w 0x206a016c02d0011 0x12dc080c8230006 0x4ae0068827103e 0x10c408c80c10ef1)) (q (w 0x70c191829911ee 0x2d41a9836b0446 0x242b980e1067a 0x206c3ab8697032e) (w 0x3c0958819081e 0x34016881d0996 0xb644b8008801b 0x132c2bb800d0b96))) (q (q (w 0x2d62b98008801b 0x34265847d152e 0x179c5998292801b 0x10cc45c40c1940a) (w 0x18c0e740e18b36 0x20c448d84e9170e 0xf441e580c101c2 0x206c0cb8511141e)) (q (w 0x208c33a84ed103a 0x174413b881f0972 0x306413800d0fca 0x2064095c0b50b49) (w 0x1d5c413881f01da 0x7bc11b40c18182 0xa5407b80ef0946 0x3940db898a8263)))))) (q (q (q (q (q (w 0xcbc365836d14ae 0x49c1168ad6826b 0x50e14a884703de 0x250c1dd812703dd) (w 0x51614a8573064e 0xfc407180f71261 0x1dac0abc573052a 0xa9407285e682b3)) (q (w 0xb540cb828902c3 0x219c14a857310e6 0x10420b3c1590ff2 0x172c2c78a750992) (w 0x4b40b385730aee 0x34060800902b2 0x59e226871e82b3 0xe820b8c92d0011))) (q (q (w 0x2634397840b008e 0x6dc45240478876 0x1fac07b898b02e7 0x15cc2d283f101c6) (w 0x1fea0bac7f1052a 0x5ee3f8899d1366 0x32407f88f10f21 0xabc14a89610bce)) (q (w 0x15cc0cb817b0ea6 0x5d60ba87ed0ea6 0xe6a0bdc0ed10fd 0x22f415281b701ca) (w 0x12e427682950ae6 0x1e840a287828307 0xffc47986b90c06 0xa542b9818312c2)))) (q (q (q (w 0x1ef4379418382ea 0x21340db83d5130a 0x1d7c09885a51316 0x217c49684b909da) (w 0x242b981750306 0x4c60ac80c1001a 0x12e40f681350c55 0x27ba09ac2d504ee)) (q (w 0x55c3b08135036e 0x4d63f7857310d6 0x39430582e3108d 0xa94085818b0d8a) (w 0x5144a1879f064e 0x16943b082d50f02 0x1fbc13b8135109e 0x2442e82950ae6))) (q (q (w 0x5160b18168826b 0x4c40ac81350181 0x14e424c400d801a 0x1872060c1e9093e) (w 0x14e449f893101b2 0x6d2098cb4d052a 0x4c4112804f020e 0x7a411f8b4d0182)) (q (w 0x15cc2c882950f92 0x13e2618a750aee 0xa9406c81430d89 0x13c2358573052a) (w 0xc9c006881d0012 0x1e02027c81d0012 0x7bc19386c501e2 0x13c14a85731262))))) (q (q (q (q (w 0x2dda027c81d0012 0x3063a7850f0ace 0xd3a083c43b0d4d 0x2b7c033867b0cca) (w 0x1a9c1588699087e 0xcbc25d80bf07fa 0xdf209ac1070b32 0xf24466881b0876)) (q (w 0x16641fe81350d26 0x19d4006852308fa 0x207c197804f1046 0x4d6006847d0e06) (w 0x404083835d1359 0x3423e87031036 0x4d43f2881f009e 0xf841f389a08203))) (q (q (w 0x50e19e89ac826b 0x22bc466880f06f9 0x10ec2cc83fd0d26 0x11f41b7832902af) (w 0x206c3208829026a 0x13c08088190a46 0x20a40a1800d0986 0x34027881b0c82)) (q (w 0x41408783b082b3 0x65c5588335168a 0x103c3ab89ad02ae 0x1720b1c43b1032) (w 0x129435b88af119a 0xcf41998af7078e 0x207c41189ad02ae 0xe1402ec43b1032)))) (q (q (q (w 0x20a40b181590826 0x207c261847d0c82 0x13c00685230202 0x124422b41579036) (w 0x11620acc00d083a 0x145c3bc825901fa 0x176c0048549047a 0x58c41485c90a1e)) (q (w 0x130c23e813502b2 0x40440c881f0f6e 0x206c027800d0a46 0x1724016413582ae) (w 0x15dc23e81631052 0x148c080881f0986 0x55e40d804f001a 0x55c20e805d1051))) (q (q (w 0x206c09a8413070a 0x130c291847d0202 0x2202ec04f001a 0x130c02e810194ea) (w 0x15643d64135801a 0x130c28484110356 0x3409a85c900ba 0x1cbc0a4846082af)) (q (w 0xf244e98693119a 0x22083c43b020e 0x56602e8149852a 0xfc400483a71261) (w 0x5660ac80b500ba 0x1d7c0ab866d0fd9 0x7120abc1590f8a 0x3426185770ae6))))))) (q (q (q (q (q (q (w 0x15cc02e877d0fee 0x1da449841598012 0x11f41f881070f06 0xa5402781570a46) (w 0x34004857300ba 0x15cc2c8841102b2 0x3426185770012 0x55e0b8875e820f)) (q (w 0x2c220acc43b133a 0x7bc0ac80e5136a 0x13c0d8842d1262 0x16942bb82950b92) (w 0x41c02e800d026a 0x1ab407c877e82b3 0x3fc07280d9042a 0x210c4b989fc81b3))) (q (q (w 0x24c407280d9024e 0x17402785a502b2 0x41c00681350b92 0x2206cc0b50012) (w 0x15dc26181079466 0x3bc3454159801a 0xa544988b4f07e2 0x172406c805d0012)) (q (w 0x4d40ac8587001a 0x276c125839082c7 0x41408786630c22 0x3941ff85e70d3a) (w 0x65c44e893105c6 0x582082c00905aa 0x2414a810501fe 0x212402e857702e2)))) (q (q (q (w 0x65c0ac8587111a 0x58c3b682d5009e 0x3409a85c901b2 0x4a41b581a6809f) (w 0x16d40988959044a 0x242848295047e 0x13c3fd81e90822 0x3c0ac858702c6)) (q (w 0x17409a85c901b2 0x362bb800d0986 0x179c07281770579 0x15dc2e582d1032e) (w 0x103c3b6811110ea 0x242658975001a 0x2242027c0090ae6 0x2c9202ec85b02f6))) (q (q (w 0x70c29e868b01de 0xa1c04a8081044e 0x23cc35c81a50e92 0x21fc11089d30f56) (w 0x216c006841100ba 0x21d42658869009e 0x15dc26581070012 0x2244076885a809f)) (q (w 0x164443f84c30992 0x15ba02ec5730aee 0x22341568675032e 0x103443a80818d52) (w 0x44402787fb059e 0x246a06cc00d10d2 0x1b0c17281ad1582 0x18440e988b311e6))))) (q (q (q (q (w 0x168447287d10c12 0x2041d780e901ce 0x65c0f985e7161a 0x19d423e835b10ea) (w 0x1fec167888d055a 0x344348111009e 0x4164e9887e8103 0x4b406c80810821)) (q (w 0x41442d408180ba 0x280c105868a81b3 0x1a4c457840b01fe 0x3d43a4864701b2) (w 0x84c3c581870332 0x1eac15686750866 0x41643a800d0442 0x56c131856b0bb9))) (q (q (w 0x2244323868b0986 0xcf41ea80f51406 0x101c22e878b01fe 0x13c15685770816) (w 0x1d240d08693115e 0x216c47986b9034a 0x3411087ab081e 0x1db4434805d10ea)) (q (w 0x18fc1c441318102 0xb3c156867509b2 0x1a2c29e820a826b 0x22345af89d5003e) (w 0x1a8c20f868a803f 0xe7400f83950852 0x21d416782ad0cea 0x5a200fc0f50c8e)))) (q (q (q (w 0x7c0af89431272 0x3d43238135061a 0x68409884390f16 0x1ae450981a50e92) (w 0x23cc3318651115e 0x15cc446869d0d26 0x1eac42d804f0ff6 0x41443a800d0442)) (q (w 0x174040876d081e 0x1db420780d910d2 0x7e004805d0102 0x1a2a027c5730149) (w 0x276a02ec08d0106 0x19a40274081947a 0xb4400640a58012 0x18f417281d681b3))) (q (q (w 0x65c15686750096 0x4c62b685cc820b 0x3408885ef1629 0x58608c863882b3) (w 0x261c1ce805b00f9 0x84156867503ae 0x1944308813d0ac2 0x41435b88af0d86)) (q (w 0x267a02dc111032e 0x158402d82e50c46 0x1844457813d0042 0x41436186b70ca2) (w 0x4440cb82ad0cea 0x10c408c82bc8043 0x15cc00681f302c7 0x5d406487a482eb)))))) (q (q (q (q (q (w 0x11f401080a510aa 0x2406c800d03f2 0x58c3d440a581ca 0xab433a80c90426) (w 0x3942b98197001a 0x564052841108d6 0x296004804f025a 0x3662ff86b715fd)) (q (w 0xb2052c0a5003d 0x53a016c4cb0aee 0x13c00440c7818e 0x25b45bf83ba82b3) (w 0x1e24525883f01ea 0x1aec0d287470f52 0x2443e89d311f6 0x8840ac840f10b2))) (q (q (w 0x3401685c90ed6 0xff40148046805b 0x22bc46688fb16f2 0x10ec292870d0e26) (w 0x914484404796d6 0x2fc06a89e70f02 0x15cc02788df10d6 0x11ac00f85990012)) (q (w 0x21bc3b0887310ba 0x35600682ad0cea 0xc25b88df02b1 0x35442e886b10de) (w 0x242409889c881ab 0x7c01680ed0f06 0x4c62b9800d16d6 0x67444f89431711)))) (q (q (q (w 0x4c4196879b0efa 0x3411080090ae6 0x4c606a8159081e 0x1dfa0b1c0ed10bd) (w 0x217c45281b71482 0x2c920bac93510ce 0x89c1d381c30f32 0x2541db828703d6)) (q (w 0xaf20bbc79d0996 0x2654072843f1126 0xf5c02f8947105a 0xcbc0bb873d0332) (w 0x217c2cc82e9041a 0x15cc0ba846b003e 0x4c443189350012 0x35400682ad0cea))) (q (q (w 0x2df41ff413182b2 0x1c7c18988f30432 0x19d421d8b3f0426 0x1dcc3944159855a) (w 0xdac47b82250332 0x4640198431067a 0x104431c823303ca 0x3c2658573009e)) (q (w 0xb429182210e9a 0x3540068159003e 0x1d2c00481310ebe 0xb94145402d8262) (w 0x19d42bd40d585d2 0xba400f4119855a 0x15cc2c74131801a 0x15dc0bbc00902eb))))) (q (q (q (q (w 0x21cc076886a82f7 0x5ec46f80c10307 0x60a0bdc13105c6 0x4c40bd88df0b92) (w 0x1b1414c80e2830b 0x15b414b84a681c7 0xa940e5889b0ad2 0x18cc566820f01c6)) (q (w 0xf643c086fd01ea 0x1fbc439827700ee 0x38a0d3c84f10d6 0x69c39f860112d2) (w 0x16942548a43034f 0x61400485731466 0xb9c3cf817b0b92 0xb8c09887ef059e))) (q (q (w 0x3c016800d0aee 0x2b3436241318ec2 0x1e0407a889b1286 0x2425c81a705f6) (w 0x5ee3f7887310d6 0x38c56680f50f01 0x1e7c21a873f0c02 0x34167857702f6)) (q (w 0x242b985a5109e 0x1fbc20e887310d6 0x1cfc0d1878081c7 0x213c0718a43086a) (w 0x21ac00485730b4a 0x1074439800d059e 0x1c427240e38fde 0x5ee1ce82b50422)))) (q (q (q (w 0x196432e88b10c5a 0xff20c2c2ad0cea 0xe7415a84e50662 0x69e16782ad0cea) (w 0x2de430c870b0335 0x1dc0e684e512aa 0x269c108820900e2 0x69c326864f0b9e)) (q (w 0xab433a88f3035e 0x9dc25e8185062e 0x18ac0bd4185859e 0x9dc25e81850c92) (w 0x2cac43981b7051e 0x1e0407a846b0542 0x38c46f885d0012 0x1d8400782ad0cea))) (q (q (w 0x1fbc167886f0262 0x237a071c00d005a 0x3d4150886b02e6 0x15dc004878102ea) (w 0x38c29185cb0ec2 0x11f427d80348263 0x259c0e6863c806b 0x194445b87df01be)) (q (w 0x184c393871f02ce 0x119c147856d006a 0x3d442e88df1656 0x130c00487811466) (w 0x15dc2cc813110e6 0x21bc3b082ad0cea 0x3401687ef059e 0x14da01ac0e3003e)))))))) (q (q (q (q (q (q (q (w 0x56400f4047808e 0x38e01a800d01bf 0xfea098c3510a05 0xffc2b88699078e) (w 0x2840b480e51612 0x57c22985b901fa 0x59e0cf800f0b3e 0x234541825b0671)) (q (w 0xfa40cf88d10d82 0x59c5a480a3074a 0x1d34394819f0262 0xd407187cf0c0a) (w 0x148c00682ad0e56 0x2427684b904ee 0x1d2c01687530ec6 0x234076875c811b))) (q (q (w 0xdea046c75f0ec6 0x38e01687530976 0x7c2e4850f086d 0x1d741f681590263) (w 0x25cc0cc872901c6 0x3c01a800d0aee 0x7a071c76b0986 0x19d40ac82130186)) (q (w 0x30e0068035055a 0x30a0b3c23d05f5 0x2343af876b01c6 0x340ac803481c7) (w 0x6641f6872882e7 0x17242a080c30822 0x1074275850f0986 0x1d7c0718173003e)))) (q (q (q (w 0x1d8c01a808d0ed6 0x30e0d080ca811b 0x10741bb8143003d 0x130c01a840f012e) (w 0x21445b58130812f 0x342bb84c3012e 0x25e046800f006a 0x23a2065c0570775)) (q (w 0x5b40b4803b0752 0x28c406880b114be 0x68406580f30116 0xb404b87830186) (w 0x14c3c1403b811a 0x29043c1403b8076 0x103c08340978012 0x352071c4c90187))) (q (q (w 0x3565ae87cb067e 0x214449e807713ea 0x1d3c43e83db0256 0xb3c43c808d08fa) (w 0x11400f819904ea 0xb401d87f10e82 0x352098c035001a 0x12f44fa8077059e)) (q (w 0x35613a819907ae 0x3cc0a1cb2b0011 0x234098856d0f06 0x143c2e4823c81e7) (w 0x25c43e81c70986 0x3cc095885101aa 0x21e43a08045003e 0x3423e803b0fe2))))) (q (q (q (q (w 0xee0468035005a 0x19d432084310425 0x11400f8199055a 0xd4006802d0fe2) (w 0x11407183f4808b 0x2262022c577016e 0x15dc1ab85bf0b12 0x29e41f740978a36)) (q (w 0x2b5417d80fd012e 0x32c045889b0c02 0x15cc07a85a505e6 0x14c0ac801f0012) (w 0x3415685230f06 0x684016800f006a 0x23401d80450e82 0x32e2298640812f))) (q (q (w 0x1f4c0658b6b003d 0xf941f683eb10a2 0x1143a0809710fa 0xec0468035001a) (w 0x7c235887c8077 0x214406c811507aa 0xb3c00485730b4a 0x3401d87f10f42)) (q (w 0x217c0468035005a 0x169455385328077 0x2432f85730dee 0x9dc25c84ed062e) (w 0x1fb4167803b011a 0x64400682e7005a 0xacc00f4045806a 0x114433803508d6)))) (q (q (q (w 0xba42ed801e808b 0x130c01a800d05c6 0x15dc0d48796812f 0xd4016800d055a) (w 0x32c2b68b2a8197 0x1cf43bf80f50c8e 0x15cc51985a50cfa 0xd42bb84c30012)) (q (w 0x1e7401687ed011a 0x3b44264045808a 0x219c00485730b4a 0x11601d808d008a) (w 0x6844b48601018d 0x1d1c465831e818f 0x2a62065c93d10b2 0x17cc41a40d59382))) (q (q (w 0x824108803f1106 0xf2c15081b70736 0x18ac37989850a5a 0x11f402380ed01aa) (w 0x341678045006a 0xec00484ed04ee 0xec01a84ed0c0a 0x117c2198134807f)) (q (w 0x1c42028118808f 0x18fc1b38361133e 0xab433a843308b6 0xeea038cb57059e) (w 0x3fc50182a50532 0x11c3c480710816 0x22bc33d86b916ae 0x1a6447986630ca2)))))) (q (q (q (q (q (w 0x684323869d0d26 0x2406589d309e6 0x222442c832f06f6 0xec01a893d007e) (w 0x2342d2800d008a 0x1fe407687ea807f 0x169401d802d007e 0x3b4196403f811a)) (q (w 0x2407a8788808f 0x2342d2803f008e 0x36201fc0b50076 0x9dc3e7404787aa) (w 0x15cc2d280470fd6 0xb401a808d008a 0x3b43cd4047801a 0x242b985a5008e))) (q (q (w 0xee01d808d007e 0xea023c2cf055d 0x3401680470a46 0x1ea421e8212805b) (w 0xd41568675007e 0xee016800d008a 0x7c2cc843b1329 0x25c022803508d6)) (q (w 0x11ac06f403b8076 0x11601a8045001a 0x644022803f0f51 0xb601a802d0076) (w 0xd605883030301 0xd601a89e101f9 0x8da01dc0f102b6 0xfe57680170022)))) (q (q (q (w 0x1fb2022c6c30209 0x1b42bf407196c6 0x176435486070ca2 0x1642046c1111622) (w 0x242bb85730992 0x1fb401087f8812f 0x1c442e40218fea 0x1fc407687f88163)) (q (w 0x289c09e40cb8fd6 0x106443e819713a6 0x1e408882ad0ba2 0x37e2b7804481b3) (w 0x36442a8859032e 0x36615685d10cea 0x32c06c8183109d 0x13c016800d0162))) (q (q (w 0x2ad206cc0970012 0x14fa036c06d0c1a 0x14dc578840b0a62 0x2aa4457860f0dfa) (w 0x18a43188633116e 0x44415686750c56 0x19d427240e384ee 0x2bc41de40f3855a)) (q (w 0x181c45b8aa9115e 0x3cc073813b0c12 0x444036820f03a6 0xfe00d803e80db) (w 0x2fc1a284450c75 0xb4c04680a708ce 0x213c435886f0fde 0x19d40588599070e))))) (q (q (q (q (w 0x25c15685d10012 0x172400f804f005a 0x242b980d90b16 0x4244f5404f801a) (w 0x1aa437e834c812f 0x2e1c09986730ade 0x44416882ad0cea 0x17b2058c06304ee)) (q (w 0xe6c5028a0703fe 0x9dc071806d0162 0x44416884ed0972 0x1cfc1f6859280db) (w 0x159c17185bd03be 0x17243a7850f0182 0x132416887c90aee 0x34016885d0222))) (q (q (w 0x19444cb852a8163 0xab433a86130e4e 0x2fe174859905a2 0x279c01e824503e1) (w 0xaec32487df11d6 0x11f427d83f70396 0xba42cc82ad0cea 0x2fc19e84450892)) (q (w 0x2c400f80a7011a 0x11f43f7806d10e6 0x21ac264835b10de 0x217400682d10222) (w 0xccc36f406d805a 0x148c25f86e10c6a 0x29c2e58449088a 0xab433a85ab0b32)))) (q (q (q (w 0x239407483fe811b 0x23ec4cb82bb0092 0x1c3438986510bb2 0xb444fb81110e32) (w 0x112c0b0879e8093 0x2423e84310092 0x21cc3c0835b0f92 0xcc31c879e8093)) (q (w 0xeec072835308de 0xa3c4a1889f054a 0x102c3548651056e 0x1e043e480090092) (w 0x113a024c2d10222 0xef41d78043012e 0x183c4d3840b1622 0xadc324864f1552))) (q (q (w 0x11f4024854f0b36 0xb4443782ad0cea 0xa92024c11106b6 0x146c45f835307e6) (w 0x1e7c31c81e50066 0x7c235804905ce 0x7e40018897011a 0xd6c264878100da)) (q (w 0x21bc208885d10d6 0x342bb847d0f92 0x242b9802d025a 0x291c52b4003809e) (w 0x12dc19786cb06da 0x12656e802c8067 0xab42e8802b0011 0x1fb40168003001a))))))) (q (q (q (q (q (q (w 0xab433a80648057 0x126024804e80cb 0x227c4a185df0d59 0x219c03888970efe) (w 0x3400485730aee 0x1b6264802d0006 0x18fc458899f0231 0x168423283970c0e)) (q (w 0x1a7435486c307fa 0x19043fc88890ade 0x29407484310872 0x2c342f381f3003e) (w 0x19d423e8111070e 0x65c00682d1055a 0x1042038c003005a 0xb4096807100da))) (q (q (w 0x22bc2d0404f809e 0x1b638c870d0c22 0x840368a9b01bd 0xab433a847d032e) (w 0xb44001804f0a46 0x292010c00d005a 0x842658897150a 0x148c004802d0aee)) (q (w 0x225a010c003009e 0x132c2bb8009150a 0x28aa036c04f0a46 0x3f415e879d01ca) (w 0xd4c1fb81bf04ba 0xeec0f585b712b2 0xb440cb889f1286 0xc016800d0092)))) (q (q (q (w 0x148c01084cb001e 0x15cc036801f009e 0xac010877f0012 0x1f6422f40038042) (w 0x7e4998464801b 0x236438683d10545 0x13f427684ab13ee 0x1664118859908d2)) (q (w 0x166409785248043 0x6ec10e83a28057 0xc56d82250386 0x14da016c09b09aa) (w 0x228a010c021119e 0x7740fd404988aa 0x1844022404f83b6 0x3ec1858a0e808b))) (q (q (w 0x11ec3f9406d85ca 0x20c2038c6070006 0x2363f387f50f4e 0x149c4ed819505e9) (w 0x1b6c249850109fa 0xf4435486a50cc6 0x85c04688310caa 0x1fd40218041000a)) (q (w 0x1fca002c2af0fce 0x1fc2002c0050006 0x1fe400187f30956 0x1c4002813c8083) (w 0xf2c0cb82af161a 0x148c020810f0002 0x1615280088003 0x1f9407f88fd1339))))) (q (q (q (q (w 0x10e49887e48083 0xecc3f840718222 0x25e50180ff011b 0x1fcc04b89210d09) (w 0x25e32385730006 0x2404b88170db1 0x6643c887750e66 0x4b43f681870322)) (q (w 0x27940ce8774814b 0x88402140b18012 0x1b43e540bf8ae6 0x1fe406383d50e66) (w 0x10e453985c90fca 0x27447b84a90ff6 0xd0c0ba8a33135a 0x1e4405887eb1616))) (q (q (w 0xabc3f38009017e 0x2943f680030fe6 0x193c35f81a480db 0xa3c04b84ef0e66) (w 0x1dd4595819d1236 0x1e440048a730fca 0x23dc3fd8439087a 0x205c1a189ad013a)) (q (w 0x1f9c09680a500da 0x1fcc1ca87f5055e 0xf7a036c7ed0006 0x6b44e780610002) (w 0x1a3c30886b7027a 0x103431a86a9115e 0xc7421c8b5f13aa 0x2c3455880e901ce)))) (q (q (q (w 0x1f8c2b980710bce 0x1f9c0368753032e 0x1fcc1ca87f5055e 0x117a000c7ed0006) (w 0x1f8c09c88c10082 0x1a7430882af032e 0x23cc35c86030f22 0x22020c7ed07fe)) (q (w 0x1d4c3ba806d81ea 0x404bc0e50082 0x27651a80088003 0x1772052c2990011) (w 0x1e443a9815b1476 0x10a058c191032e 0x15cc02487fb02b2 0x2fc3c840438012))) (q (q (w 0x25c00080090086 0x2fc00440438fda 0x191c34240498f22 0x66439981970ea6) (w 0xf9406540bf8092 0x1a8c05f8a3110f6 0x1241c580b302fe 0x1ccc3ba80970fda)) (q (w 0x2ce0cb87530332 0x57c399809f02d1 0x2fe3f680490eea 0x106c34280b10011) (w 0x28ec0be816b015a 0x6643998187017e 0x270c0af81970ea6 0x2cc3f680490eea)))))) (q (q (q (q (q (w 0x2b602180970002 0x28ec1fc85dd0011 0x2dc2d680bf0d0a 0x1240b7892f02be) (w 0x5943f840b18fda 0x2c8c3f58343034a 0x56410987fb0872 0xc3f987f50fce)) (q (w 0xb8c18340b38826 0x1fec3fc85750f96 0x1c1c3f281590166 0xc15780b10e66) (w 0x1fb4024816f125e 0x1ac401489568163 0x22bc1fe83ff035e 0xa635c86b711e6))) (q (q (w 0x1ccc05bc0350011 0x5bc49787af034a 0xd0c4d687fb0092 0x143205fc0030fe6) (w 0xa43f283010242 0x26b447b87fb017e 0x1fcc3fa87e70686 0x2fe024815f0006)) (q (w 0x2fc40b80b50161 0x1582058c7ed025a 0x1adc09e897d115e 0x16c0828045133e) (w 0x67c01a40458222 0x1143fc80b30e66 0x1fec02087e30ae6 0x1fd415787e7070e)))) (q (q (q (w 0x1d4c024815f0f5e 0x1f8a01ac7ed0162 0x16e3a980410b0a 0xd605880350fca) (w 0xb8c4c3804f0299 0x1143fc85c90b82 0x8643fd85750b3e 0x39c2b980710fca)) (q (w 0x1f8c02d835b01d2 0x1d4c01a84110082 0xabc3f389c30162 0x1fb400187f30fea) (w 0x133c0b38b1e806b 0x16e28a85c907c2 0x1f9c4b180450fc9 0x1163f187f5055e))) (q (q (w 0x1fe402d808d0fd5 0x1c4558899d008a 0x1d4c02087e30ae6 0x1fb400187f30f5e) (w 0x2441285468083 0x11940d283c70e66 0x1f9412182130052 0x2c7c02a87eb05f6)) (q (w 0x1f9c28a85c900b6 0xc3f987af0fea 0x116024816f125e 0xa61ea802908c9) (w 0xa43f5881713c9 0x1f9c53987e50426 0x4b400187f30fea 0x1fe4004816f125e))))) (q (q (q (q (w 0x1ae2014c049008a 0x1664148845f0fbe 0x10401487fb133a 0x1fcc3fa87e702fe) (w 0x1fb4024816f0006 0x25c02180ad006a 0x22000c7750002 0x6fc0044029864e)) (q (w 0x1061538008806b 0x22021c89d0011 0x3e400440458542 0x15607880088093) (w 0x2202dc0ef0011 0x70c004407181ee 0x25e14b8008811b 0x22056c8bd0011))) (q (q (w 0x262c00440b19262 0x2fe52280088167 0x22060ca730011 0xbfc00440c78d3e) (w 0x36642380088197 0x2206fca0b0011 0x180400440e3904a 0x3c6445800881df)) (q (w 0x22079cb090011 0x25dc00440f581fa 0x3e6520800881ef 0x2207dc9430011) (w 0x147c00440fd907e 0x43e48f8008820b 0x2208cc4750011 0x19f4004412b87e6)))) (q (q (q (w 0x4c61d38008825f 0x22099c9090011 0x35400440a98152 0xee01d800881ab) (w 0x22019c0330011 0x21c0984009805a 0x246a016c14f02a6 0x49435641359552)) (q (w 0x2bc409a413b824e 0x1020a6c4ed116e 0x5b2020c5550aca 0x20e44954145828a) (w 0x19dc35c8317040a 0x21820adc1910cb6 0x25244f641618006 0x1c3cc86d10296))) (q (q (w 0x68411381b7011a 0x69439e8095050e 0xcbc3ce899b0d72 0x41c49a82b3095a) (w 0x218423484d110ba 0x6743bf41658006 0x189a0b4c15302cf 0x5a43cc811f011a)) (q (w 0x160c2688003055a 0x16ac2e5885f02ca 0xf5c4cc416982de 0x254426873d065e) (w 0x217c42e81690136 0x9f4099877e82d3 0x2540d081548267 0x6940b4873d01ca))))))))) (q (q (q (q (q (q (q (q (w 0x266c15986b90f3a 0x160c004884d065e 0x217c0b285550266 0x2642e85ab0b96) (w 0x2542a1824109f1 0x6942d7873d09f6 0x134409986b90e3e 0x3b419788671336)) (q (w 0xeb442680b510be 0x217417485990012 0x12c427682828013 0x248c0b1884c812b) (w 0x2d42178867016a 0x2600488691222 0x1c409884a31239 0x15e405a80b10292))) (q (q (w 0x82004c0091036 0x24d45914021812a 0x1d43bf4131909a 0x12cc42e82e7008e) (w 0x1fb413b800310c2 0x1dfa03ac4ed0012 0x206c0a4800500da 0x1d642f80b500ea)) (q (w 0x17c197899b02b5 0x2d4098885f096a 0x20bc43182e7008e 0x243f6800310c2) (w 0x51c002413390ba 0x15d405a81770292 0x219c2e481331036 0x2c9a03ac18700ea)))) (q (q (q (w 0xbbc45087250d7e 0x1d4434816f1086 0x59c3ce407590ba 0x2fc3cc407580ea) (w 0x5da05fc85d0566 0x2fc43489110b92 0x219c03a814f02aa 0x1405284c6817f)) (q (w 0x75402382b88267 0x1fb414781491036 0x4cc0a580ff0286 0xcbc4cd873d0c92) (w 0x2d403a885f025e 0xc43080090fda 0x2fe036885d017e 0x1dfa097c06d0285))) (q (q (w 0x11c42040bf817e 0x206c17788b503aa 0x21a407f84a30f32 0x24d4098802d01be) (w 0x218443380bf109a 0x243f6885d0006 0x98205fc0b500ea 0x64417381d5008e)) (q (w 0x3fc25187991036 0x213449a802d01be 0x217403a800310c2 0x243f680bf04ee) (w 0x12004c0bf02c6 0x13f45a2402d814a 0xd1c4d540478876 0x43f740758872))))) (q (q (q (q (w 0x2fe2bc81068003 0x41e19583cf06c1 0x2741dd81250251 0x89c000412981b2) (w 0xb602d802c8263 0x9fc0718ae301e9 0x21604280008267 0x20a3c1d506c9)) (q (w 0x4bc07b41558446 0x3de2d58149055a 0x2d406c80f30009 0x3dc4b983010292) (w 0x4be3b080f78322 0x8bc05080dd0289 0x51607c878081bb 0x3f43c0415b806a))) (q (q (w 0x56c063811d0d8a 0x4bc08c80f7001e 0x3f605a80b0818f 0xb1a08cc0c10f3d) (w 0xbe44e382c5145e 0x1b404f80dd0116 0x4743c0873f0d8a 0x3c2be81490246)) (q (w 0x31c08c818f0182 0x27e0c380f7025e 0x52c06ec06d0f01 0x32c07881f500a2) (w 0x3dc09780c7013e 0x27204fc57d030e 0x62c0cb879f0602 0x12407e40c7813e)))) (q (q (q (w 0x31c3c0879f1706 0x27e04f81970316 0x25cc3cf818b0ec1 0x32e0c8876e818f) (w 0x27a078c5190f01 0x1554002409f8006 0x1460a480510592 0x27c0c88a5d10e9)) (q (w 0x1e6c15587a081ef 0x2cc20787a3036e 0x3fc0a080f70006 0x1e3a07bc0090242) (w 0x100208cc6c50322 0x3dc077412f968e 0x48c08e8119025e 0x1e02077c1870242))) (q (q (w 0x22c01780f90e12 0x3bc0c380710296 0x14439186c4805f 0x1e04036814b0152) (w 0xbc07781870f3e 0xcb41a189d880a3 0x25a43c2840f0efe 0x1c243c5801d03de)) (q (w 0x394036805b0196 0x3bc096809f0292 0x7602880fd005e 0x6443c0806d01f9) (w 0x65c39f401d803a 0x6643b0402f8e52 0x157c53140518326 0x15405086c5015a)))))) (q (q (q (q (q (w 0xb2417e82f70092 0x1f242bc809d01fa 0x29ec056409f8292 0x3cc05083b914c6) (w 0x3f416482fd0092 0x65c0078579013a 0x31c0c38149013e 0xbe00e8051005e)) (q (w 0x1460a480f30285 0x2e0c05a80490009 0xbc0938051032e 0x3c400e8149018e) (w 0x3c190401d803a 0x1462698000805f 0x77a04fc1a31405 0x141c17840a985aa))) (q (q (w 0x3be0ee81168197 0x253a00cc0190075 0x67c05b403b8876 0x3c61688986816f) (w 0x2079c4d10001 0xd400040f78502 0x3e626a8000806b 0x208bc2870001)) (q (w 0x264000411984f6 0x26e04d80008133 0x2047c08f0001 0x23400040898112) (w 0x4be0f18000811b 0x2049c0930001 0x894000414183ce 0x50e0fc81c68003)))) (q (q (q (w 0x15ba0a5c1f909ad 0x1441ba415b85a2 0x2dac35640518136 0x172434580bf0d5e) (w 0xc8c02885950d12 0x1b14007802f01e6 0x41c127402f8776 0x1b5c21c843300a3)) (q (w 0x12b42268b050cee 0x1a241a189ad0d0e 0x1b14017840f0d5a 0xc35982370632) (w 0x41e06d8686805f 0x1acc20786ad0d12 0x1ab20b1c02f0006 0x1a2c05f86af02b2))) (q (q (w 0xeec2ca85c90d8a 0x36c356416382c6 0x1a1c01780030d66 0xeec0b184cf0d12) (w 0x58e2ba8770805f 0x58c3578b6b0d15 0x2d41dd80f3017e 0xbc1ad84110d8a)) (q (w 0x41e00186b3020e 0x2cbc0b2c0e50009 0x2d40a481630d16 0x65c1dd8689099e) (w 0xbc36086c5020e 0x11941cb831c82cf 0x1aa436183fd1622 0x56c07380e90d3a))))) (q (q (q (q (w 0x44458682d50bce 0x58c34540e9832e 0x133c0b386af070e 0xeec36281070d12) (w 0xbe05a802f0d82 0x1ab2083c2d100dd 0x15c3a0402f805e 0xffa02bc7830f42)) (q (w 0xc440415b92fa 0x5a61e5844082cf 0x5ae115870b12a9 0x136068804d0199) (w 0x33608f811b005d 0x1120b6c0f90b21 0x1c60388173811a 0x16ba0b6c0b502d9))) (q (q (w 0x7dc0aa4175928a 0xa6c000417b8262 0x1a0bec2c30592 0x21ac23484ad0a26) (w 0x6dc001886d109e 0x28442054007828a 0x1b2437a88af09f6 0x21cc255897109da)) (q (w 0x155c52e88750366 0x15e409087ad0f3e 0x11a40e582c104d6 0x3fc0aa813102f6) (w 0xca4018803910d6 0xc436800b08ee 0x1c20780f90136 0xc606e81508017)))) (q (q (q (w 0xe8c0dd835900b2 0x103c07c809b0006 0x54a003c0070016 0xdc020400b9486) (w 0x47c08d84771566 0x4543cf800b11c6 0x15e443a881d059e 0x1c00180c30aea)) (q (w 0x6dc0a2400b881e 0x9dc16784ed08e6 0x21ac00384cf10e6 0x1b1201bc00310da) (w 0x2074091811d0052 0x103c018800b006e 0xbc05a802c8017 0x2e00580870122))) (q (q (w 0x1c00580db109d 0x1e435800310da 0x2e20683af0815 0xd401782f901b1) (w 0xbe443a4031811a 0x1424d80350252 0xc241888029015a 0x52416a87c90a46)) (q (w 0x21b405a82d1103a 0xde00387610006 0x3cc0b185c310e9 0x1c3b080b505aa) (w 0x2e0c17e80428073 0x2b43e4808d006a 0x15e401c879f0083 0x1d84168881d05aa))))))) (q (q (q (q (q (q (w 0xdc4354039800e 0x55201bc03910e6 0xe60a0808902fa 0x29a2021c0f302c5) (w 0xba02cc2ed0a0e 0x4600d80170022 0x217200bc4db10a9 0x23e41bf401b800e)) (q (w 0x65c00e8756810f 0x28c057803e8123 0x1d8201fc04d019e 0x3dc068401b8036) (w 0x8d2026c19f0142 0x9204dc16f018e 0x9654581691072 0x286229815f016d))) (q (q (w 0x2c52051c01d062d 0x19d42eb897d0206 0x5a40ca40af855a 0x30e41c82771516) (w 0x1ca2063c3e50021 0x27c01740cf8132 0x464577409f8c8e 0x9635f802481a3)) (q (w 0x8e206ec5ed1409 0x3c07140f7801e 0x45600782fc81c7 0x2da07ac00f01e9) (w 0x3c09940b7801e 0xc600780308237 0x51a007c00f0141 0x1d7a050c4b50686)))) (q (q (q (w 0xf8c008411d8012 0x24c044802e8023 0x24e00188768113 0x93a08fc0ed10a5) (w 0x142090c4330872 0x10cc21c894d0cf6 0x48e0c58abc80a3 0xfa008c3e90021)) (q (w 0x44541802f0106 0xdfc41887ba807f 0x4a624586128107 0x282099c1cb02a9) (w 0x1de1eb807704ea 0x16ca0a0c5cb02ed 0xd0c0ea862f0aa2 0x49406c802e828b))) (q (q (w 0x4960a4830111e2 0x10cc03381131029 0x2840a283830872 0x19e1ea84bd05be) (w 0x1be492806f06fd 0x8a45c381dd04c1 0xb9c41c8a2b06fe 0x6b41d582d10212)) (q (w 0x46a050c19708be 0x267c0404109833e 0x198c30887b9015e 0x2060cb86c301a6) (w 0x960c6860f0049 0x27e03680fb013d 0x122417685e30aa5 0x2b645a280e70076))))) (q (q (q (q (w 0x166421d8b2f135a 0x1364037403b832e 0x197433083690d7e 0x4c2037c2d1032e) (w 0x2be1358279019e 0x3a426e898f1535 0x33e0ea82d10222 0x184418b809b0455)) (q (w 0x27d436185010cc6 0x12cc13b812d035a 0x26a089c19705aa 0x9433080c30596) (w 0x65c16a8277025a 0x5c48a848e804b 0x53a00bc4dd09be 0x37c066802f00b6))) (q (q (w 0x124017405b818a 0x18243ef89e68137 0x29401740c38b32 0x175c0348136818b) (w 0xda44cb8955009e 0x19740ed81dd1162 0x9e418b82610cb2 0x25f42f340698326)) (q (w 0x64c0888217133e 0x2ec03080aa81bf 0x2e409e4061817a 0x19643038463062e) (w 0xb4417488c71526 0x9c409a40ab832e 0x65c0d689bb0d72 0xc5c12484848173)))) (q (q (q (w 0x198c32888cd0f7e 0x1adc06980e7021a 0x344fe80ab0d86 0x65c16882e908be) (w 0x5d451484be801b 0xf4c56f82290cde 0x20b416885990172 0x3421f82e9032e)) (q (w 0x41c5488aa0801b 0x166402f837f1236 0xb44174806f062e 0x5cc017406f832e) (w 0x39405840ab8256 0x15602a809a8173 0x2aa454086b90359 0x11a42cc80cb1236))) (q (q (w 0xf0435a8abe8137 0x1cf40cf811707da 0x26c4268089001a 0x1e7421f806f01f6) (w 0xba441682b315b2 0x3cc29180b50006 0x1d7c0cb8863105e 0x360b0885f0012)) (q (w 0xb8c06c80550009 0x5242cc80b5132a 0x4ec08a809c80df 0x1e740568029006a) (w 0x36006881b0566 0x26e22f85630ef9 0x21f2006c00d0efd 0xb4443c885100ca)))))) (q (q (q (q (q (w 0x218c01088668177 0x34417816110be 0x55c42e400d90ba 0x564006c00d0012) (w 0x2f60ce805a8043 0x1de43ca80cb881e 0x103c3a540d38eae 0x34c00e80bf00de)) (q (w 0x2062069c599041a 0x36640f8821160a 0x74037809b0f05 0xc21d80d301b2) (w 0x208c01d882080df 0x26e05c8b2e8077 0x20f201dc1970076 0x56403784cf0b96))) (q (q (w 0xd6c00680b50b56 0x341c3803a81a7 0x26a01dc0b50006 0x56404dc0d9003a) (w 0x3421d803b01a6 0x23ba069c0b50006 0xc087882102f2 0x608c800081b3)) (q (w 0x10ec03780f90135 0x163204dc0b50006 0x4b420880f90056 0x3401080d90136) (w 0x34c29185cb016a 0x7440f402b8b56 0x5621d8015008e 0x257c3b2840f02ed)))) (q (q (q (w 0x148c037814b002a 0xac010803b0006 0x148c00685ab0b96 0x4a415d401581a6) (w 0xdc45888cd0bb2 0x3400a801b0222 0x1884450402185d2 0x27416482e30396)) (q (w 0x25342bc814901fe 0x11444f3402b919a 0x21ac006886f1066 0x76c420403b802a) (w 0xba4349803b00b2 0x21b401b8021014e 0x166400d81110006 0x102010c00d002a))) (q (q (w 0x1e7c010881d0af2 0x3400d85991176 0x59409c403b802a 0x164015840b0186) (w 0x21bc41988af119a 0xdc23480b50292 0x6c010881d003a 0x21b401d84af001a)) (q (w 0xae00a886b0006 0x9b4454815b12a9 0xac32c86070d26 0x6c01b801d0076) (w 0x2074006886f1066 0x4f2006c0150042 0x18c4be4015918a 0x282010c0150cce))))) (q (q (q (q (w 0x19243278aa90d7e 0xac02786368057 0x9ba015c1971456 0x11e201bc439079a) (w 0x1b2c5c28061073e 0x1b0c35c801f0bfa 0x186c2798ae707a6 0x267c013891b0bf2)) (q (w 0x3c417281970616 0x44458680c908d2 0x7e0f98439032e 0x9e08880df00d1) (w 0x1ae201dc04d01e9 0x80a020ca8b1552 0x176445b8aa90016 0x196432d81d9115e))) (q (q (w 0x242a005c111062e 0x2143c5804780da 0x1c4016853d005e 0x21d411087ab016a) (w 0x1db4414811d001a 0x103c0b64059801a 0x1e84023878280c3 0x1df2031c81f0442)) (q (w 0x2064110879b008e 0x12b40288b04808f 0x221452486930d32 0x18c02380ed13a6) (w 0x19d4001811d000e 0x15d403080b50086 0x332023c00d00b2 0x87c3cd805180e2)))) (q (q (q (w 0x18e07f857500c2 0x1e82034c5e510f9 0x18c03480ed00a2 0x3fc08e801b043e) (w 0x2d40218003008e 0xb4017404780b2 0x2d4023808f010a 0xbc0978000805b)) (q (w 0x29401a808d01ee 0x2d40028045012e 0x35c31e80828003 0x1d42cd86f7015e) (w 0x1a6c34c81b7129a 0x3941ff839b140a 0x181439480990002 0x19d407c8761023a))) (q (q (w 0x12ac23487670eae 0x1dac27680030eca 0x1d8c05a80590086 0x2543ae402f805a) (w 0x1d943b1876b005e 0xc02c8043005a 0x46407b402d816a 0x26407c8000805f)) (q (w 0x39404c8000806b 0x44400f85e70e92 0x65c33a80f910d2 0xb4168887f111a) (w 0x344148003110e 0xd7c02787e8808b 0x1bbc285848d091e 0x1b5c08381ad048e)))))))) (q (q (q (q (q (w 0x266c32d86090d72 0x194023c4ad00f6 0x11a4022871d10b6 0x2234443887f05a2) (w 0x65c33a80031052 0xba022c00d005a 0x4401f815d009a 0x26400780b70032)) (q (w 0x1d1c21880e5033e 0x7c0f985e70f12 0xac3d488670222 0x21f4442888910b2) (w 0x10c0cb86750006 0xb416880b5008a 0x3ec01e80aa8033 0x19d4078899f12fa))) (q (q (w 0x179c05a80450086 0xb40cb82d10222 0x344008803a803f 0x224029819f001e) (w 0x39400f80570e82 0x44406485e70f42 0x65c43c885f0176 0xb4405a80450086)) (q (w 0x24dc0114011805a 0xf4081807d0dd6 0x1542f78b15027e 0x65c39e803501ca) (w 0x12ac302867505a2 0x6400884ed005a 0x8e1b9863a803f 0x38410b802b8bce)))) (q (q (q (w 0x19d4255801f0222 0x4402084ed05a2 0x7e00c802d032e 0x21c31f899f0015) (w 0x5840f980e10872 0x13b41688675003e 0xb40cb80110082 0xa3c0b2401f8032)) (q (w 0x2a6c386888f0d36 0xaa017c4ed09c2 0x12ac08880e101de 0x7c429884d08d2) (w 0x442768041005e 0x65c33a80b50006 0x4600c802d05a2 0x44425582170045))) (q (q (w 0x44407085e70f0a 0x13b4020802f0efe 0xb4400c80110f06 0x65c33a80b50006) (w 0xcdc2964011805a 0x10e437b808706fe 0x3941ff89fd0d32 0x1cdc07080990002)) (q (w 0x12ac07c86051036 0x209c40c89b70082 0x44411881f1042 0xb40cb86750006) (w 0x605a80450086 0x22144448469008d 0xb4405d82bf065e 0x46006835b032e))))) (q (q (q (w 0x4440f82bf104d 0x65c02280430002 0xb433a80b50006 0x21fc021887c8003) (w 0x21d2008c00d016a 0x10c4394019801a 0x4ca00cc0b50032 0x281c1cd80dd036e)) (q (w 0x1cfc04c803501ca 0x21742558111004e 0x21ac276886d10de 0x6433a800301f2) (w 0x213c01682d10002 0x7e000881d0002 0x25c4364869110b9 0x64435886d065e))) (q (q (w 0x7c001802d0002 0x152000c001103a 0x15e405a80b10072 0x2ca00cc0f90002) (w 0x49c18d8055011a 0x1e2c00680010032 0x21a43b680c90f56 0x42bc885b00c2)) (w 0x19801a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1490984),(1,231),(2,16376021140),(3,10268442711),(4,1253462),(5,1204384537393933812602413243850649398499606553),(6,127),(7,9408825853331977175185),(8,7517012008),(9,13577312604388730724400),(10,28412966746631784064270344),(11,72542928356449575949312038),(12,139644486877224),(13,786456),(14,1499169),(16,8214608648502883972250353285668886),(18,34156065550742351100764185),(20,1499269),(23,134148002766949),(24,1148518521367576616),(25,229255758520393),(27,31133418915283601339891729),(32,508962289740259360),(33,140204109078568),(36,10537312389),(37,1010265461698437987236072407072),(45,972888031169339545),(46,9371851293243634425982),(47,454916893846347808),(48,135253420351528),(51,18777495630924891535807466910079385641),(53,255046175978743031858834055173),(54,10537345173),(59,255044967753976253774983143441),(64,106691614727614604964601881),(72,83569393713185),(73,835684),(74,62129320009801),(79,9002727266632944763025),(81,1441252490233708592),(84,279245718563242001),(86,1499300),(90,245),(92,16376061973),(94,972888031102214297),(95,15571026103),(96,140200014766233),(98,12013584516),(99,1085487370991141009),(100,53332152672281),(101,110511590187161),(103,257522661590274373635075809305),(106,1878082416058105957),(109,463926292795433001),(112,486442092177580064),(113,9408924942419518267537),(116,262474421747415894734672306201),(117,108097937136992260),(119,3837386691975114579975),(124,15638011944),(125,16375849107),(126,1499284),(128,17181769911),(130,84633810208321532772687880),(132,77077913267912282096148616),(135,17181638839),(137,20937633108372059384377236776024350745),(142,704536),(143,1035937873042128997),(144,487305287043602413890586590131697629077570),(145,11806168435144679219225),(146,140200014766212),(160,139654487474392),(161,94569074032681),(162,257522661221276436268543451158),(164,1499315),(165,1080992019110232105),(166,126034686136422840895291438),(171,83569393975337),(176,835670),(177,140204109078760),(179,876646),(181,2555846082063637265661760429801518),(184,53332085645337),(196,84626873593024926529536017),(272,53332152868895),(277,4649056922773548810270),(291,886461786031288140784051019808),(296,5679337152260396784942299029430297),(322,72845197002109746018394248),(391,224857241935927),(406,109961162588184),(413,5829635053035929133129),(426,4169464116847886041154),(457,13134550210374361489413),(461,486445941138948116),(494,2150173129678439523142843855552528),(533,3800421132487614603289),(547,1540281106178498585),(569,267426182051991750787713015844),(592,13208364209366676987945),(620,1585320400316342304),(645,13503584177088541343790),(669,60450091442404039577640985),(674,14647034586384019038212),(752,2629913),(769,193520556761119),(770,508966138500882449),(775,3514649),(776,3547417),(798,27448393774),(822,5771698201),(826,1491011),(829,3481929),(832,1967609157000026101533576614035464),(858,72845344589573134576918664),(869,3416421),(874,108504929485408270180204552),(878,14647106643980540108804),(890,279807698323500495343442067494),(891,3481969),(910,139651399532613),(920,9408920425622596403230),(930,11806353090426586865681),(940,548888),(984,99135754568056224505733137),(999,3579060194257251205151),(1005,11437373169657520111635),(1111,3383639),(1112,3383607),(1115,3416445),(1145,3416405),(1165,3911115110478942584878),(1182,131954817966121),(1194,27112849454),(1207,11806168438992969998368),(1217,9408740281634817228830),(1220,1148518522240098457),(1229,3416132),(1243,131953610039350),(1257,22817841225),(1278,53332622442516),(1280,26575978542),(1343,108202698242202934377373737),(1351,84627500849882925092773910),(1358,2292184664666116057853477416984617),(1364,27985223757),(1365,14021128834667986427981),(1414,436899197472735254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1ea400fc0290249 0x184433876b0192 0x2d400c804310b2 0xc200cc0010af2) (w 0x405a80ad01f6 0x3e42e581008047 0x9e006800110b6 0x3941cd81b70159)) (q (w 0x52405a84ab000a 0x1e0c3c2802b89da 0x148c01380230006 0x21a200cc0010032) (w 0x1ae436b845f0242 0x400e805f1336 0x221c1ad871d1092 0x3400c887f0006))) (q (q (w 0xc443887f012a 0x219a013c00d0032 0x1ae436b845f0242 0x2114197805f1336) (w 0x740018011110a 0x9c05a80430032 0x1e0a008c00d0002 0xf5423286b90066)) (q (w 0x6401380230022 0x21d4000c001003a 0x8c3c04011801a 0x31a000c0010022) (w 0x67c07181090d6a 0x4167896e8023 0x1fc06280048033 0x6448d40238116)))) (q (q (q (w 0x184433086c309b2 0x1a0458681670c1e 0x1e4088842b151e 0x40cb817105aa) (w 0x12e42598092804f 0x2aac1ee402d8002 0x13b401680130a66 0x128455486d68027)) (q (w 0x2c3401b850b1236 0x1aa018c00d0002 0x1bbc01886dd066a 0x66400c863d1402) (w 0xe4c07540198002 0x23cc36587db07fe 0x6432c865b1162 0x423481d501de))) (q (q (w 0x93436a82468033 0x1cc13a87450456 0xc6006800105aa 0x1f6c107854514fd) (w 0x2804324862b0dae 0x13fc23981b9029a 0x11a40ea86f50a02 0x9dc000802d09da)) (q (w 0x2aa40b540338002 0x2a400a860905d6 0x3408580730312 0x111c00940158002) (w 0x22bc36588b70dee 0x4e32c865b0cbe 0x1824010844b0299 0x28c091825112aa))))) (q (q (q (q (w 0x7415680150026 0x4e000810b04ee 0x1db43d580cb0f15 0x12bc42480cf0442) (w 0x221c43f80db10b6 0x400688690006 0xc42f08104802b 0x7425780b500e6)) (q (w 0xa12010c00105aa 0xa407d814300ba 0x3405a819f015a 0x343c540298002) (w 0x1eac01087490052 0x2fc207876d0192 0x216c26780151052 0x221c434887501b6))) (q (q (w 0x4001888d10fe 0x3a443b4015801a 0x21e4435876310be 0x5c2010c0010006) (w 0x58a014c001019e 0xc600a80b5099e 0x51407f809f0f05 0x1e8403b84b50e82)) (q (w 0xb3c05a88510ec6 0xd6000811d0442 0x3e011800f0021 0x1df419680190e76) (w 0x36c3ae88550f36 0x6c1108035095e 0x5429180b5023a 0xab433a82cf0062)))) (q (q (q (w 0xa429d40118002 0x4b401084af0cda 0xab433a80310022 0x1b400740118002) (w 0x19ec3d887430f0a 0x88434c87650f46 0xcbc25d89d3004e 0x21b40b0885310ee)) (q (w 0xc15686750022 0x40188015016a 0x5244c4833a801f 0x27f2008c81f10a2) (w 0x7400cc43d0172 0x4406d88191306 0x47400d858f0822 0x542e48575016a))) (q (q (w 0x46000800f0062 0x206c011c0db1031 0x4b4208810f103e 0xc400a85c90022) (w 0x1e8a008c001001e 0x266c4c486b90c06 0x524087832f0822 0x584410885310ee)) (q (w 0xc4007801110da 0x3e00180150b92 0x1f3c3d080bd0f05 0x217c0108277081e) (w 0xb3c007887d10d6 0x4600082ad0cea 0xb3c3d487a50065 0x5600082ad0cea)))))) (q (q (q (q (q (w 0x19d416780330f11 0x2222010c001055a 0x5405e8021005e 0x24003840f0442) (w 0x56008800f016a 0x4743b587670065 0xab433a82cf0052 0x21ca010c001095e)) (q (w 0x84437885d0066 0x19d4167800f002a 0x560008011055a 0x12a010c40f00b5) (w 0x65c040800b061e 0x1d0c0cf80210eca 0x13b43d186050f0a 0x2214110802d04ee))) (q (q (w 0x54436816702c2 0xab416786750022 0x41ad800f0006 0x262400c87a08017) (w 0x207c43f8149003a 0x460068009016a 0x3540028149104d 0x180c4fe86b901ca)) (q (w 0x2405a8191087a 0xac39840058022 0x5600687950f56 0x209c4db86050e6d) (w 0x15e406081408033 0x5401081a10032 0x103c00884af000a 0x2c0078009000e)))) (q (q (q (w 0x7c3d040158002 0x21ac42f87630192 0x54005881f10fe 0x55c0004019801a) (w 0x1dac0158756803b 0x1e5401587a88043 0x246c1aa8a9c804f 0x9dc02080e10796)) (q (w 0x208c41389b70226 0x423484af0cea 0x7c4484029801a 0x32401380290056) (w 0x34048801d0042 0x860248124803f 0x4c07e879f0f02 0x217440e887305aa))) (q (q (w 0x21d443788330036 0x3c00a8019003e 0x34000800b06b6 0x30400287a28027) (w 0x22140168821110e 0x1e12002c00d0006 0x9407e87a30042 0x221c44280050eca)) (q (w 0x20ec43681671042 0x3c001800b0026 0x19a002c00d0002 0xb3c428887d04ee) (w 0x449e81d5002e 0x36c01988588017 0xb3c0ea80170016 0x2062005c001127a))))) (q (q (w 0x4406d88590056 0x2400387590016 0x4002800f025a 0x2c011881e800f) (w 0x260008675003a 0x6c42e853b1039 0x1c20880bf0012 0xc00780050296)) (w 0x47c44240018002 0x3c002800110ee 0x6 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h32 h41 h42 h44 h46 h59 h62 h64 h92 h96 h107 h112 h114 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4037 u26 26),(R u1 Z3 1),(R u1 Z3 1)⟩,Z996,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3412⟩,⟨⟨Z173,Z4148,Z173,Z173⟩,Z1220,Z2598,Z3663⟩,⟨Z513,Z1598,Z2813,Z3835⟩,⟨Z774,(R u101 Z1889 101),(R u124 Z3083 124),(R (R Z3952 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R u101 Z2313 101),Z3496⟩,⟨Z287,(R (R Z1335 u92 92) u94 94),Z2643,Z3718⟩,⟨Z544,(R u101 (R u65 Z1692 65) 101),Z2856,Z3883⟩,⟨Z808,(R Z1931 u46 46),(R u121 Z3144 121),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4093,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),Z2391,Z3557⟩,⟨Z387,Z1384,(R Z2673 u60 60),Z3763⟩,⟨Z595,Z1771,Z2906,(R Z3910 u114 114)⟩,⟨Z921,(R u101 Z1997 101),Z3260,Z3994⟩⟩,⟨⟨⟨Z146,(R Z4126 u107 107),Z146,Z146⟩,(R u85 Z1167 85),(R (R Z2459 u46 46) u64 64),Z3618⟩,⟨(R u65 Z450 65),(R Z1496 u94 94),(R u37 (R u21 Z2720 21) 37),Z3794⟩,⟨(R Z669 u69 69),(R Z1839 u44 44),(R u121 Z2936 121),(R Z3931 u112 112)⟩,⟨Z967,Z2043,Z3333,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4042 u26 26) u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1011,(R (R Z2192 u41 41) u44 44),Z3433⟩,⟨⟨Z177,Z4154,Z177,Z177⟩,(R Z1229 u96 96),Z2606,Z3670⟩,⟨Z518,(R u32 (R u30 Z1607 30) 32),Z2829,Z3866⟩,⟨Z782,(R u101 Z1894 101),(R u124 Z3095 124),(R Z3957 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1052 21),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3508⟩,⟨(R Z322 u5 5),(R Z1339 u94 94),Z2647,Z3724⟩,⟨(R Z560 u107 107),Z1712,Z2878,Z3895⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z3977⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4101,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),Z2399,Z3574⟩,⟨Z400,(R Z1391 u92 92),(R u124 Z2681 124),Z3775⟩,⟨Z606,Z1785,Z2910,Z3917⟩,⟨(R Z934 u114 114),Z2016,(R u124 Z3295 124),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4132 u107 107),Z152,Z152⟩,Z1180,(R u57 Z2490 57),Z3635⟩,⟨(R u42 Z474 42),(R u32 Z1560 32),(R u101 (R u85 Z2746 85) 101),Z3817⟩,⟨(R Z718 u94 94),Z1849,(R u121 Z2941 121),Z3935⟩,⟨Z971,Z2050,Z3339,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4046 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1015,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3439⟩,⟨⟨Z182,Z4164,Z182,Z182⟩,(R u57 Z1251 57),(R Z2618 u59 59),Z3696⟩,⟨Z522,(R u32 (R u30 Z1617 30) 32),Z2838,Z3875⟩,⟨(R u32 Z787 32),(R u101 Z1901 101),(R u124 (R Z3102 u92 92) 124),Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),Z2382,Z3514⟩,⟨Z334,Z1353,Z2653,Z3752⟩,⟨Z567,(R u42 Z1727 42),(R Z2884 u64 64),Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),(R (R Z3234 u59 59) u64 64),(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1143 21),Z2408,Z3579⟩,⟨Z405,(R u32 Z1400 32),(R u124 Z2691 124),Z3782⟩,⟨(R Z615 u92 92),Z1797,(R u57 Z2927 57),Z3921⟩,⟨Z943,Z2025,Z3321,Z4004⟩⟩,⟨⟨⟨Z157,(R Z4136 u112 112),Z157,Z157⟩,(R u32 Z1190 32),Z2560,Z3649⟩,⟨Z491,Z1571,(R u62 Z2767 62),Z3826⟩,⟨Z764,Z1866,(R u121 Z2945 121),(R Z3941 u14 14)⟩,⟨Z983,(R Z2059 u112 112),Z3351,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u101 Z2304 101),Z3473⟩,⟨Z186,(R u121 Z1271 121),Z2636,Z3712⟩,⟨Z538,Z1659,Z2849,Z3879⟩,⟨(R u32 Z797 32),(R u37 Z1908 37),(R u62 (R u57 Z3106 57) 62),Z3968⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4088 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2387,Z3522⟩,⟨Z372,(R Z1365 u59 59),Z2660,Z3759⟩,⟨(R Z588 u44 44),Z1751,Z2894,Z3905⟩,⟨Z899,(R u101 Z1987 101),Z3242,Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R (R Z2430 u107 107) u112 112),Z3614⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),Z2700,Z3787⟩,⟨(R (R (R Z642 u5 5) u14 14) u29 29),(R Z1817 u107 107),(R u121 Z2932 121),Z3926⟩,⟨Z953,Z2030,Z3326,Z4008⟩⟩,⟨⟨⟨Z161,(R Z4142 u114 114),Z161,Z161⟩,(R u32 Z1202 32),(R Z2566 u58 58),Z3654⟩,⟨Z502,Z1592,(R (R Z2804 u114 114) u126 126),Z3830⟩,⟨Z770,Z1870,(R u124 (R u121 Z3029 121) 124),(R Z3945 u14 14)⟩,⟨Z989,(R u121 Z2109 121),Z3388,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1000,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3415⟩,⟨⟨Z174,Z4149,Z174,Z174⟩,Z1221,Z2600,Z3665⟩,⟨Z515,Z1599,Z2814,Z3840⟩,⟨Z775,(R u101 Z1890 101),(R u124 Z3084 124),(R (R Z3953 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4059,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u101 Z2317 101),Z3501⟩,⟨Z288,(R (R Z1336 u92 92) u94 94),Z2644,Z3719⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),Z2859,Z3884⟩,⟨Z814,(R u101 Z1932 101),(R u121 Z3150 121),Z3974⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4094,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),Z2392,Z3559⟩,⟨Z388,(R Z1388 u92 92),(R u124 Z2678 124),Z3764⟩,⟨Z598,Z1773,Z2907,Z3911⟩,⟨Z923,(R u101 Z2000 101),Z3261,(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z149,(R Z4127 u107 107),Z149,Z149⟩,(R u85 Z1168 85),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨Z455,Z1553,(R u101 (R u85 Z2736 85) 101),Z3795⟩,⟨(R Z670 u69 69),(R Z1842 u44 44),(R u121 Z2937 121),(R Z3932 u114 114)⟩,⟨Z968,Z2044,Z3334,(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4043 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1012,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3434⟩,⟨⟨Z178,Z4155,Z178,Z178⟩,(R Z1230 u96 96),Z2613,Z3675⟩,⟨Z519,(R u32 (R u30 Z1608 30) 32),Z2830,Z3868⟩,⟨(R u32 Z783 32),(R u101 Z1895 101),(R u124 Z3099 124),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z61,Z4079,Z61,Z61⟩,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R (R (R Z2378 u106 106) u112 112) u126 126),Z3509⟩,⟨(R Z326 u5 5),(R (R Z1340 u92 92) u94 94),Z2648,Z3733⟩,⟨(R Z562 u107 107),(R u42 Z1723 42),(R Z2880 u64 64),(R Z3896 u14 14)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),Z3211,Z3980⟩⟩,⟨⟨⟨Z113,Z4102,Z113,Z113⟩,(R u21 Z1133 21),Z2400,Z3575⟩,⟨Z401,(R Z1392 u92 92),(R u124 Z2682 124),Z3776⟩,⟨(R Z612 u92 92),Z1787,Z2911,(R Z3918 u14 14)⟩,⟨Z936,Z2019,(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z153,(R (R Z4133 u112 112) u114 114),Z153,Z153⟩,Z1182,Z2511,Z3641⟩,⟨(R (R Z480 u14 14) u26 26),(R u32 Z1561 32),Z2753,Z3820⟩,⟨(R Z720 u94 94),Z1853,(R u121 Z2942 121),Z3936⟩,⟨Z972,Z2053,Z3340,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,Z2276,Z3445⟩,⟨Z183,(R (R Z1256 u26 26) u29 29),(R Z2619 u59 59),Z3707⟩,⟨Z528,(R u32 (R u30 Z1618 30) 32),Z2839,Z3876⟩,⟨(R u32 Z794 32),(R u101 (R Z1904 u69 69) 101),(R u124 (R Z3103 u92 92) 124),(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4085 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z2383,Z3515⟩,⟨Z335,Z1358,Z2654,Z3756⟩,⟨Z576,(R u42 Z1729 42),(R Z2885 u64 64),Z3900⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64),(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),Z2424,Z3610⟩,⟨(R u1 Z408 1),Z1402,Z2692,Z3783⟩,⟨(R Z616 u92 92),Z1801,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3922⟩,⟨Z944,Z2026,Z3322,Z4005⟩⟩,⟨⟨⟨Z158,(R Z4137 u112 112),Z158,Z158⟩,(R u32 Z1191 32),(R Z2562 u58 58),Z3651⟩,⟨Z496,Z1572,(R u62 Z2770 62),Z3827⟩,⟨Z765,Z1867,(R u124 (R u121 Z2976 121) 124),(R Z3942 u14 14)⟩,⟨Z984,(R Z2061 u112 112),Z3352,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4055 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u101 Z2307 101),Z3488⟩,⟨Z187,(R u121 Z1274 121),Z2639,Z3713⟩,⟨Z539,(R u37 (R u1 Z1666 1) 37),Z2850,Z3880⟩,⟨(R Z799 u14 14),(R u37 Z1909 37),(R u62 (R u57 Z3111 57) 62),Z3969⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,(R u85 Z1103 85),Z2388,Z3524⟩,⟨Z377,(R Z1366 u59 59),Z2663,Z3760⟩,⟨(R Z589 u44 44),(R (R Z1763 u106 106) u114 114),Z2902,Z3906⟩,⟨(R (R Z904 u22 22) u26 26),(R u101 Z1988 101),Z3246,Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2444,Z3615⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨Z645,Z1818,(R u121 Z2933 121),Z3927⟩,⟨Z954,Z2031,Z3327,Z4009⟩⟩,⟨⟨⟨Z163,(R Z4143 u114 114),Z163,Z163⟩,Z1214,(R Z2567 u58 58),Z3656⟩,⟨(R Z507 u106 106),Z1595,Z2806,Z3831⟩,⟨Z771,(R u37 Z1875 37),(R u121 Z3036 121),(R Z3948 u14 14)⟩,⟨Z990,(R (R Z2112 u106 106) u107 107),Z3390,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4040 u26 26) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1008,Z2188,Z3427⟩,⟨⟨Z175,Z4150,Z175,Z175⟩,Z1224,Z2601,Z3666⟩,⟨Z516,(R Z1601 u96 96),Z2823,Z3854⟩,⟨Z776,(R u101 Z1891 101),(R u124 Z3089 124),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u101 Z2320 101),Z3505⟩,⟨Z290,(R (R Z1337 u92 92) u94 94),Z2645,Z3721⟩,⟨Z550,(R u101 (R u65 Z1703 65) 101),Z2862,Z3885⟩,⟨Z830,(R u101 Z1933 101),(R Z3155 u126 126),Z3975⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2394,Z3560⟩,⟨Z392,(R Z1389 u92 92),Z2679,Z3769⟩,⟨Z600,Z1774,Z2908,Z3913⟩,⟨Z926,Z2009,Z3262,(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z150,(R Z4128 u107 107),Z150,Z150⟩,(R u85 Z1170 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3620⟩,⟨Z459,(R u32 Z1558 32),(R u101 (R u85 Z2742 85) 101),Z3800⟩,⟨Z701,(R Z1843 u44 44),(R u121 Z2938 121),Z3933⟩,⟨Z969,Z2047,Z3335,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3436⟩,⟨⟨Z180,Z4160,Z180,Z180⟩,(R Z1232 u96 96),(R Z2615 u59 59),Z3689⟩,⟨Z520,(R u32 (R u30 Z1609 30) 32),Z2832,Z3873⟩,⟨Z784,(R u101 Z1896 101),(R u124 (R Z3100 u92 92) 124),Z3961⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R (R Z2379 u112 112) u126 126),Z3510⟩,⟨Z331,Z1341,Z2650,Z3735⟩,⟨Z565,Z1724,(R Z2881 u64 64),Z3897⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),(R (R Z3232 u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),Z2401,Z3577⟩,⟨Z403,Z1393,Z2683,Z3778⟩,⟨Z613,Z1788,(R u57 Z2923 57),Z3919⟩,⟨Z941,Z2020,Z3317,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z155,(R Z4134 u112 112),Z155,Z155⟩,(R u32 Z1187 32),(R Z2537 u114 114),Z3644⟩,⟨Z486,(R u32 Z1562 32),(R u62 Z2764 62),Z3823⟩,⟨(R Z723 u94 94),Z1862,(R u121 Z2943 121),Z3939⟩,⟨Z980,Z2056,Z3341,(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u37 Z2290 37),Z3446⟩,⟨Z184,(R u121 Z1265 121),Z2630,Z3708⟩,⟨Z531,(R u32 Z1623 32),Z2840,Z3877⟩,⟨Z795,Z1905,(R u124 (R Z3104 u92 92) 124),Z3965⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),Z2385,Z3517⟩,⟨(R Z349 u69 69),(R Z1363 u59 59),Z2657,Z3757⟩,⟨Z577,(R u42 Z1732 42),Z2891,(R Z3901 u26 26)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),Z3239,Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1154,Z2428,Z3612⟩,⟨(R u1 Z411 1),(R u32 Z1411 32),(R u124 Z2693 124),Z3784⟩,⟨(R Z617 u92 92),(R Z1812 u107 107),(R u121 Z2930 121),(R Z3923 u26 26)⟩,⟨Z945,Z2028,Z3323,Z4006⟩⟩,⟨⟨⟨Z159,(R Z4140 u112 112),Z159,Z159⟩,(R u32 Z1199 32),(R Z2563 u58 58),Z3652⟩,⟨Z497,(R Z1579 u29 29),(R Z2776 u22 22),Z3828⟩,⟨Z767,Z1868,(R u124 (R u121 Z3026 121) 124),(R Z3943 u14 14)⟩,⟨Z985,(R Z2062 u112 112),Z3359,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4056 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u101 Z2310 101),Z3491⟩,⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R u121 Z1277 121),Z2641,Z3715⟩,⟨Z541,(R u37 (R u1 Z1672 1) 37),Z2852,Z3881⟩,⟨Z804,(R u37 Z1911 37),(R u57 Z3117 57),(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,(R u85 Z1106 85),Z2389,Z3525⟩,⟨Z379,(R Z1367 u59 59),Z2666,Z3761⟩,⟨(R Z590 u44 44),Z1765,Z2903,(R Z3908 u107 107)⟩,⟨(R (R Z908 u22 22) u26 26),(R u101 Z1995 101),Z3258,Z3991⟩⟩,⟨⟨⟨Z139,(R (R Z4124 u107 107) u112 112),Z139,Z139⟩,(R u85 Z1159 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3616⟩,⟨(R u65 Z443 65),(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨Z647,Z1824,(R u121 Z2934 121),Z3928⟩,⟨Z956,Z2033,Z3328,Z4010⟩⟩,⟨⟨⟨Z164,(R Z4144 u114 114),Z164,Z164⟩,Z1215,Z2594,Z3658⟩,⟨(R Z509 u106 106),Z1596,Z2811,Z3832⟩,⟨Z772,(R u37 Z1879 37),(R u121 Z3038 121),(R Z3949 u14 14)⟩,⟨Z991,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3399,(R Z4034 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4041 u26 26) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1010,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3432⟩,⟨⟨Z176,Z4153,Z176,Z176⟩,Z1227,Z2604,Z3668⟩,⟨Z517,(R Z1603 u96 96),Z2824,Z3861⟩,⟨Z777,(R u101 Z1892 101),(R u124 Z3090 124),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u92 92),Z2325,Z3506⟩,⟨(R Z298 u69 69),(R Z1338 u92 92),Z2646,Z3722⟩,⟨Z555,(R u101 (R u65 Z1704 65) 101),Z2869,Z3886⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R u62 (R u30 Z3167 30) 62),Z3976⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z2395,Z3572⟩,⟨Z395,(R Z1390 u92 92),Z2680,Z3774⟩,⟨Z604,Z1782,Z2909,Z3914⟩,⟨(R Z932 u114 114),Z2011,Z3263,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z151,(R Z4129 u107 107),Z151,Z151⟩,(R u85 Z1171 85),Z2488,Z3632⟩,⟨(R u42 Z463 42),(R u32 Z1559 32),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨Z715,(R Z1844 u44 44),(R u121 Z2939 121),Z3934⟩,⟨Z970,Z2049,Z3337,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4045 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1014,(R u124 Z2269 124),Z3437⟩,⟨⟨Z181,Z4161,Z181,Z181⟩,Z1235,(R Z2616 u59 59),Z3690⟩,⟨Z521,(R u32 Z1612 32),Z2837,Z3874⟩,⟨(R u32 Z785 32),(R u101 Z1898 101),(R u124 (R Z3101 u92 92) 124),Z3962⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4083 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R (R (R Z2381 u106 106) u112 112) u126 126),Z3512⟩,⟨Z333,Z1349,Z2651,Z3737⟩,⟨Z566,(R u42 Z1726 42),(R Z2883 u64 64),Z3898⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),(R (R Z3233 u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4105 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),Z2406,Z3578⟩,⟨Z404,(R u32 Z1399 32),(R u124 Z2690 124),Z3780⟩,⟨(R Z614 u92 92),Z1791,(R u57 Z2925 57),Z3920⟩,⟨Z942,Z2022,Z3318,Z4003⟩⟩,⟨⟨⟨Z156,(R Z4135 u112 112),Z156,Z156⟩,Z1189,Z2553,Z3645⟩,⟨Z488,(R u32 Z1563 32),Z2765,Z3825⟩,⟨Z724,Z1865,(R u121 Z2944 121),(R Z3940 u14 14)⟩,⟨Z982,(R Z2058 u112 112),Z3342,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R (R Z2299 u41 41) u46 46),Z3447⟩,⟨Z185,(R u121 Z1268 121),Z2632,Z3710⟩,⟨Z532,(R (R u32 Z1631 32) u64 64),Z2841,Z3878⟩,⟨(R u32 Z796 32),(R u37 Z1906 37),Z3105,Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4087 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),Z2386,Z3521⟩,⟨Z353,(R Z1364 u59 59),Z2659,Z3758⟩,⟨Z586,Z1735,Z2893,Z3902⟩,⟨Z883,(R u101 Z1986 101),Z3241,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R (R Z2429 u107 107) u112 112),Z3613⟩,⟨(R Z429 u41 41),(R u85 Z1484 85),(R Z2696 u114 114),Z3786⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),(R Z1813 u107 107),(R u121 Z2931 121),Z3924⟩,⟨Z946,Z2029,Z3325,Z4007⟩⟩,⟨⟨⟨Z160,(R Z4141 u114 114),Z160,Z160⟩,(R u32 Z1200 32),(R Z2565 u58 58),Z3653⟩,⟨Z499,Z1591,Z2795,Z3829⟩,⟨Z769,Z1869,(R u124 (R u121 Z3027 121) 124),(R (R Z3944 u14 14) u26 26)⟩,⟨Z988,(R Z2063 u112 112),Z3378,Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4057 u114 114),Z35,Z35⟩,(R Z1036 u92 92),(R u101 Z2311 101),Z3495⟩,⟨Z284,(R u121 Z1280 121),Z2642,Z3716⟩,⟨Z543,(R u37 (R u1 Z1678 1) 37),Z2855,Z3882⟩,⟨Z805,(R u37 Z1912 37),(R u121 Z3143 121),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4092,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2390,Z3543⟩,⟨Z383,Z1381,(R Z2672 u60 60),Z3762⟩,⟨(R Z591 u44 44),Z1770,Z2905,(R Z3909 u112 112)⟩,⟨Z920,(R u101 Z1996 101),Z3259,Z3993⟩⟩,⟨⟨⟨Z141,(R (R Z4125 u107 107) u114 114),Z141,Z141⟩,(R u85 Z1166 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3617⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),(R u37 (R u21 Z2719 21) 37),Z3792⟩,⟨Z648,Z1825,(R u121 Z2935 121),(R Z3930 u107 107)⟩,⟨Z959,Z2034,Z3331,Z4015⟩⟩,⟨⟨⟨Z172,(R Z4147 u114 114),Z172,Z172⟩,Z1218,Z2597,Z3661⟩,⟨Z512,Z1597,Z2812,Z3833⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121),(R (R Z3951 u14 14) u107 107)⟩,⟨Z992,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3410,(R Z4036 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
