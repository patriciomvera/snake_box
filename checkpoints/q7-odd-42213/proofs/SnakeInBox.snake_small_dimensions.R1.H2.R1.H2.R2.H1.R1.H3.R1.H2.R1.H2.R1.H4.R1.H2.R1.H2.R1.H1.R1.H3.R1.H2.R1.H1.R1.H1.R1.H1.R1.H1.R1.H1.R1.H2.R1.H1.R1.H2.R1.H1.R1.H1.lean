import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 88255274414894044026257412) (lf 6778560517) (lf 2056439)) (node (node (lf 84122371432581) (lf 12885426211) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 6241755205) (lf 9445881518900173848766)) (node (node (lf 86321931657349) (lf 15772221512) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 761947) (lf 3260711)) (node (lf 121506840682645) (lf 139100905971869) (lf 66527500509225) (lf 3375445))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (lf 10847144907794593103878) (lf 127007486189767) (lf 2023655)) (node (node (lf 17043571204103) (lf 109962437656616) (lf 17043571204103) (lf 17043571204103)) (lf 3288719375) (lf 5302181903) (lf 3162371)) (node (node (lf 87421443301511) (lf 16913317990) (lf 87421443301511) (lf 87421443301511)) (lf 103366241058964) (lf 139652943691934) (lf 3244337)) (node (lf 88521357615255) (lf 140200686117051) (lf 1639370194860736556) (lf 3408225))) (node (node (node (lf 4764803079) (lf 86871887822876) (lf 4764803079) (lf 4764803079)) (lf 10920688686960707141640) (lf 12101424440460528091144) (lf 17114833147)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 132505178595529) (lf 3293449)) (node (lf 119307280507029) (lf 4228341811) (lf 13134550210374361710628) (lf 3326271)) (node (lf 2214830097) (lf 35738356260897) (lf 13503516619794991923246) (lf 3506535))) (node (node (node (lf 40133852209159) (lf 10603487262) (lf 40133852209159) (lf 40133852209159)) (lf 483375) (lf 972891882211803272) (lf 1153060609606779068)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 2801686) (lf 3490073)) (node (lf 10404224882845128286226) (lf 11658630518499585654812) (lf 127008828350631) (lf 3293511)) (node (lf 864779649745649808) (lf 9445602264933595480224) (lf 132507192107185) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 125907840311429) (lf 2056419)) (node (node (lf 110512261111941) (lf 15301640227) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 14832771277) (lf 141304359002305)) (node (node (lf 702645114753925252) (lf 139651399532616) (lf 702645114753925252) (lf 702645114753925252)) (lf 1482805) (lf 761885) (lf 3408169)) (node (lf 8117288054694580748428) (lf 9298023808194401632412) (lf 13282196222757233557544) (lf 3490133))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 11342766215) (lf 1035937878814244998) (lf 3080313)) (node (node (lf 96217938927759) (lf 15771959336) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 14966972615) (lf 3252619)) (node (node (lf 10671546503) (lf 16643981419) (lf 10671546503) (lf 10671546503)) (lf 16577454231) (lf 23622975520) (lf 3391797)) (node (lf 8191210140627843072142) (lf 106115691307167) (lf 139104396091597) (lf 3539297))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331913224) (lf 114912455614661) (lf 17114816699)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 132505178546321) (lf 3326223)) (node (lf 88520954912905) (lf 12685107379) (lf 129757741858980) (lf 3440961)) (node (lf 4362346521) (lf 1441187619047702560) (lf 132507192058031) (lf 3342697))) (node (node (node (lf 40133852209157) (lf 13087522846) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609442) (lf 1679555) (lf 69827243663423)) (node (node (lf 1946361877) (lf 1925315) (lf 1946361877) (lf 1946361877)) (lf 132504104607913) (lf 14564262040) (lf 3244315)) (node (lf 102815008792731) (lf 139101174472891) (lf 1108012517094375590) (lf 3457353)) (node (lf 417827) (lf 581699) (lf 141303419347121) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 109960827043856) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 1630279) (lf 1859763)) (node (node (lf 110512261243017) (lf 1966115) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 13758931085) (lf 141304224751857)) (node (node (lf 1677910035) (lf 16107995236) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125460) (lf 139103053652125) (lf 3522857)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 876643) (lf 3424599))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 15503581351) (lf 57729259987013) (lf 17181909238)) (node (node (lf 44531361898505) (lf 139649252048936) (lf 44531361898505) (lf 44531361898505)) (lf 12819243183) (lf 16040714383) (lf 3326211)) (node (node (lf 13745439023113) (lf 17046683755) (lf 13745439023113) (lf 13745439023113)) (lf 135252682358934) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 2214846493) (lf 17114325179) (lf 139104127590573) (lf 3375461))) (node (node (node (lf 10134610055) (lf 125354795368476) (lf 10134610055) (lf 10134610055)) (lf 792726454291169416) (lf 114912455598217) (lf 141304224768189)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 6241689621) (lf 3227927)) (node (lf 720660063086346376) (lf 16845889723) (lf 1892455) (lf 3178821)) (node (lf 106113677910173) (lf 106115691421873) (lf 140203773452495) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 10604077086) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 1794255) (lf 210015244632126)) (node (node (lf 29139004465157) (lf 16644595832) (lf 29139004465157) (lf 29139004465157)) (lf 8855301943827497320616) (lf 6241869851) (lf 3359007)) (node (lf 120409073885339) (lf 106115557138605) (lf 57731273498697) (lf 3244363)) (node (lf 55528357437477) (lf 1728707) (lf 1085498367919390896) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 16107307024) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 56629748359175) (lf 16712130791)) (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 5436465223) (lf 1157564759124410608)) (node (node (lf 2080563207) (lf 15435915366) (lf 2080563207) (lf 2080563207)) (lf 103366241173668) (lf 140202699514015) (lf 3260715)) (node (lf 10551681742394114621454) (lf 11732417495893935505438) (lf 1925347) (lf 3359067))) (node (node (node (lf 13221798021) (lf 16107372568) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 57729796874309) (lf 2056315)) (node (node (lf 114910844690577) (lf 109963242962996) (lf 114910844690577) (lf 114910844690577)) (lf 16040452263) (lf 5436465169) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 17047617662) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 55531981545509) (lf 3326269)) (node (lf 2214846481) (lf 140200551768223) (lf 1957999) (lf 3539301))) (node (node (node (lf 13356032135) (lf 16107405340) (lf 13356032135) (lf 13356032135)) (lf 96768366002312) (lf 7969930299079227113608) (lf 141304224522429)) (node (node (lf 14161240211) (lf 16107700288) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 22817570836) (lf 3375385)) (node (lf 972865490711134344) (lf 35738222026805) (lf 13208364209916567371846) (lf 3342661)) (node (lf 88521223381137) (lf 141300197728417) (lf 9372026984762365821102) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 16912728094) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 1053962173398220994) (lf 9445881521099734106334)) (node (node (lf 83417800140907063963435012) (lf 17047249022) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 14967070875) (lf 3326245)) (node (lf 51129237069845) (lf 139101174472877) (lf 57731273269289) (lf 3178833)) (node (lf 55528894341157) (lf 6778593349) (lf 1007715) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 97926681079912863791333380) (lf 2023651)) (node (node (lf 92918464454789) (lf 548899) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 7315497029) (lf 9408965512754617893054)) (node (node (lf 99516339658901) (lf 16107765832) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 6241869853) (lf 3309863)) (node (lf 121508719763613) (lf 139100905906333) (lf 13282196222757368004680) (lf 3391829))) (node (node (node (lf 4630814725) (lf 86871619387416) (lf 4630814725) (lf 4630814725)) (lf 11745435815) (lf 127007083520135) (lf 2039929)) (node (node (lf 25840603766799) (lf 125355600674856) (lf 25840603766799) (lf 25840603766799)) (lf 7449485359) (lf 7449731087) (lf 3187075)) (node (node (lf 10671562903) (lf 139653412798566) (lf 10671562903) (lf 10671562903)) (lf 12819259559) (lf 23623073872) (lf 3277107)) (node (lf 7010483411371519295630) (lf 12953575599) (lf 139104396091621) (lf 3440993))) (node (node (node (lf 1543626759) (lf 10469269532) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331929636) (lf 12101532526851584983048) (lf 16980599003)) (node (node (lf 7674638256168252850312) (lf 16107601972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 114912858284177) (lf 3326217)) (node (lf 88520954929289) (lf 8254906427) (lf 13134568226422339960868) (lf 3350935)) (node (lf 4362346525) (lf 35738356162593) (lf 13503584176538449985582) (lf 3178857))) (node (node (node (lf 40134925950983) (lf 92369580261406) (lf 40134925950983) (lf 40134925950983)) (lf 876591) (lf 745551) (lf 1139548160517701820)) (node (node (lf 1946329107) (lf 15302418532) (lf 1946329107) (lf 1946329107)) (lf 132504104607917) (lf 22951804950) (lf 3522841)) (node (lf 10404369013426501156891) (lf 11658617006051033448476) (lf 131407143297191) (lf 3342663)) (node (lf 864779649745617040) (lf 1153027620231053472) (lf 141303419363505) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 1026932878649893058) (lf 2056403)) (node (node (lf 92919001391241) (lf 15435874339) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 15906513101) (lf 141304358969585)) (node (node (lf 810731505810817156) (lf 126459138850916) (lf 810731505810817156) (lf 810731505810817156)) (lf 33538661834789) (lf 6241755165) (lf 3424553)) (node (lf 8117414157133615939732) (lf 1564735) (lf 1925227) (lf 3539285))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 15503532199) (lf 1035941177349128326) (lf 25233924200)) (node (node (lf 113810124972175) (lf 16107503656) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 16040714439) (lf 3260675)) (node (node (lf 711652314142883974) (lf 16644923512) (lf 711652314142883974) (lf 711652314142883974)) (lf 16577257623) (lf 193520221159456) (lf 3473717)) (node (lf 1318945) (lf 140200686117039) (lf 139104396091565) (lf 3162467))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 97318121824421) (lf 119311039013063) (lf 9372081034554964132026)) (node (node (lf 3422740499) (lf 12885450816) (lf 3422740499) (lf 3422740499)) (lf 26941055115281) (lf 941365585509941392) (lf 3522835)) (node (lf 119307817394325) (lf 12685107355) (lf 125909249589412) (lf 3506497)) (node (lf 4362346513) (lf 11806208975238779502624) (lf 140203907735759) (lf 3178861))) (node (node (node (lf 40134925950981) (lf 109961766567966) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 1794253) (lf 210015244730478)) (node (node (lf 29138736029701) (lf 1966147) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 16644776088) (lf 3277083)) (node (lf 120407194837147) (lf 103916399665309) (lf 1108016365720617126) (lf 3490121)) (node (lf 811043) (lf 811075) (lf 141303419117745) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 810742502202318980) (lf 5302198343) (lf 1728691)) (node (node (lf 9887797121271134814221) (lf 16643981347) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906218149) (lf 15906611405) (lf 141304224751809)) (node (node (lf 2080579607) (lf 136354743648356) (lf 2080579607) (lf 2080579607)) (lf 1387137825643986964) (lf 138553297944780) (lf 3162411)) (node (lf 1302559) (lf 69823350956063) (lf 1007723) (lf 3473751))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 40136939708425) (lf 140754200477912)) (node (node (lf 44533509398543) (lf 105565196386356) (lf 44533509398543) (lf 44533509398543)) (lf 16040468655) (lf 8781650092566125265038) (lf 3350935)) (node (node (lf 18143619768329) (lf 17047576702) (lf 18143619768329) (lf 18143619768329)) (lf 135251876954262) (lf 15504023779) (lf 3195197)) (node (lf 35736342749209) (lf 12819226783) (lf 139104127393965) (lf 3391845))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 96768366002340) (lf 119310502109321) (lf 139105067180253)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 22817767492) (lf 3277079)) (node (lf 7969714099905612644488) (lf 16845856923) (lf 61029942616135) (lf 3227973)) (node (lf 88521357598865) (lf 106115691323553) (lf 140203773452463) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 15771877406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925295) (lf 1925327) (lf 1720444884832075838)) (node (node (lf 1946329093) (lf 2064451) (lf 1946329093) (lf 1946329093)) (lf 8855234388183685070992) (lf 1558312547454246938) (lf 3522847)) (node (lf 102815008776339) (lf 106115557138589) (lf 57731273498665) (lf 3260747)) (node (lf 29139809902597) (lf 1859779) (lf 9445818464107209818288) (lf 3277179)))) (node (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 6912860231) (lf 2040055)) (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 7449747535) (lf 1157564759124410560)) (node (node (lf 10256524826167014998022) (lf 15772467302) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103366241173652) (lf 139652943790286) (lf 3309867)) (node (lf 10551816850933027127318) (lf 11732696719070832476190) (lf 2056427) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 44535120437257) (lf 8523833435)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 5436448841) (lf 3547567)) (node (node (lf 1261025489527685128) (lf 16913465464) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4094124083) (lf 57731139018789) (lf 3162431)) (node (lf 4362346527) (lf 9371810785588751483038) (lf 69826438291535) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 136349911810076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768365985928) (lf 936859236700815496) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 186923151294484) (lf 3408153)) (node (lf 972865490711117960) (lf 35738221977645) (lf 13208364209916567371814) (lf 3162439)) (node (lf 106113677893785) (lf 869299194305052832) (lf 9372022478413690945710) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 139648580960286) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 5436448837) (lf 9445881521099734106302)) (node (node (lf 86321931657363) (lf 125357748158536) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 14698569883) (lf 3162407)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 66527500738633) (lf 3211601)) (node (lf 55528357404677) (lf 4899512325) (lf 1007667) (lf 3359103))))) (node (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 95119098552453) (lf 125907840344261) (lf 2023635)) (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 7315628109) (lf 141304359002361)) (node (node (lf 99516071190661) (lf 136352864600136) (lf 99516071190661) (lf 99516071190661)) (lf 1532083) (lf 6241869853) (lf 3326247)) (node (lf 121508719730829) (lf 7084401006900703232156) (lf 13282128667113555558440) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 10200834072) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 96218610196615) (lf 127007486173319) (lf 25233924200)) (node (node (lf 9961593105863934074886) (lf 126455112319016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243495) (lf 14027448519) (lf 3195139)) (node (node (lf 10268893319) (lf 1966187) (lf 10268893319) (lf 10268893319)) (lf 12013854871) (lf 193520221159456) (lf 3309875)) (node (lf 8191075032088930599054) (lf 12953575583) (lf 132507057823949) (lf 3490145))) (node (node (node (lf 2617434119) (lf 92369446043676) (lf 2617434119) (lf 2617434119)) (lf 10920940888539839889416) (lf 12101532530700077023240) (lf 16980598971)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 132505178595473) (lf 3293453)) (node (lf 119307817394327) (lf 8254873627) (lf 130307497435301) (lf 3375425)) (node (lf 35736342700049) (lf 35738221944865) (lf 140203907735783) (lf 3211625))) (node (node (node (lf 13745036271621) (lf 98966650126366) (lf 13745036271621) (lf 13745036271621)) (lf 483363) (lf 12175328519692063703106) (lf 1153060608667254972)) (node (node (lf 3556941843) (lf 15436636262) (lf 3556941843) (lf 3556941843)) (lf 132503030833297) (lf 136903761928345) (lf 3162395)) (node (lf 10404369013426366930962) (lf 106115557187765) (lf 1108016365720846534) (lf 3375433)) (node (lf 303139) (lf 1153027620096835744) (lf 132507191877809) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 918844288368394372) (lf 2056371)) (node (node (lf 110511187435657) (lf 876579) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 14832738501) (lf 141304358969537)) (node (node (lf 810733704834072708) (lf 15301697636) (lf 810733704834072708) (lf 810733704834072708)) (lf 29140480991253) (lf 6241755165) (lf 3457321)) (node (lf 8117414157133615939724) (lf 69823350956091) (lf 893035) (lf 3359063))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 1646665) (lf 25233924200)) (node (node (lf 783713206245908614) (lf 136350717116456) (lf 783713206245908614) (lf 783713206245908614)) (lf 7449468943) (lf 13893165199) (lf 3293443)) (node (node (lf 1253401) (lf 2064491) (lf 1253401) (lf 1253401)) (lf 104465551376534) (lf 1859683) (lf 3506485)) (node (lf 18144022470681) (lf 140200686117023) (lf 132507057627309) (lf 3309923))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 119310502125705) (lf 141304224768237)) (node (node (lf 10109040946669330530323) (lf 13087801408) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 35737416605713) (lf 14698569875) (lf 3178773)) (node (lf 119307280490633) (lf 16845873339) (lf 1062975421309026468) (lf 3522881)) (node (lf 88521357631641) (lf 1441187619047604256) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 125354929586206) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 1925325) (lf 1720444884832075838)) (node (node (lf 1677893637) (lf 1966275) (lf 1677893637) (lf 1677893637)) (lf 132504104607889) (lf 1794139) (lf 3326235)) (node (lf 102814874558611) (lf 139100906021045) (lf 9076870067985174806694) (lf 3162443)) (node (lf 1351717) (lf 1614019) (lf 1153054011731837136) (lf 3539321)))) (node (node (node (node (lf 106662426886276) (lf 9664552976) (lf 106662426886276) (lf 106662426886276)) (lf 1026915284316102788) (lf 6912811079) (lf 1126035161941164210)) (node (node (lf 86321394720901) (lf 2064419) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 15906480269) (lf 141304224686273)) (node (node (lf 1677910023) (lf 16913301604) (lf 1677910023) (lf 1677910023)) (lf 1387141674136010772) (lf 121510666272924) (lf 3195179)) (node (lf 34636831121431) (lf 69823216705567) (lf 1941739) (lf 3490135))) (node (node (node (lf 11074183301) (lf 10201423896) (lf 11074183301) (lf 11074183301)) (lf 15503515783) (lf 57729796874311) (lf 16712122584)) (node (node (lf 44533509398537) (lf 12080144436) (lf 44533509398537) (lf 44533509398537)) (lf 12819226791) (lf 1712209) (lf 3375365)) (node (node (lf 10330320810210796666888) (lf 16644964472) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 135252682260630) (lf 1053968771944571074) (lf 3277117)) (node (lf 2214846489) (lf 17114325167) (lf 8855504637150434525356) (lf 3457381))) (node (node (node (lf 11208417415) (lf 10469859356) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 119311039013001) (lf 141304224653533)) (node (node (lf 10403111059) (lf 12885778496) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 186923151294484) (lf 3293463)) (node (lf 972865490711134356) (lf 9224227824150620029082) (lf 57731273252903) (lf 3260741)) (node (lf 106113677910169) (lf 141300197744817) (lf 131407143362735) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 16107421726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925307) (lf 1794243) (lf 141304358985919)) (node (node (lf 3557007381) (lf 2064579) (lf 3557007381) (lf 3557007381)) (lf 8855301943827497320592) (lf 14967087323) (lf 3178789)) (node (lf 981886983952621714) (lf 139101174472885) (lf 66527500755017) (lf 3293515)) (node (lf 55528894308389) (lf 1613893) (lf 1153054011731607728) (lf 3309947)))) (node (node (node (node (lf 1409392645) (lf 16912613392) (lf 1409392645) (lf 1409392645)) (lf 56627600613383) (lf 6912794631) (lf 17114783975)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 5436465167) (lf 1157564759124345024)) (node (node (lf 87421443301523) (lf 16108011622) (lf 87421443301523) (lf 87421443301523)) (lf 99517749035156) (lf 122610177917086) (lf 3326251)) (node (lf 10551816850933027127310) (lf 12953575611) (lf 1941613) (lf 3318163))) (node (node (node (lf 1105927) (lf 16912678936) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 57729259970569) (lf 8523833403)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 5436416017) (lf 3383707)) (node (node (lf 1261025489527668744) (lf 139654620758136) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124059) (lf 13134568226422340206660) (lf 3211583)) (node (lf 35736342732825) (lf 1581121) (lf 69826438291503) (lf 3424615))) (node (node (node (lf 1122313) (lf 16912711708) (lf 1122313) (lf 1122313)) (lf 385069) (lf 972888033719779464) (lf 1153060609606910172)) (node (node (lf 1220629) (lf 16913006656) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 2801734) (lf 3424537)) (node (lf 1269787) (lf 35738221977629) (lf 13208337187768711561254) (lf 3211591)) (node (lf 106113677893777) (lf 1153027620231151792) (lf 141303419363565) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 11274616867) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 6241787981) (lf 9445881521099733975230)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 3211559)) (node (lf 103914386186381) (lf 103915996946589) (lf 66527500738601) (lf 3293521)) (node (lf 55528894275589) (lf 6778626117) (lf 811059) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 125907571875973) (lf 2023603)) (node (node (lf 110511187370117) (lf 13422362659) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 14027432133) (lf 141304359002353)) (node (node (lf 99516339626117) (lf 16913072200) (lf 99516339626117) (lf 99516339626117)) (lf 1466515) (lf 761933) (lf 3375401)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 13282196222757367775272) (lf 3473749))) (node (node (node (lf 9463472261) (lf 92369177608216) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 927851487757353094) (lf 25233924200)) (node (node (lf 87420906365063) (lf 11275165736) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 16040730831) (lf 3227907)) (node (node (lf 10671546515) (lf 1966315) (lf 10671546515) (lf 10671546515)) (lf 12819161239) (lf 23623073824) (lf 3375413)) (node (lf 8191210140627843104918) (lf 17114341567) (lf 132507057823917) (lf 3514795))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929608) (lf 12101532530700077006856) (lf 17114816731)) (node (node (lf 1204243) (lf 16912908340) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 132505178579145) (lf 3293455)) (node (lf 119307280507017) (lf 12819341499) (lf 129757741859012) (lf 3408193)) (node (lf 2214797329) (lf 1441187619047702576) (lf 132507192058063) (lf 3309929))) (node (node (node (lf 22541666164741) (lf 105563719991326) (lf 22541666164741) (lf 22541666164741)) (lf 876603) (lf 1695949) (lf 2089087)) (node (node (lf 29139004497941) (lf 1925187) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 16644776136) (lf 3195163)) (node (lf 87421711769747) (lf 106115557187741) (lf 1108016365720846502) (lf 3424585)) (node (lf 319523) (lf 565315) (lf 141303419347153) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 1026932878448541828) (lf 1859795)) (node (node (lf 110512261177481) (lf 1925155) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 15906480325) (lf 141304358904001)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 139103053766813) (lf 3506473)) (node (lf 8117414155484147122316) (lf 35738356146207) (lf 909419) (lf 3408215))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (lf 11745419399) (lf 44535120453701) (lf 140754200477912)) (node (node (lf 1187857) (lf 16912810024) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 16040845519) (lf 3318163)) (node (node (lf 18143619768341) (lf 2064619) (lf 18143619768341) (lf 18143619768341)) (lf 135252682358950) (lf 6913040483) (lf 3522869)) (node (lf 35736342749213) (lf 12819325087) (lf 139104127590605) (lf 3342691))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 119311039013061) (lf 141304224768221)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 119860928987282) (lf 3211543)) (node (lf 119307817394313) (lf 12819325083) (lf 129757741613220) (lf 3547567)) (node (lf 88521357631633) (lf 1441187618913386528) (lf 132507191861423) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 126454441230366) (lf 40134926016521) (lf 40134926016521)) (lf 1925293) (lf 1695939) (lf 210015244730430)) (node (node (lf 3556974613) (lf 16643981379) (lf 3556974613) (lf 3556974613)) (lf 7084346957107568115856) (lf 8255152219) (lf 3440925)) (node (lf 120407060603027) (lf 139100906021021) (lf 66527500755045) (lf 3195211)) (node (lf 29140078370853) (lf 1630403) (lf 1153054011731837104) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 1026919682631049348) (lf 4899528711) (lf 17114800375)) (node (node (lf 95118293082253) (lf 17046683683) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 1695823) (lf 141303956250817)) (node (node (lf 2080563219) (lf 139653278580836) (lf 2080563219) (lf 2080563219)) (lf 103915996881045) (lf 140202699612319) (lf 3244331)) (node (lf 34636696870935) (lf 69823216607263) (lf 1958123) (lf 3539287))) (node (node (node (lf 13221666949) (lf 15771828248) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487942) (lf 44535120453641) (lf 17181909208)) (node (node (lf 114910844559501) (lf 13087703092) (lf 114910844559501) (lf 114910844559501)) (lf 11745419407) (lf 5436465225) (lf 3416479)) (node (node (lf 1261025489527685140) (lf 2064624) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1107989973884518550) (lf 1876069) (lf 3309885)) (node (lf 35736342749201) (lf 17114325151) (lf 9298240007368015970476) (lf 3506533))) (node (node (node (lf 13355901063) (lf 15771861020) (lf 13355901063) (lf 13355901063)) (lf 92919873962120) (lf 972891882211819716) (lf 141304224653501)) (node (node (lf 14161207443) (lf 15772155968) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 22817767444) (lf 3326231)) (node (lf 972861642219094152) (lf 1548349) (lf 61029808136231) (lf 3293509)) (node (lf 106113677910161) (lf 141300197728433) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 136350046027806) (lf 84122371432583) (lf 84122371432583)) (lf 128655344124076) (lf 1925339) (lf 141304358887615)) (node (node (lf 3556941829) (lf 17046683715) (lf 3556941829) (lf 3556941829)) (lf 1466419) (lf 14967070931) (lf 3309861)) (node (lf 1286173) (lf 106115557073053) (lf 66527500754985) (lf 3342667)) (node (lf 55528088969221) (lf 5167980613) (lf 1153054011597390000) (lf 3342715)))) (node (node (node (node (lf 2483200005) (lf 139647641436176) (lf 2483200005) (lf 2483200005)) (lf 10846892702916925472774) (lf 98531217785703672605851654) (lf 2089207)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 7449731143) (lf 1157564758855909568)) (node (node (lf 10268893331) (lf 136354877866086) (lf 10268893331) (lf 10268893331)) (lf 846776247694688404) (lf 139652943790238) (lf 3522861)) (node (lf 10551816850933027094542) (lf 106115691405471) (lf 1639370194860933196) (lf 3375457))) (node (node (node (lf 1543577607) (lf 139648178307096) (lf 1543577607) (lf 1543577607)) (lf 57727112224777) (lf 12101532530700077023300) (lf 13946306040904549089338)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 12396576851988690042896) (lf 3178761)) (node (node (lf 88520954929301) (lf 17047715966) (lf 88520954929301) (lf 88520954929301)) (lf 8254890043) (lf 13134568226422340206628) (lf 3244351)) (node (lf 2214830105) (lf 35738356260913) (lf 69826438094895) (lf 3457383))) (node (node (node (lf 22541666164743) (lf 139648446742556) (lf 22541666164743) (lf 22541666164743)) (lf 483373) (lf 972891882211819656) (lf 1153060609606910140)) (node (node (lf 1677893651) (lf 139650862661696) (lf 1677893651) (lf 1677893651)) (lf 132503030833321) (lf 22951804950) (lf 3473689)) (node (lf 50029859676187) (lf 33538661785629) (lf 131407143526599) (lf 3227975)) (node (lf 106113677861009) (lf 1153027620231151776) (lf 132507192107217) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 12080021539) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 5436448781) (lf 9445881521099197104318)) (node (node (lf 99516339626131) (lf 13422649416) (lf 99516339626131) (lf 99516339626131)) (lf 1482931) (lf 1810525) (lf 3227943)) (node (lf 121506572230797) (lf 139100905971885) (lf 57731139051561) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 5167947781) (lf 203417839222834) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137231fc5930c7d 0x106c26e4941882a 0xcb430383349287 0xcd63f387a2865b) (w 0xbfc19849458dba 0x41c1048320928f 0xe841d582769293 0x1ece3fc87b28743)) (q (w 0xc6a4a5c4910139 0x1ff43c6494d86e6 0x63a4a8c765129f 0xf6a4a9c491091a) (w 0x18442b34955849e 0x253c36c49578c0e 0x19724adc4e112b3 0x41400a495d8c82))) (q (q (w 0x1ff43fd495f81fa 0x1c063e9870092c3 0x230c46385a31175 0x2596300865c92c7) (w 0xe7e1cf83a904ed 0x19821d4c52f0ab1 0x1e024b3c6410d12 0x25ae3c689698ffa)) (q (w 0x13724b6c4dd09aa 0x1fe43a3496f92d6 0x1a3434288dc92e3 0x24fc34988de92e7) (w 0x1904330497392e6 0x25de1ba896692eb 0x1fec4bcc7fd0f3d 0x13624bec52912f7)))) (q (q (q (w 0x260626e897f92d6 0x1f6e35e87db0bfd 0x24ec49e868911b5 0x1f643c9497392e6) (w 0xedc19649838f7e 0x187c1db8330930b 0x26263fc8782930f 0x149426a898b8f42)) (q (w 0x25e64bc878c931b 0x25e426e498f8a4a 0x1e963d387a49323 0x237a4c9c9710e51) (w 0x1f9c3c24995930e 0x5ee0bd84db0dde 0x149226dc6b91005 0x190432f46ef9316))) (q (q (w 0x82c48782768f0b 0x1ff43a249978406 0x1b9e3f886e69333 0x46a4cdc1db1081) (w 0x7340d1499d8d9e 0x26861018276933f 0x5424d1c6070635 0xb7413b49a58206)) (q (w 0x26a617483e4934f 0x23720d2c1cd0349 0x18d24d5c8d90d22 0x17e42a049ad8c36) (w 0x26c62d18664935f 0x1dd2357c6af0da9 0x9a4232871b0f3a 0x26ce30d86328dab))))) (q (q (q (q (w 0xf724dac3030635 0x80c19049b785d2 0x26ee2e685ee9373 0x1c724dec3750cc1) (w 0x1f8a38ec2690d66 0x18a44dfc7290ff2 0x270e30f83309383 0xe944e2c2290659)) (q (w 0x80c1d083dc938f 0x8a402d49c986ea 0x27362fe85409397 0x9da4e7c3810cc1) (w 0x1f7c36849d18c8a 0x1174243845e8da3 0x1b5e35986d693a7 0x1ca24eac28704ed))) (q (q (w 0x23c400a47298ff2 0x14442d4866491e3 0x1e243d3872c93af 0x13644edc31313b3) (w 0x1ed43ec878693bb 0x27862a084d913bf 0x15aa4f1c3070029 0xe0418d49e58c42)) (q (w 0x27a6111832c93cf 0x1fea4f5c3b104ed 0x1e9c3c449999332 0x185c34286308f13) (w 0x27be2ce866493db 0x1d243f2c7e70fc9 0x1f8a4f9c62713e3 0x18a426c89f59312)))) (q (q (q (w 0x27e63fe87ba93ef 0xcca4fdc63b0cdd 0x17ba4fec6050c26 0x187c19949ff8b46) (w 0x1c6e38d82689403 0x176a501c22d04b1 0x278c1994a058956 0x278e11586210846)) (q (w 0x5be266816f09f9 0x96a266c2df04b5 0x17da27ec2dd0406 0x1382503c5ab05be) (w 0x1e7c504c6bd0f1a 0x56a506c5291417 0x52507c1db0206 0xbfc4f3486990d2))) (q (q (w 0x49408f801493cf 0x284e17482589423 0xf9250ac8f91421 0x5250bc1db06f6) (w 0x55a50cc10101f6 0x4040ad4a1b81ba 0x12a427c851a943b 0x137227cc1a90346)) (q (w 0x1e4235cc6b90f2a 0x287e40087918fce 0x28860dd83930799 0x1d9e3d187e70ecd) (w 0x28962948a23888a 0x1c5c513c7df0d4d 0xa4c2db4a29800e 0x9da515c5470a96)))))) (q (q (q (q (q (w 0x1e3426e4a2d86fe 0xdb45164a2f8d7a 0x1dc2518c31b145b 0x289e2328007144e) (w 0x1dc24d0c9a10639 0xbfc18e4a338fbe 0x28de0e5852a946b 0x151a041c08304b5)) (q (w 0xe0c13b4a398b5e 0x7d42a04a3b86de 0x1ac635986b0947b 0x1ace35b878309a5) (w 0xc6c1d7828f04ed 0x28fe17f8947063a 0x1852520c0ff0029 0xfd42a34a43860a))) (q (q (w 0x1e9c3ca4a4589a6 0x26d607f89b4948f 0x90a524c0ff13cd 0xc1413b4a4b83ea) (w 0x293e08389e6949b 0x294641c86911079 0x294e28480f509ad 0x294452ac6190c61)) (q (w 0x7d42bf854094a3 0x29661ce83de94af 0x233a4c8c9910a4d 0x149a52dc8d107f2) (w 0x264c1e44a5d9316 0xa342f649938622 0x192413b4a5f8bea 0x1dae3d3876a94c3)))) (q (q (q (w 0x1aec3714a638e1e 0xf8c1bb839e8dc7 0x134a532c1d107ca 0x3a44234a6787f2) (w 0x29ae25a852a94d3 0x29b635486a7000d 0x17b24b7c96f09ad 0x1e0c26b4a6f8996)) (q (w 0x29ce0b481a694e3 0x22ea53ac06d0275 0x1f5a53bc8b907f2 0x29341984a798e3a) (w 0xbfc18c4a7b8462 0xcd619a870a94fb 0xc14385c3510c29 0x29fe118827714f6))) (q (q (w 0x9da388c6bb0e21 0x1aec3974a81844e 0x1cbe51482688d77 0x9a2514c20f14f9) (w 0x15fc48847178e2e 0x2a163b884649507 0x9da543c36504ed 0x21241b5c37d06d6)) (q (w 0xd344d04a8991ae 0x24da4d0c59b0c1a 0x24e2545c6850d16 0x2a36545893f0d22) (w 0xc6a547c0e910b1 0xa3c18d4a91806a 0x2a5607783129527 0x29a254bc7d90ed1))))) (q (q (q (q (w 0x2540c84a6981de 0x2a6e17b831e9533 0x136254ec5b10a91 0x6fc4244a9f87ea) (w 0x17ec3374aa18392 0x2a964c486da9547 0x141c2694aa789b2 0x1a8c35080069553)) (q (w 0x2ab61d283da9557 0x25ba557c6b714e1 0x142426b4ab18a12 0xc6c1b5885c9567) (w 0x2ad649780dd01d2 0x29f418d80351481 0x25ba520c2ff06d6 0x21742848ab78822))) (q (q (w 0x16449782311482 0x8c417f8ab507de 0x253c3934a4194a2 0x1c363ec870c956b) (w 0x104426e46df8dbe 0x2aee34b89369573 0x186455ec63111ba 0x1e5426d866a957f)) (q (w 0x14a42fd84dd0936 0x11940fa8a95151a 0x1aa43a887710806 0x1c35086a70d46) (w 0x136402f80670222 0x1e043cf813d026e 0x72407786d90e4e 0x245226dc5010a0e)))) (q (q (q (w 0x1e560f681f50a96 0x1af435b84db14e1 0x22bc55c878d0f1e 0x13a42168abf0456) (w 0x231c07786310c6a 0x294430c84111482 0x1ade4798895125a 0x2982520c5090a4d)) (q (w 0x2a9409b4a618b36 0x7a454a4a7189ae 0xfd42694aa583ca 0x1a4434988d8957f) (w 0x135a561c6b71583 0x3bc0e48ac594ba 0x2a9449284da958f 0x1e0426c83e70e4e))) (q (q (w 0x249423244db81de 0x1dc426d80750972 0x1a9c35186a90d7e 0xf9c21d80070d42) (w 0x14a408881150036 0x4dc09e8aa509b2 0x1b6439387810f3e 0x104426e878d0d7a)) (q (w 0x141c07781c90d22 0x1b7226dcac70a02 0x1a8e3a486a18fce 0xc141aa46a9826e) (w 0x292452780148d7b 0x230c02c83ef10b2 0x1adc3488ac309b6 0x3a44b744db94a2))))))) (q (q (q (q (q (q (w 0x294420884db0a12 0x1ade320867a89b7 0x264236ec9710f05 0x136c318478389fe) (w 0xe3453c44db8c32 0x19ac33782ab0b82 0x9dc3268a4292e3 0x28c617f8a3094a3)) (q (w 0x912075c0eb0279 0x1b9253cc1f50afe 0x25e429446e58fde 0x29e2561c4df12f3) (w 0x59c06d4a6394c6 0x2b2e115889a9593 0x230a566c5fb0621 0x14a2567c8c70d22))) (q (q (w 0x47c2674ad18356 0xd1c1a689470c2a 0x28d418d828f04ee 0x2b3c4af82ff0462) (w 0x1394213847308e2 0x1641f786190c6a 0x186431884db0ac2 0x2ac607a8ab092bf)) (q (w 0xd4c289818b10ba 0x13721a9c645069a 0x10fc3b487d90f26 0x21e2289c3f90afe) (w 0x6ac0dd81510246 0x1364294805d01ba 0x1d943c0879f0882 0x137446e878d0ffa)))) (q (q (q (w 0xd4a220c9370d2e 0x133c30a8a7f028a 0x84c182800b006a 0x151c2a585a704ee) (w 0x245422083f51456 0x15841f784110a26 0x18d4118895f0612 0x8ac45784db0c32)) (q (w 0x10ec3ca82448883 0x84a289c3f50872 0x17a42d380c30102 0x2f23b2c5470a96) (w 0x103401987698102 0x18c53c89150eca 0x1dc43ef86a7000e 0x140407280f708ca))) (q (q (w 0x76428984d309b2 0x1c1c3c08a5310ba 0x24dc26e878d0ffa 0x110425e84bb103a) (w 0x23cc4968907115e 0x11c42338309112a 0x109c24b84ad094a 0x8ac2b0805907de)) (q (w 0x257c10c841109b6 0x2a742678a508883 0x103401c800b0a92 0x133c30a440b8816) (w 0x9dc10983050016 0x151c2a5864d0b62 0x1a9e55888588a27 0x7340ba8783031d))))) (q (q (q (q (w 0xa3c0a581ab0d4e 0x52c0a7800b0076 0x264353476584da 0x51453f87650133) (w 0x119c20586910c6a 0x133c11884110882 0x257c21384710016 0xfbc30c856109b6)) (q (w 0x26413b476580b2 0x544192861506a6 0x5d2017c027005e 0xc14191832509f2) (w 0x61c0c8864f0c2a 0x1641f78a3b1432 0x133c3b2802f0d4e 0x1a1434884ad0016))) (q (q (w 0x11c4208844108ce 0x8c426d8059084e 0x18641f7856112be 0x59c0b683ba805f) (w 0x21d40dd89908133 0x16d433184ff1582 0x36c1dd860b04da 0x28ec50c8099034a)) (q (w 0x5418383310d4e 0x102c289802f1422 0x110434886930d0a 0x11c423382310612) (w 0xfbc21384ad0952 0x257c115856100b2 0x18c426d86190822 0x139431a402f8c32)))) (q (q (q (w 0x36e30c84db0133 0x36c0178473084d 0x1c1a017c05907de 0x1a442fa40db8ffa) (w 0x14243778a528647 0xd4e04a8768864b 0x56a1a5c34b070d 0x2a1a1c3c4e50122)) (q (w 0xa3c1c4440b86e2 0x136e06b84ce8883 0xf3a27cc6190c5d 0x1ff43d845138d52) (w 0x182e0e683868ac3 0xcc2353c3930cdd 0x17f429f46a98246 0x108427447658626))) (q (q (w 0x15642fc86728ed3 0x23a426d86148ce7 0x136e2cd84770b32 0x197c1ef85b10741) (w 0xc623b8c64106ea 0xa3432f860d050e 0x1e563f388008f07 0x1f9e135826d0775)) (q (w 0x23a630c85330ad1 0x257e1ce83a304ed 0x2e00580090255 0xbfc508ca9114f9) (w 0x28ae1fc84d89433 0x2946270896b09ad 0x29fe1ba892f0815 0xd9e1b3837704ed)))))) (q (q (q (q (q (w 0x219a52dca5b09b1 0x28b446e4995932a 0x2a464c184e2950f 0x265608781131329) (w 0x9b418082150631 0x15c02c8332959f 0x33c01a88f095a7 0x2b5617f831b14fa)) (q (w 0x1b5256bc4ab0bb1 0x110a56cc5bb0b7a 0x14cc2b34adb92a2 0xcc415a823695bb) (w 0xd9a309c61313fa 0x2b7e1f183e50746 0xb6413b836714b1 0x14f252ccadf05c6))) (q (q (w 0x1e543de49df93be 0x1ef64b487fa8f2b 0x1eea3dfc7d90f7d 0x21c50e40db81b6) (w 0x1ed63ec87b48f77 0x1f660ac802902a9 0x11023fdc6190c69 0x110618e831b068e)) (q (w 0xe7a4b4c2af07c5 0x2b861ef83e505c2 0xcc2571c0a9057d 0x183418d4ae5821e) (w 0x13fc06e866115cf 0x9da574c4d309b2 0xf941ce83a305c6 0x8c41974aeb87be)))) (q (q (q (w 0x2bbe4a787e095db 0x9da578c62509c2 0x5a41aa4af3873a 0x2bde1fa845895eb) (w 0xcba50fca1f09c1 0x159257cc61f074e 0x27d426b4afb8b72 0x23f257ec62513eb)) (q (w 0x197a57fc5810aee 0x197c4974b018b46 0x2c1620a89029607 0x138c2a085610f19) (w 0x1586297841507f2 0x15a23c6c2b113a9 0xc043c649d5809e 0x2c1e1f2831b0642))) (q (q (w 0xc62584c6090cf5 0x125404f4b0b8c22 0x1ac63588006892b 0x2bc2586c2d90815) (w 0x15f44884b0f821e 0xf8c1d1840a9623 0xd1c1dd4b1387ca 0x27ae1da89ea962b)) (q (w 0xcba58bc2110639 0xad41994b198572 0x19c258dc2ff128e 0x2c6c13b4b1d9332) (w 0x156a58fc6010c8a 0x18844a34b218a5e 0x251c58d8b149647 0x2a4e549831c962b))))) (q (q (q (q (w 0x185257bcaf71209 0x1d3c3a64b25869a 0xcb415b81a88e9b 0xabc19641a98766) (w 0x2ca64f58946964f 0x1054595c52f0ab9 0x2cbe31c8662965b 0x2c5250fca1f0d4d)) (q (w 0xbfc18d8b1b147e 0x2ca630f8b289663 0x2cce1d3861f128d 0x185259aca610cf5) (w 0x235c5434b3781a6 0x3c0048108950f 0x2cee02a832e9673 0x9da3cac7950ce1))) (q (q (w 0x2bea59ec37906d2 0xacc35b4afb8822 0x2c9c1f14b3f967a 0xe941964b278746) (w 0x1bce3a786f29683 0xf325a1c12302a9 0xe4c5a2c62913e2 0x11945198752968f)) (q (w 0x160448147538806 0xbfc09189869467 0x2c4c5868aea9693 0x1974304854c961b) (w 0x18342ca865e9627 0xdd41ef831b160e 0x19fc3008680960f 0x241c1fc89148cff)))) (q (q (q (w 0xc414882148d03 0x252e019894a9697 0x176a325c59b0c95 0xfbc21545db8b2e) (w 0x175e2cb85d68857 0x109a29ac3f30a69 0xfc4267442787de 0x103e1f6840e899f)) (q (w 0x10a2206c3ed0819 0x165c2ec442987de 0x16d62ca85b48bb3 0x28122dbc5950b6d) (w 0x186c4a34a058b2e 0x2d3e30d8630969b 0x253256bc59715ad 0x16342cf494d8206))) (q (q (w 0x16862c685a08b3f 0x88210fc1e7043d 0x7a417e422183ce 0x100e1f3840285fb) (w 0x170a20fc3e9083d 0x163c2e045c38b1e 0x14c62c885308b83 0x8020ffc1e503fd)) (q (w 0x4a44e3420183ca 0x280e03f8a02938f 0xd4a354c61b0d51 0x15c4596435383b2) (w 0x1e0e1bf8782965b 0x2b8253dc62114f5 0x18143094ae183ae 0x184e1f789e28c0b)))))))) (q (q (q (q (q (q (q (w 0x2b624f1c3d7167d 0x2c6c51f4ad98b1e 0x1ab63568006947f 0x1a352c6a5000d) (w 0x1ad401240078d56 0x33636580cc804b 0x9a2355c71304d1 0x1c6413446b58e2a)) (q (w 0xa1638f828484d3 0xbf2365c72305f9 0x1db423242fd8e4a 0x1c563b784648e27) (w 0x119238cc77308c9 0x1ddc232471f8eea 0x1c8e3cc84f288cb 0x14c2279c79b09e5))) (q (q (w 0x1eb429847258f5e 0x14c63d585308edb 0x18fa2ffc7dd0bfd 0x1fdc31f476f8fe6) (w 0x18fe3fa863e8ee7 0x1c8a378c7fd0de1 0x1fe427947238ffa 0x17fe3fc85fe89e7)) (q (w 0x332370c7a70dc1 0x1d3c14240cd8e9e 0x1cee3f7873a850b 0x1d6a37dc7ef0df5) (w 0x1fbc355474f8fde 0x1c4e3f787128d57 0x1cca298c7ef0a61 0x1fc435247338fe2)))) (q (q (q (w 0x1ad63f886b48d4b 0x1bfa38ac7f10e29 0x1f7c3af46ff8fbe 0x1d563e987548eb7) (w 0x9a2003c7d3000d 0x1f4c38c42698fa6 0x1b063ce86c08e33 0x1b1a362c79d0d89)) (q (w 0x1e743ab46c78f3a 0x1d7e3ce87608eaf 0x1ab23b0c79d0ef9 0x1e7438f46ad8f3a) (w 0x1d063a187408e3f 0x1be2364c7430d91 0x1d0c37646f98e86 0x1c163a187048ddb))) (q (q (w 0x1ce2361c7430d85 0x11bc00a47398e86 0xfc61f8801488df 0x521f6c3ed0029) (w 0xfbc00a4743910a 0xfce1f9801487df 0x52234c4690029 0x227c00a447588ea)) (q (w 0x1dde47180148eeb 0x523bec8e10029 0x23d400a4799919a 0x1e7647c80148f37) (w 0x523d3c8ed0029 0x20b400a47ab91ca 0x1ebe45b80148f5b 0x523e9c80f0029))))) (q (q (q (q (w 0x4c23c4015909a 0x3600684788027 0x1c92008c01108f1 0x7ac3b6447983d6) (w 0x14c60f585308e4b 0x278a3b6ca7b0659 0x1a243b847dd87a2 0x15862b885608ee3)) (q (w 0x1e623b2c1f50ec9 0xf3a3efc125023e 0x7d42a147ef93e6 0x7d44e6830e8fe3) (w 0xd761ae885c8fe7 0x1fd62c0857d11f5 0x1fde17d82f90e5d 0x1fe618a831103e6))) (q (q (w 0x1fce39487b30fe5 0x34008801311e1 0x47c1f647fd9256 0x47c478480f824a) (w 0x18842b4482d824a 0xe12442c22b109b 0x19742fb864505be 0xbd21c2c5a30cca)) (q (w 0xe2418d42f58562 0xe2630686491526 0x227e31389bf0621 0xf2245bc9eb1385) (w 0x189e1c9862713e2 0x163413f84830da9 0x22f2466c53f0a82 0x17ba470c8b9082a)))) (q (q (q (w 0xfe448448e38b8a 0x82418e48e5922e 0x245a47ac2ff11db 0x247247cc9090af6) (w 0x8a41f849cd8ade 0x15ec45d49e393fa 0xec43c649f39172 0x255c12c8257065e)) (q (w 0xec6115861f0b8a 0x159a4f8c9f10c51 0x29ee2e289fd8456 0xf8a59fc61f0a66) (w 0x1f7659e87dd0756 0xf7c16b82e115e5 0xe8c1f14af387ca 0x1f763ee83de96a3))) (q (q (w 0x2b3c18080350631 0x1e0c1588277159f 0x2d4e58383e507be 0x2d561908b4b0321) (w 0xc6424982930b69 0x1804303865f0cc2 0x2d664c484d896af 0x1994330828d13a1)) (q (w 0x86c10e872e93a3 0x2d6e320867c8e5f 0x8525a9c37516a5 0xc6418d80350526) (w 0x2d7633286610c1a 0x2b3e1808acf0635 0x2d7e17082d704ed 0x90a5b0c38b07b5)))))) (q (q (q (q (q (w 0x11925b1c1e703ca 0x25ec2934b658a02 0x13624bdc50113f6 0x14042694b6781ba) (w 0x2dae280852696d3 0x21ea4f7c4ff13dd 0x16d25b6c3a5074e 0x19825b7c65f0926)) (q (w 0x9a439a4b718c8a 0x124404f4b7386c6 0x2dd62498660813f 0x3400880130f31) (w 0x34008879c96ef 0x1a245ad4b799266 0xeb61d683e096f7 0x2df63a0863d0731))) (q (q (w 0x22221cac3950cdd 0x2dfe0f281eb0a7e 0x19b614f82a30cd9 0x19c25c0c3e709a5) (w 0x1e125c1c29f0546 0xbfc18f4b858d12 0x1c4c3e585a0970f 0x2e2e13f8b898b1a)) (q (w 0x150a1d6c68f0759 0x1c4c3bc4b8d8042 0x9fc2d04b8f897e 0x2e4617f831a84ff) (w 0x2d6a571c3b315c5 0x7b454d4b93876e 0x2e562c8853e9537 0x2e5e2cb82b91459)))) (q (q (q (w 0x2e1a1d6c1d70759 0x11c2ae4b9983da 0xa8c14e8b209737 0x19c076813c8547) (w 0x14fc3da87e8973b 0x21725cfc52f0c56 0x2e425d0c37506e6 0x1145cd4ba386ea)) (q (w 0x2e9637187ec9737 0x9125d3c1650339 0x7dc5c64ba980e2 0x2eae1ba8a7c971b) (w 0x2eac5d6cb33127d 0x2a1406f8a6c975f 0x2ece2428b8a9763 0x2ed62c9858f0cd5))) (q (q (w 0x2ede1c6863d0cdd 0x2ee6343868911b1 0x2ee446f86951271 0x2374347893e9777) (w 0x14f25ddcbbb126e 0x132422d4485890a 0x14a424d866a8a7b 0x2e562c68b94977b)) (q (w 0x2e9a5dfc03907d9 0x16ac10a4ba78542 0x4c00887769783 0x1fa43164bc3801a) (w 0x1b7c1244bc58e1a 0xe2c33746df827a 0x2dde46b8b76978f 0x1fa25e4c38f0799))))) (q (q (q (q (w 0x16ac3c247e98f7e 0x1a1c4ba4bcb86fe 0x2f3610c833692eb 0x2f3e16182c90e35) (w 0x2f462e482310acd 0xf725e9c6871795 0x1d9c2234bd5874a 0x19f25ecc52917af)) (q (w 0x19043438bcb13d6 0x288e511852a97b7 0x4f25eecbb70da9 0x2c741e646a38d46) (w 0x144428787fc963b 0x2f863718b9c97bf 0x2cd25f1c6450cc5 0x1a3c17182d90742))) (q (q (w 0x2f962dc866a966b 0x15a42b282b904ed 0x19842d586090c8a 0x131c3fe4be78cca) (w 0x191432f4be98982 0x140c2858b8e97d7 0x29f450c82148a07 0x1a8e35183cc8a17)) (q (w 0x2d3458a87e70a15 0x2fb627f818c962b 0x2de25f7c011177d 0x19c25bcc9330026) (w 0x1a143c24bf18b72 0x2fd627f852697e7 0x2fde17182d904ed 0x4225e5cbcb0741)))) (q (q (q (w 0x251429441818302 0x2f5c2914945827a 0x4c00887a697af 0x103c22e4bf9924e) (w 0x166429a49d393a6 0x117c01684568a6b 0x2fee1498662805b 0x3025bacb7517e5)) (q (w 0x19ea060c2db0152 0x2bb21dcc5cd0772 0xe4c58e4aed8766 0x185c345862e97fb) (w 0x28445e0831897ff 0x2f0630086070cbe 0x2f22600c4a70bb1 0x1e242694bc9858e))) (q (q (w 0x12642ac4c038f6e 0x301e2948c058936 0x18a2604c223065d 0x159a605c9890fc6) (w 0x133a606c565005e 0x1e943f54c0f81ae 0x1c369811a9823 0x30560e18a409827)) (q (w 0x19ea60bc1030635 0x187c35b45d78bae 0x306e2d1865c9833 0x1f761d3861f0fb9) (w 0xda459e8bf716a1 0x200c3384c1d95d6 0x30860818844983f 0x2cd630e85c51669))))))) (q (q (q (q (q (q (w 0x2752611c3731089 0x105451249d5809a 0x282e5058526984b 0x2b0a613c4151321) (w 0x17845c24c29897a 0x1adc2e68b3d07ba 0x30ae60886248bc3 0x8da3eec6890fb9)) (q (w 0x158e02c82b90ac6 0x294a616c6890d6d 0x1a5460e4c2f9312 0x30c62848a50983b) (w 0x1a4c3194c33821e 0x30d62848ac48c67 0x250261bca090f01 0x70c5624c39929e))) (q (q (w 0xc0c3ba4c3b8a12 0x30fe08784e0987b 0x310645085751149 0x116a5abcbc116ad) (w 0x1d442014bc1896a 0x2a4c10a4c439556 0x2e8c4574c45863a 0xdde1bb83da988f)) (q (w 0x312605484b50185 0x2b12359c3f90d65 0x70c1924c4b89fe 0x313e0dd8528989b) (w 0x299a628c3b30d51 0x15224b5c94112d6 0x1a2c3184c538a66 0x404040815098ab)))) (q (q (q (w 0x3166299854698af 0x1dd258cc2bd1631 0x8d44744c5b81fe 0x186c59d8b4c98bb) (w 0x1a443184b3b85fe 0x318602a823698bf 0x318e30c85331819 0x138408881150d61)) (q (w 0x260c2ac4c6588ca 0x259462f44df89be 0x14409549658b46 0x319e1fc89e080a3) (w 0x28a24efc9df09b1 0xfe426a4a2986fa 0x316e0838c5a98d3 0x1852577caef0c51))) (q (q (w 0x21450e4c6b8a66 0x39e0738136943b 0xc42636c1c9026d 0x1f843144c6f93b2) (w 0x31ce210856498e3 0x1f822e8c61d0ba2 0xfa4517c629145e 0x31de105832098eb)) (q (w 0x31e630e85c50cf1 0x198263dc2930425 0x31f6344864106f6 0x19fa63fc2e9142d) (w 0x197a640c5cb0a32 0x320e2d8864106f2 0x4040c8802702a5 0x321632083b8804f))))) (q (q (q (q (w 0x321e3ed87270621 0x74e0e9808b02a1 0x952644c2cf0799 0x275c2064c8b85d6) (w 0x323e2d18548991b 0xf6a648c07b04b1 0x12d42914c93873e 0x325e0d983c8992b)) (q (w 0xf3a64cc6411835 0x168c5f549f193e2 0x326e299854a97d7 0x2a72637cc6f09b1) (w 0x25f43384c9d850e 0x19041c08b0092fb 0x17dc25385ee993f 0x32163438c849943))) (q (q (w 0x134a651c5cf0bdd 0x91a652c4ff1816 0x31ec2a34ca78432 0x2bbc2714c7b8a96) (w 0x32ae11582569953 0x152a656c1cb0fdd 0x1972657c533041a 0x32c632085a30d0e)) (q (w 0x32ce30d8c5f11e5 0x23ba65ac4e51359 0x31d64758c751966 0xcca3f4c7e90c49) (w 0x18441994cb38456 0x32e627f8662996f 0x15a42b384ab084d 0x82c07e831c9977)))) (q (q (q (w 0x32fe0488158997b 0xf1a660c28904b5 0x1bfc1104cc38686 0x331e1488212998b) (w 0x332630f83b7066d 0x212a665c20b1469 0x123c2074ccd86e6 0x1762016c457005a)) (q (w 0xc0418c4ccf8566 0xb4c4d34cd18416 0x172416a85ee934f 0x962669c6651476) (w 0xcba66ac22705aa 0x186404c4cd78c42 0x12ac027842a99b3 0x103a66dc45708c2))) (q (q (w 0x6c452e4cdd806e 0x159266fc50914a6 0x8f42214ce18c3a 0x290a11ecb2d082a) (w 0x18742b54a438c42 0xe41094ce38b8a 0x339e2a3828f19cb 0x19743048ce98a92)) (q (w 0x33ae34885a31362 0x87a676c3811091 0x33be2ac855d0552 0x14a2678c5331109) (w 0x1a543324cf38266 0x28ec5f14cf586f6 0x3dc3584be384ee 0x4c3d64cf781ca)))))) (q (q (q (q (q (w 0x33e641b800d0022 0x306267dc5751239 0xd1c13b4c1993d6 0x198432e829719fb) (w 0x249c0068bf899ff 0x39e0d680e697f3 0x340601a802904a1 0x13823fbc7f70621)) (q (w 0x8c6094d0395de 0x1344188831505f6 0x341624c841e9827 0x341e280871f0c7d) (w 0xe4c0b280b30339 0x18fc3758809168e 0x210c38f871903b2 0x29045b5849908fa))) (q (q (w 0x1e9426e8c4f0a4e 0x1fac37985ff129e 0x18a43f687e30fc2 0x9940f5800503d2) (w 0x2222002c88d1106 0x15dc2b7887d1996 0x4dc5d2862a84cb 0x10545488b2c8e33)) (q (w 0x2d1e27f8a509523 0x1d0a684c37f1129 0x342e50c831b019e 0x2c5a686c04b04b1) (w 0x317c4484d0f820a 0xd4459b4d118c36 0x4a408387429a27 0x6cc0de88611086)))) (q (q (q (w 0xa246804d15819e 0x345e1d18c089a03 0x1a8e03682cf0d45 0x7ac0f384150ab9) (w 0x344668888949a33 0x7ac0f283f90a81 0x7940f38ba89a37 0x34765498b289753)) (q (w 0x18943f187b31a35 0x2cbe27f8b2e9a37 0x1d0a68fc10511e9 0x2dfa690c125023e) (w 0x1f8c33187b30b3a 0x2bf444a862509fe 0xc5c10588890ade 0x1d0c114807b04ae))) (q (q (w 0x224c06e80fd020a 0x188444586011a22 0x6ac25a85289a47 0x2440a8845b1a4b) (w 0x15741fa88870822 0x27e43d285411a32 0x1f8c3f087eb0f66 0x9940f581e503ce)) (q (w 0x332c44486211116 0x349e68888931a46 0x2204694cba31129 0x99469386249a57) (w 0x222c68888931a46 0x4144764d238c42 0x23b617f8d231a42 0x2cc2691cd1f1a41))))) (q (q (q (q (w 0x80c5948277073a 0x251c58d888f146a 0x1d0a693c8ed1a46 0x349c696c0fd020a) (w 0x23b469183330452 0x14d438548ed85fe 0x223c101820b04ee 0xbfc1a383189a47)) (q (w 0x9dc68483189a4f 0x223c0698d231a4e 0xccc11589471636 0xa245084d0985fe) (w 0xa412d8d2704ee 0x8a468487430412 0x223c1998b1b128e 0xa412b4d0985fe))) (q (q (w 0x340c4494d238412 0x2252693c10f1a22 0x349c6844d2f8b46 0x34c60878d029a13) (w 0x34ce4478a2d1129 0x94a69ac2ff0632 0x88c1968d378562 0x4e269acd271a6a)) (q (w 0xecc02e88610226 0x88c16a832d04b2 0x340e0898d029a73 0xd5411480d10e85) (w 0x340c43083af065a 0x1b8c4488d3904ee 0xc5c10186290fda 0x18046938d35006a)))) (q (q (q (w 0xbfc44780dd1a12 0x23b44128d111126 0x49c09487429a13 0x34cc11183b3065a) (w 0xbfc18d831d0412 0x3540954d099a12 0x340c43040d58452 0x34444498d091a67)) (q (w 0x224a476c8ed104a 0x9941968d11161e 0x344444986211116 0x116c2a28b4a961f) (w 0x202426480bf0be2 0x17444384111122 0x9145d4855d059e 0x1f8438889f916c6))) (q (q (w 0x7940f3862d0fda 0x23b4695887d03d6 0x1516688889304ca 0x2fc2f880310929) (w 0x20240a884c903b2 0xb3c02e88871122 0x27e45b182451a32 0x18b43f687e10e22)) (q (w 0x15144128d291102 0xae415b82af0656 0x23b443e81e503ce 0x99417f831d04d6) (w 0x344444986211116 0x210c0d783c88657 0x22543f689e70e9a 0xecc44088610c5a))))))))) (q (q (q (q (q (q (q (q (w 0xcac587838b0746 0xc6c445835704ca 0x344444982ff0c42 0x9966938b1a835f) (w 0x8c456e41af835e 0x209468a86268657 0x342c2be810506ae 0x22243a18881112e)) (q (w 0x33c1d183b500ae 0x2184197856b0656 0x2bb41188b191636 0x344444982ff0c42) (w 0x12560d788ed10fa 0x202415f8ae300a1 0x156c03682c10b72 0x1c444fc813916c6))) (q (q (w 0x18b43f687e10dc6 0x79c0878329019e 0x15dc0d780dd03d6 0x23b443e84951116) (w 0x34444498265025a 0xcb41d98d3280a3 0x146688889300a2 0x157402e841100b5)) (q (w 0xaec38889f9048a 0x18ac19687ed0fc2 0x3f40828d210e86 0x7940f38051104a) (w 0x222c2bb81af03d6 0x21f46888893092a 0x1324448405191da 0xfd4208880908b6)))) (q (q (q (w 0x157402e806d110e 0x27e41228ba909b2 0x1f8c3f087111312 0x7940f3862b0fda) (w 0x34b4412857703d6 0x12544458051045e 0x344444981af01ba 0x14fa028c8ed10fa)) (q (w 0x2f145d4405b8b3a 0x2e7c6978888835f 0x202426485f10b3a 0xb0416785b91122) (w 0x1c444fc8b630ab6 0x7940f387ed0fc2 0x134a117c89303d6 0xfd413b86451972))) (q (q (w 0x168c2a48547041e 0x1f8c4c48895145a 0x14cc028888f0c52 0x15dc445857d1112) (w 0x224c476887d1122 0x6c456242659a22 0xe9443082bf8a12 0x40c55988428653)) (q (w 0x18b43f1898901ba 0x12561328d111126 0x22041e483570635 0x34aa2a2c1ab03be) (w 0x5442a28809059e 0xbfc4a3838b092a 0x91402e8b630e9a 0x224c31687ed0e22))))) (q (q (q (q (w 0x9940f281e71a22 0x225224ac8ed10fa 0x210c19483dd0d2a 0x102c5c8894d01ba) (w 0xb0402882ff111e 0x21f43f6871116c6 0x224c316889111da 0x2222194c2651a22)) (q (w 0x16745cf869b0b46 0x202426485f50be2 0x22441948881059e 0x34642ad88870b72) (w 0x125430f86211116 0xb043f089f903d6 0x18b43f6871116c6 0x7940f38d111126))) (q (q (w 0x34c4476887d04ca 0x30fa194cd111126 0x2cbc2934495929e 0x1a6c0e48a2d0cd6) (w 0x1f844b08051111e 0x16e42fb87eb0f4a 0x13242f885c5112e 0x79c122806d1012)) (q (w 0x2d8c44882c103ca 0x8bc44587ed0e22 0x6bc443862d1102 0xca44498265104a) (w 0x8be68888ed10fa 0x14a429385031085 0x6ac0ee888b180e 0xe2c4a383db0c42)))) (q (q (q (w 0x223444181eb0cde 0x1e943f0896113f2 0x6bc5b182c10fd6 0xca4412806d1012) (w 0x18b43f68711048a 0x7940f38d111126 0x102c476887d04ca 0x2ccc44b8051111e)) (q (w 0x4cc5fa8662835f 0x6bc31c84e1112a 0x223c693822f0816 0x1e943f0894f00a2) (w 0x91419488250fd6 0x79c31687ed0e22 0x23b443e826503ca 0x14a2028cd111126))) (q (q (w 0x34bc5bf41af9782 0x12fc3b087d483bb 0x11f43358bbd0b82 0x7ae0e485290a4e) (w 0x1442ce81dd1121 0x224c31687e30f66 0x4f2028c2651a22 0x168c62941dd80da)) (q (w 0x1ae43e0422f8416 0xca61078a9c84cb 0x1ada205c1d507bd 0x1ca281c5c50c3a) (w 0x80c12945458d86 0x15ae3ca855a8abb 0x324a313c48f0819 0xd9466846b983aa)))))) (q (q (q (q (q (w 0x1d86217852286cb 0x1e56092807b02a1 0xccc04283070e85 0x1884115879502a2) (w 0x20240dc8c288e87 0x3484091835310c2 0x12b42528743021e 0x10b42088429084e)) (q (w 0x1fa468c44298f2a 0x6d429344ad8aea 0x1f06182832e8e87 0x14443f89c11549) (w 0x202627f8abe8fd3 0xc4a441c57b1a35 0x2222446c629137e 0x220c214888b19e2))) (q (q (w 0x30fc0a84429895a 0x10a44438091095b 0x54404884e68853 0x10a4449488382aa) (w 0x348422981548853 0x168c29980870a8e 0x222444388911116 0x9142be85810aee)) (q (w 0x12b40f281e700ba 0x21f431487ed0e22 0x79e44988950852 0x124420785a30cc5) (w 0x134c27f81910066 0x253c0f3442987ea 0x294c42187e9104a 0x79e028887f1126)))) (q (q (q (w 0x734440800510c1 0x2232002c1ab03b6 0x14443f81e503d2 0x210c00281e701ba) (w 0x21fc3f4882514a6 0x1cd2002c89300a2 0x1461b084030eaa 0x302c449800518e1)) (q (w 0x1e2452940059126 0x344400241e58e5a 0x79e2e68b3c800b 0x13720f4c1c90a4d) (w 0x188419544ad8932 0x1fa61828af48657 0x286a412cc3f0659 0xe4206484380ba))) (q (q (w 0x1c961f5872490c3 0x14c223cc3eb08f1 0x123466e453187d6 0x21fe3448c8290fb) (w 0x2caa281c6870a05 0xbb41d648818ade 0x221e30c8c0c875b 0x2bb2444c61d14f5)) (q (w 0x1864635488b8c42 0x223e3488964911b 0xe22448c687193d 0x15bc5cf43898c82) (w 0x22563208b749127 0x27220dbc1b71791 0x187c5ed48978d12 0x25960dd8bfc91db))))) (q (q (q (q (w 0x1a8a347c68f1795 0x1a242f046a3838a 0x147c23885208bc3 0x148630b8c548a3f) (w 0x2252181c3031979 0x186c58a48958d0a 0x117401b89d2937f 0x15dc2be890a9383)) (q (w 0x22b4047881a9393 0x22b403f88f09437 0x2a961018baa94f7 0x606004800f0301) (w 0x18c67b8b6509a5 0x10fc22184bb096e 0x141c2324abf800a 0x14bc51e4add8a02))) (q (q (w 0x2b8e0098bee947b 0xc4a576caff1881 0x146214aff83fa 0x135c4ec8314961f) (w 0x197432f84ff06ae 0x190c28789ce93b3 0x2cae3488b4e962b 0x2a5c3da823d0a81)) (q (w 0x299c3c0878713f2 0x2cbe27f823d8a5e 0x21825b1c48f0cc9 0x223c2a38549091a) (w 0x33dc56e488f8b46 0x2d960028a6709b2 0x4da5bac61f1725 0x10542ac495b92b6)))) (q (q (q (w 0x2f0a5c9c52f16ff 0x187c30a4b9f921e 0x2d2443c4ba98c82 0x2f0e463883d127e) (w 0x2f1603d822904ad 0x14aa5e4c57d1161 0x289a295c6251822 0x138426e81110836)) (q (w 0x10542714a27800a 0x2aac36680f89797 0x104c26e40f9800a 0x9ee13d82008d9b) (w 0x2f6e488857b1205 0x1f4a5f7c4bd1205 0x205c008800d0026 0x1aec3d9876497eb))) (q (q (w 0x3bc31587ed0fc6 0xaec14a8cfc97fb 0x69c0d281890316 0x303631d866a834f) (w 0x149a608c763083d 0x25c2614c52908fa 0x1456c4971800a 0x1fe600287f895b3)) (q (w 0x2332397c0050e5d 0x1455548cd800a 0x1e00280069557 0x1ac2352c0050d49) (w 0x1453646b1800a 0x1ab600286ac94db 0x1c7238dc0050e35 0x1438b471d800a))))))) (q (q (q (q (q (q (w 0x1aae00286aa8e2f 0x9a235ac0050d69 0x145ee4269800a 0x1b5600286d497bb) (w 0x2dca5e7c005179d 0x145d84b73800a 0x31060028c649763 0x1fda609c0051825)) (q (w 0x1467b47f7800a 0x310e27a851c800b 0x325a62ac4b50bed 0x8a412c4c658726) (w 0x85a641c07b18d7 0x16ec48e4c938fce 0x327e61c879e992f 0x32e607d810111e1))) (q (q (w 0xe4c55181bb1325 0x67402186b0997b 0x3c40bc80e10336 0x66c021819c81c3) (w 0x384072800502ca 0x30a424d84650dda 0x1bc42c785270a52 0x31d43a587a50e8a)) (q (w 0x18f44fd86710376 0x6ec1e483930cde 0x1f42021ccbd0726 0x127c20b85c114da) (w 0x1b52070c94109ba 0x30a4078cb8f059a 0x2940ce41798a52 0x1f4608c84e0859b)))) (q (q (q (w 0x27f265ec9570665 0x12f440e4cdd8a66 0x176c2f84cf7920e 0x20143a683c88bb7) (w 0x33f60dd83930086 0x28f429f84830b41 0xcca241c1f50a5e 0x2f8c300860d0446)) (q (w 0x88c13b4d098cc6 0x180430686450666 0x19842d1869e9a17 0x17c2688cd0b1a12) (w 0x1afa68ac293050e 0x346e03a8d199556 0x29b438d86e9174d 0x22c0ac4ba78d5a))) (q (q (w 0x20ec40d8d2183b2 0x341c26b4d2790b6 0x2b12683c9890bfe 0x19c43b74d298a02) (w 0x5623b7c9610fb6 0x287441688f100f6 0x319e2978c669a57 0x34b62d484c70bd9)) (q (w 0x10fa697c6b108c9 0x33e2699c4b70826 0x30b45ad84f5095e 0x2e144bb84930d12) (w 0x34d61d3861f06ea 0x20f269cc5a30bed 0x2d8a69dc4ff0cc6 0x190c28a4b63891a))))) (q (q (q (q (w 0xc4a69ec65f0cca 0x79c6164d3f83ea 0x96404487ac83cf 0xac1294d419406) (w 0x183432e4d4384b2 0xa6414b81909a8b 0x352654089e49a8f 0x105420b800508f1)) (q (w 0x2676352899c9a97 0x6cc6a6c11312b5 0x354606480f89a9f 0xcc4526c2231499) (w 0x22da6a9c61b065a 0x1a0a526c32d149a 0xfdc6974d5593d6 0x32ce3108cb29aaf))) (q (q (w 0xf542ca859b1605 0xba445443d187a2 0x19944974d59924e 0x166c32f4d5b89fe) (w 0x21842a44d5d8b2a 0x16642ca846d0a8e 0x357e3108cdc90c3 0x109a6adc5951ab5)) (q (w 0x18844fe404f809e 0x2a143ad841e93fb 0x35863038a108eb7 0x56e0ac80cf02b5) (w 0x2bf26acc5771ab1 0x113c4304d6381de 0x1a5c2a385ed0c6e 0x18de2cc85950b2e)))) (q (q (q (w 0x166c28a865d125d 0x359623b846d0b2a 0x33e46ad81c70a55 0x11446b28a0f06e6) (w 0x339425a8861089e 0x9bc2a385490bda 0x2fd42cc85950b2e 0x11b423b847305da)) (q (w 0x24ac6ac86371256 0x1a54497444f8c6e 0x1522227c44f0a57 0x209231bc24303da) (w 0x1a4c4974a0f929e 0x33e6371813897eb 0x113e487844f124d 0xcc26acc6931ab9))) (q (q (w 0x8f26aec32f18c2 0x2eac497423d87f2 0x85453f8d609acb 0x31841974d619aca) (w 0x9bc6b082ff128e 0x14dc2a883d104e6 0x8644124c61889e 0x1f84388894f0486)) (q (w 0xf44160862b0fda 0x22a422781f50ae6 0x1452227cc611182 0x24bc6ac8d4506f6) (w 0x24ac30d8d5d17ea 0x11dc2368273089e 0xf462a883d10b2a 0xf461e882e9124d)))))) (q (q (q (q (q (w 0x113e2cc8597110d 0x28ba412c3d11236 0x18842b28bf58822 0x165c2cc88251256) (w 0x30421e8c3d11236 0x43c65448258d62 0x166c32e4c118822 0x13fc4978c618b2a)) (q (w 0x152467285469a8b 0x16642ca826f1ab3 0x358612585489abb 0x30b26b2c10102a1) (w 0x198c4974c2d8c3a 0x2fd44954d6789fe 0x6ec439444f889e 0x1a1c4974d69879a))) (q (q (w 0x35b631085649ad7 0x113e22785990b2e 0x35be42b8381125d 0x9cc48789970a91) (w 0x9d62cc859504ea 0x265e2cc859713f9 0x205c175869f1605 0x235c2ca859b0396)) (q (w 0x27f6333862307a2 0x2c0e40b82eb124d 0xd5c4fe8d670a4d 0xb041e385950b36) (w 0x1fb43a683d111ae 0xcb24fec7eb0f4a 0xe2c5074d718246 0x198c27f81e89ae7)))) (q (q (q (w 0xd5c2ca859b125e 0x27f66b989fc9aeb 0x1f844fe861f1265 0x202433149fd8c52) (w 0x166c1ab892f0a8e 0xcba404c5990b2a 0x15240f6830f05ee 0x165440483c70716)) (q (w 0x1d344fe82c10b32 0x1f8c4c487ed0d76 0x20261e888d70c52 0x27d26b9c5eb124d) (w 0x2b642ac49f58a02 0x115c0e58b6b0822 0x1a1c2f588171266 0x1654332892705d6))) (q (q (w 0x1e943f089f911ce 0xf4446b86290fd6 0x113c48d852f0ade 0xfe448083fd07ea) (w 0x205c25a8a368ab3 0x16542cb82eb0bda 0x2c0a51bc3d111ae 0x20dc6ba83cf038a)) (q (w 0xb041c988731ae2 0x1fac3d287ed0e9a 0xe2c1e888d70c52 0x2c0e0e58b029aeb) (w 0x1fb43a682c1079a 0x35de1e888d70c52 0x454002855909b1 0x13fc56e883709d6))))) (q (q (q (q (w 0x301c2938d7109c2 0xd6c1ac83c1125e 0x188c473858b06ae 0x27e44a787e31312) (w 0x18a43f587a50fc2 0x14bc2b783d111ae 0x1a0c28e844f1236 0x35dc1c58d751266)) (q (w 0x11cc23b85970b36 0x15664fe8809121e 0xf3c0e48d71106d 0x24cc341851d0ab2) (w 0x1d346bb838b1aea 0x165c2cd86290fda 0x235c160847708e6 0xcba23bc9fd07a2))) (q (q (w 0x136c199455985fe 0xf0429444db85fe 0x23044fe84da8d07 0xa0c29f447788ee) (w 0x27b449748098502 0x136a4fec4771256 0x1a4453744db8c36 0x1394493892f05d6)) (q (w 0x1654239846d0b2e 0xd641ad871c88db 0x264c2de85bb15ba 0xe2c17b8b1d158a) (w 0x256c087832d0666 0x72426d88c101de 0x246c16088e70b16 0x186c1e888d7089e)))) (q (q (q (w 0x11dc49589fd1266 0x11cc236883688e7 0x24ac4d684771256 0x1a44497446d88ee) (w 0xf4413782f108e7 0x11b430d862f04e6 0x17b427f8c9488ef 0x24bc3cf869118c2)) (q (w 0x13944808941129e 0x113c48d85950b2e 0x235c0e48c2489b7 0x113c48d857907a2) (w 0x136c41b890100e2 0x11ce23985ec89b7 0x16542cb84db096a 0x11b417884771152))) (q (q (w 0x11de1e8827304de 0x165c23b84c908e5 0x9bc17882ef0b2a 0x11ce236827307a2) (w 0x68a23bc6b10ec5 0xe04460417d82fa 0x2b740e780050852 0x134c20e885701ba)) (q (w 0x13744a18c1513ee 0x239c2c5859b07ea 0xbbc26485ed0d36 0x1654139826f05e2) (w 0x1f8c4c486670b2e 0x1fac3d287e1129e 0x1fb43a68a2110e6 0x246c45485770c5a)))))))) (q (q (q (q (q (q (q (w 0x11cc495846d089e 0x136e16083d111ae 0x116c22b808d09d5 0x9bc17882ef0992) (w 0xf44239846d04e6 0x1f844a78ab909b6 0x11b445485770c5a 0x11cc495844f1236)) (q (w 0x21ce1fc8a3c89b7 0x1f824fec1f30491 0x136c480862d1872 0x246c239892b0aee) (w 0x11ce23688a9089e 0x136e1c5810f066d 0xb041c583b71ad1 0x19ea537c3d111ae))) (q (q (w 0x1fb43a68a6f1ad6 0xbc42cb859b0c5a 0x15dc1e8827304de 0x113c48d846d1152) (w 0x29be23989330c3e 0x243a612cd1900e5 0x1a2c6a28861047a 0x113c48d89010af2)) (q (w 0x24ac34585ed0992 0xbc4239893314de 0x9bc23688a905de 0xf442ca82730b2e) (w 0x9be0e483cc847b 0x8da178c6070631 0x3582127c04d049e 0x11b611e85990b2a)))) (q (q (q (w 0x18dc45444739152 0xb042cc859504ea 0x9d629b823d0432 0x1c4413a846d1ab9) (w 0x11ca13ac62b0fda 0x113c48d82750aee 0x249c6ad8a3684eb 0x18ac3f587a51ae6)) (q (w 0x246c13a890f0ade 0x2c0c4f8446d889e 0x11ce1e888d70582 0x134c1fa8c9508b5) (w 0xd5c497866309fe 0x93c2ca859b08e6 0x1e943f1898904e6 0x27e444084110fd6))) (q (q (w 0x243c2b7862b0fc2 0x864227891b04ea 0x10645b24473847a 0x162c239890107f2) (w 0x127c3f1898911ce 0x1f844fc88811642 0x9d4487856f0c56 0x8f410c844f1236)) (q (w 0x8641608a4b1152 0x18ac3f68711047a 0x246c13a890f0ade 0x11b422d4419889e) (w 0x1044139824f07ea 0x18ac3f089f91102 0x246c13a890f0ade 0x27dc11e8219089e))))) (q (q (q (q (w 0x1064460832101ba 0x31a2236c23d0496 0x37423689011ace 0x26242ca859b0642) (w 0x243c2b7862b0fc6 0x2304227891b04ea 0x11b611e824b0832 0xd5c4f881c31add)) (q (w 0xf4446b82c108da 0x215a236c4191182 0x7240e18837134a 0x93c1e888d70356) (w 0x11ce139844f047a 0x1c742cdcadd0a4d 0x1fbc1e682ab0672 0x90c02a81f108e6))) (q (q (w 0x230423688a9046e 0x239c2c582730832 0x1fb4388874d0582 0x2c8424f87eb0f4a) (w 0x18ac3f089f91102 0x243c1e888d70ade 0x864227891b04ea 0x2d3c495423d847a)) (q (w 0x1a444934273847a 0x8f4495892f04eb 0x36c590423d84e6 0x9d45a740db9496) (w 0x9d62008a2684e7 0x9cc49743d189b2 0x10660f6831484e7 0x165449385970bdd)))) (q (q (q (w 0x16ec335444f847a 0x235c295844e88db 0xb24124444f924e 0x10042a0447383e2) (w 0x1074440452b83ee 0x1d4c26c421d843a 0xa94123458b800a 0x2bc40978afc8c6f)) (q (w 0x44408a86b08e3b 0x215e1ab8664906f 0x27da430c057084d 0xe3438d48c187ea) (w 0xe941f148e78722 0x24ce310856c921f 0x205a4d2c49f08c9 0x12d426485290396))) (q (q (w 0x16542cb85f1102f 0x18b43f587a5047a 0x28de49382731256 0x25042088d6d1235) (w 0x253c2cc859709ba 0x18b43f08a371202 0x220a2ccc2731256 0x1a542f74a378206)) (q (w 0x166446b8927125e 0x166611e85950b2e 0x156a46bc0851ac9 0x2f32497c2a50556) (w 0x1c44187824305ee 0x12d422c4a6f8d76 0x2c0e1838ac888b3 0x205a61cc1cb1911)))))) (q (q (q (q (q (w 0x17c431487eb0f4a 0x160440bc9271202 0x8f42ca85971152 0x22a6139892b0b32) (w 0x265c48d8575102d 0x166411e85950b2e 0x113c45482731256 0x17c08a8138847b)) (q (w 0x9ce0238d508273 0x1f844a78af109ba 0x922227cc750c56 0x1c622cac01903ee) (w 0x9222cbc1b30226 0x11dc68245998046 0x1ac420e84e288ef 0x239c3384817906e))) (q (q (w 0xf1a454c4030eae 0xcee17e83410676 0xd061fe848509a5 0x164c13386cb0fb5) (w 0x220424f85c284cf 0x9fc449823b1642 0xa8e15187cf0fae 0x2c842c78bb70e35)) (q (w 0xa8c13f88930476 0xb2440b86ad0f9e 0x2b6210ec21d0586 0x1216590824303e2) (w 0x253c10e811109c1 0xf9c3f0896113f2 0x136420084d70902 0x87631587e31312)))) (q (q (q (w 0x253c0038267144d 0x205e275845c8d97 0xe6c2fc852f03d5 0xce41b1825d1012) (w 0x7ae0e4826f0fde 0x14a41cdcd0509b9 0x1d340f5821d0fdf 0x1f844b0894f0f66)) (q (w 0xfe42cb87eb0f4a 0x4f403684d70a12 0x20dc3b187ed0dc6 0x1ab439b86a50e7a) (w 0x1c6408a83e70222 0x262426c84010392 0xc240f5c62b0fc6 0x11944a187ee843b))) (q (q (w 0x1c6408a88370ec6 0x87445381c90a02 0xf9c24083f90802 0x1f8c4c484d709b2) (w 0x1fac3d287e1129e 0xedc281421d8c56 0x99e2c882668b2f 0x2a1238cc3811731)) (q (w 0x30a429384990a02 0x99c3f7c52909ba 0x454440ca6d000e 0x1384480c1c9129e) (w 0x1fac3d287e1129e 0x1c64479491b8c56 0xf9c1f5884b0a82 0x1f8c3d983091236))))) (q (q (q (q (w 0x3b407480dd0c56 0x329a10ec21d01be 0x2ab41d2832d0582 0x1c6646e88791742) (w 0x33b2425c9f50c55 0x2a6c3ed491b86ea 0x1f8426884ef0a82 0x249e06e87e30f66)) (q (w 0x24ae42f8b331091 0x1e9448d89270a4d 0x1c62493c62b0fd6 0x237443c885d03a2) (w 0x3a40978131124e 0x14ac1a086cb1096 0x1f8410e83090a5e 0x1ecc4c487ed0e22))) (q (q (w 0x444087862b0fc6 0x1c665788113022a 0x212e46f897511b1 0x2db44b38b231245) (w 0x18da425c91b1096 0x18f41cc81331706 0x4ce33586710a52 0x18de27f810f1096)) (q (w 0x212e31083a5128d 0x874493c5090c6d 0x1e944b087ed0e22 0x1cf426b81130fd6) (w 0x209424f84990d4a 0x262426c83f90802 0x2bc408881150fc6 0x1f844a784dd0e32)))) (q (q (q (w 0x212c43c49978c56 0x265c425c92111ba 0x2bc4089810f043a 0xa7411049978e32) (w 0x18da4fac2450492 0x1c4456e8499093e 0x1fac3d289610fda 0x18ac3f0894f09ba)) (q (w 0x149231bcaf10226 0x87431b8a671a0a 0x1fac3d287e31312 0x4bc074894f09ba) (w 0x99c39e88370ec6 0x1a9418487e1000e 0x1c644cb811101da 0x212c3158af1022a))) (q (q (w 0x2bc408781130e32 0xd40844637843a 0x2b7238ccba31756 0x1241224997906e) (w 0x7b466683208093 0x13642a080dd01d2 0x26241f383eb1196 0x18ac3f186370f66)) (q (w 0x10044cb43eb843a 0x227431bc4d709b2 0x308c5c84a9b914e 0x106c54d80dd01d2) (w 0xe944a38621114a 0x1374087811310c6 0x262410e889b15e2 0x18ac3f0894f0fc6))))))) (q (q (q (q (q (q (w 0x2df4338421d87d6 0x237c1f5cadd0cd6 0x86410d85571992 0x2c3c00d8023048a) (w 0x1fb438884150836 0x454088810f12c2 0x1f844a784dd07d2 0x262426b84d90902)) (q (w 0x219c46a862b0fc6 0xbf254dcaf10226 0x27d43ed820104be 0x310437e86f709de) (w 0x1ab423c80710826 0x44441b8b0f0d4a 0x253c26e83e9022a 0x8642b442fd8902))) (q (q (w 0xbf400d8023048a 0x104446986210a66 0x2354468894f09ba 0x2df417f8a9a96fb) (w 0x1f8c4c484d709b2 0x1f843f6871115e2 0x19aa54dc3090c56 0x2e663318b7d8c72)) (q (w 0x2c3c611c1c91739 0xbf2630c3e9082a 0x454088800704ce 0xbf64a784dd07d2) (w 0x13741848c611846 0x120408a8111129e 0x1b8c26b84d91536 0x1f8c4c487ed0e22)))) (q (q (q (w 0x2a6e578862b0fc2 0x2c3c611c47b0a49 0x9741104c6189a6 0x27d413d8201048e) (w 0x3b409788808403 0x1e9410e83091536 0x2bc408a81110fd6 0x1f844a784dd07d2)) (q (w 0xef41f5427b8c56 0x2206556887a87d7 0x25dc4408bb507d5 0x155c160837509fe) (w 0x91412481ab0436 0x2c3c00d8023173a 0x1c4437184150836 0x45408889610fda))) (q (q (w 0x13741f48af10226 0x136424087e1129e 0x18ac3f1898909ae 0x341424f892687d7) (w 0x1bfc3af873f083e 0x6c01189f50e06 0xc241f582fd07f6 0x1e944b087ed0e22)) (q (w 0x2bc408981150fd6 0xef43f0894f09ba 0x1f8c4c484d709b2 0x105458743eb8c56) (w 0xfa408a811105fa 0xbf6240894f09ba 0x91410c8b4110f1 0xfac17e801b0046))))) (q (q (q (q (w 0x1c4418484d709b2 0x43c3f189890fda 0x18ac3f08af10226 0x1fac3d2859a87d7) (w 0x80420d800704ce 0x1a9437e86ad0dee 0xc243f6871107d2 0x18ac3f0894f09ba)) (q (w 0x3b40978131106e 0x4541f4827b07d6 0x87457884dd0222 0x99e31587e1129e) (w 0x80213dc63f0fb5 0x1a9435686fd0dee 0x166e5d1891487d7 0x2c3a39fc3ad1249))) (q (q (w 0x4f23afc01b0866 0x4543af88818392 0x87457884dd0222 0x253c3f686e3113a) (w 0x135c26c84810fc2 0x99c31587e31312 0x2a6e00d813c924f 0x14c13b81690345)) (q (w 0xcb45148c5b055e 0x218c5c883a5155a 0x8f41b9810f0226 0x2ab6089886303a2) (w 0x138455685091089 0x228c26b89271136 0x253c3f18989043a 0x876133862b0fc2)))) (q (q (q (w 0x4540978a6d0fdd 0x1f844a788a7113a 0x3b431587eb0f4a 0x1384133821d01be) (w 0x87631587e1129e 0x99e1b082690e69 0x230a099c1130265 0xe9409988c90a06)) (q (w 0x22f4682849f1166 0x2b7439e81eb07f2 0x1a9417e8a270ec6 0x25843f68711106e) (w 0x45408887eb0f4a 0x1f844a784dd07d2 0x2bc40898865117e 0x231c283850109b2))) (q (q (w 0x18ac3f1898909ae 0x7ae34a88c28267 0xb041d2837b07c2 0x6ac0e482491166) (w 0x4cc0338b9d0046 0x136428488c7108e 0x1fb438886e309ae 0x219431587e31312)) (q (w 0x14a2099caf10226 0x20dc23282698932 0x4cc07688bf025e 0x1fac3d284dd07d2) (w 0x2bc431587e1129e 0xbf41fe8aa885fb 0x4bc3f1898916d6 0x1fac3d28af10266)))))) (q (q (q (q (q (w 0x2b7463042fd8c56 0xbf410084150836 0x1a9435686fd0dee 0x3b40978131106e) (w 0x1fb438888bf0266 0x1fac3d287e31312 0xfa457881150222 0x18ac3f0894f09ba)) (q (w 0x126467989f48267 0x163456e86fd144e 0x2ff40fa88370d4a 0x1e943f687110802) (w 0x2bc408a81110fd6 0x1f844a784dd07d2 0x135c283850109b2 0x18ac3f1898901de))) (q (q (w 0xdec39f893085fb 0x21544388bb5102a 0x1f844b088d5125a 0x2c3c20984648b1b) (w 0xfa408a8111106e 0x9f414e82668def 0xc54122824905f2 0x163437b8023152a)) (q (w 0x1d7c09e81c9038e 0x1364280850705fa 0x4cc52980ef09ae 0x44408a811307d2) (w 0x1c443718af109ba 0x1f8c4c487ed0d76 0x87431587e1129e 0xd6c0fc83148267)))) (q (q (q (w 0x19c427789a484cf 0x1ab417ec8e70cde 0x1cd60e487ee8b1b 0xe6444f825d06c1) (w 0x19ac33885fb0c7a 0x22c428188aa8e7f 0x1cd444d83a50e7e 0x1cf439b88a5093e)) (q (w 0x1ab45368a2715ba 0x258420088370d4a 0x136424087eb0f4a 0x253c26e8a530a02) (w 0x262426b88af0fc2 0x454088862b0fc6 0x3bc578811310c6 0x87444e88a71132))) (q (q (w 0x1d041cc47358266 0x2a8c24f82ab08ca 0xd5c4b388b10cd6 0xc5444d85fb05f2) (w 0x4f401181c9152a 0x44c39a875f0dee 0x13744578111022a 0x13fc240850115e2)) (q (w 0x229c07784d709b2 0x25840998899113a 0x1b8c35d8989129e 0x18ac3f687e30fc2) (w 0x7c41214133843a 0x1c0c17e8bcf0442 0xa8c19d421d976e 0x1f6c06586ad0d62))))) (q (q (q (q (w 0xf1a17ec9f90a5e 0x98412e82a506c6 0x1cc16782430442 0x1c14361853913ea) (w 0x1d743b187db0e66 0xbf4412841f0196 0x2c8212ec04718ea 0x2e2c2e188930476)) (q (w 0xbf611e8b288477 0xcee081837316a9 0x2a1437a86ff0401 0x40c4f343638e26) (w 0x1bd43828200883f 0xd8a2e1c53108f2 0x32c2e187db09de 0xbfc68e436387d6))) (q (q (w 0x22cc46f892b0206 0x104c69745c3847a 0x1be410046f587f6 0x100c3a887590df6) (w 0x1636358858c8403 0x273c34f85e708ad 0x20841c084ff1a76 0x121237bc83d0a12)) (q (w 0x1c7c3ad8bcf0aae 0x1bdc31c866b093e 0x31d43118667176e 0x20ac41785010822) (w 0x20fc4ba88388e07 0x20f441083810e06 0x4cc311882909d6 0x25844fc87ed0e22)))) (w 0x253c26e804709fe 0x1424578862b0fc2 0xe07 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(3,1805979735667294212),(5,86871620378757),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,124521868339641412000743429),(19,544758906216522944908151144581),(22,8744783630414584029382),(23,136904701436071),(33,14093884465204928356383),(36,89464347894028006462652423),(39,113263121064073),(40,16616891588725547927190913084222046212),(45,13135149190774271000612),(65,792726454156796037),(76,136905708085401),(79,887303695062114436),(96,72845455265533977341075596),(102,15975105562108967944211),(106,6235751684923421032599),(109,272378244514577812723161440294),(112,103367253083034217726754820),(115,10330415389101976133654),(117,10330415389651463372805),(120,144294679032498808326202026140991415001134),(124,163423802254450952530827460612),(153,92367097757721),(156,1261030437329993735),(173,972865490711109768),(183,9224371956933029240979),(188,479135186721235511429626296232534945939488),(189,27807802878564067291856908),(190,470474342577095557939710771341),(192,995384038536683655),(210,67101249760377172994998414),(211,38884422116382780138394144179387285652),(212,999895335282401430),(215,12987413160281431408672),(219,1441187618040832017),(233,6235715653377287422097),(238,10330361346455935025169),(242,20737073181),(243,631425893670518145924963221693),(244,193520221036569),(245,1157564205408616500),(255,10773348923201055662084),(256,3300651863796856710754778796770340865042333700),(270,167861754781446477593105849846857802094094171034458151256647344134),(271,1324083581899038726),(272,1324114368627269638),(279,9335137995816191828137),(285,273906417326959500055891991237742373364461457398677545),(286,235),(295,1035925232752582793),(302,93411438465338267326061745370230097987526514532644117515017834126836337139716),(306,2940998),(307,11363649248705133256724),(308,193519348670496),(311,1441187619047604249),(313,175807434773135138068101242884),(314,56826647010269317434192541028481966086),(317,124836496411929454764834866),(319,200118431744049),(322,130870204740245898366582796),(337,67797889199666280559451798621015908393),(351,2080612372),(358,47525377293041114583293504812870664198),(376,135802303979684),(378,8855301951524280041616),(382,140199880654998),(385,1031423831812808851),(401,9335174030111373131952),(402,43984022143005),(404,1139536614974202029),(405,130857387729071),(406,12752044182),(410,2892073),(413,564567155955470666312765907097),(416,13135613061535890161741),(421,9298023808193998979227),(425,7674552683927042113669),(430,1134992872366907445),(433,20741358687766096215461292108564805736740355453375536884137988),(434,1031430430090764457),(435,1053948428361777309),(437,1053946228801650845),(443,7121298993149721706653),(450,42540427911503349861769561325069213852),(451,9187383865151929393300),(452,9408969986663605567636),(458,1720444884831658015),(461,12619041175976385511430),(463,1053948428495978655),(464,1148546560793501868),(468,13208364209916567396422),(470,9408924951217557463185),(472,9408924973760431595656),(476,77380661420849022000029855),(488,465562772287855141106362429554270306205702),(501,402911604467389732176505413671124702642180),(502,108311694327940),(503,109411205955716),(504,116008275722372),(505,124804368744580),(513,11953940561512800755716),(517,9445602264933595340953),(518,112163609419908),(519,125358017388676),(524,1387199398966370324),(527,139100368904345),(531,113263121064070),(532,6896645738468202290431507240820884),(533,126457663250566),(544,76169411045732989051043988),(551,36573843200312439518437380),(556,7969898772232433369169),(562,15053020595190753755202),(564,112709740839044),(566,1720444884832018511),(567,113809252466820),(569,89464348029149190027550728),(570,120406322233476),(571,252564251418715710793019604996),(572,224307217989731),(577,901327946835089235745211514921),(578,32704399818449059776152619031766078769347525156902),(586,3383447),(598,22951895119),(614,1085462629294833800),(615,14631461010),(621,1107983376008601623),(623,4058752127208773959702),(633,1878068120997552154),(636,140754200355032),(638,869294245496037512),(641,1148557009375518910),(645,1026924081281597608),(649,19647258394216945212899348),(655,17047478430),(656,17114800369),(661,13134550210374361489413),(664,213861857525859),(666,15436906723),(670,8892235975917911023752),(674,123615321494837635043082244),(684,135252682383526),(686,815248301188522150),(688,463926291855605782),(689,131404995559591),(693,38387453524891685070815270),(709,4560965194732824316717648988320864821795930116),(710,4259615213975902253204383345640220377399476228),(714,89464348029139843910115333),(715,1148557009375518879),(716,89464347885024655834152965),(717,1026926830060470372),(719,200118431940684),(720,200118431744044),(730,1080994217999302828),(731,1135039063399170220),(736,1648378493358686254),(737,58034084720797973142208540),(744,1148544913740783817),(747,5192928283521803777459651633201326),(748,1144046262788145326),(749,628946386445504106124769886382),(752,77078356160951922109980862),(767,229256362475570),(770,1035943924047462534),(773,75263048623324056102576276),(777,8523301094991663906948),(787,130305551278212),(793,1139547611432943809),(795,841831266974871994550360137748),(799,1819523526945357882),(805,1144052860663316666),(822,1720444884831576111),(825,945894393560854487196821405758),(831,1153061708313116862),(832,138553767559237),(833,1585311053662117949),(839,77078356138430072930951349),(848,3449113),(849,2398355975300804935697),(850,1769950938648330244),(851,1720444884831707167),(852,1121500772766572697),(853,1751958533056086060),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,229254953140297),(858,1769972931565568044),(859,9445881522749001547966),(860,70729281737441757120159897),(861,3547445),(862,1126004373065261210),(864,3318025),(865,3350793),(866,3318029),(867,3318031),(868,3350799),(869,562163585951735065770319335086104370003972),(870,22951878729),(872,3252503),(874,262470492037476332793191841836),(875,3350807),(878,2793793),(879,257506036793989633953746812936),(880,3514649),(881,3547417),(882,3186971),(883,3219739),(886,3350811),(887,187472907206688),(888,3383583),(889,3547423),(890,2150158270166432550494117516427270),(891,2832534963790759444957025268845627346638315544),(892,3350821),(893,3186983),(895,3252519),(896,3285287),(897,17905536157537628045041324244680142837478823723049),(898,3350823),(901,9076816013242425368754),(902,3481897),(904,3547433),(905,14352044320389790793794),(906,14499618272979467206722),(907,1783483730447679532),(908,9334921795541388165266),(909,1819512527466643500),(910,544992735690760217),(911,14942340130748496445506),(913,1860053722488070170),(914,222108194734179),(916,3416373),(919,2150190453584585897409895756611588),(924,3350845),(925,3187007),(928,3350847),(929,193520220758041),(934,3547457),(935,3187015),(937,2150183033198643116711202311913476),(938,3285317),(939,3318085),(941,2150187984958800258232302042628102),(943,247610980067397176060280905734),(944,1585317651268821061),(946,881506399244266231986032812052),(947,2892105),(948,1040450824827363480),(949,3514697),(950,1053969319149797526),(951,1022659369090410668445915365426),(952,77078356106902126760206496),(953,1837537925454839866),(954,756685010740740136),(955,1026900988382969956),(958,900800198816596040),(961,1153060604975915181),(962,1153061709319864508),(964,3514709),(966,1053947328648847525),(968,3449175),(970,761196308224704647),(972,864771401797632064),(973,138548264091780),(974,1143994578694602878),(978,3514721),(979,131951194325124),(981,1035908187637710950),(982,684627416702812184),(983,810728206269186100),(985,3416421),(986,3481957),(989,7969898751339095335045),(990,3137877),(991,3481959),(992,135252682432678),(1000,22951485447),(1001,657604719426961424),(1004,972865490711134341),(1005,227057339220018),(1006,1148557008905445536),(1007,864775251229179968),(1010,3449209),(1011,1144019871287582878),(1012,9224227824150619873437),(1015,14611406761470401724448),(1016,107598382910851808959569961),(1017,126034354072493372836585513),(1018,1026930674324283433),(1019,51177427936563469212387987540404125700),(1020,51177427936563469212387987541813526534),(1021,16711999704),(1022,1117012568181407864),(1028,13134550210374361653293),(1031,108312164229252),(1035,9150490392949844803720),(1042,252563344724350999821138575364),(1046,1116976830361927800),(1051,1842008533156159492),(1057,972861642218053641),(1061,9297974247152385785886),(1062,127008761233574),(1067,1153060608667254845),(1072,113263121064087),(1076,711649014467035166),(1081,107598235332395619991330857),(1086,125359158239381),(1087,1148557008569901229),(1088,1261043631469527048),(1089,9150346256868162322580),(1090,127008761233577),(1091,136905171460322),(1092,1148550411634622633),(1093,127005539819679),(1094,9224493560170953719986),(1095,9335174030110769299656),(1096,9408979020804116619421),(1097,544994935452770340),(1098,1148557009912176828),(1099,631425893227580086235621040293),(1108,519972560380954587627480715107343937142788),(1115,1148546559786713238),(1120,13221437460),(1126,484579372508127609298420768501293839138852),(1131,6235720159176139391109),(1136,1035937877538168884),(1137,9445881516151260635312),(1138,1144039663100477509),(1139,14905541226988472623148),(1140,1121523316177813670),(1142,9408979020804452499637),(1144,1116972980930379896),(1146,99517144924293),(1148,9371972920119112179817),(1152,8377506696045471127375633451204612),(1159,1153027619291398303),(1165,1139514621720789020),(1173,6678423998696555806748),(1175,13208337187768711503919),(1177,1071983720075411622),(1184,22952075337),(1185,22952075343),(1186,360305564053569544),(1187,135252682383510),(1188,846776247090651269),(1189,108313439240333),(1190,869294245831483545),(1191,3383639),(1192,2810185),(1193,7564052382712138514580),(1194,58337681405923517195878537),(1195,130857387319462),(1196,2810137),(1197,17593863946260),(1198,1153061709319864540),(1199,128655814025388),(1200,3383679),(1201,130304208306228),(1202,572017630178050079),(1203,1148557007965921468),(1204,9445602264932722991264),(1205,56631627579465),(1206,50582233055252),(1207,6174588948),(1208,945824577910286286125187735596),(1209,141295700869184),(1210,1148557009375428796),(1211,1148557007965921461),(1212,23018995744),(1213,69825095778336),(1214,572017631184797728),(1215,23018897428),(1216,4698177556),(1217,2941271),(1218,140198873915542),(1219,140199679221910),(1220,3416405),(1221,2892117),(1222,414375150746861588),(1223,188572418834464),(1224,6174588960),(1225,19647332235247982129446932),(1226,7084351434311667490839),(1227,32039965665502439602839556),(1228,3137857),(1229,7121168378863580069916),(1230,19948382936384840604368900),(1231,57429843203460139597349006),(1232,9261116804849248575636),(1233,135802303979668),(1235,1053948428160475305),(1236,9445818439364976648352),(1237,141303955849280),(1238,2040024),(1239,13134635780416750518308),(1240,9445872508951536042172),(1241,17181909208),(1242,103366241001619),(1243,9445818439365111021737),(1244,846776247359185044),(1245,9445881516151260184751),(1246,9445872513898734166197),(1247,628948804001824278571969134742),(1248,8412688185645274931336),(1249,140200484683926),(1250,104464947265671),(1251,106114214781063),(1252,1035953266741813289),(1253,7305671843998910709895),(1254,1080990362527146085),(1256,77380587561800835915980974),(1257,8412688185645274824836),(1258,1108012517093875847),(1259,9445872508949925167261),(1260,77380587633867216986079252),(1261,1535756613347213332),(1262,306273915075067924),(1263,3984965149814424109076),(1264,3837377684774584614932),(1265,950352440175247492),(1266,130857387475110),(1267,139100368904340),(1268,104465350074518),(1269,140203437580460),(1270,17114833145),(1271,1153060605445120093),(1272,544971293066657824),(1273,8412616116501197168692),(1274,732949363142068955020605325318),(1275,8120729620),(1276,3383655),(1277,210015244476478),(1278,89464347812967061796225029),(1279,9445872508952140095664),(1280,140199679279254),(1281,1040442026653720711),(1282,1144045712428294318),(1283,9445872508950126370985),(1284,3383318),(1285,6174277654),(1286,5368971286),(1287,27717517478),(1288,103366241173637),(1289,1085473624411127944),(1290,1143998428126150782),(1291,9445872482559699689625),(1292,12617949317),(1293,9150490359409638965264),(1294,7969754636151019479173),(1295,572024227247677462),(1296,1441221704109391903),(1297,31435465871218028161794056),(1298,3837283095438648672264),(1299,6936846558870360396928064763772932),(1300,125906229502109),(1301,186923755315220),(1302,1139539361270243502),(1303,991302),(1304,1139539360733315220),(1305,1080973869852729385),(1306,12148048020),(1307,74960079298658000182648982),(1308,1139536614974398660),(1309,1139539361270186141),(1310,107598235332395619655786537),(1311,9076852026094377943188),(1312,23622582301),(1313,1126026915603955899),(1314,1531353631047827548),(1315,3514711),(1316,139100368904339),(1317,89464348029142593159110694),(1318,9408893424369824768150),(1319,139100368904325),(1320,6174195732),(1321,22817447965),(1322,17181909223),(1323,107598124629397786098835497),(1324,9445818461905300488349),(1325,12544812900801583775764),(1326,22884876320),(1327,1153054011731607725),(1328,140204578291884),(1329,99437875234398051556966408),(1330,9445786914166779666589),(1331,186923755470921),(1332,98966515687445),(1333,193528072994848),(1334,1787965337157812228),(1335,71949455215083623415715913666717360164),(1336,414348759582031892),(1337,67102393593621030745907350),(1338,10330361346455935041553),(1339,1026930678283411508),(1340,89464237222577360865640456),(1341,74960817064825511073480744),(1342,12617949348),(1343,106115557138606),(1344,8634116660276118233255),(1345,1080989261941514281),(1346,14610298737421724516418),(1347,864795044452089920),(1348,7084401004151520624668),(1349,17249067257),(1350,17249017982),(1351,131951864520725),(1352,463926291855622166),(1353,99517749108884),(1354,1387137825643986969),(1355,3481929),(1356,66497856775238581375606917),(1357,10330487447245501399045),(1358,1139536614974136484),(1359,22818627604),(1360,105563585519641),(1361,210015244238899),(1362,1139516820744937641),(1363,18858147860),(1364,22817644612),(1365,1751936540138848260),(1367,27985149972),(1368,4698054685),(1369,22817251348),(1370,2810165),(1371,13355417620),(1372,2801863),(1373,141304157642945),(1374,138555177222208),(1375,462838519510496423441706004650627793494037),(1376,141304224751680),(1377,43985162993686),(1378,6174277652),(1379,50581897388057),(1380,63475173286816934754680979),(1381,1040437078246555688),(1382,1387176309222187028),(1383,1026924081684324520),(1384,23623639120),(1385,135253286338695),(1386,9150431836805820104824),(1387,1144046262788087982),(1388,314470321470415540720478142508),(1389,12654934849062871531528),(1390,1837526928325197890),(1391,9445786914166779674781),(1392,9445786914167584972945),(1393,8634058124478226407589),(1394,135252682358807),(1395,138001327235220),(1396,12544939030727940808772),(1397,9445818461905300717728),(1398,1035937876733272169),(1399,2809977),(1400,8121024534),(1401,9445786914167584981137),(1402,75564874335441879278280861),(1403,614083549154545128489636921413),(1404,140200686010534),(1405,1108012517093662791),(1406,66527433555988),(1407,11363649242107861958661),(1408,9445872513900143747260),(1409,7748348669620493910163),(1410,131954817949767),(1411,9445872482560035258516),(1412,9445881518900173889726),(1413,124807187701924),(1414,9445818461905300660384),(1415,247610980104290664207699984388),(1416,1080989263015518249),(1417,77380587570812985120686244),(1418,1153060607526084765),(1419,1031423832416747653),(1420,135255970693295),(1421,135252078354582),(1422,4685968426419525910560),(1423,9335183033458511675542),(1424,13208364209916567396390),(1425,127006345175190),(1426,9076816013242291151026),(1427,1153027619224289430),(1429,16980582641),(1430,1612345298226061350),(1431,66796988920401885345120297),(1432,76775866397561095762133140),(1433,140200686035094),(1434,9408924973760431792305),(1435,9224480046619869487251),(1436,85772108734599),(1437,136901949825159),(1438,1139539361538744494),(1439,1148550411634647209),(1440,106114013454486),(1441,972865491113812116),(1442,544971293200875552),(1443,14831239188),(1444,140199880548505),(1445,125355601207437),(1446,136901949825174),(1447,2097401),(1448,1153027619291521184),(1449,633901773306308479369782558880),(1451,77380587620352029118341288),(1452,27984953364),(1453,9445881522749001416894),(1454,77380587534779238151790760),(1455,1053948428160475281),(1456,869298093987987519),(1457,1153060606586691772),(1458,6896281739058151410905390025973766),(1459,22818234436),(1460,22817759300),(1461,23623065632),(1462,106115690905630),(1463,633901773896658352168154661036),(1464,1153060607593251003),(1465,32038784983802034472189980),(1466,1153061709319749791),(1467,981897982156210240),(1468,1144034165945630846),(1469,9408979023552426025150),(1470,210023566270574),(1471,13208364209916567371849),(1472,22817767491),(1473,210015244132399),(1474,1148557009039663292),(1475,103366241058964),(1476,4021795574921199894572),(1478,107598382910851807147368453),(1479,262470492148165809933201719312),(1480,12617949332),(1481,13208364209916567396425),(1482,1603340298196131876),(1483,1139542110049312935),(1484,115461750888668854173556846),(1485,13208337187768711176199),(1486,1261030437799796741),(1487,1026940575633997924),(1488,106115557138460),(1489,139101174407316),(1490,3088665),(1491,214020291209609472131673714381322180278170208276889604),(1492,1148557008368713906),(1493,139101174407332),(1494,1135013221117378686),(1495,869294244891902078),(1496,2150158270771006118223683948429316),(1497,4021809092317285990449),(1498,25636626539),(1499,210015244263483),(1500,141304359002176),(1501,17248010304),(1502,14094897809210108141600),(1503,108312969494662),(1504,905332389907071057),(1505,1134976378819821592),(1506,92919739654279),(1507,210019539738746),(1508,9371702663459204046949),(1509,188023401160726),(1510,1107989973884387367),(1511,14905446628855839596585),(1512,1108018014988288175),(1513,1148557009375109293),(1514,1153027620096835743),(1515,3837337142482669436936),(1516,3837283095438514454536),(1517,1080989268317249641),(1518,63473212927219888730776961222961381420),(1519,9335169515514481582200),(1520,1950081180787482629),(1521,76473266007791356970631325),(1522,210022760964218),(1523,5192923330552536321862138697662652),(1524,9150670547930928717944),(1525,9445872508951535780027),(1526,6936696433977169379421),(1527,131954817769489),(1528,210022760964158),(1529,1148557009912430780),(1530,1630329),(1531,1085496166010273969),(1532,131956026753228),(1533,9335178522162772680869),(1535,140204444623064),(1536,1144046262788169902),(1537,23958618180),(1538,13208337187768711651407),(1539,108211847831768195333218336),(1540,1107989973884592297),(1541,2793593),(1542,210015244632155),(1543,14631461015),(1544,13355901049),(1545,51177164272668075623400114352306708486),(1546,23622852637),(1547,846776247694631065),(1548,9445881522748464644268),(1549,9445872513900143747292),(1550,1139543212580937888),(1551,235304012070974),(1552,6678478043542895001628),(1553,1585317651537240096),(1554,178283313818643190094904737796),(1555,56631023444000),(1556,23622950944),(1557,23690420328),(1558,9408979019154983493822),(1559,27984830493),(1560,1946337300),(1561,10133676052),(1562,2147721236),(1563,2793494),(1564,1441187619047546897),(1565,4362313748),(1566,6678527591384127406120),(1567,2801815),(1568,846783026726185151528656117764),(1569,122610379243678),(1570,8412530547011919970436),(1571,869294245160321064),(1572,53199193144132843315724369),(1573,14831321108),(1574,43984827621405),(1575,193519415730207),(1576,1121494175495479449),(1577,129757876101284),(1578,1153054011597127761),(1579,5903665252851260727429),(1580,129757876101316),(1582,1121523316177813639),(1583,139104933036273),(1585,136905171460325),(1586,11806488200064943775769),(1587,3837386693623442341908),(1589,96768365756551),(1590,1261043631469543444),(1591,306277763567206420),(1592,3375225),(1593,9076870067985174880457),(1594,67),(1595,1031427680908943508),(1596,9445881521099398504670),(1597,8449626707038980866180),(1598,1148557007965921437),(1599,77380587593311188625367193),(1600,9445881516149314142367),(1601,96768365895815),(1602,9408979023553700946079),(1603,4501446939737518915604),(1605,8892091843135501639816),(1606,633901773564436797811642835076),(1607,1139543212245663908),(1608,792726454291079303),(1609,628942455813101224312129699972),(1611,1080990362929848399),(1612,9445881522748665929948),(1613,127008962543780),(1614,1139536614974169261),(1615,23690272841),(1616,1153054011597381808),(1617,9445818463005751771311),(1618,14832050244),(1620,8120746006),(1621,127004935749768),(1622,4464580475937112850449),(1623,1040457421158686853),(1624,1148557009375502556),(1625,127005539770518),(1626,16711753881),(1627,135255165288598),(1628,9150292209824074612856),(1629,9076838540037259051142),(1630,1108016365720354966),(1631,7969898756287098986646),(1632,851275448671568008),(1633,11806470185666434523184),(1634,1787985130246430726),(1635,810740302977540228),(1636,1148515772655722646),(1637,125906229469332),(1639,1144046262788145329),(1640,1031427681311695017),(1641,5192923329041194579903115133526173),(1642,1085494515534733448),(1643,127006345150630),(1644,136904701452441),(1645,8818579613908676976836),(1646,1108016365720871081),(1647,3557023773),(1648,1148548762367180998),(1649,1148550411634393254),(1650,887308094182588581),(1651,71335072983966311997833381),(1652,8707894651363075195048),(1653,76473745654667421699965096),(1655,886453928013460644046087454726),(1656,127008962560169),(1658,9335137998564367016093),(1659,138551888052305),(1660,1950072384023330824),(1661,1080990362527146057),(1662,571992890830921759),(1663,77380587633866128682901678),(1664,6973648475517619445893),(1665,8120426521),(1666,12027736547755672788998),(1667,69288565126371709874699922422316285972),(1668,5132034008152693178367945173344406),(1669,9335183033457907671190),(1670,792726454291062919),(1671,1031423832416788613),(1672,2832539047179527648922743703805751498344997014),(1673,74357276694911356073320595),(1674,1085498366040055973),(1675,1107991623152033961),(1677,178283314408939000453610389508),(1679,99517144965253),(1680,7969754634501483577489),(1681,815244452427899013),(1682,23624032417),(1683,614083547715482909155910680592),(1684,6107168788),(1685,614083547715527965501539106936),(1686,9445872508952139899081),(1687,262470492037476332790507159556),(1688,1237113),(1689,1477237857684365380),(1690,9408978994412616089624),(1691,860283747437953188),(1692,9445872508951535943856),(1694,9445872506201078988956),(1695,11363649242107862130708),(1696,571989053166296435671879008280),(1697,96768366002309),(1699,8744747577974843482260),(1700,71939720383737310022566057),(1701,30226798274494133749325845),(1702,17594266624020),(1703,35736208482324),(1704,163423802254450953630540414980),(1705,9187532495485310148758),(1706,77078245480485830585467052),(1707,2150158270770895451292580360273924),(1708,8707894651362471149736),(1711,130857387729065),(1713,544992735690924057),(1714,5903665252851260653701),(1720,104464746012825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cce46e841f1091 0x127c29483c30ce1 0x2edc16186d50932 0x106c10d86d48787) (w 0xe4466287168e6b 0x1cd43ad849f0ce2 0x2edc23983c3048e 0x25843f687110e66)) (q (w 0x137402387eb0f4a 0x2bc431587e1129e 0xf0a39bc5090a02 0x32b403943c38592) (w 0x2b7439a86c31012 0x31d4297841b090a 0x1f8c3d987ed0e22 0x140431587e113f2))) (q (q (w 0x1b0c360821c8e7b 0x19c40e5839100e6 0x1d6c24c849f0a52 0x1ccc5db83c30e7a) (w 0x1e944b087ed0e22 0x253c26e80470fd6 0x1404578862b0fc2 0x87663a87370a12)) (q (w 0xe2c360c611066d 0x127c31086710ad2 0x86439a875b117a 0x12040878473048e) (w 0x253c26e80470822 0x202a39bc961176e 0x14a40e588c30a7a 0x17439e875b0932)))) (q (q (q (w 0x29dc5db83c30e6e 0x1c4463a821d1166 0x1fac3d289610fda 0x11c208848107ea) (w 0x18ac3f0894f09ba 0x100429b850115e2 0x1f5411d421d87f2 0x8ee161871f0eb6)) (q (w 0xbf239bc41f10bd 0x21d239ec73717a6 0x2f0c39b873d1692 0x8ec39ec499189e) (w 0xcfc661423b98ea 0x31d438f825d0c7e 0x1ccc11d873d04bb 0x8ee02389f9021e))) (q (q (w 0x8ea31fc33f0fb5 0x1e943f687110e9a 0x253c26e84810fd6 0x1404578862b0fc2) (w 0x8741fc84010a12 0x230c046853c8477 0x14f620882cf1016 0x313c43285971185)) (q (w 0x9744a18499117a 0x14f446488c7129e 0x87411d88b314ee 0x14dc20083f90e06) (w 0x1fb4388874d0266 0x12041fa87eb0f4a 0x18ac3f0894f09ba 0x876284850115e2))))) (q (q (q (q (w 0x1d4c36b80030235 0x19ac24f823b95ba 0x31d441786f70c72 0x11c208848107ea) (w 0xd8a12ec6670a02 0x25041fd84130866 0xd8e0238481129e 0x31d41e18a2104b9)) (q (w 0x188c27585010902 0x224441c453d9056 0x20f4410853d107e 0x25843a688291062) (w 0xd8c28487eb0f4a 0x1fb4388894f09ba 0x31d4578862b0fc2 0x120463a823a8a7b))) (q (q (w 0x15143ac423b8a02 0x1662100c4030402 0x14a40e582010036 0x288411d89430932) (w 0x1fac3d2874d0786 0x12042808363008e 0x1f844b0894f09ba 0x2bc431587ed0e22)) (q (w 0x1ccc45943c398ea 0xf0e29e85090786 0x12fa2a2c10f0b85 0x8c6278249059e) (w 0x1d4c11d87790036 0x14042408c750e26 0x2d2420f88408b33 0x12646278bc30e6e)))) (q (q (q (w 0x170e28480470b32 0x22f429989630a8d 0x170c2cc88bb1286 0xd8c29e83c30a8a) (w 0x1c440998c75043a 0xfd43f587a50fda 0x1f844a784dd008e 0x8762848af10c56)) (q (w 0x20e21e1c49f0eb5 0x14dc5ae853d8d2a 0x13fc414883d1742 0x7c446645458a12) (w 0x155c2de8ad9090a 0x86c1cc41f18a5e 0x18f40f88b210ce2 0x14bc06581170fb6))) (q (q (w 0x2b743ad87410d62 0x1404023896113f2 0xcec591885283e3 0x14a433881ab0716) (w 0x7c44a18499093e 0x253c26e8961021e 0x14dc1de850909fe 0x1db41468b988437)) (q (w 0x22f4338838b07b6 0x43c0f88943093e 0x13fc4a784dd12c2 0x211c1bd81db077a) (w 0x86c11e88c70a12 0x1c440998c750a8a 0x1e943f187b30fda 0x2bc431587e10fd6)))))) (q (q (q (q (q (w 0x20f469a883e83e3 0x76c19d421b9052 0x12161d383308677 0xcec42e897710bd) (w 0x151663e88468677 0xcec2e1c8c71192 0x10041fc81f10436 0x120427f81330a6e)) (q (w 0x1db20f8c21d0a12 0x250c4118833074a 0x31d45878753022e 0xcb219dc23d021e) (w 0x6c122821912be 0x2eac51481ed0676 0x20a4418883d1042 0xbca19dc23d021e))) (q (q (w 0xe6434a828d0536 0xd0c5cc83df07b6 0x19ac05781ab0716 0x80442585290ce2) (w 0x250c24c849f0e76 0x100c3a981170ea2 0xef4023810f161e 0x1d6a100cc7509ba)) (q (w 0xe2c338849f0aae 0x8c1228219065a 0x43c5d082010036 0x80626e804718ea) (w 0x2e641d285b10ed9 0x250c24f8865117a 0x43c5878753022e 0x8f445d84dd008e)))) (q (q (q (w 0xb040f58a1685e7 0xbcc00d80230492 0x804463884706f6 0x11c4b08c750676) (w 0x25320f5c94f09ba 0x43c1de892b05fe 0x86c2e1850915e2 0x8740f8836303d6)) (q (w 0x1c44578813318ea 0x13743f587a50fda 0x13fc31587e1129e 0x7ae28485010902) (w 0x22fc496841f10a9 0x136428481eb106a 0x18ac3f1898909ae 0x1ccc41541eb8266))) (q (q (w 0x8063588adc83e3 0x15a210ec23d163d 0x2f1c19842f3846a 0xcc219dc6010c72) (w 0x34ba1b1c23d12be 0x143607985050a1a 0x170e00c801f0491 0x24fc381c2ff1401)) (q (w 0x164c2c887da8e27 0x1cee39b883e8e67 0x43c389810f0e06 0xb1616287168e07) (w 0x1c4e0f7835b0629 0xc5412483bf1545 0x163400d80230626 0x163626c87130902))))) (q (q (q (q (w 0x9f60f7827d0629 0x1c5a1cac63d0729 0x119239ec27d1706 0x19bc24f873f8c76) (w 0x20243af475d8ce2 0xc4c18a82490bfa 0x1d741cb871703de 0x1f6a1cbc3950e7a)) (q (w 0xfdc37a8d4b0c76 0xfaa39ec0e507f2 0x16821f5c02107f2 0x1d9418a87798506) (w 0x1c441cb47d583ea 0x25843d987ed0d76 0x262426b84d90902 0x11c3588a6d0fc6))) (q (q (w 0x18ac3f0894f09ba 0x11c63a899d15e2 0x18ac3f0894f09ba 0xe941ef439795e2) (w 0x10cc20a89f49047 0xc4c17d839690e3 0x1fb435d81f50802 0x18ac3f1898909b2)) (q (w 0x1cd428283609123 0x1aac37f873113ea 0xbe414e827d0e2e 0xc4c18a82450492) (w 0x1aec38881f30036 0x253c26e80470fda 0x13642408af10fc2 0x18ac3f1898909ae)))) (q (q (q (w 0x3cc0d8899c8d57 0x1cc60648c751482 0x20a20f8c1f11165 0x250c4fa489f9746) (w 0x1b3c36987150e02 0x1cd437f89f48d9f 0x14a2369c2450e2e 0x2e3c3388701832a)) (q (w 0x155e4a189410aae 0x1c063ae84990e01 0x27d437e87050e2a 0xe5436982cb0aae) (w 0x2e0c28386cf0236 0x170c12284d316d2 0x113c00c8021003e 0x1fb43888c750e62))) (q (q (w 0x1fac3d287e31312 0x13740238961176a 0x32431287e1129e 0x155e09981eb15e2) (w 0x170e4a189410ea5 0xce631e83390cdd 0x91c47382a90ce1 0x1ce42198b8306c2)) (q (w 0x2b743ad871f0daa 0xce42838501176a 0x104c45480508d9f 0x170c19c86cf093e) (w 0x7bc1cb82fb0622 0x1aec3888c7503e6 0x253c26e80470fda 0x140426c8a5315e2))))))) (q (q (q (q (q (q (w 0x262426b88910a0e 0x1f844b08bb50fc6 0x1aac1cb40518c4a 0x14418982fb0b1a) (w 0x1aec3888c7509ae 0x2ed43f189890fda 0x253c26e804712c2 0x14657886250fc2)) (q (w 0x2ed4283870115b9 0x65423d875c872f 0x134c29385230b1b 0x394002899d072e) (w 0x262463a805101ee 0x2ed43f587a50fc6 0x253c26e804712c2 0x155c57886250fc2))) (q (q (w 0x14cc67040518266 0xe3c1e345578b8a 0xbe41858717179e 0x1bd439284ef0fb6) (w 0x29b43568b0f082a 0x31d40f981f5133a 0x9221c7c0470902 0x2f3c0db8871184a)) (q (w 0x1a9435687170dfa 0x11c63a899d14da 0x13c4166811a8d57 0x1b4c36386af08c6) (w 0x2f3c16783bf078a 0x6c1228249053a 0xc4c18a82f90d56 0x120463a8713071e)))) (q (q (q (w 0x1c7c39242cd808e 0x9ea1c7c413082a 0x9ee209838f0e3e 0x30621dfc61f066d) (w 0x8f44f54463847a 0xb12357c3bf0d57 0x168c2a742c58596 0xa7461282448597)) (q (w 0x31d45368717058a 0x1b3e61289f48d8f 0x8f445d8b0d1221 0x105421983ea8e03) (w 0xa94153819c87d7 0xa8414f819c854b 0x1bcc38882a50486 0x1cbc3638242853f))) (q (q (w 0x1c1411042a198ea 0xa96209841508ca 0x135c26c8481161d 0x13bc19f8772854f) (w 0xd64399827a8d8f 0x148c2808c130616 0x10bc1fb8249189e 0x13740238c750866)) (q (w 0x32c44924735929e 0x21c6498890d125a 0x13fc448c00515ba 0x31d439a84d309b2) (w 0x26243f686bb0e22 0x11c3f587a50fc6 0x253c26e841315e2 0x9ea39ac62b0fc2))))) (q (q (q (q (w 0x1bd415282fb04c2 0x187424242a587ee 0x1ccc46a891905ee 0x31d415288a99262) (w 0x2362152c047021e 0x249e46e88d11932 0x91c15285010a45 0x1fb43888433085e)) (q (w 0x2bc426e87eb0f4a 0x18ac3f0894f1282 0x31f449642a58e6a 0x10ce498885511aa) (w 0x136427f800515ba 0x31d439a82a509a6 0x11c3f1898914a6 0x253c26e841315e2))) (q (q (w 0x304a152c62b0fc2 0x10bc6278529078a 0x13621e2c04718ea 0x31d427f83c51122) (w 0x134a1e2c413008e 0xf161e287358ec2 0xbec13d863f0621 0x1426c838f0dea)) (q (w 0x104c280850715ba 0xf14454873504f7 0x1aec0878c75054a 0x26243f587a50fda) (w 0x2bc426e80470fc6 0x18ac3f0894f1282 0xf04298876e854b 0x14a43a8875506b2)))) (q (q (q (w 0x126424f84030622 0x166400182fb1286 0x1bcc388874d059a 0x1fac3d287ed0d76) (w 0x1f844a784dd008e 0x141c2808af10c56 0x13fc152887109a2 0x2c3c3af89fc859b)) (q (w 0x1f6c2e18724871f 0x1ce41b0833f0e66 0xc4c3ac875703de 0xc17d84030622) (w 0xe9c1df433f929e 0xa74369893111aa 0x91417b82f90432 0xe3c0f9827d0626))) (q (q (w 0xb3419f8b0f0ebe 0x1c440878c7509a2 0x262452987ed0d76 0x253c26e80470fc6) (w 0xa94578862b0fc2 0x267213ec5070a02 0xcfe3f782cd8376 0xd8653687eb0f4a)) (q (w 0x32407b8a6d067d 0xcfe26e804718ea 0x1f844a78af110e2 0x136427f87eb0f4a) (w 0x18ac3f1898904fa 0x90c14f8220871f 0x1c4417c830d02ca 0xd141a1819c8487)))))) (q (q (q (q (q (w 0x1bcc12187db0ee6 0xc34130876e8487 0x309412382490442 0x267412181950372) (w 0x29b437480070e22 0x31d406486a50dfa 0x250c24f84a10e4a 0x137402380c90d5a)) (q (w 0x1b3a0cacc75129e 0x29b417c830d058a 0x90e63a86a50dfa 0x9840ce81b905a1) (w 0x1dcc1a2834304be 0x1c844ce82430fb6 0x324356872514da 0x250c250819518ea))) (q (q (w 0x141c7843315ba 0x140413e84d901ee 0x1bcc3888c7509fe 0x1f8c4c48a530fda) (w 0x1f844a784dd008e 0x6561528af10c56 0x3dc587847b0a45 0x65426b84d30192)) (q (w 0x26243f587a518ea 0x253c26e80470fc6 0xa94578862b0fc2 0x230a0cac13300a2) (w 0x232445d88c71962 0x91410c87030487 0x1fb400c801f0e22 0x4cc3148af1089e)))) (q (q (q (w 0x7ac28484ff00a2 0x6c46114247832a 0x31d41f5899d161e 0x113c02380210192) (w 0x1e9426984dd0042 0x1fac3888989129e 0x2bc43f687e30fc2 0x6540f581330c56)) (q (w 0x24ac4234195848e 0x13740108272848f 0x1f844c4894f09a6 0x31d43128af10fc6) (w 0x1374023873084bf 0x1f843f5894f0f4a 0x1f52130c62515e2 0x100417d86b10f9e))) (q (q (w 0x135c26c83130a0e 0xd82139c1f518ea 0x1f844a784dd008e 0x9f663a8af10c56) (w 0x13443f887790fe5 0x31d400287cf0a0e 0x1374578804704e6 0x1aec4c487e1129e)) (q (w 0x18ac3f187b30fda 0x92415189f4853f 0x187c3558a6e8547 0x76c52c42a591be) (w 0x8f441f885f1272 0xc3c15282f70d5e 0x292c13c82830432 0x341405a88930906))))) (q (q (q (q (w 0xa8c61281b90a4a 0x1aec388810f133a 0x1bf43e7876303ea 0x2eec63a80470d4a) (w 0x1fac3d289f900a2 0x9f463a800514a6 0x11c13980f701ca 0x1f844a784dd15e2)) (q (w 0x1ecc5ca87ed0d76 0x134c1fe8a6703ea 0x1f8c4c48133053e 0x882028c1950c56) (w 0x11c13f87cb0df6 0x2e34122852f053a 0x6400f85950a56 0x4cc2838509089e))) (q (q (w 0x2bc402881eb032a 0x1f8c3d987ed0e22 0x18ac3f0894f09ba 0x1004130844e816b) (w 0x65409980b509a6 0x1f8c4c4805103d6 0x98412f40518c56 0xd5c20c8b12816b)) (q (w 0x1bd20cac5a31362 0x1220f5c3f7082e 0xfc12240498082 0x12602484e3008a) (w 0x2dea110c031198d 0x1f6a122c61f074e 0x2dd443342618616 0x7bc1af831484e7)))) (q (q (q (w 0x14cc2e2856684fb 0x18c221427f8c3a 0x4943cd4283882e 0x151a14fc11f053b) (w 0x38c28642a38c12 0x840f58824854b 0xb462d88212858b 0x9da186c23d0741)) (q (w 0x8f41cf4277847a 0xd1611e88968687 0x28fa1afc23d0ed9 0x8f45324361847a) (w 0xe7e11e8a3a871f 0xd9a1b5c23d06d5 0x8f43b84367847a 0xefe11e8a308743))) (q (q (w 0x2c321e2c23d15bd 0x8f43c643eb847a 0x113e11e8aea8867 0x2cf2241c23d15c1) (w 0x8f451644a1847a 0x14ae11e8b308a1b 0xec2298c23d116d 0x8f400643b1847a)) (q (w 0x165611e8b52801b 0x27422ccc23d15e5 0x8f45af45c3847a 0x4611e80108c7f) (w 0x23b2009c23d0025 0x8f45f346a5847a 0x178611e85e08d5f 0x1a3a367c23d17ed)))))))) (q (q (q (q (q (q (q (w 0x8f459a468f847a 0x1bee11e8c1c8da7 0x296237ec23d0fb9 0x8f467f4703847a) (w 0x1c9611e89a68e43 0x2f8a398c23d19a5 0x8f40d34733847a 0x1ae611e86b8834f)) (q (w 0x354a39ac23d15c5 0x8f46844739847a 0x1d5e11e8d548eab 0x2a023acc23d1a91) (w 0x8f40f34761847a 0x1db611e8a4c83cf 0x34423b7c23d1a15 0x3244ce423d847a))) (q (q (w 0x29fc190477198ea 0x1de608e879a8ee7 0x1d5a3c6c1290659 0xa9426c47579632) (w 0x1f76009879a854b 0x3400980110f55 0x14611c80508fe7 0x21c60288133104d)) (q (w 0xc823b9c2090ee5 0x224606e80e91512 0x20aa44bc0ef118d 0x20fa454c8b31ac6) (w 0x20f245bc8c91ac6 0xb741864897912e 0x153a476c3df07ca 0x1db2495c2070b4e)))) (q (q (q (w 0x19f24afc123076e 0x48c1db89870c1a 0x1c941ed49a58c3e 0x1c924e7c343134f) (w 0xc8418d83450602 0x1a3c4db434586ea 0x3400987748d1f 0x274639283e2936f)) (q (w 0x23b41bc8369061a 0x1a2434749eb8d12 0x13f42da468f86ea 0x23b424981490d1e) (w 0xdd44bb8345170a 0x7544cd43458d12 0x1c9418683dc9337 0xdd41a2836510fe))) (q (q (w 0x81c12d43458d12 0xe7439246b98d72 0x2d424fac3e507be 0x27d41b484a10e4a) (w 0x28b6297853e93fb 0xd5419781a101a9 0x187c3b68277060a 0x1ac402084e281ab)) (q (w 0x72406f88370276 0x3400887dc8343 0xd641ad871a89c7 0x1e6c1b589488fbb) (w 0xcbc09481270446 0xbfc30f83b7130e 0x28ee2e6850c9463 0x1d5e320861f0ead))))) (q (q (q (q (w 0x20e451fc0ef1185 0x208407a8828949b 0x3bc4184a5994d2 0x108422d4a659176) (w 0x294c42844c38986 0x2a061cf866494df 0x21720d0c0ed0341 0x1432518c8791462)) (q (w 0xbfc5c88a930eae 0x11a4114832e8eaf 0x80c10585b50d56 0x293c4ba8a7d0cc6) (w 0x187c17f83811492 0x21c3ba44698c82 0x25d617582588eeb 0x2a24556c6ab1811))) (q (q (w 0x2a2630f82ff06fa 0x2e441be8aad06d5 0x1aac1b589b886fb 0x8a450049b9876a) (w 0x2ab61608b449403 0x2b7e2088cf111c1 0x9da4e2c1251389 0x954570c2d505be)) (q (w 0x39e08980e684ab 0xbec18883591a0d 0x1364200852f14da 0x1426c4ae39312) (w 0x2bce67888d295d7 0xd8a586c20b14f9 0x268e19089a30406 0x2c7e1d983af04ed)))) (q (q (q (w 0x269a594ccf11245 0x43c52849a782d2 0x86e10d882a9663 0x149a59ac11315e1) (w 0x294259ec1ab1856 0x2e4406e89eb132a 0x2cd45184b459236 0x2cd617f8b451463)) (q (w 0x29440878b331329 0x2cd617f8b3501d2 0x2cd445489eb118d 0x2cd659e88710436) (w 0x84023871d0599 0x134c5c084dd0a4e 0x3244c4894f0f4a 0x2bf43f187e10fd6))) (q (q (w 0xb3659a862515e2 0x28c44bb84691091 0x1c7628484ff10e2 0x1c744598545118d) (w 0xb3410d850909fe 0x1c7623488208a8b 0x68441b8a9b09b1 0x20a438e883c8343)) (q (w 0x126456e471d90e2 0x724518c1a10a52 0x1e9426e83e90e3a 0x1fac3718989129e) (w 0x2bc43f687e30fc2 0x13fc28485450c4a 0xb741bb42cd859a 0xb4c16e80d48a8b)))))) (q (q (q (q (q (w 0x1db206ac3a707ba 0xdec1bc8a591662 0xe9c320868901aa 0x358c41e89eb107a) (w 0x1c7618488711152 0x1bf4344837b01a9 0x20ac41e88210c82 0x1d8c68285289153)) (q (w 0x4f400d8837144e 0x137408a86f50356 0xddc42e4a598222 0xc144f5876d0e4a) (w 0x289a1bbcb6d1386 0x8ac54a88d30046 0x219c4ca898505ee 0x31d426c8a5906ee))) (q (q (w 0x1e940878113022a 0x1b8c35d8989129e 0x1f8c3f087eb15e2 0x22a4077862b0fda) (w 0x141c284850110e2 0x11621bbc2cd0e3a 0x116609e852900ba 0x1dc238ec0f70ee1)) (q (w 0x2bf429380f70376 0x137402387eb0f4a 0x2bc431687e1129e 0x10bc22b882e9153) (w 0x2b7400289f707ea 0x13ac29484b50932 0x13742088c750c46 0x270e047845c932b)))) (q (q (q (w 0x20ba52cc3f904f5 0x27dc1fa8a591386 0x6ec0e588070e3a 0x13ac43888a9132a) (w 0x1fb435d8c750c46 0x1f8c4c487eb0f4a 0x253c26e80470822 0xddc578862d0fc2)) (q (w 0x28c46b14995859a 0x1e9426e89950392 0x1fac3718989129e 0x31d43f687e30fc2) (w 0xb341bb862d15e2 0x149c0e1825e859b 0x43c599425f89ae 0x14444c889b15e2))) (q (q (w 0xba40f383dc86ef 0x2bf2316c61f074e 0x76c12340b5816a 0x231a123c12d03e2) (w 0x4b405a4995975a 0x91c4f589949387 0x14240f88af1021e 0x7c609683771386)) (q (w 0x91e42e862d10b1 0x10bc467809108b5 0xdde25a83f50822 0x10ac25484ab0cf1) (w 0x1343ba84e68953 0x21140ed815102aa 0x262426b8a5301ba 0x12143f1832d060e))))) (q (q (q (q (w 0x226c315861f074e 0x220a242c0510c46 0x1e94293862d8356 0x189457e87eb01ba) (w 0x12bc28e46798c46 0x1db228ecb5b0d6e 0x143c5bb476d8d56 0x43c33c84848eeb)) (q (w 0x76c37e448595e2 0x265644d88af108a 0xe9c3b681db0a89 0x76c123454590ba) (w 0x43c2a2868913d6 0x91e028899515e2 0x23642a2c5ab12b9 0x2bc4087876d1772))) (q (q (w 0x177c2e68a808d13 0x91c34488dc8bbf 0x121427f8509132a 0x7c6166805103e2) (w 0x91e578810f0cf1 0x1ac429c86c70fb5 0x104c52c8b64890b 0xddc291427b84f6)) (q (w 0x145c28c8b768a73 0x2b842e685f28cf3 0x197c244836d0a1a 0x1a2632085a90cba) (w 0xc4c1888aff0909 0x22a412f448589b2 0x1fac3d287e31312 0x26e44a3425f8c4a)))) (q (q (q (w 0x2174463861f0206 0x107c44c46c7915e 0x1a1c50347db908a 0x6ac29484b51186) (w 0x151634385449153 0x29b42d884011175 0x6ec08b86630fde 0x1ebc114898510ca)) (q (w 0x37408080fb09b2 0x1db41c188a91106 0x43c63a862308d2 0x11a632084dd008e) (w 0xdfc454c20314f9 0x1f6c234884705fa 0x202a234c10f0d8e 0x1b1e22d81cb0992))) (q (q (w 0x11a24cacd470cc5 0x1e943f1898900a2 0x18943f0894f0fd6 0x97c28484ff15e2) (w 0x11a6166812d03e2 0x81c5c488931229 0x248412d894303da 0x9e449b83b105be)) (q (w 0x8ac28c85d69373 0x261c4c289a50c1a 0x1db22ebc61f076e 0x241c0488c751372) (w 0x14040878051115e 0x1f8c4c4827b0a0e 0x2bc402387ed0d76 0x18943f0894f09ba))))))) (q (q (q (q (q (q (w 0x31d40f8825f08d2 0x2f324c2c2cd025a 0x229413b8b21060a 0x118c28185b90b9a) (w 0x32642a288a30d56 0x43c455861f0d0e 0x2bc431287e113f2 0x144096825f09fe)) (q (w 0x26964c282cd03e2 0xfd426e8411035d 0x1e9a0d7c98909b2 0x40407d83b7138a) (w 0x6ac0dd888310ea 0x2443b68545035e 0x2b8c3ad41af8c46 0x72c29487ef0932))) (q (q (w 0x1a1c64c881111f6 0x6bc27389031a42 0x4b463a8623067e 0x1e9426e8047021e) (w 0x141c28084ff0fd6 0x1aec3f1898904f6 0x137457880470fda 0x11a431287e1129e)) (q (w 0x4b463a81f104be 0x6be4d28985059a 0x16ac12d828f0cc9 0x2164408c68705be) (w 0x261427f810f0eda 0x14240d7884f0122 0x1aec3f1898904f6 0x137457880470fda)))) (q (q (q (w 0x11a431287e1129e 0x4b463a81f104be 0x69a0d7c9a5059a 0x41c3d641a782ce) (w 0x1f4a0f8c82101fe 0x22c04288130606 0x8a43cd427b80f6 0x104c0f582a4859b)) (q (w 0x8c15342a58a0a 0x135c189848508d3 0x7e4187448589b2 0x12c12841f986b6) (w 0x1f4e1838cb28f5b 0x204e2e282df0bdd 0x9da47dc011136d 0x274c4844985873a))) (q (q (w 0x1054126820b0412 0x248c5a08411175e 0x253c659887b09ba 0x2bc43f0810f0226) (w 0x14445882ff0c4a 0x25564aa845c934b 0x10445a081d11212 0x21ec5b681eb07ea)) (q (w 0x44c08884d909ba 0xdec4c4894f021e 0x217c3f187e115e2 0x1424077862b127e) (w 0x269445b88c90a02 0x20fc47b862309d6 0x237c02881af1162 0x142405a48b7835e))))) (q (q (q (q (w 0x4b449f88c90e76 0x21ea05ac1af116e 0x76c0ea885f19be 0xf54641473b91be) (w 0x27d43ce89a5938a 0x217c1bd810101f6 0x37449f8afd0a12 0x2bc4087873b1106)) (q (w 0x237c02888b1016a 0x2d631188b7035e 0x1cee4fa8b270941 0x72429381a115b9) (w 0x22de00d8a268343 0x37407489e710bd 0x224c2ce8754936f 0xc6448b81ed0406))) (q (q (w 0x32cc4918381161a 0x22dc09e489385fe 0x224c42f81bd0a0a 0x136426b84ff0902) (w 0x32cc491893f136e 0x14445888c905fe 0x45408781af11ee 0x26243f686e315e2)) (q (w 0x18ac3f0894f0fc6 0x116448441bd816a 0x188c27581c914b2 0x253c26e841111ee) (w 0x20fc07784d907ea 0x105459488e48a0b 0x358a449c411085a 0x26243d281bd0a0a)))) (q (q (q (w 0x1fac08a86e30d76 0x2bc43f687e30fc2 0x2d40d7883f0c56 0x141617f8cb2837b) (w 0x2d40de812d04bd 0x239668f8a14916f 0x22dc2848737127d 0xcfa39bc1af037a)) (q (w 0x1e9457881bd025a 0x18ac3f0894f0fd6 0x2d40d787371192 0x8ec5e08c4e867f) (w 0x106c5428ae3116f 0xfd4023841111ee 0x140448484d90902 0x22124dcc98909ae))) (q (q (w 0x26e24e1ccb30c22 0x1fb435d87e3025a 0x24419f87eb0f4a 0x24240de89c31246) (w 0x1f844a784dd0822 0x2324578810f0c56 0x14445880b50e6e 0xcfc26c8893035e)) (q (w 0x1f844c4894f09ba 0x6bc458862b0fc6 0x311c44c40b580a2 0x30f20d7c0dd00a2) (w 0x5444a6808700fa 0x2114087810303b6 0x135c438850915e2 0x14431587e31312)))))) (q (q (q (q (q (w 0x6be0288899035e 0x6ac0ed8a411089 0x139c578810f02aa 0x1fac3d288710c46) (w 0x3740dec0510c56 0x6f42848c20867f 0xcfc26b887100a2 0x18ac3f18989035e)) (q (w 0x6be028889b1132 0x6f6415889f1079 0x30a441b849908c9 0x4bc076852916d6) (w 0x3740de833f87d2 0x13743f587a515e2 0x1cde31287e1129e 0x10045138ba31095))) (q (q (w 0x224e5d08c770b36 0x224c46e89e71091 0x224e08781bd0226 0x1d5429781ed00b5) (w 0x20cc4188bab154a 0x2c34282883d1042 0x9d448a405b9742 0x122c01642759096)) (q (w 0x26f433186950b6a 0x16c0898275154a 0x2e8417f8b0d0676 0x1ecc578810f016a) (w 0x1f844b0894f0fc6 0x1fc3cc42758c4a 0x212452780ff08ba 0x9d61fa827511ba)))) (q (q (q (w 0x3fc43589c70ef9 0x213c4838113149e 0x224c13a882f119e 0x10441f4862309d6) (w 0x1f844a784dd008e 0x13fc26c848115e2 0x1cdc26b85090a02 0x6bc31287e31312)) (q (w 0x310402d882a84eb 0x43c13a86cd07f6 0x13741f487b315e2 0x136424087e1129e) (w 0x135c284850109fe 0x18943f189890e6e 0x255445c405b835e 0x7ac1d281d11682))) (q (q (w 0x44c088837b10ca 0x22cc41488c7108e 0x188c27581af00b6 0x10441f48af1021e) (w 0xfd43f0894f09ba 0x135c284850109b2 0x18943f189890e6e 0x9d644287aa80b7)) (q (w 0x9da0b4c169139d 0xd0c5a083550446 0x1cde114878c8917 0x26f23c6cba310b9) (w 0x9da425c37515ce 0x2b8412c489386aa 0x69e08e81a6913f 0x93a4aac64504ed))))) (q (q (q (q (w 0xf6c0a882230456 0x26e61d281231ae2 0xf944e7c2dd0685 0x14243c6440b8816) (w 0x284a3c6c1db048e 0x142400a88590452 0x26124e9c1db048e 0x2a944e289858746)) (q (w 0x4140a489d293d7 0x16c0d7878d01fa 0x4144f580148f1b 0x28dc441885d01fa) (w 0x91c5788509021e 0x6bc02d878d0c46 0x274e28482468f1b 0x21224f5cb911236))) (q (q (w 0x23744f5810313a6 0x1e363c6805b035e 0x22cc0ed89d3108d 0x230c4b185ee93a7) (w 0x22cc37d88c293d7 0x231c0d7805b13a6 0xfec6ab405b8f1a 0x30543ed88ae835f)) (q (w 0x21c402887eb0f4a 0x9d23c6c05b0c4a 0x279c429427587e6 0x279c42847db9242) (w 0xb2c41c49d3922a 0x11941fe88310416 0x28c61fa80210d62 0x28de4198cf11061)))) (q (q (q (w 0x2c3252ccb1f1ae1 0xa2458f4a818a1a 0x1ec4e2822904a2 0x24543cd820b161a) (w 0x29f41018b1e95c7 0x3f43bb850d138a 0x4145718a81020a 0xecc4f44a8181fa)) (q (w 0x942540c1231502 0x2714114850d0562 0x21a41058b0d00f6 0x3f4540887910da) (w 0x26bc13d4a81820a 0x2f6408d84bd0d4e 0x55c0d58019003e 0x220c6a884d10dae))) (q (q (w 0x305412f8add09ce 0x1f8c3d986230192 0x43c3f587a512c2 0x2bc426e804707d2) (w 0x1b34216878d025a 0x16c31287e1129e 0x18b42944019816a 0x188c00c84d9085e)) (q (w 0x1fac3d287e31312 0x18943f0894f09ba 0x663c68af1021e 0xfe42178c4f1501) (w 0x262400c80dd09b2 0x13743f587a50fc6 0x16c31287e1129e 0x31dc4e940198f1a))))))))) (q (q (q (q (q (q (q (q (w 0x2cc13dc3cb06ae 0x12fc2fc819d0a82 0x1dec353839302ca 0x2b7438a811b0dda) (w 0x14a43f784990da2 0x354426881ab003e 0x97c28385011106 0x1d3431180c9182a)) (q (w 0x1f8c3d987ed0de6 0x25845db87eb0f4a 0x137402383e9021e 0x2bc431287e1129e) (w 0x1e3409680b500b6 0x20241e5425f8032 0x19c42de8ad902f2 0x87c59047158a5e))) (q (q (w 0x17fc38a83910cd2 0x46c11d80cb0a5e 0x87e28084810f66 0x1c542de817904f5) (w 0x1d6c10f83930ce2 0x1fbc24c86d10dfe 0x140444181ab0a52 0x2bf426c8481182a)) (q (w 0x1d34028862304be 0x1f8c3d989890fda 0x2edc3f587a513f2 0x11c1f4810f12c2) (w 0x18943f0894f09ba 0x4b405a805b15e2 0x116a0bcc0190f1a 0x1c8442c86630bce)))) (q (q (q (w 0x272c19d82bb0a1a 0x5404882ff138a 0xfd460a884f10ba 0x41457e84d909fe) (w 0x5e406e810301fa 0x25843f189890032 0x43c3c687eb0f4a 0x253c26e841115e2)) (q (w 0x2d402d86250fc2 0x5e628288328033 0x1e9408784150342 0x1b8c3f189890fd6) (w 0x13741f48af10fda 0x18943f0894f0d9a 0x97e00c805b0f1a 0x1ecc4c4852f0681))) (q (q (w 0x20844f3883c84f7 0x136406e8c15067e 0x1fac3d287e31312 0x1f844a784dd15e2) (w 0xaee00c805b0c4a 0x5e431d841b1461 0x258468186a7107a 0xfa405a86250fc2)) (q (w 0x5e40f4877082f3 0x1e94064802109a2 0x11c087878d0fd6 0x18943f0894f09ba) (w 0xaec00c805b15e2 0x7a6480899c82f3 0x6c200888104b9 0x1bda12ec3bd0c46))))) (q (q (q (q (w 0x199c41782ff0676 0x2bc40878961077a 0x1f844a784dd0822 0xd0631184eb0c4a) (w 0x340c088825d03d1 0x5e457e84eb0682 0x6412f82bb07ea 0x25843f686e30c46)) (q (w 0x11c1f487eb0f4a 0x18943f0894f09ba 0x6605a805b15e2 0x18846788ad719b9) (w 0x7a62fc866e82f3 0x7c19685410716 0x2b7c6a8822b1176 0x1ecc21682a511c2))) (q (q (w 0x6444c88b512c2 0x253c26e8047021e 0x136406484d30fc2 0x2bc431287e31312) (w 0x976028812d016a 0x9e414283570479 0x167c56c80b31176 0xe4c338819d0e2a)) (q (w 0x1f340b2811b1016 0x1b5c0ec801f003a 0x211c6a8871f0dda 0x141c2808add0a52) (w 0x22f40d58943182a 0x22e404889c302a2 0x199c311812d04ba 0x1fb4379874d077a)))) (q (q (q (w 0x22d43f587a50f66 0x25845db80511132 0x13740238411021e 0x32406e87e1129e) (w 0x134c27f8af109b2 0x2d431287e31312 0x7600c805b118e 0x136400e833f1051)) (q (w 0x1fac3d287e31312 0x1f844a784dd0032 0x29da00ecaf10c4a 0x1344123401f95be) (w 0x87a059c0511132 0x1ac446181170d8e 0x1fb43a687e30802 0x11c5db87eb0f4a))) (q (q (w 0x1b5c3828091025a 0x25841fa842d15ba 0x270c45e841b13f2 0x22d4578810f0822) (w 0x137400f80b315fa 0x226431287e1129e 0x16c00c801d00a2 0x2cc57e88b7016a)) (q (w 0x2444e188bd0836 0x43c3f587a5025a 0xfd457880470822 0x253c26e801f085a) (w 0x226402d86250fc2 0x7600e801900a2 0x13740d081c904d1 0x2bc400e8829003f)))))) (q (q (q (q (q (w 0x1f8c4c487ed0dc6 0x1fac3d287e1129e 0x6445a805b0c4a 0x1134182889e8033) (w 0x7611589c31966 0x16e58f8a7304ed 0xf1a059c367134d 0xe7c4ca411b8cda)) (q (w 0x184419b83b3163e 0x2b6c26e41a18c12 0x1ac41cb421f882a 0x39407b8047133a) (w 0x1e9426c84dd01de 0x1fac4c4894f12c2 0x31d457887e30fc2 0x8f600c80b50c4a))) (q (q (w 0x91e60d85a30545 0x270a12ecaf314b5 0x7fc189425f8c26 0x267437c835b05f6) (w 0x1446278add1826 0x1aec26883e70032 0x11c3f587a50fda 0x1b341fc83fb15e2)) (q (w 0x1f844a784dd085e 0x2b4437d42858c4a 0x1ddc67887aa854b 0x31c3ec815900f6) (w 0x43c096899d1336 0x140428481eb022e 0x1054273828504ba 0x188c21683fb07f2)))) (q (q (q (w 0x4b411e84d107ce 0x11c20887e31312 0x18943f0894f09ba 0x2b6433840c795e2) (w 0x10c609415991ce 0xf9c38f815906b6 0x10e023841b0902 0x19c42fd86830621)) (q (w 0x1d6c24c849f0cd6 0xf9c5db85010086 0x4b40acc48109a2 0x76c37d425d808e) (w 0x234c490891d10a6 0x1a5463f42859386 0x233c4838903109e 0x320c1d784328577))) (q (q (w 0x219c1a0c9c5178a 0x40407d81b908ea 0x131c441880d16ee 0x116c0d584c90982) (w 0x236442483770a52 0xdde048841107ea 0x21741cbc0fb0f35 0x6ac44186fb006a)) (q (w 0x320c22d84b50a52 0xebe04882e904b6 0x19c413b827915b1 0xe2c1ce83a3072a) (w 0x1e9c4e389c510ea 0x76c441810101f6 0xddc28083af10b2 0xfd431182850576))))) (q (q (q (q (w 0x294c208848107ce 0x1374063825d021e 0x26244a789610f4a 0x1f8c3f087eb0d76) (w 0x2d43128af10fda 0x28da063c23d0032 0x104420a85011882 0xfec1fc84dd0d9a)) (q (w 0x304a12ec48107ce 0x313c29486710782 0x10c3ad8499093e 0xf9c5db8501003e) (w 0x138426e80470902 0x1a541c7886a803f 0x240c467811305d2 0x10e4178907109e))) (q (q (w 0x248448e84990549 0x2032142c75b11a6 0x116440b81c7011e 0x10441fa86231056) (w 0x349401642a589ba 0x20e467a86fb0b46 0xe621bbc83d1042 0x17f417c8aa3125e)) (q (w 0x44c5138023152a 0x106c56e874106ee 0xf9c27f89c3050a 0x10c1528047021e) (w 0x137420885010a12 0x258400f89f909c2 0x97435d87e31312 0x1f844a787eb0f4a)))) (q (q (q (w 0x2d431587ed0dc6 0x1204063862309d6 0x7e00c823d09a2 0x1c8a021c04702b1) (w 0x6bc3ae85fb032e 0x134c1fb86cd0e7a 0x11c002896101ca 0x31e26b894f09ba)) (q (w 0x6e424c847b097d 0x1dfc06385270a46 0x137402380050e3a 0x26244a787a509a6) (w 0x2bf43f187e10fd6 0x31d405a862515e2 0x7e00c801f1ac6 0xc4c188828103fd))) (q (q (w 0x7ac56e82fb0df2 0x140436683fb07f2 0x1bec45540c789a2 0x31c021889b03b6) (w 0x4cc05a823d115e 0x1fb435d8871113a 0x13743f587a512c2 0x211457887e1129e)) (q (w 0x18ac3f1898914a6 0x10e028801f0032 0x148c002858d0e39 0x10c26984d70a4e) (w 0x22740998019016a 0x1e944b087e31312 0x253c26e80470fd6 0x7c578862b0fc2))))))) (q (q (q (q (q (q (w 0x2584335401980a2 0x8ac2ad8918803f 0xccc2c8858f0432 0x2bc43f0810f13f2) (w 0x14400c88a70c4a 0x10c30f89308087 0x1f844b0858f0cd6 0x18943f185ff05ee)) (q (w 0x6600c85910b26 0xf14021c2d306cd 0x3022028c1db13ea 0xc6c549836b163e) (w 0x23c205ac2ff0c36 0x20ea063c129024e 0x21e2099c85b01d2 0xdf20acc86513ce))) (q (q (w 0x65e17f893d0c3e 0x20fa0f5c3f508b5 0x14ac50a885f01d2 0x279c49d41ff81ba) (w 0x97600c80dd047b 0x1d72140cd1f1059 0x25843b886b10726 0x1e7c4c8804704f6)) (q (w 0x30542848a0b0f42 0x141448f88830356 0x3a407980e30502 0x244c12e885b0266) (w 0x374665801911de 0x2643a1883c84bb 0x17e42a084d10d02 0xe2c3378159122a)))) (q (q (q (w 0x2d41b58223065e 0xc6c30d8ccb13ce 0x37451a81ed05fe 0xa9660a885c850b) (w 0x2cac17ccc1510b1 0x1e7c4018285054a 0x1e3c4a78a470f66 0x186c295810f09c2)) (q (w 0x199c1de80dd04ba 0xcb415e8ad684bb 0x8ac4e18cb312ae 0x138419f84dc850b) (w 0x230a152ca470f4a 0x2314463833f9656 0x97600c825d06ef 0x88c19783b5127d))) (q (q (w 0x65c30d831b06d6 0xdf617f801913ce 0x24f4099882d05f9 0x37417f8a9311ea) (w 0x185406b83f08733 0xcbc11583a38a6a 0xe2417e86ab1676 0x28d4549820903fe)) (q (w 0x332c1be83990c36 0xef406e801905fe 0x23244f688c683ff 0x6412e81ff118a) (w 0x9765d1893a83ff 0x23721ccc0dd11b6 0xbfc18d89e706e6 0x47c5d1879a875f))))) (q (q (q (q (w 0x14aa1e2c7df024a 0x10be17f8a9306c6 0xf1651a82090789 0x6f40748ba11091) (w 0xc6c1d7842f078a 0x37417f83990c36 0x1a4c5a741bd8cce 0x6f446288b3118e)) (q (w 0x20b41118772837b 0x236c0998b3315f2 0xbfc06e893d032e 0xdcc54488de8733) (w 0x1f7c415417782ee 0x237c42482fd01d2 0x11d668b8a7e878b 0x2a4c1048177078a))) (q (q (w 0xe6430d8a350636 0x2d3a0bbc0dd05fe 0x231445988c90d1a 0x640ff81bd02ee) (w 0x6f600c823c82ef 0xecc58f836b1151 0x136421d8af683ff 0x1b8c4c484b5026a)) (q (w 0x13843cb878f141a 0x724087804b00ae 0x7b43d98a2c847b 0x29f42ce878f1226) (w 0xe043aa84e1161a 0x1f9c49d84ff0226 0x247c0ff8ac510ee 0x72411e8505065a)))) (q (q (q (w 0x20ec478822909d6 0x6f408180ff020e 0x199c00c83bd02ee 0x128c2fc88cc837b) (w 0xe6661d885a847b 0x6f60bb81bd0032 0x1aac1b582030631 0x23c4114832f076a)) (q (w 0xbfc0cb80ff020e 0x640de893d0c3e 0xa0600c8280832f 0xa041e2ca930ed9) (w 0x2804478428185fe 0xa0408280fd105a 0x303a140c2ff0032 0x24ec30a875709ee))) (q (q (w 0x332c30f82ff0a6a 0x143449d443b8032 0x8ac66b83b50ab7 0xf1400c82ff0876) (w 0xef41c48b9105fe 0xed600c855a8713 0xedc19782231422 0xbfc06781090016)) (q (w 0xed418c43c58c3e 0xf143b68b1b0406 0x187c0cb82810712 0xbfc00c81bd127a) (w 0x82414f8b1a832f 0x107c60b8a3506d6 0x6f630d82ff0206 0xe5433884f10479)))))) (q (q (q (q (q (w 0xf2c0cd819f0d4e 0x1d3437987b31006 0x6cc3cb878f148e 0x23cc0ac8a5109c2) (w 0xcbc1c5883d122a 0xd5c1b5829b0446 0x28d418d80b503da 0x186c17f8ccb13ce)) (q (w 0x1eb409540b5837a 0x88c19781ff0562 0xc5c30d82ff06d6 0x88c4aa415981fe) (w 0x1e6c1f8832f0c2a 0x8f60948b1f07e6 0x20f4140cb2b1071 0x21e459588748713))) (q (q (w 0x283405880a4876b 0xf9c24084650d92 0x19c427882ad0946 0x4d40cd819f09b2) (w 0x1b8c37989891006 0x13843cb878f148e 0x130a052c1b314a2 0xbd46678467081e)) (q (w 0x18d412c89e509d2 0xe2405283b48163 0x4ac01e8b3b0716 0x56453e8203047a) (w 0x43c05a80ff020e 0x6f430d82ff02ee 0xfcc38540a5832e 0x3fc08383bb13c6)))) (q (q (q (w 0xccc114842f03fe 0x199c0528b4d1636 0x65c30d83bd05fe 0x18541118a60814b) (w 0x1e741f983f1065e 0x1a7205ac129163e 0x116c5a782590bd6 0x319c4f0890907ea)) (q (w 0x178c34e41358a5e 0x248c5a7825913ca 0x294209ac917026a 0xd3c05c80b717da) (w 0x116c12c843305ea 0x319c4f0890907ea 0x248a05bc1ed0a5e 0x4d459580b70162))) (q (q (w 0x2b4c02586ab122e 0x2d40958b3b0452 0x29f458681ed0406 0x3fc30d82ff02b2) (w 0xbf2058c10f020e 0xdac3ce8a7d0406 0x2c458d83330452 0x2941be80ff020e)) (q (w 0xef417f8177037a 0x52052c1970c36 0x47c0928869057e 0x2c651a82090246) (w 0x14d430a8651169d 0xbfc18d8ccb0c36 0x1da42268426816b 0x2d431a825913ca))))) (q (q (q (q (w 0x343430d812b01ae 0xd1c28684331632 0xef41938b1f0882 0xbfc549831b0c36) (w 0x65c05280b1146a 0x26841d140b182ee 0x2cec19782230456 0x28d418d82090162)) (q (w 0x65c30d82ff1996 0x2d661d80148163 0x2de0678125020a 0x2e61938d01163d) (w 0x143409acc3b10b9 0x2c05c832f0446 0x33c05b81091432 0x186c17f81770162))) (q (q (w 0x2d2058c0a5032e 0x185205ac10501fa 0x80c29a80d3043a 0x286453e8b0d0212) (w 0x10bc05a81350a1a 0x141458d83330452 0xbfc0bb86670162 0x2d605281970c36)) (q (w 0x42205bc5091415 0x2e60678009024a 0x6f618d850d0881 0x18d412d845309d1) (w 0x19d45a7421d8a9e 0x24fc10e85350c2a 0x186c17f80fd01a6 0xafe1668332843b)))) (q (q (q (w 0x87415f802904b5 0x143413b8289052e 0x6f42828317068e 0xef45a6861b1636) (w 0x344c3ce402985fe 0x80c29a876d04ee 0xa450c8a7d161a 0x2c6c1998229037a)) (q (w 0x2d40588505169a 0xef40cb861b014a 0x284c49a402985fe 0x3fc47882290096) (w 0x641b9894904ba 0x29617f89a28097 0xbc4058c2031309 0x23c41148333065a))) (q (q (w 0x252402580a501fe 0xbfc00c88db06e6 0x2964d58b4e8097 0x261459d823d0255) (w 0x80c30d82ff014a 0x3fc081815914fa 0x2c43cc40a5820e 0xccc1b5822914fa)) (q (w 0x41c0528b4d1636 0x12c30d83af01fe 0x24ea025c02905fe 0x2e447881050e32) (w 0x6446d825d019e 0x29fc4c289e8814b 0x34447840b186e2 0xcb413b822906aa)))))))) (q (q (q (q (q (w 0xd8c4c2860113d2 0x2c45088a7d0406 0x6446d825d014a 0x30cc42440a585fe) (w 0x29fc4c28c088163 0x186c17f831b1526 0x56617f8474816b 0x4240a086330f35)) (q (w 0x33c05c81591432 0x29430d80b1016a 0x34c38582768163 0x2c343cc82030a6a) (w 0x6f45438a1914fa 0x8a458d8b4d0a0a 0xbfc052861b0666 0x5644548362816b))) (q (q (w 0x29430d80b1016a 0x5dc17f80290096 0xa400c83768053 0x12e0e687948053) (w 0x74027c04f04b1 0x2b5c255827705be 0x255c4428635057a 0xccc1828611065a)) (q (w 0x139465f40a58c36 0x29ec067832c8163 0x348c12982570562 0x88c1058ccb0472) (w 0x244c4828b0d0a1a 0x81c54e40b59276 0x56604789748173 0x47608e812111e1)))) (q (q (q (w 0x110a0bbc5c90acd 0x6ec505419780ba 0xb541128258837b 0x89603d88f0843b) (w 0x1ff211ec4bd0ddd 0x9ec3d0425d8a2e 0xbc654e8276857f 0x270217ac48d0819)) (q (w 0x2c2c17842fd8846 0x96c157850d19a2 0x82c04882f184ae 0x21403d879a864f) (w 0xdce601854086e3 0x142460a898b14cd 0xdf65f2888686ef 0x95a178c20b05e1))) (q (q (w 0x260c5c943898432 0xdce1fe83728747 0x189a1d7ccf90f2d 0xed62a58549006e) (w 0x3004233840f08b5 0x108c4f282b3199e 0xf1603f822d1406 0xc84180820304ed)) (q (w 0x178c4f243218636 0xfc61168a030846 0x10ee08380ff0f35 0x116c382841119dd) (w 0x301c1fa84b515ba 0x1efc3cf84d90a52 0x1e3c3c9894f1312 0x277c0fd8b888883))))) (q (q (q (w 0x250c513840113c2 0x72469485070882 0x7b41c441fb8a5e 0x322a1c4c5611522) (w 0x110611c881b1436 0x291c3df88030ce5 0x106c2dd84dd0f26 0x113658d850c8887)) (q (w 0xfca23ac2e91269 0xbc4647808500f6 0xed203dc20b0606 0x241420a891f0a66) (w 0x1694202854e85e3 0x97628c825c8607 0xed2251c3f915d1 0x130e1058c771616))) (q (w 0xdd448284a31226 0x1a040cb83888947 0x1e4c54b8415122a 0x66a0cbc9071796) (w 0x19b82ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008535035191302),(3,1805979735667294212),(5,86871620378757),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,991336),(14,8892371094352428343446),(15,227057674961006),(18,124521868339641412000743429),(19,544758906216522944908151144581),(20,92915846938676),(22,8744783630414584029382),(23,136904701436071),(33,869298643810984093),(36,12618906069084391374855),(37,6235715655576512004231),(39,7600959387707028873382),(40,1153027618821611673),(45,67101803230256677629698198),(61,9335137994713458876569),(65,792726454156796037),(76,136905708085401),(79,887303695062114436),(82,9372067512756603240598),(88,9187383865151929393302),(89,477902285560816614956411887771),(90,9150400305009278091336),(91,2147721238),(92,1139536614974136489),(96,72845455265533977341075596),(99,1116980128896811128),(102,15975105562108967944211),(106,633902378359356468306533163160),(109,272378244514577812723161440294),(112,103367253083034217726754820),(115,1261037034802487321),(117,10330415389651463372805),(120,144294679032498808326202026140991415001134),(124,163423802254450952530827460612),(141,945882908765622169971961856047),(142,9150301217023463555192),(153,1116978479696379925),(154,138548934615060),(156,1261030437329993735),(172,1085478022457639057),(173,972865490711109768),(180,477901681024119831346986328219),(183,9224371956933029240979),(187,9076883578784056729766),(188,9372026980363983503529),(189,27807802878564067291856908),(190,470474342577095557939710771341),(192,995384038536683655),(202,6247616059698279057990599152410644),(203,76170739251832090748837910),(205,10552235702191114149910),(208,42041825401551737672188334547655639188),(210,67101249760377172994998414),(211,549711874266461908909560070291),(212,999895335282401430),(215,262470492037462823644113813510),(219,1441187618040832017),(222,50581897207830),(233,6235715653377287422097),(238,10330361346455935025169),(242,20737073181),(243,77078356160951919358492861),(244,210015244542014),(245,936859236700323909),(248,6678405983748827086872),(252,11363649248705133297709),(253,18361630913939973620068808728677698061785593184262),(255,860287045972779165),(256,32039965665502439132938244),(269,684616416888258584),(270,1085463728806232199),(271,468430990994866184),(272,98967322140813),(274,74959636504734939191738488),(279,9335137995816191828137),(285,17614299415390924500222966156736258054),(286,1535778055367426065),(289,990890882524545076),(290,140204712902849),(291,9445872508951536042180),(295,1035925232752582793),(298,8892168405978568753288),(302,9408956492908697215096),(303,1040442026183803012),(304,15237560097918792671269),(306,2940998),(307,11363649248705133256724),(308,193519348670496),(311,1441187619047604249),(313,77380661434346623453364254),(314,7305671841799350550630),(315,12483674284),(317,1878058226131181645),(318,11363433064927097757716),(319,1148550411634647206),(320,139104932266008),(321,12101532526851450544135),(322,1144046262250971286),(334,1134991228871524484),(335,138548733993092),(336,27038962371691806019827908198121344988148683292676),(337,138004548853956),(338,235852357902357),(339,841829452516177347846678298628),(349,7379458821938318147612),(351,1589827849979469901),(354,17614339972782491530958064045432913926),(357,1139543212245418148),(358,1135000026038288516),(360,76473302878739515617616004),(376,74961850325702863234203719),(377,1108012517094375559),(378,121509458256004),(380,193530153893953),(382,69823878770930476825772167),(385,1085493418036633764),(390,140200686117036),(400,846776247426293908),(401,9335174030111373131952),(402,43984022143005),(403,9335083936124767641753),(404,1139536614974202029),(405,130857387729071),(406,12752044182),(410,2892073),(412,210015244230715),(413,1720513058311422079),(415,139104932495412),(416,92919404109959),(417,106115691282591),(418,9408978994412616229017),(421,9298023808193998979227),(425,7674552683927042113669),(430,1134992872366907445),(431,127006345101462),(432,1107985024806994068),(433,1107991623152009366),(434,1031430430090764457),(435,106115557081245),(437,103915996954781),(440,1135000025098764425),(441,3837377684776195563556),(443,55530236682269),(446,14094433995630073340026),(450,42540427911503349861769561325069213852),(451,9187383865151929393300),(452,6235612043094778257430),(455,1153027619291390109),(458,210015244214303),(459,9297866162413751025796),(460,1116978477548445716),(461,12619041175976385511430),(463,139100905914525),(464,9408979014204630933664),(465,12654961887705280847945),(468,13208364209916567396422),(470,9408924951217557463185),(471,1544748417559986184),(472,1148550411634155656),(474,1031448572904898709),(476,77380661420849022000029855),(479,139100369043604),(481,2251609940124593074095894045409286),(482,628946084029572750680351891588),(488,465562772287855141106362429554270306205702),(501,1153054008711487648),(502,108311694327940),(503,109411205955716),(504,9482711948403989094535),(505,124804368744580),(513,11953940561512800755716),(517,77378373745318368485040281),(518,112163609419908),(519,125358017388676),(524,1387199398966370324),(527,139100368904345),(531,113263121064070),(532,6896645738468202290431507240820884),(533,126457663250566),(535,1144049557430255764),(537,105015844151461),(541,1135006622436991110),(544,614091104682532714996478967824),(545,572014334193557566),(550,1139545958340010134),(551,1153054008711544992),(556,7140101492196798544311463142694932),(561,1153061709319880876),(562,15053020595190753755202),(564,6896266875012635721200460038815750),(566,1720444884832018511),(567,113809252466820),(569,89464348029149190027550728),(570,1116998822339616888),(571,252564251418715710793019604996),(572,224307217989731),(577,1153027620096696465),(578,562202968590505341143807631681695164547078),(581,5071080302594163100262791006863510),(586,3383447),(592,139101174472878),(593,6896653167015390635354709520883832),(596,77380661420849021262028934),(598,22951895119),(609,1031434278448570537),(614,1085462629294833800),(615,14631461010),(621,1107983376008601623),(623,4058752127208773959702),(625,138553096519884),(633,1878068120997552154),(636,140754200355032),(638,869294245496037512),(641,1148557009375518910),(642,127005741097110),(645,1026924081281597608),(646,139100905971886),(649,19647258394216945212899348),(654,77380661434359819338760350),(655,17047478430),(656,17114800369),(661,9372053980518049562772),(664,140199679328406),(666,15436906723),(668,871567822331937813968485654592),(670,1157564205408387096),(674,1148557009375428781),(683,1148550411634647238),(684,135252682383526),(686,815248301188522150),(689,131404995559591),(693,38387453524891685070815270),(709,4560965194732824316717648988320864821795930116),(714,77380587534764394274947232),(715,1148557009375518879),(716,1153027620096704657),(717,1026926830060470372),(720,200118431744044),(730,1080994217999302828),(731,1135039063399170220),(736,1648378493358686254),(737,9445872497403912134830),(744,1148544913740783817),(747,633902377990336007993390473366),(748,1144046262788145326),(749,628946386445504106124769886382),(751,633902378470253133571873710237),(752,9408979023553701093566),(770,1035943924047462534),(773,75263048623324056102576276),(790,9150346253019670282273),(795,841831266974871994550360137748),(799,106115355779217),(805,1144052860663316666),(825,945894393560854487196821405758),(828,9408843892471847182400),(831,1153061708313116862),(832,138553767559237),(836,77380661434357069687201961),(839,9408979020801700700329),(848,3449113),(849,2398355975300804935697),(850,1148557009375445173),(851,1720444884831707167),(852,1121500772766572697),(853,17114325164),(854,1823994134176776196),(855,633901773749088904827306033340),(856,1842008532686258180),(857,229254953140297),(858,1769972931565568044),(859,9445881522749001547966),(860,567034875600269069930091192456),(861,3547445),(862,1126004373065261210),(864,1108010315654938774),(865,3350793),(866,3318029),(869,562163585951735065770319335086104370003972),(871,132504104681649),(873,1148550411634352305),(874,262470492037476332793191841836),(878,2793793),(879,257506036793989633953746812936),(880,3514649),(881,3547417),(882,3186971),(883,3219739),(888,3383583),(889,3547423),(890,2150158270166432550494117516427270),(893,139104395731104),(894,140204712665248),(896,9445759892567941218356),(897,1153054008711315613),(902,3481897),(904,3547433),(905,11363487112520941248532),(907,1783483730447679532),(909,1819512527466643500),(910,1955489992997716795398),(911,14942340130748496445506),(912,9445872513898734149806),(913,1860053722488070170),(914,106115355779241),(916,3416373),(919,2150190453584585897409895756611588),(920,633901773564598946092073427101),(921,9335115471767049961629),(922,981897982156251301),(923,104464947339399),(924,1121500772364001430),(925,9445872482559229952150),(927,123315119627687931564097602),(934,3547457),(935,3187015),(937,2150183033198643116711202311913476),(938,626468994619173845951755559062),(940,8781690619463803961513),(941,2150187984958800258232302042628102),(943,247610980067397176060280905734),(944,1040433780048076967),(946,881506399244266231986032812052),(947,2892105),(949,3514697),(950,140199276650646),(951,1139548705978130582),(952,1106912743459423043588),(954,76472712479359561232523328),(956,9297875169613139984516),(958,900800198816596040),(961,1153060604975915181),(962,1153061709319864508),(964,3514709),(968,3449175),(970,761196308224704647),(972,864771401797632064),(973,138548264091780),(978,3514721),(979,131951194325124),(983,810728206269186100),(985,3416421),(986,3481957),(989,7969898751339095335045),(990,3137877),(991,3481959),(992,135252682432678),(1000,22951485447),(1001,127004935635091),(1002,7383678602128304713071653047050260),(1005,1035927430030475292),(1006,14905446628856040955950),(1007,864775251229179968),(1010,3449209),(1011,1144019871287582878),(1012,9224227824150619873437),(1016,107598382910851808959569961),(1017,1035947774888738918),(1018,1026930674324283433),(1019,51177427936563469212387987540404125700),(1020,51177427936563469212387987541813526534),(1021,16711999704),(1022,1117012568181407864),(1031,108312164229252),(1032,77078356138422375007199368),(1033,77380661380311127124451497),(1041,1153027620096704671),(1042,252563344724350999821138575364),(1046,1116976830361927800),(1051,1842008533156159492),(1057,972861642218053641),(1061,9445872497404247711892),(1062,127008761233574),(1067,1153060608667254845),(1072,113263121064087),(1081,107598235332395619991330857),(1086,125359158239381),(1087,1148557008569901229),(1089,9150346256868162322580),(1090,127008761233577),(1091,136905171460322),(1092,1148550411634622633),(1093,127005539819679),(1094,9224493560170953719986),(1095,9335174030110769299656),(1096,58035117846573382654697493),(1097,75564874335436931207626906),(1098,1148557009912176828),(1099,138550545940501),(1120,13221437460),(1131,6235720159176139391109),(1137,9445881516151260635312),(1138,9371761233896007721086),(1139,14905541226988472623148),(1140,1121523316177813670),(1142,9445881489759759835296),(1144,1116972980930379896),(1146,99517144924293),(1148,9371972920119112179817),(1149,981897982156013608),(1159,1153027619291398303),(1165,1139514621720789020),(1171,9445881504603434680384),(1173,1085493417432424617),(1177,1071983720075411622),(1184,22952075337),(1185,22952075343),(1186,360305564053569544),(1187,135252682383510),(1188,846776247090651269),(1189,108313439240333),(1190,869294245831483545),(1191,3383639),(1192,2810185),(1193,7564052382712138514580),(1195,130857387319462),(1196,2810137),(1197,17593863946260),(1198,1153061709319864540),(1199,1148512474322165913),(1200,3383679),(1201,130304208306228),(1202,572017630178050079),(1203,1148557007965921468),(1204,9445602264932722991264),(1205,56631627579465),(1206,50582233055252),(1207,6174588948),(1208,945824577910286286125187735596),(1209,141295700869184),(1210,1085460430070096008),(1211,1148557007965921461),(1212,23018995744),(1213,69825095778336),(1214,572017631184797728),(1215,23018897428),(1216,4698177556),(1218,12953575596),(1219,140199679221910),(1220,3416405),(1221,2892117),(1222,414375150746861588),(1223,188572418834464),(1224,6174588960),(1225,19647332235247982129446932),(1227,32039965665502439602839556),(1228,3137857),(1230,19948382936384840604368900),(1231,57429843203460139597349006),(1234,1157531218448949383),(1236,9445818439364976648352),(1238,2040024),(1240,9445872508951536042172),(1241,17181909208),(1242,103366241001619),(1243,9372085499664435191829),(1244,58337607533373881098379412),(1245,9445881516151260184751),(1246,9445872513898734166197),(1247,628948804001824278571969134742),(1248,8412688185645274931336),(1249,127006881947798),(1250,104464947290247),(1251,106114214781063),(1252,1035953266741813289),(1254,1080990362527146085),(1255,869299743322611871),(1256,9445602264933461205152),(1257,1026920230775717916),(1258,1108012517093875847),(1259,9445872508949925167261),(1260,77380587633867216986079252),(1261,1535756613347213332),(1262,306273915075067924),(1264,3837377684774584614932),(1266,130857387475110),(1267,139100368904340),(1268,104465350074518),(1269,9445804921418463084596),(1270,17114833145),(1271,1153060605445120093),(1272,544971293066657824),(1273,8412616116501197168692),(1274,1153027620096778400),(1275,8120729620),(1276,3383655),(1277,210015244476478),(1278,1153060605781156000),(1279,9445872508952140095664),(1281,1040442026653720711),(1282,1144045712428294318),(1283,9445872508950126370985),(1284,3383318),(1285,6174277654),(1286,5368971286),(1287,27717517478),(1288,103366241173637),(1289,1085473624411127944),(1291,9445872482559699689625),(1292,12617949317),(1294,7969754636151019479173),(1295,572024227247677462),(1296,1441221704109391903),(1297,31435465871218028161794056),(1298,3837283095438648672264),(1299,6936846558870360396928064763772932),(1300,125906229502109),(1301,186923755315220),(1302,13134568226422474448932),(1303,991302),(1305,1080973869852729385),(1306,12148048020),(1308,1139536614974398660),(1309,9408979020804787773621),(1310,107598235332395619655786537),(1311,131953475133461),(1312,23622582301),(1313,1126026915603955899),(1314,1531353631047827548),(1315,3514711),(1316,139100368904339),(1317,89464348029142593159110694),(1318,131953476173845),(1319,139100368904325),(1320,6174195732),(1321,22817447965),(1322,17181909223),(1323,107598124629397786098835497),(1324,94569141362841),(1326,22884876320),(1327,1153054011731607725),(1329,99437875234398051556966408),(1330,1026919681288339477),(1331,186923755470921),(1332,98966515687445),(1333,193528072994848),(1334,1787965337157812228),(1335,1531349228101337141),(1336,414348759582031892),(1338,10330361346455935041553),(1340,89464237222577360865640456),(1341,74960817064825511073480744),(1342,12617949348),(1345,1080989261941514281),(1346,14610298737421724516418),(1349,17249067257),(1350,17249017982),(1351,131951864520725),(1353,99517749108884),(1354,1387137825643986969),(1355,3481929),(1356,66497856775238581375606917),(1357,10330487447245501399045),(1358,1139536614974136484),(1359,22818627604),(1360,105563585519641),(1361,210015244238899),(1362,1139516820744937641),(1363,18858147860),(1364,22817644612),(1365,1751936540138848260),(1366,797203658860642336),(1367,27985149972),(1368,4698054685),(1369,22817251348),(1370,2810165),(1371,13355417620),(1372,2801863),(1373,141304157642945),(1374,138555177222208),(1375,462838519510496423441706004650627793494037),(1376,141304224751680),(1377,43985162993686),(1378,6174277652),(1379,50581897388057),(1380,63475173286816934754680979),(1381,1040437078246555688),(1382,1387176309222187028),(1383,1026924081684324520),(1385,135253286338695),(1386,9150431836805820104824),(1387,1144046262788087982),(1388,314470321470415540720478142508),(1390,1837526928325197890),(1392,132503634845865),(1394,135252682358807),(1396,12544939030727940808772),(1397,15090967913555544154118),(1398,1035937876733272169),(1399,2809977),(1402,75564874335441879278280861),(1405,1108012517093662791),(1407,11363649242107861958661),(1408,9445872513900143747260),(1409,7748348669620493910163),(1410,131954817949767),(1411,9445872482560035258516),(1412,9445881518900173889726),(1414,125906699329705),(1415,247610980104290664207699984388),(1416,1080989263015518249),(1417,77380587570812985120686244),(1418,1153060607526084765),(1419,1031423832416747653),(1420,135255970693295),(1421,135252078354582),(1422,4685968426419525910560),(1423,12819202207),(1424,13208364209916567396390),(1425,127006345175190),(1426,9076816013242291151026),(1427,1153027619224289430),(1429,16980582641),(1430,1612345298226061350),(1431,66796988920401885345120297),(1433,140200686035094),(1435,9224480046619869487251),(1436,85772108734599),(1437,136901949825159),(1439,1148550411634647209),(1440,106114013454486),(1441,972865491113812116),(1443,14831239188),(1445,125355601207437),(1446,136901949825174),(1447,2097401),(1451,77380587620352029118341288),(1452,27984953364),(1453,9445881522749001416894),(1454,77380587534779238151790760),(1456,869298093987987519),(1457,1153060606586691772),(1458,6896281739058151410905390025973766),(1459,22818234436),(1460,22817759300),(1461,23623065632),(1462,106115690905630),(1463,633901773896658352168154661036),(1464,1153060607593251003),(1465,32038784983802034472189980),(1466,1153061709319749791),(1467,981897982156210240),(1468,1144034165945630846),(1470,210023566270574),(1471,13208364209916567371849),(1473,210015244132399),(1475,103366241058964),(1476,4021795574921199894572),(1479,262470492148165809933201719312),(1480,12617949332),(1483,1139542110049312935),(1484,115461750888668854173556846),(1485,13208337187768711176199),(1486,1261030437799796741),(1487,1026940575633997924),(1489,139101174407316),(1490,3088665),(1491,214020291209609472131673714381322180278170208276889604),(1492,1148557008368713906),(1493,139101174407332),(1496,2150158270771006118223683948429316),(1497,4021809092317285990449),(1498,25636626539),(1501,17248010304),(1502,14094897809210108141600),(1503,108312969494662),(1506,92919739654279),(1508,9371702663459204046949),(1511,14905446628855839596585),(1512,1108018014988288175),(1513,1148557009375109293),(1514,1153027620096835743),(1515,3837337142482669436936),(1516,3837283095438514454536),(1517,1080989268317249641),(1518,63473212927219888730776961222961381420),(1519,9335169515514481582200),(1520,1950081180787482629),(1524,9150670547930928717944),(1525,9445872508951535780027),(1527,131954817769489),(1528,210022760964158),(1529,1148557009912430780),(1530,1630329),(1532,131956026753228),(1533,9335178522162772680869),(1535,140204444623064),(1538,13208337187768711651407),(1539,108211847831768195333218336),(1541,2793593),(1542,210015244632155),(1543,14631461015),(1544,13355901049),(1546,23622852637),(1549,9445872513900143747292),(1551,235304012070974),(1555,56631023444000),(1556,23622950944),(1558,9408979019154983493822),(1559,27984830493),(1560,1946337300),(1561,10133676052),(1562,2147721236),(1563,2793494),(1564,1441187619047546897),(1565,4362313748),(1567,2801815),(1569,122610379243678),(1570,8412530547011919970436),(1572,53199193144132843315724369),(1573,14831321108),(1574,43984827621405),(1575,193519415730207),(1576,1121494175495479449),(1577,129757876101284),(1578,1153054011597127761),(1579,5903665252851260727429),(1580,129757876101316),(1582,1121523316177813639),(1583,139104933036273),(1585,136905171460325),(1586,11806488200064943775769),(1589,96768365756551),(1590,1261043631469543444),(1591,306277763567206420),(1592,3375225),(1593,9076870067985174880457),(1594,67),(1596,9445881521099398504670),(1597,8449626707038980866180),(1600,9445881516149314142367),(1601,96768365895815),(1602,9408979023553700946079),(1603,4501446939737518915604),(1606,633901773564436797811642835076),(1607,1139543212245663908),(1608,792726454291079303),(1609,628942455813101224312129699972),(1611,1080990362929848399),(1612,9445881522748665929948),(1613,127008962543780),(1614,1139536614974169261),(1615,23690272841),(1616,1153054011597381808),(1617,9445818463005751771311),(1618,14832050244),(1620,8120746006),(1621,127004935749768),(1623,1040457421158686853),(1624,1148557009375502556),(1625,127005539770518),(1626,16711753881),(1627,135255165288598),(1628,9150292209824074612856),(1629,9076838540037259051142),(1630,1108016365720354966),(1632,851275448671568008),(1635,810740302977540228),(1636,1148515772655722646),(1637,125906229469332),(1642,1085494515534733448),(1643,127006345150630),(1644,136904701452441),(1645,8818579613908676976836),(1647,3557023773),(1649,1148550411634393254),(1650,887308094182588581),(1651,71335072983966311997833381),(1652,8707894651363075195048),(1653,76473745654667421699965096),(1656,127008962560169),(1659,138551888052305),(1661,1080990362527146057),(1662,571992890830921759),(1665,8120426521),(1671,1031423832416788613),(1674,1085498366040055973),(1677,178283314408939000453610389508),(1679,99517144965253),(1683,614083547715482909155910680592),(1684,6107168788),(1685,614083547715527965501539106936),(1686,9445872508952139899081),(1687,262470492037476332790507159556),(1688,1237113),(1689,1477237857684365380),(1691,860283747437953188),(1692,9445872508951535943856),(1694,9445872506201078988956),(1695,11363649242107862130708),(1696,571989053166296435671879008280),(1697,96768366002309),(1699,8744747577974843482260),(1702,17594266624020),(1703,35736208482324),(1708,8707894651362471149736),(1711,130857387729065),(1714,5903665252851260653701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c57085cd13d5 0x350c47844f186de 0x32cc16f83071906 0x156e115812314b2) (w 0x255c2558ae1009d 0x8ac65989c3060a 0x1fdc1c8811a8ac3 0x1aec18a826703fa)) (q (w 0x2d643a387ff0f16 0x6449d411b89b2 0x117655c845c8b1b 0x21e2090c1210ef1) (w 0x8ac052458f9a9e 0x27841308780814b 0x106c26f426189b2 0x96c2f4854e89bf))) (q (q (w 0x1646044820d080e 0x24ac10384530999 0x834203854e8b27 0x17fe50487268b3f) (w 0x1ce2309c22b1975 0x28743cd4625963e 0x18ae301854a8c4f 0x247a319c20d080e)) (q (w 0x194610c822b165a 0x32cc196867712ad 0x17451146698456 0x126c15686d48cdb) (w 0x1404506819f0ce2 0x200c1ad83590a0e 0x6f40dd83930de6 0x21e43cb8a4719fa)))) (q (q (q (w 0x23cc087812309c2 0xfc38e8b588ceb 0x25040cb821f0f1e 0x65e48a842d07f2) (w 0x7340cb80b1120d 0x65e0968cfd10f2 0xfba1d1c3a31281 0x264483467795a6)) (q (w 0xd6c1ac8ad90746 0x141c280885d032e 0x186c48a88f30a12 0xe8e07a8c3a832f) (w 0x374341cab71381 0x241c272809102ae 0x294490819712d6 0x2454014893f0cea))) (q (q (w 0x65e2c68a8b0b1a 0x2b74699895109c1 0x43c4ad468d800a 0xa4364c0ef0d8f) (w 0x1b360cb883d0392 0x1b461fc897f1281 0x1b644c4894f07a1 0x7ec02e813d0db6)) (q (w 0x45469482390a0e 0x72401480ef12b6 0x241c36bcac507a3 0x23cc05289210da2) (w 0x72401480ef122a 0x1b342c68197107a 0x18920cbc58d1516 0x73446b45938b26))))) (q (q (q (q (w 0x72c33681508d9b 0x216440c81cd17de 0x19d633a8a8c8cdb 0xfd412d805d043d) (w 0x1bb616f892b040e 0xe54614835b15b1 0x27ec33881bb19fa 0x18941c588790ddf)) (q (w 0x1e7c40186ed0e72 0x24fc26e894f148e 0x105447983bd0d3a 0x1bb665a89071516) (w 0x2484334c6690149 0x65c01486750dda 0x4a43cd46758b1a 0x164c2c74127824e))) (q (q (w 0x164e4d683bd0d3a 0xc1c2a584070f35 0xedc4c387370c22 0x164c2c7876d040e) (w 0x13a407781c90d92 0xa44d68675107a 0x9420cbc58d032e 0xc1c4784251841a)) (q (w 0x2aec0cb88dc8b1f 0x6fc52e41978b1a 0x1f022c9ca530a12 0x175a1eac72507aa) (w 0x148a2ebc76d04d6 0xecc19b439b8736 0x206c11e8a528ceb 0x6ac0ed81df10b6)))) (q (q (q (w 0x1b260ea890e847b 0x184a376c4c70bed 0x6cc09b46138c36 0x1bde27f8aae8367) (w 0x1be608f81250ef9 0x65e0cb8b4f0b19 0x72401480ef0dad 0x10e021838e8b1b)) (q (w 0xf9236bc36711d9 0x1b5a37fc1db06ce 0xb4c1f146d783b6 0xeae0ed86d70756) (w 0x106e20e841b1a5d 0x107646b858f1965 0xfe43688843043d 0x8ac5a0869e8b1f))) (q (q (w 0x107608f841c8daf 0x163c48f855b0dad 0x1b5e33380190246 0x163c02e810f0711) (w 0x206a10fc3f9043e 0x34ac50681d9097a 0x236c087811f0376 0xe2648286950ac2)) (q (w 0xf54648841d1a55 0x8ac1c4869f03b6 0x216c10f891f0c42 0x199c36b887719be) (w 0x87e2738019120a 0x107649e86871269 0x20ec0cb8029043e 0x30bc42d421f8032)))))) (q (q (q (q (q (w 0x4742708a1d0f1e 0x12f44bc411d821e 0x247c69389410396 0x1a5446d855b0746) (w 0x6441d8123126a 0x200c56c8b988ab7 0x264452384ff0a0e 0xe2448f84151282)) (q (w 0xd6c1ac897b0b46 0x33f41c9869f06ae 0x241447783bd0376 0x337c42d866709ce) (w 0x163e34a89348713 0x21dc1c486d791b6 0x20ec48284e70ab6 0x244c00c841d0032))) (q (q (w 0x640cb8029043e 0x3ec1a088f0843f 0x48c0e6888311ae 0x12741568bdc8683) (w 0x1bcc401819f0ce2 0x138423e8797148e 0x6ec4bd8a0d037a 0x324c5e2419f8726)) (q (w 0x11f607d88f1138a 0x12761a0888311ae 0x116c0b68953081d 0x96c47885eb15c2) (w 0xdca2adc091178a 0x8642b58ad90a0e 0x7b410b87e7065a 0xdce29785370cce)))) (q (q (q (w 0x15ac4c8850715b1 0x95c2ad82190822 0x24400c88ef06e6 0xdce297897b0a6e) (w 0x2b7423282bf0a4d 0x52c1b980170d62 0x25ec00e891f0886 0xd641ab83930376)) (q (w 0x43c24e81170232 0x21dc67e835b033e 0x216c34f88ef0682 0x199c29b83bd0746) (w 0x7600c80290612 0x740ab810108f9 0x33f41ad819f021e 0x23bc184834110ee))) (q (q (w 0xe8c42d85370122 0x199c1de80190052 0x7600c81970dae 0x199c34f85911059) (w 0xdce00c858f057f 0x143c2698be903d5 0x182405c41eb89fe 0x7aa23ec6630eaa)) (q (w 0x264420887a11312 0xd5c23e84ff0a4e 0xd0443b81bb19fa 0xe8c42d85a30122) (w 0xa9c01184d88ab7 0x8e39489890626 0x199c46d855b0d3d 0x6449a456b9226))))) (q (q (q (q (w 0x244c1b9856b0d2a 0x640cb8029003a 0xdce2838752803b 0x8c26c84d70006) (w 0x7420e456b9312 0x20ec10f8019032e 0x41b9401d8032 0xdce0e583ce843f)) (q (w 0x17f42fd82610235 0x107635688e684c3 0x1e8457f89970a4d 0x18dc3c589890d76) (w 0x2c722c8c1c901de 0x1c6c22085bf058e 0x2a54473835903da 0x99e07782670622))) (q (q (w 0x1374220c41108b1 0x1cb44a786e10f4a 0x247c11582670e4e 0x100448286ad07a2) (w 0x136426b83f507f2 0x44449e812d09d6 0x1a1c4ad8591022a 0x7407781c9032e)) (q (w 0x99e014801911de 0x1e841e8c26909b9 0x99c3c08989129e 0x256c00c88ef0b22) (w 0xa400e80ef0392 0x14fc18583c884cf 0x1ffc2d0874d0f66 0x2c7c5518279100a)))) (q (q (q (w 0x188411583370716 0x20dc3e7858d123e 0xfe41fe8401120a 0x99c17b85fd04c2) (w 0x256c43b810f022a 0x24d4343893d1a9e 0x3bc0e488ef032e 0x99e00c8029003a)) (q (w 0x1b5a185c3d504b1 0x99e00c819704ce 0x1c94059876f0d79 0x7441ed89e905ba) (w 0x7244ad40b3874a 0xf6e36b80ef07ab 0x12d421b845f1209 0x1374294805d0822))) (q (q (w 0x1b8c4a787a1027a 0x13ac3c587811312 0x88c19b4437825a 0x2c7c39986030c22) (w 0xfd427f892b0a8e 0x168c21b84d909ae 0x216c07781c9126a 0x21dc08789130b26)) (q (w 0x2ca22cc3db0226 0x21dc22c88db06f6 0x99c1ed810f0226 0xa400e859310b6) (w 0x136200ec019032e 0x15b2059c3f9186e 0x1884659861117e2 0x1054196891f0716))))))) (q (q (q (q (q (q (w 0x258426e86510822 0x13643c0894f13f2 0x67a133c93d07f2 0x21dc0cfccfd06b6) (w 0x23bc441812307b7 0xf6a22fc0190052 0xe8c42d88ef039a 0x20b424e43db927a)) (q (w 0x216c1ed845f0202 0xc2400c893d0746 0x117e1de85370052 0x247c2dc841b0751) (w 0x23bc40883b108c6 0x1aac276851c8753 0x9ec0f588110752 0x1e3c3c989890f7e))) (q (q (w 0x187c00e819709c2 0x3d442d80f701ca 0x641d8891f0052 0x24d41d884a904f7) (w 0x34ac04284e70753 0x1e5408f8123105a 0x65c320801d1106 0x216c06e845f0c3e)) (q (w 0x14fe00c802901ea 0x1a342238041087d 0x111e1fc8a67097a 0x2a5c22383a91209) (w 0x13843c787931312 0x65c320801d11de 0x206c0e6845f0c3e 0xa407a885b03b2)))) (q (q (q (w 0x49429f81430032 0x9ec2258a068753 0x55c49a801d032e 0x2a5c22389050122) (w 0x13843c787931312 0x76440d80dd11de 0x3d442d853f039a 0x117c1d4876d0052)) (q (w 0x177c22d427b8032 0xec440884a908c6 0x187c3208125126a 0xec449a43a98122) (w 0x24d2223c82d010a 0x2441d4876d1022 0x2cc26c890507ea 0x29443c784ff1312))) (q (q (w 0x117c00e801909c2 0x216a059c27b032e 0x9ec05983a99862 0x11d450b40b38032) (w 0x1e3c4c48a5310b6 0xa405988db09c2 0x6441d801d032e 0x1d14378819c8167)) (q (w 0x28c0db816582ca 0x1ab4536871b0dd2 0x4641ad835912f6 0x206c43b8cfd0726) (w 0x23bc0d581d9039a 0x39449e83a310b6 0x43c06e888301ee 0x67600c80290147))))) (q (q (q (q (w 0xef429b83090939 0x6401483a310b6 0xcc413583ba836f 0x180430686450ede) (w 0xd5c56284ff0cc2 0x6ac0e6887719fa 0xe8c42d819d036e 0x640cb8029127a)) (q (w 0x6761de810f003a 0x31e42e28d2d04b9 0x172c2f741b78c82 0xb7c4eb850f0ffa) (w 0x24d41c185450b56 0xa43b680f510b6 0x43c00e8019032e 0x143c42d427b833a))) (q (q (w 0x281c25a8be9189a 0x1b4448280911022 0x16ac16f88e3123e 0x65c014876d126a) (w 0x674087801d0032 0x2c8448f419d84f6 0x17d410c822b0b72 0x12d449a82e91426)) (q (w 0x1e8448285250122 0x1e044c4823d13f2 0x216c0d58a530a12 0x9ee00c80510e76) (w 0xde41b4834313a1 0x236a22fc1d50816 0x2cc087819d04f6 0x20ec00e81970052)))) (q (q (q (w 0x26c449a40b38032 0x282c0518ac4833b 0x33f41ab819d09fe 0x216c1a088770376) (w 0x65c01486670746 0x20ec0598913003a 0x1844647427b8032 0x257c2eb8987040e)) (q (w 0x21412844758246 0x118c111882d0566 0x9461c1839f0eda 0x16c428786ab0a39) (w 0x190412887850cc2 0x216a128c4750c3e 0x21dc128849d99be 0xa413d893d08ea))) (q (q (w 0x244c41d801d032e 0x328a128c0190166 0x9ee1b7839f15c2 0x9ec5f58ae11941) (w 0xba469c44758b46 0x1e8429284b5126a 0x6ac52985091312 0x236c02889fd10b6)) (q (w 0x20ec059891304a2 0x7400c81970052 0x164454b8d328167 0xfe426c82610f0e) (w 0x3bc0e4895b022a 0xc140bb827684a3 0x188458f83370c22 0x13fc2d5873084c3)))))) (q (q (q (q (q (w 0x135c48f822b04c2 0x241449a84370b1a 0x65c4ad810f04a2 0xa4077801d11de) (w 0x94605980190392 0x14444ae85a91269 0x94449e8b7504ba 0x94600c801d032e)) (q (w 0xa4128859310b5 0x21da128c0b30032 0x2cc07782511a9e 0xc52128c0190052) (w 0x1ca44c48b5908d2 0x12a61e7874708d3 0x24d41238437153d 0x312c48981c901de))) (q (q (w 0x94429fc1c901de 0x2cc00e81970032 0x172421542518052 0x168c250802d0b9e) (w 0xba42fb83dd0bea 0x12d425e8935120a 0x14244c487a10a4a 0x74440d885b14a6)) (q (w 0x6ac4e383a503ae 0x26141ee402d93fa 0x352215c2e90b56 0x199206ac9fd0c82) (w 0x294427f89350856 0x21dc08983a906f6 0x4b427580ef005a 0x14240df8a70805b)))) (q (q (q (w 0x94401688da837f 0xa400c801d0166 0x12f4222401d832e 0x247440c805d082a) (w 0x2940e981511206 0x21d409181cd0c16 0x67c059c83910b2 0x65c00e86910d0a)) (q (w 0xa407a80dd18ea 0x23642708793152e 0x65c00e86910d26 0xd6c56c867283a7) (w 0xe4c5b583951852 0x200c05981bb19fa 0x291c54b87bf0f3e 0x2c1426e8793129e))) (q (q (w 0x29430d891d0132 0x1a141d4cc751072 0x3740cb801d0d22 0x74c087802901ea) (w 0x74348869311b2 0x81c5e241d3832e 0x40407d86250f4e 0x67c05988750282)) (q (w 0x240c1fc8911135a 0x20e442c861b0132 0x65c00e86910d0a 0x2a5c528850918ea) (w 0x1e3c4c484d90f26 0x23640e9802909c2 0x65c00e86910d26 0x320c2198bc48167))))) (q (q (q (q (w 0x27141148333060a 0x186c08080fb0f4e 0xe8c41c88590752 0x7434886850052) (w 0x2364059810f032e 0x65c00e86910d26 0x26b2059c01d151a 0x4b4216814189d2)) (q (w 0xea600e80b303a7 0x24442d88c4b08f9 0xe0c1d489030b1a 0x21d40528625123a) (w 0x1a4434288eb10b2 0x353c2c98197003a 0x3bc0e4895b021e 0x65a059c0290166))) (q (q (w 0x2ce00e80b31582 0x65e0598b4f0039 0xfec1fc86b108f1 0x2ae21d4cc6f190e) (w 0x44c0d94479929e 0x11f607a885e8367 0x1dd22b6c51116f1 0xaf4250458d8a22)) (q (w 0x12d41f283e30bea 0x175e56285230356 0x7441c789cf07bd 0x7d41fc89dc8bbf) (w 0x182e4ed84d68bd7 0x19464278cd910a5 0x1fc219ac3350491 0x13fc26886650b3a)))) (q (q (q (w 0x1864272862e8ce7 0x18ec0af87228d1b 0xc320afc1170836 0x17f42f5469390fe) (w 0x12bc5ad45eb93c2 0x2b2235ec6410cf6 0x151a307c6110c1e 0x59c2d88a9d177e)) (q (w 0x12c425781a500b6 0x16e09185330baa 0x176421382b911d1 0xecc56b405b80b6) (w 0x16c11a8c5d065a 0x2b045a7405b8246 0x1b5e0e38a748da3 0x6d608981b512b5))) (q (q (w 0x170a374cb7d0cc1 0xb5c170864516de 0x1f5216bc3e10c7e 0x772170c7290f66) (w 0x17f44f041dd838e 0xebe1d784e087c3 0x17ae0fa83f90bd5 0x6ba31fc113075d)) (q (w 0x6b44ad46f187ce 0x9f43fc41ad8226 0x4543c586bb04fb 0x6fe0df8a530536) (w 0x58a382cb4712cd 0x1d44188833d0dca 0xa9c20182fb019a 0x19c02f898909b2)))))))) (q (q (q (q (q (q (q (w 0x14043cb878f00e2 0x13841d785ff0a0e 0x33607781b514a2 0xc520b1c5c713c9) (w 0x16ac18641e583ca 0x2940928612867b 0x8c413044038a66 0x1362309c39f0bff)) (q (w 0x139445046e58a76 0x171c2fa470b904e 0x2fa42e385ec8e2b 0x13d43fe47198ffa) (w 0x1e144b384930e47 0x30b435e85d30942 0xc3643f830d16b6 0x151c01886550321))) (q (q (w 0xde45b147378a96 0x152401c8ce5081a 0x1ce629985a30a8e 0x24d239dc1d51045) (w 0x21da39ec1db0df6 0x127639d873d093a 0x216c1af80f51865 0x1d061bc837b130a)) (q (w 0x127641d891f093a 0x23c23a1c6d10032 0x3f409f8333046a 0x2d5c5d182ff020a) (w 0x1d0c46283750b2a 0x6448f883b003a 0x216a09fc5370da2 0x8f40ed87438a12)))) (q (q (q (w 0xc3630e830c847b 0xf7c3a8cc9d1309 0x337c42d81db142e 0x20ec3a0873b10ee) (w 0x247c09f89130a66 0x2c1a3a0c6d10032 0x34f23abc1db0206 0xd8a3aec547080a)) (q (w 0x18846878363905a 0x1d5c3ae85b105fe 0x24143a088c506ea 0x4fc48985331076) (w 0x1d0600c86d1123e 0x10b418487391269 0x343c10783628ed3 0x231417f8bab0c42))) (q (q (w 0x20ec00e87410ed2 0x6448f813f1226 0x1d441f2413f8da2 0x21c6b2436387be) (w 0xcc411a830711e2 0x1cda3a0c621065a 0x279239bc4070202 0x43c5914751855e)) (q (w 0x108c11985688ed3 0x163c09f423384ee 0x152a09fc6d10032 0x1272168c54705a2) (w 0x8ac185449d8da2 0x542185c0910c42 0x12720aac15508a6 0x17ba229c6d10b1e))))) (q (q (q (q (w 0x1b4c2e28503067a 0x52c0a48682867b 0x142424ecba301ba 0x1d72341c75710b6) (w 0xfaa369c5330b46 0xdd43ab86d30d06 0xfae49a89051076 0x152a341c07d11e1)) (q (w 0xfaa369c4070422 0x114c462891f0b1e 0x2d8c20643eb8da2 0x151c3b9c2110ebb) (w 0x24d429985a30a92 0x1dd6216857f1226 0x1e8440d84bd0a49 0x128c4d4898903be))) (q (q (w 0x21dc28481b1126a 0x216c3ba88ad08be 0x1a5421683750eae 0x114c46283eb126a) (w 0x4fc368883b123e 0x190c2e3873487d7 0xde41718b010bde 0x15242a3840519ca)) (q (w 0x20c441c85330b46 0x281a171c8270afa 0x26145068453896a 0xc1c659832f021e) (w 0x6ac310822b1a82 0xf72251c2e90df6 0xb4e0bc898505a6 0x20bc17184a31071)))) (q (q (q (w 0x4fc1f583091066 0xe6c002876285c7 0x127c37444a389ae 0x13fc28385010eb6) (w 0x137427080470946 0x26244a789610f4a 0x18a43f187e10fd6 0x1cd426085f68dd3)) (q (w 0x151c32186cf080a 0x1ce43fa47638a92 0x31d437447779142 0x27fa3bec3eb0ef3) (w 0x15f425088510b92 0x294a3bfc37b108a 0x1b3c3bf878d9816 0xfac09f877d06d2))) (q (q (w 0x1e7658888aa8f2b 0x152a3d5ca331141 0x1fb41fa86bb0832 0x216407a862913ee) (w 0x14cc3be835706f6 0xfac09f87950f3a 0x2440a185608833 0x85a3cac22b04b2)) (q (w 0x94c6a185ef0b46 0xda425087610b92 0xc24174877906f2 0xf4c1828cd68ef3) (w 0x27d411582590e4a 0x1eb6392825887a7 0x1d843d680911205 0x1de43be837906d2)))))) (q (q (q (q (q (w 0x106617183eb0832 0x2c045f586090ec5 0x1e3442947638b46 0x272448e876306f6) (w 0x337c4294779914a 0x1de422f886f00a2 0xfac09f841911fa 0x2f2448b441985c6)) (q (w 0x1ddc3b1833d0ef3 0x341f682d08efb 0x1af427a80110026 0x1e14249869316b6) (w 0x14cc49c861d12ce 0x245a008c77d0f3a 0x17242be85ef0b46 0x1b3c19e84a11162))) (q (q (w 0x174c616401386d2 0x1e7449c86930942 0xf92008c0110026 0x124e17480138f2a) (w 0x43c26e84111385 0x294c3c08a51129e 0xeac42c80f50a12 0x13d428e477d9272)) (q (w 0x1874349896716b6 0x124c3be44f588be 0x1df62e985668a3b 0x24429989090c3a) (w 0x350c1298259042e 0xda425087250ec2 0xc24008851d06f2 0x128436789ba8a3b)))) (q (q (q (w 0x24742d18b0106d2 0x21ba3cac6411392 0xeac22f885319be 0x14744918795114a) (w 0xfac09f82e30832 0xeae2be883085c7 0x106645d857d1131 0x25ec574849f0589)) (q (w 0x3244c489610ce2 0x2b143d0879f008e 0xb1650585271322 0x13fc28ec3dd0716) (w 0x2b3c5ae81ab0d9e 0x22e23e0c4190b2a 0x1d8c2a485470ee6 0x31d43e085330b46))) (q (q (w 0x1f0617183eb027e 0x20923e6c0dd1745 0x840648047095a 0x135c26e84e10a46) (w 0x26244a787a515d2 0x18a43f187e10fd6 0x230c3ab88590a12 0xfac63a87c11072)) (q (w 0x17242f747c185c6 0x12842d187d58d9e 0xda41ba84191186 0xb8c1f5813f0f82) (w 0xba400988288f83 0x14240f8884a8fb3 0x280c63a82c509fe 0xe2c4d481ab105e))))) (q (q (q (q (w 0x523f7c2e907ba 0x3f40a5814905fa 0x142442582bb020a 0x1d5c0d582c509fe) (w 0x26a41ee838b0fde 0xba41718c750fb2 0xb8c3ec822f0f82 0x2e416940158f82)) (q (w 0x1d8412941498a66 0xd9410580b90e4a 0x1f34562414b8a66 0x21d442c85090362) (w 0xb4e06e859a858b 0x20e422f87570589 0x1f0417180151186 0x22e404887ac802b))) (q (q (w 0xda41ba87611052 0xb8c3e0801506f2 0x27243b1891c802b 0x6c4174851c86cb) (w 0x117c43782c50a12 0xdd44298365114a 0x20cc47e88bd0eae 0xfac09f8c75002a)) (q (w 0x15f448b401585c6 0xcf448488b10ec6 0x1af40ea8c42858b 0x18744bb83a116b6) (w 0xb143ce89390d26 0x1e5445243a18022 0xdd41d0451d9246 0x24e21d0c51d0022)))) (q (q (q (w 0xd1624988c3068a 0xc9c34789cd1215 0x124e49188fd117a 0x1d8445c809104b1) (w 0xde41b483750e4a 0x86c1d08493068a 0xfac09f82e3002a 0x151c1ba8772802b)) (q (w 0x14cc2d187390a92 0x86e57688ab1146 0x168c106875d0a8d 0x20c2171c533191e) (w 0x4e17482e30026 0x199c009814917b5 0xcf417188f88027 0x20e427a89388293))) (q (q (w 0x4e009814917b6 0x77c24484a70995 0x26c41f285f70bde 0x20cc48582e90b46) (w 0x15ec10d801319f6 0x109a009c42d0b02 0x168c25288311922 0x17242fa85ef0eb2)) (q (w 0xde43b082e90942 0x47c1af434586d2 0x32441d0c7a7130a 0xd1441c87251a86) (w 0xd161b483790ec2 0x1eb41f181430659 0x168c2f782b9057a 0x20cc48582e90942))))))) (q (q (q (q (q (q (w 0x4c1b4834519f6 0x10b42c0857b0436 0x4e1f5813f002a 0xb441fa8b6702a9) (w 0x216408781db0e6e 0xc2434a878d09c2 0x1f844a787e31312 0x1a543ce87ab0c52)) (q (w 0xc0411987a6802b 0x50e4a689b50c0e 0x324079804708ed 0x135c26e84e10a46) (w 0x1fac4c4894f0f4a 0x18a428487e30fc2 0xca40a188590467 0x1e7429987ab0da6))) (q (q (w 0x14cc00a88c30d2a 0x356200ac6950f3a 0x541bc83750cae 0x1e7441c891d0a66) (w 0x1a541f5813f18ea 0x101c65740158026 0xb4629e80128287 0xe82180c30b17b5)) (q (w 0x240c0a1830b934a 0x1a5418085330172 0xc063c6885e8287 0xb42196c7610f59) (w 0x5400983eb0286 0x47c4414015827e 0x5448e414381f6 0xc2a00ac0130d2a)))) (q (q (q (w 0x14cc05c81db143a 0x1e8429142d18d2a 0x2ac42848989086a 0xb4442c430b94a6) (w 0x20e40a588c30616 0x33ec5ed84e71156 0x1a5400a842d0b02 0x1b4409f83eb0026)) (q (w 0x24343b189248027 0x2441e940158afa 0x246441a8015114e 0x23fc36889290032) (w 0x1a54492413f8026 0xcb209fc013027e 0x1a543ea414b8122 0x15f448689250b46))) (q (q (w 0xda4250814b114e 0x20d447f813f06f2 0x4c49480191232 0xd14171413f8da2) (w 0x229c492890d0d2a 0x4fc21685810af6 0x4c49489190032 0x57c43b40138da2)) (q (w 0x294420083fd0e76 0x2ac428489e10f02 0x1cf442d80f514a6 0x22b441d8c7503ea) (w 0x4fe2978929003a 0x16545ae84ff0939 0x7441d813f118a 0x24143b189131252))))) (q (q (q (q (w 0xe9c30f85e0827f 0x4fe49a813f127a 0x15cc49a87631225 0x14942158c548297) (w 0x6ac52989890f42 0x285c42d850907ca 0x13f44c2415f85d2 0xba41ee815f118a)) (q (w 0x24d441d89050122 0x4c09f814b115a 0x1b442c786d1120a 0x20e43b18830827f) (w 0x1d8c451414b905e 0x21b20afc8a11156 0x17da168c86b0ec6 0x168c4d88d3d0912))) (q (q (w 0x2b1416988ba865b 0xcb4428850919be 0x285c1f281ab05a2 0x2162168c45f05d2) (w 0xc9c461805119be 0xb44481891110ea 0x52e0a5815f08be 0x5a40b986330219)) (q (w 0x1914182848b0662 0xe9435c872505ba 0x2440ea89b90246 0x2842c54169864e) (w 0x30a40cc849715ba 0x26243cf8b6b0a4e 0x253c0dc800d0de6 0x5740b887970f1e)))) (q (q (q (w 0x1c940c584e11032 0x19542d7810f012a 0x235c080803b04b6 0x5c203820d0b3e) (w 0x21640ed81430f4e 0x26940b4887519be 0x244404883271186 0x249448188ab1072)) (q (w 0x15dc2b7814b0d2a 0x31d4368813f0032 0x48c593400d8026 0x337c43b403b83aa) (w 0x216c250883b0076 0x341ba88c506f6 0x234624403b8da2 0x7043d0881b0a46))) (q (q (w 0x294c43b8ac51312 0xf5c1ec8cdf0a12 0x231425080f50076 0x1b4441d890510b6) (w 0xee006837506f6 0x17dc0d584b50649 0x208439285a30df6 0x28641388391062)) (q (w 0x4fe3d682b90bdd 0x1c9404884a10b46 0x211442c82bb10a2 0x175a0a5c37b06d2) (w 0x3d42848a531316 0x88c3d6415d8d9e 0x57448188ab0122 0x2840a583690942)))))) (q (q (q (q (q (w 0x15dc006837b06d2 0x4c01d80190ade 0x1284392813e8143 0x226446189630122) (w 0xda405088b91052 0x15bc2bb800d06ea 0x286009803b0032 0x1a5442c878d1185)) (q (w 0xdec1ba803b0142 0x1824522400d801a 0x168c4d88b0109fe 0x8f422789348077) (w 0x286368883b001a 0x14dc1fc8b2f16b9 0x261209fc5790472 0x18341ee8319041e))) (q (q (w 0x24d45f58b010d9e 0x24d209fc13f1226 0xa42b8891300f6 0x284462813f115a) (w 0x20ec494800d0026 0xb6449a40a18da2 0x231411e898507c6 0x2841bc83750942)) (q (w 0x163c368883b001a 0x15d400c40a18da2 0x36009800d0142 0x4e0e881b510ed) (w 0x1ecc26b89ef0ec9 0xcaa050c7291312 0x1b8c0ee413f8566 0x75c529881b0f16)))) (q (q (q (w 0x4c42d81ad10ee 0x1b431f401381de 0x16641d2881b10ee 0x4e077801307be) (w 0x52e00686d10059 0x29445ea811310ed 0x2d7410a84ff0f06 0x261466b415d9756)) (q (w 0x5a617f822b154a 0xdec42d85931189 0x1b442c7417386ea 0x3400988c48333) (w 0xeb416b41ad8da2 0x1b6c0ee881b03ae 0xe9c07789130142 0x2842d787848143))) (q (q (w 0x1c14089887704ba 0x24d2050c0ef048a 0x1f3411c815d0ec6 0xbfc50886d1001a) (w 0x2a944c241d1835a 0x8f6174821587ba 0x22b40a588c5126a 0x24142c786d103a2)) (q (w 0x7d44ec414b8da2 0x27a40d586c683a3 0x5cc0a5424593fa 0xa9a0a5c00d0da2) (w 0x262454a8c7505f6 0x19c02f823f0d76 0x13841d787970f1e 0x5ce07780190afa))))) (q (q (q (q (w 0xffc28083c30cd5 0xa9c26b85fb09ba 0x2624011894f12c2 0x18a44fb87e30fc2) (w 0x1ddc519423f98ea 0xaee2bb823911fa 0xb461f483e71301 0xd9400a823f0021)) (q (w 0x5cc08a81110576 0x15f411c830901de 0x1062008c0190aee 0x8e445c88c30ec6) (w 0x6400887cd002b 0xb4e306833a8577 0x138427f810f137a 0x26244a7896109ae))) (q (q (w 0x5431487e30fc2 0x1c0216bc0190022 0x6ac4de860906c6 0x15f4528895b09fe) (w 0xb6600c8011002a 0xb5c28e82c51271 0xaec16c810f1666 0x15dc11c8011002a)) (q (w 0x1b3c3bf40118032 0xdec1b4885910a6 0x642bb8232802b 0xdd4534801505a2) (w 0x8e42bb801106f6 0x1fac31440118032 0x3bc45f8015854a 0x15bc215815e8577)))) (q (q (q (w 0xb5e63a80190dd2 0x22ac42c85df10e9 0x2ed427f866505ae 0x1f844c4896109ae) (w 0x1e340da86290fc6 0x21941c7884685af 0x22ec2b781b50466 0x22e446182e90ec6)) (q (w 0x31d415d82d71132 0x1aba15dc0110032 0x135c20884ff0c42 0x26244a782a509ba) (w 0x1f8c3f087eb114a 0x229c0af86290ade 0x244216bc23d0032 0x2c340b482d9939a))) (q (q (w 0xaec00c82d71156 0x1b8c54d42bb8022 0x18a44fb87ed161e 0xb7608a811105af) (w 0x57c162856f0a39 0x22f419e88c882bf 0x6ac6a68b6c858b 0xb1407789fd07ba)) (q (w 0xb1617480190ade 0x35448b87631211 0xba410a812d058a 0x24e20afc01902be) (w 0x57c455821581aa 0x52c00882bb025a 0x1e34422415f801a 0x1bdc12342bb9132))))))))) (q (q (q (q (q (q (q (q (w 0x27dc31483f50fc6 0x9164c28244848f 0x29a41bc84a10576 0x57c008837506f6) (w 0x8fa008c00d0296 0x1b8c0b981390222 0x18a44928a4d0fda 0x4b42be85771186)) (q (w 0x283a09cc8ab0032 0x21d43f083a50456 0x273452681b50c52 0x8fa0afc019025a) (w 0x8c2fd866b0aa6 0x13745da81150222 0x1f8c63a801909c2 0x18a43f08961129e))) (q (q (w 0x8fe51f88c302e7 0x8fa0b9c0ef02e5 0x52c006813902be 0x1da209cc0110d2a) (w 0x253c43a84e1074a 0x1f843f582a5036a 0x15dc3148925123a 0x5a43ce415f8032)) (q (w 0x52c00c8537139a 0x8fe09c80110d2a 0x8fc4558b0d1221 0x52c006813902be) (w 0x420a5c0110d2a 0xdd40a540119776 0x17aa008c0110272 0xa6c13e41398afe)))) (q (q (q (w 0x13bc37a414b8d76 0xea426e84d707ee 0xbdc4a7878918de 0x9f419b87270e5a) (w 0x128442d829b0462 0x23bc494835706f6 0x444009891f0c42 0xe941d7810f022a)) (q (w 0x3bc038863f10ee 0x44368800d118a 0x1e5c0a5885a8027 0x13741ab837b0942) (w 0x4c08a8415035a 0x24a40088071075e 0x1b4446280ef11de 0xb44564013801a))) (q (q (w 0x3436888c50026 0x17bc2e484a08027 0x22f44b182e905c6 0x242a016c9f31186) (w 0x256c0878561048e 0x9120a5c9fd0356 0x2f6c29981790172 0x15d4333814b19f6)) (q (w 0x642bd85810436 0x86c01680ef085a 0x642c0857b0aea 0x44216800d0026) (w 0x13a0a5c1990027 0x357c115813f0baa 0x22ac299888502f2 0x642c08cfb17b6))))) (q (q (q (q (w 0x10b400986950296 0x247a009c6670022 0x1b7a027c5790eea 0xf741ef82c10356) (w 0x1c41ba820f130a 0x28440ae8bab03da 0x8e402782ff0f9a 0x4c1ba8011001a)) (q (w 0x5a448f404f8da2 0x7426189130ae2 0x44216804f115a 0x1b44494801306ea) (w 0x8f2027c6d10b1e 0x86c261891106ea 0x15ec2c08375085a 0x130c455413f8032))) (q (q (w 0x160409f869517b6 0x4c1ba804f0032 0x216a009c011085a 0xd5c1bd84a1037e) (w 0xc3448f85790142 0x23bc49481391226 0x24d2027c8c501de 0x3541d3861f03ce)) (q (w 0x13e096804f115a 0x2ccc37e818115a9 0x13c4bb83751746 0x4b43688973127a) (w 0x13e0098011001a 0x8540a480d51245 0x86c2ba800d025a 0x16040098bbb0af6)))) (q (q (q (w 0x13c00c8011085a 0xde412284a08143 0x3401680ef0142 0x2eec2bd821b0aea) (w 0x4421685810026 0x2442006c04f0032 0xdd426189170d1e 0x15ec5dd821b001a)) (q (w 0x4c02780190b02 0x2dda006c011085a 0x2c042f786430b8e 0x151c147828716c6) (w 0x168c29985491ab2 0x15dc46888d911a6 0x63a008c2390afa 0x6e44248a0b09fe))) (q (q (w 0x335c087834f19be 0xc401a88671966 0x203410b8a59060a 0x9644ba82df15c2) (w 0x15bc469822b1956 0x24445980190a6e 0x1632009c8d9119e 0x2b842fb832d0982)) (q (w 0x23445f585a31362 0x233c44d88d90026 0x236c00c80111056 0x2a8a016c00d0da2) (w 0x2a5427082f709b6 0x14ec35d894f12c2 0x18a44fb87ed0fc2 0x58a027c0ef0032)))))) (q (q (q (q (q (w 0x188402740a18842 0x15bc469804f9596 0x236c00c80111166 0x356016800d0da2) (w 0x236c06a824711a1 0x22cc01680ef0da2 0xb600688d9001a 0x236446882e311a5)) (q (w 0xb4216857b0aea 0x236c00c80111136 0x335a016c00d0da2 0x9645708349068e) (w 0x226c41580911596 0x2364467802d0022 0x236c00c856f11a6 0xc5206ac00d0da2))) (q (q (w 0x1e3c35d8b590a76 0x13c06a413f8f2e 0x44459856f11a6 0x3436888db0032) (w 0x526111825881ab 0x17da0a5c39f05aa 0x148c40684b505d6 0x262456287a10382)) (q (w 0x212407a8a530a12 0xb445985a30296 0x20ac04880d511a2 0x236c00c80111136) (w 0x236400688cf0da2 0x91c46d402d801a 0x3bc46c86d1001a 0x22cc06a88d1005a)))) (q (q (q (w 0x1cc41c2402d801a 0x8342068487091a 0x168c2998c8f0a8e 0x15d446c88d111a6) (w 0x4444d842d0af6 0xb41d888de81ab 0x4444d882b0122 0x236c00c80d5119e)) (q (w 0x16320aec00d0da2 0xa3c660415f84f6 0x2c042cf87df0eda 0x234c2b788d10b46) (w 0x226c415809102ba 0x237c32088cf0022 0x236c00c80d5005a 0x204a0aec00d0da2))) (q (q (w 0x58e2e284630b56 0x4444d856f11a6 0x6406a802d11be 0x5a600686d111b6) (w 0x39c433867904e5 0x21243c583030dc6 0x27640af84d703da 0x249c2d18b0109fe)) (q (w 0x574077816911a2 0x233c008889b1166 0x35401688df0c82 0x3436888db0032) (w 0x9dc3b0877c8023 0x101451c402d8c3a 0x3400888d881ab 0x170c43e845a8023))))) (q (q (q (q (w 0x8b450189e50bca 0x41407e87990846 0x20ac0488cd50642 0x92c44840e79136) (w 0x171c05085f5044e 0x2c544eb8b770982 0x1c520aec0e91092 0x16a42fb415f8982)) (q (w 0x2b840af8b77098e 0x135a0afc6430c8a 0x57433084ff1816 0x234c0af853701ce) (w 0x442be889b0ade 0x236c00c857b119e 0x246a073c00d0da2 0x232c073815d8466))) (q (q (w 0x642b7857b0022 0x39e00686d111b6 0x2ddc2e484c10bd9 0x2c045f5864304ee) (w 0x11243a8415f8b46 0x14342e485ed0bde 0xca42a3840502be 0x15dc46788d30a66)) (q (w 0x9520afc5a30b02 0x17bc2fb8b9708a2 0xdb42ba82d5119e 0x14cc58088d30a1a) (w 0x82c16585490c12 0x23442d1815f1136 0x3446d801901ce 0x159a008c0110da2)))) (q (q (q (w 0x2ddc13b87610baa 0x39e30086430c8a 0x57e44d83271055 0x46006801111b1) (w 0x226c2bd80131055 0x4e46d80190afa 0x15bc469857d009d 0x337c433404f8032)) (q (w 0xe7c147884914b2 0x2445658cd51956 0x234c027882b0026 0x226c46c8bbb119e) (w 0x642be857b0ade 0x22cc00886d111b6 0xf0c5cc4013801a 0x138427f8507008e))) (q (q (w 0xe0c2698b6909ba 0x26244a7896107ea 0x1f8442485471ab2 0x18a411985330fc6) (w 0x8e42c0857711a6 0x236c00c88d51196 0x4c46885a30da2 0x13e0088bbb001a)) (q (w 0x137427080470735 0x1e044c4894f0f42 0x11243ac416989a6 0xdbc2e482d50be2) (w 0x14243318849073e 0x1d3c073816909fe 0x151c3e183f5080a 0x154429985850172))))))) (q (q (q (q (q (q (w 0x168c36888db0032 0x34467889b11a2 0x13fc29c84d281cf 0x1e9426e85531732) (w 0x1fac4c4894f12c2 0x236c00c87e30fc2 0x445dd86d1001a 0x182405c876e82d3)) (q (w 0x236c0b4862882f3 0x226c46885a30da2 0x4c02780e711a6 0xa5404f40e7801a) (w 0xbac26480c508b6 0x10440d581c1101a 0x3d42848ab1158a 0x244073814b1092))) (q (q (w 0x233c2cf81731056 0x168c45986d111b6 0x445dd801311a2 0x39e006804f1136) (w 0x1ccc2e482d50be1 0x834206848d090e 0x14cc05c8c8f0a8e 0x15d418588d31092)) (q (w 0x13c44d80e7085a 0x1b4446d80190b46 0x3400988d11166 0x1e62009c00d11b2) (w 0xc6c19980fd046a 0x13e31082ff0fbe 0x18a44fb82a50fd5 0x1f7c226804e81cf)))) (q (q (q (w 0xfd431080e71056 0x168c29985470da6 0x233c46888d911a6 0x23542c0857d0aee) (w 0x1b4400688db0032 0xfc43cc404f8026 0x3354190810501fa 0x39e44d882b0122)) (q (w 0x33c3cc807f05f9 0xbfc5c885051422 0x226c073812d09d6 0x64468856f11a6) (w 0x23442b7815d11b6 0x1b4446d80191196 0x233c008804f0026 0x2a8461a4011801a))) (q (q (w 0x332c1c0891b01ba 0x44105815f14fa 0x13c44d8013119e 0x8bc4694011801a) (w 0x442bd857511a2 0x4c36888db0032 0x2364006804f1136 0x1084357400d801a)) (q (w 0x4632186530ffa 0x4e332850f0e31 0x1714027c5ab08c5 0x39e346883f17e6) (w 0x1ff4322850f0cc1 0x275c2e485c704ee 0x46300801081fb 0xd4c51080ab10ed))))) (q (q (q (q (w 0x116c3c5840f0e9a 0xabc177808d03d6 0x17d405084210582 0x19842878be90ffa) (w 0xef42d580fd0022 0x216c4eb801313ae 0x231441d800d0746 0x13c3c2401394aa)) (q (w 0x4c073893d0b8a 0x199400886608027 0x2b1442d84ff13ae 0x3bc00681c90b26) (w 0x2de2008ca55118a 0x118a027c5c50b8e 0x3f646480e78b8a 0x9da008c0110025))) (q (q (w 0x295448240138b56 0x116a008c011020b 0x21ec2648261005e 0x43c1fa80e7103e) (w 0x4f409b84d900ba 0x1b843c481dd0366 0x7d407783150e5a 0xbe07e800d0392)) (q (w 0x13c464864303a1 0x17dc2f784c70b8a 0x16ac1c1828914d2 0x18da017c357005e) (w 0x13745da8c7504d2 0x253c4b087890f4a 0xc544ad87270e5a 0x184a027c1f501de)))) (q (q (q (w 0x256c4328847021e 0x340e48d4f1876 0xb0422585f481cf 0x172411883cf13ca) (w 0x29a4152839f0e96 0x3f600681c906ae 0x30ec0738383108d 0x72402788bf01fa)) (q (w 0x13e40178357001a 0x1d341b98806805f 0xc8c3cb82c105b6 0x2794208844b09ba) (w 0x20841cf85c90462 0x13e401788290746 0xbe1ab800d0d1a 0x24f4027c1c9009d))) (q (q (w 0x1b840d98877036e 0x3407783150e5a 0xa242f740e783ea 0x3f62e284630b56) (w 0xe7c1c181230bfd 0xe8c67e885b10ee 0x24f40aec357001a 0x2314073883b01fa)) (q (w 0x17fa017c357005e 0x21b4087839f0706 0x30ec6a7895b10a2 0x1a3453288310392) (w 0x34008802f1226 0x16fc58e4011820a 0x1ab45e788e70e36 0x44431b84d90802)))))) (q (q (q (q (q (w 0xd6c1ac8437022a 0x3bc02781c912b6 0x1cca017c8ef1252 0x2b2073c5dd0b92) (w 0x1084259846f012a 0x5c419b87fd046a 0x9dc182834f02da 0x5bc47840958c42)) (q (w 0x1ab43fe8423002e 0x8c438d80a113ca 0x179c2d480950536 0x1a4447789290c9a) (w 0x1ccc3048bd0812b 0x642056c6210cc6 0x1d0204ac18b012a 0x41609181cd163e))) (q (q (w 0x30e422d84790e89 0x7640a7881b1296 0x8d465c8095031e 0x1884182834f0666) (w 0x41443b83930a3e 0xd7c3488687127a 0x188465e414f8bce 0x764043809c82bf)) (q (w 0x53c04a818f02ae 0x8d413b8cb9069e 0x2b42d4815f0462 0x45c27f835f01ce) (w 0xd64562810f0232 0x33f40dd819f06b6 0x24a408288770a3e 0x20ec1d1885b11de)))) (q (q (q (w 0x244c343893d005e 0x59204ac691001a 0x1bac4b28a21055a 0x1ab40038bcf0e36) (w 0xd6c1ac897b0232 0xe4c67e81bb033e 0x1e07280f70746 0x254003810510ed)) (q (w 0xe8c42d88ef1252 0x1a1c49e802f1076 0x256348800d1226 0x6440b5809b0ff9) (w 0x312a04dcbdf0316 0xa2c40d81910396 0x13042e385f105ca 0x2762d581cd0136))) (q (q (w 0x288426c8401174d 0x1ffc3a686f31312 0x198c31c86a7100a 0xd6408c811709fe) (w 0x6ec0cf897b158a 0x27443b839319fa 0xe8c42d88ef1252 0x2762d58279001a)) (q (w 0x264450580471049 0x206c0c881cb09fe 0x171c2f882e50516 0x73404d84970982) (w 0x3dc072800710ee 0x23bc4948551013a 0x20ec1d1885b120a 0x26e2d5800d005e))))) (q (q (q (q (w 0x108c11a8cb70ad1 0x26c0808cb9105a 0x216c4828621012a 0x24f4017883b0746) (w 0x1a4400689130d0e 0x59c0438682812b 0x1a4404a88c4810f 0xbc41d815d0022)) (q (w 0x1a1c4628913127a 0x4600680110d22 0x17ba017c5c718e5 0x1fa413b4095855e) (w 0x19041db8c850137 0x135c0038770813b 0x253c3c4804909c2 0x1ee43d887b70e22))) (q (q (w 0x17d2056cac718ea 0x2c7c19b82b9055e 0x173423140e784ee 0x28b2082c39f0706) (w 0x106c26e414f8ae6 0x2b44a785070a02 0x2b607280f70f62 0x301a04ac2b90129)) (q (w 0x2a143cf87930f7e 0x55e53686cb144e 0x55c0fb840113c1 0x2b1408a81110a0e) (w 0x14bc2b9895b1a52 0x5764cc8aa282af 0x1aac2e587230cf9 0x19842d585a908c6)))) (q (q (q (w 0x187c34386410f0a 0x5a612e8b7482cb 0x7920b6cb2b02c9 0xd5c082885b01ea) (w 0x231448981f502da 0x2cac49e86871656 0x1ed45c4814e82db 0xc4c305872b0a02)) (q (w 0xd6c1ac82a105f6 0x7d44f083fd0802 0x2e6a0b7c5730a5e 0x5c63b8804704ca) (w 0x1cbc3568bcf01b5 0xd6408a811115b2 0x13c4ad8d2906b6 0x27841fe84010392))) (q (q (w 0x36e2b9852f03ea 0x1d9426b85011711 0x1c2439489890f66 0x13744a1804702de) (w 0x14bc0fa89e107fa 0x5be006835b0ae6 0x1f2c5cd82fb1555 0x1aec17087bf0626)) (q (w 0x7d43cb878f0f26 0x1ca0b9c52f0ae6 0x1b0c23983cf0396 0x18ec56e8b891766) (w 0x1d1c643860b029e 0x1ca417d870d0f6a 0x33f418a899d0e56 0x13744a1816f008e)))))))) (q (q (q (q (w 0x27841fe840102e6 0x36c2b9852f03ea 0x137c5c44073801a 0x1c4c3b2835915b2) (w 0x140435d87b3062a 0x138452887970f1e 0x344f083fd00e6 0x1ce297857303ea)) (q (w 0x1dec1c686e702c1 0x12fc31d84f313f6 0x200c2918c05171e 0x291c0e587bf0f3e) (w 0x282c3c78793129e 0x5c41fe84d109c2 0x3940568007147a 0xe8c03980ef01ee))) (q (q (w 0x7d44778929001a 0x23140b6852f0ae6 0x44595891f1226 0x2b614385f68023) (w 0x18043018ce91601 0x317c06dc6910b46 0xee41cf414f8022 0x5862d186410f0a)) (q (w 0x13b417d847f0835 0x31bc0bd896d131a 0x153c18183f50a2a 0x7b40f9891f0386) (w 0x13fc1ab80fd10b6 0x32643c2810513b2 0x23bc49485a30c82 0x2b42a4416d801a)))) (q (q (w 0x143c3048be91ab2 0x2b62d186650cbe 0x180c3088b1f065d 0x33f46ac809510ee) (w 0x2b41ab8383073e 0x5b449e83a310b6 0x5b646285a3001a 0x5be6ac82870a91)) (q (w 0x21dc58f8123066d 0x24f4301861119fa 0xe7c0828d59012a 0x216c05683570706) (w 0x5b407780f51076 0x241446285a3001a 0x56c011029e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1842008535035191302),(3,314468808947969358342757015573),(5,86871620378757),(6,2072640),(8,626470506071560238418245517353),(9,1139543212782207150),(10,66527567224853),(12,991336),(14,136350784110696),(15,227057674961006),(17,8458012414493703604840307800293382),(18,124521868339641412000743429),(19,544758906216522944908151144581),(20,92915846938676),(22,9408879933363091505321),(23,9076883578784056991945),(29,12544939030731497971900),(33,9445602264382564458653),(36,12618906069084391374855),(37,6235715655576512004231),(39,38387121307834330311368729),(40,1153027618821611673),(45,2832539047345802867615606794765914844895092889),(57,42039411495192050137649032912083165204),(61,9335137994713458876569),(65,792726454156796037),(67,614079013874756017269549113464),(74,1153054011597119655),(76,136905708085401),(77,75564874335434732050047133),(78,631425893670518120634786242717),(79,887303695062114436),(80,1085494517682479270),(81,42208019322222763697715800552534892565),(82,1144051210053296278),(86,633901773564346709871612723241),(88,9187383865151929393302),(89,141298586435688),(90,9150400305009278091336),(91,2147721238),(92,1139536614974136489),(96,72845455265533977341075596),(99,1116980128896811128),(102,30225580699296781146726422),(106,1139536614974398665),(109,76473745681695617137934504),(112,103367253083034217726754820),(115,5192905997879611350709216417669270),(117,10330415389651463372805),(120,144294679032498808326202026140991415001134),(124,163423802254450952530827460612),(126,9445881522748665946301),(130,9445881522748665602205),(141,172883715272957961835642991820336101752838),(142,5030572422885605102395807954305077),(144,1134994527540666500),(147,138549136646276),(153,1116978479696379925),(154,138548934615060),(156,454903698095939604),(159,12654939368054990479380),(160,16711745688),(161,9150346256868430782611),(164,96768768680072),(165,9335137972722420916360),(167,626472924402814813593043271721),(170,7416478414729030844564),(171,2150190464162982002971876937375764),(172,1085478022457639057),(173,972865490711109768),(174,176480139591731),(175,130857387212950),(176,633902378470275652670125760669),(177,9445881522748665946281),(178,9408979024653212680312),(180,77380661434360917910610040),(183,8707894651362471190696),(187,9076883578784056729766),(188,1139548709803335830),(190,470474342577095557939710771341),(202,6247616059698279057990599152410644),(203,11342266472),(205,10552235702191114149910),(206,77380587624856180649066616),(207,38387305779781415813242902),(208,42041825401551737672188334547655639188),(210,67101249760377172994998414),(211,549711874266461908909560070291),(212,999895335282401430),(215,262470492037462823644113813510),(218,2080579604),(222,50581897207830),(233,16710705177),(238,1261030437329993745),(244,210015244542014),(245,56497321884579753891575669441143308408),(248,6678405983748827086872),(252,11363649248705133297709),(253,18361630913939973620068808728677698061785593184262),(255,860287045972779165),(256,32039965665502439132938244),(270,1085463728806232199),(271,2150183034105780212287142476922887),(272,98967322140813),(274,74959636504734939191738488),(285,17614299415390924500222966156736258054),(289,990890882524545076),(295,1035925232752582793),(296,1116985623434821697),(303,1040442026183803012),(304,8892371069611067826326),(307,628948499593464389492997169172),(311,1441187619047604249),(314,7305671841799350550630),(315,12483674284),(319,1148550411634647206),(320,139104932266008),(321,12101532526851450544135),(322,1144046262250971286),(334,1134991228871524484),(335,138548733993092),(337,138004548853956),(338,235852357902357),(339,841829452516177347846678298628),(351,42706479969209421630750658513920319608),(357,1139543212245418148),(358,1135000026038288516),(360,548884),(361,210023566459007),(363,20106601865395866815957688284654747654),(364,1080990369707925609),(366,2454419173021956398432334995709972),(376,74961850325702863234203719),(377,1108012517094375559),(378,121509458256004),(380,193530153893953),(384,1144000075715780661),(400,846776247426293908),(404,1139536614974202029),(405,130857387729071),(406,77380587593330981109891228),(410,13023869716791220797448),(412,210015244230715),(415,139104932495412),(416,9150346256318674968696),(417,106115691282591),(421,9298023808193998979227),(425,7674552683927042113669),(430,1134992872366907445),(431,127006345101462),(432,1107985024806994068),(435,106115557081245),(437,103915996954781),(440,1135000025098764425),(443,55530236682269),(446,14094433995630073340026),(451,9187383865151929393300),(452,2865990164977222099771091500989675917323706399),(458,210015244214303),(459,9297866162413751025796),(460,1116978477548445716),(463,139100905914525),(465,4362510365),(469,8412399911282416099352),(471,13745371906056),(474,1031448572904898709),(479,139100369043604),(482,628946084029572750680351891588),(488,193536998367264),(490,35735805804564),(493,5152346106251919319964564960223254),(496,3837377668280769347604),(502,108311694327940),(503,109411205955716),(505,124804368744580),(513,76775977064535081377669273),(517,77378373745318368485040281),(518,112163609419908),(524,8412526037911579992116),(525,262474421489111940856354586628),(526,2576128482901765028581510140182532),(527,139100368904345),(531,113263121064070),(532,6896645738468202290431507240820884),(535,1144049557430255764),(537,105015844151461),(539,12581796416950347440148),(541,1135006622436991110),(544,7140101492196798535235544411217940),(545,572014334193557566),(547,77078171625917602749145208),(553,9445872508947777527889),(556,5213205740757994057464400425951257),(558,1540349833306996872),(561,1153061709319880876),(562,15053020595190753755202),(564,8458012414493703636367154459328518),(566,1720444884832018511),(567,113809252466820),(569,89464348029149190027550728),(570,77380587593330982384902301),(574,1144000075715223573),(577,1153027620096696465),(578,562202968590505341143807631681695164547078),(586,3383447),(593,7140255034234717406742732618506246),(596,136124911159137433810166189934131753926662),(598,22951895119),(614,1085462629294833800),(615,14631461010),(623,4058752127208774033430),(625,138553096519884),(632,42540468506036743741594133699188523060),(641,1148557009375518910),(642,127005741097110),(645,1026924081281597608),(646,139100905971886),(649,19647258394216945212899348),(656,17114800369),(661,9372053980518049562772),(664,140199679328406),(666,15436906723),(671,633901773822330873538817728537),(674,1148557009375428781),(683,1148550411634647238),(684,135252682383526),(685,2821381867769747940882829486835746574411767861),(686,815248301188522150),(688,1085494517212455062),(689,131404995559591),(693,567608602323533320341173342382543964635142),(694,76776124593445627868979326),(712,2150185505451501457220053019861015),(715,1148557009375518879),(719,1062975419631083653),(720,200118431744044),(730,1080994217999302828),(731,1135039063399170220),(736,1648378493358686254),(744,1148544913740783817),(748,1144046262788145326),(749,628946386445504106124769886382),(767,8892371071260737921174),(770,1035943924047462534),(775,8375537968126618665107),(786,1121490876557942934),(787,623987068029811007700732100742),(789,135805055565988),(790,9150346253019670282273),(795,841831266974871994550360137748),(805,1144052860663316666),(808,9187181194368711720988),(820,1157562008935407766),(822,21924754850928406725233589665892925186364330745884),(825,59155838735741774401149933373771554837),(826,9076599821217180147862),(827,1107994921686679684),(831,1153061708313116862),(832,138553767559237),(836,77380661434357069687201961),(848,3449113),(849,2398355975300804935697),(850,1148557009375445173),(851,1720444884831707167),(852,1121500772766572697),(853,17114325164),(854,1823994134176776196),(856,1842008532686258180),(857,229254953140297),(858,1769972931565568044),(859,9445881522749001547966),(861,3547445),(862,9445881522749001294014),(864,1108010315654938774),(866,3318029),(868,1153027619291390105),(870,6235715655576512020613),(873,1031448572972146821),(874,262470492037476332793191841836),(875,1261030437330010129),(878,2793793),(879,257506036793989633953746812936),(881,3547417),(882,1531281604444725268),(886,9445818463005617758384),(887,7748752016769790108978353134805023),(888,32039854985041848588976134),(889,3547423),(892,900804048248143944),(895,9445602257236074406041),(897,1153054008711315613),(901,9187455922190305001496),(904,3547433),(905,11363487112520941248532),(907,1783483730447679532),(909,1819512527466643500),(910,1955489992997716795398),(911,14942340130748496445506),(912,9445872513898734149806),(914,106115355779241),(916,3416373),(921,9335115471767049961629),(922,981897982156251301),(927,123315119627687931564097602),(929,136349911810141),(934,3547457),(937,2150183033198643116711202311913476),(938,626468994619173845951755559062),(940,8781690619463803961513),(941,2150187984958800258232302042628102),(943,247610980067397176060280905734),(947,2892105),(949,3514697),(950,140199276650646),(952,1106912743459423043588),(956,9371972902526926135401),(962,1153061709319864508),(964,3514709),(966,8120606749),(968,3449175),(973,138548264091780),(974,1080989266169765993),(978,3514721),(979,131951194325124),(983,810728206269186100),(985,3416421),(989,7969898751339095335045),(990,3137877),(991,3481959),(1000,22951485447),(1001,127004935635091),(1005,1035927430030475292),(1006,14905446628856040955950),(1010,3449209),(1011,1144019871287582878),(1017,1035947774888738918),(1018,1026930674324283433),(1020,51177427936563469212387987541813526534),(1021,16711999704),(1022,1117012568181407864),(1031,108312164229252),(1042,252563344724350999821138575364),(1051,1842008533156159492),(1062,127008761233574),(1067,1153060608667254845),(1072,113263121064087),(1081,107598235332395619991330857),(1089,9150346256868162322580),(1090,127008761233577),(1091,136905171460322),(1092,1148550411634622633),(1093,127005539819679),(1094,9224493560170953719986),(1095,9335174030110769299656),(1097,75564874335436931207626906),(1098,1148557009912176828),(1099,138550545940501),(1120,13221437460),(1131,6235720159176139391109),(1137,9445881516151260635312),(1138,9371761233896007721086),(1139,14905541226988472623148),(1140,1121523316177813670),(1144,1116972980930379896),(1146,99517144924293),(1148,9371972920119112179817),(1149,981897982156013608),(1173,1085493417432424617),(1177,1071983720075411622),(1184,22952075337),(1185,22952075343),(1186,360305564053569544),(1187,135252682383510),(1188,846776247090651269),(1189,108313439240333),(1191,3383639),(1192,2810185),(1193,7564052382712138514580),(1195,130857387319462),(1196,2810137),(1197,17593863946260),(1200,3383679),(1202,572017630178050079),(1204,9445602264932722991264),(1207,6174588948),(1208,945824577910286286125187735596),(1210,1085460430070096008),(1213,69825095778336),(1214,572017631184797728),(1218,12953575596),(1219,140199679221910),(1220,3416405),(1223,188572418834464),(1224,6174588960),(1225,19647332235247982129446932),(1227,32039965665502439602839556),(1230,19948382936384840604368900),(1231,57429843203460139597349006),(1238,2040024),(1240,9445872508951536042172),(1241,17181909208),(1242,103366241001619),(1243,9372085499664435191829),(1247,628948804001824278571969134742),(1248,8412688185645274931336),(1249,127006881947798),(1250,104464947290247),(1252,1035953266741813289),(1257,1026920230775717916),(1258,1108012517093875847),(1259,9445872508949925167261),(1260,77380587633867216986079252),(1262,306273915075067924),(1266,130857387475110),(1267,139100368904340),(1270,17114833145),(1272,544971293066657824),(1275,8120729620),(1277,210015244476478),(1282,1144045712428294318),(1283,9445872508950126370985),(1285,6174277654),(1286,5368971286),(1292,12617949317),(1294,7969754636151019479173),(1295,572024227247677462),(1296,1441221704109391903),(1298,3837283095438648672264),(1299,6936846558870360396928064763772932),(1300,125906229502109),(1301,186923755315220),(1303,991302),(1305,1080973869852729385),(1306,12148048020),(1309,9408979020804787773621),(1312,23622582301),(1313,1126026915603955899),(1315,3514711),(1316,139100368904339),(1317,89464348029142593159110694),(1318,131953476173845),(1319,139100368904325),(1320,6174195732),(1321,22817447965),(1323,107598124629397786098835497),(1324,94569141362841),(1327,1153054011731607725),(1329,99437875234398051556966408),(1331,186923755470921),(1333,193528072994848),(1334,1787965337157812228),(1335,1531349228101337141),(1340,89464237222577360865640456),(1341,74960817064825511073480744),(1342,12617949348),(1345,1080989261941514281),(1346,14610298737421724516418),(1350,17249017982),(1351,131951864520725),(1353,99517749108884),(1355,3481929),(1356,66497856775238581375606917),(1357,10330487447245501399045),(1358,1139536614974136484),(1361,210015244238899),(1363,18858147860),(1364,22817644612),(1365,1751936540138848260),(1366,797203658860642336),(1369,22817251348),(1370,2810165),(1372,2801863),(1373,141304157642945),(1374,138555177222208),(1375,462838519510496423441706004650627793494037),(1377,43985162993686),(1378,6174277652),(1379,50581897388057),(1382,1387176309222187028),(1385,135253286338695),(1387,1144046262788087982),(1388,314470321470415540720478142508),(1390,1837526928325197890),(1392,132503634845865),(1394,135252682358807),(1397,15090967913555544154118),(1398,1035937876733272169),(1399,2809977),(1402,75564874335441879278280861),(1405,1108012517093662791),(1408,9445872513900143747260),(1409,7748348669620493910163),(1412,9445881518900173889726),(1414,125906699329705),(1415,247610980104290664207699984388),(1417,77380587570812985120686244),(1419,1031423832416747653),(1420,135255970693295),(1421,135252078354582),(1422,4685968426419525910560),(1423,12819202207),(1425,127006345175190),(1426,9076816013242291151026),(1429,16980582641),(1435,9224480046619869487251),(1436,85772108734599),(1437,136901949825159),(1439,1148550411634647209),(1441,972865491113812116),(1445,125355601207437),(1446,136901949825174),(1447,2097401),(1452,27984953364),(1456,869298093987987519),(1458,6896281739058151410905390025973766),(1460,22817759300),(1461,23623065632),(1464,1153060607593251003),(1465,32038784983802034472189980),(1466,1153061709319749791),(1468,1144034165945630846),(1471,13208364209916567371849),(1473,210015244132399),(1475,103366241058964),(1479,262470492148165809933201719312),(1480,12617949332),(1483,1139542110049312935),(1484,115461750888668854173556846),(1486,1261030437799796741),(1487,1026940575633997924),(1490,3088665),(1492,1148557008368713906),(1496,2150158270771006118223683948429316),(1498,25636626539),(1502,14094897809210108141600),(1503,108312969494662),(1506,92919739654279),(1511,14905446628855839596585),(1512,1108018014988288175),(1513,1148557009375109293),(1515,3837337142482669436936),(1516,3837283095438514454536),(1517,1080989268317249641),(1518,63473212927219888730776961222961381420),(1519,9335169515514481582200),(1520,1950081180787482629),(1524,9150670547930928717944),(1530,1630329),(1532,131956026753228),(1533,9335178522162772680869),(1535,140204444623064),(1542,210015244632155),(1543,14631461015),(1544,13355901049),(1546,23622852637),(1549,9445872513900143747292),(1551,235304012070974),(1555,56631023444000),(1556,23622950944),(1562,2147721236),(1563,2793494),(1564,1441187619047546897),(1565,4362313748),(1567,2801815),(1570,8412530547011919970436),(1574,43984827621405),(1575,193519415730207),(1576,1121494175495479449),(1577,129757876101284),(1579,5903665252851260727429),(1580,129757876101316),(1582,1121523316177813639),(1583,139104933036273),(1585,136905171460325),(1586,11806488200064943775769),(1589,96768365756551),(1590,1261043631469543444),(1592,3375225),(1594,67),(1597,8449626707038980866180),(1600,9445881516149314142367),(1601,96768365895815),(1602,9408979023553700946079),(1606,633901773564436797811642835076),(1607,1139543212245663908),(1611,1080990362929848399),(1613,127008962543780),(1615,23690272841),(1618,14832050244),(1620,8120746006),(1621,127004935749768),(1624,1148557009375502556),(1626,16711753881),(1635,810740302977540228),(1636,1148515772655722646),(1637,125906229469332),(1643,127006345150630),(1644,136904701452441),(1645,8818579613908676976836),(1647,3557023773),(1649,1148550411634393254),(1651,71335072983966311997833381),(1653,76473745654667421699965096),(1656,127008962560169),(1659,138551888052305),(1661,1080990362527146057),(1662,571992890830921759),(1665,8120426521),(1674,1085498366040055973),(1677,178283314408939000453610389508),(1679,99517144965253),(1684,6107168788),(1688,1237113),(1689,1477237857684365380),(1691,860283747437953188),(1695,11363649242107862130708),(1699,8744747577974843482260),(1702,17594266624020),(1703,35736208482324),(1708,8707894651362471149736),(1711,130857387729065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b6321850f0cc5 0x184413b8b1f06a9 0x5bc16d82e502fe 0x2ac04680c3017a) (w 0x6ec41d881b10ee 0x2b1c3fe81ab0396 0x13fc3278511158a 0x168c0b68be9118a)) (q (w 0x16e400f8780811b 0x15241fa8d1509b2 0x182431c8d590a8e 0x5b45f4808d0cc6) (w 0x7e343893d0b46 0x2360e48ae512b5 0x267c2f8816b17d1 0x30e15782b70572))) (q (q (w 0x23441d8123066e 0x21dc3018611163e 0xe0c1cf8cfd1ab2 0x216c2d1801f06ae) (w 0x34343893d0746 0x5542a3401f918a 0x2362d181cd0246 0x173c0aac2af0be1)) (q (w 0x2c7c19b8af504ee 0x1dc461b81ea82e3 0x8dc01e807d00b2 0x1ef40f5403d9076) (w 0x24f42dc8a050ce2 0x10a436e8c3880b3 0x3454172854f1036 0x69203ec5a30be2)))) (q (q (q (w 0x12c42578059010e 0xf419b838b00fa 0x14443fe817104d6 0x182430885330cc6) (w 0x5b45f4808d0c06 0x48c07b80dd0b46 0x216c077883b039a 0x7c00388770746)) (q (w 0x23bc4628687127a 0x68201ec00d1252 0x356458f86030186 0xf432c8383073e) (w 0x20ec43b8123039a 0x7c06e80ef000e 0x216c47789290b46 0x34343893d0746))) (q (q (w 0x53c48280ad118a 0x1d409e40118022 0x1e2c05786bf0dc6 0x7f452982ef1556) (w 0x17dc4ec88450512 0x225426385a9073e 0x256c47d81150222 0x2dd464285170a32)) (q (w 0xef432081b510c6 0x1c2c0e480ef113a 0x2284348861b0c5e 0x1304073401f801a) (w 0x1834321864511f6 0x250a01ec5a90b56 0x3bc2c88311156a 0x7ec09f8a2680b3))))) (q (q (q (q (w 0x39c08d84550802 0x34a402c82f70bf6 0x7244ad8115021e 0x34563850701de) (w 0x1d42ff88a480eb 0x19841ab839f06de 0x227445385ab007a 0x353c43183a3108a)) (q (w 0x3bc0e4895b021e 0xf60068ac709fe 0xe0c5e880751149 0x18243228357073e) (w 0x13fc01e865d0cca 0x353c563884510c6 0x3bc00f88b10746 0x3430d862f0e16))) (q (q (w 0x2284348889d114e 0x1c2a00fc8a31132 0x36c27f862f158e 0x2264348801f19d6) (w 0x460068011115a 0x19bc335838d15b1 0x18f456c8b7e803f 0x200c389801f0bf2)) (q (w 0x141c28086bb0f7e 0x25bc3cb8793148e 0x29e200fc4151282 0x2f4413b403d8432) (w 0x2d9203ac6090c8a 0x1dac3c48d330506 0x24ca03ec3f90afe 0x12ec10c843f0822)))) (q (q (q (w 0x1f3c5e785a11496 0x171c02480050d5a 0x1e1c3fe894f152e 0x1994533850f0f02) (w 0x39407b89d70ce6 0x1c3c09c80f510b6 0x1674439891f0a5a 0xd5c0fc857f0a86)) (q (w 0x295c2fe830f06b2 0x1f439683f90f6e 0x340fa892911de 0x3844a88d328093) (w 0x24f433589710b7e 0x17e40fc80490d0e 0x1edc52b88730bfa 0x24a403e88030e5a))) (q (q (w 0x3dc1fc857f11de 0x126006813901ca 0xa3c01c8c8d0659 0x35642a3854902de) (w 0x93a043c5a30a66 0xe2c2f9833705b6 0x19bc0a984c50b72 0x48c40d87fd0cd6)) (q (w 0x72c43b89d71006 0x216c523883b0356 0x3740778991000e 0x24f44b783a309ba) (w 0x183431c864309fe 0x2c044d887850c02 0x168c4778929001a 0x10b427380491226)))))) (q (q (q (q (q (w 0x206a046c91f082a 0x148c0e584b50182 0x13fc0c181851322 0x20ec0918152815b) (w 0x84c06e80ef0056 0x168c4628b13032a 0x262455f8b588057 0x2be3c98a970f1e)) (q (w 0xac07781cd1075 0x2b405783f5032a 0x41449e8cfd10ee 0x294c42d8383073e) (w 0x253c35d89890f3e 0x24a44a087970f1e 0x15e4273800d11de 0x2341ab891f082a))) (q (q (w 0x10b40248913010e 0x4459588c5115a 0x105c20982008057 0x134c26e80f701ca) (w 0x20044c4879109b2 0x17c42dc8b990ffe 0xe420684870a22 0x15240b7838307ea)) (q (w 0x10b42998d590a8e 0x25c58f40878b46 0x11bc0b381870346 0x2ac0a9835300ee) (w 0x12d443b881b0246 0x1c0d581cb1076 0x2b1c29187fd01ba 0x13fc288896f1322)))) (q (q (q (w 0xe8c42d88ef1252 0x14045ee408d801a 0x2ae4b787130a0e 0x7340c88027198d) (w 0x20ec1fa81230a9a 0x2ac06e80ef157e 0x16ec2de86a710ee 0x198c5cc86090c72)) (q (w 0x139c2d1816d011a 0x1aec20a8579085a 0x2a5c3c789890f2e 0x200c4a7879f0f26) (w 0x21c48f8941148e 0x244c00683a310b6 0x23bc46288ad0092 0xac343893d1252))) (q (q (w 0x11b2013c0111656 0x23605583110bf6 0x206c054817d0181 0x48c0e681cb096a) (w 0x134441d89910a46 0x21dc58f808d01de 0xe7c67e80af0536 0x200c01383570706)) (q (w 0x253c52386bb0f3e 0x15e420a89410f2e 0xe8c42d8087123e 0x24a40158687127a) (w 0x124489800d11de 0x2cac00888c5115a 0x26245ce82a68023 0x9e40287ff0dc6))))) (q (q (q (q (w 0xae304863906f9 0x265a024c11108d1 0x42c5fc8017092e 0xa640c680d102d6) (w 0x13fc09685b51a8e 0xd7a00bc8eb124a 0x16cc00b4087963e 0x262424b8636802f)) (q (w 0xac44387ff0bb2 0x9ac00b86630c12 0x23ac492891109fe 0x5e0878685010e) (w 0x1ea436a84b90a51 0x77435186e30722 0xd6400b81cf1032 0x21d4027835706b6))) (q (q (w 0x353c488892511d6 0x141c0e48d2912b6 0x247200bc00d158e 0x244449288eb00e6) (w 0x13a00bc017009f 0x5c481883919b2 0x1b40e286de802f 0x5e00b8a8c809f)) (q (w 0x5c00683a310b1 0x2d0a00bcb4f0022 0x1c2728875039a 0x240c4928a4d10b2) (w 0x31d407a80dd001a 0x2d3c0088017151a 0x1d1a00bc0111156 0x12a41e783e716b2)))) (q (q (q (w 0x1ce28981150222 0x198c2d88b1f0135 0x135c10f84d8810f 0x2d3a046c9890ad6) (w 0x1c7c473409b951a 0xac335866f192e 0x18e40e48027176a 0x2a65ce841c8057)) (q (w 0x2ae08a805f075d 0x8c3d485fb1779 0x1ab45ce86db0dc6 0x21c14d8bdd0fba) (w 0x24941ab835b0056 0x9c563850709fe 0xf22013c5370392 0xb243a386db0152))) (q (q (w 0x444013807308d2 0x2ac0668d2910ea 0x32d441c81c91a9e 0x21644928c750a6e) (w 0x240c455800d0746 0x240c65a8a4c804f 0x4400b809b004e 0x5c00888c2802f)) (q (w 0x9e02f813a802f 0xae0e480711289 0x2c0a02fc2310ce9 0x20403b87a70c0a) (w 0x54455f84d10cda 0x48c0e68989152e 0x250443a878f0f26 0x21640038579082a))))))) (q (q (q (q (q (q (w 0x3742168925123a 0x2a9a039cc7501ea 0x4f425b8111035e 0xac06680ab1a52) (w 0x4e41d180710392 0x318c0e6805a8057 0x7cc1fd802480b7 0x1b14356809300d6)) (q (w 0x19c438d850712c2 0xd6456282cf0586 0xe4c08c811706b6 0x33f40dd819f12ca) (w 0x318c2dc805b10ea 0x24441d18859085a 0x23ac01588390272 0x7a012c00d124a))) (q (q (w 0x34012891d0af2 0x1d9c5de401f91d6 0x19bc4b883c11a66 0x17f42fc81f9061e) (w 0x200c39687b70a82 0x24440fa83f900fa 0x21d42a8805b1506 0x7c526800700e6)) (q (w 0x249447583a310b2 0x2a34342800d085a 0x5c46188ab169e 0x174c19540078022) (w 0x1c0088934803f 0x960f7830e8023 0x264a015c1011531 0x188402f405b82ba)))) (q (q (q (w 0x36427d84ce80bf 0xc14521835500d7 0x1f6019809e80e7 0x3e2040c62117a1) (w 0xf9c587409398ea 0x2a663a899c813f 0x1d7a056c3e91049 0x1a1c34440af87d2)) (q (w 0x30e077871c8183 0x2832066c6870209 0xf9c3a940d18376 0x36e1f4875a81b3) (w 0x106a070c1d50815 0x1a1c0b040f987d2 0x42e34384f0820b 0x2ba09ccbb512e1))) (q (q (w 0x3ec0d340418082 0x42e1c0810a815f 0x317a043c39f010d 0x30ec427414f8c32) (w 0x186c62f893882a7 0xfd4208845682bb 0x317c301888e82c3 0x14a424c80ac82d7)) (q (w 0x1e443d28b9d09ba 0x201440088030dc6 0x13fc5fd850a815b 0xb4c2dc8ac518c6) (w 0x143453e80ad0ce2 0x44458d8b230716 0x724055895b021e 0x5c600685510c36))))) (q (q (q (q (w 0x2cec19981290fcd 0x279c28581f1046a 0xef461d88210702 0x4a617f861b0cce) (w 0x4a420f8c3b0ca1 0x34c23741298aa2 0x9dc50c86451486 0x317447483bf172e)) (q (w 0xca458c8ad70bb2 0x5c4094853318c6 0xbfc30d8667001a 0x4a6003809b029e) (w 0x3e425a80bf1029 0x2e7426e8c290a52 0x2b437187910f4a 0xb4c40288011006))) (q (q (w 0xa4c0b684cf0c2a 0x14d42858b4b050e 0xe2c4bd8053009a 0x143453e81c9169a) (w 0x14ac096800f0212 0x24333800d077a 0x2c6c17f8333046e 0x2c7c43a400f8c36)) (q (w 0x29f40078c5f041e 0x2d341c5850d0d46 0x256c08781111636 0x186c0e48d4f0156) (w 0x2640a9400f801a 0x26630d8281083e 0x32d448140ab801a 0x3c05540ad8502)))) (q (q (q (w 0x3e04d80070252 0x2162055cc3b10a5 0x2cac45540bf9876 0x107c05f400f801e) (w 0x3421687fb09d2 0x70c2848c26817f 0x20e420f8859123a 0x340e98b2b017e)) (q (w 0x21a007c007001e 0x2fe312817904d6 0x198433286450025 0x100408d4013873e) (w 0x4fc02c8a270bf6 0x45456385071a52 0x63a02cc1c912b6 0x1e9c0b38307166e))) (q (q (w 0x94c12d82290112 0x198c14682930532 0x250c31b411b8706 0x1ffc40089890f22) (w 0x14dc29a811b05a6 0x199c0878285123a 0x24440bc80868237 0x21d4312826b0236)) (q (w 0x186c5958c751a9e 0x256c0878ac709fe 0x249442c800d0392 0xe8c59589ad09d2) (w 0x9da08dc00d025a 0x21c30486450172 0x46e08d833e810f 0x3c08d8b2b0159)))))) (q (q (q (q (q (w 0x1b9418940ad8136 0x1e3c35d89890046 0xf1409540238f2e 0xa145278a4903fe) (w 0x4a64f6815c8237 0x21641c08b0d0235 0xcbc0878a0b0a12 0x53c17f822b050a)) (q (w 0x303a08dc9ed0c32 0x1ccc30a85b508d6 0x10cc15884ff0c8a 0x2cec12c8333158a) (w 0x80c29a807f0452 0x292453e8b0d0f4e 0xbfc30d8a4f0702 0x4ac61a88588257))) (q (q (w 0x7240968b2b0236 0x2640968141001a 0x26600780ad001a 0x1a4448e8c3f0149) (w 0x15c43c08b4f129e 0x2442056c6671456 0x48c05f411b9656 0x136421c8c4f10ea)) (q (w 0x253c27f89890f3e 0x10544a0896f0f1e 0x30ec42c8403123a 0x34333842d02d6) (w 0x2b44d684e90236 0x2cac49240ad885a 0x26409480ad032e 0x123432e400f801e)))) (q (q (q (w 0x1adc26385a919b6 0x353c43b83b702d2 0x1904343816501fa 0x266007800d0c3e) (w 0x9843ee8059123d 0x9ac14d82230d5a 0x23bc29f80130802 0x10dc26c83a310b6)) (q (w 0x3c0e4892904a2 0x2b60068ac709fe 0x8c47388031545 0x1644a1835b148e) (w 0x20dc35687c90b0e 0x2b422c86370802 0x43c088811509b2 0x353c43b895b086e))) (q (q (w 0x8e44778099127a 0x10b4007892904a2 0x3c49a800d0392 0x291c1c88c1e8047) (w 0x1f142dc84dd0d6a 0x161c2b3893d0822 0x15441158889110a 0x8a02cc2391252)) (q (w 0x44007883b09d6 0xcda011c00f118a 0x14fa04cc6010c1a 0x72421b8a2b08b2) (w 0x20ec0068011118a 0x8e0078023120a 0x23141a083a310b5 0x8c008800f001a))))) (q (q (q (q (w 0x1a1c23a8bde815b 0x157c0af40bf9962 0x188411589c300b2 0x137420080f880b3) (w 0x20044c4879109b2 0x247c56c86710ffe 0x43c08b826700b2 0x24a412888ef033e)) (q (w 0xd641ad8d290726 0x6ec562850719fa 0x344628935127a 0x4400780ad10ee) (w 0x99c24a878080b3 0xafc2ad40fd9456 0x13fc0ce869f0712 0x6ec67e8ac506ae))) (q (q (w 0x244c0088023077a 0x2b443b893d00b2 0x8e00788c5001a 0x33c42b084ab10c1) (w 0x3340b240599abe 0x1db422985248237 0x29444c4810f0f42 0x46c42d850914a6)) (q (w 0x21dc00681bb118a 0x1a1c008800f015a 0x8e00789350046 0x2b65f485e702d9) (w 0x104409e895909b9 0x2b4230845700ba 0x4c21b84d907ea 0x216c27f805f0702)))) (q (q (q (w 0x55c61d8ac5123e 0xbfc18488ef1252 0x353c43b81c90046 0x9da056c00f001a) (w 0x143403a8b1f00e6 0x14cc310805f0652 0xa8c331412b85fe 0x264209fc4ff07ea)) (q (w 0x5520a0c4d502c2 0x2c7c13b80990572 0x198c30486450652 0x5b45f4814109fe) (w 0x168c011800f0702 0x1b8c0ee881a8133 0x30540a087a90992 0x10dc04c885b0a12))) (q (q (w 0x21dc0e480ad1226 0x266007800d1a9e 0x244c056c12b123d 0x26244a78a2b1282) (w 0x1c409e86db0db2 0x7240118099120a 0x3c0068d4f10ee 0x7244ad810f126a)) (q (w 0x34007883b09d6 0x8c20f83988133 0x4a095c00d001e 0x15c3aa82590bd2) (w 0x80c4e08229043a 0x26d453e8a7b11e2 0x13fc1c089e71292 0x14dc61d8ac510b6)))))))) (q (q (q (q (q (q (q (w 0x22b4011842d016a 0x2642009c00f001a 0x2c3417883810e86 0x3f4489820b1996) (w 0x4ac41d81c9120a 0x2d6011800d001e 0x22b405a80131269 0x20ec27580990392)) (q (w 0x4e007800d0256 0x13844a0810f0159 0x9dc32280728133 0x17c194850d163e) (w 0x23c202fc2ff0a66 0x25244da8321043a 0x28ec23140ad8702 0x2d65e9868702ca))) (q (q (w 0x24d400780230026 0x16c1e4400f801e 0x8e57d86708027 0x37402dc9e7151d) (w 0x3f405b882081fb 0x208205bc0dd13ce 0x43c05b81c30392 0x10bc62f89e7016f)) (q (w 0x3400780dd0c36 0x116a00bc42d002e 0x2dc29540fd809a 0x186c4d9869113ce) (w 0x13a400683bd01ba 0x5e0078017000e 0xbe205bc4b51419 0x2cac270894f0f3e)))) (q (q (q (w 0xef4295810f083e 0x4ae06e861b001a 0x1e00b800f000e 0xb0c164833916e5) (w 0x5e0e4826f0792 0x1ab410c8bcf0481 0x43c0988115066e 0x1b5c0e7881a8283)) (q (w 0x1e5c27f86e30322 0x11ca0a7c4e11416 0x188438b891f0ae6 0x4c408a814114da) (w 0x3744898b4b029e 0x22b40e488ef1252 0x15544c8414f83da 0x2f3c331824109fe))) (q (q (w 0x4540a086ad0c02 0x2e3a0a0c1c90262 0x2e6436b85290b76 0x140428386e30f3e) (w 0x282c3cb894f09fe 0x54e00681c909c2 0x5043568bcf0491 0x247c0a98131022a)) (q (w 0x37c076842d00be 0x21dc1c6838b0e1e 0x200c00b82ff0726 0x231407482a50e96) (w 0x3449a85a301de 0x4c649488ef001e 0x149c41b84b715b9 0x1b8c3cf813b0a52))))) (q (q (q (q (w 0x1c404c8797129e 0x8440638131120a 0xe4443b82ff029e 0x5c1c58393071a) (w 0xe0449a8b8703da 0x23143a5870f1006 0x72407480df054a 0x20ec09980ed01de)) (q (w 0x23bc494800f01ba 0xf2a04cc00d115a 0x1ab41c98395179e 0x1d344b080470152) (w 0x1ea43cf89911416 0x30540e1850906ae 0x216c18d80f301c6 0x3c06e841f05fe))) (q (q (w 0x4b400688ef1252 0x22b449e80990022 0x2664f68007800e 0x10543d086b31215) (w 0x42063c9910a4e 0x2640038935016a 0x1cc00f8276800f 0x2322008c6ab0a66)) (q (w 0x7a42a0407388fa 0x1c2438387b312c2 0x2d60898a1e8133 0x2d3c00786911499) (w 0x1a444818cb501c7 0x67c43a40f3969e 0x2474052810f0246 0x38c003866718ea)))) (q (q (q (w 0x2d3c3488129001a 0x4c65a78691124a 0x18943d3860f0171 0x734025812311ae) (w 0x21d41c986ee8097 0x291c3cf88030096 0x244442c84dd129e 0x37409884150ae2)) (q (w 0x340718c75000e 0x1a44094800f01ea 0x65a025c0f3169e 0x1a44003804b124a) (w 0x20fa025c33f169e 0x16c41c40e3936e 0x3c595805b81ba 0x27b409540f38096))) (q (q (w 0x12e079804b001e 0x31e0e18509018d 0x214c42885710051 0x214a014c0c710aa) (w 0x216a063c83301d2 0x12c00780f50236 0x20ec49480a281e7 0xd0443b40a381de)) (q (w 0x3cc49e80a3033e 0x24a4003800d11de 0x3bc41d80f510b6 0x24d4025800f118a) (w 0x279c09940f38096 0x46e025800f01ba 0xdb42868ae10291 0x46c04881299722)))))) (q (q (q (q (q (w 0x2414003800f01ba 0xc82079c0f30096 0x3cc49a412b8a1a 0x47444140f38096) (w 0x28c0cf83db10ee 0x23bc49480dd127a 0x3bc41d842d09ce 0x10b422385608147)) (q (w 0x15c448f80ef1076 0x3405180bf1226 0x7400780f510b6 0x12c0798929000e) (w 0x29244a48224803b 0x216a051c381015a 0x1ec48980a306ee 0x3400780dd0236))) (q (q (w 0x7446280f3000e 0x1e02589350096 0x2292007c7f51141 0x764e488a30ade) (w 0x26244fb813f09ad 0x12e00386290fc6 0x28e26e81c90881 0x3054422857d10a1)) (q (w 0x18a43f587a50032 0x28c1d58826815b 0x15dc455400f801e 0x7c28680108147) (w 0x14cc19489390c82 0x2fe3ce80a3123a 0x248a079cbb50549 0x22aa08dc8b10aee)))) (q (q (q (w 0xf04566411d9466 0x14a433586710186 0x1aec24c849f189e 0x1fac3d289610fda) (w 0x253c27084dd008e 0x36a098c6290fc2 0x11c25185070a02 0x1604451413389c2)) (q (w 0x4c4099413b8af6 0x253c3f1898909ba 0x18a43f587a50fc2 0x5b403989f6827f) (w 0x242401780d516f2 0x151c1fa88b10b02 0x1c00c8d59051e 0x1ce2d18c530a66))) (q (q (w 0x13745cc849f0271 0x4e63318639001a 0x1804321802f16f1 0x168c6528662805f) (w 0x52648c813e8283 0xe4c2fd80c30119 0x154c60686710cd6 0x137409884e1008e)) (q (w 0x25844a787e30032 0x1cd2046c6290fc2 0x16c454e854702da 0x1904299839f0022) (w 0x1e3442c4011803e 0x14cc06a85d10022 0x28c48e879d023a 0x4600380191186))))) (q (q (q (q (w 0x1f844b08bb5027d 0x4bc049401f8c52 0x149c01080c90386 0x13fc26984d70946) (w 0x11c67182b50e42 0x138426e83e90822 0x1fac4c4894f0f4a 0x3431487e30fc2)) (q (w 0x1a1c281813b0aa2 0x1c00c801d0c82 0x8d41f6800e8127 0x293c275833301ba) (w 0x188452482ff13ce 0x43c09f8419083e 0x13745da84e107d2 0x154409d8623015a))) (q (q (w 0x1fb43718019003a 0x1e943f08961129e 0x1c00686290fd6 0x1c00c80930ef2) (w 0x5bc4718072801f 0x7600785330b46 0xca428680750281 0x18842d1854707ea)) (q (w 0x72049c5330102 0x50200ec0730d0e 0x356400e828f0c02 0x14cc2a383f518a6) (w 0x76003800f0b46 0x25460d860102ed 0xec269850d09fe 0x168c299854707ea)))) (q (q (q (w 0x50406a802e8077 0x217c2c083811212 0xec28486871162 0x18a43f1898909a6) (w 0x14cc2a383f5003a 0x3c2d180070032 0x11c23d809e803b 0x138426e85230192)) (q (w 0x1e9426b84d30042 0x1fac27f8989129e 0x18a465887e30fc2 0x74576811b085a) (w 0x3c29b80070032 0x9e41478138803b 0x15443f08961129e 0xfd426984ff18a6))) (q (q (w 0x3c2d185330a8e 0x7431487e31312 0x24c0074021800e 0x14cc0108d59000e) (w 0x22f2010c00f0b46 0x6424f85530266 0x1844198402f87d2 0xa3c0a0403b8c06)) (q (w 0x151c2a48d5907ea 0x25842d182d30076 0x19c41c586290fc2 0x1f8c4c4800f005e) (w 0x2bb421687eb0f4a 0x43c4b08bb509ba 0x253c00c802109c2 0x1c00e86290fc2))))))) (q (q (q (q (q (q (w 0x37418b804a80e7 0xb2c2a38603085e 0x43c333800f0b46 0x18a43f0894f09c2) (w 0x24e0398007003a 0xe043ed85771089 0xfd44fb814101ba 0x258400782d30126)) (q (w 0x43c3f587a5182a 0x253c00c802109c2 0x3400e86290fc2 0x314a007c073000e) (w 0x4200ec53319ce 0x31d400f4011801e 0xe4c01184dc8043 0x1ce01089388047))) (q (q (w 0x10b400688c30022 0x6400780a3023a 0x3c05f8011800e 0x21d2049c0070032) (w 0x43c310805f0046 0x28c48e853309c2 0x4400c800f0f3a 0x18a43f08961129e)) (q (w 0x3e003800d0126 0x1f844a78ab91109 0x4600780070c52 0x20fc08780ef18d9) (w 0x17e1158a5904c2 0xe0c0b6856d0cc5 0xc04464805f0b56 0x23240078007001a)))) (q (q (q (w 0x165c47c80a10b2e 0x3c11580070032 0x137424c813280bf 0x232443d857b189e) (w 0x6448b893111ee 0x1f844a787e31312 0x58a049c7eb0f4a 0x17c04980958d0e)) (q (w 0x3c00680110c12 0x18a43f686e30aa2 0x30444424011800e 0x248a02fc22b04c2) (w 0x215a050c9170ade 0x14ec3f983150b52 0x33404e40a38ade 0x13fc0518a6f0a8a))) (q (q (w 0x6406189f709ae 0x1f8c4c487ed0d76 0x187c1db86bd0326 0x138426e80470a2e) (w 0x1f844a7868716ea 0x22f204ec0070c52 0x282051c8bb0ade 0x6400880a3013a)) (q (w 0x126406d409d800e 0x2dac26e87d11852 0x246443781bb189e 0x2b600c857b0ade) (w 0x12d40878a070ed9 0x2b44368c4f09c2 0x1fac4a787a5013a 0x1a1c00786290fc2))))) (q (q (q (q (w 0x3400c80110142 0x15440104011800e 0xcdc1c586708043 0x15a44f286110b72) (w 0x13742708411021e 0x31c4310894f12c2 0x44056c22b013b 0x52205fc007001e)) (q (w 0x28c63a857b0ade 0x340088019017e 0x15d404640c9800e 0x31d400c890b121a) (w 0x6405f80a30192 0x46003800d0022 0x137427080470151 0x17a051c7e1129e))) (q (q (w 0x4400785330172 0xe7c42f405f800e 0x20403a81410f1a 0x3c05c8621167e) (w 0x168c299854707ea 0x92c47140bf800e 0x168c629868704fe 0x32405f88c88193)) (q (w 0x313a05fc00f0022 0x253c05184dd086a 0x843f587a50fc2 0x27dc07280f701de) (w 0x162010c0190c52 0x340c414880f04be 0x17c05f802110ca 0x3c629820d001a)))) (q (q (q (w 0x168c299854707ea 0x2962010c0070022 0x217c41f80870446 0x134c07784ff1962) (w 0x2e42a383f513ee 0x26243c6800f0b46 0x16600386290fc6 0xd5c01f843d0091)) (q (w 0x27dc025813d026e 0x14dc00c80ef0392 0x1fb437187e318ea 0x126003800d0c52) (w 0x208202fc1230075 0x502043c83f020a 0x217c495839f07ea 0x17c4c38b1f0766))) (q (q (w 0x184402480870246 0x1e3402c86030c12 0x44003800f0b46 0x13fc0a5866280b3) (w 0x43c293809102f2 0x15d427081bb1212 0x248c42f883f10f6 0x168c0038019001a)) (q (w 0x17e010800f0022 0x13fc42081bb0a4d 0x1a1c6588785019a 0x1fac4a787a500be) (w 0x1e3431480490fc2 0x1c00680110b46 0x21e04884cc80bf 0x17da02cc05900bd)))))) (q (q (q (q (q (w 0x1fac16087a514d6 0x211c0e1862913e2 0x1e1408584ff06ae 0x16446482430d0e) (w 0x168c29b8007001a 0x8ea02cc00f0022 0x30c26b84d90862 0x10d4017405f808e)) (q (w 0x17c1c98c4f0ce2 0x13740988bb509c2 0x262429b80190092 0x1f844b0894f0fc6) (w 0x3431487eb0f4a 0x8400885a3000e 0x30a416b402f80b2 0x25840e480f30222))) (q (q (w 0x137402387eb0f4a 0x18a43f0894f09c2 0x7340a187ae8093 0x21940248829138a) (w 0x211c338838b0726 0x1e9426e8c150aa6 0x1f843f5894f12c2 0x15d445a86230c52)) (q (w 0x3402c85370032 0x22f42ba88b90b3e 0xbc00380190042 0x4600780110b46) (w 0x38c3148ba5026d 0x207c0e588e5107e 0x25408788f902b2 0x1fca010c5050456)))) (q (q (q (w 0x30423184af09ee 0xbe5e986870d4a 0x118c25784f7173d 0xbc2b786a50182) (w 0x2845d4868717a6 0x8617f80210a6a 0xbe418856f1065 0x1c00680210031)) (q (w 0x1a010c011001e 0x84007822b013a 0x10424c86368093 0x4f426e8bb50a52) (w 0x26244a789610f4a 0x1fac08885070dc6 0x2b143f687e30fc2 0x72431489f712b6))) (q (q (w 0x15bc428405985a2 0x164017841f0156 0x1c00c800d1876 0x3a42b789d280bf) (w 0xbe06e802f018e 0x22c37c81e11105 0x9340178a590122 0x2a4c18e81290052)) (q (w 0x17c06e88f513ce 0x341de862305fe 0x840088309001e 0x8600380190092) (w 0xdc08480cf1635 0x2c3466583810a1a 0x82c64782cb0c06 0x44007802100f6))))) (q (q (q (q (w 0x14345b882768023 0xbdc66488748043 0x43c08a8111090a 0x14144618c75026e) (w 0x24e409b810f0456 0x2f6c21680591a9e 0x1b8c3f081c90032 0x1f8c4c487ed0d76)) (q (w 0x16c46140298c52 0x3c006802901de 0xb6400380111072 0xa600380190022) (w 0x1aac18982f719ad 0x7c3f680930d76 0x3446185510c52 0x29640f68c75085a))) (q (q (w 0x2446558259050e 0x4416c822b17b6 0x3c00380190052 0x4941f78274805f) (w 0xbc2828d1f023e 0x4416c8551001e 0xbe01480070032 0x335c30883050059)) (q (w 0xa1c039822b0d56 0x10b4115825704b2 0x2f6c04882d90aa2 0x3c01480191186) (w 0xb60038011001a 0x32a44f8810f0c59 0x104418d83570c46 0xb04159875912ae)))) (q (q (q (w 0x9ac138822704b2 0xbc06e802d0256 0x2f6c16c80290122 0x3c0038019001a) (w 0x28bc00340298022 0xa40078cf10822 0x7e00f8922805b 0x7c492808d1271)) (q (w 0xb7200fc01919f6 0x253c41984e10392 0x135c24083e70fc2 0x27dc31487e31312) (w 0x3640e48a9a805f 0xbc4a189251072 0x64016850119f6 0x1b8c01485370022))) (q (q (w 0x12043f0894f0fda 0x18a43f1898909ae 0x2934003800d13ee 0x30fc3b6402f8022) (w 0x11a41ab804b0b62 0x250c06c80030002 0x6467d8925123a 0x12043f0894f001e)) (q (w 0x262426b850113ee 0x31d400f86290fc6 0x3400880290a6e 0x4401688c3000e) (w 0x96c1c58aac8003 0x2e410381ab0076 0x30fc311876d1106 0x3401489030122))))))))) (q (q (q (q (q (q (q (q (w 0x1c00c801119f6 0x406e801f001e 0x253c63a80290a6e 0xb446186290fc2) (w 0x1c0068011005e 0x88c69b832e8003 0x18ac32b865b0042 0xdfc17f820b0a9e)) (q (w 0xa400788c1161a 0x332a001c0070002 0x4001800781ba 0x256a000c00f0052) (w 0xfbc44240038222 0x454013400d87e6 0x463348b4e801f 0x2f200fc11f0fa5))) (q (q (w 0x1c7c5e74021814e 0xe4416183cc804f 0xb611a8cd68053 0xf3a017cbb51261) (w 0xaac2e040378592 0x11c06d40498cd6 0x1562025c4dd09c2 0x14a202cc22b0c42)) (q (w 0xb3c25e806f066a 0x3bc09b405b8396 0x1ce15a896880bf 0x1ee26482e50189) (w 0x176a046c2c7171d 0x32049c467090e 0x8ac12b8bc5010a 0x3b4356400d803e)))) (q (q (q (w 0xae42ec408581be 0x8204ac5690aca 0x1a5c318402180f2 0x12dc56140798c36) (w 0xf8c1478342813b 0x2860eb848305ce 0x2ba03ec29100f9 0xd2c0c840a3839a)) (q (w 0x16b437640a78312 0x2be00088c68157 0x221a041c2e70105 0x29b205cc6171612) (w 0x1982030c06900c2 0x19c2034c6630bba 0xfdc55440bd8726 0x126024866e817f))) (q (q (w 0x312060c4b70a45 0x66a063c1df05da 0x75444140c98de6 0xcc248840c819b) (w 0x14a44a784ac8067 0x366045897481ab 0x136426b8481013d 0x188421182f281b7)) (q (w 0x152414b8a7c81bf 0xcda071c533041e 0x1884118832b057a 0x3ce1a38b9081cb) (w 0x34c07980d71645 0x2e440678b2281a7 0x34c30a834d06a2 0x34e17f85330c42))))) (q (q (q (q (w 0x34c11880e304ed 0xbfc067833281af 0xc7a079c62101ae 0x3de1078549052e) (w 0x3cc07b8b1904ed 0x188406980d70ace 0x2c5a069c2ff0a66 0x35e10886d3076a)) (q (w 0x15a404a823508dd 0x14cc31080d70cee 0x2c9204ac0d305fe 0x11c418f8277099e) (w 0x152421383b50b4e 0x2600482110da6 0x1d403482f50a8d 0x3942ec850d0b46))) (q (q (w 0x21342b38057084a 0xbfc31080df046a 0x151a02bc5330652 0x25402b85a307da) (w 0x34c17f853301ae 0x1e6c4c2802c80af 0xbfc06b80d301c6 0xdb413b402d8a66)) (q (w 0x102407b831f0b6e 0x242a58549076a 0x8d41f782110da6 0x18842b385650656) (w 0x2606982ff0a66 0x1aac035850d1125 0x15c5d486410ba6 0x2417f85330652)))) (q (q (q (w 0x8d4569884c8013 0x1e6c17f85330c42 0x14cc06b800901a6 0x14c4295400985fe) (w 0x146a02bc2ff1526 0xaa034c46708d6 0x16ec26f402b83b2 0x24e247809280eb)) (q (w 0x13a04ac4130139 0x98c046404f859e 0x15d4490408d81e2 0x15bc48a409d920e) (w 0x1c942ae40d39242 0x8ac02c839d130a 0x29c147819080b3 0xbc02540a78442))) (q (q (w 0x24542be88ae805f 0x1cfc3eb804881af 0x2c7c5148b388093 0xccc43c823706c2) (w 0x43c08989471636 0x37e00482ff107a 0x186c06e8057112d 0x3961f089dc81c7)) (q (w 0x34a036c06d1039 0xb241e3405980b2 0x16f438f8bdd0fba 0x3c6338844313f6) (w 0xe2c1c986a910f1 0x3de03c893681e7 0x23440087911285 0x2b6458e897d0ce2)))))) (q (q (q (q (q (w 0x2cc05289210ae2 0x29649f88f3125a 0x19c2008aa701d5 0x1b8c3d480d48167) (w 0x1ea41e840eb8db2 0x34fc46341058f2e 0x24ec06d8d1b169a 0xe2c26c86290036)) (q (w 0x200c5de86710bf6 0x1e043f084dd148e 0x126424d84b9096e 0x1aec479852901aa) (w 0x34fc4574109820a 0x24ec5a68011118e 0x17ec26c86290082 0x24844be866b0716))) (q (q (w 0x13744a18499093e 0x26244a789610fca 0x4243d0879f0f46 0x1ea020c1050d76) (w 0x3dc312869d012e 0x27dc40e893b039e 0x6c0328907115e 0x2a1441b806100ce)) (q (w 0x141c42e804115ba 0x23cc49685010a12 0x454088810f00ba 0x24fc09b811310f2) (w 0x24b400a401b958a 0x117448340159276 0xfd409e805d087a 0x1b8c09684eb13ee)))) (q (q (q (w 0x18a43f0894f0fda 0x2ec2030c93b0032 0x149c02384990a02 0x1374614852909c2) (w 0x18407688f3125a 0x1f843f5894f0f4a 0x115a030c93b0c52 0x104421889070992)) (q (w 0x1f841fa894f09ba 0x13ac00c862913ee 0x1840e3881d025a 0x5649b80151276) (w 0x1fe2030c0ad1275 0xbc1c880d50782 0x16e428085070ce2 0x30c2b284d70e26))) (q (q (w 0x13840118411008e 0x253c4b087a509ba 0x1f843f586bb1312 0x18a446387ed0fc6) (w 0x35c2c085330012 0x15443108061115e 0x24fc00c88f3125a 0xe5c44140239276)) (q (w 0xe2c0e686cd138a 0x217405e867110f2 0x138460a8553021e 0x253c4b087a509ba) (w 0x15dc45787e10fd6 0x5441e893b0032 0x24fc01189210c52 0x1c02c40239276))))) (q (q (q (q (w 0x337c0d888c7158a 0x1b2443c40078a12 0xba4028885d000e 0x21740ed8702805f) (w 0x18a43f1898914a6 0x15dc490802d118e 0x237401788af01ae 0x20f400c89370046)) (q (w 0x19c2011c93b002a 0x15942dc85e316c2 0x217420881db06ce 0x253c4b08a5309ba) (w 0x18a43f187e11312 0x18840168081118e 0x1a6c49f8015107a 0x248429980230d32))) (q (q (w 0x6406b88af0aee 0x1c43c402d9276 0x8c34d893b0032 0x1f422d4007805a) (w 0x10d4063825b120e 0x2074291808b096a 0x2b144c481c10f42 0x1c06680dd1566)) (q (w 0x13742708411021e 0x1a64174893b0032 0x20f4011869b005a 0x1e42e8509002a) (w 0x207409082090105 0x6c40e0888310f2 0x290446380dd0356 0x26243cf8a531566)))) (q (q (q (w 0x2174003878f129e 0x20f4011869b005a 0x2bbc49d4007802a 0xdc4635879a805f) (w 0x43c46b888301f6 0x1c0ed802f09c2 0x1a6c34c802d05d2 0x1e00a883d0046)) (q (w 0x2f1464182870ed9 0x24da011c79b053a 0x36006809d010e 0x81c011801f01a5) (w 0x1db2006c00d040a 0x24ec00c800d1a62 0x360038015107a 0x15dc4908bf50aad))) (q (q (w 0x34457893701ae 0x1e49d8019000e 0x3c5ce8111013d 0x262435084d900be) (w 0x24da006c7470e92 0x251200ac0070a42 0x6625a84c900da 0x1e3c5ce80f909b9)) (q (w 0x3ac5ce401f8db6 0x1c4c06d83590daa 0x7c394898908d2 0x141c08a800d0052) (w 0x2b14694895b0006 0x231c44b800d8392 0x7e41e88f3125a 0xd5c0938c6510f1))))))) (q (q (q (q (q (q (w 0x38c18d8b170e96 0x37c4ad80dd054a 0x23740e4801f05fe 0x241c65a883d00f2) (w 0x15cc2bc8937122a 0x5449f88af125a 0x1e2a00fc0070c36 0x256c26c883717c2)) (q (w 0x1f2441e88970392 0x23cc4838583196a 0x245400480070c46 0x3cc33740239242) (w 0x1e0417b85fb12c2 0x2232016c4d913ba 0x7340358175060e 0x3d442e80a712a6))) (q (q (w 0x1234325802d01ba 0x10b4274840d08d6 0x7b401c826d0046 0x31646298d5907ea) (w 0x2d3c34e85dd003a 0x24fc1de88af0ff6 0x14cc0038c63002a 0x248448a8009118e)) (q (w 0x10409e4009803e 0x454087800301d6 0x2f843cb400392b6 0xc232804b106e) (w 0x2b14694895b0a0e 0x76479892d0392 0x1c00e8cb51079 0x32d4003401d920e)))) (q (q (q (w 0x2c445836a8047 0x10bc42e8c450636 0x20f444b80e905fe 0x22bc00e80dd0046) (w 0x1c30d8015127e 0x15fc483801f1242 0x2af445780090a6e 0x4d2004c0070c36)) (q (w 0x1a005c0dd0206 0x3dc003401f969e 0x322017c8dd0047 0x21e40c487970376) (w 0xa740a2803109c2 0x28d40878123023e 0x142442e810300ae 0xbc1de861b09fe))) (q (q (w 0x6f443c4039800e 0x2c02b810f0246 0x18d427480f30072 0xbfc01783bd0c36) (w 0x1c00f8a8d015e 0x38c00d813c8073 0x282c3d4810f0dc6 0x7241de80070a4e)) (q (w 0x8200dc02f107a 0x29f440e8291039e 0xdac35180190f36 0x41c07f838b163e) (w 0x2d3458d80e3137e 0xef408780df00ae 0xbc41e81c9115e 0x139400d850910ba))))) (q (q (q (q (w 0xe430d80af0c6a 0x66003801f0d16 0xf3c1c68085179d 0x1b8c1ab8017001e) (w 0x1e5c18d874b1006 0x256c27080dd054a 0x72400d85090032 0xe431a84e5107a)) (q (w 0xbfc00f868b151a 0x22bc479892d015e 0x3e01780070c36 0x5e34585c50171) (w 0x138c2638a5f01cd 0x19ec28b860d0c92 0x661db8c810cfe 0x6e32385170cf9))) (q (q (w 0x862b180fd046d 0xc1413b82e50155 0xfd440e8021066e 0x22bc0fa80e5009e) (w 0x843604039898e 0x24542d284050a8e 0x6c27184c70072 0x320400b80190b9a)) (q (w 0x5e30d868b076e 0x141c0598003132d 0x24fc00e8ac5001a 0x43c0898879002e) (w 0x20f444b81c912b6 0xc2400488f3125a 0x10b4457802f001e 0x360038cb5000e)))) (q (q (q (w 0xc2441e889707a9 0x18c200bc02f001e 0x26c0034019951a 0x33dc27f802a8037) (w 0x3440de835706ba 0xa7443c801b19fa 0x43c00b8123023e 0x76006800f005e)) (q (w 0x2dac1ca8095004d 0x1e5c3a681bb1442 0x291c401894f0f3e 0xd6c01b402189c2) (w 0x2540148b6b17ba 0x253c3cf87970e9a 0x262405f8a471006 0x92013c4e10f1e))) (q (q (w 0xf1c07988e705ee 0x318c48a4025925a 0xaa449085b91496 0xf043ee80f10ce2) (w 0x1c479892d004a 0xbc457800f0012 0x2e0c1648bdc804b 0x23cc496871f004a)) (q (w 0x31ea012c02f115e 0xfd4340838b0076 0x2482014cb6913f6 0x31ec296853300ea) (w 0x9469983f50d02 0x72c40e8c570052 0x8443c81cd004e 0x200c52980bf10ba)))))) (q (q (q (q (q (w 0x1c4435d8989152e 0x1e3c3c98a470e9a 0x24b400d84e10f2e 0x3c184800911e6) (w 0x3448388af005e 0x110c490401b803a 0xc4463d83c10a66 0x2a40a880cb0202)) (q (w 0x134402e80630356 0x313c1fa868107f6 0x34cc22280c10a52 0x253c35d8a970f3e) (w 0x137442e87970f26 0x2425b8413189a 0x241c457800f0612 0x86017812d001a))) (q (q (w 0xb9404b804d0175 0x314458f823700a6 0x1844299803b0666 0x275404940258c36) (w 0x6a405180c5177e 0x1a4243816f0a92 0xcc206848f091a 0x315c30d802518f6)) (q (w 0xfc5318282804b 0x7d407280c3008a 0x21e401289150d02 0x72c0dd885d103a) (w 0x2400381ab0386 0x22bc017800f0612 0x6c00e800d120e 0xccc04c803c804f)))) (q (q (q (w 0x1dc3cd830701e6 0x76462b815100ba 0x207406e80f510ba 0x1a040fa805b01ca) (w 0xa6483861b122a 0x119402e84bb17ad 0x374002815115ba 0x2b740f986b0800b)) (q (w 0x1bc40028ac5005a 0xe4c08c811712f6 0x3c00488f3125a 0x1c0068907115e) (w 0x2482002c021005e 0x7b420a83f51936 0x1bc02d8a2517b2 0xbc004881d19ee))) (q (q (w 0x860068907115e 0x764002802510f1 0xa4010801b0612 0x24007800d003a) (w 0x199c0138007115e 0xe8c42e4005805e 0x64017800f000a 0x1bc2002c0070c36)) (q (w 0x135c49f80030a02 0x26245ff80bf09b2 0x4f408881150db6 0x225c00b81c900e2) (w 0x24b4002883d09d2 0xbc0078309000e 0x24dc0068907115e 0x260778d4c800b))))) (q (q (q (q (w 0x36002892d032d 0x4d2007c15b0c4d 0x54200bc0dd01f6 0x5e41e8017023e) (w 0x544062810f016d 0xbac12d80350062 0x1449b883d0116 0x22c06c8017059a)) (q (w 0x1a5c46e883d000a 0x12200bc007126e 0x2504209843115d6 0x253c4b080bf09ba) (w 0x14a43d0879f1312 0x327c2944019897a 0x444838cf71242 0x4600280070162))) (q (q (w 0x217467b84e51439 0x282c43c850901a2 0x43c08f829d0246 0x1a5c46e80170022) (w 0x24dc0038005107a 0x137421a85248023 0x1e044c4894f0f42 0x10e44c784dc802f)) (q (w 0x5e00b84d30862 0x62008c011003d 0x33dc43c80d10232 0x7640e688dd103a) (w 0x5c284885d03b6 0x32d4479892d120e 0x4400a893f001a 0x2072006c83d000e)))) (q (q (q (w 0x6ec0dc88dd05ce 0x48402a887904b2 0x2440d587bb001e 0x2374041881c801f) (w 0x4340e181c1006a 0x2c40ad800f10ba 0x6ac04884e5070e 0x96c55d80a0801f)) (q (w 0x21e440e808b05ce 0x70c0d881c111ba 0x1c002883d001a 0x5602180e08023) (w 0x189200bc22b0009 0x245410682070242 0x241c00b89210ae2 0x1c184883d001e))) (q (q (w 0x21e44968005032e 0xbac12d800d0376 0x72c40e808b01b2 0x3449b8005107a) (w 0x6e406c881c801f 0x5437f887900e6 0x3c46e869705d2 0x1c002883d126e)) (q (w 0x4442e800d0356 0x2942168588801b 0x4c31a835909d2 0x1c7c5a787c711ce) (w 0x141c312800304f2 0x256c5628879021e 0x148449f8d290012 0x24b40cb81c90c36)))))))) (q (q (w 0x8e4003862311e6 0x34077812d000a 0x15a001c02f126e 0xf2a004c147029a) (w 0x1d3425c863d011a 0x141c0688393016a 0x282c43c87970a02 0x43c093835709c2)) (q (w 0x24fc479842f1722 0x20f40e489370a42 0x2074044842d11ba 0x186c00484e9011e) (w 0x24b44d680af0046 0x3600280070006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,2064437),(2,2064552),(3,2064632),(4,9076775470949503017097),(5,1135006622168555585),(6,16912646281),(17,2064577),(70,17614096561584327188257083269163991089),(87,1474612),(94,1720444884026400799),(104,43984827441174),(147,138549136646276),(154,138548934615060),(172,1085478022457639057),(270,1085463728806232199),(335,138548733993092),(437,103915996954781),(458,210015244214303),(535,1144049557430255764),(541,1135006622436991110),(656,17114800369),(827,1107994921686679684),(934,3547457),(973,138548264091780),(1011,1144019871287582878),(1146,99517144924293),(1189,108313439240333),(1191,3383639),(1238,2040024),(1285,6174277654),(1315,3514711),(1378,6174277652),(1437,136901949825159),(1480,12617949332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x3406e80ff0269 0x13a4044807f0f36 0x237430d89ad0012 0xc00280af0046) (w 0x10ec42e4009800e 0xccc1148ac50a12 0x2bc17f861b000a 0x3606e80070006)) (q (w 0xd3c4a581e30319 0xeec22d815906d6 0x2cec114821d0fce 0x1e6c0938677096a) (w 0x21743cf81070a52 0x138427f8509129e 0x3408780cf1416 0x186c00489370a42))) (q (q (w 0x23740e480af05fe 0x26b409684e90046 0x2600280070006 0xe541e5849b0119) (w 0x200c0688393017a 0x21e428085070e9a 0x49c5058797148e 0x23d4087835709c2)) (q (w 0x10b4004842f1722 0x23cc09681c909d2 0x148449f802311ba 0x26b4057861b126e) (w 0x140038003125a 0x10bc47a829e8013 0x186c004883d0016 0x24dc290802311ba)))) (q (w 0x1c0018005015e 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h42 h43 h47 h48 h56 h58 h59 h62 h64 h81 h91 h92 h112 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,Z908,(R u42 Z1732 42),(R u121 Z2935 121)⟩,⟨⟨Z178,Z3987,Z178,Z178⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z3262⟩,⟨⟨Z496,Z4109,Z496,Z496⟩,(R u121 Z1268 121),(R u48 (R u42 Z2330 42) 48),Z3503⟩,⟨Z710,Z1545,Z2667,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z962 u27 27),Z1797,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z305,Z4022,Z305,Z305⟩,(R u21 Z1132 21),(R u37 Z1971 37),Z3317⟩,⟨⟨Z543,(R Z4152 u62 62),Z543,Z543⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2433 u107 107) u112 112),Z3547⟩,⟨Z751,Z1583,(R (R Z2777 u56 56) u62 62),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3940,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1010 u28 28),(R Z1840 u44 44),(R u121 Z3132 121)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1182,Z2043,Z3357⟩,⟨Z595,(R u21 Z1458 21),(R Z2565 u58 58),Z3612⟩,⟨(R u48 Z792 48),Z1609,(R Z2829 u56 56),Z3791⟩⟩,⟨⟨⟨Z150,Z3961,Z150,Z150⟩,(R u21 Z1050 21),(R Z1870 u116 116),(R Z3207 u122 122)⟩,⟨⟨Z465,Z4080,Z465,Z465⟩,Z1222,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3437⟩,⟨(R Z639 u5 5),(R Z1524 u62 62),Z2636,Z3649⟩,⟨(R Z827 u112 112),Z1656,Z2889,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,Z1757,(R u121 Z2939 121)⟩,⟨⟨Z183,Z4001,Z183,Z183⟩,(R u85 Z1104 85),(R u101 Z1933 101),Z3294⟩,⟨⟨(R Z507 u106 106),Z4113,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1288,(R u48 (R u42 Z2342 42) 48),Z3509⟩,⟨Z719,Z1550,(R Z2673 u56 56),Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z970 91),(R Z1815 u107 107),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u21 Z1142 21),(R u101 Z1995 101),Z3322⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1386 91),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3564⟩,⟨Z775,Z1587,Z2793,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3946,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1015 u28 28),Z1845,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1193,Z2056,Z3390⟩,⟨Z602,(R u85 Z1478 85),(R (R Z2589 u116 116) u122 122),Z3616⟩,⟨(R u48 Z796 48),(R (R Z1629 u28 28) u64 64),Z2839,Z3800⟩⟩,⟨⟨⟨Z156,Z3968,Z156,Z156⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z3226⟩,⟨⟨(R u42 Z472 42),Z4094,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1226,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3445⟩,⟨Z647,Z1530,(R Z2644 u116 116),Z3656⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),Z2900,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,Z1765,(R u121 Z2943 121)⟩,⟨⟨Z187,(R Z4009 u56 56),Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1938 101),Z3301⟩,⟨⟨(R u43 Z516 43),(R Z4144 u56 56),(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1311 u28 28) u58 58),Z2375,Z3515⟩,⟨Z723,Z1562,(R u37 (R u21 Z2719 21) 37),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z980 91),Z1821,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z360,Z4033,Z360,Z360⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z3327⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,(R (R u91 Z1390 91) u92 92),Z2511,Z3598⟩,⟨(R u48 Z781 48),(R u91 Z1592 91),Z2797,Z3775⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1036 u92 92),Z1857,Z3188⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1206 u56 56),(R u42 Z2135 42),Z3425⟩,⟨(R Z612 u92 92),(R u85 Z1488 85),Z2594,Z3632⟩,⟨Z806,Z1634,Z2849,Z3821⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z476,Z4098,Z476,Z476⟩,Z1230,(R u37 Z2285 37),Z3460⟩,⟨Z654,Z1537,Z2650,Z3665⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),(R Z2908 u116 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3914 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,Z1775,(R u121 Z3027 121)⟩,⟨⟨Z290,Z4017,Z290,Z290⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R Z3311 u112 112)⟩,⟨⟨(R u43 Z530 43),Z4148,(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1336 u92 92) u122 122),Z2428,Z3522⟩,⟨(R Z746 u47 47),(R Z1574 u27 27),(R u101 (R u85 Z2745 85) 101),Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3936 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,Z1830,Z3105⟩,⟨⟨Z399,Z4038,Z399,Z399⟩,(R u85 Z1168 85),(R u48 Z2020 48),Z3337⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4164 u56 56),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1449 21),Z2551,Z3604⟩,⟨(R u48 Z786 48),Z1599,Z2806,Z3783⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3957 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1040 u92 92) u116 116),Z1866,Z3200⟩,⟨⟨(R u65 Z450 65),(R Z4075 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3432⟩,⟨(R Z616 u92 92),Z1501,(R Z2615 u59 59),Z3641⟩,⟨Z814,Z1648,Z2856,Z3830⟩⟩,⟨⟨⟨Z174,(R Z3979 u62 62),Z174,Z174⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z3258⟩,⟨⟨Z480,Z4102,Z480,Z480⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3496⟩,⟨Z678,Z1541,Z2657,Z3689⟩,⟨Z901,(R u42 Z1726 42),(R u57 Z2923 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,Z920,Z1735,(R u121 Z2936 121)⟩,⟨⟨Z179,Z3989,Z179,Z179⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z3263⟩,⟨⟨Z497,(R Z4110 u56 56),Z497,Z497⟩,(R u121 Z1271 121),(R u48 Z2333 48),Z3505⟩,⟨Z713,Z1546,(R Z2668 u56 56),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z967 91),Z1801,Z3052⟩,⟨⟨Z308,Z4026,Z308,Z308⟩,(R u21 Z1133 21),(R u37 Z1974 37),Z3318⟩,⟨⟨(R u91 Z544 91),Z4153,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1378 91),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3559⟩,⟨Z771,(R u91 Z1584 91),Z2790,Z3760⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3941,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1011 u28 28),(R Z1842 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z404,(R Z4046 u56 56),Z404,Z404⟩,Z1187,Z2044,Z3359⟩,⟨Z596,(R u21 Z1462 21),(R Z2567 u58 58),Z3613⟩,⟨(R u48 Z793 48),Z1614,(R Z2830 u56 56),Z3793⟩⟩,⟨⟨⟨Z151,Z3963,Z151,Z151⟩,(R u21 Z1052 21),(R u37 Z1879 37),(R Z3209 u122 122)⟩,⟨⟨(R u42 Z466 42),Z4088,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1223,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3439⟩,⟨(R Z642 u5 5),(R Z1525 u62 62),Z2639,Z3651⟩,⟨(R Z828 u112 112),(R Z1657 u92 92),Z2894,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R Z1759 u106 106),(R u121 Z2940 121)⟩,⟨⟨Z184,Z4003,Z184,Z184⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z3295⟩,⟨⟨(R Z509 u106 106),Z4141,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1293,(R u48 Z2344 48),Z3510⟩,⟨Z720,Z1553,Z2700,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z971 91),(R Z1817 u107 107),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z335,(R Z4030 u56 56),Z335,Z335⟩,(R u21 Z1144 21),(R u101 Z1996 101),Z3323⟩,⟨⟨(R Z560 u107 107),Z4157,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u91 Z1387 91),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3568⟩,⟨Z777,Z1588,Z2794,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1016,Z1849,Z3155⟩,⟨⟨(R u1 Z420 1),Z4065,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1194,(R Z2059 u112 112),Z3410⟩,⟨Z604,(R u85 Z1481 85),(R (R Z2591 u116 116) u122 122),Z3618⟩,⟨(R u48 Z797 48),(R Z1630 u64 64),Z2840,Z3810⟩⟩,⟨⟨⟨Z157,Z3969,Z157,Z157⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z473,(R Z4095 u56 56),Z473,Z473⟩,Z1227,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3446⟩,⟨Z648,Z1532,(R Z2645 u116 116),Z3658⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),Z2905,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z930 u81 81),(R u43 Z1770 43),(R u121 Z2944 121)⟩,⟨⟨(R Z271 u5 5),Z4011,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1939 101),Z3303⟩,⟨⟨(R u43 Z519 43),Z4145,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2376 u106 106) u112 112),Z3517⟩,⟨Z724,Z1563,(R u37 (R u21 Z2720 21) 37),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,Z1822,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z363,Z4035,Z363,Z363⟩,(R u85 Z1159 85),Z2009,Z3328⟩,⟨⟨Z570,Z4161,Z570,Z570⟩,(R (R u91 Z1391 91) u92 92),(R u121 Z2516 121),Z3599⟩,⟨Z783,(R u91 Z1596 91),Z2799,Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1037 u92 92) u116 116),Z1859,Z3192⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3427⟩,⟨Z613,(R u85 Z1493 85),Z2600,Z3635⟩,⟨Z808,Z1640,Z2850,Z3823⟩⟩,⟨⟨⟨Z163,Z3976,Z163,Z163⟩,(R u85 Z1068 85),(R u101 Z1896 101),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u42 Z477 42),(R Z4099 u62 62),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1231,(R (R Z2299 u41 41) u47 47),Z3467⟩,⟨Z656,Z1538,Z2651,Z3666⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2909,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R u43 Z1782 43),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,Z1129,(R u37 Z1961 37),(R Z3313 u112 112)⟩,⟨⟨(R Z533 u27 27),Z4149,(R Z533 u27 27),(R Z533 u27 27)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2429 u107 107) u112 112),Z3524⟩,⟨(R Z747 u47 47),(R Z1579 u27 27),(R u101 (R u85 Z2746 85) 101),Z3735⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,Z990,Z1831,(R u57 Z3117 57)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,(R u85 Z1169 85),(R u48 Z2022 48),Z3339⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4165 u62 62),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1452 21),Z2557,Z3606⟩,⟨(R u48 Z787 48),Z1603,Z2823,Z3784⟩⟩,⟨⟨⟨Z139,Z3958,Z139,Z139⟩,(R (R Z1041 u92 92) u116 116),(R Z1867 u116 116),Z3204⟩,⟨⟨Z455,Z4076,Z455,Z455⟩,Z1218,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3433⟩,⟨(R Z617 u92 92),Z1511,(R Z2616 u59 59),Z3642⟩,⟨Z815,(R Z1653 u92 92),Z2858,Z3833⟩⟩,⟨⟨⟨Z175,Z3980,Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1906 37),Z3259⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3498⟩,⟨Z697,Z1542,Z2661,Z3690⟩,⟨Z902,(R u42 Z1727 42),(R u57 Z2925 57),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,Z921,Z1750,(R u121 Z2937 121)⟩,⟨⟨Z181,Z3990,Z181,Z181⟩,Z1102,(R u37 Z1913 37),Z3291⟩,⟨⟨Z499,Z4111,Z499,Z499⟩,(R u121 (R u91 Z1274 91) 121),(R u42 Z2336 42),Z3506⟩,⟨Z717,Z1547,(R Z2670 u56 56),Z3710⟩⟩,⟨⟨⟨Z61,Z3920,Z61,Z61⟩,Z968,Z1810,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4027,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1140 21),(R u101 Z1985 101),Z3319⟩,⟨⟨(R u91 Z546 91),(R Z4154 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1381 91),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3560⟩,⟨Z772,(R u91 Z1585 91),Z2791,Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1013 u28 28),(R Z1843 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,Z1188,Z2047,Z3378⟩,⟨Z598,(R u21 Z1467 21),Z2586,Z3614⟩,⟨Z794,Z1620,Z2837,Z3794⟩⟩,⟨⟨⟨Z152,Z3964,Z152,Z152⟩,(R u21 Z1053 21),(R u37 (R Z1888 u5 5) 37),(R Z3210 u122 122)⟩,⟨⟨(R u42 Z469 42),Z4090,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1224,Z2269,Z3441⟩,⟨(R Z643 u5 5),Z1527,(R Z2641 u116 116),Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1658 u92 92),Z2895,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,(R Z1760 u106 106),(R u121 Z2941 121)⟩,⟨⟨Z185,Z4005,Z185,Z185⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z3297⟩,⟨⟨(R Z510 u106 106),Z4142,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1296,(R u42 Z2347 42),Z3512⟩,⟨Z721,Z1557,(R u37 (R u21 Z2710 21) 37),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,Z1818,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R Z347 u69 69),Z4031,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1145 21),(R u101 Z1997 101),Z3325⟩,⟨⟨Z565,(R Z4158 u62 62),Z565,Z565⟩,(R (R u91 Z1388 91) u92 92),Z2488,Z3569⟩,⟨Z778,Z1589,Z2795,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,Z1853,Z3186⟩,⟨⟨(R Z429 u41 41),Z4066,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1196,(R u121 Z2109 121),Z3412⟩,⟨Z606,(R u85 Z1482 85),(R Z2592 u122 122),Z3619⟩,⟨Z804,(R (R Z1631 u28 28) u64 64),Z2841,Z3816⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u42 Z474 42),(R Z4096 u56 56),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1228,Z2276,Z3449⟩,⟨Z650,Z1533,Z2646,Z3661⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R Z2906 u116 116),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3912,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z932 u81 81),(R u43 Z1773 43),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z284,(R Z4013 u62 62),Z284,Z284⟩,(R u85 Z1110 85),(R u101 Z1941 101),Z3305⟩,⟨⟨(R u43 Z521 43),(R Z4146 u62 62),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2377 u106 106) u112 112),Z3519⟩,⟨Z730,Z1569,(R u101 (R u85 Z2736 85) 101),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z982 91),Z1824,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z372,Z4036,Z372,Z372⟩,(R u85 Z1166 85),Z2011,Z3329⟩,⟨⟨(R Z587 u44 44),(R Z4162 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R u91 Z1392 91) u92 92),(R Z2537 u81 81),Z3602⟩,⟨(R u48 Z784 48),(R u91 Z1597 91),Z2802,Z3780⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1038 u116 116),Z1862,Z3198⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3428⟩,⟨(R Z614 u92 92),Z1496,Z2604,Z3637⟩,⟨Z809,Z1641,Z2851,Z3824⟩⟩,⟨⟨⟨Z164,(R Z3977 u56 56),Z164,Z164⟩,(R u85 Z1073 85),(R u101 Z1898 101),Z3241⟩,⟨⟨(R u42 Z478 42),(R Z4100 u62 62),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1232,(R u101 Z2304 101),Z3488⟩,⟨(R Z670 u69 69),Z1539,Z2655,Z3668⟩,⟨Z898,Z1712,(R Z2910 u116 116),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3916 u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,Z946,(R u43 Z1785 43),(R u121 Z3036 121)⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u37 Z1962 37),(R Z3314 u112 112)⟩,⟨⟨Z539,(R Z4150 u56 56),Z539,Z539⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2430 u107 107) u112 112),Z3525⟩,⟨(R Z748 u47 47),(R u91 Z1580 91),Z2753,Z3756⟩⟩,⟨⟨⟨Z88,(R Z3938 u62 62),Z88,Z88⟩,Z992,Z1834,(R u57 Z3118 57)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u85 Z1170 85),(R u48 Z2029 48),Z3341⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4166,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1455 21),(R Z2562 u58 58),Z3608⟩,⟨Z789,Z1606,Z2824,Z3787⟩⟩,⟨⟨⟨Z141,(R Z3959 u62 62),Z141,Z141⟩,(R u21 Z1044 21),(R Z1868 u116 116),(R Z3205 u122 122)⟩,⟨⟨Z459,(R Z4077 u62 62),Z459,Z459⟩,Z1219,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3434⟩,⟨Z618,Z1512,(R Z2618 u59 59),Z3644⟩,⟨Z817,(R Z1654 u92 92),Z2887,Z3835⟩⟩,⟨⟨⟨Z176,Z3981,Z176,Z176⟩,(R u21 Z1078 21),(R u37 Z1907 37),Z3260⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,(R Z1256 u27 27),Z2325,Z3500⟩,⟨Z705,Z1543,Z2662,Z3694⟩,⟨Z903,(R u42 Z1729 42),(R u57 Z2927 57),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,Z1754,(R u121 Z2938 121)⟩,⟨⟨Z182,Z3993,Z182,Z182⟩,(R u85 Z1103 85),(R u101 Z1932 101),Z3292⟩,⟨⟨Z502,(R Z4112 u62 62),Z502,Z502⟩,(R u121 (R u91 Z1277 91) 121),(R u48 (R u42 Z2340 42) 48),Z3508⟩,⟨Z718,Z1548,(R Z2672 u56 56),Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3922,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R Z1813 u107 107),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z331,Z4028,Z331,Z331⟩,(R u21 Z1141 21),(R u101 Z1987 101),Z3321⟩,⟨⟨(R u91 Z550 91),(R Z4155 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1384 91),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3563⟩,⟨Z773,(R u91 Z1586 91),Z2792,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1014 u28 28),(R Z1844 u44 44),(R u121 Z3143 121)⟩,⟨⟨Z406,(R Z4048 u62 62),Z406,Z406⟩,Z1190,Z2049,Z3388⟩,⟨Z600,(R u85 Z1475 85),(R (R Z2588 u116 116) u122 122),Z3615⟩,⟨(R u48 Z795 48),(R (R Z1628 u28 28) u64 64),Z2838,Z3799⟩⟩,⟨⟨⟨Z155,Z3966,Z155,Z155⟩,(R u21 Z1057 21),(R u101 Z1889 101),Z3211⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,Z1225,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3443⟩,⟨Z645,Z1529,(R Z2642 u116 116),Z3654⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2899,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,(R Z1763 u106 106),(R u121 Z2942 121)⟩,⟨⟨Z186,Z4006,Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1937 101),Z3299⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),Z2365,Z3514⟩,⟨Z722,Z1561,(R u37 (R u21 Z2716 21) 37),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3928,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z979 91),Z1819,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z353,(R Z4032 u62 62),Z353,Z353⟩,(R u85 Z1156 85),(R u101 Z1998 101),Z3326⟩,⟨⟨Z566,(R Z4159 u62 62),Z566,Z566⟩,(R (R u91 Z1389 91) u92 92),(R u57 Z2490 57),Z3570⟩,⟨Z780,(R u91 Z1591 91),Z2796,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,Z1855,Z3187⟩,⟨⟨(R u65 Z434 65),Z4067,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R (R Z2112 u106 106) u107 107),Z3424⟩,⟨Z609,(R u85 Z1487 85),(R (R Z2593 u116 116) u122 122),Z3620⟩,⟨Z805,(R (R Z1632 u28 28) u64 64),Z2842,Z3817⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u42 Z475 42),Z4097,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1229,(R u37 Z2284 37),Z3454⟩,⟨Z651,Z1536,Z2649,Z3663⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R Z2907 u116 116),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,(R Z934 u81 81),(R u43 Z1774 43),(R u121 Z3026 121)⟩,⟨⟨Z287,Z4015,Z287,Z287⟩,(R u85 Z1111 85),Z1958,Z3308⟩,⟨⟨(R u43 Z525 43),Z4147,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1331,Z2424,Z3521⟩,⟨Z736,Z1573,(R u101 (R u85 Z2742 85) 101),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z985 u81 81),Z1825,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z395,Z4037,Z395,Z395⟩,(R u85 Z1167 85),(R u48 Z2016 48),Z3331⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4163 u56 56) u62 62),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u91 Z1393 91),Z2541,Z3603⟩,⟨Z785,(R u91 Z1598 91),Z2803,Z3782⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1039 u92 92) u116 116),(R Z1865 u116 116),Z3199⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3430⟩,⟨(R Z615 u92 92),Z1500,Z2613,Z3639⟩,⟨Z811,Z1647,Z2855,Z3825⟩⟩,⟨⟨⟨Z172,Z3978,Z172,Z172⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1901 101),Z3246⟩,⟨⟨(R u42 Z479 42),Z4101,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1235,(R u101 Z2313 101),Z3495⟩,⟨Z671,Z1540,Z2656,Z3670⟩,⟨Z899,(R u42 Z1723 42),(R Z2911 u116 116),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3917,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z957 u27 27),Z1788,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R Z3315 u112 112)⟩,⟨⟨(R u91 Z541 91),Z4151,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1339 u122 122),(R (R Z2431 u107 107) u112 112),Z3534⟩,⟨(R Z749 u47 47),Z1582,(R (R Z2774 u56 56) u62 62),Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3939,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1005,(R Z1839 u44 44),(R Z3129 u62 62)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,Z1180,(R Z2034 u56 56),Z3351⟩,⟨⟨Z592,(R Z4167 u62 62),Z592,Z592⟩,(R u21 Z1456 21),(R Z2563 u58 58),Z3609⟩,⟨(R u48 Z790 48),Z1608,Z2826,Z3789⟩⟩,⟨⟨⟨Z149,Z3960,Z149,Z149⟩,(R u21 Z1046 21),(R Z1869 u116 116),(R Z3206 u122 122)⟩,⟨⟨(R u42 Z463 42),Z4078,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1221,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3436⟩,⟨Z622,Z1517,Z2632,Z3645⟩,⟨Z820,(R Z1655 u92 92),Z2888,Z3854⟩⟩,⟨⟨⟨Z177,Z3983,Z177,Z177⟩,(R u21 Z1080 21),(R u37 Z1909 37),Z3261⟩,⟨⟨Z491,Z4108,Z491,Z491⟩,(R u121 (R u91 Z1265 91) 121),Z2329,Z3501⟩,⟨Z706,Z1544,Z2663,Z3696⟩,⟨Z906,(R u42 Z1730 42),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
