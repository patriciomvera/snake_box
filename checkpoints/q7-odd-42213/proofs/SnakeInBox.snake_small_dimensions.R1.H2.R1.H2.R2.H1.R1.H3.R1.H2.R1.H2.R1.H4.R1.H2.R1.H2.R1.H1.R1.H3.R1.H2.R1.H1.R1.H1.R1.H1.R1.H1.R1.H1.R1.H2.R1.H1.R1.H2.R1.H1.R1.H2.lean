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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15771828248) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 6912811079) (lf 25233924200)) (node (node (lf 84122371432581) (lf 16912908340) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 5436465167) (lf 3449251)) (node (lf 83417800140907063963435012) (lf 1387137825643986964) (lf 122610177917086) (lf 3375425)) (node (lf 121506840682651) (lf 69823216607263) (lf 876643) (lf 3309933))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 11745419399) (lf 44535120453641) (lf 17114816731)) (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 5436465225) (lf 3424537)) (node (lf 2080563219) (lf 1107989973884518550) (lf 13134568226422340206628) (lf 3408201)) (node (lf 1288063580369010702) (lf 17114325167) (lf 8523735143) (lf 3252619))) (node (node (node (lf 1543577607) (lf 12885426211) (lf 1543577607) (lf 1543577607)) (lf 96768366002340) (lf 972891882211803272) (lf 210015244730478)) (node (node (lf 6493974569610265067656) (lf 139651399532616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4362477613) (lf 22817767444) (lf 3227943)) (node (lf 153933305790472) (lf 35738222026805) (lf 13208364209916567371814) (lf 3473749)) (node (lf 88521357598865) (lf 141300197728433) (lf 7449944113) (lf 3441023))) (node (node (node (lf 22541666164743) (lf 125355600674856) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 5436448781) (lf 141304358969537)) (node (node (lf 14161207443) (lf 17046683755) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 14967070931) (lf 3277107)) (node (lf 10404369013426501156891) (lf 106115557073053) (lf 7047274537) (lf 3514795)) (node (lf 29139809902597) (lf 5167980613) (lf 2023603) (lf 15771762704)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871887822876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026919682631049348) (lf 6912794631) (lf 140754200477912)) (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 12322920481182758518798) (lf 3178761)) (node (lf 86321931657349) (lf 103366241173652) (lf 2883664) (lf 3506497)) (node (lf 88521223348365) (lf 106115691405471) (lf 1925347) (lf 3375473))) (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487942) (lf 12101532526851584983048) (lf 141304224768189)) (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 663625) (lf 3162395)) (node (lf 10268893331) (lf 8254890043) (lf 130307497435301) (lf 3539273)) (node (lf 122608365609119) (lf 1581121) (lf 8523735087) (lf 3449251))) (node (node (node (lf 2617434119) (lf 15301640227) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 12175328519692063703106) (lf 141304358985919)) (node (node (lf 7674638256168252850312) (lf 136354743648356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362477585) (lf 2801686) (lf 3375401)) (node (lf 119307817394327) (lf 33538661785629) (lf 127008828350631) (lf 3408215)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 1657385143260479568) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 14027432133) (lf 141304291852480)) (node (node (lf 29138736029715) (lf 17047715966) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 1810525) (lf 3473717)) (node (lf 120407194837147) (lf 139100905971885) (lf 8121032805) (lf 3342691)) (node (lf 55528357404677) (lf 5167947781) (lf 1859795) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 127007486173319) (lf 17181909208)) (node (node (lf 110512261177481) (lf 15772155968) (lf 110512261177481) (lf 110512261177481)) (lf 3154436111) (lf 14966972615) (lf 3522835)) (node (lf 702645114753925252) (lf 12819259559) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 8117288054694580748428) (lf 17114341567) (lf 13429720636300764741676) (lf 3482023))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 119310502125705) (lf 139104127525053)) (node (node (lf 96217938927759) (lf 17046683715) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622121) (lf 114912858284177) (lf 3522845)) (node (lf 10671546515) (lf 12819341499) (lf 1062975421309026468) (lf 3260747)) (node (lf 7010483411371519295630) (lf 1441187619047702576) (lf 110621361574202983892762670) (lf 3187075))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 483363) (lf 1925325) (lf 9445881521099734106334)) (node (node (lf 1812111379) (lf 15772467302) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 16644776136) (lf 3506473)) (node (lf 119307817394313) (lf 106115557187741) (lf 1108016365720617126) (lf 3539287)) (node (lf 864779649745617040) (lf 565315) (lf 1657384043480219696) (lf 92368640737296))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 13758931085) (lf 3195139)) (node (lf 3556941843) (lf 12550824083) (lf 761885) (lf 3195197)) (node (lf 102815008776339) (lf 9298023808194401632412) (lf 66527500738601) (lf 3539301)) (node (lf 99517413531813) (lf 112713432342661) (lf 17114800375) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1646665) (lf 13946306040904549089338)) (node (node (lf 9887797121270329483268) (lf 13422362691) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 91277957943850287122137102) (lf 16040714383) (lf 3277079)) (node (lf 1677910035) (lf 135252682358950) (lf 55531981545509) (lf 3211591)) (node (lf 8117414157133615890572) (lf 12819325087) (lf 139104127393965) (lf 3391859))) (node (node (node (lf 13221798021) (lf 16912728094) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 1139548160517701820)) (node (node (lf 44531361898505) (lf 13422649416) (lf 44531361898505) (lf 44531361898505)) (lf 4362477615) (lf 119860928987282) (lf 3178789)) (node (lf 13745439023113) (lf 16845889723) (lf 57731273252903) (lf 3440975)) (node (lf 8191210140077751713934) (lf 141300197744829) (lf 140203773255855) (lf 3416479))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 1925339) (lf 9445881518900173848766)) (node (node (lf 10403094675) (lf 16643981419) (lf 10403094675) (lf 10403094675)) (lf 864788446912544936) (lf 6241869851) (lf 3260715)) (node (lf 972861642219094152) (lf 139100906021021) (lf 57731273498697) (lf 3408225)) (node (lf 811043) (lf 1630403) (lf 203417839222834) (lf 109960827043856))) (node (node (node (lf 110510650499207) (lf 126455917625396) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 8707854109071898083468) (lf 3293443)) (node (lf 29139004465157) (lf 29140480991253) (lf 121510666272924) (lf 3211583)) (node (lf 51129237069845) (lf 35738356146207) (lf 7047028777) (lf 3457383)) (node (lf 125906229469349) (lf 918844288368394372) (lf 2089207) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (lf 810742502202318980) (lf 4899528711) (lf 3080313)) (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 7449731143) (lf 3514795)) (node (lf 86321931657363) (lf 1387141674136010772) (lf 23623073872) (lf 3408193)) (node (lf 86322065875085) (lf 11732417495893935505438) (lf 1007723) (lf 3342701))) (node (node (node (lf 4630683653) (lf 16912711708) (lf 4630683653) (lf 4630683653)) (lf 15503581351) (lf 44535120437257) (lf 17114816699)) (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 663631) (lf 3473689)) (node (lf 2080563207) (lf 4228358203) (lf 13134550210374361710628) (lf 3424585)) (node (lf 1288063580368977934) (lf 17114325151) (lf 7449927759) (lf 3375481))) (node (node (node (lf 2617319431) (lf 548899) (lf 2617319431) (lf 2617319431)) (lf 92919873962120) (lf 647245) (lf 1720444884832075838)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 22817570836) (lf 3260711)) (node (lf 153933305774088) (lf 35738221977645) (lf 13208337187768711561254) (lf 3490133)) (node (lf 106113677910169) (lf 869299194305052832) (lf 7449747505) (lf 3473791))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 128655344124076) (lf 6241755205) (lf 141304224751809)) (node (node (lf 14161240211) (lf 17047576702) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 14967070875) (lf 3309875)) (node (lf 10404369013426366930962) (lf 139101174472877) (lf 66527500755017) (lf 3539297)) (node (lf 55528894308389) (lf 6778593349) (lf 2056419) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 10469269532) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 98531217785703672605851654) (lf 17181909238)) (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 3288719375) (lf 14027448519) (lf 3326217)) (node (lf 99516339658901) (lf 99517749035156) (lf 23623073872) (lf 3522881)) (node (lf 121506840682645) (lf 140200686117051) (lf 2056427) (lf 3408241))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 12101532530700077023240) (lf 139105067180253)) (node (node (lf 9961593105863934074886) (lf 16644595832) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 5436416017) (lf 3244315)) (node (lf 87421443301511) (lf 4228341811) (lf 129757741859012) (lf 3162443)) (node (lf 87421577519247) (lf 35738356260913) (lf 7449731119) (lf 3473785))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 1695949) (lf 141304358887647)) (node (node (lf 7674638256168252833928) (lf 16913301604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 22951804950) (lf 3408169)) (node (lf 88520954912905) (lf 11658630518499585654812) (lf 1108016365720846534) (lf 3424599)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 1657385143260479536) (lf 85771570872336))) (node (node (node (lf 40134926016521) (lf 16912810024) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 15906513101) (lf 141304157634752)) (node (lf 1677893651) (lf 12148170899) (lf 761947) (lf 3506485)) (node (lf 102814874558611) (lf 139100905971869) (lf 7047258185) (lf 3375461)) (node (lf 55528894275589) (lf 6778560517) (lf 1859763) (lf 86871619387416)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 10847144907794593103878) (lf 927851487757353094) (lf 2056315)) (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 16040714439) (lf 3178773)) (node (lf 810731505810817156) (lf 12013854871) (lf 15504023779) (lf 3260741)) (node (lf 8117414157133615939732) (lf 106115691307167) (lf 139104127590605) (lf 3506545))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 119311039013061) (lf 1153060609606910172)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 114912724066449) (lf 3359007)) (node (lf 10671546503) (lf 12685107355) (lf 129757741613220) (lf 3293515)) (node (lf 8191075032088930599054) (lf 175926223028272) (lf 140203773452495) (lf 3219847))) (node (node (node (lf 13355786375) (lf 2064419) (lf 13355786375) (lf 13355786375)) (lf 876603) (lf 1695939) (lf 9445881521099734106302)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 14564262040) (lf 3522857)) (node (lf 720660063086346376) (lf 139101174472891) (lf 9076870067985174806694) (lf 3359067)) (node (lf 303139) (lf 581699) (lf 1007715) (lf 98965710602256))) (node (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 15906611405) (lf 3227907)) (node (lf 1946361877) (lf 1482805) (lf 139103053766813) (lf 3244349)) (node (lf 981886983818403986) (lf 1564735) (lf 57731139051561) (lf 3359079)) (node (lf 95119098552453) (lf 125907571875973) (lf 16712130791) (lf 105563317338136)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 11342766215) (lf 44535120453701) (lf 17114833147)) (node (node (lf 86321394720901) (lf 13423370312) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 8781650092566125265038) (lf 3326231)) (node (lf 17044108140551) (lf 135252682358934) (lf 57731139018789) (lf 3227975)) (node (lf 1302559) (lf 17114325179) (lf 1067481769849749676) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 139648580960286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824421) (lf 936859236700815496) (lf 1153060608667254972)) (node (node (lf 44533509398543) (lf 15772221512) (lf 44533509398543) (lf 44533509398543)) (lf 35737416605737) (lf 6241689621) (lf 3309861)) (node (lf 1261021641035644936) (lf 16845856923) (lf 56631493189671) (lf 3457359)) (node (lf 88521357631641) (lf 106115691323553) (lf 1076488969238724782) (lf 3359103))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 1053962173398220994) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 16644923512) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 1558312547454246938) (lf 3309867)) (node (lf 972865490711134344) (lf 106115557138605) (lf 57731273498665) (lf 3440993)) (node (lf 1351717) (lf 1728707) (lf 2056439) (lf 125353990062096))) (node (node (node (lf 92919001325703) (lf 12080472116) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 1695823) (lf 3326211)) (node (lf 1946329093) (lf 33538661720085) (lf 140202699612319) (lf 3309887)) (node (lf 51131384569883) (lf 69823350956079) (lf 1925227) (lf 3506535)) (node (lf 125905424130181) (lf 1026932878448541828) (lf 2023655) (lf 125354526933016))))) (node (node (node (node (node (lf 286727) (lf 16912678936) (lf 286727) (lf 286727)) (lf 1026915284316102788) (lf 56629748359175) (lf 25233924200)) (node (node (lf 110510650499205) (lf 12885450816) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 5302181903) (lf 3547567)) (node (lf 99516071190675) (lf 103915996881045) (lf 23623073872) (lf 3440961)) (node (lf 103914386186389) (lf 11732696719070832476190) (lf 1941739) (lf 3285391))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 57729259970569) (lf 141304224768237)) (node (node (lf 1171471) (lf 1925187) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 5436465169) (lf 3490073)) (node (lf 10256524826167014998022) (lf 4094124083) (lf 13134568224772871192612) (lf 3457353)) (node (lf 88521357615255) (lf 140200551768223) (lf 7449927727) (lf 3408249))) (node (node (node (lf 4764803079) (lf 1597475) (lf 4764803079) (lf 4764803079)) (lf 96768366002312) (lf 745551) (lf 210015244730430)) (node (node (lf 7674638247921714299016) (lf 15301697636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362477609) (lf 2801734) (lf 3309863)) (node (lf 88520954929301) (lf 35738221977629) (lf 13208364209916567142438) (lf 3539285)) (node (lf 106113677910161) (lf 1153027620231151792) (lf 7315529777) (lf 3506559))) (node (node (node (lf 22541666164741) (lf 11275165736) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 7315497029) (lf 141304291885304)) (node (node (lf 7748434236364146507923) (lf 16913465464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668610479358230546) (lf 14698569883) (lf 3375413)) (node (lf 87421711769747) (lf 139101174472861) (lf 66527500754985) (lf 3162467)) (node (lf 55528088969221) (lf 4899512325) (lf 2056403) (lf 16912613392)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 127007486189767) (lf 140754200477912)) (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 14966989007) (lf 3244301)) (node (lf 99516071190661) (lf 846776247694688404) (lf 1859683) (lf 3547567)) (node (lf 121506572181645) (lf 12953575599) (lf 1941613) (lf 3441009))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 12101532530700077006856) (lf 141304224653533)) (node (node (lf 87420906365063) (lf 2064451) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 5436416017) (lf 3277083)) (node (lf 10671562903) (lf 8254906427) (lf 129757741858980) (lf 3195211)) (node (lf 105014032031895) (lf 1441187619047702576) (lf 69826438291535) (lf 3506553))) (node (node (node (lf 4765048839) (lf 876579) (lf 4765048839) (lf 4765048839)) (lf 385059) (lf 1679555) (lf 141304358887615)) (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 22951804950) (lf 3424553)) (node (lf 119307817394325) (lf 11658617006051033448476) (lf 1108016365720846502) (lf 3473751)) (node (lf 106113677861009) (lf 1153027620096835744) (lf 1657385143260282928) (lf 86871082516496))) (node (node (node (lf 40134926082057) (lf 139649252048936) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 14832738501) (lf 3162371)) (node (lf 29139004465171) (lf 1532083) (lf 6241869853) (lf 3522869)) (node (lf 120407060603027) (lf 139100905906333) (lf 7047258153) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 1728691) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 11745435815) (lf 1035937878814244998) (lf 8523833435)) (node (node (lf 6198790635083801870468) (lf 16913006656) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 13893165199) (lf 3211543)) (node (lf 1237015) (lf 12819161239) (lf 1053968771944571074) (lf 3293509)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 139104127590573) (lf 3539313))) (node (node (node (lf 11074183301) (lf 15771877406) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 119310502109321) (lf 1153060609606910140)) (node (node (lf 113811198828687) (lf 125357748158536) (lf 113811198828687) (lf 113811198828687)) (lf 3288719401) (lf 114912791199944) (lf 3408159)) (node (lf 711652314142883974) (lf 16845873339) (lf 1892455) (lf 3342667)) (node (lf 8191210140627843104918) (lf 175926223011888) (lf 140203773452463) (lf 3309947))) (node (node (node (lf 11208351879) (lf 17046683683) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 1794255) (lf 9445881521099733975230)) (node (node (lf 10109040946669330530323) (lf 16913317990) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 106114751766673) (lf 16644776088) (lf 3162411)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 7047274597) (lf 3318163)) (node (lf 319523) (lf 811075) (lf 1007667) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 109963242962996) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 14832738445) (lf 3252619)) (node (lf 1677893637) (lf 33538661834789) (lf 139103053652125) (lf 3277117)) (node (lf 981886983952621714) (lf 35738356244511) (lf 8121032777) (lf 3408231)) (node (lf 125905692598437) (lf 125907840311429) (lf 2040055) (lf 10201096216)))) (node (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 15503532199) (lf 57729259987013) (lf 16980599003)) (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 1712209) (lf 3375385)) (node (lf 2080579607) (lf 135251876954262) (lf 59930162274341) (lf 3342663)) (node (lf 34636696870935) (lf 140200551866527) (lf 1135037413930401964) (lf 3506547))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 972888033719779464) (lf 2089087)) (node (node (lf 114910844559501) (lf 136352864600136) (lf 114910844559501) (lf 114910844559501)) (lf 26941055115281) (lf 22817767492) (lf 3326245)) (node (lf 153933305790484) (lf 9224227824150620029082) (lf 61029808136231) (lf 3375445)) (node (lf 88521357631633) (lf 141300197744817) (lf 1144045712696787118) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 5436448837) (lf 141304359002361)) (node (node (lf 10403111059) (lf 2064491) (lf 10403111059) (lf 10403111059)) (lf 864788446912544912) (lf 14967087323) (lf 3326251)) (node (lf 972865490711117960) (lf 106115557138589) (lf 8121032807) (lf 3473761)) (node (lf 29140078370853) (lf 1859779) (lf 2023651) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 15772057652) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 5436465223) (lf 3350935)) (node (lf 3557007381) (lf 1387141674136125476) (lf 140202699514015) (lf 3326271)) (node (lf 10478164998020038606868) (lf 69823350956063) (lf 893035) (lf 3539303)) (node (lf 125906229502117) (lf 1630279) (lf 2039929) (lf 126454038577176))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 1026919682362613892) (lf 6912860231) (lf 25233924200)) (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 7449731087) (lf 3383707)) (node (lf 99516339626131) (lf 103366241173668) (lf 2883676) (lf 3473729)) (node (lf 103914386186381) (lf 12953575611) (lf 1958123) (lf 3309935))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 15503515783) (lf 12101532530700077023300) (lf 141304224768221)) (node (node (lf 25840603766799) (lf 1925315) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 663629) (lf 3522841)) (node (lf 87421443301523) (lf 4094124059) (lf 13134568226422339960868) (lf 3490121)) (node (lf 105014166282391) (lf 9371810785588751483038) (lf 8523735119) (lf 3424633))) (node (node (node (lf 1543626759) (lf 13422362659) (lf 1543626759) (lf 1543626759)) (lf 96768365985928) (lf 876623) (lf 210015244632126)) (node (node (lf 7674638256168252850316) (lf 15772450916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288670225) (lf 22951804950) (lf 3326247)) (node (lf 119307280507029) (lf 35738221912093) (lf 13208364209366475784230) (lf 3359063)) (node (lf 88521223381137) (lf 1153027620231151776) (lf 7047094321) (lf 3539327))) (node (node (node (lf 40134925950981) (lf 15771959336) (lf 40134925950981) (lf 40134925950981)) (lf 3288703013) (lf 7315628109) (lf 141304291885248)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 1482931) (lf 9224371956933029675162) (lf 3391797)) (node (lf 102815008792731) (lf 103915996946589) (lf 57731273269289) (lf 3309923)) (node (lf 55528894341157) (lf 6778626117) (lf 2056371) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 127007083520135) (lf 16712122584)) (node (node (lf 110511187435657) (lf 12885778496) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 16040730831) (lf 3326223)) (node (lf 99516339626117) (lf 103366241058964) (lf 6913040483) (lf 3178821)) (node (lf 6936696433977169445004) (lf 12953575583) (lf 7315693613) (lf 3457393))) (node (node (node (lf 10000375941) (lf 109961766567966) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 119310502125765) (lf 141304224653501)) (node (node (lf 113809185431687) (lf 2064579) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 663569) (lf 3326235)) (node (lf 10268893319) (lf 8254873627) (lf 125909249589412) (lf 3244363)) (node (lf 122608365592731) (lf 175926223028284) (lf 69826438291503) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1925155) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 1794253) (lf 140204578824383)) (node (node (lf 1543675923) (lf 15435915366) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 136903761928345) (lf 3457321)) (node (lf 119307280490633) (lf 106115557187765) (lf 1108012517094375590) (lf 3490135)) (node (lf 864779649745649808) (lf 1597507) (lf 1657385142991847472) (lf 9663963152))) (node (node (node (lf 79790579942186610048679940) (lf 105565196386356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 15906480325) (lf 3187075)) (node (lf 1946329107) (lf 1466515) (lf 761933) (lf 3178813)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 66527500738633) (lf 3457381)) (node (lf 88255274414894044026257412) (lf 125907840344261) (lf 1126035161941164210) (lf 92369177608216)))) (node (node (node (node (lf 106662426886276) (lf 109961632350236) (lf 106662426886276) (lf 106662426886276)) (lf 96218610196615) (lf 1035941177349128326) (lf 8523833403)) (node (node (lf 7379454313395251101828) (lf 139650862661696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468943) (lf 16040845519) (lf 3227927)) (node (lf 17044108140563) (lf 104465551376534) (lf 1876069) (lf 3342661)) (node (lf 8117414155484147122316) (lf 140200686117023) (lf 130307497500845) (lf 3359091))) (node (node (node (lf 13221666949) (lf 136350046027806) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 972891882211819716) (lf 1153060609606779068)) (node (node (lf 927837190414786694) (lf 126457259802696) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 14698569875) (lf 3522847)) (node (lf 1253401) (lf 12819325083) (lf 61029942616135) (lf 3359055)) (node (lf 8191210140627843072142) (lf 106115691421873) (lf 131407143362735) (lf 3342715))) (node (node (node (lf 11208417415) (lf 98967321215016) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 1925327) (lf 9445881521099197104318)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 8255152219) (lf 3244331)) (node (lf 972865490711134356) (lf 139100906021045) (lf 66527500755045) (lf 3375457)) (node (lf 417827) (lf 1614019) (lf 811059) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 125356405981236) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 15906480269) (lf 3260675)) (node (lf 3556974613) (lf 33538661834773) (lf 138553297944780) (lf 3326269)) (node (lf 1286173) (lf 69823350956091) (lf 8121032745) (lf 3424615)) (node (lf 99517145063557) (lf 1026932878649893058) (lf 17114783975) (lf 13087473688)))) (node (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 40136939708425) (lf 16980598971)) (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 5436465225) (lf 3408153)) (node (lf 1677910023) (lf 135252682260630) (lf 13134568226422340206660) (lf 3375433)) (node (lf 1288063580369010710) (lf 12819226783) (lf 1957999) (lf 3539315))) (node (node (node (lf 1006706695) (lf 12080021539) (lf 1006706695) (lf 1006706695)) (lf 792726454291169416) (lf 972891882211819656) (lf 69827243663423)) (node (node (lf 114910844690577) (lf 16913072200) (lf 114910844690577) (lf 114910844690577)) (lf 3288703017) (lf 186923151294484) (lf 3211559)) (node (lf 1261021641035644936) (lf 1548349) (lf 13208364209916567371846) (lf 3391829)) (node (lf 106113677910173) (lf 141300197744801) (lf 7449944145) (lf 3408255))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 6241787981) (lf 141304359002305)) (node (node (lf 12013723795) (lf 2064619) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 14832853203) (lf 3457327)) (node (lf 1269787) (lf 139101174472885) (lf 7047274569) (lf 3490145)) (node (lf 55528357437477) (lf 1613893) (lf 2023635) (lf 9664552976))) (node (node (node (lf 110512261111943) (lf 136351522422836) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 7449747535) (lf 3416479)) (node (lf 3556941829) (lf 1387141674136125460) (lf 139652943790286) (lf 3350935)) (node (lf 10478164998020038557708) (lf 69823216705567) (lf 909419) (lf 3178861)) (node (lf 125905692565637) (lf 5302198343) (lf 25233924200) (lf 10201423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131230cc5830c31 0x101c26248eb8802 0xc5c2f0831e91db 0xc7e3d4875a862f) (w 0xb9c18d48ef8d42 0x43c0fb830e91e3 0x9e413d818e91e7 0xe2c1ca826291eb)) (q (w 0x1db63dc876c8717 0x1d1c26348f78f16 0x50434e88f98d0e 0x23f61ae830891f7) (w 0x1c7c47fc7bd0e8d 0x18403280089203 0x241611e83c29207 0x241e2f085eb0a99))) (q (q (w 0x6440cc833302e9 0x242e47f869c9213 0x186c319490d8992 0x4140868016921f) (w 0x244e3de87ba9223 0x243a361c7850d85 0x21fc44088830cba 0xe241c98262922b)) (q (w 0x245e287853e8727 0x246630d865f0c6d 0x1d1c48dc7bd0e79 0x1c0a48fc4c5123b) (w 0x197444a49218f72 0x198c44b49238cc2 0x18da492c92311d2 0xd7c48c49278c36)))) (q (q (q (w 0x24ae3de87569253 0x24be284892d8f76 0x1314498c91d0985 0x1a1c3cb85d89267) (w 0x24d62ae85ce8f2f 0x2394473865f1125 0x1e443a64937924a 0xe8c18b49398ef2)) (q (w 0x17e41d1831a9277 0x24fe3dc873e927b 0x24ac3a349418eb2 0x1d7a4a1c4c51257) (w 0x2516384875f8ec2 0x25261d889478a12 0x14124a5c9210dcd 0x186c31a494d9282))) (q (q (w 0x7e44638262929f 0x1ef4380495183e2 0x255634a812492a7 0x98a4abc1bb0361) (w 0x1784184495983e2 0x2084267881692b7 0x257e168826292bb 0x258643a84cf10fd)) (q (w 0x191a0d9c1bb0365 0x19041c249638b42 0x1e224b2c5d505c2 0x17d430749678f7a) (w 0x25ae2e9852292d3 0x1cca4b6c7570a11 0x95422486db0eaa 0x25c6175830892df))))) (q (q (q (q (w 0xc3a4b9c4850989 0xd7c31b497583e2 0x95433e86dc92ef 0x1b9c3dc87a48dbb) (w 0xc6a4bdc60312f3 0x86c18b497d8bf2 0xf124c0c38f12ff 0x260e1af81f10716)) (q (w 0x1724c2c2ef0635 0x175c29149878436 0x262e1b586369313 0xeca4c6c61f04c5) (w 0x1e8434b498f86e6 0x26464a283b28d2f 0x11a621e8469087d 0x98a34dc67d0d35))) (q (q (w 0x1ee4373499384e2 0x22ae4558016932b 0x265e3a187610dd5 0x266e26189998602) (w 0x26763b787910e81 0x1fea4cfc5230986 0xbbc00b49a18ad2 0x26962fd85509347)) (q (w 0xdac18449a7843a 0x26ae10a83169353 0x1eea4d6c39b04c5 0x252c1da495392a6) (w 0x1d0e3b08742935f 0x26c62f8865d0c15 0x1e9a4d9c58d0c75 0x26d638287a78f52)))) (q (q (q (w 0x24fc3d249b78c02 0x26ee30184c31373 0x19124dec7bd0ee5 0x17b418e49bf8c2a) (w 0x17e418e45df8bbe 0x270e279845a9383 0x1eea36dc6db04a9 0x87c122496792ce)) (q (w 0xe8413882dc938b 0x271e18b82450486 0x5b427349c9843a 0x1dcc29f49cb896e) (w 0x7c412349cd8d0e 0x1d1c26449cf85a2 0x274e3ab89d18d0e 0xb9c4d449d58a12))) (q (q (w 0x4bc09480169353 0xf324ecc8b313af 0xc0a4edc1c906ca 0x27760f182c5135e) (w 0x3020aac08f02a9 0xa6c1e149df8136 0x40c00b49e18546 0x1ee436549e38212)) (q (w 0x279e073815893cb 0x16724f4c10902b9 0x138c27f49eb88de 0x138e0db81b10922) (w 0x1a0e341874f0989 0x1f044f6c7a90e95 0xeca4f8c4c513df 0x1ea439149f386fa)))))) (q (q (q (q (q (w 0x10ac4fac75b0e47 0x186c32849f78a12 0x27ee3d0867293f3 0x16724fec0090dae) (w 0x27fe295852f04fa 0x167413b827d048d 0x280e1b482629403 0x281634387470989)) (q (w 0x281e0f182330d92 0x1e34504c7a90d99 0x16340ed85d10466 0x280a505c52b0a5e) (w 0x28361848a0386ae 0x112400489fb0e5d 0x25664ac830a93f7 0xc2a507c7a10e5d))) (q (q (w 0x1ee43904a1185ce 0x28562138a138e7e 0x285e2f984d30c1d 0x250425e4a198832) (w 0x164c2954a1b8a16 0xd641b68262943b 0x270e27a89c2943f 0x5c2cc803708f1)) (q (w 0x59c06c845b04c6 0x287c0cc819502d2 0x18744e54a219386 0x27c04d845b002e) (w 0x270e0de89c31442 0x19124e5c1e30a45 0x288e1be8509125a 0x27aa33dc67d0cf5)))) (q (q (q (w 0x14b4123852f04ee 0x1cfc25e467d83f2 0x9e4131467f8cfe 0x23c418583090732) (w 0x41c00b49eb85ce 0x289e17685ee944b 0x14aa514c75f0a05 0x28b625e8a2b87be)) (q (w 0x1d3a517c6631009 0x41c4b8474f8ec2 0x28c608389a892e3 0xdf418d81310fd5) (w 0x28ce17783b306e6 0x281e3fd856d140d 0x1d1c34387011465 0xb1432e8807098a))) (q (q (w 0xd42978a069467 0x78c1194a07806e 0x17ba51bc56d146b 0x189422d819709ca) (w 0x14bc29585930062 0x28ee17682629473 0x1fec29585951472 0xff41ec8a07146e)) (q (w 0x26a2503c801143e 0x281c3f84a39821e 0x5c307842f1472 0x88c3f782c51466) (w 0x13a427887e9043a 0x1a1c36487570a0e 0x1fcc40284c50e8e 0x16c10583d9145e))))) (q (q (q (q (w 0x28643fc840d0a92 0x141a217c3fd0be6 0x13143a386870eae 0x138430e85ee940f) (w 0x3f42604a2f89fe 0x17cc3054a3389e2 0x2222217c42f147b 0x141a51fc88b07c6)) (q (w 0x252c1d74a419282 0x188c131494b85fe 0x23ee08e88fa9487 0x1b44393c7610e4d) (w 0x12a411b842b148b 0x1a9a523c2c50af2 0x12bc28446a78d0a 0x292e1f184bc9493))) (q (q (w 0x22526c0f3101d 0x1302527c6750ce6 0x279439f4a51923e 0xa8c14d83c493cb) (w 0x6d60b381b494a7 0x21da52ac0690281 0xc6a52bc87507c6 0xc1a52cc2231476)) (q (w 0xc7c3664a5b85ce 0x1b3619c85ee863f 0x88c1318a5905da 0x1b4e34286d294bb) (w 0x10aa52fc21904c5 0x1bb2530c4a90af2 0x27f412a46ed8d0a 0x298e0fe8a5a93fb)))) (q (q (q (w 0x952532c4a9084d 0x1cbc22446d78dae 0x29a61a7826294cf 0xd561b3835504c5) (w 0x2562535c8911022 0x25662c585e7066a 0x1d743c7c7910f1d 0x29be28585d114db)) (q (w 0x29c61f1856b084d 0x29ce465865d1199 0x188427d816909cd 0x29d60368a4689cf) (w 0x1b9e37387b90d3d 0x32a53bc2c5146d 0x1a143ca4a79837a 0xc22342c70b0ba2))) (q (q (w 0x9e41844a7b806a 0x29fe07b830094fb 0x1a8c540c7910e49 0x293607b8a4c9507) (w 0x130a541ca830285 0x26c0cc4a139426 0x2a1e16f830c950b 0x298225ac4b50195)) (q (w 0x14b2541c06d1506 0xf7c2614a898b2a 0x1912546c52f1517 0x24fc34f4a8f8baa) (w 0x12f2549c4c31523 0x19b40044a9589de 0xe3c1e14a978cde 0x2a6e2788a509533))))))) (q (q (q (q (q (q (w 0x208c54ec4f10981 0xc241aa8822953f 0x2a8646f80e701e6 0x296c18480351449) (w 0x2942512c2e706aa 0x208c2788aa387fa 0x16c46f8223144a 0x88c1738aa107b2)) (q (w 0x1e443674aa1885e 0x1312552c6a30d9f 0x4644fd4aa787fa 0x4f4251806100ca) (w 0x1d5c43585090286 0x1d1c343821d0d3a 0x294426284ef09d6 0x3dc456885311ba))) (q (q (w 0x1c3c53b83ec9553 0x464004866d0cde 0x4f4261806100ca 0x1a74364873d0286) (w 0x2202555c4ef01ee 0x10bc1fe8aa11552 0x2aa627885069543 0x29fa556c3910ca5)) (q (w 0x162c5214aaf8dda 0x1304548813c9487 0x74c0eb8a7e9523 0x28961118a249563) (w 0x222a559c3df0979 0x2ad60ed81e30a5e 0x19cc1c1890311f5 0x1cbc3d986750df2)))) (q (q (q (w 0x169c2d484490e5a 0xb8c17086410c8a 0xf7c55a8a7f0baa 0x289443780f70986) (w 0x13c427784eb1022 0x21042a4805b07b2 0x1b94448888f110a 0x1f043a386870e7a)) (q (w 0xff4262874b0d02 0x1d5c283821d10b2 0x249426287470d0e 0x2a84331842f07fa) (w 0x19d652084c08ce7 0x2ac4555468181ee 0x1cf426183d10dca 0x12bc03946f981ee))) (q (q (w 0x19b433786890df2 0x7c1e884230012 0x130c2848119023e 0x1d5c09e81431562) (w 0x1a1c34e86e50e7a 0x82c1fe84c50e8e 0x116a336c68101ee 0x28840ca84b302d2)) (q (w 0x1a82337ca1f037a 0x1be638286a18f52 0xbb419e472f827a 0x26c4d18a2e8e97) (w 0x203c3e9866f1386 0x1274257840d1056 0x21d41be84e909e2 0xb141d985070a12))))) (q (q (q (q (w 0x215c380875714ea 0x1d1c10e82230d0e 0xf64441887d098a 0x152402d820b07fa) (w 0x28c451c80168cdf 0x454073813c91f7 0xdcc19f88f10612 0x1a7438083b3076a)) (q (w 0xb1426287470d0e 0x87417388fb101a 0x16c2f983fd07b2 0x1974339866d0cde) (w 0x19b62f9842f1542 0x19b427880f314a1 0x194a217c42f07fa 0x248439f466d8c36))) (q (q (w 0x28cc412466f876a 0x1a1e2748a068ce7 0x182a39fc5d50c81 0x289a217c5f3085e) (w 0x283247dc2630c4a 0xe8c32d490385ce 0x27416980ca9243 0x1ec435449a3837a)) (q (w 0x270e49585088d53 0x1d642844a0d898e 0x28960b280e49443 0x282a517c21d10b1) (w 0x15e443b842707be 0x1c7c42b8a71058a 0x12a43a387bd043a 0x2204331886f098a)))) (q (q (q (w 0xff42fe820b12c2 0x10bc2f9860f0a92 0x17bc09484b89417 0x98c198833511e2) (w 0x88c508830904f2 0x1154505891105ce 0x183c267841308ae 0x152402d83d90be6)) (q (w 0x24462f9860b085e 0x282e26284a91385 0x208c53ac0fd1535 0xcd419d84f70326) (w 0x282c42f433b8c3e 0x2a6e38f8a709417 0x1c943c8874d0989 0x15cc550c4270e4b))) (q (q (w 0x15e45504aab87c6 0x2a841ef89fe9543 0x15241fe8aab1196 0x30a550c21d10d6) (w 0x12a45504ab58102 0xf64209844b117e 0x12e447d4aa180b6 0xe4006852d1512)) (q (w 0x17ba1fbc3f707f2 0x80c176800d0972 0x14bc312859504c6 0x29d440c48fb8a56) (w 0x25742548aaa956f 0x257653a85fd101a 0x65a555c06b148d 0x25740dd81750d0e)))))) (q (q (q (q (q (w 0x2aac3ed4ab9829a 0x31455c88b51116 0x3401d827904e2 0xee12c814d02a2) (w 0x2840a8c95d156d 0x282c52e803b12bb 0x183c24a848b0292 0x112c1fb88fb0cc6)) (q (w 0x88c10583fd1542 0x115400684b905e6 0x10bc488821d0826 0x16c1ec85f30a92) (w 0xcec4ae82628077 0xbc0a983130bde 0x138c0ba433b804e 0x17bc17683110626))) (q (q (w 0x278c0c781990c4e 0x54402d83d9143e 0x3425c803b0676 0x23ec32e860f092a) (w 0xff4550844b07ee 0x10bc02d841308aa 0x2444179821d0446 0xee2f983d90a92)) (q (w 0x5ae0b2816b074d 0x9642cd86870c71 0x6cc07283a70bca 0x54450f89e302d6) (w 0x275c00b82ef0636 0x19741fb88fb0076 0x88c1798aa10cc6 0x125424884550896)))) (q (q (q (w 0x16c1ec84130c1e 0xff4488821d0a92 0x17cc305842f0be6 0x396267860e8077) (w 0x104a0a8c5f3085e 0xf640a8803b08ae 0x1ef4364403b80b6 0x13c44a68a3282a3)) (q (w 0xc46267861082d7 0x2ad2189c92b0a05 0xccc1b7433b8136 0x2de15280b68667) (w 0xfde267809302b9 0x29a2217c2c30769 0x9e41b8454986b6 0x189e07084b88bcb))) (q (q (w 0x1a1e32089670b95 0x1daa397c72f0769 0xdf432248fb8f7a 0x2576096831a9223) (w 0x275e18085d70a41 0x15e411b8aa50285 0x103426949e380da 0x229c31385ee9417)) (q (w 0x189e2c584590b12 0x18d41e385950715 0xc1a52ec61b06be 0x9dc31a85e704e2) (w 0x2a862d0864094d3 0x173a555c8fb0f75 0x1ea43e04ab592ce 0xe9c12c82d8956f))))) (q (q (q (q (w 0x9641d34ab9853a 0x144c2a74abb84ae 0xe341314abd8be6 0x2c09a4abf870e) (w 0x29ec52d4ac1801a 0x130a561c2e714f7 0x5443a34ac587c6 0x132448e84c0958f)) (q (w 0xd7c46f85489593 0xd441b082629597 0x2b361ef853086a3 0x2252567ca3f0985) (w 0x24e42654ad19406 0xc1a56ac54515a7 0x2b5e12c82e9040a 0x16e02c805b0639))) (q (q (w 0x296c06b80351155 0x16f256cc2e70612 0x16bc4b74adb8926 0x24042144add8b5a) (w 0x2b86289854c95bf 0xc2a571c7890b9d 0x2b96086815d0056 0xd4247bc8f70b95)) (q (w 0x2b9e1e583cd071a 0x1dda4cec99d0a3d 0x246c3dd4ab7956e 0x1de63c887788f77) (w 0x246e20c8a570985 0x27a20a8c1510ee5 0xff42a947738112 0x1dba574c20b0b3e)))) (q (q (q (w 0xa40ab476f8f22 0x17cc3074aeb82b6 0xc2419885e495db 0x42c18745e58616) (w 0x18dc2f3830895df 0x12f426184e901ce 0x2bce111831895e3 0x132457ac8ff0f45)) (q (w 0xe1c1314af78bfe 0x2bee0b3833c95f3 0x132257ec3df0871 0xe4418c49ef93de) (w 0x167c2a54aff8bf2 0x26e64dc84c09603 0x7f44644b038bfe 0x2c1e31a88de960b))) (q (q (w 0x132c29188fb0e8d 0x1d1e287840107c6 0x153a47dc29d1325 0xba447d499380a6) (w 0x2c261e68309061e 0x153a585c5eb060d 0x17ac1854b0d8bee 0x2c4615083ca961f)) (q (w 0x2bda33dc67b0011 0x2b40644b13822a 0x2c5e19883a6962b 0xc2a4d6c3a11359) (w 0xa9c18c4b198402 0x186c1d086531637 0xa8c18e4b1d8bf2 0x191a58fc2e711e2)))))))) (q (q (q (q (q (q (q (w 0x16841d8895392a6 0x187c58f82629643 0x143c2a04b238bb6 0x2c9e2fd88f0964b) (w 0x2c5e4788b1f162d 0x10a253eca7d0615 0xdf45904b299426 0x82c1b983169643)) (q (w 0x22f2596c6471657 0x1c343854afd95fa 0x2cbe1b983188e17 0x23c2598c29b062d) (w 0x143c2a14b33935a 0xb6259bc401166b 0x27ac58b4b3984e2 0x2c5e1738309163e))) (q (q (w 0x23c2599c5f91665 0x126a59dc3910bf2 0x2c74501449b8166 0xb1c3f24b3d85ce) (w 0x14402a80c0967f 0x2d0e06d85ee9683 0xc62568c89115a1 0x2adc3234b4580ae)) (q (w 0x1dde3d48776956f 0x2d1e1b1835304c5 0x19b2580c3fd1601 0x194a5a4cb470542) (w 0x2cc41e54b4b8bce 0xe3c18b4b31871a 0x1ade38686b6969b 0x2d3e30189b50765)))) (q (q (q (w 0x283c3884b5186fa 0x24f2388c3ed0892 0x1952507c2e7025a 0x2d4e5218263073a) (w 0x2c242f385850c69 0x2c261af83c70612 0x195e32b85db0cb1 0x196645f83e31195)) (q (w 0x2d56018827b0409 0x105a05bc055016d 0x161c2dd441787b2 0x14561ee85148b77) (w 0x12e2209c3d90825 0xf5c1fd44b987b6 0xfe61eb83f887f7 0x16f220ac3d90829))) (q (q (w 0x16142cd45bd8b0e 0x16762c2859c8b37 0x182a5abc5f511e1 0x161c56d4b598bea) (w 0x23f608588fc95b7 0x8422c8c57d0b21 0x754109421183aa 0xb960eb82e48427)) (q (w 0x102a1f6c3d107d9 0x15fc2d8440b87a6 0x14462c085108b63 0x7ba0f6c1d303d9) (w 0x4cc4c041ef83a6 0x271603f89c49303 0xcea4aec5f512b9 0x156459b433b838e))))) (q (q (q (q (w 0x29a61b48a68966f 0x280252cc5fb14b1 0xf045a44a018b0a 0x2b762bf8adc9693) (w 0x224f5cb1f13d5 0x19c400446798cf2 0x2633b80088ce3 0x95206ac69101a9)) (q (w 0x1b6412a46778daa 0xa6636f829884ab 0xb92348c6e105c9 0x1cac22442e58dc6) (w 0x1b6639684488dab 0x112236fc7310891 0x1cd422446e18e66 0x1b8e39b84888893))) (q (q (w 0x1222395c73b0911 0x1d4c26d44898e72 0x1cb63b4851089b7 0x1442398c7670a21) (w 0x1e642ec45118eca 0x1cd63cd85d88e67 0x176239bc79f0bb1 0x1edc30c45d98f3a)) (q (w 0x18663da86188e73 0x1b8a359c7bd0d65 0x1ef426d46e38f7a 0x1cce3dc873289b7) (w 0x1caa14cc7910531 0x1ea439a472b8f22 0x1a963b086a48e6b 0x352358c70d0d61)))) (q (q (q (w 0x1ec433b40d58e1a 0x1b563d886d48cef 0x1bc2288c7b10a21 0x1ecc33846f18f66) (w 0x1b663d986d88ce3 0x1c6a360c7a10d81 0x1e14389470d8f42 0x263c280088e27)) (q (w 0x1b7a12ac78504a9 0x1d5438a46df8f0a 0x19e63aa86788e2b 0x1bf2370c7550dc1) (w 0x1bfc34746fd8dfe 0x1af637f86bc8d1f 0x1b1a357c6ff0d5d 0x1bfc34546c78dfe))) (q (q (w 0x1bde37f86f68d17 0x5a37fc8a7002d 0xf6c00b445388a6 0xf5e1eb801687b7) (w 0x5a38dc845002d 0xf6400b43cf879e 0xf761ee801687b3 0x5a226c44d002d)) (q (w 0x227c00b473b90ba 0x1d5644d80168ea7 0x5a3b0c887002d 0x22cc00b4765915e) (w 0x1da645180168ecf 0x5a3c2c7f7002d 0x1f5c00b479190e6 0x5e40a80168f33)))))) (q (q (q (q (q (w 0x116a00ac01508b5 0x4c22d400f801e 0x116e0ec872c8027 0x1442396c1d90e61) (w 0x296418b451183b2 0x1e6e1db8b488e63 0x1d1a3cec65f14b9 0x78c4eb47478ab2)) (q (w 0x4bc09487608f3f 0x1ea64db83b48f43 0x1ec60f1898905f9 0x1ece17182e113f9) (w 0x1ed618182ff03c2 0xc2c53e802b0409 0x26543b687b08f6f 0x4c00a88aa8f63))) (q (q (w 0xf5a3dcc8db001e 0x22aa3dec12f0252 0x153a3ebc12f0252 0x205610e87f78bf6) (w 0x21162d08b2d1649 0x21762cd827f0c6d 0x822439c29d05b9 0x87c4e2824304e2)) (q (w 0x29f41b88308910f 0xc2a311c5e70c46 0x25f244dc1f905d6 0x26d41d7489f935a) (w 0x25ba451c37d0c02 0x148c2be826b08ca 0x100443c48a78a42 0x168443c48af90ea)))) (q (q (q (w 0x23341f188c09167 0xb9c0fb830a9313 0x275e2b48876936f 0x22d252cc5691199) (w 0x232a52ec5690aea 0x86c1ed4b2d8ad2 0x217431945df8bbe 0x4bc094873a90bb)) (q (w 0x26d64da86029693 0xf2a5adc21d0a99 0x1e6e5a3879b072a 0xf1c16782d515f1) (w 0xe341e54af9879a 0x1e6e3cd83c696bb 0x2b5c1748035060d 0x29a414e826315af))) (q (q (w 0x29a658483cd078e 0x2d7e1878b550331 0x29ba5b0c4a90859 0x9f42cd4a6f894e) (w 0x18d431b830708e6 0x130a5b1c5db0bc2 0x9dc4c64b65927e 0x27f24c6c63b0c6e)) (q (w 0x19524fec20d041e 0xd7c5344b678c36 0xd413e820494d3 0x18dc2f383070612) (w 0x82c1194b698c76 0xba456b830896d7 0xb54167826295af 0x128c253844896db))))) (q (q (q (q (w 0x2dc61748afa96df 0x172a5b9c2c50769 0x8ca5bac57d0afe 0x1f8a5bbc1d503a6) (w 0x16425bcc8db16da 0x141a3c0c6e10f02 0x2dee27589bf125a 0x130a5bec38f0635)) (q (w 0x15b44644b7f81ce 0x13ac25e4b818aee 0x2e1627585069707 0x4f24d9c4e91365) (w 0x166a08bc0eb022e 0x173a5c3c63508e6 0x187c31b4b898b3e 0xd3412a86f49717))) (q (q (w 0x1f540de881084ab 0x2e3e2398636971b 0x3c00980150ec1 0x185c277896e9723) (w 0x191c32285030b4e 0x4c3b34b93937e 0x32a5cac8e3001e 0x2d9a5cbc09b010a)) (q (w 0x1e458a4b998cbe 0x143c2d0853e962b 0x3c25880ca9737 0x3025cec09b010a) (w 0x142a5cfc0ad013a 0xdfc3224ba1894e 0x18408d814086ff 0x76429088488237)))) (q (q (q (w 0x5d40ca4ba383a6 0x2e5c58a88aa974b 0xa241468642962b 0xa2414686468c87) (w 0x2e9e32f894e851b 0x149a5d4c2e70619 0xb9c18445278046 0x2eb61d18b669757)) (q (w 0x1122543c1db150d 0x16042904baf8d36 0x161c1538a029763 0x7540e982349767) (w 0x2ede0ed8ba8976b 0x2ee603280f50285 0x1814290876f0f55 0xd744114bbb8a1e))) (q (q (w 0xd7c5d54bbd86be 0x2f0635387ae977f 0x149a5e1c06d0469 0xd7c52d452783ca) (w 0x5fc2308098978b 0x299c0758a4e8133 0x160c2bf864082ff 0xddc30b864488c3)) (q (w 0x147e233851e978f 0x19025e4c163033d 0x2ec25e5c50908fe 0xe41eb4bb18afa) (w 0x7940328238979b 0x1b3c3d58606979f 0x50c552823897a3 0x2f561b9864497a7))))))) (q (q (q (q (q (q (w 0xeca5c8c8911721 0x1de43d54bd786f2 0xac415d86da97b3 0x27d64fa842c97b7) (w 0x6f458a4bdd8a12 0x2f7e5e3896e962b 0xeca37cc6f90285 0x13cc3dc495392a6)) (q (w 0x187c31c4be189ea 0x2f962cf864097c7 0x28e41b5820514b5 0x296c561820497cf) (w 0x1be637c83b297d3 0x46c08b8bb9149d 0x46e2748194822f 0x19d25f5c0131799))) (q (q (w 0x2e525f6c4f101e6 0x191a5cac8e3002a 0x19744a74bef8b3e 0x8dc552814097e3) (w 0x2fce07389a8954b 0x141a5fac1ab0185 0x19444714bf789d2 0x442328c5870b16)) (q (w 0x23bc284418b8316 0x140a5fdc14317f3 0x2d540c749f593ea 0xfc42204bfd861a) (w 0xba418643f18966 0x11a41fd843c97ff 0xfc604283f088d3 0x10da28ac5890a29)))) (q (q (q (w 0x442600c43f005a 0x300e5088a5b06d6 0x2fc2602c27d0c71 0x24b43204b8f971e) (w 0x2cf45f4492d8a0e 0x2bce1cf8af2980f 0x301c31a827d14b5 0x301e32e861b167a)) (q (w 0x1c12604c37d12a5 0x16f23bbcb250eee 0xadc5eb4c0b891e 0x11fc23e853e856f) (w 0x26c3b04bd78a12 0x303606480cb015a 0xf4c1e884271131 0x30460c380c6981f))) (q (q (w 0x304e0648027018d 0x180a60ac2150631 0x153260bc93f0f4a 0x17c460cc54b0076) (w 0x16424884129837 0x307e07084b8983b 0x492610c75f0f59 0xc22611c0090d32)) (q (w 0x16ec3294c258216 0x30a6047815c984f 0xbc23a818d0145 0x28e06180c904ea) (w 0x56c081807d0e75 0x6363b98b4902ae 0x11d6044810d02b9 0xc6a5a4c5f90cd9))))) (q (q (q (q (w 0x9dc16d4c2b874e 0xe442fc879a985b 0x30b6616863a8f37 0x173a617c7c50c8d) (w 0x42c4064c318f1e 0x30d61ae880c9867 0x141a4c9c0511325 0x12ac50649d393a6)) (q (w 0x30e62b48860986f 0x1e6a61dcc210bfd 0x197c336479b8cbe 0x30fe49f8a32987b) (w 0x454620c4f11591 0x1836331860c9887 0x1cf2622c4f10ce9 0x23fc4754c4793a2))) (q (q (w 0x6340e387d09893 0x312e25785d0831b 0x1322626c2eb0e75 0xdf44b14c4f822a) (w 0x314e61d8aa898a3 0x31560ab804f02b9 0x10ea587cb0f0a5d 0x1c3c1f64c57893a)) (q (w 0x29f41024c59952e 0x2efc4354c5b8616 0x317e04e80ca98bb 0x120c2d4861712dd) (w 0x244c26286470c8a 0xd841e14c6191fe 0x31963a78c2e98c7 0x2572633c8eb0b42)))) (q (q (q (w 0x24745254c69873e 0x144c2964c6b91d6 0x424040815298db 0x31c6289852a98df) (w 0x1cea58dc2ab1635 0x89c55e4c73820e 0x17d45a28b5698eb 0x26f459b4b4585ce)) (q (w 0x16d45a58afe98ef 0x15c1144b4b8446 0x35c02b873a98f3 0x306263dc31b0632) (w 0x19ea63ec5f30a26 0x11242648119023e 0xffc4b986e298ff 0x14fa371c8ff0b4e))) (q (q (w 0x131e26389739272 0x2d9a640c9670b91 0xf8c4cf4c838be2 0x321e2878559190b) (w 0x32260e28b6d0785 0x195a645c6610ca9 0x1c7c21546578542 0x26764ce84c28857)) (q (w 0x12fa531c36714c5 0x155429044bf87c6 0x43c6394c8d8a1e 0x2bd657a860298e7) (w 0x323e1e880f71375 0x27a2648c5130bdd 0x3dc26149e9810e 0x32562cf8c7c9927)))))) (q (q (q (q (q (w 0x22845388647113a 0x325e6338a810f8a 0x131264cc4f1140d 0x1d5c5544c9b87a6) (w 0x25de3318976993b 0x180a64fc99705fd 0x10342a54ca18f46 0x1e8a651c5f70b66)) (q (w 0x32963018a05940a 0x7e41874ca787a6 0x32ae1b2863a9953 0x197c30d83650c6d) (w 0x32be5a38918995b 0x165430d83630c69 0x32ce2e186469963 0x1d5c3e283b30a12))) (q (q (w 0x1d4447f874f0e16 0x242c09e4cb5898a 0x5560e081549217 0x54a266c90b0999) (w 0x320a485c1c1011a 0x7240ab4c838cba 0xf441e98a64996f 0x324e1e88c929973)) (q (w 0x22a265dc07b0489 0x12742814cbd994e 0x144c10f8b0c997f 0x26d41da4b0d881e) (w 0x3306140859c936b 0x130a661c5130a5d 0x9c45444c9f993e 0x331e16285ce998b)))) (q (q (q (w 0x325a2e6c78f0b99 0x22643a6874f0952 0x325e1e984cf098a 0x23ac2af8901181d) (w 0x191a607c8990952 0x76c2994cc9925e 0x333610582369997 0x90a667caf50995)) (q (w 0x1f40ad4cd1843a 0x25a44544cd3825e 0x16844a94cd5994e 0x33661b983ac99af) (w 0x333a502ca050c09 0x14ba66dc11507a6 0x216c66ec51303f6 0x32e460785791142))) (q (q (w 0x336c45484cf1132 0xf4c265874d1502 0x4a41e78cd5022a 0x26b439843cf825e) (w 0x9f42974cdb914a 0x144c1e78c7119b6 0x1cc41b98c9699b7 0x2294638852f04fa)) (q (w 0x22c428983cf19aa 0x303a1e7ccbd19b6 0x228465388a9099e 0x32e21e7ccd5079e) (w 0x22741e9856b0e4a 0x303e26789688e4b 0xf3c392c7251132 0x22a42b48a04992f))))) (q (q (q (q (w 0xf3c44e83d3192e 0x28165ec85fe879f 0x32e25ecc21d0639 0x226464d874d1502) (w 0x334442d4c97981e 0x326e01680390af2 0xc5c17682ab04c5 0x229410e81f5063a)) (q (w 0x329c2bc885a994f 0x1ef41fc846f0a5a 0x1c9463e85131936 0x133c44c855f1142) (w 0xf3c2fa8c9712d2 0x124c20943cf997a 0x1ef62a787258a9a 0x22660fc81050615))) (q (q (w 0xeb2450c09302b5 0x1b041094c97865a 0x329e13d82029937 0x151a65cc2030a59) (w 0x323c3fa4cbd8416 0x17e44904c8f879e 0x17e41d183209243 0x336e0fc8a1099ab)) (q (w 0x90a66fc35d1025 0x11bc1fd4ce18116 0x2dc2600c4371802 0xa842de439d873a) (w 0x7e4174830696e3 0x257e165895e99c7 0x392672c5fb0631 0xdc1fd4ce78be6)))) (q (q (q (w 0x13c45208a3299d3 0x100411684289483 0x17ec5134ceb966e 0x33b601c8202944f) (w 0x842677c36b1021 0x33c629f85430526 0x126a679c5131029 0x287c5f1449b8962)) (q (w 0x3fc33d4be384c6 0x543c24cf581e2 0x33de400800f0026 0x98a5a4c9ad1691) (w 0x18dc319827f0662 0xd4014823e99f3 0x1ece3d982fe99f7 0x29f267ec4ab0a11))) (q (q (w 0x2bd42644cff821a 0x55c04784d095eb 0x946114d0182a6 0x12ec17f830305c6) (w 0x340e23e840a9847 0x1edc03e82eb0e35 0x11d6267815d08ea 0x341642a865d10a5)) (q (w 0x75c2ec874f0991 0x198c42945d983b2 0x17d44278b169a0f 0x4942d38bae9a13) (w 0x140c32084ef09d6 0x1cd42ec87570f82 0x1c00281d70f2e 0x288c426884303b2))))))))) (q (q (q (q (q (q (q (q (w 0x33cc5da883c8bb3 0x12f4424841f083a 0x31f25d7c3fd1496 0x494424837d17de) (w 0x1b642c686950a4a 0x13a427784bb0c72 0x20fc17e833f175e 0x23ac264884b1a12)) (q (w 0x23fc48986e3098a 0x1b4c376893f0eda 0x75c3b187590eae 0x7640e98007000a) (w 0x18f4073884d1086 0x12a42ec86150c26 0x12a4292c5091082 0x214c09b84cf108e))) (q (q (w 0x4dc29245d99a0e 0x2922292c4a910a6 0xdf45d7c2c91322 0x6ec0e388270f9e) (w 0x8c418f8aa8976b 0x20f45da82c51016 0x75429288470126 0x56402f815703a6)) (q (w 0x341c2ec80e71082 0x12a44ea45259a0a 0x2ed626788470bb3 0x1496292811512d2) (w 0xdf40b180bb0341 0x186435687cf16a2 0x202c37086df038e 0x2aa45c2847d08be)))) (q (q (q (w 0x1d7c26285090a0e 0x1eb435b873311fe 0x180c3d787a50f46 0x9440ec800703ae) (w 0x21225a8c84d1086 0x15942ab883d19b6 0x4f45e086049a0b 0x10045698b369783)) (q (w 0x4f45f9880a95a7 0x1d5c3a886a71552 0x2b225f9c4c911fe 0x2fcc4294d0789d2) (w 0x1cd43e0864497e7 0x300c13e86390c26 0x214c51c8a3106d6 0x19d45f684e91016))) (q (q (w 0xe644f5826301ce 0x2d5c58f882706e6 0x75c5f98115023a 0x4dc2fa81d9109e) (w 0x27ae1b488528e6b 0x2b0c18480d70e35 0xc6410a8a0317e7 0xb9c4278b57168a)) (q (w 0x16fc5d14c038bea 0xc1c31c81f90b1a 0xec2684c84f1406 0x2ac0b1817b0176) (w 0x209c0d1819f0177 0x1a3c35b8d09073e 0x1b7c22487510d5a 0x26fc309847f0992))))) (q (q (q (q (w 0x1c00286450c8e 0x21344218251049a 0x1c04601837305ce 0x13a4284845f0ed6) (w 0x5ee4e887570a0e 0x1124356868f0175 0x117c24084d90dbe 0x1c00285090a0e)) (q (w 0x21344218251049a 0x1adc3af81a3033e 0x1e3e387c50e16 0x5ea05dc04f0489) (w 0x2c62003c115000e 0x4a438d817b821a 0x212a126c2e7025e 0x28245bb856115c2))) (q (q (w 0x17d416283b30e0a 0x12ac23a884684a3 0xc406287cf039e 0x43424e8a110f6e) (w 0x4bc094871b13aa 0x9445f387350fda 0x209c42a8007107a 0xa741d08841022a)) (q (w 0x2c6c1cf82a30552 0xb9c12b838d163e 0x301a003c3730bea 0x280c18389ad03e2) (w 0x946173884f000e 0x1fb2151c3391685 0x311440542a98e6a 0x1c501830901ce)))) (q (q (q (w 0xaa223ac2e7109e 0x94442a84750216 0x213c0038a030612 0x1684425425185ce) (w 0x1c6c02d8c751812 0xe644138ac31462 0x210416289ad10aa 0x20f40fe8263070e)) (q (w 0x1c501830703f2 0x17d412882e7109e 0x324406d81108553 0x28245bb85611096) (w 0x11d616283b30e0a 0x212c3ab891318a1 0xc7427882270a0e 0x11d4082824d0e36))) (q (q (w 0x209c42082a91016 0xe641c3833910aa 0x7e413189ad107a 0xc24183825103fa) (w 0xdcc0038a031586 0x1e2fa82e7109e 0xd7c42082c50e5d 0x35c38d8ac3067e)) (q (w 0x20f408a8b4501ce 0x2d5c12687ed1806 0x2c84413424d800e 0x1c6c162884b0262) (w 0x2c6419f88410446 0x9341848bbf1206 0xb9c18c8b45109e 0x2d5c2fa8c03107a)))))) (q (q (q (q (q (w 0x26c442a424d800e 0x1274062424d849a 0x73c152829b0062 0x280c50887b713aa) (w 0x2b0c0868a3915ca 0x4b4094871b176a 0x2d1433187350fda 0x4542fa82e70632)) (q (w 0x934603885516ae 0x2d640038c03109e 0x73e1398cfa800f 0x1be2126c38d1829) (w 0x312128c0690586 0x150a0c4c0c90312 0xaa60ec81d50802 0x214a23ac37312b9))) (q (q (w 0xf8c2914007800e 0x1b7e0ec81d30d5b 0x1be60e981d51785 0x1b7a39aca7d1665) (w 0x1b7e2ff87a50eda 0x1c6a3dbc10d136d 0x2e8a504c12f0252 0x1e9431c876d0b1a)) (q (w 0x2c0c42985ff09d2 0xc140fc88490aae 0x1c6c10d807b0486 0x21440738105021a) (w 0x17ec42585db000e 0x10ec24e850895cb 0xff45a1c0931643 0xaa42a183df108e)))) (q (q (q (w 0x1db44de875f0a46 0x7543d287a30f5a 0x212c68281d903a6 0x2b9466d88490bf6) (w 0x214a2a1c00710a2 0x17fa5dac841177e 0x21445728d050a86 0x150e2fd884b000e)) (q (w 0x2c5a572c7b71411 0x7c45998263070e 0x23c458f884f1422 0x1c6a5e1c54315ca) (w 0x86c5e18105021a 0xb9c2a18ae5063a 0x98c28a86cc8a87 0x2b9642781f103f2))) (q (q (w 0x2f0e1738331060d 0x2f0c13189eb060d 0x2c7c42780db15ca 0xb9c18e821d11e2) (w 0x98c1398a7a93d7 0x7dc01482471786 0x23c410d89eb0e36 0xb9c427831d163e)) (q (w 0x7dc014824293d7 0x1c57a885095cb 0x27ae4f58bc3822a 0x214a5f3c11515e9) (w 0xc1c601c84f1406 0xa741204c9185ce 0x324410a831719f7 0x47457a4c919786))))) (q (q (q (q (w 0x26f42d08b2495eb 0x21242ab86030f46 0x21544258c9103f2 0x7544f585f90bf6) (w 0x1c6a4f5c00710a2 0xe7c18b81310266 0xc2c0fb8c03042a 0xc2e4f582e70612)) (q (w 0x27ae10d80dd0269 0x21441858af5104d 0xc2e2a187ed000e 0x1ebc36982c516ed) (w 0x2c7a2a1c8410c0e 0x88c5704c039786 0x15c419f88a295c3 0x2124420885517e6))) (q (q (w 0x2b841c683a100b2 0x2c7c41383190aa2 0x17ec57982231636 0x20f4003885105ce) (w 0x16842a045518616 0x18143d189bd0ae3 0x21542b281d903aa 0x15444258c030bf2)) (q (w 0xc2c41e800710a2 0x228e2c685208aa3 0x20f237ccbd10df1 0x1c428830b0aee) (w 0x42c54e880a97a3 0x181c3d2893f01ce 0x2fce5e8800710a2 0x21041d7833f0611)))) (q (q (q (w 0xb0c5da4c03839a 0x2fcc0a98c030f9e 0x1c2c17388f106e6 0x1b4c11a805f16ee) (w 0x1c42886070f5e 0x20f45e881d303aa 0x15c44254bb58616 0x2ed42fc85fb10aa)) (q (w 0x181c3d189bd03b2 0x2f440ea800710a2 0x15c6003885117ce 0x150a5dac8ff189d) (w 0xc2c41e885117a2 0x2a844254543800e 0x19141b988f10bf6 0x214430387a31226))) (q (q (w 0x2cec42a8bd1000e 0x214c5fb863897e7 0x150c2a48bf30c26 0x1d7c2a8884f1786) (w 0x21445e886070f5a 0x14a45904543800e 0x2e8c2628a5b07fa 0x1db42a8884f0a92)) (q (w 0x1d7c3d188ff0f4a 0x1be4423805f0f5a 0x1b4c11a85710fda 0x74c0ea86070f5e) (w 0x2144185883d17a2 0x14a62a1858d000e 0x2ddc29482c51081 0x214430387af0da6))))))) (q (q (q (q (q (q (w 0xc2c41e8bd1000e 0xc2e0348142800f 0x2a22294c6830ef5 0x70c1e3454383fa) (w 0x154619f86388a93 0x17443d484e90b1a 0x15c616484af0a16 0xfe2341cab70a81)) (q (w 0xd3c67146f988de 0x213e20d8502869f 0x2ade097807b02a5 0xc7404382ef0e35) (w 0x17ec10e8ab702a6 0xcec61b87ce8e37 0x122c38d81151412 0xff420a8413092a))) (q (q (w 0xaa220acab70832 0x2052154c563140a 0xbb418c471b8e4a 0x20fc4bd8ab08e4b) (w 0x13a455947cf800e 0x1b7e2b786de92f7 0x25e630189790601 0x281623b82810b35)) (q (w 0x28264258cf31091 0xaa615486df082a 0x24c20acc4f02a5 0x1342154c2a9108e) (w 0x1b7e0ab81530126 0x8d2154c2a910a1 0x74c0ea805f0aee 0x180c3d786d3082a)))) (q (q (q (w 0xaa642882a9107a 0xaa220ac4ef1741 0x202c3e787ed11fe 0x1c41f88511466) (w 0x21045a888268553 0x25e2413c1c90376 0x1c41f81d303ae 0x202c41382a901ce)) (q (w 0x20fc3e787ed1466 0x1bd2154c851000e 0x1c4e1a583ed0e26 0x305c42882a91941) (w 0x1f3e5ac82a990a2 0x1fb2405c49d086d 0x75c55883010a4a 0x209e003883f03a6))) (q (q (w 0x302c07b8a8b0875 0x2af460782230fda 0x17c425884718fa 0xff42b085791092) (w 0x13145bb8a370462 0x1bac47f86cf0e86 0xb1441386e50dd2 0x1c41f81d303aa)) (q (w 0x1cc3458b6e83ab 0x50c52485090832 0x1a943af84d30c2a 0x1b9437589690f2e) (w 0x75c3f680f70602 0x7640e980050006 0x1c41f884d1086 0x198c42081d510aa))))) (q (q (q (q (w 0xaa43e788530cba 0xf8c4758a088007 0xff42fa80e5108e 0x23fc3a184c50986) (w 0x209c29286e50dd6 0x21040ea883d0006 0xaa43e786630cba 0x11f4262400390a6)) (q (w 0x1e2fd8ae0800b 0xc5a0e9c2ed15f5 0x265c26041d5989e 0x76602f89e683af) (w 0x289a154c03907f1 0xf3c3fa45258c3e 0x1cb61ea872c879f 0x144222dc3d508b5))) (q (q (w 0x11dc660451187aa 0x1fb62368ce88f9f 0x32c23facc93079d 0x155c59a48278cbe) (w 0x20fe2f98c18907b 0x322a420c5fb15e5 0x15545cd48438be2 0x188e30d8622908f)) (q (w 0x2e3a424c5571775 0x197c4c1484b8c36 0x21460058886909b 0x2d2a3c0c57d0f01) (w 0x6f460648538bf6 0x221e175889890ab 0x2142425c65d1095 0xe84429485180fe)))) (q (q (q (w 0x1b8e25086e290a7 0x226621e803708d1 0x25e6434807f1155 0x62a4c1c1f11789) (w 0x11220c5c00b0022 0x272a4f3c4eb09de 0x545f549cb8a1e 0x281650281989413)) (q (w 0x27d2558c1eb0601 0x18411a4ab387c6 0xc62c4ae1841e 0x13044cb830295e7) (w 0x18cc31a84e9067e 0x1874279898a932f 0x1dbc6758522966b 0x1cf43a089bd1502))) (q (q (w 0x2d2e274850f1496 0x292c2618cf513cd 0x17e45d64b518006 0x2436486813c96ef) (w 0x190433c85a90db5 0xc042ea82e305c2 0x2e3e001858f0a3a 0x143c29fc4010a7d)) (q (w 0x186c2fc85ee9737 0x2eb632f8caa9747 0x20144748a0f1071 0x175c1804bbb9102) (w 0x1ec10d82429787 0x17fc610850a97a3 0x46420389fa97d7 0x27ee00184c9098a)))))) (q (q (q (q (q (w 0x5ca5f9c4010995 0x5ce0db81b90376 0x402601c5a10b95 0x4060018a970d26) (w 0x7ba349c3ff0989 0x16d44d2426784ce 0x3c00a8798981b 0x27e260cc7e10026)) (q (w 0xa4c2e749f98cba 0x1db43cf4c21850e 0x1ebc3d28c378dda 0x2a8262cc0f70c0a) (w 0x2ad43234c8b925e 0x11942c7896e956b 0x324600185230a42 0x1322649c6150c81))) (q (q (w 0x1c742054ca1823a 0x21742ca86329957 0x2b760018adc9963 0x1ed25c9c0031725) (w 0xc4fe47b58006 0x229e00188a693fb 0x2254bc003152d 0xc33840098006)) (q (w 0x19ee001867a8ce3 0x19e2527c003149d 0xc36d46798006 0x1b7600186dc8db7) (w 0x19da36bc0030dad 0xc5ef46778006 0x25be001896e97bf 0x9525edc00317b5)))) (q (q (q (w 0xc08b42558006 0x5fe001817e822f 0x31fa630c00318c1 0xc6114c7f8006) (w 0x1ece00187b29847 0x1402001c00319e9 0x40c4554cc189ba 0x1ec10d824499d3)) (q (w 0x33d655d820899d7 0x1d5a682c9e70ce9 0x4244554c499892 0x2a3c4a54d098206) (w 0x11c33d4d0b86fa 0x5e4076819f0342 0x11c0d040ed81f2 0x3c40018163033e))) (q (q (w 0x11fc22486af01da 0x15fc2838509082a 0x1c243af87010d66 0x185c4df8647079e) (w 0xebc07b837d0c8a 0x67a023cd0b06fa 0x1322068c0cf01a2 0x241c18e40ed8246)) (q (w 0x5e62898b5a81f3 0xeba685c0030891 0xdf402387c70e16 0x179c10a831c9a1b) (w 0x343e31c8be30bb6 0x187c18e821504c5 0x1a0a688c5db0bce 0x1a0e28785a10aaa))))) (q (q (q (q (w 0x1cc344ca970d11 0xc0455881e300e7 0x7b433c86ba952f 0x29fc54b822f003a) (w 0x2340ad422f81ee 0x1b041084d13838e 0x12a455a4d158dae 0x346625485ce9a2f)) (q (w 0x56a68dc4eb0ce9 0x27a43eb88ab00f6 0x32162878c849a3b 0x11f468fc67b0891) (w 0x8c1f380cf0096 0x12f426284c90a06 0x24fc4f6875f0982 0x34863df87c10f8a))) (q (q (w 0x348e27a84f319ed 0x349624f83ff084d 0x2d9c26e849719ed 0x24a4239865f187a) (w 0xe442fc835f174e 0x13a431c88049a4f 0x18ec30e84f89a53 0x78c1804d2b8c6a)) (q (w 0x91404587849a5b 0xac1204d2f938a 0x179c3194d31848a 0xa0413f81989a67) (w 0x100c001845a9a6b 0x19c44aa4d378802 0x34e608e890c92ab 0x28ea080c0cf0201)))) (q (q (q (w 0xc5c18d8a3b842a 0x28ec44f4d3b8bea 0x26b432d4a3b862e 0x34fe1f08d1e9a7b) (w 0x2c1a5ecc5fb17b1 0xedc1de85850b16 0x350610e8552876f 0x350e274863b11bd)) (q (w 0x35162c2858b0c69 0x114429582a90a59 0x5e2154c5890b0a 0x16146a14d478bf6) (w 0x14e02984129a87 0x2d6a6a4c533118d 0x78c11c4b5b8bf6 0x299c386840a9a97))) (q (q (w 0x35362f08a7a8e1b 0x353e0ad80d702b9 0x3546094812f0dfd 0xc626a9c0f71605) (w 0x76c2964d558416 0x16242c28d578466 0x236a6acc8670ac2 0x39c6aa85f51376)) (q (w 0x14b46768bab05ce 0x16242c2825b07be 0x356e32f88de9aab 0x14aa6aec8ff03a9) (w 0x35562c485851aaa 0x4fa6afc66311bd 0x35546ac4d618d4e 0xf0446383b7055e)))))))) (q (q (q (q (q (q (q (w 0x181c6af88da9aab 0x15846aa86cf0f56 0x13e43194d5590ce 0x162c46f8d4506ca) (w 0x35542c2845908a2 0x28a651487929aab 0x18cc22c845109f1 0x35661b2858b0b0a)) (q (w 0x161c1db85f90ca5 0x35126adcd5b0b16 0x31e418d4d458cc6 0x2f1446f4d638632) (w 0x8145658d4c9acb 0x31e418c4d4d9aca 0x96c6a682e711e2 0x145c29a83b704be))) (q (q (w 0x82c0ea4c799aaa 0x1e8c36988ff0466 0xedc15786050f5e 0x219c6aa81e30ab6) (w 0x13e20eacc7910fa 0x237c6a28d3306ca 0x236c2fa8d631abe 0x1164228825f03aa)) (q (w 0x75629a83b70b0a 0x24d21dbc73f05fd 0x18043d5878f095e 0x115c16b8c19055e) (w 0x15742d0845108b2 0x7566ad88e303aa 0x236c3318d591a89 0x109a0eac8df03aa)))) (q (q (q (w 0x9418146018802 0x161c41f473f8e22 0x7544688c198b12 0x34ce1fe8ca498f3) (w 0x31e446d85fb0a96 0x75446885870b12 0x31e633d8caa83ab 0x32ae2968ced0a55)) (q (w 0x35162c4858504b6 0x54a6a6c23b0a59 0x35444c24d558212 0x17dc61e49858dfe) (w 0x41408686fe9ab3 0x15c02a81729ab7 0x18e446f40578022 0x13e431c417389d2))) (q (q (w 0x1164228858b11be 0xf8c6a444518b0a 0x236a6a4c58507be 0x152a60ccc191a66) (w 0x16242c38d338bf6 0x25442964c199832 0x1614130825f118e 0x161c5ad49518b12)) (q (w 0x17ec6a04b5b8b12 0x2c1a6a0c5890b0e 0x7542c2858b0cd2 0xeb419f863d0bfa) (w 0x1c2c0ea8891055e 0x4b418b4b078f5e 0x2c1c1b98d5c9abf 0x2c1c2fc88e2960f))))) (q (q (q (q (w 0x18e2583c6030f46 0xcfc46f852b12f6 0x25ee2c485850b16 0x76c17e82df0631) (w 0x25ec1d683730a5a 0x2c1c15785890b0a 0x24fc3d786ed0e16 0x75444886030f4a)) (q (w 0xabc24e85d092f7 0x26e627589b89abb 0x168c2d280e71922 0x2f449a851d0332) (w 0x110424e8d5d017e 0x97c12d82dd0122 0x1db415788a50af6 0x180c3d5878f0f4a))) (q (q (w 0x2344287855703aa 0xf8c45d83df1832 0x34562c78d14926b 0x1684601811f164a) (w 0x20d46af880113a2 0x15ec1bb837d06f6 0x1e8c4de822b055e 0x224430187ab0f1e)) (q (w 0x3064468855703aa 0xabc1d94c0386e6 0x357630187af0e16 0x130a6b2c1d51122) (w 0x135408f8003126a 0x132427489e71002 0x207c5eb85071abe 0x15ec19f83450682)))) (q (q (q (w 0x1e9449f85fd114a 0x1d7c3d189bd11fe 0x75444886030f5a 0x3064468850f0aae) (w 0x300c471865b0a02 0x161c2c58d6506e6 0x25ec463845708b2 0x1ebc38583b5160e)) (q (w 0x75444882af0c06 0x25ee1738318926b 0x300e17386270639 0x24d649a887d160e) (w 0x2c1e136826f0a41 0x24d446d89b111bd 0x300e2fa8c029acb 0x23442678c671175))) (q (q (w 0xd0c36e4d679832 0x16bc2d689e70682 0xb7c4a986751296 0x45418b831d06e6) (w 0x300c43e80f7121a 0x234415788a50af6 0x17d40ea88911832 0x24d446d8d6511c6)) (q (w 0xdf46af88348b5b 0x16b44008d6706e6 0x24d446d81d51122 0x236c4b48d6511c6) (w 0xb8c4fe45ad926a 0x19ec38e493585c2 0x359e0f082389acb 0x14026b4c1150641)))))) (q (q (q (q (q (w 0x35ae22c8457025a 0xb62344c68900e1 0x75412f825b0b5a 0x35b61d185008b5b) (w 0xc1a6b7c2df05f9 0x27f41194d718bc2 0x14411e82289ae7 0x16242c28d4c847b)) (q (w 0x8ec2994d4d8b5a 0x35de6a688669aeb 0x16144a88d5710cd 0x16b410582af0b12) (w 0x35346a24d578a2e 0x18143d786d31aae 0x355c2b28d769aaf 0x17422b2cc1911a2))) (q (q (w 0x18143d5878f055e 0x23442b288c70aae 0x25ba6abc49d1832 0x22942bd8d778b4a) (w 0x224415789b49af3 0x32fc21d4d7b83aa 0x18e427484bd07be 0x162c6bd833f11be)) (q (w 0x24fc12f823d0b0a 0xff43d6875f0f4a 0x18143d189bd107a 0x23442b288c70aae) (w 0x32fe2d6820b1832 0x22ec1f1840516a1 0x24fc452857b197e 0x20f459284830f4a)))) (q (q (q (w 0x155c30287a3137a 0x30644688565118e 0x35e2202c5ad0416 0x2fac583832309d6) (w 0x10ec24e87a90766 0x11941ef8d491176 0x8f415788490a46 0x1ebc385850f04be)) (q (w 0x2c9424187a50eda 0x1e8c4de883d07fa 0x75444885570c0a 0x30644688565118e) (w 0x32fe2d6823b0416 0xf7c28e8d570875 0x20f41fe825f047a 0x155c30287a3137a))) (q (q (w 0x30644688565118e 0x32fc4dd85ad0416 0x101443e830f01ce 0x12fa65fc5ad0476) (w 0x39c65f88bb02e6 0x24fc2c2858b061e 0x231c2ab86050f4a 0x21f460c88d10aca)) (q (w 0x5ce2d6823b080a 0x5cc202c33f1369 0x5ce0ea8891055e 0xc8c36e89e70a0d) (w 0x77c3d483b3052a 0x15ec0b988670466 0x1b4c38582af114a 0x120c3d6875f0f5e))))) (q (q (q (q (w 0x1e8c4de883d164a 0x75444885570c0a 0x30644688565118e 0x12e20b9c5ad0416) (w 0xb9c50885ef01b6 0x162422c858b0bea 0x16b40b988db0476 0x1dec3938a648477)) (q (w 0x15641f18401166e 0x133c6a688bb118e 0x16b41058c1911a2 0x236c4b4817311b6) (w 0x1a0443e429582e6 0x8ee14a88010476 0x16842aa87770769 0x26c431c88e3067e))) (q (q (w 0x162c11d84e911be 0x16b410582af0b0a 0x5cc46d8d4d118e 0x7544488c1911a2) (w 0x5cc12d82d882e7 0x14b20b9c1d504be 0x2c920eac5890b0a 0x194a0a8ca3502a2)) (q (w 0x131211dc6511ada 0x29c212dc4010626 0x100447588c71202 0x303c45d82a90952) (w 0x16242c3883f11a2 0x174c4de853e852b 0x157c2848c8b0eae 0x2542154c5a10952)))) (q (q (q (w 0x441b982290d06 0x189c10584b916ae 0x162c1738c030bde 0x1974471845904be) (w 0x161c5ac883f11a2 0x2a5a189c5f50b12 0x1bb43af81431492 0x17543be877b0d4e)) (q (w 0x12fe2aa8aa1108a 0x130c29fc3eb13f5 0x24fc4f684ef0ab3 0x12fc3df87c11a42) (w 0x346c15488a50af6 0x243408c811f022a 0x175455044bf81ee 0x1cf4376891314fe))) (q (q (w 0xf7c0ed84c30e8a 0x12fc463852b03aa 0x1614189887d01ee 0x16242c3883f11a2) (w 0xa54400865d11c6 0x175455741d596b2 0xa56283892d0ec6 0x237a189c6790d89)) (q (w 0x76c18141d583aa 0x15962548502897f 0x10042d6c9f11541 0x19465368d188c4f) (w 0x161c2c585f91559 0x33405686fe8eef 0x20f633b877e8dff 0x18406486ff0cf5))))))) (q (q (q (q (q (q (w 0x5cc452805f00ca 0x211629e82368dff 0x4fe08c80eb027d 0x24b60f283eb0a45) (w 0x47c11b804d199d 0x299c2248a4f0dfe 0x75446d88a50af6 0x254437f813e92a3)) (q (w 0x1a9c452857b0892 0x236c30387af0da6 0xd1440f413f83aa 0x2fac36e8b6e8dff) (w 0x9bc6a1837706f6 0x19a41d98b85067e 0x22942bd83a90f52 0x1d7c3d7870b0c7a))) (q (q (w 0x236c2bb86070f5a 0xd9431c495183aa 0x141c55484e9103e 0x1eb43af85850b16) (w 0x236c46f85770c0e 0x25464a8889103aa 0x1eb44dac75f0a11 0x219c2bb860713e3)) (q (w 0x25442e281d511b6 0x2e5c09f495190ce 0x207c08b8835037a 0x2e145dc8aa914ce) (w 0x1a9c0b988a50af6 0x169c3d6875f0f5e 0x22ec253849d0b96 0x174425787e10952)))) (q (q (q (w 0x200430387ab0f1e 0x4fe0ea88db0aee 0x190430a861712dd 0x15ec25384a30b86) (w 0x1e8c4898509114a 0x15dc30387ad0ebe 0xafc15a81d511b6 0x4fe4338951027e)) (q (w 0x141c1da84e90aa1 0x1ebc38585850b16 0x15dc30387ad0ebe 0xad60ea88db10ce) (w 0x22442a8c65f0eed 0x237c09f88e3056a 0x15462a888de856b 0x19ea09fc13f11c6))) (q (q (w 0x22423bbc119023e 0x219c15a82c5027e 0x23441fe8d40827f 0x2d6c46842b5898a) (w 0x75446d89518aba 0xcfc31d4a65827e 0x2dbc2844a9789d2 0x2fae1ef89ba955b)) (q (w 0x293c1fe80f50872 0x299c2628119023e 0x15ec27584c909aa 0x20040ea88db114a) (w 0x141c20a87a311fe 0x1f8404884a3093a 0x12a445d813f095e 0x181c3d6875f0a12))))) (q (q (q (q (w 0x4fe53281d511b6 0x115c2c3858b0475 0x8ee47185f908b2 0x20061bd83770db5) (w 0x2dc6ad890b0451 0xc5c0db85fb00ae 0x115c130825f11e2 0x15e09f812d08b2)) (q (w 0x2de18181dd0f69 0x236a130c4830891 0x15a45dc1d51626 0x2d3c3f083730382) (w 0x75446d813f1492 0x1c2c16289f3106a 0x181c3d6875f0f5e 0x29960ea88db11c6))) (q (q (w 0x4fc1af88fd08a1 0x299444888df05ce 0x299622c845709fe 0x219a601cd3311a1) (w 0x7043f04a6594ca 0x237c1b980570ae2 0x162c6288963106a 0x1d7c3d18913027e)) (q (w 0x181c3d5878f0f5a 0x2f6446881d511b6 0x13fc53288bb05ce 0x15e471845908ae) (w 0x72445dc10b0dbd 0x2bdc08a8acb08a2 0x97c53280571122 0x15e0ea88db027e)))) (q (q (q (w 0x16142838a970f51 0x236c30387ad0ebe 0xb1433488df03aa 0x97e43381d50752) (w 0x1502228cb8512dd 0x16162d08aa10ba6 0x357c5ad820b11a2 0x234609f8913137a)) (q (w 0x23441b989630569 0xad63d1891311fe 0xa3420a847f12dd 0x142432389bf0686) (w 0x20d41be804713e6 0x15ec5e3825f056a 0x244c3d7870b114a 0x181c3d6875f0f46))) (q (q (w 0x21f40ea88db11c6 0x2aa440f405780ae 0xf0c1e5866506ca 0x1f820b9c1d502e6) (w 0x5cc09f81cd1492 0x236c30387ad0ebe 0x15e02b889103aa 0x16242c389631805)) (q (w 0x15c1b984c507fa 0x181c3d1891311fe 0x15e0ea88db11c6 0x17e432d8d6b062d) (w 0x82c09f85870b16 0x219c6a288c714ee 0x21f430387af0da6 0x75446d813f141e)))))) (q (q (q (q (q (w 0x162c2fc865b0a02 0xdcc22b84590b0e 0xbfa0b9c89100ae 0x242c07381090dfe) (w 0xb7c33585710fc2 0x357c10d893d130a 0x1bb43af878f02e6 0x181c3d787ad0f56)) (q (w 0x14046b58a0f10fa 0x161c2c583730cb6 0x236c09f845908ae 0x18f411d85f903aa) (w 0xeca0b9c89100ae 0x181c3d7870b058a 0x236c433889102e6 0x314c40f423b83aa))) (q (q (w 0x35442f785df1462 0x236c2c4858b0f6e 0x4fc02b85f903aa 0x4fe11d88df05ce) (w 0x9a415c834108a1 0x2d3c1d784150946 0x5cc452857b0a12 0x1eb43af87af0e16)) (q (w 0x236c09f887d0c0e 0x355209fc89103aa 0x154409f4173810e 0x128c4f3405780ae) (w 0x8ee24e8438827f 0x236c02b857710cd 0x254402b425f83aa 0x15e12f81d511b6)))) (q (q (q (w 0x340c20584830b9d 0x46408f86710e32 0x1d4a0eac4c9098a 0x75212fc10f020e) (w 0x4020eac4c507a6 0x23fc57b84c50096 0xad61e786050f46 0xebe00d81e50471)) (q (w 0x191a228cd651a05 0x115e1f687151002 0xb9419583250759 0xf9c28f84bc864b) (w 0x94c34887968657 0x77c56e42538b06 0x27ea22ccb250466 0x147e47f800904a6))) (q (q (w 0x32424a80ad082d 0x340c26244958876 0x279a2b8c5090aa3 0xb145ba81d511da) (w 0x1e8c47f8bc10eee 0xf4426087ab0f1e 0x24fc26183eb07c6 0x15c20eac6050f4a)) (q (w 0x1ddc38e844911da 0x21942758bc1023e 0x118c1f183eb03aa 0x24fc26084c307a2) (w 0x1d7c3d188ff0f4a 0x94a0eac6050f5a 0xdac5db42538b02 0x11f42758a668ae3))))) (q (q (q (q (w 0x142426284150a0e 0x293c00482530af7 0x162647f811f0b0f 0x1d7c3d188ff0992) (w 0x22b22c5c6050f5a 0xf5440985230ae2 0x1db4179858b07a2 0x3cc07386050f4a)) (q (w 0x7560ea80eb01ea 0x33322b8c3e70979 0x2a641c78317055e 0x162e44a8839177a) (w 0x33ba332c9b90c09 0x2a1c3cb466b86be 0x1e8c25d84d70a46 0x1a4607387a50eda))) (q (q (w 0x1bfe4128b3b1021 0x1d7c33586910a0d 0x162a348c6050f5a 0x225441c8823037e) (w 0x199407981390d22 0x143c496832b0a3e 0x1b4c3d181d505e6 0x1e943b6893f0f5e)) (q (w 0x47c08c81150c0a 0x23c22c5caf7023a 0x27c2332c5fb071e 0xfac63c869188fa) (w 0x1e9449f84c307c6 0x162c57b8119023e 0x18143d188ff098a 0x225433288388fc3)))) (q (q (q (w 0xa1c109466591aa 0x142240fc2350472 0x219e4f3883588fa 0x23fc26287ad0ebe) (w 0x141243ec6050f46 0x24fc43e8a4b1a06 0x13143d6875f0f4a 0x94c3bb871d11fe)) (q (w 0x3d417987a30012 0x47c2c587e10232 0x4422c5c60515ee 0x1f865df8bc5006a) (w 0x8d243ec77713cd 0x337c1874891809a 0x148c07380f303b6 0xf441ea88850986))) (w 0x1e942c5876d127e 0x2c5c1d50c0a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008535035191302),(2,22951895119),(3,130857387729071),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(29,136904701436071),(35,14093884465204928356383),(41,113263121064073),(43,235),(45,135253286338695),(57,178283314408939000453610389508),(76,47193029763943742325923398498534948868),(81,66800826099900788803485832),(91,6247244621162532862840330308976646),(93,792726454291062919),(104,1288063580368969747),(106,15975105562108967944211),(114,136905708085401),(118,22951485447),(124,1108016365720354966),(128,163423802254450953630540414980),(139,14647975838707683155993),(141,6936696433977169379421),(159,1837526928325222466),(168,272378244514577812723161440294),(170,65289410566464070132859025),(181,5369143325),(185,6235720159176139391109),(188,1108016365720871081),(189,1031423832416788613),(191,2150158270771006118223683948429316),(196,62870636581021727692275848),(197,995384038536683655),(198,65289410606998666002890768),(217,67101249760377172994998414),(218,67102393593621030745907350),(231,6973648475517619445893),(233,9224227824150619873437),(234,54710091988563472859799577),(235,20737392660),(236,972861642218053641),(246,10773348923201055662084),(247,10773348927599370608644),(264,1324083581899038726),(265,1324114368627269638),(279,3434412772862595250817342449118050543902728198),(285,7969898772232433369169),(286,1035925232752582793),(294,1107991623152033961),(296,2398355975300804935697),(297,1860206555610644498),(298,32038784983802034472189980),(301,56631023501385),(303,8412530535465772695652),(304,123314529255307582965866562),(307,10773348927599706152964),(326,210015244132399),(330,4685968441262328807449),(332,128452426897000134244352014),(337,74357276694911356073320595),(340,8523669577),(346,36573843200312439518437380),(347,1441187618040832017),(370,1819486138784964626),(389,1261030437329993745),(392,140754200109209),(393,1328598175166021636),(395,12752044182),(399,2892073),(402,122113313990047287262707730),(405,13135613061535890161741),(409,9298023808193998979227),(413,7674552683927042113669),(423,1031430430090764457),(424,1053948428361777309),(426,1053946228801650845),(447,1720444884831658015),(453,1148546560793501868),(457,1053948428495978655),(462,77078245219249011094184093),(471,89464348029139843910115333),(475,115463779539564121110781972),(487,548888),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(502,11953940561512800755716),(504,972890232943943813),(507,9187383865151929393300),(508,112163609419908),(509,125358017388676),(514,103911969529904),(517,12027736546106405347334),(521,113263121064070),(522,2883661),(523,126457663250566),(533,15200585535083281694728),(535,1441187618913329169),(548,15053020595190753755202),(550,112709740839044),(552,252564251418715710793019604996),(553,113809252466820),(555,519972560380954587627480715107343937142788),(556,32704399818449059776152619031766078769347525156902),(557,224307217989731),(560,25636626539),(564,8412688185645274824836),(570,1121494174421688383),(580,15495760461860801396750),(586,4665469252651981267735742023606408),(589,71939277553794800009076881),(602,510092958781867370335249203336),(604,14631461010),(607,1387199398966370324),(611,4058752127208773959702),(614,38484584874004),(621,1860053722488070170),(625,76774132205442189797539982),(627,9408830389920510238877),(648,213861857525859),(650,15436906723),(655,562163585951735065770319335086104370003972),(658,1139537714486067387),(659,107598382910851807147368453),(660,2940998),(671,56826647010269317434192541028481966086),(673,1139536614974202029),(676,9445602264933595340953),(680,12619041175976385511430),(684,465562772287855141106362429554270306205702),(690,23623073865),(696,186923755470925),(701,1783618989437304898),(706,14094924830806664601638),(707,1022644870539720407015300841476),(708,1022644860357054613089773830148),(709,54710091988563472859602969),(712,1639370194458083372),(717,130307430383788),(718,138554371571884),(726,69827176489030),(728,13503584176538181550126),(733,131407076245678),(734,139654017433774),(742,1914090322020401200),(748,598038),(751,950352440175247492),(754,76169411045732989051043988),(768,12101532543344930529348),(774,1139547611432943809),(780,1819523526945357882),(785,9408969986663605567636),(787,69827176489033),(801,1720444884831576111),(808,1589831148581232688),(811,9445881505702812721327),(812,138553767559237),(818,9297974247152385785886),(821,1139514621720789020),(822,9445881522749001547966),(823,187471095103536),(824,1769950938648330244),(825,1531363521752711221),(826,753684),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,76170960743396705706516616),(831,27985150020),(832,6174449689),(833,572013784303386662),(834,1445714860993806384),(835,4686022494357153447984),(836,178283313818643190094904737796),(837,3350793),(839,3350799),(840,25300688967),(841,22951878729),(843,3252503),(845,3350807),(848,3449113),(850,3514649),(851,3547417),(852,3186971),(854,13134550210374361751588),(855,3350811),(856,3547421),(857,3383583),(859,3547423),(862,3350821),(864,3252519),(865,3285287),(867,3350823),(870,9076816013242425368754),(871,3481897),(873,3547433),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,9150346256868162322580),(880,14942340130748496445506),(881,227057674608713),(883,2531609),(886,3547445),(888,3219773),(891,3350845),(892,130305551278212),(894,3350847),(895,6678423998696555806748),(901,3547457),(902,2150187984958800258232302042628102),(904,2150183033198643116711202311913476),(905,16616891588725547927190913084222046212),(906,3318085),(909,74357461319985226348544134),(913,3449161),(914,135252682432678),(915,3514697),(917,15680227902597896912910),(918,222108194734179),(919,2398346971949840908308),(920,1053969319149797526),(921,229256362475570),(922,9408893419422424940692),(923,237502699683890),(924,1837537925454839866),(925,756685010740740136),(927,3434459056914465999022404522191074362720165908),(929,3514709),(931,463926291855605782),(933,1126004373065261210),(935,3514711),(937,1026900988382969956),(938,900800198816596040),(943,3514721),(944,864771401797632064),(946,138548264091780),(947,1143994578694602878),(948,1035908187637710950),(950,3416421),(951,3481957),(953,7969898751339095335045),(955,1842008533156159492),(956,3481959),(960,32946918338680239438708780),(962,684627416702812184),(967,3481969),(968,810728206269186100),(971,227057339220018),(972,657604719426961424),(973,1148557008905445536),(974,77078356106902126760206496),(975,881506399244266231986032812052),(976,864775251229179968),(979,3449209),(980,544992733879042096),(984,126034354072493372836585513),(985,51177427936563469212387987540404125700),(986,51177427936563469212387987541813526534),(987,99517144965253),(988,1117012568181407864),(989,3137877),(990,9076838540037259051142),(999,16913375373),(1003,1116976830361927800),(1008,9334921795541388165266),(1014,125359158239381),(1018,22817562677),(1019,127008761233574),(1024,14905541226988472623148),(1029,972888033719779409),(1034,127008761233577),(1039,732949363142068955020605325318),(1043,1148557008569901229),(1050,23622967367),(1054,1643872141999194156),(1055,136905171460322),(1056,127005539819679),(1057,9408965514402811355326),(1058,732894054785826105828969881608),(1059,1612358492500041798),(1060,544994935452770340),(1061,1148557009912176828),(1062,631425893227580086235621040293),(1063,1585317651268821061),(1064,8523422693281852891271),(1065,1153061707843117231),(1066,4219216619733235869011128433573952),(1070,9445872513899271258316),(1075,15054128489496186511426),(1081,864796143695265936),(1086,32039965665502439602839556),(1091,1031423831812808851),(1096,89464347894028006462652423),(1100,8412688185645274931336),(1101,1031423831812767891),(1103,1148546559786713238),(1104,7969898756287098986646),(1105,13135149190774271000612),(1107,484579372508127609298420768501293839138852),(1109,1116972980930379896),(1111,1035937877538168884),(1113,1035926878865449012),(1117,74960079298658000182648982),(1141,22952075337),(1142,22952075343),(1143,2892057),(1144,135252682383510),(1145,846776247090651269),(1146,6383316631413488566420),(1147,1607845547359404080),(1148,27716534294),(1149,1053947328648847525),(1150,869294245831483545),(1151,3383639),(1152,2810185),(1153,1139539360733315220),(1154,58337681405923517195878537),(1155,130857387319462),(1156,544759509646406076895413289100),(1157,6235715653377287422097),(1158,1677901844),(1159,1153061709319864540),(1160,1720444884831707167),(1161,3383679),(1162,8707854093673433071668),(1163,13208364209916567396422),(1164,1148557007965921468),(1165,12544812889798481444884),(1166,2810197),(1167,2793542),(1168,1148555359906676895),(1169,141304358969408),(1170,141303955308608),(1171,1153061709319733436),(1172,1148557007965921461),(1173,2892119),(1174,13134550210374361489413),(1175,3137616),(1176,23018897428),(1177,4698177556),(1178,2150190453584401461496005454520324),(1179,141295700869184),(1180,2941271),(1181,140198873915542),(1182,140199679221910),(1183,3416405),(1184,2892117),(1185,2891846),(1186,2892097),(1187,2629712),(1188,360323708478783536),(1189,2398355985748044693524),(1190,22884876368),(1191,1153061709319864508),(1193,572017630178164784),(1194,19948382936384840604368900),(1195,57429843203460139597349006),(1196,9261116804849248575636),(1197,135802303979668),(1198,1121500772766572697),(1199,1053948428160475305),(1200,8006697660043565269044),(1201,210015244574782),(1202,945882303675257345175426809886),(1203,3137905),(1204,2040024),(1205,13134635780416750518308),(1206,3375184),(1207,262470492037476332793191841836),(1208,103366241001619),(1209,12654961887705280823366),(1210,846776247359185044),(1211,9335178538107838931125),(1212,74960817064825511073480744),(1213,135252682383526),(1214,140200484683926),(1215,104464947265671),(1216,106114214781063),(1217,1139516820744937641),(1219,7305671843998910709895),(1220,1144039663100477509),(1221,9445872513898734067869),(1222,77380587561800835915980974),(1223,175934678769712),(1224,194068164886576),(1225,1108012517093875847),(1226,3416373),(1227,77380587633867216986079252),(1228,1535756613347213332),(1229,306273915075067924),(1230,3984965149814424109076),(1231,3837377684774584614932),(1232,1026904286045216792),(1233,62870525954605979326881928),(1234,130857387475110),(1235,130857387475113),(1236,139100368904340),(1237,104465350074518),(1238,140203437580460),(1239,169878909059120),(1240,17114833145),(1241,1153060605445120093),(1242,3514448),(1243,99517144924293),(1245,8120729620),(1246,3383655),(1247,210015244476478),(1248,140199679279254),(1249,2809936),(1250,1040442026653720711),(1251,77076105311356520913567880),(1252,77077544260978710955557000),(1253,107598235332395619655786537),(1254,15237506058024618049606),(1255,869294245496037512),(1256,3383318),(1257,753686),(1258,655382),(1259,1026919679208005684),(1260,1143998428126150782),(1261,9445872482559699689625),(1262,3726535069854014447636),(1263,53198639728292136364343429),(1264,869298093920936096),(1265,2693440830086247030804),(1266,2793769),(1267,1837526928325197890),(1268,7969754636151019479173),(1269,6235751684923421032599),(1270,3449175),(1271,3137558),(1272,3088464),(1273,1441221704109391903),(1274,3837337142482669436936),(1275,468418346611163144),(1276,9408979025203304448222),(1277,6936846558870360396928064763772932),(1278,2150190453584585897409895756611588),(1279,9298212981371668365508),(1280,1135037411916849288),(1281,1139539361270243502),(1282,71637267518359673010102420),(1283,753734),(1284,8634058124478226407589),(1285,1040450824827363480),(1286,5369282582),(1287,140199880548505),(1288,12148048020),(1289,22079373332),(1290,12581147876616525365316),(1291,136904701444248),(1292,136904701050953),(1293,6174670916),(1294,1139536614974398660),(1295,1139539361270186141),(1296,3407952),(1297,572024228254588959),(1298,63475173286816934754680979),(1299,1126026915603955899),(1300,24763924560),(1301,129757741858885),(1302,1531353631047827548),(1303,1040437078246555688),(1304,139100368904339),(1305,22817447965),(1306,89464348029142593159110694),(1307,10920927384338698674214),(1308,139100368904325),(1309,9408893424369824768150),(1310,17181909223),(1311,1026930679088717888),(1312,434205),(1313,140204578291884),(1314,2695465),(1315,2693539922472390148104),(1316,2883601),(1317,186923755470921),(1318,98966515687445),(1319,1787965337157812228),(1320,6174588948),(1321,1153027620096827559),(1322,1261030437330010129),(1323,1026930678283411508),(1324,1144039658134380649),(1325,12617949348),(1326,125357748330601),(1327,8634116660276118233255),(1328,1477220814649892872),(1329,125906229502109),(1331,14610298737421724516418),(1332,633901773306308479369782558880),(1333,7084401004151520624668),(1334,3023201),(1335,486445940535304240),(1336,1477236208484032582),(1337,1157562008733728868),(1338,4698054685),(1339,10920927390936103985190),(1340,62870636590033324993511560),(1341,103366241173637),(1342,99517749108884),(1343,1387137825643986969),(1344,3481929),(1345,328801258456686612),(1346,66497856775238581375606917),(1348,1139536614974136484),(1349,22818627604),(1350,1531349782555295764),(1351,210015244238899),(1352,50579212779540),(1353,18858147860),(1354,22817644612),(1356,869298093987987615),(1357,1855538577183154246),(1358,22817251348),(1359,186933889433620),(1360,210015244730471),(1361,13355417620),(1362,31433842382079911780335624),(1363,2801863),(1364,2883613),(1365,3137893),(1366,1837662169127927874),(1367,1950087779065298969),(1368,11363649242107861958661),(1369,3837377681476855341064),(1370,4685968447861210726448),(1371,761196308224704647),(1372,9371810785588147454110),(1373,1144019871287582878),(1374,1121523316177813670),(1375,128655814025388),(1376,86871620378757),(1377,12617949317),(1378,186923755315220),(1379,2810153),(1380,6174195732),(1381,106115557138606),(1382,1062975421308764229),(1383,12544812900801583775764),(1384,864795044452089920),(1385,463926291855622166),(1386,4058752127206894649366),(1387,1026924081684324520),(1388,9150431836805820104824),(1389,139654017376430),(1390,314470321470415540720478142508),(1391,12654934849062871531528),(1392,89464348038143194538647559),(1393,1855543526596149296),(1394,815244452427899013),(1395,9445786914166779674781),(1396,9076838540031285583911),(1397,972865490711134341),(1398,16711999704),(1399,846776246755106969),(1400,12544939030727940808772),(1401,247610980104290664207699984388),(1402,8120426521),(1403,8121024534),(1404,9445786914167584981137),(1405,75564874335441879278280861),(1406,614083549154545128489636921413),(1407,140200686010534),(1408,1108012517093662791),(1409,66527433555988),(1410,9150400307211321409636),(1411,13134550210374361653293),(1412,9445872482560035258516),(1413,124807187701924),(1414,9408879935013365555335),(1415,1031432078955413652),(1416,9445809432165856174240),(1417,10134429800),(1418,5030552625516973389041000359534712),(1419,76775866397561095762133140),(1420,1031423832416747653),(1421,135255970693295),(1422,1153061709319389359),(1423,135252078354582),(1424,1585377583042166920),(1425,9335183033458511675542),(1426,13208364209916567396390),(1427,127006345175190),(1428,3837251568591855321096),(1429,10066845735),(1430,138553766912105),(1431,135251876954175),(1432,1153027619224289430),(1433,1148546559988039830),(1434,1153060607526084765),(1435,1612345298226061350),(1436,864788446912512165),(1437,140200686035094),(1438,9445881522748195840181),(1439,138548129177641),(1440,6494006103054195196039),(1441,12987413160281431679129),(1442,136901949825159),(1443,1139539361538744494),(1444,9445881522748464644268),(1445,66796988920401885345120297),(1446,106114013454486),(1448,6896281739058151410905390025973766),(1449,633902378211967181993612247199),(1450,125355601207437),(1451,136901949825174),(1452,2097401),(1454,1153027619291521184),(1455,564567155771003225575670390932),(1456,1477237857281671176),(1457,9445872512250003554485),(1458,27984953364),(1459,9445881522749001416894),(1460,77380587534779238151790760),(1461,10921224649951651635236),(1462,1053948428160475281),(1463,1837526928123895874),(1464,139654017433777),(1465,175926223011881),(1466,202317321011248),(1467,1153061709319749791),(1468,9150454357554480742416),(1469,8523571262),(1470,1107991623151902870),(1471,22818234436),(1472,136354743525417),(1473,22817759300),(1474,2883675),(1475,77380587633862830215102636),(1476,1657456061491839024),(1477,1153060607593251003),(1478,7084274891259944075280),(1479,4259861581899101094426462833410176869420023812),(1480,981897982156210240),(1481,7748752016769900852493739931058220),(1482,1144034165945630846),(1483,62871559003799854209179781),(1484,9408979023552426025150),(1485,13208364209916567396425),(1486,4746623650774252489188737853563013),(1487,435807185773826451725500874887),(1488,23623073869),(1489,1148557008368713906),(1490,4462669911486872350414054800638092),(1491,1148557009039663292),(1492,103366241058964),(1493,12617949332),(1494,9408979018054733668509),(1495,4362584081),(1496,1603340298196131876),(1497,1139542110049312935),(1498,3383447),(1500,153934379556869),(1501,1134976378819821592),(1502,106115557138460),(1503,139101174407316),(1505,1387163114612752404),(1506,139101174407332),(1507,210015244263483),(1508,5801467372029653294544076086099986),(1509,1720568580225843279),(1510,108312969494662),(1511,89464348029139843910148101),(1512,92919739654279),(1513,31433842382078812268691464),(1514,210019539738746),(1515,13209454081026391031887),(1516,127005539770518),(1517,14905446628855839596585),(1518,468418346611146760),(1519,63473212927219888730776961222961381420),(1520,9335169515514481582200),(1521,76473266007791356970631325),(1522,210022760964218),(1523,1237113),(1524,1026924081281597608),(1525,13221437460),(1526,237593),(1527,210022760964158),(1528,1148557009912430780),(1529,188023401160726),(1530,515031419242265535929763594376),(1531,2883805),(1532,2302032),(1533,43982142996488),(1534,4624854909797813294788254985568404),(1535,846779546430898324),(1536,8744783630414584029382),(1538,9335178522162772680869),(1539,77078356174458872298643624),(1540,572017630178050079),(1541,139654017458350),(1542,1148544911861473446),(1543,16711753881),(1544,515040184581669561794747834510),(1545,7674638256168252850309),(1546,1107989973884592297),(1547,2793593),(1549,1148554810150936802),(1550,122608969900183),(1551,14631461015),(1552,1657381842846081063),(1553,51177164272668075623400114352306708486),(1554,846776247694631065),(1555,633902378359595182179011248302),(1556,7969898751338826858641),(1557,628947895979266971046371377302),(1558,633901772789619492524257509520),(1559,235304012070974),(1560,1914090321751965744),(1561,6678478043542895001628),(1562,7121294492298536878108),(1563,1072182108522799292965508685844),(1564,1026913082138239016),(1565,23690420328),(1566,9408979023553499766974),(1567,27984830493),(1568,1946337300),(1569,10133676052),(1570,237588),(1571,2793494),(1572,23690272841),(1573,1657384043479957521),(1574,6678527591384127406120),(1575,2801815),(1576,1720444883556638751),(1577,8121024541),(1578,972865490711117959),(1579,905332389907071057),(1580,36573991008492343938850841),(1581,8412530547011919970436),(1582,869294245160321064),(1583,62870636653085369849487496),(1584,1022576859755611980921733365804),(1585,7121298993149721706653),(1586,188574767890494),(1587,69825901174846),(1588,1121494175495479449),(1589,56631627579465),(1590,129757876101284),(1591,5903665252851260727429),(1592,129757876101316),(1593,6678478045741919027240),(1594,1121523316177813639),(1595,1860043277731438630),(1596,252563344724350999821138575364),(1597,74355948470780806523027496),(1598,136905171460325),(1599,846783026726185151528656117764),(1600,1724939137671037008),(1601,1148557009912316094),(1602,3837386693623442341908),(1603,463926291855605780),(1604,70729281746455554384191633),(1605,69827176489040),(1606,1603340847884836900),(1607,8120721461),(1608,484579704875981214396874133141171615416356),(1609,210015244632155),(1610,136904701681775),(1611,11806470185666434523184),(1612,573469),(1613,1787985130246430726),(1614,3375133),(1615,306277763567206420),(1616,22951485465),(1617,1148544913740783817),(1618,991302),(1619,810740302977540228),(1620,1031427680908943508),(1621,8707894651362471149736),(1622,1148557007965921437),(1623,9408979016955222040750),(1624,9445872513898734256301),(1625,1720444882080219185),(1626,69823686516798),(1627,7969862720892540469396),(1628,71335072983961363658637444),(1629,792726454291079303),(1630,13208620918393862373446),(1632,122610379243678),(1633,127008962543780),(1634,1139536614974169261),(1635,13577299091389214629929),(1636,69826370994238),(1637,129757741613093),(1640,127004935749768),(1641,972888031169290375),(1642,1148515772655722646),(1643,572013781887467568),(1644,1441256888481579056),(1645,125906229469332),(1646,1040457421158686853),(1648,905316444975431813),(1649,1031427681311695017),(1650,127006345150630),(1651,136904701452441),(1652,74959193782878819228614776),(1653,96768365895815),(1654,887308094182588581),(1656,886453928013460644046087454726),(1657,127008962560169),(1658,628942455813101224312129699972),(1659,981897982155882520),(1660,77380587633866128682901678),(1661,860283747437953188),(1662,23622918161),(1663,815249400700018821),(1664,9150305720623023947921),(1665,12027736547755672788998),(1666,1837526927318466580),(1667,14831239188),(1668,9150292209824074612856),(1669,262470492037476332792856092678),(1670,571992890830921759),(1671,5132034008152693178367945173344406),(1672,9335183033457907671190),(1673,7969754634501483577489),(1674,269902968824936224560307822598),(1675,4685968447860740964400),(1676,1657385142991790128),(1677,745492),(1678,614083547715527965501539106936),(1679,262470492037476332790507159556),(1680,14130683397553529765954),(1681,9335047910074916995096),(1682,1477237857684365380),(1683,9408978994412616089624),(1684,9224434989731129565208),(1685,9445872506201078988956),(1686,11363649242107862130708),(1687,571989053166296435671879008280),(1688,96768366002309),(1690,8744747577974843482260),(1691,30226798274494133749325845),(1692,2080579604),(1693,9187532495485310148758),(1694,77078245480485830585467052),(1695,2150158270770895451292580360273924),(1699,130857387729065),(1701,89464348029142593159110664),(1703,972865490711109768),(1705,544992735690924057),(1706,5903665252851260653701),(1708,9408979019154983493822),(1710,97314899763262),(1712,1950072384023330824),(1713,9076834016644946051240),(1715,89464347812967061796225029),(1716,1107989973884518423),(1719,1387207095547764772),(1720,135802303979684),(1721,3300654586388159899674493626128887334977028100),(1722,8707894634869595381927),(1723,2251609940426824538008949281472556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130426183eb10f9 0x231e432885b114b 0x39c0798c351755 0x17ec4318407118e) (w 0x474414838f11e2 0x216457b84c5022a 0x23fc3d2893f03aa 0x7562c586050f46)) (q (w 0x162e3b0807910a9 0x1e5c0f7824b05c9 0x1afc35d84d7103e 0x116c03683ff18fe) (w 0x1ddc57986710cf2 0x13141e9811f0232 0x1902172c46311fe 0x2ee457948558c26))) (q (q (w 0xb92463c3d30802 0x47c08c800904a6 0x94e47f84c507a6 0x131417988c71772) (w 0x118c08f811911fe 0x1b4c35384c10986 0x1e8c3d2893f0f5e 0x1412172caf70c0a)) (q (w 0x12f422ecaf308ba 0x8dc1248212918f 0x7be40f826703de 0xbcc17280f50b0d) (w 0x4643d6875f03aa 0x13141e98af7023e 0x99e30287a311fe 0x2bca172cd030a11)))) (q (q (q (w 0x47c08c82530802 0x118c47f84c507a6 0x161e30c879684a7 0x19e435f86bb03dd) (w 0x2efc46548d18ce2 0x7c20f8af291b7 0x47c471c14311bf 0x75457b84c50232)) (q (w 0x23fc3d786a710b6 0x130426184630f46 0x99c30287a5127e 0x254600f814283ab) (w 0x47c4c2ca4f0af5 0x1e8c47f886510b6 0x3d430287ad0ebe 0x132413381d501d6))) (q (q (w 0x75630287a311fe 0xb92133c9fd14ed 0x94c4fd871d07c6 0x1d7c3d786d30eee) (w 0x13141e9811f0f5a 0x2bdc43d87a311fe 0x130427784eb0986 0x2ee430287a5127e)) (q (w 0x94e30287af0d4e 0x21ec3bb88350891 0x13141e9825301ea 0x1e8c47f87ad0ebe) (w 0x2a52172caf70c0a 0x24fc5c282e507ce 0x18143d6875f0f4a 0x101c4f388c685cb))))) (q (q (q (q (w 0x1aec17281ef0802 0x1ddc33886790d7e 0x21ec12980f50272 0x1e9449f87af0da6) (w 0x47c08c87ad0ebe 0x23fc26283d315ee 0x219a129c6050f46 0xfac62c87770afa)) (q (w 0xf4c57b87ad0ebe 0x130c3d188ff098a 0x1e9449f80f70982 0x130c27788e30c0a) (w 0xf4c12980f70982 0x2bdc2628119023e 0x1e9449f87af0d4e 0x75430287a311fe))) (q (q (w 0xd0c0f3830284a7 0x191c26b826083cf 0x98633c88010c8a 0x1eb43af83eb1309) (w 0x24fc3d188ff0986 0x47c08c86050f4a 0x219442b80f715ee 0x238c12981d510b6)) (q (w 0x2bdc2628119023e 0x3dc26084c308c6 0x23fc129885710b6 0x1e943d186a7127e) (w 0x7560ea86050f5e 0x34c33c82c50649 0xeb2129c50f0f2e 0x93c124828f069a)))) (q (q (q (w 0x1c416182330426 0x1b1c3458519103e 0x1c6438e87970de2 0x94c63c840b01a6) (w 0x2cca038c04b079e 0xd745af425380ae 0x1b040f742c38216 0xb9636a8a670d72)) (q (w 0x7ba192c10b1351 0x144422d86b90d8e 0x1e5c26b82e483df 0x7be46880d303de) (w 0x1bfc08582e70e69 0xb9602b886f112e 0x116e1f283ff1a3d 0x982288c2c516e9))) (q (q (w 0x19a44c542618cf6 0x201427887e909d2 0x2f6c29e84588a33 0x190424186e10e1a) (w 0x18f45e385190c26 0x1fcc27583cf0bfa 0xb1440585d08d73 0x201c30d8d290b1a)) (q (w 0x1fcc3fc836b0d72 0x1fc426a88050fd2 0x1ebc36981d50bfa 0x1eac3c78913137a) (w 0x23fc262804b07fa 0x13c457b86050f46 0x225419288108d73 0xac441a896e8d77)))))) (q (q (q (q (q (w 0x8344b742b1978e 0xaec15846d5880e 0x1b5458387a88563 0x1b4c1e7850f08b2) (w 0x26f43d2876d0f5e 0xaee27586050f46 0xaec378c8350e19 0x244c35d8bc70562)) (q (w 0x131402587ad0ebe 0x2bdc30287a311fe 0x1cd61e784f109d6 0x331a405c5eb0641) (w 0x1c34463c47d0906 0x21bc5e382b10576 0x1d7c48983cf0e6a 0x118c3d5878f0f5a))) (q (q (w 0x1e8c47f84c50096 0xf8c2758af70c0a 0x1cd619288248577 0x1c430c8329192d) (w 0xb1446383cf0dc2 0x1e5a471c6bb00e3 0x1c2c47149b98652 0x1eac3c787af0da6)) (q (w 0x1e8c47f84c508c6 0x13c42758af70c0a 0x238e15d83e307d6 0xaec471807110dd) (w 0x7541f583e30d72 0x1e3c3d786d30e16 0x131423183df0f56 0x2bdc30287a311fe)))) (q (q (q (w 0x492038c4f109d6 0x279c388869b0002 0x184c32084830577 0x12c23183cf0a32) (w 0x7ba35cc63d09d6 0x23ac1f283ff083e 0x7be025846311fe 0xf3c15889f30d71)) (q (w 0x1fcc2fe84eb08c6 0x1c3402f884491c7 0x172c24e847d0872 0x34a42c682c50ba2) (w 0x1fe447188070c36 0x20143f487f306d6 0x1c2c2fe87f109aa 0x1e3c3d6875f1226))) (q (q (w 0xff423183df0f56 0x7bc27884eb0096 0x1ebc36988ff098a 0xf3c57b86050f46) (w 0x118c1e782ba8873 0x27cc41a82bb89d6 0x1eb43af870b0562 0x118c27581ef0096)) (q (w 0x1e8c48988ff098a 0x2bdc30287af0da6 0x1aec43742b1879e 0xac621c84f10562) (w 0x8e2172c11505c9 0x7c0128845858a 0x13ac23183cf0e22 0xac417288c711c7))))) (q (q (q (q (w 0xf3c03881ef0872 0x1e3c3d786d303aa 0x1e8c47f84c50f56 0x1c62788af70c0a) (w 0x229a158c4830e19 0x16bc56e845903be 0xe0a0efc50f0a7a 0x77c5928647041a)) (q (w 0x34c09087970c2e 0x1c3437e867b0a1e 0x12c48989bd13ce 0x23fc262883509d6) (w 0x1b4c0ea83cf0752 0x1d7c3d2876d0f5e 0x2bdc30287a30f5a 0x2014693880683bf))) (q (q (w 0x72416142e58fe2 0x10e61c8831a8587 0xb0c41189291049 0x220c656880e88b3) (w 0xb9422c85af9102 0x145c1f583e303be 0x13c423184e903aa 0x20d438841df80e2)) (q (w 0x1c32463c3cf098a 0xdcc32384830a7a 0x9411a820b062e 0xf3c08a88c7003e) (w 0x23fc48984c50096 0x1bfc17388fc8a7b 0x13c457b81150752 0x7bc29e82e50b5e)))) (q (q (q (w 0x7541e7807103be 0x1d7c3d786d315ee 0x1e8c47f84c50f5a 0x13ac23184e90c0a) (w 0xc9440e407189e2 0x1c43ff887b11ba 0x24fc26084c309e2 0x1c60ea86050f4a)) (q (w 0x77e2c28b2b12c5 0x279a0f7c6bb0fe5 0x1164172453d8cf6 0x15c591445983de) (w 0x1aee113854e8b5f 0x176c3098bd50635 0x15c55f831a918f 0x6c010823894cb))) (q (q (w 0x2a5617389c0950f 0x2a5e2c185810f2d 0x2eaa55fc735100d 0x120c2e44b23977a) (w 0xacc36b4b2b88fa 0x7741a183028567 0x8e41d58a8e969f 0x7c01283010606)) (q (w 0x130c5a7846304c2 0x774134830284c3 0xdfe30b837e84d3 0x2d6e134828d0dad) (w 0x191424186150891 0x2c1c46f4bb78c8e 0xc0418182390bae 0x2edc1c086d703ba))))))) (q (q (q (q (q (q (w 0x1c425adc37f16b6 0x100420385a11926 0x34dc30a87969783 0x3c41f183e108b6) (w 0x17162e2823897ab 0x234601183e311a1 0x1ebc37686d316b5 0x130c23189130eda)) (q (w 0x293c3d2893f0982 0x23fc262804b0cf6 0x255457b86050f46 0x23fc262804b079e) (w 0x2d6e57b86050f46 0x78c1f5830105c6 0x24fc26187af0dda 0xd2a601c6050f4a))) (q (q (w 0x1bbc40f86d509da 0x9a436b86770d82 0x8d411c82e1050e 0x78400f83010606) (w 0x12c3d786ed0da6 0x2bdc3d188ff098a 0x24fc26084c308c6 0x21ba377c6050f4a)) (q (w 0x2efc3f841ef83de 0x1b0c476881e9833 0x1a5634a86990db2 0x1b5c36a86c1103d) (w 0xdfc15f8699846a 0xa342778695024a 0x8454384bd1706 0x2aa415a801b0046)))) (q (q (q (w 0x24fc3d786d3079e 0x11843d6875f0f4a 0x23fc262804b1226 0x2bdc06785ff0f46) (w 0x1c4215fc1d500e2 0x191234ac8ed11d6 0x191a361c6170646 0xd2c11b88010526)) (q (w 0x25bc37b841f051a 0x11844f3870d0dc2 0xa4e36184ef09d6 0x120c1ff84570e25) (w 0xbfc34a86c30526 0x7840ee8b5b05c6 0x1ebc37686d3079e 0x2bdc47f84c50096))) (q (q (w 0x13bc27584c31466 0x1e9449f84c11806 0x17fc3d1891308c2 0x9843778b5a8527) (w 0x1304149830105c6 0x1ebc37686d3079e 0x244c23087a5127e 0x1e8c47f84c50096)) (q (w 0x219a130caf70bfe 0xc283829388c2 0x1eb43af83cf04c2 0x23fc262804b1226) (w 0xafc57b85ff0f46 0x2c8c440426183aa 0x1004370872c857f 0x1b842c3445787fe))))) (q (q (q (q (w 0xc822c3c3ff08ae 0x15c5a446c38bf2 0x1c4e02b89ac8ddf 0xaca233c4670b21) (w 0xd046b942b3857a 0x1a2411a42bd8686 0x293c36b82b3050e 0x1a2440f49ad879e)) (q (w 0xdd41bc86d6903f 0x2c8e389831686eb 0x2346200841f11a1 0x14ec3cb82f70f51) (w 0xa440d042f78466 0xa240d04291851e 0x1b4c14882330516 0x26b411942898d6e))) (q (q (w 0x84a145c3cf13fa 0xffc20084490d8e 0x130c2318af28a77 0x32bc40247a98982) (w 0x106c2844b4980ae 0x2e0e47f84c516b7 0x130c001851113cd 0x24fc1e78b83097a)) (q (w 0x1e3c3d6875f0f4a 0xffc57b804b0f56 0x18143d188ff098a 0xb8c12785869707) (w 0x93e1f0845b0a76 0x233c16f85f70871 0x10e64708a97111e 0x12c08a83cf049e)))) (q (q (q (w 0x93c2758502849f 0x1b4c20f841b046e 0x13143d6875f0f5e 0x1e8c47f88eb15ee) (w 0x237211bcb830c0a 0x238440e888f195a 0x13a400189e7049f 0x2e0c11b84bd0986)) (q (w 0x1e9449f8a33079e 0x13141ff8af70096 0x8de30287a311fe 0xbfa20fc84f0979) (w 0x116c17185871372 0x279c00184c308ae 0x115e1ff84eb09de 0x8dc1628439083e))) (q (q (w 0x1ebc3768115079e 0x1e9449f87ad0ebe 0x23ac57b84c50096 0x8de30287a311fe) (w 0x1ebc369883511c5 0x23fc26287ad0ebe 0x1e3c28886050f46 0x107e11b86050f56)) (q (w 0x10e657988df1acd 0x2a5c3cb86950e59 0x77437b834b0652 0xbfc18087170e2a) (w 0x23fc00082e307da 0x223c1c886c28003 0x82c143869911c2 0xc0411a82df05c2)))))) (q (q (q (q (q (w 0x237c21c81e104d2 0x12ec20f800115e6 0x1bb43698115079e 0x1e9449f8a330f5e) (w 0x1e8c47f84c50096 0x13ac11b8af70c0a 0x1d7c2bd400189de 0x33c07f8a4f0f5a)) (q (w 0x23fc262804b079e 0x9a657b86050f46 0x2a5c63c82f905ed 0xf3c1348583088e) (w 0x131402587af0da6 0x33c30287a311fe 0x2612134c0ff15ee 0x12c1e780cf01fe))) (q (q (w 0xb1413442f7898a 0x24fc00084c3046e 0x84a134c6050f4a 0xbe40b182330512) (w 0x682144c6d305c2 0x1e5c39c832f065a 0x1aac4aa86b70512 0x33c33886bf149e)) (q (w 0x23b4242872d079e 0x131402580cf0cf2 0x207a144c3cf11fe 0x293c17082f90566) (w 0xace1e786710d7e 0x1ce412584670b91 0x1cb43c182b30f2e 0xa241e780cf0cf2)))) (q (q (q (w 0x279c476847d0906 0x3fc0018269049e 0x13a427580010986 0x1e3c3d786d3079e) (w 0x1e9449f8a330f56 0x1e8c47f84c50096 0x611b8af70c0a 0x12f406780ff08b9)) (q (w 0x1d7c1e780010982 0x12c3d2893f0f5a 0x18143d188ff098a 0x754130823715ee) (w 0x8436988448003 0x180c15a87af0036 0x403884f103aa 0x92e4948abe846f))) (q (q (w 0x220c43b88271645 0x82c0f782bf0496 0x6c01086d3046a 0x2bdc15a87af022a) (w 0x1c407381d50c0a 0x13c427482370002 0x234422e423784c2 0x12c01180cf079e)) (q (w 0x23fc3af84bd098a 0x1e8c3d686d3127e 0x181457b87af0f4a 0x8dc000807103aa) (w 0x8de37f880e8003 0x1c7451a8d031841 0x19e414586db135a 0x9bc17182e10cf6))))) (q (q (q (q (w 0xc0418183eb07c6 0x2ec41e784c30f3e 0xb1c40f424b83c6 0x11f424183ff0b9e) (w 0xc25d89e71396 0x3c41e786710d7e 0x2bdc025824b01fe 0x1e3c3d188ff098a)) (q (w 0x1b4c376893f0f56 0x1e943b68bb10f5e 0x2122127c1e30c0a 0x12bc68186890b8a) (w 0x78c1278a4b0a06 0x3c407f87ad0ebe 0x1e3c12580030e3a 0x1e9449f876d0f56))) (q (q (w 0x43d786d30dda 0x131402581d5079e 0x2bdc30287a311fe 0xafc5d688828497) (w 0xb1411b81ef08b2 0xad41d785270b1a 0x9840ea84e909e2 0x1c407380010a2e)) (q (w 0x1b4c57b81150496 0x18143d2876d0f5e 0xfac62982b483df 0x40ea81ef097a) (w 0x1e9449f824b00e2 0x100c22d40018c0a 0x48c001407187c2 0xf8403884490996)))) (q (q (q (w 0x11444841ef81e2 0x1240208234846f 0x174211ac2370996 0xcfc66c423788ca) (w 0x93e0188ca68497 0x8de5b782370891 0x9862fc83911731 0x20b2134c2f50f2d)) (q (w 0xd24181428996ee 0xb8414542b383ba 0x100c03184288517 0xafe0978764856b) (w 0x29f459982f98252 0x232c47482e71632 0xca602b8881100a 0x80a196c5e30a55))) (q (q (w 0x15c1c543498b2a 0x98e02b82628717 0x21321c9c0570725 0x15c39843af80ae) (w 0x10e602b867c883f 0xd52223c057143d 0x15c4ff435580ae 0xd4602b835088b3)) (q (w 0x240a22dc0570f39 0x15c573445d80ae 0x144602b88fa890b 0x280a293c057168d) (w 0x15c5a9453b80ae 0x171602b8b168b0f 0x227a338c0571679 0x15c007467d80ae)))))))) (q (q (q (q (q (q (q (w 0x1a5602b8a68801f 0x263234cc05715f1 0x15c5b646bf80ae 0x4e02b80128d87) (w 0x2e7200ac0570029 0x15c60346ff80ae 0x1c5e02b879a8e2b 0x33e2396c0571911)) (q (w 0x15c4af473180ae 0x1e0e02b8be28e73 0x34ea3cdc0571411 0x15c687479d80ae) (w 0x211602b8d3c903f 0x28ea426c05714bd 0x15c688484f80ae 0xf3c067895480af))) (q (q (w 0x227e565830e9123 0x1e42468c2af0785 0x4cc18b48e3801e 0xf3c091810091f7) (w 0x257e16285d09207 0x1d82422cb1b1089 0x34d42cd4985820a 0x26360cc863908ee)) (q (w 0x1d924d6c61b06d6 0x8ac00049b9802a 0x40ea87ee8003 0x227e0fb889e93ff) (w 0x2e340e281bf0f95 0x28262048a4e9407 0x287e40280f71101 0x238e00a801311c5)))) (q (q (q (w 0xf1c1e682d10715 0x24f42f386549477 0x19562fc812d0746 0xe4c52fc7390785) (w 0xebc174873894d3 0xebe1af830f0612 0x2a5e00780150e75 0xe2c573c7390795)) (q (w 0x197c51d836306a6 0x52c4e7859a95f3 0xebc5d38a3b08e6 0x52e32f835f1252) (w 0x209c39c838b0789 0x197c1af814b069e 0xf1c1c387388297 0x1ce45ae43af879a))) (q (q (w 0x2c5e1d783530a4e 0x1482591c1fb0485 0x6944f54b338a1e 0x98c176833d0632) (w 0x20aa4f5c5f9109e 0x132a59ec7eb01ee 0x1ddc0a0867b008a 0x7e45874b4781d6)) (q (w 0x2d4e04687d8961f 0x26e25aec0910875 0x1b6a4dcc00f0026 0x16ea5b6c3410686) (w 0x164c67b4b83843a 0x132e20184ca971b 0x90a5ccc50f0a45 0x17e44224217842e))))) (q (q (q (q (w 0x3f43f848458c36 0x1fea5ceca4d0fd2 0x166a5d3c87701ee 0x66431c809d013e) (w 0x12c4206843a975b 0x6ec0e087ca97c7 0x20240e387cc9807 0x17ac2a74c039806)) (q (w 0x12741578b88980f 0x87421d8d31134a 0x2d1e07a8b469713 0x2eac53e88450a75) (w 0x86c18c484585ce 0x7e42cd8713089a 0x28e452d863903e2 0x17e4173836b1462))) (q (q (w 0x7e46614c358c36 0x32263898c1498b3 0x17e4173836714d6 0xd9c644835494d7) (w 0xd544ba43679756 0x27024bac3a10e26 0xb3406049c18436 0x6440cc81ab088e)) (q (w 0x33cc45741ab8136 0x4bc4bf4c8987fa 0x325e679888c92ff 0x296a265c1230995) (w 0x7c45324ca783f2 0x98a4adc30f12b6 0x235a656c39f0732 0x59c52f4caf99e6)))) (q (q (q (w 0x285650a84c294bf 0x141a172c2e50fe5 0x30d43f44c3b9876 0x1ddc4a884c2997f) (w 0x32fc4024b47968e 0x219a65fc9ff0fe2 0xf4c65f8867968e 0x24fc47f875f098a)) (q (w 0x1e943d187ad0d4e 0x13c42ff8af70f5e 0x318a65fcc3b09d2 0xb444f54c6385a2) (w 0x27ae1c883c50596 0x50c284805f0475 0x333607f88908477 0xf7c20d84370ff1))) (q (q (w 0x11f44f380031376 0x17f426a8509093a 0x333e26283fd191e 0x30ea66cc3e308ad) (w 0x12c3d6875f199e 0x181c3d188ff098a 0x354a667ccbf15ee 0x1d7c2628ccf10ce)) (q (w 0x1eb4353893f11fe 0x323c3d787a50f46 0x181e65f860715ee 0x126e27e85b90935) (w 0x2d9c33684970a01 0x213e389884e90cf 0x1c5a65fc4f31721 0x2164435880d0392)))))) (q (q (q (q (q (w 0x213c0e48c62999f 0x1f2a66fc8230722 0x7240e68509095e 0x4543af8cdf15f2) (w 0x333c2ff8af70f5a 0x12bc3ea4cdf8002 0x8fa677c1c70a12 0x86c31c827d04ee)) (q (w 0x54c08481030ec2 0x40c0ab4cf986da 0x24c3b084d11a1f 0x33bc67c808700f6) (w 0x1eb408a875f109e 0x186c2fe85ff15ee 0x333c66f88951022 0x461d84e909e2))) (q (q (w 0x33645a84ccf8c0e 0x2e4222bc45707fe 0x23b266fc4fb09fa 0x25d44784cf991fe) (w 0x208c44085f90216 0xc9442b497590d6 0x12bc3e94d11901a 0x21da693c1c70a12)) (q (w 0x15ec527859507d6 0x24ec41581210c72 0x40c26187910436 0x349c36f80e70212) (w 0x17f461a884f06da 0x12c08a8137079e 0x296a61ac61b098a 0x94c1b48d2783e2)))) (q (q (q (w 0x25d46888c35101e 0x34d431c4975822a 0x24fc0008974986b 0x23fc3d6875f0f4a) (w 0x13a457b85ff0f46 0x25d63038c3b09e2 0x179c10e84fd184d 0xe8c49e893b0caa)) (q (w 0x126c00946558bf2 0x27c04d873b04c6 0x59c0b28169013a 0x4a24dc1930332) (w 0x60c27e80c30966 0x2b44ab81b709f6 0x126c08481030e76 0x33342618c23067e))) (q (q (w 0xf3c0cd83a30376 0x23c2748115026e 0xa442d28540815b 0xb841a1896f02c6) (w 0x941808bc30606 0x1c3435780030986 0x15ec23e8b6f149e 0x2b441485090242)) (q (w 0x1adc1e78a490fa2 0x1e9449f87af0dda 0xff43d6875f137a 0x1e8c47f84c50096) (w 0x13bc2758af70bfe 0x4dc61d84f1101a 0x24fc22b800110be 0x12c3d786ed0f4a))))) (q (q (q (q (w 0x1e8c47f84c515ee 0x333c61d89750bfe 0x2b63038137079e 0x13140c1c3fd1641) (w 0xa4649f84c307be 0x32c0cc82cd088d 0xa4224dc4b3013e 0x344c3ec42918126)) (q (w 0x17f417b829109a2 0x1e9449f8457022a 0x2bdc02587af0dda 0x25d43d188ff098a) (w 0x181c09b83cf1876 0x1eb43af8a49015a 0x9e431d42918bfe 0x130c1ef8b2092af))) (q (q (w 0xff43d6875f05ee 0x13c414888170126 0x1bb43d2893f08ae 0x131457b804b0f5e) (w 0x25d42ff87a311fe 0x181c09b83cf1876 0x43c3c240ad815a 0x1e62148c7e9020e)) (q (w 0x23404387db110e 0x292c418445780f6 0x86c3b24607905e 0x221e01287a88f33) (w 0x25d62ca836d0c71 0x2f62590c04f047d 0x4c54b4bc385de 0x2e960818ba4952f)))) (q (q (q (w 0x10f2613c38704c5 0xfac68f4905920a 0x25fc1de8cea999f 0x149a699c7671a27) (w 0x279a598c3af1662 0x27ea5a3c507168e 0x26a44124d37803e 0x207a69dc0e701e6)) (q (w 0x76c0f888490b1a 0xdac6538307119a 0x21261738bd911ae 0x13b469bcd370285) (w 0x13a42318849104a 0x23a469d84c30982 0x220c1738bd911ae 0x2b4458800110da))) (q (q (w 0x1a9c57b811f022a 0x23fc3d2893f0f5e 0x2302276c6050f46 0x17f426a8cd90476) (w 0x23fc26283fd1162 0x201c07b84c307be 0x100465789888477 0x354a424c3fd0832)) (q (w 0x24fc3af84ed0476 0x1eb408f86a70dda 0x2bdc3d787a50f46 0x8ee05688070c0a) (w 0x23a2276c2e717b1 0x8ec61d84f10e6a 0x4dc17b4caf815a 0x1eb43af8af70476))))))) (q (q (q (q (q (q (w 0x220c30287a311fe 0x60a17bc0ad195e 0x24fc46084c307be 0x2f642f588148307) (w 0x1d7c0c187a4995f 0x8ec04982f70f5a 0x1e8c47f84c51182 0x2b4000886d0c0a)) (q (w 0x131417b84c31092 0x1e943d1893f11fe 0x4056886d0c0a 0x462e8856815b) (w 0x1f4626418381ce 0x7240a988fd0112 0x2bdc40681150216 0x24fc26089ff09e2))) (q (q (w 0x60c00086050f4a 0x20320c1c00110ae 0x4540ab81c91552 0x27fc2fe84d115ee) (w 0x430287ad0ebe 0x30ca17bc0e70477 0x27fc000823b09e2 0x24fc0c182f70982)) (q (w 0x216442b86050f4a 0x306440241838002 0x11f4224423b8fe6 0x14245c284150eee) (w 0x8ec17bc3d301ea 0x1eb43af8af701ce 0x17fc3d188ff098a 0x27ec5df86649833)))) (q (q (q (w 0x2ef465488db07d6 0x22544d488109867 0x8ec08e8c33189b 0x76c4514c33822a) (w 0x2f144c1881f0a1e 0x20143f487fd0ff6 0x228e5de8ca709da 0x14fe332853f1195)) (q (w 0x18e42cd846b1801 0x228c08e853f1306 0x2ef41738ca7118e 0x1db457b8115015a) (w 0x1e8c48988ff0f4a 0x1fc3b0453f8bfe 0x204451c8107087a 0x14fe1ef853f112a))) (q (q (w 0x41c41789810ea9 0x205c45f811d1472 0x30cc29f87f91112 0xff41e985fd09aa) (w 0x1e8c47f84c50096 0x13a4261846315ee 0x306426084f109d6 0x60c2ff87a5127e)) (q (w 0x31fc45187f28a7f 0x45429f869307ca 0x13141e9876d15ee 0x130c23187a311fe) (w 0x130427884eb09d2 0x17fc3d2893f1832 0x241443a453f8306 0x1c41c781bf169a))))) (q (q (q (q (w 0x47408c83651056 0x21bc3f88881101e 0x17f426a81830a7e 0xff41e98af7022a) (w 0xf7c3d188ff098a 0x130427884eb0986 0x17fc3d2893f1832 0x199640a87688a7f)) (q (w 0x29a2451c21d19c9 0x17ac18c490582ce 0xb44482819294d3 0x86c47d4c018786) (w 0x3066105858491f7 0x91a619c33d04c5 0x31760fc834f0e72 0xe4a66cc61f04c5))) (q (q (w 0x15262a483cd05a2 0x1eb43e5875f1491 0x73461d85ff09e2 0xe3461347cb8392) (w 0x34f64c1897f184f 0x5a3e5c7cb0a7d 0x208c082810d1a7a 0x13c408a88bb0dbe)) (q (w 0x1f2c2fe8c3b15ee 0x19aa3e5c1830a7e 0x204245dcbab18a6 0x225445d810b18a6) (w 0x203a3e5c7cb0a7e 0x22ee43781c918a6 0x22ec2fe8b130dbd 0x22ee0c1853f0f96)))) (q (q (q (w 0xdcc589c96310f1 0x13141fe897f195e 0x40c47f89130f22 0x203c3d181150212) (w 0x14fc62985ff15ee 0x1f2c45d80ad0306 0x14fe1f28d3e8307 0x1d7c5548d1110d5)) (q (w 0x17fc4ff80010f5a 0x19961ee86648f97 0x22ee46589a91031 0x314e3fe8cf30ff5) (w 0x12ac488896b08ad 0x6c0108bdd024a 0x40425d869b02b2 0x2aa461d89e709a2))) (q (q (w 0x1e943b685fd019e 0x4543d6875f1226 0x2bdc262804b07a6 0x1a4c20c87cb026e) (w 0x60c2ff87a311fe 0x2d6c2614021815a 0x1e9449f80210203 0x23fc26287ad0ebe)) (q (w 0x402010c5ff0f46 0x1e9449f802101ce 0x23fc26287ad0ebe 0x492010c5ff0f46) (w 0x1a5c386810198a2 0x13ac284857b08fa 0x1d7c0678c3b09de 0x12c1e989130f5a)))))) (q (q (q (q (q (w 0x17fc3d188ff098a 0x4dc056818315ee 0x84459244578042 0x1ccc4b1837b0c7e) (w 0x49415d80d30a1e 0x1a5c360870d18a2 0x13ac284857b08fa 0x115c58184c308c6)) (q (w 0x26f43d2893f0002 0xf4c48987ad0ebe 0x1e8c47f84c50096 0x2b40c18af70bfe) (w 0x1ff2010c021026e 0x4542008b4709da 0x1e9449f87ad0ebe 0xf4c57b87af0d4e))) (q (q (w 0x1e8c47f8693098a 0x34e01087cb0bfe 0x1db449f850f0655 0x1fa44d48804824b) (w 0x130c0738aa905ee 0x1eb43af87a5127e 0x1e8c47f84c515ee 0x141a22bc0210bfe)) (q (w 0x1eb43af857b8976 0x255231fc4570bfe 0x50c35c45898b12 0xea42fe801f07d6) (w 0xb9c46385188d2f 0x45448983a90c7a 0x17f42ff87a315ee 0x46434b85888a33)))) (q (q (q (w 0x18fc581851915ea 0x1a9c01080d308ae 0x1eb43af89130f5e 0x23fc262804b07a6) (w 0x60c57b85ff0f46 0x2b6c0bc4021815a 0x402069c5fb19e6 0x21e447689e70d36)) (q (w 0x215c4388137195e 0xff408a89130002 0x1e8c47f84c50096 0x12f457b84c3019e) (w 0x2b42ff87a5127e 0x1fc2080c0210306 0x24fc261810105ee 0x843d6875f0f4a))) (q (q (w 0x17fc3d188ff098a 0x322452b410195ee 0x1eb43af8b4282f3 0x13140bc83df07fa) (w 0x215c2ff87a311fe 0x40608080210002 0x1fc42628835168d 0x1ebc3538af70202)) (q (w 0x1e8c47f87a5127e 0x21c42ff87ad0ebe 0x27410440218042 0x32b40da82628203) (w 0x6d61a88a5e8307 0xeb222bc37312fd 0x16a42e545198c86 0x32b42238c348b13))))) (q (q (q (q (w 0x178c2f58321073e 0x190e22381988c7f 0x1a5e2008adf0989 0x3fc025867b0525) (w 0x1d7c26184c501e2 0x1eb449f88ff1226 0x323c57b87a50f46 0xa4e01080ad0bfe)) (q (w 0x27c234dcc97159d 0x1e8c47f84c50836 0x191a20dc2930bfe 0x308a35cc80115ba) (w 0x1b8435c8343008e 0x12c203846307a2 0xf445e384eb0de2 0x12c09b804788c6))) (q (q (w 0x33ac1cc85108d73 0x1da23e5c97f17a2 0x424081864708ae 0x72438686df0906) (w 0x32bc446881b09d6 0x1ae40ef8a3307fa 0x1d7c262804b0836 0x24fc47f89bd1226)) (q (w 0x1e8c3d681150dda 0x17fc57b87af0f4a 0xf4401080ad0bfa 0x314a20dc29308c6) (w 0xff420084eb18fe 0xf941f184c50d26 0x1bc222bc46307a2 0x118c1e884eb03be)))) (q (q (q (w 0x1eb43af8913137a 0x1324262804b022a 0x18143d188ff08ae 0x106e05682930836) (w 0x115e10886c114cd 0x842023c04b008d 0x67426d4211851e 0x2f5429f8bb70baa)) (q (w 0x3c425e83e10d26 0x131402580031226 0x340a0cec4c111fe 0x1c740ce850303be) (w 0x13140258003199a 0x23fc4de89130ebe 0x1e8c3d68115127e 0x17fc57b8b030f4a))) (q (q (w 0x106c6a983cf015a 0x9b40f6419d8042 0xb8c35e830105fe 0xf941f1807113ce) (w 0x7b625d84eb0d26 0x191c2e7837311a1 0x77c386847d0906 0x11c42c81c906ca)) (q (w 0x13ac149886b03da 0x216c0ea80ad09de 0x1ebc376811513fe 0x1eb43af8913137a) (w 0x131402587ab0f1e 0x203457b87a311fe 0x18143d2893f1466 0x141c000819d0042))))))))) (q (q (q (q (q (q (q (q (w 0x8630287ad0ebe 0x82c10e8541119d 0x26f418e85810afe 0x17fc57b87a3022a) (w 0x6000802110ca 0x190400085f911c1 0xb7c3d189130afe 0x160c2ff87a50e66)) (q (w 0xd42000c0210b02 0x7241d784850596 0xd546568c148043 0xb9c2fa830914fa) (w 0x4cc09888aa808f 0x20840798802815b 0x20ac4d48838833b 0x239c2fc836683ab))) (q (q (w 0x24e45f941ed85ce 0x106443c88af122e 0xd9e1ef843a8527 0x201a1f2ca6d0b9d) (w 0x17144ec882501e6 0x26a4472441b81ce 0x17f600080e709b7 0x2eda2ffc7b70fad)) (q (w 0x244c448867b06fa 0x1d5c503804b024a 0x2aa427889d30eb2 0x3bc2ff84ed11a6) (w 0x20840ce80f301f6 0x445488c90bfa 0x148a2fec0e719b6 0x191446585d30af6)))) (q (q (q (w 0xd5410a831906e6 0xc242fa8cdb1352 0x39c50881db05ce 0x181655488228af7) (w 0x191c28485c30761 0x14ec10a831906e6 0x1d5c3e2857b0c0a 0x23fc3a7870b0eda)) (q (w 0x45426487510e92 0x17d418485c5067e 0xea407382e70bfa 0x12a4284457b8c7a) (w 0x170e2fa80e510ea 0x4c40de81ab0f21 0xdf41bf8bc88bfb 0x24401e85fd1056))) (q (q (w 0x1f4c0bf88750d5e 0x13a425484a316de 0x10542848a49170a 0x1fc407580f513a6) (w 0x1adc3ab87c50b86 0x13243a888ff0e9e 0x5dc43880e7022a 0x5e45ee45c39102)) (q (w 0x6ec0a9805f13ee 0x8c5b045fd90ea 0x1d6c48187230036 0x17f4415850913aa) (w 0x4dc07288750952 0x443f85f501ce 0xaac56d401b82ee 0x2f6448383170bfb))))) (q (q (q (q (w 0x1312302c21d195e 0x1d3c3af84c905ee 0x1f143bd81de85ef 0x1fc4302887905ee) (w 0x21fc31e85c30036 0x12f200dc0010af6 0x281c49f80e502f2 0x2e7455484f10eb2)) (q (w 0x21fc2fa801b101e 0x23a200dc0010af6 0xd5410a83190742 0x26a40f685f50612) (w 0x94a0bcc2e70002 0x26dc473819d0fae 0x15ee07382e714fa 0x14542f780e107b5))) (q (q (w 0x2d1418c821d0b87 0x106c31182530e26 0x17d45088a7d03ee 0xb9c66d81790af6) (w 0x106e1d480e70002 0x15ee44189b11101 0x1abe000869390fe 0x400d841b0d25)) (q (w 0x106e5df88e48037 0x2252349c0e71126 0xb9c18489a906ba 0x4a45df87648d73) (w 0x171235ec7a1025e 0x1b061738a7d14ca 0x1af650881f70d79 0x8ec0798bbd1021)))) (q (q (q (w 0xc2435c86c10d7a 0x39c17386930bea 0x198c5ac423b8c7a 0x21bc35ec8810d27) (w 0x227a11dc23b10fe 0x2cec57f87d7042a 0x239c0f68893033a 0x225a378c2e701ce)) (q (w 0x1dee0bb835d14d6 0x94c07987a10fe5 0x2b2a3d5c8971022 0x1dec3d5889f849a) (w 0x28441848a7d03ee 0x39c17386f10bea 0x1dee3308b588de3 0x1bc443f886f1106))) (q (q (w 0x6e000801b0476 0x349a11dc00109b5 0x136e1cf8cad06aa 0x4ec261842315f9) (w 0x2754353893f093a 0x16426487510e92 0x2cca211c115009e 0x1d2446481db0eda)) (q (w 0x13246538a5b0b1a 0x13a408e836b103e 0x19d441b8abb11ca 0x13b418b88d309b6) (w 0x22ac10d84d50846 0x42c083810f1006 0x41d4801b0476 0x174c453423b8c7a)))))) (q (q (q (q (q (w 0x31144104423890e 0x6c11d80010de3 0x2a42d1872a8477 0x7c418340a9880e) (w 0xc641d0871306aa 0x41c08788ab0436 0x239c2fc82e703da 0x17fa0f6c0010476)) (q (w 0x29f442745ff8002 0x17fe17385ff0e57 0x4143eb89c11155 0xb9c00085ff021a) (w 0x21142708c1e8bff 0xb9c28a88e50bde 0x13860008cdb0bf2 0xe843d5c53b11c9))) (q (q (w 0xb9c270821d19ca 0x2eac173872b0002 0x1eaa270c3a90c46 0x85453d86238002) (w 0x44456083a30632 0x1cae2fc82e701ae 0x2c7c0f88623060d 0x17fc270872b109e)) (q (w 0x8ec47385f903da 0x2c7a0f6c2e70002 0x28441aa81f705f2 0xb9c0858325184a) (w 0x1364211423b8bea 0x68c488837f0c8e 0x1db43e283b1033e 0x1d243a7870b0d6e)))) (q (q (q (w 0x75456484c90ea2 0xc641b988cb115a 0xcfc1aa8285042a 0x2844184804703b6) (w 0x17d41738cdb1352 0xa745908134808f 0xd5410a831909b6 0xc140eac5f505ce)) (q (w 0x85466c42f9820e 0x1d941ed83190bde 0x108e0998cad07ba 0x18542d485a71921) (w 0x24441bf86470ba6 0x1d243a7876d0f8a 0xf3c3fd87eb0992 0x12741578ab489c3))) (q (q (w 0x16841ef843b048a 0x143c642899f105e 0x2aa2ffc8311066 0x112434789d50172) (w 0xa5c24383d108c6 0x68c261864709b2 0x24fc3e2813b033e 0x1d243a786a70d6e)) (q (w 0x2ae56484c90ea2 0x2dc422583fb17c5 0x9144d284d310e6 0x2ac2ff80b98c1e) (w 0x16c027837309c2 0x4d401e8b450436 0x329c0ed81f10846 0x41c08782f914b6))))) (q (q (q (q (w 0xb9c00d8115008e 0x7b411d85f50752 0xf7436640478c7a 0x41c08783a70bbe) (w 0xc7410d86c109b6 0x18f40238b57163e 0x7b42fa83a905ce 0x17bc10a8a42808f)) (q (w 0x1d9c1ee83db0632 0x2d621edc133195a 0x46c56444878cce 0x21cc19b80bf017a) (w 0xf7c21d82450a22 0x143c642899f1182 0x2e446b40bd83b6 0x13c38988cd017a))) (q (q (w 0x4d45a2821b00b6 0x296c65381f107b6 0x41c2fa82e705f2 0x94a027c115021e) (w 0xd543b38a5b03e2 0x13c58f831d0436 0x11c0bc8107021e 0xea4173801b0476)) (q (w 0x5a023c1ed0bea 0x4a409780b9988a 0x2d6205eca1103ee 0x17d428a85ef0c52) (w 0x2fe173830919b6 0x269450584310825 0x38405f860f048a 0x2c6c05d85f5026a)))) (q (q (q (w 0x1794198853b0a22 0x17d41d48315195a 0x28441738a7d0612 0x6c0f68047017a) (w 0x8744ac85c28177 0x2ec5a28319042a 0x336c508830903ee 0x2ee0f685f505ce)) (q (w 0x35c097810d0171 0xc540e78cac817b 0x46e6228822817f 0x2fc18c82150a76) (w 0x2f40888ac31582 0xb9c00d80bb01ae 0x2ee02381ed0bea 0x2e608681050171))) (q (q (w 0x17ba05ec53f0985 0x7c428a80db0b5e 0x2b0c52d8ca70222 0x1b0405c811b0a76) (w 0x13b458f831d0436 0xb9c00d863d0176 0x2e602381ed0bea 0x44205fc4f113a5)) (q (w 0x5e606b800b025e 0x73e184853b0bc9 0x183c123843509a5 0x19245ac41f78a66) (w 0x23a40fb85150bde 0x17d4173810501b6 0xc563cc831c8477 0x8ec18a8029048d))))))) (q (q (q (q (q (q (w 0x14ec131827304fe 0x73c27683050662 0xea45ab85f5163e 0xa8c3b3423b85ce) (w 0x7c428a884f04c6 0x8ec5618a5b194e 0x2c7c18e821b039e 0x2e405d84ed16ae)) (q (w 0xea40f685f5008e 0xe0468a404785ce 0x234c4b18585191a 0x76c0f88c2719ca) (w 0x1de43e2837f060e 0x1d243a6874f0eda 0x86c57f88e70992 0x106c08388ab007a))) (q (q (w 0x8ac08a80ad106e 0x329c46488f305ce 0x256a05cc00106ba 0x7c461340bb85ce) (w 0xc7418b8d7103db 0x2ec08388ab0436 0x224c1ae88f30172 0x223205cc2e70002)) (q (w 0x191c2cf89a512c6 0xdcc264874f0f8a 0x1d845a2821b00b2 0x108c09a40bb822a) (w 0xb9c05d8c27168a 0x4d205dc1f10bea 0x13c1ed8c27168a 0xbe452d81f10176)))) (q (q (q (w 0x41c08585f505ce 0x7b43b0404f821e 0xc741aa821b14b6 0x43c0278b57163e) (w 0x2e42fa86b9020e 0x13e02382e70036 0x22ac08687e111c9 0x224c20d80d702f2)) (q (w 0x309c4d540b98002 0x22aa05dc35b1596 0x98c10d833d01b2 0x309c2ed89ab062e) (w 0x29ec52d81f114ca 0x224c20d80b90176 0x204205cc2e70002 0x309c60a40bb9886))) (q (q (w 0xb9c1848a7d1596 0xb9c44f41ed8bea 0x51c30687648477 0x5e411d8ac30222) (w 0x17d405d81ed01ae 0x1b3413140bb8172 0x1d840f8851501b6 0x2b445618a5b194e)) (q (w 0x2c7c5ab84ed039e 0x2e42fa831d0436 0x349c53241ed85ce 0x17d405d81ed0476) (w 0xb9c023804f0172 0xfc0d140478036 0x1d4435386b70276 0x32b441580ab0992))))) (q (q (q (q (w 0xdb4440403f86e6 0x3942ec8874809f 0x17d4027803f0fe2 0x13c389403f822a) (w 0x443f803f1106 0x319a01fc01b008e 0x1ef4415887906fa 0x394096812f10ea)) (q (w 0x7ec54640b98bea 0xa4c47c88770e7a 0x292205dc875115e 0xa4e26481ed9256) (w 0xa8e69882cd0fa6 0x4cc415837d0155 0x1e42055c115007a 0x2e43f880ab0546))) (q (q (w 0x11c43f801b04c6 0xbbc2f581150002 0x9cc12042f985da 0xc6417c830584f2) (w 0x11c000887f0bea 0x111c44042f9807e 0x11c17c8315842a 0x13c4d8836e85f3)) (q (w 0x21fc2fa831905da 0xbe444183150002 0xfe1d48047007e 0x21dc58382c10761) (w 0x174c26b8d4712de 0x167c45985a70b52 0x191c322837f08c6 0x24fc3b687c50986)))) (q (q (q (w 0x1d443a4874f0e16 0x13e4388ac90992 0x69c3c880a1031d 0x4cc0988cad035a) (w 0x6c1b9804f1056 0x13e01f8115008e 0x33843de88b30175 0x1e44151826303e6)) (q (w 0xbb405c87f10156 0x13c18c85eb05de 0x11c43f85f50036 0x249a027c1150002) (w 0x2b2427488810cba 0x13c055c8830143 0x4023887f0036 0x1612027c03f022a))) (q (q (w 0x1d343a787790f8a 0x45405dc4c90173 0x82c10e88790156 0x11c43f801b009e) (w 0xfe01f81150002 0x44c269803519c1 0x21fc2fa860f028e 0xfc06b8001008e)) (q (w 0x15ec05d8878807f 0x45401f820b043a 0xfe000804710fe 0x2052027c1bb156d) (w 0x17ac18b89070bfa 0x1f4a055c5f5063a 0x1424524849d16ba 0x130c26283df07fa)))))) (q (q (q (q (q (w 0x1f1449f89ed0ebe 0x258c43a87bf0f82 0x21e41b980bb98ce 0x21fc00d863d0156) (w 0xfc18b8001008e 0x21fc18280a0834f 0x165448d40a18002 0x13a449f89151102)) (q (w 0x22bc4758a070e92 0x4743f880e510ea 0x443f88790142 0x2d62050c82b1106) (w 0x24ec05089070c9a 0xc5c0d38883109e 0x21fc2fa801b063a 0x28601f8001008e))) (q (q (w 0x25ba0d3c4cf1141 0xddc277879d04ca 0x274c68d837306f6 0x21c456a84070176) (w 0xfc10588b310f2 0x874000887f0036 0x1512151c0470142 0x21e410588af0a52)) (q (w 0x19e217cc21d1166 0x9943c888010032 0xdcc18d879d05de 0x1fc408c811f0176) (w 0x6c15182f901ca 0x443f85f510e2 0x87443c821b007e 0x11c35780470142)))) (q (q (q (w 0xfc622880e807f 0x21fa00dc01b008e 0x6c43780010d7a 0x35c18b401b808e) (w 0x904121829d12f2 0x7e466d822b15ca 0x754653403f842a 0x29cc5ac404783f2)) (q (w 0x12cc20b843a8143 0x9cc16e859d0896 0x8741238d750a76 0x2b940458037042a) (w 0x11c26981790222 0x329c30780d7028e 0x17d40508cdb03f2 0x91c0a781f6808f))) (q (q (w 0xd541b8827304fe 0x329c30783310a76 0x2c7c0508cdb03f2 0x11e2fa804716ae) (w 0x22f4653803f0a75 0x21e201fc8e51192 0x2865508641192a 0x22aa05dc1f51511)) (q (w 0x10a2093c1270256 0x290c1ce412b80be 0x12a44a6414f84c6 0x25320eaca4b02f3) (w 0x13ec3dc41f78956 0x13c44c588208547 0xb243f142f989d2 0x2b240738baa860b))))) (q (q (q (q (w 0x1de03b8b9e862b 0xcde37183ff0855 0x98a1adc36b15dd 0x2a24131435d8b2a) (w 0xa6c29d8ce31616 0x24c1b7c243048e 0x25e410b438183f2 0xbac01b83d704c6)) (q (w 0x2c2c183852f1512 0x7e41158ce3061e 0xe760e583c2842f 0x11021edc6f90a59) (w 0x11a4225848b07f6 0x106e27881d4882f 0x2092211c9411495 0x13c42b244298836))) (q (q (w 0x2f9441f442b9036 0x122e4a1856488d3 0xdba26bcc991031 0xb34120436f83f2) (w 0x82c12144d98432 0x14a649c8b9a89c3 0x1be22bdcd610ea1 0x16be297852d006e)) (q (w 0x10ea2e1c2a11a5d 0x2dc4605844b07f6 0x271420789a50542 0x98a10fc07f043e) (w 0xc2418782e903e2 0x28321fdc355061f 0x33c22ecc4a3080e 0x279c21d86c707fa)))) (q (q (q (w 0x14245eb83df093a 0x24fc3bc87570986 0x177e3a4874d11fe 0x1cf40f4880118c1) (w 0x1b841f584c3133e 0x13bc2ef88ed13f6 0x182a0f4c50f1a36 0x179633189770bb6)) (q (w 0x23cc4b8821f0ec1 0x19ac2f28811111a 0x17964d884e909e2 0x17f6587889b07ad) (w 0x1d1c56981db09c1 0xe5e1cb884289c3 0x34922ffc5d31921 0x16ba306c6e30e3e))) (q (q (w 0x22f420088d30a26 0xa8e27e82a28c47 0x232c32c812b09c1 0x2fcc3a68a810802) (w 0xdec28c412b917e 0xc0c0f381eb0f66 0x1c0c3df87450dda 0x239228cc4c316ca)) (q (w 0xae42c446298002 0x1926553843c8b13 0x2aa347cd391071 0x9a439e40ab843a) (w 0x131a134c4c3133e 0x1ddc22446af880e 0x1af602c87648d73 0x1b3602c85b30825)))))))) (q (q (q (q (q (w 0x1ef237cc9d10dc9 0x17d4289872b843a 0x1cde37687368e8f 0x1e723ccc0590e8d) (w 0x1774297479d995a 0x87459b88d28f57 0x193448347bd8416 0x210e10e8bd9062e)) (q (w 0x4f2422c1c707ed 0xa5c4b746e78dce 0x21ce0d1864708fe 0xd0427784eb13aa) (w 0xdf435b87c50686 0x1d443a78d0d13a6 0x45409684c91072 0x33345b2489f915a))) (q (q (w 0x4ac34b87490082 0x232c20c83e311d6 0x4ac0d388be8257 0x4dc68688390376) (w 0x14a629488ea8257 0x22fa450c05b07b1 0x2b7429488a781ca 0x208c09583430682)) (q (w 0x22b427884ef09d6 0x2262095c5f51196 0x24c0ac80e71546 0x4ac63588bf099e) (w 0x23a444f80ab11aa 0x4ae31488cb0036 0x12bc45f88450fc9 0x4243ab85090952)))) (q (q (q (w 0x2904264882311fe 0x56608a8129057e 0x29c4540875d0a11 0x229c294c4a90802) (w 0x4ac0ac884311aa 0x18a4465801b0bea 0x349448084c88257 0x2432422c00313ce)) (q (w 0x227e07b8899822a 0x234609588050036 0x23e61f1893111d5 0x1a7449f88ff0ab1) (w 0x7a402f81430d3e 0x47c68d822b09de 0x19d400d80f7121a 0x2ac46a88f9117e))) (q (q (w 0x3dc46588ad11d2 0x18a409588050036 0x100450a41e991a2 0x27ea2acc3e30952) (w 0x1d9400c808b0bbe 0xe8c49e88fb05de 0x34e44868839023e 0x346c456822b09de)) (q (w 0x19d4287801b01ee 0x210c46a8559117e 0x3dc46588d103d2 0x4ae09588050036) (w 0x20ca0f4c901084d 0x394096812f0e8e 0x6ec0b945598bea 0x23461d486668e8f))))) (q (q (q (q (w 0x12a4480cc490a11 0x244660788bf1207 0x235448bc8430155 0x18a400d81591222) (w 0x4c4099876482b3 0x14bc1f987649223 0x24f447d85eb05de 0x1a3c42781f50746)) (q (w 0x134c07b889f11a2 0x6c4b48159100a 0x2d92095c6290256 0x6b40c9415987be) (w 0x7ec11f41ad9802 0x23462d3896e8d1f 0xb441e089050329 0xd4410a8d30920b))) (q (q (w 0xbc48249278782 0xbe49381ad0786 0x6b61c78c630f39 0x241610e8d310fad) (w 0x96a495c2ef1155 0x4ac44a425b8952 0x54c1fb8b529263 0x25062d38c789273)) (q (w 0x33f42748a850fc9 0x133c49388bf0aca 0x4a415f89e90212 0x1145a849278392) (w 0x18344a1cb61084e 0x1d2449f86591196 0x12a420c874d1502 0x28cc4938822929b)))) (q (q (q (w 0x1d2447f893f0eae 0x24c400d81150992 0x25ca493c8050c52 0x189c20088eb0ba6) (w 0x235445386278b42 0x229e33085f50156 0xa342c886171079 0x34642e4864104d6)) (q (w 0x31f42b2859f09de 0x1e3c3ab87c50a2e 0x1d3447f874f129a 0x9ae31388d50952) (w 0x229a146ca411045 0x449b8805124e 0x164631489310256 0x1d9241ec4af0a15))) (q (q (w 0xe3c09881bf005e 0x404123402f9302 0xb5c0e580cb0a2e 0x127425187e50e22) (w 0x1424524805f003e 0x130c0178ac10276 0x1a9c49f87571046 0x13a427884ef09d6)) (q (w 0x1d443a488ff04d6 0xbcc08a84c91592 0x24dc45680f7026e 0x6c31489310b22) (w 0x17c0010256 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,1842008535035191302),(2,22951895119),(3,130857387729071),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,92915846938676),(16,1153027618821611673),(23,9482761453911673749608),(29,136904701436071),(31,9150400305009278091336),(35,9187343339352956584036),(39,6235715655576512004231),(41,113263121064073),(43,1139548705978130582),(45,135253286338695),(56,32039854962522750940889106),(57,178283314408939000453610389508),(59,435807186105872349752217182343),(76,47193029763943742325923398498534948868),(80,115461603283169072779313204),(81,66800826099900788803485832),(84,15680196377400504999953),(85,1144051210053296278),(86,1116980128896811128),(91,6247244621162532862840330308976646),(92,1544804498156609574),(93,1139536614974136489),(94,6896281735733605406964057196609542),(95,237590),(104,1288063580368969747),(105,1144041314314469545),(106,15975105562108967944211),(114,136905708085401),(118,22951485447),(124,1108016365720354966),(139,14647975838707683155993),(141,16912711700),(146,1878058226131181645),(147,9150301217023463555192),(149,9482761453908653834305),(159,1837526928325222466),(165,9408978994412616229017),(167,77075957791451526288629917),(168,272378244514577812723161440294),(170,65289410566464070132859025),(172,27986010132),(181,5369143325),(185,6235720159176139391109),(188,22884876361),(189,1031423832416788613),(191,2150158270771006118223683948429316),(193,67101803230256677629698198),(196,62870636581021727692275848),(197,995384038536683655),(198,65289410606998666002890768),(206,1116978479696379925),(211,9187383865151929393302),(213,344402312521997222101737868195732145635461),(214,75262753475419426639814806),(217,67101249760377172994998414),(218,477902285560816614956411887771),(231,58035486812987758201766036),(233,9224227824150619873437),(234,6778749001),(235,20737392660),(236,972861642218053641),(239,14094924843452591833191),(243,11363649248705133256724),(244,12654934852911363571780),(246,2809873),(247,56826646978075924462089044409694019605),(251,187472907149329),(264,1324092927747874822),(265,1324114368627269638),(267,626472621728732638758105849976),(271,76775312968222233708257412),(279,3434412772862595250817342449118050543902728198),(282,12618906069084391374855),(283,8276134274199167120774661044453424),(285,1107991623890280617),(286,1035925232752582793),(293,1441256896803119152),(294,1107991623152033961),(295,98967322140813),(296,2398355975300804935697),(297,140199880654998),(298,32038784983802034472189980),(301,6912966729),(303,8412530535465772695652),(304,140204712902849),(305,12483674284),(307,3300654586221965835384287827834804679435501572),(308,302088805383626460474229825556),(324,77380661434346623453364254),(325,221503179748899274914328829243059228672316329710108676),(326,16912711733),(328,6678405983748827086872),(329,180241),(330,4685968441262328807449),(332,128452426897000134244352014),(337,9408956492908697215096),(340,8523669577),(344,2251609940124593074095894045409286),(345,11363433064927097757716),(346,12101532526851450544135),(347,1441187618040832017),(349,17614299415390924500222966156736258054),(350,27038962371691805898150786875138827040799370395652),(351,1134991228871524484),(353,68916889154720540321357977),(370,684616416888258584),(379,235852357902357),(380,77380587633873822646468701),(386,1116971880478679089),(389,1261030437329993745),(391,846776247426293908),(392,140754200109209),(393,1328598175166021636),(394,103366240469014),(395,12752044182),(399,2892073),(402,139100368904345),(404,9297825615170408710168),(405,13135613061535890161741),(406,138004548853956),(409,9298023808193998979227),(411,4685941413069239951368),(413,7674552683927042113669),(420,76473302878739515617616004),(423,1031430430090764457),(424,106115557081245),(426,103915996954781),(429,1139510222534189209),(430,1139541013222080686),(435,936859236700323909),(439,1139536611954204808),(442,14610298723676822274079),(447,210015244214303),(448,9335083936124767641753),(453,140200686117036),(457,106115691282591),(459,9408965514402811355295),(462,7121298999746992775313),(471,1153027620096778400),(475,115463779539564121110781972),(487,548888),(491,108311694327940),(492,109411205955716),(493,8449626709239144939652),(494,124804368744580),(498,1589831148581290032),(502,11953940561512800755716),(504,972890232943943813),(507,9187383865151929393300),(508,112163609419908),(509,815247201408360596),(514,103911969529904),(517,12027736546106405347334),(521,113263121064070),(522,2883661),(523,8412688188944011034756),(525,6778593309),(527,127006345101462),(529,194070581051465),(532,1144000075715616841),(533,1585393523141427273),(535,1441187618913329169),(540,9298190461721243885704),(547,139100905914525),(548,15053020595190753755202),(550,112709740839044),(552,252564251418715710793019604996),(553,113809252466820),(555,2150158270771006118235230095859718),(556,1135033015347019972),(557,9408979014204630933664),(558,139100369043604),(560,25636626539),(563,1639370194458222636),(564,14094433995630073340026),(570,1121494174421688383),(578,1153027619291398301),(579,139654890201280),(580,15495760461860801396750),(581,6174613574),(586,4665469252651981267735742023606408),(589,42041298004426938713237873677122543752),(602,510092958781867370335249203336),(604,14631461010),(607,1387199398966370324),(611,4058752127208773959702),(613,188021387550727),(614,38484584874004),(619,125354795368518),(620,1040427732532756625),(621,860287045972779165),(624,6235612043094778257430),(625,76774132205442189797539982),(627,9408830389920510238877),(630,127005741097110),(648,105015844151461),(650,15436906723),(652,172883715272957961835642991820336101752838),(655,562163585951735065770319335086104370003972),(658,1139537714486067387),(659,139101174472878),(660,6913040457),(669,139100905971886),(670,32039965665502439132938244),(671,262470492037462823644113813510),(673,1139536614974202029),(676,77378373745318368485040281),(680,12619041175976385511430),(684,75264081640988884899512350),(690,23623073865),(696,186923755470925),(701,1544748417559986184),(706,14094924830806664601638),(707,77380661402821424854696095),(708,13577375654783513796655),(709,34564005130160320369675027064963498048),(712,9482761453908653834264),(717,130307430383788),(718,138554371571884),(726,69827176489030),(727,1031448572904898709),(728,13503584176538181550126),(733,131407076245678),(734,139654017433774),(737,4848067884325878634270917517262872),(738,9372053980518049562772),(742,1914090322020401200),(748,6912860182),(751,3824851411170032424582218780568110952572157958),(754,5132066192779624861031496669700160),(766,8449424030210194456708),(767,484582529526044505097337471571690489495588),(768,12101532543344930529348),(770,139653480259734),(771,12544812900799302303774),(774,572014332582895684),(780,1819523526945357882),(785,74961850325702863234203719),(787,69825968529481),(788,16913465448),(799,42041825401551737672188334547655639188),(801,76472675441732034132869260),(804,1540349833306996872),(808,1589831148581232688),(810,77380661078533113619095702),(811,9445881505702812721327),(812,138553767559237),(818,7305671841799350550630),(821,1139514621720789020),(822,9445881522749001547966),(823,187471095103536),(824,1153061709319479477),(825,1531363521752711221),(826,753684),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,140199679328406),(831,27985150020),(832,6174449689),(833,572013784303386662),(834,1445714860993806384),(835,4686022494357153447984),(836,178283313818643190094904737796),(837,3350793),(839,8449401512213265580165),(840,25300688967),(841,16980582593),(842,77380587534764394274947232),(843,468430990994866184),(844,1153027620096704657),(845,841859680310814755623155531796),(848,3449113),(850,3514649),(851,3547417),(852,3186971),(854,13134550210374361751588),(855,4058752127208774033430),(856,3547421),(857,3383583),(859,3547423),(860,262470492037476332790977060868),(861,1108012517094375559),(862,1135016517638963332),(863,9445872497403912134830),(864,1144049557430255764),(865,106115355779217),(867,3350823),(870,9408915964909829283991),(871,3481897),(873,3547433),(874,17614360255191490719705165482711916583),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,9150346256868162322580),(880,14942340130748496445506),(881,227057674608713),(883,169876224393236),(886,3547445),(887,1153061709319880876),(888,136349911810068),(891,3350845),(892,2531350),(894,3350847),(895,539803519761609985081052635269),(901,3547457),(902,2150187984958800258232302042628102),(904,2150183033198643116711202311913476),(905,17114325164),(906,9408979025202096021672),(907,140204712665248),(909,74357461319985226348544134),(913,3449161),(914,135252682432678),(915,3514697),(917,9076838540037259075718),(918,7121298999747663880337),(919,2398346971949840908308),(920,9445872513898734149806),(921,229256362475570),(922,9372085499666247958556),(923,169882734575666),(924,106115355779241),(925,756685010740740136),(927,3434459056914465999022404522191074362720165908),(929,3514709),(931,6235715655576512020613),(933,1126004373065261210),(935,3514711),(937,1026900988382969956),(938,900800198816596040),(943,3514721),(944,864771401797632064),(946,138548264091780),(947,1143994578694602878),(948,1035908187637710950),(950,3416421),(951,3481957),(953,7969898751339095335045),(955,1842008533156159492),(956,3481959),(957,17114800321),(960,32946918338680239438708780),(961,9335115471767049961629),(962,684627416702812184),(967,3481969),(968,810728206269186100),(971,227057339220018),(972,75264155698206999124975767),(973,981897982156251301),(974,1121490876557942934),(975,881506399244266231986032812052),(976,864775251229179968),(979,3449209),(980,841829452516177347846678298628),(981,135805055565988),(984,126034354072493372836585513),(985,51177427936563469212387987540404125700),(986,51177427936563469212387987541813526534),(987,99517144965253),(988,1117012568181407864),(989,3137877),(990,108208011201770025374228553),(997,92919404109959),(999,16913375373),(1003,1116976830361927800),(1008,9334921795541388165266),(1014,125359158239381),(1018,22817562677),(1019,127008761233574),(1024,14905541226988472623148),(1029,1108010315654938774),(1034,127008761233577),(1039,626468994619173845951755559062),(1043,1148557008569901229),(1050,23622967367),(1054,23623073809),(1055,136905171460322),(1056,127005539819679),(1057,1157565307470291094),(1058,17614380545027827802042692914963980294),(1059,1612358492500041798),(1060,9371707167055609913413),(1061,1148557009912176828),(1062,1040433780048076967),(1063,140199276650646),(1064,8523422693281852891271),(1065,1153061707843117231),(1066,210023566270574),(1070,9445872513899271258316),(1075,77380661434359819338760350),(1081,34896540770719753543620538150564913739403651964950),(1086,32039965665502439602839556),(1091,6896266875012635721200460038815750),(1096,1106912743459423043588),(1100,10133643284),(1101,1031423831812767891),(1103,10133872665),(1104,1107994921686679684),(1105,127006345150633),(1106,841831266974871994550360137748),(1109,1116972980930379896),(1111,1035937877538168884),(1113,1035926878865449012),(1117,1026920230775717916),(1123,1720513058311422079),(1128,2576140874392338474293128824471596),(1133,1026926830060470372),(1135,247610980067397176060280905734),(1137,981897982156111924),(1141,22952075337),(1142,22952075343),(1143,2892057),(1144,135252682383510),(1145,846776247090651269),(1146,6383316631413488566420),(1147,1607845547359404080),(1148,56631627423764),(1149,104464947339399),(1150,869294245831483545),(1151,3383639),(1152,6912868425),(1153,843849),(1154,74961924004595516063277176),(1155,130857387319462),(1156,544759509646406076895413289100),(1157,6235715653377287422097),(1158,1677901844),(1159,1153061709319864540),(1160,138549136646276),(1161,3383679),(1162,8707854093673433071668),(1163,1157562008935407766),(1164,1148557007965921468),(1165,12544812889798481444884),(1166,2810197),(1167,2793542),(1168,1148555359906676895),(1169,141304358969408),(1170,141303955308608),(1172,1148557007965921461),(1173,1116991122872238200),(1174,13134550210374361489413),(1175,3137616),(1176,9482761466557265428584),(1177,4698177556),(1178,2150190453584401461496005454520324),(1179,141295700869184),(1180,616545222583645331785744187408),(1181,140198873915542),(1182,140199679221910),(1183,3416405),(1184,2576140873182748549373845284372484),(1185,462838519510496431904555721874351778709557),(1186,2892097),(1187,2629712),(1188,360323708478783536),(1189,2398355985748044693524),(1191,1153061709319864508),(1192,1261045830492782597),(1193,572017630178164784),(1194,19948382936384840604368900),(1195,9445872506202152607909),(1198,1121500772766572697),(1199,13577290084189959888937),(1200,8006697660043565269044),(1201,210015244574782),(1202,945882303675257345175426809886),(1203,3137905),(1204,2040024),(1206,3375184),(1207,262470492037476332793191841836),(1208,103366241001619),(1209,12654961887705280823366),(1210,9335178527112722489501),(1213,135252682383526),(1214,140200484683926),(1215,104464947290247),(1217,1139516820744937641),(1218,58035117751989548841205824),(1219,7305671843998910709895),(1220,1144039663100477509),(1222,626473226154834526316784754836),(1223,175934678769712),(1224,194068164886576),(1225,1108012517093875847),(1226,3416373),(1227,77380587633867216986079252),(1228,1535756613347213332),(1229,306273915075067924),(1230,3984965149814424109076),(1231,3837377684774584614932),(1232,1026904286045216792),(1233,62870525954605979326881928),(1235,130857387475113),(1236,139100368904340),(1237,104465350074518),(1238,631425893006340754539971584148),(1239,169878909059120),(1240,17114833145),(1241,1153060605445120093),(1242,3514448),(1244,138553096519884),(1245,8120729620),(1246,3383655),(1247,210015244476478),(1249,2809936),(1251,77076105311356520913567880),(1252,77077544260978710955557000),(1253,107598235332395619655786537),(1254,15237506058024618049606),(1255,869294245496037512),(1257,753686),(1258,655382),(1259,1026919679208005684),(1260,1143998428126150782),(1261,9445872482559699689625),(1262,3726535069854014447636),(1263,53198639728292136364343429),(1264,869298093920936096),(1265,2693440830086247030804),(1266,2793769),(1267,1837526928325197890),(1268,7969754636151019479173),(1269,633902378359356468306533163160),(1270,3449175),(1271,3137558),(1273,1441221704109391903),(1274,3837337142482669436936),(1275,468418346611163144),(1276,9408979025203304448222),(1277,6936846558870360396928064763772932),(1278,2150190453584585897409895756611588),(1280,1135037411916849288),(1281,725166955476254736),(1282,71637267518359673010102420),(1283,753734),(1284,14647178704324095262724),(1286,5369282582),(1287,140199880548505),(1289,22079373332),(1291,136904701444248),(1292,136904701050953),(1293,6174670916),(1294,1139536614974398660),(1295,138550545940501),(1296,3407952),(1297,572024228254588959),(1298,63475173286816934754680979),(1299,1126026915603955899),(1300,24763924560),(1301,129757741858885),(1302,1531353631047827548),(1303,1040437078246555688),(1304,139100368904339),(1305,22817447965),(1306,89464348029142593159110694),(1307,10920927384338698674214),(1308,139100368904325),(1309,9445881489759759835296),(1310,17181909223),(1311,1026930679088717888),(1312,434205),(1313,140204578291884),(1314,2695465),(1315,2693539922472390148104),(1316,2883601),(1317,186923755470921),(1318,98966515687445),(1319,1787965337157812228),(1320,6174588948),(1321,1153027620096827559),(1322,1261030437330010129),(1324,1144039658134380649),(1325,12617949348),(1326,125357748330601),(1328,1477220814649892872),(1329,125906229502109),(1330,1107991623152009366),(1331,14610298737421724516418),(1332,135255165485222),(1335,486445940535304240),(1336,1477236208484032582),(1337,1157562008733728868),(1338,4698054685),(1339,10920927390936103985190),(1340,62870636590033324993511560),(1341,103366241173637),(1342,99517749108884),(1343,1387137825643986969),(1344,3481929),(1345,328801258456686612),(1347,10920940892388331790341),(1348,1139536614974136484),(1349,22818627604),(1350,1531349782555295764),(1351,210015244238899),(1352,50579212779540),(1353,18858147860),(1354,140199880605846),(1355,981897982156013608),(1356,869298093987987615),(1357,1855538577183154246),(1358,22817251348),(1359,186933889433620),(1360,210015244730471),(1362,31433842382079911780335624),(1364,2883613),(1365,3137893),(1366,1837662169127927874),(1367,1950087779065298969),(1368,11363649242107861958661),(1369,3837377681476855341064),(1370,4685968447861210726448),(1372,9371810785588147454110),(1373,1144019871287582878),(1374,1121523316177813670),(1375,9372085499664435216408),(1376,86871620378757),(1377,12617949317),(1378,186923755315220),(1379,2810153),(1380,6174195732),(1382,1062975421308764229),(1383,12544812900801583775764),(1387,1026924081684324520),(1388,9150431836805820104824),(1389,139654017376430),(1392,89464348038143194538647559),(1393,1855543526596149296),(1395,9445602264933461205152),(1396,9076838540031285583911),(1397,972865490711134341),(1398,16711999704),(1400,12544939030727940808772),(1401,247610980104290664207699984388),(1404,1148557006153785504),(1405,75564874335441879278280861),(1408,1108012517093662791),(1410,9150400307211321409636),(1411,13134550210374361653293),(1412,9445872482560035258516),(1413,124807187701924),(1414,9408879935013365555335),(1415,1031432078955454612),(1416,9445809432165856174240),(1417,14094348399192962482228),(1418,5030552625516973389041000359534712),(1419,1153060605781156000),(1420,1031423832416747653),(1421,135255970693295),(1422,1153061709319389359),(1423,135252078354582),(1425,1031417234541576325),(1426,13208364209916567396390),(1427,127006345175190),(1428,3837251568591855321096),(1429,1657384043480211527),(1430,138553766912105),(1431,135251876954175),(1432,9445872482559229952150),(1433,13134568226422474448932),(1434,1153060607526084765),(1436,864788446912512165),(1437,140200686035094),(1438,810734804546076693),(1439,138548129177641),(1440,6494006103054195196039),(1442,136901949825159),(1444,9408830375624443101208),(1445,66796988920401885345120297),(1446,106114013454486),(1447,11363487112520941248532),(1448,6896281739058151410905390025973766),(1450,125355601207437),(1451,136901949825174),(1452,2097401),(1455,564567155771003225575670390932),(1456,1477237857281671176),(1457,9445872512250003554485),(1458,27984953364),(1459,9445881522749001416894),(1460,77380587534779238151790760),(1461,10921224649951651635236),(1462,14905446628856040955950),(1463,1837526928123895874),(1464,139654017433777),(1465,175926223011881),(1466,202317321011248),(1467,1153061709319749791),(1468,9150454357554480742416),(1469,8523571262),(1470,1107991623151902870),(1471,22818234436),(1472,136354743525417),(1473,1076473572317536423),(1474,2883675),(1475,77380587633862830215102636),(1476,7464498723197792790786341705130088),(1477,1153060607593251003),(1478,76473302878760408888573976),(1479,4259861581899101094426462833410176869420023812),(1480,981897982156210240),(1481,7748752016769900852493739931058220),(1482,1144034165945630846),(1483,62871559003799854209179781),(1484,13134550211474074664996),(1486,98966516727829),(1488,23623073869),(1489,1148557008368713906),(1490,36558191914900458294591936927297085580),(1491,1026919681288339477),(1492,103366241058964),(1493,12617949332),(1494,5132068668660404439587100711616657),(1495,4362584081),(1496,1603340298196131876),(1497,1139542110049312935),(1498,3383447),(1499,1010274529158593919472804315198),(1500,153934379556869),(1501,1134976378819821592),(1502,106115557138460),(1503,139101174407316),(1504,63473212927223818551347450760047116292),(1505,127004935635091),(1506,139101174407332),(1509,1720568580225843279),(1510,108312969494662),(1511,89464348029139843910148101),(1512,92919739654279),(1513,31433842382078812268691464),(1515,13209454081026391031887),(1516,127005539770518),(1517,14905446628855839596585),(1518,468418346611146760),(1519,63473212927219888730776961222961381420),(1520,9335169515514481582200),(1521,8523328117690751656072),(1523,1237113),(1524,1026924081281597608),(1525,13221437460),(1526,237593),(1527,210022760964158),(1528,1148557009912430780),(1530,515031419242265535929763594376),(1531,2883805),(1532,2302032),(1533,43982142996488),(1534,4624854909797813294788254985568404),(1535,846779546430898324),(1537,725163654659670032),(1538,9335178522162772680869),(1539,1108012515215171750),(1540,572017630178050079),(1541,139654017458350),(1542,1148544911861473446),(1543,16711753881),(1544,515040184581669561794747834510),(1545,7674638256168252850309),(1547,2793593),(1548,14094924852798440669287),(1549,1148554810150936802),(1550,122608969900183),(1551,14631461015),(1552,1657381842846081063),(1555,12953575596),(1556,7969898751338826858641),(1557,628947895979266971046371377302),(1558,633901772789619492524257509520),(1559,235304012070974),(1560,1914090321751965744),(1561,75564874335436931207626906),(1563,1072182108522799292965508685844),(1564,1026913082138239016),(1566,9408979023553499766974),(1567,27984830493),(1568,1946337300),(1569,10133676052),(1570,237588),(1571,2793494),(1573,1657384043479957521),(1574,864790644190085148),(1575,2801815),(1576,1720444883556638751),(1578,972865490711117959),(1579,905332389907071057),(1580,1040457421158785193),(1581,8412530547011919970436),(1582,1031430429688012936),(1583,62870636653085369849487496),(1584,1022576859755611980921733365804),(1586,188574767890494),(1588,1121494175495479449),(1590,129757876101284),(1591,5903665252851260727429),(1592,129757876101316),(1593,6678478045741919027240),(1594,1121523316177813639),(1595,1860043277731438630),(1596,252563344724350999821138575364),(1597,74355948470780806523027496),(1598,136905171460325),(1600,1724939137671037008),(1601,1148557009912316094),(1603,463926291855605780),(1605,69827176489040),(1606,1603340847884836900),(1607,8120721461),(1608,484579704875981214396874133141171615416356),(1609,210015244632155),(1610,136904701681775),(1613,1787985130246430726),(1614,3375133),(1615,306277763567206420),(1616,22951485465),(1617,1148544913740783817),(1618,991302),(1619,125906699329705),(1620,1031427680908943508),(1621,8707894651362471149736),(1622,12819202207),(1624,9445872513898734256301),(1625,1720444882080219185),(1626,69823686516798),(1627,7969862720892540469396),(1628,71335072983961363658637444),(1629,792726454291079303),(1630,13208620918393862373446),(1631,76472712479359561232523328),(1632,122610379243678),(1633,127008962543780),(1634,1139536614974169261),(1635,13577299091389214629929),(1636,69826370994238),(1637,129757741613093),(1638,1955489992997716795398),(1639,2150185509078721687470102641000454),(1640,127004935749768),(1641,972888031169290375),(1642,1148515772655722646),(1643,572013781887467568),(1645,125906229469332),(1646,1040457421158686853),(1647,9408843892471847182400),(1648,905316444975431813),(1650,127006345150630),(1651,136904701452441),(1652,74959193782878819228614776),(1653,96768365895815),(1654,887308094182588581),(1655,12987372607541202853952),(1657,127008962560169),(1658,628942455813101224312129699972),(1659,981897982155882520),(1660,27716804687),(1661,860283747437953188),(1662,23622918161),(1663,815249400700018821),(1664,9150305720623023947921),(1666,1837526927318466580),(1667,14831239188),(1668,9150292209824074612856),(1669,262470492037476332792856092678),(1670,571992890830921759),(1671,7969714102104837243027),(1672,9334809190150560874524),(1673,1157531218448949383),(1675,4685968447860740964400),(1676,1657385142991790128),(1677,745492),(1678,614083547715527965501539106936),(1679,262470492037476332790507159556),(1680,14130683397553529765954),(1681,9335047910074916995096),(1682,1477237857684365380),(1683,103366241132713),(1684,9224434989731129565208),(1685,9445872506201078988956),(1686,11363649242107862130708),(1687,571989053166296435671879008280),(1688,96768366002309),(1689,636377954103435395162094731390),(1690,8744747577974843482260),(1691,465552803077886750912253106701826714140678),(1692,2080579604),(1693,9372085499664435191829),(1699,130857387729065),(1701,89464348029142593159110664),(1703,972865490711109768),(1706,5903665252851260653701),(1708,9408979019154983493822),(1710,97314899763262),(1713,9076834016644946051240),(1716,1107989973884518423),(1719,1387207095547764772),(1723,2251609940426824538008949281472556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a080c1bf0359 0x1d343a787790f8a 0x235441c8ca1035b 0x208c01780ab0202) (w 0x164400089371482 0x4ac31489310cc2 0xef4392402f8036 0x95c32a41018e72)) (q (w 0x1544281412b909e 0x15461cf832084d7 0x20843f181f71465 0x33420fbc1c9039a) (w 0x17d4395459183b6 0xe6e1cd85108cab 0xbe0178b590c51 0x19860e483511475))) (q (q (w 0x19841ca82cb0795 0x20542188244872b 0x28f446a4661843a 0xe560e483948e4b) (w 0x1cae20484071a3d 0x229e0b9892b17b1 0xf8c47c81d90d2d 0x23e609488a683b3)) (q (w 0x3494538840316a1 0x17c08a84e0924f 0x7661f1869703b2 0x40465d88f91a39) (w 0x17ec10e86690392 0x290441081d911a6 0x134400088bd0c7a 0x429488d283b3)))) (q (q (q (w 0xff460682dc89c3 0x71c6688a0d03e6 0x1f5c68e80871a62 0x210c10e81150252) (w 0x12a40b5882109c2 0x13440ec88e70cbe 0x22f4401802f0036 0x30fc41041d98002)) (q (w 0x13244f4874905bb 0x2d82093c115024e 0x14a607384e19426 0x1a5e20081ad0989) (w 0x351c06982ab062d 0x1a5c46988f9843a 0xea4334493191ce 0x4a468e494d8c7a))) (q (q (w 0x253444981c91262 0x134431e8a411042 0x24c60008803117a 0x351c67986cd1085) (w 0x1d5c47f88eb11a6 0x24c447384a90a12 0x7644648001117a 0x22aa0ecc0010036)) (q (w 0x1b7c0b981030f96 0x2f7a366c12d0376 0x68c3238481052e 0x1d443a786b70f8a) (w 0x27544e984c908be 0x2f420d1c37d16f6 0x40c455897f19ea 0xa5e36686df02e6))))) (q (q (q (q (w 0x15043ba86cd05b9 0x234c105850f0b42 0x18f40968605169a 0xa3c22b42dd8002) (w 0x16143578c930812 0x1684092884712c6 0x1de43a4822b0a1e 0x13243a787c50e9a)) (q (w 0x8740808904851f 0x45414788d30bf6 0x14f222bc0011152 0x24fc4cf84c107d6) (w 0x258c11f87bf03b6 0x25fc10d8373077a 0x22ac07688ed0242 0x40c28781ad051e))) (q (q (w 0x5cc36f88d301ce 0x20840e484570c0a 0x6c16e88371482 0x224c31e80931152) (w 0x173a11fc001129a 0x18f433442dd895e 0x90c60c88d288af 0x1f143eb81fb19a2)) (q (w 0x13243a6874f0ef2 0x117e0008093022a 0x18e440f85e30175 0x1ea401284c28903) (w 0x964ca893f0602 0x72436f817319d1 0x26f448981de8a7b 0x14f44108a330e7a)))) (q (q (q (w 0x18f430288d31a26 0x232422f84570002 0x8fe000801b047e 0x2e5c166809b0c85) (w 0x127425787e3038e 0x13a447f87570a12 0x115e08489d30992 0x4543eb8a411042)) (q (w 0x4017801b08bf 0xcbe19786188a83 0x1ac43cb86e102fa 0x1d1439e84a70946) (w 0x28cc0b584f11a36 0x1d1c41080fd068a 0xbbc46988ab0a1e 0x24f44bf821d05be))) (q (q (w 0x239c45483a31276 0x1ccc197819e82fb 0x1d443a486e10d6e 0x2b2426485d909de) (w 0x27b4244419f9a36 0x2dbc22484c50b46 0x130c1f5867b0e56 0x1f8a197c93f024a)) (q (w 0x12bc2748195013a 0x684284850702be 0x22a419786b50eb2 0x281a0afcd1b0002) (w 0x261c1fe84c50bbe 0x67c090815f014a 0xc7446982df0a1e 0x25fc10d885106e6)))))) (q (q (q (q (q (w 0x39c08188ab007a 0x22a4179822b0dbe 0xdb42fc85170126 0x5f441b8a411042) (w 0x239c427802f0036 0x142201ec0010a82 0x24ac4be415f9322 0xb240af837312fe)) (q (w 0xf40e387e3095e 0x1504520882111ce 0xada01ec0010036 0xd043b186db0e16) (w 0x12bc16489490a12 0x293c33c87e306ea 0x5cc0918121038e 0x208401e801908ae))) (q (q (w 0x6c0be88371482 0x150442782651152 0xbc000893711ce 0x13a450d415f847e) (w 0x1f8c31c84af02fb 0x91c1ef82d304e6 0x213c2ca81f50a66 0x57c464819f8c36)) (q (w 0x8fc47380930a82 0x200c0ec8001005e 0x1a141d6415f8002 0x8fe1f38cce83b3) (w 0x9ce16982cd04c5 0xd0c36e8d1b1559 0x17541348518865f 0x8fe171823f0bae)))) (q (q (q (w 0x1742134c6791001 0x21f428344898572 0x24fc37687591562 0x146607b88a50e8a) (w 0x1b6a2a0c8350989 0x19e41a0851d0912 0x2ac417f8a7f0986 0x1bb449f878f03ce)) (q (w 0x14243b187590eba 0x46407b85190946 0xb7c49e4489823e 0x45408e88370912) (w 0xea43348519921a 0x6c07b80011152 0x17c09d451d82be 0x186608082448bbf))) (q (q (w 0x57c321c0f71219 0x15c3a546858036 0x26ac1688739036a 0x20dc1c781bf0786) (w 0xd943428115023a 0x2084017851d1126 0x400d815f1482 0x12a42518710836b)) (q (w 0xb4609d8509003e 0x1a9c49f87570986 0x13ac3a8874911fe 0x22a456484c909de) (w 0x10fc45e451d81ee 0x17c1fe849d0842 0x1d640a184c50a12 0x1cf449f86a711fe))))) (q (q (q (q (w 0x108609b84d50e8a 0x2dbc4e1468581ee 0x7c46f8777098a 0x22f2357c11f0232) (w 0xff4038849d086e 0x23fc3b184c50a12 0x1abc0a1869d0d4e 0x46409b84d51152)) (q (w 0x130421bc46307be 0x3dc68d86850986 0x57c0da86858a3a 0x130a0afc0010036) (w 0x154a0dac3e3188e 0x17ec5ec85eb17de 0x100418b88d306e6 0x244c26287bd07fa))) (q (q (w 0x130c39e88ff137a 0x1ee235ac8e707c6 0x1cc418b47758b32 0x34341a181a28e63) (w 0x1b7c09681a3906e 0x1e5e000801b1152 0x208445481bb0345 0xa5a0d1c8e71482)) (q (w 0x68c3cb81090fae 0x44738a411042 0xea428b801b05e6 0x347422f84d08f2f) (w 0x39c01786df0252 0x400d80fd1042 0x10b402284268f7b 0x292c255842d908a)))) (q (q (q (w 0xc4f344ab87c6 0x22f422b803c8f97 0x1d3449f8a810956 0x22a401784c90e92) (w 0x1ef40e387e30c7a 0x1e5c00d80fd1042 0x86c39847bd8002 0x213c08188ab04ae)) (q (w 0x22f422f86df02e6 0x456484e9036a 0xb2462541b58c36 0x13a43c7890f0b1a) (w 0x1f8c2648ac90e9a 0x6c00081b5038e 0x1ef4017879702be 0x1cc66208820836b))) (q (q (w 0x6d600087bd036a 0xb5c3cbca490fc5 0x28cc41089db0f7b 0x1d2447f893f0eae) (w 0x6c0da88930992 0x4401815f005e 0x1c0435981a0836b 0x1aac05382b702c6)) (q (w 0x2dec33c8a4f0db6 0xdf409183430682 0x6ec3f188371a1a 0x290441088a9038e) (w 0x29e07f80f111ce 0x1b7a0b1c4f50935 0x29e08a80e7014e 0xa5a0d0c0010036))))))) (q (q (q (q (q (q (w 0x20841d4851705e6 0xa5e000801b1482 0x15c18d8257074d 0x18dc2ed85e70c3e) (w 0x343419f867509d2 0x68414b81bb106e 0x6c4738a411042 0x4540af8001005e)) (q (w 0x25cc47641a18752 0x13ac4f3872b0b46 0x45436f429789de 0xdd45d742b781ce) (w 0x48c527884f04ca 0x71c0dd87e3106e 0x3f407f8821056e 0x4454801b01e2))) (q (q (w 0x134215bc1a1022a 0x5cc0818d1d007a 0x6c36f8a411042 0x68408a863d0002) (w 0x13a42c6890e807b 0x24fc3c784c10ba2 0x12bc28487590eba 0x20840e387e30592)) (q (w 0x68415b803d1482 0x57c017801b0002 0x1b7c0e48820807b 0x20f20d0c0e701fa) (w 0x1f8c15bc93f0eb2 0x20840e68a3309e2 0x40108b310937 0xd4c1c98ae68d57)))) (q (q (q (w 0x15260e1854906c6 0x45401e86ab1125 0x57c017801b036a 0x1b7201ec0011006) (w 0x288c1318b6f050a 0x18ec309861f0b2a 0x19d20dac8a90c6e 0x6d427489d3014e)) (q (w 0x2dec19f83430682 0x1b3441b8d0d06fa 0x6c31e8a411042 0xf4464815f005e) (w 0x4aa355c0011006 0x21c347412b825a 0x1bbc10a87d70542 0x1a3e1b68447109e))) (q (q (w 0x1654279871310cd 0x186c347894f0c6e 0x2082095c12b0bf2 0x239c095868f9482) (w 0x57c017801b0d56 0x401e88c91006 0x140c2538c60807b 0x126c58b412b937e)) (q (w 0xf444986ab8042 0x4017801b1006 0x24bc320403d82be 0x175411f85a70946) (w 0x243408f8d1b0912 0x6c45486b381ee 0x2e0a40fc03d0002 0x122416f8cd5042a))))) (q (q (q (q (w 0x194c27e890d022a 0x186c2fc8b770746 0x22a4017881f11ce 0x6c01e80f702be) (w 0x34e441b44898002 0xf407b8489103f 0xc0a244c0010036 0x265449f8b65110e)) (q (w 0x210e1da8703106b 0x164c1f7832d0c65 0x10de21b84c2865b 0xf400084890d09) (w 0x13c415b44898036 0x1f8c41082b79466 0x211e58b81c5037e 0x21f658b861b13d5))) (q (q (w 0x2c5c0e582930fc5 0x211c41b811d0e62 0x13c4548473181ee 0x12243988892908f) (w 0x6c000815f007a 0x12ac3ee403d805e 0x4b4055890b116e 0xf4017865d0036)) (q (w 0x2a043a4893f01ce 0x1ff20afc4c90e9a 0xf3c01e815f142e 0x10345b8890682bf) (w 0xe46568b890632 0x1e140458ce103e6 0x87442881311a5e 0x57c07287fd0156)))) (q (q (q (w 0x6c1798517051e 0x1e3c1e7802f0cba 0xf42fa84c90e9a 0x242c05587dc82bf) (w 0x1d343bc812d03be 0x170a255c74f0f8a 0x8746a380d30262 0x2c8c3c245c38156)) (q (w 0x161409981310416 0x2442e187fd035a 0x2e9c3e4896909a6 0x6c179815f0956) (w 0x39c017803d0cba 0x1d3c3e2874d0ef2 0x100c422415f8992 0x181c25483e314e2))) (q (q (w 0x27ca2e1c517105e 0x181e1be89d51966 0x189c418855902a5 0x20bc2e1808d038e) (w 0x57c07288090f9a 0x3f407383cf0bea 0x2a043a4893f0036 0x23fc3ab8a490e9a)) (q (w 0x1c2c3a787c50c0e 0x170e01e84c90ea2 0x181c2e1815f0fd5 0x1d5c3a8870b1492) (w 0x13243a787c511fe 0x159425d842c82bf 0x33bc1fb88890952 0x1d5c0af87f31022)))))) (q (q (q (q (q (w 0x13243a688ff1502 0xf3c017803d0cc6 0x57e00d80fd01ce 0x23fc25587571491) (w 0x66c666804b098a 0x2ac419442d81ce 0x30222e1c82f0c4e 0x19e436d85a90572)) (q (w 0x343409183430682 0x10b407285c28c0f 0x1ff2216c1150bea 0x1f142c2842d0156) (w 0x13143a6874f0ef2 0x181c666804b0092 0xf3c017803d0cba 0x45400d80ff01e2))) (q (q (w 0x1a5c444442d82be 0x17d405580e5111a 0x45421687cd8fe6 0xf432e866302be) (w 0x7d45e8415f805e 0xf8c2ac8830885b 0x2116096882f0c4e 0x27541bf834310e5)) (q (w 0x1da2439cd0d06fa 0x1d1c08182d319d6 0x1e74055881b0fba 0x21140d685c30956) (w 0x1ff2255c5f501ca 0x1fe4269862715da 0x82c2c287fc908b 0x6ac01a8ce119a2)))) (q (q (q (w 0x4cc09887850106 0x6b43fe4083837a 0x1f2442280830c0a 0x1de425587e90fd6) (w 0x21cc3a787c50e9a 0xbc01e865d1492 0x13bc27884e9079e 0x1d4435b8ac909d6)) (q (w 0x1d3c3e288ff0eae 0x13243a4893f0986 0x2aa041c15f0036 0x189c446869b0f32) (w 0x17d40728889159e 0x1d2449f80830fe6 0xf432e86630992 0x27da041c15f005e))) (q (q (w 0x3345ee8d1b00e2 0x13c0a9876900be 0x39432e80ab116e 0x1d1c0dd85f5005e) (w 0x9c45e840cd807a 0x40c3b481ab99d6 0x22dc3a384a9019a 0x1974055879d1036)) (q (w 0xf42fa802f01ca 0xbbc23a8ab4819b 0x24e43aa84af0592 0x11d63a381bb009e) (w 0x11d408181ab0ea9 0x1a5c40b879d0e8e 0x6c52080cd0b42 0x33601e85f501ca))))) (q (q (q (q (w 0x1b741f587810b11 0x14245b784a30cf6 0x1cf43ab87890986 0xd0c1a084ef18c2) (w 0x48c0908d1b0cea 0x6ae00d8d0d06fa 0x197407280cd0b85 0x33601e85f5005e)) (q (w 0x12bc16483e51491 0x348c0b2819488eb 0x32c0f984b10f0a 0x2741698077048e) (w 0x11d43e481bd0122 0x1e743fe836d0b42 0x1fa43f588450156 0xf4017865d019a))) (q (q (w 0x6ac00d8a41079e 0x20c08a815f079e 0x198c04181150f9a 0x1de017803d0cba) (w 0xffc49f87cb0979 0x28343ac88490806 0x39446084a90a12 0xbc32e801b0bea)) (q (w 0x21245b24083807a 0x3362848a0d0eb2 0x3320d5c5950901 0x230425483cf0106) (w 0x1dc40385f501ca 0x20e01e802f0cba 0x454055890111ad 0x39446084a90106)))) (q (q (q (w 0x197403b88070bea 0x136203bc03d005e 0x111c04d8c710412 0x64c0c8862f06da) (w 0x6f40b18cf702d2 0x20e0488be31a46 0x1064066c4d312d1 0x2f2240c13702c7)) (q (w 0x1d5c49f86e30fea 0x346c25485090eb2 0x16141088962817b 0x2dbc25186c70e1a) (w 0x1d642628509082a 0x24fc47f89bd1226 0xdec19742118e7a 0x1d8c1a08a8f0957))) (q (q (w 0x1a9c41a80251226 0x7c0a1869f0d3a 0x1acc10884c30f52 0x47c05e8d1b0456) (w 0x1dc07b890d0232 0x247c3fa42118036 0x6c10884d987a6 0x1f9c4d1879c8423)) (q (w 0x17c24e84af1076 0x50c2848115023a 0x24fc3538759027a 0x24424a45898e8a) (w 0x12bc3f381bd05a6 0x23fc69b4495893a 0x14243b187570d4e 0x20ec46b879d092a)))))))) (q (q (q (q (q (q (q (w 0x243408a811d0156 0x12561ef88c11162 0x13bc24a811f1219 0x58c2c484c30982) (w 0x197468d8211104a 0x3dc09b803d005e 0x58e00d80771482 0x45405581df1119)) (q (w 0x23fc4de89130992 0x198c32e896d0423 0x40b18937007a 0xe6457d4495805e) (w 0x98c4838ac10c3e 0xb345b88209088e 0x1814668824505a6 0x10ec446803b081a))) (q (q (w 0x1f5402f8517051e 0x1274257813b05a2 0x221409b82f3092a 0x12044448a411022) (w 0x130c1ef87570d3a 0x1cf426084eb09de 0x58c00089370422 0xf401786630cba)) (q (w 0xee00d807701ee 0xdb41f581ab1115 0x22343ce81ad13f6 0x47c08e80ab105a) (w 0x13bc275803b022a 0x1cf426184c109d2 0x221407b865d0422 0x449b8a411022)))) (q (q (q (w 0xbc331801b00ee 0xf2017c03d02c6 0x250a01dc02f16b2 0x1d243a6893f1502) (w 0xbc5ac407787c6 0x46408f80bc8277 0x2eda0d5c90d02c7 0x47409e42119a42)) (q (w 0x10545c2872a851f 0x1d243ac82d1898a 0x165427e85868733 0x111c31b86351a46) (w 0x348c19644958c36 0x320c27d84fd19ee 0xe962f88495074a 0x209224ac4f5197d))) (q (q (w 0xf8c4cd45879362 0x2664260458983c6 0x18d6673881a8b87 0x138c55e4697902e) (w 0x185439544e3855a 0x131c3a481250e66 0x77a092c50f0992 0x26f448984c9022a)) (q (w 0x1cac2d641df91fe 0x250230ac5d505c6 0x108c281469b8096 0x1d642b2442389d2) (w 0x2d44001893f13ce 0x183403b84c50806 0x1302363c3e30952 0x209c1c5417982f2))))) (q (q (q (q (w 0x1e662c6879e8e67 0x16264cf85d70b11 0x186c329849716cd 0x1f3631388788ca7) (w 0xf742f585e91449 0x198c07287f28bd3 0x24fc51047f596b2 0x222c3638acf108b)) (q (w 0x212644484a9079e 0x16545448bcd0a55 0x125c0d9818302ca 0x4b428985b70932) (w 0x104c1538abc8367 0x13c40bc48738b7a 0x6cc439488781fa 0xc5c1cf8ada8367))) (q (q (w 0x4b40d9822718ea 0x179c30f8c2a8367 0x2d8464980709203 0x1d3c54087c514c2) (w 0x244c64949058e9a 0x15944fa875703de 0x2414265800313ce 0x7be254833701e2)) (q (w 0x14bc14080270405 0x13a41ef81990c72 0x24040f7817909c2 0x264c43985b7088e) (w 0x167c289815300be 0x1f520f7cc7d0366 0x123c3ab833b19fa 0x132443988ff0932)))) (q (q (q (w 0x222408a87a1025e 0x2b6c63a433b98fa 0x40c101876104ae 0x123e28985af0212) (w 0x6cc416833b03dd 0x221c408848f079e 0x223442c884918fa 0x1fd449288890c4e)) (q (w 0x198c49187f310de 0x34620f7c13b16b2 0x1f543ae82c70f1e 0x20440f781c719de) (w 0x212463e859f110e 0x1fd44448627111a 0x198c42c87f310de 0x7be5ac89250276))) (q (q (w 0x71c5ee806b0fa9 0x19ac408810b16be 0x28fc0ea84e909e2 0x222425488591116) (w 0x171463a89848677 0x5ec58d87a115b6 0x339c19d8c7d05ce 0x222219dc6631246)) (q (w 0x2234313848f81ca 0x198c3f981ef0676 0x17d45ac89250276 0xcee42a863683df) (w 0x2b243a784e90f8a 0x78c14a44cb8992 0x1f1c61b87be852b 0x18ec309858d0c82)))))) (q (q (q (q (q (w 0x3dc14a84e90c6e 0x187c5c386be852b 0xf2436182cf05aa 0x2924477830a8793) (w 0x1ea448e89fa8cd7 0x346c33a8bb909de 0x198c30547a181ee 0x1fd62eb899e8cc7)) (q (w 0x16222bdc57b0991 0x15ea2c4c1e307c6 0x46429f4849823a 0x1dbc3cf4855823e) (w 0x24063a287410dda 0x1d1437682b30f69 0x211c5198285023e 0x211e68389188567))) (q (q (w 0x1e62471c4dd11c5 0x1d2431d86ed0eda 0x2b2426484e90ea2 0x1b6c2d482948f33) (w 0xb84583892d0cf2 0x1dbc53f83030bae 0x78c3a287410dda 0x3dc3cc8119023e)) (q (w 0x22942d38294920b 0x3dc3cc8885120a 0xe7c405854e852b 0x204444684470446) (w 0x22941fe8407022a 0x1d0c26284c91466 0xc0c37286eb11fe 0x21640f18295067e)))) (q (q (q (w 0x4ec69c882d110a 0xa5634981ef01ee 0x31f43098aa11119 0x1d3c2cf86370f8a) (w 0x2b2426484cb09d2 0x59447a440781ee 0x2f340de80b30146 0x134c219843519da)) (q (w 0x18242968d2b1722 0x178c6388c7508da 0x29e2051c62b0c3a 0x33b4695827b04e2) (w 0x14b4219843508da 0x100444486090a56 0xc2c3ea80a3111a 0x13041fe87450d4e))) (q (q (w 0x4dc274862b14a2 0x34e441682f310b2 0x162a051c5e301ee 0x12340b288891826) (w 0x6dc0d885ad0802 0xa6c4088a03111a 0x2d452087d50446 0x98c5c8866b0642)) (q (w 0x18ec2ca8593195a 0x184c30e861f0146 0x34e441688590bce 0x28e203811501ee) (w 0x18dc05ac4e90ce9 0x7bc07b813b0146 0x28e34982951116 0x15ec37c8061016d))))) (q (q (q (q (w 0x123460840b781ee 0x6dc0d8829b09fe 0x2c405b81150642 0x280c2238285073e) (w 0x19ac52087d51022 0x221442c85e70c3a 0x3dc69c882d0c7a 0x2642824407867e)) (q (w 0x1a3414284471022 0x1d64527830b0f6a 0x78435386ed0d62 0x24fc08f811903ba) (w 0x130456489970e8a 0x3dc44284e90c62 0x20d43c54099867e 0xabc2d086270b96))) (q (q (w 0x123463e80c7111a 0x61c0b48b91092e 0x47c08c81b70362 0xa1405880b7022a) (w 0x1f544088a03088e 0x164c3358cad1482 0x264319858d0b2a 0x222c051833f080e)) (q (w 0x20b44428859052a 0x7bc07b813b1a72 0x2e3c3cf40998d26 0x24fc3b687c50986) (w 0x1d3c03280610dda 0x13242bd87510e92 0x293c37940a381ee 0x9bc17083eb0696)))) (q (q (q (w 0xc0c53f84c30f3e 0x1efc376893f0eda 0x2de0f180f70f8e 0x1904446859f107d) (w 0xa562f186131542 0x17242ea8aaf0f29 0x22942d384a30c82 0x28c0f180f71202)) (q (w 0x229423d84fe8697 0x6dc0d8874302d2 0xc0c1cf80b10dd6 0x163431c833f088e) (w 0xa5434084e90696 0x45408f8119016e 0x18f444281e30146 0x19ac50187d51022))) (q (q (w 0x34e44168a4110b2 0x1a4c0f780f70276 0xc9c35481608147 0xb8c06a870f05fe) (w 0x24fc26187a907da 0x1d24036806500c2 0x1be427784eb0ea2 0x34e456484c90af6)) (q (w 0x28ac26140b781ee 0x189414a87bf127e 0x3dc05a40d58bc6 0x1a9c0a1416183de) (w 0xa1c1c1429581ee 0x16144b185cb0c2e 0x1c3437e85a11542 0x1314595807113ce))))))) (q (q (q (q (q (q (w 0x1d443be87950f8e 0xa5427584ef110a 0x130c27784eb0d5e 0x47c07b8d390982) (w 0x221452080b70232 0x1ddc032829480e3 0x1314595868113ce 0x1cf43a088ff0f1e)) (q (w 0x290405b80710e8a 0x21465c4071910a 0xa6c313863f1112 0x31f406180c7111a) (w 0x61427f8497091a 0x6dc0d8818702d2 0x111c1b6839f0162 0x584038858d0c72))) (q (q (w 0x222c05b811501aa 0x19ac3ea8a030146 0x20b404c8a411022 0x221442c863d1a72) (w 0x4ec0f780f705e6 0x323444640718d26 0x1bbc37485b50ede 0xcfc223836d0606)) (q (w 0x130440884e90c6e 0x265c2c689011466 0x18ca04cc61b03c6 0xa242748cdf0b26) (w 0x186c69c8ac9105a 0x265c2368cca8147 0x337c2c986330163 0x28c08e882d0512)))) (q (q (q (w 0x225c30d80991116 0x1a4c42c8071124a 0x1c609d81ef01ee 0x223204cc6ed0605) (w 0x1f145508641192a 0x5fa051c4c90e9e 0x10545c280610946 0x1a9c07a81410a12)) (q (w 0x132447f87570ea2 0x39c0798c4c82c3 0x21bc0f7890d030b 0x1d820c3c69300e2) (w 0x223440882271462 0x7f4445868317da 0x14ec1058a5b1586 0x2c7c18e8373195a))) (q (q (w 0x61c08a82e716ae 0x7bc0c28d39105a 0x2494349807110de 0x223a038c5f516b2) (w 0x2672038c0710cc6 0x17d4038418787c6 0x15e4607888880e3 0x19520f7c07110b2)) (q (w 0xa1e28980ab025e 0x394444856b1116 0x7be31e807103de 0x7bc446855f091d) (w 0x7be33187f300e2 0x7bc144c9250c15 0xa5657d826283df 0x138a0c1c4970305))))) (q (q (q (q (w 0x9ec06343278446 0x12642588ced1672 0x1254638852d0b6e 0x16f2063c5130c5a) (w 0x32b419381838306 0x3540638975064f 0x1f545018c7d022a 0x222444580b7105a)) (q (w 0x15e42b68d390cd6 0x18f4442807110b2 0x290440880f705e6 0x18f444c80aa818f) (w 0x2a3a063c0c701ee 0x182a06ac2df165e 0x7bc331888d018e 0x2f0465e8242818f))) (q (q (w 0xc0426181db003a 0x174c49f87790f8a 0x1d3c02f84ef0baa 0x1be405187490e9a) (w 0x2214264857b1592 0x7644585a101ee 0xdcc26187bb0c8d 0x17ac299831b07be)) (q (w 0x1e7405d81f50b2a 0x34e4416801d022a 0x21642d081ef01ee 0x31c2aa888b0ac2) (w 0x274a00ec66300e2 0x289a051c5170bca 0x1154478861f183e 0x7f42de8cad04c6)))) (q (q (q (w 0x14ec52d851318fa 0x28a063c2e71082 0x15b442c84ed022a 0x20b426980c71116) (w 0x1c40c28d390c1e 0x21bc31e81ef026e 0x28e331888d003a 0x14bc299862f1615)) (q (w 0x7e41b7860f086a 0x2164444888b0c16 0x28c2b0855f0aaa 0x198c038801d10de) (w 0x744928b58803b 0x1fbc267885e803b 0x28e13c820280e3 0x223a00ec5f50039))) (q (q (w 0x2ac200ec01d0d26 0x1ee2063c0ff03ae 0x253c48c847309ba 0x356432985b50a4e) (w 0x616413838b16ce 0x14ac018862d0331 0x15c463040318a5e 0x1d643ab84e9127e)) (q (w 0x9dc5bd85090c76 0xdcc61384af04ca 0x276c34c83c70fc6 0x310a0ebc68f0392) (w 0x7be410841f01fa 0xd2e1b18365184e 0x30b20ebc8d303ae 0x149c43383c509ba)))))) (q (q (q (q (q (w 0xe4442981c3039a 0x75c473871704c2 0x234c40183cf0bf6 0x75e00e8001007a) (w 0x51418e82271155 0x2efc173810d020a 0x21fc1af869516c6 0x234c401803d03ae)) (q (w 0x75e28b801d0002 0x7241c1c4f11041 0x17dc0c241f783ee 0xfb66628c26830b) (w 0x20840e489db078e 0x144c401834b1482 0x446981d71192 0x42c584434b803a))) (q (q (w 0xfbc69544078392 0x1f5c53244338a56 0xb9c2fd817b091b 0xd7c20384330b2a) (w 0x200c45e834b10fe 0x234c0eb88c90a26 0x55a1a5c001003a 0x10ce0738757176a)) (q (w 0x1afc27481790a06 0xd944ed83c7053a 0x7dc44384a91042 0x1232247c41909a2) (w 0x2f142fd817b03fa 0xd2c247887f05ce 0x234c0eb88c91006 0xf320ebc01d0002)))) (q (q (q (w 0x1a1a5c3c707da 0xd8c2938c271622 0x35521a5c5130696 0x89c17788ab0112) (w 0x2262fd83170636 0x128c1f6c5a912dd 0xdfc4df864707ce 0x1d5c3e284bd0a06)) (q (w 0x1d2447f874f127e 0xfac3fa80c6891b 0x169c2ff40c781fe 0xdfc32386450b52) (w 0x4b4044868e891f 0x26c3cb4495871e 0x1d5c4e984e90332 0x1f5c264810911fe))) (q (q (w 0x29044108089022a 0x110c2228210892f 0x84607f800318f2 0x244c3b789bf091d) (w 0x842221c73d0e82 0x130407684c501e2 0x81c1414211891a 0x1f8c680809d0212)) (q (w 0x2cac55a858d058e 0x1c3408a85a70946 0x27b407684c50992 0x1dac3c4848f0f82) (w 0x84427784eb18c2 0xef461382650886 0x2904410849706e6 0x22f44698495106e))))) (q (q (q (q (w 0x21a40f1851705e6 0x126a103c001007a 0xd940f742118392 0xc20f7c3b906c6) (w 0x4aa018c3f30212 0x1cf449f89130eb2 0x40c0ba412b897a 0x18e40cc81950c3a)) (q (w 0x9ec1ef812b09d2 0x9942ca8a890a56 0x2241b98c27070e 0x290441080310fae) (w 0x81c24a88c90a26 0x200c1e7821103de 0x22f40eb893711a6 0x1a6a0bac001003a))) (q (q (w 0x131426485cf019e 0x23fc3c784c107d6 0x1d5c3ae893f0cfe 0x20820f7c5030eb2) (w 0x81e27484f10586 0x2de40f7c4af03dd 0x54a13dc001055e 0xb1c0f7428380fa)) (q (w 0x76c22184c083df 0x20dc5df8bc501ce 0xd7c1e183731532 0x401e8517040e) (w 0x9ec0f787e3039a 0x21a428b8ad7040e 0x7be1af8001007a 0x9ee4e98115164d)))) (q (q (q (w 0xb0e2898543184e 0x98c20782250a9d 0xc42f082e91156 0x208447e81c912e2) (w 0x144c2a182c309e2 0x21fc1af81ef1192 0x200c1e788bd02ea 0x740eb893711a6)) (q (w 0x313c0ad41758002 0x1384306805f00ee 0x7be25486c707c6 0x8962b2843302f1) (w 0xb0e2648115083d 0x66403583df0a51 0x9c413a8b790a62 0x9d61b282590b2a))) (q (q (w 0x16343f182cf0f05 0x1e3c3ab85d119fa 0xabc254874d11fe 0x21a41de82750586) (w 0x144c4438821007a 0x234c1e781ef1192 0x13440fb822509d2 0x75c49b81750832)) (q (w 0x9d600e80011006 0x1f8c04e8ba50331 0x18e43ab861d19fa 0xe1c132859518c2) (w 0xf0c1b98c27071e 0x13a427784eb04ea 0xd940f788c9044a 0xf3c0fb88871042))))))))) (q (q (q (q (q (q (q (q (w 0x134400089371006 0x740eb81750832 0x145c10381d483df 0x315410088aa840f) (w 0x2084085835b12e2 0xd7c000822509e2 0x2084278827a844b 0x232411281c9077e)) (q (w 0x13440f7887f040e 0x234c0eb81750832 0x74000803d1006 0x16fc649870c82eb) (w 0x75e28184a7000a 0x7be29583490a5d 0x21a2103c4c307be 0x200c108856d162e))) (q (q (w 0xd2c4644225803a 0x200c0ba8211044a 0x75a112c01d11a6 0x12c47f89130eb2) (w 0x29d4564873d127e 0x18620ebc0fd1466 0x9d604985fb043a 0x22f4469856d10d2)) (q (w 0x55c21a815284f7 0x75e27881d68587 0x13bc2758c610e79 0x994073812b0986) (w 0xdcc61383df0586 0x1f5c302808903de 0x75c41083650062 0x84413d88c90a26)))) (q (q (q (w 0x200c0ba83cf044a 0x7445e82f311a6 0x126c57c412b8c7a 0x2e044348803072a) (w 0x24dc473801d030a 0x7446981750256 0x56c03d853c8257 0x21a441089e90fae)) (q (w 0x13441088579110e 0x4ac20c801d1006 0x5141a5407b82ea 0x150c6138bbf164e) (w 0x454276412b8a26 0x2e044348315028b 0x20841af84f10256 0x14ba095c803080e))) (q (q (w 0x2c9a112c3f30402 0x8942a18c270fae 0x22f45c088d30a26 0xb1e10f88aa84f7) (w 0xe045df810d020a 0x4ac32f827b10d2 0x21fc4698175117a 0x4ae00e880300f6)) (q (w 0x144c65481f90b5d 0x15e42b588691192 0xd7c095827b8832 0x74469807b10fe) (w 0x15dc3f7407b82ea 0xb2e16583c48257 0xd9418ac0d3184e 0x75c3f443498c7a))))) (q (q (q (q (w 0x1fec28980bb0692 0x1ff409583cf0ad2 0x253a1a4c17500f6 0x2d2429384dd171a) (w 0x2d9c6ac86530b6a 0x15a43fd88270716 0x1ff41a488070bee 0x1c721a4c07b02ea)) (q (w 0x9ae260826b0006 0x13ac38684830675 0x12c13584e909de 0x244c3af84c50992) (w 0x1e8c3d6893f11fe 0x1ec1e786030f4a 0xd2e60b8a328677 0x217a1adc5771871))) (q (q (w 0x15dc40643b98aee 0x1bb425f852e877f 0x180c4dd87af07be 0xcfc1b283bf01fa) (w 0x5d41ad85130676 0xbb4672443380f6 0x87412287390776 0x1ce412243af875e)) (q (w 0x110e0eb88168777 0xd9442683bb0126 0x10cc19d836306a6 0xcee1a48175079e) (w 0x206a219c57710c5 0x10cc01084459482 0xd2403d81750676 0x12362bb886c8677)))) (q (q (q (w 0x5400783d703dd 0x2d9c32984dd0026 0x24644a784730e66 0xd6c289848d0bee) (w 0x562da8d58801f 0xd6c24687330a4e 0x290440c400f801e 0x123e52c83950ad2)) (q (w 0x8652080211049 0x24645b384dd10cd 0x8424ac5f70e66 0x152424a40218a92) (w 0x86010848e892b 0x17dc247c5b50a99 0x82404985131182 0x21346988241048a))) (q (q (w 0xd8c1a985270e72 0x86179800f0042 0x15dc43183950889 0xd2419d802111ae) (w 0x215a010c07b02ea 0x39c5df42098aee 0x12c0028c788677 0x13242818023019e)) (q (w 0x1d7c57884c1098a 0x1e8c3d6893f11fe 0xefc27886030f4a 0xf3c0958209080e) (w 0x8e010807b02ea 0x5d4011835f0411 0xc52011c02100f6 0x18f44eb85130176)))))) (q (q (q (q (q (w 0x1ce44268240862b 0x144c1a781f90176 0x19d407388da8483 0xd262b4881909e2) (w 0xc5412089a1080e 0x5d4011802100f6 0x21d404983ba862b 0xd4c1af884d0fe2)) (q (w 0x84011831506c6 0x218c1c083488047 0x22dc43c84070aee 0x1ec0ba80230ffa) (w 0x70c66040238042 0x24a422d8b670ca6 0xd6c24687330bee 0x275a0e1c433001e))) (q (q (w 0x296218ac883092a 0x52e18a82410296 0x21e41c085691185 0x24c1224315916e) (w 0xd7c39c884d10ea 0xc540a5836306a6 0x8401182e50386 0x107a010c07b02ea)) (q (w 0x82011cc270252 0x8603d81750aea 0x7bc1ef8b7f0585 0x203408a81c90062) (w 0x23fc2bb834b0992 0x180c3d287a3127e 0x52e1ad83b905e6 0x33c07d804b08a1)))) (q (q (q (w 0x130426284c90a06 0x1eb449f88ff0ebe 0x33e27887a50f46 0x25c408a82830e75) (w 0x203426481c90216 0x180c3d180cf11fe 0x52c10482250aee 0x33e1ad83b90a26)) (q (w 0xd8c1af862f1955 0x4ac2198513019e 0x1ec0ba83cf06b6 0x37c69740cf8042) (w 0x181461383190202 0x3372080c5fb043a 0x197c080412b87e6 0x844d085130176))) (q (q (w 0x33c3fc817500f6 0x52e13a8a5c8203 0x13a4316893f1459 0x37426481930e92) (w 0x37608186df022a 0x37468983d919e5 0x64e0e4812b0a26 0x64c6898023002d)) (q (w 0x144c05d812b03ae 0x3746898754802f 0x75c40b81c913d2 0x52c289801709a2) (w 0x4543024017803a 0x203c27889d30047 0x5c43a89d70326 0x1d9a00bc65f003a))))) (q (q (q (q (w 0x374699414b8206 0x144c095865f0392 0x3741a5882481bb 0x5c460888314b2) (w 0x1d4a00bc65f003a 0xc2410f81050ad2 0xeea06eca5d14f6 0x37417481c3909a)) (q (w 0x90452e8093139e 0x1ec1e78101002e 0x5d406780210cbe 0x40c09486de802f) (w 0x13240f687dc81bb 0x5cc123811505ae 0x344c06e876903f6 0x21e40eb881b0392))) (q (q (w 0x235c04988c318ba 0xf3c3fe88b70ad2 0x1fa40eb87f081bb 0x21d2080c3cf100e) (w 0x40404988c10886 0xd941af884d048a 0x5c1b183c106a6 0xf3c00e80cf01ba)) (q (w 0x8432f807b02ea 0x5e0ba807b0aea 0x15dc4328093075d 0x236400088cf0ffe) (w 0x8600b88b9003a 0x21ec51981931039 0x23143df8241127e 0x15dc2b4846110ca)))) (q (q (q (w 0x1ffc010865f11c2 0x7446c8001119e 0x70a010c0171172 0x15dc432407b8126) (w 0x841b1835300f6 0x446787ff1172 0x15d400e801711b2 0x7400b88d90002)) (q (w 0xabc16e87e2802f 0x77c1e686990f12 0x8640185a10422 0x194c61e82a10b75) (w 0x239c1c885f9078a 0x10f2010c5350042 0x2da402d814d0fda 0xb9c5df8b630d2a))) (q (q (w 0x294c16d407b80fa 0xf141e38317039a 0x22ac03d81fd184e 0x2f1408681050fae) (w 0x137432b407b977e 0x7341e284f905b6 0x8403d887e80fb 0x22f440188d9007a)) (q (w 0xe04355887e8043 0x158443485551192 0x22f440180170042 0x315c2e74021803a) (w 0x1314157823d07fa 0xc5c0d683c313c2 0x168429a812d071e 0x1b5203dc1df0f12))))))) (q (q (q (q (q (q (w 0x1f145928c9306fe 0x131c3a6874f0ef2 0x141a067c50f0992 0x48c090867b052e) (w 0x163c03d8837019e 0x24b4195852107be 0x232428781e31396 0x236401e88690b42)) (q (w 0x1dac3ab873d0422 0x1774534407b83be 0x258c018820b06e6 0x1de43e287d70b0a) (w 0xc63a6874f035a 0x54c21d80e71515 0x27842e7823d093a 0x33e1e18317055e))) (q (q (w 0xf7c31c85e303dd 0x42426084c309d2 0x3404613859501ce 0x13241fe8115019e) (w 0x168429a8031098a 0x1e2439e88d9007a 0x317c613403183be 0xc43f140cf877a)) (q (w 0x28cc410807b1492 0x8440ef873d0eae 0x22f440183cf05e6 0x208439e8a9c8063) (w 0x2efc19281df01ce 0xc6401803110fe 0x258c1b987bd0785 0x23fc3a787570f8a)))) (q (q (q (w 0x14f4378407b8422 0x1ec26481150342 0x23241c0887f1a26 0xc42b0855510d2) (w 0x200c45e8021126e 0x2010c017003a 0x5c01080318aba 0x21fc1b2868e8043)) (q (w 0x74010807b86be 0x189a010c0170062 0x14cc46440318ace 0x13a44fa8ab307be) (w 0x2de431d806b095a 0x309c12c827104ee 0x159c0fb83c7079a 0x21a42af803c81bb))) (q (q (w 0x8400b80dd0203 0x37600e880311b2 0x145c1f18b4b16d1 0x1f2086c5670456) (w 0x116c413873308e6 0xc4473894f1232 0x101c115810d1192 0x21a42af801a80fb)) (q (w 0x5c06e887f00fa 0x7440188d90042 0x1ac25689f680fb 0x100461383cb16f2) (w 0x40443f81f70ace 0x1f41b1835306be 0x200c46c8021002e 0xaa449b407d803a))))) (q (q (q (q (w 0x1f6010801700fa 0x8403e85630001 0x6fc40f4017802e 0x59c30f874a8043) (w 0x34e4335883716f2 0x13044d9879e80fb 0x3764ca893f0eda 0x40607b80210d1d)) (q (w 0x1f8c3a286a70615 0x34e441b81c51466 0x43607b80211042 0x1f8c41b80691091) (w 0x4341e38699071e 0x43600e801701ee 0x21a400b801d0e61 0x30a086c01d021a))) (q (q (w 0xe3c41b414d8166 0x2a4408a811d164e 0x5c00e8b6909d2 0x1f8406b841e82eb) (w 0x741e38021177e 0x207a010c017026e 0x144c2a180210726 0xcec00e801702ea)) (q (w 0x74086887f11a6 0x309c67240218456 0x5d6173821d1306 0x43443f802110d2) (w 0x7403d801d11a6 0xd8c1c580148043 0x88c14a40158a4e 0xf0a086c5fb0642)))) (q (q (q (w 0x208441b838f00fa 0x3dc52081011a72 0x1f600e801710fe 0x1f8c0e28b791531) (w 0x59c0b881108203 0xba419e8a7b0612 0x20dc080861f0712 0x40609b8d390cd6)) (q (w 0x5c61c780ad164d 0x1f4080c33b0201 0x18620c9c01d002e 0x3dc2fd821d0bbe) (w 0x8c26487510d4e 0x21fa011c65f10d2 0x5c434802302ea 0x1ec0c94023803a))) (q (q (w 0x7446980210046 0x1f8c0e283c88043 0x232406e869f0616 0x253a011c39101ee) (w 0x20dc15180230b26 0x3dc1308847023a 0x85c2aa88c88047 0xfac33d82968327)) (q (w 0x158428781e3133e 0x346c21084368343 0xf432185550cea 0x21fc07b807d10d2) (w 0x7401088d9002e 0x21a40c9803c80fb 0x236400b807d0202 0x8600e88bd0042)))))) (q (q (q (q (q (w 0x8203ec8991355 0x1902010c01d00f6 0x13141f484eb0562 0x244c3d484c10baa) (w 0x1e8c49f802511fe 0x323c30189bb0f4a 0xf4c1e8893280f7 0x64e2f388c68203)) (q (w 0x2007c00f0865 0x6457941ad8aee 0x7bc231811f0232 0x23fc1ef84c10992) (w 0x1e943d189bb127e 0x10cc30180f70a26 0x442d885710c2 0x34c1c682ca837f))) (q (q (w 0x4dc07b8ba710f2 0x2bcc35389508387 0x46430189bb0f5e 0x13bc48681c5823e) (w 0x15a40e181010cea 0x6fc31e80010aba 0x40600085690aba 0x8942a18c2718f5)) (q (w 0x144c2fd8bbf05ce 0x75e42f88610866 0x75c65381751185 0x42b4855d0202) (w 0x22643024101835a 0x3c43e88d70386 0x42b4855d026e 0x296412088d6801f)))) (q (q (q (w 0x4dc00781d710fa 0x3e00085690aba 0x3a0e1c4df0971 0x5c01081ad0202) (w 0x215c1a5880c801f 0x404613807c8203 0xd9452683630a4e 0x8400781ad06be)) (q (w 0x15740df400f802e 0x6b4000835b0a2e 0x4062b4800080fb 0x103c1ec82ef0631) (w 0x33cc2fd821d071a 0x157443c812b01a6 0x3dc5d38875037f 0x14dc03d41ed826e))) (q (q (w 0x46401285d50c82 0x13242628461023e 0x23fc3d28c8f0002 0x1ee30187a31226) (w 0x1ec43a81bf13ad 0x40403e800103da 0x3c32f8021002e 0x1f6080802080f7)) (q (w 0x230a080c55d03ad 0x329c0ba81bf8aba 0x1ec0d6807d0202 0x181203ec0210002) (w 0x180c3d188ff189e 0x4246855d11ae 0x3e007865f0042 0x3c03d835f00f9))))) (q (q (q (q (w 0x862b98588801f 0x215203dc5750001 0x15e42bd84e1066e 0x5e427584a900da) (w 0x15ac0b1851c80fb 0x3dc03e8869007a 0x7446c88a910fe 0x3c03d800f002e)) (q (w 0x5c4424883680fb 0x234c173833b14f6 0xd7c03685790c4e 0x58e2af88d28203) (w 0x404434803d04f6 0x3c00b801d11b2 0x3c03d807d06be 0x149c159882080fb))) (q (q (w 0x159c011833f06ca 0x84464818511a6 0x21fc07b88a911b2 0x21f400a81628047) (w 0x4dc0118869007a 0x62c56c401591b2 0xd7c5df8b3b0e2e 0x24dc47380151252)) (q (w 0x3c00b8137003a 0x3e007807b00fa 0xaac26482ef1ad1 0x17ec47f840f07b2) (w 0x33cc6a380d30256 0x180c4468a2f0f46 0x22242b4855d1116 0x224c000857710b2)))) (q (q (q (w 0x15d431e800f003a 0x3c00e88930002 0x2d9428d8302802b 0x5e3a887490dda) (w 0x17dc131884d091d 0x1ee1f78a1c8047 0xbc42f784b71722 0x1d8405d8ca30046)) (q (w 0x2c342fb85130256 0x15a42ae888b111a 0x222400a88970c36 0x42bb88590aea) (w 0x3e00e800f1126 0x562f180bb00ad 0x3e200eccad0219 0x74c13140578bf6))) (q (q (w 0x3e62ad8b3280fb 0x1d5c3a6877917ad 0x293c28f89fb14ce 0x7941f5899e8203) (w 0x47c08c84ef0202 0x156c4868d1b0cea 0xa8c5bb41018a1e 0x187427986388257)) (q (w 0x5c6161852a82c7 0x1d0c69282b516a1 0x5d61f185730e4e 0x13220c2cb4f0f69) (w 0x1340258a37158e 0xf3c1628a0718f2 0x22c44708266809b 0x15b4290418b91ae)))))))) (q (q (q (q (w 0x175c0c58bf10b1a 0x78c18185c30682 0x2d3c3a0876f0da6 0x62e26087450dda) (w 0xb8c0c5856d018d 0x552063c1e30b86 0x2ee43d44155825a 0x1f1c3df86a7127e)) (q (w 0x178c30984688317 0x1d1419f8098835b 0x2660f184c1018e 0x1a1a063c78b0b95) (w 0x18ec31b858d0c26 0x6bc0d4819083a7 0x6a633689f90a02 0xc36988ff0469))) (q (q (w 0x169c51485ce835f 0x15b4162804d0946 0x75e66684c8809b 0x15b45f8858d1201) (w 0xc0c19f8345104a 0x7963a286ed03c6 0x206416283450769 0x7963a2870b03ca)) (q (w 0x18ec06e858d018d 0x23dc64640c78ada 0xc841fe8c0681bb 0x5c6568223098a) (w 0x5e19f836d088e 0x3040b480b31729 0x166c04e8277032a 0xa7c16c40c1837a)))) (q (q (w 0x27c2cc80cb0186 0x3060de80c10966 0x98c2de809d0299 0x2e52061c1bd1816) (w 0xa842db80c90966 0x187c41f80c3055a 0x3040b186390bc6 0x34e441d40c9837a)) (q (w 0xb8c39b8a7e8197 0x235c309850f0342 0x32c06080c90c72 0x1a43f3868109d2) (w 0x2f4c19f805f00c2 0x22c446083a913ba 0x15b400782c511c2 0xc183c6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,1842008535035191302),(2,22951895119),(3,130857387729071),(4,1805979735667294212),(7,2072640),(9,119860593524871),(10,1139548709803335830),(11,344406633770564719027006919382109704855572),(13,92915846938676),(14,619039842045550389301536333974),(16,454903698095939604),(17,9408879933363091505321),(18,8458012414493703604840307800293382),(23,141298586435688),(24,69825901174825),(29,11342266472),(30,136350784110696),(31,9150400305009278091336),(35,9187343339352956584036),(38,172880392101534169815884115410839880744964),(39,6235715655576512004231),(41,113263121064073),(43,130857387212950),(45,135253286338695),(56,9187455922190305001496),(57,178283314408939000453610389508),(59,6957128968776649368646289719836725),(61,1139536614974398665),(62,75564874335434732050047133),(65,23478191408349550111613319958184421915158813745176),(68,5030609570759297029871309683867768),(76,42041886256179776707767918212269023252),(80,115461603283169072779313204),(81,851279296895164548),(83,42208019322222763697715800552534892565),(84,15680196377400504999953),(85,1144051210053296278),(86,1116980128896811128),(88,5192923331761277651512534074040340),(90,1810452),(91,30225580699296781146726422),(92,1544804498156609574),(93,1139536614974136489),(94,38387305811300013920370694),(95,237590),(96,23204159875854821809279045370337475539505418280980),(97,628945780137667662918771155080),(99,42540427859497472663366882029117710356),(101,1144001175226621972),(102,16711745688),(103,636364051456608909967416762504),(104,1288063580368969747),(105,1144041314314469545),(106,1720510308726857779),(110,33249445004553216441319460),(114,136905708085401),(118,22951485447),(124,13134568225872583925796),(128,262474421894895264034652889108),(134,5071174386641980660875719150379158),(139,14647975838707683155993),(141,16912711700),(146,172881721430971722681461546602660012113924),(147,5030572422885605102395807954305077),(149,77380661434360917910610040),(157,136900539924584),(159,1837526928325222466),(162,127005741096983),(165,76772582512300762990674046),(167,77075957791451526288629917),(168,272378244514577812723161440294),(170,7969898750789071044753),(172,27986010132),(175,77679719481752272075161621),(176,3911007003743497666581),(177,1139540462795194525),(181,5369143325),(184,584376917884706060085656469652),(185,6235720159176139391109),(186,129661205318316304380633129),(188,6174613524),(189,1031423832416788613),(190,14831714372),(191,2150158270771006118223683948429316),(193,628945779694936798500377305238),(194,51177427936564980627948449157118853126),(195,3984965149814424150036),(196,62870636581021727692275848),(197,7768410487969546756369161832775686),(198,65289410606998666002890768),(201,210023566459007),(206,1116978479696379925),(207,631425893744251043287258955896),(209,5152346106251919319964564960223254),(211,9187383865151929393302),(212,2854842515468065415177016859740487920745873548),(213,4685950416418458771476),(214,1720513063076814975),(215,8783306020470125293306106400243733),(217,345768926677951973315229123721716110172313),(218,191585055368480542020667614906882174210923297608400927),(223,1035953266741813348),(225,14832787602),(226,299611715456781786917539864596),(231,58035486812987758201766036),(233,633901772789619465032171323440),(234,6778749001),(235,12617811653691869143046),(236,32644834412686027782586416),(239,227057674813543),(242,56663475386524817046931085649860960276),(243,11363649248705133256724),(244,12654934852911363571780),(259,841875699721775910468786880532),(260,810740300024455220),(265,1324114368627269638),(271,76775312968222233708257412),(274,1031448572972146821),(279,3434412772862595250817342449118050543902728198),(282,12618906069084391374855),(283,8276134274199167120774661044453424),(285,1107991623890280617),(287,1416241617112281738822685307722948078045659142),(293,1441256896803119152),(294,1107991623152033961),(295,98967322140813),(296,2398355975300804935697),(297,140199880654998),(298,32038784983802034472189980),(301,6912966729),(303,8412530535465772695652),(305,12483674284),(308,2576128482901765028581510140182532),(309,7140255034234717406742732618506246),(313,102266461036689),(323,76775977064535081377669273),(324,136905707470912),(325,221503179748899274914328829243059228672316329710108676),(326,16912711733),(327,153933708468244),(328,6678405983748827086872),(329,180241),(332,128452426897000134244352014),(337,9408956492908697215096),(340,8523669577),(346,12101532526851450544135),(347,3557007377),(349,17614299415390924500222966156736258054),(350,27038962371691805898150786875138827040799370395652),(351,1134991228871524484),(355,5152346127410888539657841820074104),(360,106398090176471974486884356),(379,235852357902357),(380,77380587633873822646468701),(386,1116971880478679089),(389,1261030437329993745),(391,846776247426293908),(392,140754200109209),(393,1328598175166021636),(395,12752044182),(399,2892073),(402,139100368904345),(403,42208039777967550924509446132576002198),(404,9297825615170408710168),(406,9445872502353862172873),(407,7139670643723390864970141355327508),(409,9298023808193998979227),(421,8120606749),(424,106115557081245),(426,103915996954781),(429,125355600846953),(430,1139541013222080686),(435,936859236700323909),(439,1139536611954204808),(442,14610298723676822274079),(447,210015244214303),(449,136349911810141),(459,9408965514402811355295),(460,15348168507516126380036),(461,140200551784613),(462,7121298999746992775313),(466,42540468506039163069067458948919132184),(475,115463779539564121110781972),(476,900812292571865160),(477,869296994006646920),(479,756690507426242588),(487,548888),(491,108311694327940),(492,109411205955716),(493,8449626709239144939652),(494,124804368744580),(498,1589831148581290032),(502,2576140874392338483305826174320684),(504,972890232943943813),(507,9187383865151929393300),(508,112163609419908),(509,815247201408360596),(514,103911969529904),(517,12027736546106405347334),(521,113263121064070),(522,2883661),(523,8412688188944011034756),(525,6778593309),(527,127006345101462),(528,1535863820428451860),(529,121502813519945),(532,1144000075715616841),(533,1585393523141427273),(534,1031419433766297735),(535,1441187618913329169),(537,1035920281392980070),(540,9298190461721243885704),(547,139100905914525),(548,15053020595190753755202),(550,112709740839044),(553,113809252466820),(555,5132063708738116308156297461563414),(556,1135033015347019972),(558,139100369043604),(559,626472620695570836198827950133),(560,25636626539),(563,1639370194458222636),(570,60480119382033),(576,16710705177),(578,1153027619291398301),(579,139654890201280),(580,1116985623434821697),(581,6174613574),(582,1144006672785547369),(597,58488607943019200172796101511008919572),(602,510092958781867370335249203336),(604,14631461010),(614,38484584874004),(619,125354795368518),(620,548917),(621,860287045972779165),(624,468414497984512008),(627,9408830389920510238877),(630,127005741097110),(648,105015844151461),(650,15436906723),(652,347129222761378192287028918647781998141460),(658,1139537714486067387),(669,139100905971886),(671,262470492037462823644113813510),(672,23625121871),(673,1139536614974202029),(680,9076599821217180147862),(684,75264081640988884899512350),(690,23623073865),(701,13745371906056),(707,1139547605392408604),(712,127004935520293),(717,130307430383788),(718,138554371571884),(726,69827176489030),(727,1031448572904898709),(728,13503584176538181550126),(734,139654017433774),(738,9372053980518049562772),(742,1914090322020401200),(748,6912860182),(756,68612407034893260104450180),(766,8449424030210194456708),(768,12101532543344930529348),(770,139653480259734),(771,2576128482901764983538367376539652),(778,2576128494085251255779407616696324),(785,74961850325702863234203719),(787,69825968529481),(788,16913465448),(794,9187383858004633632796),(804,1540349833306996872),(808,1589831148581232688),(809,9445881522749001294014),(812,138553767559237),(816,8523413694880100516009),(818,7305671841799350550630),(821,22541666254865),(822,9445881522749001547966),(823,187471095103536),(824,1153061709319479477),(825,1531363521752711221),(826,753684),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,140199679328406),(832,6174449689),(833,572013784303386662),(834,9150125550796049653785),(836,178283313818643190094904737796),(837,3350793),(839,136349911810101),(840,25300688967),(843,9187181194368711720988),(844,1153027620096704657),(848,3449113),(850,3514649),(851,3547417),(854,13134550210374361751588),(855,2150183033198569298206408594087945),(857,314468810350084044679704649753),(858,628948499593464389492997169172),(859,3547423),(860,262470492037476332790977060868),(861,1108012517094375559),(862,1135016517638963332),(864,1144049557430255764),(865,106115355779217),(867,314468810350084048528062455829),(870,9150346256318674968696),(871,3481897),(873,3547433),(874,17614360255191490719705165482711916583),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,9150346256868162322580),(880,14942340130748496445506),(881,227057674608713),(883,169876224393236),(886,3547445),(888,136349911810068),(891,3350845),(894,3350847),(895,539803519761609985081052635269),(901,3547457),(902,2150187984958800258232302042628102),(904,2150183033198643116711202311913476),(905,17114325164),(906,9408979025202096021672),(909,74357461319985226348544134),(913,3449161),(914,140754401828966),(915,3514697),(917,262474421489111940856354586628),(918,7121298999747663880337),(919,2398346971949840908308),(922,9372085499666247958556),(924,106115355779241),(927,3434459056914465999022404522191074362720165908),(929,3514709),(931,6235715655576512020613),(935,3514711),(938,900800198816596040),(943,3514721),(946,138548264091780),(947,1143994578694602878),(948,1035908187637710950),(950,3416421),(951,3481957),(953,7969898751339095335045),(954,76473708743158827517845624),(955,1842008533156159492),(956,3481959),(957,17114800321),(960,32946918338680239438708780),(961,9335115471767049961629),(962,684627416702812184),(967,3481969),(968,810728206269186100),(973,981897982156251301),(974,1121490876557942934),(976,381133865311731028161374627483052541100038),(979,3449209),(980,841829452516177347846678298628),(981,135805055565988),(984,126034354072493372836585513),(985,51177427936563469212387987540404125700),(987,99517144965253),(988,1117012568181407864),(997,32039965665502441481871366),(998,8486312991665288716340),(999,16913375373),(1003,1116976830361927800),(1018,3837377668280769347604),(1019,127008761233574),(1024,14905541226988472623148),(1034,127008761233577),(1050,8458012414493703636367154459328518),(1054,23623073809),(1055,136905171460322),(1056,127005539819679),(1057,16616810444230643775655052481388494854),(1058,2793552),(1061,1148557009912176828),(1063,140199276650646),(1064,8523422693281852891271),(1070,9445872513899271258316),(1081,628948804407828314969876267142),(1096,1106912743459423043588),(1101,1031423831812767891),(1103,10133872665),(1104,1107994921686679684),(1105,127006345150633),(1107,5030609561086783654796855606296696),(1109,1116972980930379896),(1111,1035937877538168884),(1113,1035926878865449012),(1117,1026920230775717916),(1128,2576140874392338474293128824471596),(1135,247610980067397176060280905734),(1137,8228243265655498244148),(1141,22952075337),(1142,22952075343),(1143,2892057),(1145,846776247090651269),(1148,1144041314314428566),(1149,104464947339399),(1150,869294245831483545),(1151,3383639),(1153,843849),(1155,130857387319462),(1156,544759509646406076895413289100),(1158,1677901844),(1160,138549136646276),(1161,3383679),(1162,8707854093673433071668),(1163,1157562008935407766),(1165,12544812889798481444884),(1168,1148555359906676895),(1171,56498842713683646472724084393750577205),(1178,2150190453584401461496005454520324),(1182,140199679221910),(1183,3416405),(1186,2892097),(1187,2629712),(1189,2398355985748044693524),(1193,572017630178164784),(1194,19948382936384840604368900),(1195,9445872506202152607909),(1198,1121500772766572697),(1199,13577290084189959888937),(1200,8006697660043565269044),(1201,210015244574782),(1202,945882303675257345175426809886),(1203,3137905),(1204,2040024),(1207,262470492037476332793191841836),(1208,103366241001619),(1213,135252682383526),(1214,140200484683926),(1219,7305671843998910709895),(1220,1144039663100477509),(1222,626473226154834526316784754836),(1223,175934678769712),(1226,3416373),(1229,306273915075067924),(1231,3837377684774584614932),(1232,1026904286045216792),(1235,130857387475113),(1236,139100368904340),(1238,631425893006340754539971584148),(1239,169878909059120),(1240,17114833145),(1242,3514448),(1244,138553096519884),(1245,8120729620),(1246,3383655),(1249,2809936),(1251,77076105311356520913567880),(1252,77077544260978710955557000),(1254,15237506058024618049606),(1257,753686),(1258,655382),(1259,1026919679208005684),(1260,1143998428126150782),(1262,3726535069854014447636),(1263,53198639728292136364343429),(1265,2693440830086247030804),(1266,2793769),(1267,1837526928325197890),(1270,3449175),(1271,3137558),(1273,1441221704109391903),(1277,6936846558870360396928064763772932),(1278,2150190453584585897409895756611588),(1280,1135037411916849288),(1281,725166955476254736),(1282,71637267518359673010102420),(1283,753734),(1284,14647178704324095262724),(1286,5369282582),(1287,140199880548505),(1292,136904701050953),(1295,138550545940501),(1299,1126026915603955899),(1304,139100368904339),(1305,22817447965),(1306,89464348029142593159110694),(1307,10920927384338698674214),(1308,139100368904325),(1310,17181909223),(1312,434205),(1313,140204578291884),(1314,2695465),(1315,2693539922472390148104),(1316,2883601),(1317,186923755470921),(1319,1787965337157812228),(1322,1261030437330010129),(1324,1144039658134380649),(1325,12617949348),(1326,125357748330601),(1329,125906229502109),(1330,1107991623152009366),(1331,14610298737421724516418),(1335,486445940535304240),(1337,1157562008733728868),(1339,10920927390936103985190),(1341,103366241173637),(1342,99517749108884),(1344,3481929),(1345,328801258456686612),(1347,10920940892388331790341),(1348,1139536614974136484),(1350,1531349782555295764),(1351,210015244238899),(1353,18858147860),(1354,140199880605846),(1355,981897982156013608),(1357,1855538577183154246),(1359,186933889433620),(1360,210015244730471),(1362,31433842382079911780335624),(1364,2883613),(1365,3137893),(1366,1837662169127927874),(1368,11363649242107861958661),(1370,4685968447861210726448),(1372,9371810785588147454110),(1373,1144019871287582878),(1374,1121523316177813670),(1375,9372085499664435216408),(1376,86871620378757),(1377,12617949317),(1378,186923755315220),(1379,2810153),(1380,6174195732),(1382,1062975421308764229),(1387,1026924081684324520),(1389,139654017376430),(1392,89464348038143194538647559),(1393,1855543526596149296),(1396,9076838540031285583911),(1397,972865490711134341),(1398,16711999704),(1401,247610980104290664207699984388),(1408,1108012517093662791),(1410,9150400307211321409636),(1413,124807187701924),(1415,1031432078955454612),(1417,14094348399192962482228),(1418,5030552625516973389041000359534712),(1420,1031423832416747653),(1421,135255970693295),(1422,1153061709319389359),(1423,135252078354582),(1427,127006345175190),(1428,3837251568591855321096),(1430,138553766912105),(1431,135251876954175),(1434,1153060607526084765),(1438,810734804546076693),(1439,138548129177641),(1440,6494006103054195196039),(1442,136901949825159),(1447,11363487112520941248532),(1450,125355601207437),(1451,136901949825174),(1452,2097401),(1456,1477237857281671176),(1458,27984953364),(1461,10921224649951651635236),(1462,14905446628856040955950),(1463,1837526928123895874),(1465,175926223011881),(1466,202317321011248),(1469,8523571262),(1470,1107991623151902870),(1472,136354743525417),(1474,2883675),(1477,1153060607593251003),(1481,7748752016769900852493739931058220),(1484,13134550211474074664996),(1486,98966516727829),(1488,23623073869),(1489,1148557008368713906),(1491,1026919681288339477),(1492,103366241058964),(1493,12617949332),(1494,5132068668660404439587100711616657),(1495,4362584081),(1496,1603340298196131876),(1497,1139542110049312935),(1498,3383447),(1500,153934379556869),(1501,1134976378819821592),(1502,106115557138460),(1505,127004935635091),(1509,1720568580225843279),(1511,89464348029139843910148101),(1512,92919739654279),(1513,31433842382078812268691464),(1516,127005539770518),(1517,14905446628855839596585),(1518,468418346611146760),(1520,9335169515514481582200),(1523,1237113),(1524,1026924081281597608),(1525,13221437460),(1528,1148557009912430780),(1530,515031419242265535929763594376),(1531,2883805),(1532,2302032),(1533,43982142996488),(1534,4624854909797813294788254985568404),(1535,846779546430898324),(1537,725163654659670032),(1538,9335178522162772680869),(1540,572017630178050079),(1543,16711753881),(1549,1148554810150936802),(1550,122608969900183),(1551,14631461015),(1552,1657381842846081063),(1555,12953575596),(1556,7969898751338826858641),(1559,235304012070974),(1560,1914090321751965744),(1561,75564874335436931207626906),(1570,237588),(1575,2801815),(1576,1720444883556638751),(1580,1040457421158785193),(1581,8412530547011919970436),(1584,1022576859755611980921733365804),(1586,188574767890494),(1588,1121494175495479449),(1590,129757876101284),(1591,5903665252851260727429),(1592,129757876101316),(1593,6678478045741919027240),(1594,1121523316177813639),(1595,1860043277731438630),(1596,252563344724350999821138575364),(1598,136905171460325),(1600,1724939137671037008),(1601,1148557009912316094),(1603,463926291855605780),(1605,69827176489040),(1607,8120721461),(1608,484579704875981214396874133141171615416356),(1609,210015244632155),(1610,136904701681775),(1613,1787985130246430726),(1614,3375133),(1615,306277763567206420),(1617,1148544913740783817),(1618,991302),(1619,125906699329705),(1622,12819202207),(1624,9445872513898734256301),(1626,69823686516798),(1627,7969862720892540469396),(1633,127008962543780),(1635,13577299091389214629929),(1636,69826370994238),(1638,1955489992997716795398),(1640,127004935749768),(1641,972888031169290375),(1642,1148515772655722646),(1643,572013781887467568),(1645,125906229469332),(1648,905316444975431813),(1650,127006345150630),(1651,136904701452441),(1653,96768365895815),(1657,127008962560169),(1659,981897982155882520),(1660,27716804687),(1661,860283747437953188),(1663,815249400700018821),(1666,1837526927318466580),(1668,9150292209824074612856),(1669,262470492037476332792856092678),(1670,571992890830921759),(1671,7969714102104837243027),(1672,9334809190150560874524),(1675,4685968447860740964400),(1676,1657385142991790128),(1677,745492),(1682,1477237857684365380),(1683,103366241132713),(1684,9224434989731129565208),(1686,11363649242107862130708),(1690,8744747577974843482260),(1692,2080579604),(1693,9372085499664435191829),(1699,130857387729065),(1701,89464348029142593159110664),(1703,972865490711109768),(1710,97314899763262),(1713,9076834016644946051240),(1719,1387207095547764772),(1723,2251609940426824538008949281472556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc669814b02ad 0x3260dd84cf025a 0x334c3b389d91a1d 0x2a43ae414b8ee6) (w 0x12bc1bc850912de 0x52c0e387e7175e 0x20ec4ee83430682 0x26427784eb0192)) (q (w 0x201c2678ce711ae 0x230445888e10182 0x26632e800f14e6 0x2ec2054ccad083d) (w 0x267a060c4611556 0x30435983d107aa 0x44a0a6c1e30ada 0x65406c81690dfe))) (q (q (w 0x6f42cc82770502 0x2eb431c80a901b3 0x20c419f8113837a 0x62c3ed81ad1086) (w 0xb14335814d113a 0x1a042748d39026e 0x243408c811f022a 0x175401241a1801e)) (q (w 0x62c3d08aa10d3e 0x534462889d1186 0x3c4868119023e 0x6840a688b483db) (w 0x23420d0c00f03da 0x7b65d7847506f6 0x11ac0148bf50329 0x4c42cd844d08ee)))) (q (q (q (w 0x2eb408980d90266 0x254a014c4e91a52 0x1f142cf875f0956 0xd042f181ad107e) (w 0x3640de802881b3 0xd0c1a081ed0f92 0xb141e789dd067e 0x13ac277856d0182)) (q (w 0xa600781e30cea 0xdf41a18c610e01 0x1faa06ccd0d13e6 0x13ac06c8ce70052) (w 0x15b4060867509de 0x3c1e782c503c6 0xc7406189068053 0x40c3aa822700ea))) (q (q (w 0x96404e81990212 0x6ec09680a904ae 0xa43fc882f0fb2 0xcfc1a1834103da) (w 0x13a432e85f313ba 0x19d427784eb01b2 0xb140f1856d0182 0xa600781a1079e)) (q (w 0x1dbc47683771921 0x1b9437488ff18c2 0x8342c786150602 0x267c0a880dd07d6) (w 0x304162850f0b42 0x19d427584ef0ada 0x40c3b440c383c6 0x133c0ab8aeb19a6))))) (q (q (q (q (w 0x20cc0dd812d116e 0x36401480c30ffa 0x19d406084ef09d6 0xb141e781e30ada) (w 0x22d2014c00f0342 0x4b40ad415799ce 0x1f6c601808f032b 0x168460484751062)) (q (w 0x133c0ab88c30ac2 0xb1401488b50ff6 0xa60bb800f0342 0xfac5e789e50985) (w 0x5de37681e682af 0x1b9418082e30515 0xa404c41a18d92 0x2660f286728053))) (q (q (w 0x53406186350fd1 0x290440988171032 0x3c0148099001e 0xdd2014cb590cba) (w 0x163c5d78a071412 0x148c29087e70976 0xe6428781c70eda 0x339c41d88d70296)) (q (w 0x78c2b684cf0192 0x209446088e1100e 0x3f432e800f14e6 0x3dc1e780f101fe) (w 0x169c618874c8133 0x33344f38b6f0992 0x13ac07b83cf0006 0x1b2c3a482348193)))) (q (q (q (w 0x1b4c4f682348297 0x23420a6c7c70f82 0x53432081e58b52 0x148c1a183410ba6) (w 0x3240a5876d0f62 0x12ec27784eb01b2 0x15b40f180c1058a 0x1b6a064c0f7079e)) (q (w 0x8342c7812505c2 0x54406e8679199a 0x281c2d084091812 0x3fc06080c9009a) (w 0x78c07b83cf01e2 0x3c026c56d058a 0x20c40aa87da8183 0x15842d08c0908ea))) (q (q (w 0x133c1628ce71186 0x26406088b5174e 0x2d64007802901ce 0x1d8c0bb88008053) (w 0x2dbc2d3850912a6 0x1a043bb867913ce 0x243408c811f1a36 0xed41bb84aa8133)) (q (w 0x24fc38587590766 0x2641f584c30e8a 0x44c48981ac8133 0xb2428487d10eae) (w 0x218c00b80990b8e 0x20a42aa84e9022a 0x34e43598681121a 0x218442d8865026e)))))) (q (q (q (q (q (w 0x21b40078a41101a 0x11d40c640178bea 0x339c43185550b42 0x217c00b87ef00e2) (w 0x3c520880d10c2 0x71c614401790da 0x15542d084750fa2 0x1fbc0388ce710c6)) (q (w 0x203400b80e701ee 0x217c430886d1482 0x3c5ac865d0052 0xcb42c980b0802f) (w 0xf445b287028053 0xd72058c843076a 0x303c40340c18c3e 0x9434f830a81bb))) (q (q (w 0x4340de82df0fce 0x22c428b8c7d064e 0x46408f8115195a 0xbd43578238821b) (w 0x24fc01286cf0986 0x15843d0869f0d46 0x47c08c810d11ae 0x23844588517121a)) (q (w 0x9652088251a36 0x2c608f81190161 0x18e42ca890d004a 0x13bc27482c50a2e) (w 0x1cba012c00f0d02 0x1ddc09e40b18162 0x1d144f386a71772 0xfbc3cd84c308f6)))) (q (q (q (w 0x1894295852d07be 0x32c01285e30c3a 0x230447088b10d02 0xb1432e80b1067e) (w 0x1f2012c00f0a2e 0x1f631c8595195a 0x1974460802501b9 0x2302012c01716b2)) (q (w 0x3dc5ac865d01ba 0x13ec54b4025804a 0x34e464186531052 0x186c2748cb10e26) (w 0x1a0407b85f10cba 0x182403880f70052 0x21b430d865d0be2 0x9600b802510be))) (q (q (w 0x167c2d08c7d0ff9 0x32e60787ee80e3 0xb141d98bb904d1 0x15ea06ec6a70e16) (w 0x1312086c11f00c2 0x158410784090172 0x13244008c648173 0x3c407f8ccd0cf2)) (q (w 0x8c2089c0f7079e 0x12402084c5158e 0x302408940498096 0xeb44b282fc824b) (w 0x1d3c38586ed0f8a 0x1bec12481dd0ea2 0x333433c81130992 0x3dc1e780f101fe))))) (q (q (q (q (w 0x1c2c1da414d9a1a 0x12c26281558ea2 0x5dc0aa84c882ef 0x303c3ff8071029a) (w 0x55600782c501ee 0x1c320c6c0cb10bd 0x7842518bd30ac2 0x1ea426285090d5e)) (q (w 0x1d143a887630986 0xd0c0c5846101ba 0x243405884ef0232 0x1364340810d1a36) (w 0x1c44a9418b858a 0x1d7423385cc835b 0x346c33a877f16de 0xdec33b86dd065e))) (q (q (w 0x3c1a0834309b2 0xdec4d7818483db 0x62c3ff82c5035a 0xeda0c2c4d90a2e) (w 0x1d443a786ed0f8a 0x7b40c281770992 0x303c3ff8071035a 0x3c28b818b058a)) (q (w 0x6161628cd682ef 0x7b436e85a71a09 0x50c35784c2835b 0x243468d869d0e7a) (w 0x2a3c1a1894a83df 0x7b20fbc91318c2 0x13641a183ab11a2 0x7b6007837b06ee)))) (q (q (q (w 0x1d64108c6dd1559 0x7b405888350582 0x7bc0fb837706f6 0x2434277811f0232) (w 0x136400786811a36 0x5dc43280cb0163 0x302441740cb8a2e 0x71c63e859f0366)) (q (w 0x2ebc0c287d9116e 0x5de00782c50c7a 0xddc26c83430359 0x31f20d6c00f06f6) (w 0xaec47688b70366 0x23fc26284c90096 0x327c17f86750dca 0x6ec4ae82df035a))) (q (q (w 0x5dc1b9837d105e 0x290440b88b90c7a 0x145c0c587f9058a 0x32e065885f001e) (w 0x191c649837b0421 0x23fc3a787570f8a 0x302408980490992 0x1c417d83430682)) (q (w 0xf3c60781550ffe 0x44e00782c501ee 0x19e45b685a90249 0x3dc1e780f101fe) (w 0x167c61741258686 0x22dc2648c7d0e9e 0xbec09280b90092 0x22420aac8b9058a))))))) (q (q (q (q (q (q (w 0x23fc26284c90096 0x55468683ad0e02 0x55616280ff01ee 0x1d54016802b0a5d) (w 0xc5c2f582ef00a2 0x4b40dd895d02a6 0x5541b9837d105e 0x3c08988170ff2)) (q (w 0x63407e80f701ce 0x5c01280cb01ee 0x14243bb813e802f 0x1d7c09e8bb90a0e) (w 0x9638287090d42 0x194c42588e30c6d 0xed41b9833f1906 0x32e2f8861b0766))) (q (q (w 0x18244b087f1004a 0x17c4162887110f6 0x3c00b88571106 0x4fe03081408227) (w 0x128c5b7817f0eee 0x1054283850909d6 0x1c1438486a10ebe 0x25843f880cb01ea)) (q (w 0xb14438887b0c12 0x220c42b800f0be2 0x279a065c113002e 0x13a43bb81d30b4e) (w 0x24342b6867502ae 0xb1401283b5067e 0x6f41934113801e 0x13c431d880f0b2a)))) (q (q (q (w 0x18f463e867509d2 0x158427481d28283 0x50445988790cea 0xed419f811310ee) (w 0x9441587d3022a 0x21ec69c866b121a 0x50600782c510e2 0x5563f889610c21)) (q (w 0x158410941418282 0x200413682310472 0xed433c837b0d8a 0x1b4408f81390766) (w 0x3ac07a81610e12 0x4e600782c505ee 0x21c443d814102aa 0x32e00b88570196))) (q (q (w 0x13c412a82650151 0x27ea0a0c67510f6 0x2f4c3c4806511fe 0x954137826d0b96) (w 0x158427884ef09d6 0x50445988790cea 0xecc1da837706f6 0x2434012882b022a)) (q (w 0x21c443d8d39021a 0x1974441800f058a 0x55667387f08283 0x1f4c04781c10329) (w 0x30242b0882b08ea 0x25840aa88b310f2 0xb1443a81410fe2 0x23e32e8883001e))))) (q (q (q (q (w 0x5063f8896112d1 0x21c443d808f0272 0x215c065865d1106 0x1b45fd4017802e) (w 0x1e043768b4e811f 0x168c27784eb0ea2 0xf3c010825b11d6 0x32e00784a9011e)) (q (w 0x308403183130425 0x1b443c98a770472 0x233447081e302ea 0x3dc1e780f101fe) (w 0x3c16284a90af2 0x2fc4125866c82ab 0x7a20bac58d0b3e 0x96c20088eb0976))) (q (q (w 0xf8c49341778952 0x1d6449f84a90ad6 0x18ea0c6c75b0e46 0x30622386370182) (w 0x257a0cac4a9011d 0x2d3c4b741d38b1a 0xddc0f4c6ed0dc6 0x257c0ec87950f12)) (q (w 0x18cc31b858d067e 0x15420f6c2c50af2 0x255c54441ef8446 0x3240ea41f78b2a) (w 0x23fc4f981d68193 0x1d8c3ab84030e16 0x75e07b85650916 0xffc25086e31535)))) (q (q (q (w 0x84e09680a88423 0x8fc3768ab100dd 0x132402087450d16 0x13842618a4913ce) (w 0xf8c0c6821100ee 0x5e427584a90ad6 0x1be15488628083 0x235a03bc56b0d8d)) (q (w 0xff4200820b157a 0x6361628a8313c6 0x331c108c9b50f25 0x8ae63e859f042f) (w 0x32c2e84231801e 0x23ac3a6878f1a32 0x12a400782c50af2 0x233411888d70197))) (q (q (w 0x197425485790042 0xad46928d0a8463 0x8d625d84ef09d6 0x1e4c391875f0a06) (w 0x8f625485790f1a 0x55629a8c7d02a9 0x167c0aa817711ad 0xb14118823d1a32)) (q (w 0x3c45888e10af2 0x14fc54941558cba 0x346c0a1849f0232 0x1b404780b7021a) (w 0x6ca05bc0211482 0xdec0f441778376 0x2ad43ca878906ee 0x1fec03881e99a32)))))) (q (q (q (q (q (w 0x23c16285790ffe 0x15e40f442318952 0x7620f4c4a9058a 0x9940ecc7811002) (w 0x1b845b6812d0152 0x20c40f485a90b4e 0xb142bc88c501b2 0x13bc27582310952)) (q (w 0x3c01084d902f2 0x1e244898460847f 0xb142bc8d1903d2 0x167c63e823e83d3) (w 0x5e427784eb03d2 0x76211fc00f09b2 0x1b3c5b541d98dc2 0x2d3c65686e9062e))) (q (q (w 0x4b40ec826503ba 0x1b845b6823f1066 0x15fc2d485a701b2 0x13bc275823103d2) (w 0x1364254862702f2 0x8400782c50af2 0xf84649896e81b3 0x2d9448986e3169e)) (q (w 0x1e241bb837b0dda 0x173c55a87950f16 0x5520ecc2c50af2 0x7740d740d981b2) (w 0x1e0422487290e3e 0x13bc27582350b4e 0x8f40eb8cc70ba2 0x3dc1e782c50af2)))) (q (q (q (w 0x32600780c90952 0x324230896716e9 0x32600782c50af2 0x128437185a715c5) (w 0x55406480d8835f 0x2c10340d996b2 0x11ec37188730e7a 0x31f432e886d0832)) (q (w 0x157c431851316b2 0x55606c856b10c2 0x31f440681771051 0x302415c8b6c82ef) (w 0x55437081771a1a 0x21844318c7d0b3e 0x216c20c856b0abe 0x5e427584ef1482))) (q (q (w 0x197443681ab0fde 0x3640078b5910ca 0x48409180bc82ab 0x2184431817713aa) (w 0x1fbc0aa80410c4e 0x216c43284190356 0x1974436800f1482 0x10606c8b590952)) (q (w 0x1ba05ec60713a9 0x1fbc43080bd02ee 0x3dc07f80f100ee 0x21b452084a90082) (w 0x197406c886510b6 0x10620c800f16b2 0x1e3c663817512bd 0xb143a287410e16))))) (q (q (q (q (w 0x246a03bc5f10cba 0x74c48a40d98a2e 0x96c3a684e90f1e 0x22bc2548579098a) (w 0x246a090c8790832 0x12a42bc80770456 0x220c0078121001e 0x48e00b804110ae)) (q (w 0x11dc22385b50351 0x2174407844b089e 0x13a427889150c6e 0x1dc11588771496) (w 0x17c432e861b0af2 0x3c09084a91106 0x10442b812301ce 0x20045c94077802e))) (q (q (w 0x34644af85a90b1e 0x1b84489878f0eb2 0x13ac39e8741127e 0x21ec0ea80d909de) (w 0xb142bc81af10e2 0x6cc40740d98952 0x1e4c0e0875f1552 0x302468c87d31056)) (q (w 0x21dc63e859f08ea 0x106404787f101b2 0x12a4007863d058a 0x1fc2047c5790f9a) (w 0x251c4f940d98426 0x2d84630871e8243 0x54c132805f1002 0x21c443d80d9025a)))) (q (q (q (w 0x29145b040d98fe2 0x1b840dd80d88247 0x13c427784eb101e 0x21c443d83e303aa) (w 0x1fc40738579035e 0xb1425481211056 0x1324201889081b3 0x1b4c47f8a87098a)) (q (w 0x167c68c87950f12 0x48406c887718fa 0x21c443d808f0272 0x1f34254800f058a) (w 0x10442b80770af2 0x16d40034017802e 0xbb40b7833c8083 0x164c13187130f72))) (q (q (w 0x4aa03bc6390b2a 0x14aa014c61b0052 0x13cc27a852d0f36 0xd14337408f8c5a) (w 0x111c03b40d99466 0x13a403bc61b0082 0x234c2898ca30cea 0x208445e85611702)) (q (w 0x21fc43482c501b2 0x1462095c017001e 0x55643f88d91152 0x1ee415185b31241) (w 0x5be30d84f309ea 0xe8c0dd812d0111 0x22f446481551006 0x21a416280d91042)))))))) (q (q (q (q (q (q (q (w 0x4ac00b800f10fe 0x328c04780768113 0x22f404485130052 0x21a416280d91042) (w 0xa600b800f10fe 0x2261d98379065d 0x1b44367875f0e0e 0x326c1ba408f8682)) (q (w 0xfac344417586f2 0x24fc18084c305c6 0x2ebc1d98703132a 0x29dc11c804302ea) (w 0x27741a18d39011e 0x1da047c2c503c6 0x23c46485131946 0xa441b867509d2))) (q (q (w 0x22f445488d90a6a 0x21a416280d91042 0x4ac00b800f10fe 0x23e2d18d768053) (w 0x83c36a89cd0341 0xd0c1a0808f02a2 0xfac1628d1b13ba 0x78c287899f07ce)) (q (w 0x234c45488d902aa 0x1e220aac87f10d2 0xa142e5896f19f2 0x18e403e808f0b1a) (w 0x5de19f83430682 0x26545b288ed0e7d 0xed4380870311fe 0x13bc0bb81a19a36)))) (q (q (q (w 0x22a446c867509d2 0x346c46480d91042 0x21fc43482c5001e 0x4ac014815511a6) (w 0x5de00780170c36 0x13d4259809f08f1 0x22204fc59307de 0x1e543c9870b0ebe)) (q (w 0x18e4047858d0b96 0x68419f83430682 0x19d468d84e909de 0x234c0aa8177106e) (w 0x22a446c812b0052 0x21a400782c510fe 0x5c473861b002e 0x5bc30d898c8053))) (q (q (w 0x33544ca8d6e8113 0x111c1da82230e06 0x6ec0968089067e 0x10e02181748113) (w 0xecc53b82390686 0xb1438586d3076a 0xa095c56d03c6 0x14245c28b6f01da)) (q (w 0x20dc09587510ec6 0xb1445488d90112 0x208407b880301ce 0x145c29a800f01fa) (w 0x1da001c8e703c6 0x23242898ca317c2 0x208447388690006 0xe00b887f01fa))))) (q (q (q (q (w 0xed2044c31f0a0d 0xcfc257812b928e 0x164c04f86390fc6 0x186c27e82a317c2) (w 0x23fc3af82d082ab 0x5de36486d102eb 0x1c220d4c2fb0579 0x6a41da870102ea)) (q (w 0xc469856102ee 0x3c16288a911b2 0x3c407f88bd10d2 0xe00b887f0052) (w 0xd0c1a081e5018d 0x13bc27589dd067e 0x3c162867509d2 0x32d458089528053))) (q (q (w 0x144c0fb80a8818f 0x19a409680b50153 0x5d600783a90c7a 0x5d441b837d018d) (w 0x62c28988030bf6 0x22a446c80291192 0xea431e8669058a 0x13bc0d04029801e)) (q (w 0x30c0c281ad0cea 0x22a446c802911a6 0x21fc434800f058a 0x2a2014c0170006) (w 0x27cc41b812d17ee 0x1d4447f870b0eae 0x236409280490992 0xbec07b8803058a)))) (q (q (q (w 0x16540b84049801e 0x153c2a582230306 0x4b40548be1081a 0x20dc0dd85130bf6) (w 0x39c45e80491a1a 0x3f441080f71006 0x23241d4863d0cd2 0xc4348029009a)) (q (w 0x12600b800f10fe 0x168405c81250299 0xb1446c804911a6 0xa4007800310d2) (w 0x257a001c01710fe 0x186c31c858d0422 0x12600780b50053 0xc43485790952))) (q (q (w 0x13600b833f11ce 0x2c64f82031599 0x1244190841305be 0x19b42a9862f183a) (w 0x1c4c2da82230cb6 0x1064024836d088e 0x144c2fb861b0af2 0xc25480211192)) (q (w 0x21a416280d91042 0x239c00b800f10fe 0x234a024c04d002e 0x21fc43480490196) (w 0x345a024c0170006 0x6b427784eb07da 0xd041a181af02f2 0x17ec0f7404d801e)))))) (q (q (q (q (q (w 0x15e402680488153 0x8446c88a9058a 0xc007887f10d2 0x139425c404d802e) (w 0x179c05440b981c6 0x3042d481ed025a 0x13bc2758803106e 0x19a40ec882109d2)) (q (w 0x12a40bc80b71a1a 0x22a446c83a91482 0x3c31e80211192 0x289c05c833c8043) (w 0x13401040b785da 0x21fc43480030092 0x189c4694021802e 0xc2bc80490042))) (q (q (w 0xa2010c01710d2 0xa62bc816f0952 0xecc11980430471 0x14243b1870b0da6) (w 0x20dc2bc82c50952 0x3f441088d90052 0x3c1a182fb067e 0x239c00188690a6a)) (q (w 0xa600b802110fe 0x2db433c8063148d 0x1b244de85450b4a 0x234c20081a913fa) (w 0xb1445488d90052 0x3fc43480030af2 0xd041a1802101e2 0xa600b887f001e)))) (q (q (q (w 0xc01480c910d1 0xa600b887f0042 0x21a416284a90255 0x5c0018029001e) (w 0x10e173817a8053 0x1a22024c3d115e5 0xf3c4aa404d879e 0x30e1e98c788183)) (q (w 0x53a063c3d311bd 0xf4438840cb86aa 0x38e1e9870c81b3 0x23a092c3d30e55) (w 0x156c0a8408f8afe 0x5361e882368257 0x31a0a7ca870351 0x4744e94045808a))) (q (q (w 0x54632e83a4818f 0x53203ec44700f9 0x4cc1d3414d96ea 0x95c1138b45063a) (w 0x2b5c38a8be90ece 0x28c451c82e70be6 0x16c63a417186d6 0x28c40b889b10ece)) (q (w 0x5c617385f31472 0x5c438a8c451049 0x14920bac00f0752 0x2c6c088826301b6) (w 0x26c44608c7d181e 0x296c0ba851303fa 0xb9c2f9830914f6 0x5e600783a902e2))))) (q (q (q (q (w 0x5d429d8b1b000d 0x5d617385f302f2 0x5c438a84291199 0x194428541798752) (w 0x31f427884a90b3e 0x26c44128579058a 0x5c61d4817102f2 0x5d40b889b110d9)) (q (w 0x263a0b8c017001e 0x311440b41758e16 0x5ee384898e82f3 0x238445882f30201) (w 0x60c6228abe8307 0x2d120c1c86d119a 0x298c5188767195a 0x35c18d418b9472))) (q (q (w 0xc240fe8111195a 0xb9c2fa8a5b1586 0x1cbc08a8b1e8343 0x62c0d0833f0a76) (w 0xb144038d391076 0x21b44608183181e 0x60e2fa800f11ae 0x19c4389859517e1)) (q (w 0x197458e8d630e2a 0x31da0c5c2e70bea 0x321c594873d045a 0x23344c481a1958a) (w 0x6a62b384010832 0x96a0c6c18d100d 0x6a40c6873509e2 0x62c46b886d0306)))) (q (q (q (w 0x5c60b88017001e 0x1314284847d0185 0x1a9c4f6875f1772 0x30e3e387c10f8a) (w 0x31f42748c0517d1 0x191c0c9859f0cea 0xdcc29d8a5b0186 0x45408c8b1f164e)) (q (w 0x14d42fa810d121a 0xc740998aba8307 0x2fa41488227168a 0x31143f4836b1352) (w 0xb9c2fa863d0752 0xc9462286968317 0x6a629a818b031b 0x187c51380db08a5))) (q (q (w 0x11745d982631586 0x2b6c2de8c75157a 0x144c63e85431636 0x18f400781830352) (w 0x5c0b882e70bea 0x127406287de8307 0x131420a8509024a 0x1a9c4f6875f1772)) (q (w 0x1f1c3e087c50186 0x58c25c85ef0326 0x2fa45aa827104fa 0x2dec02a80510a2a) (w 0x14ec52d8b5706e6 0x171409b80110222 0x2c31e800f0752 0x2c7c173831d0452))))))) (q (q (q (q (q (q (w 0x61441940518bea 0x296c02881fd195a 0x2d5c1b9853b04a2 0x243408a8119163e) (w 0x3c2fa8d39021a 0x1560c687fc80a3 0xf7c03c805b0875 0x130c3e4849d0522)) (q (w 0x1e2423a8cc71352 0x77c2d087e90e7a 0x1fe43fd855b188a 0x30e00782e70bea) (w 0x5e2088c1df1939 0x154061832501ca 0x303c3fe40558bea 0x2ae40c440c3916e))) (q (q (w 0x2d1403c80af195a 0x27c0b1829119ee 0x12741b589a914c6 0x172c66387e90b1a) (w 0x1d5c3c487c91552 0xb1403881df08ea 0x18f41d487f90ac2 0x158408840af801e)) (q (w 0x2bc6078325102e 0x60c02880550186 0x206a028c171002e 0x89c6394055988a) (w 0x1a0c6228863101a 0x32b452d81fd10c2 0x2d5c29d820b06e6 0x45458f85c5063a)))) (q (q (q (w 0xea42fa82e7121a 0x3c69c88290c7a 0x30e6228d10815f 0xbcc02880af0fde) (w 0x682028c171002e 0x15420084d707c6 0x14ec31c40af864a 0x454634858d0326)) (q (w 0x132440484e912be 0x106c0ea89f30952 0x3c162832505ce 0x1c2c47f89130f1e) (w 0x2b143a2873d0e82 0x3c240818b0af2 0x1c2c4c7895c8223 0x2aa409087631062))) (q (q (w 0x44440c84a9058a 0x3c240818b064a 0x2bc269411185ce 0x10642bc81110c1e) (w 0x51c18d40af8bea 0x2c6c68b837308ba 0xb9c2fa8c7d0b3e 0x134c2bc82c515da)) (q (w 0x2bc007841915da 0xc601887fc815f 0x10ac4ae81750ec5 0x12a431381211066) (w 0xc41928579058a 0x3c24082e7015e 0x2be64a8d168063 0xc417980c31431))))) (q (q (q (q (w 0x5c4028803100de 0x24344034031802e 0x230405584cf022a 0x1f2028c9b115da) (w 0x20943ce801504ae 0x1a04520811509d2 0x233469c883b121a 0x235c403802f0aaa)) (q (w 0x2d6432e88e11106 0x303c460401580a2 0x5601880151362 0x50c32085d5045d) (w 0x1d5c35386ed1226 0x171c2e085090ec6 0x2c404c82c90582 0x3c486811f0232))) (q (q (w 0xd9a037c03b00a3 0x24fc3ef84c30122 0x1efc24e84af07fa 0x233c2308c8b0b5a) (w 0x181403780998b06 0x24344b4811509a6 0x1be09b863d09b2 0x178c30f80bb04c5)) (q (w 0xbb459740b180fa 0xb342df82630c8e 0x1f14122850905a6 0x23fc3a780910eae) (w 0x45414984c90fa6 0x6c31e821d0c0a 0x7ec67040c390f6 0x23ec09887910223)))) (q (q (q (w 0x95c1cf82150f3a 0x4744f741218162 0x484407414798a2 0x13a40a384f11056) (w 0x21e42aa867510ee 0x21d400d85f50186 0x1be007806f10f6 0x1f2418080910b21)) (q (w 0x1d5c3e28a4901aa 0x1d4447f874f0dda 0x87430281150992 0x4443c240d58c7a) (w 0x8543ce88fb0262 0x2d40588257073e 0x15543fd8a410fd2 0x1ffc01d80d50ffa))) (q (q (w 0x26d205ac5f501ca 0x314460487c50b8e 0x1ff42d080b50fd6 0x3943ff803b01aa) (w 0x1f2205ac00f0bea 0x1d5c01a8a490106 0x1e1447f8ce10072 0x45409881330992)) (q (w 0x39431e821d0c0a 0xfe429940358bea 0x2c40fa859509ea 0x22dc12b8555116a) (w 0x4b43a380ab0f3a 0x2944c387548073 0x54c0b982990206 0xff420581150a72)))))) (q (q (q (q (q (w 0x27b426284c901da 0x71c38c87c10f86 0x1b644b78647011a 0x128c2df85c70fb2) (w 0x31843ab85091492 0xd0468d867509de 0x20bc686837d0686 0x1fe440b803b0072)) (q (w 0xf3c31e80b51172 0x5040078a4100de 0x5600a803100de 0x28c426d821f0269) (w 0x161a037c6051472 0x87418c806f188a 0xb9c28b855511ae 0x230400d80470bea))) (q (q (w 0x26c417983a911c2 0x307a023c137001e 0x1e0c2f7859b089e 0x144414e84e90c3e) (w 0x2d14122831d0cea 0x6a041c07f0436 0x142423086470b7e 0x23fc3a787570f8a)) (q (w 0xc6408a83730992 0xbcc173821d0c0a 0x2d64d885f3014b 0xb9c2fa80830ed1) (w 0x296c0f88a311472 0x20e1b58ca70a2a 0x20c412f81330f39 0x155404c801a81ab)))) (q (q (q (w 0x7c4041814701aa 0xdac4d48a5b194e 0x2062041c00f05e6 0x1542aa867509e2) (w 0x18bc21a853280ab 0x266653836f03f2 0x6c33a84f11039 0x25a4041809900aa)) (q (w 0x33405a82f316b2 0xc62023c137008e 0x1ff43f4821d00de 0x2643fd8555188a) (w 0xb9c5ac89690036 0x26c417987ff0bea 0xc940bc4055981e 0x5402380550ff2))) (q (q (w 0x15ac01d40158062 0x26c402ac8e1008f 0x157c14388d680df 0x238446688070076) (w 0x1bc4d880838832 0x1be01880150902 0x230c055811513a9 0x26631e82a90952)) (q (w 0x130c20e89c30989 0x233a055c4a9108a 0x61c46282870c4e 0xec2be85810ffe) (w 0x120431e84190156 0x56018801500de 0x328c27387750045 0x5bc2f585ed05da))))) (q (q (q (q (w 0x164c2dc87b88063 0x6040b4863900fa 0x24841d181b70372 0x1554342406f8c36) (w 0xc466a40ab91a6 0x13a441081150c72 0x186c3408a41121a 0x5410e8d39106e)) (q (w 0x33542f580228063 0x208408a835906da 0x239c520890d0062 0x1064454848900a2) (w 0x236410e8d39106e 0x12240558015001e 0x200c00a800f11b2 0x5443f8021002a))) (q (q (w 0x176c2f383208063 0x1084562868480a3 0x22f446c880310fe 0x1a3a018c0150062) (w 0x8400a887f0d9a 0x27c18240ab8062 0x281205ac2a302aa 0x181468481150346)) (q (w 0x18ec45e88d310a2 0x13a4334856b0aaa 0x343433a8821067e 0x12241d4887f1482) (w 0x20dc47388d9001e 0xc400a85170156 0x2ed439e40d58042 0x6d2076cac50d6a)))) (q (q (q (w 0xd041a184e90cd2 0x34345bd8675067e 0x23241be83a911b2 0x2ac41b88e701aa) (w 0x2ae00a887f001e 0x208445381c7138d 0x214410e809308be 0x15ac46988bd1482)) (q (w 0xc443f83a90aaa 0x236400780210912 0x35628b80150156 0x4c6049845f033d) (w 0x234c6a385b300ed 0x13a409888bd0abe 0x232452086751042 0x122443f803101aa))) (q (q (w 0x5446c800f0042 0x3743b140218156 0x19d2018caa9068e 0x98c14d805105f2) (w 0x6c40b28167162a 0x27c3dc84b10166 0x22f2028cb35037a 0x9541328051032a)) (q (w 0xc8c1bd80311042 0xed43f188c906e6 0x19ac01281130766 0x45408c8669058a) (w 0x34e4086890d106e 0xea445488d91006 0x54473802105e6 0xc943784031801e))))))))) (q (q (q (q (q (q (q (q (w 0x281a028c0150042 0x329c311836b0706 0x3b446481f919b6 0x1de0108015117a) (w 0x155446985fb0149 0x122403b8419007e 0x2364028803110d2 0x544738021001e)) (q (w 0x98c30f80b68063 0x2a42a1853b195a 0xb1a028c2e70a26 0x1de1b588f312e2) (w 0x1bd406582650699 0x13c400480a91042 0x40433a815711a6 0xbcc45488d90ada))) (q (q (w 0x26507880305ce 0x1f405a82a71241 0x186c27484f11042 0xc8c00488c90cea) (w 0x236401283b3076a 0xb9c66a82c51152 0xc40108a0f1006 0x46408f800f002a)) (q (w 0x4544348a0f1006 0x2601880150042 0x18e428a81c31745 0x22ac0fe827d044e) (w 0x14ec67f8105060e 0x2c7c129897d039e 0x4744018325152a 0xb9c2fc8009106e)))) (q (q (q (w 0x8400783a9002a 0x22f408a80310c36 0x9241a64009802a 0x2dbc37e86f7070a) (w 0x141c28484f109d6 0x1c243b183b30646 0x4f435286a70e5e 0x23640cd8a0f1006)) (q (w 0x18f401082f31152 0x5400782c50062 0x5469c8802804b 0xc9405f882080fb) (w 0x9441b802100fa 0x2600a88690012 0xe84389853b1a4d 0x1554469821d0632))) (q (q (w 0x122417385f9007e 0x8401888d9001e 0x296a004c009002a 0x208429d841b160a) (w 0x17e41928b1f04a6 0x106c02188c8804b 0xc9401288210fae 0xc401081951006)) (q (w 0x5443480150012 0x8c1ab8bfe804b 0x7e42898a890b5e 0x15ac2af88c911a6) (w 0x2420c80250912 0x84007801511b2 0x2c0432340098062 0x20740b0880c802b))))) (q (q (q (q (w 0x39c4d480f31026 0x8405f87e88043 0x1b0408a80e71352 0x2400b80e70bea) (w 0x205a012cc0f0043 0x1d5c55485090952 0x45419284c911fe 0x17d400783a90b8a)) (q (w 0x2400b803181ce 0x200a00bc021004a 0x22a446c80090272 0x324001402190d2) (w 0xe434800910fe 0xdf41bf8bdb0761 0x244c02580c10cf2 0x1d5c50389d30e16))) (q (q (w 0x2aa4278833f0ec6 0x208418480fb01de 0x24073832505ce 0x4dc00788a911b2) (w 0x21a447380210006 0x5e4d88003802e 0x20dc0b78c050039 0x8630d8115023a)) (q (w 0x18e40d2827d0039 0x186c0b789ad032e 0x166a00ec2e706d6 0x74413e820507e2) (w 0x274c27489ad0c72 0x200c30d8021003a 0xdac5d48b5509aa 0x2407383a9033a)))) (q (q (q (w 0xa41738017001e 0x25420b401d8006 0x20dc0068011037a 0x13cc5f080c70972) (w 0x2e45fe819709d2 0x186c00e85150bde 0x2ea45aa84d51006 0x24073819d06d6)) (q (w 0xa417385f9002e 0x48c11c401d8006 0x22f2010c06d07c6 0xb145c08021003a) (w 0x76c43488031192 0x3c0ce836b1752 0x5c00480e70052 0x2dc0208262803b))) (q (q (w 0x1ba010c7130a26 0x32c056865b055a 0x17e41b5861b016a 0x2b840bf40258e26) (w 0x5dc2ec84eb09de 0x3ac07a811d018e 0x1004523403f8ac2 0x335445e820b00da)) (q (w 0xfc41b80ad004a 0x24173802111a6 0xdac45488d90c36 0x740fe8201001e) (w 0x6741b58ba903b6 0xa400480e71006 0x7600b88690006 0x13c4129811513a5)))))) (q (q (q (q (q (w 0xc94173882114fa 0xc014800901ce 0x306a001c01d002e 0x21d200bc5130b66) (w 0x206a00ec81701fa 0x220a012c87901fa 0x2d6432e880701ee 0x155443c40298012)) (q (w 0x3dc061887b0036 0xd42aa87fc807f 0x17d401f87ff02be 0x2d640048b9d0006) (w 0xa60048ba70052 0xa43fc80f710e9 0x15ac00d40298012 0x11a01fc00310f6))) (q (q (w 0xa401f80f70ffe 0xa60018009174e 0x1e7452782650dad 0x258c08a811f06f6) (w 0x28443c89d30c2e 0x4843e280c309d2 0x197444182f70bea 0x3ac438887b16b2)) (q (w 0x245ce80f501ee 0x30201fc003001e 0x10e26284c90812 0xc6412282ed04e5) (w 0x4942748ba0808f 0x82c10a85470162 0x174c1b98091008e 0x19044b18c930f92)))) (q (q (q (w 0x1de43ab87c51492 0x10c3a688ff0e9e 0x2d6401a87fd00e2 0x3c407f88070bea) (w 0xfc3ff87f102a2 0xc0cd8009173a 0x254a014c029019a 0x2f41be85c70b7e)) (q (w 0x3fc4d88807006b 0x1ffc3f8803b01e2 0x2cf40078003079e 0x2c4a01fc0090052) (w 0xbdc1be80c30f8a 0x3c4d888830bea 0x21ec0018029167a 0x334004803f01ee))) (q (q (w 0x20a01fcc0f0053 0x2d6432e88c100aa 0xfc0018029026e 0xe401a882e8087) (w 0xc00e88b90076 0x3c0148137079e 0x2407f80f1007e 0xa200ec0430c7a)) (q (w 0x18f401f8003050e 0x17a405d40358086 0x1564027879d0e8e 0x39c01a80251066) (w 0x9600180290012 0x9401ac4a90179 0xf3c001856b0132 0x3c40078029026e))))) (q (q (q (q (w 0x74021800901fe 0xa1c2b58098804b 0xa40018025119e 0x74021863d007e) (w 0x1182012c01d0abe 0x15f42bf84a91902 0xc00e80250076 0xa1c43b401d8086)) (q (w 0x21d42af856b10f2 0x7443d801b1362 0x760018029007e 0x1f72012cd3b100d) (w 0x29244b180a50122 0xa743ab87c5048a 0xc6447f874f06e6 0x14ec08a82150992))) (q (q (w 0x17d45d582e70b8a 0x3c1d4800901ce 0x94001801d1362 0x744d88009019a) (w 0xfcc03f83d6804b 0xa6587889b06de 0x244d88c0f0061 0x29a00ec025003a)) (q (w 0x9607b880311b2 0x15540e389c911a5 0x4c422f88c90dbe 0xf400783a901ce) (w 0x24c07e882111b2 0xc00480f71006 0xc600e887f003a 0x68c36f84570fad)))) (q (q (q (w 0x20844018031004a 0x39c43f80fd01ee 0x2364001800f0012 0xc22018c01d117a) (w 0x1dc10c85b5120e 0xe601483fb06d6 0xfe278814513a5 0x2082021c53b061d)) (q (w 0x15544698039007e 0x22f401880291192 0xc01e800901ce 0x1b7a014c01d11b2) (w 0xd40d18837024e 0x236407388e7004a 0x3c420c84d11152 0x9607b880301fe))) (q (q (w 0x186c01183590041 0x21fc07e8821004a 0x144c05d800f0012 0x15ac464855f11a6) (w 0x2364001803d0052 0x15ac4648cdb003a 0xf400480e70052 0xe00e88d90006)) (q (w 0x186c020853b0041 0x10cc2898543091a 0x20a2004c35b0aba 0x15d41dc401d8aee) (w 0x23fc34884c4804b 0x38a014c6030f46 0x12c13584ef09d6 0x131401480318992))))))) (q (q (q (q (q (q (w 0x1e8c47f87a5127e 0xa630187ad0ebe 0x2a2429581630f35 0x144c22380210b2a) (w 0xefa010c0410c36 0x1ec65180210696 0x10cc1ad80250a26 0xc00082090aba)) (q (w 0x244c23080288043 0xc6a014c6030f46 0xa201ac5dd0bd6 0x542624039991e) (w 0xe4246401586fa 0x9420c82090042 0x8600180010aba 0x2600180010012))) (q (q (w 0x17ec02880150039 0x10cc28984c9022a 0x84000835b0aba 0x180c3d1891311fe) (w 0x26001800f0012 0x1424262847d0061 0x238445888830ade 0x1e9449f8001119a)) (q (w 0x1eb43af87a311fe 0x14ec5c58262802b 0x7c2b48048803b 0x4f40a1811f0232) (w 0x130c26084630002 0x1a9c0008a5d0832 0x180c3d2893f0f5e 0x275c2b488ba8043)))) (q (q (q (w 0x8407380f701e6 0x8600180011342 0x3392018c569037d 0x1bb4389830105be) (w 0x180c01487af002a 0xf3c20c89d70a6a 0x91413881db026e 0x87452e809319a2)) (q (w 0xc00080210062 0xf6433240158012 0x13b43db8129025e 0xc429a8009002a) (w 0x5601080030002 0x33942f582ed0045 0x296201ec21d0e26 0x914138803d0072))) (q (q (w 0x14d420c821d0486 0x275c52e80930062 0xc00480210002 0x241c20283088073) (w 0x86412282af0542 0x5407380390086 0x297401880210126 0x240018001001e)) (q (w 0x8615580d2802b 0x33cc1fe8ca50005 0x235a018c0150012 0x42ba855d0052) (w 0x1ff40e284c88053 0x118c1e887a311fe 0x180c3d2893f0982 0xc42ba855d1376))))) (q (q (q (q (w 0xc00a85170002 0x21e407b87fc8073 0x401c855d0062 0x157443c40398006) (w 0x91c1b98d5c807b 0x213c05d81f5006a 0x157445b8093189e 0x4dc1e780150052)) (q (w 0x1e8c47f80090aea 0xe4018803d0c06 0x3e001800f0002 0x7410a8cfb0631) (w 0x14cc3d5862f0c62 0x329c1b482e703f2 0x3c00a800917d6 0x39c66d40038006))) (q (q (w 0x2400a800f0006 0x46437383008007 0x464486400985c6 0xc0c0f587b2801f) (w 0xf94284401583ce 0x1424477813c803b 0x17ec38d4029823a 0xf6440a4031843a)) (q (w 0x846a3403987ba 0x565b680148043 0xf638982ed0641 0x2d6201fc11f027d) (w 0x4a45e14043922e 0x154c24c805c808f 0x309c20f404f8822 0x1561138ce480a3)))) (q (q (q (w 0x17610e85fb12f5 0x28d42138ae91a31 0x12a436587210f16 0xc5c3268a3c80db) (w 0x3dc09e406f920e 0x8cc49a82fc80e3 0x1ee2af860080ef 0x88c20f82ab00ad)) (q (w 0xb4500405784ae 0x2f44043803880fb 0xe6023821d0486 0xed2041c2c517a5) (w 0xa9c2de40878592 0x329a049c54f0a96 0xc3b240958476 0x3a40f180088133))) (q (q (w 0x27e16783508013 0x1fda050c49f1419 0x1e421d40a58a26 0xccc0cc40a7881e) (w 0xc44040a98322 0x14bc237807c8157 0x2fe203ec1fb0a5a 0x1a62056ca55095e)) (q (w 0x21a04fc485013e 0xfe2043c83d128a 0x12019c03308e2 0x122002c50911fe) (w 0x2c626184c108c6 0x2ce2fd840f0d75 0x7f4296827f14b5 0xcc45d540b58a26)))))) (q (q (q (q (q (w 0x2ec0708b268177 0x35c59340bb81b6 0x17bc19a83391756 0xb9c28985fb0176) (w 0x88c05a82628177 0x35c18e40bd8176 0x2fe2fd80bd05ce 0x7f4296827f0619)) (q (w 0x30458d82628183 0x2ec05e854d017e 0x2ee17385130bf6 0x80411285af1631) (w 0x24c1138452817b 0x17ec05e88a10a9e 0x24e05d82e70a26 0x2d43b28c2700a9))) (q (q (w 0x144c17380bd0176 0x16741ab826280ab 0x16bc1fa80c1061a 0x804112852f0a5a) (w 0x152c003822707b2 0xb9c28985fb0a9a 0x14ec61940078176 0x186c2da87130172)) (q (w 0x144c2a180931746 0x1fda003c00705ce 0x144c2fd822700b6 0x1c05d876505ce) (w 0x1e1738513017a 0xb9c53e867d0b89 0x41c08780988127 0x144c25c8ba2816b)))) (q (q (q (w 0x2ee2c98c6c8173 0x8a05ec84b09a1 0x2ec05e80a304f2 0x153c0038513081e) (w 0x144c2fd80b905da 0xc82051c013044e 0x29205cc5ef0c9e 0x98a052c099044e)) (q (w 0x330c02081f5007a 0x103c269403d8bf6 0x16a020c099014a 0x16411385fb00de) (w 0x21a42bc88bc80b7 0x28c3144025804a 0x294207805b004a 0x94314405b8132))) (q (q (w 0x16c216884e804b 0x26405280590082 0x2bb400180248083 0x9604c840f0082) (w 0xbb429681f50045 0x17ec01e80b908de 0x9425c8d470a26 0x264009822700b2)) (q (w 0x8e2fa8b7c8027 0x1b2012c3ff0141 0x155c465403d8ada 0x15dc435404191aa) (w 0x16e2ae88d480b3 0x2cc1ec80df19c9 0x33cc47c821d0042 0x34d405440218a26))))) (q (q (q (q (w 0x2c009406d8f9e 0x144c67980310022 0x22fa005c44f0896 0x7e41ed40118aea) (w 0x14ba009c51318b2 0xadc3f2403187e6 0x31c4465406f9046 0x28e07988228143)) (q (w 0x352a011c0231071 0x24fc54640a58ae6 0x50c5e9869f03b6 0x29636980a48173) (w 0x17d40738093143d 0x2f63fa899a8177 0x8e08a811d0045 0x1f941b982d70739))) (q (q (w 0x208c524896306a2 0x1d3c27887570f8a 0x8c2648ac911fe 0xeea05fc5f5049a) (w 0x1f43b2821b00fe 0x2fc2f582ef05da 0x303c04a8805143e 0x157c2aa88bf1196)) (q (w 0x2563bd88e90bea 0xeec249866100a5 0x241c4b488150e72 0x14e10e85eb05da) (w 0x22fc04882930fc9 0x45446583bb0ad6 0x228c5ec80d3070e 0x235410e8053049a)))) (q (q (q (w 0x14e2fa877b012a 0x1a7435387630009 0x1d443b18540812b 0x2d5c6968880817f) (w 0x7c47280b100e6 0x17541b984c30c06 0x1d3c3e28bcb0c8e 0x127c39e87a3098a)) (q (w 0x1423e847f094a 0x2fc37688ad0a12 0x2204696886a800b 0x1144728b570086) (w 0xdcc2ea84c30c06 0x120c46a8cc90c82 0x1e9c26288ed08fa 0x1d6c49f88ff1226))) (q (q (w 0x1bb400287590eae 0x192445f4005817e 0xf7c0a1805f084a 0x1a9c09b84d51376) (w 0x180c3d188ff0f5e 0x5fa00fc8e50002 0x141c025847d09d6 0x131420a85090992)) (q (w 0x7c07a88ad11ba 0x1e8c3d688ff0ebe 0x8200fc8e50c06 0x4402c821d0222) (w 0x23940008b2d00b6 0x33ac138884e8023 0x863b282bf17a2 0x10201cc03900b5)))))))) (q (q (q (w 0x7cc0fa8021008e 0x2f9c42740398072 0x201447280010072 0x402c8011003e) (w 0x464024400191ca 0x130c038803f1772 0x1c0c382893f0d42 0x2c45b788448023)) (q (w 0xfc5dc81190eee 0x116200fcd1b00e2 0x130c1ef8c710b2e 0x98c00f869f127e) (w 0x445b9833f016e 0x144c28b867509de 0x220450f88050023 0x225400383a3181e))) (q (w 0x21ac45688dd072e 0x22fc0008c7d0b6a 0x165c1f78c70803f 0x5c52186211372) (w 0x7c325860a802f 0x16d445f80170be2 0xa2200fc00118fa 0xe600085f10c7a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2064632),(1,253),(2,5111538640518316261529867471888390),(3,15504023733),(4,454892702174224403),(5,9408879935013634244777),(7,1677885459),(8,188591625794113514127490018539643604517409370384048148),(9,8523427196331791556740),(10,67132261031769992436841700808414363654),(11,631425591623566710154932592814),(13,92915846938676),(14,60480119504944),(15,77078319199903178781089864),(16,9408974477616970088580),(17,9298280515571646930967),(18,5302198294),(20,43982545690644),(23,141298586435688),(24,1031448572972007557),(25,13423386765),(26,15235268758),(28,17114824768),(29,11342266472),(30,69124845825574729887147274759240548393),(33,136904701190294),(38,21761550277852453192908804),(39,609136323133350497794323972231),(40,127006546428054),(41,1135044008248418409),(42,1135034115059884213),(43,15503581334),(46,127006345175209),(54,623993416772076007855203000468),(55,138548935262261),(56,153935184863254),(59,28137207173206269335320608128061972279811473965060),(61,1477237307995660356),(62,1135033015346733189),(65,31434469571377318393446408),(67,50581897445393),(68,2433116),(71,33551491928950896100589612),(73,1107991073597341844),(74,2302031),(76,9798992004),(79,1153027618217631889),(80,1135036863973195876),(81,138548934287381),(82,130869946544378410569113608),(83,8523332621290379026567),(84,5111711971772587458231506138464396),(85,1474612),(86,22541666271249),(87,616563963479382921825757937712),(88,102762384340328391255310340),(89,127008761258119),(90,99516339626118),(92,567044846138651355107536568328),(93,9298280515020147310613),(94,3837377668280903565332),(99,6174269465),(102,16711745688),(103,636364051456608909967416762504),(104,1288063580368969747),(108,262473514794756239832910438404),(114,136905708085401),(124,13134568225872583925796),(139,14647975838707683155993),(141,16912711700),(149,33249260523574189116170278),(157,136900539924584),(165,1873554622342529031),(166,123324010872754270554857520),(167,3300654586388159899676609725969095097753706514),(172,27986010132),(181,5369143325),(189,235308306669616),(190,14831714372),(211,9187383865151929393302),(234,6778749001),(267,495453138984640553),(295,98967322140813),(301,6912966729),(305,12483674284),(326,16912711733),(327,153933708468244),(340,8523669577),(346,12101532526851450544135),(351,1134991228871524484),(392,140754200109209),(395,12752044182),(404,9297825615170408710168),(424,106115557081245),(426,103915996954781),(461,140200551784613),(507,9187383865151929393300),(522,2883661),(529,121502813519945),(535,1441187618913329169),(540,9298190461721243885704),(548,15053020595190753755202),(556,1135033015347019972),(579,139654890201280),(602,510092958781867370335249203336),(614,38484584874004),(690,23623073865),(728,13503584176538181550126),(734,139654017433774),(748,6912860182),(766,8449424030210194456708),(812,138553767559237),(821,22541666254865),(826,753684),(828,1823994134176776196),(829,1842008532686258180),(850,3514649),(851,3547417),(854,13134550210374361751588),(859,3547423),(860,262470492037476332790977060868),(862,1135016517638963332),(864,1144049557430255764),(865,106115355779217),(873,3547433),(880,14942340130748496445506),(886,3547445),(901,3547457),(914,140754401828966),(915,3514697),(918,7121298999747663880337),(919,2398346971949840908308),(929,3514709),(946,138548264091780),(950,3416421),(951,3481957),(955,1842008533156159492),(984,126034354072493372836585513),(997,32039965665502441481871366),(1055,136905171460322),(1056,127005539819679),(1103,10133872665),(1141,22952075337),(1142,22952075343),(1149,104464947339399),(1150,869294245831483545),(1151,3383639),(1153,843849),(1156,544759509646406076895413289100),(1158,1677901844),(1160,138549136646276),(1178,2150190453584401461496005454520324),(1182,140199679221910),(1183,3416405),(1208,103366241001619),(1226,3416373),(1235,130857387475113),(1257,753686),(1262,3726535069854014447636),(1263,53198639728292136364343429),(1267,1837526928325197890),(1281,725166955476254736),(1295,138550545940501),(1307,10920927384338698674214),(1310,17181909223),(1312,434205),(1316,2883601),(1317,186923755470921),(1330,1107991623152009366),(1331,14610298737421724516418),(1335,486445940535304240),(1344,3481929),(1359,186933889433620),(1362,31433842382079911780335624),(1376,86871620378757),(1377,12617949317),(1378,186923755315220),(1397,972865490711134341),(1398,16711999704),(1413,124807187701924),(1439,138548129177641),(1440,6494006103054195196039),(1442,136901949825159),(1452,2097401),(1462,14905446628856040955950),(1484,13134550211474074664996),(1493,12617949332),(1501,1134976378819821592),(1502,106115557138460),(1513,31433842382078812268691464),(1518,468418346611146760),(1543,16711753881),(1552,1657381842846081063),(1581,8412530547011919970436),(1591,5903665252851260727429),(1592,129757876101316),(1598,136905171460325),(1627,7969862720892540469396),(1633,127008962543780),(1640,127004935749768),(1641,972888031169290375),(1651,136904701452441),(1677,745492),(1682,1477237857684365380),(1686,11363649242107862130708),(1703,972865490711109768),(1713,9076834016644946051240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c400886a502f5 0xb140038881143e 0x2374402811d0072 0x16d445f8017115a) (w 0x20e4607800118fa 0x21ac2bc88bf003e 0x15b446540118002 0x464358011002f)) (q (w 0x21ac008856111a9 0xfe2b0886a8023 0x400883a9090d 0x25400281428023) (w 0x243408f8115001e 0x3e6078000800b 0x243200bc055002d 0x312020c0010046))) (q (q (w 0x93c131846b055a 0x2140ff8c7108b2 0x1d9436183f30062 0x2cc02082ef05da) (w 0x232c3f28c7d0a26 0x5c50f856d0cd6 0x303c402803f11aa 0x4444a8579117e)) (q (w 0x2b12008c00110d6 0x2a7a00bca4b0f96 0x1ba018c0e70216 0x201fc1c9039a) (w 0x280c41c404196b2 0x243433584f1023a 0x1f92022c0f70cea 0x208c3ab81cb1492)))) (q (q (q (w 0x274c26484f111fe 0x11405582e70046 0x11644a886b0002 0x2d45a28079019d) (w 0x2ef445f809f1756 0x13c424e84a91046 0x1d5c00089d30a12 0x29243f284c911fe)) (q (w 0x8c26488ff0eae 0x11e00080ab05ce 0xd4400c82210ec9 0xe3c3968777062e) (w 0x20e417782ed13ce 0x4740118823000a 0x243427884ef022a 0x3dc33587e50cea))) (q (q (w 0x22b446e8045008e 0x23a4000889510d6 0x16f441f40058072 0x235402b8227009e) (w 0x56c26788bf0552 0x208c637876500ea 0x17d42f582ef1482 0x28200cc8e90002)) (q (w 0x11cc45f81d508da 0x133c0b684e909ee 0x40c65b818f0332 0xd845a087650452) (w 0x29044118c6f013a 0x299418e838d05aa 0x42fa80190636 0x54c26780968033))))) (q (q (q (q (w 0x360068103196e 0xd8446584230331 0xaa446a80511986 0xb40158027117e) (w 0x4245758153099e 0x343b240238002 0x2bc32c8bdc801b 0x2354113831706e6)) (q (w 0x21ac45f82a900d6 0x9e25780010022 0x401384cf19a5 0x4011800c804f) (w 0x208a006c7e5095e 0x12bc013800d02d6 0x21ac00c87e5167e 0x113c25a400d91d2))) (q (q (w 0x66448483c108aa 0x133c45f856509d2 0x20404d809f02ba 0x208c52481090fca) (w 0x132447f8a410eae 0x4540968129057e 0xc2006c001001a 0x4543ac86c1127e)) (q (w 0x208c27889d30a0e 0x17d405582e711fa 0xfc00640198002 0xe400288050032) (w 0x2943944005912a 0x1ab2006c2b500c6 0x24fc3b7803d0a1a 0x661f181e30e82)))) (q (q (q (w 0x8e0a7842f0099 0x1c2c369814b0472 0x3fc07887710eda 0x78c05e8b9901ee) (w 0x3dc0788022804f 0x19ec68d814c8047 0x1b845b689dc8057 0x1bac3a184c109d6)) (q (w 0x8c01582e30602 0x28dc11c88ed041a 0x1c0c36587490f16 0x9c1f583e703c6) (w 0x23c0954023858a 0x1304170893509d6 0x163c49f89951a5a 0xae0f1876d01f2))) (q (q (w 0x12ec044814f00ed 0x3e42c7802b01e2 0x78c01189950eda 0xb1401383eb07ce) (w 0x1f940de89de8047 0x2b0c02f806906e2 0xa6c152820b154a 0x454488825704ba)) (q (w 0xe8c49e8d630632 0x17d443588391776 0x2ac17388e90752 0x39c085811a804f) (w 0x45408e8093100a 0x405583a90bea 0xde42d8402b800a 0x19ec562878701a2)))))) (q (q (q (q (q (w 0x19c35b893f0dc2 0x13ac27789e700c6 0x7401287630eb2 0xac28481d517ba) (w 0xb1400888ad11ba 0x1c465800510d6 0x9625480ab11aa 0x141d4863d090d)) (q (w 0x334000402b8002 0xf8c012402d8832 0xbcc5dd83291206 0xc601681370056) (w 0x1e4c51b8c2116d9 0x1c8439386d30f62 0x5c33c8d250e52 0xb141f18019001a))) (q (q (w 0x167c00e400d8952 0x3400bc8cb18fa 0x17d400888ad11ba 0x12a4002886b058a) (w 0x220407880ff0002 0x1ea006c0e70062 0x96c3a684bb1502 0x12a400688d511d6)) (q (w 0x5c00c8ac4801b 0x21ac16285f50022 0x3400084a9000a 0x92006c90311aa) (w 0x2ac5dd80070cb2 0x4dc48188d5001a 0x360158419005a 0x208c56189710ec9)))) (q (q (q (w 0x1274278833f014e 0xb1401486750e5e 0x21ac08e80ad0fca 0x2ac30784cf100a) (w 0x3445f80010bea 0x2b0462d4017800a 0x6617380e70176 0xa3c00b81590d3d)) (q (w 0x20141d4819b0032 0x22fc2fa860f099e 0x2ac0038005001a 0x28c39740078002) (w 0x2444561833f06aa 0x20e4420893d022a 0xac47482c5000e 0x133c402886b05ce))) (q (q (w 0x42fa80ab0c1e 0x1e002800d117e 0x1d4453386a7022d 0x13242ec84eb09de) (w 0x2354013811d018e 0x183c2678805000e 0x17d400888ad11ba 0x1443582c50002)) (q (w 0x1e00688bf0056 0x3e006800f117d 0x78c011806117a5 0x1845524017858a) (w 0x36200cc20f023e 0x1d8c26188ed082a 0x1a74353893f11fe 0x20c0a181e10d3e))))) (q (q (q (q (w 0x105435c401d9a36 0x1d6403888ed0047 0x1cf449f86a711fe 0x176406c40258e8a) (w 0x130405884ef0232 0x7403280250986 0x287c68d80170032 0x237446a800f100a)) (q (w 0x341628011115a 0x21ac002800705e6 0x46433c8014801f 0x7c26686ed1196) (w 0x20e424185ab0ec6 0x128c01482170a12 0x23a400888ad11ba 0x14007800d0056))) (q (q (w 0x194030800701ee 0x2433d401590d6 0x29ba004c0d90892 0x346c00484ef08ca) (w 0x8c038400981ee 0x1d1449f86a70eb2 0x19400a80090986 0x4445688dd00c2)) (q (w 0x346c435800d058a 0x26003800501ee 0x78c46585130171 0x4407b80090106) (w 0x21ac0028007058a 0x339c4024005801e 0x3445f800f000a 0x237401d40058002)))) (q (q (q (w 0x157c3924007800a 0x264028311117e 0x3600280530001 0x14b401981f50151) (w 0x3e289806d18e2 0x10a008c1030041 0x5600280010292 0xbcc008817d001d)) (q (w 0x3e289807d100a 0x3c1ef800b08b1 0x232c2898aed002a 0x22fc2af856b11aa) (w 0x34333816b1046 0x1c00080050012 0x199c2f880e5100a 0x1c0048805001a))) (q (q (w 0x71c14640078002 0x353c01b86bc8013 0x110400483f7034e 0x22fc04684cf087e) (w 0x127425784a90fca 0x40028805000e 0x26029802e800f 0xd4177807d0ec9)) (q (w 0x20e41d1893d11f6 0x2434005c115023a 0x3dc0028b590cce 0x14c00088cb000e) (w 0x237409d80050002 0x102006c0050002 0x400288dd0012 0x235444f80428013))))))) (q (q (q (w 0x2374006803b0aaa 0x1e00380050002 0x232c289807d0025 0x22fc2af856b11aa) (w 0x1410e8244801b 0x1741cd8cd0801f 0x2ac51e8667001e 0x240008007000a)) (q (w 0x17432689a6801f 0x199c576800f0862 0x237400d800d147a 0x400280070156) (w 0x2c4e9400f8012 0xd54402882309e2 0x10e42f88b0b01ca 0xa6c00680090cce))) (q (q (w 0x232c0fc82470486 0x2ac00788d50aaa 0x14003801b0002 0xcfc043400191ba) (w 0xbac411830709e2 0x2642fe80b50fca 0x4045807f0122 0x155446581f90082)) (q (w 0x6c006800f11aa 0x2ac004889511ba 0x18005000e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h42 h43 h47 h48 h56 h58 h59 h62 h64 h81 h91 h92 h112 h116 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3935,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,(R u43 Z1773 43),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z178,(R Z4048 u62 62),Z178,Z178⟩,(R u85 Z1112 85),(R u37 Z1962 37),Z3333⟩,⟨Z480,(R (R Z1312 u28 28) u58 58),(R (R Z2430 u107 107) u112 112),Z3614⟩,⟨Z701,Z1573,(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z979 91),Z1825,(R u121 Z3143 121)⟩,⟨⟨Z290,Z4089,Z290,Z290⟩,(R u85 Z1159 85),(R u56 Z2017 56),Z3434⟩,⟨(R u43 Z525 43),(R u91 Z1393 91),(R Z2563 u58 58),Z3653⟩,⟨(R (R Z748 u16 16) u47 47),(R u91 Z1597 91),(R u56 Z2811 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3987,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1037 u92 92) u116 116),(R Z1870 u116 116),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z400,Z4113,Z400,Z400⟩,(R u56 Z1197 56),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3501⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1501,(R Z2616 u59 59),Z3712⟩,⟨Z808,Z1647,(R u56 Z2866 56),Z3883⟩⟩,⟨⟨⟨Z149,Z4026,Z149,Z149⟩,(R u85 Z1073 85),(R u37 Z1909 37),Z3297⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R u101 Z2313 101),Z3559⟩,⟨(R Z642 u5 5),Z1540,(R u56 Z2654 56),Z3763⟩,⟨Z897,(R u42 Z1723 42),(R u121 Z2938 121),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z934 u81 81),(R u43 Z1785 43),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z182,Z4067,Z182,Z182⟩,(R u21 Z1131 21),(R Z1983 u47 47),Z3351⟩,⟨Z496,(R (R Z1337 u92 92) u122 122),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z3618⟩,⟨Z708,Z1582,(R u101 (R u85 Z2745 85) 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z985 u81 81),(R Z1842 u44 44),Z3188⟩,⟨⟨Z309,Z4097,Z309,Z309⟩,(R u85 Z1169 85),(R u56 (R u48 Z2028 48) 56),Z3441⟩,⟨(R u91 Z541 91),(R u21 Z1456 21),Z2586,Z3660⟩,⟨Z760,Z1606,(R u56 Z2815 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4001,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),Z3241⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,(R u56 Z1202 56),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3508⟩,⟨Z598,Z1517,Z2636,Z3718⟩,⟨Z815,Z1656,(R (R u56 Z2880 56) u64 64),Z3895⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z462,(R Z4167 u62 62),Z462,Z462⟩,(R u121 Z1268 121),Z2329,Z3568⟩,⟨Z648,Z1544,(R u56 Z2658 56),Z3774⟩,⟨Z902,(R u42 Z1730 42),(R u121 Z2942 121),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z957 u27 27),Z1810,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z186,Z4074,Z186,Z186⟩,(R u21 Z1141 21),(R u101 Z1995 101),Z3410⟩,⟨(R Z507 u106 106),(R u91 Z1378 91),Z2511,Z3635⟩,⟨Z719,(R u91 Z1586 91),(R Z2778 u62 62),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1010 u28 28),Z1853,Z3204⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1187,Z2044,Z3458⟩,⟨(R u91 Z550 91),(R u85 Z1475 85),(R Z2592 u122 122),Z3666⟩,⟨Z771,(R (R Z1630 u16 16) u64 64),Z2832,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1053 21),(R u101 Z1892 101),Z3258⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1219,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3514⟩,⟨Z609,Z1529,(R Z2645 u116 116),Z3724⟩,⟨(R Z828 u112 112),(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2885 56) u64 64),Z3900⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z3319⟩,⟨(R u42 Z469 42),(R u121 Z1280 121),(R u48 (R u42 Z2342 42) 48),Z3599⟩,⟨Z656,Z1550,Z2662,Z3783⟩,⟨Z920,Z1751,(R u121 Z3026 121),Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z969,Z1818,(R Z3129 u62 62)⟩,⟨⟨(R Z270 u5 5),Z4079,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1154,(R u101 Z2000 101),Z3427⟩,⟨(R u43 Z516 43),(R (R u91 Z1389 91) u92 92),Z2551,Z3644⟩,⟨Z723,(R u91 Z1591 91),Z2799,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3979 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),Z1866,(R Z3209 u122 122)⟩,⟨⟨Z360,Z4108,Z360,Z360⟩,(R u56 Z1191 56),(R (R Z2112 u106 106) u107 107),Z3488⟩,⟨Z567,(R u85 Z1488 85),Z2604,Z3683⟩,⟨Z776,Z1636,Z2852,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z1901 101),Z3262⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u120 120),(R u37 Z2285 37),Z3522⟩,⟨(R Z615 u92 92),Z1536,Z2650,Z3759⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3906⟩⟩,⟨⟨⟨Z174,Z4043,Z174,Z174⟩,(R u85 Z1107 85),Z1957,Z3325⟩,⟨Z476,Z1296,(R (R Z2377 u106 106) u112 112),Z3608⟩,⟨Z678,Z1561,(R u56 Z2666 56),Z3789⟩,⟨Z924,(R Z1760 u106 106),(R u121 (R u91 Z3038 91) 121),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3937,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z930 u81 81),(R u43 Z1774 43),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z179,Z4049,Z179,Z179⟩,Z1128,(R u37 Z1970 37),Z3337⟩,⟨Z486,(R (R Z1314 u28 28) u58 58),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3615⟩,⟨Z702,(R Z1574 u27 27),(R u37 (R u21 Z2720 21) 37),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3959 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z980 91),Z1831,(R u121 Z3144 121)⟩,⟨⟨(R Z298 u69 69),Z4090,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R u56 (R u48 Z2019 48) 56),Z3436⟩,⟨(R u43 Z530 43),(R u21 Z1449 21),(R Z2565 u58 58),Z3654⟩,⟨(R (R Z749 u16 16) u47 47),(R u91 Z1598 91),(R u56 Z2812 56),Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3989,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1873 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,Z1199,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3503⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1511,(R Z2618 u59 59),Z3713⟩,⟨Z809,(R Z1653 u92 92),(R u56 Z2869 56),Z3884⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),Z3303⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3560⟩,⟨(R Z643 u5 5),Z1541,Z2655,Z3764⟩,⟨Z898,(R u42 Z1726 42),(R u121 Z2939 121),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1788,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z183,Z4071,Z183,Z183⟩,(R u21 Z1132 21),(R u101 Z1985 101),Z3359⟩,⟨Z497,(R (R Z1338 u92 92) u122 122),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3619⟩,⟨Z710,Z1583,(R u101 (R u85 Z2746 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R Z1843 u44 44),Z3192⟩,⟨⟨(R Z323 u5 5),Z4098,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u48 Z2029 48),Z3445⟩,⟨Z543,(R u21 Z1458 21),(R (R Z2588 u116 116) u122 122),Z3661⟩,⟨Z761,Z1608,(R u56 Z2816 56),Z3862⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1889 101),Z3245⟩,⟨⟨Z405,(R Z4146 u62 62),Z405,Z405⟩,Z1213,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3509⟩,⟨Z602,(R Z1524 u62 62),(R Z2641 u116 116),Z3719⟩,⟨Z817,(R Z1657 u92 92),(R (R u56 Z2881 56) u64 64),Z3896⟩⟩,⟨⟨⟨Z160,(R Z4032 u62 62),Z160,Z160⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R (R Z3316 u112 112) u120 120)⟩,⟨(R u42 Z463 42),(R u121 Z1271 121),(R u48 (R u42 Z2330 42) 48),Z3569⟩,⟨Z650,Z1545,(R u56 Z2659 56),Z3775⟩,⟨Z903,(R u42 Z1732 42),(R u121 Z2943 121),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z962 u27 27),(R Z1813 u107 107),Z3105⟩,⟨⟨Z187,Z4076,Z187,Z187⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z3412⟩,⟨(R Z509 u106 106),(R u91 Z1381 91),(R u121 Z2516 121),Z3637⟩,⟨Z720,Z1587,Z2796,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1011 u28 28),Z1855,(R Z3205 u122 122)⟩,⟨⟨Z335,Z4102,Z335,Z335⟩,Z1188,Z2050,Z3460⟩,⟨(R u91 Z555 91),(R u85 Z1481 85),(R (R Z2593 u116 116) u122 122),Z3668⟩,⟨Z772,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2849,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4013 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1057 21),(R u101 Z1894 101),Z3259⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3515⟩,⟨(R Z612 u92 92),Z1530,Z2646,Z3733⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z3901⟩⟩,⟨⟨⟨Z164,Z4037,Z164,Z164⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z3321⟩,⟨(R u42 Z472 42),Z1288,Z2365,Z3601⟩,⟨(R Z669 u69 69),Z1553,Z2663,Z3784⟩,⟨Z921,Z1754,(R u121 Z3027 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z970 91),Z1819,(R u121 Z3132 121)⟩,⟨⟨Z284,Z4080,Z284,Z284⟩,(R u85 Z1156 85),Z2009,Z3430⟩,⟨Z517,(R (R u91 Z1390 91) u92 92),Z2557,Z3645⟩,⟨Z724,(R u91 Z1592 91),(R Z2802 u120 120),Z3837⟩⟩,⟨⟨⟨Z87,Z3980,Z87,Z87⟩,Z1016,(R Z1867 u116 116),(R Z3210 u122 122)⟩,⟨⟨Z363,Z4109,Z363,Z363⟩,Z1193,(R u42 Z2135 42),Z3495⟩,⟨(R (R Z587 u16 16) u44 44),(R u85 Z1493 85),Z2610,Z3684⟩,⟨Z804,Z1640,(R Z2855 u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),Z3263⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1231 u120 120),(R (R Z2299 u41 41) u47 47),Z3524⟩,⟨(R Z616 u92 92),Z1537,Z2651,Z3760⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),(R u121 Z2935 121),Z3910⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,(R u85 Z1108 85),Z1958,Z3327⟩,⟨(R u42 Z477 42),Z1305,Z2424,Z3611⟩,⟨Z681,Z1562,Z2700,Z3791⟩,⟨Z925,(R Z1763 u106 106),(R u121 (R u91 Z3040 91) 121),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3938 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z932 u81 81),Z1775,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z180,Z4065,Z180,Z180⟩,Z1129,(R u37 Z1971 37),Z3339⟩,⟨Z488,Z1331,(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3616⟩,⟨Z703,(R Z1579 u27 27),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,Z1834,Z3186⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,(R u85 Z1167 85),(R u48 Z2020 48),Z3437⟩,⟨(R Z533 u27 27),(R u21 Z1452 21),(R Z2566 u58 58),Z3656⟩,⟨Z751,Z1599,(R u56 Z2813 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1879 37),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,(R u56 Z1200 56),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3505⟩,⟨Z592,Z1512,(R Z2619 u59 59),Z3715⟩,⟨Z811,(R Z1654 u92 92),(R u56 Z2875 56),Z3885⟩⟩,⟨⟨⟨Z155,Z4028,Z155,Z155⟩,Z1076,(R u37 Z1911 37),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z455,(R Z4165 u62 62),Z455,Z455⟩,(R Z1256 u27 27),(R u101 Z2320 101),Z3563⟩,⟨Z645,Z1542,Z2656,Z3765⟩,⟨Z899,(R u42 Z1727 42),(R u121 Z2940 121),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,Z1797,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z184,Z4072,Z184,Z184⟩,(R u21 Z1133 21),(R u101 Z1986 101),Z3375⟩,⟨Z499,(R Z1339 u122 122),Z2488,Z3620⟩,⟨Z715,(R u91 Z1584 91),Z2753,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R Z1844 u44 44),Z3198⟩,⟨⟨Z331,(R Z4099 u62 62),Z331,Z331⟩,(R u85 Z1171 85),(R u56 Z2030 56),Z3446⟩,⟨(R u91 Z544 91),(R u21 Z1462 21),(R (R Z2589 u116 116) u122 122),Z3663⟩,⟨Z762,(R (R Z1628 u28 28) u64 64),Z2823,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1049 21),(R u101 Z1890 101),Z3246⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,Z1214,(R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59),Z3510⟩,⟨Z604,(R Z1525 u62 62),(R Z2642 u116 116),Z3721⟩,⟨Z820,(R Z1658 u92 92),(R (R u56 Z2883 56) u64 64),Z3897⟩⟩,⟨⟨⟨Z161,Z4033,Z161,Z161⟩,(R u21 Z1081 21),(R u101 Z1936 101),Z3317⟩,⟨Z465,(R u121 (R u91 Z1274 91) 121),(R u42 Z2336 42),Z3570⟩,⟨Z651,Z1546,(R u56 Z2660 56),Z3776⟩,⟨Z906,Z1735,(R u121 Z2944 121),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z967 91),(R Z1815 u107 107),(R u57 Z3117 57)⟩,⟨⟨Z188,(R Z4077 u62 62),Z188,Z188⟩,(R u21 Z1144 21),(R u101 Z1997 101),Z3424⟩,⟨Z512,(R u91 Z1384 91),(R Z2537 u81 81),Z3639⟩,⟨Z721,Z1588,Z2797,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1013 u28 28),Z1859,(R Z3206 u122 122)⟩,⟨⟨Z346,Z4106,Z346,Z346⟩,(R u56 Z1189 56),(R (R Z2058 u112 112) u120 120),Z3462⟩,⟨(R Z560 u107 107),(R u85 Z1482 85),Z2594,Z3670⟩,⟨Z773,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2850,Z3871⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z3260⟩,⟨⟨(R Z429 u41 41),(R Z4152 u62 62),(R Z429 u41 41),(R Z429 u41 41)⟩,Z1222,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3517⟩,⟨Z613,Z1532,(R u56 Z2648 56),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),Z3903⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z3322⟩,⟨(R u42 Z474 42),Z1293,Z2375,Z3602⟩,⟨(R Z670 u69 69),Z1556,(R u56 Z2664 56),Z3786⟩,⟨Z922,Z1757,(R u121 (R u91 Z3029 91) 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z971 91),Z1821,(R u121 Z3137 121)⟩,⟨⟨Z287,Z4087,Z287,Z287⟩,(R u85 Z1157 85),Z2011,Z3432⟩,⟨(R u43 Z519 43),(R (R u91 Z1391 91) u92 92),Z2560,Z3651⟩,⟨Z736,Z1595,(R Z2803 u120 120),Z3840⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z1021,(R Z1868 u116 116),Z3211⟩,⟨⟨Z395,Z4111,Z395,Z395⟩,Z1194,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3496⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1496,Z2613,Z3707⟩,⟨Z805,Z1641,(R Z2856 u120 120),Z3881⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z3291⟩,⟨⟨(R u65 Z443 65),(R Z4158 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1232 u120 120),(R u101 Z2304 101),Z3525⟩,⟨(R Z617 u92 92),Z1538,(R u56 Z2652 56),Z3761⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R u121 Z2936 121),Z3911⟩⟩,⟨⟨⟨Z176,Z4045,Z176,Z176⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z3328⟩,⟨(R u42 Z478 42),(R (R Z1310 u28 28) u58 58),Z2428,Z3612⟩,⟨(R Z694 u16 16),Z1563,(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨Z927,Z1765,Z3052,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z933 u81 81),(R u43 Z1782 43),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z181,Z4066,Z181,Z181⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z3341⟩,⟨Z491,(R (R Z1336 u92 92) u122 122),(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),Z3617⟩,⟨Z705,(R u91 Z1580 91),(R u101 (R u85 Z2742 85) 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z982 91),(R Z1839 u44 44),Z3187⟩,⟨⟨Z308,Z4094,Z308,Z308⟩,(R u85 Z1168 85),(R u56 (R u48 Z2025 48) 56),Z3439⟩,⟨Z539,(R u21 Z1455 21),(R Z2567 u58 58),Z3658⟩,⟨Z756,Z1603,(R u56 Z2814 56),Z3860⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3993,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1880 37),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,(R u56 Z1201 56),(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3506⟩,⟨Z595,Z1514,(R Z2620 u59 59),Z3716⟩,⟨Z814,(R Z1655 u92 92),(R u56 Z2878 56),Z3886⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,(R u121 (R u91 Z1265 91) 121),Z2325,Z3564⟩,⟨Z647,Z1543,Z2657,Z3773⟩,⟨Z901,(R u42 Z1729 42),(R u121 Z2941 121),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,Z1801,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z185,Z4073,Z185,Z185⟩,(R u21 Z1140 21),(R u101 Z1987 101),Z3390⟩,⟨Z502,(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),Z3632⟩,⟨Z718,(R u91 Z1585 91),(R u56 Z2766 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,Z1846,Z3199⟩,⟨⟨Z333,(R Z4100 u62 62),Z333,Z333⟩,Z1182,(R u56 (R u48 Z2031 48) 56),Z3449⟩,⟨(R u91 Z546 91),(R u21 Z1467 21),(R (R Z2591 u116 116) u122 122),Z3665⟩,⟨Z766,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2824,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u101 Z1891 101),Z3252⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2269,Z3512⟩,⟨Z606,Z1527,(R Z2644 u116 116),Z3722⟩,⟨(R Z827 u112 112),Z1659,(R (R u56 Z2884 56) u64 64),Z3898⟩⟩,⟨⟨⟨Z162,Z4035,Z162,Z162⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z3318⟩,⟨(R u42 Z466 42),(R u121 (R u91 Z1277 91) 121),(R u48 (R u42 Z2340 42) 48),Z3598⟩,⟨Z654,Z1548,Z2661,Z3780⟩,⟨Z908,Z1750,(R (R u121 Z2945 121) u122 122),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3949,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z968,(R Z1817 u107 107),(R u57 Z3118 57)⟩,⟨⟨Z190,Z4078,Z190,Z190⟩,(R u21 Z1145 21),(R u101 Z1998 101),Z3425⟩,⟨Z513,(R (R u91 Z1388 91) u92 92),Z2541,Z3641⟩,⟨Z722,Z1589,Z2798,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1014 u28 28),(R Z1865 u116 116),(R Z3207 u122 122)⟩,⟨⟨(R Z349 u69 69),Z4107,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u121 Z2109 121),Z3467⟩,⟨Z565,(R u85 Z1487 85),Z2600,Z3680⟩,⟨Z775,Z1634,Z2851,Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z3261⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u37 Z2284 37),Z3521⟩,⟨(R Z614 u92 92),Z1533,Z2649,Z3758⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),Z3905⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z3323⟩,⟨(R u42 Z475 42),Z1294,(R (R Z2376 u106 106) u112 112),Z3604⟩,⟨Z671,Z1557,(R u56 Z2665 56),Z3787⟩,⟨Z923,(R Z1759 u106 106),(R u121 Z3036 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1822,(R u121 Z3138 121)⟩,⟨⟨Z288,Z4088,Z288,Z288⟩,(R u85 Z1158 85),(R u48 Z2016 48),Z3433⟩,⟨(R u43 Z521 43),(R (R u91 Z1392 91) u92 92),(R Z2562 u58 58),Z3652⟩,⟨(R (R Z747 u16 16) u47 47),(R u91 Z1596 91),Z2806,Z3841⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3983,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1036 u92 92),(R Z1869 u116 116),Z3226⟩,⟨⟨Z399,(R Z4112 u62 62),Z399,Z399⟩,(R u56 Z1195 56),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3500⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,(R Z2615 u59 59),Z3708⟩,⟨Z806,Z1642,(R u56 Z2865 56),Z3882⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u85 Z1068 85),(R u37 Z1907 37),Z3294⟩,⟨⟨(R u65 Z446 65),(R Z4159 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R u101 Z2307 101),Z3540⟩,⟨Z618,Z1539,(R u56 Z2653 56),Z3762⟩,⟨Z896,Z1712,(R u121 Z2937 121),Z3912⟩⟩,⟨⟨⟨Z177,Z4047,Z177,Z177⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z3331⟩,⟨(R u42 Z479 42),(R (R Z1311 u28 28) u58 58),(R (R Z2429 u107 107) u112 112),Z3613⟩,⟨(R Z697 u16 16),Z1569,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨Z928,(R u43 Z1770 43),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
