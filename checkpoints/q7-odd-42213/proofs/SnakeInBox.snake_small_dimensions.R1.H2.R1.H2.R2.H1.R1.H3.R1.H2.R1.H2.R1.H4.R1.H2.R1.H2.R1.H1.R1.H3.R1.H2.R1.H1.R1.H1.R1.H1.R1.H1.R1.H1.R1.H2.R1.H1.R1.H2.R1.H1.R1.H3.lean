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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139654620758136) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 16040730831) (lf 3162411)) (node (lf 110512261111941) (lf 3557187603) (lf 13134568226422340206628) (lf 3440993)) (node (lf 87421443301523) (lf 139100905971869) (lf 8523735087) (lf 85772107743256)) (node (lf 10625612833327407104016) (lf 1026932878649893058) (lf 1153060609606910140) (lf 15771959336))) (node (node (lf 4630814725) (lf 11879686285) (lf 114912724066449) (lf 3326269)) (node (lf 113811198828687) (lf 103915996881045) (lf 13208364209366475784230) (lf 3539303)) (node (lf 972861642219094152) (lf 12953575599) (lf 1007715) (lf 86871887822876)) (node (lf 95119098552453) (lf 1646665) (lf 9408965512754617893054) (lf 13087801408))) (node (node (lf 2617434119) (lf 11879702695) (lf 16644776088) (lf 3211591)) (node (lf 10403094675) (lf 4094124083) (lf 57731273269289) (lf 3375481)) (node (lf 103914386186381) (lf 4362592317) (lf 2040055) (lf 92369580261406)) (node (lf 56627600613383) (lf 972891882211819656) (lf 3350935) (lf 1925315))) (node (node (lf 40134925950981) (lf 35737416572945) (lf 121510666272924) (lf 3375445)) (node (lf 99516071190675) (lf 11658630518499585654812) (lf 1925347) (lf 3473791)) (node (lf 999886538786652302) (lf 581699) (lf 8523833435) (lf 13422362659)) (node (lf 10920940892388331929636) (lf 7315628109) (lf 3326241) (lf 15772450916)))) (node (node (node (lf 1106053) (lf 1532079) (lf 16040845519) (lf 3277107)) (node (lf 110512261243017) (lf 12148170899) (lf 129757741859012) (lf 3539297)) (node (lf 10268893319) (lf 1564735) (lf 140203773452463) (lf 98966247473176)) (node (lf 811043) (lf 5302198343) (lf 2089087) (lf 105565196386356))) (node (node (lf 13221568645) (lf 15906218149) (lf 6241689621) (lf 3309887)) (node (lf 114910844559501) (lf 846776247694688404) (lf 1108012517094375590) (lf 3375473)) (node (lf 87421711769747) (lf 140200686117039) (lf 2056439) (lf 105563585773596)) (node (lf 125905424130181) (lf 12101532530700077023300) (lf 141304224751809) (lf 12885778496))) (node (node (lf 11208302727) (lf 11745419407) (lf 14967070931) (lf 3375433)) (node (lf 14161207443) (lf 8254906427) (lf 66527500738633) (lf 3506553)) (node (lf 990895282651873428) (lf 106115691421873) (lf 2039929) (lf 109961766567966)) (node (lf 127005338443943) (lf 1695949) (lf 3547567) (lf 2064579))) (node (node (lf 79791760533807327459983364) (lf 106114751783081) (lf 122610177917086) (lf 3539285)) (node (lf 99516071190661) (lf 139101174472891) (lf 13429720636300764741676) (lf 86871082516496)) (node (lf 253981) (lf 1728707) (lf 16980599003) (lf 1925155)) (node (lf 97318121824421) (lf 15906480325) (lf 3162407) (lf 15435915366)))) (node (node (node (lf 1597587) (lf 1417261) (lf 5436465225) (lf 3473717)) (node (lf 112710479126669) (lf 1482805) (lf 129757741613220) (lf 3375461)) (node (lf 1253401) (lf 69823350956063) (lf 7449944145) (lf 109961363914776)) (node (lf 29139809902597) (lf 6912860231) (lf 210015244632126) (lf 125356405981236))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 22817570836) (lf 3408193)) (node (lf 936845489248256140) (lf 12819161239) (lf 66527500755045) (lf 3482023)) (node (lf 120407060603027) (lf 140200551866527) (lf 2056419) (lf 125354795368476)) (node (lf 125906229436549) (lf 119310502125765) (lf 3162371) (lf 139650862661696))) (node (node (lf 11208417415) (lf 16040452239) (lf 1810525) (lf 3490121)) (node (lf 3556941843) (lf 12819325083) (lf 7047028777) (lf 3277179)) (node (lf 1302559) (lf 106115624304816) (lf 25233924200) (lf 136350046027806)) (node (lf 11745419399) (lf 1695939) (lf 3326217) (lf 126457259802696))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 6913040483) (lf 3473751)) (node (lf 810733704834072708) (lf 106115557138605) (lf 139104127393965) (lf 13087408144)) (node (lf 253969) (lf 6778593349) (lf 141304224768237) (lf 98967321215016)) (node (lf 96768366002340) (lf 8707854109071898083468) (lf 3309863) (lf 139653412798566)))) (node (node (node (lf 2483101701) (lf 4094009381) (lf 5436416017) (lf 3195197)) (node (lf 113809185431687) (lf 1387141674136125476) (lf 13208364209916567371846) (lf 3408231)) (node (lf 119307280507029) (lf 11732696719070832476190) (lf 13577299093589848621104) (lf 15771828248)) (node (lf 55528894275589) (lf 127007083520135) (lf 141304358756543) (lf 136351522422836))) (node (node (lf 1105927) (lf 7449485359) (lf 22951804950) (lf 3227973)) (node (lf 1543675923) (lf 135251876954262) (lf 7047274569) (lf 3391859)) (node (lf 981886983952621714) (lf 140200551768223) (lf 1728691) (lf 136349911810076)) (node (lf 1026919682362613892) (lf 972891882211819716) (lf 3252619) (lf 15302418532))) (node (node (lf 1122313) (lf 3288719401) (lf 761885) (lf 3244363)) (node (lf 3557007381) (lf 1548349) (lf 876643) (lf 3359103)) (node (lf 87421577519247) (lf 140750441922736) (lf 140754200477912) (lf 12080021539)) (node (lf 1035923583082487942) (lf 1053962173398220994) (lf 3277079) (lf 16913072200))) (node (node (lf 92918464454789) (lf 797232803100295312) (lf 1876069) (lf 3391835)) (node (lf 1677910023) (lf 139101174472877) (lf 8523735143) (lf 15771762704)) (node (lf 532509) (lf 6778560517) (lf 141304224653533) (lf 109962437656616)) (node (lf 385069) (lf 5302181903) (lf 3424553) (lf 2064619))))) (node (node (node (node (node (lf 286727) (lf 17047715966) (lf 286727) (lf 286727)) (lf 1433773) (lf 14966972615) (lf 3244331)) (node (lf 92919001391241) (lf 11289668610479358230546) (lf 13134550210374361710628) (lf 3473761)) (node (lf 10268893331) (lf 139100905906333) (lf 69826438291535) (lf 86871619387416)) (node (lf 303139) (lf 918844288368394372) (lf 1153060609606779068) (lf 136350717116456))) (node (node (lf 9463472261) (lf 15906250925) (lf 114912791199944) (lf 3162431)) (node (lf 927828394321764486) (lf 103366241173668) (lf 127008828350631) (lf 3309933)) (node (lf 118757524684936) (lf 12953575583) (lf 1007667) (lf 10469269532)) (node (lf 125905692598437) (lf 44535120453701) (lf 141304359002361) (lf 109964048269376))) (node (node (lf 4764917767) (lf 12819243183) (lf 8255152219) (lf 3227975)) (node (lf 14161191059) (lf 4094124059) (lf 8121032805) (lf 3408249)) (node (lf 121506572181645) (lf 4362592305) (lf 17114783975) (lf 98966650126366)) (node (lf 10846892702916925472774) (lf 647245) (lf 3416479) (lf 16643981379))) (node (node (lf 40134926016521) (lf 4362477609) (lf 140202699612319) (lf 3391829)) (node (lf 99516339626131) (lf 11658617006051033448476) (lf 2056427) (lf 3506559)) (node (lf 999903581552459926) (lf 811075) (lf 8523833403) (lf 15301640227)) (node (lf 10920940888539839889416) (lf 14027432133) (lf 3178789) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 1925295) (lf 16040714383) (lf 3309875)) (node (lf 7379454313395251101828) (lf 1532083) (lf 129757741858980) (lf 3162467)) (node (lf 10671546515) (lf 69823350956091) (lf 131407143362735) (lf 105563317338136)) (node (lf 1351717) (lf 6912811079) (lf 210015244730478) (lf 12080144436))) (node (node (lf 10000375941) (lf 12684992653) (lf 22817767492) (lf 3326271)) (node (lf 792713258540826760) (lf 103366241058964) (lf 1108016365720617126) (lf 3408241)) (node (lf 102815008792731) (lf 140200686117023) (lf 2023651) (lf 10469531676)) (node (lf 99517413499013) (lf 12101532526851584983048) (lf 141304291885304) (lf 15772155968))) (node (node (lf 13355786375) (lf 16040452263) (lf 14967070875) (lf 3408201)) (node (lf 14161240211) (lf 12819341499) (lf 57731139051561) (lf 3539321)) (node (lf 990895282651873420) (lf 141300197744829) (lf 25233924200) (lf 125354929586206)) (node (lf 11342766215) (lf 1679555) (lf 3383707) (lf 17046683715))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 761937) (lf 3359063)) (node (lf 99516339626117) (lf 103916399665309) (lf 139104127590605) (lf 9663963152)) (node (lf 4362330137) (lf 1859779) (lf 16980598971) (lf 16643981347)) (node (lf 92919941079177) (lf 15906611405) (lf 3211559) (lf 15772467302)))) (node (node (node (lf 106662426886276) (lf 3288703013) (lf 663631) (lf 3506485)) (node (lf 95118293049477) (lf 33538661834789) (lf 1892455) (lf 3391845)) (node (lf 1677910037) (lf 69823216705567) (lf 7315529777) (lf 125354526933016)) (node (lf 55528894308389) (lf 6912794631) (lf 141304358985919) (lf 126455917625396))) (node (node (lf 13221666949) (lf 1433647) (lf 2801734) (lf 3522881)) (node (lf 936845489248256136) (lf 104465551376534) (lf 57731273498697) (lf 3506545)) (node (lf 120409073885339) (lf 12819226783) (lf 2056371) (lf 126454307012636)) (node (lf 810742502202318980) (lf 119310502125705) (lf 3187075) (lf 13422362691))) (node (node (lf 13355901063) (lf 1450033) (lf 761947) (lf 3539273)) (node (lf 1946361877) (lf 16845889723) (lf 1925227) (lf 3309947)) (node (lf 2080595991) (lf 1153027620231151792) (lf 25233924200) (lf 16912728094)) (node (lf 15503581351) (lf 1794255) (lf 3522835) (lf 13422649416))) (node (node (lf 110511187370119) (lf 106114751766673) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 1237015) (lf 106115557138589) (lf 1067481769849749676) (lf 109960827043856)) (node (lf 532511) (lf 4899512325) (lf 141304224768221) (lf 105564391079976)) (node (lf 92919873962120) (lf 1695823) (lf 3326247) (lf 16643981419)))) (node (node (node (lf 4630585349) (lf 7315365933) (lf 5436416017) (lf 3244349)) (node (lf 96217938927759) (lf 1387141674136125460) (lf 13208364209916567371814) (lf 3424615)) (node (lf 84122707067016) (lf 12953575611) (lf 1657385143260282928) (lf 136349643374616)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 9445881521099734106334) (lf 16912908340))) (node (node (lf 1543577607) (lf 4228243495) (lf 136903761928345) (lf 3260741)) (node (lf 3422740499) (lf 135252682260630) (lf 7047274537) (lf 3424627)) (node (lf 1286173) (lf 9371810785588751483038) (lf 1126035161941164210) (lf 16912711708)) (node (lf 1026919682631049348) (lf 7969930299079227113608) (lf 3260675) (lf 15435874371))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 139103053766813) (lf 3293515)) (node (lf 3556941829) (lf 35738222026805) (lf 1007723) (lf 3383707)) (node (lf 105014032031895) (lf 140750441906352) (lf 16712122584) (lf 12885426211)) (node (lf 1384489) (lf 5436448837) (lf 3326231) (lf 139651399532616))) (node (node (lf 110510650499205) (lf 864788446912544912) (lf 55531981545509) (lf 3318163)) (node (lf 2080563219) (lf 139101174472861) (lf 7449927759) (lf 136349106503696)) (node (lf 204817) (lf 97926681079912863791333380) (lf 141304224653501) (lf 125355600674856)) (node (lf 483373) (lf 12322920481182758518798) (lf 3457321) (lf 17046683755))))) (node (node (node (node (lf 286739) (lf 1532077) (lf 16040714439) (lf 3260715)) (node (lf 110511187435657) (lf 1482931) (lf 13134568224772871192612) (lf 3490145)) (node (lf 87421443301511) (lf 9298023808194401697964) (lf 69826438291503) (lf 10200834072)) (node (lf 319523) (lf 1026932878448541828) (lf 1139548160517701820) (lf 16912810024))) (node (node (lf 10000343173) (lf 12684992677) (lf 14698569875) (lf 3211583)) (node (lf 927837190414786694) (lf 103366241173652) (lf 1108016365720846534) (lf 3342701)) (node (lf 118757524668552) (lf 17114341567) (lf 811059) (lf 92369446043676)) (node (lf 99517145063557) (lf 57729259987013) (lf 141304359002305) (lf 125357211287616))) (node (node (lf 4765048839) (lf 16040468655) (lf 1558312547454246938) (lf 3293511)) (node (lf 10403111059) (lf 8254890043) (lf 7047258185) (lf 3449251)) (node (lf 846763051944411276) (lf 4362575921) (lf 2089207) (lf 105563719991326)) (node (lf 10847144907794593103878) (lf 745551) (lf 3449251) (lf 16644595832))) (node (node (lf 40134926082057) (lf 3288670225) (lf 140202699514015) (lf 3473749)) (node (lf 86321931657349) (lf 106115557187765) (lf 1941613) (lf 3539327)) (node (lf 999903581552427150) (lf 1614019) (lf 13946306040904549089338) (lf 15435874339)) (node (lf 10920940892388331929608) (lf 15906513101) (lf 3309861) (lf 16913301604)))) (node (node (node (lf 1597573) (lf 1925307) (lf 1712209) (lf 3375413)) (node (lf 86321394720901) (lf 1466515) (lf 125909249589412) (lf 3309923)) (node (lf 10671546503) (lf 35738356146207) (lf 1076488969238724782) (lf 10201096216)) (node (lf 29140078370853) (lf 4899528711) (lf 1720444884832075838) (lf 13087703092))) (node (node (lf 11074117765) (lf 15906349229) (lf 186923151294484) (lf 3350935)) (node (lf 936828446616682632) (lf 12819259559) (lf 9076870067985174806694) (lf 3441009)) (node (lf 120407194837147) (lf 12819325087) (lf 2023635) (lf 13087506460)) (node (lf 125906229502117) (lf 12101532530700077023240) (lf 141304291885248) (lf 136352327729216))) (node (node (lf 10134610055) (lf 12819226767) (lf 14698569883) (lf 3424585)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 8121032777) (lf 3187075)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 25233924200) (lf 126454441230366)) (node (lf 15503532199) (lf 1794253) (lf 3178761) (lf 17047249022))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 23623073872) (lf 3408215)) (node (lf 702645114753925252) (lf 139100906021045) (lf 139104127590573) (lf 98965710602256)) (node (lf 253977) (lf 1613893) (lf 17114816731) (lf 2064419)) (node (lf 97318121824393) (lf 14832738445) (lf 3227943) (lf 136354877866086)))) (node (node (node (lf 1089541) (lf 4094042157) (lf 663629) (lf 3522869)) (node (lf 918828892453707908) (lf 29140480991253) (lf 61029942616135) (lf 3457381)) (node (lf 1677910025) (lf 69823216607263) (lf 1657385143260479568) (lf 126454038577176)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 141304358887647) (lf 12080472116))) (node (node (lf 13221798021) (lf 3288719399) (lf 22951804950) (lf 3547567)) (node (lf 936845489248239752) (lf 135252682358950) (lf 57731273498665) (lf 3539313)) (node (lf 120409073901723) (lf 17114325167) (lf 1859795) (lf 10469859356)) (node (lf 1026919682631073957) (lf 119311039013061) (lf 3195139) (lf 13423370312))) (node (node (lf 13356032135) (lf 35737416622121) (lf 6241869853) (lf 3162443)) (node (lf 3556974613) (lf 16845856923) (lf 893035) (lf 3342715)) (node (lf 4228112407) (lf 140750441922748) (lf 140754200477912) (lf 139648580960286)) (node (lf 127005338427527) (lf 1925327) (lf 3178773) (lf 15772221512))) (node (node (lf 110512261111943) (lf 106114751733905) (lf 15504023779) (lf 3539287)) (node (lf 1677910035) (lf 139101174472885) (lf 1135037413930401964) (lf 125353990062096)) (node (lf 237593) (lf 6778626117) (lf 141304224768189) (lf 11274838056)) (node (lf 96768366002312) (lf 5436465223) (lf 3375401) (lf 16644923512)))) (node (node (node (lf 2483200005) (lf 11879686309) (lf 663569) (lf 3277117)) (node (lf 113810124972175) (lf 1387137825643986964) (lf 13208337187768711561254) (lf 3457383)) (node (lf 972861642219094152) (lf 106115691405471) (lf 1657385142991847472) (lf 16912678936)) (node (lf 88255274414894044026257412) (lf 927851487757353094) (lf 9445881521099734106302) (lf 139650057355316))) (node (node (lf 2617319431) (lf 7449468967) (lf 16644776136) (lf 3293509)) (node (lf 10109040946669330530323) (lf 1107989973884518550) (lf 66527500755017) (lf 3506547)) (node (lf 86322065875085) (lf 1581121) (lf 17114800375) (lf 139648446742556)) (node (lf 1368103) (lf 936859236700815496) (lf 3293443) (lf 15436636262))) (node (node (lf 40134925950983) (lf 26941055115281) (lf 139103053652125) (lf 3342667)) (node (lf 83417800140907063963435012) (lf 35738221977645) (lf 1941739) (lf 3408255)) (node (lf 122608365592731) (lf 1597507) (lf 17181909208) (lf 548899)) (node (lf 22542605918217) (lf 6241755205) (lf 3522841) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 1466419) (lf 59930162274341) (lf 3375457)) (node (lf 2080563207) (lf 103915996946589) (lf 7449927727) (lf 16912613392)) (node (lf 532505) (lf 125907840344261) (lf 139104127525053) (lf 126455112319016)) (node (lf 483375) (lf 14027448519) (lf 3506473) (lf 17047576702))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925293) (lf 13893165199) (lf 3309867)) (node (lf 110512261177481) (lf 12550840499) (lf 13134568226422339960868) (lf 3514795)) (node (lf 10671562903) (lf 9298023808194401632412) (lf 140203773452495) (lf 92369177608216)) (node (lf 417827) (lf 1630279) (lf 1153060608667254972) (lf 139649252048936))) (node (node (lf 11074084997) (lf 11611185293) (lf 119860928987282) (lf 3244351)) (node (lf 1187857) (lf 99517749035156) (lf 1108016365720846502) (lf 3285391)) (node (lf 10404369013426501156891) (lf 106115691307167) (lf 203417839222834) (lf 98966515908636)) (node (lf 125906229469349) (lf 40136939708425) (lf 141304358969537) (lf 126456722931776))) (node (node (lf 10134560903) (lf 12819226791) (lf 14967087323) (lf 3342663)) (node (lf 12013723795) (lf 4228341811) (lf 7047258153) (lf 3473785)) (node (lf 990878240020267148) (lf 1441187619047702576) (lf 2023655) (lf 13087522846)) (node (lf 11745435815) (lf 12175328519692063703106) (lf 3514795) (lf 2064451))) (node (node (lf 79790579942186610048679940) (lf 4362477585) (lf 139652943790286) (lf 3490133)) (node (lf 99516339658901) (lf 106115557187741) (lf 7315693613) (lf 83572547584016)) (node (lf 4362330141) (lf 1630403) (lf 17114833147) (lf 876579)) (node (lf 10920940892388331913224) (lf 14832738501) (lf 3326245) (lf 139653278580836)))) (node (node (node (lf 1597575) (lf 128655344124076) (lf 5436465225) (lf 3391797)) (node (lf 95118293082253) (lf 12550824083) (lf 1062975421309026468) (lf 3342691)) (node (lf 711652314142883974) (lf 69823350956079) (lf 1144045712696787118) (lf 13087473688)) (node (lf 55528357437477) (lf 56629748359175) (lf 210015244730430) (lf 109963242962996))) (node (node (lf 13221601413) (lf 15906218125) (lf 22817767444) (lf 3375425)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 7047274597) (lf 3457393)) (node (lf 102814874558611) (lf 17114325179) (lf 2023603) (lf 109961632350236)) (node (lf 125905692565637) (lf 12101532530700077006856) (lf 141304291852480) (lf 16913006656))) (node (node (lf 11208351879) (lf 16040583343) (lf 9224371956933029675162) (lf 3457353)) (node (lf 1220629) (lf 16845873339) (lf 8121032745) (lf 3219847)) (node (lf 990895282651824268) (lf 141300197728433) (lf 3080313) (lf 15771877406)) (node (lf 127004935774343) (lf 1925325) (lf 3293449) (lf 125357748158536))) (node (node (lf 110510650499207) (lf 106114751766697) (lf 1859683) (lf 3424599)) (node (lf 810731505810817156) (lf 139100906021021) (lf 130307497500845) (lf 105562780467216)) (node (lf 4362330129) (lf 5167980613) (lf 17114816699) (lf 17046683683)) (node (lf 792726454291169416) (lf 15906480269) (lf 3260711) (lf 16913317990)))) (node (node (node (lf 1409359877) (lf 7315267629) (lf 663625) (lf 3178813)) (node (lf 87420906365063) (lf 33538661720085) (lf 61029808136231) (lf 3359079)) (node (lf 1261021641035644936) (lf 11732417495893935505438) (lf 1657385143260479536) (lf 10201423896)) (node (lf 55528894341157) (lf 127007486189767) (lf 141304358887615) (lf 15772057652))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 2801686) (lf 3178821)) (node (lf 1204243) (lf 135252682358934) (lf 8121032807) (lf 3359091)) (node (lf 981886983818403986) (lf 17114325151) (lf 1859763) (lf 15771861020)) (node (lf 1026915284316102788) (lf 119310502109321) (lf 3227907) (lf 15301640259))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 761933) (lf 3195211)) (node (lf 1946329093) (lf 9224227824150620029082) (lf 909419) (lf 3416479)) (node (lf 34636696870935) (lf 1153027620231151792) (lf 17181909238) (lf 11274616867)) (node (lf 15503515783) (lf 1925339) (lf 3211543) (lf 136352864600136))) (node (node (lf 84122371432581) (lf 864788446912544936) (lf 1053968771944571074) (lf 3359067)) (node (lf 2080579607) (lf 106115557073053) (lf 1957999) (lf 126453501706256)) (node (lf 237585) (lf 5167947781) (lf 139105067180253) (lf 13087604776)) (node (lf 96768365985928) (lf 7449731143) (lf 3408169) (lf 2064491)))) (node (node (node (lf 4630683653) (lf 12685025453) (lf 114912858284177) (lf 3309885)) (node (lf 96217938911367) (lf 1387141674136010772) (lf 13208364209916567142438) (lf 3506535)) (node (lf 118757524684948) (lf 140200686117051) (lf 1657384043480219696) (lf 139648178307096)) (node (lf 99517413531813) (lf 1035937878814244998) (lf 9445881521099733975230) (lf 12885450816))) (node (node (lf 4764803079) (lf 7449600047) (lf 14564262040) (lf 3342661)) (node (lf 10134659219) (lf 4228358203) (lf 66527500754985) (lf 3252619)) (node (lf 103914386186389) (lf 35738356260913) (lf 16712130791) (lf 10603487262)) (node (lf 56628003282983) (lf 972888033719779464) (lf 3326211) (lf 1925187))) (node (node (lf 22541666164741) (lf 3288703017) (lf 138553297944780) (lf 3359055)) (node (lf 86321931657363) (lf 35738221977629) (lf 1958123) (lf 3441023)) (node (lf 855771350710796430) (lf 565315) (lf 2056315) (lf 1597475)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 3162395) (lf 15301697636))) (node (node (lf 110511187370117) (lf 3959857203) (lf 13134568226422340206660) (lf 3408225)) (node (lf 10256524826167014998022) (lf 139100905971885) (lf 8523735119) (lf 139647641436176)) (node (lf 532497) (lf 125907571875973) (lf 1153060609606910172) (lf 11275165736)) (node (lf 876603) (lf 14966989007) (lf 3522857) (lf 16913465464))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca2b2c4db0ac9 0xe4421948058716 0xacc29782ba900f 0x6ac17e82aa8567) (w 0xa1415b41ab81d6 0x3ac0d282aa8577 0x89411381449013 0xc7c194820e9017)) (q (w 0x1a4e36b8692863f 0xbcc152480d8d56 0x204636d866a901f 0x7b41a848138c92) (w 0x205e12880a4902b 0x5241f6844707b1 0x14dc2534819828a 0xb3409c481b8a5e))) (q (q (w 0x15fa166c147029e 0x3a4009481d8ace 0x1b6c36c481f81c2 0xa3414581369043) (w 0x17be35385ee826f 0x1e6c3ce85a31039 0xc9c107481d8f32 0x16942c1431d863a)) (q (w 0x1b6c33043278ace 0x10cc412c66b1047 0x169c2d187ae904f 0x200c2d487b09053) (w 0x159c2c1482b9052 0x20be17a8326905b 0x10c2418c6db0cf9 0x1adc2934833904a)))) (q (q (q (w 0x12dc28e46b78b96 0x20042d287ac906b 0x19c241bc82b0ffe 0xaca41cc69d0d62) (w 0xcdc15b483b866e 0x1b5c331483d8a8a 0x19aa420c67f107f 0x210e21988319062)) (q (w 0x1ec2342c6870d09 0x159c2c04845907a 0x69c3f0820e908f 0x175c07f4849833e) (w 0x21360cf820e9097 0x1cba427c52f0549 0x46a428c7390876 0x9bc107485381ce))) (q (q (w 0x1e3c21d879890ab 0x216627c859090af 0x148c13f858b0631 0x216e36d86a88633) (w 0x15042ad485d8d2e 0x181c33d865a90bf 0xa92430c201078e 0xfe421948638512)) (q (w 0x21960cf82aa87f3 0x1b0a433c2f50b05 0x153c434c60f0dae 0x21b62a282b690d7) (w 0xc8c437c1cb0565 0x21ce14682b690e3 0x160a43ac5250905 0x15ac10748778602))))) (q (q (q (q (w 0xefc1f183c090f3 0x176e2e085da90f7 0x183a43ec21d041d 0x1f14009487f8dae) (w 0x199c34386128f8b 0x10c4441c29d1103 0x1a543588664910b 0x22262418431110f)) (q (w 0x12aa445c4c30e25 0x22360e684ab8a8e 0xaca447c3010549 0xcbc1074891838e) (w 0x199e34386669127 0x225629e85a30aad 0x1b0a44bc4e50b0d 0x153c2188899907e))) (q (q (w 0x227636d86969137 0xae244fc5610b1d 0xf62296c52d0a72 0x181c100453988b6) (w 0x216e42d86d88c0f 0x113a450c1cf03e9 0x7da227c4250262 0x10da451c26f033e)) (q (w 0x4a452c5cb0cd6 0xa1444747478e8e 0x4240818012911f 0xd6a454c7cd114f) (w 0x21408e48ab85f6 0x91c1208350915b 0x39406f8012915f 0x183c36b85f69163)))) (q (q (q (w 0x98c263829903c2 0x33c090460f8326 0x22ce07281248243 0x119a45ac3e909e9) (w 0x57c20188b78896 0x5cc38148b982ca 0x171c33984329177 0x22f6362866e8b8f)) (q (w 0x193245fc4330dbe 0x1a06340864d8d8a 0x16da2cdc5670b35 0x1c30188c18d7e) (w 0x123411484f49187 0x8a40fb48c58912 0x83a27ac4f50446 0x19ac21948c785fe))) (q (q (w 0x7842fa88c98b96 0x1b142fc48cb8326 0x62c28f81e10d5a 0x17e6244848d09ca) (w 0xa94176c2ed118d 0x1c4608658918f 0x213415348c1878e 0x233635f8658909b)) (q (w 0x192a467c285054d 0x156a468c6630dae 0xe84469c53f087e 0x235e03c81f691ab) (w 0x83a46cc4eb0911 0x14e246dc2ef0606 0xcc1f8453988ba 0xf64107801309e2)))))) (q (q (q (q (q (w 0x52c096812b0182 0x237629c88db029e 0xf640098569089d 0x14e446e8091011a) (w 0x14e60c98482889f 0x22d22dfc5c10b7d 0x122c0fb848d0446 0x198c21545c1834e)) (q (w 0x89410748b58b86 0xaec15382a5065a 0x38c00948dd850a 0x2386145853a91bf) (w 0x1222471c68508d9 0x239e21588e586da 0x19ca474c5a90e39 0x74c22746738d0e))) (q (q (w 0x5cc37387010e06 0x11b4206841d02f2 0x113e38c805506ce 0x223a431c0e310c5) (w 0x157c2c748eb81c6 0x30c15b853b0612 0x522476c28d017e 0x163c2af853b0196)) (q (w 0xadc085870291df 0x23b447783090622 0x131c46548ed851a 0x1b7c47648cb8e26) (w 0x1c7c219866f0b8a 0x23b638c88db0b46 0xcc018848d1195 0x23be0c981e09197)))) (q (q (q (w 0x113429d48f1898e 0xb42b883d9029a 0x536246848909d6 0x534479c28b041d) (w 0x23c4389848909da 0x236c1c383671196 0x3ac447414d8e32 0x23d40a6870891eb)) (q (w 0x23b4009855b0762 0x7340e9870704c6 0x113c22884590e02 0x19ac2e585f50cfa) (w 0x23a4385871d0866 0x128c02a81bd06ce 0x14fc46a8711072e 0x74c46d414d870e))) (q (q (w 0x33c0bc87011032 0x19ac2e58661085e 0x168c233844b0866 0x534201871906ce) (w 0x112e1c388e90e16 0x1c72227c2bb0e11 0xec401b444b8896 0x232c04982290766)) (q (w 0x83c2ad82630b0a 0x1c1c46d844f0026 0xab4157828d0516 0x15a429d81cd03a6) (w 0x1c2c1ce84670892 0x1c0438e85a90b46 0x100c225845108b2 0x14fc1c38367029a))))) (q (q (q (q (w 0x1c642518055037a 0x116406c842e829b 0x112e29f85568893 0xdc43d1414d829a) (w 0x23c057444f8f4a 0x232e2b7820e9033 0x17f4328c6870ca1 0x105c0f283ad0d0f)) (q (w 0x1772474c26309a2 0xbdc18e45dd8b92 0x10aa476c35b06b2 0x34c39348f786e2) (w 0x16e42db800691f3 0x16e6413842e8b6f 0x58a331c663085d 0xdc43c848fb8256))) (q (q (w 0x23cc15b48fd8f1e 0xa1415148ff83a6 0x240e169853a9203 0x83a2ffc5c90bfd) (w 0x13441d649058392 0x24260328907882e 0x1852485c12b0295 0x230c10046158b92)) (q (w 0x24360d689009187 0x802487c4170751 0x19641e346038c06 0x2446172820e8cb3) (w 0xbae17e82eb041d 0x2132489c7ab0e52 0x21362718533059e 0xea2357c6b10d5d)))) (q (q (q (w 0x1f9a48ac371098a 0x23c248bc7e50b46 0x172435a491984c6 0xa922e4c6330a3e) (w 0x894152491b8062 0x247e06a829c923b 0x23e2490c6b10c9d 0x234421848f981aa)) (q (w 0x248e046814e91a3 0x122a492c4230169 0xdb4218492789da 0x5f40ba87289253) (w 0x24b6291858e9257 0x16c62d985b1000d 0x198a2d9c32306a1 0x11642dc45c38b86))) (q (q (w 0x24be22c842e8cc7 0x34c15282eb0e75 0x237a498c7f9019e 0xbac48082a50062) (w 0xe1c2dc48df850a 0x74c46f873b08b2 0x24c41b380550ff2 0x24c60a681d3050a)) (q (w 0x242a2fdc6b10bf5 0x24414f820f05b2 0x1224462818b0452 0xb641a84933891a) (w 0x64c478829f04a6 0x1bf419189330fca 0x1fe40b6817b0ea6 0x74c2fa860d0f0a))))))) (q (q (q (q (q (q (w 0x19ac39d85cb039a 0x16e4219845108b2 0x5f406a81bd0f5e 0x1e6c2ad843f0762) (w 0x128c29f83871262 0xc942ce43b1829a 0x24ce30a891e9263 0x247a465c4e31195)) (q (w 0x237a49ac183030e 0xdb421548df83a6 0x64c24687a4926f 0x5b418b49398316) (w 0xf1c32b86cf0c4a 0x162c2c784ff0a02 0x24e448f852304fe 0x1e2406a843106da))) (q (q (w 0x115c229872911be 0x128c02a836708b2 0x18343d587a90f3e 0x1b7c33585cb0cc2) (w 0xe1c219866f0b8a 0x16e22e2c1cd0ee6 0x1ca446f878901aa 0x20ac3d585c502ea)) (q (w 0x53402a838706ce 0xb5a1d8c3b10b52 0x5f41d845c58516 0x159c2ce414d829a) (w 0x172e224873c8763 0x155a337c5230b15 0x23820a6c53f029a 0x231a46fc20f0ae2)))) (q (q (q (w 0xcdc2d048c7850a 0x177e36685de9273 0x1dca066c1290199 0xdb42fc493b839a) (w 0x98c26887910752 0x7343248771122a 0x10cc20b866b0db6 0x215c3cd85a90f12)) (q (w 0x128c1c38549037a 0x17e60a6853f0ab6 0xaec29d8103084d 0x89410782cb059e) (w 0xa140e988cf054a 0xf541e985f9103e 0x14fc2ad843b073a 0x534251805506ce))) (q (q (w 0x241a2fcc53f0aae 0x198a40fc4331026 0x52439d866381b2 0x15ac16782d508be) (w 0x1dcc40f87a285ab 0x192448a481f8b52 0x1ac43388432927b 0x24fe1d4864f8c9e)) (q (w 0x24fa4a0c3710996 0xdb4462493f89a2 0xe1c4a087e5127e 0x24fe0e687850946) (w 0x24fa4a1c0770159 0xe741e487d9082e 0x237a49fc05506ce 0x2c2458927084e))))) (q (q (q (q (w 0xe061c08383006a 0xa2c00584270a75 0x15c4276820f0366 0x1cc246fc489091a) (w 0x105c4a049458cc6 0x198c2a4872510a2 0x83c0498851928a 0x46c157853b05aa)) (q (w 0x4e216ac0230056 0xa2c15682af1172 0x5140a785730a76 0x1541b388db1162) (w 0x2c21382d510a2 0x237c2d1855b080e 0xe1c49f83c90702 0x53402a839d07a6))) (q (q (w 0x17e414881cd03a6 0xab629f83670946 0x4be094812f0675 0xabe47481730e81) (w 0xabc16ac1730e91 0x58408d8059103e 0xadc42888b1025e 0xab44538013051a)) (q (w 0x16a42d1838111be 0xf240e98291127e 0x156c203840307a6 0x128c02a8367073a) (w 0x6f41c385f9039a 0x14fc2ab814d0a7e 0xab60b98752825f 0x534157c43b0ab5)))) (q (q (q (w 0xf541ce414d8a7e 0x1541b3814d025e 0x53636d85f4825f 0x11b21c0c43b0ab9) (w 0x2344a144a39062 0x29612480a48abb 0x92621d80890249 0xc1a2b9c2f11221)) (q (w 0x32421345f5844a 0x207e36d86908bf3 0xada418c3110b1d 0x14942404851820e) (w 0xe5c21f48a7853a 0x1f042fc853a9163 0x17e627183d709c2 0x16041aa84ed063d))) (q (q (w 0xa8a46fc56705ea 0x88c2c08533043a 0x244604d80b291d3 0x1b6249fc4f90b15) (w 0x216c28e4941903e 0x251636286de9287 0x90c19d820504ed 0x80c102833a928f)) (q (w 0x14fc23a84a89293 0xc6c190820e9297 0x2c004810e929b 0x2546284820e929f) (w 0xa1448dc91b1201 0x25561b8843092a7 0x10ba4abc14d0cd5 0x15ca4acc437104a)))))) (q (q (q (q (q (w 0x83a2b9c2f50ff2 0x123a173c2e705ee 0x113c218495b86da 0x2116422874492bb) (w 0x10e24afc2ed0f5d 0x258e24f89619072 0x211607980f71089 0x81414381b70545)) (q (w 0x14c02a82b892cb 0x259e202850e80ab 0x140e281850510c1 0xeaa42ec85d0931) (w 0x11d425349699026 0x25b6354851c92d7 0xe2c21788250871 0x20364068516904b))) (q (q (w 0xd641ad832105cd 0x221e443847e92df 0x1b6234dc9450d35 0x1ac434e46d99046) (w 0xe8447e84308d3b 0x5360a686969047 0x12b234bc07f1165 0x25160de84f7070e)) (q (w 0x47a34ac6b10d29 0x156a358c123004a 0xb2c2fa49718a7e 0xaaa2fac2a7054a) (w 0x9041ac497381ce 0x160c29982a492eb 0x10ac2188451019e 0x25e60e982b492ef)))) (q (q (q (w 0x10dc4bdc8110d81 0xc6c107497d8a96 0x260609582d692ff 0x260e2a283250569) (w 0x10ba4c2c4f70949 0x261e2a588999132 0x19aa4c4c5810ff1 0xdc421c8483103e)) (q (w 0x21f2335c4710716 0x12c254481f8486 0xaac143881e90fb 0xa8a4c5c35b054a) (w 0x150c254498d8a6e 0x264629b82a6931f 0x1a4c9c24506b1 0x3cc4be45bf8b7e))) (q (q (w 0x265e165833a932b 0xa9a449c3351125 0x92c15a49998362 0x159c19a859d1337) (w 0x91c15c499d8a8a 0x83c4cfc2850576 0x126a4d0c5290ad6 0x151c15d49a388e2)) (q (w 0xaec4cf8996934b 0x247648e82a6932f 0xaca4d3c8d10755 0x16444d4c1bd0612) (w 0x18ce31a86329357 0xaca4d6c3090569 0x224c15d49af8482 0x26ce016814e9363))))) (q (q (q (q (w 0xe2c4dac4710939 0x13942af8584936f 0x26ee10e82769373 0xa944cf88dd132d) (w 0x15144d848dd850a 0xc942a282ba932f 0x13e41c589629363 0xa144ce82ec92c7)) (q (w 0x12402780aa937b 0x2706061853a937f 0xad24afc7ab12bd 0x1a6c2c849c380a2) (w 0xbe4174820e8d37 0x26161c38984938b 0x271e4e282450761 0x26be19089af06b1))) (q (q (w 0xaca4e4c8130759 0x233431c49cb8646 0x20f231cc37b078e 0x167a466c285020e) (w 0xcc6465820f0662 0x262c29984dd0b01 0x262e17a8355054a 0x27363ec83710fc9)) (q (w 0x273e0168227036d 0x29240bc40b102d 0x137c28640a5809e 0x11de1b584768a1b) (w 0x109a1cec3670739 0xd941c2442786d2 0xe0e1b28382870b 0x143a1cfc367073d)))) (q (q (q (w 0x1374279450f89be 0x27462a082ba89e7 0x259a4e9c5410aad 0x39c407496789be) (w 0x13a626a84e8901f 0x7120e1c1850385 0x61c14141c5830a 0xdee1af837a8507)) (q (w 0x11ca1cac3610729 0x60c0cd447389b2 0x6760c1819c8337 0x2282438c10d10e1) (w 0x150442848a180ea 0x26de25989b690a3 0x23fa474c2ff11d1 0x137427a48ff8a8e))) (q (q (w 0x271e1a789c689eb 0x140a4b1c4b912c5 0x16f4003450389ae 0x16d62da80068b7b) (w 0x2f2003c5bb000d 0x180410040bd8ba6 0x80630282008b77 0xa0a2e9c6090505)) (q (w 0x19541e342838c16 0x181632b83c68c03 0xf1a304c65b078d 0x197c1fd43c78cba) (w 0x182e33b844487f7 0x11ca222c6790889 0x1a3423946558d1e 0x11ce34584728caf)))))))) (q (q (q (q (q (q (q (w 0x149a32dc6b90a4d 0x1af4293465d8d76 0x197e36885648a4f 0x159233bc6d50ac9) (w 0x1b6c1fd45658da6 0x182e36d860a87f7 0x196a222c6d70889 0x1b1432e465b8dae)) (q (w 0x2f631a80bc8cbb 0x17a2311c6cd0c45 0x1b342dd45e98d9a 0x180636686008b77) (w 0x1862239c6cd08e5 0x1b3c2da46198d9e 0x181636786048b6b 0x190a2f6c6bf0bd9))) (q (q (w 0x1a9c31d46358d7e 0x1e35380068c77 0x173a100c6a70401 0x19ec31e45cf8cf6) (w 0x190e33d86448c7b 0x18222dec67b0b79 0x18b431546098cf6 0x179e31685e68c57)) (q (w 0x17422f9c62d0be5 0x18b431045d18c5a 0x178631685e08c43 0x4a316c7c10025) (w 0xda400943d187a2 0xd961b2801286d3 0x4a322c75f0025 0xd9c009435d86ba)))) (q (q (q (w 0xdae1b5801286cf 0x4a1e5c3cb0025 0x1ee400946798eee 0x1a2e3da80128cf7) (w 0x4a346c7a10025 0x1f34009468f8f92 0x1ae63de80128d4f 0x4a35dc70f0025)) (q (w 0x1bc400946bd8f1a 0x4e39680128d7f 0xf62008c01107b1 0x3c1ec400d801a) (w 0xf660c48654801f 0x11ca32ac1890cad 0x23fc15944738312 0x1b161a489c68caf))) (q (q (w 0x19aa366c5a511bd 0x64c453466b8966 0x424081868c8d9f 0x64c43a82988da3) (w 0x1b5616f873a8da7 0x1b5e140827f1185 0x1b6e14f829b0322 0x1b4e43f86930da5)) (q (w 0x3400780110f89 0x40c1b246f18fea 0x40c3e2470f8212 0x151c254472d8212) (w 0x26ac4d1475f839a 0x8b42c1477789f2 0x90c13d478d89e6 0x7cc10e81ba84f7))))) (q (q (q (q (w 0xa923d0c1cf1142 0x14cc2b7891d060e 0x1534434829a860f 0x69c14482a68adf) (w 0x1ee6449886c8f6b 0x135410b83df10c1 0x1e4a3dec4810906 0x1e4a3e0c78f0716)) (q (w 0xdc43ed47c989f2 0x69415347cd8fce 0x1e42453c28510eb 0x130c3f348df8986) (w 0x130c26687ce91ff 0x271e26187e49357 0x14b629681cb06d1 0x19e23c6c78d0afd))) (q (q (w 0x129a4eac1090206 0xca41ac49d7839a 0x25fa362c9c50d8a 0xd6c1aa826d04e6) (w 0x2766190835892ff 0xa8a362c6c506a9 0x25964b282870062 0xd544748243041e)) (q (w 0x53a474c98b06b6 0xeba4edc2ab139e 0x20fc21849dd882e 0x160c111887893bf) (w 0x70446148798b0e 0x159c2cf48c3837e 0x23a617a88e893c3 0xa924f1c1bd03c1)))) (q (q (q (w 0x83a4b2c28712ca 0xf1a4f2c27304da 0x16124f3c413082a 0x24415484f30a66) (w 0x27a60a789cf011e 0x27ae26a84d70a2d 0x27b60c2818303c1 0x27be3fa89e50df5)) (q (w 0x1a8e30486a309d1 0x10c24f8c323056d 0x131c3f149f3819e 0x114c21549f5899e) (w 0x225e228889693ef 0x27e619183250ea9 0x160a4fdc4f70a39 0x4434649fd8ad6))) (q (q (w 0x162a4ffc00d001e 0x2d24dcc5151372 0x115c4304a01811a 0x163c23684ff0ac6) (w 0x2d2501c89f0b22 0x1452502c08d00f6 0x158c18b4a0789ca 0x13e424c4a098c56)) (q (w 0x107c05a4a0b88e2 0x2836046807b001a 0x283e04b808f0155 0x1d8a189c3130b1d) (w 0x28460c181890902 0x52a509c4f90a29 0x8e42c64a158272 0xd7c215458d846e)))))) (q (q (q (q (q (w 0x8dc11c8590942f 0x8e62d28846846f 0xa92243c01f090d 0xcdc4f04a19850a) (w 0x28762ed83c69437 0xbb250fc4d90901 0x78a510c4df0496 0x1272511c1850306)) (q (w 0x1a543634a258086 0x289e23885510902 0x28a617a82f30e75 0x2892515c2f51431) (w 0x6542434a258082 0x28b617a8900890f 0x28be51689b11005 0x28c626d84d70b15))) (q (q (w 0x28ce18585630b1d 0x287a23fc3e108fd 0xd41b24a1f89aa 0x28de184858e946b) (w 0x1b1a4ffc7ab13fd 0x25941074a398d3a 0x95412d86069477 0x1a0634083ae947b)) (q (w 0x28ea51fc1bd03c5 0x116c3784a3b85da 0x15ac2c24a4188ba 0xc040db89009487) (w 0x254c0db4a4591ea 0x11440a54a479202 0x292e0078a349493 0x211a526c4f70b21)))) (q (q (q (w 0x5640564a4f8b46 0x1a06340846c94a3 0x21ee43d8385077d 0xee223bc4e108ed) (w 0x291a1e0c3c10052 0xccc4bc4a53937a 0x1604114890092f3 0x168c2b389bd14a6)) (q (w 0x2956200850e94a7 0x2d404b808d0d19 0xea43d94a578166 0x2c252cc36106be) (w 0x8c0584a5b8282 0x71c15a4a5d8166 0x20fc361854e94bf 0x129409784a694c3))) (q (q (w 0xe72531c53d025f 0x109a532c0530806 0x176407f4a678192 0x39c1524a69800e) (w 0xfb40a1809494d7 0x2b405982210056 0x37c03986788287 0x1a5c4ea811f0246)) (q (w 0x27562a283b087db 0x261a536c33b056d 0x1b12537c58508a2 0x1642362c3250a8a) (w 0x1abc28e4a718dc6 0x29d6073872494e7 0x21f253bc2f30e49 0x130c3bd487d8092))))) (q (q (q (q (w 0x1b162d286c494f3 0x112253dc5a50761 0x11644ac4a7d907e 0x16a42ac4a7f81e6) (w 0xa2614486788ab3 0x2162540c0f3086d 0x11c0924a838622 0x26442464a85823e)) (q (w 0x2a1e20683bc9323 0x2a262d8863706f5 0x2182545ca2b0f09 0x163c1fb85010ac6) (w 0x204441084330b22 0x2a3e17b8350951b 0x2a4604d840d0165 0x13e4549c67314e1))) (q (q (w 0xccc4284a95900a 0x39403b811a952f 0x2a6e23a84889533 0x19e24cdc24f1335) (w 0x75c4a54a9d81c6 0x15044e189d0953f 0x22744db49c3850a 0x2a8e02881d89543)) (q (w 0xad405f80510cf1 0x11d40974aa5856e 0x3e42df4aa78a7e 0x2aa61e3843701ea) (w 0x13fc1c483f907f5 0x20e424c43f99022 0x145221ac43507f7 0x13e449f849990b6)))) (q (q (q (w 0x2aae29e89e09073 0x12cc556c3711111 0x27941a84aaf88e2 0x2ace2d3859e9563) (w 0x2ad6480831b103d 0x10c255bc6490759 0xbf44864887910e 0x10b61b8842c921b)) (q (w 0x2ae623884af0901 0x153a54ec0eb1539 0x35444d497b92f6 0x1f44594abb86be) (w 0x2af606a84309167 0x1edc55fc4f7154d 0x1b8c3dd89150b22 0x10ca560ca951242))) (q (q (w 0x16a44334ac386c2 0x2b16440829a90cf 0x1292563c6c10a9d 0x2b262a18507072e) (w 0x153c464c8c90d81 0xaaa566c3611597 0xbec2c34acf834e 0x159c17d858295a3)) (q (w 0x27141934ad38b4a 0x159c17c858095ab 0x20c08d4ad789da 0x2aae2d18aaa95b3) (w 0x2b6e1af8361121d 0x7d255ec35f1579 0x2b343e14add80e2 0x2b8618e835095bf))))))) (q (q (q (q (q (q (w 0x263a571c40d08d9 0x263e1cc8475039e 0x10c2572c4750919 0x8744934ac5958a) (w 0x2ba6131851c95cf 0x19c433984171581 0xd8421d84330f66 0x12e44098a589583)) (q (w 0x29663d98417100a 0x10e2575c18b0921 0x7340f94aed92f6 0x424039812295df) (w 0x2b3442f87c295e3 0x2bd6184834695e7 0x2bb2464c8c90aa1 0x123257bc0f306c2))) (q (q (w 0x1dd457cc4750352 0x2b6c52c84d10f76 0x2bdc3e1843b0f66 0xd8421c86711242) (w 0x40c1ae8af301e6 0x224c32b435d8212 0x8a42464af78f7e 0x11d41ae8a9b15ee)) (q (w 0x195c1848ac095ef 0x1efc54d848d0452 0x1f2c23a835d15e6 0x29621aecadf15ee) (w 0x1eec56687c30876 0x2b6a1aecaf306ba 0x1edc1b084c50c9e 0x296621d885e8c9f)))) (q (q (q (w 0xd74327c64f0f66 0x1f0c26188c89583 0xd743db83611582 0x1ede51c854a86bb) (w 0x2b6a464c1cd0571 0x1ecc56186711242 0x2bbc3ba4a3994b2 0x2b06014803509a2)) (q (w 0xacc145824f041d 0x1efc0e681a30572 0x2b0c26887749587 0x1c3c1c183e90916) (w 0x193c55384751582 0x10ec3d984b90f76 0xd742a08a3910be 0x10141ce435d95be))) (q (q (w 0x48a327c4a9094e 0xb241a3470f8112 0x1eee2f681c48f67 0x122a51cc2270365) (w 0x6f42504ac18366 0xd7455d870c9587 0x24e62a289389577 0x2b362a283370579)) (q (w 0x1caa56dc1a7119d 0x2040f94adf85e6 0xf041f4838495e7 0x91428743c18772) (w 0x69c14382a295ef 0x2156134885495f7 0xaba57ec5470569 0x151c4704aff8a7e))))) (q (q (q (q (w 0x2c0601a81b291c3 0x1d7a581c3010e51 0x5f445d4b0588ea 0x83c46d8a42960f) (w 0x34406d85be9487 0x3c00886ba9613 0x2752585c719001a 0xb2c10749d59126)) (q (w 0x13408380a2961b 0x7ba026c0a50566 0xa6a051c031004a 0x25ec21b40a58dae) (w 0x47c042843c8daf 0x84534497b8236 0x10a414d829f0502 0x944205850c94d3))) (q (q (w 0x2c461fa8394961f 0x2c4e3b785a30ed9 0x159258ac673086d 0x149a58bc4530c12) (w 0x149e0c48187162a 0x237258ac5a90ed9 0x287258cc5410ed2 0x115c22980ff09fe)) (q (w 0x19f436f846d0b16 0x61c35b865d0a4e 0x1d740c480050006 0x1d5a32ec1730ece) (w 0xe9c1d28b051446 0xe1c47b842b0ec6 0xc445268aa6874b 0x175c24280ff0ec6)))) (q (q (q (w 0x10a42c2860509ca 0xb641d2845108ae 0x1d9458c87590532 0xfe42198805086e) (w 0x20fc34988111042 0x19fc33e85ff0c2a 0x1400181870d12 0x1d9c3ae81890306)) (q (w 0x15842af8589019e 0xe3ad84170cba 0x13445118687075d 0x1bac02c8ad90eae) (w 0x11b4214817f0236 0x10ec3b084170006 0x2c543b6875b0222 0x33c08f4003819e))) (q (q (w 0x1d6a001cb130006 0x41c39f8b1502e6 0x2b6c3b140038006 0x1625f84b10eae) (w 0xe961c58961136d 0x219c067845112b1 0x1db40be875b1456 0x1d6a242c5270abe)) (q (w 0x274439f832302fa 0x121624280f301ee 0x229a293c2ff0ed9 0x11c0fa465d8146) (w 0x1a260b587048d0f 0x197434386450206 0x1d7607489988cbb 0xa1408481030c8a)))))) (q (q (q (q (q (w 0x59c39147678d12 0x19743b38a4502cf 0x91c121875b0e7e 0x80c190899f0666) (w 0x424344465d8a82 0x2fc322810d0e7e 0xbb44a98285054a 0xd6a3b3c7690cba)) (q (w 0x1d9c3ad85a9156a 0x1d9e3b4865d05da 0x11dc4b0c2d31381 0x72c0e6820f0c8a) (w 0x15041428769033e 0x287624287049383 0x1c8a511c5a906b5 0x874511875b02f2))) (q (q (w 0x1d9c15c89c11476 0xa944a982a30a82 0xa143b4865d05da 0x1d9c0738a1c8ecf) (w 0x1da432e82ed054a 0x39c3444767850a 0x1d6c196873f054a 0xa8c0d6820f0636)) (q (w 0xa143b4865d05da 0x1cfc3ad81670ece 0x6b4107832d0636 0x197417682a30ece) (w 0x1cfa0b3c2850ed2 0x1214382810702e6 0x59c4e885a90eb6 0x87c051416793a6)))) (q (q (q (w 0x12161908a5e8147 0x6240c2838b0939 0x19761848850893b 0x120a0b3c1670ed9) (w 0x6240c1868986e2 0x1d9e48e89968313 0x152c36186930311 0x270607488a68313)) (q (w 0x287608481030c89 0x161434984e51421 0x1db42a584510d86 0x69c3b184b1130e) (w 0x72c03881f30542 0x33c07080e90c8a 0x1d9429481670ed6 0x22408d4a118a8e))) (q (q (w 0x1b0444e849d0ec2 0x28442a38765000a 0x142a581670ed6 0x1d940b3876b1422) (w 0x3a443a40058a8e 0x161428005143a 0x237243ac9c11439 0x67c4cb820f0636)) (q (w 0xaec4cf8769119e 0x1912508c00510ea 0x72c50880e101d2 0xa1400288750572) (w 0x83c23b8902800b 0x21d63b4819f034e 0x284614282cb0545 0x284410785270545))))) (q (q (q (q (w 0x267c3b480c310ea 0xa1415c81cd0576 0x83c10f891a8a4f 0x69401281f71422) (w 0xaec0e585270c8a 0xa143b482b9133e 0x59c36b876a8a4f 0x149e293887581e6)) (q (w 0x1db2508c0f30dad 0xa8c3b4c76905da 0x90c0f84a23850a 0x288c0e382b31477) (w 0x3dc36b487590ea 0x227427c89a28daf 0x1d8c258854f0d82 0x1dbc3b28875034e))) (q (q (w 0x61429385450a8e 0x1912293c1670ed6 0xccc159810b021a 0xa9c0d28769038e) (w 0xa9e2938285054a 0x1dac15386d70e7d 0x16002870502ce 0x1202153c1d312d5)) (q (w 0x133c3ab452789ca 0x1da60b3876b000a 0x33c073892f0e45 0x1dac2a986c3107e) (w 0x16408d876902ce 0x154c36585ff03c6 0x60c0c281670ed6 0x284400287570ed2)))) (q (q (q (w 0x2a023b7c1670ed6 0x45421b48759022 0x1dbc38286c11022 0x154c36585ff03c6) (w 0x1d5c3b48183030a 0x160b3876b000a 0x249a0b3c5c70d3d 0x174403445c7835a)) (q (w 0x1a6e34d849a8ed3 0x2bea3b7c3e90705 0xe8c23642e585ca 0x424038811a92d7) (w 0x1f414686449447 0x734511811b0572 0x5c437546458a8e 0x2874083855d0e7e))) (q (q (w 0xe7420383fd0c8a 0xe7e51183a1073e 0xff625e87b70939 0x24d2203c28b0569) (w 0x1276002875910d6 0x622322c451126d 0x21a414e41898992 0x8bc27944c98a9e)) (q (w 0x1d8a39fc3ef0dd7 0xe7c3dbc765160a 0x46a0c4c3fd0312 0x1d84044839f9502) (w 0x22421e41898312 0x1daa1fec11f0236 0x133c0f141898312 0xe7c0c1818500b2))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c2a786cb0bfe 0x1c14408876b0312 0x1dac2248723093a 0x13220c4c0050eb2) (w 0x143ac8183030e 0x6263b58189019e 0xb841bd863b0c39 0x1dac0c48ac6873f)) (q (w 0x274c0c4c76b14c2 0xee620683b8893b 0x24d414e80030e09 0x143ac8183030e) (w 0x35449483bc830f 0x29640e9870514aa 0x1d943b08aa71296 0x12ec268876300b2))) (q (q (w 0x27b447881df070e 0x20442fd86670866 0x61c30686110c26 0x1d640c1818504c6) (w 0x5f43824005800a 0x12743b685a90eb6 0x20143db41838312 0x1504157876106e2)) (q (w 0x199c2198431070e 0xc30686131022 0x143ab8183030e 0x12742d485a30eb6) (w 0x2442001c76d0312 0xfd4219400584d6 0x6162a382a68307 0xaca0c3c28b1301)))) (q (q (q (w 0xdb454d41899502 0x1276440842e854f 0xe0a090c0590241 0xd7438644c9806a) (w 0x19561b1865486bb 0x11ca1ecc36307b1 0x2af41ae447386c6 0x1c362d28ad68e0b)) (q (w 0x4ba391c4b11369 0x151c4bc412f8a7e 0x1d6629e8ab28eaf 0xc1a3adc4af1415) (w 0x12c451343078ace 0x1d8e00487a08ec3 0x1d8a351c4d50d45 0x10441fc476380ea))) (q (q (w 0x1d960cf8a2c87f3 0x1dae2298457078d 0x292a29cc4710a71 0x1cfc0a7476d8022) (w 0x66414e473f8b0e 0x1ede0018a888f43 0xb642178881053d 0x21a62bf858108a2)) (q (w 0x23dc2188b090ed5 0x151450d486b8006 0x16f428086069103 0x148c140827f0b16) (w 0xc273847d053a 0x24d62d28ad09223 0x1c7440188cd0ea5 0x72c0f949378f36))))) (q (q (q (q (w 0xe44460497980e2 0xc21b843301ea 0x26061c584389183 0x3724dac4f90a2d) (w 0x37600185b10baa 0x6722eac3890865 0x142425542138426 0x282e28485a093db)) (q (w 0x150c25684df12a1 0x3400886be92a3 0x166a35fc6f9001e 0x8f428e459b8b46) (w 0x1a4c3674a1b846a 0x1b2c3618a1d8c2a 0x1a8a513c0d50aa2 0x85e28a851d042e))) (q (q (w 0x524126822b1619 0x9360b18161028e 0x21824a1c9430b21 0x120c24083df09ce) (w 0x15842c54a458006 0x293607b84369497 0x140a544c6470729 0xc50145038006)) (q (w 0x1b6e00186da9407 0x1ef2461c0031185 0xc2d847bd8006 0x1e00180068b63) (w 0x16fa2dac0030b69 0xc2db45bf8006 0x16f600185bc8b6f 0x180a303c0030c0d)))) (q (q (q (w 0xc2dd46038006 0x80600182008b77 0x28f2430c00310c1 0xc5464a3d8006) (w 0x2aa60018aa8951b 0x292534c00314d1 0xc58440a58006 0x2ace06f87c48007)) (q (w 0x2ad603881cb03e9 0xae255ec0fd086d 0x11d44eb4ac79036 0x2b5e00183c695a3) (w 0x14a429981c70571 0x83a584c5851486 0x14cc2b582b9038e 0x12bc34d4b0d8a52))) (q (q (w 0x173234dc47109f2 0x17b40e145b18b62 0x105c4a145cd8c06 0x2c5620b851c9627) (w 0x20fc32d8b17085d 0x1adc2c8865e962f 0x1c4091465f9042 0x2c66459872d0f8a)) (q (w 0xf1a556c4711559 0x10c1fa8b1b8b7e 0x11b400f83750172 0x10bc2158433086e) (w 0x1b8c41f88bd0d0a 0x2c2a58ec6dd0dbe 0xea258fc45d08b6 0x2c2a207c40f0712)))))) (q (q (q (q (q (w 0x29ec4f084470812 0x8e441783eb0b4a 0x8e6192854505ea 0x2c8622885850e39) (w 0x16042c3856908c1 0x2c960c9829c9647 0x22840fa80810d75 0x7d401381f0964f)) (q (w 0x2cae299857e9653 0x2cb6117822d029d 0xf62597c9050955 0x2cc61c5838d0006) (w 0x372425c5b51095 0x71c47940dd8172 0x150415982b711e7 0xacc47987b89667))) (q (q (w 0x23ce1b78b1a8f73 0x2622464c5471191 0xd241a684dd09c6 0x2cd60e684ac8693) (w 0x2cde26e84e30b01 0xf3c24484c90915 0x2b42264c4e109ba 0x12c1ce4b398a8e)) (q (w 0x2cee24887e08097 0x79a4ebc54713ad 0x39c38c4b3d8326 0x196431a8394967f) (w 0x2d0e297891a9683 0x2d1609180bf0249 0x2d1e08181090c59 0x45a5a4c0d5130d)))) (q (q (q (w 0x6f415a4b4b81aa 0x7840c5848a969b 0x12ec27084dd169f 0x226c3fa4b518f02) (w 0xa140678b4d0a82 0xdb42458b011432 0x2d3627084dd040e 0x6225a9c5a50ff1)) (q (w 0x2d342444b559022 0x1fe25a6c4e109ba 0x177408b4b578b52 0x94c5a68b5096b3) (w 0x2d361a787e10692 0x1b1c2a98b570fe9 0x1e0425d8b4d0bf6 0xbec230857e969b))) (q (q (w 0xf3c27187f9166e 0x2d365a684dd07ae 0x1182471c8e30d65 0x13742bf83d7079e) (w 0x16725a8c2fb09c6 0x138c26f83490a8a 0x16a459b4b5396a6 0xad455182b6966f)) (q (w 0x2d7651687f896b7 0x2d740db85731685 0xaec55182b49687 0x82c1038b43050a) (w 0x2d3423c84930692 0x7840de81889547 0x1b2c36085ff1022 0x12d41a482530aa2))))) (q (q (q (q (w 0x1e5c3c08b4d0326 0xbec23041899546 0x2d5c3fc8b371656 0x6243fa854116b6) (w 0x13741eb83cf0416 0xa6a0c4c4930692 0x107441a43498cde 0x94c2a686c70d5e)) (q (w 0xf5c1ea82750d7e 0x62425b84f9079e 0x2cda0c4cb530ffa 0x6243fa85a916a2) (w 0xe2c1d441898ff2 0x138426f812e8a9b 0x1afe0c487eb0cdf 0x129441ac3871595))) (q (q (w 0x138435f87f50a8e 0x6260c487eb09be 0x29ba35fc5bf1511 0x1222537c4dd09c6) (w 0x81c544c48b1602 0x122a551c4e109ba 0x39408d4b2b83d2 0x18b45a38872966f)) (q (w 0x2d0e2a18a7a90e7 0x2d1e22885850ff1 0x138c3fc84610b09 0x118626e83d7079e) (w 0x13741b683711675 0x19bc41a87f49677 0x20d62a384a48cdf 0x19be33784e109be)))) (q (q (q (w 0x2d3639b83010ff1 0x82c3f088490915 0x83627084dd041a 0x212627084df13ad) (w 0x2b24ebcb3f0e6d 0x151c59a4095812a 0x262259ac4e109be 0x62426e84e30b5e)) (q (w 0x1faa4c4c5890a92 0x2cfe410866f10b2 0x94c1a382d91311 0x1b2c31981890f56) (w 0x2d4608382b29313 0x26264c4830916a9 0x1b044c485450ff9 0x19142c249898a9e))) (q (q (w 0x138c16c87f90912 0xad2322c4e109ba 0x122c0c5829904fa 0x137432283470612) (w 0x18cc4c4825309c2 0x1b0c41f86cb0c2a 0x19160c487ab0a9e 0x173244cc4531131)) (q (w 0x3e44d185cd89ce 0x1c6445284f9136a 0xc44187874f16a2 0x76c12984d30616) (w 0x1b1c35786c1113a 0x12c40c487ab0a9e 0x26d6184866f0fd6 0x2cfc3fe833716a1))))))) (q (q (q (q (q (q (w 0x5f40b987190e9e 0x6243d5854f0d82 0x5f45a88718967f 0x26d43fe85a108d2) (w 0x19143f08b3f0612 0xf5c1ea84df09c6 0x19164c481890f56 0xae24dac2850569)) (q (w 0x1e5c4c482850bf2 0x86c24045f98c8a 0x22543fc46458432 0x1f524c4c5f90fea) (w 0x19bc3f5843b152a 0x6240be87aa967f 0xc445a8874e96a7 0x2d4c38c8b3f0612))) (q (q (w 0x17e43fa81890f56 0x1fd442f89890ffa 0x16fc32345f98bf2 0x2cfe0c881e69313) (w 0x11a25aac0f30579 0x2d761eb83d5020e 0x9da2d8c5b100d1 0x62410582070bf2)) (q (w 0x275e0bc89d68bf3 0x2d7e06f810115b1 0x4f40af859902c1 0x25c08280ad0236) (w 0x14be29782a2827b 0x7b602481ed03b1 0x17e427084dd1655 0x1e025b0c7811657)))) (q (q (q (w 0x138426e820d169e 0x11e42fc81bd04a6 0x8345958aa2841b 0x8362a886cb0bfe) (w 0x1fac10684bf16c1 0x94c28f420d8cde 0x12c42a886c70d5e 0x19bc3f5820d0fc2)) (q (w 0x13f443044bf881a 0x21cc072897a89fb 0x1ff40e581070a8a 0x1d3c38c873709f2) (w 0x5f40bc83090df2 0x94c1a3817f02e6 0x268c36586330a92 0x1eac2a886c1113a))) (q (q (w 0x1fac0de84b10312 0x17e410687e10cde 0xdb457183bc969f 0x1fe42c284510856) (w 0x13742718b4f05b2 0x1b0c41f820b03da 0x1c8c1c386c90d0a 0x12c42a886c1113a)) (q (w 0x19bc3f5820d0fc2 0x21aa571c5f9037a 0x2b8c3ea8371071e 0x1b0c41f87bf09a6) (w 0x227439189a307ee 0x1f8425885510d82 0x6f433787eb041a 0x94c47787810bf2))))) (q (q (q (q (w 0x1b2c2ff85f9037a 0x8343f084b10aa2 0x18b21c7c66f0fd6 0x39c01b83fd00a2) (w 0x1c6439b80a916be 0x5f40bc86f90e9e 0xef42a4817f02e6 0xe1c0f48b3b0faa)) (q (w 0x1544360889d0e46 0x1f840c487ab0962 0x7b40de87eb041a 0xdb4105866f0bf2) (w 0x1b0c34984710906 0x8343f084b10aa2 0xe3c3cb866f0fd6 0x11f425f83bc95c7))) (q (q (w 0xe1c10581ed06da 0x1544360889d0e46 0x1fac10687e10962 0x226c2fc81bd0cde) (w 0x1e5c15580cf15c6 0x11f62fc81e9071e 0x11f43ea8b470859 0x137427182ab019e)) (q (w 0x12c42a886c3107e 0x19bc3f5820d0fc2 0x17e40f4838f0f2e 0x7a40bc8b4c83d3) (w 0xe3c3cb81890f56 0x1c64429873683d3 0x6243d5817d02f2 0x82c33785f903da)))) (q (q (q (w 0x1e5c0f481d900a2 0x17e4337820b071e 0x8360be89d683d3 0x26dc34f8651121d) (w 0x1f8425983710716 0x1fac21d8b2b0faa 0x1fd42fc81bd0cde 0x7a43fa885f03d2)) (q (w 0x7a45a9871883d3 0x7a4103827683d3 0x268a0c4c1890416 0x10ca0a6c8ef029a) (w 0x274a0f4c38b0946 0x204c48a420796ae 0x105c1c588050fc2 0x1fac52c87d50992))) (q (q (w 0x9de27084df025e 0x1c621c7c3791181 0x81c3d5827702fa 0x9de2de85f0840f) (w 0x11b2216c18b053d 0x22fc49f447d882e 0x24c2259c38b0947 0x12fe26f84e30a8a)) (q (w 0x13260c7825b03cd 0x120a2fcc49703c9 0x15fa337c19506f2 0xb7c39b472388a2) (w 0x214e11d81e48fab 0x29bc45fc113086d 0x1cdc17d82070fea 0x1fe40be87ab02ea)))))) (q (q (q (q (q (w 0x1fd42a986c11022 0x133c38cc719040e 0x243e3c082070fea 0x261a25fc5a5097d) (w 0x1fe2498c97d0226 0x3e42df44bf897e 0x17c2db49b781ea 0x1fac1c38b3493af)) (q (w 0x21243f54a6f8866 0x81c3fa8ae3896e 0xdb444d490f921e 0x1c6648787189657) (w 0x243e187830b0c0d 0x2cd614f818d0db5 0x1fe259dc3f7078d 0x5e41068737111e))) (q (q (w 0xbd44078460841b 0x1eac3fc82850e32 0x20d43f5420d841a 0x20d607383fc88c3) (w 0x2814206872308d9 0x1be409480970c5a 0x138c0bc817f0e6e 0x5940b1818909ba)) (q (w 0x2a3420a8a0289bb 0x227c1a3850105ba 0x20843df84d30b22 0x18b403b8a0089a7) (w 0x137404b81290846 0x5e40bf87370df2 0x1c640c483d5079e 0x1fd42a986c90d0a)))) (q (q (q (w 0x1fe40b18165040e 0x98c2d784d30612 0x18cc1eb83d508ce 0x1e5c36486850d96) (w 0x154c360833d041a 0x1e043fe82070fea 0x5cc3a78719020e 0x24fc290849a841b)) (q (w 0x6f43f583cf89f2 0x208444e8b511092 0x216453744d38e32 0x204426984dd8612) (w 0x1d3a269c6c11042 0x834269862d82e6 0x81c3fa87fd0aa6 0x21cc54c8136841b))) (q (q (w 0x13c0ec8547056e 0x5940b182b3009a 0xf541058323020e 0xf54233871907ae) (w 0x13610687ab07ae 0x16ac17d81690e6d 0x81c0c4835106b2 0x4de10687ab0e9e)) (q (w 0x138426f885908c1 0x4dc1848433070e 0x1b044108811009a 0x81c3fa87fd0aa6) (w 0x1fd42698552809b 0x58e3fe804d040e 0x1340b184dd026d 0x154c36088111042))))) (q (q (q (q (w 0x1363fe82070fea 0x15142d08b5d0565 0x6f438c84df09c6 0x4de55187e11232) (w 0x33c07287d50535 0x9f40bf86f915b2 0x2d440e5883d10e6 0x1c64466862c82c7)) (q (w 0x1b2c2ff81368313 0x1e5c3c083370aa6 0x62410387f5009a 0x1eac316804d0f56) (w 0x1eac0c4804c826f 0xcdc08381628313 0x185438c81370a8a 0x6243cb85530d96))) (q (q (w 0x1343d582070fea 0x2cda09bc7ab0c5a 0x12fc09b416380fa 0x133c3c0404d809a) (w 0x4de10387f5009a 0x81c3fa8ae30099 0x10c06e404d826e 0x20444be843301bb)) (q (w 0x4de1ae85510d82 0x62600b819503cd 0x2c420cac02103cd 0x243c2c842079312) (w 0xd1a105c37b0c7a 0x83614182c70582 0xb061ba847f0855 0x136c0ff85d30d6d)))) (q (q (q (w 0x7840c7850283ff 0x7fc46042c79346 0x10ca1eac811000e 0x13640ff43d79622) (w 0x118644c855083ff 0x1ca223fc2f51605 0x118225fc73d1362 0x19bc16083d50226)) (q (w 0x20fc360829108e2 0x3d42a886c30d26 0x16121eac97d01f2 0x11863d88567140e) (w 0x27e419389a50fe1 0x214a230c47f08c2 0x158c18b8115046e 0x1184269c58b0b22))) (q (q (w 0xaea230c45101e6 0x118226ec5470646 0x17fc0be846188b2 0x1b1c35788210d96) (w 0x16d4312842f01ee 0xde435f83f707ea 0x1b0c41f843106e2 0xf544be80f501f2)) (q (w 0x154436088110866 0x1ebc26e875289bf 0x5f426f84dd8fde 0xf544be80f701e6) (w 0x79c11a81c487ab 0x44c1ea44df83c6 0xc407643d592fa 0x1daa270ca2b145a)))))))) (q (q (q (q (q (q (q (w 0x1140f144e3936e 0x62c56f82aa8ba7 0x10c424180cf01a6 0x20fc1af83630f3e) (w 0x154436183d50d26 0xde4271436382fa 0x1dd41eac42f0862 0x29dc50c44e38efe)) (q (w 0xe4427180cf01a6 0xc8c15d85470efa 0x10cc07980f70e82 0x20fc0be877312fa) (w 0x154436088110d86 0x1bc52b436386c6 0x28242c844e38d1a 0x1ec4316c76b0b16))) (q (q (w 0x6f40df8497159a 0x1edc00d802103c6 0x1b2c2ff838b0722 0x3e407a80f31042) (w 0x1b04408843306c2 0x20fc217843107ba 0x1d143d485510d86 0xa0a37cc97d01ee)) (q (w 0x137c35b819d03f6 0x2aa42f585e50886 0x16f41ec80650712 0x3d44db87b70b6a) (w 0x2044219836101f2 0x6f4254428387ba 0xa0c00d802103c6 0xe1c3d3854708ea)))) (q (q (q (w 0x1ea43d288110866 0x1c6414286f88e33 0x1b0c41f842f0862 0x1b0436585ff12fa) (w 0x162a37cc2910aa2 0x1c8e2c287198abe 0x3d400381ff0505 0x2044219836101f2)) (q (w 0xa0e0be86f883ff 0x6740f281f90389 0xa0a0cec4df0426 0x84e4be83630226) (w 0x1d52141c33d0c59 0x28c4141462d8b66 0xbd4228882f0c5a 0x79c0df849704a6))) (q (q (w 0x1edc00d802103c6 0x1b2c2ff838b0722 0x3dc07c80f51042 0x2044219836112fa) (w 0x10bc21883dd0d82 0xa0e2a886c3107e 0xe5458883f708c1 0x17c42f686430c4e)) (q (w 0xdcc00d802109be 0x17fc148828303fe 0x1b1c35788210d96 0x10cc4be80f701f2) (w 0x10c419e86c11022 0x1544361883f085e 0x7fc1c587b68507 0x10cc1b080f901ea))))) (q (q (q (q (w 0x1d4a0ffc3dd1022 0x840f181bd1396 0x10c414181ff0036 0x1b2c2ff8291085e) (w 0x3dc07986c3107e 0x44c2a886c112fa 0x84e1b1897d0426 0x672141c5650d6d)) (q (w 0x16d42de85eb0bca 0x179651587e488c3 0x189e00d83a70f6d 0x13c107812b02bd) (w 0xacc4868a9d0482 0x1d0450c83230b66 0x13417980f301ee 0x18b422c87248c5b))) (q (q (w 0x10bc0be8773086e 0x1b0c41f83630ef6 0x84c2a886c11022 0x1b0440884370226) (w 0x80430e42138aa2 0x125c26f420185c2 0x134e07b84d286c7 0xd5c27282530a31)) (q (w 0x134c3ce85a5126a 0xfdc3c4832305f6 0x18940be83711622 0x7fc46086470ed6) (w 0x1b2c2ff89b70b6a 0x3d436386af1042 0x2044219836101f2 0x3dc3a187950d82)))) (q (q (q (w 0x114c228843112fa 0x1164393879b08ae 0x1544361883f085e 0x85c2f9836283ff) (w 0xd5e0f18361078e 0x1e741ab83f71371 0x11ac3c482fb064e 0x17c1bc802102fa)) (q (w 0x11643cd872703fe 0x10c4228845308ae 0x20fc36585ff085e 0x1b1c35788210d86) (w 0x154436088110866 0x44c4be879501f2 0x45426f41ff92fa 0x16d426a85eb1182))) (q (q (w 0x17fc1bc8a270326 0x25f407c80f50d96 0x1b04408843306c2 0x10bc22b84530862) (w 0x1544361883f01aa 0x135426b851486af 0xf1a1b1c6c70d5e 0x3d44db87b70712)) (q (w 0x802269c36101f2 0x79c13f8215046a 0x8448f829f03c6 0x5f4235836309a6) (w 0x114c22b83570c4e 0x112406a842f0862 0x3d407c836103fe 0x18542ff897d0866)))))) (q (q (q (q (q (w 0x2044361883f0d96 0x7fe10985510d82 0x65e16e8197053d 0x163c2c884431675) (w 0xd5e2de8201921e 0xb821b1c3411259 0x158c18b856f03f2 0x14662c585910a46)) (q (w 0x14643c38a071269 0x2c441fb817d0ee6 0x191c3b586250c3e 0x26dc2da85bd1182) (w 0x1abc410837906e2 0x10c41ee84510d8e 0x10cc224872508a6 0x10bc3c286c11022))) (q (q (w 0x3d42a886c3107e 0x3544be80f701f2 0x84c3ba877f0ee2 0x18ac18b451983fe) (w 0xfdc11f83c70adf 0xc9c3c3858b125a 0x1dcc291827f05b2 0x840be891f053e)) (q (w 0x1e1407b851909a6 0xf74229897d0866 0x354217843108a2 0x7fc3b887750efe) (w 0x185441f88111042 0x154436586c30d82 0x63c0f041ff8426 0x17c41008a3d038a)))) (q (q (q (w 0x98c10642019466 0x11c435b80bb0b7a 0x8ec1718346841b 0x7840e281fd03f2) (w 0x11ec26f806904c2 0x1adc30c85f30ba2 0xe5405d86410c8e 0x10c1ae820d0d7e)) (q (w 0x84e0268996841b 0x8fe07382f313b5 0x19642f185ed0339 0x39c44742618c02) (w 0x178c2f9819c85c7 0x9821cac47307b2 0x2ec1ca86b70886 0xa143b3426188c2))) (q (q (w 0x1e243d884bf01ce 0xe2458d4395809a 0x179c0ce43d986e6 0xdec31b863f0bd2) (w 0x118612f8a8c833b 0xd5a23dc26313d5 0x16bc43b43578b7e 0x1c7422c870108a2)) (q (w 0x28f424b82c689a7 0x162c1fb86091682 0x162451984d30abe 0x1c2c229835d0a92) (w 0x98c1dc851e8a33 0x1c7c2b38b2109ca 0x1c2c38883010a32 0x1c24220871d0e02))))) (q (q (q (q (w 0x1b2c2ff81ff0a92 0x1b1c3578821113a 0x20442198043070e 0x11644be85510d82) (w 0x1ebc17187288773 0xfdc1a185908a33 0x956519825510c2 0xd0e1c881bf10c1)) (q (w 0x164418787bb0c05 0x7941a18b4107ee 0x146451984c904aa 0x10c41086cb0bfe) (w 0x154436088110866 0x178e22c845312fa 0x1a212ac25b04a9 0xe443b585d102fe))) (q (q (w 0x173c100425b86ba 0x5fc18780690ba2 0x96c5a083f70b22 0x208436585ff0a32) (w 0x1b0440884330086 0x1164229897d0aa2 0xaf2034c35d0bc6 0x12a418482018a6e)) (q (w 0x1e4c1fb85470b22 0x7940de83431682 0xe1c1ee80f30992 0x28cc40884330086) (w 0xfdc57444c99042 0x96c5a085cf87ea 0x1a43c482550992 0x208436585ff06ba)))) (q (q (q (w 0x10c1ee86c70d5e 0x154436088110866 0xdc41bc845312fa 0x96e171873c80d3) (w 0x8342b282c50f65 0x98c2e7835d0c12 0x1ada264c519041b 0x18cc2644565858a)) (q (w 0x1b1c35786cb0bfe 0x1b04408843307ba 0x1164229897d0aa2 0x1326034837106f2) (w 0x1a4264820d0f11 0x7fc1bc83710772 0x1abc36585ff0c66 0x10cc1ee836d0d8e))) (q (q (w 0x25f42a886c11022 0x3fa034c45908a6 0x1dac31c85db0002 0x157c2c583f7041b) (w 0x10c1ee835d09a6 0x9821dcc58908a6 0x20141b98389074e 0x98602183dd1022)) (q (w 0x1c2c2a481730771 0x2d0402c85f88993 0x145c20683f50776 0x2c8427282630a3e) (w 0x1c44264871f0ace 0x1c74380870b0602 0x20842a487090882 0xf741b686c70d5e))))))) (q (q (q (q (q (q (w 0x11642298043070e 0x17fc408843304c2 0x25f42a886c10d96 0xd7410643bb86ba) (w 0x18fa106c45307ba 0x6761bd819d0ed2 0x5fc0ce801b0329 0x9540b9820d100e)) (q (w 0xf7422982610086 0x1b0441088110866 0x25f42a886cb0bfe 0x14643c4419586ba) (w 0x6561dd8459032a 0x79a12ac0f30729 0x6c010839584c6 0x114c1ee835d0c72))) (q (q (w 0x65412a85cf0993 0xd7403482610776 0x1abc36585ff03fe 0x1b0440884330d8e) (w 0x1a622c897d0aa2 0x1ddc0cac3f71681 0x23d40db82290e46 0x28a423c835d145a)) (q (w 0x3cc384871d0e02 0x1164229804308a2 0xb1c0c787bc836f 0x11c424b85050a06) (w 0x16440df8316831f 0x1adc2b1818f1346 0x16fc23880bb01f6 0x22743b58b410c56)))) (q (q (q (w 0x2ee22980431042 0xc2411f89a50e65 0x2ec40383f70b22 0x2044219882101e6) (w 0x11e419e845908a2 0x195c1118722831f 0x1e4c2c8830906a2 0x3cc05d880707ee)) (q (w 0x114440884331042 0x116439382fb067a 0x6dc0c7804d0f36 0x1b2c2ff81ff06ba) (w 0x208444e86c30d26 0x154436088110866 0x8e438f40bb92fa 0xada0c7c7090e3a))) (q (q (w 0x20bc39e41b7864a 0x1c9a11cc23f0e76 0x1e6c3ce825595a6 0x2ec0c78239058f) (w 0x7fc23c837906e2 0x1a422c83dd08a2 0x88c11982788177 0xb243918351062e)) (q (w 0x16442c580a70612 0xfdc311819d09ba 0x18e407d8637100e 0x10c07987b706f6) (w 0x29e1ae8433067a 0x16441fb84971681 0x78c0de82b30612 0x28a4053801b0042))))) (q (q (q (q (w 0x10cc021835d01e6 0xc8c2768656814f 0xfdc3a187930e46 0x1edc31c80fb100e) (w 0x1e44219804301e6 0xc24230419d809a 0x840f3825306a2 0x1c9c17d819d0036)) (q (w 0x20841ae80a70f36 0xa1440740a79022 0x25f4079833d097e 0x29c0c782c708b2) (w 0xd7403480bb04c2 0x1b2c2ff897d03fe 0x154436088110866 0x116422983dd08a2))) (q (q (w 0x1fdc171873480d3 0x116403487170f2a 0x1b0c41f842f0862 0x2162034c1ff0aa2) (w 0x1c2a053c3cf1352 0x16fc3b540bb8a32 0x2ec11c818e833b 0x98602689a08473)) (q (w 0xada13cc1d70951 0xb1e294855f146e 0xb26026894d056d 0xeee00b801d03cd) (w 0x118626d84d90d6d 0x2862282c25b0e3d 0xfdc28a45199452 0x95c30145cf87ea)))) (q (q (q (w 0x63416e829e84af 0x79c19f892c8bc7 0x6c010829d053e 0x10c42f183dd06ae) (w 0x63410a829e867f 0xc4e2b18312842b 0xd5e10a82370c05 0x163c1fb8561078d)) (q (w 0x191431345e98b22 0xa7414f81e70a4a 0x17a418a8603031a 0x18e21abc31306ae) (w 0xe2c1c884f91496 0x2cc42b086b68be3 0x3441b8836f07b2 0x180628981e68bf3))) (q (q (w 0x1b2c30a85ff06ad 0x10c41ee88210d26 0x16dc361883f085e 0x204421980430b7e) (w 0x212c4be85510d82 0x2044219804306ba 0xd5e4be85510d82 0x137a30cc32306a9)) (q (w 0xd5a30ec3a70716 0x64c1bc829d0502 0x20fc21886cb0c2a 0xb8230fc5510d86) (w 0x185c26f834308aa 0x85430185bb0bda 0x78c0f3827f046a 0x64400d829d053e)))))) (q (q (q (q (w 0x10c36586150bfe 0x25f436088110866 0x20fc217843107ba 0x212a22ac5510d86) (w 0xd7406b85bb82d2 0x2ec3c446178172 0x188e51587088177 0x18142f7880709bd)) (q (w 0x137a2ebc5d70bb2 0x78c30183430bda 0x17be0aa85e88bb3 0x3fc189825f0bb1) (w 0x27dc11b84570bae 0x7c00e83bb0856 0xd7430b8137002e 0x1b0c41f86cb0bfe))) (q (q (w 0x10cc02188211462 0x2e42a586c11022 0x175e0ff806912fa 0x181640388050c71) (w 0xafe2b182bf0b1d 0x794487823d0b21 0x18841d3823705c2 0x1dac5a0860910c2)) (q (w 0xafc22b84531462 0xe24105839e846f 0x181415f823707ee 0x6341ab82810536) (w 0x18542ff835d0322 0x204421980430d96 0x114c218844912fa 0x20fc217861f08ae)))) (q (q (w 0x1b044108a310d86 0x11541ab420b8a96 0x82c14e8281067e 0x18542ff835d085e) (w 0x28c4361883f0d96 0x204421980431042 0x82e4be854b0d82 0x8de51884570bdd)) (q (w 0x8f60aa83db0bd1 0x212c11b842b08da 0x82c06d80d10006 0x1a14361883f06ba) (w 0x10c4108a310d92 0x152c36088110866 0x82e0ff85d712fa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008535035191302),(2,7674633757517367353480),(3,1805979735667294212),(6,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(37,113263121064073),(38,235),(42,135253286338695),(52,6198651001499415814164),(74,515044717905901143068024832132),(81,6973648475517619445893),(82,51177427936563469212387987540404125700),(83,14094924843452591833191),(93,864726316317114392),(94,15975105562108967944211),(102,63475173286816934754680979),(110,175807434773135138068101242884),(144,972861642218053641),(151,136905171460322),(155,36573843200312439518437380),(158,5213210680428524234620062724587655),(161,8154397711225463095432),(166,272378244514577812723161440294),(177,761194658957279365),(179,2940998),(193,22951895119),(194,130857387729071),(195,9224227824150619873437),(196,89464348029139843910115333),(199,869278299422359576),(202,2251609940124593074095894045409286),(203,11363649248705133256724),(205,10773348923201055662084),(206,32039965665502439132938244),(213,99517413433477),(219,1148553157863162006),(225,1324083581899038726),(226,1324114368627269638),(244,56631023501385),(246,1035925232752582793),(255,92367097757721),(256,1108010315654938774),(259,252564251418715710793019604996),(261,756674564507631657),(262,17614299415390924500222966156736258054),(265,140199880654998),(266,11363433067126389547028),(267,7464199112388218563836118896836674),(283,1010274529158535369928533598231),(284,4624934137959958435040406383329304),(286,67798375979968113957594818873867362327),(287,68916889154720540321357977),(292,1121506819476496532),(294,579423041885830131666939723924),(298,77078356043831939894247452),(299,119687567112827634096349201),(301,9372085499666247958556),(304,1139548706582134934),(315,1328598175166021636),(316,1108012517094375559),(317,864796143695265936),(321,124836496411929454764834866),(324,6678527591384127406120),(339,129757876101189),(342,16912728129),(343,136905708085401),(345,12752044182),(349,135252682383510),(352,13135613061535890161741),(355,1720513058311422079),(356,1107991623152009366),(358,66498963570875804693971084),(362,109961766568001),(369,139100368904345),(370,1031430430090764457),(371,1053948428361777309),(373,1053946228801650845),(374,1139539361270243502),(387,9408969986663605567636),(393,210015244214303),(396,945882303675257345175426809886),(398,1053948428495978655),(399,1148546560793501868),(403,1148557007965921468),(408,633902378211967181993612247199),(417,17614360255191490719705165482711916583),(420,115463779539564121110781972),(430,548888),(433,1720444881006469171),(434,108311694327940),(435,109411205955716),(436,116008275722372),(437,124804368744580),(445,11953940561512800755716),(448,140754200109209),(449,112163609419908),(450,125358017388676),(455,56826647010269317434192541028481966086),(458,10920940901734180749320),(462,113263121064070),(466,463926291855622166),(472,9445881522749001547966),(476,2341838779615017976624580860956223820751415352211282264087),(477,10920940892388331790341),(480,8744783630414584029382),(483,15053020595190753755202),(485,112709740839044),(487,14094924830806664601638),(488,113809252466820),(490,841831266974871994550360137748),(491,12619041175976385511430),(492,2150158270166432550494117516427270),(502,7969898755737141846056),(508,227057674608713),(509,12654961887705280823366),(510,1116985626589315220),(515,135252682432678),(519,1477237857684365380),(531,14631461010),(534,1387199398966370324),(538,4058752127208773959702),(546,1878068120997552154),(548,22817447965),(549,17181909223),(551,1026930679088717888),(560,27716837426),(569,213861857525859),(571,15436906723),(573,1657383493724282921),(574,23623073865),(575,1139514621720789020),(578,1107991623152033961),(579,107598382910851807147368453),(588,1724939137671037008),(590,20737392660),(593,69827176489030),(597,130857387475110),(601,69827176489033),(607,6678423998696555806748),(612,402911936814953505773985633200993921736728),(617,628949106971148945176570601496),(622,9297974247152385785886),(623,732949363142068955020605325318),(624,9334921795541388165266),(625,34564005130160320369675027064963498048),(628,1639370194458083372),(633,130307430383788),(634,1135037411916849288),(638,2251609940426824538008949281472556),(641,314470321470415540720478142508),(642,9372085499664435216408),(646,131407076245678),(647,139654017433774),(652,106115019997212),(659,13135149190774271000612),(662,950352440175247492),(663,135802303979684),(668,107598235332395619655786537),(678,12101532543344930529348),(684,1139547611432943809),(686,7674552683927042113669),(690,1860040526267899954),(695,15089724917309073899550),(697,106115557138606),(710,1720444884831576111),(717,9408979025203304448222),(728,178283313818643190094904737796),(729,106115489988767),(730,1769950938648330244),(731,1787965337157812228),(732,6174588948),(733,19948346042896693185265668),(734,1823994134176776196),(735,1842008532686258180),(736,76170960743396705706516616),(737,27985149972),(738,1126004373065261210),(739,1139536614974202029),(740,1445714860993806384),(741,1531363521752711221),(742,269902968824936224560307822598),(743,1657384043480211527),(744,3350793),(745,89464347894028006462652423),(746,22951878729),(748,221503179748881580896228058850715403145802788682924038),(749,3350807),(750,3547417),(751,3186971),(752,3350817),(753,11363487112520941248532),(754,1026926830060470372),(755,3350821),(756,1010274529158593919472804315198),(758,3252519),(760,63473212927223818551347450760047116292),(761,3350823),(762,76169411045732989051043988),(764,562167573797939605874769175981462533611526),(765,3481897),(767,3547433),(768,89464532510109521829724168),(769,1783483730447679532),(770,6936846558870729394865434249412612),(771,1819512527466643500),(772,14942340130748496445506),(773,1860053722488070170),(775,30527775292244086959185958),(778,3547445),(779,130617584876953606),(780,140750441906335),(782,6004321182858759103498656648822790),(784,3350845),(785,9334921779597931872280),(787,247610980067397176060280905734),(789,3350847),(793,3547457),(794,3252551),(797,3285317),(798,3318085),(802,13134550210374361653293),(806,3449161),(807,9076838540037259051142),(808,3514697),(810,222108194734179),(811,1053969319149797526),(812,14610298737421724516418),(813,229256362475570),(814,1121494174421688383),(815,1022659369090410668445915365426),(817,4698054685),(819,3514709),(821,463926291855605782),(823,13134550210374361489413),(825,3514711),(827,1837537925454839866),(828,756685010740740136),(829,1026900988382969956),(832,3837337142482669436936),(834,3514721),(835,792726454291062919),(836,13134550210374361751588),(837,900800198816596040),(838,864771401797632064),(839,138548264091780),(841,3416421),(842,3481957),(843,972888030967963781),(845,572013784303386662),(846,3481959),(849,32946918338680239438708780),(851,1143994578694602878),(855,3481969),(856,118757524684933),(859,227057339220018),(860,1035908187637710950),(861,684627416702812184),(862,810728206269186100),(863,252563344724350999821138575364),(866,140204713001153),(870,9408979016955826020533),(871,881506399244266231986032812052),(872,864775251229179968),(873,126034354072493372836585513),(874,1134992872366907445),(875,8120426521),(876,3137877),(877,51177427936563469212387987541813526534),(885,130307430383757),(888,1117012568181407864),(898,22817562677),(902,1148557008569901229),(903,972888031773270166),(908,210023566270574),(918,1116976830361927800),(927,77380587534779238151594132),(931,711649014467035166),(939,127005539819679),(940,9408965514402811355326),(941,1612358492500041798),(942,1031423832416788613),(943,127008761233577),(944,544994935452770340),(945,8523422693281852891271),(946,1139516820744937641),(949,1837526928325197890),(950,8634058124478226407589),(951,130305551278212),(955,115465624317563632297500773),(966,9445872513899271258316),(976,11363649242107861958661),(986,1031423831812767891),(987,247610980104290664207699984388),(988,9408893424369824768150),(992,1035937877538168884),(994,1116972980930379896),(996,1035926878865449012),(998,1144039663100477509),(1026,22952075337),(1027,22952075343),(1028,846776247090651269),(1029,779213455781740692),(1030,1607845547359404080),(1031,869294245831483545),(1032,3383639),(1033,2810185),(1034,7121298999746523095177),(1035,131401304367238),(1036,62870636653083719776714888),(1037,130857387319462),(1038,8707854093673433071668),(1039,1053947328648847525),(1040,3383679),(1041,12544812889798481444884),(1042,463921344053166100),(1043,2793542),(1044,141304358969408),(1045,141303955308608),(1046,1153061709319733436),(1047,1148557007965921461),(1048,1720444884831707167),(1049,23018897428),(1050,9150400305011761553558),(1051,141295700869184),(1052,4686022493257373376592),(1053,140198873915542),(1054,140199679221910),(1055,3416405),(1056,2892117),(1057,2891846),(1058,7084351434311667490839),(1059,1153061709319864508),(1061,19948382936384840604368900),(1062,9261116804849248575636),(1063,135802303979668),(1064,1121500772766572697),(1066,1053948428160475305),(1067,8006697660043565269044),(1068,210015244574782),(1069,3137905),(1070,13614192579538177507398),(1071,2040024),(1072,262470492037476332793191841836),(1073,103366241001619),(1074,846776247359185044),(1075,9335178538107838931125),(1076,77380587633867216986079252),(1077,6896281739058151410905390025973766),(1078,140200484683926),(1079,104464947265671),(1080,106114214781063),(1082,3383447),(1084,77380587561800835915980974),(1085,8412688185645274824836),(1086,1108012517093875847),(1087,3416373),(1088,1153061709319749791),(1089,1535756613347213332),(1090,306273915075067924),(1091,3984965149814424109076),(1092,3837377684774584614932),(1093,1026904286045216792),(1094,130857387475113),(1095,139100368904340),(1096,104465350074518),(1097,140203437580460),(1098,17114833145),(1099,1153060605445120093),(1101,8120729620),(1102,3383655),(1103,210015244476478),(1104,1040442026653720711),(1105,869294245496037512),(1106,3383318),(1107,99517144924293),(1108,1143998428126150782),(1109,1153060605781213341),(1110,7969898747490334834833),(1111,106115489980583),(1112,1040450824827363480),(1113,972870438781919365),(1114,27985150020),(1115,139652943691931),(1116,9371842310234575126670),(1117,86871619674136),(1118,3449175),(1119,22951436309),(1120,6936846558870360396928064763772932),(1121,2150190453584585897409895756611588),(1122,9298212981371668365508),(1123,1139539360733315220),(1124,127005539770518),(1125,140204578291884),(1126,140199880548505),(1127,12148048020),(1128,22079373332),(1129,136904701444248),(1130,136904701050953),(1131,792726454156796037),(1132,1139536614974398660),(1133,1139539361270186141),(1134,76775866397561095762133140),(1135,1026919679208005684),(1136,1126026915603955899),(1137,24763924560),(1138,129757741858885),(1139,1531353631047827548),(1140,77380587561805234298069160),(1141,139100368904339),(1142,9445786914166779666589),(1143,89464348029142593159110694),(1144,10920927384338698674214),(1145,2150158270770895451292580360273924),(1146,139100368904325),(1147,186923755470921),(1148,98966515687445),(1149,8191210155471250104470),(1150,1026930678283411508),(1151,1144039658134380649),(1152,12617949348),(1153,9076816013242425368754),(1154,8634116660276118233255),(1155,1477220814649892872),(1156,1477220814649892889),(1157,8117414171977157157004),(1158,125906229502109),(1159,14905541226988472623148),(1160,4259861581899101094426462833410176869420023812),(1161,7084401004151520624668),(1162,1477236208484032582),(1163,1157562008733728868),(1164,10920927390936103985190),(1165,103366241173637),(1166,99517749108884),(1167,1387137825643986969),(1168,3481929),(1169,8117414155483744444549),(1170,62267206882552168223703176),(1171,1139536614974136484),(1172,22818627604),(1173,12886179865),(1174,210015244238899),(1175,22817251348),(1176,66527433555993),(1177,1950087779065298969),(1178,9408979018054733668509),(1179,1134976378819821592),(1180,1148555359906676895),(1181,1040437078246555688),(1182,1855538577183154246),(1183,210015244730471),(1184,3137893),(1185,4685968447861210726448),(1186,9076838540031285583911),(1187,9371810785588147454110),(1188,1144019871287582878),(1189,1121523316177813670),(1191,86871620378757),(1192,77077544414117043620905126),(1193,12617949317),(1194,186923755315220),(1195,2810153),(1196,6174195732),(1197,1062975421308764229),(1198,12544812900801583775764),(1199,864795044452089920),(1200,74357276694911356073320595),(1201,572013782424141846),(1202,1026924081684324520),(1203,139654017376430),(1204,12654934849062871531528),(1205,1585317651268821061),(1206,1855543526596149296),(1207,1153050160420749469),(1208,16711999704),(1209,846776246755106969),(1210,1153027620231045287),(1211,12544939030727940808772),(1212,92919739654279),(1213,1116976830294950033),(1214,8121024534),(1215,1153050160420847761),(1216,188023401160726),(1217,140200686010534),(1218,1108012517093662791),(1219,66527433555988),(1221,1153060605781254292),(1222,124807187701924),(1223,9408879935013365555335),(1224,1031432078955413652),(1225,1153052909199933615),(1226,10134429800),(1228,1031423832416747653),(1229,135255970693295),(1230,1153061709319389359),(1231,135252078354582),(1233,13208364209916567396390),(1234,127006345175190),(1235,3837251568591855321096),(1237,125357748330601),(1238,135251876954175),(1239,140750441799830),(1240,140200686035094),(1241,8117414159882394960005),(1242,135252682383526),(1243,1842008533156159492),(1245,864788446912512165),(1246,9445881522748195840181),(1247,792725353370058887),(1248,99517144965253),(1249,136901949825159),(1250,1139539361538744494),(1251,138553766912105),(1252,12654934852911363571720),(1253,106114013454486),(1254,138553767559237),(1255,125355601207437),(1256,136901949825174),(1257,2097401),(1258,9445881522748464644268),(1259,119988322751631005075972102),(1260,140750441808047),(1261,68916889132202542184505492),(1262,1477237857281671176),(1263,27984953364),(1264,9445881522749001416894),(1265,10921224649951651635236),(1266,1053948428160475281),(1267,1837526928123895874),(1268,5132014196879643620484230044352657),(1269,202317321011248),(1270,1148544911861473446),(1271,9150454357554480742416),(1272,1107991623151902870),(1273,22818234436),(1274,136354743525417),(1276,106115690905630),(1277,1657456061491839024),(1278,1153060607593251003),(1279,981897982156210240),(1281,7748752016769900852493739931058220),(1284,123617351082568498106712094),(1285,77078245480481981489201327),(1286,579421832369903868308970676357),(1287,53199119352651849338519687),(1288,1237113),(1289,13577375654783514107984),(1290,544759510679549846363074347148),(1291,22817767491),(1292,12617949332),(1293,1657381842846081063),(1294,1072182108522799292965508685844),(1295,1603340298196131876),(1296,1139542110049312935),(1297,92919001415815),(1298,13208337187768711176199),(1300,106115557138460),(1301,139101174407316),(1302,139101174407332),(1303,869294244891902078),(1304,25636626539),(1305,210015244263483),(1306,108312969494662),(1308,810740302977540228),(1309,860283747437953188),(1310,14905446628855839596585),(1311,10921224649951181832200),(1312,9335169515514481582200),(1313,76473266007791356970631325),(1314,484579704875981214396874133141171615416356),(1315,1026924081281597608),(1316,846763051944345693),(1317,210015244632155),(1318,22951485465),(1319,1148557009912430780),(1320,62870009382717121824391304),(1321,77078356174458872298643624),(1322,139654017458350),(1324,16711753881),(1325,62871116281940435778281614),(1326,936845489248256133),(1327,1107989973884592297),(1328,2793593),(1329,1148554810150936802),(1330,122608969900183),(1331,14631461015),(1332,51177164272668075623400114352306708486),(1333,846776247694631065),(1334,628947895979266971046371377302),(1336,235304012070974),(1337,1914090321751965744),(1338,6678478043542895001628),(1340,1026913082138239016),(1341,9408979023553499766974),(1342,27984830493),(1343,10133676052),(1344,2801815),(1345,1720444883556638751),(1346,118757524668551),(1347,905332389907071057),(1348,8707894651362471149736),(1349,869294245160321064),(1350,1022576859755611980921733365804),(1351,869299193499721885),(1352,6494042131301458313297),(1353,188574767890494),(1354,69825901174846),(1355,1121494175495479449),(1356,707149264204210309),(1357,129757876101316),(1359,1121523316177813639),(1360,1860043277731438630),(1362,74355948470780806523027496),(1363,136905171460325),(1364,846783026726185151528656117764),(1365,1148557009912316094),(1366,3837386693623442341908),(1367,463926291855605780),(1368,8633945525690375291025),(1369,74959193782878819228614776),(1370,96768365895815),(1371,15200585535083281694728),(1372,1603340847884836900),(1373,8120721461),(1374,22951485447),(1375,136904701681775),(1376,71335072983961363658637444),(1377,13208620918393862373446),(1378,306277763567206420),(1379,1108016365720354966),(1380,1148544913740783817),(1381,991302),(1383,1031427680908943508),(1384,1108016365720871081),(1385,1148557007965921437),(1386,9408979016955222040750),(1387,262470492037476332792856092678),(1388,761192459732680849),(1389,125906229469332),(1390,792726454291079303),(1392,8633945524590058242207),(1394,127008962543780),(1395,1139536614974169261),(1396,13577299091389214629929),(1397,129757741613093),(1398,8120746006),(1399,127004935749768),(1400,118760745934983),(1401,905316444975431813),(1402,1441256888481579056),(1403,139654017433777),(1404,1040457421158686853),(1405,1031427681311695017),(1406,127006345150630),(1407,136904701452441),(1408,887308094182588581),(1410,127008962560169),(1411,10604445761),(1412,5132034008152693178367945173344406),(1413,981897982155882520),(1414,9335183033457907671190),(1415,16040902799),(1416,12027736547755672788998),(1417,4685968447860740964400),(1418,1657385142991790128),(1419,69288565126371709874699922422316285972),(1420,74961370570741510315327608),(1421,262470492037476332790507159556),(1422,14130683397553529765954),(1423,9335047910074916995096),(1424,9224434989731129565208),(1425,9445872506201078988956),(1426,11363649242107862130708),(1427,571989053166296435671879008280),(1428,96768366002309),(1429,13221437460),(1430,1067474069576982676),(1431,71939720383737310022566057),(1433,9187532495485310148758),(1434,6247244621162532862840330308976646),(1435,707149264204136581),(1436,130857387729065),(1438,89464348029142593159110664),(1439,89464347812967061796225029),(1440,2150187984958800258232302042628102),(1441,9408979019154983493822),(1442,118757524660360),(1444,544992735690924057),(1445,1261037034399776776),(1448,104464746012825),(1450,1107989973884518423),(1452,1950072384023330824),(1453,9076834016644946051240),(1455,6235715655576511996049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a15fc5190f35 0xa4c3018a3d061a 0x195422186b704fe 0x16f43db838b07b2) (w 0x6440c9884b0b6e 0xc3602183dd06ba 0x5bc30e85b103cd 0x16d42de85eb147a)) (q (w 0x5be021835d1096 0x5bc00d834503cd 0xc3414e829f04fe 0x182432a401b8bc6) (w 0xa0a0b7c3890716 0xa0e1c4816f0c12 0x2752186c5450579 0x134449433f809a))) (q (q (w 0x97c12c860286af 0x97e1f084e884b3 0x78a12bc25d04ad 0x180c12b82350b62) (w 0x137a12ec35d0b6e 0xd5c159439f8b62 0x230c12e81e087c3 0x17cc0e241e186ba)) (q (w 0x110e1c4838b078e 0x10bc21883dd0f6d 0x13456a871c88ab 0xb6c230828289d3) (w 0x11b42298a690526 0xe8c1b781e702e6 0x10cc021835d074e 0x11ec3b545199022)))) (q (q (q (w 0x146421584310006 0x1b2c30a85ff06ba 0x1b2434286c3107e 0x25f402186c70d5e) (w 0x1b0440884330712 0x7f414145198aa2 0xdbc1ec84430502 0x9f42a181b68887)) (q (w 0x1fec23087a90fd2 0x3cc1ae84430baf 0x114c23644438086 0xe9c1d181e50886) (w 0x1b2434286cb0bfe 0x2044402897d0866 0xe8e28c85510d82 0x1cd43d48ad30fed))) (q (q (w 0xc3b583a78ff6 0xe8c215843108a2 0x20fc224835d0a32 0xe244be80430d86) (w 0x154436088110866 0x110e4b5842a8747 0xa0414185650535 0xc218816f07b2)) (q (w 0xe2422984570ed6 0x98c2eb844302df 0x1854079835d0746 0x20fc36486850d96) (w 0x25f421980430d86 0x15443608811100a 0xd04239865e8507 0xa6c31b863b05b6))))) (q (q (q (q (w 0xa0440383f706f6 0x18cc00d84c90002 0x10cc36586150bfe 0x25f42a886c11022) (w 0x11ec214845708a6 0xa0c2a886c70d5e 0x1edc3138b3e8037 0x1adc30286548747)) (q (w 0x188417082c508c2 0xa7431f863d031a 0x4140837b0536 0xc9418640019022) (w 0x8d42ec87fb0f52 0x78c13e827f037a 0xe8c0c88215053a 0x6c00087b70c4e))) (q (q (w 0x17fc079835d0852 0x20fc22486cb0c2a 0x204421980430d86 0xa0c4be85510d82) (w 0x212a000c45708a6 0x2e406d801b82e6 0x10cc021821586ba 0x15443608811058b)) (q (w 0x20fc000843112fa 0x197a1d1c5510d86 0x79c0e2829503fa 0x5540b885b103ca) (w 0x17ac00385ff1096 0x19541ae80b90b6a 0x2e42de880707ee 0xd7440884330086)))) (q (q (q (w 0xa5412b839e800f 0x16d42f585b704fe 0x97c28a415586ba 0x55435b867703f6) (w 0x2e42de86550d4a 0xfd41fb800706ba 0xe8c1d3876b100e 0x421880db0006)) (q (w 0x17fc1ae845108a6 0x112436386af0d96 0x10cc02186c3107e 0x25f42a886c11022) (w 0xf6c23640018506 0x10ac05c80db0f6e 0x1a141ae8001085e 0x10c361883f0d92))) (q (q (w 0x154436088110866 0x7fc105828312fa 0x742ff83948003 0x153c09b86cb002e) (w 0x4034845903fe 0x5564178504800f 0x1e743c8870d07c1 0x6f405d82bf02aa)) (q (w 0x5c00e85ff03c6 0x25f409b86cb01e6 0x1a406781ff0aa2 0x116422880070002) (w 0xd742dd40078416 0x4dc021801f0172 0x20442158433003e 0x25f436186c1107e)))))) (q (q (q (q (q (w 0x403481ff0aa2 0x12fc3934001800e 0x10cc00f80dc800f 0x1b0441f88110856) (w 0xd742a5897d0d86 0x10cc0218616802f 0x152c4be86c11022 0x23bc5888a1a803b)) (q (w 0x784303825d0c8e 0xa0413f85bf0b7a 0xa7c1bc83710436 0xd7421886cf053a) (w 0xe7a06ec193143e 0xfdc1c4851d04ca 0x10a43b5853907ea 0xd742da85eb0006))) (q (q (w 0x10c06e80db01a2 0x1b04408843312fa 0x185441f86c70d5e 0x1a4c50f86cb0bfe) (w 0x5560c985510d86 0x2c442d886010ec1 0x55447b846d083a 0x36c36486850326)) (q (w 0x374001864701a2 0x20fc34986c70d5e 0x1b2c2ff86150d86 0x10c0ff835d0002) (w 0x154436088110866 0x24d43ce40dd92fa 0x1c05d8239057e 0x62424384e504c6)))) (q (q (q (w 0x7fc2288459026e 0x33c00084790416 0x25f407980dd00d2 0x1b0c34986cb0bfe) (w 0x7409b40078aa2 0x7fc003842b06f2 0x20fc06e80690002 0xf62000c5510d86)) (q (w 0xa003c36f071a 0x1c1e3843901fa 0x174a00ec0d106de 0xec0f14069807e) (w 0x1a603484390082 0x28e205dc2d915e9 0xa4c35b40dd805a 0x5564408744826f))) (q (q (w 0x6261c6805d0755 0x40c0f0c1090d1d 0x7ee298848883cb 0xc7a0fec4ed0365) (w 0x134107420b809a 0x8e6026831c841f 0x23b212bc04d0cad 0x1342e0425d809a)) (q (w 0xa0e02688da84bf 0x2312149c04d05d5 0x1341734295809a 0xb9e02686cc857f) (w 0x25ba175c04d118d 0x13440f431d809a 0xe5602689c4863f 0xcc2176c04d05d9))))) (q (q (q (q (w 0x13446e4331809a 0xe8e02689bc873f 0x23a2006c04d0019 0x1344bf43a7809a) (w 0xf86026887887b3 0x3a221c04d13c9 0x134008400f809a 0x11860268a0c8023)) (q (w 0x1b12239c04d14a5 0x134558447b809a 0x12fe0268854890f 0x932264c04d1485) (w 0x134570424d809a 0x1596026876c8a33 0x2c222dac04d1665 0x13459745bb809a))) (q (q (w 0x174e02689048b83 0x2c322ebc04d0f71 0x2e4425404d809a 0x15cc15545d986ba) (w 0x17be080868e8bd7 0xaca2f9c25306a1 0x98c28f4601821a 0x1816070868c8c07)) (q (w 0x16141f78b2d09e5 0x443474617829e 0x60ed80008c3b 0x187e00081ff0e0d) (w 0x1e6a2f5c1a50bd5 0x2d24385462181aa 0x2d2438f46258f12 0x188438e46278f3a)))) (q (q (q (w 0xd6c137820a8c43 0x14cc2cf462d86aa 0x15140838337107a 0x8e425f83508b3f) (w 0x18ee25f83588c73 0x18b417c82e90416 0xbd4316463d8b4a 0x68c0fb463f8b4a)) (q (w 0xc6c25f45198a32 0x2762320c35b06aa 0x19041748395097e 0x19560d481f28c87) (w 0x1bca32bc1a71321 0x3c30e465f8106 0xb74303461d801a 0xa4c404467785b6))) (q (q (w 0x43408581c70d1e 0x151419b883d056a 0x13ac58546a5850a 0x1b161c684388d6f) (w 0x1c22366cb0f02c9 0x1be647c870101b2 0x1c8e3c880d50e25 0x1614047809109e5)) (q (w 0xe5c1de4737829e 0xce4505474f883e 0x94c4fd47618a86 0xef459484ab081a) (w 0x1a9439d4767839a 0x72c15a46a58ea6 0x69c27983570796 0x23d44808585033e))))))) (q (q (q (q (q (q (w 0x1514142830111d6 0x1fc33c47698ace 0x1e060d38ae48edb 0x244c3cbc35714bd) (w 0x1eae2a2828505fa 0x286417e87970525 0xd5c149886485fb 0x9ac0554797866a)) (q (w 0x51c0a781590506 0x2c143e040ab811a 0x4244374159870e 0xa6c16d8b168f67) (w 0xde423885b70502 0x1e9a3dcc83f0862 0x3f436247bb960a 0x1ef60d389008d8b))) (q (q (w 0xaac427819f0591 0xccc196820e8f7f 0x1f8658287f08fab 0x25f20c7c18f0e15) (w 0x21144ac47eb81ee 0x11fc50c80cf0c7a 0x1a963f586a48feb 0x21123f5c2850fea)) (q (w 0x34c4ac80f31362 0x1e6a3f5c2850fd6 0x63c3f586250c7a 0x24c400d47eb8c3e) (w 0x285c219801f0086 0x2e441f88110856 0x25f44c386c30d82 0x1ca200dc7eb0a96)))) (q (q (q (w 0x187c352882f0ed2 0x1e6a352c45908a2 0x1144352878904aa 0x95600d818f08b2) (w 0x1c2438e87690e01 0x116412a817d0c3e 0x2a3a00dc01b08a2 0x18f438e425584de)) (q (w 0xa4430f86251692 0x1c2c23d871c8c4b 0x12fc547873a8d4b 0x21b4145863d0bae) (w 0x8446047eb93f2 0x9f40e6891f0f4e 0x1fac3a288451076 0x3dc07c87050862))) (q (q (w 0x185441f881101e6 0x1b2c36186c112fa 0x187c35280d50aa2 0x189422b845908a6) (w 0x36c2ec46258036 0x10c10a89868d4b 0x154c36088110866 0x21c1df47eb92fa)) (q (w 0x1fe61b8816e8feb 0xdb43fc87f50e21 0x5fc37386a51136 0x110430f87eb02e6) (w 0x1b2c30a8abb0a92 0x10c1c386c3107e 0x154c36088110866 0x5f400d862512fa))))) (q (q (q (q (w 0x5e400b401b8c4a 0x1db421e4017885e 0x33c08d811f0092 0xacc146883f085e) (w 0x151419281b70d86 0x42a487730aa2 0x261c06783fc836f 0x102423445538a92)) (q (w 0x175a312c9e10762 0x116c4ff45d786ae 0x3cc2a981b68edb 0x11ec3c241b792fa) (w 0x9542eb447b8ee6 0x3cc31e873b064a 0x1fd6000847b12fa 0x1614114822303dd))) (q (q (w 0x39406f868d0396 0x47a114c3030236 0x1a3421e87fd81be 0x8a403e80710112) (w 0x15244be80f30bae 0x1fd43d787290ace 0x6dc228845908f6 0x154a0dbc01b0002)) (q (w 0x21aa114c97d01e6 0x5be0b783890ff2 0x11ee231846513fd 0x1b0c41f87eb002d) (w 0x1e5c15d40178a96 0x1cec3cd854501ce 0xb8c3b845538f0a 0x5cc3a147978e4a)))) (q (q (q (w 0x72c3fac83b0fd7 0xff407280df0d7a 0x1da607985490ed2 0xbfc3fcc19f1201) (w 0x1e5c3b487270426 0x57a2a9c0f30aa6 0x93414185990136 0x27c02b424d8292)) (q (w 0x16665968584813f 0x11444be80010aa5 0x4440db801708b2 0x9ac14145538036) (w 0x108404880b5029e 0x19643dc820c8ed3 0xd1428e83f71682 0xd740b9846b14d2))) (q (q (w 0x10c422b84530086 0x1b1c35782c5107e 0x1854361883f02de 0x10cc4be80430d96) (w 0x5c2a986c11022 0x152c00d811106ba 0x8942c3401b836e 0x38c07586ba82df)) (q (w 0x23dc3a541b78e02 0x72c34742258e92 0x154e0108454868b 0x207e27683030b09) (w 0x2322417c04703dd 0x37c50a4845851a 0x213e18d820e9093 0x69c0d2887b0fb5)))))) (q (q (q (q (q (w 0xe1c517838b03d6 0x1d5421987f11396 0x3cc07b88111192 0xa142a5897d0d82) (w 0xefa0f5c0010f0e 0x272c3ed8815902a 0x27e4003836d070e 0x3d421884330eaa)) (q (w 0x20fc40880f301ee 0x1b0c360897d05f6 0x3542a888030e7a 0x189c3ce845308b2) (w 0x1f2c2a4844103d6 0x400d87870e3e 0x2c6a0f5c01b0f62 0xd3455a462786f2))) (q (q (w 0x215635388538f66 0xbec07280df0c82 0x200c4c384590e7a 0x25f407983fd019e) (w 0x6c3d880010f0e 0x2b20f5c54903d6 0x5f438f48658136 0xe2c3f087cc90db)) (q (w 0x21b23e6c3870742 0x23223f0c1eb0036 0x44400b486d850a 0x200a00bc1eb0fc2) (w 0x1f8400b845904b6 0x44416240178036 0x1b04408897d0fc2 0x6c00b879d0aa2)))) (q (q (q (w 0x5cc106425b83d6 0xe4432c87b9058b 0x10c41ee80430f96 0x1ee641f842f08a6) (w 0x21be46485370ebd 0x185436181110f71 0x21bc3f8825b0d96 0x204421983870fc2)) (q (w 0x25f407985510d82 0x1e1c0f580170f3a 0x10c43e6801b0002 0x20fc408843304b6) (w 0x1e1c2a886c30d82 0x1dc200bc0010036 0x6e06780011516 0x203c03f80730511))) (q (q (w 0x1c9407980e70236 0x10bc30f845912fa 0x42a886c3107e 0x6e00087710036) (w 0x10f44be80f3023d 0x33c0f5c61f0a92 0x7ac22c8a7484b7 0x96c217861f0002)) (q (w 0x1544361883f0036 0x6e00087730ee2 0x7ae38586230e39 0x96e4be80cf0226) (w 0xde44608a2b09b9 0xa265148acf0bca 0x17963d7888f0e51 0x3cc0f580f70512))))) (q (q (q (q (w 0x11c40c585268513 0x1c4c51687650b76 0x21b438e87010e2a 0x1f92293ca290f7a) (w 0xf021c7c4dd071e 0x1d942c284f307ca 0xb1c29380f7071e 0x5c51482850f7a)) (q (w 0x1b0c349897d01e6 0x152c36088211022 0xefc03a868c871f 0x1ebc39488f501c6) (w 0x1a2a1c7c36d071e 0x23d4071874910e2 0x1e8c39787d901ee 0x1104144838f0e22))) (q (q (w 0x10c1c383610a92 0x25f436088110866 0x114c228843107ba 0x20fc12d842f08b2) (w 0xa2600d854b0d86 0xdcc55485270e15 0x25f407982890baa 0x204421983610d26)) (q (w 0x114421883dd0d82 0x96c217845908a6 0x6c2a586c3107e 0x272c40a878e8513) (w 0xbec3a180070646 0x1e6c39380f701ea 0x6c14487890e12 0x25f407985490882)))) (q (q (q (w 0x2044219838706c2 0x114c218836d0d82 0x20fc12d842f08b2 0x1ae212dc54b0d86) (w 0x73457e42898ebe 0xefe0958638871f 0x5221e0c5370569 0x11061a8826f077e)) (q (w 0xf3a26ec1cb0c01 0x12fc0fb4527837a 0x83a300c1a705ca 0x9bc11c46238ad6) (w 0x213a31cc35506b6 0x1d943d987b98642 0x1cec07080e90026 0x1164079883507fa))) (q (q (w 0x96c2a4822912fa 0x116411447cd8036 0x205650c847f0fc3 0x205407387e10e51) (w 0x1f3412d801b0f5e 0x15244ca83fc8f9b 0x20d600d825b102b 0x21bc18488590f25)) (q (w 0x1af421983870f66 0x39406f88111042 0x25f439386c101e6 0x6c12d87e10a96) (w 0x6e3e68835002e 0x1e1212dc37311e5 0x187c00081790f2e 0xdac144461f8036)))))))) (q (q (q (q (q (q (q (w 0x1f3608586ba8513 0x123423a8a130e29 0xf6c1ef8713034e 0x7c2df83c706ea) (w 0x2c1438943db86da 0x1f545a843df8e2a 0x20d62a483fc8fc3 0x3fa40ac8150c3d)) (q (w 0xc2442c40ff9506 0x4c43787b30e66 0x39c07080e902f2 0x3cc30f8821102a) (w 0x2044219838712fa 0x5c00d854b0d82 0x213e4368714902b 0x25f4079838b02fa))) (q (q (w 0x152c36088110866 0x21ce40a801b0c3e 0x1a4c41f84710581 0x1c04447871c90ef) (w 0x10c406781790226 0x152c4be86c3107e 0xf6a43cc8150036 0x20c442785610722)) (q (w 0x1abc36088210dae 0xd8400b854b0d8e 0xf6c0be85d887b7 0x3cc30f80b9003e) (w 0x1b0440884330086 0x205400d897d0a96 0x5f442543db90f2 0xde40be83b88c3f)))) (q (q (q (w 0x134a1dcc33d0a92 0xcf42c48285058e 0x1b044be80f31042 0x187a269c5490a96) (w 0x134c36b80f50772 0x21cc43c83db130e 0x10c1b08821102a 0x152c36088110866)) (q (w 0xee600b801b12fa 0x151c582896715a1 0x1dac2ed80fe87b7 0x4444378793100e) (w 0x208400087710f16 0x10cc021838701e6 0x10c405c86c11022 0x1b0c41f842b12fa))) (q (q (w 0xee400d80170a96 0x3fc089870881ff 0xee4361883f0862 0x23f207fc97d0a96) (w 0x10a4114411382b2 0x1dda0acc0010ee2 0x21bc3c9889d1042 0x10cc4be80f3070e)) (q (w 0x1dc42a586c11022 0xb1400b83b90002 0x1e4c1c88159130e 0xe1c079811110de) (w 0x44c1d0897d0086 0x152c36088110866 0xee400087710036 0x5f438440ff81fe))))) (q (q (q (q (w 0xee400d80ff0227 0x1f5447d820e8037 0x56618487b281ff 0x1662114c58d068d) (w 0xaf419987d50506 0x10ca162c5310a6e 0x8da1dcc38b12d2 0x36c021884b0b7e)) (q (w 0x10c421980d501a2 0x1b0441f88111042 0x152c55d897d0d86 0x257211bc01b002e) (w 0x173c35f44d38f76 0x2c143d283791222 0x5c38580f50f4e 0x1b2c30a835f0036))) (q (q (w 0xe1c36386af1042 0x1b0440884330086 0x28222c6c97d0a96 0xf3c49f83c70476) (w 0x163407b88590722 0x10a41af80170e16 0x22744be823707ba 0x1b0440884331042)) (q (w 0x2c1435c458d8a96 0x1ac409180710cf6 0x3cc088884b016e 0x10f4229800701f6) (w 0xe841b983710716 0xe1c11b835f0a92 0x1b0440884330086 0x164205bc97d0a96)))) (q (q (q (w 0x29a2281c90f0a06 0x182428182dd02e6 0x10c1c883dd06be 0x148c1a0829a8a07) (w 0xfdc2c585910b33 0x28cc22985031682 0x176e1ee842906be 0x25e455a832d063d)) (q (w 0x56435c432d8f66 0xfdc07280df0b22 0x1ccc2298b4107fa 0x29c224838710de) (w 0x20842198043016e 0x3cc41f8811113a 0x152c4be86c30d82 0xd7c00d80170a92))) (q (q (w 0xf7a05bc23707ba 0xe1c1c584531552 0xdcc1b884330baa 0x29a20acc3dd06be) (w 0xfdc0b985910682 0x114c0be85031682 0x10c1ee835f1466 0x16aa1efc4370866)) (q (w 0x22441ac8351072a 0x164428e830904a6 0x29c5a083f507ee 0x15241ef84530b1a) (w 0x18541ee835f0b12 0x1abc410889d0d96 0x10cc02180f30d8e 0x1b044088159086e)))))) (q (q (q (q (q (w 0x8dc05b801b0aa2 0x17b432c40b7802e 0x10c2ed41598386 0x148c0ab860a8387) (w 0x17542fc825b0bd2 0x2084068842b06de 0x204421980430006 0x29c5884157885e)) (q (w 0x1a94323815708da 0x1a1421980430006 0x20fc408889d1042 0x1b0c36086c901e6) (w 0x5c2a5897d130e 0x6c05b8b4906ba 0xa6c10c819a816f 0x1dac14085e7053a))) (q (q (w 0x17541b98371000e 0x17ca0abc42908a6 0xfdc2c8851d0612 0xbec0538b4107ea) (w 0x1e140ab81c30ee6 0x5c22b8453046e 0x1854079877503fe 0x1abc410889d0d96)) (q (w 0x204421980430d8e 0x1124392897d0d82 0x6c2a886c3107e 0x1a920abc001016e) (w 0x10bc2368003047a 0x6c00b81570856 0x1b0c41f877503fe 0x10c36486851042)))) (q (q (q (w 0x154436088110866 0x5e00080b712fa 0x6f40e6849b0fd1 0x227415c84d909ae) (w 0x152c4be86c101e6 0x600080170efe 0x162c00085450ff5 0x9f4360882109ae)) (q (w 0x136c2a586c30cb6 0xafa000c01709b2 0x190418e801784d2 0xa4c3ea8a5e8037) (w 0xa142a082a5123a 0x43408587c4816f 0x1ce4069871a82af 0x1d0c44787528337))) (q (q (w 0x20042a282fc8387 0x34c38f41ff850a 0x33c1cf88a90e7a 0x8de44787fe8433) (w 0x1cb211ec001019e 0x8f40cd83fd1382 0x1c7211ec0cf0002 0x2734157825b82da)) (q (w 0x70c3f285210906 0x71c15a83090b1e 0x2b6c44780b70526 0x62c14282a50a82) (w 0x1cea17ec0cf119e 0x5e4390435f82f2 0xf7e0bc801286e7 0xccc58381090206))))) (q (q (q (q (w 0xd7c17681c7056a 0x19cc34986e305fa 0x69407984370cda 0x150446782a5073e) (w 0xcf40678285047a 0x41c3f5423d8b12 0x5fc37642fd8226 0x259a1fac0cf15b2)) (q (w 0x206c15984db849e 0x140e0e6886f1192 0x29a2a5c673117d 0x1e4c2a586e30d3e) (w 0xbf41fa87090a06 0x1c9a11ec23d0b12 0xcd440142fd82f2 0xa9414981c7056a))) (q (q (w 0x444781ff0a82 0x1cb41094335850a 0x247445388010336 0xda21fac0cf050a) (w 0x152e23b853b0192 0xd5c4e182b5039a 0x69410c83070426 0xfd42a088cf123a)) (q (w 0x41428adb066a 0x1e6a10cc33d019e 0x1e64183c79d112a 0xfd22a8c00107eb) (w 0x866000823d0432 0x1eb411eca2b0ffd 0xbcc3d743f5819e 0x163614282a5111e)))) (q (q (q (w 0x4240818a2b0d1d 0xb241cf45d58da2 0x17522edc285123a 0x1ca22eac8cf034a) (w 0x17540f580d31452 0x1504152858d0bb6 0x1624067828507ea 0xfd62d489d283d7)) (q (w 0x1e643c485d58f36 0x71c2f541eb83d6 0x66c4d889830e5a 0x33c40081ff0f5a) (w 0x1eac3d8419b850a 0x1c2a09dc13b05e6 0x1ca410980d30da2 0x12142b941ff8f62))) (q (q (w 0x69409d81ff0bcf 0x150446782a5123a 0x4ee06782850336 0x1e740cdc5a713a5) (w 0x7ac09d87990f12 0x8da09dc0010432 0xa4c3fc41eb8002 0x1c6a0ffc3330faa)) (q (w 0x7ac073821982fa 0x5e439c41eb8002 0x7ae0f58001046f 0xa4c0d281e5133d) (w 0x39c1718a6b119e 0x70a0f2c541050a 0x223c05b871d02d6 0x20bc08740b783ca))))))) (q (q (q (q (q (q (w 0x71c15a81ff0486 0xa842a082850526 0x71c31141c381c6 0x1a3c1b482b50a76) (w 0x17ae08687d506d6 0x158428084ff1489 0x20c418985910a42 0x19b433986930dc6)) (q (w 0xd743898703086e 0x103412989428be7 0x13e41b683bd03ea 0x11c455688890e92) (w 0x1d3a2fcc74b0e9a 0x9ec57b83c9070a 0x156c0fa84ab087e 0x17cc0b585f90c17))) (q (q (w 0x72c02a80470612 0x67c2f5810f1386 0x70c48087bd0316 0x3cc05b80e301d6) (w 0x150419e82850276 0x2de2c481eb03ca 0xcec296836b1205 0x176c0ff80e301d6)) (q (w 0x27444cf82b90396 0xcf41428589016e 0x232a05bc1eb0a82 0xda415a853b038e) (w 0x4343ea86a706d6 0xda62d689d282d7 0xb440548a4912b1 0xef40fa831f04f6)))) (q (q (q (w 0x2ab444487db06da 0x1fc2054c18b08e2 0xd5c3f380a90c16 0x270c0e58055008e) (w 0x1ef40cf816b021e 0x150414281c31202 0x11e07980eb01c6 0x1a9c480819f0425)) (q (w 0x267c15c81cb0526 0xcd407180eb008e 0xa1409d81e5016e 0x2a60f58541067a) (w 0x4243a381690025 0x233c0d281070206 0x14ec2ba89d2816f 0xa9456d854108ee))) (q (q (w 0xecc1ce41e5850a 0x156c0fa84ab1162 0x150408780c903ca 0xbb418f899b0d0e) (w 0xac43ea85f50596 0x24741528541067a 0x2a405b88cf050a 0x21342a540b783d6)) (q (w 0x270c15a81c7039a 0x233c15281a5016e 0x7ac2a0828515b6 0x42407483de816f) (w 0x28c3ea41a5817e 0xbb41af40a38562 0x253c05182b5038e 0x2fc0d280ed12a6))))) (q (q (q (q (w 0x7ac2a08285016e 0x3841ef40a38152 0x98429d40b781d2 0x3b40cf84770186) (w 0xbb44a989010f7a 0x72c2ed80b706be 0x28c436899f0572 0x7ac2a082850b12)) (q (w 0x42407640b78152 0x17d20d2c0bf0012 0x10fa0f2c2a505da 0x12442ad81f7076e) (w 0x14ec2c989d28427 0x30c401821308ee 0x84e2a0828501c2 0x7da130c3450571))) (q (q (w 0x8b41098261004a 0xb2c176820f043e 0x267c0f2886d0542 0xa1419e89d10a82) (w 0x83c4b086a68427 0x1ef40cf84770bae 0x79410989531202 0x27444cf82b90396)) (q (w 0x2a405b80a310da 0xa1419e81eb0a82 0x2ae418a85cc8147 0x2bf43f68859079e) (w 0xa8c0c5819f0f72 0x1a4c34e86e30626 0x10dc33686710ce6 0xe40e589831002)))) (q (q (q (w 0x1d4411e80e30f8a 0xa140ed80f302ae 0xbcc3de87e31012 0xa143df40a98002) (w 0x55e0cf87b8816f 0x72c15c82b30a5e 0x2a405b80e30f8a 0x43d682f31012)) (q (w 0x21643d340a9850a 0x1b8c2c884f70956 0x14c18484370ce6 0x3cc34689c30396) (w 0x270c2f5810e816f 0x150414280b70f72 0x270c08740b7833e 0x2dc023816b0f72))) (q (q (w 0xa140e18901033e 0x3ac07180e70a82 0x24040ab868c808f 0x267c15c82930396) (w 0x38c075804713a2 0x4ec05485410b1a 0x1ffa023c0a3050a 0x6943e280e909c2)) (q (w 0x43d6823d017e 0x15cc3dc88908153 0x3043e240b785e2 0xacc10781cb05ae) (w 0xb243dc85291122 0x2dc48d8901033e 0x43d6823d0152 0x29fc39440a9850a)))))) (q (q (q (q (q (w 0x15cc3dc8a5e816f 0x150414282a5123a 0x5ae14285e682af 0x3b408c85590d1d) (w 0x2fc0d2816b12a6 0x2a42a080b702ae 0x30c481820e816f 0x1ef4346819f08ee)) (q (w 0x7944af89531202 0x72c4cf89d110da 0xa1405485410572 0x5ac3fc82c881db) (w 0x2a42a080b701da 0x4ec14280a3008e 0x28e181879a808f 0x11c05187d50fd5))) (q (q (w 0x1e4c1888a948153 0x4243c7864f0e86 0x44c2a082af020e 0x40238799016f) (w 0x1e642a082b50a6e 0x3b605480470002 0x55e0e382830f35 0xc12076c04701da)) (q (w 0xad414580a3112a 0x55c00087990a82 0x11c05480ed0f3a 0x24c0a240a3867a) (w 0x42c3ea815b0d7a 0x11c0b98743021a 0x14dc05b40938146 0x1e642a08093056a)))) (q (q (q (w 0x20b2049c001008e 0x2564228879b0b46 0x4ec04980a98f3a 0x3cc00080470f32) (w 0x1b8c1e740938146 0x2de33886730d3a 0x2a407980ed886e 0x24c0de81cd0f26)) (q (w 0x402387990276 0x2bca049c0a301e6 0x464077843f0062 0x11c3cc85410ab6) (w 0x24e04980bf0002 0x73418380ed0f25 0x1e640798093037a 0x1d7a049c001008e))) (q (q (w 0x14dc159881b09b6 0x44a051c5410572 0x2a654a878f055e 0x28c3c983090a82) (w 0x402387990b12 0x1e72076c0930566 0x24c02380ed0fea 0x4ee21d870e81db)) (q (w 0x258c2ad88570225 0x1e640de87930a82 0x11c07681cd0002 0x1f040b3849e8227) (w 0x7343e48793037a 0x243c00a85bc82af 0x16d414682110d7a 0x3e40548309056e))))) (q (q (q (q (w 0x55c157870901ea 0x1e642a0878b0226 0x1e4c0e580930002 0x154402380ed039a) (w 0x24e02382fd008e 0x1e2400085d50f31 0x249a023c0470126 0x4143e240938346)) (q (w 0x1641d540a98202 0x40613a86fa81db 0x2862089c4630de1 0x283a0abc959019e) (w 0xe2455b406d80da 0xc044b9416787f2 0x70e276820e834b 0x2bec4c68927041d))) (q (q (w 0x7cc0fb824105da 0x7ae0d3808903cb 0x23da109c76f0915 0x210423e421f9082) (w 0x1cf2130c8f7047b 0x210c23e427b82f2 0xa8e0bc87308543 0x7c20f2c1a703c9)) (q (w 0x7ca158c1c904d6 0x2d6433a42d1837a 0x122c019876e85e3 0x91459342f3891a) (w 0xf241c283bc860b 0x12ac1228af714aa 0x1d40e788a10732 0xa1c0cf820e839f)))) (q (q (q (w 0xa4c0cfc2a50556 0x219c29485568557 0x73c34643078b52 0x1ca43d3880910c6) (w 0x114422c847f060e 0x62c1684307912a 0x1d62168c66b074a 0x148452243158656)) (q (w 0xfe4324840e866b 0x44e2328112868b 0x1f944e680ed05a1 0x260433889210716) (w 0xc3c11440ed8fb2 0xa7c0cb8199014a 0x18c436e86690c2a 0x1ffa052c43113be))) (q (q (w 0x4142f741978002 0x28e0e680a2820b 0x10c444481370cc1 0x6661c88434826f) (w 0x193a114c8a50c19 0x150423a835f839a 0x16d2029c053070b 0x22cc34743a58faa)) (q (w 0xf7e295848c8757 0x232415985971035 0x41c1564477839a 0xec35289de893f) (w 0x201407683b90cda 0x3b63f283a106e2 0x5cc076813b0fb1 0xabc3ec40ed8222))))))))) (q (q (q (q (q (q (q (q (w 0x28c07687ee8957 0x3b60cb8047093e 0x10c421c8a250429 0x192441f8811113a) (w 0x105c1c589150c96 0x12ac10ac47106e2 0x3b424f84770fde 0x4443f280470a82)) (q (w 0x204c21b40ed832e 0x10e6001876b081e 0x136e1b888331009 0x3b4270c17d0e39) (w 0x14a640983a881db 0x41c08483850e99 0x13d21c2c541055e 0x122c1b283e900fa))) (q (q (w 0x25e429b828d091a 0x14be19e85ac8a5b 0x68c296883d0559 0x3b424f852f0bae) (w 0x42c086868e81db 0x3b607684e0893f 0x56e220815b0291 0x52a220c4ff10c1)) (q (w 0x9be137834f077e 0xd3c15f81c71651 0xd44015826e877f 0xe92015c3bf02b6) (w 0x1cb20adc32304aa 0x1f1212ac1cd1652 0x105c0f4426f851a 0x14b607687ae83d3)))) (q (q (q (w 0x14be08d82490cbd 0x1bf22a5c4ff0d7d 0x11f40b884511246 0x39421d83bf0fb2) (w 0x41c0f087531166 0xfc43543bf8206 0x1cea2a8c9dd0752 0x20fc33e8449077e)) (q (w 0x3cc21b866d1022 0x1c740cb852d008e 0x201429083fa877f 0x12ce27c84b30716) (w 0x150405187ef0956 0x20dc38e83bf0b4e 0x65c29680ed0002 0x42c015868e877f))) (q (q (w 0x1d4a015c8710646 0x116439d802b02da 0x354079895908a2 0xae023852d077e) (w 0x19cc34e86e3014d 0x1d4c52684ab8ce2 0xac051815b0fde 0x441b81750e76)) (q (w 0x65c29685a7077e 0xd34203402b81da 0xf5c23640ed897e 0xefe19982bc82b7) (w 0xd7a1ebc18b15dd 0x28c086835f8a82 0x14b619b8850880f 0x65a18fc32f063d))))) (q (q (q (q (w 0x972015c02b13a6 0xafc3164017802e 0x97615f835a832f 0x65c194826906b1) (w 0x1d7c1d981f4832f 0x112c3f74329839a 0xe4c1c88b1a865f 0x58c13788c88ab3)) (q (w 0x136c09083b884df 0x272c2d7412186e2 0x40c13744db839a 0x48426d87ec84df) (w 0x136e2c48001020e 0x48402c80f305a1 0x2c62090c3710772 0x16bc0768add04de))) (q (q (w 0x4843f68547039a 0x136c3a881690e72 0x10f400087d70b12 0x410a87ec8243) (w 0xb460818b1884df 0x5e439c826f08ee 0x10f40908801106e 0x43eb871b008e)) (q (w 0x9be53e87388243 0x33c1dcc8d113b9 0x68c13881ee88ef 0x10ca26dc0830fc2) (w 0xaca2b9c38b0956 0x73459c83db049e 0x20042b987ed0aeb 0x1c6c2c481070b1b)))) (q (q (q (w 0xcf42d745938002 0xb442c645a78b12 0x164c3a881690e72 0x1c6c3eb843d0b12) (w 0xa3458c42d18002 0x1d422c6c107107a 0x1ce42c6859382e6 0xb44400883702f2)) (q (w 0x1f8c000871b087a 0x1f12090c0010242 0xff40b180df065a 0x1a6413782d1820e) (w 0x6f423884f90936 0x41c28189cb0fda 0x562137c0010b12 0x66452583930476))) (q (q (w 0x21dc3ad8859079e 0x19b40ed847109f2 0x19cc37186710d3a 0x3b412a4159886e) (w 0x5643f68547039a 0x76e00087c301e6 0x222421783790339 0x7bc36e818b107e)) (q (w 0x72c184834d10b2 0x2af440380fb0f66 0x11c425581590f8a 0xff43f680cf01be) (w 0x1ce40ed850302c6 0x11c137875102d2 0x1eb42c480890f86 0x14720cec0010b4e)))))) (q (q (q (q (q (w 0x16242d741db883a 0x7cc29387ec83df 0x1b8c39681a915de 0x10dc33886730d3a) (w 0x8ee000808901e6 0x16142dd85310125 0x1154010843084ab 0x8643f883f053a)) (q (w 0x9be1fe81631565 0x198444e8821014d 0x214c13787390892 0x42c485030fda) (w 0x6743f1823b03de 0x164a0cec001008e 0x8ee00081ef820e 0xa343e28163046d))) (q (q (w 0x200419b883d0f66 0x441b823b0b26 0x438d8121033a 0x6762e483468243) (w 0x83a11dc3750c4d 0x292135c27104d6 0x8ec2928523026e 0x3b40fa40a58502)) (q (w 0x1d4413a85b2826f 0xbec0bd816d0df6 0x5d439c817d0f5a 0x486000802b0242) (w 0x7be06781ef07f9 0x10e41d7803f0751 0xdc447b8419007f 0xcb6001876a8477)))) (q (q (q (w 0x201a1d7c45d0ed1 0x1dac2ac84fb07f6 0xec21fdc45708a6 0x10662a185090672) (w 0x18ea24dc0f307f9 0x18e417c82e90472 0x1ce416885928473 0x149e000871b02f2)) (q (w 0x2a322c6c1690e71 0x169e44f846d082a 0x149c2dac6430f59 0x5f409080010056) (w 0x277c2a9829e8a4f 0x15fa2a9c87f107e 0x7ee275837d03f6 0x409085270b69))) (q (q (w 0x8ec37b41218056 0x41c0518ad90fa2 0x48401585a3008e 0x2484336883f019e) (w 0x1c5211dc4370ce2 0xd74090823b11a6 0xe5c57b881a8477 0xd43ea8767056a)) (q (w 0x1aec0408af30342 0x7343b1810b164e 0x8ec15787150146 0x11c148847902b2) (w 0x1abc1ae802b0b46 0x4842a084370ce2 0x2b6405186f68103 0x19c434e8107014e))))) (q (q (q (q (w 0xc1211dc6730dc6 0x73459c83db0216 0x195435d43058146 0xf3c086810b037a) (w 0x21c18287150956 0x1c8c373885f087e 0x11c14880810476 0x33c01581210b46)) (q (w 0x19cc37186710d3a 0xe3421c4081886e 0x89420b8371122a 0x46a112c4790e92) (w 0x20c259874b070a 0xabc3748749044a 0x33c1ae85410102 0x2484336883f008e))) (q (q (w 0x10dc0b9817f0ce2 0x20438142258242 0x2060bf8173044a 0x105c23e8429007d) (w 0x20438582490f46 0x19c440889210cfa 0xac09085a9086e 0xfe02380cf06ba)) (q (w 0x10c219817f0475 0x20606781510d4a 0x1d2425980a30e99 0x150404082af044b) (w 0x28c38a408181e6 0x1a7437183cf0102 0x10421986710ce6 0x168c0b986a50086)))) (q (q (q (w 0x3cc023802b0242 0x15cc3d14081807e 0x150405182af0f4e 0x3cc04083058e16) (w 0x4842d185a9007e 0xe143a5403f8056 0x41c3a484b306e2 0x9c455a86b88103)) (q (w 0x1ccc37b816301be 0x89411d83a50146 0x150415780810956 0x12cc4b887148103) (w 0x1c5211dc711087e 0x2bcc57781bd079e 0x1aec03c80ab0062 0x1c5203cc10d0216))) (q (q (w 0x8ec03c85030956 0x20438087030dce 0x19cc37186710d3a 0x4842d1817f02e6) (w 0x256422c84510056 0x10dc336883f0862 0x14c0514079807e 0x257425987a709a6)) (q (w 0x1c2c2a082af0f46 0x10dc336883f00f2 0xac09085a30b52 0x5fc37b4053807e) (w 0xac2d180a315b2 0x8744bc40798242 0x37c35c8081956a 0xe94399816300f2))))))) (q (q (q (q (q (q (w 0x48401585a30146 0xa3432e894280f3 0x14bc345841d04ce 0x1a2a133c1631446) (w 0x58c13380df0102 0x13e42b9872f074a 0x1504157817900f2 0x168c15782250242)) (q (w 0x20609085410056 0x1aec58f81290295 0x7dc05a81a1083e 0x21c047827100da) (w 0xe94181817f0dce 0x20438087030476 0x5cc0bc81210056 0x3cc182805301e6))) (q (q (w 0x4842d185a900a6 0x5fc37f40538056 0x5cc3aa810715b2 0xac2d1882b019e) (w 0x13b412a406d8242 0xc0c22889170103 0x1e41d28825042a 0x1b40b98755020e)) (q (w 0xabc3ed81790e7a 0x11c415871f0a82 0x48401585a300a6 0x136c4df86a680db) (w 0xe9406f808f04e2 0x1d5408d81630dfe 0xeb40b9805902fe 0x201448b86711242)))) (q (q (q (w 0x28c3f8838b042a 0x5e439e806d01e6 0x150415787db082e 0x11c029882b0e3e) (w 0x14e090802b0b46 0x23454d81bb0561 0x51c2bd83030506 0xebc585812d0292)) (q (w 0x1b6043874f163e 0xe8403cc43f10bd 0x209c38242158222 0x5f4029422586c2) (w 0x28c05387a68477 0x2274410843701e6 0xc405542559022 0x4340858aef0d1a))) (q (q (w 0x662055c0870a06 0x24fc0ac82170a42 0x1d1405587a709f2 0x1e7c0bd816d0dde) (w 0x8543d181750e52 0x114c22b84510d52 0x168c12a8661085e 0x14c06a81210b52)) (q (w 0x10dc33986e3008e 0xac000823b106e 0x954330842f08d6 0x168c11d8001106e) (w 0x354090802b0b52 0x1e920acc04700a6 0x230418183790102 0x1d143d383a50956))))) (q (q (q (q (w 0x3cc07c80f70146 0x114422b845302b2 0x9543308431085e 0x1ca43cf80d50b46) (w 0x14c000883702ea 0x8ec01585a9008e 0x274c090402b8242 0x24842a840538056)) (q (w 0xdc43368671107e 0x56601589d28103 0xcc20cccb1d0bd1 0x160458f84ed08ca) (w 0x8ee2b382830b06 0x11945858b1f03f5 0x8ec19c8aab08c6 0x11743b6423b8a7a))) (q (q (w 0x64c1b8888484ab 0xac64e4843284cf 0x1cca182c883085d 0xce6397833195fe) (w 0xeb612888b91295 0x21dc32d85610ab1 0x11c421b84350cda 0x10dc07980a6875f)) (q (w 0x29e408889d1042 0x148c14085590945 0x118e021854a8873 0x87e228821f08d9) (w 0x20fc3b5867f08f9 0x10cc1c6886b0006 0xdc420b83450102 0x8f611e842e89a7)))) (q (q (q (w 0x1b3a26dc70d0415 0x1494133452789ca 0x10244f042679112 0x1562297c5670b3a) (w 0x1e4a2a5c4331496 0x14d406645518966 0x1c2a066c36b0a6e 0x14d64e985a9055e)) (q (w 0x16fc21b80fb0301 0x1843b580810bc2 0xd1422c806300ba 0x113c26982610772) (w 0x1e8c20b835d0f4a 0x249c51a848880c3 0x58407f812909da 0x11d4285840b0812))) (q (q (w 0x92c4a54161820e 0x8f20c0c50f073a 0x602125c0d908b2 0xccc4b3416182c2) (w 0x5840eb8a9f0566 0x15ac5364161820e 0x292c003444f8a66 0x2484371890713ba)) (q (w 0x292a2b9c6710ce6 0x1a0433e801d1042 0x1b14001876b08fa 0x105c0b380d10ae6) (w 0x8bc01181b2803b 0xdb40a78585091a 0x7411e83b908a2 0x6042858283089e)))))) (q (q (q (q (q (w 0x11d408d805910fa 0x76553816109ee 0x10042ae81710ddd 0x1b4408481810816) (w 0x259c54f4181954e 0x37c0d9868d0406 0x100623a82f301ca 0x5843a281810039)) (q (w 0x92c394840106ba 0x1e9c3b98061154e 0x14d441587a30966 0x16a4414870b0f12) (w 0x276a00ec15913a6 0x116423f872901ce 0x1e8c3d2826108a2 0xe7c54f860480c3))) (q (q (w 0x1d744cd86d112ce 0x2bfc0308aa7050a 0x1e8a030c5a91052 0x1e9c2598181855e) (w 0x16a4385801d00c2 0x15044e9882b02b2 0x18638c8582803b 0x256433984510dc6)) (q (w 0x144c2364401886e 0x1a5433f81e70d9e 0x199441f85ff0c2a 0x35421781150cd2) (w 0x287436e444f8326 0x157c272858b0dca 0x113c22885830b0e 0x279a289c0d50802)))) (q (q (q (w 0x11b40df85630ade 0xf3c49f88591496 0x20fc44e88210cfe 0x14d627c842f0cc2) (w 0x22222aec5a90aad 0xbc421b456f8a4a 0x64c1b8826685e3 0x247c13f825884cf)) (q (w 0x15ce2ff861503ce 0x199430a86950d9d 0x1a4c293459d8cd2 0x19d433685870c2a) (w 0x149e4ac843708a2 0x16f430385010a25 0x149413f86450cde 0x185434a891f053e))) (q (q (w 0x3e40c986690cca 0x149606a852701ea 0x14941ea84ff0a25 0x144e06a85270f3e) (w 0x74c19982010951 0x3cc39487a70506 0x11241ea83870722 0x20443338433086e)) (q (w 0xb6414f860d0c26 0x1e7c3b981930a26 0x3540ac816d0e8a 0x1e9a100c3f5003a) (w 0x1b8c553855f127e 0x114433984f70b06 0x3544ac84370802 0x50c094880a8723))))) (q (q (q (q (w 0xedc5808a35013a 0x2c8c4ff843f076a 0x2a7c1f385550916 0x15dc2b485311536) (w 0x89c10e80b48287 0x122c1da83b71602 0xe2c3d185550912 0x5ec37781430f4e)) (q (w 0x11442bb85b9070e 0x5b43a282910222 0x138a0a1c53101aa 0xffc09487a314ba) (w 0x5940af84a30716 0x74c12087290f4e 0xaf405081750dde 0x1f5410789ff02f6))) (q (q (w 0x50c2c384ed09d6 0x14cc2af85690ad6 0xe44079816d0e8a 0x18d40c885728143) (w 0x173c0ad81298d7e 0x2044357867f022a 0x1984332883f0a6a 0x16e4217823d0cd2)) (q (w 0x160c2c0845109ca 0xe4407c80f50142 0x5640b6879f0ee6 0x8043d2801d01aa) (w 0x16c59a40a187ea 0x50e06a82f10452 0x90423383ff14b5 0x3cc15e816502be)))) (q (q (q (w 0x8cc199809b0286 0x5d437787290506 0x1dcc299856902f6 0x5b43a285890f3e) (w 0xa0c495439185b2 0x63430a86db0466 0x2564434866901f2 0x1e7c228857d085e)) (q (w 0x1aaa200c2d901aa 0x13e425985170aa6 0x2a9c05887a704a6 0x4b44ff840907fe) (w 0x3d40b2815f0282 0x26c0a180f301f2 0x1bbc39482830466 0x13ac0bd87d502ea))) (q (q (w 0x10042bf84e509da 0x1e9405082d90722 0x1d143cf87730402 0x7406a815902da) (w 0x244436740a187ea 0x20fc34986e30862 0x19cc02f805b0c2a 0x10dc17886750cda)) (q (w 0x16dc30d414381aa 0x86c13f837905c2 0xa7c48f84310d9e 0x1b7430a883f0d26) (w 0x8060c980d50dca 0x1e9c10dc4f7025d 0x14c42af893f0b16 0x148c49986b48467)))))))) (q (q (q (q (q (w 0x13fc209858b0a2a 0x64c06a859d07aa 0xfcc23342e18286 0x57c333812d07aa) (w 0xccc04d861302ca 0x161416c8283053e 0x113c22882e109ca 0x3e407a82010466)) (q (w 0x1e7c0c9814301e6 0x5ec37787290b12 0x5b43a281750ee6 0xfd400e80d502b2) (w 0x49e2ef81268287 0x2f431b829b0586 0x10c422a837b0502 0x19402f805b107e))) (q (q (w 0x115c22986750cda 0x256421b82f10452 0x10c2100c0d502da 0x8cc36e883f11ca) (w 0x28fa119c5310ae2 0x1afc2ff894b0322 0xe1c33481150f4e 0x10bc11e853507e6)) (q (w 0x1dcc22882550b72 0x3540ac816d0f3e 0x3e41fa81750e52 0x137a161c01d01ea) (w 0x17b423585231072 0x17fc30a8573123e 0x158c11a831685c3 0x24fc1e788590a2e)))) (q (q (q (w 0x1dac5a0862b09f2 0x1b9421985cf000e 0x1e7c33a86a10d6a 0x1daa003c45308ae) (w 0x11ac4db87b702ce 0x45400382e10322 0x5b4217843108ae 0x80407a80f901aa)) (q (w 0x4a2003c79f02ea 0x8f429a815b022a 0x3d407c80d502da 0x64417041158866) (w 0x4543b589b700be 0x1abc33f84330b9e 0x1984332883f1022 0x80407c80070cd2))) (q (q (w 0x2b02003c79f02ea 0x12cc16287a300f6 0x2b405887a70482 0x119c20483ff154e) (w 0x57c0a0812d027e 0xc0c199809b02ca 0x1c27285850506 0x80407982330586)) (q (w 0x5ec37781430f4a 0x1d1405081750e52 0x1e7c3b9858902da 0x56400e80d50522) (w 0x2ae43d3400787ea 0xcfc30885090d2a 0xb641418303053e 0x10bc39484510b06))))) (q (q (q (q (w 0x21a4272859d0892 0x15fa050c5670326 0x554228847b09d6 0x159c0b689590e8a) (w 0x21a41f38aea822b 0x11ec275857f0253 0x45407b874502aa 0x1ec42b380a10f4a)) (q (w 0xfd43b980071056 0x1e0ac801d01aa 0x24fc2c58abf0f4d 0x28621b86730dc6) (w 0x11442bc82a70855 0x33c06985e4822b 0x1614375814a81a7 0x10844ff8569025a))) (q (q (w 0x273c480413f883e 0x1a3404b813f015a 0x38e4f480eb01c6 0x158c05e81270c6d) (w 0x28422a837b0a46 0x115c22980e308f2 0x1e7c4ac843108a2 0x5ec377816d0e8a)) (q (w 0x16c02f80590cea 0x10dc336883f1256 0x1dcc17880650f46 0x564069817508fe) (w 0x1e244e9801d1056 0x1a3202fc3f5000e 0x1e9c39481d711d6 0x6b43d2869b02ea)))) (q (q (w 0xbb40de890112a6 0x267c15c83090faa 0x17c079828513a2 0x1e2400e816d0e8a) (w 0x274c41583f5000e 0x15743d440078a82 0xdc44434007800e 0x1e2a08006803b)) (w 0x1dcc2688a590f45 0x5f800e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,1842008535035191302),(2,7674633757517367353480),(3,139104931872832),(6,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,9445602264382564458653),(13,140750441750685),(14,3984965149814424150036),(16,8458012414493703604840307800293382),(21,141298586435688),(31,77679719481752272075161621),(35,92915846938676),(37,113263121064073),(38,1139548705978130582),(41,11342266472),(42,135253286338695),(47,9335174003168640180288),(48,115461861645694490096164974),(52,12618906069084391374855),(54,23478191408349550111613319958184421915158813745176),(60,16711745688),(64,6957128968776649368646289719836725),(73,1139536614974136489),(74,515044717905901143068024832132),(79,59848285179034901876375687),(80,75264081744557380731404310),(81,1144051210053296278),(82,1416241617112281738822685307722948078045659142),(83,227057674813543),(84,9150301217023463555192),(85,345768926312821549659697365856907764572224),(91,1544804498156609574),(93,1441256896803119152),(102,68612407034893260104450180),(110,98967322140813),(118,9482734445509794406566),(127,8191138089630874968214),(128,9150454352606141546512),(130,1134994527540666500),(137,9408956492908697215096),(138,12544943534330454253789),(144,136350784110696),(148,5192923331761277651512534074040340),(151,136905171460322),(155,9482734445509257511048),(157,1121506819476496534),(158,5213210680428524234620062724587655),(166,272378244514577812723161440294),(171,103366240469014),(172,136900539924584),(173,106398091167263344497852422),(176,42208120932367184242581680141743923353),(177,761194658957279365),(181,1107991623890280617),(183,9445872506202152607909),(192,9187586539779074359360),(193,22951895119),(194,130857387729071),(195,9224227824150619873437),(196,12101532526851450544135),(199,684616416888258584),(202,2251609940124593074095894045409286),(203,1153061705292783773),(204,67793203913524190380290164355714531390),(205,17114800321),(206,32644834412686027782586416),(207,846776247426293908),(210,1139510222534189209),(213,99517413433477),(219,6678405983748827086872),(225,1139541013222080686),(226,1324114368627269638),(231,76775312968222233708257412),(237,1657385142991585297),(240,1134991228871524484),(242,1139536611954204808),(244,6912966729),(245,9335083936124767641753),(246,1035925232752582793),(247,9150346253017656336405),(253,9445872502353862172873),(254,76473302878739515617616004),(255,860287045972779165),(256,30225580699296781146726422),(259,252564251418715710793019604996),(261,140200686117036),(262,17614299415390924500222966156736258054),(263,12483674284),(265,8449626709239144939652),(266,16710705177),(267,7464199112388218563836118896836674),(268,136349643374657),(269,136904701657199),(271,121502813519945),(274,548917),(276,2531350),(281,5213205741667640392170106914340884),(283,136349911810113),(284,1153060605781155999),(285,42540468506039163069067458948919132184),(286,6174613524),(287,68916889154720540321357977),(292,1121506819476496532),(293,4899381277),(294,42706622005503510258245897317747163281),(298,9335047910077265846336),(299,127006345101462),(300,1783483730447704105),(301,16912678943),(302,1153027619291512989),(303,9298190461721243885704),(304,6778749001),(307,3837377671029682675732),(309,102266461036689),(311,74959636522753186864349304),(315,1328598175166021636),(316,1108012517094375559),(317,139648446742593),(321,139100905914525),(324,7305671841799350550630),(329,103915996954781),(330,1135033015347019972),(336,6174613574),(337,125354795368513),(341,815247201408360596),(342,16912728129),(343,136905708085401),(344,468418346611163144),(345,12752044182),(349,135252682383510),(351,106115557081245),(352,13135613061535890161741),(355,1720513058311422079),(356,1107991623152009366),(358,66498963570875804693971084),(360,9150346256318674968696),(362,109961766568001),(369,139100368904345),(370,1031430430090764457),(371,1148557008569901237),(373,139100369043604),(374,139100905971886),(376,13745371906056),(377,1031448572904898709),(382,98966516015156),(386,414360306131959828),(387,5132066192779624861031496669700160),(390,1148522370530853014),(393,210015244214303),(394,9408965514402811355295),(396,945882303675257345175426809886),(398,140750441808029),(399,140200551784613),(403,1148557007965921468),(404,8523413694880100516009),(406,32039965665502441481871366),(407,140754401828966),(408,9187383858004633632796),(410,484582529526044505097337471571690489495588),(412,9187181194368711720988),(417,17614360255191490719705165482711916583),(418,572014332582895684),(420,115463779539564121110781972),(427,17114325164),(430,548888),(431,9187519004479516385414),(433,1720444881006469171),(434,108311694327940),(435,109411205955716),(436,139654890201280),(437,124804368744580),(441,86871888109598),(448,140754200109209),(449,112163609419908),(450,75264081640988884899512350),(455,127006345150633),(458,139101174472878),(462,113263121064070),(463,9372053980518049562772),(465,1153061709319479477),(466,1121490876557942934),(467,9445872501802294223016),(469,76170296390356139490033798),(470,42208039777967550924590519172675657878),(471,172881721430971722681461546602660012113924),(472,9445881522749001547966),(476,468414497984512008),(477,10920940892388331790341),(479,9076599821217180147862),(480,135255165485222),(483,15053020595190753755202),(485,112709740839044),(487,14094924830806664601638),(488,113809252466820),(491,127004935520293),(492,140750441906321),(493,1144041314314469545),(495,135805055565988),(496,9445872497403912134830),(502,7969898755737141846056),(506,16980582593),(508,227057674608713),(509,8275485593014081814252195051356164),(510,1116985626589315220),(515,76775977064533432110227615),(519,1477237857684365380),(524,9445881522747994398879),(531,14631461010),(534,1387199398966370324),(538,4058752127208773959702),(540,2576128494085251255779407616696324),(544,2576140874392338474293128824471596),(545,106115355779217),(546,1878068120997552154),(548,22817447965),(549,17181909223),(554,841829452516177347846678298628),(560,65893984345899656180539525),(561,2576140873182748549373845620015108),(569,9408979025202096021672),(571,671093523982352392),(574,23623073865),(578,1107991623152033961),(579,869299194305134737),(588,1724939137671037008),(589,1116985626589298711),(590,20737392660),(591,138549136646276),(597,1544817144083841127),(601,69825968529481),(607,106115355779241),(612,9335115471767049961629),(617,314468810350084048528062455829),(621,1148557008569901247),(622,104464947339399),(624,16912678977),(628,9408830375624443101208),(633,130307430383788),(634,1135037411916849288),(638,2251609940426824538008949281472556),(641,139653480259734),(642,9372085499664435216408),(646,131407076245678),(647,139654017433774),(652,69218124462923470450450568),(660,12654934852911363571780),(662,1148554806123815065),(663,9445881522749001294014),(668,107598235332395619655786537),(677,63477573697284201152141425388923535364),(678,12101532543344930529348),(680,8486312991665288716340),(684,262474421489111940856354586628),(686,139104933036225),(690,981897982156251301),(695,3837377668280769347604),(698,1144041314314428566),(710,136349911810079),(713,136350046027841),(716,11363748327897606561812),(717,9408979025203304448222),(718,103064911087296948547690516),(719,1153061707238858905),(723,8377581058888311992134469778128940),(728,178283313818643190094904737796),(729,106115489988767),(732,6174588948),(734,1823994134176776196),(735,1842008532686258180),(736,8781690619463803961513),(737,27985149972),(738,1126004373065261210),(739,1139536614974202029),(741,1531363521752711221),(743,1657384043480211527),(744,3350793),(745,1040433780048076967),(747,140199276650646),(748,1106912743459423043588),(750,3547417),(753,11363487112520941248532),(760,63473212927223818551347450760047116292),(765,3481897),(767,3547433),(768,1031430429688012936),(769,13577290084189959888937),(771,1819512527466643500),(772,14942340130748496445506),(775,30527775292244086959185958),(778,3547445),(779,76473782489603824013254804),(780,140750441906335),(782,138553096519884),(784,138550545940501),(786,77380661434359819338760350),(793,3547457),(796,1153027620096778399),(798,140204712665257),(799,1148557006153883817),(800,140750441906345),(801,140754468479145),(806,3449161),(808,3514697),(811,1031432078955454612),(817,4698054685),(819,3514709),(823,13134550210374361489413),(825,3514711),(827,14905446628856040955950),(828,756685010740740136),(829,1026900988382969956),(834,3514721),(836,13134550210374361751588),(837,900800198816596040),(838,864771401797632064),(839,138548264091780),(841,3416421),(842,3481957),(843,972888030967963781),(846,3481959),(849,32946918338680239438708780),(850,1955489992997716795398),(851,1143994578694602878),(855,3481969),(856,118757524684933),(859,76473302878760408888573976),(860,1035908187637710950),(861,684627416702812184),(863,252563344724350999821138575364),(870,8818579617206003556502),(871,881506399244266231986032812052),(873,126034354072493372836585513),(874,1134992872366907445),(876,3137877),(877,51177427936563469212387987541813526534),(888,1117012568181407864),(892,98966516727829),(902,1148557008569901229),(913,1026919681288339477),(918,1116976830361927800),(923,626473226154834526316583354513),(927,77380587534779238151594132),(939,127005539819679),(942,1031423832416788613),(943,127008761233577),(944,9408965504507206557855),(946,1139516820744937641),(949,1837526928325197890),(960,1040457421158785193),(966,9445872513899271258316),(971,9334809190150560874524),(976,11363649242107861958661),(986,1031423831812767891),(987,247610980104290664207699984388),(988,12953575596),(990,125906699329705),(992,1035937877538168884),(994,1116972980930379896),(998,5866749245605119295512),(1002,12819202207),(1008,94569141362841),(1022,972863841443692691),(1026,22952075337),(1027,22952075343),(1028,846776247090651269),(1030,1607845547359404080),(1031,869294245831483545),(1032,3383639),(1035,131401304367238),(1036,62870636653083719776714888),(1037,130857387319462),(1038,8707854093673433071668),(1039,9335178527112722489501),(1040,3383679),(1041,12544812889798481444884),(1045,141303955308608),(1050,761192459732680825),(1051,141295700869184),(1053,140198873915542),(1054,140199679221910),(1055,3416405),(1058,127004935635091),(1059,1153061709319864508),(1060,4462669911486872341406305521672332),(1061,19948382936384840604368900),(1064,1121500772766572697),(1065,1157531218448949383),(1066,636377954103435395162094731390),(1067,8006697660043565269044),(1068,210015244574782),(1069,3137905),(1070,13614192579538177507398),(1071,2040024),(1072,262470492037476332793191841836),(1073,103366241001619),(1074,7674633752018869649544),(1077,6896281739058151410905390025973766),(1078,127005741097110),(1082,3383447),(1087,3416373),(1088,1153061709319749791),(1092,3837377684774584614932),(1093,1026904286045216792),(1094,130857387475113),(1095,139100368904340),(1098,17114833145),(1099,1153060605445120093),(1101,8120729620),(1102,3383655),(1103,210015244476478),(1105,869294245496037512),(1108,1143998428126150782),(1109,1153060605781213341),(1110,7969898747490334834833),(1111,106115489980583),(1113,972870438781919365),(1114,27985150020),(1115,139652943691931),(1117,86871619674136),(1118,3449175),(1125,140204578291884),(1126,140199880548505),(1130,136904701050953),(1131,792726454156796037),(1132,1139536614974398660),(1135,1026919679208005684),(1136,1126026915603955899),(1137,24763924560),(1139,1531353631047827548),(1141,139100368904339),(1143,89464348029142593159110694),(1144,10920927384338698674214),(1146,139100368904325),(1147,186923755470921),(1151,1144039658134380649),(1152,12617949348),(1156,1477220814649892889),(1157,8117414171977157157004),(1158,125906229502109),(1159,14905541226988472623148),(1164,10920927390936103985190),(1165,103366241173637),(1168,3481929),(1170,62267206882552168223703176),(1171,1139536614974136484),(1172,22818627604),(1173,12886179865),(1174,210015244238899),(1175,22817251348),(1179,1134976378819821592),(1180,1148555359906676895),(1181,1040437078246555688),(1182,1855538577183154246),(1184,3137893),(1185,4685968447861210726448),(1186,9076838540031285583911),(1187,9371810785588147454110),(1188,1144019871287582878),(1189,1121523316177813670),(1192,77077544414117043620905126),(1193,12617949317),(1194,186923755315220),(1195,2810153),(1196,6174195732),(1197,1062975421308764229),(1202,1026924081684324520),(1203,139654017376430),(1206,1855543526596149296),(1208,16711999704),(1210,1153027620231045287),(1211,12544939030727940808772),(1212,92919739654279),(1213,1116976830294950033),(1218,1108012517093662791),(1221,1153060605781254292),(1222,124807187701924),(1223,9408879935013365555335),(1225,1153052909199933615),(1228,1031423832416747653),(1229,135255970693295),(1230,1153061709319389359),(1233,13208364209916567396390),(1234,127006345175190),(1235,3837251568591855321096),(1237,125357748330601),(1238,135251876954175),(1239,140750441799830),(1241,8117414159882394960005),(1242,135252682383526),(1245,864788446912512165),(1247,792725353370058887),(1248,99517144965253),(1249,136901949825159),(1251,138553766912105),(1257,2097401),(1259,119988322751631005075972102),(1262,1477237857281671176),(1263,27984953364),(1264,9445881522749001416894),(1265,10921224649951651635236),(1267,1837526928123895874),(1269,202317321011248),(1270,1148544911861473446),(1271,9150454357554480742416),(1272,1107991623151902870),(1273,22818234436),(1274,136354743525417),(1278,1153060607593251003),(1279,981897982156210240),(1281,7748752016769900852493739931058220),(1288,1237113),(1292,12617949332),(1293,1657381842846081063),(1295,1603340298196131876),(1296,1139542110049312935),(1297,92919001415815),(1300,106115557138460),(1301,139101174407316),(1302,139101174407332),(1304,25636626539),(1309,860283747437953188),(1312,9335169515514481582200),(1314,484579704875981214396874133141171615416356),(1315,1026924081281597608),(1317,210015244632155),(1319,1148557009912430780),(1320,62870009382717121824391304),(1322,139654017458350),(1324,16711753881),(1328,2793593),(1329,1148554810150936802),(1330,122608969900183),(1331,14631461015),(1336,235304012070974),(1337,1914090321751965744),(1340,1026913082138239016),(1341,9408979023553499766974),(1343,10133676052),(1344,2801815),(1346,118757524668551),(1347,905332389907071057),(1348,8707894651362471149736),(1350,1022576859755611980921733365804),(1352,6494042131301458313297),(1353,188574767890494),(1355,1121494175495479449),(1356,707149264204210309),(1357,129757876101316),(1359,1121523316177813639),(1360,1860043277731438630),(1362,74355948470780806523027496),(1363,136905171460325),(1367,463926291855605780),(1370,96768365895815),(1372,1603340847884836900),(1373,8120721461),(1374,22951485447),(1377,13208620918393862373446),(1378,306277763567206420),(1379,1108016365720354966),(1380,1148544913740783817),(1381,991302),(1383,1031427680908943508),(1387,262470492037476332792856092678),(1389,125906229469332),(1394,127008962543780),(1395,1139536614974169261),(1396,13577299091389214629929),(1398,8120746006),(1399,127004935749768),(1400,118760745934983),(1401,905316444975431813),(1404,1040457421158686853),(1406,127006345150630),(1407,136904701452441),(1408,887308094182588581),(1410,127008962560169),(1411,10604445761),(1413,981897982155882520),(1417,4685968447860740964400),(1418,1657385142991790128),(1423,9335047910074916995096),(1424,9224434989731129565208),(1425,9445872506201078988956),(1426,11363649242107862130708),(1427,571989053166296435671879008280),(1428,96768366002309),(1429,13221437460),(1435,707149264204136581),(1436,130857387729065),(1438,89464348029142593159110664),(1440,2150187984958800258232302042628102),(1441,9408979019154983493822),(1442,118757524660360),(1445,1261037034399776776),(1450,1107989973884518423),(1453,9076834016644946051240),(1455,6235715655576511996049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d4051810906bd 0x1e8c26287a5017b 0x1624003805f055e 0x1e9c25c818080bf) (w 0x1574385800700be 0x34e415855680bf 0x102407f405f80be 0x3ae0e983ac81c7)) (q (w 0x2c044dd82270161 0x122c285840b083e 0x11d42bc82551536 0x38e071850e8163) (w 0x207c075c7d501d6 0x2a9c07982330162 0x1e9410087450dde 0x131c0b6817b0f46))) (q (q (w 0x1e7c003877309a2 0x1ca406a82910b12 0x2ac37740b182ea 0x3cc4ac817b08a2) (w 0x1c26287a30146 0x3540b687450b12 0xf6c12283288157 0x11d4553840710be)) (q (w 0x5b43a280ab0f4a 0x2c40ba87290b12 0x9f44d6892c8157 0x1e9c05585568163) (w 0x7ca055c05f0aba 0x62c00c85f11586 0x1a74371829d0862 0x115c2918521107e)))) (q (q (q (w 0x19b4338867300b2 0xbc44ac82290142 0x13e406a879f086e 0x1b642c840198f4a) (w 0xadc1b683090862 0x68c27685370922 0x6407983a50126 0x17c06a816d0e8a)) (q (w 0x1e9425d877309f2 0x157400380ab095e 0xaac04380048033 0x33c495840d0dde) (w 0xc1c4ac846d02f6 0x10dc408867d08f2 0x15ac53388e0800b 0x1f5410783d30576))) (q (q (w 0x11d455381ad0a1e 0xa143ab82ed1202 0x21b407980048143 0x2843d284c70ee6) (w 0x5b42ad8745087e 0x162402f8111000e 0x15743d380190f12 0x12442bd898c800b)) (q (w 0x7942ad83b7091a 0x1e8c3d28557034e 0x12ec25c84af0ee6 0x1c00c8789000a) (w 0x20ac4e940058aba 0x10ec3bc4005800a 0x150400240078e0e 0x141fa87a8800b))))) (q (q (q (q (w 0x36c24e87a0800b 0xfac22386f08033 0x14241ca8847064e 0x82c4f08b430a5e) (w 0x15e40a7405f8e1a 0xb62468489005a 0xf64050c1710df5 0x29fa055c6190ea2)) (q (w 0x3fe39c825701b2 0x49e17c82fb0f72 0x1400087ed0156 0x2ac1d387988157) (w 0x11e400280010242 0x17e2a1805e8157 0xd5409fcae70f71 0x1d440b487391156))) (q (q (w 0x1f8c23a81270c32 0x1400087ed0156 0x50e073898a824f 0x556244837d1645) (w 0x1d740b3c72d0591 0x55427682850a8e 0x49c3cc82f50286 0x1f8c23a871b0fae)) (q (w 0x400287ed0156 0x19f443a811e824f 0x8f42368155819e 0xd5412183e108a2) (w 0x105c39c82fb1156 0x6061d0843d0496 0x151c3ae81ad02cd 0x6043cc8285145a)))) (q (q (q (w 0x2ac3f1871b024e 0x2ae00280010fda 0x49e1aa813f06b5 0xe543dc89930309) (w 0x49e23a812705f2 0xa343e2807f166d 0x151c15982b703ae 0x104c2808860827f)) (q (w 0xc4c44f859106ea 0x19f4371842b08da 0x19b44088673107e 0xde42b7801882cf) (w 0x13fc19a401981b6 0xc4c2c8858f0a02 0x1ce40bb89ee8303 0xd4412b813f040a))) (q (q (w 0xda0c8c323020e 0x1bec139808d036a 0xa44215817106da 0x19b441f81690e72) (w 0x2340504037886e 0x39401b8451029e 0x4fc079872d00fe 0x1d440b4873906a2)) (q (w 0xf140cc40378322 0x36c00186bf0786 0x1a5444f818080ff 0x66633086651042) (w 0x2af421980d100fd 0x8c203fc167085e 0x25ec04780e50372 0x250c27282650df6)))))) (q (q (q (q (q (w 0x3cc27f84130b9e 0x2af421984371682 0x1aa40c086df117a 0x115c2298a8d0d22) (w 0x1ee4108819900fe 0x1ce401b8309069a 0x1fb40c8875102d2 0x64c23c82910fae)) (q (w 0xde00081210f06 0xd2c17c82fb01fd 0xdfc072802c80ff 0x208433f85a6805b) (w 0x3fe2158661107e 0x52c2b480df0271 0x3fc2288585029e 0x249c244822706da))) (q (q (w 0x1ee418d821109da 0xb4396813f0612 0x1d4423a81690e72 0x1fc01b81910fc6) (w 0x20dc3f6871b06ba 0x400287d70156 0x147405c8462806f 0x10bc1bc8433086e)) (q (w 0x20fc45a88110d5e 0x11b433f867d0d06 0x116411f873880ff 0x107403f413988a2) (w 0x1fe000825313de 0x2a40b3c0730235 0x39c43181ab0f8a 0x62c0cc842e8303)))) (q (q (q (w 0x1d445158a2d019e 0xbd41a883090b66 0x409084790272 0x11e44b2813900fe) (w 0x1fe17a80010242 0xe6403981d5013d 0xa1c3e2820f0152 0x203c4318181005a)) (q (w 0x252039c47505ea 0x59423383ff0792 0x30405487c5012e 0xb5c09a891b054a) (w 0x214139856b050e 0x1ce40bb86fb13de 0xd3417a85a500e6 0x1d44171858c80e7))) (q (q (w 0x1ee417a835100e6 0x1f8c23a85c70002 0x1f5c01b879900fe 0x20dc3f6871b06ba) (w 0xde00080050156 0x1640408a810245 0x134c1b883b9068a 0x55411e4073882e)) (q (w 0x14cc3ab407f88fa 0x147c27285850992 0x105c3f686710d5e 0x10dc0798256812b) (w 0x1ce43f68095012f 0x43a884510496 0xdb423b4095800a 0x27bc247814f00c6))))) (q (q (q (q (w 0x814276821d0442 0x9b4264409f85f6 0x147c0b884e50df6 0x94c20b86710d5e) (w 0xd3404f8095012e 0xbec090878304a6 0x1f8c23a824b0e72 0x11443f6835d00e6)) (q (w 0xdc1d0843d00fe 0x438d80ab106e 0x21240a74095800a 0x15a40b886fb011e) (w 0xc6c27687510b0a 0x2541a887b90646 0x1cc3f1807f08a2 0xd74125873905f6))) (q (q (w 0x10f400088370e36 0x1405580370742 0x11e409c826080e7 0x2a140d887c4812b) (w 0x1ce407381a510c6 0xbd4000807f08b2 0x1cc3cc80950fc6 0x1c6c01b83a1087a)) (q (w 0xde00280010242 0x60c2888a4b1681 0x1232039c46d082a 0x1e0a03fc48903fa) (w 0x1426380958c86 0x25c09387e2812f 0x25e00287ed006e 0x2044410867f00e5)))) (q (q (q (w 0x2564330883f0086 0x1ce06c84490cc6 0x2242a381cd026d 0x1fb42638783013f) (w 0xedc08d40a98fae 0x116403940ab823e 0x114c546866080e7 0x33c07f843108ae)) (q (w 0x1ee41b680ab0422 0x140c09f807f0612 0x1ce417d802d0e5a 0x2a43f1847500e6) (w 0x1c6c01b835d012e 0x143eb82910fda 0x18f43c140978b12 0x2004002805f13ea))) (q (q (w 0x1fb401b8097106e 0x1c4137405f800a 0x1ce4459872d0246 0x10f4268824b0f06) (w 0x17c1d080050e36 0x3cc436405f806e 0x49c4fa878302ae 0x50c39c82f508b2)) (q (w 0x6c424640718e36 0x1cb44d2409786fe 0x11d404b85c70f72 0x2a63eb89f50fda) (w 0x38407fc1cf0f89 0x1e0c0f58a2b01d2 0x1f5c03885a50152 0x17c3cc87ed006e))))))) (q (q (q (q (q (q (w 0xbca038c0050e36 0x1f8c23a8acf034e 0xe8426884c50f06 0x17c3cc82f500e2) (w 0x17e01b80050fda 0xd4a038c4cf0e0d 0x2a61ed87b904d2 0x1c02074c58905f6)) (q (w 0x11d404980e900e6 0x1c41ae84c30e26 0x3a601b805f0e2a 0xe5422386b7108d) (w 0x2d0c297850909d2 0x1c4c386820b13c2 0x3a438f85430986 0x3a602f80370e2a))) (q (q (w 0x10bc0ad80030c8d 0x2d041fb8060824f 0x49c228845708a6 0x1a1421984370086) (w 0x1b2441f88111042 0xd742a786c30d82 0x2984224406180be 0x4de2678a78826b)) (q (w 0x1c9209cc4cf0ef1 0x10b42464155899e 0x226c365836d0c2a 0xbec0aa80d90a9e) (w 0x4dc23a806105b2 0x7d20abc05f006e 0x1cc397415b897e 0x174c0ad80890303)))) (q (q (q (w 0x18417c82e905f6 0x3a401b835d02ae 0x55e267877c80c3 0x1d3400d81690e65) (w 0xdc03081570472 0x133c3c3406180be 0x341b2807e8323 0x14bc223800f0022)) (q (w 0x211c1f584db13c2 0x11d40c88543064e 0x14245a1400d826e 0x4dc0c884db072a) (w 0x5a4398400d801a 0x65c007c4c30e96 0x1cf2008c23911fe 0x6663aa81690036))) (q (q (w 0xc9c4f084470c49 0x6640d2c54309b6 0x8e40d241998472 0x460cc8010834b) (w 0x150c0ccc509094d 0x6ec04484750fb6 0x174c59481f103ea 0xbe41748395097e)) (q (w 0x46148800d0022 0x8e439981690e99 0x1fc4267877d032e 0xdc07480610022) (w 0x133c3b8401180be 0x10c0c186be80c3 0x10dc236801f0172 0x1a144bb842f0866))))) (q (q (q (q (w 0x1b04364883f1022 0x55422c854f0d86 0xd7403880610286 0x7e008805f006e) (w 0xdc00f82f500c1 0x2a200fc01100be 0x162446f84750126 0x12fc2e981f08153)) (q (w 0x11d417281a70126 0x8e40a1800e81d3 0x17c05480e91116 0x2a601b801f0022) (w 0x1c243c7808902b5 0xbe417482f50ba6 0x7e008801f0152 0x1df411c81eb001d))) (q (q (w 0x1f443c98143099e 0x17c01b801f0e2a 0xb9c0c8400f8022 0x360ab800d026e) (w 0x7e3ce81a511bd 0x7c074863f11fd 0x7ac26187dc803f 0x7d2054c7d10f26)) (q (w 0x12fc2e9878f0112 0x7c17c82e905ea 0x3c0c7800d0152 0x3602f80370022) (w 0x3e3dc810304ad 0x17c01b84cd0019 0xdb44f980aa801b 0x1c94079802d00fe)))) (q (q (q (w 0x20442678135086e 0x153c36186c1107e 0x4609b81390522 0x2e406b8043040d) (w 0x10bc219843708da 0x1b2441f88110d0a 0x7e22c86c30d82 0x218c07981670cf1)) (q (w 0x2044392843701ce 0x133c2a786c1003e 0x11d40088061012e 0x2a22008c1370272) (w 0x4417c82f50af6 0x4dc038815708ea 0x3402f803706ba 0x3b40638b268023))) (q (q (w 0x73428187b9056a 0xdfc57c401f8a8e 0x24c2d2801e80e3 0x17c006888b08ea) (w 0x7e0088711006e 0x239a04fc09f1355 0x19b42288579107e 0x3cc06284370292)) (q (w 0x2c12054c0df07fa 0x11d4054885306ce 0x3c00940b980e2 0x1c403980b910a6) (w 0x1a2a007c4750126 0x1cbc45980a910a6 0x11d4007843d00e6 0x1bb2007c005013e)))))) (q (q (q (q (q (w 0x4e28c827502ee 0x1c9c00981690e85 0x1e3c46f80890172 0x1a9a007c005001e) (w 0x2a442a401381be 0x27e23a80710b4a 0x23fc04f81350e79 0x1400787db0f3a)) (q (w 0x130c33d400f8b4a 0x246c15281cf01c2 0x174c0ad409f9356 0x228c04f82870153) (w 0x3c07489ab0112 0x169402f835d003e 0x3e01b8011001a 0x7e06f810307f9))) (q (q (w 0x9d43a681710ded 0x6a40b181f7020e 0x1ccc429801f0d72 0x1f74300879300e6) (w 0x1f4426187f10112 0x1c2200fc35d0e2a 0xd7438f870100e6 0x1f6c0c0878e80e7)) (q (w 0x174c0fa80730112 0xd3c17482fb05ea 0x4400f800f05f2 0x17c01b835d000a) (w 0x17c266800d0b4a 0x19043bf400d806e 0x143f98001099e 0x2e439a400f801a)))) (q (q (q (w 0x3a441f87950892 0x28c43bf87df0dba 0x16943fd84cf0986 0x43f48717001e) (w 0x343e980050fe6 0x4604480a8801f 0xba400884cf0efd 0x1c5c3e9800f05f2)) (q (w 0x343f980010fd2 0x1fcc00084cd000a 0x1bea006c005001a 0xf64354825303b6) (w 0x3e27c80a706b6 0x14bc53d82450a19 0x2004192854506a6 0x252007c493001e))) (q (q (w 0x14006800f0976 0xe1c543851c801f 0x22bc219825303da 0xc8c15984ab06a2) (w 0x1aa427c8493020e 0xc4c1a14011814e 0x1a7437189a31496 0x10dc21a86710ce6)) (q (w 0x54c222401f88e2 0xfec1e386dd0ac2 0x12ac2df854b100e 0x7c07980fd01f6) (w 0xdb427380110ea2 0x14e433782c10902 0x13e43f184710326 0x19843f981210f06))))) (q (q (q (q (w 0x10c2008c0a70d22 0xe4c352842f041a 0x12ac4038433086e 0x1c6c3f98751020e) (w 0xf0200fc0a70cc2 0xb40de83090a56 0x1b8c39683cf10b2 0x19c433984ab0d3a)) (q (w 0xef40678928806f 0x14740f6840d0236 0xd441598253115e 0x1614298807e80bf) (w 0x10bc218845106da 0x1ee427680cf01ca 0xe1c079805f12f6 0x124c01b8433086e))) (q (q (w 0x19843f9812109f2 0x5c437d80a70d52 0x1ce40088479003e 0xa4405386610892) (w 0x463eb871b06ba 0x7e44e8821079d 0x33c39c8661125d 0x1e6451582e3014e)) (q (w 0x282008c71b0022 0xb441a8875104ea 0x112442c87390612 0x19b4339883f0dc6) (w 0x5dc0808518806f 0x9bc39c81690ea2 0x214c01b843701e6 0x1f8c04481eb0f32)))) (q (q (q (w 0x4425d84af0f06 0x1c6c3eb800f106e 0x2008c00d000a 0x340088037896e) (w 0x17e08389ae8023 0x1c6c02f81690ea1 0x4417d8739072a 0x214548405f800a)) (q (w 0x5dc33f86fb08da 0x11642248751107e 0xe5402f834f02d2 0x1c6c3eb87390f32) (w 0x4417a82fb000a 0x12ca008c00d006e 0x12e409040378982 0x106c158405f8f06))) (q (q (w 0x1ee41ac89ef00c6 0xba402f84c10716 0x44006800f05f2 0x12ca007c0050fe6) (w 0x3c41b805f8972 0x2007c011001a 0x34008800f097a 0x4ac2b585c4801b)) (q (w 0x5b40bd875113de 0x10bc44b86ce801f 0x4643f883f0d26 0x2bf2031c09d0159) (w 0xa140e687650f72 0xbec0ba873880e7 0xc8c0078350812b 0x5d40b687390ea2)))))))) (q (q (q (q (q (q (q (w 0x3404a8005001a 0x6542c5400f800a 0x148c219837708a6 0x20444108455085e) (w 0x1b0c360883f0042 0x25655d854f1136 0x204fc533058d 0x543db40a1899e)) (q (w 0x1fc1ee80f901ea 0x20441b6842f086e 0x1b0c360889b107e 0x55c2a780d508ea) (w 0x43ba87710ef6 0x130c25b8643002b 0x1ee455240a98002 0x28ac14280970b8e))) (q (q (w 0x1dec0ab84750a8e 0x1cc3ee40b98ef2 0x12dc05480b90f7a 0x3c05080010986) (w 0x4d439240a9801a 0xbd417d86430ee2 0x2a600780a90142 0x4dc23c84b70029)) (q (w 0x200ac0a10002 0xa3415a40c58986 0x734190839906ce 0x1c41ed8b050a8e) (w 0x1e3c06bc4b70f26 0x38608880d50e46 0x148c2c584950129 0x28c407c80f50042)))) (q (q (q (w 0x2aec00084370866 0x1b0441088110d86 0x35c46f40218a9e 0x407080210f1e) (w 0x3c00680c5002a 0x3a006c0a90b4a 0x12dc05c4015818a 0x25625b87dc8043)) (q (w 0x5401087bd00e6 0x3c000800d0142 0x20445408502802b 0x12dc3f8854f0d82) (w 0x169400780010322 0xbd400a40218152 0x99a006c021001a 0x133400040158996))) (q (q (w 0x2d52006c00d001e 0xd9c1278437051a 0x1c42a388110732 0x1b045828b3907b6) (w 0x1e942a787a71276 0x1dcc3d184c3096e 0x143d68001099e 0x42668589001a)) (q (w 0x3e00680050f5a 0x150c10785d30331 0x1ce1be88d88043 0xa3c29d842513fe) (w 0x1a340498ac90042 0x263c2a1847500e2 0x130c25b87a50f4e 0x1e8c00787b10ace))))) (q (q (q (q (w 0x42678773099a 0x16002800d0f5a 0x3629880930099 0x83a007c547158d) (w 0x44c440404d830e 0x15a422d858480e3 0x2a605584888143 0x199c207818910d5)) (q (w 0x2ae1b884cb0ca2 0xd8a05cc5e30db5 0xc1421786611042 0xf42d840c5853e) (w 0x5fc2ff891903ce 0x64c1ae84330cea 0x10da01ec4c704c6 0x11402188f112ae))) (q (q (w 0xd74131803d0d7e 0x19a430a80c4808b 0x41c45640c5885e 0x10cc021843681af) (w 0x39e355851681c3 0x63402186150db5 0x3142dc89590cd2 0x5740a340e9885e)) (q (w 0x3b61d8859b08d2 0xc2ff881100d1 0x13fc471851c81eb 0x131c13180450826) (w 0x3e63528436808b 0x131c52784e50b39 0xa7c16c82df0e7a 0xa8c33486150326)))) (q (q (q (w 0x4427280e681f7 0x2ae2008c4c70b0e 0x23c03140e7901a 0x18e52a820f0a1e) (w 0x47a07ec17d0009 0x41c34b8af10026 0x22a43fe40138876 0x40634b8af10d4e)) (q (w 0x4c095c1730ea9 0x143ed80fd0e3e 0x1f5412b40138b46 0x28c44a08a1e8287) (w 0x4b423080ee828f 0x88c117814b0182 0x16140a180c189e2 0x29440a540ef8e6e))) (q (q (w 0xf2c1f783e5004a 0x304086810b09e6 0x1144590873701de 0x250c298821a804b) (w 0x11ac16c8341004a 0x2d02012c17f0dce 0x10cc034851d09fe 0x184440885fb0d5e)) (q (w 0x9414f80c18c1a 0x51c131835d08d6 0x3142298457098e 0x1c0c24980050326) (w 0x96002817315fe 0x98c14f846b0181 0x206a060c4c70326 0x75c03582b900c6)))))) (q (q (q (q (q (w 0x53c07280df0d16 0x50c1018205011e 0x1c443a486f3020e 0x30416c817f004a) (w 0x11442d184930a7e 0x31422b845302e6 0xd740c984c7028e 0x2912012c00501fa)) (q (w 0x2a3434a88070616 0xa7430686111022 0xde40df84e70872 0x13e4444814d01ce) (w 0x131c0a3826308e2 0x64c062845308ae 0x2bc406f86b880c7 0x1f4421d811f0d62))) (q (q (w 0x18c38a874d020e 0x3f41ae8173004a 0x41c0914025800a 0x1d2c37a80ef810a) (w 0x1c4c21d817302fe 0x1407e80250f9e 0x3ec2e540138026 0x18c1988700804b)) (q (w 0x1cac397873102fa 0x4c012800502f2 0x4e4e985a3000a 0x1f6c38f843b0201) (w 0x35406c85a30e7a 0x13fc5398670804b 0x1a943b589e7086e 0x114c06a835d0006)))) (q (q (q (w 0x17dc33680688007 0x17fc45e806881f7 0x1102034c6e50dbe 0x1a42c581018a02) (w 0x120c16e82db0a42 0xc07d86930da6 0x10a422b845302e6 0x131c0c9814704c6)) (q (w 0x181a001c0d506ba 0x6fc27383af04fe 0x53407385bd0d4a 0xf427c839302e6) (w 0x36c0a38003008a 0x64c06a835d01a2 0x1401ec4c704c6 0x1d2c06b86f4808b))) (q (q (w 0x1c8c21d817302fe 0x33c01280450f9e 0x4e4e980050026 0x3f4383800707d9) (w 0x140bc87250ef2 0x13ac09440078026 0x15ac0e1401383f6 0x11652c871e804b)) (q (w 0x161427687d50099 0x1f6c07e8044809b 0x1c52022c9d30b46 0x1a627b84f9154e) (w 0x10ca06bca590e0d 0x12ec0e08393016e 0x10dc4878a9281cf 0x34406d86a50b7a))))) (q (q (q (q (w 0x77a094c0d506ba 0x10401d843312ae 0x5cc09440418086 0xd1c18c8298825b) (w 0x19cc31986150dc6 0x18a40fc818d0cea 0x1a942de8129086e 0x3541ae80d101b6)) (q (w 0x249c075414782e6 0x162407980410316 0x3aa0a4caa708ea 0x1234493837f0f9a) (w 0x162c29182990316 0x19d433986150dc6 0x11d45538149086e 0x51c01c80e70e2a))) (q (q (w 0x1be438b80690e06 0x98c06a858914b2 0x1de201cc00502e6 0x2a6c38a40eb81ae) (w 0x83428d880709ca 0x10c421b846b06da 0x22f4357842f0297 0x1b7436f86e1107e)) (q (w 0x5cc38b84790b22 0xd04002415380d2 0x1b7c45e80e082bb 0x386034859102a6) (w 0x204435786670295 0x2e430686110c26 0xc3c074806902e6 0x5f438b826301c2)))) (q (q (q (w 0xd220a5c22508f2 0x19d433986150dc6 0x39c38a8149086e 0x1c0c070815d0296) (w 0x2964380806902e6 0x140be826302f2 0x1b7423585c281c3 0x12ec27c88591286)) (q (w 0x3f406b414984c6 0x58416a40d781c2 0x16240a487d1154e 0x58455340e1800a) (w 0x10c10688070fa2 0x18344088433086e 0x574562829b01d2 0xc3c3a4885104fa))) (q (q (w 0x162407083090622 0x5e439787d3044a 0x1423c817d0e22 0x164206bc0d70ef2) (w 0x10dc33986e30682 0xb740b981290082 0xe438b8069052e 0x1413180d514b2)) (q (w 0x19dc280812c8073 0xd7406880db0b7a 0x29c2070c2dd01aa 0x10dc553867309ee) (w 0x38407380410fa2 0x1063e98263052e 0x10cc21b80430bb1 0x5cc1a3862f1022))))))) (q (q (q (q (q (q (w 0x98c06d80d50082 0xa4013848c8083 0x14dc14680490d16 0x41c428811b0566) (w 0x10418483110e92 0x33c00280390e22 0x35c06a80eb01aa 0x1bb2003c007008a)) (q (w 0x5cc3a1817f01de 0x1e3c07e870910ae 0x215c42f4039800a 0x1c01c40418e12) (w 0x1a8c30a85e2800f 0x13ec22b84530cea 0xd7400a81e9100a 0x71201cc00502fa))) (q (q (w 0x79c50d805d04ee 0x2ac2fe86b31232 0x36c3f387fb0326 0x134406a835d01a2) (w 0x1260028263082e 0x2ae39f84190505 0x13dc52780bb0761 0x10a429440bb89ca)) (q (w 0x105c0f4838b100a 0x1144471851e81af 0x159c527858309ca 0x160c012858681d7) (w 0x139430140258506 0xfe42f1886081df 0x1aa418581298c2a 0xb64301819d0d6a)))) (q (q (q (w 0x13442bf858309ca 0x74c1df412d84c6 0x13b40b789268297 0xe001826082a7) (w 0xe34408817301f1 0x35423e82a10cfa 0x10441fc893c81f3 0x41c0a141678712)) (q (w 0x18543d0806682df 0xec33485d1014a 0x10c40bf876b086e 0xdc40b380810772) (w 0x8f42298417098a 0x19e02f877c8077 0x26ca040c4c509a5 0x1fc246857b01ca))) (q (q (w 0x10c408a836d1536 0x13dc57486ab107e 0x2960028475154e 0x1abc58a80390a3d) (w 0x98c26888050ce2 0x1fc401cc417000a 0x1f9c0be871f014a 0x5e439e84d1002a)) (q (w 0x2962d18005082e 0x114c0c4840f15ad 0x11b408ac42908ae 0x1ab4359864d0d0a) (w 0x1220b3c41709a2 0x1fc2024c493154e 0x2c5427b804901ae 0x134413180a502ce))))) (q (q (q (q (w 0x168c00287cb0ff6 0xc2c18781288093 0x2c544a186b50d52 0x1c5c3898069014b) (w 0x105c0be826309a2 0x98c26880a48253 0x243c0ce40a5882e 0x50c10881818d46)) (q (w 0x13fc3048677020e 0x5cc3a580a50a02 0x105c13184d10fbe 0x8f422b84530252) (w 0x60e0028015044a 0x29435488211461 0x29613184d1162a 0x29427b8aa70305))) (q (q (w 0x89411e845708a6 0x18240c04183800a 0xacc2fd89e28303 0x6342f187d50c22) (w 0x1d3408381810422 0x5cc30486770306 0x29426b850109fe 0x8f422b84530252)) (q (w 0x134411284170966 0x29600a800504c6 0x178c1b78a4b10c1 0x18544ef882107f2) (w 0x1aac354830b061e 0x134428e89430d6a 0xa2c428412984c6 0x1220c0c7d5041e)))) (q (q (q (w 0x63407a40a5814a 0x1a8c1e386530c92 0x115c229811509fe 0x59c07c8ae90a3e) (w 0x3541ae826309a2 0xe0028003082e 0xc518885b13d5 0xe002826309a2)) (q (w 0x10441fc84ff12d9 0x12400180a481eb 0x5843a0404993a6 0x5cc052caa70e4a) (w 0x12e407cc77b0efa 0x1c1c0bc83a1098a 0x144e985a302fa 0x12cc07c41158092))) (q (q (w 0x5f438381150076 0x5e43ba877f0742 0x274c2d18787000a 0x294033403b8092) (w 0x204383877b02e6 0x1e1c0bc803b01aa 0x168c024877f0eea 0xee1d0800513a6)) (q (w 0x1abc57480bb0c05 0x98c33486650c66 0x208a024c53d0b46 0xa0c17e408188f2) (w 0x2a9c28485a301d6 0x3bc40e40a584c6 0x7a433884510d5e 0x1f0420b84d10866)))))) (q (q (q (q (q (w 0x208a05dc7930742 0x105c2688049014a 0x1e7400280bb000a 0x3ae003803b0ee2) (w 0xfbc141850901d9 0x1e3439383c9079a 0x114422c881d0b06 0x124052879111ee)) (q (w 0x14f42d1856709a2 0x1405d84170f3a 0xec3b880eb019e 0x243c5014049800e) (w 0x2c54301850109ce 0x182441086af0cfe 0x114c3308665107e 0x1e54130808108ae))) (q (q (w 0x98c26880f50f16 0x5843934081882e 0x2a9c0b9874302f2 0x5f438480810f22) (w 0x154400285890742 0x5bc384408189a2 0x27745468648814b 0x46c1088059121e)) (q (w 0x1e2c3ca80a5020e 0x115c22986090e12 0x1e2c3ca837104c2 0x1d0c06784d101ea) (w 0x1762052c26302e6 0xeec2198437071a 0x1ad435485ff1022 0x1e4455384f7162a)))) (q (q (q (w 0x20407e8173014a 0x13442a8800504c6 0x1c01d87710092 0xee2848184800f) (w 0x1bc4145813305ad 0x13b4275820f06ae 0x4c03840498b0a 0x159424540138ace)) (q (w 0x1fc2bc845b08ba 0xec141802d009a 0x4c23a8ac90ace 0x12ec3f680fd0e36) (w 0x1e643eb878313ea 0xa0c0244013800e 0x164a016c5670076 0x140bc87390026))) (q (q (w 0x141c49c4013800e 0x116c22e86f10226 0x212c4ac40498ace 0xc1441f828101f6) (w 0x660c9842f0032 0x2192038c107027d 0x1bec04284210122 0x1c6c19b807080ff)) (q (w 0x5e439c87d702fa 0x142c98007000a 0x13ec27e4071800e 0x2ba41a1885c8103) (w 0xb7416d8081029a 0x2ba2052c47104c6 0x1abc2198919092e 0x183430888110bf6))))) (q (q (q (q (w 0x114c23580a5053e 0x11c444483750032 0x1b3449c40198326 0x5440be8018814b) (w 0x1e0c3f687c30fe6 0x29200cc5930f32 0xfc2052c337020e 0xdf422e84210122)) (q (w 0x44c052409189d6 0x5fc38d86fb0122 0x5e439c87d702fa 0x4c03880190fc6) (w 0x164c00380050ace 0x1c4008007000a 0x662b386168027 0x108405640718092))) (q (q (w 0x1d8404d81410226 0x1c40558283049a 0x1d4404281070092 0x11e40bf81730df6) (w 0x1c6c06788010ace 0x1406c873901aa 0x2b24520802c810b 0x200404287e308ea)) (q (w 0x1c3cc80d90e72 0x665208018805b 0x64141817f00fd 0x159c05284650226) (w 0x1ce406a871b019e 0x20042c9847901b2 0x5fc37d4019800a 0x159c05281130122)))) (q (q (q (w 0xb400c87e30b26 0x1c6c40087d7000a 0x4c06c873901aa 0x42009c0070f32) (w 0xb6416e82db0202 0x114422b84530182 0x141318193018a 0x11d40a981428023)) (q (w 0x249c28580e28033 0x3141cb818b094a 0x41c00c84511482 0x1ce419e85890b5e) (w 0x151c23a800502f2 0x1f8c0be871b0b26 0x1f0c3f984930022 0xcf42c485af0fae))) (q (q (w 0x201c10b4011800a 0x184440886af08d6 0x2e422b84530c1a 0x524187815d01d2) (w 0x12ec27c806301ce 0x1f0c3f980110fda 0x4c3cc8783000a 0x13b40544011800e)) (q (w 0x12a425281d301c6 0x41c00c8a41072e 0x5cc3a884750a8e 0x35438d80cf0fae) (w 0x16242d780d90e72 0x4401e87e3067a 0x143cc80130f06 0x3840a34019800e))))))))) (q (q (q (q (q (q (q (q (w 0x643f684f901ce 0x4c3c182630fe6 0x1c3cc8011000a 0x4e02485928023) (w 0x1d4402681130ec1 0x159c2c284eb02e6 0x6600280138026 0x443c180150fc6)) (q (w 0xb7c39c82d91002 0xb60038799000a 0x2456281b312b5 0x100c15e839d04fa) (w 0xec4256857b14ca 0xd5c28481d30b42 0xe8400c83030506 0x1f8c23a85430ace))) (q (q (w 0x5e439c8011002a 0x1c00287990f06 0x2601680071002 0x1e0c00480390fd9) (w 0x2600380110f32 0x109a00cc5470295 0x62016c0cb089a 0x140409681070a66)) (q (w 0x114c38d8751004a 0x4a439c845108ae 0x8f40be81730b5e 0x1fcc19e8179082e) (w 0x162400a87e30f86 0xb416b4015800a 0x22012c28b11c2 0x1e643c18011002a)))) (q (q (q (w 0x12cc3f64015800e 0x442688009002a 0x12004c0070f06 0x1c400ac75102e6) (w 0x36439c80cf08f2 0x206c532830c805b 0x14240e989ed0b42 0xb4181828306ae)) (q (w 0x159c06c87390fc6 0x10f408e402d8a86 0x25442018a650096 0xd5c28481d30b42) (w 0x159c18182ef0506 0xb423a80130a86 0x1c6c06783a1000a 0x200406c873901aa))) (q (q (w 0x1c3cc80110012 0x1fb426880d68027 0x2400887830026 0xd744254013800e) (w 0xe606a86a4805b 0x156201ec3611681 0x135c040404986c2 0x1c6035813c80c7)) (q (w 0x13203fc5a30475 0x43419d404d8506 0x80c0eb89c30572 0x25942398a470d4e) (w 0x23ac47a82850a7e 0x15454f40818602 0x23ac04088950d4e 0x206142853f11ea))))) (q (q (q (q (w 0xcf4040889504f5 0x1cba040c007000a 0x5e4282408582f2 0x293a052c00501fa) (w 0x11cc1d1835709da 0x15042d1899d16b6 0x77455040a9850a 0x255455789a70cc2)) (q (w 0x1c05480a48157 0x4344a440818102 0x6dc0eb89c30572 0x1c04180888f148e) (w 0x15042c4833d02f2 0x5e419c40a5850a 0x124c05280a985c6 0x238406183d08173))) (q (q (w 0x288410789530ad6 0x143c54f894b05d6 0x2a9c2e3899b12ce 0x1407e80b908ea) (w 0x20414285410b12 0x2a438a40b9800e 0x1bc02a83bc8153 0x1b9c20681b706da)) (q (w 0x5fc574888f0862 0x13e438086610d52 0x1c4c25a8179014e 0x1414285410e22) (w 0xb8c157808480ab 0x142a080a900aa 0x1f4452c871480ab 0x1f544a380b28153)))) (q (q (q (w 0x2c2c4e1806f0132 0x243404880a1036e 0x13942068301111e 0x5e428b8ae90e02) (w 0x29c0bf86a90dce 0x1c4425d826300d2 0x1be0028589067a 0x2964042c2e30109)) (q (w 0x3f402a80a900de 0x20400380b9000a 0x1be0bc873280ab 0x1c1c048c1790f2d) (w 0xa44002805501fa 0xdc40554055800e 0xb8c037838b0546 0x27c17685848133))) (q (q (w 0x180c0798a9709ca 0x105c21b872108a2 0xa140bc826102e6 0x2084357800505c6) (w 0x255433086651022 0x1410a80a509a2 0x85405282e30546 0x26421f409f800a)) (q (w 0x14268809f0ab6 0xada04cc5410742 0x2c4c18482eb0232 0x150455384f71336) (w 0x13441318971050a 0x141d08971087e 0xdc38a40998132 0x1344259806e806f)))))) (q (q (q (q (q (w 0x85404c803705c6 0x24446a4037800a 0x19c01b8291000a 0x1c0408055006e) (w 0x34101804c806f 0x24c107400d874a 0x13602685310ad6 0xf5a02ac1a915e5)) (q (w 0x2c4373829d010e 0x19cc30a86e302fe 0x140c07984370cea 0x2062033c589039a) (w 0xed41db809d04e2 0x3cc24886e7074a 0x3144ac818b02fe 0x274c2288b1f0af2))) (q (q (w 0x1504157870110be 0x1aea037c00502f2 0xe9426e810b00aa 0x1341018333038e) (w 0x1c4c0bc870100de 0x14c0338715095e 0x150415780050e2e 0x142a082af1176)) (q (w 0x5fc03686e680cf 0x1aec57980350062 0x734281810b021a 0x15041578589000a) (w 0x11741c18490806b 0x1f3c02681a309da 0xe943e88203095e 0xb5408381630146)))) (q (q (q (w 0x1c44397806d80a6 0x3f42c480670fa6 0x3f4020800502f2 0x43a020c045006e) (w 0x23d447581ff039e 0xedc24840458a06 0x1ef40f281a70af6 0x73402282b480cf)) (q (w 0x12bc0bc87150e02 0x217c02380670e26 0x1c5c2a0828513a6 0x11652c88950522) (w 0x3f402280850e21 0x10601b8041000a 0x1fec022c4c500a5 0x1fc2037c89500cf))) (q (q (w 0x1c7c02984b9017a 0x2061d087fb0fce 0x10410a806f112a 0x5cc3a5406f806e) (w 0x17c3ee80a3020e 0x343a640858b12 0x1ccc2288173070a 0x2f40028179047a)) (q (w 0x21425c83a10b12 0xe84262885f087e 0x12cc3f4400d800a 0x1c5c00e87df017a) (w 0x3402984d509b2 0x1bc10a85890742 0x10fa006c0370082 0x761d0885f010a))))) (q (q (q (q (w 0x3401bc0fd0e35 0x1416882368083 0x540208009001a 0xb8c11b4009801a) (w 0x140068009002b 0x2600680050432 0x1f54107856b0049 0x11d400c85c705da)) (q (w 0x218c07f400d850a 0x164200cc3011012 0x5f43804041930a 0x33c447806f82f2) (w 0x2160048007000a 0x41c171817306e5 0x1504002833d073e 0x240038091819e))) (q (q (w 0xc0084007810a 0xe3c180090f32 0xdc00180150009 0x2254001c0071002) (w 0x9401d820e800f 0xda008c35708ea 0x23342c94015800e 0xc2c48013000a)) (q (w 0x298a001c015000e 0x1e3a003c4750a0e 0x1cca009c72f01b2 0x1e7200ac79301b2) (w 0x274c2d1871f01aa 0x12bc38a40258012 0x5f438b803f006a 0x2400286f90006)))) (q (q (q (w 0x24391802513a6 0x1c4406a878e804b 0x11a012c009004a 0xde0018795098a) (w 0xdc06a87170089 0xc0048723004a 0x10dc1c9802c804b 0xa2c135402d8866)) (q (w 0x11b201bc2b503ea 0x1340248451082a 0xdc0de81c70942 0x1b9c2908309010e) (w 0x5fc2c588591496 0x19cc34e867d0dc6 0x1a401686711022 0x15044e980350e2a))) (q (q (w 0x1fc06880db0e3e 0x1be407e87170e12 0xc0a880050012 0x12012c02500f2) (w 0x2964012c025160e 0x1f6c0338080805b 0x9408889d30b46 0x1b201ac02d0006)) (q (w 0x9400180130fa6 0x1624004802d000a 0x2f40124013806a 0xd42c4802d0006) (w 0x58c0668092805b 0x1d341c28a23074a 0x24067802d002a 0x740b98003004a))))))) (q (q (q (q (q (q (w 0xd40028003098a 0x5600984b90026 0x135c20b84991461 0x4c00a805309aa) (w 0x2c1a009c0350006 0xbb40e382b50666 0x33c2a08a19050a 0xc00980050012)) (q (w 0xdfc03a8364802b 0x7632b87b503ca 0x4c00488950121 0x7bc0024013802a) (w 0xc00480d50e36 0x5600987990026 0x724284881b0549 0x7415583010032))) (q (q (w 0x96176819e8033 0x12bc3f68019046d 0x1f5c00a801d0fc6 0x4840028009019e) (w 0x6600987f30006 0x13143f18adb0029 0x48400480cf0032 0xe00987f30006)) (q (w 0x159c01d82ed0021 0x55c23a85c70322 0x1d02004c137096e 0x133409c4013899e) (w 0x164401c8598802b 0x18541fb81730b16 0x10cc02188210d96 0x153c3608811086e)))) (q (q (q (w 0x115c229803c8033 0x6421b8043024e 0x2044361883f0866 0x153c36486850d82) (w 0x122405085648033 0xa0c00884ed124e 0x4601d856708ea 0x2b24008813502a9)) (q (w 0x4dc00a847500e6 0x403084b702ae 0x28c400c40118006 0x662a786c11042) (w 0x762958537056d 0x10ca016cabb0031 0x64201ac3110082 0x140308011005a))) (q (q (w 0x425b80150742 0x400480118006 0xd400940098006 0x10dc0798547001a) (w 0x4dc25b815708ea 0x208440880110002 0x14004854f0d82 0x27f410740098006)) (q (w 0x3f4445400d85da 0x252008c0030002 0x9f457e40138986 0x4ac30a8357053a) (w 0x124c2a780190d96 0xd741d0800511be 0x8743f0818b0222 0x26ac0448aef03ea))))) (q (q (q (q (w 0x40088013039a 0xa2200ac0090006 0x2704081810906ce 0x124c004801510da) (w 0x4400180010026 0x14dc1458020802b 0x860e6835715fa 0x874010802d11fd)) (q (w 0xe840e681f303ea 0x26ac04480130926 0x24008800111be 0x2bb2010c003000a) (w 0x17041c385490936 0x8240e481f5048a 0x33c01080250406 0x4c0088089002a))) (q (q (w 0x2400180011356 0x4e12783da8023 0x2c141c38acb0005 0x1fc200ac0110012) (w 0x426684b70032 0x12dc0be87148033 0xc0028001002a 0x3cc40f85d68043)) (q (w 0x159c25b8733086e 0x4441ae80110032 0x1b0440880090002 0x20fc217845908a2) (w 0xc002854f0d86 0x1425b8792800b 0xc0108001002a 0x33c5408834800b)))) (q (q (q (w 0x1b044088009000a 0x1600180210a9e 0x340e38a3b0569 0x12441ef857b0afa) (w 0x1ef417f8285034e 0x1400880091656 0x33c56d40038006 0x2400880050006)) (q (w 0x5941ff80b28007 0xd9c3af4005813a 0x4c59c400986d6 0xbc01480ac801b) (w 0x4e08188448023 0xe6c256840b00ad 0x663dc8256802b 0x140af88b702c9))) (q (q (w 0x75c57e40058136 0xf941f184888043 0x151c4da40258846 0x251458a402d839a) (w 0x192c35588ef0752 0x25d2017c4170bee 0x12e42a64035848e 0x95c127800e806f)) (q (w 0x13d2007c20303a6 0x1f400440398052 0x4c0e681f312f2 0x96402d89d68013) (w 0x23bc0f1828104fe 0x2d2a01dc193164a 0x5ac3de403d80ca 0x10613682be807f)))))) (q (q (q (q (q (w 0x7340ad828b071d 0x116001879a8087 0x235a024c41715d1 0xfa401c404d84ea) (w 0xe60d4848b091a 0x10618e804107b1 0x9b422182bf1215 0x151c1cc827880af)) (q (w 0x122c116890080b7 0x2862030c475035a 0x3244d240658596 0x2692032c0c300ca) (w 0xb3c1698a19017e 0x11d42a380650a76 0x1841074065850a 0xae2033c06503a6))) (q (q (w 0x151c0338285017e 0x122c11682a880d3 0x266c107406d835a 0x19c253806900da) (w 0xa1423a854700ca 0x25c179899880cb 0x1ee401040678362 0x19c03280610d1e)) (q (w 0x1f62010c475050a 0x2d2024c7850092 0x15044f8405780ae 0xbe263802e80c3) (w 0x1963f784b10fc9 0x1fba033c4cf0f09 0x31c57e4069896e 0x734006805b06ce)))) (q (q (q (w 0x3623a8b050aea 0x84a036c4cd0fb1 0x1ce23a8781034e 0x183a03ec37f0919) (w 0x131c00088370daa 0xcc018848d0fca 0x205c03b811b01ca 0x14cc14689390d1e)) (q (w 0x167c0de804f04fa 0x59400e883b107a 0x1e140838803066e 0xce54d87e4803b) (w 0x2cf2027c0610ea5 0x13a03fc5ff0996 0x1d4a027c0f301ee 0x17c0b988030a5a))) (q (q (w 0xc2413a83508103 0x5ec42c82bf0dfa 0x19cc22c86e30e76 0x1214027843712b2) (w 0x1d40ad40858a82 0xa2c01c868f0396 0x18840428537051a 0x1f9452c803f0e3a)) (q (w 0x150425c84af0fb2 0x12a01fc19b1006 0x12fc0ad84050652 0xa2c40d885f0ebe) (w 0x1c72025c1cd0a6e 0x21c04486fd02f6 0x56c26287d900eb 0xe3c1ed831b0fca))))) (q (q (q (q (w 0x1fbc0e6804b090a 0xfe2a0819b007e 0x1b403380870085 0x1ffc000832b00d2) (w 0x5f43d7817b0dfa 0x19a021c16d0ea6 0x1cec02185ab0036 0x40be81750f5e)) (q (w 0x154006401b8ffe 0x1a40368067039a 0x363ff8001138e 0x25e455a821d0bad) (w 0x1a2021c68f03c2 0x4c03240098012 0x240d081a30086 0x2450885d68013))) (q (q (w 0x6c38e87ff0002 0x1ffc0008067001a 0x2652c84e08003 0x1f6400083150f5e) (w 0x13bc1be8a9a801b 0x1c465856d0c3a 0x342ca85568027 0x14243ec80130a7a)) (q (w 0x34a006c001154e 0x4e000853d0b12 0x343a98a5904b5 0x43c284d10fb2) (w 0x6e26387e4801b 0x1fba006c785001a 0x363c2800d0976 0xda2021c4bb0f09)))) (q (q (q (w 0x12e000800d067a 0x18200dc0210035 0xa540088021893e 0x5b41e4840b0ea6) (w 0x15044cd850f14aa 0x94405740118002 0xa5406e820f07ca 0x1f403d81af1536)) (q (w 0xa2c347844306fe 0x11d402d8011051a 0x5ec3f286fd154e 0x1fbc00d800d098e) (w 0x1f6452c871d0086 0x1e1402587af09a2 0xcb44aa400d8002 0x274c000401191ee))) (q (q (w 0x1d4c4a980208037 0xa140ba816d1452 0xa52010c001008a 0x1fbc3f2842108ea) (w 0x23405b803b00ae 0x18415a849f037a 0xc8c2a087c70fee 0xee33a86150bfe)) (q (w 0xa2c14d82d9090d 0x1641b6803b04fa 0xf408b84310fb2 0x11442ee8615107e) (w 0x10dc4ac86750cda 0x5ec37e8001001a 0x1cec3c2802101aa 0x5b43a9832302ea)))))))) (q (q (q (q (w 0x183400f87ee8077 0xb6417b829b0286 0x9f414581bd090e 0xec079804f0566) (w 0x5b439d87530646 0x1bf4000800d02ea 0x1ebc01080d502f6 0x1a3a00fc0131006)) (q (w 0x160e8800500ee 0x2bfc33f847d0fb1 0x116422481d9107e 0xafc115873b137e) (w 0xacc24380050302 0x110c14680010646 0x143c09740058516 0x1fbc00781d7002a))) (q (q (w 0x48c21d87d900be 0x1cec54c868f00d6 0xa34002875302d2 0x200c00085410a6e) (w 0x9841f38032800b 0x114422f83eb0fb2 0x5140a7843b0262 0x1a3c0ec80df023e)) (q (w 0x2a6404782f7137e 0xc8413981690e76 0xadc16482b90ea6 0x42a0800500c2) (w 0x46c21d808a800b 0x2e00580df023e 0xbdc3f2821f029d 0x17c3f7801915ca)))) (q (q (q (w 0xa401380230fb2 0x394358811b0876 0x2c347400f8002 0xc8c0b887528017) (w 0x17c3f781d70566 0x10ec57840158fb2 0x2a00ac001002a 0x1bf420e8001001e)) (q (w 0x2c0bb873a8017 0x200c00286fd002a 0xf4c1e68924800b 0x11440a782cd069e) (w 0x49421d87d908fa 0x1bf403b808d0082 0x19f439d817101ca 0x10dc3a9881102d2))) (q (w 0x3cc083810303c2 0x2142002c001000a 0x5a43a9400b8646 0xa14407873b0016) (w 0x1c740028001008a 0x163d78013003e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2064632),(1,253),(2,16912810048),(3,1148554809681158351),(4,138555176853569),(6,16912810089),(8,841831266974871998401402544134),(11,9445602264382564458653),(13,2097404),(14,76170517746782523888746549),(18,1031448573509222600),(21,141298586435688),(22,127006345175209),(23,69124845825574729887147274759240548393),(26,140750441799847),(27,1477237307995660356),(28,1135033015346733189),(31,1135044008248418409),(34,1474612),(35,92915846938676),(36,111230473464371325520642113),(38,869287647822094469),(41,11342266472),(49,33551491928950896100589612),(55,10470228033),(56,636378256888247587233894375559),(57,8523427196331791556740),(58,138551955366025),(60,16711745688),(63,130869946544378410569113608),(64,76171513915995198587478081),(130,1134994527540666500),(157,1121506819476496534),(172,136900539924584),(196,12101532526851450544135),(244,6912966729),(292,1121506819476496532),(293,4899381277),(302,1153027619291512989),(303,9298190461721243885704),(329,103915996954781),(342,16912728129),(343,136905708085401),(399,140200551784613),(407,140754401828966),(436,139654890201280),(448,140754200109209),(469,76170296390356139490033798),(519,1477237857684365380),(549,17181909223),(734,1823994134176776196),(753,11363487112520941248532),(767,3547433),(778,3547445),(796,1153027620096778399),(808,3514697),(827,14905446628856040955950),(836,13134550210374361751588),(839,138548264091780),(842,3481957),(843,972888030967963781),(855,3481969),(873,126034354072493372836585513),(1026,22952075337),(1055,3416405),(1094,130857387475113),(1144,10920927384338698674214),(1156,1477220814649892889),(1168,3481929),(1179,1134976378819821592),(1194,186923755315220),(1208,16711999704),(1222,124807187701924),(1293,1657381842846081063),(1363,136905171460325),(1399,127004935749768),(1442,118757524660360),(1455,6235715655576511996049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x62402e807f0ca5 0xbc23786888017 0x64c332883f0d2a 0x20438e400f86e2) (w 0x433889211212 0x20141c580050f0a 0x560b980048027 0x1419e858906d1)) (q (w 0x1e400040198002 0x5449b401f8742 0x44400c8291002b 0x286c33b4021803e) (w 0x17fc36986b311e2 0x103c329864b0ca2 0x3c00580110b7a 0x2e20b826306e2))) (q (q (w 0x2a9c2ca801d0559 0x2c008c7e50896 0x150400687c70fee 0x440180050f0a) (w 0x34406d8019003e 0xda005c0210f36 0x7a433884291242 0x105c00587ef100a)) (q (w 0x12416d80628017 0x185435785e30536 0x19d4338845308ae 0xa143cd880503d2) (w 0x1e143e3801304fa 0x2c1d08005001a 0x4400789548027 0x1e141318541001a)))) (q (q (q (w 0x7c00c8803000a 0x4c3f7800b0002 0x6400f8111002a 0x1400480008017) (w 0xcba002c00b0fb2 0x1c741c087d90972 0x2e5a283aa8013 0x5c43d782750df9)) (q (w 0x1443a981f502e6 0x22434b800b020a 0x1ebc02686fc8017 0x3c40bc81770062) (w 0x4ec5a2800b0e76 0x2e044843b0492 0x1c74005824b0fb1 0x3600080050522))) (q (q (w 0x1fdc007c03f0055 0x972008c0050002 0x9d40fa8011006a 0x5c31c4011800a) (w 0x1400087f7001e 0x1bf404180108027 0x14009875302e2 0x1a3c01280708023)) (q (w 0x2d7c00384750072 0x1d4c2d687ef0fca 0x2425c84c50dfa 0x1ebc029817f02e6) (w 0x2c3ec87f70022 0xa4400080050e3a 0x1eba003c00d0e76 0x401f800702fa))))) (q (q (q (w 0x43fb8159000a 0x3c00d4007800a 0x2600080050fee 0x1f9423a803900e5) (w 0x1f6425c84c50fde 0x140e681f48017 0xb418f8aee801b 0x11422585ad001a)) (q (w 0x240008007000a 0xb42cb888c801b 0x16b44b8800d0766 0x1fdc023800b0896) (w 0x40028007008a 0xa4c037400d8012 0x97c29e898d055e 0x2c00487af0b5a))) (q (q (w 0x69c0fb81f30482 0x343f784af0fca 0x1c0238001008a 0x6c03a87f7000a) (w 0x1143fb80470016 0x18005000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4166,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3517⟩,⟨Z183,(R u57 Z1245 57),(R Z2563 u58 58),Z3760⟩,⟨Z539,Z1545,(R u56 Z2815 56),Z3918⟩,⟨(R u16 Z798 16),(R Z1759 u106 106),(R Z3206 u122 122),Z4029⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1105 85),Z2050,Z3604⟩,⟨Z346,Z1331,(R Z2620 u59 59),Z3792⟩,⟨(R Z615 u92 92),(R u91 Z1584 91),(R u57 Z2923 57),Z3940⟩,⟨Z921,Z1818,Z3263,Z4066⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3644⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2657,Z3858⟩,⟨Z705,(R u16 Z1609 16),(R u121 (R u91 Z3029 91) 121),Z3963⟩,⟨Z946,(R Z1869 u116 116),Z3328,Z4094⟩⟩,⟨⟨Z157,Z1199,(R (R Z2377 u106 106) u112 112),Z3707⟩,⟨Z488,(R Z1524 u62 62),(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨(R Z772 u80 80),(R u37 (R u1 Z1672 1) 37),(R u57 Z3117 57),Z3993⟩,⟨(R Z1011 u28 28),(R u37 Z1913 37),Z3475,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u101 Z1998 101),Z3559⟩,⟨Z187,(R u121 Z1271 121),(R (R Z2588 u116 116) u122 122),Z3764⟩,⟨(R u91 Z546 91),Z1553,Z2850,Z3923⟩,⟨(R u21 (R u1 Z849 1) 21),(R u43 Z1770 43),Z3211,Z4035⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u42 Z2135 42),Z3611⟩,⟨Z395,(R Z1339 u122 122),(R Z2644 u116 116),Z3826⟩,⟨Z645,Z1588,(R u121 Z2935 121),Z3946⟩,⟨Z925,(R Z1839 u44 44),Z3303,Z4073⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R u101 Z2313 101),Z3652⟩,⟨(R u65 Z447 65),(R u21 Z1462 21),Z2661,Z3863⟩,⟨(R Z720 u80 80),Z1634,Z3052,Z3969⟩,⟨Z969,(R u101 Z1889 101),Z3339,(R Z4100 u62 62)⟩⟩,⟨⟨Z163,Z1213,(R (R Z2430 u107 107) u112 112),Z3715⟩,⟨Z499,Z1530,(R Z2778 u62 62),Z3897⟩,⟨(R u48 (R u16 Z781 16) 48),(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z4006⟩,⟨Z1016,(R u101 Z1937 101),Z3498,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1076,(R u56 Z2017 56),Z3568⟩,⟨Z288,Z1288,(R (R Z2593 u116 116) u122 122),Z3775⟩,⟨Z565,Z1563,(R u56 Z2865 56),Z3928⟩,⟨Z897,(R u43 Z1782 43),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4042⟩⟩,⟨⟨(R u65 Z69 65),Z1128,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3615⟩,⟨(R Z403 u80 80),(R u91 Z1384 91),Z2649,Z3830⟩,⟨Z651,Z1595,(R u121 Z2939 121),Z3953⟩,⟨Z929,Z1846,Z3317,Z4078⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),Z2329,Z3658⟩,⟨(R u42 Z469 42),(R u85 Z1487 85),(R u56 Z2666 56),Z3870⟩,⟨Z724,(R (R Z1653 u80 80) u92 92),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3978⟩,⟨(R u91 Z979 91),(R u101 Z1894 101),Z3359,Z4107⟩⟩,⟨⟨Z175,Z1220,(R u57 Z2490 57),Z3721⟩,⟨(R Z510 u106 106),Z1537,Z2799,Z3905⟩,⟨(R u48 (R u16 Z786 16) 48),(R u42 Z1726 42),Z3186,Z4017⟩,⟨(R (R Z1037 u92 92) u116 116),Z1957,Z3505,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1081 21),(R u48 Z2029 48),Z3599⟩,⟨Z333,(R (R Z1310 u28 28) u58 58),(R Z2615 u59 59),Z3786⟩,⟨Z595,(R Z1579 u27 27),(R u56 Z2882 56),Z3935⟩,⟨Z903,Z1801,Z3247,Z4047⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3635⟩,⟨(R u1 Z408 1),(R (R u91 Z1391 91) u92 92),(R u56 Z2653 56),Z3835⟩,⟨(R Z670 u69 69),Z1599,(R u121 Z2944 121),Z3958⟩,⟨(R Z933 u81 81),(R Z1865 u116 116),Z3322,Z4088⟩⟩,⟨⟨Z141,(R u56 Z1189 56),(R u48 (R u42 Z2342 42) 48),Z3665⟩,⟨(R u42 Z478 42),Z1500,(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨Z761,(R (R Z1657 u80 80) u92 92),(R (R Z3101 u92 92) u122 122),Z3983⟩,⟨(R Z985 u81 81),(R u101 (R Z1904 u69 69) 101),Z3427,(R Z4112 u62 62)⟩⟩,⟨⟨Z179,(R Z1231 u120 120),Z2541,Z3735⟩,⟨(R u43 Z521 43),Z1541,(R u56 Z2811 56),Z3913⟩,⟨(R u48 (R u16 Z793 16) 48),(R u42 Z1732 42),Z3198,Z4022⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z3510,(R Z4159 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4167 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1060 85),(R u101 Z1995 101),Z3521⟩,⟨Z184,(R Z1256 u27 27),(R Z2565 u58 58),Z3761⟩,⟨(R u91 Z541 91),Z1546,Z2823,Z3919⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1760 u106 106),(R Z3207 u122 122),Z4031⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1106 85),(R (R Z2058 u112 112) u120 120),Z3606⟩,⟨(R Z348 u69 69),(R (R Z1336 u92 92) u122 122),Z2636,Z3816⟩,⟨(R (R Z616 u80 80) u92 92),(R u91 Z1585 91),(R u57 Z2925 57),Z3941⟩,⟨Z922,Z1819,Z3291,Z4067⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),(R u37 Z2284 37),Z3645⟩,⟨(R u65 Z441 65),(R u21 Z1455 21),(R u56 Z2658 56),Z3859⟩,⟨Z715,(R u16 Z1614 16),(R u121 Z3036 121),Z3964⟩,⟨(R Z957 u27 27),(R u37 Z1873 37),Z3331,Z4097⟩⟩,⟨⟨Z160,(R u56 Z1200 56),Z2424,Z3708⟩,⟨Z491,(R Z1525 u62 62),(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨(R Z773 u80 80),(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),Z4001⟩,⟨(R Z1013 u28 28),(R u101 Z1932 101),Z3488,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u101 Z2000 101),Z3560⟩,⟨Z190,(R u121 (R u91 Z1274 91) 121),(R (R Z2589 u116 116) u122 122),Z3765⟩,⟨(R u91 Z550 91),Z1557,Z2851,Z3925⟩,⟨Z883,(R u43 Z1773 43),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1110 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3612⟩,⟨(R Z400 u80 80),(R (R Z1340 u92 92) u122 122),(R Z2645 u116 116),Z3827⟩,⟨Z647,Z1589,(R u121 Z2936 121),Z3947⟩,⟨Z926,(R Z1842 u44 44),(R (R Z3311 u112 112) u120 120),Z4074⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R u101 Z2317 101),Z3653⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2663,Z3864⟩,⟨(R Z721 u80 80),Z1636,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3973⟩,⟨(R u91 Z970 91),(R u101 Z1890 101),Z3341,Z4101⟩⟩,⟨⟨Z172,Z1214,(R u48 (R u16 Z2450 16) 48),Z3716⟩,⟨Z502,Z1532,Z2796,Z3898⟩,⟨(R u16 Z783 16),(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z4011⟩,⟨Z1018,(R u101 Z1939 101),Z3500,Z4149⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1077 21),(R u56 (R u48 Z2019 48) 56),Z3569⟩,⟨Z290,Z1293,Z2594,Z3776⟩,⟨(R u16 Z566 16),Z1569,(R u56 Z2875 56),Z3932⟩,⟨Z898,(R u43 Z1785 43),Z3241,Z4043⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3619⟩,⟨(R Z404 u80 80),(R (R u91 Z1388 91) u92 92),Z2650,Z3831⟩,⟨Z654,(R u91 Z1596 91),(R u121 Z2941 121),Z3954⟩,⟨(R Z930 u81 81),Z1853,Z3318,Z4079⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u48 (R u42 Z2330 42) 48),Z3660⟩,⟨(R u42 Z472 42),(R u85 Z1488 85),Z2700,Z3871⟩,⟨(R u16 Z725 16),(R Z1654 u92 92),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z3979 u62 62)⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),Z3410,Z4108⟩⟩,⟨⟨Z176,Z1222,Z2511,Z3722⟩,⟨Z512,Z1538,(R Z2802 u120 120),Z3906⟩,⟨(R u48 (R u16 Z787 16) 48),(R u42 Z1727 42),Z3187,Z4019⟩,⟨(R (R Z1039 u92 92) u116 116),Z1958,Z3506,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1085 21),(R u56 Z2030 56),Z3601⟩,⟨Z334,(R (R Z1311 u28 28) u58 58),(R Z2616 u59 59),Z3787⟩,⟨(R (R Z612 u80 80) u92 92),(R u91 Z1580 91),(R (R u56 Z2883 56) u64 64),Z3937⟩,⟨Z906,Z1810,Z3258,(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),Z2269,Z3637⟩,⟨(R u1 Z420 1),(R (R u91 Z1392 91) u92 92),(R u56 Z2654 56),Z3837⟩,⟨Z671,Z1603,(R (R u121 Z2945 121) u122 122),(R Z3959 u62 62)⟩,⟨(R Z934 u81 81),Z1866,Z3323,Z4089⟩⟩,⟨⟨Z149,Z1193,Z2365,Z3668⟩,⟨(R u42 Z479 42),Z1501,(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨Z762,(R (R Z1658 u80 80) u92 92),(R (R (R Z3102 u92 92) u116 116) u122 122),Z3987⟩,⟨Z989,(R u37 Z1906 37),Z3430,Z4113⟩⟩,⟨⟨Z180,(R Z1232 u120 120),Z2551,Z3756⟩,⟨(R u43 Z525 43),Z1542,(R u56 Z2812 56),Z3915⟩,⟨(R u48 (R u16 Z795 16) 48),Z1735,Z3199,Z4026⟩,⟨(R u21 Z1046 21),(R Z1983 u47 47),Z3512,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1062 85),(R u101 Z1996 101),Z3522⟩,⟨Z185,(R u121 (R u91 Z1265 91) 121),(R Z2566 u58 58),Z3762⟩,⟨Z543,Z1548,Z2824,Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1763 u106 106),(R Z3209 u122 122),(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R u121 Z2109 121),Z3608⟩,⟨(R Z349 u69 69),(R (R Z1337 u92 92) u122 122),(R Z2641 u116 116),Z3817⟩,⟨(R (R Z617 u80 80) u92 92),(R u91 Z1586 91),(R u57 Z2927 57),Z3943⟩,⟨Z923,Z1821,Z3294,Z4071⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R (R Z2299 u41 41) u47 47),Z3649⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R u56 Z2659 56),Z3861⟩,⟨(R Z718 u80 80),(R u16 Z1620 16),(R u121 (R u91 Z3038 91) 121),Z3966⟩,⟨(R Z962 u27 27),(R u37 Z1879 37),Z3333,Z4098⟩⟩,⟨⟨Z161,(R u56 Z1201 56),Z2428,Z3712⟩,⟨Z496,Z1527,Z2753,Z3886⟩,⟨(R Z775 u80 80),(R u101 (R u65 Z1692 65) 101),(R Z3129 u62 62),Z4003⟩,⟨(R Z1014 u28 28),(R u101 Z1934 101),Z3495,(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),Z2011,Z3563⟩,⟨Z284,(R u121 (R u91 Z1277 91) 121),(R (R Z2591 u116 116) u122 122),Z3773⟩,⟨(R u91 Z555 91),Z1561,(R Z2855 u120 120),Z3926⟩,⟨Z894,(R u43 Z1774 43),(R (R Z3233 u59 59) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1111 85),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3613⟩,⟨(R Z401 u80 80),(R u91 Z1378 91),Z2646,Z3828⟩,⟨Z648,(R u91 Z1591 91),(R u121 Z2937 121),Z3948⟩,⟨Z927,(R Z1843 u44 44),(R (R Z3314 u112 112) u120 120),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1169 85),(R u101 Z2320 101),Z3654⟩,⟨Z455,(R u85 Z1481 85),(R u56 Z2664 56),Z3866⟩,⟨Z722,Z1641,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3974⟩,⟨(R u91 Z971 91),(R u101 Z1891 101),Z3351,Z4102⟩⟩,⟨⟨Z173,Z1216,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3718⟩,⟨(R Z507 u106 106),Z1533,Z2797,Z3901⟩,⟨(R u48 (R u16 Z784 16) 48),Z1712,(R u121 Z3143 121),(R Z4013 u62 62)⟩,⟨Z1021,(R u101 Z1940 101),Z3501,Z4151⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1078 21),(R u56 (R u48 Z2025 48) 56),Z3570⟩,⟨(R Z298 u69 69),Z1296,Z2600,Z3780⟩,⟨(R u16 Z570 16),Z1573,(R (R u56 Z2880 56) u64 64),Z3933⟩,⟨Z899,Z1788,Z3245,Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3620⟩,⟨(R Z405 u80 80),(R (R u91 Z1389 91) u92 92),Z2651,Z3832⟩,⟨Z660,(R u91 Z1597 91),(R u121 Z2942 121),Z3955⟩,⟨(R Z931 u81 81),Z1855,Z3319,Z4080⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u42 Z2336 42),Z3661⟩,⟨(R u42 Z475 42),(R u85 Z1493 85),(R u37 (R u21 Z2710 21) 37),Z3872⟩,⟨(R u16 Z730 16),(R (R Z1655 u80 80) u92 92),(R (R Z3099 u116 116) u122 122),Z3980⟩,⟨Z981,(R u101 Z1896 101),Z3412,Z4109⟩⟩,⟨⟨Z177,Z1225,(R u121 Z2516 121),Z3724⟩,⟨(R u43 Z516 43),Z1539,(R Z2803 u120 120),Z3910⟩,⟨(R u48 (R u16 Z790 16) 48),(R u42 Z1729 42),Z3188,Z4020⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1959 37),Z3508,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1103 85),(R u56 (R u48 Z2031 48) 56),Z3602⟩,⟨Z335,(R (R Z1312 u28 28) u58 58),(R Z2618 u59 59),Z3789⟩,⟨(R Z613 u80 80),Z1582,(R (R u56 Z2884 56) u64 64),(R Z3938 u62 62)⟩,⟨Z908,(R Z1813 u107 107),Z3259,Z4049⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3639⟩,⟨(R Z429 u41 41),(R u91 Z1393 91),Z2655,Z3840⟩,⟨Z702,Z1606,(R u121 Z3026 121),Z3960⟩,⟨Z936,(R Z1867 u116 116),Z3325,Z4090⟩⟩,⟨⟨Z151,Z1194,Z2375,Z3670⟩,⟨Z480,Z1511,(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨Z766,Z1659,(R (R (R Z3104 u92 92) u116 116) u122 122),Z3989⟩,⟨Z992,(R u37 Z1910 37),Z3439,Z4141⟩⟩,⟨⟨Z181,Z1235,Z2560,Z3758⟩,⟨(R u43 Z530 43),Z1543,(R u56 Z2813 56),(R Z3916 u62 62)⟩,⟨(R u48 (R u16 Z796 16) 48),Z1750,Z3204,Z4027⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),Z3514,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1064 85),(R u101 Z1997 101),Z3524⟩,⟨Z186,(R u121 Z1268 121),(R Z2567 u58 58),Z3763⟩,⟨(R u91 Z544 91),Z1550,Z2849,Z3922⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R Z3210 u122 122),Z4033⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R (R Z2112 u106 106) u107 107),Z3609⟩,⟨Z353,(R (R Z1338 u92 92) u122 122),(R Z2642 u116 116),Z3823⟩,⟨(R Z642 u5 5),Z1587,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3944⟩,⟨Z924,Z1822,Z3297,Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),(R u101 Z2304 101),Z3651⟩,⟨(R u65 Z446 65),(R u21 Z1458 21),(R u56 Z2660 56),Z3862⟩,⟨(R Z719 u80 80),(R (R Z1628 u28 28) u64 64),(R u121 (R u91 Z3040 91) 121),Z3968⟩,⟨(R u91 Z967 91),(R u37 (R Z1888 u5 5) 37),Z3337,(R Z4099 u62 62)⟩⟩,⟨⟨Z162,(R u56 Z1202 56),(R (R Z2429 u107 107) u112 112),Z3713⟩,⟨Z497,Z1529,(R u56 Z2766 56),Z3895⟩,⟨(R u16 Z780 16),(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),Z4005⟩,⟨(R Z1015 u28 28),(R u101 Z1936 101),Z3496,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u48 Z2016 48),Z3564⟩,⟨Z287,(R u121 Z1280 121),(R Z2592 u122 122),Z3774⟩,⟨(R Z560 u107 107),Z1562,(R Z2856 u120 120),Z3927⟩,⟨Z896,Z1775,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3614⟩,⟨Z402,(R u91 Z1381 91),(R u56 Z2648 56),Z3829⟩,⟨Z650,(R u91 Z1592 91),(R u121 Z2938 121),Z3949⟩,⟨Z928,(R Z1844 u44 44),(R (R Z3315 u112 112) u120 120),(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),Z2325,Z3656⟩,⟨Z459,(R u85 Z1482 85),(R u56 Z2665 56),Z3868⟩,⟨(R Z723 u80 80),Z1647,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3976⟩,⟨Z972,(R u101 Z1892 101),Z3357,Z4106⟩⟩,⟨⟨Z174,Z1219,Z2488,Z3719⟩,⟨(R Z509 u106 106),Z1536,Z2798,Z3903⟩,⟨(R u16 Z785 16),(R u42 Z1723 42),(R u121 Z3144 121),Z4015⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z3503,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1080 21),(R u56 (R u48 Z2028 48) 56),Z3598⟩,⟨Z331,Z1305,Z2613,Z3784⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1574 u27 27),(R (R u56 Z2881 56) u64 64),Z3934⟩,⟨Z901,Z1797,Z3246,Z4045⟩⟩,⟨⟨Z87,(R u21 Z1131 21),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3632⟩,⟨Z406,(R (R u91 Z1390 91) u92 92),(R u56 Z2652 56),Z3833⟩,⟨(R Z669 u69 69),(R u91 Z1598 91),(R u121 Z2943 121),Z3956⟩,⟨(R Z932 u81 81),Z1859,Z3321,Z4087⟩⟩,⟨⟨Z139,Z1188,(R u48 (R u42 Z2340 42) 48),Z3663⟩,⟨(R u42 Z477 42),Z1496,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨Z736,(R Z1656 u80 80),(R (R (R Z3100 u92 92) u116 116) u122 122),Z3981⟩,⟨(R u91 Z982 91),(R u101 Z1901 101),Z3424,Z4111⟩⟩,⟨⟨Z178,(R Z1230 u120 120),(R Z2537 u81 81),Z3733⟩,⟨(R u43 Z519 43),Z1540,Z2806,Z3911⟩,⟨(R u48 (R u16 Z792 16) 48),(R u42 Z1730 42),Z3192,Z4021⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1970 37),Z3509,(R Z4158 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1104 85),Z2044,Z3603⟩,⟨Z343,(R (R Z1314 u28 28) u58 58),(R Z2619 u59 59),Z3791⟩,⟨(R (R Z614 u80 80) u92 92),Z1583,(R (R u56 Z2885 56) u64 64),Z3939⟩,⟨Z920,(R Z1815 u107 107),Z3260,Z4065⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3641⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),Z2656,Z3854⟩,⟨Z703,Z1608,(R u121 Z3027 121),Z3961⟩,⟨Z943,(R Z1868 u116 116),Z3327,Z4092⟩⟩,⟨⟨Z155,(R u56 Z1195 56),(R (R Z2376 u106 106) u112 112),Z3680⟩,⟨Z486,Z1512,(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨(R Z771 u80 80),(R u37 (R u1 Z1666 1) 37),Z3105,Z3990⟩,⟨(R Z1010 u28 28),(R u37 Z1911 37),Z3441,Z4142⟩⟩,⟨⟨Z182,(R u57 Z1242 57),(R Z2562 u58 58),Z3759⟩,⟨(R Z533 u27 27),Z1544,(R u56 Z2814 56),Z3917⟩,⟨(R u48 (R u16 Z797 16) 48),Z1754,(R Z3205 u122 122),Z4028⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),Z3515,(R Z4165 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
