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
private def s2518309 : Store4 := (node (node (node (node (node (lf 57349) (lf 4161060886) (lf 123709957996704) (lf 1597524)) (node (lf 7674638247921714299016) (lf 811075) (lf 9372022478413690945710) (lf 7674638247921714299016)) (node (lf 423372451980984342) (lf 1053962173398220994) (lf 3244349) (lf 423372451980984342)) (node (lf 1532077) (lf 14899929238) (lf 10469802012) (lf 1532077))) (node (node (lf 2483101701) (lf 35738221977645) (lf 468430992672604198) (lf 117661166649416)) (node (lf 29139004465157) (lf 47834058006599) (lf 811091) (lf 29139004465157)) (node (lf 15101075617) (lf 5436465223) (lf 3342667) (lf 15101075617)) (node (lf 8707709976289488437388) (lf 53332555767837) (lf 1335380) (lf 8707709976289488437388))) (node (node (lf 10134560903) (lf 532543) (lf 7047258153) (lf 126458199326806)) (node (lf 14429642899) (lf 127008023044231) (lf 140203773386943) (lf 14429642899)) (node (lf 88253503491431971867082756) (lf 53331750363153) (lf 3342703) (lf 88253503491431971867082756)) (node (lf 12819226767) (lf 6510338135) (lf 123156577386536) (lf 12819226767))) (node (node (lf 110512261111941) (lf 35738221944865) (lf 1639370194860736556) (lf 17046683755)) (node (lf 119857237680274) (lf 1044949476249731208) (lf 3211529) (lf 119857237680274)) (node (lf 26940786663461) (lf 6107603027) (lf 123154966773776) (lf 26940786663461)) (node (lf 7084346957107568115856) (lf 140202699579599) (lf 1925172) (lf 7084346957107568115856)))) (node (node (node (lf 1106053) (lf 4228358203) (lf 55531981545509) (lf 15033983072)) (node (lf 1543675923) (lf 46734412161093) (lf 16040927409) (lf 1543675923)) (node (lf 6509830173) (lf 7315529805) (lf 3178821) (lf 6509830173)) (node (lf 1532067) (lf 6241869907) (lf 139648446742556) (lf 1532067))) (node (node (lf 10000343173) (lf 11658630518499585654812) (lf 130857454854310) (lf 13422649416)) (node (lf 10182836931262867980292) (lf 47833655336967) (lf 8523833435) (lf 10182836931262867980292)) (node (lf 811043) (lf 7449731143) (lf 3277149) (lf 811043)) (node (lf 7449485359) (lf 12839352759550854397980) (lf 1335396) (lf 7449485359))) (node (node (lf 13356032135) (lf 8523358271) (lf 15638257833) (lf 15033204832)) (node (lf 828750302433935496) (lf 44535120453701) (lf 140203706269886) (lf 828750302433935496)) (node (lf 94569074278532) (lf 15101206735) (lf 3277179) (lf 94569074278532)) (node (lf 35737416622097) (lf 6376087639) (lf 15771959336) (lf 35737416622097))) (node (node (lf 13490266249) (lf 35738289045536) (lf 15906480301) (lf 13490266249)) (node (lf 51131384569883) (lf 745551) (lf 3178789) (lf 51131384569883)) (node (lf 468396903785332744) (lf 50583239802948) (lf 139647641436176) (lf 468396903785332744)) (node (lf 483379) (lf 53332690051153) (lf 109964048269376) (lf 483379)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 486444291670442020) (lf 15436636262)) (node (lf 10134659219) (lf 55530236715013) (lf 130857723298000) (lf 10134659219)) (node (lf 53330676293661) (lf 14832771277) (lf 3227975) (lf 53330676293661)) (node (lf 3288703013) (lf 14967087323) (lf 1335348) (lf 3288703013))) (node (node (lf 13221666949) (lf 12953559213) (lf 130857387475110) (lf 15033172052)) (node (lf 85771907383428) (lf 98531217785703672605851654) (lf 1941725) (lf 85771907383428)) (node (lf 29140078370853) (lf 14966972615) (lf 3342691) (lf 29140078370853)) (node (lf 4228243471) (lf 15101304989) (lf 17046986878) (lf 4228243471))) (node (node (lf 40134926016521) (lf 516143) (lf 1925227) (lf 139653010145376)) (node (lf 101165808402568) (lf 3837283095438648967176) (lf 3195139) (lf 101165808402568)) (node (lf 6912548903) (lf 14027432137) (lf 10939924496) (lf 6912548903)) (node (lf 11215908654132681342992) (lf 8523604055) (lf 1597492) (lf 11215908654132681342992))) (node (node (lf 112709673787525) (lf 869299194305118368) (lf 69826438094895) (lf 112709673787525)) (node (lf 3394471143134332092428) (lf 1679555) (lf 3162411) (lf 3394471143134332092428)) (node (lf 6789194545579406164104) (lf 1761367) (lf 10469408796) (lf 6789194545579406164104)) (node (lf 33538661720085) (lf 436900847076114464) (lf 12885721152) (lf 33538661720085)))) (node (node (node (lf 1597587) (lf 1548349) (lf 56631493189671) (lf 1925315)) (node (lf 1220629) (lf 112713432342661) (lf 129757943038128) (lf 1220629)) (node (lf 15100813469) (lf 14832738445) (lf 3195211) (lf 15100813469)) (node (lf 7315234853) (lf 1810525) (lf 1335363) (lf 7315234853))) (node (node (lf 4764803079) (lf 1564735) (lf 57731273498665) (lf 1925204)) (node (lf 188423) (lf 118210990497927) (lf 69827176546398) (lf 188423)) (node (lf 55528088969221) (lf 1712209) (lf 3342701) (lf 55528088969221)) (node (lf 12819243183) (lf 69825498701915) (lf 13087604776) (lf 12819243183))) (node (node (lf 11342520455) (lf 140200686117039) (lf 1007723) (lf 17046683748)) (node (lf 10404369013426366930962) (lf 1044949476249747652) (lf 3293443) (lf 10404369013426366930962)) (node (lf 88859811084653856798556166) (lf 15101206729) (lf 9664225296) (lf 88859811084653856798556166)) (node (lf 12953460909) (lf 123710025162959) (lf 15033172020) (lf 12953460909))) (node (node (lf 9961593105863934074886) (lf 1597507) (lf 16040911023) (lf 9961593105863934074886)) (node (lf 8117414157133615939732) (lf 1794255) (lf 3309867) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 51682885550102) (lf 109961632350236) (lf 8560118009301034123400)) (node (lf 32988905898004) (lf 123710025212113) (lf 139650862661696) (lf 32988905898004))))) (node (node (node (node (lf 155655) (lf 12953526441) (lf 123709823778976) (lf 14362001475)) (node (lf 7674638256168252850312) (lf 1614019) (lf 16040960233) (lf 7674638256168252850312)) (node (lf 423372451980984334) (lf 1679437) (lf 3277117) (lf 423372451980984334)) (node (lf 1925293) (lf 14430027926) (lf 126454307012636) (lf 1925293))) (node (node (lf 2483200005) (lf 35738221977629) (lf 495453140528185382) (lf 123158724870216)) (node (lf 46731190509573) (lf 56630151028807) (lf 811059) (lf 46731190509573)) (node (lf 303139) (lf 6376005711) (lf 3178833) (lf 303139)) (node (lf 3288719399) (lf 53332555702301) (lf 14362632278) (lf 3288719399))) (node (node (lf 13355786375) (lf 8523358271) (lf 57731139051561) (lf 14362173526)) (node (lf 14429642887) (lf 7896134315035445444742) (lf 17114710238) (lf 14429642887)) (node (lf 88255274378863047984037892) (lf 12396576851988690042896) (lf 3252619) (lf 88255274378863047984037892)) (node (lf 16040583343) (lf 69825498701903) (lf 11275108392) (lf 16040583343))) (node (node (lf 11342585993) (lf 35738289143856) (lf 1941709) (lf 17047576702)) (node (lf 119859250954395) (lf 647245) (lf 3211535) (lf 119859250954395)) (node (lf 22542605918217) (lf 5704933395) (lf 9664495632) (lf 22542605918217)) (node (lf 434227) (lf 1008928926708973774) (lf 17046683700) (lf 434227)))) (node (node (node (lf 1204357) (lf 8254890043) (lf 486445941139456068) (lf 819267)) (node (lf 1812127763) (lf 55530505183301) (lf 15906709713) (lf 1812127763)) (node (lf 4362346513) (lf 6241755205) (lf 3227973) (lf 4362346513)) (node (lf 1925307) (lf 8255152219) (lf 11274616867) (lf 1925307))) (node (node (lf 11074084997) (lf 12953559227) (lf 1071984270166769830) (lf 15772221512)) (node (lf 10182981046450943836164) (lf 56629748359175) (lf 8523833403) (lf 10182981046450943836164)) (node (lf 1351843) (lf 7449862223) (lf 3342685) (lf 1351843)) (node (lf 4228243495) (lf 15101305051) (lf 15436374118) (lf 4228243495))) (node (node (lf 1122313) (lf 516155) (lf 128108608430249) (lf 126458870415456)) (node (lf 87970997764232) (lf 40136939708425) (lf 140203706269886) (lf 87970997764232)) (node (lf 1368103) (lf 123709085573265) (lf 3309947) (lf 1368103)) (node (lf 35737416605713) (lf 8523604059) (lf 139649252048936) (lf 35737416605713))) (node (node (lf 7379454313395251101828) (lf 35738154827808) (lf 1957999) (lf 7379454313395251101828)) (node (lf 51129505521685) (lf 745539) (lf 3227941) (lf 51129505521685)) (node (lf 468400752277372936) (lf 50583239802900) (lf 10469269532) (lf 468400752277372936)) (node (lf 417811) (lf 53332690051105) (lf 12885590080) (lf 417811)))) (node (node (node (lf 1335431) (lf 12685107355) (lf 486445941139210276) (lf 876611)) (node (lf 10403094675) (lf 55531042086981) (lf 130857723297968) (lf 10403094675)) (node (lf 53330676293649) (lf 15906513101) (lf 3293511) (lf 53330676293649)) (node (lf 4094042157) (lf 14832853147) (lf 12885426211) (lf 4094042157))) (node (node (lf 13221798021) (lf 12953559197) (lf 1908841) (lf 819284)) (node (lf 1237015) (lf 98531217821735768159698950) (lf 15839494332) (lf 1237015)) (node (lf 55528357437477) (lf 16040714439) (lf 3178861) (lf 55528357437477)) (node (lf 7449600047) (lf 14832738461) (lf 11274715176) (lf 7449600047))) (node (node (lf 9740061023700435124228) (lf 8523341871) (lf 893035) (lf 15435874404)) (node (lf 101165808386184) (lf 468414498119122952) (lf 3227907) (lf 101165808386184)) (node (lf 56627600613383) (lf 15101206733) (lf 92368640737296) (lf 56627600613383)) (node (lf 106114751783081) (lf 8523604047) (lf 13422362676) (lf 106114751783081))) (node (node (lf 112710479126669) (lf 869299194305052832) (lf 13503516619794991923246) (lf 112710479126669)) (node (lf 88521223397517) (lf 1794253) (lf 3195179) (lf 88521223397517)) (node (lf 8560118009301034123428) (lf 51682885648454) (lf 105563585773596) (lf 8560118009301034123428)) (node (lf 32988906012708) (lf 53332622934048) (lf 126456722931776) (lf 32988906012708)))) (node (node (node (lf 873787397950718084) (lf 35738222026805) (lf 61029808136231) (lf 17046683715)) (node (lf 29139004465171) (lf 109964384813188) (lf 1007715) (lf 29139004465171)) (node (lf 123705863938193) (lf 15906480269) (lf 3244363) (lf 123705863938193)) (node (lf 7315365933) (lf 53332555817045) (lf 1597603) (lf 7315365933))) (node (node (lf 2617434119) (lf 4362592315) (lf 7047274569) (lf 17046683732)) (node (lf 5838659591) (lf 127007083520135) (lf 69827176546366) (lf 5838659591)) (node (lf 55528894341157) (lf 53331750412361) (lf 3211631) (lf 55528894341157)) (node (lf 16040468655) (lf 6510338139) (lf 109962437656616) (lf 16040468655))) (node (node (lf 13490004103) (lf 105565935583406) (lf 1941739) (lf 15435915366)) (node (lf 120407060603027) (lf 936859236700815496) (lf 3326211) (lf 120407060603027)) (node (lf 127005338443943) (lf 14027399313) (lf 13087408144) (lf 127005338443943)) (node (lf 12953460905) (lf 140202833862871) (lf 819252) (lf 12953460905))) (node (node (lf 113261375774854) (lf 565315) (lf 17114718415) (lf 113261375774854)) (node (lf 8117414157133615890572) (lf 1925327) (lf 3326251) (lf 8117414157133615890572)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 10469670940) (lf 8560118009301034107016)) (node (lf 4161159206) (lf 123709958095056) (lf 13422362691) (lf 4161159206))))) (node (node (node (node (lf 548871) (lf 12886417576) (lf 6913040483) (lf 14362894422)) (node (lf 7674638256168252833928) (lf 1630403) (lf 16040960209) (lf 7674638256168252833928)) (node (lf 1318945) (lf 5436448837) (lf 3326269) (lf 1318945)) (node (lf 1532079) (lf 122060220711062) (lf 10469859356) (lf 1532079))) (node (node (lf 4630683653) (lf 35738221912093) (lf 131407277777095) (lf 13422592072)) (node (lf 46732801187861) (lf 43435608825863) (lf 679987) (lf 46732801187861)) (node (lf 319523) (lf 7449747535) (lf 3211601) (lf 319523)) (node (lf 4228259887) (lf 51132995575837) (lf 15033720928) (lf 4228259887))) (node (node (lf 11208417415) (lf 4362592303) (lf 7047028777) (lf 15772336214)) (node (lf 10134659209) (lf 8486430125394151096454) (lf 17114710206) (lf 10134659209)) (node (lf 88255274414894044026257412) (lf 123709085573321) (lf 3187075) (lf 88255274414894044026257412)) (node (lf 1450033) (lf 6510338127) (lf 126455112319016) (lf 1450033))) (node (node (lf 13490069641) (lf 35738289143840) (lf 1941677) (lf 13490069641)) (node (lf 119859250946194) (lf 630851) (lf 3178773) (lf 119859250946194)) (node (lf 57727649128487) (lf 51132995624981) (lf 126453501706256) (lf 57727649128487)) (node (lf 3959857203) (lf 1144037465621479630) (lf 12885450816) (lf 3959857203)))) (node (node (node (lf 1335429) (lf 8254906427) (lf 486445941139456036) (lf 1597540)) (node (lf 3422740499) (lf 55531042054213) (lf 15906513073) (lf 3422740499)) (node (lf 6509830161) (lf 7315628109) (lf 3260741) (lf 6509830161)) (node (lf 1053944579064430754) (lf 6376087635) (lf 11275624488) (lf 1053944579064430754))) (node (node (lf 13221568645) (lf 12685107357) (lf 127558852591782) (lf 139651399532616)) (node (lf 10537312403) (lf 56630687883271) (lf 8255135803) (lf 10537312403)) (node (lf 1368227) (lf 14027448519) (lf 3318163) (lf 1368227)) (node (lf 3154436111) (lf 14832853149) (lf 1335403) (lf 3154436111))) (node (node (lf 40134925950983) (lf 8523341883) (lf 15638012073) (lf 15033262176)) (node (lf 101165808402580) (lf 44535120437257) (lf 3162371) (lf 101165808402580)) (node (lf 3154452519) (lf 14027448465) (lf 3342715) (lf 3154452519)) (node (lf 35737416572945) (lf 69825364418639) (lf 12885426228) (lf 35737416572945))) (node (node (lf 1155085) (lf 7121298999747529801888) (lf 69826438291535) (lf 1155085)) (node (lf 51131384602653) (lf 12175328519692063703106) (lf 3211559) (lf 51131384602653)) (node (lf 468400752277356552) (lf 46734747664404) (lf 10940022812) (lf 468400752277356552)) (node (lf 33538661834789) (lf 53332555735073) (lf 117660629778496) (lf 33538661834789)))) (node (node (node (lf 1597575) (lf 12819325083) (lf 1892455) (lf 1925187)) (node (lf 10403111059) (lf 55531042021381) (lf 130857723101360) (lf 10403111059)) (node (lf 10805813393) (lf 14832738501) (lf 3342663) (lf 10805813393)) (node (lf 7315267629) (lf 14967070875) (lf 12886237248) (lf 7315267629))) (node (node (lf 1105927) (lf 12684992669) (lf 7047274597) (lf 15435874388)) (node (lf 188435) (lf 118211393167559) (lf 2089087) (lf 188435)) (node (lf 29139809902597) (lf 16040845519) (lf 3244397) (lf 29139809902597)) (node (lf 4058562945784431820814) (lf 1826911) (lf 105564391079976) (lf 4058562945784431820814))) (node (node (lf 9740205138888510980100) (lf 1040447) (lf 909419) (lf 876644)) (node (lf 1269787) (lf 468418346611163144) (lf 3252619) (lf 1269787)) (node (lf 6912598055) (lf 123709085556881) (lf 9664102416) (lf 6912598055)) (node (lf 12953460911) (lf 123710025195735) (lf 688180) (lf 12953460911))) (node (node (lf 112710479093893) (lf 869299194036617376) (lf 13503584176538449985582) (lf 112710479093893)) (node (lf 103914654638235) (lf 1925325) (lf 3244331) (lf 103914654638235)) (node (lf 8560081976655523119240) (lf 51682885648406) (lf 10469531676) (lf 8560081976655523119240)) (node (lf 32988906012692) (lf 53332622835744) (lf 12885778496) (lf 32988906012692)))) (node (node (node (lf 1089541) (lf 35738222026781) (lf 495453140528414790) (lf 17047249022)) (node (lf 46731190509587) (lf 112163408068740) (lf 1007699) (lf 46731190509587)) (node (lf 12953329809) (lf 8707854109071898083468) (lf 3260747) (lf 12953329809)) (node (lf 12685025453) (lf 51133398294557) (lf 13423108168) (lf 12685025453))) (node (node (lf 4764917767) (lf 69823350956091) (lf 7047274537) (lf 123159664394326)) (node (lf 712727) (lf 127008023109831) (lf 69827176415294) (lf 712727)) (node (lf 55528357404677) (lf 53331750412305) (lf 3285391) (lf 55528357404677)) (node (lf 12819226791) (lf 53332690001999) (lf 11274977320) (lf 12819226791))) (node (node (lf 11342520453) (lf 139650796044462) (lf 1958123) (lf 15772467302)) (node (lf 120409073885339) (lf 1044945627757707400) (lf 3350935) (lf 120409073885339)) (node (lf 783718705347707014) (lf 15101206673) (lf 9664364560) (lf 783718705347707014)) (node (lf 11879653521) (lf 140202833862863) (lf 15435874356) (lf 11879653521))) (node (node (lf 44533509398543) (lf 581699) (lf 17114718383) (lf 44533509398543)) (node (lf 6375612439) (lf 1794243) (lf 3178801) (lf 6375612439)) (node (lf 10994736881380318609442) (lf 14899929286) (lf 117658213859356) (lf 10994736881380318609442)) (node (lf 4161159190) (lf 1013431976714698912) (lf 13423370312) (lf 4161159190))))) (node (node (node (node (lf 9518817198302440767492) (lf 1531963) (lf 106993846205060452603936802) (lf 15033172035)) (node (lf 1204243) (lf 1613893) (lf 16040927441) (lf 1204243)) (node (lf 4362346525) (lf 6241787981) (lf 3350935) (lf 4362346525)) (node (lf 1925295) (lf 6376104027) (lf 15771861020) (lf 1925295))) (node (node (lf 4630814725) (lf 33538661785629) (lf 130857454854342) (lf 126457259802696)) (node (lf 46732801122309) (lf 56630687899719) (lf 67076786634802) (lf 46732801122309)) (node (lf 417827) (lf 6375989319) (lf 3178845) (lf 417827)) (node (lf 3288719375) (lf 12839366271999406604316) (lf 819235) (lf 3288719375))) (node (node (lf 13355901063) (lf 69823350956079) (lf 15638257865) (lf 139652339056726)) (node (lf 12416458903) (lf 1646665) (lf 17114579134) (lf 12416458903)) (node (lf 92370051022980) (lf 14027448521) (lf 3219847) (lf 92370051022980)) (node (lf 35737416622121) (lf 8523620447) (lf 11275165736) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 292768064666468384) (lf 15906480301) (lf 110512261177481)) (node (lf 1286173) (lf 647235) (lf 3326235) (lf 1286173)) (node (lf 468400752277372964) (lf 51132995510293) (lf 15771762704) (lf 468400752277372964)) (node (lf 3557187603) (lf 1843297) (lf 13087801408) (lf 3557187603)))) (node (node (node (lf 1597573) (lf 4501284810151336230938) (lf 468429893160960036) (lf 15435874371)) (node (lf 3025491222364862709779) (lf 46734143692805) (lf 15638077617) (lf 3025491222364862709779)) (node (lf 6510092321) (lf 14027432133) (lf 3211591) (lf 6510092321)) (node (lf 1417261) (lf 8255168603) (lf 426019) (lf 1417261))) (node (node (lf 11074183301) (lf 106115557073053) (lf 1071984270166769830) (lf 14362001492)) (node (lf 10537312389) (lf 98530627489893313900199942) (lf 13946306040904549089338) (lf 10537312389)) (node (lf 1351717) (lf 14966989007) (lf 3309923) (lf 1351717)) (node (lf 7449468967) (lf 15101305037) (lf 1925283) (lf 7449468967))) (node (node (lf 40134925950981) (lf 8523341883) (lf 128108541313192) (lf 15772418144)) (node (lf 101165137297544) (lf 468418346611163204) (lf 3187075) (lf 101165137297544)) (node (lf 2751782919) (lf 123709085556937) (lf 85771570872336) (lf 2751782919)) (node (lf 11215841098488869093392) (lf 6376054863) (lf 548916) (lf 11215841098488869093392))) (node (node (lf 86321394720901) (lf 869299194305118384) (lf 69826438291503) (lf 86321394720901)) (node (lf 51131384569877) (lf 1695949) (lf 3309863) (lf 51131384569877)) (node (lf 128104984289447) (lf 50583239688212) (lf 92369446043676) (lf 128104984289447)) (node (lf 29140480991253) (lf 53332622934096) (lf 123158187999296) (lf 29140480991253)))) (node (node (node (lf 1335443) (lf 104466222637210) (lf 61029942616103) (lf 1597547)) (node (lf 84672462880915) (lf 97926681079912863791333380) (lf 130857454665904) (lf 84672462880915)) (node (lf 12953329821) (lf 15906611405) (lf 3162443) (lf 12953329821)) (node (lf 4094009381) (lf 122060556427418) (lf 548899) (lf 4094009381))) (node (node (lf 2617319431) (lf 864795044787617948) (lf 57731273498697) (lf 876628)) (node (lf 5838659603) (lf 127008023060679) (lf 69826438225983) (lf 5838659603)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 3309933) (lf 55528894308389)) (node (lf 11879702695) (lf 53332690034775) (lf 11274838056) (lf 11879702695))) (node (node (lf 9731907719) (lf 140200686117051) (lf 876643) (lf 1925220)) (node (lf 3959660571) (lf 468418346611146760) (lf 3260675) (lf 3959660571)) (node (lf 6912532487) (lf 14027432081) (lf 105562780467216) (lf 6912532487)) (node (lf 106114751766697) (lf 140202833862875) (lf 14362001460) (lf 106114751766697))) (node (node (lf 1171471) (lf 869298094524989600) (lf 17114718439) (lf 1171471)) (node (lf 8117288054694580748428) (lf 1695939) (lf 3260715) (lf 8117288054694580748428)) (node (lf 8560118005452542083208) (lf 47834259308566) (lf 13087506460) (lf 8560118005452542083208)) (node (lf 29140413874196) (lf 53332488618016) (lf 15772155968) (lf 29140413874196)))) (node (node (node (lf 1409359877) (lf 33539064504349) (lf 495453140528414758) (lf 13422461000)) (node (lf 46732801122323) (lf 1630279) (lf 1007667) (lf 46732801122323)) (node (lf 15100813457) (lf 1695823) (lf 3293515) (lf 15100813457)) (node (lf 15906218149) (lf 53332555767885) (lf 688163) (lf 15906218149))) (node (node (lf 4765048839) (lf 4362592303) (lf 7047258185) (lf 14362116182)) (node (lf 5838659591) (lf 118211393151111) (lf 69826371108926) (lf 5838659591)) (node (lf 55528894275589) (lf 53331750395977) (lf 3309935) (lf 55528894275589)) (node (lf 16040452263) (lf 69825498701911) (lf 117659019165736) (lf 16040452263))) (node (node (lf 13490004101) (lf 1581121) (lf 1941613) (lf 139653412798566)) (node (lf 102265051635858) (lf 1044949476249747592) (lf 3178761) (lf 102265051635858)) (node (lf 1384489) (lf 5839167571) (lf 117657408552976) (lf 1384489)) (node (lf 12953460881) (lf 140202699612375) (lf 876596) (lf 12953460881))) (node (node (lf 88520417992841) (lf 680003) (lf 140203773452495) (lf 88520417992841)) (node (lf 6375858209) (lf 1925339) (lf 3244337) (lf 6375858209)) (node (lf 1433773) (lf 122060220711062) (lf 123155772080156) (lf 1433773)) (node (lf 3355754518) (lf 123709958095008) (lf 688195) (lf 3355754518))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x992257c459095d 0x199e08386658482 0xdd2334c2a706e5 0x9640c6466b86be) (w 0x127425e425784ae 0x19be1f0837c8cdb 0x19c621084a303fd 0x5f4129814d03f5)) (q (w 0x135427484f50286 0x1c26684d3099e 0x3ec10980e48ce7 0x127c0fe40e581ee) (w 0xdd233ac4bd01ef 0x78c0fe4677894a 0xdaa33dc0bd0cf3 0x2f41bb467d86be))) (q (q (w 0xf6415a837e8cff 0x1a0e202841c8d03 0xfea342c5470a31 0x1284207468786b2) (w 0x1a2e15b83828d13 0xdba346c1e303ed 0x90c25e468f8742 0x1a4e21a86488d23)) (q (w 0x15ba34ac1d70319 0x18ea34bc5730406 0x1a662d0863904ae 0x6b60d881ad03f5) (w 0x100a0d8c1db04ed 0x8e4134469b86b2 0x13e4296851e8d3b 0x6a34fc17d05da)))) (q (q (q (w 0x137427d46a18572 0xd7c1b644fb82fa 0x1a96251840e8d47 0xc3e16e830f05bd) (w 0xecc353c4630965 0x1aae12182688d53 0x1ab62ec81210b99 0x17aa350c2850d41)) (q (w 0x17b2357c6310242 0x103a358c63d0242 0x45c2f746b3880a 0x4b40bb46b58232) (w 0x117c25941778256 0x1ae625484bc8d6f 0xdb235dc3af07f5 0x13e40be46bd894a))) (q (q (w 0xe4418a830089f3 0xcc620084030662 0xdd206dc0db072d 0x76c0bc46bf8cda) (w 0x8cc13b46c1889a 0x19406546c3822e 0x1b1e12082628d8b 0x33a364c24303f5)) (q (w 0x34a365c0b30132 0x12940fa46cd815e 0xbb4342853a8d9f 0x127c348468588e6) (w 0x1aaa369c6c90da3 0x150c26946d5821e 0x1b6600384f50daf 0xbb400386d70a35))))) (q (q (q (q (w 0x1b6e0f181f28daf 0x7ea36ec5430a35 0x8d40c646df83c6 0xf1c1fa422d845a) (w 0x136e26e84da846b 0x13761b484a10815 0xdca370c13702cd 0x90c36f46e386be)) (q (w 0xe84052836a8dcb 0x4dc221840e8dcf 0x17c414685e88dd3 0x1bb610c82728dd7) (w 0xda2377c1c504d5 0x134c00346f1851a 0x12941b544d389aa 0xa342ed44d583ee))) (q (q (w 0x56c0c646f38ba6 0x1b6636c817c8deb 0x5f237bc34107ed 0x128c0fd44f589ea) (w 0x146e28d82ec8df3 0x3ea37dc6bd03ed 0x127c25e40fb80de 0x1bfe1cf83688dfb)) (q (w 0x133626784cd000d 0x802267c3a107e5 0x78c0ff47018482 0x1c1605281f48e07) (w 0xfca383c2410dbd 0x1a406947098212 0x1c360e6826a8e17 0x124a387c32d07f9)))) (q (q (q (w 0xb6a388c4970626 0xf541be471386b2 0x1c5e202841e8e2b 0x1c66236846f0d3d) (w 0x1c6e1d7834f0805 0x1c761a483d90801 0x9d238fc05f0d99 0xa9c21041b7836e)) (q (w 0xa9c1bb4721880a 0xc4e18984028e47 0xdfa26dc4db000d 0x14416b472587aa) (w 0x1ca614f83728e4f 0x1082395c3db0701 0x111c16f472d880a 0xed41ff472f86b2))) (q (q (w 0x8c4115818c8e63 0x1cd623584308e67 0x131a15dc2bb0e5d 0x1b74285472f8472) (w 0x1202285c29705da 0xa14162448188ba 0xb0e14282c2858b 0xa6a14ec2830539)) (q (w 0x4b40ae429b8506 0x51e095814682bb 0x11820a4c12b0291 0x4940ac446188a6) (w 0xa5e13d829682b3 0xaca157c27d055d 0x9f415842b384fa 0x50609181408563)))))) (q (q (q (q (q (w 0x11ca23ac45508e9 0x115c203447388aa 0x50e0918142880f 0x1c820a2c1230289) (w 0x2f438046dd886e 0xcc614183308e03 0x19ca38cc4550e31 0x136400346738246)) (q (w 0x1346268800689b3 0x5f2003c4d7000d 0x13cc0be44d789e2 0x5f627b817c89e3) (w 0xbb2279c51705d9 0x147417644f78a32 0x146628f82ec8a2f 0x101a176c52105d9))) (q (q (w 0x14bc203451d8a62 0x147e2a484ae880f 0x12ba290c54d095d 0x151426b44af8a96) (w 0x13ce2a284f289af 0x13c2268c54709a1 0x151c27b44f18a8e 0x13ae2a184ea89ef)) (q (w 0x1432288c5430a21 0x14f4003450d8a7a 0x5f629e817c800f 0x144a28bc53d0a2d) (w 0x14b426c45138a5a 0x1466296851889b3 0x1412273c50709cd 0x186400d45058a0e)))) (q (q (q (w 0xbde17b801a8a0f 0x6a141c2830035 0x9e400d452d8c2e 0xa16142801a84f3) (w 0x6a178c2f10035 0x16e400d42fd85fa 0x14c6306801a8a5f 0x6a29ec5fd0035)) (q (w 0x179c00d45438c02 0x151e30e801a8a8b 0x6a2a4c6050035 0x182400d454b8c22) (w 0x16e62e8801a8a9b 0x6a2adc55b0035 0x64180401b8aee 0x15de2cd83008033))) (q (q (w 0xc02007c00f0601 0x16bc2bb4015802a 0x141e2d785068603 0x9e2296c5ad0a59) (w 0x4a428e42798b32 0x4a609484068a3b 0x14c2203c58d0a5d 0x167429e452f8b52)) (q (w 0x14f62d085428a63 0x151a2a1c5950a89 0x168c2a445458b62 0x15262d5854a8a8f) (w 0x16e22a5c5a50a99 0x15442ad454d8b22 0x6e2b6801a8aa3 0x7da2adc10f0469))))) (q (q (q (q (w 0x90433d45778946 0x166e09b84128b2b 0x4dc2d7c6a503e5 0xaee02d82ba8b73) (w 0x174622284410c49 0x179e0f381e50db1 0x17f60fc81f5026a 0x180612080bd03f9)) (q (w 0x7d2302c2550cf5 0x924132460983c6 0xd6422682de8c1b 0x185e111860c8c23) (w 0x18662e982a70bb9 0x130c26381c304b5 0x18b421f86588c3b 0x18cc21f861e8d4b))) (q (q (w 0x1cde1a483fa8e43 0x10fc2ed473987ba 0x2f4335473b8ba6 0x199a39fc3d10e7b) (w 0x4dc0f947418446 0xd8c1b086d68e87 0x1d16097840e8daf 0x7f23a3c6bd03e9)) (q (w 0xee435c474984aa 0x1d2e0a887168d73 0xbb23a6c3bb07e5 0xadc218474f8736) (w 0x1d4e0f581fc8ea3 0x1d323aac09906d9 0xe6c1b4474d8736 0xe6c1dc83f28eaf)))) (q (q (q (w 0x1ade1cc86b68773 0x9a23acc04b02d9 0x544210475b8482 0x9541e384be8ebb) (w 0xed405986748ebf 0x150a3b0c37d0706 0x1d8e00780150032 0xe023b2c49f03f5)) (q (w 0xa3416b47678166 0x1dae0a781fe8ed3 0x198c00780150a89 0x93e12784bc8edb) (w 0xfd23b7c4ab078e 0x7a42534771878a 0x1dd612282688ee7 0x1dde0d281a90975))) (q (q (w 0x1de613f827b06d1 0x1dee0d281a9097d 0xd0c292874d09ed 0x13cc29984608a4b) (w 0x1d943bb477d88a6 0x13f23b2c1a50346 0x7460e884fd89ae 0xd0e1a184f30a45)) (q (w 0x1182291c2b706f9 0x11dc2614777832a 0x1e0622b840c8eff 0x7ea3c1c4a30841) (w 0x48c0b44785834a 0xf42104787824a 0x6a40d187168f13 0x1e36202840c8f17))))))) (q (q (q (q (q (q (w 0xdac1b782930dad 0xcac20e478f8ef2 0xec3c44791864e 0x1e4e26984fe8f13) (w 0x125a3cac3090eed 0x1014205479788ee 0xc2c18684128f33 0x1ddc27d85388f37)) (q (w 0x115425c477788a6 0x12ac25e479d88b2 0xc34205479f847a 0x111c15b84268f43) (w 0x10143c447a388ee 0xfd419284b88f4b 0x114c3c047a78786 0x1ea601181688f03))) (q (q (w 0x3c00c80150a5d 0x1d8e2fb87628f57 0x13723d6c3c70c75 0x102a3d7c3050612) (w 0x12ea3d8c45308ae 0x11ec26147b38956 0x1ede00c82848f6b 0x111c3dcc4770851)) (q (w 0x1ef612382688f77 0x6400780150a8d 0xadc1c247bf8c8a 0x1e7e3cf869e8f83) (w 0x131a368c6d103f9 0x95c26247c384ae 0x14fc23947c583b2 0x1d2c19484208f8f)))) (q (q (q (w 0x1f260a884050872 0x1f1422384770e21 0x4403d47cb88ee 0x1f3e15b82de8f9b) (w 0xd843ab47d1888e 0x198c00c876c8eaf 0x1f4e23584be8edb 0x1f560ec81d50319)) (q (w 0x198a3ebc34107e9 0x1eda3ecc45d0986 0xb723dbc2b50572 0x1b42187c30f053a) (w 0x6fc0ae46d18486 0xb620dfc42d084e 0xb623edc2df005a 0x11f426247dd853a))) (q (q (w 0xb3c19383f48fbf 0x7243ba47e18676 0x49409381fe8393 0x1e2e3c582688eeb) (w 0x1dc23f1c7790bfd 0x1e441fa47718676 0x1f9601f82ae8f23 0x7ea27ec4fd039d)) (q (w 0x7fa3f3c23f02aa 0xc8420e47e982ae 0x1e463c887eb864a 0x17ea3c5c2450f15) (w 0x1fb613e827b059e 0xb123f7c3df06f9 0x1002212c4250666 0x11dc3e247f1868a))))) (q (q (q (q (w 0x1fd614682d28fe7 0xf643fbc0430589 0x12fa3fcc3810706 0x117c20547358e6a) (w 0xed426747fb880a 0x19ae1e0866a8ffb 0x34a3ffc3c7099d 0xa5a400c0cd0082)) (q (w 0x15ba284c4cd0a12 0xf041fa48038466 0xce424a4805821e 0x20260cc877c900f) (w 0xdba405c28d081d 0xd64200480d851a 0xe1c1c6836a901f 0x49409381fa871b))) (q (q (w 0x20460f184a6824b 0x204e13d827f06d9 0x104410181370b6d 0x12cc22f87d504ee) (w 0x1854305828104f6 0x45c06e82330b32 0x173c40980a50aea 0x1c221c9c3930bfe)) (q (w 0x5f428f48138782 0x182c21f840a902b 0x205e140827b08be 0x19fa40cc2190cc9) (w 0x180a33fc27f04fa 0x90430081fd0ece 0x173c1ca81e30bca 0x90433c43938726)))) (q (q (q (w 0x19fc301481b8166 0x207e220840e903b 0x13c4079821d0ae9 0x18c27180810106) (w 0xce403e855900f2 0x184c2cb82e707ea 0x9940c981c5000a 0x35408181a700ee)) (q (w 0x1f6087824104d2 0x13c4040c20b0ee5 0x16dc0e6807909c6 0x40c0c981a700fa) (w 0x9fc173826504d2 0xa0400286130b2e 0x16087824101aa 0x86c25381a31029))) (q (q (w 0x64c2e781e30dbe 0x141e3826904ca 0x165c13f8241021e 0x181c17582810c26) (w 0x9fc04040058bca 0xf6438740798502 0x3c03a80e480fb 0x1d630a827901c2)) (q (w 0x1cac1be809500fa 0x10fc305408187b6 0x32c02582d301cb 0x1d8403e8075012a) (w 0x9ec13e80810c36 0x173a040c2410bf6 0x254395861b0c2e 0x41408c857501c2)))))) (q (q (q (q (q (w 0x46407040818102 0x9fc3aa808081e7 0xff2040c5ff04f6 0x1d20d3c3d9068a) (w 0x69c13c80e1015e 0x73408586aa80eb 0x1a403285b70ab2 0x25439580cb0c36)) (q (w 0x1d604080750126 0x84c34086a70031 0x46407980e3012a 0x1d630a808100ea) (w 0x17416984450b6d 0x20613d827d0096 0x179400280751039 0x3c13c40058726))) (q (q (w 0x88c0fa40758032 0x78c071c0a50127 0x17fc1cc8778834f 0x17ea002c00505cf) (w 0x45c07040818102 0x9ec09b881e85d7 0x8cc25943fd8502 0x156603480ce89c7)) (q (w 0x9e4175805f01a5 0x15d41d087e285d7 0x17fc09081170c0e 0x9e417580808e1f) (w 0x20606680d3012a 0x173c2db83fd0c15 0xe4c38780810406 0x9fc2ff8755000a)))) (q (q (q (w 0x205c2fd400584f6 0xbae3ed87dc8103 0x104403c81930eed 0x9ec2cb826904ca) (w 0x100203cc2e50502 0x18c06442e58696 0x1cae0e682688727 0xe023b0c215098d)) (q (w 0xdfa023c37d008e 0x43c13442bf857e 0xffa3eec2410ee7 0xd4c00a48158232) (w 0xffc2018395065e 0x24e0f18092902f 0x9ec13f87550195 0x207e1ca80e08eab))) (q (q (w 0x8cc02d80810965 0xe8404c85750196 0x1de41b6870f0732 0x30c13d827f0bfe) (w 0x33402c82048103 0x26400280f50eaa 0x1c3e13f827b06da 0xb0420584350c1d)) (q (w 0xa0413d83830c16 0x30c38784b308be 0x15d43bc8399000a 0x2042ff87790742) (w 0x4740414081800a 0x206040881c8e1f 0x17fc2ba80a50b9d 0x1d5613d85ff0d46))))) (q (q (q (q (w 0x9fc13e873106e5 0x181c3aa81190762 0xc4c25947558102 0x3cc1d888168627) (w 0x4430a8395103e 0xe5609083fe81e7 0x1d5430180f3008d 0x160408607000a)) (q (w 0x1262040c0b10195 0xf6c1fd40f383b6 0x113403482e08eab 0x185400a80748ef3) (w 0x205e0dc849480eb 0xafe1ec80c3057d 0x1fb240ec3d5072d 0xce41ac85fb01ca))) (q (q (w 0x2942ba81190806 0x9fc3f1836d0732 0x3962ff85cf04f6 0x10ba3f1c24304c5) (w 0x90c0fe47ed856e 0x1cc042481f83c6 0x165c27e482186ae 0xb141be44fd8c26)) (q (w 0x9ec21a840a8b2f 0x1b2430d46138502 0x80c1cb85e507be 0x1d4217817b0296) (w 0x1f441a38485091a 0x17ec2318069056e 0x183c0978433087e 0x184c208840b0b6e)))) (q (q (q (w 0x14140827b07fa 0x78c33f860305ce 0x43c132400588be 0x11f4262823900eb) (w 0x15d4119822d0bca 0x12cc2ff82190e0a 0x39430386150b32 0x1e21fec1e305ce)) (q (w 0x1b941b681af03e2 0xf1c08784bf0c1a 0x181c13d827f0bfe 0xff430d824301ca) (w 0x1b9c2ff4079800a 0x179425982330aea 0x394303827f00f2 0x1992002c00505ce))) (q (q (w 0x142e74079820a 0xd6417040058c16 0xb9e111826481cb 0x33a0f7c1ef094d) (w 0xf92016c02d0062 0x41c30b42f385e6 0xff603480d087cb 0x1ed2208c3db0985)) (q (w 0x10ec20e43dd87ba 0x3c00c853c885f 0x1a52246c639002a 0xc414e460b83a6) (w 0x934129869e8063 0x27c05384da8c1f 0x19961d5881c8c27 0x19fe1a2834f0029)))))))) (q (q (q (q (q (q (q (w 0xa6017802902e1 0xfd2017c5e703e9 0x1a561a085e7821a 0x13ac05f876b0285) (w 0x1c1627c84f509b2 0x2fc0ff803f06ed 0x207619082b08f6b 0x1c22411c10704c9)) (q (w 0xf1c38448258742 0xd0a413c3a10e13 0x11042d34829860a 0x2f40ff45a78b16) (w 0x19d612a86749057 0x492416c4770989 0x41413441258482 0x48413a482f838a))) (q (q (w 0x20ce23e87329063 0x100a41ac0690195 0xce41fa4837865e 0x162c2d387869073) (w 0x33406582030096 0x80c02e80d28b17 0x162c05987748b4f 0x15ac0928593022e)) (q (w 0x49c0fb8099014a 0x48e2cf858f0246 0x1ada092c4350e59 0x30434541278432) (w 0x118c1a984988ad7 0xc4e1d783128b17 0x163e08f835d0801 0x1a322c9c2330d51)))) (q (q (q (w 0xa04094459f8132 0xa06140851c8253 0x1c5a018c3150061 0x10d43d2451d886a) (w 0x1c5e21a878c8d6f 0x1d2a0e4c10b0391 0xbd43e5474b8872 0x1e1e18387ae8eeb)) (q (w 0x1e9621e84410ca5 0xda23d7c1370d19 0x13436b86130e9e 0xb3c169833f0676) (w 0xbb23a7c123014e 0x103a3e5c39b073e 0xdb241dc405026e 0x1df436b84a903de))) (q (q (w 0xc240cc8021006e 0x103c09282cf05a6 0x48c21a84050816 0x1bc4093859a83df) (w 0x1b62093c43f0b72 0x69410480890f12 0x7fc0b381f703e6 0x48c0a881e30dbe)) (q (w 0x59c0c981f28db3 0x1b660a881e30db2 0x78c36c801f03ed 0x10e436cc169000a) (w 0x20f609b840502a2 0x7da41fc74b08aa 0x48c2844841827e 0x210e0a881fe8a13))))) (q (q (q (q (w 0x1e4a422c3b10ae5 0x13f609181cf09fa 0x6a40d286f9083d 0x1be6153841c8353) (w 0x163a3c9c6570f55 0x3042a2458f87b6 0x11042e547ab8186 0x4400480b0908f)) (q (w 0x461cc83f68013 0x212605b81eb03fd 0x5c20a2c1910289 0xf04323484b83b6) (w 0x95435f484d878e 0x118235fc0bd07a2 0x1284207840b0332 0x3c00c8550909f))) (q (q (w 0xffa428c567002a 0xf6c1c24837906e 0x104021837e90a7 0x10e15b87148083) (w 0xac238ac0f70975 0x10fc16748558a2a 0xd541a5800e90af 0xfd418383f290b3)) (q (w 0x1c66091871890b7 0x13322fec1230bf9 0x48c00344cd8246 0x134609184d0800f) (w 0x136a36bc1230dad 0x48c26944db8246 0x136609184d889a7 0x13ea27cc12309f1)))) (q (q (q (w 0x48c27a44fb8246 0x135e09184d689eb 0x5f2278c12309e1 0x48c3c7417d8246) (w 0x1e7e091879e8f1f 0x74234fc1230d3d 0x48c3bb41d18246 0x183e091860e8eef)) (q (w 0x184a017c123005d 0x48c38246138246 0xf8e1c883e28247 0x13be26c84ef02b1) (w 0x1d2382c5170a51 0x72c34f485d8492 0x4dc2df41cb8686 0x184c176485f8c7e))) (q (q (w 0x137e26684de90c3 0x6400780150a95 0xd4424848638c9e 0x136c176486588c6) (w 0x21a609b81f690cf 0x5ca419c8330989 0x100a015c1790056 0x4b437a486b8242)) (q (w 0xf3415083728deb 0xaa43098280879b 0x4ec0f94281854e 0xef41db851a90db) (w 0x21be1448866876f 0x21c622081db0b91 0x1e4a439c0b30199 0x19ea3b4c0510ed2)))))) (q (q (q (q (q (w 0x4dc0b648758472 0x10a4024842690ef 0x1444158487988ba 0x54436e487b8a36) (w 0x21fe1da873c90fb 0x5aa440c15103f5 0x78c440488382a2 0x34404880d29103)) (q (w 0x22161d083f68123 0xdba443c3c707dd 0x5443704889850e 0x10e40e285e11117) (w 0x22360ed85c90cae 0x21da42ac4db10a9 0x111c315879300a2 0xbfc17d82f50866))) (q (q (w 0x21de0a584288f27 0x10a2447c6bf0cc5 0x2246446865d08ba 0x195a43cc87902b9) (w 0x52c0b38893826e 0x76c2e481c51122 0x21e643c84289123 0x21c644888710cad)) (q (w 0x2142415c1e31055 0xbd40e281df0f26 0x223432e82ff05f6 0x1d2217ac5c910e2) (w 0x26430442ff8166 0xbd60ed82f490e3 0x195a022c04502b9 0xbd42f0415d851a)))) (q (q (q (w 0x223608386aa85eb 0x117422d835d0921 0x225611c87729123 0xa121bcc0bd06f1) (w 0x45406580af015a 0x61c22e8878912f 0xe1c191886690f3 0xddc1678089060e)) (q (w 0xa341b6836906e6 0x226630a845106be 0x52c0b381370bc1 0x10cc0e2845d0862) (w 0x226e2e488790cae 0x193c364858f0cc5 0x1b5c207833b02c6 0x185422884a50942))) (q (q (w 0x1b26027804d051a 0x191436481270bc1 0x13402787871132 0x226c14f82d3059e) (w 0x18ac21981e1051a 0x21e432b85f7088e 0x17240c382f50306 0x1b26224804f8c72)) (q (w 0x130a43cc6fd03f5 0x3f4100489988ba 0x198c121887904d2 0x17dc0e2814b1132) (w 0x112422e842905ea 0x12943004899809e 0xed417a85f706e6 0xb043228899053e))))) (q (q (q (q (w 0xf6c3ee864e8583 0xbd42fb8899038a 0x226c36986629137 0x22641da82f50bee) (w 0x1b2422e84290296 0xb0617d82c10586 0x1b2622e86c90855 0x1174364816f084d)) (q (w 0x1b8c31c404f809e 0xadc322829f076a 0x13e02782c11132 0xdba0b7c22110d9) (w 0x18543be42c183e2 0x1b4e1d884b28d93 0x1b8e17a82490bed 0x8e437184c50cc5))) (q (q (w 0x1b4c2c346e388ba 0x1b8c13182190446 0xbd42fb81c508b6 0x65c0cd840c8dc7) (w 0x774085856690db 0x17dc0e2824104d2 0x1174208489985ea 0x86c11084fa9137)) (q (w 0x222e21c888a913b 0x14522cbc0470b2d 0x20ea44fc2af09b6 0x71444a483b851a) (w 0x1f7244ac2f50bee 0x784448864f038a 0x17dc0c381831132 0x137c02a418385ea)))) (q (q (q (w 0x117444a84c480ab 0x5443c181fa83c3 0x193c37185e089bf 0x54443c41e183c2) (w 0x10042e483b50dc7 0x193c2b3848f03ba 0x9a436a81050216 0x13c32e8183038a)) (q (w 0x17dc0f086630486 0x1fdc065404f85ea 0x90c25f41838706 0xbd610c81f483c3) (w 0x103a247c4d70a65 0x49226bc139052a 0xfda0a9c153055a 0xa2e19f828b0f42))) (q (q (w 0x134a156c3a10b0d 0x12ca299c4f5029e 0xe7c1fb46d58432 0x1fde01f84da8f07) (w 0xb3a448c4f109d9 0x56244ac323064e 0x8f427c48919122 0x5741694899848e)) (q (w 0xb54153865c82bb 0x159c0e680510f26 0xce41ac835d0c56 0x116c22e8493092a) (w 0x106c0f748a1809e 0xf3414686f90dba 0x18ac1af865d080a 0xd6431c84490cae))))))) (q (q (q (q (q (q (w 0x228424984950b92 0x185422d845108ba 0x193c2fb85e1009e 0x7343c9844e83df) (w 0x86443843cd8b92 0xec422484b30306 0x38c2c383cd0232 0xd641ae86390ace)) (q (w 0x7f40598493092a 0x7bc32281e30486 0x13c22d82fb08ba 0x60e32785e10bee) (w 0x17820f7c3b109c5 0x97413942fb8c12 0x161c05282fb0432 0x62c0c3863903de))) (q (q (w 0x178425a804f08b6 0x95444042fb8242 0x193c17d8182879b 0xbee07e82648307) (w 0x1b7622e88750989 0x1be60c186630bc2 0x198c37c889b0c89 0x7ca0c1c64f0306)) (q (w 0x1174249464f8322 0x116e219804f08b6 0xc9434f41838306 0x2f433b86008df3) (w 0x2f433547938782 0x178436e888e8cd7 0x6ac0d9841e8dbb 0x90403a81828357)))) (q (q (q (w 0x5840f948718bee 0x223e0f182630dbe 0x159a403c80707e9 0x4140c186c5021a) (w 0x19741bd84309137 0x7fc33181510996 0x1174059804505fe 0x7ca022c5c9030e)) (q (w 0x17242f081e31126 0x18c34a856685ff 0x226c064862b0997 0x198e04c8183020a) (w 0xd042b3811d0725 0x198c1fa85590c56 0xe4e04c82030306 0x141c0a5805d02e1))) (q (q (w 0x2cc06180c103fe 0x7cc0978393009e 0x1b7432281e30c12 0x178443882ff0406) (w 0x10c414f815c85ff 0x11740a581510cba 0x45c267858682bb 0x19e21c9c183020a)) (q (w 0x1d4432e45598166 0x198e22e814b02a2 0x41408986c50acd 0x90444046c58306) (w 0x224e345865d10e3 0x4dc14685770dd1 0x224c31586571137 0x224e2e486390132))))) (q (q (q (q (w 0x101438b87910d91 0x1a2c32b865d026e 0x1b141f9885b0736 0x18e411086dd0c8a) (w 0x1b262f0818305fe 0x52c0b381c70eed 0x1d3c1cf829f0862 0x1974250857706d2)) (q (w 0xa3441d86e90826 0x1854228845d026e 0x86c11086570306 0x17242f082ff0c72) (w 0x191444986c88aef 0x18ac2e485e10dba 0x78c02245778aee 0x62c0c3857704b6))) (q (q (w 0x17dc2f086dd0c8a 0x4bc2268174808b 0x90436f868d0296 0x61e02c85f7009e) (w 0x62e269853508c1 0xe7c25083630816 0xa34406884106da 0x61c31581e30cae)) (q (w 0x2bc0568507006a 0x161c11086150132 0x17dc0c186390446 0x72419e869e830f) (w 0x216c08a839b0ace 0x1b1406583f307ea 0x60c30a845100d2 0xcec0d1869e8aef)))) (q (q (q (w 0xfd442d82690736 0x60c30a845107e6 0x18ac12086df021e 0x86c11081870aee) (w 0xbfc31c82230b0e 0x1142fb85e10306 0x1162fb85e11036 0x864027823904e5)) (q (w 0x61e022839305fe 0x1b7432286630dbe 0xb341f745778bc2 0x1a3414f874f06ce) (w 0x57432e81630862 0x61c36f88810296 0x114422e85770c56 0x5762f081830c2a))) (q (q (w 0x61e09b84050db1 0x5762e4815d0c71 0xd0405682ad07dd 0x18c02c85670a0e) (w 0xa4346812f02e2 0xab60c1804f0132 0x18ac15684cb0191 0x8e436f814b07fa)) (q (w 0x80c027839304da 0x178417f82190306 0xab631c804502ba 0x7f411c839304d9) (w 0x80c17f8219009e 0x78c059804502ba 0x11631c85e1055a 0x1b9a027c28d0d11)))))) (q (q (q (q (q (w 0x1f620aec0e3094a 0x60c02283b5078e 0x461a08010808b 0x1120c1c0a709a5) (w 0x4bc346404588b6 0xe401f816a84db 0x1e841b442ad8562 0xe2c25342b18526)) (q (w 0x145c29483a6859b 0xba617483a685ff 0xda21c9c81d06e5 0xfc0b443fd8526) (w 0x116e25784a688a3 0x5160b4814502d5 0x140a22ec22303f1 0x64c0bec22902fa))) (q (q (w 0x88409d81f8895f 0x111c1ac82d88997 0x10ae3e9842a85b3 0x140e14782a110cd) (w 0x219a283c20b094d 0x28e051839d074a 0x5b21cec01f0f51 0x129a28bc01f0046)) (q (w 0x7e22b3c45908ae 0x93a2bbc1310442 0xa34093424f8956 0x78c0988672824f) (w 0x82425e4587826e 0x64c0b345c98956 0x143415082968bc3 0xe9c293852909e6)))) (q (q (q (w 0x146409442978616 0x14a615082a70a1b 0xa84294851908b5 0x17de08c883688b7) (w 0x17ba30ac1190d35 0xb8c174462b908a 0xba610e826485c7 0xc2c28181290599)) (q (w 0x1a341b5836d026e 0xa9c1af81e30ace 0x1b7c0b182d68c73 0xdb4185850882c7) (w 0x82c290450986d6 0x8cc13946458716 0x29c09a868c8caf 0xc1c10681628cbb))) (q (q (w 0xd9c1c583a70a42 0x5aa0b1c0a50a56 0x48c0a686df034a 0xb2c14482ed095a) (w 0xd7c098816306d2 0x5b20b1c2a103c6 0x8a41b481930596 0x58c0f9820b0c8a)) (q (w 0x129c05281e306be 0xd7c0f185670502 0x83425341638a02 0x141c0fa420b83f6) (w 0x14a428181e708b6 0x140a0f3c2a906be 0x184a106c2890552 0x83417683770176))))) (q (q (q (q (w 0xf2404f835f0512 0xec430a420d879e 0xddc01c84508503 0x2ec1bb42a18176) (w 0xb2e025816a8177 0x149c1bb80b70999 0xa5e18583a7052e 0x4a2047c0b7011d)) (q (w 0x534253832b0846 0x48c28f863905da 0x136428484db0b0e 0x87c074808f000e) (w 0xe343da85670cba 0xdb418581e303ea 0x1a34098835f06d6 0x79c05b8376800f))) (q (q (w 0xefc1db850b09a6 0xc2c0038297077a 0x19741b5836d071a 0xd7c0f187b50ace) (w 0x48e0a88854800f 0xf3c106837703fe 0x27c0f1835f017a 0x141af81e30ace)) (q (w 0x7fc0b181228253 0x78c1af80bd06ee 0xf4404f84d30c26 0x1654094836905c6) (w 0x1c309852b014a 0x78c3da865d0e7a 0x1cf41e0800506be 0x1e6c1c383a6800f)))) (q (q (q (w 0x48c09483688247 0x14ac052813706be 0xff2091c0050c26 0x48c1de83b70f96) (w 0x1a3404f861309a6 0x159c3da8007026e 0x141af81e30cba 0x54421140078e7a)) (q (w 0x2ee15480ba8247 0x21ea04ec09d0145 0xddc0a881eb0a06 0x2f41e787010c02) (w 0x2dc3a9412986be 0x3bc075826482c7 0x79e00385da81df 0x632106c04504ad))) (q (q (w 0x114198418d808a 0x8b6022822c84af 0x3a14bc0450e65 0x11400a400f808a) (w 0x660228018802b 0x1f0a154c0450f89 0x1143ea4307808a 0xcc602287f28657)) (q (w 0x182a1c5c0450f6d 0x11433f438d808a 0xede0228858874f 0x20ca1dec0450de9) (w 0x7a41054045808a 0x19843bf865a8417 0x45c090857e877f 0x108e007854c87fb))))))))) (q (q (q (q (q (q (q (q (w 0x21ea228c23f09f1 0x92c34f445b8792 0x14062518600895b 0xddc0a8832708b5) (w 0xd7c00180b71092 0xf2428d445b800a 0x140e1498005079e 0xab40d283c90959)) (q (w 0xddc1008133064e 0x2fc0a782a102a6 0x116c281851109a6 0xda41498005052a) (w 0x1cf40f3835f0de2 0x484398873c82a7 0x54c1cc866b0bb2 0x1e00385cd000e))) (q (q (w 0xd7c17f85010561 0x19ac00381e7000a 0x1522150c73d070e 0xab60078019002a) (w 0xe94051812906d9 0x1c041508163029e 0x141af83cf0482 0x1cf40a98387000e)) (q (w 0xed43a583be800f 0x1c22a81e70e7a 0x1ed2003c73d07a2 0x4a630980a383c6) (w 0x8320a9c6f10a61 0x79e13a8277045e 0x1134072422f83b6 0xefe14382a180d2)))) (q (q (q (w 0xf4600c80150845 0x9c413b81d70419 0x1ab405283fc8847 0x12b61b8884c88b7) (w 0x14060078019080d 0x10041d58345074e 0x1bc42dd83950e36 0x1c1af85c10242)) (q (w 0x8341c68274874f 0x108e21182310456 0x34009870b02a5 0x26422d8423002e) (w 0x48421141538406 0xe9c0a9836a8a07 0x54e1da835f0782 0x108a1d3c0070b85))) (q (q (w 0xdac101845b0b52 0xd7c0a983c1074e 0x3e410a838c82a7 0x8cc1d886c304e2) (w 0x2642f180a50b12 0x194409082030b62 0x172c256836b01f3 0x54e003835f02a6)) (q (w 0x15cc31586b507fd 0x17bc1da85cd014a 0x54e0a983c10cfa 0xdda094c35f0251) (w 0x2f438081630fee 0xf240b1c2ed0482 0x10640ac43a7879e 0x86c11084f88793))))) (q (q (q (q (w 0x116e03486108833 0xd7c2ed8293074d 0xda401280050b2a 0x54e1af815306d6) (w 0x12ca1d3c46b0991 0xf042ec44ad845a 0x142614f845a8a0f 0x2f43bf83770c32)) (q (w 0x147e00385b306be 0x58c04e828f06d9 0xe941af80bb070e 0x141c1da851e813b) (w 0x58e10184228177 0x15fc30085ef0d6a 0x146a283c1e30b4a 0x3a404784d3079e))) (q (q (w 0x1a340fa836d004e 0x78c28380a5074a 0x141e085c10146 0x54c1c3800706be) (w 0x4642b943a58176 0xf2425345078242 0x4a4268852109da 0xc2c1b680a7013e)) (q (w 0x7fc1bb82510496 0xf3c05e867b05fe 0xf9c0a98387000e 0x78c1af80a3074a) (w 0x50a094c0bb000a 0x148427484a70812 0x89c04784db099a 0xdb4013821f01d2)))) (q (q (q (w 0x4a4052868d03ea 0x2ec05181e3000a 0x54c1c3800706be 0xddc284862c811f) (w 0x16241e780bd013a 0xd7c09081190bf2 0x186c00385cb02a6 0x27604783c10ca2)) (q (w 0x80c07c82f504e1 0x19ec30082390bf2 0xf0404e85e303c6 0x1e003808f0b96) (w 0x1d8a047c3330985 0x113416e409d875a 0x1e003873c8147 0x3c00c80150035))) (q (q (w 0x3a603180ca8177 0x125a07cc1c50d39 0x153a094c359089a 0x140208fc119023e) (w 0xe842c44153802a 0xc2e0a4817085eb 0x9aa1bbc28f10dd 0x21b413343a58322)) (q (w 0x1e35f800684cf 0x9ca1e4c1930c9d 0x177c00342738656 0xd7c22c8810879f) (w 0x1e00383cf08ae 0x1bda1e7c4790851 0xd7420144098226 0x14060aa841e88f3)))))) (q (q (q (q (q (w 0x14262b882330b99 0xf4228fc1af08e5 0x1d1a290c3ab075e 0xdc2104527804e) (w 0x95c150452985a6 0xfba150c35908b6 0xd4c20143938726 0x4ac09681728c17)) (q (w 0x8be08b822e8c23 0x114230cc6130f95 0x65c0be44518476 0x191602982d68c73) (w 0x272327c0a50b11 0x4d42c3409d8766 0x198e1a087268b0f 0x19ee20281370819))) (q (q (w 0x54a244c4890551 0x9ec1bb467d8756 0x124c232820c86ef 0x19fe1988477105a) (w 0x1452344c46b0925 0xd7c1b583930c26 0x1a762e885ba8727 0x1b162c684410b51)) (q (w 0x1b260bb838d02f1 0x4842c186e70c95 0x1b7642386588db3 0x1b1621986c50cfe) (w 0x19fc090866b0ca1 0x80c0ed861104ee 0x1a40bb46e98866 0x5240b941778b3a)))) (q (q (q (w 0x8ac1c683bd0056 0x80c0bb86e90462 0x108a1c6c4330d8a 0x1714101822f0db2) (w 0xe3432f85ab0f4a 0xe36003835f0e7e 0x1b162ed84410b65 0x204a36cc38d000e)) (q (w 0x15c435686e98742 0x76c10186c304ee 0x5da37ac6d9071a 0x1a436441778406) (w 0x8ac1de85d30406 0x10cc36c86f50462 0xe342ee838d000e 0x10cc33f86a48457))) (q (q (w 0x10fc329873f0b52 0x8ae003822b058e 0x5ec1c6c0a504d9 0x18942c080690bb6) (w 0x170c10181db0d86 0x10f421a80070866 0x1a364c22b000e 0x8ae11586c90876)) (q (w 0x6400780150a61 0x1b6622085f08d93 0x17e437ac87f0efd 0x17c237bc22b0e7e) (w 0x1bdc385c5f3086a 0x1e32115c22b000e 0x1c6c33e46f78872 0x1c9e26c84188cfb))))) (q (q (q (q (w 0x8da0f2c1e50d3d 0x2bc07d42378422 0x136026816a81f7 0x1b5a0b5c3df0709) (w 0x6543bb427f84fe 0x1cc621e88828daf 0x8ba02ac00500a9 0x9ec285422f8406)) (q (w 0x9f613e887a84f7 0x19ea0d4c1550351 0xa341b6450b8872 0x1cce11c88808cf7) (w 0xd3e1a78345001d 0xc6069803105b5 0x174a39ec46b0e95 0x178a3a7c579014a))) (q (q (w 0x2942c047538c9e 0x10d42e247778bb6 0x170a3c6c7a50b86 0x1a762e8869d087e) (w 0xe4c1cf839b04f9 0xf61af8375007a 0x9f600386f50f19 0x1c13e873f0db9)) (q (w 0xed4394842684fb 0xdcc190803c86eb 0x178c426843f100a 0xdc432c86610c36) (w 0xf6328800706be 0xc8623b83750efd 0x10cc115835f007a 0x1d4a01ec415000e)))) (q (q (q (w 0xefc35143738502 0x9f400386a506e6 0x10cc1af803d0642 0x10d432f403d800e) (w 0x10d42ee427d8cb2 0x1a4c32543218bb6 0xf42ca832086bf 0xf639f822b000e)) (q (w 0x16aa115c0a70e4d 0x189a1b9c5a9086a 0x194a1bac43f086a 0xdd61ba86250876) (w 0xe4e09687b90b61 0x132c0fc813f005d 0x132e0e387bc877f 0x186e1d583af0919))) (q (q (w 0x5cc015819f0291 0x67e0dc818c8057 0xefa0dcc3b10af5 0x89427c43bf8832) (w 0x89c27c421d843a 0xe940fc4225843e 0xc0c34f43a58442 0x133427280aa8d27)) (q (w 0x53436f40ab800a 0x2fc3b546a384a6 0x26c05084d88dbb 0x181431d409b844a) (w 0x1ca601e86f58baa 0xc4c0dc88370919 0x1d0a39fc2190446 0x8643a1475383c6))))))) (q (q (q (q (q (q (w 0x28605088408ed7 0x210a197c32f0929 0x5dc2c647a183c6 0x1ea643a882c82ef) (w 0x1ed610180690d81 0xef4101802b0925 0xd0431343bd8892 0x60412e46278aca)) (q (w 0x834022425d82fe 0x60412d40458462 0xf5c3bf418182fe 0x4e4148840e87af) (w 0x54441541398886 0xd161a283fa8523 0x1c8a165c1c50595 0x129605e8601094a))) (q (q (w 0x61a281c2030a05 0x484150418782a2 0x4dc3c081868543 0x2ac2578516830f) (w 0x8f611e82e8895f 0x58637b81610a39 0x15c2174c1090b11 0x1c141d445178212)) (q (w 0x1c163ce86608753 0x11ce25c81b308e5 0x1c8e09687b50b39 0x3ae07680eb0c11) (w 0x9dc13a81c1052d 0x10fc2f440ed8106 0x10fc2c041c18be2 0x1ede11188228f3b)))) (q (q (q (w 0x3a3dcc3b506f1 0xb0a1a3c34706a2 0x12621384290092 0x1672161c24704c5) (w 0x2aa3dec5a9087e 0x26c3a140898112 0x44c3eb40ab90d2 0x13c410d81f28f87)) (q (w 0x56427784ed027e 0xf6c1be415982de 0x4dc221880a89db 0x3c00c852c8887) (w 0x44c38647c5802a 0x1ec614687b08e1b 0x1f161d583af0f89 0x10be22b8455085d))) (q (q (w 0xcaa22bc6cf06d5 0x14ca195c26f042e 0x35c1074533829a 0x6de0de81b681af) (w 0x25410980f501bd 0x3d61d58686812b 0x8020dec0470589 0x1bac167420f8492)) (q (w 0x1cea107c20f0bd2 0x1c1c2f142138e06 0x52c109820f0bf2 0x12cc24584850852) (w 0xdf40598095053e 0x19942cb877f0702 0xfec1ff83950672 0x25607a83ab05f2))))) (q (q (q (q (w 0x83e05282230e8d 0x15f431f828d0bae 0x46404a85ed0c42 0xf41d583ff072a) (w 0x1cbc31d409581ea 0x17ac2ea83e50f6e 0xffc1ca81190af6 0x12ca04ac0950756)) (q (w 0x175a07ac4650462 0x14f2109c5d5007a 0x122e2d18485807a 0x1b3e00b800d0026) (w 0x1e621a2c3d90689 0xf643f8472f851a 0xa0c1c582d88f6f 0x5400c800f055a))) (q (q (w 0x16fc220863e8fa7 0x1efc01e848c8fab 0xf6c3a4876c8f7f 0x78c040837d0166) (w 0x64007806b050a 0xebc0908521002a 0x1b7a035c3ab0762 0x1c74035474984aa)) (q (w 0xd4c246406b8242 0xffc1ea883710d6 0x1d0c3bb47d78242 0x78c30480a50ade) (w 0x21423a1c2190466 0xc4c36481530ed2 0x1a7419c88370e86 0x4841ff83d510d6)))) (q (q (q (w 0xd4c1e847438fae 0x20dc1ea87430ed3 0x484035886b07fe 0x16441e8835500d7) (w 0xffc1ea883710d6 0x52c39a47778242 0x9544408879055a 0x54c3b68301050a)) (q (w 0xd541db80150032 0xf541ed87770e86 0x21ac1ff8837076a 0xa141be43558242) (w 0x5400c83010e6b 0xebc1a583f9076e 0x87c339434b8756 0x7f4304814f016a))) (q (q (w 0x4d409b81310dbe 0x78c052825509aa 0x1f140a980bb0eda 0x1420083d907b6) (w 0xec41d783990242 0xcb41be43b78756 0xfe41a5806b0602 0xd2e1aa83ab075e)) (q (w 0x10041db83d90a41 0xd2e09083550696 0x16841ec82e500d5 0x1f5c1a581210c36) (w 0x1c9400c406b8696 0x2405880c5058a 0x6140bf830b077a 0x9d40e186c3036e)))))) (q (q (q (q (q (w 0x484035820303a6 0x174c37982d08013 0x10a421986090baa 0x12c1c187f9053e) (w 0xce405880c10122 0x26400483af10d6 0x9dc10c86c3036e 0x80c0e982750386)) (q (w 0x1532004c12100d6 0x200405980c10cf2 0x9d411c8009019a 0x484035820303a6) (w 0x2401485a68013 0x80c09081d3036e 0xf5404a400980d6 0x24605286088053))) (q (q (w 0xa5c2c8856d0b42 0x48418982190466 0xc0414b81b0818b 0x80c0148009018a) (w 0x1c72004c06b0242 0x26004806b8242 0xf42062c2550cf1 0x1f4c0a981510e92)) (q (w 0xe2c276876d0542 0x1c6c3db8301001e 0x2609080290012 0x5fe23f82bd084d) (w 0x131a09ec13d0819 0x1942e9418587b6 0x12ec2a241b18aaa 0x15120dbc46b08ee)))) (q (q (q (w 0x70e11c8243030a 0x8640e9c24100e9 0x17ac00385ec852f 0xb96111885c85a3) (w 0x10b2185c03d0c61 0xd2e2d182b7025a 0xd561f083df07a1 0x13c21dbc1db0c21)) (q (w 0xabc13f850f0416 0x1bdc0ca81668417 0x7a427841338266 0x11d43c4853b03fe) (w 0x227a0cac0070416 0x8040fd8039011a 0x5440d481ab0e62 0x4b4218408d832a))) (q (q (w 0x22541f482fe8417 0xa3437882b110ae 0x12742a685a101c6 0x6dc1c7849f0936) (w 0x14bc3de8243097e 0x14c42d685990b62 0x10a4235842d053e 0x4b40098017001a)) (q (w 0x16ac096842908ee 0x5c009800d0a86 0x5c006853c836f 0x9042a142af8026) (w 0xbfe00b8013001a 0x9a426581930f3d 0x1bc41f683e904ca 0x112429b8407109e))))) (q (q (q (q (w 0xb3c19d87870a32 0x5c35c852f051a 0x16b42cc8013001a 0xec41ff438f8866) (w 0x1a4c18043bd8232 0x199411e87650326 0x37c083888d0cce 0xf4c1e583bd0036)) (q (w 0x4c0068017076a 0xaf42d685990312 0x14bc221815881bf 0x6bc01d80b50a9a) (w 0x1bf443c86d10936 0x169406f84bd097e 0x150c2d68599071e 0x16ac10582af053e))) (q (q (w 0x3429881b70d9e 0x37e17f80170026 0x1dfc35483df0601 0x10442d280750432) (w 0x169203ac20b057a 0x6c0838411099e 0x4c006801700ea 0x1d41da84c280eb)) (q (w 0xabc17f80df0a8a 0x342d585430d9e 0x78203ac0170026 0x90c38a40df876a) (w 0x16c406f837f0166 0x1d423581b7084a 0x4c00680170a86 0x122c2d5807508ee)))) (q (q (q (w 0x1d6009800d002e 0x121406fc4470695 0x16ac009800d002e 0x5c242407580ea) (w 0xb3a083c013001a 0xc020acc7eb0546 0x101a0c4c3df07c2 0x342a1807510e2)) (q (w 0x15b20dbc0170026 0x182410c82230d52 0x13640ab8706847b 0xbfe2d685990832) (w 0x50c0ab86b703fd 0x166427a84eb09a6 0x13fc0e741438b5a 0x9940ab84d30216))) (q (q (w 0x6440a1823b0dbe 0x1b6c0db815f0b32 0x8f404f80a705fe 0x150c03a81e30fce) (w 0x4c0068591055e 0x29c17f86c7002e 0x1d43f3823d013e 0x340f182af0a86)) (q (w 0x50e2c880170026 0x8120dbc1890701 0x3a20e7c0cd106a 0x22040fe858d0166) (w 0x42c2a886090132 0x1d41208265020a 0x4c00681e30a86 0xc02074c591002e)))))))) (q (q (q (q (q (q (q (w 0x15641bf423d8052 0x46411e83d900fa 0x342a181c30762 0x156a03ec0170026) (w 0x1a7c29783730f0e 0x10542cc82430d72 0x16943f3821b0442 0xabc111856d00fa)) (q (w 0x3a42d681e300ea 0x150c08385470286 0x1644009800d002e 0x60e04f81828387) (w 0x1d7a11ec7670cf1 0x6dc2d881c308da 0x169412086790166 0x3a4111856d00fa))) (q (q (w 0x151c0a180750b22 0x3400b8543020e 0xd8c1b540758026 0xd840d5869e80fb) (w 0x3a62d685990942 0xdac3e585050451 0x8240cb80e90dce 0x16b42cc860903ee)) (q (w 0x10ec16a40e983c6 0x5de21e81768287 0x1d400384330876 0x4b4095884a8357) (w 0xfbc07f83f6836f 0x10f40c385a881ff 0x1d409687b5080e 0x70e0098017001a)))) (q (q (q (w 0x3a405285930ad9 0xf6c0c485a50606 0x14c421d825f098e 0x5c12a85450472) (w 0x151c03a800d0026 0x340e182af0356 0x62a074c013002e 0xb5c184813b027e)) (q (w 0x1014146872f1016 0x76c0b8852f0096 0x163405a80b90406 0x4ac074888103fa) (w 0x78c03a8599025a 0x70c298843b055e 0x3a60098017001a 0x4ae03a843302ed))) (q (q (w 0x1642096c32d0589 0x61c29740e981d2 0x4ac2c88723080e 0x1d40068013002e) (w 0x4740ef82748257 0x14444085510472 0x50c02581b7080e 0xcec009800d002e)) (q (w 0x1d4074812b0546 0x242a3412b8b22 0x5c09585a5020e 0x41e03a8013001a) (w 0x101c07487c90b51 0x5c03a81070406 0x1002074c00d0026 0x3a42a4410787b6))))) (q (q (q (q (w 0x107c3f2841c8257 0x5c006812a8287 0xf6c39a412b8026 0x16402e854682ef) (w 0x101421c8790830f 0x13e02783688313 0x62e199833506fd 0xb620d5c2390cf1)) (q (w 0x42c39541b7856e 0xabe06083828387 0xb561c582b5001d 0x153216cc0af0195) (w 0xf4217fc0c30182 0xa438e85210c16 0xc261a487688603 0x84a199c29f0d05))) (q (q (w 0x144398433586e2 0x754240434b8aaa 0x242eb41d58922 0x7a42994373866a) (w 0x79e08b81e68717 0x1a220eac1d50931 0x1ab4083438f88be 0x2321dec25f0bb2)) (q (w 0x135c3a584210f92 0xc0c2ed84050266 0x54416385df0b9e 0x178c3d185dd087a) (w 0xdf2046c03d0bae 0x176c0a88125053e 0x175c1aa87a30bba 0x2362f1808d007a)))) (q (q (q (w 0xcc40ef834b0bb9 0x1f321a5c591038a 0xbfc24a808108fa 0x20c03980710636) (w 0x155408e8357010a 0xf42eb804b00a2 0x92c0fd407185de 0xa3c0a2407383d2)) (q (w 0x7442758663051a 0x6a40c8807309ea 0x177c0a8873102d2 0x1252039c44504be) (w 0x1bcc16b833908c6 0x1c403985dd08ee 0x1c62e984450696 0x1c42ec83530779))) (q (q (w 0x178c046803d0bae 0x1d2c1c7872e80e3 0x174c0af85dd089e 0x176c2e984450efe) (w 0x174c1a5807106aa 0xf42eb85e3011a 0x1ce3f583f080e3 0x20610c860d0b99)) (q (w 0x19ba046c1bd0fdd 0x90c25d4145865a 0x1184238848e82d3 0x102c20781990efa) (w 0x1b8c28f8878837b 0x13dc29d87790b66 0x177c2e78339064a 0xbfc15c889683a3)))))) (q (q (q (q (q (w 0x6c407d835b05b6 0x4342b885090aaa 0xe641d08105021e 0x16440e883ef07ea) (w 0x95425e84a9097e 0x76c2e640fb8426 0x21b40c881290fc6 0x177437187190b66)) (q (w 0xa3407d85d9036e 0x126c12785cf0de6 0x12fc23584bd0952 0x4a6143821304aa) (w 0x11342ee86e30b65 0x117c1ac8491036e 0x4a407d840d0bb2 0xa1c2ea86f3051a))) (q (q (w 0x12fc23584bd0936 0x173c0de821304aa 0x126c25f824f0bbe 0x3ee12a84bd0952) (w 0x19b407d82b10ba9 0x3ee12a84bd0936 0x1dfa094c7890fd1 0x11dc43281b186aa)) (q (w 0x8d20dbc2130866 0xd6c2aa81bd821a 0x1a416f85d90672 0xadc362843308b6) (w 0xc840db85e30426 0x7461e381e0836f 0x78610980290bb1 0xfca0f4c46b0285)))) (q (q (q (w 0xbca11ac3b30a2e 0x14841fd428f85de 0x1752158c5d906b2 0x6dc07d42ef899e) (w 0xbfe1da82f38bb6 0x1732040c0810965 0x15c42c986a91032 0x17642ea810d099e)) (q (w 0xbfc2f183db06aa 0xbfe2aa8213076a 0x1ae438c81cb04cd 0x924127885b07ea) (w 0x6bc26185e3078e 0x1a0c3c8842108d6 0x6dc16385df0b9e 0xadc2ee8405053e))) (q (q (w 0xbfc158810d0bb6 0x72e2aa8213056a 0xc1c2f183c701f5 0xb541d684b308ca) (w 0x164407385090b26 0xbfc15885db036e 0x72c2e68213056a 0x178c1e382ee81f7)) (q (w 0x6dc341846b0986 0xadc2ee829f0bb6 0xad417f82b1021a 0x3ec2b885550426) (w 0x16cc22680f281f7 0x11343a2817481e7 0x1cb20e5c06703ba 0xa1c20281cb0296))))) (q (q (q (q (w 0x6dc226806705c2 0xadc2ee829f0bb6 0x19e10980fb06b6 0x101414f81b70eb9) (w 0x176c10982b70bba 0x1832033c0670b66 0xebc04040fb8daa 0xc04082846306e6)) (q (w 0x1252040c2130bb2 0x8740e2851303d2 0x1c4a0e5c60d111a 0x1e6419b828700fe) (w 0x70c22f84830aaa 0x173426582490396 0x16cc2ee8121080a 0xbac2b8844d088e))) (q (q (w 0xc7c1ec83450762 0xdc42ef808107a2 0x19c2ed81b7058e 0xc04082835903c2) (w 0xac203fc2130bb2 0x1fc2f183dd07b6 0xdf203fc2130bb2 0x3ca033c21300ce)) (q (w 0x12b42b8407180e2 0x6ec1f984cf0732 0xd442c8849910ca 0x20603f85d508c6) (w 0xd0c1cc86d50e19 0x6241f9874d07ea 0x113422385b30bba 0x1c42e6810f0102)))) (q (q (q (w 0xc0c1a884630baa 0x178c03383b506aa 0xb1c10985df0b9e 0x221a033c07f0bb6) (w 0x2061cf80718f0e 0x19c1e382f300cd 0xf84261406780fe 0x1bfa079c47b00ff)) (q (w 0x91c27d41898512 0x12e427184ab0b9a 0xe841948571097e 0x14e41f782cf0732) (w 0x1df423083c30676 0x19c2e985df0b9e 0x102c0cc808108be 0x174c21f87571016))) (q (q (w 0x11cc25e408180ce 0xacc16783e9036f 0x144429d80a90006 0x13cc28d84f709ca) (w 0x2a619482ce8007 0x6ee1e1833b0972 0x400f82b305a5 0x6ec28d80030a22)) (q (w 0x624378867b0742 0x20424d84a1080a 0x177c2e786f30eae 0x176c21f821306e2) (w 0x62ea80670ba6 0xf44082846301f5 0x148401483010b9a 0x84c00085d90012))))))) (q (q (q (q (q (q (w 0x25418483fa8007 0x206109852107b6 0x86402281d30b99 0x17642c884630966) (w 0x3ee00185e30102 0xf440d883550119 0x178c109806701f6 0x8d41aa40fb8006)) (q (w 0xe642f18213076a 0x10fc199837c8313 0x130c23580670ba6 0x178c3bf85dd0426) (w 0x13c3ab88088363 0xfdc191833f09ba 0x6240d841cb87e6 0x178c04085d901f6))) (q (q (w 0xaca001c5db0006 0x20616782d70072 0x3ee1e1833b07dd 0x104a0c4c3730bb1) (w 0x1dec13441b1832e 0x64c13441e19132 0x8440ce819e843b 0x18c4140857a833b)) (q (w 0x84601e85be833f 0x42c2b042358b7a 0x99e14684dc848f 0xa14141844705b9) (w 0x15440ef870e850f 0xb3c02580510672 0x163403d828d0fea 0x112414f82bd0b3a)))) (q (q (q (w 0x11dc10587a30866 0x3a42d585a90726 0x4c0068017096a 0x12d434c405184b2) (w 0x10cc1c9812a80f7 0x1ec02885a3000e 0x41a028c20d096a 0x10fc3fa407b8242)) (q (w 0x41e21e812281d3 0x13a099c4390265 0xd643cb404f851a 0x82e090880e83bf) (w 0xac611c810b04d1 0xad62b3850d094d 0xbae31f803d0c65 0x17b2177c33f0f05))) (q (q (w 0x59a179c5eb007a 0xf431a42ff8f0a 0x46c1d884788637 0xc6e18d86408237) (w 0x183218fc1190625 0x86411985f30216 0x15941ed865f063e 0xec440a831b0236)) (q (w 0x46c2fb82ac8237 0x46e18d83b10052 0x39216cc05f05b1 0x54433840e584ae) (w 0xc1413d4257887a 0x1b6c04d868c84f7 0xd841b183768137 0x70a18fc36f06d6))))) (q (q (q (q (w 0x10d43cc43218482 0x19ec186827e8647 0x1a7a186c28d06de 0xf640014329878a) (w 0xe0798002865b 0x176410980010bc6 0xcd400185d68003 0x176c22f82668007)) (q (w 0xcce03385d3092a 0x11ac0c580b30e29 0xfec1cc85210666 0x1aac0e280950612) (w 0x2562ea82430002 0x252033c0670e75 0xc2f18067065a 0x84c00081050b9a))) (q (q (w 0x418082128007 0x41f381890006 0x89c192860e8003 0xc14304866d0972) (w 0x1b9c1b7849d06c2 0xe1d083ef014a 0x216c1fa81930df1 0x7443bd86b9049e)) (q (w 0x92408782690c1a 0x2560a682fe80cf 0x6262be80a50c5d 0x62e10c82330c12) (w 0x18bc14686150c41 0xec40f7845f0b36 0x18fc3ea88690312 0x9da0c4c1e30b7e)))) (q (q (q (w 0x6240c581db0406 0x62e41686408313 0x1dfc258832f07c5 0x10720e8c4770662) (w 0x7ac1c541ef864e 0x5540d481b483d7 0x6a612981ad08de 0x1f6a0d6c0b30189)) (q (w 0x100a0dac447056e 0x18ea109c4010722 0x15ea17fc647007a 0x18b2180c57d007a) (w 0xc2c31e43058ffe 0x3961ac80e48613 0x7cc0fb80b90455 0x7de0f18005103e))) (q (q (w 0x8ae40f80b30709 0x140fe81eb0401 0x18cc071858083d7 0x25436e80aa81c7) (w 0x2ae09b81e3000a 0x16f2185c1a304c5 0x1f6a193c5bb051a 0x11fc03f432d869e)) (q (w 0x7ac251813880ff 0x86c448413983fa 0xdf4047859683d7 0xcbe1ef8152811f) (w 0xe641d088030965 0x131c11c823c8667 0x408484cf076a 0x172c2de86e90b7e)))))) (q (q (q (q (q (w 0xeb40798152866b 0xc1a19bc2350766 0x3cc2328463065e 0x8cc2c683370966) (w 0x19e2119c56f046a 0x3f61fb80ff01fa 0x3fe2e583350465 0xf5c023812d0fdd)) (q (w 0x1ec38e835302a6 0xf42df83db0242 0x172c07f85c10b7a 0x172c03d8234825b) (w 0x3fc2e0812d06b2 0x4b601e85bc81ff 0x4841ac867d0805 0x20a2035c23500d6))) (q (q (w 0xfcc1f78369021a 0x117c09e85c28467 0x1fb42e2413d89b6 0x52c2358433082e) (w 0xccc09e8718846b 0x11b4119839f0f96 0x2d411a87510b8a 0x126c07b814b0076)) (q (w 0x1ae4336887908d6 0x84412a875f097a 0x16dc1e385bd049e 0x1ac2e082c70b8e) (w 0x10c196406b81fe 0x13dc29d81b68087 0x19a07bc33b07d2 0x1c2de4067878e)))) (q (q (q (w 0x77e22381de827b 0x1c740a983af0c15 0x54c1a986ba8467 0x131211ac3db01e6) (w 0x232196c47d102e 0x7d2046c2f907be 0x9ac0d283a503ca 0x2f409c41e584ca)) (q (w 0x8e4106818f0c66 0x1c31b882d0b42 0x18ea09cc0070dea 0xdc418486bf0a06) (w 0xf0434a420d8b42 0x16840b1811d0aba 0x1c09c813d041a 0x15ea09cc0070dea))) (q (q (w 0x1ccc000420d8212 0x4e434d861e85f3 0x6e434d432f807a 0x21d40004333807a) (w 0x4f40ed8657066b 0x18d4199861f10fa 0xc040dc8633065e 0x209ec03d06e2)) (q (w 0x74431d42918522 0xdc4148831b0d7e 0xcbe1f3803d0b42 0xdc4199c44105d5) (w 0xbaa19bc03d0b7a 0xcbc18481b90156 0x18dc1b88001066e 0x1abc34d803d0b7a))))) (q (q (q (w 0x97c01e83710612 0x5160a2807a8157 0x6e614a86bd1081 0x4841ac80310d35) (w 0x4840c480008063 0x9d416580c88313 0x92c12884f8852b 0x149c0fc42cb89b2)) (q (w 0x9342c341f9814e 0x14cc02684d8865f 0xcde00485f2809b 0xb561d583af05a9) (w 0xa9c0fd84a30eb9 0xd0e0a8843d0c3e 0x2ae1f382a10155 0x2ac30f42a18e42))) (q (q (w 0x18d431782a10272 0xa8634c826e8273 0x142c0d282070dad 0x18cc445818d1102) (w 0x131431a847d0002 0x123418185a1105a 0xc1c34c83df07c2 0x130a0d2c63b0b42)) (q (w 0xd1c16d430787be 0x8e41d38122868b 0x2e40ff434b89be 0xc441ca434f829e) (w 0xbc203dc3db00f6 0x1aac0af015a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,52),(1,314468810091798112895806906397),(2,67),(3,6980034645),(4,15101255873),(7,119860593524869),(8,995348848862035985),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,15101288663),(21,8744801627218759721126),(22,108314244595845),(23,2150098844208105591415719610859524),(24,8301940165559004364936),(30,712789),(32,122060220211335),(33,70126220946838673094656133),(34,140200686100642),(35,14899929223),(36,8781695141207252517064),(38,551275048792415818920908291244568434851844),(39,3837377681477190885412),(40,140200686117036),(42,2656412220204165152772),(51,572015433302425665),(53,110513871978536),(56,38387232150448702736736333),(57,257522661627212913174414745632),(58,1573027),(60,10805059644),(61,1148541614467686593),(62,50583239294995),(63,140203236450511),(64,807168341448901064183173947460),(68,3099179117818564100100),(70,1148544363515273416),(71,1148544363716600008),(72,46733271146525),(73,35737684910100),(74,468401852191678500),(77,32038969428721474224758790),(78,995408780232728640),(80,454892702778236933),(81,905332389907341448),(84,4095645602710534299716),(85,123708548587607),(93,981897982155915292),(98,8523259926),(107,4501284810151336230941),(109,999920078253432979),(111,127007083225174),(113,702616521813696562),(114,8560302670631664877704),(116,454910296508121096),(117,51130847731741),(118,515041393802709141946427908232),(119,418870503634346005),(121,17114521807),(122,14765531309),(123,172883715272960446481429991568464832700482),(124,105015239254048),(125,572010485164662857),(126,436901396831928373),(127,106114147401768),(131,60480052314153),(141,126458937974886),(143,123705862881296),(145,495453140528185385),(146,56631627399206),(147,3726625153942532038697),(148,468430992672440327),(149,1884323),(150,11275001896),(153,463926289976598566),(156,1013427576855380052),(158,8301904115865290989596),(160,10773132750418941878276),(161,807170154911494033511581073480),(162,1148541614467702977),(163,11275640964),(164,11544076420),(169,981897982156013608),(172,3837386691974577856580),(174,436895897461628957),(176,4058770141607484596265),(177,1148524019194282144),(180,69827176546369),(181,1148538315932745878),(183,454899300049502253),(187,77077323003628769311244420),(190,32038895677780574146494492),(191,1148545463832207567),(192,12886466733),(193,14647097636781151133702),(194,140202833797310),(195,963863238788849750),(196,123709421002838),(197,1148535565475168342),(198,102266259734690),(202,772460822341068900767429617575910729557109185769000714244),(206,105016045478050),(207,110507361730588),(210,7932969240989646094377),(211,46733606690845),(212,572014334193319983),(213,12818227222),(214,10134478901),(216,3984965149812410785837),(218,1040449725382860933),(219,13503588686185123004494),(220,454910295165534213),(221,38387896246746154290192452),(222,69825498578961),(223,1044962120431894662),(224,109964048539712),(225,35738288988177),(228,4362461201),(229,2109620691987555080316468865810464),(231,905329088956383380),(232,77077544405122490629103778),(233,6510092348),(234,76775497453693314849685697),(239,1148544913673625776),(240,1000293939048493144323469443104),(242,17614096554156082120668584334258864148),(243,9408708773486836072605),(244,807209142769176605302465347656),(245,17614339910880350967769306588158156806),(247,4058752127208774164559),(251,314468809648945633144055562258),(252,46733271146501),(261,123709957939393),(262,85768417214497),(263,382843356084346909),(264,117659019157544),(265,123709756670112),(270,292768064733552672),(274,14905446626656480772125),(277,8191322751507100082229),(278,103915527094429),(279,1148524019194282141),(281,8302016736096840581160),(282,9408852907369226895400),(283,864796144500572316),(286,122060219596853),(291,1008885487811174433),(295,8523595835),(299,56629546786838),(302,17047216301),(307,3984965149814021595209),(310,11073396756),(313,7121298999747663904928),(316,80273342496835),(317,262473514794769751731304177668),(318,139653412798569),(319,32039670540121858879045636),(320,15101141149),(321,887298196832829572),(322,896305396087570564),(323,69822882403525879189782660),(325,31435797993689342836023328),(327,139653010940109),(328,6912925737),(330,3914975526336192172324125204095014),(331,12684369985),(333,13423386756),(334,13691822212),(336,58337607600936672474153044),(340,1148548759816642722),(342,1035947774888738918),(343,14430027923),(344,105007722922001),(345,12027736550504854511622),(346,2474706541639984282934696663859250),(349,127008694149255),(351,123709488226439),(352,3394583752918373408805),(353,571992890830880815),(354,1035941177416278150),(357,32038969473756369778688004),(358,441403896880578610),(360,117660629925952),(362,8302030246897937604770),(364,905311496569012357),(369,1567305453124837404),(370,572010483352510493),(371,292768064196575261),(372,1144000075715584033),(373,1753188),(374,15053020595190753755202),(375,436895898267099168),(376,923326993851793540),(377,14362869824),(378,9371648620262064889941),(379,932334193106534532),(380,12818636841),(381,427877702889340951),(382,986377388634980484),(383,17047404670),(384,14362574876),(386,76774168680054334345707549),(387,140203706245335),(388,15034138720),(389,292768064666460199),(390,2211045120614873819911350741155844),(391,1044945627757215876),(393,123708816982176),(397,15436791910),(399,32039928803546089866297350),(400,4362412049),(401,59380540940356),(403,900812291229392936),(404,2150175607070007400802309141545004),(405,7121298999747529687194),(406,140203571937455),(407,2576128482901691196567571035996166),(408,1148544911525945506),(409,14362157097),(410,1564759),(411,1035951623782580288),(417,7379161548079833268265),(418,8043685748527271575685),(419,119860794826885),(421,9408839333890665005097),(423,3355779079),(426,923326994590113926),(431,126458870440032),(442,15436677225),(444,6308945990),(454,90715413979165),(462,468396903785209861),(466,292763115857379348),(468,262471399174598936929398964252),(475,1044941228771451043),(476,572010485097603104),(479,8194355953691415560143200380420102),(484,29140413980717),(486,69825901010985),(487,127558852403366),(491,140203236532443),(498,69823350874141),(510,106113677393948),(515,756685010740740136),(516,436899746289295377),(520,140203706294487),(524,14905446628856040955950),(529,9408708773486366310560),(530,1076488417469587590),(533,70126220825214540153864254),(535,58830784897094),(552,1819512527936544812),(555,414377898989232148),(558,292763115253374996),(560,200118431744044),(570,1648386740299874350),(578,80273342496855),(580,1148546011037573282),(594,56630687899713),(599,1182081066944954317904660119170084953718407174),(614,1751936540138848260),(615,436900846605959197),(616,1769950938648330244),(617,1787965337157812228),(618,414377898519330836),(619,3837377684775725506565),(620,1823994134176776196),(621,1842008532686258180),(622,3984965149814021595204),(623,468430990793490473),(625,129757137608861),(627,3350811),(631,252559716987521837668862312452),(632,1769972931565568044),(634,1783483730447679532),(635,14499618272979467206722),(636,1819512527466643500),(638,1176501089039917271056484411686916),(640,495453140528414767),(641,1148541612990996642),(642,3350845),(643,123705863176220),(649,3318087),(652,14942340130748496445506),(653,14610298737421724516418),(654,60480052568102),(657,127008492937417),(658,17614238548355979832402798062946484240),(660,31435871780652443064893447),(662,80273342496875),(663,80273342496868),(664,900800198816596040),(665,262463237744544753136515039236),(670,80273342496852),(673,864771401797632064),(674,1143994578694602878),(675,963850593599782998),(677,1008886589873487968),(684,10133946421),(693,127008023060627),(699,292763115857453076),(707,2576128482901506729126833940480006),(709,127558449995952),(711,140202833797265),(713,13758898333),(714,5839003701),(717,3984965149812410720297),(719,9999654948),(727,3837377668281373466660),(732,3837377668281373466665),(740,69825297096763),(744,13422633001),(752,3837197511650619736100),(755,53332622835729),(766,2150098844208105591415721020260358),(768,5839003698),(770,8523538485),(772,4026966036),(774,69823350931488),(777,15089819494550180372486),(779,571992890360987677),(780,2150175606465360032561456377667590),(782,140202632282298),(787,8486403073003550941265),(789,995401077208121372),(796,32038895677780574146437148),(802,5354813651073422274213364413546500),(807,9371648620261259255829),(814,46732801286149),(818,123709756727450),(820,463922444504809545),(821,6510272597),(826,8523595798),(827,51682885394454),(828,4161183766),(829,454910297112125460),(831,1148545463832027298),(832,1013428127551529110),(833,495453140528439366),(834,274854729019115366590001463342),(835,123709958095049),(837,127008023060630),(838,3557064724),(839,436895897662758932),(840,69827176415297),(842,53332622778385),(843,833251697265803292),(846,13423149161),(847,262470492037476332793191841836),(848,7933005284632488460420),(849,69822545518633),(850,139651399532649),(851,14765629628),(852,13758857373),(855,88517129175104),(856,963858837386477632),(857,468430992873914404),(858,88521222914112),(860,69825498669118),(863,1040471),(864,7416460413525734768776),(865,106115221553309),(868,981897982156275784),(869,101164196749333),(870,828750302903599237),(873,129757473112221),(875,490934144717955118),(876,105560163221545),(877,4026966052),(879,4161183782),(880,3837377660034230853670),(882,69823350874150),(885,900825484295184448),(886,869299193499615293),(887,97311141625888),(888,454914145604223049),(893,382843355278901268),(896,5839003686),(897,3557081110),(898,17046528094),(899,4362510374),(900,69825498677277),(901,126456722956352),(904,130857454641328),(907,59380540940324),(910,123709488226464),(911,905324690909929605),(912,13422633044),(915,2150098845719558045365482201071620),(916,2080855),(919,3984965150914137202761),(920,56628070391816),(923,123709958095055),(924,140202833838287),(926,131398552559657),(927,68010120854361152671948853),(928,4362510365),(931,382843355748802580),(932,8523259942),(933,60480052568105),(934,53332421550112),(935,900805693085909013),(937,55529364168745),(938,1148541614803312848),(939,53332421550148),(940,617050326775963684),(941,4362469408),(942,468430992672604201),(943,8523726945),(944,140202632241307),(945,981897982156210240),(949,851235858467405865),(951,8523620411),(952,53331616145440),(953,53330676531248),(954,9408879921819226218658),(958,4021795574921199894572),(959,17114652894),(960,58830852235300),(963,468429892288651341),(965,3837386693622905561120),(966,15436415081),(967,262473817100029646078455365636),(968,3837386691975785865248),(969,6510272577),(970,200118431785009),(971,1148545463832150192),(972,486445941273698372),(973,468429892825489444),(974,85768953995292),(975,21103644601263457654040081686669410348),(976,56628405936150),(977,140203236450505),(978,15435898921),(979,572024229395554336),(980,140203235401781),(981,1144032512986611838),(982,139644487065684),(983,55528894308372),(984,481942341511979081),(985,69826370846779),(986,110513871986854),(987,1013428127551529120),(988,14965989446),(989,140203236335782),(991,119861130412236),(992,1040453574143320214),(993,436900845800923153),(995,1819515279198765102),(996,56631627472937),(997,123314344747336099095494722),(999,8560329699926614810760),(1000,1040449725382860936),(1002,117659019321430),(1006,6510092336),(1007,17114316975),(1008,3837359659931050475552),(1009,69823350931504),(1011,56629211316271),(1013,468430992672694351),(1021,1067410293204492356),(1022,1004356048922083357),(1024,101165808386183),(1027,8781713125361339580448),(1028,4021795574921199894565),(1030,454914145604149268),(1036,12684107808),(1037,10133970997),(1039,69823350874134),(1040,7563957791726800871560),(1042,53332622876701),(1043,69825498619933),(1046,17114652862),(1047,97317584117822),(1048,1013416031782633648),(1052,114905475432480),(1054,477438192128532521),(1055,56631627259945),(1056,454892702778163205),(1063,13429698115552707969092),(1065,1148541614467629206),(1067,454907547729051716),(1069,53332622811168),(1071,963862685005815845),(1072,2150158272886700134584118252052486),(1073,1008926177124515936),(1074,130857454641353),(1078,468429893160902701),(1081,101165808386071),(1082,12818505781),(1083,130857454854183),(1084,69825297104934),(1088,56629010014249),(1090,436895898468089885),(1092,108308070047764),(1095,292768064666509353),(1101,3726625148993387438100),(1102,15089914069593136472110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518309,get4 s2518309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118411485050a71 0xda60a886e486c3 0x4741fb83410abd 0x1b4c2be436b820a) (w 0x124a1b9c2190446 0x19e21bbc4c5033a 0xe2e000823910e6 0x294346816310bd)) (q (w 0xe3e2be85a30c5e 0x1a321c8c5a30845 0x61c0b8439390be 0x1b7c0a5839303ae) (w 0xe3c34680ad025e 0xe2c04c80510472 0x6cc36f41718002 0xe443234187835e))) (q (q (w 0x1c0c059829483af 0x190430481510132 0x9c419882190faa 0x16fc0b885a304ea) (w 0x5c600081d70c8e 0x16fc0c5883f0c7d 0x3d40c481d08317 0x14444086410b46)) (q (w 0x80c2df818b0472 0x5c625a800102e2 0x7ec0a6885f0135 0x16fc30186430472) (w 0x78c1a7882d03c6 0x45c2be80010b7e 0xb2a0c5c5ed02e2 0x2d404d8131026a)))) (q (q (q (w 0x2204381834f04a2 0x19040a8800103c6 0x15f430186430316 0x16fc2f68171022e) (w 0x168c224867e8317 0x1c0c05a82ca83a3 0x10340a5813b0dbe 0xae249845f0056)) (q (w 0xed407a80510991 0xd041b583f50732 0x4a4015844d0c42 0x18fc21a84050142) (w 0x4742af86030c86 0x40f181db0406 0x45c2be81d10c82 0xae2f681050d62))) (q (q (w 0x18841b583a10c5d 0x18fc28e814b0f6a 0x744320802b08d6 0x1ac408b857d0316) (w 0x136a015c5ed02e2 0x19c2da40a18072 0x62e0c886da82e3 0x74615b83b506f9)) (q (w 0xb3a0ebc50f0101 0x9920fdc289067e 0xf4c176421d843a 0x143c0a142718796) (w 0x1ecc25d84f10936 0xf400485be84eb 0xec33c42898b7a 0x60c18f403b8dbe))))) (q (q (q (q (w 0xdae102871e852b 0x16dc2e3806b02e1 0x101a0b8c2810b82 0x11e1ef804701b6) (w 0x118c354832d0459 0x11c0a980db86a2 0x172c07f80f306d6 0x7a2023c58d02e2)) (q (w 0xed427b84c30a1e 0x171c1fb83f5073e 0x16f43c883710b6e 0x50a0b8c5c3080a) (w 0x143c29d814388ea 0x5c43c381e989ee 0x10140e4874d0f22 0x172c3d185c50f1a))) (q (q (w 0x4542da855300ce 0x171c0238105022e 0xdc42e185bd0b6e 0x11e14085c1058e) (w 0xcf40e4874d03d1 0x1e3420283f70f0e 0x19c2e587a30b8a 0x170c2de85b70b8e)) (q (w 0x14920b8c2c706e2 0x1e341fb87870fd6 0x10142de85b70b8e 0x172a0e4c5c30b8a) (w 0x5c403381c90f46 0xb1c2db85c7021e 0xe640b8c06b0b6a 0x11e14085c1008e)))) (q (q (q (w 0x6e20e4c4f703ad 0xa5c2da41b9814e 0x18720ebc4b501fe 0xeb41ef839701ba) (w 0x75c354815301bb 0x54e25a80ff01e6 0x13a416b80390999 0x1df40a0878703f6)) (q (w 0x6c201cc02306c6 0xb0402741418336 0x1df424d81ba8363 0x102a0ebc413081e) (w 0x127425081bb0efa 0xe7c0eb81f106da 0x1d5c0a080010362 0x126c07b808083af))) (q (q (w 0x13dc397840b0a1e 0x14d2040c39f0efa 0x102c15284610306 0x6ec19d849b059e) (w 0x1df2040c39f0102 0x20426e80fb00e2 0x171c3a385af0276 0x170c3ab83710b6e)) (q (w 0xe437840718b7a 0x1d5c26e80fb06de 0x6ec07b81c88073 0x102c133849b073e) (w 0x2040c7570e5e 0x16dc34e81d700e2 0x16f42dd85c3064e 0x11e02381530b96)))))) (q (q (q (q (q (w 0x464038c0290465 0x16f410880470b82 0x15bc30b8000808f 0x16d40388105008e) (w 0x1c609685bf00d6 0x1c42e580290469 0x2038c12d0b7e 0xc9c14485b5041e)) (q (w 0x15bc2de85c300e2 0x1a740e54071808e 0x170c2db85bb064e 0x15bc08885bd0742) (w 0x5c42df40f7808e 0x15bc2de83a1025a 0x1c42e080f7008e 0x664052803881ef))) (q (q (w 0x1a74040804f101a 0x1ac07f85bb064e 0x17041d080f70b6a 0x16f42db85c700e2) (w 0x4b4023856f0b86 0x11e1d786a68073 0xbfa035c03d0311 0x2ac31740718012)) (q (w 0x9ba040c00900d6 0x80c01c40ab84ba 0x140c35f82fe81ef 0x2403585a10312) (w 0xbfc25b866881ff 0x41c3ae834b0942 0x1ee407f80390686 0x187c09c82a70876)))) (q (q (q (w 0x204004806b0312 0xf40048620825b 0x4e20a9c0810c3e 0x54c21d800900d6) (w 0x18a43d8865482a7 0x26c19782fe82e3 0x8e405b80bf098a 0x137c12b846b0366)) (q (w 0x3fc1538039020e 0x4f409c86370c3e 0x24090806b0312 0x1ae0a98081000a) (w 0x136002804d09f1 0x18ba040c28d0c5d 0x191205bc643061a 0x994131810b0f2a))) (q (q (w 0x13d4268823b09c2 0x184c0c1809f0a72 0x4fc05b81f10c5e 0x20419186b302b2) (w 0x1420287e70252 0x40f1816f02be 0xbac096843f05a2 0xfc07440b78c86)) (q (w 0x8fc1854037806e 0xfe002803709de 0xacc085805301d1 0x68c27082e304d2) (w 0x6c428a852b047e 0xfc30984ef09a2 0x6e404f8707006e 0x2041f38005034e))))) (q (q (q (q (w 0x18bc096843f05a2 0x117c1b9403782be 0x18bc33d84a10816 0x78c040803703ea) (w 0x4b421f82d10002 0xb4430080b705d6 0x40f182eb087e 0x16540004037825a)) (q (w 0xe4222812d05a2 0x1b5c026403f806e 0x25404f821b0f36 0x1d4c0d881b90b36) (w 0x78c42f889b02de 0x414686430072 0xb44175803f0c5e 0x4b401b8039088a))) (q (q (w 0xfe21b872e806f 0xb5c167801f0141 0xa043a0857c803f 0x14e01b8620809b) (w 0x136029804d0001 0x14ba040c17b0071 0x30c1c140a1887e 0x2fe0ed8038816f)) (q (w 0x15e2074c0df050d 0xf7c07040ff860a 0x41e3ce857881c3 0x4e630f83a10af1) (w 0xe209ec3c10c61 0x1d4c324405980b2 0x52c360803882a7 0xdc42b580e882f7)))) (q (q (q (w 0xa0c14280a281d3 0x66618884948147 0x218c0d9c46901ea 0xcc426280f300a2) (w 0x6ee23b83070b4a 0x13140dd83350c79 0xc4424841c988ee 0x192421f86228397)) (q (w 0x131407c871083af 0xd940d885b881f3 0x49e093828d1136 0x6820d8c0390882) (w 0x8c04441a183b2 0x22608782468047 0x7662af803d0ab9 0x28a0f4c10f0a95))) (q (q (w 0x111c0df40a380d2 0x14b413c8066837f 0x8460d88530841f 0x1c0c119c0b30705) (w 0x1b240df82ad02a2 0xa1424285470362 0x14bc17882fd05ee 0x40d8c53d0072)) (q (w 0x112410183b6837f 0xe403ac12b00ea 0x8fe186803e846b 0x4ac03a80df0421) (w 0x168401e852f0002 0x1d405181be80eb 0x37e22680388147 0xbc417e80a30d91))))))) (q (q (q (q (q (q (w 0x6c2051c07505ee 0x209c00d412b80ea 0x150c10181db0d86 0x6c6095853d041e) (w 0x4141be87fd0035 0x14f41428163045e 0xbdc17882fd0f7e 0x7c41b6401b80ea)) (q (w 0x1144209884f04ca 0x1f8428c877d0a6e 0x5bc146875705de 0x150c0f4816383c6) (w 0x4ac0d885450036 0x14f413c852d0a5e 0x6e1f380a30142 0xbc417e81770f7d))) (q (q (w 0x6c2a5807505ee 0x1514119881e8143 0x152c09685430142 0xbf43df82850036) (w 0x403a82f705e2 0x28601e86368037 0x1f7a00bc01700e9 0x1154342407584b2)) (q (w 0x4ae05388408147 0xb2a0bbc19b06c1 0x112401c419b800a 0x6fe22580388363) (w 0xe20edc1dd0071 0x1a401c406380c6 0x17602e803880d3 0xe20adc15b0071)))) (q (q (q (w 0x5cc01c406180c2 0x5e60bc803882e7 0x51a01cc1750071 0x57c102414782be) (w 0x5d603482dc82bf 0x14020eec0f703cd 0xd643e741e9830e 0x816151823e8407)) (q (w 0x83e03480df05bd 0x12ca108c0a709dd 0x1cf406f422f8622 0x222119c499092a) (w 0x2d4393423f83b6 0x95e03180c8848f 0x9601380250d19 0x192a013c0890eb5))) (q (q (w 0x22632885ef0376 0x118c2488377045d 0x1dfc23b83df10c6 0x1b0a03fc07f0b4a) (w 0x66a0ddc0bf01ee 0x1a32117c881069e 0x66e0cd8135073a 0x1dfc11c88810c95)) (q (w 0x96618483df098e 0x29422e81370c91 0x8640a9425d8c62 0x218c12e857f0d52) (w 0x3cc2f7800104b2 0x6c403f41538612 0x118401f862280ff 0xcb40c1853506a2))))) (q (q (q (q (w 0x18c410c822d0c12 0x218c18184630d52 0x78c094816f01ba 0x3cc2d286070afe) (w 0x1fc32584050bde 0x18c203fc30902a6 0x17bc324807f034e 0x34009801680ff)) (q (w 0x4e18a829c801b 0x5e1ef80c10701 0xabc162806905c1 0x976375836e84b3) (w 0x17a212cc41504b1 0x29412c80df101a 0x1d8c00083110bd6 0x15cc1cc85f1002e))) (q (q (w 0x72a133c0f3013a 0x6c4183876308c6 0x4c13385f308ee 0x12ca009c01b01e6) (w 0xc1c3b1846306ee 0x99e07984770362 0x29400d888904b1 0x9662f585730742)) (q (w 0xe8412c835104b9 0x11f41168573014a 0x118c2f980f306ee 0x3c212cc5eb0002) (w 0x1b405283a10212 0x121c116831d0ae6 0x8642f5846308fa 0x3c6052868e80db)))) (q (q (q (w 0x1d5c309815905d9 0x35408087470172 0x3c42b98355012e 0x12541ab8557021a) (w 0x1b42628239033a 0x1bac0608385076a 0x37c2f482c50536 0x17ac259821904b2)) (q (w 0x3cc18184630002 0x10d42fa85e50036 0x17c413385f3080a 0x11f43b0825a80db) (w 0xf7c18384c7072e 0x4c0368763012f 0x1352009c00d01e6 0x1b609b80a50742))) (q (q (w 0x15cc35482190ea5 0x1d8c00085eb00da 0x3cc2f88013002e 0x5dc3a940138036) (w 0x20b410385830e2e 0x4dc0d08051031a 0x2e62c0800d028e 0x1d5c09d81590ef9)) (q (w 0xa34202804f09ba 0x37c2c1857901ab 0x125424c84770866 0x16042ba80b9017e) (w 0x42c9830300ea 0x12cc18c83110732 0x13041be407588c6 0x37c21280f704de)))))) (q (q (q (q (q (w 0x2e605f84950932 0x135409a81ed045d 0x19543298457044e 0x21c03a80a500da) (w 0x684028882d0732 0x12cc18c8001028e 0x6840d2801b08c6 0xc4418c80b9028e)) (q (w 0x3402284630966 0x5c00c40138026 0x4e079801b0026 0x5e05981ab098d) (w 0x3c14c805f0689 0x3cc00b83df06f6 0x85c0638272802f 0x1142c980e10656))) (q (q (w 0x18641024075898e 0x1a0c0ab80d502b2 0x17ac2f486eb080a 0x1d42fa85f10be6) (w 0xf7c235800f0606 0x1c0c11c84c7098a 0x3400b837503fa 0x1400e800b01e6)) (q (w 0xb82005c0b303c6 0x17ca030c0df00c2 0x130424a84891102 0x1b42c140758472) (w 0x17cc31a86530b26 0x1d4262846b0246 0xd1417087a5053e 0x17c1a3829900c2)))) (q (q (q (w 0x3cc1ef800f08c6 0x1acc0ac880880c3 0x72a03ac405007e 0x8dc03684b30362) (w 0x99a043c4630ae6 0x21c1d986a90ed6 0x17c42f5818103c6 0x21e0008477105a)) (q (w 0x11419881990965 0xc1c00a8463010e 0x1ca05cc0f308ee 0x135409f878f078a) (w 0x1e62039c109080a 0xc0c1a884610dd6 0x3741168015065a 0x4ec0c185730a6a))) (q (q (w 0x86436d86090122 0x1c2c2f280350966 0x3cc2f880b90be6 0x25c00a40c7801a) (w 0x25e07980c708c6 0x87c26981e909e9 0x4ac09d845700fa 0x29420281e30d1a)) (q (w 0x15cc0528072818f 0xd404b8399013a 0x2e42f9870b0bea 0x1ce00680f30be2) (w 0x52204bc2310155 0x52c0bc817300ba 0x203432c409d8dbe 0x9b404040ab8c5a))))) (q (q (q (q (w 0xe8405580df00d2 0x3dc05f80010c9e 0x2ae31d81bb0b12 0xf3a05cc06d0cb1) (w 0x6a06ac1b102b6 0x3e00780150032 0x1cc200cc3af0756 0xf6439b40e1839a)) (q (w 0xf6415e837c81e3 0x48e09685ea8203 0x1d5439c83530ec5 0x3dc418412b811a) (w 0x514046800e8277 0x2cc429407b80f6 0x5441a58201053e 0xd24007408d87b6))) (q (q (w 0x6c405f87970e22 0x1dfa09fc47707ae 0xc5c007414587b6 0x51e3db82130806) (w 0x16602c805d0035 0x7a02ec09904ad 0x5f200fc09f06ce 0x1a7a0a4c24b04a2)) (q (w 0x9a40d1821b0ee2 0x5c436f8265043a 0xed41c384c70472 0xbbc00287c30812) (w 0x566410800e82af 0x3740ed8063022a 0x5c40b185810ac6 0x69c0ab80f3000a)))) (q (q (q (w 0x3c40c86a882af 0x3cc0ab857901ba 0x58c31f4157834e 0x1c00281570c42) (w 0x5620abc00102e2 0x56606e81db00c6 0x55e1ba810f02ad 0xefa0adc3890599)) (q (w 0x14641d4823b01de 0x78c0b7815b0d3e 0x86c36b879881df 0x1a0c13282690592) (w 0x130c263846b0472 0x3bc1fb83f3076a 0x10143c8828b0252 0x1f9c2ff86370c66))) (q (q (w 0x15ea077c43b03c6 0x44c088855d02b2 0x407980ef020a 0x3be0ab86350c3e) (w 0x3bc088c7930c5d 0x2c00940ef82ae 0xa7c0b580c30002 0x1d418181fb0ec6)) (q (w 0x3cc37585f10eae 0x10ec16885e5096a 0x3bc2f485eb0be6 0x1d607e83ee8017) (w 0x192c000843b00fd 0x160a005c00b0c46 0xf6c04740ef8236 0x13407ec00b011f)))))))) (q (q (q (q (q (q (q (w 0x12ca089c00b007a 0x4a607984650032 0x3c0c682150cc9 0x3cc023812908fa) (w 0x864094c1850822 0x56601e804c82af 0x18d407e84a50c5d 0xbca07ec1130c3e)) (q (w 0x2e07e800b011e 0x10ba047c8250b05 0xdbc1fb831f0592 0xfc2c080a50742) (w 0x1d3417787710efa 0x9dc0288105031e 0x9bc11c803b04de 0x189c442403f808a))) (q (q (w 0xa4c19440fd8b06 0xdbc267821f0c4a 0x15e409c874d0c12 0x55401f86290e9e) (w 0x1b7c13b810501fa 0x9bc028818f0472 0xe64063403f808a 0x188c21d80f50c92)) (q (w 0xfc1fe864d0c96 0x8e4028811d0076 0x4022826f04ee 0x8d407b81e7000a) (w 0x4a201fc00b017e 0xfa063c00d008a 0x157201fc00b00f6 0xa8408e80f50022)))) (q (q (q (w 0x168425a804504ee 0x3dc0ee857b0212 0x187c00580bf0b42 0x2c03d803f0c62) (w 0xfe08b86cc8023 0x2c12f803d0055 0x4f41bc40458022 0x18d4317861f054e)) (q (w 0x4ea022c011008a 0x1140c480bf10ea 0x2e00080110016 0x3cc06e80db001d) (w 0x1362022c00d0023 0x38c05a84190372 0x90433c803b04ca 0x160c2c287e7021e))) (q (q (w 0x1ee0f18005034e 0x4c00b80610701 0x12d4022807b00e6 0x1fc009c00d0016) (w 0x5c009835e802f 0x1a1c16a820e8027 0x3cc00c401786b2 0xf6c0068016808b)) (q (w 0x73a009c00b0026 0x206c304809900f2 0x442bd40178bd6 0x5c2f5800d0446) (w 0x50a008c0130016 0x106444e85130a82 0x43c202878b0f22 0xb1c25a81d30c7e))))) (q (q (q (q (w 0x18f432186410016 0xf431f4013800e 0x44009831b086a 0x44179801102b2) (w 0x5e2ca862e8027 0x4600980110bd6 0x4e08282190ddd 0x7fa008c0110001)) (q (w 0x4bc0a5868d0d96 0x78c034808102f2 0x2c07b80bf01be 0x394018400b8022) (w 0x37c03480f70242 0x2e00580008023 0x68c01d821d03d5 0x43c12087dd03a6))) (q (q (w 0x8fc07c40318e0e 0x3cc183800f0e22 0x18600581b108ee 0x3cc04383070ec5) (w 0x1842f7807388ee 0x122030c00b001a 0x157c0ed8497069a 0x188426183b50f86)) (q (w 0x6c423b803d0c7a 0x1eea024c0610016 0x20b411c86df0296 0x18417980490016) (w 0x1e61a9800e8093 0x14e0a2803d00a5 0x76c26282b10abd 0x11dc02981df038a)))) (q (q (q (w 0x2c0248145007a 0x2c024814505e6 0xc1c0bf800e8093 0x6c433f405388ee) (w 0x4024800b001a 0x6c438880528093 0x2c03080bf08ee 0x14c300862e80a7)) (q (w 0x17aa029c04903c6 0x6c400680530cfe 0x5a029c0490016 0x14c09f85eb028a) (w 0x5e00080490016 0xba024c09f00f9 0x91c447402f8306 0x1c1c120814d0cf2))) (q (q (w 0x26a029c1e3069e 0x66a030c1e3012a 0x22043d08151016a 0x192a03dc1e3069e) (w 0x20b43d2407f905a 0x27c2994087802e 0x4cc26b8194812b 0x1d2c3e48405024a)) (q (w 0xbc27a409b82a2 0x14128824b069e 0x195400b865d03c6 0xe8403e84d8805f) (w 0xd3c0a484f9014a 0x78c32e800504a2 0x5c32a802f0412 0x8243c08094805f)))))) (q (q (q (q (q (w 0x1d4c09b87af0dc2 0x9040438005005e 0x1f600b865d0472 0x15204ac6a90b01) (w 0xd9c14683f3021a 0x53c00780950282 0xf7c04f80a50432 0x59c0b683b507c2)) (q (w 0x4c4263868d0db6 0x21c00b865d00fa 0x8e4120803d0056 0x20f432440558002) (w 0x193400b807f0002 0x15611c805500fb 0x90401e81850055 0x1f202ac23900aa))) (q (q (w 0x164c047407f8fba 0x2204416808f8be6 0xf8400783b5002e 0x1f4263800107be) (w 0x1fe02a807f012b 0x5c12f87dd02a5 0x36e11e8000813f 0x1cc02882a90365)) (q (w 0x5c0068881011e 0xf7c260800f0002 0x14606d83b507c2 0x1ce04f807f00aa) (w 0x1cc04488810001 0x15400b84b5013e 0xac3b9863c80e7 0x1ce003805500e6)))) (q (q (q (w 0x1c01580510129 0x340ab826280a3 0x1cc026807300aa 0x1a1c095407f800e) (w 0xf6c06380450efe 0x1c03f802b8056 0x5c3d2804580e6 0x15443b86de80e7)) (q (w 0x1cc23b80450866 0x1402940458002 0x1ce00b80558cba 0x115432a81610cb5) (w 0x114039807f88a6 0xba039c001002e 0x522017c0450792 0xbc3a9806d0326))) (q (q (w 0x400b804503c6 0x5c022805100fe 0xbe403e402f80e6 0x1e9400b802f0c96) (w 0x984403402f802e 0xed4007888f08c6 0x426183070472 0x11dc0e280f3105a)) (q (w 0x5c017804500fb 0x190c02a800080ff 0x1e00b800700fe 0x1c02882391059) (w 0x7240a94007805e 0x1e0178017000e 0x21c11c86df0001 0x5c022800702ca))))) (q (q (q (q (w 0x1c0a28072800f 0x8cc14987fa805f 0x18840ef831b0136 0xdc19982eb06ba) (w 0x71c017864303b2 0x1140e284b5039a 0xac00b8007007a 0x2003c007007a)) (q (w 0x18d400b81510e0e 0x1f43ee402b800e 0x5c01580070c62 0xae00386310222) (w 0x904380808d0c5d 0x5c015800702a2 0x19dc1da877e805f 0x163c3178601017a))) (q (q (w 0x5c01583210aba 0xae003802f0c6a 0x5c01584410c65 0x1ec000402b800e) (w 0x6940c7843d0c6e 0xac2f58017096a 0xa4400b402f800e 0x1c31a802f0c5e)) (q (w 0x1a541ab855c805f 0x1dd4233861f092a 0xcc41da83e1001e 0x1dfc23b8307001a) (w 0x18c400b84b5034a 0x1c01585eb005e 0xbc3d48000806f 0xde00380370c5e)))) (q (q (q (w 0x443a86ed0ea5 0x18bc1f385eb0d5e 0xbc19881450c66 0xac2f5800d006e) (w 0x362003c017000e 0x5742c440178116 0x18ea015c5f90c76 0x2bc2a2402f85ea)) (q (w 0x4e43844037815a 0x3fc30f40458af2 0x9a40d186de80a3 0x14640f28419048a) (w 0x17e2039c0070cc2 0x7c039807d8376 0x19841fb839f0f96 0xfdc1c383c5000e))) (q (q (w 0x21e120803a80ff 0xdc06480f70bf2 0xeec28d8295006a 0x21403787ab0cc2) (w 0x15a4031811503b6 0xce41a0833b07d2 0xde177800700fe 0x1f403980870c25)) (q (w 0xfcc19d839b0f96 0x18ec177803707ea 0xde00280070cc2 0xda037c1bb0be9) (w 0x7843cf4073878e 0xaac294407f8a32 0x7cc24f84a3036e 0x9ac30983670322))))))) (q (q (q (q (q (q (w 0xfcc03f8221074a 0xcec28c853f05da 0x1fe17783b907ea 0x21634686390c11) (w 0x95433a80170205 0x4540ed808300ee 0x1dbc073855700c6 0xfd419c83b90376)) (q (w 0xcec17684e700fe 0x1cc38283f50682 0x1400383b905de 0x18dc0334017806e) (w 0x1cc0dd85ea80e7 0x5e0028037002e 0x17ec0dd80670bd1 0x5c003862d0c52))) (q (q (w 0x1c055802a802f 0xde00b83c70057 0x76c03bc11d01d9 0x153c2b9869700c6) (w 0x133c03f83390682 0xac01b870507ea 0x3400b8007000a 0xde00387ac8057)) (q (w 0x1c31d82e50af5 0x17ac07b807680ff 0x157403181db00fe 0xdc1fa83390682) (w 0x14400b802b001a 0x1f200bc007002e 0x5a2015c007021e 0x5a01bc45908aa)))) (q (q (q (w 0x65c1144051821e 0x141400f86090d1a 0x94c0c384be803f 0x21203bc08500c7) (w 0x21e401d80b50422 0x95433a818708da 0x7c3e5824f0ebe 0xfac382801f849e)) (q (w 0x14073800707da 0x1f602880170056 0x21435c803b10c1 0x20e19f807f84aa) (w 0xf1c1f7824f00c6 0xac07d800501ce 0x14400b807d00de 0x43c0dd85e88057))) (q (q (w 0x1da015c0170056 0x172037c3eb049e 0x19d4042855d0166 0x93c31b8105021a) (w 0xf1c2f580f700c6 0x18ec0738017021e 0xba2015c0070056 0xac1e3805d800e)) (q (w 0x161400f4077802e 0x4e407583ed07d6 0xac02e8051000a 0xcec041401f802e) (w 0x93c03183ef0af2 0x1c03b87050006 0x14402e801f000a 0xac10680170056))))) (q (q (q (q (w 0x1c3524017802e 0xdc033401f802e 0x704002801f0057 0xaa028c1bb002e) (w 0x209c083405d800a 0x1c8400b8051003e 0x140334017802e 0x116022862c803f)) (q (w 0x1622027c137009d 0x198402940518172 0x1403ec00700ef 0x1401580170cba) (w 0xd9c19d80a8810f 0x1d7c3b7808500fe 0x9fc15a407f873e 0x9343d388810076))) (q (q (w 0x78c042806f0956 0x1a8c1cf839b0cba 0x1fe351807e80df 0x1fa044c1270cb1) (w 0x1c043808902e2 0x21e0738017000a 0x14015865d00f9 0x1c02786588057)) (q (w 0x1dbc0418074809f 0x13c351807d81f6 0x11543af408381ce 0x21c015804f0106) (w 0x14a015c017000a 0x1ebc037404f8cba 0x117c2cd862480df 0x17a4037836709c6)))) (q (q (q (w 0x39c0028399009e 0x13e003862d0c52 0x90c447803b0e4d 0xc943e3406f8d46) (w 0x95403a84d91102 0x1a8c0f1834f0ebe 0xac316804f0092 0x5c32e8005000e)) (q (w 0xe842c280548057 0xbc1d0858500fe 0xac00b8005000e 0x13e01b806e805f) (w 0x13c351870900f9 0x1440b8865d0092 0x5c0028007005e 0x1c01580450056))) (q (q (w 0xbe08d864a8057 0x1a82022c00d0459 0xadc021400d801a 0x33405680588087) (w 0xb9c2bc404981a2 0x146015863a809f 0x18ba02ac12d0bd9 0x191a037c631002e)) (q (w 0x1c31d86510056 0x1f600385f880eb 0x1b6a03fc0070ca1 0x65c346408390da) (w 0xbec34840878c12 0x1f8a044c243103e 0x160a045c2210316 0x15431e408d805e)))))) (q (q (q (q (q (w 0x23e091863080ab 0x1c600380710ca1 0x188a04ac0070cb1 0x10aa035c5e900d6) (w 0x1b94115814b076a 0x284321409b8486 0x17a40968622813f 0x1c6038807c8143)) (q (w 0x9d425f849b03dd 0x2a6121803702d2 0x162205cc0070c59 0x1c31d40bd800e) (w 0x3c4023800e818f 0x11601483b1008a 0x326310843f0c7d 0x136184804d00a9))) (q (q (w 0x1fc06cc1ad0d15 0x1a4219804d0406 0x162c417840281b7 0x40400c800f06a6) (w 0x240e080290486 0x32400386a50866 0x32606d81d701b6 0x23631a81a70119)) (q (w 0x192c1ba80110be6 0xfc00d40c98192 0x12406080c300b2 0x162c0098402807f) (w 0x3c00c8353008e 0x4e0d880290202 0x11410c80910ae5 0xa400780d5008e)))) (q (q (q (w 0x4c08081230012 0x23419b400f809a 0x18a007c04d001e 0x2d427784db04e2) (w 0xa3442b81b90f0e 0xa7c15b862300de 0x1b9440f809b0076 0x6c432680050486)) (q (w 0x4e32580c900fe 0x2fc04b82550139 0x6c400985ef01ee 0x3c03f864b0c92) (w 0xfa007c04d000e 0x1afc007401381ee 0x6401e80c68033 0xc60188019801e))) (q (q (w 0x8e0f9802303e9 0x28a009c1170025 0x1ae41d18771035e 0x1d7c38481090dbe) (w 0x64002862104aa 0xbcc03382fe807b 0x640038005013e 0xc42fc403f882a)) (q (w 0xc620a80070cc2 0x148c05983b50ce9 0x6401f80170d16 0x191a018c031082a) (w 0x64003863b0cd6 0x181401e403f882a 0x105401881bb0602 0x52c3a4403d807e))))) (q (q (q (q (w 0xfc07b80bf02f2 0xf40188069037e 0xcc05f8080807b 0x6fc15b8175061e) (w 0x3dc01e801700d2 0x6620a80190062 0xbfa00fc643003d 0xc635f80190016)) (q (w 0x2c018801f0c8d 0x7e018804d0032 0xf1c00181bb0601 0x18bc0058647000a) (w 0x15417980190c86 0x1bea005c031003e 0xe401280a7025e 0x2d420c80df09b2))) (q (q (w 0xec13281c50296 0x1f74087870703fa 0x198403480050482 0x1c32f81e30fce) (w 0x1c02e863b0032 0x216a00fc00b002e 0x184c0e782ed020a 0x11b404280b30132)) (q (w 0x7f401d86b90006 0x9541e3875f0ede 0x17ac2fa8017000a 0x17cc2fc81e30352) (w 0x640058007003e 0xa443280ba8007 0x1cfa00fc28101be 0x9a018c0230052)))) (q (q (q (w 0x37c01c81c503b6 0x9c340801e804f 0x11ac0cf81f7025e 0xdc16380690152) (w 0x78c0d4808b07ca 0x2cc1b88003001e 0x207c05a86e50296 0x106c0b4401f8016)) (q (w 0x841b682d3093a 0x10640f884d9004a 0x42c27e4021800a 0x7e430682630956) (w 0x46401840278112 0xc60f1857b0c62 0x90c01d808b004d 0x1892013c81f016a))) (q (q (w 0x106401084d90372 0xec3728005004e 0x207c05a81f70486 0x3c0f181a9006e) (w 0x7c018800b06e2 0xec001881f07ca 0x100a00fc00b0486 0x18ac010c71d00f2)) (q (w 0x9e2f780290a0e 0x89426c81b90be1 0xec05a80270122 0x17d4002825503fa) (w 0xdc400781e30352 0xc00f85eb0016 0x4640148020803f 0x18ec0d380bd0762))))))))) (q (q (q (q (q (q (w 0xc03f800700fa 0xd7a001c00b003e 0xa042c0401f8032 0xc0078435003e) (w 0x189402e800b06e2 0x174007843b086a 0xf94001800b06e2 0x9f400180190e16)) (q (w 0xe00380190006 0x3dc12a817b0dbd 0x5c005401980d2 0x2a00bc0030032) (w 0x1c05540138026 0x15fa00bc0170006 0x210432440198012 0x24326822509b2))) (q (q (w 0x2d40478091014a 0x1412a81fd0076 0x3c0f181a904be 0x2c009801906e2) (w 0x2041c68630803f 0x10cc07b80690022 0x97c00c806b017e 0x3c00f843b0026)) (q (w 0x5c038800b06e2 0x160a001c00304be 0x2e001857306d2 0xfd419c829d05b5) (w 0x341bf83b5051e 0x33c00380ad015e 0xc0af80d1020a 0x3e17285ea801b)))) (q (q (q (w 0xf0c2fa802504f5 0x5741dc83f706de 0x3c03683a1099e 0x414163800d0016) (w 0x57c067809901a2 0x21c03d400b8006 0x1c005865f0cc2 0xc0af80cf0132)) (q (w 0xb441c82da8017 0x414067800d0162 0x15ac001815f01a2 0x2c3e083b5056e) (w 0x1984029807c8017 0x30c00d801d018a 0x1400580b30182 0x17ca005c003000e))) (q (q (w 0x15ac001805d079a 0x2c02f805b0036 0x1f40708568801b 0x6c2b5800d0cbe) (w 0x12c032805f00b6 0x2e00180070016 0x18c427a81830f5d 0x53c447821b0c92)) (q (w 0x22c37286a30486 0x3603f85ef0c9a 0x2e00180050016 0x1401580730bd5) (w 0x2c1b880750016 0xc002800c8017 0x71c161400b8016 0x15dc00285fd0006))))) (q (q (q (q (w 0x207c03b400d8006 0x2cc060801b003a 0x140af80cd1002 0x2c08c80070006) (w 0xf541898014801f 0x4640af80d10082 0x3410c80c3057e 0xc00d8035006e)) (q (w 0x3c04c80ad015e 0x15c2b4400d8016 0xc0af80d10642 0x30c0058119000e) (w 0x3c05680af0036 0x167c066400d801a 0x70c029811f026a 0xc00283e50492))) (q (q (w 0xdc0af82490ab2 0x2f2007c00b0006 0x36006800f0e82 0x1a341da85c90b0d) (w 0x33404c83810c12 0xd3c0fe80b3016a 0x140af81e304aa 0x1c00685f90bea)) (q (w 0x341f386b50006 0x87c06b400b8016 0x18405a85870956 0x78c12a834f03fa) (w 0x17d4007c003000a 0x2c2b980070bf2 0x196c033400b801a 0xe0a006c64b0cbe)))) (q (q (q (w 0x1744008c0c30572 0x1400640138006 0x19540338648801b 0xc2208005012a) (w 0x18a403340158016 0x1e9200bc6230172 0x6600184330086 0x46400c8241009d)) (q (w 0x414060801b002a 0x4c22280d3019e 0x66005800302be 0x17c00d856b0019) (w 0x5c001843d000e 0x360018445000a 0x15ac31a81a701dd 0xc21e805f0036))) (q (q (w 0x642e88013001a 0x6a006c00b0006 0x3a200bc05f0ad6 0x24c2c140198086) (w 0x76001843d005e 0x174400cc0170031 0x10cc00a83e7003a 0x26400580030026)) (q (w 0x1b64005400d801a 0x15a2005c00d0006 0x192a006c0070bce 0x4e001807f079a) (w 0x1b6a00ac3cd0005 0x1ec0a881310bc2 0xc00380150cc2 0x32c0c98758802b)))))) (q (q (q (q (w 0x6c36d80ad02fa 0x2d408b82d90b0e 0x19d42c1803b0166 0x1dbc00782550d46) (w 0x5432f865b078e 0x97c00280130022 0x4600180070016 0x42009c2b7016d)) (q (w 0x744006401581b2 0x19443e8833906b6 0x440098017002a 0x360058009000e) (w 0x1922008c0030f4a 0xd6c2b18095037a 0x4c00d81b50672 0x3422080110ad6))) (q (q (w 0xaec00c40118006 0xd641ec814703aa 0x10cc00881210416 0x360058007001a) (w 0x19e405a84af0045 0x9541a7876f010a 0xc35181e3001e 0x1440158637001f)) (q (w 0x1c006800b04be 0x49c00486488023 0x34005825f0142 0x4404780110006) (w 0x1742004c00b04be 0x260018009001a 0x2e0028067001d 0x161c299808305d5)))) (q (q (w 0x19e425e80b50936 0x1dbc1e3865d0dbe 0x141a7800b04aa 0x27c18481e30006) (w 0x16003800905fe 0xf9c39480090099 0xc1998007000a 0x10012)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have good : Claims4 f s2518309 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2486 u108 108) u128 128),(R Z4082 u106 106)⟩,⟨Z402,(R u37 (R u1 Z1678 1) 37),Z2858,Z402⟩,⟨(R (R u15 Z747 15) u143 143),(R u101 (R Z1904 u69 69) 101),Z3601,(R (R u15 Z747 15) u143 143)⟩,⟨(R u85 Z1062 85),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3953 u114 114),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z38 1),Z1511,(R (R Z2618 u59 59) u179 179),Z4104⟩,⟨Z476,Z1770,(R u57 Z2926 57),Z476⟩,⟨(R u76 Z822 76),(R u37 Z1959 37),Z3670,(R u76 Z822 76)⟩,⟨Z1128,Z2342,(R Z3996 u106 106),Z1128⟩⟩,⟨⟨(R u65 Z116 65),(R u27 (R u15 Z1559 15) 27),(R u60 Z2662 60),Z4126⟩,⟨(R u76 Z542 76),Z1811,Z3257,(R u76 Z542 76)⟩,⟨Z904,Z2029,Z3825,Z904⟩,⟨(R u85 Z1169 85),(R u15 Z2389 15),Z4025,(R u85 Z1169 85)⟩⟩,⟨⟨Z183,Z1620,(R (R Z2777 u56 56) u62 62),Z4160⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1870 u108 108),Z3352,(R (R Z666 u69 69) u79 79)⟩,⟨Z990,(R u57 Z2070 57),Z3909,Z990⟩,⟨Z1229,Z2425,(R Z4045 u90 90),Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),Z2551,Z4086⟩,⟨(R u1 Z408 1),Z1723,(R u120 Z2892 120),(R u1 Z408 1)⟩,⟨(R u15 Z781 15),(R u37 Z1908 37),Z3632,(R u15 Z781 15)⟩,⟨(R u85 Z1069 85),(R u37 Z2281 37),Z3960,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1524 u62 62),(R (R Z2642 u113 113) u123 123),Z4108⟩,⟨(R Z480 u12 12),Z1774,(R u57 Z3117 57),(R Z480 u12 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),Z3746,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1133 21),(R Z2354 u62 62),(R Z4002 u114 114),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1563 15),(R u120 Z2680 120),(R Z4133 u114 114)⟩,⟨(R u76 Z612 76),Z1819,(R (R Z3261 u125 125) u128 128),(R u76 Z612 76)⟩,⟨(R (R Z934 u90 90) u114 114),(R u120 Z2045 120),Z3870,(R (R Z934 u90 90) u114 114)⟩,⟨Z1190,(R u15 Z2395 15),Z4029,Z1190⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u126 Z2799 126),(R u76 Z187 76)⟩,⟨Z681,(R u37 Z1879 37),Z3488,Z681⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3917,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2437,Z4067,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),(R (R Z2566 u58 58) u178 178),Z4090⟩,⟨(R u65 Z434 65),Z1728,(R (R u120 Z2906 120) u128 128),(R u65 Z434 65)⟩,⟨Z793,(R u101 Z1933 101),Z3645,Z793⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),(R Z3984 u90 90),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1541 126),(R (R Z2646 u113 113) u123 123),(R Z4115 u106 106)⟩,⟨(R (R Z510 u90 90) u106 106),Z1788,(R u126 (R u122 Z3201 122) 126),(R (R Z510 u90 90) u106 106)⟩,⟨Z894,(R u101 Z1995 101),Z3774,Z894⟩,⟨(R u21 Z1143 21),(R u126 Z2371 126),Z4016,(R u21 Z1143 21)⟩⟩,⟨⟨Z160,(R u27 (R u15 Z1570 15) 27),Z2700,Z4140⟩,⟨(R (R u76 Z616 76) u108 108),(R Z1841 u164 164),Z3319,(R (R u76 Z616 76) u108 108)⟩,⟨(R u27 Z945 27),(R u120 Z2049 120),Z3899,(R u27 Z945 27)⟩,⟨(R Z1206 u56 56),(R u15 Z2401 15),(R Z4037 u90 90),(R Z1206 u56 56)⟩⟩,⟨⟨Z286,(R Z1655 u128 128),Z2826,Z286⟩,⟨(R Z697 u142 142),(R u101 Z1890 101),Z3517,(R Z697 u142 142)⟩,⟨Z1036,Z2170,(R Z3944 u90 90),Z1036⟩,⟨Z1305,(R (R Z2457 u44 44) u176 176),(R Z4071 u114 114),Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2610,Z4094⟩,⟨Z459,Z1751,(R (R u120 Z2911 120) u128 128),Z459⟩,⟨(R u76 Z816 76),(R u101 Z1940 101),Z3663,(R u76 Z816 76)⟩,⟨(R u21 Z1083 21),Z2329,Z3991,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1553,Z2651,(R Z4119 u106 106)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1800,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u27 (R u15 Z529 15) 27)⟩,⟨Z899,Z2011,Z3817,Z899⟩,⟨(R u85 Z1157 85),Z2385,Z4021,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1588,(R u37 (R u21 Z2720 21) 37),(R Z4147 u114 114)⟩,⟨(R Z643 u5 5),(R Z1865 u108 108),Z3325,(R Z643 u5 5)⟩,⟨Z959,(R u120 Z2054 120),Z3904,Z959⟩,⟨(R u120 Z1223 120),Z2413,(R Z4041 u90 90),(R u120 Z1223 120)⟩⟩,⟨⟨(R Z323 u5 5),Z1659,(R u120 Z2839 120),(R Z323 u5 5)⟩,⟨Z720,(R u101 Z1895 101),Z3524,Z720⟩,⟨Z1040,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3949,Z1040⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2463,Z4078,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u76 Z1437 76),(R (R Z2487 u108 108) u128 128),Z4083⟩,⟨Z404,(R u101 (R u65 Z1692 65) 101),(R u120 Z2886 120),Z404⟩,⟨(R (R u15 Z748 15) u143 143),Z1905,Z3602,(R (R u15 Z748 15) u143 143)⟩,⟨(R u85 Z1064 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3954,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1512,(R (R Z2619 u59 59) u179 179),Z4105⟩,⟨Z477,Z1771,(R u57 Z2927 57),Z477⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),Z3689,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),Z2344,Z3998,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1560 27),Z2663,Z4127⟩,⟨(R u76 Z547 76),Z1813,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u76 Z547 76)⟩,⟨Z906,(R Z2034 u56 56),Z3854,Z906⟩,⟨(R u85 Z1170 85),Z2390,(R Z4026 u114 114),(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u126 (R u120 Z2793 120) 126),Z4161⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1873 37),Z3384,(R (R Z668 u69 69) u79 79)⟩,⟨Z992,(R u57 Z2074 57),(R Z3910 u114 114),Z992⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2430 u79 79),(R Z4049 u90 90),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1456 21),(R (R Z2562 u58 58) u178 178),(R Z4087 u114 114)⟩,⟨(R u1 Z417 1),Z1724,(R u120 Z2897 120),(R u1 Z417 1)⟩,⟨(R u15 Z785 15),(R u37 Z1910 37),Z3635,(R u15 Z785 15)⟩,⟨(R u85 Z1073 85),(R u37 Z2284 37),Z3981,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u126 Z1530 126),(R Z2643 u113 113),Z4109⟩,⟨(R Z481 u12 12),Z1775,(R u57 Z3118 57),(R Z481 u12 12)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),Z3749,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1140 21),(R u126 Z2358 126),Z4004,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u27 (R u15 Z1565 15) 27),Z2683,Z4134⟩,⟨(R (R u76 Z613 76) u108 108),Z1822,(R (R Z3263 u123 123) u125 125),(R (R u76 Z613 76) u108 108)⟩,⟨Z936,Z2046,Z3871,Z936⟩,⟨Z1196,(R u15 Z2398 15),Z4033,Z1196⟩⟩,⟨⟨Z190,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,Z190⟩,⟨Z684,(R u37 Z1882 37),Z3491,Z684⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3941,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2439,(R Z4068 u106 106),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1481 85),(R (R Z2567 u58 58) u178 178),Z4091⟩,⟨(R u65 Z437 65),Z1729,(R (R u120 Z2907 120) u128 128),(R u65 Z437 65)⟩,⟨Z797,(R u101 Z1934 101),Z3649,Z797⟩,⟨(R u21 Z1078 21),(R u101 Z2311 101),Z3987,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1542 126),Z2647,(R (R Z4116 u106 106) u114 114)⟩,⟨Z512,Z1791,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z512⟩,⟨Z896,(R u101 Z1996 101),Z3810,Z896⟩,⟨(R u21 Z1144 21),(R u126 Z2375 126),(R Z4017 u90 90),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u27 Z1571 27),(R u37 (R u21 Z2710 21) 37),(R Z4141 u114 114)⟩,⟨(R (R u76 Z617 76) u108 108),(R (R Z1842 u44 44) u164 164),Z3321,(R (R u76 Z617 76) u108 108)⟩,⟨Z946,(R u120 Z2051 120),Z3900,Z946⟩,⟨Z1213,(R u15 Z2402 15),(R Z4038 u90 90),Z1213⟩⟩,⟨⟨Z288,(R Z1656 u128 128),(R Z2829 u56 56),Z288⟩,⟨Z699,(R u101 Z1891 101),Z3519,Z699⟩,⟨Z1037,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3946,Z1037⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4072,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1501,Z2613,Z4101⟩,⟨Z465,(R (R Z1762 u106 106) u114 114),(R u57 Z2923 57),Z465⟩,⟨Z818,(R u101 Z1941 101),Z3665,Z818⟩,⟨(R u21 Z1085 21),Z2330,Z3992,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1554 27),(R u60 Z2655 60),(R Z4123 u106 106)⟩,⟨(R u15 Z530 15),Z1801,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z530 15)⟩,⟨Z901,Z2016,Z3820,Z901⟩,⟨(R u85 Z1159 85),(R u15 Z2386 15),Z4022,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1600 u79 79) u91 91),(R u101 (R u85 Z2736 85) 101),Z4148⟩,⟨Z651,(R Z1866 u108 108),Z3327,Z651⟩,⟨Z969,(R u120 Z2056 120),Z3905,Z969⟩,⟨(R u120 Z1226 120),Z2414,(R (R Z4042 u90 90) u114 114),(R u120 Z1226 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2840 120),(R (R Z352 u69 69) u79 79)⟩,⟨Z723,(R u101 Z1896 101),Z3525,Z723⟩,⟨Z1041,Z2214,(R Z3950 u106 106),Z1041⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2482 u108 108) u128 128),Z4079,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1442 u90 90) u91 91) u124 124),(R u57 Z2490 57),Z4084⟩,⟨Z405,(R u101 (R u65 Z1698 65) 101),(R u120 Z2888 120),Z405⟩,⟨Z777,(R u37 Z1906 37),Z3604,Z777⟩,⟨(R u85 Z1066 85),(R (R Z2222 u105 105) u123 123),Z3955,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1514,Z2626,(R Z4106 u114 114)⟩,⟨Z478,Z1772,(R u57 Z2928 57),Z478⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),Z3690,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),Z2347,Z4000,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u15 Z1561 15),(R u60 Z2667 60),Z4128⟩,⟨(R u76 Z593 76),Z1814,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u76 Z593 76)⟩,⟨Z908,Z2042,Z3866,Z908⟩,⟨Z1182,(R u15 Z2391 15),Z4027,Z1182⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u126 (R u120 Z2794 120) 126),(R u76 Z185 76)⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1874 37),Z3412,(R (R Z670 u69 69) u79 79)⟩,⟨Z996,Z2124,Z3911,Z996⟩,⟨(R u57 Z1242 57),(R Z2432 u79 79),Z4065,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1462 21),(R (R Z2563 u58 58) u178 178),(R Z4088 u114 114)⟩,⟨(R u1 Z420 1),Z1726,(R u120 Z2901 120),(R u1 Z420 1)⟩,⟨(R u15 Z786 15),(R u37 Z1913 37),Z3637,(R u15 Z786 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2287 37),Z3982,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u126 Z1536 126),(R (R Z2644 u113 113) u123 123),Z4113⟩,⟨(R u76 Z486 76),Z1785,(R u57 Z3124 57),(R u76 Z486 76)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),Z3756,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1141 21),(R u126 Z2365 126),Z4007,(R u21 Z1141 21)⟩⟩,⟨⟨Z151,(R u27 Z1566 27),(R u120 Z2692 120),Z4135⟩,⟨(R (R u76 Z614 76) u108 108),Z1831,Z3317,(R (R u76 Z614 76) u108 108)⟩,⟨(R u27 Z941 27),(R u120 Z2047 120),Z3872,(R u27 Z941 27)⟩,⟨Z1199,Z2399,(R Z4035 u90 90),Z1199⟩⟩,⟨⟨Z247,Z1653,Z2823,Z247⟩,⟨Z687,(R u37 (R Z1888 u5 5) 37),Z3500,Z687⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3942,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1293,Z2450,Z4069,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1487 85),Z2594,Z4092⟩,⟨(R u65 Z443 65),Z1732,(R (R u120 Z2909 120) u128 128),(R u65 Z443 65)⟩,⟨(R u76 Z814 76),(R u101 Z1936 101),Z3651,(R u76 Z814 76)⟩,⟨(R u21 Z1080 21),(R u101 Z2317 101),Z3988,(R u21 Z1080 21)⟩⟩,⟨⟨Z88,(R u126 Z1546 126),(R u60 Z2649 60),(R Z4117 u106 106)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1796,Z3211,(R u27 (R u15 Z524 15) 27)⟩,⟨Z897,(R u101 Z1998 101),Z3813,Z897⟩,⟨(R Z1154 u151 151),Z2382,Z4019,(R Z1154 u151 151)⟩⟩,⟨⟨(R Z163 u12 12),(R u27 (R u15 Z1572 15) 27),(R u37 (R u21 Z2716 21) 37),(R Z4142 u114 114)⟩,⟨Z618,(R (R Z1843 u44 44) u164 164),Z3322,Z618⟩,⟨(R u27 Z954 27),Z2052,(R Z3901 u90 90),(R u27 Z954 27)⟩,⟨(R u120 Z1217 120),Z2409,(R (R Z4039 u90 90) u106 106),(R u120 Z1217 120)⟩⟩,⟨⟨Z291,(R Z1657 u128 128),(R Z2830 u56 56),Z291⟩,⟨Z700,(R u101 Z1892 101),Z3521,Z700⟩,⟨Z1038,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3947,Z1038⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4073,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,Z1503,(R (R Z2615 u59 59) u179 179),Z4102⟩,⟨Z466,(R (R Z1763 u106 106) u114 114),(R u57 Z2924 57),Z466⟩,⟨(R u76 Z820 76),Z1957,Z3666,(R u76 Z820 76)⟩,⟨(R u85 Z1104 85),Z2336,Z3994,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1557,(R u60 Z2656 60),Z4124⟩,⟨(R u27 (R u15 Z531 15) 27),Z1808,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u27 (R u15 Z531 15) 27)⟩,⟨Z902,Z2020,Z3823,Z902⟩,⟨(R u85 Z1166 85),Z2387,(R Z4023 u106 106),(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1605 u79 79) u91 91),(R u101 (R u85 Z2742 85) 101),Z4149⟩,⟨Z654,(R Z1868 u108 108),Z3328,Z654⟩,⟨(R Z983 u91 91),(R u120 Z2057 120),(R Z3907 u106 106),(R Z983 u91 91)⟩,⟨(R u120 Z1227 120),Z2416,(R Z4043 u90 90),(R u120 Z1227 120)⟩⟩,⟨⟨Z363,(R u37 (R u1 Z1672 1) 37),(R u120 Z2841 120),Z363⟩,⟨(R u15 Z731 15),(R u101 Z1898 101),Z3545,(R u15 Z731 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3951,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2483 u108 108),Z4080,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1447,Z2511,Z4085⟩,⟨Z406,Z1712,(R u120 Z2891 120),Z406⟩,⟨(R u15 Z780 15),(R u37 Z1907 37),Z3613,(R u15 Z780 15)⟩,⟨(R u85 Z1068 85),(R u37 Z2278 37),Z3956,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1517,(R (R Z2641 u113 113) u123 123),Z4107⟩,⟨Z479,Z1773,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z479⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),Z3742,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1132 21),(R Z2353 u62 62),(R Z4001 u114 114),(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1562,(R u120 Z2679 120),Z4132⟩,⟨(R u76 Z597 76),Z1818,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u76 Z597 76)⟩,⟨(R (R Z933 u90 90) u114 114),(R u120 Z2043 120),Z3868,(R (R Z933 u90 90) u114 114)⟩,⟨Z1187,(R u15 Z2392 15),Z4028,Z1187⟩⟩,⟨⟨Z186,(R (R Z1630 u64 64) u160 160),(R u120 Z2795 120),Z186⟩,⟨Z671,(R u37 Z1878 37),Z3449,Z671⟩,⟨(R (R Z1011 u28 28) u148 148),Z2135,Z3913,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),Z2435,Z4066,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1470 u157 157),(R (R Z2565 u58 58) u178 178),Z4089⟩,⟨(R Z429 u137 137),Z1727,(R u120 Z2904 120),(R Z429 u137 137)⟩,⟨(R u15 Z787 15),(R u101 Z1932 101),Z3644,(R u15 Z787 15)⟩,⟨Z1076,(R u37 Z2290 37),(R Z3983 u90 90),Z1076⟩⟩,⟨⟨(R u65 Z69 65),Z1540,(R Z2645 u123 123),(R Z4114 u106 106)⟩,⟨(R u76 Z496 76),Z1787,(R Z3129 u62 62),(R u76 Z496 76)⟩,⟨Z883,(R u101 Z1986 101),Z3773,Z883⟩,⟨(R u21 Z1142 21),(R u126 Z2369 126),Z4008,(R u21 Z1142 21)⟩⟩,⟨⟨Z157,(R u15 Z1569 15),(R (R Z2697 u114 114) u124 124),Z4136⟩,⟨(R (R u76 Z615 76) u108 108),(R (R Z1839 u44 44) u164 164),Z3318,(R (R u76 Z615 76) u108 108)⟩,⟨(R u27 Z944 27),Z2048,Z3896,(R u27 Z944 27)⟩,⟨(R Z1205 u56 56),(R u15 Z2400 15),(R Z4036 u90 90),(R Z1205 u56 56)⟩⟩,⟨⟨Z284,(R Z1654 u128 128),Z2824,Z284⟩,⟨Z690,(R u101 Z1889 101),Z3505,Z690⟩,⟨Z1022,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3943,Z1022⟩,⟨Z1296,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4070,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1496 u89 89) u125 125),Z2601,Z4093⟩,⟨(R (R Z455 u89 89) u105 105),Z1735,(R (R u120 Z2910 120) u128 128),(R (R Z455 u89 89) u105 105)⟩,⟨(R u76 Z815 76),(R u101 Z1939 101),Z3661,(R u76 Z815 76)⟩,⟨(R u21 Z1081 21),(R (R Z2325 u105 105) u125 125),Z3989,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1547 u90 90),Z2650,(R Z4118 u106 106)⟩,⟨(R u27 Z528 27),Z1799,Z3231,(R u27 Z528 27)⟩,⟨Z898,Z2009,Z3816,Z898⟩,⟨(R u85 Z1156 85),Z2383,Z4020,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1583,(R u37 (R u21 Z2719 21) 37),(R Z4143 u114 114)⟩,⟨(R u15 Z621 15),(R (R Z1844 u44 44) u164 164),Z3323,(R u15 Z621 15)⟩,⟨(R u27 Z956 27),(R u120 Z2053 120),Z3903,(R u27 Z956 27)⟩,⟨Z1219,Z2411,(R Z4040 u90 90),Z1219⟩⟩,⟨⟨Z300,(R Z1658 u128 128),(R u120 Z2837 120),Z300⟩,⟨Z719,(R u101 Z1894 101),Z3522,Z719⟩,⟨Z1039,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3948,Z1039⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4074,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1506,(R (R Z2616 u59 59) u179 179),(R Z4103 u106 106)⟩,⟨Z469,Z1765,(R u57 Z2925 57),Z469⟩,⟨(R u76 Z821 76),Z1958,Z3668,(R u76 Z821 76)⟩,⟨(R u85 Z1109 85),Z2340,(R Z3995 u106 106),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1558 27),(R u60 Z2661 60),(R Z4125 u114 114)⟩,⟨(R u27 Z532 27),Z1809,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u27 Z532 27)⟩,⟨Z903,Z2022,Z3824,Z903⟩,⟨(R u85 Z1168 85),Z2388,Z4024,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1606,Z2753,Z4153⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1869 u108 108),Z3351,(R (R Z665 u69 69) u79 79)⟩,⟨Z989,(R u57 Z2067 57),Z3908,Z989⟩,⟨(R u120 Z1228 120),Z2420,(R Z4044 u90 90),(R u120 Z1228 120)⟩⟩,⟨⟨Z384,(R u37 (R u1 Z1677 1) 37),Z2849,Z384⟩,⟨(R u15 Z734 15),(R u101 Z1901 101),Z3547,(R u15 Z734 15)⟩,⟨(R u85 Z1060 85),(R (R Z2218 u105 105) u108 108),Z3952,(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2484 u108 108) u128 128),(R Z4081 u106 106),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
