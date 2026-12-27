import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2598534 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228358203) (lf 140202699612375) (lf 3326217)) (node (lf 1220629) (lf 14295801989) (lf 16712081641) (lf 98967321215016)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 9445818464107210014928) (lf 99517145063557)) (node (lf 16040468655) (lf 136904298930391) (lf 2072701) (lf 16040468655))) (node (node (lf 11074084997) (lf 68723839311925) (lf 9445746397716005191888) (lf 3162411)) (node (lf 98966046916740) (lf 127008023044231) (lf 16175177933) (lf 138550545711156)) (node (lf 1384489) (lf 14027432081) (lf 2007251) (lf 1384489)) (node (lf 62126769446953) (lf 9224371956933029675162) (lf 2089087) (lf 62126769446953))) (node (node (lf 13355901063) (lf 1135012671898730668) (lf 1099008067021340836) (lf 3293511)) (node (lf 14698111123) (lf 181425459019852) (lf 69826438291503) (lf 136352327729216)) (node (lf 8560118009301034107016) (lf 1744981) (lf 16712114357) (lf 8560118009301034107016)) (node (lf 8855301943827497320592) (lf 8389369941) (lf 141304358969585) (lf 8855301943827497320592))) (node (node (lf 13892722831) (lf 35738289143856) (lf 9076870068535266164902) (lf 3211631)) (node (lf 6509830161) (lf 1695823) (lf 1144045712428351662) (lf 126458870415456)) (node (lf 11879686285) (lf 52232641470535) (lf 9445854497302812229816) (lf 11879686285)) (node (lf 103916265447589) (lf 69825498701911) (lf 9482770506747171700928) (lf 103916265447589)))) (node (node (node (lf 1204357) (lf 12819341499) (lf 14967038159) (lf 3277079)) (node (lf 46732801122323) (lf 1630279) (lf 16712016041) (lf 117659019165736)) (node (lf 12148056197) (lf 62128917192781) (lf 9445818464106941382832) (lf 12148056197)) (node (lf 16040452239) (lf 16711885013) (lf 68726725247036) (lf 16040452239))) (node (node (lf 13221798021) (lf 4094074925) (lf 9445746397715736690848) (lf 3309867)) (node (lf 5838659591) (lf 13356277897) (lf 132507057627309) (lf 1753174)) (node (lf 468396903785332744) (lf 16174948497) (lf 2023635) (lf 468396903785332744)) (node (lf 106114751783081) (lf 6510321755) (lf 69826371108926) (lf 106114751783081))) (node (node (lf 2751537159) (lf 1432179870104240174) (lf 61029808136231) (lf 3244363)) (node (lf 270233571573268492) (lf 1679437) (lf 132507192058063) (lf 123159530176596)) (node (lf 1532077) (lf 46734747664404) (lf 2007253) (lf 1532077)) (node (lf 12550840499) (lf 139103053766869) (lf 141304358904001) (lf 12550840499))) (node (node (lf 13892968591) (lf 106115557171361) (lf 62129454243881) (lf 3252619)) (node (lf 6510092321) (lf 6375989319) (lf 62129856716849) (lf 139653010145376)) (node (lf 15906218149) (lf 47834259308566) (lf 2056315) (lf 15906218149)) (node (lf 9002857885867424759972) (lf 12913153249393756520526) (lf 3162371) (lf 9002857885867424759972)))) (node (node (node (lf 872488965) (lf 35738222026805) (lf 53332690051153) (lf 3178789)) (node (lf 3556941829) (lf 1468229558850871302) (lf 16175145129) (lf 138549740404776)) (node (lf 56627600613383) (lf 12396716465226540220432) (lf 1007667) (lf 56627600613383)) (node (lf 62125695688745) (lf 6376104027) (lf 141304224522429) (lf 62125695688745))) (node (node (lf 4764917767) (lf 106115557187765) (lf 1892579) (lf 3277119)) (node (lf 2214780949) (lf 14564335753) (lf 1135039063399170220) (lf 2031736)) (node (lf 128105521160359) (lf 5704933395) (lf 2056371) (lf 128105521160359)) (node (lf 106114751766697) (lf 53332555767885) (lf 9445881521099733975230) (lf 106114751766697))) (node (node (lf 9740061023700435124228) (lf 12953575599) (lf 495453140528185382) (lf 3211601)) (node (lf 999887088542466190) (lf 6241755205) (lf 132507191861423) (lf 138552693194836)) (node (lf 4094042157) (lf 121510330671253) (lf 16712130791) (lf 4094042157)) (node (lf 1482805) (lf 139103053717709) (lf 141304224751809) (lf 1482805))) (node (node (lf 7674638256168252850312) (lf 9445602264933327044768) (lf 16712016103) (lf 98965710602256)) (node (lf 15101075617) (lf 14966989007) (lf 508967238012370992) (lf 138554572243056)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 8523833435) (lf 3288719399)) (node (lf 9002857885867424645268) (lf 140202833862875) (lf 3252619) (lf 9002857885867424645268)))) (node (node (node (lf 4630683653) (lf 68723570860085) (lf 53332622835744) (lf 3326245)) (node (lf 5704687637) (lf 15503909063) (lf 68727060930605) (lf 116560312827956)) (node (lf 127005338443943) (lf 132506252353743) (lf 67076786634802) (lf 127005338443943)) (node (lf 62125695672361) (lf 14967087323) (lf 9445872513900345000124) (lf 62125695672361))) (node (node (lf 11208302727) (lf 139101174472885) (lf 1099008067021586596) (lf 3178821)) (node (lf 2147663880) (lf 1044953874094915720) (lf 62129856897071) (lf 117660629778496)) (node (lf 101716705222793) (lf 14698586323) (lf 9224480056518695862450) (lf 101716705222793)) (node (lf 106114751733905) (lf 6510321741) (lf 141304359002361) (lf 106114751733905))) (node (node (lf 756683911430455428) (lf 17114325167) (lf 9076870068535266394310) (lf 3342691)) (node (lf 270353) (lf 15906513101) (lf 140203773255855) (lf 131955757547606)) (node (lf 7315234853) (lf 9002984002601856041108) (lf 16577781975) (lf 7315234853)) (node (lf 29140413874196) (lf 1826911) (lf 141303956250849) (lf 29140413874196))) (node (node (lf 10403094675) (lf 178125984538628) (lf 16175145191) (lf 117657408552976)) (node (lf 29139809902597) (lf 16040714439) (lf 132507192107185) (lf 139654889193596)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 16980598971) (lf 7449468967)) (node (lf 136902151184553) (lf 15101321431) (lf 3326211) (lf 136902151184553))))) (node (node (node (node (lf 155653) (lf 4228341811) (lf 14967070935) (lf 3178765)) (node (lf 172051) (lf 1613957) (lf 1974505) (lf 1376296)) (node (lf 12148088997) (lf 1712209) (lf 9445818464107210014896) (lf 12148088997)) (node (lf 12819226791) (lf 16711885015) (lf 68727664902236) (lf 12819226791))) (node (node (lf 13221568645) (lf 4362575917) (lf 8302034753247350751392) (lf 3195179)) (node (lf 116558232961156) (lf 1035945575865442438) (lf 16175177901) (lf 139650057355316)) (node (lf 22542605918217) (lf 132506252353741) (lf 2007219) (lf 22542605918217)) (node (lf 62125695639569) (lf 1810525) (lf 69827176546398) (lf 62125695639569))) (node (node (lf 13356032135) (lf 1564735) (lf 1892455) (lf 3342663)) (node (lf 14698373275) (lf 1695949) (lf 13503521126143398363182) (lf 138551351017536)) (node (lf 385069) (lf 51132995510293) (lf 2072821) (lf 385069)) (node (lf 1466419) (lf 8389369933) (lf 141304358969569) (lf 1466419))) (node (node (lf 113811198713999) (lf 35738289143840) (lf 9076870067985174806694) (lf 3244399)) (node (lf 6510092321) (lf 5436465223) (lf 1974385) (lf 131956428636256)) (node (lf 15906250925) (lf 52232641372183) (lf 9187586568371679461560) (lf 15906250925)) (node (lf 101716973625493) (lf 69825498701903) (lf 9482770506746634698944) (lf 101716973625493)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 17114587351) (lf 3293463)) (node (lf 172037) (lf 56630687948871) (lf 1908905) (lf 123156577386536)) (node (lf 810742502202318980) (lf 53331750395921) (lf 9445818463007429755056) (lf 810742502202318980)) (node (lf 8781505959783715618958) (lf 16711950553) (lf 141304224768237) (lf 8781505959783715618958))) (node (node (lf 1543577607) (lf 68723570810925) (lf 9445746396616225063072) (lf 3326251)) (node (lf 1252047976952643590) (lf 15638077639) (lf 16980484301) (lf 1835104)) (node (lf 468400752277372936) (lf 1728595) (lf 2023603) (lf 468400752277372936)) (node (lf 97318524493969) (lf 68725718605909) (lf 141304358985967) (lf 97318524493969))) (node (node (lf 1140924421) (lf 1432213954964701230) (lf 495453140528414790) (lf 3293515)) (node (lf 414364153214615564) (lf 5436448837) (lf 132507192058031) (lf 126458065109076)) (node (lf 1532079) (lf 50583239688212) (lf 2007221) (lf 1532079)) (node (lf 12148170899) (lf 123709890928845) (lf 141304358772929) (lf 12148170899))) (node (node (lf 44533509398537) (lf 9445602264933595545776) (lf 66527500754985) (lf 3187075)) (node (lf 53330676293649) (lf 7449731143) (lf 62129722499121) (lf 131956831289446)) (node (lf 12684992653) (lf 51682885550102) (lf 8523849851) (lf 12684992653)) (node (lf 9002857885867424759956) (lf 12913288357932669026382) (lf 3187075) (lf 9002857885867424759956)))) (node (node (node (lf 1409359877) (lf 4362575931) (lf 53332690051105) (lf 3195173)) (node (lf 5704425477) (lf 14430101703) (lf 16712016041) (lf 139649252048936)) (node (lf 1324083581899038726) (lf 15101206735) (lf 811091) (lf 1324083581899038726)) (node (lf 35737416622097) (lf 6241869907) (lf 139104127525053) (lf 35737416622097))) (node (node (lf 4765048839) (lf 139101174472891) (lf 15906709669) (lf 3309887)) (node (lf 2214764553) (lf 1044953874766020804) (lf 1957999) (lf 2064508)) (node (lf 101716705222821) (lf 6107619411) (lf 1859795) (lf 101716705222821)) (node (lf 132503030833321) (lf 68725987057749) (lf 9445881521099197104318) (lf 132503030833321))) (node (node (lf 11342520455) (lf 140200686117039) (lf 128108608413863) (lf 3211615)) (node (lf 999903581619568782) (lf 7315497029) (lf 140203773452495) (lf 139652204838996)) (node (lf 7315267629) (lf 9003002018649834406084) (lf 16712130775) (lf 7315267629)) (node (lf 33538661720085) (lf 1008927827197329612) (lf 141304224686305) (lf 33538661720085))) (node (node (lf 1543675923) (lf 9445602263833815416992) (lf 1908967) (lf 1179664)) (node (lf 123708011454609) (lf 16040730831) (lf 508966138500743216) (lf 139654083887216)) (node (lf 4228259887) (lf 9076798002144061571222) (lf 8523833403) (lf 4228259887)) (node (lf 106115288703145) (lf 15101321435) (lf 3260675) (lf 106115288703145)))) (node (node (node (lf 4630814725) (lf 8389107771) (lf 53332488618016) (lf 3211559)) (node (lf 46732801122309) (lf 14430036103) (lf 1639371844329504812) (lf 123157382692916)) (node (lf 127004935774343) (lf 132505178595473) (lf 2023669) (lf 127004935774343)) (node (lf 35737416605713) (lf 16846135515) (lf 9445872513899808129212) (lf 35737416605713))) (node (node (lf 13355786375) (lf 139101174472877) (lf 1062977070576468132) (lf 3293509)) (node (lf 2147647496) (lf 1044953874766020744) (lf 69826572574799) (lf 123158187999296)) (node (lf 8560118009301034123428) (lf 14295916691) (lf 16980582645) (lf 8560118009301034123428)) (node (lf 132504104607913) (lf 8389402717) (lf 141304359002353) (lf 132504104607913))) (node (node (lf 9887797121270329483268) (lf 1581121) (lf 9076870068535266394278) (lf 3178861)) (node (lf 532513) (lf 14832738501) (lf 1144046262788341966) (lf 136353804124246)) (node (lf 7315365933) (lf 9003002017000365523092) (lf 2039929) (lf 7315365933)) (node (lf 32988905898004) (lf 53332690034775) (lf 141303956250817) (lf 32988905898004))) (node (node (lf 12013707411) (lf 14295867589) (lf 16712016103) (lf 123154966773776)) (node (lf 1315075283132653572) (lf 13893165199) (lf 141303419347153) (lf 1315075283132653572)) (node (lf 7449600047) (lf 14564384981) (lf 17114816731) (lf 7449600047)) (node (lf 105565532881064) (lf 140202833862863) (lf 3350935) (lf 105565532881064))))) (node (node (node (node (lf 141838207991812) (lf 4228341787) (lf 17114587355) (lf 3244301)) (node (lf 3556941843) (lf 14295867589) (lf 16175145129) (lf 105564391079976)) (node (lf 11342749829) (lf 62128917192783) (lf 8892402629997261095088) (lf 11342749829)) (node (lf 16040452263) (lf 15101272277) (lf 68727664902204) (lf 16040452263))) (node (node (lf 11074183301) (lf 68723839311917) (lf 9445746397716005191840) (lf 3244331)) (node (lf 1237015) (lf 14027382981) (lf 139104396091597) (lf 1572928)) (node (lf 26940786647049) (lf 16175079633) (lf 2056439) (lf 26940786647049)) (node (lf 62126769446929) (lf 53332555817045) (lf 69827176546366) (lf 62126769446929))) (node (node (lf 7305658333200028598407) (lf 69823350956091) (lf 61029942616135) (lf 3162443)) (node (lf 119859250946194) (lf 1794255) (lf 13503584177088541343790) (lf 139650862661696)) (node (lf 163831125229612) (lf 50583239802948) (lf 16980549845) (lf 163831125229612)) (node (lf 3959857203) (lf 123709890978005) (lf 141304358969537) (lf 3959857203))) (node (node (lf 11745222791) (lf 35738289045536) (lf 1908841) (lf 3285391)) (node (lf 4362346513) (lf 6376005711) (lf 62129856946281) (lf 136354475212896)) (node (lf 12684992677) (lf 51682885648454) (lf 9445854497302006923448) (lf 12684992677)) (node (lf 103915996881045) (lf 69825364451415) (lf 9482770504547611443392) (lf 103915996881045)))) (node (node (node (lf 9798992004) (lf 9224227824150620029082) (lf 17114587343) (lf 3326231)) (node (lf 434197) (lf 56630687883271) (lf 16712081641) (lf 126455112319016)) (node (lf 1368103) (lf 62128917192721) (lf 1007715) (lf 1368103)) (node (lf 1450033) (lf 1117015867454570708) (lf 141304224653533) (lf 1450033))) (node (node (lf 4764803079) (lf 8389107765) (lf 1859683) (lf 3244337)) (node (lf 14429642899) (lf 14027382921) (lf 16980484269) (lf 1884262)) (node (lf 468400752277356552) (lf 5839167571) (lf 2056419) (lf 468400752277356552)) (node (lf 106114751783057) (lf 6241869909) (lf 9445881521099734106334) (lf 106114751783057))) (node (node (lf 2751537157) (lf 12953575611) (lf 495453140528414758) (lf 3342667)) (node (lf 10805797015) (lf 6241787981) (lf 140203907735759) (lf 131955623329876)) (node (lf 12483674284) (lf 121510330785989) (lf 16443416757) (lf 12483674284)) (node (lf 12550824083) (lf 139103322218709) (lf 141304224751857) (lf 12550824083))) (node (node (lf 7674566190327676371080) (lf 9445602264933595545760) (lf 66528037642281) (lf 3219847)) (node (lf 12953329809) (lf 7449862223) (lf 508967238281003088) (lf 138553901154406)) (node (lf 15906349229) (lf 135804653068487) (lf 8389615707) (lf 15906349229)) (node (lf 9002839869819446395028) (lf 12913288357382577635406) (lf 3195139) (lf 9002839869819446395028)))) (node (node (node (lf 2483101701) (lf 68723839311931) (lf 53332622934096) (lf 3227941)) (node (lf 5704687637) (lf 15503843527) (lf 1941613) (lf 1474612)) (node (lf 1324114368627269638) (lf 16174948559) (lf 811059) (lf 1324114368627269638)) (node (lf 62126769446959) (lf 8255152219) (lf 9445872513900345131228) (lf 62126769446959))) (node (node (lf 9597689991) (lf 139100906021045) (lf 15906414757) (lf 3326271)) (node (lf 2147663892) (lf 972891882010476680) (lf 69826572574823) (lf 2080894)) (node (lf 97318121808009) (lf 5839151123) (lf 1859763) (lf 97318121808009)) (node (lf 106114751766673) (lf 6510321749) (lf 9445881518900173848766) (lf 106114751766673))) (node (node (lf 11342520453) (lf 17114341567) (lf 127008828350631) (lf 3318163)) (node (lf 999903581619536014) (lf 14027432133) (lf 140203773452463) (lf 123159664394326)) (node (lf 4094009381) (lf 8117540287063797563540) (lf 17114783975) (lf 4094009381)) (node (lf 32988906012708) (lf 1135030266232520908) (lf 141304224686273) (lf 32988906012708))) (node (node (lf 5570224147) (lf 1613893) (lf 15638257833) (lf 105562780467216)) (node (lf 1351717) (lf 14027448463) (lf 141303419363565) (lf 138555109113976)) (node (lf 7449485359) (lf 9076770979996205891734) (lf 17114833147) (lf 7449485359)) (node (lf 136902151184565) (lf 123710025162959) (lf 3293443) (lf 136902151184565)))) (node (node (node (lf 9463472261) (lf 35738221977645) (lf 141302345490653) (lf 3227943)) (node (lf 117110136283283) (lf 15503777927) (lf 1639378441399271468) (lf 126455917625396)) (node (lf 95668787273862) (lf 15101206733) (lf 2056437) (lf 95668787273862)) (node (lf 62126769446957) (lf 14832853147) (lf 9335178535360133824700) (lf 62126769446957))) (node (node (lf 13355835527) (lf 139100905971885) (lf 1099005867595432100) (lf 3211591)) (node (lf 1270064576834265106) (lf 1044953874766004360) (lf 69826572574767) (lf 126456722931776)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 2040053) (lf 8560081976655523119240)) (node (lf 132503030800529) (lf 68725718556749) (lf 141304359002337) (lf 132503030800529))) (node (node (lf 112161729912964) (lf 35738356260913) (lf 8781695141208057757862) (lf 3309933)) (node (lf 794657) (lf 15906480325) (lf 1080995317645164718) (lf 138552827412566)) (node (lf 11879686309) (lf 9003002018649834291348) (lf 9445854497302812360920) (lf 11879686309)) (node (lf 101716973740181) (lf 69825498701915) (lf 141303956119745) (lf 101716973740181))) (node (node (lf 10403111059) (lf 1679557) (lf 136904835915945) (lf 138548129792016)) (node (lf 99517413531813) (lf 16040845519) (lf 141303419347121) (lf 99517413531813)) (node (lf 11879702695) (lf 136903762043093) (lf 17114816699) (lf 11879702695)) (node (lf 136351858458792) (lf 15101321423) (lf 3178761) (lf 136351858458792))))) (node (node (node (node (lf 1106053) (lf 8254906427) (lf 140202699579599) (lf 3162391)) (node (lf 5704425491) (lf 14295801989) (lf 2040041) (lf 116559507521576)) (node (lf 12148121765) (lf 53331750412305) (lf 9445818464107209818288) (lf 12148121765)) (node (lf 16040583343) (lf 136904298930389) (lf 68727664771132) (lf 16040583343))) (node (node (lf 13221666949) (lf 8389140541) (lf 9445746397716005126304) (lf 3260715)) (node (lf 5838659603) (lf 14564253893) (lf 139104396091565) (lf 1736788)) (node (lf 468400752277372964) (lf 15101206673) (lf 2023651) (lf 468400752277372964)) (node (lf 91882494582086001678942224) (lf 68725987057755) (lf 69827176415294) (lf 91882494582086001678942224))) (node (node (lf 1122313) (lf 69823350956079) (lf 61029808365639) (lf 3195211)) (node (lf 6241624097) (lf 14631420108) (lf 140203907735783) (lf 117661971955796)) (node (lf 1433773) (lf 50583239802900) (lf 16980549813) (lf 1433773)) (node (lf 3557187603) (lf 139103322218715) (lf 141304358904033) (lf 3557187603))) (node (node (lf 13892706439) (lf 35738154827808) (lf 66528037642343) (lf 3342703)) (node (lf 6509830161) (lf 7449747535) (lf 62129856946225) (lf 138553498501216)) (node (lf 11611185293) (lf 51682885648406) (lf 9445854496202495295672) (lf 11611185293)) (node (lf 6936804533563976614036) (lf 69825364418639) (lf 9482761497348356702400) (lf 6936804533563976614036)))) (node (node (node (lf 1089541) (lf 1548349) (lf 1843297) (lf 3244315)) (node (lf 696341) (lf 1468220762757849094) (lf 136905372803241) (lf 131952670539816)) (node (lf 56628003282983) (lf 12396644407632502292496) (lf 1007699) (lf 56628003282983)) (node (lf 35737416622121) (lf 1794139) (lf 141304224653501) (lf 35737416622121))) (node (node (lf 2617434119) (lf 8389107757) (lf 23757373539) (lf 3211583)) (node (lf 14429642887) (lf 14564237449) (lf 15906480301) (lf 1966192)) (node (lf 101716168335525) (lf 6107603027) (lf 2056403) (lf 101716168335525)) (node (lf 132504104607919) (lf 8389369947) (lf 9445881521099734106302) (lf 132504104607919))) (node (node (lf 2751602697) (lf 140200686117051) (lf 468430992672604198) (lf 3178833)) (node (lf 12819112087) (lf 7315529805) (lf 140203907735727) (lf 136353669906516)) (node (lf 3288703013) (lf 121510599237781) (lf 17114800375) (lf 3288703013)) (node (lf 102266662445202) (lf 139103322218701) (lf 141304224751841) (lf 102266662445202))) (node (node (lf 7674638256168252850316) (lf 9445602264933595480224) (lf 16175145191) (lf 92368640737296)) (node (lf 15100813457) (lf 14027448519) (lf 508967238281003056) (lf 139653412798566)) (node (lf 1433647) (lf 9076798002144061571270) (lf 8389615675) (lf 1433647)) (node (lf 9002857884217955877012) (lf 123710025195735) (lf 3227907) (lf 9002857884217955877012)))) (node (node (node (lf 4630585349) (lf 4094124085) (lf 53332622934048) (lf 3309861)) (node (lf 5704425477) (lf 13893165191) (lf 68727060930637) (lf 105565196386356)) (node (lf 96218610196615) (lf 14027448465) (lf 679987) (lf 96218610196615)) (node (lf 35737416605737) (lf 6376087635) (lf 9445872513900345131196) (lf 35737416605737))) (node (node (lf 10134560903) (lf 106115557138605) (lf 1099008067021586628) (lf 3350935)) (node (lf 1476558856) (lf 1044949476048404616) (lf 62129856897103) (lf 116561118134336)) (node (lf 101716168319113) (lf 14430150867) (lf 1728691) (lf 101716168319113)) (node (lf 132504104607917) (lf 68725987057741) (lf 9408965512754617893054) (lf 132504104607917))) (node (node (lf 11342585993) (lf 17114325179) (lf 131407143297191) (lf 3309923)) (node (lf 1318945) (lf 14832771277) (lf 131407143362735) (lf 126458199326806)) (node (lf 3020201997) (lf 9003002018649834406036) (lf 17114783959) (lf 3020201997)) (node (lf 32988906012692) (lf 1135028616763703500) (lf 141304224555201) (lf 32988906012692))) (node (node (lf 10134659219) (lf 46734412128261) (lf 136905372803303) (lf 116557896908816)) (node (lf 29140078370853) (lf 14966972615) (lf 132507192107217) (lf 139654620758136)) (node (lf 4228243495) (lf 9076798002144061472918) (lf 16980599003) (lf 4228243495)) (node (lf 136901614280873) (lf 140202833862871) (lf 3318163) (lf 136901614280873)))) (node (node (node (lf 10000343173) (lf 4362575925) (lf 141302345474209) (lf 3326247)) (node (lf 117110136283269) (lf 127008023109831) (lf 16980517101) (lf 131953475846196)) (node (lf 126455515504774) (lf 16174948557) (lf 2007267) (lf 126455515504774)) (node (lf 35737416572945) (lf 16846151899) (lf 9445872510601273245884) (lf 35737416572945))) (node (node (lf 11208417415) (lf 864795044787683500) (lf 1099008066618687652) (lf 3227975)) (node (lf 12550627475) (lf 745551) (lf 69826438291535) (lf 131954281152576)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 16712114389) (lf 8560118009301034123400)) (node (lf 132504104607889) (lf 6241820749) (lf 141304359002305) (lf 132504104607889))) (node (node (lf 11745239183) (lf 35738356260897) (lf 9076843046387410583718) (lf 3342701)) (node (lf 4362346513) (lf 15906611405) (lf 1144046262788145326) (lf 139652339056726)) (node (lf 12685025453) (lf 1761367) (lf 9445854497302812360888) (lf 12685025453)) (node (lf 99517816152213) (lf 53332690001999) (lf 141303419248833) (lf 99517816152213))) (node (node (lf 12013723795) (lf 1745093) (lf 15638257833) (lf 139647641436176)) (node (lf 11611218085) (lf 16040714383) (lf 132507057660081) (lf 11611218085)) (node (lf 12819243183) (lf 15101272279) (lf 16846119099) (lf 12819243183)) (node (lf 136352328261800) (lf 17114603743) (lf 3211529) (lf 136352328261800))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bee35684670d5d 0x7c237ec0950169 0x169a0f3c1e70a46 0xcb41b341f18ad6) (w 0x160c28783448a47 0x93c129814c8dff 0x167c28e859a849f 0x167e04a81d68b37)) (q (w 0x1c062ab840706dd 0x10ee21d851f0881 0x1106294852f0b59 0xd561ae852106a9) (w 0xd762a285750b29 0xdca381c32d068d 0x14a41bb47058aae 0xfd4149837186e2))) (q (q (w 0x27c140835886ef 0x87c04681d68e0f 0x127c35047098a2e 0x9440a6470b8d3e) (w 0xe2435b424d849a 0x16fc2cc42518d82 0x16e4361470d8aea 0x146c2b2470f8b8a)) (q (w 0x127c1ae45658ace 0x1a1c34786930d22 0x1c4633686468acf 0x1c32389c5750b31) (w 0x157238ac2390a8e 0x14fc2ae47178a76 0x1c6e2dc855c8e33 0x159238ec46709e1)))) (q (q (q (w 0x1a0c358871f8926 0x9fc24f84368e43 0x1c9614c845e8e47 0xd4a393c50f0b45) (w 0x15d42cb472984f6 0x1cb614d83708e57 0x532397c48d0ac9 0x12542ce47318362)) (q (w 0x168c12547338746 0x1b7a39ac511038a 0x166a39bc54f0aa6 0x17dc3054739893e) (w 0x14ec2a286ce8bef 0x151c2a286988c17 0x18a432a864a8d33 0x53239dc1450582))) (q (q (w 0x8cc11d873d899e 0x1d062a985608e7f 0x9aa3a1c09d0019 0x8e42cc47458376) (w 0x18aa3a4c5470e8f 0x352315c1450bf6 0x15e40a6474b84aa 0xae416a82ba8e9b)) (q (w 0x18362fd860c8e9f 0x157a3a8c29b06e9 0x157a3a9c54f0b72 0x6ec0a0475583ee) (w 0x1d6619683488eaf 0x14023adc5710b4d 0x15dc1d0475d893e 0x1d8624f85028ebf))))) (q (q (q (q (w 0x5123b1c5170691 0x153c2b046298c52 0xe6416d82c68ecb 0x1d9e214842b05ee) (w 0x1da625381b30a15 0x1d2e07883ff0e95 0x1dae24881bb027d 0x1db61dd822d0b0d)) (q (w 0x7ba3a1c09f0e85 0xb5c12082bd0042 0x3413d835507a2 0x14dc19c833b058e) (w 0x72c1cd85388edf 0xa0413d800d058e 0x1d0c3b7835906ae 0x7dc08e81470296))) (q (q (w 0x9fc1ac427b83ea 0x1dc624a84388edf 0x1dce18180470579 0x10da3bac56b0b0d) (w 0x14f42b1477785b2 0x1dee11087748ef3 0x99a3bec2dd0961 0x10f23bfc1a501d6)) (q (w 0x2040ed478184fe 0x1e1628885868f07 0x14fc1c4827b0ac5 0x1e1e28b81d684f7) (w 0x19823c4c3e106c9 0x198626182c10e22 0x16b23c5c21f04cd 0x19a42f7478d8aea)))) (q (q (q (w 0x1e4600286250f1f 0x12c23c9c275086d 0x1e5621b843d02d2 0x1e5e11a823d0299) (w 0xb04002878f0c91 0x1e6624a85848f1f 0x10da3cdc2750689 0x15e429c479d8956)) (q (w 0x17ec2fc41cd839a 0x58c27e877c8bf3 0x40c21c8141087a 0x2041a544fd83ee) (w 0x1dc63b885828bf7 0x1df62b584950b05 0x9e23c9c7930689 0x191431cc5eb0c72))) (q (q (w 0x15a42d3479f8582 0x15ac2c147a18486 0x1e9604c83468f47 0x68413347a7876a) (w 0x1eae0c682668f53 0x1aa23d6c0e9082d 0x2541d98347065a 0x1ec629e855c8f5f)) (q (w 0xd1c04a851703b1 0x1ed611085868f67 0x15723dbc53d0abd 0x98a3dcc53f06fa) (w 0xe242ae47bb81d2 0x1a9a3dfc53f0f7b 0x15f40a647c18712 0x1f1624c85848f87)))))) (q (q (q (q (q (w 0x106a3e3c30d0831 0x15043aa47c98606 0x17c42f780048eab 0x17c629e84368bdf) (w 0x10f424a82750dfd 0x23c38147cb8872 0x1f3e02780b88f9b 0x160a3e8c0a50169)) (q (w 0x196c24d47d385a6 0x1f5616086450bd6 0x5123ebc1190299 0x2543d947918f22) (w 0x1f6e28881d68fb3 0x1ed63da8221012a 0x160a312c6250289 0x2ea3eec3470a1e))) (q (q (w 0x192416047df81ae 0x1f86118814c8c93 0xd143f1c50f0b0d 0x12be25784388fcb) (w 0xd2a3f3c76303b1 0x7623f4c3b5011e 0x13c05d47eb812a 0x1fbe25684388fdb)) (q (w 0x123f8c5110b4d 0xd1a2f5c5eb0bd2 0x18e42f447f3876a 0xed438145e9800a) (w 0xed420b4639812a 0x1fde06e84168feb 0xecc3fcc0950e05 0x1ff61d984168ff7)))) (q (q (q (w 0xcb41d9808f068d 0x15ec20285b68fff 0x1acc3ff86a89003 0x18bc12447ff8532) (w 0xcb43c486b49007 0x20163ff85b90512 0x1aa2403c08f0fe5 0x16ba402c299100a)) (q (w 0x1e9c34a48098aea 0x16bc0c1811d03ee 0xcb43c486b50aea 0x115c02182890d52) (w 0x1ffc29d88050abe 0x115e14c84530aa2 0x2ea3ffc0ed0cf1 0x115c3e048058122))) (q (q (w 0x14ec22985510aba 0x115e22b86a68f83 0x14ec22a84530f01 0x15442b181fb025e) (w 0x174422b853b08a6 0x1f0622b83890f82 0x114c2a8829504f5 0x1f0413dc04308aa)) (q (w 0xa1c21e445588ae 0x202e07482668f83 0x115a406c3e1082d 0x8843cc427b84f6) (w 0x1db62b5876c8f33 0x75a407c4550d66 0x8840eb48118f0a 0x8841dd8785011a))))) (q (q (q (q (w 0x1ad42e286a51027 0x115640784550d66 0x203e046822d03ad 0xd4a40ac27f0579) (w 0xf84349481784fe 0x95c2db48198d12 0x9ec22a86949037 0x115c22985510f7e)) (q (w 0x115603c80d084f7 0x115e24c822b0b09 0x1c4616087110ca5 0x15f440d43ed87da) (w 0x20760d282669037 0x1f8240fc30d0835 0x52c12047e1846e 0xe2c355414b828e))) (q (q (w 0x114c1c587b09043 0x114e13d86ab0aa2 0x10f4411c0f503b5 0x209e1c5855c904b) (w 0x1d62414c3f90845 0x1254277482b812a 0x20be06d8266905b 0x114c35a85c30d55)) (q (w 0x89c417445384f6 0x8b41e085869063 0x20d61e087029067 0xb6428148378132) (w 0x6b43f048398a12 0x20d241dc27104da 0x10cc0f4483d811e 0x1584292852b0b2e)))) (q (q (q (w 0x1d02219c5410aca 0x5740f447418702 0x20fe0b185970a62 0x1c2420c3c1068d) (w 0x12d42d1484380be 0x11c4218845e908b 0x17743a048478aa2 0xfbc1b747418a82)) (q (w 0xffc2d84849867a 0x213604788409097 0x1cea427c3d70841 0x10aa428c4bf0982) (w 0x21561e78853863a 0x168a219c2390865 0x79421f48578ad6 0x216e1fc842890b3))) (q (q (w 0x21762a884710ef1 0x1f84126817d04e1 0x6d4126485f846e 0x62a430c26d04e6) (w 0x217c12681ad00be 0x217e43082370fc2 0x218e19284830a11 0x21960c1803f0239)) (q (w 0x117a433c49f0b2d 0x12d442b48698076 0x147c29a81e890d7 0x21be2aa845e90db) (w 0xdc22fcc5f90009 0x68c33f487187ee 0x120c28548738de6 0x21de14e82ba90eb))))))) (q (q (q (q (q (q (w 0x167243cc4b509dd 0x1f0c2d7485990b2 0x21f6240855e90f7 0x53243fc1810f85) (w 0x1162440c23b0466 0x15ac2d248838862 0x221e1c5872e910b 0x1f0a444c2270d65)) (q (w 0x222e2da85b1099e 0x8de11b81b704e5 0x22362ca852d087d 0x1f0c0a682570b61) (w 0x16cc29285b48f87 0xdde1bf83768b67 0x221a2dac5530f71 0x15243c047b98bb2))) (q (q (w 0x1fbe2a187ee8f03 0x22323e0c5490f81 0x8f441f48878a86 0x21860768860907f) (w 0x13f242fc0ed10bd 0x17d400244fd8a82 0x17b62f680048beb 0x512002c5f30009)) (q (w 0x188c0a245f38c42 0x51631381448c43 0xb02311c6450581 0x192c16046278c8e) (w 0xb0632682c08c8b 0x10ba323c659085d 0x19ac303442f8cae 0x17ce33585f28c0f)))) (q (q (q (w 0x184a311c66b0c45 0x19b42f646138cda 0x188633686208bdb 0x1852313c66d0c4d) (w 0x19a430e46158cd2 0x18fe334863e8c3b 0x512002c6650009 0x195431d41458cca)) (q (w 0x190632a86408c77 0x19122fac6550be9 0x18dc31a46458caa 0x186631b86188c6b) (w 0x180230fc6370c3d 0x151c41f46018c6e 0x13f624484fc8c6f 0x1e42325c51503b1))) (q (q (w 0x3e4326c1c7038a 0x205232ac1db03ae 0x8fa32bc3250906 0x165428585790366) (w 0x12142a1849f0b36 0x19960b685988cb3 0xaea334c1cb03d9 0x140a335c3250922)) (q (w 0x4040f6466d898e 0x16cc0af887e8203 0x954138826d0b62 0x99a40ac5570816) (w 0xcbc3c7483f841e 0x1d8c0eb487f8662 0x16640b1874c8ec7 0x4443c841638b36))))) (q (q (q (q (w 0x15d42d8474d821e 0x6d40d6814c911b 0x224614c8378911f 0xb023adc3dd0eb5) (w 0x2ea449c3050612 0x1ccc27948958116 0x1430447338836 0x197424e40058156)) (q (w 0x35c3e846098c8a 0x225e1d283448fa3 0xe9444cc3dd082d 0x22762ab888c9137) (w 0x166244fc2550d69 0x95444e48a18af2 0x2262451c5bf0816 0xb7c2cc48998752))) (q (q (w 0x229e1498700914b 0xb1a454c3d10e51 0x17d2201c4090806 0x16fc44648ab8106) (w 0x22be1d18346915b 0x9ba458c49509d9 0xc2420d48b384aa 0x1cb6057872c916b)) (q (w 0x161a3a8c0af0ea1 0x86e10d88b78ade 0x1c1a45cc5570b6d 0x2bc00647078a9a) (w 0x5d42d248bb815a 0x5d42d448bd82e6 0x16fc39548bf82e6 0x230e04080ba9183)))) (q (q (q (w 0x22ca462c24d04dd 0x188c32748c78b92 0xdba188c3110c9f 0xdca464c5590532) (w 0x1e32465c33706f6 0x16ec44e48cd8b76 0x23460a88588919f 0x231a469c215116d)) (q (w 0xc422748c781da 0x13404980ba91ab 0xba4176844a91af 0xbe01788d491b3) (w 0x1be2316c5ef0c59 0x3b446248d58816 0x175435748c58cfe 0x17ba46dc6b30d4a))) (q (q (w 0x169a46ec6490106 0x1afa46fc2450ae6 0x1bca470c5bb0b7e 0x238647086c50baa) (w 0x1bc436185c90df1 0x131c2d948e191c2 0x239614c845891c7 0x1652473c4c708f2)) (q (w 0xb9c2d148e9892a 0x98a475c3e30832 0x102c35a48ed848a 0x23c6014800c91df) (w 0x23ce0438075068d 0x1692468c15311a1 0x13343c648f58ae6 0x8f4253872a91ef)))))) (q (q (q (q (q (w 0x16ec38948f98a8e 0xb3c37f47138a8e 0x199c26146ff8596 0x11e4263845a91f7) (w 0x85610a88ec91fb 0x23b60c781970c51 0x23e247fc24704c9 0x18c412549018b76)) (q (w 0x240e46f873a8497 0x222a482c32f0689 0x21ea483c5c9049e 0x17240db81af049e) (w 0x6fc076826e90f7 0x11e426388389213 0x21ee2e484c710f6 0x23261bd83371191))) (q (q (w 0x242e18a831f058d 0x165a486c2c507a9 0x61c3e1490f8af2 0x244647c889d0f1a) (w 0x5343cb84a70b2d 0x24561dd84169227 0x191248bc2591115 0x192248cc3e307ba)) (q (w 0x225a48dc3e307ba 0xe8c20b4897865e 0xcdc1be8356923b 0x24862dc872a923f) (w 0x217c41d81870fc1 0x53241dc0ed10c2 0x93a42fc1b7035e 0xecc35948f991f2)))) (q (q (q (w 0x249614982c69247 0xdba493c3370e0d 0x472494c2930812 0x24ae22f8459030a) (w 0x8e15d80230565 0x1372496c09d06b1 0x22743c6892f830e 0x22964528920913b)) (q (w 0xd72490c33f0019 0x16ba498c4a507a2 0x1572499c4cf04b2 0x7ba49ac54f0b82) (w 0xbcc26f435186a2 0x236646c8418926f 0x197613c863b0cb9 0xb8c22549398936))) (q (q (w 0x1ba173c8d905ce 0x99a46cc071003a 0x155c473419b8336 0x1164229845a91cf) (w 0x1612229c54f0b42 0x176c2b2493b8442 0xe24397493d891a 0x1c400e805c8e5f)) (q (w 0x38c3fa401d80de 0x25061898428927f 0xbdc151494387fa 0x251e29f8358928b) (w 0xd524a4c5d30b29 0x125421d494b879a 0x21a601c8868929b 0x20223b2c5c50ec9))))) (q (q (q (q (w 0x17442b0494f8b7e 0xc3427949518a76 0x2556243877892a7 0x1cb24abc4b50b51) (w 0x1744219495987b2 0x146c293843c92b7 0x257e19c835a92bb 0x157a4b0c5510abd)) (q (w 0x116a4b1c55108ee 0x10e213dc45904f6 0x170443e49658862 0x11c421885f092cf) (w 0x25ae13f835492d3 0x173443e496d8712 0x25be0c684ee90fb 0xd4a4b8c4bb0b45))) (q (q (w 0xe0c2b14973866e 0x153c4464975890e 0x21f629d887c92ef 0x25aa4bcc385102d) (w 0xf342cd496b870a 0x25f6192850a92f7 0x99a419c56b1065 0x10a2468c22511a2)) (q (w 0x26061bf897f864a 0xe5e1c88397068d 0x2d24c1c4310a71 0x261e047898581ba) (w 0x23c24c4c0dd0835 0x23c60f381eb0396 0x3744c5c08d0169 0x263e243855c931b)))) (q (q (q (w 0x16ca4c8c3e1127d 0xdfc2104993899e 0xa5422c4995864a 0x26662aa84d3132f) (w 0x266e24f85430b29 0x267604c821f03ad 0x16ca4cfc1690215 0x268e26689a1881a)) (q (w 0x150c2ba823b0b2d 0x23c1a449a5895a 0x26a613f843a934f 0x26ae2a9837d06e5) (w 0x166a4d6c48d1269 0x16e44bb49af8956 0x26c60cf826492ef 0x24d24b3c53d12cd))) (q (q (w 0x26ce24689358a7a 0xd524dac4710ab9 0x1041b949b78796 0xcdc1be89b986de) (w 0xcf416349bb8aa6 0x1d3c1ba837105e2 0xfc2a983830576 0x17642ae40398072)) (q (w 0x10e23a7c5530702 0x14f44da49bd893e 0x78421c49b58aa2 0x1c00580a083c3) (w 0x16b449785b08017 0x10ce0fa8432925f 0x22a23b7c5490edd 0xcdc1bd88a98a8a)))))))) (q (q (q (q (q (q (q (w 0x270607387c6937f 0x21ba204c4090e59 0x21be14e84310236 0x22124e1c3f90e59) (w 0x6ec28549c5896a 0x27260c08500938f 0x141a487c49f121d 0xcec3b749cb82fe)) (q (w 0x273e218843c939b 0x1d7a4e8c3fd0845 0x175c3a3475f87de 0x219e2a188668e8f) (w 0x274e17882f30b65 0x16524eac27f0565 0x8943e249d78a5e 0x1f160b684b0844b))) (q (q (w 0x27662a983830ac1 0x7ea4edc1a109e1 0xe8c20d49dd83a2 0x211c01c892a93bf) (w 0x10c423d82990aa6 0x15040fa855e8073 0x278618a85089257 0x278e28582f30a05)) (q (w 0x24424f2c4830a01 0x83c13149118b76 0x2ec3b9841a93cf 0xc5424189d48ee7) (w 0x134428149e98526 0x274e4e9850693d7 0xdca4b9c27f12e5 0x14cc21b49ed867a)))) (q (q (q (w 0x10f44cf843693df 0xaf24f8c5210a66 0x87c13149f3864a 0x127c2dd859493eb) (w 0x15824fbc5430aea 0x157a2b0c53b0b72 0xd4a4fcc53b0b9a 0xd724fdc3cd0a8a)) (q (w 0x23da4fec3cd0b7a 0x10c439148f787f6 0x239e21888e68e47 0xdc41b982a11241) (w 0x60426f49218ab2 0x40c0e481e893ff 0x1cc60d487309403 0xaf417c803b0545))) (q (q (w 0x155422c4a038566 0xe1e1c38718940b 0x59438cc0290215 0x165429684390be2) (w 0x281e2e6849f0e72 0x112c22781790225 0x27662a089d89413 0x20562e580f11029)) (q (w 0x282e044809b0bf1 0x1d7a22ac07708a9 0x212a3afc3c7067a 0x212e29785290b7a) (w 0x2836189831d058d 0x14cc290852f10b1 0x5b4104814c90b3 0x73a507c5990b2a))))) (q (q (q (q (w 0x75a0e7c07b03ba 0x15244b941dd8c9a 0x25ce11585868c9b 0x1372394c3cb0e51) (w 0xa420c4c18905fe 0x36c3d444dd85c6 0x284e13a843a9423 0x40250ac3e11089)) (q (w 0x249a080c54d013e 0x36c05a492786f6 0x286613f835a942f 0xd9a3aec5d30eb9) (w 0xdec3b747278e4e 0x14cc3c04a1b866e 0x131c2aa8808943b 0x1254107859c9013))) (q (q (w 0x106c27982670746 0x13ce0d2830d01d6 0x2852472c43111c9 0xf842d14a158ad6) (w 0x17144954a1f8ad6 0x152c1188a009443 0x36405d4a0183e6 0x9fc2a4835a9447)) (q (w 0x278626689e0944b 0x114a16cc2d90579 0xe2c2b24a27898e 0x28ae1d1879a9453) (w 0x22d2516c5d31335 0x16ec43348b58762 0x28c61078782945f 0x1eb2421c1ab1085)))) (q (q (q (w 0x143c3c44a3387c2 0x289a51ac8eb05c6 0x12042ae447788ee 0x28de1d98810944f) (w 0x140c28582f309c1 0x1294191850a9473 0x15141e689789477 0x28fe2b485b0947b)) (q (w 0x26aa48fc53f123d 0xdfc4e149ab866e 0x26962df89a49387 0x1582404c5bb1011) (w 0xdec32645618a9e 0x28862a78a208c9b 0x231a32bc3850cad 0x154413d41bf837e))) (q (q (w 0x231e2a4897884f7 0x1d1a487c543121d 0xdec4f447478a8e 0x22962ba88a492f3) (w 0x227243dc55510f5 0x172447c489d8aae 0x27a629e8a0691f3 0x2432489c5471225)) (q (w 0x149c230490d8586 0x153c4b3445d88ba 0x22962dc88a488c3 0x1bfa4b3c48113d1) (w 0x155c48846ff877a 0xe941d882c09223 0x22ae04588aa93d3 0x281e08880490251)))))) (q (q (q (q (q (w 0x27e2520c5bd0f19 0xc9421349f9891e 0x69e31681a69487 0x8f6253823d0b35) (w 0x18b619283850841 0x1e3a522c0a706cd 0xd94053878f8516 0x194c1f54a478a46)) (q (w 0xeac1a243eb8c4e 0x194e2fc85e90582 0x29261de87d30689 0x13c2525c3bb0cf9) (w 0x25c2526c17102f2 0x54c30449718a1e 0x66a527c4ed09e2 0xec1b8419b81ca))) (q (q (w 0x2b44904a51806e 0x2122004c00907f2 0x168a424c5590532 0xa42529c57107ca) (w 0xf9c39d4a558c86 0x7142cf4a5787ca 0x296625685948b3f 0x296e28f853306b5)) (q (w 0x297620c82cd082d 0x1c5e2a985cd0e2d 0x1c5a472c47311c9 0x14a440b4717890e) (w 0x5a40ae850494bf 0x1442f585fc94c3 0x3ec2fa86168bfb 0x189430e811294c7)))) (q (q (q (w 0x299e1f385a894cb 0x29a61ed83a5082d 0x29ae252831f0a01 0x142a48ac0e31229) (w 0x253a536c325093e 0xb942764a6f8e7e 0x92a538c4bb0b46 0xa8422f424b828a)) (q (w 0x1922150c5590236 0x2042539c3df07b6 0xd1a53ac3c10132 0xf840f84a778766) (w 0x192431f829094f3 0x207e073881e94f7 0xc3a53ec483086d 0x14f44ba464f8c9e))) (q (q (w 0x126439d49758aa6 0x28a62438a2894ff 0x284a540c5550b5d 0x13c0954a1381ea) (w 0x29562fc8a549507 0x1c6621c8719086d 0x253a542c3350a31 0x1e4006494f8aaa)) (q (w 0x71c3a64027804e 0xecc3da4a87838a 0x2a2e2f7891a9513 0x76a546c0e904c9) (w 0x17e43214a8f8442 0x15b41d585829523 0x70e0e181d49527 0x2a5628d852b03d1))))) (q (q (q (q (w 0x1cea54bc0f503a9 0x15ac2c24a998972 0x2a7619583469537 0x75a54fc0250215) (w 0x7140ea4aa1841e 0xf8c25f85a29547 0x24161d58904897f 0x23d22f9c5f30cb5)) (q (w 0xdfc4144aa5848a 0xb8c4b883649053 0x2a9e479800492e3 0xc3a472c55911c9) (w 0x5dc0954aa9809e 0x2ab619a85ee9557 0x2abe2b683910b05 0x2ac629180b10e05))) (q (q (w 0x105c20c83a71125 0x29c05485f89567 0x15bc10c8584956b 0x2ade0a8873a8adf) (w 0x1fda55cc2750eb1 0xc9c2134abb8776 0x2af60cd8050884f 0x125c2c182cd09d9)) (q (w 0x91c1228628859b 0x29261968a48957f 0x44a560c2eb0581 0x14342264ac38c3e) (w 0x2b1e25a8845158b 0x2b260bb817b0899 0x26c2565c3030569 0x145c3d340eb81d6)))) (q (q (q (w 0xf406849b1933a 0x12405480b6807b 0xce019812a959b 0x2b3e17682e509e1) (w 0x2232548ca9109b9 0xa341b44ad18b7a 0x215a569cab50bf2 0x3940284ad585d6)) (q (w 0x49e0bb812695af 0xd9256cc0db0175 0x5c408a4adb89ba 0x109a08ac129025a) (w 0x109e33986ab0bae 0xf7c05a8ab513d1 0x2b7619683470826 0x2a456fc0a70bd1))) (q (q (w 0x15a42d14ae185a2 0x36c46b4ae38b3a 0xb4405480a70bd2 0xcb41a383490d4a) (w 0x2b9e047852315cb 0x1d1c35785691089 0x2b8c1da86ab093e 0x6c09484490d6a)) (q (w 0x2a405385e9002e 0xd2416883650a46 0xe8c38a82390a8e 0x117a571c32d068e) (w 0x11cc3a384310a4a 0x4341da86ab0d5a 0x2b8400b801b0252 0xd94144852315c6))))))) (q (q (q (q (q (q (w 0xcb41a383490746 0x43441a86b2821b 0x1aca086cae7011e 0x2b9442080d9084e) (w 0x2b7c46b80d70826 0xe8c566810d07b2 0xcb41a3834905a2 0xba4026879e884f)) (q (w 0xb442138369016e 0xcb41a38349072e 0x17a2086c08f021a 0x5c3cf4427802e) (w 0x21061b480b705d2 0x104c571c0170175 0xcb41a4834715ba 0x148c1cb88408827))) (q (q (w 0xcb41a3834905a2 0x436086868295bb 0xd1c1a48ae10a45 0x31c0ed4ae1865a) (w 0x2b9604a8694818f 0x2b82573c17b0491 0x31c34a4ae1811e 0x235c1a383490036)) (q (w 0x4341968ae10126 0x2b3456f884095c3 0xd1c1a482d1072e 0x21060478ae1065a) (w 0x452086c10d0d29 0x1884176861b0896 0x4a409681710e76 0x76c28a81c502a2)))) (q (q (q (w 0xd8c096810d0fd6 0xe5c05b82d10036 0x24c02683470692 0xcb457088410002) (w 0xe5e16585e8821b 0x169c2d483951581 0x2b5a1cac5f5157e 0xda405b80b5005a)) (q (w 0x1a0a2d4c601156a 0x171c5214601821a 0x11e419282b28c37 0x2b0624f88749083) (w 0x2b5e11c85d704e5 0x29ea1cac5f90729 0x1e841364adf85d6 0xbac27647a18b32))) (q (q (w 0x8042d34ae185c6 0x10c45024ae98ae6 0x1922575c46f098e 0x10ea576c3bd0756) (w 0x2a8a577c49f0906 0xb442f44aa38432 0x1a7a578c3470692 0x1a8635186a113ee)) (q (w 0x2bce1078823110d 0x1ce257ac20f1045 0x1cf2579c49f15e6 0x149c445878d0412) (w 0x120c577843702ca 0x15d4433849f0a86 0x174c2ea86ba9117 0x1d363a6844c95ef))))) (q (q (q (q (w 0x1aea57cc5d70dd1 0x1b1257dc5bf0b7a 0x76a57ccafb15f2 0x2a02114c0f70452) (w 0x10c447e4a81898e 0x18ec30b48fd8aaa 0x2bf6296843695f7 0x106a57fc527086d)) (q (w 0x13545204b0181c6 0x12b40854b038aaa 0x436090810c960b 0x5e60bc81771109) (w 0x1cc2583c313058d 0x172c138826d0462 0x128c21c4b0984aa 0x10ea585c48501fe))) (q (q (w 0x2c3624280ff0946 0x1d12587c0990d45 0x1d1611c85bf11f2 0x23e656b8a010e61) (w 0x264a499c9330f85 0x2c463cb8ad784b2 0x1caa589c2590299 0x1cf42db4b15895a)) (q (w 0x10ea0e4c5310392 0x161c24a8511152e 0xbe0178a088e7b 0xda2504c2210b11) (w 0x2ad405c85f9005a 0x2a5e19680e9010e 0x18a258bc475139d 0x10ea58cc211043a)))) (q (q (q (w 0x222a58dc485093e 0x24c54b488b8b76 0xe8c35987150d4a 0x1f341ef89e90766) (w 0x16ec588871293d3 0x27a64f484128e27 0x2a5e3e683c10d65 0x1abc17282ed1161)) (q (w 0x16f438983eb0b2a 0xe441ec86ab077e 0xe8c54b85470aea 0x2c5a458c9e90f9a) (w 0x1a6a4f4c54b0206 0x22c434a4b11876a 0x1aac20980951163 0x2c7607886a48827))) (q (q (w 0x22b42d985550311 0x1a9412a85bd0e96 0x62658e861b0d66 0x77402d81930f15) (w 0x183c05e80c902ae 0x76c00d85ef0c0a 0x62410f80db0b3e 0xda405280a9014e)) (q (w 0xcb41a483eb05d2 0x103c1c883a307b2 0xf0445880990826 0x2f635a87cd077e) (w 0x105a0abc1f30d49 0x1a520c9c3b51562 0x2f40c9415782ae 0xe4621380ba8327)))))) (q (q (q (q (q (w 0x2ec20c80471595 0x15c24582b887d7 0x167e00d8af08827 0x165c28581810f2d) (w 0x151c252831f14d6 0x101420682c68c0b 0x45c03280448c1f 0x1a540788b0880cb)) (q (w 0x64c0ab86ab0d4a 0x12ac16341178c02 0x2c0c52386ac8c37 0xd2405d8797002e) (w 0x23c06d859907fe 0x151c2de83bf075a 0xc41d186b30aea 0x148c1e0832d06ca))) (q (q (w 0x64c05e87cd0d56 0x142208bc695022e 0x1aaa3a5c3250922 0x167c0ec41938326) (w 0x20dc08b47cd8692 0x2941ff81889163 0xcb41a383a31162 0x64c04a80bd0a46)) (q (w 0x25408b4189822e 0xc406d8390822f 0xd241a382d106ca 0x45c29180a7065a) (w 0x76a05ec0bd0312 0x2f435a41178b3e 0x2ad417182c0817b 0x24c20c889b14ba)))) (q (q (q (w 0xf8429183e10162 0x1fcc19680bd0f12 0x3c43554189865a 0x1244501874a8327) (w 0x23e435943918376 0x62441e81930d56 0x55c34a86a50c02 0x111c21741578c02)) (q (w 0x15ac2d182030a32 0x122c39881408313 0x932101c1031402 0x24c2fc41b18362) (w 0x36c571442f810e 0xb4416085a9088f 0xcb404787030692 0xf9c1f28157021a))) (q (q (w 0x12f42d24519817a 0x16a619689a68b3f 0x2b623a5c103139d 0xe542ff8223157a) (w 0xcb41b280310bda 0x23c38182d1088e 0x2f40ab85190a46 0x148c05385a9021a)) (q (w 0xe5641581578a32 0x3ea223c8bd04c1 0x16140ed81590036 0x12f427745198442) (w 0x6c06388048fe7 0x55c56e8ab5002e 0xf9416882c10686 0xcb43d280bd07ce))))) (q (q (q (q (w 0x2bb2063c39502ae 0xd14044809b0bde 0x146412447a58692 0x191430a862f0312) (w 0xd0c1d58aed0c4e 0x1e940bd856b1492 0xd94018885705d6 0x26c3c84189865a)) (q (w 0xd1c4b98ae90112 0xc40bd81890eea 0x7c4291836510ae 0x2f4086832d0ad6) (w 0x2bf20c4c0c702ae 0x266c242849f0a86 0x6c12f81da8757 0x29c2138af10176))) (q (q (w 0xc41688343065a 0x55c05e899d0fe2 0x31c291832d06ca 0x109e310880284bf) (w 0x2b0a28cc61d0c91 0xff4163461582ee 0x290c51d83f30c43 0x3c42eb81bb0922)) (q (w 0x1444550859a8c93 0xbac57085a3092a 0x255c30a8ac68f23 0xeb43c88a7b0582) (w 0x1a942eb86490d5e 0xe8c05e810d04be 0x1acc1ca82d10686 0xd9429180a90312)))) (q (q (q (w 0x2f6063832d02ae 0xfac07384130ce5 0xa2405e86ab071a 0xe5413a834306ca) (w 0x156c196835f0682 0x18040ab87f9018e 0x75c0aa80fa817b 0x124c1c58562818f)) (q (w 0x5561c5871e821b 0x25820abc3b31019 0x3fc3f7418988fa 0xe36265845a84bf) (w 0xe5624f84850871 0x5321f5c3a30e05 0xcb44034413895a 0x18062f78a7288fb))) (q (q (w 0x1d5222cc9ff08b1 0x1f1230ac54f0b72 0x2a5421e843904fa 0x150408687b90a4e) (w 0x13f2086c1030926 0x1504218874b055e 0x125c53f42af8926 0x19262e7815489fb)) (q (w 0x4323a5c9910d69 0x14ec3a9410d8c92 0xf6020803c8ea7 0x1572020c493104d) (w 0x1f0a3c8c54f0b86 0x155452047a5922e 0x9f421d47c589a6 0xfec16347ef8942))))))))) (q (q (q (q (q (q (q (q (w 0x40c54a43f187e2 0x5343eb838c8ff3 0xf1c1e782c6871b 0x111e12384469007) (w 0x1f6e11087db1275 0xae415e82ef0545 0x6e00d8762900f 0x126a3bcc4890ef1)) (q (w 0x2b6c20a45f38be6 0x396072881c9057 0x25fa44dc31f0a15 0x12243db48b18716) (w 0xbc30e8a728f6f 0x245e0aa86aa91f3 0x21123c7c28d0f1d 0x21ba2b8c3e50ae2))) (q (q (w 0xc8c163486f8916 0x28b432c85770632 0x45e08b87628647 0x12ac13e8afd0b29) (w 0x540ed46598a86 0xd245718af092c3 0x2d405380a9065a 0x19ac09b839492e7)) (q (w 0xf644578420872b 0xd941c58325065a 0x157429383950512 0x1aac48b848f0716) (w 0xe5629d832d0d5e 0x1ad4355854f0081 0x6c413640418a76 0x58a0d8c0f104e6)))) (q (q (q (w 0x2694127491782fe 0x1ba24d2c5b112ff 0xbf444649a78c72 0x24aa4e7c5750b5e) (w 0x39c3e749ff890e 0x28ee07387ec8f9f 0x18e42e889ff0d29 0x209e23d882693ff)) (q (w 0x10944a183c7058d 0x263a521c19310aa 0x174429d898f8716 0x19ca4ffc9ff0d56) (w 0x219c35789c11076 0x174434a81f50472 0x18e44ff83e10a4a 0x291e0c989429383))) (q (q (w 0x290c524c3f3058d 0xe2c521c855148e 0x27042e886ab0326 0x291e1cc82c69383) (w 0x1a52535c2290ca9 0x153c35a4a7f8472 0x2a860fa8694952b 0x27064e08a9513fd)) (q (w 0x9643cb8b150f85 0x270435247c3911a 0x9ac253824c9383 0xb7c52344a78b2e) (w 0x10dc582843c93ff 0x42421e4a958a86 0x28ac0b14ab18506 0x9bc09981a9162e))))) (q (q (q (q (w 0x282c32141338a86 0x6a619683471056 0x217c13e89e3058d 0x1d82415c4370aee) (w 0x150c4de476188ca 0x217c2658760937b 0x146c28f84588ec3 0x15a406b859904de)) (q (w 0x299c2d184190486 0x29ec17082eb05c6 0x6a41d183b1074a 0x1e2429182890062) (w 0x6a62d0832d07c2 0x1d6422cc2751049 0x243c296882a904b 0x20ae24f854310ce))) (q (q (w 0x217c4be87a70dc1 0x1bac24f882b0466 0x278e232868d08da 0x282e349846d0de5) (w 0x25fc44084d5129d 0x28ae26a845a929f 0x97c39887d70275 0x4ee2188a010206)) (q (w 0x1cc04b80311521 0xd1c3c48523082a 0x25e1da83e1065a 0x1cc6346846d0dd5) (w 0x1a2a500c82b0d1d 0x14b43c94a6794da 0x127c39c88670746 0x7440fe47938a86)))) (q (q (q (w 0x27043584a6d8242 0x29ee0278a229383 0x20aa548c4ab0e55 0xc94560482b8906) (w 0x2b060548a6a957b 0x1aba561c1c715e1 0x2b7c2d14acb9056 0x14443c48277074a)) (q (w 0x1d643e68af1068e 0x20ac3714277865a 0x2f42368aca874b 0x1a743b0869e95b3) (w 0x278c3b086ae95b7 0x2f44408233065a 0x8cc11c888115b6 0x484236846b15b2))) (q (q (w 0x3c2f44761817a 0x2a5416880a9014e 0x1d6413a83470a46 0x1a0439880950862) (w 0x17a605e8465065a 0x119434a81a90df5 0x138c05e8467017a 0x4ce12681328353)) (q (w 0xd1c1d181930f42 0x1bec218854304be 0x6a405e8465065a 0x119c27185e915ca) (w 0x4ec37d41a9817a 0x4ee34181f308ca 0x2b2c05e84e30352 0x273c4ff41a98ec2)))))) (q (q (q (q (q (w 0x25fc386872b0b62 0x1bec2ba85550a86 0x2f456584e30d6a 0x1da20d4c1a90bd3) (w 0x3c4137824d064a 0x119450083a50376 0x6a41f08761017a 0x97c09943a58d5e)) (q (w 0x64c35584310362 0xcb434184650df6 0x138c0d483e10ec2 0x27042f483a5017a) (w 0x6a642f8a668267 0x1a343ac843108b1 0x1e9c0d4868f08ce 0x119419686810a86))) (q (q (w 0x22bc1d541a9817a 0x23c196875904ea 0x9d44118b168363 0x1a5405e86fb0eb2) (w 0x83c0d481b10a86 0x1d8411c808f0466 0x1aaa099c9c10266 0x14442d1844504ee)) (q (w 0xd9405480a70f9a 0x6a605e832d0a46 0x1a540d483e10d55 0x4cc2eb89c115ca) (w 0x2f423688da8353 0x2f42c081a90276 0x4ee09985d51382 0x4ec09985bf0d69)))) (q (q (q (w 0x4ee1d18af28267 0x1a920d4c16f14d5 0x1f5c51541338266 0x1e720d8c555029a) (w 0x1324163427784fa 0x11162648996874b 0x14020bec17d0a05 0x6140be445989a2)) (q (w 0x148e1f5896682fb 0x219c38c81650871 0x127c2a185250a4e 0x148a2f4c4810b9a) (w 0x57421c4523811e 0x148c358415d8e32 0x1d8612b8b128a47 0x209a3cec46f12c9))) (q (q (w 0xff421047a18aa2 0x7ec3a947a78626 0x4cc12d86f3090e 0xb840b7873a8f9b) (w 0x15e425682c7029a 0x8442cc859b0aee 0x99c108c20f043a 0x208e41f85988faf)) (q (w 0x121c32c87d70265 0x1eb41d183b10a76 0x1f5e09980e914d2 0x166c0b785790825) (w 0x99c1078b190b32 0x1c0c1d183b10c8a 0x4cc0748a690342 0x6843eb853b07be))))) (q (q (q (q (w 0x1ba2209c7cd0266 0x7ec2438a290ea6 0x148c209813304b6 0x173c2dc89a68827) (w 0x104e341808f0826 0x45a3e6c46910f1 0x2a405386590422 0x2d453483a30762)) (q (w 0xf8419680e90f5a 0x84629d84870266 0x4ca1d8c3050c11 0x10c43704659843e) (w 0x1f5e0fd8a288f5b 0x19660d08659105d 0x209e29181330d5e 0x84441387d70d15))) (q (q (w 0x254209813304b6 0x209e4c881328423 0x1b8c34586590265 0x104c10885cf104e) (w 0x291c2cc42118a46 0x83c4bb89cf114a 0x14ec54682670486 0x684074854f0aea)) (q (w 0x1a0435185230d3e 0x1a6a209c1330422 0x153c29d8413131e 0x2e2209c2110d46) (w 0x96c3eb45238092 0x104c413869b0266 0x2c4420b44138422 0x1a8c2e7869b07c2)))) (q (q (q (w 0x1a6c09980e90b72 0x84610884130b9e 0x2c62209c21f105d 0x12dc54c4659832a) (w 0x3de07b81d4896f 0x21220eac53b1149 0x120c3f747d786fe 0x20be2de88f68fdf)) (q (w 0x263a3a2c1f30e89 0x176445848498a7a 0x22be2a58ab0914b 0x1112458c5d31579) (w 0x102c488444588f2 0x21e6233887888f3 0x722101c1f30405 0xb944b841c98a56))) (q (q (w 0x194e43f865291ef 0x29d2086c1f70219 0x173c3d04911845a 0x2c0c50747a18a76) (w 0x183c4994965911a 0x153c24689010c0a 0x752480c5b90aea 0x6843e1860f107e)) (q (w 0x14ec07489010d5e 0x7562dc854f0266 0x7543e1c8490d55 0x1ad434185b90a9e) (w 0x264435541d58422 0x219a3d0c1330f42 0x165a0f0c49f03c2 0x68425a883f105a))))))) (q (q (q (q (q (q (w 0x149c0f086af08d2 0x121c4248a290a4a 0x173c099853b01b6 0x1e8435688270d56) (w 0x75634181d50422 0x1a540f0c6390d55 0x173c20780408423 0xaf2020c1d50422)) (q (w 0xc9c07782bb0ece 0x99c0d2867300ae 0x173c1ca80db043e 0x1a5441386ab1042) (w 0x1a6a108c1330926 0x8440ea43959322 0x185435a40418082 0x209c35542118926))) (q (q (w 0x1040fb86490422 0x200c4fb404183aa 0x280c28041d5905e 0x117417a84de8423) (w 0x46c02280650576 0x2bf42ce4045853a 0x13ba032c3a304ea 0x10435842f582b6)) (q (w 0x11c15b4041811e 0xe642d946158172 0x181428183d302fe 0x133c4cd849f0906) (w 0x16ec2ba88670f2e 0x11c426984528a07 0x153c38d46058862 0x1941a346398a76)))) (q (q (q (w 0x2f4232832d0eb2 0x11ac37040658082 0x1d9e4c886498d16 0x1e86233846b0d1d) (w 0x209e349846b0ddd 0x10dc13a8b0f0eb1 0x10c402080bd08ca 0xb1a3acc543093e)) (q (w 0x14942bb882f888a 0x1e5c2678500907f 0x16ec2818867064a 0x2092480c49f0aea) (w 0x2f42328099043e 0xb2c1ed879e904b 0x106c3fa801905ca 0xed40718345068e))) (q (q (w 0x11b43574933865a 0xc4c4e849678d06 0x574336875892e3 0x150c02080bd08ca) (w 0x1d642dd8431093e 0x140e28186e882bb 0x57428183b50689 0xd04218843704ea)) (q (w 0x10405e8465065a 0xe5a0aec49f0a86 0xd9420a80730062 0x9d444583d906ce) (w 0xe8c1a383450032 0x574324882713ee 0x6602080bd065a 0x643558443012d))))) (q (q (q (q (w 0x4cc00c80bd0ece 0x133416340198082 0x27dc28083c7079e 0x127c2328827064a) (w 0xf1c1d240738ba6 0xc9441f85011292 0x1cc218843704fa 0x150c02080bd08ca)) (q (w 0x1ce00c85d3093e 0x10c43ce81650e31 0x35c10580d2812f 0x99c0a682fd0486) (w 0x60427082ff04c2 0x22c4280818d02be 0x150c2328097064a 0x83c2d085d3093e))) (q (q (w 0xc944e488b0812f 0x1cc3c980970f2e 0xcb424f80190ba6 0x10405e813308ca) (w 0x6602080bd12ce 0x142a039c08f12e5 0x25e133818d0f92 0x1cac1d1820f01c6)) (q (w 0x1a8c350869b0b76 0x1194099858103c2 0x127c2a18041017a 0x83c08b415d89c6) (w 0x2b7403280a9014e 0x127c2a1832d012a 0x4cc1ca815c80cb 0x37c039411780ca)))) (q (q (q (w 0x19445881bd0ce2 0x19600c8133022e 0x40c58d82750b51 0x532032c01900ca) (w 0x1ce2a387971142 0x37e296851f0b31 0x150c21888250d29 0x2f437d80410266)) (q (w 0x27a208bc0650082 0x1bec00c81171572 0x23c0328041017a 0x19655f82648033) (w 0x2d208bc0a70169 0xe4c1b241338152 0x576320864509ba 0x5741c980a906cd))) (q (q (w 0x25b20dec3050c8a 0x17c454a858d004a 0x1a9c13f87810f7a 0x11c42a884310032) (w 0x252a0f0c0190c16 0x1e041c28a95004a 0x82e218847304fe 0xb1a0f0c1e10d61)) (q (w 0x1c32130c3c907a2 0x941aa42ff929e 0xa1e14387c1068b 0x58e13781ad02c5) (w 0x87c133812503b5 0xe4e34a80bb024b 0x15142ba866506b9 0xe4e1c9868286bb)))))) (q (q (q (q (q (w 0x1e2419985f91125 0xf8420c830514aa 0x83c0d48880872b 0x2b3433988610353) (w 0x1a0c34a81fd1476 0x7842ad83930d4a 0x28d420c439381ba 0xe9657385a2872f)) (q (w 0x49634a81250d05 0x236c2df83950d69 0x13405381250d4a 0x1a0c56680bb016a) (w 0x3741c984430b02 0x13760c788fe8727 0x140e2e985bb0dd1 0x992105c20b0d75))) (q (q (w 0x147e55f82630cb2 0x49605d81250d49 0x4522d4c0db0d6d 0x642d4411581f2) (w 0x16a406d820a8b53 0x1e02092c1250726 0x3d4105c43108e6 0x9b448b82728b53)) (q (w 0xf342eb81a90326 0x7f43558acd0a8a 0x49434186950d4e 0xe4c0f0855b0032) (w 0x5fe0bf814c824b 0x6260fc85d10311 0x1f020d4c19d157d 0x5320f0c431020a)))) (q (q (q (w 0x88c31441fd82ca 0x6a413343938426 0xf4430741a984c6 0x227c2aa82ff115a) (w 0xffc4b2460b8d6a 0x19062ba85550b7a 0x147c0d481431631 0x3443480448287)) (q (w 0xe1446385290676 0x19040f08431014a 0x1a9450b8545079a 0x11623a80190d4e) (w 0xf3402285d30645 0x572022c0190d4e 0xc8e1f08143060a 0x297419187230d5d))) (q (q (w 0x110c51983e10832 0x2a400c86a70a8a 0xe82191c0e9016a 0xb1c19d80bf0792) (w 0x9dc4cc800d0c1e 0x97c0f081b110de 0x6435385450862 0x1aac19186b50aea)) (q (w 0x1a5423a86a5008a 0xe145214045824a 0x103c0c985d7081e 0x6c600c86a7017f) (w 0xc8e0d880dd0d55 0x14443f886330749 0x76c0ec815d15d2 0x105c52e8015060a))))) (q (q (q (q (w 0x5761f083950832 0x22821cac5450c15 0x1da4265814d1102 0x1abc46d81bb0a12) (w 0x105c18183a302ba 0xf8419180bb0832 0x261405380a9072a 0x11412d81b10d56)) (q (w 0x1a54353854508ea 0x49422180190b02 0x4960e281d6808b 0x231c1aa833b0141) (w 0x57613f8385079a 0x99a0d8c255139d 0x87610e81db029e 0x50a191c285058d))) (q (q (w 0x23402241bd837a 0x3a452e81bc808b 0xf8420b841907c2 0x2a429141bd81d2) (w 0xbac1998310872b 0xdac3e783670e4e 0x11434a42eb87c2 0x6841118064874b)) (q (w 0x91447640658352 0x20b2265c26704c6 0xccc1b3451f82f6 0x19ba305c3e50a47) (w 0xb1a319c1a1034a 0x23ea16ac2d505e6 0x27bc3b746418c56 0x151424f827f0906)))) (q (q (q (w 0xf2419c83528cb3 0x1cfc2d946658a8a 0xb1c13084050e1a 0x9544d189310a8a) (w 0x1664061823e8cdb 0x14a41e483a106ba 0x15144d185b1058e 0xd762ba89310c1e)) (q (w 0x1a9234dc3c9058d 0x23456046a18cda 0x19fc18d85068e33 0x23438c80b48637) (w 0x227c484867e8e33 0x1c62391c08d1476 0x83c440816f01ba 0x6ec0f9826a8e4f))) (q (q (w 0x1d6633686ae8e7f 0x3f60f980fd03d1 0x20aa1a8c351087d 0x3f23b3c6a30472) (w 0x1cfc253824d0a62 0x3f611c81bb03e6 0x268a253c7590ecd 0x95e48982c704ae)) (q (w 0x29ba39fc1f30ff1 0x1eda127c23b049e 0x964507476783f2 0x12343de47698aea) (w 0x1e7629688668f27 0x266c1d585770645 0x1ede1c4871e8757 0x1ef60468acd14d5)))))))) (q (q (q (q (q (q (q (w 0x15141ad808115e5 0x10fc54f835a8f9f 0x6ec4f588808fe3 0x209625989a08ff3) (w 0x1ef239fc2390e7d 0x220434f87bd82de 0x15dc2cc8747041e 0x20fe34783cd0a8a)) (q (w 0x8e4296852f0fe1 0x12ac4bd85950476 0x151441f82c70646 0x1ef4351483f879a) (w 0x16643a3820f1102 0x3123a3c3cd0a8a 0x1a406a80d300fa 0x220407883fd049a))) (q (q (w 0x316162823b0466 0x3142cc852f118d 0x7a2062c3cd0a8a 0x7cc3a481030a62) (w 0xc4c21047bd8472 0x282437c38510c3 0xc7421048a180ee 0xfec30d431d870a)) (q (w 0x275c4fd48ad93fa 0xf342a283230c36 0x1f161fd87c491b7 0xc02039c23d00e5) (w 0x1c9c391406780ce 0x138c253423d8d8a 0x1c8e1dc841a894f 0x17e2393c08b1569)))) (q (q (q (w 0x4cc16083110096 0x226404680bb022e 0x4ce1f0841914ba 0x1c4e498860f0e25) (w 0xf243078ad704ad 0x95e49885750e26 0xe4a307c7271475 0x67c07582671592)) (q (w 0x3ae07186450622 0xc4439d82230335 0x297444c8a350337 0x1c4e1f088df0832) (w 0x1c9e342866d0d25 0x8ec11c827f0fe1 0x266c39c852d0a5e 0x1fda3f8c49f0a8a))) (q (q (w 0xf843f888df8746 0x8f2393c6850e4e 0x19b4351423d8d42 0x1b1211ec23d0d2e) (w 0x8f40e88257094e 0x14bc13f87ce847b 0xc0c4f242579336 0x12cc06e8419094f)) (q (w 0x127c4cd85690b46 0x723e7c23d07c2 0x1f3a0b5c06f02d6 0x1c9c11e83e111be) (w 0xc0c0c68506847b 0x12cc074841904ce 0xd6a393c3e10b46 0x7962a2888703ca))))) (q (q (q (q (w 0x99c0c6819f0635 0x38c0f2832309a2 0x16042b386a300e6 0x14bc4fb849f09c6) (w 0x1ce4107899b0aee 0x15a410782570e4e 0x127c00c899b0e72 0x634181887480e7)) (q (w 0x38c10782670836 0x79603983a3093e 0x87c133818f0e31 0x794395869301c6) (w 0xe8c519849f0a8a 0x90c4e941e580e6 0x13341338263031a 0x83c24f86a3058e))) (q (q (w 0xc6e268879684af 0x99c0c687c90a0d 0x127c12b82c70636 0x83c1e883c90746) (w 0x106a12bc07303ca 0x41c0a684d1094e 0x14c416386a306a2 0x219c487872b0a5a)) (q (w 0x127c2a280e304ae 0x1cc1e883c90746 0x1cc1d18a3303ca 0x2682039c6ab047a) (w 0x720f2c25309b2 0xc0c337888f00c6 0x105c20a80d701c2 0x8ec44081e51032)))) (q (q (q (w 0xd7c34282610466 0x22ca00ec3d10746 0x28ec339406381ae 0x58e076816281c3) (w 0x151450c40e181c2 0x13a4529864483cb 0x13ba0d4c2670352 0x8ce304873b02f6)) (q (w 0x297403288990c89 0x8f603986ae80cb 0x95e440816f0e31 0xc6e34a820f0d4a) (w 0x1a0c18d82390d49 0x25bc137431b81ba 0x19bc2d980ed0966 0x106c20b830d07b2))) (q (q (w 0x63441284ee86a3 0x1a343d0835100c6 0xe8c13089cf0aaa 0x25fc395870d092a) (w 0x151434786850d26 0x1cc3ac86be80c7 0x9bc076867286a3 0x16cc25984ef031a)) (q (w 0x106c1ec830d04aa 0xe8c3958495082e 0x11b42a285750b32 0x1cc18d806306a2) (w 0x19fa137c0dd0d4a 0x58c379887312a6 0x166c24a84ad049a 0x113c08885ee82c7)))))) (q (q (q (q (q (w 0x1bbc0078513066a 0xa5414b800d06d2 0x13bc25983010512 0x1f42bc8597092a) (w 0x34c0c6888f014a 0x3b412688c501aa 0x10fa007c67f00c2 0x165c037852d02ce)) (q (w 0x18400784ad036a 0x29cc33f827f01da 0xc0c184830d07b2 0xf4420d8417058e) (w 0x15140b183a30792 0x1b1403186f31416 0x1cc18d826f01ba 0x12ac0858886801f))) (q (q (w 0x17c076816b11b2 0x19bc13f8061835a 0xf8420c87c70606 0x8e400e823b1102) (w 0x7634780dd0d0a 0x922031c20f04ad 0x1be4ab8845040e 0xe8c18180610ce1)) (q (w 0x9fc20b84190f8e 0xf84031869f1102 0x7611c823b003a 0x72030c56911d1) (w 0x1a94039800f01ba 0x79404080e0803b 0x14bc2b485a70486 0x1a0c20b83a30b32)))) (q (q (q (w 0x7400783e10a8a 0x11cc4cb406381ba 0x168c16386bd0966 0x14942b48577108a) (w 0x166c2cc80df0956 0x151406e84170746 0x7403186bf07c2 0x1912007c073001e)) (q (w 0x106452e8899146a 0x99c1318197157e 0x1ea4341401d87c2 0x3a411e820f001e) (w 0xc241194063801e 0x105c20d83df07b6 0x514318407d8746 0x13bc0bd824a81a7))) (q (q (w 0x88c03e859b092a 0x9943d482010b02 0x3c34180e30342 0x98203ec23d00c6) (w 0x1cc42cc84311332 0x119450587a10aea 0x18c039854500fa 0x1064182806480c7)) (q (w 0x18c34180e907c2 0x3e355800f047a 0x186422806110f1 0x1c4c12388bf1519) (w 0x16ec349881900c7 0x196071835f09c6 0x83c1c9851f0b39 0x1ce0718267151a))))) (q (q (q (q (w 0x22c05d80110191 0x191418487328023 0x38c1338073041e 0x32c008805a80fb) (w 0xc24391408b840a 0xbac30783108197 0x297420c8a350582 0x23841f080dd1132)) (q (w 0x37e0268ab481ab 0x2012070c04d1129 0x1242fc4145809a 0x2ad405a80b90106) (w 0x32c0b1c2c101c2 0x59e2c088e101ba 0x88c26e88991205 0x38c1f0801d072e))) (q (q (w 0x914123819a803b 0x1064188819f04ca 0x5ae07483e11132 0x29720c6c3e1072d) (w 0x1f20cdc3e101c6 0x1ba0cfc3a30752 0x1be563895702ee 0x6b62d1817b0985)) (q (w 0x3541d4830502c5 0x3562c084170832 0x20c0248ad314a9 0x2ad41b480b50172) (w 0x6d6160816381c2 0xf841ef83db02cd 0x1a0c207800f01aa 0xf8406588e081ab)))) (q (q (q (w 0x3c2c080d514ba 0xc5c16340d5881e 0x11cc21b41678642 0x35606e80d483cb) (w 0x105a103c10f0989 0x3aa11cc3db0752 0x10b421886ef05ce 0x120c0328437003a)) (q (w 0x9fc35785bb093e 0x3c2a2841914ba 0x7606a8239081e 0xf7c0da8aad14e5) (w 0x199c10340eb81c2 0xd842fc844b089e 0xd8c30a41b5866a 0x81c227423b8512))) (q (q (w 0x58c333823b0896 0xee420d8303036a 0x10c43778a0701d6 0x10dc07a80e1085a) (w 0x127c2418aef00ca 0xf7c1f082390b76 0x35400e827f0d5e 0x762a2840f001e)) (q (w 0x2e41b5802d11b9 0x8140088ab5142e 0x6741c9873b0f76 0x224c3228073032a) (w 0x105c1d180cb0472 0x1eea039c419060a 0x6741c9873b0116 0x188c3018645032a))))))) (q (q (q (q (q (q (w 0x84c119408b8196 0x6843d482650446 0x15d403983df0d06 0x7427180cb0bca) (w 0x156c2a285810472 0x35412d840f001e 0x35200ec0d501d2 0x196207800f00ca)) (q (w 0x209c0cd818d02d5 0x119413f84370862 0x3542a2806501d2 0x3c2dd84e3003a) (w 0x2892032c49f081e 0xb1a039c53903be 0x163403980eb8672 0xe9413b84371332))) (q (q (w 0x15d421885550416 0x1e842f2873104fe 0x3c2ad854500ca 0x119406a825b081e) (w 0x1754336401d803a 0x105c1d4889280cb 0x17544e340738832 0x16ec3b4835c81ab)) (q (w 0x83c04b41638a8a 0x27dc2dd88670746 0x1a8204bc49f0aea 0x121404b416b8b76) (w 0x22020cdc01d012f 0x1c3407680571086 0x24404285f881db 0xb8c1d488dc836b)))) (q (q (q (w 0x106420b8a5d06d6 0x29cc185872283bf 0x17b42ff805103be 0x4e00980830bde) (w 0x80a028c5d501f9 0x9fc15b40fd80ae 0x1940b141df8916 0x3b433941638d5e)) (q (w 0x2442fe40ed8d4a 0xd9c05a80b9066a 0x3b2101c36b051a 0xc0c1d18163061a) (w 0x742a28419082e 0xccc04888dc81db 0x58e52e8367016a 0x3b435a83970265))) (q (q (w 0x18bc5298626840f 0x1ad4109c06f096a 0x106452e8207060a 0xe94356869501da) (w 0xc1c016816281db 0x106410180b906d6 0xc44025878e82c7 0xa2c04682390176)) (q (w 0x1c241b2404b814e 0x29740b1804b0407 0x7409080ed0832 0x77c14482028097) (w 0xc0c00e867300ae 0x12c20c854509e6 0x4a025c57501da 0x2e405a836b005a))))) (q (q (q (q (w 0xccc28c802e8027 0x77c14483650a26 0xc1433880570026 0x12c4fb869f09e6) (w 0x7409085450aea 0xe8c20c830314ba 0x4ca025c0ed082e 0x58e35a80b9831a)) (q (w 0x1eec0eb86350e69 0x23403984e9032a 0x80e20c878b043e 0x974030420782c6) (w 0x138c0d489570bca 0x81c351818d00c6 0x103c2ad85450096 0xe8c52e841904b6))) (q (q (w 0x1baa025c0ed082e 0x105c1d189f70406 0xe94025869d01da 0x6340de81328407) (w 0x12c34e82030dde 0xba025c3a501da 0xd8c55a80150c96 0x187404680b50176)) (q (w 0xf6c1ef8a730582 0x1abc076c0cb005f 0x1ad400e812102d6 0x4ce02583e10d2a) (w 0x7409083b9005d 0x540d3402f8096 0x5cc0e380a900d6 0x75c05a80bb043a)))) (q (q (q (w 0x87c04687bb03b6 0x484017841b0f16 0x3b2017c133003a 0xbc025801d0242) (w 0xf7c0658a4e805f 0xbc34a404b87b6 0x1aba017c3a50d5a 0xbc04b86a50e8a)) (q (w 0x1c52035c6af003a 0x1142076c02f123a 0x6540ef81130512 0x1cc0cf861f09d2) (w 0xc1418184170242 0x13cc33980570832 0x2a403585750a8a 0x48407686a50026))) (q (q (w 0x1443574013803a 0xbc00e85450d4a 0x1f1c07e867280d7 0x1ac017801d0d4a) (w 0x1ac03186b480d7 0x15a403e40638026 0x21144ab8a5304ba 0x18c0c684b50352)) (q (w 0x105c52e83a30d6a 0x1514009806b0832 0x227c39f888c8027 0xf6435a86a50b7e) (w 0xbc1f0809700c7 0x4c421c406b803a 0x149c295858f03da 0x16dc2d9818b0102)))))) (q (q (q (q (q (w 0x4402d84b30192 0x104410286030096 0x32c045873b0c46 0x6ac12c805f033a) (w 0x1e5c3dd826702de 0xf7c1ec8581041e 0x1514279867307b6 0x1abc08183e100c6)) (q (w 0xbc2ba801300d6 0x122c3c04011803a 0xd8c06588f88097 0x10b40f78081016a) (w 0x40c008804b0a6a 0x4842a2806b0d5e 0x1ad400e802f0026 0x82a008c01307c2))) (q (q (w 0x7435680138206 0x4606e8011005e 0x1bea017c17d0ed5 0x16e1d2801100ca) (w 0x1fe418f869b0755 0x1604385882b01aa 0x2e42ea846708ca 0x44233801d0d6a)) (q (w 0x16c1d280110df6 0x66c35283a50d5a 0x16c271816280b7 0x1ab423386af0d2a) (w 0x2bba02dc011074a 0x9fc58d405f84fe 0x18e02d801d0206 0x16c03180130df5)))) (q (q (q (w 0x4606e8011003a 0x151452d8a310b39 0x119c35e40138a5a 0x2a4531401d8d7e) (w 0x2d410e81db038e 0x16e10f808d03ae 0x16c031c9610175 0x4a02dc21f011a)) (q (w 0x45c2fa401381ea 0x91447680659156 0x1ae06d826304ce 0x17e50380f500bd) (w 0xe4a03ec5f50725 0x38426e806b00ca 0x2bdc281805f01b6 0x1b84007868b0c92))) (q (q (w 0x120c108400f8022 0xe14192849f04fe 0x3e1af800f0ba6 0x34a02fc0c5107d) (w 0x1bc08785730332 0x186563884500c2 0x9fc33287a711b5 0xe141e686850bae)) (q (w 0x212a032c0110d16 0x1a02037c5bd0ed2 0x216421f859d15ea 0x22e04085330a5e) (w 0xb1c31980ef12e1 0x22c24a84ab10f2 0x25ac332806f0d26 0xe14032827f118e))))) (q (q (q (q (w 0x1514345868f079a 0x4b2032c00f0022 0x189c0ac86511552 0x13c416788f70c12) (w 0x1be25a8a5310f2 0x104a045c0110d55 0xec15940978342 0xf6403040b9857a)) (q (w 0x12d427683030842 0x17e02f86be80c3 0x22b4062c86f058d 0x12ac1c2827f0cca) (w 0x231c29785450b2a 0x1d1c36240c9879a 0x125402f80c900c2 0xe143d085450b2a))) (q (q (w 0x17e1e688c70a5e 0xd94164828b0425 0x108c4b883d9058e 0x68c33a832701de) (w 0x175c57c86bf00de 0x1e84008858100be 0xcac1c2827f0cca 0xb1a02fc3cd118e)) (q (w 0x15142ca84ab0f4e 0x14bc1c2827f0cca 0x18604583cd118e 0x1374053807d00d5) (w 0x1bcc06d8a1701c2 0xff4033406b959a 0xb1c033c4b3052e 0x1254255800d09de)))) (q (q (q (w 0x104c3518859013e 0x1ac0d0806f141a 0x20402f80610b7a 0x231c4b586650676) (w 0x22c1e6838504fe 0x442c087a100ca 0x2fc370405f801e 0x1baa030c01100be)) (q (w 0x18435e868d012e 0x19a032c05f001e 0x3427782c7141a 0x216404f84950956) (w 0x1af40d080650d3a 0x25ac332833b00c2 0xf341c2827f118e 0x1b84398868d0dd6))) (q (q (w 0x3e008800f00be 0x27d2008c0d90cf5 0xa341b5405f81b6 0xcd452240618152) (w 0x16e06d805a80cb 0x12a033c5d70f79 0x414025c8c70a66 0x7441e6806b82ba)) (q (w 0x40c025406f8116 0x1aa03ec6970097 0x1514037807d00ce 0x19e007808b079a) (w 0x19a035c1370579 0x19e007812100b6 0x22c1e6804b0d29 0xaf2007c00f00ce)))))))))) (q (q (q (w 0xe94007404b941a 0x283414e82b280cf 0x25ac332809d001a 0x42404583cd070a) (w 0x82c13f847300ce 0xdfc1b7400f801e 0x11fc22f406787ee 0xe043c8406f8532)) (q (w 0x22e264888280fb 0xd1a04bc52106dd 0x1384530409f8f0e 0x29e0a382c3063e) (w 0x227205fc23110bd 0x22bc00640c98b7a 0x231a069c9c30556 0x34c11f40d5878e))) (w 0x146c293859914b2 0x30406189ed06e2 0x3c42bb875f019a 0x34e1e38421084a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,387322213545590788),(4,1040455223477985427),(5,12080816263),(7,139102516093015),(8,123154966773793),(9,626468994877572400713565511733),(12,16979255381),(13,3136216737647807332357),(14,8855473088856117289024),(17,1044953874766020741),(19,108312298430598),(23,5192893616968946697632215144407176),(25,3837242549296160636935),(28,136904701567144),(30,999908529421893767),(32,139096274690133),(34,1139537711398051893),(37,8560302679978654859400),(40,9335151512110216159401),(45,47833118318632),(47,4362584117),(48,56631157776391),(49,270245116848013317),(50,6308945939),(51,9408947486809692717254),(53,70125667467944821708365989),(55,9076838540038265708710),(57,1837530776884461600),(62,9408961008055076266199),(69,9076883579334148350150),(75,9076901588234093125830),(79,414377898989232148),(83,76775681921134051743604901),(92,1044953874766004359),(94,66527433515093),(95,1085473625753428145),(98,77379554490089514666205388),(99,88253540411941717050294276),(100,631425893449107672498691563726),(101,62128917159968),(105,77380587521269540861968599),(106,1139534415481446610),(111,1842020079101992969),(112,2751725573),(114,62126769537041),(117,117112150016204),(123,270245118056177705),(128,7859141737249454235781),(134,136904298635433),(138,727940178934488086356751859717),(146,32989308690452),(147,3837206520499544596516),(157,77380587593312832791683092),(161,14905541230836763238432),(162,29139809861637),(165,138551351550127),(170,1153058408905506985),(171,4686035998007800537120),(179,14631444625),(188,69827377356839),(191,105015844151468),(196,9335174031760170688681),(198,572010484829118496),(201,12953329760),(214,906210496653181138927253831743),(216,9445881522749001294017),(218,224853684822022),(223,1148550409084174481),(225,98410317652004),(228,77077913330979720920457388),(230,76473634987712128386293907),(231,102266997989525),(234,1148557009711145185),(238,18135842856281024290144260),(240,1044962121438535813),(242,1099008066954477764),(243,846777897163456660),(248,69827377741886),(254,103916332499109),(261,15503892644),(266,572025876515348512),(269,8389361723),(270,292763115857379348),(274,563017031214440493),(276,29140078370836),(283,77380144655275690485457056),(294,12953575596),(295,9408979023553701093565),(296,977386680309416000),(303,1139538264241578153),(304,139103053717710),(315,1139544861714432205),(317,9187550532977523703905),(323,8560307184677793996933),(336,8560329705974398263431),(343,77682782190776389461254313),(352,224306412503116),(358,4612235519711716900941),(362,131406270963909),(364,8744801644812892143752),(378,4169459613796068098093),(383,9408979022453518598337),(398,9445746397716005167309),(401,119861063303365),(418,8117540287062857785477),(426,990910679573102740),(440,999917878962077846),(443,123709488226454),(451,9445854497302006997205),(454,609139345669368582630597296297),(456,42540184495352216104079571086353113257),(458,47831507533831),(466,139103724535895),(472,307043285919005528165165137964),(501,121501874036756),(502,4649007398023202455628),(504,140202833862860),(513,14967038156),(516,118761685901447),(531,288265014660677676),(535,224855832305670),(537,9445872513348709916853),(541,129757942939812),(544,1153061708313116883),(546,1108018014988288207),(547,572024227247915055),(553,9408961004756541432034),(554,999887088206897294),(555,563017031214342189),(556,77380144848956864553672879),(558,1071984270166769830),(560,140204444623032),(571,1148554810352263394),(572,1148557009375387829),(574,6510272597),(599,9003056067342383816868),(603,34156250045217882449068076),(607,572024229798355023),(613,14905541204448148529184),(622,571992889958408224),(638,37783101318059662709833774),(657,51683154124822),(688,1148557009912266936),(690,1153058409375531192),(695,68726724976693),(696,572019281995980887),(719,572024230469156911),(724,15503892517),(729,1153061708313116862),(730,1153058409375523029),(756,9335174033410109112488),(757,213856219611140),(759,218254266122244),(760,1121526065158439108),(761,4132561606655657492524),(762,222652312633348),(763,3318039),(764,224851335888900),(765,81919790981188),(768,29319956398883712532529156),(770,140204444541135),(771,3186967),(772,4575283472122610548780),(773,69825095983126),(774,3350807),(777,3219749),(780,3350821),(781,139104127500494),(782,3252519),(784,123710025187532),(786,217707194990636),(787,216060075294796),(788,222105241501740),(789,224854020571180),(790,9445818456959444811989),(795,9445872477612233072813),(796,1148557009912398040),(797,3318085),(799,3252551),(800,33854018585804027250196524),(803,27381252195),(806,14765711573),(807,3542180230654153293840),(809,37782068160772245918105604),(810,18135842856281025699545094),(811,132506252386440),(812,1139543211373142164),(814,200665972908036),(816,33854018585810625662386222),(818,1139531116745236676),(820,9002839869818506739859),(821,8892344072204706979976),(844,139104663273524),(845,1139532216055480524),(893,131956831363177),(894,46732801212438),(895,68725181653069),(896,9408812373322977894598),(897,50583374045204),(898,9408839395470833500310),(899,972894631594729605),(903,1157565308677881920),(904,192970331111500),(906,1148557007965921461),(907,1139547611097399511),(909,77078356174465470442569944),(910,4464621033075656753200),(911,1153058408301527209),(912,1153040264211660840),(914,9076843046387410722982),(916,9003024536647971258573),(918,122060287959175),(919,1153058409979486392),(921,42041906573270440252408935167459459104),(923,136905774579798),(925,3320765255823988736044),(926,70124929224335269256724533),(928,9187491976833968570549),(929,117110136283270),(932,9445872513898734166197),(933,1143967637505220673),(934,2231322579063310783879495375011844),(935,9187577559523157352663),(936,1108004270019068039),(937,1148557009912398008),(938,9445854497302006636713),(939,72846340790327503502999688),(941,69825498669118),(942,9335137999664684212432),(943,1139534415481462938),(944,17114325164),(945,382843355748802580),(946,9408961008054002262200),(947,1153058410314866857),(949,8892199939422498898056),(950,69827377766453),(951,118761551708308),(952,73753035303646265017843804),(953,70125667413847194112098324),(954,69827377725500),(955,9003056067342652514500),(956,1121531561642492073),(957,572025878327337013),(958,130300651741276),(959,508960088569380881),(960,127558517170340),(961,81917643235364),(962,68725651243059),(964,572010484829143110),(965,35737685065760),(966,9445881522749001547998),(968,9408961008055076266200),(969,9445854497302812434645),(970,76171329727821077353693380),(971,139100905971886),(972,1067421839351357493),(973,108308070047826),(974,1153060609002856636),(975,405366852517666820),(977,69827377856604),(978,9445881518900375175340),(980,508942496047636512),(981,97311141625888),(982,124809602973792),(983,963839046244278325),(984,1153058410315186392),(985,414377898519330836),(986,563000536660975669),(987,1153058408100200617),(988,136905372737720),(991,1153058410315186389),(992,1044959372659425413),(993,140754200477792),(994,1148557008704381135),(997,73753035303646265017598037),(998,4685981960860659482665),(1000,10805764116),(1001,563017029805252677),(1002,4132561614353581309996),(1003,127008694296791),(1004,50583239565348),(1005,563009331411722260),(1006,563009333223923732),(1007,10804690952),(1008,106115557138606),(1009,68725651431484),(1010,563000536661000252),(1011,382843355278901268),(1012,6510256196),(1013,46732801359908),(1014,22542136016913),(1015,16174915748),(1017,4685981960860726591535),(1018,53332622876704),(1019,6510329948),(1021,563003285574426677),(1022,563003286044188704),(1023,963876433934598160),(1024,1148553160883396798),(1025,139103322218702),(1027,70126184012817578937352326),(1028,1148557009375518910),(1029,53330676514864),(1030,572010485164728352),(1031,8389042226),(1032,563000534983155732),(1033,68725986828341),(1034,1148541614467588280),(1035,1098999269854716114),(1037,1148553160883421371),(1038,508942496047562769),(1039,62128917282833),(1040,16711884896),(1041,633901773896676362158147502112),(1044,1013430876867526816),(1045,1153060609002578108),(1046,1067415241476603952),(1047,9076883578784057082060),(1048,8389140528),(1049,69827377668149),(1050,68725315903508),(1051,68725315903541),(1052,9445818464106941358256),(1053,1153027619828441233),(1054,8389320789),(1056,8892371098751481725124),(1058,572024230469492830),(1059,136904701427878),(1060,140754200477921),(1062,8389304402),(1063,5192920848324896149784143857320140),(1064,38387490413869084560539692),(1065,9445746396616225038496),(1066,9445872500154570481824),(1067,69827377872990),(1069,9445746394417134698656),(1070,136904701575352),(1072,9445746397716005191887),(1073,1153054011731746992),(1074,105014636109975),(1075,1153060609606951100),(1076,9076843046387410083975),(1077,572025879736934494),(1078,1022420481855627428),(1080,9408852906269715513494),(1083,8560329700476370092167),(1084,4686017992406793510960),(1085,1148550411634450625),(1086,1139547611433148600),(1087,3136320334185749331972),(1090,69827377872958),(1092,16911966269),(1093,1148557009375445188),(1096,9076838537839242789014),(1097,1837530776884428881),(1099,53332421550148),(1100,69825498669088),(1101,9445818463007429730480),(1104,98966181159044),(1105,140204712845505),(1106,1121528813467713696),(1107,1148536666665402575),(1108,1139529467276443853),(1111,127558516908165),(1112,139104395993264),(1114,508960089911697440),(1115,68725651243067),(1116,9408965508355497582782),(1117,14429642884),(1118,69827176046639),(1120,9408979022453853921468),(1121,9999482888),(1123,123709823819986),(1124,127008492937429),(1125,1108007568553975958),(1126,9408979023553701462238),(1127,9408979020803647135934),(1128,563000535318634528),(1129,68725651284027),(1130,1135029716073300092),(1131,46731995906053),(1136,1157494381789184064),(1137,9445881516150925017278),(1138,15973802199),(1139,140203907670231),(1141,572024229395554336),(1143,14967038078),(1144,73751743860435318383739014),(1145,50583239319571),(1146,69826370846779),(1150,140203907670182),(1152,9408979020804318199989),(1154,68725584339012),(1155,9408947495606255362220),(1157,16175022289),(1158,138553499295951),(1159,1153060609002537147),(1160,8389304373),(1162,68725987065921),(1164,1824027674583752780),(1165,1783495277937418316),(1167,1121517267924459668),(1168,8523395679932774531204),(1169,138544975421525),(1170,119861197504711),(1171,118211795656837),(1172,1108004270019068111),(1173,9445854497302006735029),(1174,73752444949314404689027219),(1175,633902378359595187678180262094),(1176,9445881522748665798861),(1177,53332153114689),(1178,1148554810352271576),(1179,1144046262788169902),(1180,4132561606656395673604),(1181,563017030878896181),(1182,1121528812863496376),(1183,53332622876737),(1184,9445746397715736682656),(1185,1153045214162182304),(1186,1035950524204638342),(1187,9187451443338951557268),(1190,127556503502957),(1191,1148557008704118973),(1192,9335174032858675683512),(1194,136905708208312),(1195,572019281996005438),(1196,118761685311583),(1197,9335174016364457689269),(1198,135805256892580),(1199,9003002020299101733012),(1201,9445854496203099398328),(1204,136905037242564),(1205,123709823819924),(1210,16711868600),(1212,132505581297871),(1214,9445818463007429894320),(1216,9445818456959444770976),(1217,9224480056519031406770),(1219,6510256150),(1220,6510313552),(1221,3557031958),(1222,6509994006),(1225,9445881516150320775343),(1226,9445818456959444811991),(1228,1148545463832297679),(1229,1153060609606951132),(1230,46733606690866),(1231,1067452079008948356),(1234,77380661434362020241326273),(1235,9371954865036054929461),(1236,129757943079076),(1237,1121518367436087446),(1238,1148554810553671896),(1239,1153060607593390268),(1240,53332018733109),(1241,140204444623064),(1242,140754200355032),(1243,8302007727800557535380),(1244,9076798002144061571207),(1245,1121518367436087431),(1246,1139543212446990500),(1247,139102651064525),(1249,15101255815),(1250,572025879736934462),(1253,77380144857966262831538351),(1254,118761551200403),(1258,1044953875101647046),(1260,1153058408234418357),(1261,4169459613797343305769),(1262,105565532782645),(1263,121502545084448),(1264,9445881516150992003248),(1267,103908211408928),(1270,9076798003793396162710),(1272,8560239617486827618436),(1273,8892375602351109079176),(1275,140204713058524),(1276,9335174032860353331369),(1282,9408911461862038323398),(1284,563009333223759925),(1286,15101280465),(1287,77380587633871626241040558),(1288,62126769537065),(1289,129757941899301),(1290,4686036006804967399511),(1291,4362256404),(1293,14430150804),(1294,127557644738724),(1295,572025879535558743),(1296,1148554809747972277),(1297,1342316552),(1298,120960574963860),(1299,9445854497302812434648),(1300,140754200305848),(1302,1139548160853287132),(1303,1148557009979580604),(1307,4612122914324513988628),(1308,633902075796053850299794063534),(1309,53329065574417),(1310,139103322153170),(1311,9445881518899099844731),(1312,9408979023553500029150),(1316,123710025089228),(1317,1134986277444886544),(1318,508963937866604583),(1320,999917878961578119),(1323,38386900045993434027507756),(1325,1022438075987951764),(1327,1112523263144820949),(1328,8892402627796626940069),(1330,2140029502325107515398),(1334,136351857418281),(1336,4686022496006420889679),(1339,563003285440184340),(1340,572025878663061566),(1341,2751627281),(1342,1099010816069091524),(1343,139101174472756),(1344,9445881521099398504638),(1345,468400752277372945),(1346,549493036447842323),(1347,31131795439656287464644612),(1348,563003285440045109),(1349,38386973868998523199995908),(1350,53330676531248),(1351,562985691106279444),(1352,9445881522748867059900),(1353,68726725238869),(1355,16912146517),(1357,69827377856572),(1358,116004651442196),(1360,136902151184436),(1361,68723436593188),(1362,69826370871355),(1363,3394588265861299093508),(1365,3837206520499544596488),(1367,68726725271643),(1369,15053106176229332729888),(1370,224855966539780),(1371,27203708975711765798461486),(1373,8389402718),(1377,25692699171557777468342276),(1378,554003234286264358),(1380,468430992672546863),(1382,47831507435527),(1383,508963938873499696),(1384,9408979023552627589310),(1386,572025878461669447),(1387,1153061708514443439),(1394,12080291861),(1397,140203907670214),(1399,139104395755684),(1400,3136315798696392441860),(1404,1157564200911634496),(1405,2662693),(1407,1112523264218693828),(1408,53332488618049),(1411,123709689569484),(1413,1099010815397568681),(1414,132504305901737),(1420,1819489987679658030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598534,get4 s2598534 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598534 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366367833901a9 0x36400c80d30db5 0x3662a986a881a7 0x35435340ed9092) (w 0x3b402088490a52 0x1e2c34c404181a6 0xc9436681a51046 0x6400786b70cee)) (q (w 0x1b62069c3c70aee 0x42400640d5903a 0xaac4f6895d01db 0x3f64e18371054a) (w 0x3f435c80d50cf1 0x35c02080d3064a 0x304107842101de 0x3c4061823f019a))) (q (q (w 0x16642ca816d084a 0x352060c577078e 0x1d7c35c8679145a 0x15dc2cc820f0182) (w 0x35c078804101a6 0xf1c210842501de 0xa4c1b740418a86 0x3361fa88608183)) (q (w 0x302069cac50b49 0x32060c3f506fe 0xfd44a040d58046 0x14cc23140fd86fe) (w 0xdba084c55906de 0x150c21e895d0a66 0x45e2ab8a408227 0x25a096c3ef0081)))) (q (q (q (w 0x155c03340978a36 0x1ac40fc872080cf 0x1f441bb41318d06 0xa7c502413381fa) (w 0xfdc568415d89a6 0x10c47e41638aae 0xa54045416b95d6 0x8ac07b408b8ab2)) (q (w 0xac00b887e81ef 0x2d405d834b068e 0x14ac29b836e82fb 0x1aa400c86a68317) (w 0x18ac32f849c832b 0x66e238843c8333 0x67600c800f0d91 0xb1a0cfc48f0ead))) (q (q (w 0x267c2f841a58802 0x69e240853d087a 0xfa20d4c2270ee9 0xfdc08b41ab8e22) (w 0x6f61d18588822f 0xd1a0efc575145d 0x22604482038662 0xd1a102c3cb10a5)) (q (w 0x14342d142078fc6 0x5f2108c44d05d2 0x1fd420d821385ca 0x17740fc81548463) (w 0x8ce078885a82ab 0x109211cc08f040d 0xf04103423b878a 0x1be2ac806e840f))))) (q (q (q (q (w 0x17d211ec3271051 0xd4a11fc0870126 0x14f43ca42458a9a 0xe241a94249890e) (w 0x8b404688108497 0x9662a6895e84af 0x8240a382530481 0x9063bb8794828f)) (q (w 0x18ac27e822f0b09 0x9761db841a84a7 0x9be046822d03b5 0xd12145c5db144d) (w 0x9fc4f840298052 0x14fc40b8487051b 0xa343b740298052 0xe6417b8322851b))) (q (q (w 0x156419b892106ea 0xbe417e8370853b 0xa962a6892c853f 0xaae0ad815304cd) (w 0x1622152c33b0549 0x4ea117c22f0932 0x4ee1a4834704ea 0x66e29e84310335)) (q (w 0x2102171c0dd0831 0xe0c38b42e78532 0x5440a781da85d7 0xc1e254889a829f) (w 0x286a185c48713a9 0xa144db430d80ee 0x1ca413f82488623 0xc6e29485270a7a)))) (q (q (q (w 0x10a2198c1870299 0x22ec49040cf819e 0xd160d08830866b 0x14741498299125d) (w 0x170c1fb807d012e 0x212203ec55306fe 0x5b419842938bba 0x5b6104850b0a12)) (q (w 0x6be28081af09c1 0x26b2198c53f0f25 0xe0c38f43518706 0x68e0d18a8286b7) (w 0xa4a0d7c1af0a15 0xe7c29c42938aa2 0xd7603b807b06e6 0xe6c14e807f0a71))) (q (q (w 0xcdc1ae835706b2 0x1fe21885590a92 0x2c1a14ec0e313cd 0xf521aec2d7078a) (w 0x1104380436185ae 0xdba177c2f305de 0xd8e2a9837d066e 0x1dbc13f85330491)) (q (w 0x25342c443678712 0xf04113823886d3 0x6c62ab81b08473 0xdd62df85571349) (w 0x26fc13f89250565 0x16fc0d8439386f6 0xdbc144844a8363 0x117a1cbc32b0a26)))))) (q (q (q (q (q (w 0xa642188473030a 0x61626d84df0ab2 0x2332064c3f70191 0xe6e26684070aae) (w 0x169a045c46f0115 0x155c48341ad835a 0x26ac03b800c873f 0x9c1d043a99376)) (q (w 0x15ec497402786a6 0xee62e488e28757 0x24c2125c53f0495 0x61c3c643d18b76) (w 0x61e2ba85b1141e 0x57e104815f02fd 0x3b607687c10019 0x1b0a0bfc08f040d))) (q (q (w 0x244436143e9845a 0x1524191843687df 0xce400583588647 0x5cc167873a86b3) (w 0x234c13382630b12 0x23451143fd91a2 0x10b62a489828827 0x11060f8817b10ad)) (q (w 0x7820c4c53b0311 0x7d43a041e188ea 0x9de2a18276889f 0x33218ec3cb0639) (w 0x7e40cf40cd86fe 0x8f6077823c833f 0xc2a145c53d0515 0xdfc173430b8712)))) (q (q (q (w 0xbbe20382ee85cf 0xa222fc5d51055 0x57c0b640298712 0x118e241890082db) (w 0x1bb218dc3890635 0x64359446f88ce 0x129e0478835090b 0x9d41a1873d1411)) (q (w 0x11bc37843438442 0x6448886b288df 0xb042b582528953 0x1f5c13e82c684a7) (w 0xaca045c2e70116 0x9ec14a84d7126e 0x129c35c42e788f6 0xa0c21e447b8d6e))) (q (q (w 0x1c92262c4730987 0x13462ac843108e6 0x2b52240c4810e9d 0x5ec22842e985d2) (w 0xfcc11d417b82ee 0x170c2a988488477 0x153c2e1884887e7 0xce41e288c689af)) (q (w 0x136e073867c89b3 0x1c1a270c0f90bf1 0x10ba080c1010a6e 0x3a41608347072a) (w 0x10be1ed83df065a 0x37e05a80df0175 0xf6c160889304b9 0x110212ecab307be))))) (q (q (q (q (w 0x115405044e987c2 0x12e4087844c89db 0x120629e84808973 0xa0c279c0550579) (w 0x92c0148a1c8a07 0x27c401087808053 0x121c3d845198a66 0x147e1dd89888a37)) (q (w 0x106a295c5750bcd 0x14c61dd822707fa 0xedc20a82cf0b05 0x14c60718530882b) (w 0x14742bf8b0b0719 0xdfc119438d8862 0xeae16283aa8acf 0x176c13680bf04e1))) (q (q (w 0x16cc0af8506817f 0xb1c1fd84cd0632 0x127c43383c7079e 0x1a520afc575145a) (w 0x202436b426d8fc2 0xe461928390878f 0x16c21e7c2d10fa5 0x1b621fdc5550af6)) (q (w 0x1214368450792ea 0x93405f45698dba 0x2fe0fa85db046e 0xe0c371847d0db1) (w 0x177451442378716 0x1c0c36c424d8dc6 0x11f4283444f889e 0x23c1e0844f0dc6)))) (q (q (q (w 0x7d411b895b0de2 0xf8455d42378d2a 0x1bcc4ba86d9089f 0x256c37885410eca) (w 0x1b3412681f50712 0x1a540fa80bf046e 0x8de20083aa817f 0x7f2126c1f906b5)) (q (w 0xac43b5819f0306 0x9c4139820902da 0x176c0fc81bb0e3e 0x25451b416d891a) (w 0x1ebc0ca8568833f 0x940d341fd8d4e 0x123413f876f0f02 0x149c29481a78712))) (q (q (w 0x176c0e881fd0662 0x2fe05f86af02da 0x2fc2a983830515 0xb7c0d740bf8d5e) (w 0x176c2a787c282db 0x6be05f86af0d6a 0xb1a0fec3eb0855 0x176c07e829302da)) (q (w 0x22941cc8325091a 0x1a9c04781fc82db 0xb1a0fec42b0796 0x5b435481fd1286) (w 0xc94452842b0732 0x16842ed86ab1042 0x2fe35780bf035e 0x17a422f826910f9))))))) (q (q (q (q (q (q (w 0x1fec343416d83a2 0x1a9a0d7c68b0d12 0x176c19881fd8ff6 0x8262ed88490d56) (w 0x1b5404a8a3b0ffd 0x15a40d782090d8e 0xcc4424855d0706 0x6be29e848d0bb6)) (q (w 0x7f441b80f10d91 0x154c0d3856901b2 0x7440d785270a52 0x1b2206cc0bf02da) (w 0x5543b686d5107a 0x176c0fc824d0f6e 0x28e4158802e82db 0x127c017c1bb0a16))) (q (q (w 0x16840b685690312 0x1c7c12687b7091a 0x5b62ed80d903f2 0x1d4c39b80190da5) (w 0x1fec374418993f2 0x15a40aa86df0da6 0x7e43db848d0312 0x5b423085db049a)) (q (w 0x15a206cc0d903f2 0x7d42ed872f107a 0x113c364416d86be 0x1cbc2b487b902da) (w 0x5b61af81f50bb6 0x15a40b6883d0da5 0x7d4510872f06be 0x1b220b6c5db091a)))) (q (q (q (w 0x641d186d3101a 0x24ac292816d0e92 0x123439787b91442 0x35c34a81f50bb6) (w 0x28ea05fc0d9017e 0x7d441d8679011e 0x1e8a0b6c5db0d8e 0x1b1c0288569076a)) (q (w 0x5b4344802f092a 0x1ee451086d50dbe 0x12344ec872f127a 0x7d42a08963017e) (w 0x1abc2ed80d90d2a 0x14610c88b6805f 0xaca05fc2d31271 0x20c30040d9852e))) (q (q (w 0x8b41dd87848107 0x2444366416d901e 0x69e0e38a848313 0x159a0d7c22d1535) (w 0xc1a0fec5df064a 0x125450941b7836e 0x9361c283108413 0x9a636b84a70d95)) (q (w 0x76a138c495035d 0x8ac54d827382b2 0xa4e00f800c8517 0x24ea0cec19d0da9) (w 0x10e424a86b50ad6 0x97c359853d01fe 0x7dc34a84710862 0xac642e81f90d4a))))) (q (q (q (q (w 0x10b40e781bd06ad 0xb1c54486a70672 0x181422985ab0d56 0xb7411082b10f22) (w 0x66c21c86b3092a 0x15440a480ff04be 0x26d423884310a7a 0x7e435281f70d2a)) (q (w 0xa14258414990ba 0x10c429e819b0872 0xb6425841bd88e2 0x9fc2f841cf886a) (w 0x1a9c0de8137039e 0x18e435586b31512 0x11c4218853d0f22 0x7e435281f70d2a))) (q (q (w 0xd5a09bc14910ba 0x14f41e283390f06 0x8844da85e301ea 0x7e435281f70d2a) (w 0x73e09b86b310ba 0x15ac0e787990645 0x1a940fb86950d66 0xbe409b86b503f2)) (q (w 0x2174097845b108e 0x4de218855108e2 0x3403f861b0645 0x4dc1d286a90542) (w 0x4bc423845b05f2 0x7dc23884310aa2 0x14e203fc1e110ba 0xcdc48f800d00f6)))) (q (q (q (w 0x16341d286a90542 0x1fc21c81bd0b16 0x10c429e855103c2 0x21740fb89b508e2) (w 0x1fa4355407b8292 0x9d416e84b10b9e 0x10c429e819b0872 0x1a9c0a489b508e2)) (q (w 0x1bc0ca407f80f6 0x217403f812f00f6 0x2a3c359406f8862 0x2b9403f80f500de) (w 0x7dc34a807b0d4e 0x1be42e81f90d4a 0xe3419c81c30a71 0x1a9c21c832301ea))) (q (q (w 0x9ec54484f50992 0x176435986ab0442 0x1a54352806f0b9a 0x14f42a881f703f2) (w 0x21744da84710862 0x171422786b480df 0x1bc4da885d03f6 0x2444353407b8d66)) (q (w 0x1aa403d86aa80ff 0x4be50f86b480f7 0x26d403d85dd03f5 0x1a9203dc06f10ba) (w 0x1a0c42e81f5068a 0x1ec35986af00de 0xd5c19c8322826f 0x10e41d186a703c6)))))) (q (q (q (q (q (w 0x13d426484170ffa 0x1aac1f0827b01d2 0x4dc2e085d90d6a 0x1aa403d81f50d4a) (w 0x217423884310a7a 0x1bc01c86b3136a 0xd0401c819480f7 0xb1a01cc07b00de)) (q (w 0x9dc173806f8cca 0x18e42e6843104fe 0x1ec2e786ab08e2 0xe601c86a7136a) (w 0x65203dc0e50ce5 0xe4072c3890706 0x5264108038826f 0x1a540cdca890d49))) (q (q (w 0x11c42a887550ece 0x6f60a481370d66 0x9d41d98ae50695 0x6f43598149055e) (w 0x70e09b86a70072 0x1a540a4819b0d65 0x4dc35381bd055e 0x1df44b4419b8072)) (q (w 0x66c2e281c30d6a 0x1acc35383b3037a 0xe41c48149026e 0x1fc1c480388337) (w 0x1fe09b86b30d2a 0x1e6a0dec3830071 0x10bc20b41c3865a 0x10c40e182490592)))) (q (q (q (w 0x1a9c0de86a90d06 0x524074819b026e 0x11dc0ab86b48337 0x1acc35380e90336) (w 0x1aa42188149026e 0xe43528389037a 0xe4510812e8073 0x12cc03f81bd0d52)) (q (w 0x11c40a4843104f6 0x1acc1dd81370d66 0x132a01cc149026e 0x1fe2fa84dd1632) (w 0x1b22097c3430fc9 0xe0409641379222 0x37c12e41498b9e 0x66e11087aa82af))) (q (q (w 0xaea0dec3db0a45 0x70e15c845d05aa 0xecc110812f1021 0x73e4348876825f) (w 0x70a011ca0d0045 0x1ae201fc037007e 0x58402e41c3844e 0x1ae202ec07100da)) (q (w 0x13f2036c6b70032 0x32c0be40718976 0x13ac095416187c6 0xbbc067829e83c3) (w 0x33e1fb80c9022e 0x16b416182f3109d 0x1a5208bc3ab125e 0x21ac35a41f583ee))))) (q (q (q (q (w 0x135c01c86ad0d5e 0x1a520fdc6b307b2 0x28f4353410d821a 0x14a42a986a90032) (w 0x173c249838b0aba 0x29220fdc1fb0a76 0x123c02989f304fa 0x2922124c1fb0716)) (q (w 0xacc09c897d05ba 0xe412489450cd6 0x17643a787b9064a 0x9261c581fb091e) (w 0xbf4335813910c5 0xe2c3dc824905ee 0x4e629e81fb0bb2 0x1020fdc77b0d65))) (q (q (w 0x27433442498b9e 0x1ad212fc53f03ee 0x2b41b9427b89ae 0xe8c3da4285867e) (w 0xe2c19380ef0846 0x4e4357822100f6 0xe8c07a8770853f 0x212421081db0a4e)) (q (w 0x14f414f85d9064a 0x4e4359856b0442 0x25413d838b0926 0x15742a98194853f) (w 0x124c14f853b0b9e 0x554352429f8716 0x1572086c10d053e 0x1a9a14fc53b0b9e)))) (q (q (q (w 0x140c276410d821a 0x16041c5849306ce 0xf1416382fb0626 0xa8608681390796) (w 0x17408f81c1027d 0x97c154814b02ca 0x1d0c006894711e2 0xe415081f70202)) (q (w 0xe2c29f81550926 0xbec14b83130b02 0x4341e583c5058e 0x107c18d838680bb) (w 0x4342c0849300ba 0x1ee03d86ae80bb 0xcec1a684f30019 0xc4c185829700ba))) (q (q (w 0xe2c1e583c5058e 0x231a02ec493021a 0x154029800d0676 0x9fc26c804a8203) (w 0x124c1c581010097 0x1a9202ec10d00ba 0x176431683a30352 0x43413d815500ba)) (q (w 0xc74062405d8272 0x1acc2e783cd0492 0xe2c09c810d00ba 0x9f403587ee80bb) (w 0x155c1d5406b863e 0x15140138356818b 0xa8a013c5770792 0xfdc497403d807a)))))))) (q (q (q (q (q (q (q (w 0x406290851d114e 0x1fda086c8bd09e1 0x128c1cf411f87c2 0x52e2d4826e8273) (w 0x13641c28a0d0845 0x59609682c682ab 0xdec1e685d7019a 0x272c2d740cd937e)) (q (w 0x102c3d241a9899e 0x7de1d188108383 0x4320e5c1cb0d29 0x11243c4410d897a) (w 0x97e0ac88788493 0x87606d808d0439 0x4f609e81e3027d 0x1a5209fc1e90d29))) (q (q (w 0x7ac34a41e983da 0x7b60f7869483d7 0x2820f3c1e70d29 0x152c34a40a183a2) (w 0x27604e869483df 0x1a520f1c1e30d29 0x153434a427b8a8e 0x7ce0f986948543)) (q (w 0x1a5211ac2350d29 0x41c34a41038206 0x42e0e8810a820f 0x1a52154c6370d29) (w 0x21b434a42af8f2e 0xaee23c86948563 0x1a52161c7070d29 0x249c34a42c98e2a)))) (q (q (q (w 0xb563a1869485a7 0x1a5216cca210d29 0x22bc34a41c98392 0xb9e219869485bb) (w 0x1a52022c1d10089 0x74445042ef88c6 0x9161228694860f 0x1a52152c2a50d29)) (q (w 0x3b434a425984b2 0xc460e8835881db 0xa2005c1d10015 0x74428c402983a2) (w 0x7460e8828c8627 0x1f9a09ec13d0d29 0x131200bc017002a 0xbb40d5428d8862))) (q (q (w 0xc762b585a503e2 0x6e04d801b03b5 0x113204dc9110ad1 0x22f455b43238a26) (w 0x29c42778aaf0402 0xb3442b88851536 0x14ac2d943278ad6 0x33a196c5550b6e)) (q (w 0x33e0b185bd06fe 0x3e625b80f90e99 0x260450687d70189 0x1dba062c3f70852) (w 0xec16a80ed0a66 0x3b615282b3057a 0x11fc08488650b6d 0x14bc1b8899909a6))))) (q (q (q (q (w 0xa642ac836f0a66 0xcec00582928213 0x12e463804b12d6 0xf14163830d06ed) (w 0xa4a16ac64d0796 0x9fc3b782b514a2 0x283449283f5066e 0xf2c1e2837f058e)) (q (w 0x16b2149c2d50c9a 0xb562ab857b0802 0x652186ca7f08bd 0xd361af8343801e) (w 0x1a9c35480cd0d49 0x1aca066c6b30d56 0x336066834d869a 0x3f442a8041058d))) (q (q (w 0x64c1fc804186fe 0xd0435581950bae 0x91c35280cd0d66 0x9f42508a7c819b) (w 0x940b4810a81fb 0x14a44ae85f1128e 0x23ac39d427d8a4e 0x122c081843a86af)) (q (w 0x120c48582bc86b3 0x70c0ef86dc86b7 0x14442c241c3841e 0x106c06b803c86df) (w 0xe1e209867c807b 0xe1a1c6c4130cf5 0xf241c6804702da 0xc941948315058e)))) (q (q (q (w 0xae4159804705ae 0x1ba159c48304fe 0x1be4bc827f137e 0x9fc04680dd0ee5) (w 0x6721c3c3a30906 0x3d4137438d879a 0x24340a582a2874b 0xe1c1c682b30dce)) (q (w 0xe3620f80d08297 0xbdc17d82f90a12 0x42c03c82c7026a 0x840b480a1060e) (w 0x14a44ae84370ede 0x120c13f85490a4e 0x195c1e584d9064a 0xe462ef839082d3))) (q (q (w 0x3cc3b7801f00b1 0x25141c884290626 0x195c192848304fe 0x10c441740598bbe) (w 0xe343ef84288723 0x1dc0408047064a 0x251400689cd00f2 0x5a41c882a305f6)) (q (w 0x52c32b84d90796 0xc4c3b741698566 0xc4e13f8055003e 0x120c0a5865702d2) (w 0x1ba413884368297 0x152446587050a4e 0x5a6149833704fe 0x1fba09ac1350215)))))) (q (q (q (q (q (w 0x9c61cc83d5074a 0x120c189830702d2 0xa4c03786e71436 0x5a21c8c3870296) (w 0x1ba203bca1b00ee 0x13dc27d82d5035e 0x34012843b092a 0xaf41b0839900ee)) (q (w 0xa4c03786e70722 0x9fc1c3814b1436 0x6bc37b40778906 0x13ec2da82d50dea) (w 0xaf421d849509ee 0x9fc00f802506b6 0x1bda0a5ca1b0906 0x1c1437a86e50eda))) (q (q (w 0x286c0a583070752 0x9c20a5c3370526 0x42a0b4c29300de 0x26b42b180a700d6) (w 0x1bd2035c7ef0906 0xaf4010806b02d2 0xdb41ea83610fde 0xa64037814b0732)) (q (w 0x120c13f85490526 0x1bd2035c0770566 0x1412037c077074a 0xbe44038a61026a) (w 0x984022890b004a 0x1bc3328659093e 0x1b6c159848304fe 0x1422012c06b00ee)))) (q (q (q (w 0x1b0406d838d0336 0x3402c830700f2 0xbec48682f90ede 0x1bd429982ad0626) (w 0x1e0440389450546 0x9fc012820b15de 0x1ac03b82b30906 0x176413e8330804b)) (q (w 0x116241827f00ba 0x243424f85cd0a01 0xa8c15682f9008a 0x1ac0128039100e) (w 0x96241827f0566 0x14c07e865707a9 0x1dbc32c81d10a66 0x94003800b0622))) (q (q (w 0x1e241827f0a92 0x14cc19d82870141 0x1524003835306aa 0x362003c48304fe) (w 0x32005c2c7062a 0x9613f8007054a 0x2e005831f0171 0x11616e85330585)) (q (w 0x11413f800b0049 0x1a2a005c483000e 0xf4012c67b14f6 0x20426c82c50606) (w 0xca41ce83a30ede 0x149c4dc84310172 0xa942418045001a 0x9fc00382450732))))) (q (q (q (q (w 0x4f201ec00b0672 0x10c01e835909fe 0x11400680b90076 0x2c19c876f054a) (w 0xee13f8483000e 0xd405d80d701a1 0xec15c8047006e 0xe741cc876f0102)) (q (w 0x2c0068339048a 0x120c00382a5008a 0x2624012403584fe 0xca401a87810206) (w 0x2041d180b90606 0xce4006876f048a 0xa94022800b09b2 0x1e241827f000e))) (q (q (w 0x19f4005c7ed0d21 0xce4512808102da 0xca44c480dd0746 0xc5418f82c70606) (w 0x292c1dd800a804b 0x9448582590102 0x9fc4c483a301ba 0x2892005c3290606)) (q (w 0x13c1e480e71186 0x1a2416386790a66 0x2c24f800f086e 0xdec241827f0a92) (w 0xc5418f8329000e 0x241c27b8afe8017 0x147a012c5c90b66 0x39c33c40358606)))) (q (q (q (w 0x10da01dc4db001e 0x127c57783590026 0x4e241827f0a92 0x16c4c984fb06b1) (w 0x9406186c3029a 0x1be42bd87610742 0x4c36e82c707c2 0x106c20c83a307b2)) (q (w 0xc7c18184830a92 0x2c5868121062a 0xca401a803b04fe 0x3ac355800706f6) (w 0x1c1c2831f062a 0x206c034814c8017 0x4e266840d0602 0x1aaa012c0fd058d))) (q (q (w 0x10ea01ac007070a 0x1a6a01dc4a3020e 0x16ec4fb850105fa 0x9fc24f83d11116) (w 0x5b4359403d8906 0xd41bd86a9001e 0x47c35a4043800e 0xe8c01a837b0d52)) (q (w 0x40c0ff4045800e 0xff410781ed03d6 0xf641ef83db0392 0x3a43b084170836) (w 0x30c1ea40598d4a 0x53413680fd041a 0x72456b85250a4e 0x1c1c28549120e))))))) (q (q (q (q (q (q (w 0x172413f84830076 0x16c1ec8aba80b7 0xf4359805904aa 0xd3c1bd86a90016) (w 0x1c1c480350746 0x120c021803b0a92 0x9aa01ec04504fe 0x9b421b81e309f2)) (q (w 0x16cc56b852712ba 0x1a942e48255120e 0xf6c1f085310d6a 0x152455d83d907be) (w 0x10e00786b30076 0x1ad40948249143d 0xadc009846b008e 0x111414b86830d5a))) (q (q (w 0x3ac00680f50206 0xb74294832b0676 0x296c512878101fa 0x9fc2a4803b0086) (w 0x1acc01e800b0906 0x1c1bd86a9001e 0x3c359816d006a 0xd4003837b0d52)) (q (w 0x2c1c486b08017 0x11641574007800e 0x274006400b8b22 0x6d2009ca1b05a6) (w 0xd612e80df072a 0x76201ecab500e5 0xd5a021c123150e 0xedc1d38153042a)))) (q (q (q (w 0x24ec074844704ce 0x1162b582210eea 0x106c29882e51229 0x11e1dd85870ada) (w 0x1d442018027058d 0xdf419b88a91252 0x283421040598aa6 0x155c1fb818680b7)) (q (w 0x2b12034c5430b7a 0x1ae25a810d149a 0x4ea037c099013d 0x1de04c899d0a2e) (w 0x1e645e81711589 0x2661a582cb02f9 0x10204ec5fb03d9 0x8ca020c3f90bae))) (q (q (w 0x175c1bf812d141a 0x121c13f8028814f 0xe1437b805d05ce 0x6436983cd001e) (w 0x3e05385d70dbe 0xa62eb837f02c9 0x295a02ec14500fd 0x21ac1668aa5048e)) (q (w 0x15ac11284b5138a 0x29e1d987dc80ff 0x1a9a05cc9230d4d 0x129c35440c3876a) (w 0x19a06cc6a701a3 0x40c34140678532 0x15d42de859481bf 0x3f60a0868281cf))))) (q (q (q (q (w 0x29fc16482df1181 0x1de4341410384f6 0x42e23680bc820f 0x23d208fc4890d05) (w 0x9c49241238402 0x9e14d8337137e 0x4a6352888900f5 0x772096c2ed0c81)) (q (w 0xac131821d02e6 0x87c05d80b504ce 0x120c3ae4135811a 0xd0c354413b864a) (w 0x1f94107809c827b 0x52e12781de8283 0x8da0a9c4910d05 0xe1410241658aae))) (q (q (w 0x426203810882d3 0xbba062c37f0189 0x1c18d4171800e 0x66e003836682e7) (w 0x12e20e4c57506e9 0x16f40af41d188d2 0x7062ab81c082bf 0xcb203cc17500f1)) (q (w 0x12f403841758072 0x7762b5844680e3 0x5a005c5930015 0xe1402540178126) (w 0x6ce0d986828097 0x1a0a0dcc1b90d05 0x11d434141bb8376 0x7b6245868283c7)))) (q (q (q (w 0x1a0a0fcc1f90d05 0x15c34141f383e6 0x14e029868280af 0x1a0a08cc1190d05) (w 0x3fc341411b8236 0x416082868281ff 0x1a0a02ac0550d05 0x48408e41f583ea)) (q (w 0x7fe09081fe823b 0x10f2090c12113b9 0x472100c1ef01be 0x152421f411d8306) (w 0x81607a84950307 0x172105c28b084d 0x540ec405d872a 0x2b0a106c091016e))) (q (q (w 0xb4413c421d8a2e 0x18c09a42258692 0x18e06d808d043e 0x4d611f82030be9) (w 0x8ce1bc82a706e5 0xbc36182eb0d71 0x7cc13542378d5e 0x1044086873a847f)) (q (w 0x9162b583b707c6 0x352124ca5b0305 0x10c40c282f3039e 0xa642ac88e508e6) (w 0xb401880b681ab 0xc600386c8805b 0x9020c2c1f912e9 0x121c4aa80ed0a4e)))))) (q (q (q (q (q (w 0x158a0e7c2a104fe 0x146a12cc11f03f2 0x47c2af425d8bc6 0x49610c812484c7) (w 0x125c55184e10581 0xf84030426b89fa 0x40c0d882c680c3 0x228c0ce4103833a)) (q (w 0x93e2ab824e84e3 0x8fe0dd8255047d 0x9f637382bb0339 0x165415782d70351) (w 0x9ec2ba84a51522 0x1dc1e486c88353 0x1dc364428793ee 0xe6c14382c707a2))) (q (q (w 0x1b9c35d827d033a 0xb1c26782d480ef 0xe6c2ab81a9055e 0xa1e03786b684fb) (w 0x27dc10783a30792 0xa5e0ef827d049e 0xa5c16383d1050d 0xe6c4fb820f0746)) (q (w 0x93e0ef827d049e 0x4e616384010271 0x26f213ec52d1379 0x6cc28542878f3a) (w 0x1ba0d9c1530946 0x37c21d406f843e 0x3fc257429782a6 0x15f416384d5029a)))) (q (q (q (w 0x16c41fd85b30a3a 0x15ec163429b8862 0x8ee11d86208543 0xe14214835d0849) (w 0x4e2152c3ff0547 0x25f41fb839f036e 0x4e60a981bb13c2 0x1a9c04787ed0ce5)) (q (w 0xa9e00386ae836f 0x150c25680ff0871 0x1a9c05e86a881ff 0x2a4c04980be855b) (w 0x13d445c4093920a 0xec29681c10ec2 0x54c2058201052e 0x29c104834a8077))) (q (q (w 0xecc04a80bf8fb2 0x58c121805e8413 0x754359405f8d66 0x222410341d58aae) (w 0x161c12a8a3e840f 0x26c43554297841e 0x93a159c6a5055f 0x138c2d086c311c2)) (q (w 0xe8c04a8a9c849f 0x155c06480690182 0x9e457d80fa80d3 0x76c3b183bd02b2) (w 0x8843da87db0036 0xe6c401401b812a 0x1a603483ee8183 0xe8c06083e9013d))))) (q (q (q (q (w 0x25403485c7132a 0x1a9c15983f700c6 0x171c0d981c080d3 0x6c373409f864a) (w 0x1a4060c9b1033a 0x56600d85688193 0xab423386d902be 0x1a40648269094e)) (q (w 0x324036809a8193 0x2c02034c6a700d2 0x30c047893f0426 0x1aac07488b501d2) (w 0x1abc0b886b28137 0xfb2064c09b00d2 0x1bfc46880990126 0x2c0407487fd05ca))) (q (q (w 0x160405e86ab0172 0x1a9404d85a10192 0x3405782328127 0x14dc0e5820105ba) (w 0x50204dc1ed0a6a 0xec04d82750782 0x155c06f81ef0816 0x9d429a809c8077)) (q (w 0x26e0f7843b0872 0x276359808f040d 0x27204dc4950135 0x27604984e3019e) (w 0x86c11783cf096d 0xd2c287832f072e 0x2be047884d0782 0x27436180bd8d7a)))) (q (q (q (w 0xfdc2ab84e3019e 0x33a04ec09306fe 0x1bc2064c06902e2 0x32404f86bf0472) (w 0x24e1568093013a 0x27604984e30df5 0x106c0a0c2e50131 0x3a404783b5127e)) (q (w 0x67600e86e302bf 0x6740b8803b0d65 0xee0348093013a 0x24c04f823908dd) (w 0x7204ec03b0192 0x24c01d809d013e 0x1f9413a8368803b 0x15a40e183c10077))) (q (q (w 0x119c36c817101be 0x119400e84a704d2 0x7635380690126 0x1a635980b9017d) (w 0xb1a049c0951146 0x6c42a181651522 0x24c00e409d8b7e 0xab2049c6ab03da)) (q (w 0x24e049809f8df6 0x14b416d81ed086d 0x108408b83d705be 0xdfc0b28101141a) (w 0x155c05fc0cf07ee 0x24c2e584a70d52 0x24443734093803a 0x27653f809c8193))))))))) (q (q (q (q (q (q (q (q (w 0x3f60dc805701f9 0x40605c881f0ce5 0x1f7404dc20f0135 0x23c37383c102fe) (w 0x37c04e80fd0202 0x24c0f986af03da 0x172c05f4093803a 0x27c00e85570126)) (q (w 0x37406540938d4e 0x106c0a08416813b 0x25435580c301ba 0x2fc09c80d0817f) (w 0x1a9c00e80930b92 0x4062e4823e817f 0x264c41c8405058d 0x27841368147099e))) (q (q (w 0x6ec0808a7f0b92 0x7404980bf02a6 0x34082828c803b 0xb1c0a6833d039a) (w 0x78c13b854301fe 0x134408c811b0862 0x24c00d86b28127 0x78c2aa84311332)) (q (w 0x266404986c28037 0x78c2aa84310412 0x6e00e801b0d76 0x82436140bf8182) (w 0x6c05f86bb00da 0x3200dc01d03c6 0x21c4011833f007e 0xdfc3eb829900ce)))) (q (q (q (w 0x9dc1f88186807f 0x5642de85431006 0xfc2aa84311332 0x11ec00d801d03c6) (w 0x740f1801b007e 0x1b60f1801c8037 0xbfc548840107a5 0x16fc4a785430392)) (q (w 0x7400d86b3017f 0x121435440c19222 0x19ca060c0c101ff 0x25403440fd81fa) (w 0x1aac2c0801d03c6 0x95414d40c18182 0x172c1fb843102ba 0x6c06080d10aaa))) (q (q (w 0x24a00dc06d003a 0x78c2aa84311332 0x7bc3e5406d803a 0x32049c43101be) (w 0x1aca029c05300aa 0x78c049405580da 0x1b2049c3b300db 0x1b600d801d0782)) (q (w 0x4f42b4405580aa 0x6c00e809300aa 0x12ac1f840938d56 0x1f1440180e7030e) (w 0x742aa85bd04f6 0x15a200dc0930036 0x1a9c02a801b00da 0x7645186a48037))))) (q (q (q (q (w 0x15600c86a9055e 0x125c289832f01f1 0x29dc3d982030932 0x1acc04a80a7024a) (w 0x6c02a846d0172 0x1b448886ec80db 0x2444378406d80aa 0x1aea02ac05500da)) (q (w 0x15415780c904e2 0x15402f86a480ab 0x29b440a405f9222 0x15400d855b00be) (w 0x743594055813e 0x11cc034401d9362 0x15400e8581012a 0x11cc01f401d8d56))) (q (q (w 0x9da00ec01d00aa 0x1aa201fc43108e6 0x1abc00d810b003a 0xe8c1018004803b) (w 0x12cc27784950b3a 0x83c12180491172 0x3843d482650176 0xd7c06d808f142e)) (q (w 0x15d400d846d0342 0x16205801d04f6 0x182424e865d112d 0x1c74277830502b6) (w 0x12cc46a85b280ab 0x235c45a824300aa 0x179c074880b151a 0x68400286e70dda)))) (q (q (q (w 0x11b42d0855b04b6 0x23c11840058036 0x1561da80dd0196 0x1aec57c81650205) (w 0x7400280550b42 0xfc16340058d66 0xe8c20b83ed071e 0x134c27784950b3a)) (q (w 0x1ccc0ba83050966 0x22d4132820f0486 0x141af85a10f52 0x6c23681a104b6) (w 0x36c2ba801d04f6 0x15405f86a480ab 0x224202ac40b000a 0x2d41a380a50656))) (q (q (w 0x12542ce83a3011e 0x155c0ba84b309de 0x1ea4107825b0aea 0x11b40d082650486) (w 0x1400d840b01b6 0x1aea02fc01d04f6 0x1402a805f017e 0x1240f040058d66)) (q (w 0xfb43298a930222 0x16840be88d7010e 0x106c184830506be 0x1ab41d9846d082e) (w 0x15600d800501ba 0x2a4c13a849503c9 0xc2420b83ed120a 0x106c21881ef060a)))))) (q (q (q (q (q (w 0xecc1af801d0b42 0x1aac06e8055000a 0x33c05786b2800b 0x11b42ab86ad06fe) (w 0x15600283f70036 0x7c01081ff03d1 0xb6c15a8037001a 0xcfc50682c70846)) (q (w 0x172c0c58871012e 0xa6403387d70212 0x156c02a837f018a 0x141fb801d0036) (w 0x90c0b186b2806f 0x35c35281a104ca 0x15600d8005006e 0x155c02a82390179))) (q (q (w 0x14236837f07ee 0x7fc0f540558036 0x83c05280b50102 0x1ea41b8818b012e) (w 0x156c02a86a50532 0xdc06b83f7003a 0x3c400d800506fe 0x1aa43578005006e)) (q (w 0x1a9c357801b0216 0x761e38568800b 0x7bc40082950049 0x15542638aeb0862) (w 0x6c156846b0d5a 0x6fc0db4025800a 0x23bc2e4829701ba 0x1400d85a10d4a)))) (q (q (q (w 0x6a40d240378aae 0x155c2dd88cf0736 0x1acc0a5824e80ab 0xda02fc557000a) (w 0x5ac08e40378766 0x16ec373406791fa 0x754002406980ee 0x1de23586ac80db)) (q (w 0x6a012c0670049 0xbdc150407780ee 0xee443d8aeb1502 0x6c03386a50b92) (w 0x1aca043c077000a 0x15600282af00aa 0x90c359829d03bd 0x96c002806900aa))) (q (q (w 0xdc02f40558472 0xab401bc6ab00aa 0x7202fc07700ab 0x1214473844300ce) (w 0x7600d805f000a 0x17c002812f0049 0x7400d805508ca 0x1aac02a8087006e)) (q (w 0x129c354806d003b 0x3cc0db40258472 0x171c35280c501ae 0x1401286a90036) (w 0x16353801d094e 0x1aaa00dc227008d 0x155c46580a5131a 0x26e400980050526))))) (q (q (q (q (w 0x1419b855706f6 0x6e071801a803b 0x1c6a00ec40b0039 0x154c08f853b0706) (w 0x30a012c6b10d6a 0x98a01bc3a30c9a 0x41426140478a7a 0x1a9a02ac53d023e)) (q (w 0xfe402d405f8c9a 0x1acc0a485cf0702 0x17c1e086ab0746 0xde35880370746) (w 0x16e1c1811f0ac9 0x154c2ee81f9008d 0x84416843a808f 0x13c2010c283057a))) (q (q (w 0xe0424380210606 0x86411586248043 0x17dc47980aa80bf 0x5c55340678056) (w 0x1bf4033814280d3 0x19e04a80e90176 0x1b22036c1f912a1 0x14cc02a40778f6a)) (q (w 0x1561c1855306e6 0x3402a80a5130d 0x16435b872d050a 0x1562a9838300da) (w 0x1aec02a83d90fed 0x1561c1855300da 0x14fc2da82590bc5 0x16608f83830aa6)))) (q (q (q (w 0xe0c2a9818504b9 0x20cc35b405580aa 0x154c14f86b30526 0x1b14023811f0706) (w 0xd8a023c055008e 0x9841c9892505e2 0x22a413f864d0cca 0x15608f8383066e)) (q (w 0x154033c0670d4d 0x1ac401b80250d56 0x19c355402586be 0xd7c01280590d6a) (w 0x9601b86b1008e 0x1ad408f829f03f5 0x154c01b8047004a 0x9635786b10706))) (q (q (w 0x1a940fc85c500b5 0x47c31c86b2808f 0x1f435588130706 0x1ac40128047023e) (w 0x15742e88120804b 0x154c243853b0ac6 0x177409040478706 0xe0c2a989750a36)) (q (w 0x11e02386b280ab 0x11e023876d0d69 0x1ac402380550d55 0x17140904047804a) (w 0xe0c2a989750a36 0x963588025008e 0x67a023c4810d75 0xbc00386b7045a))))))) (q (q (q (q (q (q (w 0xd7c01284e3046e 0x138c01780470d62 0x1b4a023c6b1004a 0x1b4202aca890ef6) (w 0x15400382eb00de 0x120403b4055800e 0x11c02a86b3000e 0x1ac401282eb006e)) (q (w 0x1ac42468383126a 0xf9c42b4025804a 0x110421340378976 0xa92023c3e503e2) (w 0x9435440558b96 0x16e1f086b480b3 0x23405a81450079 0x1a942e88131007b))) (q (q (w 0x297c3df40678d62 0xc5c075406d8a76 0x9fc15e824b0642 0x47c02b84170746) (w 0x87c3bf803d0ce6 0x1acc35380e500ce 0x16402d86b1090a 0x1efa01ec0dd0d5e)) (q (w 0x121438786a7090e 0x47a02bc6b10a9e 0x16e43df85610242 0x153c35986a701ca) (w 0x1214358805704b6 0x1aac0b68059007a 0x15e25386a6807b 0x16e1e6848700d9)))) (q (q (q (w 0x1aa400c838b0d4e 0x1ac435985cf004a 0xe2c02d4019807a 0x5cc28d40258b9e) (w 0x1a942ee805b8716 0x1ac402c80570b02 0x12a033c019007a 0xf4116808d03ee)) (q (w 0x1b600c86b1023e 0x1b6036805700b1 0x64033822d1421 0x1154050406780da) (w 0x66c16382fb003e 0x107c1e5830b057a 0x16c0258a0d083a 0xe2c24384d904fe))) (q (q (w 0x6403381890b02 0xdaa00cc03d0d62 0x269c369401f8162 0x12e2548058807b) (w 0x6202cc27d1335 0x6602586a7000e 0xbd2025c1dd0ca9 0x2aac2cf405b82a2)) (q (w 0x2b3c0d540678322 0x1c42138857117a 0x49424b83af063a 0x15ac04681af04ae) (w 0x53c12f81da80db 0x16e25a805b0032 0x1be30e81150bdd 0x2714145817b084d))))) (q (q (q (q (w 0xdbc0eb4077824a 0x7c4096888480fb 0x7436b4087884e 0x7435a40938dde) (w 0x7436e40978d52 0x246c0d6409f8df2 0x5e409540a18cc6 0x21a053c56b117a)) (q (w 0x1ae2043c28b024a 0xa1a057c6c5003a 0x4f435940bd82a6 0x8ac139807c817f) (w 0x1ab447286a88183 0x5405580b6818b 0x75c07d81c70002 0x832000c08d03b6))) (q (q (w 0x85c0eb40158156 0x246403940ab838a 0x274055862b0c52 0x2ea039c08d01ba) (w 0x6205bc0b50056 0x3c37440c9812e 0x3e04f86a9003a 0x1b82001c0030029)) (q (w 0x100a00ac6bd03fa 0x1aaa04fc8c9137e 0xed4034408b8116 0x3744c680bb0056) (w 0xa4c355402b811a 0xae01586a680d3 0xfc01440cf86be 0x1a9435585d70266)))) (q (q (q (w 0x27c06786a7012a 0xfe35986ad00c6 0xfe01f80bf0031 0xf84074806500b9) (w 0x1e41d887f280bb 0x226402d807300d6 0x119c04680dd0196 0x25c153803f0032)) (q (w 0x641a6802b0032 0x59c008898a8057 0x3414082b50cca 0xdc405280ad00a6) (w 0xdec20180270e5a 0x1faa008c293137e 0x9e04a821d018e 0x35c35280410d55))) (q (q (w 0x4d403a82248083 0x184430b85eb0c76 0x2dc00b8095004e 0x10404a80b50176) (w 0x6409e80110d4e 0x1e7c10884508023 0xd241d683bf10a2 0x113200bc0750112)) (q (w 0x17d428986290982 0x514021801715e2 0x8a44c580bb016e 0x6423580950156) (w 0x4f403486a70082 0x34a008c0190022 0x11ac260810f019a 0x4400780ae802f)))))) (q (q (q (q (q (w 0x18c00c813d06be 0x1b4a007c03f0056 0x4600e86e90526 0xe1415181690475) (w 0x3e00786b2804f 0x9143d1402b82da 0x22140f8875b00e2 0x106092820a807f)) (q (w 0xf84174801f0319 0x10e00286d2803f 0x1254029c1ed1351 0xe9c3ba405b81ea) (w 0x6d42f782c100be 0x7c420a80410122 0x13a41f0804500ca 0x1162b58061097e))) (q (q (w 0x1b7c2e580f1004d 0x4600880430daa 0xa641fc80230669 0x1ba436f87d706fe) (w 0x78c0088341000a 0x312011c093015e 0x6ac0b782e109be 0xebc44288570082)) (q (w 0x2a6c3ba84e5092e 0x3042d0822d00da 0x3c27180190046 0x186400040238056) (w 0x126c32d865f0c0e 0x5600a86d68003 0x1abc00a808b0d51 0x35200ac02b0046)))) (q (q (q (w 0x23400a40098012 0x183400180fa802b 0x18f432181d90c26 0xb4564828f0a2a) (w 0x30403b804105d2 0xe00c8467138a 0xc05789110021 0xf0c00040038032)) (q (w 0x30411687751536 0x7f437440018006 0x1aa4000801d015e 0x23400c80030d5e) (w 0x600a800f0056 0x125407a805301b1 0xd7c116826f1536 0x9bc02d807c8007))) (q (q (w 0xc2538043045a 0x4007808d0032 0xe25380308003 0x4635482930d4d) (w 0x182c1b280a90521 0x5615f83e50666 0x8843ba83a312d5 0x18c000401d8102)) (q (w 0x99c06b80268003 0x1c36c85e10342 0x16042ad825b0442 0x8e14980190b42) (w 0x1abc23680c100d9 0x3c401385df0057 0x1ae42078019011a 0xa4c00780010046))))) (q (q (q (q (w 0x1b1c0fe802a8047 0x18c20780190d6e 0x40118911011a 0x5b40364023801e) (w 0x6406082a708da 0x109c01f402780c6 0x3d424a82488057 0x144551856f0746)) (q (w 0x215c1668a8a805b 0xac05384bd0092 0x11b436a827f005a 0x286c2b5801908ae) (w 0x2040488085054e 0x5b409b8063004e 0x8e011800f0002 0x1ba013c2210095))) (q (q (w 0x191c0d385f5009a 0x18a43158625138a 0x9c092846d0082 0x642b58457159a) (w 0x13c166864e807f 0x19c25e810d07ce 0x9c023803f0882 0x115c2368acd024a)) (q (w 0x167a01fc56b0032 0x13f40e98191024e 0x11c17087750f46 0x25ac01682c70746) (w 0x93400e827f09b2 0x11b422b803f0102 0x103c00c856b054e 0x2b340608026803b)))) (q (q (q (w 0x8c00e8056804f 0x21a00ec00f0002 0x1abc00184e9008a 0xc43714003804e) (w 0x18fc00a4027812a 0x7c20a80a10cc2 0x13a450f83e1008a 0xe00180270ad6)) (q (w 0x56001808d007d 0xdac13584e70065 0x2c4059856f037a 0x29e4020802b00ca) (w 0x13a450f83e100ba 0x115c2368015006a 0x6400180370ad6 0x40078023003a))) (q (q (w 0x3dc28884568007 0x7600180c8802b 0x6425382a70085 0x60a00fc003003a) (w 0xe8c24a88c70a66 0x9bc12b807d01ea 0x129c021827f011a 0x74007822d0032)) (q (w 0x81403e40238006 0x1401e402783b6 0x7443d640198032 0x2b3432a80270a2a) (w 0x9fc00a808d101e 0x7c0b68019045a 0x4001801d0046 0xdfc0044001801e)))))))) (q (q (q (q (q (q (w 0x11cc12080ec8007 0x10c40f7827f070a 0x102413040098002 0x4326801306f6) (w 0x5605f800f8d66 0x6600081f5020d 0x16200ac0150d61 0x406f85d302a6)) (q (w 0x411a890e803b 0x3b418182e2803f 0xf84000838904fe 0x1aa401286ab090e) (w 0x3e3598015001e 0xe2424386390d69 0x3e00a86b3001e 0x13641c28a0d01d9))) (q (q (w 0x56000827f03da 0x1e8a011c2cf0fa9 0x3f2012c4970786 0xeec352881f03e6) (w 0x1c0f686af0036 0x1aac00080df001e 0xe8c4ac87f68037 0x1aa4326801306f6)) (q (w 0x55a009c6ab0002 0x27407083950106 0x1c35780dd1576 0x1aac00d8013001e) (w 0xfe407784248027 0x178444487750746 0x16842c086a50252 0x5600a80128037)))) (q (q (q (w 0x1dd454d83c30be5 0x22240cb818f042a 0x9e2c0883101b6 0x4600983410021) (w 0x4340bb81a3061d 0x5541d1821b04a6 0xf6431381930ca2 0x1fc42285710d4a)) (q (w 0x15ac0128037138a 0x2435686af081e 0x260078581000e 0xd14352819300a9) (w 0x1c35780090d6a 0x54009800f081e 0x11b415340098022 0x2635880150012))) (q (q (w 0x2832006c2850019 0x9fc24380ed09b2 0x92a008c0010012 0xc0c120853313be) (w 0x7bc13f848701da 0x4004800f0b02 0x1c1a286ae8027 0x4a00ac00f002a)) (q (w 0x1c004838901ba 0x16041c481ce8027 0x2a840008009001e 0x94400886ba801f) (w 0x3c004855b0682 0x5400980070012 0x26c3d140078002 0x30a004c0010076))))) (q (q (q (q (w 0x23c04c400f800e 0x3c20b841b07c6 0x1a9a007c6a7012e 0x3a008c0050e96) (w 0x3e003801101d2 0x105c20d83dd0045 0x1e8c0ad80dd11d6 0x1acc05c856b0eea)) (q (w 0x1c00286b509c6 0x400786a5061a 0x3740b087f4801f 0x1ad435780c3011e) (w 0x1c002800f0d4e 0x7bc1588770801f 0x3c35840118002 0x1acc1758194801f))) (q (q (w 0x42009c00f000e 0xf8c04c4011841e 0x1ad404789150a3e 0x160405c81ef06a2) (w 0x1a9400386a701d2 0x4007802f0026 0x4c49986a88027 0x1c01786a70d4a)) (q (w 0x1a9a009c6af001e 0x3fa00ac00702be 0xe435686a9142a 0x2a8400386a712ea) (w 0x3c00980150d4a 0x121c16c40138002 0x5435280130d6a 0x4fa007c001001e)))) (q (q (q (w 0x40f340138002 0x8e00081ca802b 0x29fa012c00103dd 0x4154402b8002) (w 0xbe00082b0805b 0x2a018c00105b9 0x406f400b8002 0x600081f28067)) (q (w 0x461e080110b0d 0x2f440183190015 0x54c01985d3003a 0xb40c0814c8017) (w 0x174c00f813b1162 0x154c1c08018803b 0x1acc1e080088033 0x1a9c01981530016))) (q (q (w 0x3c35586af000e 0x1aac00e86ae8013 0x9c359400b801e 0x96c00481ff0016) (w 0x3c35586af0902 0x240fe86a48013 0x2600786ab0d5e 0x240ca8a970d51)) (q (w 0x26ca004c0070d4e 0x1ad400286b11042 0x3c00386af0012 0x7b401880a28013) (w 0x540098023000e 0xc8c426400b805e 0xa2413a81128027 0x1434287844b0692)))))) (q (q (q (q (w 0x16944ab86b307b2 0x7b41bf8033138a 0xd7c04b86ad096a 0x2427180030df6) (w 0x1aac00c86b1000a 0x5600386a7001e 0x2a008c56b0021 0x400886b30056)) (q (w 0xcc00386a7004a 0x88c532400183da 0xa2411e845100f6 0x91c1bb83711006) (w 0x5405b86b3014a 0x23c00d80db142e 0x43528aa507f2 0xc35686fb096a))) (q (q (w 0x1400484e306fe 0x64358835f012e 0x1c353800f0d56 0x25c1f986b08003) (w 0xd7c00786ab0d6a 0xdfc00d86b2800b 0x36c155400b8ab6 0x2c2c080170332)) (q (w 0x2a943e689db059e 0x12d423486ab09c6 0x32005c1a104b6 0x2c35885530042) (w 0xdfc0d083f91386 0x1ab425a800108d2 0x3c35585a10006 0x2e004800509c6)))) (q (q (w 0x4cc0148803135d 0x1acc01585d7011e 0x2c35280070d4e 0x109a006c00f0d56) (w 0x4c0bf810f0246 0x344e283270932 0x1ab423484b50016 0x138c00285a10006)) (w 0x400386a70012 0x1c06c800f0d56 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598534 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1449 21),Z2420,Z3359⟩,⟨Z459,(R u100 Z1753 100),(R u114 Z2684 114),Z4017⟩,⟨Z923,Z2009,Z2906,Z923⟩,⟨(R u85 Z1159 85),Z2255,Z3158,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1513,Z2482,Z3517⟩,⟨(R (R Z506 u76 76) u78 78),Z1811,(R u114 Z2791 114),Z4048⟩,⟨Z989,(R u100 Z2050 100),(R u121 Z2933 121),Z989⟩,⟨Z1200,Z2325,Z3211,Z1200⟩⟩,⟨⟨(R u65 Z129 65),(R Z1550 u78 78),(R u114 Z2593 114),Z3649⟩,⟨(R u79 Z657 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z4076⟩,⟨Z1041,Z2117,(R u121 Z2976 121),Z1041⟩,⟨Z1232,(R u14 Z2348 14),Z3295,Z1232⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2645,Z3820⟩,⟨(R u14 Z792 14),Z1958,(R Z2858 u117 117),Z4134⟩,⟨(R u85 Z1105 85),Z2181,Z3101,(R u85 Z1105 85)⟩,⟨Z1325,Z2388,Z3312,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1475 85),(R u79 Z2426 79),Z3427⟩,⟨Z469,Z1765,(R u114 Z2688 114),Z4024⟩,⟨(R u114 Z929 114),Z2025,Z2910,(R u114 Z929 114)⟩,⟨(R u85 Z1171 85),(R u100 Z2263 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1517 14),Z2486,Z3524⟩,⟨(R u12 Z521 12),(R u100 Z1848 100),Z2795,(R (R Z4055 u27 27) u91 91)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2056 100),(R u121 Z2937 121),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1213,(R u14 Z2333 14),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1213⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1574 u15 15) u27 27),Z2613,Z3665⟩,⟨(R (R u14 Z692 14) u142 142),Z1905,Z2838,Z4115⟩,⟨(R u85 Z1062 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u114 Z2980 114) 121),(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),Z2361,Z3299,(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z346 79),Z1644,Z2654,Z3854⟩,⟨(R u12 Z796 12),(R u37 Z1969 37),Z2869,Z4140⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105,(R u85 Z1109 85)⟩,⟨Z1336,(R Z2404 u15 15),Z3317,Z1336⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1501,Z2437,Z3488⟩,⟨(R u12 Z473 12),(R (R Z1788 u33 33) u36 36),(R u100 Z2692 100),Z4032⟩,⟨Z946,(R Z2034 u36 36),(R u57 Z2925 57),Z946⟩,⟨Z1189,(R u37 Z2278 37),Z3200,Z1189⟩⟩,⟨⟨(R u1 Z103 1),Z1527,(R u121 (R u114 Z2516 114) 121),Z3610⟩,⟨(R u12 Z566 12),(R u100 Z1862 100),(R Z2803 u117 117),(R (R Z4062 u27 27) u91 91)⟩,⟨Z1024,(R u57 Z2074 57),(R u121 Z2941 121),Z1024⟩,⟨Z1219,Z2340,Z3260,Z1219⟩⟩,⟨⟨(R Z164 u36 36),(R u79 Z1587 79),(R (R Z2619 u59 59) u179 179),Z3690⟩,⟨(R u79 Z772 79),(R u37 Z1910 37),Z2842,Z4122⟩,⟨(R u21 Z1078 21),Z2161,(R u121 Z3027 121),(R u21 Z1078 21)⟩,⟨Z1288,Z2372,Z3303,Z1288⟩⟩,⟨⟨Z404,Z1657,(R u114 Z2675 114),Z3901⟩,⟨(R u79 Z813 79),(R u101 Z1986 101),(R (R Z2884 u64 64) u184 184),Z4163⟩,⟨(R u21 Z1130 21),Z2218,(R u57 Z3117 57),(R u21 Z1130 21)⟩,⟨Z1340,Z2411,Z3322,Z1340⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u14 Z478 14),(R u100 Z1799 100),Z2768,Z4039⟩,⟨Z969,Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z969⟩,⟨Z1195,(R u101 Z2304 101),Z3207,Z1195⟩⟩,⟨⟨(R u65 Z117 65),Z1539,(R u114 Z2589 114),Z3632⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1868 100),Z2813,Z4069⟩,⟨Z1032,(R u121 Z2096 121),(R u121 Z2945 121),Z1032⟩,⟨Z1225,(R u14 Z2344 14),Z3291,Z1225⟩⟩,⟨⟨(R Z188 u76 76),(R u79 Z1599 79),Z2641,Z3774⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 Z1934 101),Z2852,Z4129⟩,⟨(R u21 Z1083 21),Z2167,(R u121 Z3039 121),(R u21 Z1083 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3307,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1735 u33 33) u36 36) u50 50),(R u100 Z2679 100),Z3908⟩,⟨Z897,(R u101 Z1996 101),Z2889,Z4167⟩,⟨(R u21 Z1142 21),Z2222,(R u121 Z3138 121),(R u21 Z1142 21)⟩,⟨Z1438,(R u79 Z2415 79),Z3327,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1458 21),(R u79 Z2421 79),Z3372⟩,⟨(R u14 (R u12 Z460 12) 14),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z2685 100) 114),(R (R Z4018 u27 27) u91 91)⟩,⟨(R u114 Z924 114),Z2011,Z2907,(R u114 Z924 114)⟩,⟨(R u85 Z1166 85),(R u100 Z2257 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1514 14),Z2483,Z3519⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1817 u97 97),(R u114 Z2792 114),Z4049⟩,⟨Z992,Z2051,(R u121 Z2934 121),Z992⟩,⟨Z1201,Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1201⟩⟩,⟨⟨(R u65 Z130 65),Z1553,Z2594,Z3651⟩,⟨(R u79 Z660 79),(R u101 Z1889 101),(R Z2829 u53 53),Z4077⟩,⟨(R u21 Z1044 21),Z2135,(R u121 (R u114 Z2977 114) 121),(R u21 Z1044 21)⟩,⟨Z1235,(R u14 Z2349 14),Z3296,Z1235⟩⟩,⟨⟨Z336,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2646,Z3821⟩,⟨(R u14 Z793 14),(R u37 Z1959 37),Z2859,Z4137⟩,⟨(R u85 Z1106 85),Z2188,Z3102,(R u85 Z1106 85)⟩,⟨Z1328,Z2390,Z3314,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),(R u79 Z2427 79),Z3428⟩,⟨(R u14 (R u12 Z470 12) 14),Z1782,(R u114 (R u100 Z2689 100) 114),Z4025⟩,⟨(R Z930 u81 81),Z2026,Z2911,(R Z930 u81 81)⟩,⟨Z1180,(R u100 Z2266 100),Z3186,Z1180⟩⟩,⟨⟨(R u1 Z90 1),Z1518,Z2487,Z3525⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1850 100),(R u114 Z2796 114),(R (R Z4056 u27 27) u91 91)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2064,(R u121 Z2938 121),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1214,Z2335,Z3239,Z1214⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1579 u15 15) u27 27),(R (R Z2615 u59 59) u179 179),Z3668⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 Z1906 37),Z2839,Z4117⟩,⟨(R u85 Z1066 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 (R u114 Z2981 114) 121),(R u85 Z1066 85)⟩,⟨(R u121 Z1271 121),Z2366,Z3300,(R u121 Z1271 121)⟩⟩,⟨⟨Z372,Z1654,Z2656,Z3866⟩,⟨Z797,(R u37 Z1970 37),Z2875,Z4150⟩,⟨(R u85 Z1110 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3106 57),(R u85 Z1110 85)⟩,⟨Z1337,(R Z2406 u15 15),Z3318,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u14 Z1503 14),Z2439,Z3489⟩,⟨(R u12 Z474 12),(R u100 Z1796 100),(R u100 Z2693 100),Z4033⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z2042 100),(R u57 Z2926 57),(R (R Z957 u17 17) u27 27)⟩,⟨Z1190,(R u37 Z2281 37),Z3204,Z1190⟩⟩,⟨⟨(R u1 Z104 1),Z1530,(R u114 Z2580 114),Z3611⟩,⟨(R u12 Z576 12),(R u100 Z1865 100),Z2806,(R (R Z4063 u27 27) u91 91)⟩,⟨Z1026,(R u57 Z2076 57),(R u121 Z2942 121),Z1026⟩,⟨Z1221,Z2341,Z3261,Z1221⟩⟩,⟨⟨(R u100 Z177 100),Z1588,Z2630,Z3752⟩,⟨(R u79 Z774 79),(R u37 Z1911 37),Z2849,Z4123⟩,⟨(R u21 Z1080 21),Z2164,(R u121 Z3028 121),(R u21 Z1080 21)⟩,⟨Z1305,(R Z2377 u78 78),Z3304,Z1305⟩⟩,⟨⟨(R u1 Z408 1),Z1658,(R u114 (R u100 Z2676 100) 114),(R (R Z3902 u27 27) u91 91)⟩,⟨Z823,(R u101 Z1987 101),(R (R Z2885 u64 64) u184 184),Z4164⟩,⟨(R u21 Z1131 21),Z2219,(R u57 Z3118 57),(R u21 Z1131 21)⟩,⟨Z1431,(R u79 Z2412 79),Z3323,Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u14 Z1510 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨Z479,(R u100 Z1800 100),(R (R Z2776 u50 50) u53 53),Z4041⟩,⟨Z972,Z2047,(R u121 Z2930 121),Z972⟩,⟨Z1196,(R u101 Z2310 101),Z3208,Z1196⟩⟩,⟨⟨(R u65 Z118 65),Z1541,(R u114 Z2590 114),Z3639⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z1869 100),Z2814,Z4070⟩,⟨Z1037,(R u121 Z2100 121),(R u121 Z2973 121),Z1037⟩,⟨Z1226,(R u14 Z2345 14),Z3292,Z1226⟩⟩,⟨⟨(R Z270 u5 5),Z1606,Z2642,Z3810⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 Z1936 101),(R Z2853 u117 117),Z4130⟩,⟨(R u21 Z1085 21),Z2168,Z3052,(R u21 Z1085 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2383,Z3308,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z440 65),(R u100 Z1749 100),(R u100 Z2681 100),Z3909⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1997 101),Z2899,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1144 21),(R u100 Z2251 100),(R u121 Z3143 121),(R u21 Z1144 21)⟩,⟨(R (R Z1441 u76 76) u91 91),Z2416,Z3328,(R (R Z1441 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1461 21),(R u79 Z2424 79),Z3375⟩,⟨(R u12 Z462 12),(R u114 Z1755 114),(R u114 Z2686 114),Z4019⟩,⟨(R u114 Z925 114),Z2019,Z2908,(R u114 Z925 114)⟩,⟨(R u85 Z1168 85),(R u100 Z2260 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1515,Z2484,Z3521⟩,⟨Z512,(R u100 Z1845 100),Z2793,(R (R Z4050 u27 27) u91 91)⟩,⟨Z1001,(R u100 Z2054 100),(R u121 Z2935 121),Z1001⟩,⟨Z1202,Z2330,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1202⟩⟩,⟨⟨Z139,Z1557,Z2600,Z3661⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1895 101),(R Z2830 u53 53),Z4078⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1242 57),Z2356,Z3297,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2647,Z3823⟩,⟨(R u12 Z794 12),(R u37 Z1960 37),Z2860,Z4138⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3103,(R u85 Z1107 85)⟩,⟨Z1331,Z2394,Z3315,Z1331⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1496,(R u79 Z2428 79),Z3430⟩,⟨(R u14 (R u12 Z471 12) 14),Z1785,(R u100 Z2690 100),Z4027⟩,⟨Z936,Z2031,(R u57 Z2923 57),Z936⟩,⟨Z1182,(R Z2272 u76 76),Z3198,Z1182⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1519 14),Z2488,Z3547⟩,⟨(R u79 Z551 79),(R u100 Z1851 100),(R u114 Z2797 114),(R (R Z4058 u27 27) u91 91)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2067 57),(R u121 Z2939 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1216,(R u14 Z2336 14),Z3258,Z1216⟩⟩,⟨⟨(R u12 Z155 12),(R u79 Z1582 79),(R (R Z2616 u59 59) u179 179),Z3670⟩,⟨(R u79 Z751 79),(R u37 Z1907 37),Z2840,Z4120⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2148,(R u121 Z2982 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1280 121),Z2367,Z3301,(R u121 Z1280 121)⟩⟩,⟨⟨Z401,Z1655,Z2665,Z3868⟩,⟨(R u79 Z811 79),(R u37 Z1972 37),(R (R Z2880 u64 64) u184 184),Z4152⟩,⟨(R u85 Z1111 85),Z2213,(R u57 Z3111 57),(R u85 Z1111 85)⟩,⟨Z1338,(R Z2408 u15 15),Z3319,Z1338⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1504,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u12 Z475 12),(R u100 Z1797 100),Z2753,(R (R Z4034 u27 27) u91 91)⟩,⟨(R (R Z962 u17 17) u27 27),(R u100 Z2043 100),(R u57 Z2927 57),(R (R Z962 u17 17) u27 27)⟩,⟨Z1191,(R u37 Z2284 37),Z3205,Z1191⟩⟩,⟨⟨(R u65 Z115 65),Z1533,(R u114 Z2586 114),Z3612⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1866 100),Z2811,(R (R Z4064 u27 27) u91 91)⟩,⟨Z1027,(R u57 Z2080 57),(R u121 Z2943 121),Z1027⟩,⟨Z1222,(R u14 Z2342 14),Z3262,Z1222⟩⟩,⟨⟨(R u100 Z183 100),(R u79 Z1589 79),Z2636,Z3756⟩,⟨(R u79 Z775 79),(R u101 Z1932 101),Z2850,Z4124⟩,⟨(R u21 Z1081 21),Z2165,(R u121 Z3036 121),(R u21 Z1081 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2379 u78 78),Z3305,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z421 1),Z1712,(R u114 Z2677 114),Z3903⟩,⟨Z883,(R u101 Z1988 101),Z2887,Z4165⟩,⟨(R u21 Z1133 21),Z2220,(R u121 Z3132 121),(R u21 Z1133 21)⟩,⟨Z1433,Z2413,Z3325,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1511,Z2464,Z3501⟩,⟨Z495,(R u100 Z1801 100),(R (R Z2778 u50 50) u53 53),Z4043⟩,⟨(R (R Z983 u81 81) u91 91),(R u100 Z2048 100),(R u121 Z2931 121),(R (R Z983 u81 81) u91 91)⟩,⟨Z1197,(R u101 Z2311 101),Z3209,Z1197⟩⟩,⟨⟨(R u65 Z127 65),Z1544,(R u114 Z2591 114),Z3644⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1870 100),Z2815,Z4072⟩,⟨Z1038,(R u121 Z2102 121),(R u121 (R u114 Z2974 114) 121),Z1038⟩,⟨Z1227,Z2346,Z3293,Z1227⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1608,Z2643,Z3816⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 Z1937 101),(R Z2855 u117 117),Z4131⟩,⟨(R u85 Z1103 85),Z2169,Z3099,(R u85 Z1103 85)⟩,⟨Z1317,Z2385,Z3309,Z1317⟩⟩,⟨⟨(R u65 Z443 65),(R u114 (R u100 Z1750 100) 114),Z2682,Z3916⟩,⟨Z920,(R u101 Z1998 101),Z2900,Z920⟩,⟨(R u85 Z1156 85),Z2252,(R u121 Z3144 121),(R u85 Z1156 85)⟩,⟨(R (R Z1444 u76 76) u91 91),(R u79 Z2417 79),Z3351,(R (R Z1444 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1462 21),Z2425,Z3422⟩,⟨(R u12 Z463 12),(R u114 Z1758 114),(R u114 (R u100 Z2687 100) 114),Z4023⟩,⟨(R u114 Z927 114),Z2020,Z2909,(R u114 Z927 114)⟩,⟨(R u85 Z1170 85),Z2261,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1516 14),Z2485,Z3522⟩,⟨(R u12 Z516 12),(R u100 Z1846 100),Z2794,(R (R Z4054 u27 27) u91 91)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2055 100),(R u121 Z2936 121),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1205,Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1205⟩⟩,⟨⟨Z141,Z1562,Z2606,Z3663⟩,⟨(R u14 Z687 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2837,Z4114⟩,⟨(R u85 Z1060 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2979 121),(R u85 Z1060 85)⟩,⟨(R u57 Z1245 57),Z2358,Z3298,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2652,Z3825⟩,⟨(R u12 Z795 12),(R u37 Z1961 37),Z2863,Z4139⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3104,(R u85 Z1108 85)⟩,⟨Z1335,Z2399,Z3316,Z1335⟩⟩⟩,⟨⟨⟨Z35,Z1500,Z2435,Z3445⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1787 u33 33) u36 36),Z2691,Z4030⟩,⟨Z943,(R Z2033 u36 36),(R u57 Z2924 57),Z943⟩,⟨Z1187,Z2276,Z3199,Z1187⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1520 14),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3608⟩,⟨(R u79 Z556 79),(R u100 Z1859 100),(R u114 Z2798 114),(R (R Z4061 u27 27) u91 91)⟩,⟨Z1017,(R u57 Z2070 57),(R u121 Z2940 121),Z1017⟩,⟨Z1217,(R u14 Z2339 14),Z3259,Z1217⟩⟩,⟨⟨(R u12 Z158 12),Z1583,(R (R Z2618 u59 59) u179 179),Z3689⟩,⟨(R u79 Z756 79),(R u37 Z1908 37),Z2841,Z4121⟩,⟨(R u21 Z1077 21),Z2156,(R u121 Z3026 121),(R u21 Z1077 21)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2369,Z3302,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z403,Z1656,(R u114 Z2674 114),Z3900⟩,⟨(R u79 Z812 79),(R u101 Z1985 101),(R (R Z2881 u64 64) u184 184),Z4153⟩,⟨Z1129,Z2217,(R u57 Z3112 57),Z1129⟩,⟨Z1339,Z2409,Z3321,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u14 Z1506 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u14 Z477 14),(R u100 Z1798 100),Z2767,Z4035⟩,⟨Z968,(R u100 Z2044 100),(R u57 Z2928 57),Z968⟩,⟨Z1193,(R u37 Z2287 37),Z3206,Z1193⟩⟩,⟨⟨(R u65 Z116 65),Z1537,(R u114 Z2588 114),Z3613⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1867 100),Z2812,Z4068⟩,⟨Z1029,(R u121 Z2093 121),(R u121 Z2944 121),Z1029⟩,⟨Z1223,Z2343,Z3263,Z1223⟩⟩,⟨⟨(R u100 Z186 100),(R u79 Z1595 79),Z2639,Z3773⟩,⟨Z777,(R u101 Z1933 101),Z2851,Z4126⟩,⟨(R u21 Z1082 21),Z2166,(R u121 Z3037 121),(R u21 Z1082 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2380 u78 78),Z3306,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z434 65),Z1730,Z2678,Z3907⟩,⟨Z894,(R u101 Z1995 101),Z2888,Z4166⟩,⟨(R u21 Z1140 21),Z2221,(R u121 Z3137 121),(R u21 Z1140 21)⟩,⟨Z1435,Z2414,Z3326,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u14 Z1512 14),Z2477,Z3506⟩,⟨Z505,Z1808,(R u114 Z2790 114),Z4046⟩,⟨(R (R Z988 u81 81) u91 91),(R u100 Z2049 100),(R u121 Z2932 121),(R (R Z988 u81 81) u91 91)⟩,⟨Z1199,(R u101 Z2316 101),Z3210,Z1199⟩⟩,⟨⟨(R u65 Z128 65),(R Z1547 u78 78),(R u114 Z2592 114),Z3645⟩,⟨(R u79 Z656 79),(R u37 Z1879 37),Z2823,Z4075⟩,⟨Z1040,(R u121 Z2106 121),(R u121 Z2975 121),Z1040⟩,⟨Z1228,(R u14 Z2347 14),Z3294,Z1228⟩⟩,⟨⟨(R u79 Z334 79),Z1609,Z2644,Z3817⟩,⟨(R u14 Z791 14),(R u101 Z1939 101),(R Z2856 u117 117),Z4132⟩,⟨(R u85 Z1104 85),Z2170,Z3100,(R u85 Z1104 85)⟩,⟨Z1322,Z2387,Z3310,Z1322⟩⟩,⟨⟨(R u65 Z446 65),(R u114 (R u100 Z1752 100) 114),(R u100 Z2683 100),Z3917⟩,⟨(R u114 Z922 114),(R u101 Z2000 101),Z2901,(R u114 Z922 114)⟩,⟨(R u85 Z1157 85),(R u100 Z2254 100),(R u121 Z3150 121),(R u85 Z1157 85)⟩,⟨(R (R Z1445 u76 76) u91 91),(R u79 Z2418 79),Z3352,(R (R Z1445 u76 76) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
