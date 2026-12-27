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
private def s2595268 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228276263) (lf 105181121531399715726917660) (lf 3162451)) (node (lf 1543675923) (lf 35738356260913) (lf 60480052543558) (lf 1597603)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 2056371) (lf 17047249022)) (node (lf 7315234853) (lf 14295916691) (lf 3227907) (lf 7315234853))) (node (node (lf 2483101701) (lf 12819341499) (lf 53332690001999) (lf 3342691)) (node (lf 5704425477) (lf 141300197695665) (lf 62129722466349) (lf 14227767336)) (node (lf 811043) (lf 7315497029) (lf 8523833403) (lf 15033221216)) (node (lf 7449468967) (lf 1761367) (lf 3195173) (lf 7449468967))) (node (node (lf 4764803079) (lf 68723570810925) (lf 17114603743) (lf 10939924496)) (node (lf 5838659603) (lf 1859779) (lf 110620845065368920025317422) (lf 12080472116)) (node (lf 56627600613383) (lf 14027448519) (lf 9445872513900345131228) (lf 17047576702)) (node (lf 62125695672337) (lf 15101272279) (lf 3178801) (lf 62125695672337))) (node (node (lf 9731956871) (lf 4362592315) (lf 53332488618016) (lf 548892)) (node (lf 18143888236565) (lf 12027736546106338197510) (lf 1007699) (lf 14227767363)) (node (lf 483375) (lf 15101206735) (lf 9445881521099734106302) (lf 483375)) (node (lf 483379) (lf 1810525) (lf 3342661) (lf 483379)))) (node (node (node (lf 1106053) (lf 4161159190) (lf 139103322218715) (lf 3178845)) (node (lf 10403111059) (lf 35738289143840) (lf 1925227) (lf 835619)) (node (lf 4362346513) (lf 1925325) (lf 2072821) (lf 14227955796)) (node (lf 12685025453) (lf 51132995510293) (lf 3326211) (lf 12685025453))) (node (node (lf 4630683653) (lf 35738222026781) (lf 69825364418639) (lf 3309933)) (node (lf 46732801122309) (lf 9445602264933595545760) (lf 16980484301) (lf 876584)) (node (lf 1351717) (lf 15906513101) (lf 16980598971) (lf 138553498501216)) (node (lf 12819243183) (lf 51682885648406) (lf 3326245) (lf 12819243183))) (node (node (lf 10134560903) (lf 95509714830349899919687724) (lf 140202699579599) (lf 13087408144)) (node (lf 2214780949) (lf 1679557) (lf 139654017663150) (lf 139650057355316)) (node (lf 88859811084653856798556166) (lf 16040845519) (lf 9335178535360133824700) (lf 88859811084653856798556166)) (node (lf 62126769446929) (lf 6241869907) (lf 3326257) (lf 62126769446929))) (node (node (lf 13892706439) (lf 69823350956079) (lf 9445746397716005191888) (lf 15033171996)) (node (lf 51131384602653) (lf 1712327) (lf 679987) (lf 15033172035)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 9408965512754617893054) (lf 10994736881380318609442)) (node (lf 33538661720085) (lf 68725718605909) (lf 3342663) (lf 33538661720085)))) (node (node (node (lf 1335431) (lf 1573049) (lf 139103322218701) (lf 3211615)) (node (lf 3556941843) (lf 141300197744829) (lf 1007723) (lf 917539)) (node (lf 10625756967207516209168) (lf 1794243) (lf 2007221) (lf 139652204838996)) (node (lf 12684992653) (lf 50583239688212) (lf 3277077) (lf 12684992653))) (node (node (lf 11074084997) (lf 68723570860061) (lf 123710025195735) (lf 3244399)) (node (lf 98966046916740) (lf 1597507) (lf 1957999) (lf 17046683688)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 68727732019261) (lf 917606)) (node (lf 1450033) (lf 9076798002144061571270) (lf 3309863) (lf 1450033))) (node (node (lf 2751537159) (lf 139101174472891) (lf 1843297) (lf 9664512016)) (node (lf 2147663892) (lf 14295867589) (lf 62129856716849) (lf 117660629778496)) (node (lf 26391030841380) (lf 62128917192783) (lf 69827243663423) (lf 26391030841380)) (node (lf 106114751783057) (lf 4501428942933745877018) (lf 3326269) (lf 106114751783057))) (node (node (lf 44533509398537) (lf 12953575611) (lf 9445746397715736690848) (lf 917532)) (node (lf 10805797015) (lf 1777801) (lf 2007267) (lf 1925187)) (node (lf 1433763) (lf 5839167571) (lf 141304224555201) (lf 1433763)) (node (lf 32988905898004) (lf 68725987057741) (lf 3260747) (lf 32988905898004)))) (node (node (node (lf 873787397950718084) (lf 8254890043) (lf 1135028616763703500) (lf 3342687)) (node (lf 1946329093) (lf 106115557171377) (lf 2056427) (lf 12080021544)) (node (lf 123708011454609) (lf 5436448837) (lf 8523849851) (lf 15772336214)) (node (lf 4228259887) (lf 9003002018649834406036) (lf 3244321) (lf 4228259887))) (node (node (lf 13221666949) (lf 35738221912093) (lf 140202833862871) (lf 3252619)) (node (lf 5838659603) (lf 811075) (lf 69826572574799) (lf 116560312827956)) (node (lf 3154452519) (lf 7449747535) (lf 68727664771132) (lf 1925232)) (node (lf 62125695688721) (lf 9076798002144061472918) (lf 3244331) (lf 62125695688721))) (node (node (lf 9740061023700435124228) (lf 139101174472877) (lf 53332555735073) (lf 1335324)) (node (lf 1270046982634954770) (lf 1630279) (lf 508967238280806448) (lf 15772155968)) (node (lf 385069) (lf 62128917192721) (lf 69827176546366) (lf 385069)) (node (lf 1466419) (lf 14832853147) (lf 3350935) (lf 1466419))) (node (node (lf 7674638256168252850316) (lf 17114341567) (lf 15906414757) (lf 1335336)) (node (lf 999903581619536014) (lf 876621) (lf 2023635) (lf 1597552)) (node (lf 3288703013) (lf 5839151123) (lf 141304157438144) (lf 3288703013)) (node (lf 9002857885867424759956) (lf 68725718556701) (lf 3211601) (lf 9002857885867424759956))))) (node (node (node (node (lf 155653) (lf 4228276247) (lf 105181121517887267174711324) (lf 3277139)) (node (lf 3025491222364862709779) (lf 35738356260897) (lf 60480052543526) (lf 14228414548)) (node (lf 35736342732817) (lf 1695949) (lf 1859795) (lf 117661971955796)) (node (lf 7315365933) (lf 14698602707) (lf 3252619) (lf 7315365933))) (node (node (lf 4630585349) (lf 12819325083) (lf 69825498701911) (lf 3178861)) (node (lf 5704687637) (lf 141300197695649) (lf 13429788193594314407980) (lf 14362001448)) (node (lf 1351843) (lf 7315628109) (lf 8255135803) (lf 15033262176)) (node (lf 4228243471) (lf 52232641470535) (lf 3227941) (lf 4228243471))) (node (node (lf 2617434119) (lf 68723570810909) (lf 140202699612375) (lf 9664004112)) (node (lf 5838659591) (lf 1613893) (lf 110621361578709332567638062) (lf 15772057652)) (node (lf 3154436103) (lf 14966989007) (lf 9445872513900345131196) (lf 16912449648)) (node (lf 35737416572945) (lf 15101272277) (lf 3211569) (lf 35737416572945))) (node (node (lf 11745239183) (lf 69823350956091) (lf 123710025212121) (lf 1597468)) (node (lf 33537319477275) (lf 14430101703) (lf 1007667) (lf 14228676692)) (node (lf 876591) (lf 14027448465) (lf 9445881521099733975230) (lf 876591)) (node (lf 417811) (lf 53332555817045) (lf 3211591) (lf 417811)))) (node (node (node (lf 1335429) (lf 3355754518) (lf 139103053766869) (lf 3277149)) (node (lf 14161240211) (lf 35738289045536) (lf 893035) (lf 1335398)) (node (lf 6509830161) (lf 1695939) (lf 16980549845) (lf 15772319828)) (node (lf 11879686285) (lf 50583239802948) (lf 3350935) (lf 11879686285))) (node (node (lf 4630814725) (lf 68723839311931) (lf 12913153249393756520526) (lf 3342701)) (node (lf 83418980840616371454885892) (lf 9445602264933595480224) (lf 16980484269) (lf 1925160)) (node (lf 29140078370853) (lf 14832738501) (lf 17114816731) (lf 139653010145376)) (node (lf 16040468655) (lf 47834259308566) (lf 3211559) (lf 16040468655))) (node (node (lf 13355786375) (lf 95509714830349899919622172) (lf 14967038159) (lf 116557896908816)) (node (lf 1543675913) (lf 1745093) (lf 131407344681134) (lf 12885450816)) (node (lf 26940786663461) (lf 16040714383) (lf 9445872510601273245884) (lf 26940786663461)) (node (lf 91880723694654925561987088) (lf 8255152219) (lf 3178813) (lf 91880723694654925561987088))) (node (node (lf 13892968591) (lf 8523341883) (lf 8302034753247350751392) (lf 835612)) (node (lf 2213753419977885646860) (lf 1630345) (lf 67076786634802) (lf 15033983072)) (node (lf 1433773) (lf 123709085556881) (lf 141304359002337) (lf 1433773)) (node (lf 32988906012708) (lf 53332555767885) (lf 3162443) (lf 32988906012708)))) (node (node (node (lf 1597575) (lf 1531963) (lf 139103053717709) (lf 3244383)) (node (lf 5704425491) (lf 106115691389105) (lf 1941739) (lf 1335408)) (node (lf 12953329809) (lf 1925339) (lf 16443416757) (lf 123159664394326)) (node (lf 15906349229) (lf 121510330671253) (lf 3244315) (lf 15906349229))) (node (node (lf 10000375941) (lf 35738221977645) (lf 140202833862875) (lf 3285391)) (node (lf 116558232961156) (lf 565315) (lf 69826572574823) (lf 105565196386356)) (node (lf 12148121765) (lf 1695823) (lf 68726792364093) (lf 16912449638)) (node (lf 35737416622121) (lf 8191327264458147414166) (lf 3326247) (lf 35737416622121))) (node (node (lf 1140924421) (lf 139100906021045) (lf 53332690051153) (lf 15771762704)) (node (lf 1476558856) (lf 117111747289221) (lf 62129722499121) (lf 123158187999296)) (node (lf 22542538801160) (lf 53331750412305) (lf 69827243532351) (lf 22542538801160)) (node (lf 106114751766673) (lf 14967087323) (lf 3211583) (lf 106114751766673))) (node (node (lf 44533509529617) (lf 140200686117051) (lf 9445746396616225063072) (lf 16912449564)) (node (lf 12819112087) (lf 972891882010476680) (lf 2007251) (lf 1597547)) (node (lf 1532079) (lf 6107603027) (lf 141304291885280) (lf 1532079)) (node (lf 103915996881045) (lf 53332555702301) (lf 3293515) (lf 103915996881045)))) (node (node (node (lf 1089541) (lf 4228341787) (lf 1826911) (lf 3162467)) (node (lf 3557007381) (lf 141300197728433) (lf 1941613) (lf 12885426216)) (node (lf 303139) (lf 6241787981) (lf 8389615707) (lf 14362214486)) (node (lf 7449485359) (lf 9002984002601856041108) (lf 3293473) (lf 7449485359))) (node (node (lf 13221798021) (lf 68723839311917) (lf 15101321431) (lf 3187075)) (node (lf 188423) (lf 1614019) (lf 69826572574767) (lf 117659824472116)) (node (lf 56628003282983) (lf 6375989319) (lf 68726725247036) (lf 16912449643)) (node (lf 35737416605737) (lf 9076798001593970114710) (lf 3260715) (lf 35737416605737))) (node (node (lf 9731907717) (lf 139100905971885) (lf 53332622934096) (lf 327708)) (node (lf 1270064574820999186) (lf 56630687948871) (lf 62129789599792) (lf 12885819456)) (node (lf 368675) (lf 12396644407632502292496) (lf 69827176415294) (lf 368675)) (node (lf 434227) (lf 14967070875) (lf 3178821) (lf 434227))) (node (node (lf 7674638256168252850312) (lf 17114325179) (lf 1099008066618687652) (lf 12080930868)) (node (lf 1318945) (lf 745551) (lf 2023603) (lf 16912449603)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 3162371) (lf 4094042157)) (node (lf 9002839869819446395028) (lf 68725718491165) (lf 3244369) (lf 9002839869819446395028))))) (node (node (node (node (lf 286727) (lf 4228177943) (lf 105181121531399715324264476) (lf 3293523)) (node (lf 10134659219) (lf 35738221944865) (lf 56631426072614) (lf 14362632278)) (node (lf 53328528777233) (lf 1679555) (lf 1728691) (lf 123159530176596)) (node (lf 7315234829) (lf 14430134419) (lf 3260675) (lf 7315234829))) (node (node (lf 2483134469) (lf 1548349) (lf 69825498701903) (lf 3195245)) (node (lf 29139004465157) (lf 7121298999747529801888) (lf 13429734148749316948012) (lf 15033172008)) (node (lf 1466531) (lf 3984911095072614285324) (lf 17114833147) (lf 15772418144)) (node (lf 7449600047) (lf 52232641372183) (lf 3260709) (lf 7449600047))) (node (node (lf 4764917767) (lf 68723570745373) (lf 14967070935) (lf 98965710602256)) (node (lf 14429642899) (lf 1459208065340948484) (lf 110621361574202983892762670) (lf 12080513076)) (node (lf 6912598055) (lf 16040730831) (lf 9445872513900345000124) (lf 17046683760)) (node (lf 62126769446953) (lf 1794139) (lf 3244337) (lf 62126769446953))) (node (node (lf 13892722831) (lf 4362592303) (lf 123709890961617) (lf 14227767324)) (node (lf 33537319477269) (lf 13893165191) (lf 811091) (lf 14362001475)) (node (lf 483363) (lf 123709085573265) (lf 9445881521099197104318) (lf 483363)) (node (lf 12148170899) (lf 68725987057755) (lf 3227975) (lf 12148170899)))) (node (node (node (lf 1597573) (lf 4161060886) (lf 123709890928845) (lf 3293533)) (node (lf 1220629) (lf 35738154827808) (lf 909419) (lf 1335403)) (node (lf 6510092321) (lf 1794255) (lf 16980549813) (lf 14227996756)) (node (lf 15906250925) (lf 50583239802900) (lf 3178761) (lf 15906250925))) (node (node (lf 9463472261) (lf 33539064504349) (lf 12913288357932669026382) (lf 3162479)) (node (lf 117110136283283) (lf 9445602264933327044768) (lf 15906480301) (lf 917544)) (node (lf 29139809902597) (lf 15906611405) (lf 17114816699) (lf 876646)) (node (lf 16040583343) (lf 51682885550102) (lf 3227943) (lf 16040583343))) (node (node (lf 13355901063) (lf 95509714816837451367415836) (lf 17114587351) (lf 117657408552976)) (node (lf 2214780937) (lf 14295801989) (lf 62129856946257) (lf 13087801408)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 2089087) (lf 22542605918217)) (node (lf 91882494582086001678942224) (lf 6376087635) (lf 3277117) (lf 91882494582086001678942224))) (node (node (lf 1187857) (lf 8523341871) (lf 9445746397716005191840) (lf 876572)) (node (lf 3394471143134332141580) (lf 1777861) (lf 2023669) (lf 835651)) (node (lf 1417379) (lf 15101206673) (lf 141304359002305) (lf 1417379)) (node (lf 32988906012692) (lf 68725987057749) (lf 3195211) (lf 32988906012692)))) (node (node (node (lf 1335443) (lf 4228358203) (lf 1008927827197329612) (lf 3293535)) (node (lf 29139004465171) (lf 141300197744825) (lf 1958123) (lf 16912769148)) (node (lf 15100813457) (lf 1053962173398220994) (lf 17114783959) (lf 14362132566)) (node (lf 1433647) (lf 9003002018649834406084) (lf 3277083) (lf 1433647))) (node (node (lf 11074117765) (lf 35738221977629) (lf 15101321435) (lf 3309935)) (node (lf 1237015) (lf 581699) (lf 62129856897103) (lf 12080144436)) (node (lf 12148056197) (lf 5436465223) (lf 68727664902236) (lf 17046683750)) (node (lf 62125695688745) (lf 9076798002144061571222) (lf 3162411) (lf 62125695688745))) (node (node (lf 2751537157) (lf 106115557138605) (lf 53332690051105) (lf 9664593936)) (node (lf 2147663880) (lf 13758931077) (lf 62129789829200) (lf 12885737536)) (node (lf 26391030841352) (lf 62128917192781) (lf 69826438225983) (lf 26391030841352)) (node (lf 105564995961004) (lf 14832853203) (lf 3277119) (lf 105564995961004))) (node (node (lf 7674566190327676371080) (lf 12953575599) (lf 1859683) (lf 17046683676)) (node (lf 999887088542466190) (lf 647245) (lf 2007219) (lf 1925315)) (node (lf 1925295) (lf 5704933395) (lf 141304291885248) (lf 1925295)) (node (lf 6936804533563976614036) (lf 68725987057693) (lf 3342667) (lf 6936804533563976614036)))) (node (node (node (lf 872488965) (lf 8254906427) (lf 53332690034775) (lf 3195235)) (node (lf 5704491029) (lf 141300197728417) (lf 68727060930637) (lf 548904)) (node (lf 319523) (lf 7315529805) (lf 8389615675) (lf 138552827412566)) (node (lf 4228243495) (lf 9003002017000365523092) (lf 3326241) (lf 4228243495))) (node (node (lf 1543577607) (lf 68723839311901) (lf 140202833862863) (lf 3219847)) (node (lf 5838659591) (lf 1630403) (lf 69826438291535) (lf 123157382692916)) (node (lf 2751782919) (lf 7449731143) (lf 141304224653533) (lf 16913358972)) (node (lf 62125695672361) (lf 123709622509781) (lf 3309867) (lf 62125695672361))) (node (node (lf 9887797121270329483268) (lf 864795044787683500) (lf 53332622934048) (lf 12080021532)) (node (lf 1270064576834265106) (lf 56630687883271) (lf 62129655382064) (lf 138551351017536)) (node (lf 876589) (lf 12396716465226540220432) (lf 69826371108926) (lf 876589)) (node (lf 3959857203) (lf 14698569883) (lf 3227973) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 17114325167) (lf 61029808365607) (lf 12886237248)) (node (lf 2214830097) (lf 876623) (lf 2056419) (lf 16913031292)) (node (lf 7315267629) (lf 14430150867) (lf 3187075) (lf 7315267629)) (node (lf 9002857884217955877012) (lf 105180088500219139439820828) (lf 3293521) (lf 9002857884217955877012))))) (node (node (node (node (lf 9518817198302440767492) (lf 4161159206) (lf 123709890978005) (lf 3342675)) (node (lf 10403094675) (lf 35738289143856) (lf 60480052314150) (lf 15033720928)) (node (lf 53330676293661) (lf 1794253) (lf 9224480056518695862450) (lf 14227914836)) (node (lf 11879686309) (lf 1744981) (lf 3293443) (lf 11879686309))) (node (node (lf 2483200005) (lf 35738222026805) (lf 69825364451415) (lf 3260781)) (node (lf 46732801187861) (lf 9445602264933595545776) (lf 13429788191944845393964) (lf 835624)) (node (lf 1859747) (lf 14832771277) (lf 16980599003) (lf 15033303136)) (node (lf 4058562945784431820814) (lf 51682885648454) (lf 3309861) (lf 4058562945784431820814))) (node (node (lf 4765048839) (lf 95507501207548606221221916) (lf 17114587355) (lf 105562780467216)) (node (lf 14429642887) (lf 14295867589) (lf 140203773255855) (lf 138550545711156)) (node (lf 6912532487) (lf 16040714439) (lf 9445872513899808129212) (lf 139654889193596)) (node (lf 62125695639569) (lf 6376104027) (lf 3309873) (lf 62125695639569))) (node (node (lf 113811198713999) (lf 8523358271) (lf 141302345474265) (lf 14362001436)) (node (lf 51129505521685) (lf 14430036103) (lf 811059) (lf 14362894422)) (node (lf 876603) (lf 15101206733) (lf 9445881518900173848766) (lf 876603)) (node (lf 1482805) (lf 53332555816989) (lf 3293511) (lf 1482805)))) (node (node (node (lf 1204359) (lf 1515700) (lf 139103322218709) (lf 3342685)) (node (lf 1946329107) (lf 106115691421873) (lf 876643) (lf 1925283)) (node (lf 53330676293649) (lf 1925327) (lf 2007253) (lf 138552693194836)) (node (lf 11611185293) (lf 46734747664404) (lf 3178765) (lf 11611185293))) (node (node (lf 10000343173) (lf 68723570860085) (lf 12913288357382577635406) (lf 3211631)) (node (lf 117110136283269) (lf 9445602263833815416992) (lf 1135037413930401964) (lf 16912449576)) (node (lf 10773096719422698307588) (lf 14832738445) (lf 2072701) (lf 1925222)) (node (lf 16040452239) (lf 423386199232135190) (lf 3260711) (lf 16040452239))) (node (node (lf 1122313) (lf 106115557187765) (lf 17114587343) (lf 123154966773776)) (node (lf 2214764553) (lf 1613957) (lf 62129856946225) (lf 116561118134336)) (node (lf 26940786663433) (lf 1712209) (lf 69827243663455) (lf 26940786663433)) (node (lf 91882494649641645491191824) (lf 8255168603) (lf 3309885) (lf 91882494649641645491191824))) (node (node (lf 26940249612297) (lf 11732696719620923932718) (lf 9445746397716005126304) (lf 1925148)) (node (lf 3394471143134332092428) (lf 1777873) (lf 2056437) (lf 1597542)) (node (lf 1925293) (lf 1728595) (lf 141304358772929) (lf 1925293)) (node (lf 29140413874196) (lf 53332555767837) (lf 3244363) (lf 29140413874196)))) (node (node (node (lf 1597587) (lf 4094124083) (lf 1135030266232520908) (lf 3318163)) (node (lf 46732801122323) (lf 141300197744817) (lf 1925347) (lf 17046986878)) (node (lf 15101075617) (lf 1679437) (lf 2056315) (lf 14362173526)) (node (lf 3288719399) (lf 8117540287063797563540) (lf 3293467) (lf 3288719399))) (node (node (lf 11074183301) (lf 68723839311925) (lf 123710025162959) (lf 3342703)) (node (lf 188435) (lf 680003) (lf 62129856897071) (lf 13087703092)) (node (lf 810742502000967812) (lf 6376005711) (lf 68727664902204) (lf 917611)) (node (lf 62126769446959) (lf 9076770979996205891734) (lf 3195179) (lf 62126769446959))) (node (node (lf 2751602697) (lf 139101174472885) (lf 53332689952801) (lf 139647641436176)) (node (lf 2147647496) (lf 14295801989) (lf 62129789829168) (lf 12885778496)) (node (lf 26391030824968) (lf 53331750395921) (lf 69827176546398) (lf 26391030824968)) (node (lf 97318457409680) (lf 16846135515) (lf 3326271) (lf 97318457409680))) (node (node (lf 7674638247921714299016) (lf 140200686117039) (lf 13060772241828601151522) (lf 327715)) (node (lf 999903581619568782) (lf 745549) (lf 2056439) (lf 917571)) (node (lf 1053944579064430754) (lf 6107619411) (lf 141304291655872) (lf 1053944579064430754)) (node (lf 9002857885867424759972) (lf 68725718556749) (lf 3178833) (lf 9002857885867424759972)))) (node (node (node (lf 1409359877) (lf 4501284810151336230938) (lf 69825498701915) (lf 3309923)) (node (lf 3556941829) (lf 106115288670369) (lf 68727060930605) (lf 1597480)) (node (lf 417827) (lf 6241755205) (lf 8523833435) (lf 139652339056726)) (node (lf 3154436111) (lf 9003002018649834291348) (lf 3178789) (lf 3154436111))) (node (node (lf 2617319431) (lf 33538661785629) (lf 15101321423) (lf 9663905808)) (node (lf 712727) (lf 1728707) (lf 69826438291503) (lf 12080431156)) (node (lf 6912548903) (lf 7449862223) (lf 139104127525053) (lf 17046683755)) (node (lf 62126769446957) (lf 14564384981) (lf 3326251) (lf 62126769446957))) (node (node (lf 112161729912964) (lf 1564735) (lf 53332622835744) (lf 12885426204)) (node (lf 119859250946194) (lf 12027664488512300269574) (lf 1007715) (lf 139650862661696)) (node (lf 385059) (lf 12396716473473078771728) (lf 9445881521099734106334) (lf 385059)) (node (lf 3557187603) (lf 9224371956933029675162) (lf 3293509) (lf 3557187603))) (node (node (lf 1204243) (lf 1581121) (lf 56631493189671) (lf 1335363)) (node (lf 4362346525) (lf 876635) (lf 2056403) (lf 17046683715)) (node (lf 4094009381) (lf 14698586323) (lf 3195139) (lf 4094009381)) (node (lf 9002857885867424645268) (lf 105181121531399715726983196) (lf 3342673) (lf 9002857885867424645268))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2616d8421074d 0x7d60fa84f503fd 0xea20ffc5190ab5 0x13841c544f586e2) (w 0x9dc0bb474b8a6a 0x13842ad427384e6 0x1d3e2b784728e9b 0x13be2a584ef0a8d)) (q (w 0x76c2a3c0a303d9 0x145422483b08a97 0x1214273820a8ea3 0x9b409c82068ea7) (w 0x167c2dc812f02d2 0x15ec2c0857d0b06 0x2fc0684755800e 0x1d6625985588eaf))) (q (q (w 0x1d6e27c84ff0abd 0xea23aec4e30411 0x13cc1cb475f89d2 0x76c1044397873e) (w 0x142c2928540873f 0x1d8e1b8838c8ec3 0xee23b2c5150769 0xb8c1d9c3b309f2)) (q (w 0xb341cd43b9886e 0x18cc2d74767815e 0x1ca408b86dc8b5f 0x9c413a81768ed3) (w 0x14942b6854484e3 0x1dae31e85ec84eb 0x1512313c6330c4d 0x143413a476d8a4a)))) (q (q (q (w 0x15bc236476f84ae 0x1d923b8c1170882 0x1ae4364837d089a 0x9e42b147738d76) (w 0x1dde27085568eeb 0x150a3bcc2c70729 0xb9c1d9477b8a4a 0x1dfe133855a8efb)) (q (w 0x7e23b6c56b0ed9 0x67c10344fb89f6 0x76c0f7419f8346 0xf8424d85488347) (w 0x143428586b88f03 0x16f430b85f28f07 0x15123c2c1690602 0x1e26286878784ae))) (q (q (w 0x16fe0b4858b0b7d 0xe3a3c5c52902ed 0x147c2ad478d86e2 0x1e4629383de8f1f) (w 0x1db22dec5bd02d1 0x11b23c9c50b081e 0xb2c1cd479587b2 0x99c0e2828a8f2f)) (q (w 0x1e6e07d828c8f33 0xa2a3cec5190a71 0x99c103479f84ce 0x1e8e0ed81ea8f43) (w 0x14e23d2c08d03e1 0x13a40f647a789c6 0x1eae21183a68f53 0x1304180876b0c5d))))) (q (q (q (q (w 0x1ebe271877e8f5b 0x81a3d8c2350519 0x14942af47b383b6 0x1ede31c85808f6b) (w 0x5da3dcc0070b72 0x17ba3ddc25304b6 0x1ede18080070f6e 0x16223dec25f040d)) (q (w 0x176c16245898b16 0xc042f5858b8afa 0x1f0628c85348f7f 0xe323e1c2670f65) (w 0x81a3e2c3ef014e 0x71414647c789c6 0x28c27481ee8f93 0x43414447cb871a))) (q (q (w 0x1f3e11e865c8f9b 0x5da3e8c3f50cc9 0x2fc1d6452d8a5a 0x82a3eac4230fa7) (w 0x127c29b47d783b6 0x1f6e26785368fb3 0x19723eec35908bd 0x160400347df813a)) (q (w 0x4343cc45818b06 0x1f8602b80d48b07 0x14d23f1c0bf0755 0x188c25247e58642) (w 0x1f9e18085eb0afa 0x19723f4c0a30345 0x1ee40b447eb8202 0x1fb60ed81ec8f73)))) (q (q (q (w 0x16e40b447ef846e 0x1fc627382068b73 0x1fce1c684e10a69 0x5da2f7c5ef0601) (w 0x138429c424f849e 0x19d23fbc38b0feb 0x2741c847f98202 0x27433847fb87de)) (q (w 0x434080865e8ffb 0x1f7e05187de8fff 0x35a400c1d903f9 0x138c2ad480380ae) (w 0x15f42bd8006900b 0x201e1f7838c8afb 0x15ee003858b0af5 0x11722c5c3ef08b9))) (q (q (w 0x106c22e48098202 0x14b624c852c9017 0x352406c0570c99 0x27432f480f8176) (w 0x204e1f7865c9023 0x152a40ac5250ac1 0x1f1433a4817846a 0x206e12f820c9033)) (q (w 0x193240cc3711031 0x27c06b481d8226 0x208605f820a903f 0x208e1d584e90415) (w 0x4341464825817e 0x20a63d381ec904f 0x20ae04d824303d9 0xb2c1ca482d83b6)))))) (q (q (q (q (q (w 0x20c6046839c905f 0x20ce35184230d61 0x19ba41ac3f50cb9 0x29c0f6483787ea) (w 0x21c07a48398486 0x20f61be83b49077 0x20fe24f82410a6d 0x1dae180876b0c21)) (q (w 0x90c32f442f885e 0x210e0e4828c9083 0x1182422c1070cb9 0x954127484786b2) (w 0x212609481f0849f 0x135a425c43b08d5 0x3fc3ab484d8936 0x214607f8668909f))) (q (q (w 0x894429c0ff0519 0x215e11e885290ab 0x216612183f90a71 0x216e1d584e50901) (w 0x150c280818703ed 0xfe41c64187831a 0x2176259855683ef 0x93a42fc385076d)) (q (w 0x158a127c2570e7a 0x2740fb48618882 0x12f425f878490c7 0x219e272848490cb) (w 0x12cc434c13f090d 0x21b626f848090d7 0x1044437c36708e5 0x21ce28c855690e3)))) (q (q (q (w 0x11c20f9c1f308f5 0x74c13848758876 0xeaa43bc2a9055e 0xef441e486790ce) (w 0x21e624d847a907b 0x21ee38684b30e0d 0x11ca43ec4b310e5 0x1624003487f8652)) (q (w 0x1d140e386568b13 0x220e21c87649103 0x1522442c4b309ad 0x12c42b441f383e6) (w 0x1941a6488784be 0x1cc40e386509113 0x22360d5852c9117 0x223e12c825102ed))) (q (q (w 0x1562448c5090a85 0xb6417948938a32 0x1ccc11e866a912b 0x226624e87be912f) (w 0x226e2a084fd08f5 0x14b40bb827b0ac5 0x159427b85668a5b 0x132e24a84ca8acb)) (q (w 0xee2264c4950991 0x124c25743b98782 0x4de0918136895f 0x1292253c48b094d) (w 0x122c25144a58916 0x52608e81488947 0xb121bdc2b706f5 0xad416f42c58566))))) (q (q (q (q (w 0xb8615a82e085bf 0x1312261c48d0985 0x123426044c5891a 0x11de24784768983) (w 0x4c2097c11b025d 0x142444d41318236 0x61e12d81868acf 0x226212dc11310ed)) (q (w 0x123443248778916 0x1d5608d875490cb 0x1a2c3c587000d 0x1614003457f8afe) (w 0x16162da8168800f 0x5a22dac5b702d1 0x17ac18041698b76 0x16ee2f683008b6f))) (q (q (w 0xc022f5c5f10601 0x17d418045ed8be6 0x17c6302837a8603 0xdea2f9c60306f5) (w 0x18041bd45f58c0e 0x1806310847686f7 0x11da301c61d08ed 0x186c23b46058c3e)) (q (w 0x181e31d862c88ef 0x16da2c2c63b0b09 0x18ec1bd45b78c76 0x11de31d847686f7) (w 0x18922d0c63d0b41 0x18f42bf461b8c7a 0x16d631e85b48aff 0x180a2ddc63d0b75)))) (q (q (q (w 0x18e42d146038c7a 0x16b631c85ac8b47 0x17922eec6390bb9 0x18cc2d245e58c72) (w 0x1e31980068b4b 0x17aa0b4c63302d1 0x185c2cb45eb8c66 0x166e30b859a8b2f)) (q (w 0x179a2efc6170bbd 0x185c2fe45e78c2e 0x183630b860c8bfb 0x161a30ac6170c29) (w 0x185c2f645878c2e 0x17c630b85f08bdb 0x16a22ebc5d90bad 0x17642d945a98bb2))) (q (q (w 0x17462ec85d08b67 0x17222cec5d90b39 0x1bd400c45c98bb2 0xc2e18580188bb3) (w 0x6215fc2bf0031 0x1bcc00c42bb8576 0xac615880188c2f 0x6215ec2bd0031)) (q (w 0xc1400c42c18582 0xc461888018860b 0x6230ec69f0031 0x1b3400c461f8dc6) (w 0x189637e80188c43 0x62316c7010031 0x1b9c00c46338df2 0x18ee37780188c73))))))) (q (q (q (q (q (q (w 0x6231ec6eb0031 0x192400c469f8d6e 0x6633180188c93 0xc5200bc0170629) (w 0x3418a46638d02 0x4e0098314801b 0x176218ac68f0cc5 0x1a3430b45d98d1e)) (q (w 0xac633f82b08c2f 0x1802160c1270581 0x48430246018242 0x11de09084768c0b) (w 0x1872301c1210c05 0x1a0c30f461d8cf2 0x188633e86208c3f 0x18b2312c6950c49))) (q (q (w 0x1a4c319462d8d2e 0x18e634286388c67 0x18f231dc68b0c75 0x19ec34f463d8d0e) (w 0x190632086488cc7 0x61a00cc6590031 0xacc43b41878a1a 0x1a0643c853a8c93)) (q (w 0x1a3e0ef81dd0f71 0x1a7e0f881ed025a 0x1afa35bc1930a89 0x1f3a366c6c50966) (w 0x62444646e3846e 0xab415485630aca 0xab628a844d04f2 0x1eda373c2250519)))) (q (q (q (w 0x1e2a375c37506e6 0x6362778545031a 0x1bbe09d81410f71 0x5da379c5250ac5) (w 0x160237ac1d303a2 0x4fc24146f9816e 0x1c0620f878e8dfb 0x1e2e1a883550601)) (q (w 0x13723c7c09901ad 0x5523c0c4610f02 0x135a3dbc0d5040a 0x5423dcc48b091a) (w 0x129a3e7c11d0236 0x82243bc5ed0c52 0x226e05b889983c6 0x117244ec3e30715))) (q (q (w 0x22861f1889f883e 0x1dea451c5150de5 0x13a410448a58936 0x9340b485cc914f) (w 0x113413c88a29153 0x1c2c848ab8ada 0x227e1f3889e8b23 0x342456c44d0761)) (q (w 0x22c605b88af811e 0x1d42459c13f0909 0x104c3bc48b585c6 0x22e60478586916f) (w 0x3400980170c41 0x22f609e820a9177 0x1d0400680130c59 0x23061f0838c917f))))) (q (q (q (q (w 0x1202461c2790555 0xd5423048c58966 0x122c24684d4918f 0x1be605d86f89193) (w 0x3523bec0c70ef9 0x172c12348cb829e 0x233e10c8585119b 0x85413781690ba9)) (q (w 0x14d424888ce91a3 0x97c15548cf8a76 0x2356248853491a7 0x14e246bc1e109d5) (w 0x236e11888d98a3a 0x1d9a46ec5150ad1 0x66c2ac47678a26 0xacc1c548df8332))) (q (q (w 0x15b43bd48e1856e 0x239604680d691c7 0xaaa473c21103e9 0x1f1c46f48e984e2) (w 0x17da3e3c199032e 0x23ae1ae85f78b6e 0xed2476c7370dee 0x2002477c37d077e)) (q (w 0x139c24248018252 0x6640cb820c91e3 0x23d60cc820691e7 0x54a46ac48b11a9) (w 0x14ea08dc11d0236 0x8ac46c48f782f6 0x2ae2c880aa91f3 0x35a2c8c0450909)))) (q (q (q (w 0x120247dc0550142 0x19ca47ec33b067e 0x10c2c848ff84ae 0x164622687468087) (w 0x1d0432b811311d1 0x95c3bd48e98d2e 0x23c20149018a1a 0x17ac2c0860b0126)) (q (w 0x8140a949038bde 0x7f42808544920b 0x124424685568a03 0x2426290855a920f) (w 0x1dbc39f490b84c6 0x1b6a486c73b0dae 0x243e3a187450ada 0x1502280c50d0a01))) (q (q (w 0xce42ab49118936 0xaea489c42508be 0x144407403b8076 0x245e0138152922b) (w 0x93a47bc17d11ed 0xea127c2570d2a 0x2d41d9403b8246 0x246e20d83b29233)) (q (w 0x1b6445d491d816a 0x247e16c891a9177 0x3b2490c5210ab1 0xcac20b40dd81ba) (w 0x5c15e49238736 0xc6418e874a924b 0x249e28d85388e97 0x24a60d981bb0b79)))))) (q (q (q (q (q (w 0x18e2495c2690515 0x1c6400b800d0026 0x144c0568796925b 0x24c61b9838a925f) (w 0x15923d7c7af0411 0x17a416f493384f2 0x2d416c83b2926b 0x24e61fa845c926f)) (q (w 0x24ee212841f0bd9 0x24f6212841f0bdd 0x22fa44ec3731139 0x1c4245fc741002e) (w 0x131426b493f889a 0x250e1ab84609283 0x251605a82d90775 0x24924a3c0af0031))) (q (q (w 0x18ca492c2e305ce 0x252639c80170026 0x14d24a5c37d0ecd 0x8ec146494d8a36) (w 0x251e0568946929f 0xe6a3d7c2670f5d 0x4fc0a84951815a 0x6b426549538252)) (q (w 0x228e45187b512ab 0x13aa1c9c39303f9 0x11342b44957879a 0x23f647e845e92b3) (w 0x18a24adc04705bd 0x12944aec2c50bbe 0x9940a2820692bf 0x258e0a3820a92c3)))) (q (q (q (w 0x16f42dc85870df2 0xce419a848092cb 0x4a40fd48fd91fa 0x1ec016807883f7) (w 0x25a622183b092cf 0x137c2b484b10905 0x14da4b5c5390a2e 0xb402f496d846e)) (q (w 0x162a016c07900f6 0xfe432d496f820e 0x25ce1b0847092e3 0xcbc02f4975887e) (w 0x1d403d818b0066 0x1d61ac84dc8067 0x1df20c5c4b30ab9 0x11e41ce432f8836))) (q (q (w 0xede1be83b688f3 0x18724bbc2cb072d 0x135a4bcc0af015a 0x28c1c6497b8362) (w 0x25fe25c855692fb 0x20ba4c0c37d0729 0xf0c4bb482f8786 0x260e20784ee92ef)) (q (w 0x26161f2841d08b9 0x261e11d88f70519 0x26261e383cd0719 0x262e08e811f040d) (w 0x263615b82b50fc5 0xacc15b80a3071d 0x264604d87ec931f 0xe41cc4993846a))))) (q (q (q (q (w 0x4fc1054995872a 0x26660808460932f 0xea470c3ed11c1 0xee0fa81f903ca) (w 0x4040fcc09b01a1 0x267608680d09337 0x13aa3edc7db0ab1 0x267e15c82b703b6)) (q (w 0x26862b281af01f1 0x15124d1c50f0731 0x13b41cc49a58a12 0x45423549a7876a) (w 0xadc15a87aa9353 0x235e10c88d69357 0x26b615b82b50755 0x22ca4d7c43d0ac9))) (q (q (w 0x15924d8c2b9056a 0x113c2b249b38882 0x149412c8542936b 0x4ba4dbc4ab0a12) (w 0x263c37049b98b46 0x26f625484ee9377 0x1ba21d7c0bf075d 0x99c14449bf9356)) (q (w 0x270e08087569383 0x27161cc832b0735 0x1dfa491c9230731 0x26c434e49c78a32) (w 0xad41d749c98dda 0x99c3ac43af856e 0x273608a84709397 0x1361d8804d0769)))) (q (q (q (w 0x273e1a7841b08d1 0x26004800f0161 0x3e2af89550ac5 0x3524e8c0bf0411) (w 0x143c3cb49d3817e 0xefc28588b68f2f 0x42c3ee48b786fa 0xf741ec839893ab)) (q (w 0x275e058879687b3 0xeca4ecc44b0ef9 0x21fc27749db877e 0x277607f828890ff) (w 0x1e524efc43b0ef9 0x12cc44943db87b6 0x2786220846e8f2b 0xa324f1c09d1005))) (q (q (w 0x10fc23541038206 0x1e46218879093cb 0xa1a3c3c5710f0d 0x14ac1ef49e784ce) (w 0xd142b249e98866 0xdfc4f449eb8686 0x27b6285877893d3 0x20e24f7c4ff0a81)) (q (w 0x8ec3ec49f183b6 0x27d6098815693e7 0x76c4fbc2670411 0x273622089cc93f3) (w 0xa224fdc1c509b5 0x41c3d849fd844a 0x2606165898093ff 0x11ba500c3830769)))))))) (q (q (q (q (q (q (q (w 0x2312501c41b069e 0xe52462c2b9056a 0x1d82502c40f0a16 0x157a503c40f0ad6) (w 0x63c09b455f8872 0x282e02d82f29413 0x187a506c75f0415 0x1c2c009800d002e)) (q (w 0xc8c1e38300941f 0x9ac13687849423 0x285605f84f49427 0xab2444c3631111) (w 0x20ea50bc56f022e 0xe0c3c8483b810a 0x88c06f47918812 0x13e42b588608447))) (q (q (w 0xd9c0094a1989fe 0x13fc0f94a1b86c2 0x8220f9c50309e6 0x5da50ec0bf0ebe) (w 0x15142a081930442 0x1ce40068948943f 0x1a3e34781ec9293 0x25a24c0c50f1301)) (q (w 0x11ea4b4c5150706 0x10343bc44ad895a 0x28860c0853a8ef3 0x6be0d7834b0995) (w 0xd2e1208a2103d5 0x30c10580470755 0x288e19a82e09443 0x48408e84b30905)))) (q (q (q (w 0x252e1df894a944b 0x342513c1c50f9d 0xb2c1ce4a2981fe 0x1dde3bb83a89457) (w 0x47e08f811d1041 0x20861be83bf0f2d 0xf8424d82250a91 0x43c23084dd051a)) (q (w 0x19da516c1c906b2 0x1592348c691144e 0xeea513c4b10836 0x108c2ab4a2f89fe) (w 0xe044974a318a32 0x9bc51281ce925f 0xb7c2f485d70b92 0x120c2428057067a))) (q (q (w 0x4744c587cf0236 0x57c0ad8121000a 0x19dc348811f02ca 0x143c1ce40058d12) (w 0x2fc506411b8596 0x47e1f588c6823b 0x100a090c34308e5 0x13843d5415b8636)) (q (w 0x21fa0afc913066a 0xae430241658822 0x100e15c8600839f 0x180a23bc2b908ed) (w 0xf044ef42b98572 0x18062b689b68baf 0x20ba301c3bf1301 0x14343c346058a1e))))) (q (q (q (q (w 0x1a262458a108cef 0x228a348c48b10ed 0x6fc4a747878a2a 0x1d2e1fb874a8f57) (w 0xc023e7c08510bd 0x22e2417c3e307d6 0x11e242fc0050132 0x1514277850109fe)) (q (w 0x504028815288f3 0x15ee002857a8a03 0x283243bc56b0f69 0x2e41d5487f827e) (w 0x85c10348a386f2 0x1fc424148b9842a 0x26060cd81990fe3 0xea24c5c0bf01a5))) (q (q (w 0x184421649b78172 0xfa41c549df8b76 0x142c4857b0602 0x3040f1820a9423) (w 0x28ce0d084c4944b 0x11b251ac1790261 0x10e41dd41218242 0xf3422d4a378a2a)) (q (w 0x68426d4a398792 0x13844bf4a3b832e 0x28f61de8a0492ff 0x28fe1b0843d08dd) (w 0x1a42430c27910c1 0x290626a84db02fa 0xeca1e6c3cd0be5 0x282a025c0490096)))) (q (q (q (w 0x109c2ab4a0b859a 0x45407a4a438a3e 0x29163ae855881eb 0x11aa523c5e905c1) (w 0x10a43c248c19182 0x151a524c005084e 0x140c1ce454783ba 0xc6c22e44f189e2)) (q (w 0x144324a4b88be 0x1a7e002869e90cb 0x15f2377c0050ddd 0x14003457d800a) (w 0x15fe002857e800f 0x1622375c0050dd5 0x142c04589800a 0x161e00285868b03))) (q (q (w 0x16fa2dec0050b79 0x142dc45bf800a 0x161600285848b73 0x5a22dac0050b69) (w 0x144674169800a 0x1e160028784919f 0x22a2494c0051251 0x1448148a9800a)) (q (w 0x2ae00280aa9207 0x1be2468c00511a1 0x144b246f9800a 0x284e0028a1292cb) (w 0x522002c0050d1d 0x182a347c5870b62 0x16f20adc15b0bd6 0x15f42c6460b8b0e)))))) (q (q (q (q (q (w 0x161c2d3405980b2 0x4c31e458d825e 0x18f63928017001a 0x24a2526c5890601) (w 0x293e144828d04c2 0x1fd249cc1071271 0x29461f6839103d2 0x82c529c4e70905)) (q (w 0x1eca52bc13f14ab 0xbca52cc14504da 0x26540178a5b864e 0x199252ec2c7138a) (w 0x37a52fc0a30136 0xff2045c08b07ba 0x16321eec5b70c12 0x16360f581ed004e))) (q (q (w 0x12e42ab833709a9 0x5ac0b9825c94c3 0x108420e85ee82e7 0x29960cd84c094c7) (w 0x19ba4e8c1db13a1 0x12644484a67814e 0xfb41c648918926 0xfb4277873c94d3)) (q (w 0x2242535c49307c2 0xb82147c28f052e 0x150a14bc5ef0bca 0x29b624984990a1a) (w 0x552537c13f040d 0x76c5374a71827e 0x2196432855894df 0x1ce2423c10b108d)))) (q (q (q (w 0x97c13c87410f2a 0xa3e147873d0e5e 0x29461f68a510715 0x146c1c681e90a71) (w 0xd4452887bf06e6 0x15a420d845b06aa 0x294631e857307da 0x25c2fc89890b75)) (q (w 0x1042728a1106b6 0x120c2ab849d066e 0x221428c84db090e 0x11442b787410966) (w 0xc2424a849914a2 0x1bc42448313061e 0x554096873d0e72 0x4fc361870b02a2))) (q (q (w 0x13b4288850f0a12 0x1b4355828f0362 0x1b60ba816f03ae 0x12142c484b51269) (w 0xe3c27283750906 0x1e36378878d00a2 0x23453381f50d85 0x1aac165870b0f1a)) (q (w 0x8423d82c30e72 0x124c0a881550252 0xd6a3c6c6ab092e 0x4fc3c645f78bee) (w 0x1aac0d8806d0f1b 0xaa2036c2a10536 0xa6e3ce82250226 0x106c49aca150e31))))) (q (q (q (q (w 0x1d042b085650a2a 0x125424c83ed0536 0x10542a0429b8e16 0x114414d873d0a12) (w 0x124c18983090932 0x294624a89b28537 0x1b0c533c0a70fd9 0x29ce11282570cde)) (q (w 0x29d618983090831 0x146426d8a030aad 0x29d452887410966 0x4641548a730e7a) (w 0xa6e385829b0e4a 0x290c1c580290f7d 0x1bc424483710ec6 0xf044964a038966))) (q (q (w 0x11c423783e11406 0x12741a7841b066e 0x146444284db0aae 0xc2452887410966) (w 0x1c2c39c8313061e 0x121c02882de9407 0x1e142f2813b02aa 0x8541a8841f127a)) (q (w 0x136c2ab849d093e 0x1e54442879d1462 0x1bc424484b30a32 0xe2c0148a1094e7) (w 0x4fc51280c306aa 0x116c1b887490ec6 0x145420d871909ea 0x29cc3a085610aca)))) (q (q (q (w 0x1cf4501863d14d6 0xa6c14f82991122 0x125424c81b10e16 0x1224189830f0612) (w 0x5bc0eb828f0de2 0x1b4355873902ea 0x75e165847a80db 0xa3e28784970926)) (q (w 0xa3a14cc3c308e1 0x6c4036829b92a6 0x127c3c2406d8d56 0xc2609f87d6853f) (w 0x1554106430f817e 0x7b404d866e8627 0x93c2b68a6c892f 0x1fb23b1c1750e7a))) (q (q (w 0x14544ac4953845e 0x280e046811a92b3 0x552535c09b03e1 0x16245234a7380ae) (w 0x103c3e0873c948f 0xfb42fb4a7587c2 0x17de378848907d2 0x29b2036c06d0e5d)) (q (w 0x29b639e8175049e 0xe2a53bc38d0e15 0x122421284530dd6 0x21c15e4a798de2) (w 0x2fc3d740398072 0xcdc52647af8846 0x1264285854094f7 0x20141034a7d8926))))))) (q (q (q (q (q (q (w 0x2fc45387e2900b 0x28f61be8a3c914f 0x15a253fc0ff0cdd 0x2a0624a84990872) (w 0x157a541c3a50419 0x157e24a84990a2a 0x16fa542c237050d 0x19ba543c2270466)) (q (w 0x4341454a8987f2 0x4fc47887a09517 0xb7406188668f43 0x5d40b781d490cf) (w 0x168c2dc406d80da 0x146c1f4853482df 0x2a3653f828a91e3 0x2012547c41b1009))) (q (q (w 0x4fc13387a11506 0x2a0e16582f2900b 0x1e12548c5bf0c6d 0x146429b4a93896e) (w 0x2a5e133855c952b 0x19ba54cc10101ad 0x8543c24a9b8202 0x2a7e0e28286953b)) (q (w 0x16e224bc225092d 0xdc09b4aa18df2 0x2a8e05b80d0806f 0x18603f80610bb1) (w 0xe3203fc3ed12f9 0x7740f545d98dd6 0x2a960f0820692fb 0x2a9e21d83bd08d5)))) (q (q (q (w 0x188a554c3e91261 0x1842c44aab8b0a 0x13c02a805100f6 0x2482030c06d0de2) (w 0xf044254aad84c6 0xcd44bf83a69097 0x71453f879e92ff 0x29da53fc7390d56)) (q (w 0x14242a083e1081e 0x125c33784e90136 0x15c453686c31122 0x29b624984990a5e) (w 0x29de28c8a890a71 0xf44049809d01b1 0x1e142cb8373071a 0x36610a85330b7a))) (q (q (w 0x5fc0ab80570bed 0x1bc424483e90f0a 0x29dc39e45978636 0x1c9436c85f794da) (w 0x33c05189f4955f 0x24c44c4859f0052 0x1bc424487850b0a 0x14406785d893eb)) (q (w 0x27d40ce815500aa 0x85426b849f0a66 0x1ce437884890aaa 0x27d60f184ea8bb3) (w 0x29b439e85d9155d 0x176619b87250db2 0x1f42ff803500c1 0x13c02b865306b6))))) (q (q (q (q (w 0x1c2c147812902ae 0x12741a783370bb2 0x221442e84db0f2a 0x1464036872f0966) (w 0x29fc36c8a6d0e7a 0x3ec35587390e4a 0xfa41fb8a9c80c3 0x12e426785350a6e)) (q (w 0x1bc424481ff0aae 0x167408845d98a32 0x1e7429b868907f2 0x16762ec85190de2) (w 0x26242cd809d0221 0x122410a87850b7a 0xfdc29a4a9d8de2 0x2a742ce4aaf893a))) (q (q (w 0x1c9436c8a6d0e7a 0x1ce40de81b5038e 0x2ac619d88688b3b 0x21743ca84b30b3a) (w 0x1b64536873d0a32 0x284a2cec7390e4a 0x1bc4244879d078e 0x4fc16f84869567)) (q (w 0x8542df8a490bd2 0x140437884891566 0xa3c55886ab0252 0x135424e859d0e16) (w 0x1cbc259885d0f2a 0x1b64536873d0a32 0x6f40da872514fe 0x167639c86ab00c2)))) (q (q (q (w 0xc6c1e38a9d07b9 0x298429a853701d2 0x134426988930aae 0x71c0da81bd0b3a) (w 0x1464378848900c2 0x29fc36c8a6d0e7a 0x18635587390e4a 0x122424f80d90bed)) (q (w 0x12e425d81ff0de2 0x29b439e85190aae 0x8542cb40d98e72 0x1ce429a853709ba) (w 0x165c24e80d88b2f 0x7fc2ab84bb0972 0x1ce4536873d0a32 0x165e2fb872481b3))) (q (q (w 0x26242e580a3048d 0x1bc424487850b0a 0x2744c487848b3b 0x165c299866f11b6) (w 0x137426d849f0976 0x29b439e86f10912 0x1c9436c80d90e72 0x2a7602b835a8bef)) (q (w 0x1e142ce809d1311 0x9b42cec6f10912 0x13344498597042a 0x1b64536873d093e) (w 0x14d22cbc7390e4a 0x17dc2cb8a899512 0x364536873d0a32 0x136a2cbc7250db2)))))) (q (q (q (q (q (w 0x165a2fbc3370972 0x146406c85f7155e 0x1c9436c8a6d0e7a 0x217439740d98e72) (w 0x29b439e85190b2f 0x1cba557c7390db2 0x2ad639c8ab18966 0x55c013809b0261)) (q (w 0x16a42fc8a9d01ae 0xf1c34485bb07ba 0x1eda55bc6f10912 0x12242df85ff153a) (w 0x544094828e9573 0x1e7410a8ab9033a 0x2ad444984db156e 0x29b439e849f093a))) (q (q (w 0x2abc2fb870b0db2 0x1c9453f806101b2 0x1e12147c7390d56 0xc6c1ee8231048a) (w 0x135c26e83c70976 0x17dc14785350a6e 0x1bc424480d9155e 0x1b64536873d0a32)) (q (w 0x1aac39c872514fe 0x29dc10a859c81b3 0xe2c049857a851f 0x13940a083e11182) (w 0x121c1b6884b0782 0xcec38c872f0902 0x1274449828f0852 0x194c08c86f1099e)))) (q (q (q (w 0x6d42ec841b038e 0x1b64536873d037a 0x146447d8a890e72 0x1c9436c8a6d0e7a) (w 0x12740de8ab2851f 0x36426785571126 0x1b64536873d0a32 0x1ce4355872514fe)) (q (w 0x35c02a85868b3b 0x91c42f88b10bb3 0x172c48a820f03ce 0x85415285bd0b0a) (w 0x1bc4244859d044a 0x6f40da806100da 0x97c0e386530232 0x1cf406c84cf1126))) (q (q (w 0x1c9453f86d914da 0x23922cec6ab0e72 0xef42438797029e 0xcec38c872f06fa) (w 0x133c2ab859d0852 0x1b64536873d0a32 0xa3c38587390e4a 0x1aac53f806101b2)) (q (w 0xf0c1b6846a8b3b 0x167453a8aaf0836 0x194c08c828f0e16 0x1b6403080d9038e) (w 0x1c9439c86ab14fe 0x3662c5866e80c3 0xa3e23083ef0cdd 0x16760ab803f02a1))))) (q (q (q (q (w 0x1a443df818114f2 0x364212828f06aa 0x122454d88a111f6 0x18206cc7390de2) (w 0xa3e030845f1536 0x17de2dc813d0b01 0x13842ac826b0416 0x32404980a109d2)) (q (w 0x122422a83910716 0xc8c23046538de2 0x109452083210ca6 0x133c269828f083e) (w 0x1bc406c81b5037a 0x36639c86ab00c2 0x93c27184970d85 0x29f42a485570aee))) (q (q (w 0x117422f83e1099a 0x153424981750932 0x2a6c28584510e72 0xf8430141758e7a) (w 0x19ba249c461051f 0x6140c1808d01de 0x114c34883bf0f2e 0x2a6c378849306aa)) (q (w 0x1c641be8425083e 0x1c2c39c81750846 0x1cba06cc06101b2 0x1e12077c739110a) (w 0x13442ab851f0a42 0x1bc4244835506a2 0x5d454d845e82eb 0x1ce407781bd036a)))) (q (q (q (w 0x1ce455884d482eb 0x124e1358920830b 0x6141aa84d10f0a 0x6f40ba841f084a) (w 0x1bc424480ef036a 0x1aac03080d90e72 0x3be08988d281b3 0x5d628c85970e71)) (q (w 0x122455a8a131125 0x1ce424e849f0de2 0x5d60ba8425083e 0x14d20c2c28f0f39) (w 0x36428c8175106e 0x97c54f406180c2 0x8945368a510db2 0x1aac39c856b1122))) (q (q (w 0x24d206cc0610e82 0x1e3435541758a2a 0x1b0c28882110e5e 0x1b641438225046e) (w 0x157c540856f04be 0x5d450a87190b2f 0x36439e80610e82 0x15bc2af893482eb)) (q (w 0x1d040ba81c50db2 0x5d639c86ab00c2 0xb7402a8a251421 0x1cbc3f18a71027e) (w 0x194e1b886f10912 0x1aac24e84db067e 0xcdc329466f8e72 0x1ce4355849d0cde))))))))) (q (q (q (q (q (q (q (q (w 0x5d606c873d02ea 0x5d438c85150b2d 0x36439e80610e82 0x15bc13c8a5082eb) (w 0x1aac0ba81c50db2 0x5d639c80610e82 0x165e39780bf10fd 0x165c38c85151501)) (q (w 0x4fc397465384be 0x157c2cb87188cdf 0xa6c397478d8ade 0x5d60ba870b0d56) (w 0x97c14dc66f0419 0x2fc2cb841b0aca 0x1b642b7855f0e32 0x1aac24a8175038a))) (q (q (w 0x5d639c80610e82 0x1aac03086530e81 0x1e3436c8a8d0e4a 0x1aac03087410e4a) (w 0x1aac3c686d9038a 0x1ce439280610e82 0x138c4f985b88ca7 0x144512820b0b02)) (q (w 0x29c405f813f00aa 0x1b6438c872f04c2 0x15942b4856f0a2a 0x125424c825f034a) (w 0x1843a086f10912 0x1aac26b86530836 0x1c9406c873d02ea 0xf1c29a40d98e72)))) (q (q (q (w 0x36454641758a36 0xa6e05f829a8cdf 0x1b642b7855f0e32 0x1843a080d90cde) (w 0xa6a06cc7250d56 0x157c2b2871904be 0x3640e286d90ade 0x125439286530836)) (q (w 0x1843a086ab0e72 0x157e4ac871881b3 0x1e2a329ca9b01b1 0x19be22e845f07ca) (w 0x97c2af85970d55 0x1843a084950932 0x125c13c82a68abf 0x15b4361820f03b6))) (q (q (w 0x1d04036873d0ec6 0x2f42c4406d80c2 0x20dc22e44978172 0x1b6403685978ca6) (w 0x157e2af80d91516 0x13740d281810b79 0x139c0f0878b0906 0x289410585870b12)) (q (w 0x4fc02a805102a2 0x1cbc20e80bf14e2 0x97c2b485150e32 0x1bc424484950932) (w 0x36435580610e82 0x194e2af841b0e72 0x1c6428a82790ad1 0x2a2c36c829b0d87))))) (q (q (q (q (w 0x12642af841b0ca6 0x1aac0308741092a 0x165c06c455f81b2 0x157c0e286d900da) (w 0x14da2cbc7390d56 0x1b62329c51d045e 0x1aac2af81c500da 0xfc43c2406d8e72)) (q (w 0x82c27181e10a72 0x234439780bf027e 0x1224210841d0536 0x106c03686c30de2) (w 0x6d40de86d90b2e 0x1d0406c855f038a 0x125424c86ab00c2 0x5ec3c240618e72))) (q (q (w 0x8ec0df828680db 0xa6e0be84d481b3 0x208a244c3f51011 0x2fc24ac041007e) (w 0x157e1b6846e8933 0x13522cbc5b50b55 0x1aae24e85350636 0x13522cbc5970291)) (q (w 0x16f2361c78b093a 0x1d6236cc26904c6 0x120a378c4b310da 0x12cc42e870b89be) (w 0x1c961f889428e33 0x219a397c9b90b71 0x6942414739828e 0x52c0f5473d833a)))) (q (q (q (w 0x14e23a0c2870f66 0xd3c179475987da 0x1e360c184dc8ec7 0x34a411c0a90b01) (w 0x55241bc051017a 0xb84433c041008e 0xcfc19b84da90ff 0xa3411c86d89123)) (q (w 0x230601581569163 0xeaa469c56b0de5 0x239624b858905ba 0xc0416283c71261) (w 0x130c24149358bc2 0x834105826709ce 0x2fc472813f0c6e 0xf2e1e584ea8987))) (q (q (w 0xe9a4a1c33d10e5 0x219c1d549599446 0x249a433c4970b12 0x95c32f492787d2) (w 0x284602880d29373 0x1441d5804702a5 0x2e42bd4a23817a 0x29b6159857a94a3)) (q (w 0x135439b4a758172 0x17742fd835b14ef 0x1efc162848b091a 0xcec02a805708aa) (w 0x2fc1d580d301a2 0xe3c4c482b3063e 0x29e650a8371071a 0x288a53ec31908c1)))))) (q (q (q (q (q (w 0x16a44338589146a 0x83409e8a4690cf 0x197c402c267100a 0xcec1e3842d013a) (w 0x219c30c8a150756 0x28404980bf135a 0x29fe1b881e714f2 0x291a540c2670ab1)) (q (w 0x123436b84d50986 0x20bc229891502c6 0x219c3448a7f08aa 0x79c53c80a10126) (w 0x2fc1d5833b135a 0x19d2261ca1506e2 0xbdc49a4a7f8a4a 0x20464088a78926b))) (q (q (w 0xeac19d89ad1009 0xbfc49a480586e2 0xcec4088805085a 0x219c30c8a150756) (w 0x28404980bf135a 0x20161b881e714f2 0x91c0bf817b02ad 0x33c23048118a3a)) (q (w 0x288c51a887e926b 0x17342be85a505ba 0x169643385e90b96 0x4fc5388a3502a5) (w 0x2a262c38a470b4e 0x288451181d903f5 0xc6449a82111512 0x23436b85110602)))) (q (q (q (w 0x26b443383ab0676 0x29e40508093017e 0xdc4261838b03ce 0x7664028a15083a) (w 0x43423083190589 0x219c2f0880503b2 0x28404980bf135a 0x130c1c581e714f2)) (q (w 0x91c29b41d986e2 0x1004248816702ba 0x288a0fdc60f0602 0x294a200ca211002) (w 0x4fc106820b0aaa 0x23fc2888401148e 0x16940fd83f70987 0xf1c216868904fe))) (q (q (w 0x219c30c83ab0676 0x2341b881e7135a 0x7ee0508093013a 0xc8421687c10985) (w 0xeac19d82c505ee 0x26b443386190bc2 0x7ec1b8838b03ce 0x284049809d011a)) (q (w 0x54c51a815483f7 0x20bc1f6890c87ef 0x694137442d87c2 0x82c27381e10906) (w 0x291c2e9813f041a 0x23fc28884010afe 0x2042200c27f0756 0x118429a853b019e))))) (q (q (q (q (w 0x169418c83210802 0x17841d5808d058a 0x9fc0f389ad10ce 0x7ec211842d0716) (w 0xcec43381d904fe 0x24c05f89ad0756 0x285453c809d0142 0x15ea0ecc1e706e2)) (q (w 0x8c3df41fb8046 0x10061d580d30676 0x1002216c02301ad 0xe3c18f84f51312) (w 0x2fc261c371071a 0x76427ac6a90d3a 0x169604e865a8af7 0x1b5a0ecc1d90af6))) (q (q (w 0x15ee245849112da 0x178649488b10515 0x183e12581690b99 0x1002152c20f0549) (w 0xacc41b86c114ea 0x123c0ef84ea8803 0x34c26181fb0922 0xacc41b8a5083bf)) (q (w 0x262441b840103be 0xe341c7831f0566 0x1f7c50a81d906e2 0x1544c541df83b2) (w 0x13d20efc1df0142 0x7640ef86990146 0x674098815083b3 0x95c2b882ae83bf)))) (q (q (q (w 0xdc60e287b8855f 0x245a200c0231181 0x9c0ab44c3803e 0x123c27544f5803e) (w 0xcf426a46198922 0x12ec2ae4801866a 0x20461358908900b 0x1d560ed812b0ea9)) (q (w 0x13aa433c0a70cd1 0x6d42dc41cf839e 0xc8c25348b1837a 0x2306117897c8647) (w 0x23fe284853f08f5 0x245e054812d0345 0x1cac35e876f0e51 0x25b648686c0926b))) (q (q (w 0x21224bec4e30a69 0x29c3394849844a 0x285619084dc935b 0x11ec504c0351411) (w 0x1e2c50a83009443 0x288e3778482942b 0x1b4a51ac5710e55 0x1b7a528c56d0ad6)) (q (w 0x7c251aca51146a 0x20a53ac12b047e 0x12cc0e740838182 0x177c2d341cf8a9e) (w 0x30606088988a9f 0xb8244cc1c509b9 0x1ef42b24a79827e 0x21a424284b109ce))))))) (q (q (q (q (q (q (w 0x1841394a89827e 0x5de030817684e7 0x96a138c06104e1 0x184447425b80c2) (w 0x1eee03087ba911f 0x32296c0610a59 0x1840c6400d80c2 0x1bd603086f4831b)) (q (w 0x5a009c0610025 0x184492401780c2 0x287e0308a1e924b 0x13aa030c0611435) (w 0x235439d42018402 0x2a360c081309437 0x54254dc00d0cc5 0x9942de4aaf8276))) (q (q (w 0x2ace01e81549563 0x1b4a466c5851199 0xd8445f4935926a 0x4c31d4ab586ce) (w 0x1c9a55bc00d002e 0x2743344ab98ade 0x2af628e88cc9577 0x2a6a55fc09d0ce9)) (q (w 0x1a0254dc0170026 0x5c30e46818586 0x12ac3bd4ac1801a 0x13ee27684fa9587) (w 0x7aa562c2370a75 0x8cc2de4ac789c6 0x8f432d4ac9844e 0x2b1e56385389597)))) (q (q (q (w 0x9ec2b281af01f1 0x9f44d04acd82ee 0x2b3e13e85649343 0x2b32568c7df0719) (w 0x8ac14449a19342 0x2b4e18f838e959b 0x117c3b1c04f0ec5 0x1f1432d4ad581ae)) (q (w 0x111c22788ba95af 0x5c0098018888f 0x12a445d4ad9801a 0x2b060098ac095b7) (w 0x2b7613281b70515 0x2b7e04980a10b11 0x15623dfc2b30f7d 0x12ec26b4ae18976))) (q (q (w 0x2b960ed861895c7 0x694573c1831199 0x2bae0d780f695d3 0x298a436c4b310d9) (w 0x5e426b4aed8b02 0x2196509886495df 0x2bc625b81450905 0x156214fc49d053d)) (q (w 0xce426b4af38342 0x3ec3ab4af589ba 0x2be61e9841495ef 0x2bee20484111535) (w 0x15a2571c1b715c5 0x121257ec0f9035e 0x6744684aff807e 0x2c0e4e88b018416))))) (q (q (q (q (w 0x116a555caab0949 0x8942a5495992b2 0xb7416d8a4c960b 0x2c1e28f885c949b) (w 0x2c2613082650c15 0x7c2558c2611561 0x5fc3074b0b8042 0x216a587c215161b)) (q (w 0x1db2588c0bd05ba 0x2c142a24b13844a 0x1d560968754960b 0x158c58ac60104e5) (w 0x206640c872a962f 0x14942b083490de5 0xaa40c382708ac3 0x42c3f04187855e))) (q (q (w 0x1f860858802855f 0x14b258cca750d3d 0x1bcc13e87bb1586 0x19743ef88068a5b) (w 0x2b0e09f87188de7 0x1dea58dc1e7041d 0x2f458c4b1d8952 0x2c86083828c963f)) (q (w 0x11a2591c4cb1029 0x2b22592c361087e 0x1b9c2a24b278b0e 0x2ca63aa81ea8dcf) (w 0x29ba595c05101a9 0x15845914b2d84be 0x2cbe40b866a9647 0x214a110c22104b9)))) (q (q (q (w 0x2cc63358853846a 0x7aa549c4b51525 0x15bc4304b338256 0xade15b86ea90c3) (w 0x7ea375c2b5148d 0x78c04141fb856a 0xa5e15a82968107 0x293214fc48b053d)) (q (w 0x123454942b5856a 0x26060a28980948f 0x28524bfc33712fd 0x1040fd42b38566) (w 0x20e1bc808283f7 0xe42159c7b90565 0x25bc32d4a1581d2 0x12e425986ea92df))) (q (q (w 0x2a4e0c184d6949b 0x131259ac13d052d 0x4b40f74a919522 0x2ce608480d4966f) (w 0x196259dc31914d9 0x7140a84b3d813a 0x6a60d48564967f 0x19aa5a0c44f1535)) (q (w 0xd844f24b43813a 0x2d16162893093cb 0xa5a5a3c4331291 0x2e40684b49867a) (w 0x2d361b2846a9697 0x2d3e20584131581 0x63615581d10319 0x142c29286b70ec1)))))) (q (q (q (q (q (w 0x2d460af845e8d6f 0x116c4ac83770f15 0x2d4e080865a92b3 0x3e2495c1b31255) (w 0x283a5aac43f00ca 0x2b625abc4090822 0x16f25acc40b0826 0x7b25adc2290472)) (q (w 0xde43474b5d83ba 0xde430c85b496bf 0x8540a4868f0b56 0x674010849902fe) (w 0x2744105898b0fda 0x2fc4e481db0346 0xea41368b5e8c33 0x2fc4e48a1d141a))) (q (q (w 0x7c40bc828c96bf 0x11c1d64b618466 0x4c00b82ba96c7 0xb4616b82d1062a) (w 0x46a16bc31d09ad 0x2f45954b6586de 0xcf41bb88ea9657 0xeb415783a90eee)) (q (w 0x2d8c5af433d8846 0x27f25afc0bf141a 0x69442649fd84be 0x272424c8058909b) (w 0x102c2098a9a96c7 0x2da61bb83a896cf 0xde44db4b6b884e 0x27fe0e289fe936f)))) (q (q (q (w 0x2db613681390f65 0x11cc24d834f1131 0x7243214b6f8a82 0x30c45e4b71838a) (w 0x22f62c381ce8187 0x142c205837f0729 0x2dd658a856096e7 0x4045bbc09b0ead)) (q (w 0x2c7a5bdc67116f3 0x40404d80d10136 0x8944478675032a 0x2c7e37f873f0d2e) (w 0x2df609f80bf14a9 0x159425887310d5a 0x102c2098949089e 0x2dfe13c86c50ede))) (q (q (w 0x11ea5c0c0bf055d 0x2c41ce43938726 0x5c0068013057e 0x142c25482d1062a) (w 0x149413e8a1e9707 0x2c6641b8b18970b 0x13fc1ca4b878136 0x11ec01b839c9713)) (q (w 0x102c209863c806f 0x26be13b89ae9717 0x1ba408d808d1631 0x65411286690e46) (w 0x1a1c2858275111e 0x12a431e837f0da6 0x14bc5c589350ec2 0x26d249ac6a50e56))))) (q (q (q (q (w 0x2fc52a8b198962 0x24d43528721027e 0x1b4c3958687162a 0x2e361878730926b) (w 0x1812412c13f1049 0x1dbc5038b8306fe 0x6545c34b8f881e 0x223c33886c5170f)) (q (w 0x149c2a28677044a 0x1bdc356840f0a16 0xda5c8c6930e6e 0x96412b84fd09fe) (w 0xb4425489830a82 0x103c2858b911292 0x19d45c386c89307 0x151433b8225111e))) (q (q (w 0x1bfc39f840f0a16 0x131c4d74b878d2e 0x19ec187868a935f 0x1dbc4d7888f0cf2) (w 0x2e46285840f0eda 0x3e407b808901bd 0x45c21f827100d6 0xc3412c8251111e)) (q (w 0x13fc302406b8d26 0x103c285806b0a8a 0x37e4c8865880d7 0xf0c5c9c36108d1) (w 0x2e5e04280b0972b 0x2b6e503843d15b5 0xb445c189ef1409 0xd324f7c40f0a16)))) (q (q (q (w 0x4043354a0580d2 0x2e665ad8a4e9707 0xa2a5cdc3f308c1 0x6ce5cc82650366) (w 0x178644f85ed0bc1 0xca5ccc099092d 0x40432c4b9d80ca 0x2e665cc87e0973f)) (q (w 0x176240dc81b0ac9 0xda2ecc85f1696 0x9ac59440378596 0x2ca60ed80c3136e) (w 0x7ac06189090ea9 0x241c0ed89b71652 0x1e40c8802c9213 0x34404c89029653))) (q (q (w 0x2b3a5d0c0bf122a 0x131c4da4ba38836 0x19c016427784ee 0x4141a786430dea) (w 0x20cc22e845b01f6 0x94412c888f04ee 0x19e434d8b4f0cb6 0x9de20983e10742)) (q (w 0x223c13984c70ac9 0x111c567427384b2 0x3ec4614447898e 0xa9e10782a69187) (w 0x19403b804f13a5 0x11841a783590c8e 0x274e2858a2a80ef 0x12cc515c1010ce1)))))))) (q (q (q (q (q (q (q (w 0x9843c24acf9706 0x1aa435681bf06aa 0x1dfa5d2c1990d3a 0x11741f085450a2e) (w 0x2ea60d284d6974f 0x1fb25d5c6910f0a 0x142c40a84f91062 0x5e43d2839c902b)) (q (w 0x135c56081cb06fe 0x172440a84b1098e 0xf9c1ac878b0596 0x1a74285845d08be) (w 0x1a6c33c8b150d52 0x1d84254849b032a 0x254577858c8f4b 0x1fb439c84b103d6))) (q (q (w 0x1e9420d856503b6 0x1a9c13b87610936 0x95c58a865b0d32 0x1ab434d86b1111e) (w 0x1636112869d0cf2 0x1b6c12b8b7b0d89 0x30c05285888f4b 0x20564db81db0fda)) (q (w 0x2343c58b6515c9 0x20564c687ed102a 0x1b5c12e82130f09 0x117c112881484bb) (w 0x2e82418c45d07ce 0x2ca24b6c52f12da 0x20c44b64ae58226 0xd44525845d07ce)))) (q (q (q (w 0xea2418c3af08be 0x56e0ad8377017e 0xebc0ec852f0f72 0x7ac0a5811c92db) (w 0x1974112896d03b6 0xd44525845d1062 0xf9c5d0483188be 0x14bc41889b9121a)) (q (w 0x117c1a88a4b08ba 0x2c7c3644831875e 0x972486c6df04ae 0x12c40cd81bd1266) (w 0x118426a84dd07e6 0x59c06e425d9392 0x163c2ca878b00ba 0x4ac2be80070b12))) (q (q (w 0x7ac06180a5012a 0xd641aa81db0fda 0x59e37a8ae481bb 0x89412e845301b9) (w 0x106c4e4841d0842 0x21a41d28a5484bb 0x4fc2b284b10b2b 0x1acc33d86bf162a)) (q (w 0x165212ec41b04ba 0x2e8c36a84b1027e 0x95c129867d02ee 0x1adc3b0849b04ba) (w 0x26e432e4253921a 0x1656187866a84bb 0x1e94418825304ba 0x3742ca42538b1a))))) (q (q (q (q (w 0x10742308225131a 0x9cc54d40dd88ba 0x1eea35bc2570cf6 0x19f435988bb088e) (w 0x106c06e86b71063 0x1940b340dd88ba 0x22fc32b816784a2 0xd6406e86df0d2e)) (q (w 0x102c2098461069e 0x16343d2825307c2 0x16f2129cb5301bb 0x137c2918a6f0e7a) (w 0xbfc1bb83d112b2 0x384073845b102a 0x16242c3812b0fda 0x26344db857f0bc6))) (q (q (w 0x76c06181eb025a 0x1314596856481c3 0x135426e84b10336 0x106c21084570c6a) (w 0x263404a80e10b0e 0x7ac09680c30fda 0x126c112859503b6 0x40412e40c38ec2)) (q (w 0x30e3fc80c301c3 0xb4400b82c111fd 0x104c2058013001a 0x9cc09381d68583) (w 0xb0429f850b089e 0x8940ed81eb0252 0x6260c481d484e7 0x27ac12f8a6f0da9)))) (q (q (q (w 0x191c03281891652 0x5cc32f88bb020a 0x102c07d81e704e6 0x2d0435b41898826) (w 0x102c0c4883104ae 0x37406187f90826 0xaaa061c2530f4a 0x159408984b112f6)) (q (w 0x11741ac841b0c86 0x2c6426b40dd88c2 0x37446181898362 0x9d424d83e1169e) (w 0x1a6c3588b150ef6 0x37628586790d5a 0xa9a129cb770ce1 0x159425884d70362))) (q (q (w 0x117420d81e704f2 0x9cc5bb865e84e7 0x2d44cb425384a6 0x113c4d081db0e62) (w 0x9ce07d86931292 0x196458a81890555 0x1dec24d810116b2 0x3ec28585250a8a)) (q (w 0xb413d89ea8313 0x191c0ea817700ca 0x197c45d8105088e 0x3ec13981890cfa) (w 0x12ac24d80dd04a6 0x102c1f0877b0952 0x30c28585250a8a 0x4145bf86da820b)))))) (q (q (q (q (q (w 0x44c5be888a84a7 0x12c426b81b10556 0x117420d82790aca 0x15141f0877b0936) (w 0x374129850b0a4a 0x4d447342738186 0x75403b805f015e 0x9cc35988bb088e)) (q (w 0xf843bd84a90956 0x142c29285450816 0x17e0618253020a 0x17c061818904a5) (w 0x195a02fc05f0ffe 0x1d63a2888100ea 0x9c403a81130319 0x1a5c277849b0956))) (q (q (w 0x12140a0858080eb 0x1cd400d84e506f2 0xb6417282bd0756 0x126c26b84b1069a) (w 0x2d404485290a86 0x3e407b81b10dea 0x1bfc34b827111d2 0x1de32b80650226)) (q (w 0x1e427e818f08f5 0x1dc25581d30a86 0x195c165811300ca 0xd541ac841b14c6) (w 0x118422e88bf069e 0x1d41f0840b0826 0x1d1437f873f0a16 0x17c3fc86df01ba)))) (q (q (q (w 0x4dc2b3405f8186 0x44c59489670952 0xb2c03ac1d100c6 0x117c3ee834f0c86) (w 0x96433c888f0846 0x40434d825704ee 0x242203bc6ad0cb6 0x22611284231356)) (q (w 0xf841a780750c89 0xb2c22e845f0fba 0x224362867b111e 0x95c12c80770846) (w 0x138c06481ec80eb 0x108c56785570eee 0x145c4884089844a 0x1d404480e08187))) (q (q (w 0x1b2c484407580be 0x97444f8ba08113 0x117c52583510112 0x894211852f08ba) (w 0x22206ec6d70d96 0x1dc03a82250846 0x1b6c06e80e100be 0x1d602f807700ea)) (q (w 0x26dc3ee801f16c5 0x2fc21180d51386 0x2343ab40778d5a 0xf842a284ff13a6) (w 0x17c211850b08ba 0x2e242a2407580ea 0x2b0c5c140898a16 0x28ac5a9842301bb))))) (q (q (q (q (w 0x19c202fc07500be 0x232c1464075820e 0x1d435680bf141a 0x1b12070c05f044a) (w 0x12c452b4105971a 0x1eec13e85650e62 0x38420d80bf020a 0x38635686930e8a)) (q (w 0x1b640af85fd06b9 0x70c144845f1496 0x894211828d0376 0x38403a86ad0e6e) (w 0x11c42f40e180be 0x2ac450689c3075a 0x2fc1468289037e 0x1aa434e82250cb6))) (q (q (w 0x9840df89648313 0xa3404f809104ca 0x3440ed89d10d4e 0x2fc354869d0d32) (w 0x9845cd8784831b 0xa3414481bf174a 0x6343dd865b032a 0x1aa40c48421083a)) (q (w 0x89402f869d0cf2 0x89402f87c901c2 0x38602f810d01c2 0x270c296808d09f5) (w 0x117420d8211020a 0xf84356869304fe 0x14942a28671020e 0x19c2082c50b0e8a)))) (q (q (q (w 0x242c39b86f70bc2 0x108c22f815f1496 0x17c07081050d5a 0x6a203ac05f00ea) (w 0x2d8a082c1d50356 0x270c06a8099011e 0x28b432d8107017e 0x62628586b10a4a)) (q (w 0xf8426b8a2708b9 0x14943bd85450936 0x6a62858478831b 0x108420e83551755) (w 0x70e1f0845d08c2 0x70c0d4808d1385 0x14bc4ff82390d92 0x1f2437f821506e2))) (q (q (w 0x714145825f031a 0x97c0c686750a16 0x6360e2850b0516 0x6a62858a7f0a89) (w 0x41444c834f0059 0x1dec227849b0956 0x2d6431f867500ca 0x6a413f850b0826)) (q (w 0x63407d8107021e 0x1d4070805f0312 0x108c2858ba6820b 0x624083865a8313) (w 0x38403a81050b06 0x71442a405f80be 0x24d4352872700eb 0x38602f866900be))))))) (q (q (q (q (q (q (w 0x30e42e80c31109 0x150427e84ff006d 0xde28588850936 0x3dc0f6808b1405) (w 0x1c64241841b09ce 0x18c0898a6b0296 0xdc0e3864f04e2 0x1af412887210966)) (q (w 0x1a1c447866904ae 0x1c9c11280e104b2 0x162201bc05f0d4a 0x54404a80a50282) (w 0xc04348812b14ea 0x221452184db063a 0xd8c59440638966 0x71c32780670226))) (q (q (w 0xccc39080630362 0x1af401b84131716 0x14bc12b888f0cd2 0x1a9434387230dd2) (w 0xde070805f0e4e 0x1c9c01b80750da5 0x17c334805f0d4a 0x18e12f89b4806f)) (q (w 0x8d426b82870962 0x1c9c3528935038a 0x19a45c5877b0936 0x142c39585250a8a) (w 0xa1a033c05f006e 0x84098406380c6 0x29c42dc81510b46 0x8a439084b7027e)))) (q (q (q (w 0x135c25880630472 0x19c49a81c50e46 0x1dec24d87270d4a 0x14942a286691716) (w 0x17c01b850b0e56 0x18e2598a56806f 0x1c9c35280bf0e42 0x2ac201bc05f006e)) (q (w 0x17e1468289037e 0x8945ad884d0a91 0x19e083828d1516 0x26406b801d01d5) (w 0x17b41aa8780803b 0x41c1468067044a 0x3b400e805c80eb 0xd545cd405d8436))) (q (q (w 0xcf45cc88ea8117 0x292c22f815f0602 0x243c2118101113e 0x29602a8496812b) (w 0x1e3a04ac7370129 0x1442c440e180aa 0x125c06880d5011e 0x404045830101c2)) (q (w 0x3b637f873f01d7 0x15b436586d701d5 0x3ae297890f01da 0xeaa076c3710e6d) (w 0x3de24b858906f2 0xa32082c42316a1 0x1d20a0c2390376 0x1ac203ac3e107ce))))) (q (q (q (q (w 0xdc34d856d00ee 0x130203bc65b08a2 0x3aa0afc557034a 0x2e820c4c45d07ce) (w 0xf9c1a88189120e 0xebc22e845f012a 0x239437540958a5e 0x34406a808f00a2)) (q (w 0x62607084970756 0x108c210841d01d5 0x15b433a4095812a 0x56a0c6c65f01d7) (w 0x117c0c6890716a2 0x76429783af08ba 0x114401b8077012a 0x197c21180ea831b))) (q (q (w 0xdc04a818d0353 0x6a203bc07708a2 0x292c211890f0116 0x114401b852f00ee) (w 0x256211867480ef 0x6361b483631581 0x3ae22880eb006d 0x19c407580dd0cb5)) (q (w 0x40404a80770202 0x1dc22880370ada 0x117203bc0770ffe 0x2ea204ac41d07ce) (w 0x8a42df80dd8d22 0x1e2c1a8828b0472 0x292c22f81c50f92 0x8e406e8b5a81d7)))) (q (q (q (w 0x23b424b82ae81bb 0x1f4a0d4c7370602 0x1ab407081a9066a 0xebc525845f012a) (w 0x28a442f81b28353 0x1bdc03b83a505ba 0x1ab441287370d5a 0x240a0d4c7310352)) (q (w 0x28a406a83ad0082 0x1f3410d801d092e 0x6dc0df8b5b0f0a 0x1aa43c585ed00ce) (w 0xebc04580950a5e 0x117c1a8845d07c2 0x7407680ea803b 0x7604a852f075e))) (q (q (w 0x6dc020cb5b00bd 0x17b4292846100ea 0x19e045869d0d52 0x2d6c3c2805d0f99) (w 0x163c2f681b7037e 0x2a2a02ec08b0b6e 0x114c02e828d01ba 0x1a7435485ed00ce)) (q (w 0x1494516808b0a5e 0x8a44e48baa80bb 0x7143e4828b0472 0x74210805d01da) (w 0x6a404585770a4a 0xdc285852f012a 0x7603b827f08a2 0x7432d405d8ce2)))))) (q (q (q (q (q (w 0x19c1b8815a80cf 0x292c1d7805d06a2 0x764297845d08be 0x28ca02ec01d00ee) (w 0x18d40a884d7027e 0x2eac2f6817f0306 0x1e043308355042a 0x15dc14582250a4a)) (q (w 0x19c40e283710f92 0x108c210841d00ce 0x142c297801d00ba 0x1dc13f8451006e) (w 0x1fb200ec077021a 0x1e2a02ec0e901ce 0x19e22f845d07ce 0x17e02f8add16b5))) (q (q (w 0x123453b40758bda 0x15b449940778916 0x3a6045807481bb 0x1622075c027025d) (w 0xafa0adc09f0122 0x2c2c06b41a9801a 0x217c5a585868387 0xa2414682631252)) (q (w 0x161c5ad41d581fe 0x94608b869a8437 0x260a129cb91171d 0xd409b406b80d6) (w 0x95c59289ee806b 0x4de1658b730112 0xf0c207869b0ae2 0x286212ec01d0d4a)))) (q (q (q (w 0x1a62131c56b170a 0x7cc23d85491092 0x9ce046850309fe 0x2b045b8811513c9) (w 0x9cc24d84a9110a 0x25dc5b982630d62 0xf0c12e82cb0c0a 0x1a9433c86ad081e)) (q (w 0x55a12ec01d0a16 0x16ec0c085f9153a 0x136c18e897f0d22 0x9ce2598a43110a) (w 0x7451a80bf00c5 0x74429866884ef 0x14042ec427b838a 0x2d6c2dc85a30262))) (q (q (w 0x126c26b8131896e 0x89411482390a92 0x1ba407f80e1051a 0x19a429281c50e46) (w 0x9dc13f857704f6 0x7439380370a16 0x9ee20d8ac284ef 0x5ac17584c91112)) (q (w 0x1941b1802d00f6 0x6c40e3864f0226 0x1b4c51a8a5104e6 0x1c9c39186e90a5e) (w 0xddc0c4862a805b 0x135c18e8691094e 0x3fc146823913f6 0x8a411c8131038a))))) (q (q (q (q (w 0x3fc42980e1051a 0x19a4199802d038a 0x1c9c13b84131716 0x14bc3748723006e) (w 0x136a016c25d003a 0xde25980c3139e 0x13541a7827b08d1 0x1ac36d40c38966)) (q (w 0x2b6c5ca88ba80d7 0xf0c1658b7304a6 0x13fc28585410952 0x1b7a098c40f0c0a) (w 0x1ac09880c3170e 0xf0c28585410936 0x1ae207860509fe 0xdb408a827b08d5))) (q (q (w 0x1b6c13981c70c8e 0x15c451a86cb0dae 0xf0c00e852f00d6 0x2c944a4406b881e) (w 0x7143cd8b6e8187 0x150411284a90186 0xb2c5b9850b0112 0x103c30284ff0786)) (q (w 0x22612e802d00d6 0x24ac05c821b03a9 0x19c407f8a2901c2 0x3b441b86f70e8a) (w 0x4c646282728187 0x12c4172843f1409 0x18b426b801302d7 0x7cc057849b0952)))) (q (q (q (w 0x4c455a830f0d92 0x15ac07680c3038a 0xe04046806b0112 0xb2c302897716e6) (w 0x974016840f0786 0x2ada016c01d0a5e 0x15c42a084a9164a 0xf0c1658b730a16)) (q (w 0x1c84207860509fe 0x2cc2035c01d005a 0x1b543538731038a 0x5aa044c02d00d6) (w 0xafc26b8ab700c2 0x7cc057849b0952 0x1b540e280890d7e 0x25dc5b9838100d6))) (q (q (w 0x103c1e182cb0c0a 0x1c84353868b0e62 0x80200ec01d005a 0x2212016ca450aa6) (w 0x6fc442406b82f2 0x28a442f80408113 0x15541d640c381fe 0x2fc453885b0263)) (q (w 0x75621e8b4682d7 0x1ac20f9c5850b81 0xf041d8420184ce 0x180c384421b8872) (w 0x1cec50d83e107da 0xdf41de83b084a7 0x123c246848284bb 0x9de168839484e7)))))))))) (q (q (w 0x2c8213dc7a90719 0x4e42fb427d838a 0x10d4203846a850f 0xabe21f8b4c854f) (w 0x27c14386f90415 0x1e1a160c1db0122 0xba41d942eb8ad6 0x1b9c3d8878285d3)) (w 0x1b3c325870d0392 0x149c0ec801d0cca 0x2ff8812 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1805979735667294212),(4,12080816263),(6,119860593524869),(7,9445881521099733975246),(9,119860593524871),(11,119860593524883),(12,80273342496796),(14,16980287575),(22,38387453497865688186150934),(25,66800826099900788803485832),(26,98967590576269),(27,42540427918929781171698221403683479600),(28,7342691439533838475398),(29,73751743860435318383739014),(32,122105677222655502720434205),(33,56631425687559),(37,999917878961578119),(38,9076798002144061571207),(44,19948751844240868136501252),(46,51130847731741),(47,14905478176593689182237),(48,123709689569415),(49,572019281995571222),(51,1010193228122421062063626649629),(53,4685981960860659458085),(54,2150158270771006118243477641109550),(58,2292174755704676234238833056808989),(59,876624),(63,563003285440184373),(65,47830500802579),(68,4685981960860659621933),(69,508960089374457885),(74,436899197472735261),(82,15089828501748629823497),(85,207993875794555023565875363844),(96,5838979091),(97,279806487847978706796485459974),(108,563012080190865453),(110,1148557009174118593),(111,10939236405),(112,22542136090629),(116,2292174757820739149429402396524573),(117,1315075283132653589),(118,7181180969),(119,9445602263833278292031),(122,8302034716959037333646),(123,15089828503949330661380),(129,292766964349378577),(130,572010484829118496),(141,120960574963860),(142,6308945958),(143,508960089911697440),(144,9445746396616225054880),(151,1315075283132653572),(152,4685972942114318180374),(155,77380587521268441148989633),(160,292758717542432797),(164,10847144907794660253702),(173,1842008535035191302),(175,906210496653181138927253831743),(178,77380587521266241387331744),(179,626460531658893266771336511633),(180,1806001728584532012),(181,69825901289542),(183,1319612968828518444),(185,105565801316527),(186,68726725271643),(187,102266259734690),(194,968391026396864572),(195,5192923324203904674262835413663904),(196,1012661249297635028197970280477),(197,572019281996005438),(198,119860794368040),(207,3355828239),(209,3557064724),(212,65894242622850079749456006),(215,1958031),(217,14905446628854698606621),(225,270245116848013317),(231,122106193763040056035655730),(234,1148541615004549232),(235,1099008066618826916),(236,712789),(239,722976025442998593239973699588),(249,1373656164356964396),(250,846777897163456660),(251,562996688168656916),(252,29139205857302),(253,342312608973602825),(255,69827377741886),(256,139642339319848),(269,9408947486809692717254),(272,864796144500637868),(273,119859586490514),(295,869298644079460476),(296,123705863176232),(297,138552894382177),(301,9445602263833815302289),(302,9076811516241478590662),(305,77078356151935925822840994),(312,106115691282594),(313,7181492262),(314,9408979022452780179644),(315,73752592545788292178264270),(317,414377898989232148),(318,4169401045560368373789),(323,262463237744544753136515039236),(327,14430150749),(331,32040297760945562395926534),(332,9445746397715535364256),(333,508967236401504301),(335,309519165997544756919495245870),(338,7121298999747261366432),(339,8302021240249244057760),(342,77380661263193894158614688),(343,8302025743848468381841),(344,80273342496835),(345,123314603001751481291939888),(346,262474421489161483201370275844),(347,32039670540121858879045636),(348,26374619235),(349,887298196832829572),(350,896305396087570564),(351,950348591616016516),(352,982956430162043181591093911573),(354,178125984538628),(360,119861063303365),(363,508967236468842544),(367,1468220762757849094),(368,1468229558850871302),(372,999917878962167958),(373,9408979012007554113742),(383,633901772974226553094124789792),(384,15053020595190753755202),(386,923326993851793540),(388,56628405936150),(389,932334193106534532),(391,56630687735849),(392,986377388634980484),(393,572018181947047958),(394,119860593524899),(401,1639378441399410732),(407,118761685311583),(421,563000534513369133),(445,14351972260597132320786),(457,4949492319302013511410096564224164),(459,990910679573102740),(463,4161183766),(473,999917878962077846),(475,9076770979996407218326),(476,123709488226454),(485,441403896880578610),(486,14757823148216879308818),(492,9002997515050206584980),(493,9445746396066468855963),(494,2150173130585465956269840052797468),(507,10773132748769539981316),(512,37936372719621),(513,27381252195),(534,37935298805765),(535,311992929939422362203222278210),(571,26106183779),(580,68725987065885),(585,8523726907),(586,47830232276999),(587,1842020080779714564),(588,5838544903),(593,1639378441600868396),(594,1639371844329504812),(595,1639378441399271468),(598,9003029034199143522468),(599,138554371571884),(609,22542538678277),(610,13503584176538181550126),(613,16040706222),(631,1153060608667254972),(632,1022438075987951764),(634,26391030702085),(675,46733271195701),(677,5704745013),(679,2662693),(687,9445746397716004733073),(688,9445881522749001294014),(690,1153061708313116862),(691,9445872506202152796324),(701,105561505751093),(702,1751936540138848260),(703,1769950938648330244),(704,1787965337157812228),(706,1751958533056086060),(707,1823994134176776196),(708,1842008532686258180),(709,436900846605959197),(712,1135029716073300092),(715,262474118076930293647676858374),(717,3318049),(718,26391030824967),(720,3219749),(721,3252517),(722,5704581141),(724,3350821),(726,3252519),(727,3285287),(729,3350823),(730,1769972931565568044),(731,14352044320389790793794),(732,1783483730447679532),(733,14499618272979467206722),(734,1819512527466643500),(735,1842030525603495980),(740,3350833),(744,3350845),(747,15101255815),(750,3252549),(751,3318085),(754,3252551),(755,3318087),(757,14794766178158820032578),(758,14942340130748496445506),(759,14610298737421724516418),(760,14942268070955837972498),(761,14757800630218742456338),(762,15052948535398095282194),(766,3318097),(768,140204712665261),(769,14765711573),(770,123709823819986),(771,3187055),(773,262463237744553761983627837444),(774,3318109),(775,307041168638452088749129302044),(778,3318111),(779,80273342496875),(780,459414994304696340),(781,3219821),(782,80273342496808),(783,954843394345042004),(784,864771401797632064),(786,1134987379439861884),(787,3285357),(790,1143994578694602878),(793,80273342496880),(796,963850593599782998),(797,80273342496870),(798,1008926177124515936),(800,657604719426961424),(804,37783101318059662709923844),(809,68726724976693),(817,810728206269186100),(823,1010196855158174857030877593632),(827,9335178524913699397813),(832,73752813663472760914485308),(836,15053034108739421585474),(839,252559716987521837668862312452),(840,37480722203628425615786028),(847,2150098844208105591415721020260358),(853,563017031214809165),(865,8275532637455916043283586448203842),(870,98964570234932),(881,98964435640381),(887,2150190453584585897409895756611588),(888,572019281995808830),(889,810701264945561652),(890,869296994543485073),(892,218257487486980),(894,60480052543529),(896,69825498669118),(901,67627347927078),(908,572019281996005414),(914,563003284902903825),(919,32038674249289998237212676),(924,6912925703),(928,2398355985748044693545),(932,463924093772251215),(933,68725181653069),(934,69825297276990),(935,77077323026176458423279776),(936,9408812373322977894598),(937,56629546762262),(938,2576128482901506729126833940480006),(939,5838733332),(940,563017030140862524),(941,1153061708313116883),(942,8254898198),(943,51682885394454),(945,972886384317177865),(946,9408839395470833500310),(947,972894631594729605),(948,1134995625105686592),(949,12950091770787864870978),(950,9408979022453115945148),(951,1148557007965921461),(952,1148541614803321025),(953,65288635762665729982890036),(954,9445881521099733975233),(955,572017632124526614),(956,9003024536647971258573),(958,122060287959175),(959,69827176415297),(962,262470492037476332793191841836),(964,9445872513898734166197),(965,123314603042287727034376258),(966,508950742452011053),(968,1139534415481462938),(969,1148557008301629628),(970,572025879736934462),(971,118761551708308),(972,572019279445434400),(973,88515048603696),(974,69827377725500),(975,69823350833184),(976,572013782223036457),(977,4026966052),(979,68725651243059),(981,563012080190726176),(982,2271904730338006202848682145497134),(983,69825498636353),(985,4161183782),(986,9445881522749001547998),(987,283753167555133448),(988,7584178224),(990,12818202662),(991,3911115110478942609412),(992,69827377856604),(993,69823350874150),(994,436895898602479645),(995,8523227183),(996,508942496047636512),(997,414377898519330836),(999,9076770979995400183955),(1000,954831846989602900),(1002,69825498636358),(1003,3557081110),(1004,563017031214399533),(1005,38388007008284184792236081),(1007,12080291861),(1008,53329065574417),(1009,5839142982),(1010,563017029805252677),(1011,277331515939624790701357154348),(1012,5704687652),(1013,98962556485665),(1014,4026966036),(1015,68723839246356),(1016,60480052248614),(1017,563009333223923732),(1018,68725651431484),(1019,563000536661000252),(1020,139646433239073),(1021,53332018757661),(1022,7516889109),(1024,62129655373895),(1025,22542136016913),(1026,572019281391763503),(1027,436895898602283028),(1028,53332622934045),(1029,122602056810528),(1030,963849490866184201),(1031,2147549191),(1032,8523595835),(1033,810701265482457140),(1035,46733606690845),(1036,9371954865036054929461),(1037,9445881514501052088342),(1038,963876433934598160),(1039,29139205685253),(1040,14430150804),(1041,119989023840511190087385094),(1042,56630687875113),(1043,53330676514864),(1044,563000534983155732),(1045,68723033915421),(1046,8389042205),(1047,123314344747336099095494722),(1049,1144031959606616104),(1050,810716658913746996),(1051,47831507435527),(1052,562996686222671901),(1053,999887088206897294),(1054,9076811516241478590614),(1055,563017031214342189),(1056,864759852227338293),(1057,508942496047562769),(1058,810701263603138593),(1059,62128917282833),(1061,1013430876867526816),(1063,47833118122004),(1064,123151745294369),(1067,68723839205405),(1068,563017029335293981),(1069,495452589698629654),(1070,572024230469492830),(1071,1823994134915096582),(1072,1148555360443572417),(1073,68725181661213),(1074,21103969149531606475260609450996088876),(1075,1008859098793811989),(1076,60480052314153),(1077,572019281995808809),(1078,572024780225306694),(1079,9445746396616225038496),(1080,9445872500154570481824),(1081,69827377872990),(1082,9445746394417134698656),(1083,9408979023553500029150),(1084,1099002567047020653),(1085,116556756279380),(1086,572025879736934494),(1087,12027736546106338050089),(1089,9408852906269715611798),(1090,572019282331623472),(1091,9408965512753543241791),(1092,1071978770998018193),(1094,9408970012501860516002),(1095,1139516821281816738),(1096,62128782958640),(1097,69827377872958),(1098,972891881875767367),(1099,138545310736445),(1100,508966136890007593),(1101,507923),(1102,53332421550148),(1103,572010485097168925),(1104,572010485097603104),(1105,5839044627),(1106,9445881522748866920557),(1107,5839044670),(1108,307041168527758110209454997532),(1109,140204712845505),(1110,9408947481861890392262),(1111,17594132381715),(1112,14610330271413866733609),(1113,56631426072617),(1114,1148536666665402575),(1115,139102651064525),(1116,4094124070),(1118,21103786620222155856239404744622260228),(1120,68723436593188),(1122,69826572509251),(1123,508960090381459488),(1124,7584178256),(1126,262462633392378466706752110620),(1127,309517654212963832241597022236),(1128,38085074315869460290191404),(1129,9408979023552627589310),(1130,8389484636),(1131,53881573187643),(1132,68725651243067),(1133,68725651234845),(1134,9408965508355497582782),(1135,69827176046639),(1136,68725986992195),(1137,9408979022453853921468),(1138,123616465476733269268643844),(1142,4132476041012858945552),(1143,1108007568553975958),(1144,68726725238869),(1145,3288719382),(1146,27491079413798),(1147,68725651152941),(1148,68725651284027),(1149,46731995906053),(1150,463924644199129120),(1152,9445881522748330090677),(1154,283749318928818184),(1155,8523702366),(1161,572024229395554336),(1162,2751725575),(1163,46732801286149),(1164,999917878962077719),(1165,972895730300797023),(1166,972895730300346391),(1167,972895727079120967),(1168,69826370846779),(1169,623995532539951399431013286036),(1170,8043748802220791185540),(1171,68725584339004),(1172,14905446628855839596585),(1174,981902380337037398),(1175,118761551470739),(1176,50583642480708),(1179,999917878961037335),(1180,563003286044024861),(1181,122408425186410819356295234),(1182,119688342092277903713206338),(1183,1004420928631717972),(1184,906210194089666827543604756526),(1185,572025878461669447),(1186,9076798001593969074199),(1187,959366236432547868),(1188,119860593524848),(1189,118211795656837),(1190,68726725247067),(1191,562985690770808864),(1192,73752444949314404689027219),(1193,68723436593172),(1194,16040706239),(1195,549493036985049138),(1197,1468220762757849127),(1198,200665972908036),(1199,4132561606656395673604),(1200,56629211316271),(1201,56628204453895),(1202,2150190453584585924434242635448324),(1203,7674638256168252850309),(1204,1148538315999994054),(1205,5172623582532897679568312717508646),(1207,436900846606229544),(1208,68725718556712),(1209,9445746397715736682656),(1210,1153045214162182304),(1211,123709823819924),(1212,959366236432547880),(1214,68726725247027),(1216,6912614447),(1218,563003285842878496),(1219,563000535318634528),(1220,52232909922324),(1221,5838635016),(1223,5704802357),(1224,4026966045),(1225,4362510365),(1226,9003002018649834406021),(1228,53332488618013),(1229,53329870954518),(1230,53330676203540),(1231,8187830325),(1232,77380661294707545201705110),(1233,990910679573217428),(1234,1153060609606779068),(1235,549711876332749477534313398420),(1236,8302034753247350751377),(1238,1134975281522974741),(1239,9445881507353221144751),(1240,6912761897),(1241,1153061708313141438),(1243,6308945939),(1245,14227628085),(1246,1153060607593390268),(1247,123153825849411),(1248,69823350931488),(1249,53332152655892),(1250,9002984002601856114836),(1251,69827377741889),(1252,67),(1253,572024230469492801),(1254,9445881507353825247377),(1256,5838979125),(1258,62128917299217),(1259,7969952822023957921924),(1260,118761685901447),(1261,999917329072046230),(1262,35738289143837),(1263,311992929976338370547801489474),(1264,9445881507354093682848),(1265,382828510462582801),(1267,69823350931504),(1268,9408852908469007327386),(1269,1153061706366836926),(1270,9335043411976606335181),(1272,68725181423645),(1273,563017031214440493),(1274,67076786634771),(1275,69823350849558),(1276,69823350874134),(1277,508967236401635369),(1278,105016044560416),(1280,9076798003793396162710),(1283,1148557009039925461),(1284,12080947341),(1285,7969952820925654245509),(1286,51682885287958),(1287,981901280825409620),(1288,22541464928263),(1289,314468809833471633322033012780),(1290,3136252770842604445716),(1291,9408852905718483189922),(1293,16912310364),(1294,6308945982),(1295,633901773896676362166604251298),(1296,9003074081740289376397),(1297,18279035132505849540092631231546671108),(1298,5838782483),(1300,35736074240020),(1302,76473782561602588071436305),(1303,9261373532570748764310),(1304,572025879535558743),(1306,1157564200911634496),(1307,9408852905719624155286),(1308,53332421533776),(1309,62127776063527),(1310,1139534415213011140),(1311,9445881507354093674656),(1312,307043285955867485617433182274),(1313,69826371084375),(1314,69826370846742),(1315,279808000370424893023302664236),(1316,2576128491667288936085707345477676),(1318,38387564236863727164506116),(1319,14905446628855973748768),(1320,1157565308946088000),(1321,60480052158502),(1322,60480052051990),(1323,60480052076566),(1324,69825901010991),(1325,8154433770812364849288),(1326,73752444949314405293146245),(1327,14227513365),(1328,572024230469533775),(1329,119687567288493311217205314),(1330,13503521126143398363185),(1331,46733271146525),(1332,563003285440184340),(1334,342311506039324676),(1335,56629010014249),(1336,56628070391816),(1337,26391030841361),(1338,238715522013962260),(1340,12027628455864977121286),(1341,2150170653798360943369593620054020),(1342,436899746557763616),(1344,69827176546369),(1345,972894631460651144),(1346,562985691710398512),(1347,15089914069593136472110),(1348,9445881505696973373481),(1349,53330676531248),(1350,1315111018065862660),(1351,122604069830694),(1352,311994441502579288907440308268),(1353,508967235126427693),(1354,69827377856572),(1355,69826371108929),(1356,53328260268040),(1357,981897982156111924),(1359,508942496182009897),(1360,32038969451239472898433028),(1361,2147647507),(1362,4161232934),(1363,8302025743299115614368),(1364,68725584339012),(1365,33853944816841031409844268),(1366,69826370871355),(1367,463897153052680228),(1368,1819512527936544812),(1369,216195324652478471),(1372,1157565304919687264),(1373,123151745458197),(1374,2535605765745018684318307206922268),(1375,139646433140757),(1376,119860593524776),(1377,572019281996005417),(1378,563009333223759925),(1379,563000534983155748),(1380,14905446628856040955950),(1381,68723839311912),(1382,562985691710447648),(1384,98962221211730),(1385,418881500093194260),(1386,65289300052602024003633172),(1387,436895898602479656),(1388,119860593524764),(1390,62126769430560),(1391,1842018981268070406),(1392,572024230469156911),(1393,572019282331312175),(1395,269902967459890680502558244892),(1396,2251617368972795316747496375877660),(1397,1076482369484226714),(1398,2150175607069896720337864199553028),(1400,62129319985199),(1401,572024227046481959),(1402,62129655373872),(1403,10805239828),(1404,1008928926910283980),(1405,9335065932723052249140),(1406,77078245480477031539146902),(1407,463924642386616327),(1408,311992928795602618697516417046),(1409,2555846079644937008643969332379670),(1410,77380587633871626240172085),(1411,572019281996005467),(1412,262463238002884740209226858500),(1414,307041168638452088749129244700),(1415,307041168638461097597651427356),(1416,60480052453383),(1417,9408979022453115945021),(1418,1148557006153965730),(1419,633902378470293669816944828578),(1421,1515573),(1422,9445881522748867059900),(1425,9445881522749001154734),(1427,2150098845719558045365482201071620),(1429,47831507533831),(1431,56080797802549),(1433,270245118056177705),(1434,262474119257666047147430453287),(1435,238718270792957957),(1436,35735604437000),(1437,364829504176177156),(1438,10939441173),(1439,508942494772543524),(1441,6845800469),(1442,11953904540962991472644),(1444,33551602663466231138934790),(1447,1139532216055480360),(1450,8301967182756507205777),(1451,9335065932723455115348),(1453,14905446628856040898589),(1454,32989308690452),(1455,4685932413567103205380),(1456,292763115857379348),(1459,9335047913926496256052),(1460,51683154124822),(1461,69825095983126),(1462,69822545518633),(1464,79172421034033),(1466,77380661434359818600587426),(1468,53332152852509),(1472,53332152754193),(1473,6845898785),(1477,9335061429123894853728),(1481,9445746397716005191887),(1483,98966181159044),(1486,66800826311576018872311944),(1487,10939539489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595268,get4 s2595268 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595268 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4432688430e35 0x3ec17f82e9066b 0x3c41128469022a 0x10242a2846d022e) (w 0x1e4419a40f18a4e 0x149c2a2822501e2 0x45407d811705fe 0x3c6284840908da)) (q (w 0x1b42174c5271349 0x218217fc6cf003a 0x4542af43358a2a 0x4940938506867b) (w 0x1ae40ec86ba86bb 0xe960ec861e86e3 0xb8c1d843af803a 0x111e04d866687a3))) (q (q (w 0x13bc2b382590069 0xd9c16484a90662 0x10dc5c940358ae2 0x10dc1e083d084b3) (w 0x113e377815487a3 0x25ca01ac4110069 0x283a23cc3c1086e 0x21da255c92d03b2)) (q (w 0x10c407844c18a2a 0x86e28a821a8993 0x252405a80631581 0xf04264843b0766) (w 0x18b4185863b0ae2 0x15c41e084c9124a 0x45c23c44fb8bae 0x132427d83150a03)))) (q (q (q (w 0x21c227dc5710782 0xf042b884fb022e 0x8f412288d089f7 0x109425c855c8a0f) (w 0x35400f80d08a47 0x14b60dd894e803f 0x14fe4c388f90b71 0x234a2a1c7b90e6d)) (q (w 0x15da2afc5150872 0x159e27785490a4a 0xe5c1cd83d5082d 0x10341ca43d58a26) (w 0x904599457785a2 0xf401182b68b07 0x34406b8391071a 0x163e479828a8b1b))) (q (q (w 0x3540f0803f0c15 0x163c104820d003e 0x157c316403f9136 0x14d22cac25f04ce) (w 0x129a2ecc53b157a 0x13522f0c5bf0c56 0x7438245f7948e 0x110c54d45f983b2)) (q (w 0x741b8463f8892 0x142c1ae43718d76 0x10aa323c52506fa 0x10e4260464f8ed6) (w 0x1ade1338a448983 0x145432346cb816a 0x1b66254847a8c8f 0x1962373c44b0629))))) (q (q (q (q (w 0x8d432c46eb93e2 0x1d8604b88228e7b 0x25c3b5c3750719 0x1b9e22286e68ef7) (w 0x101c20683610629 0x21ba3c0c46d08e2 0x10cc18a8783881a 0x1e062b78781087a)) (q (w 0x19623c3c7f50719 0x7cc0e5478f87ea 0x2d4031867883e7 0xb8c31d86e70766) (w 0x191c34b83bf116e 0x5400583af0c72 0x102c30146e78022 0x18e445b86e7062a))) (q (q (w 0x4400a800b075e 0x118419b858c8dcf 0xfbc04587918b16 0x1a3400c8b9f167a) (w 0x1e9600880150016 0x1ea6241895b0901 0x1e9637387a50d05 0x239418083e51299)) (q (w 0xcb408d836f0e92 0x11ec24d84af062e 0x143c16586850c76 0x27c048861f1042) (w 0x2c00a816d0146 0x19fc09381230022 0x1d2604686950d1a 0x11ec24d878f0a75)))) (q (q (q (w 0x89434a81270596 0x48c092851103fa 0xfb434087f68f1f 0x7f4112878f0d06) (w 0x2343a4867b0a22 0x1a540938123024a 0x21e429a46818f4a 0xe341c884e10586)) (q (w 0x1d26093812307da 0xd443c581890d09 0x1184270851b0c06 0xfd40808535065a) (w 0x11ec4a3849b095e 0x1d2430f82cb0f1e 0x48c0b685110c3a 0x1a54346867f024e))) (q (q (w 0x4400a800b0f4a 0xc3c34241898d02 0x11ec257832d0c06 0x143c165863b0c3a) (w 0x1e94093812302da 0x5400581890cc6 0x22c4448416d8022 0xd442ee861d08b6)) (q (w 0xdcc01587bf058a 0x1a343e5838d0722 0x1fcc24e8829045e 0x198c0b6868307da) (w 0x5400586810312 0x5b63d286950022 0x21d20c4c4391079 0xc9c23644af822e)))))) (q (q (q (q (q (w 0x191c01b86968cff 0x7f405983bd081e 0x48c092828d044a 0x18e4286816d0d0e) (w 0x2c00c80ff075e 0x11a201bc011002a 0x1324168843b06ca 0x2cc1de840f147a)) (q (w 0x2c092801503fa 0xa22340c50d0246 0x1a042cac2250b2a 0x1a1c01b81c90c82) (w 0x3fc1d7863902da 0x2c00a80110032 0x191c27d40378d16 0x19f412781fd0166))) (q (q (w 0x5c40918125006e 0x1434297816d0d0e 0x5400583af0c72 0x1b9c05940378022) (w 0x1434091812503fa 0x3fc2ca800b002a 0x18e401b85710c42 0x640b68687075e)) (q (w 0xde00580150022 0x8940b8c09d0f0d 0x4400c868307f2 0xdc34a800b002a) (w 0x16561478538849f 0x1652340c40708d9 0x1a5a2cac6950a2e 0x1a541128515030a)))) (q (q (q (w 0xd720c2c037049e 0x144c1be81850b2a 0x61601b8225049e 0x138c105813f0d15) (w 0x14dc24d81d6849f 0x48c30e80bf049e 0x6143428225024e 0x2c01b85130d2a)) (q (w 0x1a5a0ebc011002a 0xf0c31d878100c6 0x1a1c08b861d017e 0x2c0ec861f02da) (w 0x62127c011002a 0x4940fe808d109e 0x187c28981d70246 0x4400a800b03b2))) (q (q (w 0x75c127867c83af 0x93e1de878083af 0x1f0424d83930c09 0x2cc1be824f0d2e) (w 0x49c091812503fa 0x2c00a80fb0d2a 0x6140b686870a22 0x4401b81d70c72)) (q (w 0x2a9a059c00b002a 0xf841fc861f06da 0x3ec07e86410166 0x18e400c816d0d0e) (w 0x2c01b869503ae 0x1a5a059c011002a 0xb642b7863b10d6 0x46421d83b310ea))))) (q (q (q (q (w 0x2d432083c106da 0x1a1c06b80d100ae 0x4400a800b02da 0x7f4289861e824f) (w 0x49400a808d013a 0x48e09180110016 0x48c30e80b3024d 0x75c31c81850032)) (q (w 0x2ce00880150016 0xc5445a879d0d2d 0x1de430183e1080e 0xdf40b68687077a) (w 0xdc34a823d0a26 0x75c31c80b30c42 0x2c00a80110032 0xfe43fa81f6824b))) (q (q (w 0x48c0928683024f 0x6140598621047a 0xdc34a81d70c72 0x4400a800b0032) (w 0x99c3ed89e68033 0x20b432c40378a32 0x441d786950167 0x64331800b002a)) (q (w 0x48e00880150016 0x49608b83c30f01 0x18e445586eb0d29 0x4400c86630246) (w 0x1fb20c2c0150016 0x61431080a30e7a 0x2c00c86630d06 0x37a0c2c011002a)))) (q (q (q (w 0x191c34a8621046e 0x198c0918639030a 0x5400580110032 0x37c092818481bf) (w 0x198a06fc16d0d0e 0x5400580190166 0x2ec1cf40b38022 0x2cc27d8694824b)) (q (w 0x18e406f816d0d0e 0x4400a800b0246 0x188439e82888167 0x2c05980190cc6) (w 0x196200cc011002a 0x1884133801901fe 0x4406f86970166 0x212a005c0150016))) (q (q (w 0x12cc31d401186da 0x6604e8ad8802b 0x22b2059c49d0a69 0x37e28a82bf057a) (w 0xc843d484e50715 0x16f450985e70247 0x9ac26a84db02fa 0x16320b6c4b304da)) (q (w 0x5b41aa84570032 0xc2c1d082b10c2e 0x18ec00583050622 0xefc30f8425083e) (w 0x136c0be878482db 0x5b422983eb09aa 0x107c21283bf0c3e 0x9b413582b10c2e))))))) (q (q (q (q (q (q (w 0x161a0b6c63b0966 0x18f20c2c0930142 0xc44185816d0782 0x18720b6c00b060a) (w 0xaf41d980b500c6 0x18ec0b6841b0016 0x18ec561861c82db 0x40456c416d82da)) (q (w 0x6600c861e83af 0x93e2f785e50f51 0x560b680150ab1 0x81c31d813f0c39) (w 0x5600a84e302da 0x5b600a844d0c59 0xaf40b683bf0761 0x18b428a800b057e))) (q (q (w 0xc2c0688019002a 0xeec05a83050622 0x2c15f82bd02da 0x6600a862d0a2a) (w 0xc14188830b03ad 0x18f200cc00b0032 0xc2c18280190436 0x2c15f82bd0622)) (q (w 0x275a00ac0150c5a 0xafc0ec861f0786 0xc141858015125a 0x190200cc00b0622) (w 0x79c00c416d86da 0x75e1d786248033 0xebc15f84170235 0x24b40ec861f0032)))) (q (q (q (w 0xc141858311002a 0x660f380b10016 0xf841fa89470739 0x5b4179411b8a26) (w 0x262c20b804f00ae 0x5b61ca839b011a 0x7844be84b7053d 0xb6c1058a55083a)) (q (w 0x18f441280bf023a 0x18ec09f816d0786 0x187429782bd0562 0x5449681d90c3e) (w 0xaec1858305057e 0x18f20b6c00b0622 0x187c1ca811b0786 0xaec0b683e103b2))) (q (q (w 0xc4400a892d057e 0x198c00583050616 0x5449681d70032 0x2c182830b0622) (w 0x46c28983a48237 0xc141858015125a 0x64331800b0622 0x90c04d8828802b)) (q (w 0x66c14285d88033 0x14c426a84dd11ee 0x3c62b580f08237 0x16fc14f82450a6d) (w 0x3044e880aa82db 0xfc423040c19392 0x75e09f8b3e8337 0xa1604d824303e1))))) (q (q (q (q (w 0x342158c1c51509 0xb9c0808ad5123a 0xd1c1a483b28577 0x10c420389a6857b) (w 0x144c4a8430586fa 0x60c0be828c8623 0xc461c08310862b 0x14ea1a4c22f050d)) (q (w 0xd6a1aec245093e 0x135c26d849d14c6 0x179431a85fb098a 0x53c19d887f0bce) (w 0x28940ce83ab027e 0x2ac06089b706f2 0x30602a8051017e 0x40a1c9cb010411))) (q (q (w 0x10c4500439b847a 0x21c27b83de873b 0xdf4182839d0862 0xe644ca8b970162) (w 0xe0c2878407077a 0xfb43a58460810f 0xc1649d85bc8163 0xe76027808d1531)) (q (w 0xe9649282e30019 0xf4c1a183271535 0x21604288208687 0xdae1b583651535) (w 0x2c1a079c0f308e1 0x178c2f285bb127a 0x47c47e824e875f 0xe8c23f802c849f)))) (q (q (q (w 0x784143402d94aa 0x105e05a87728747 0xf4c206843d1535 0x13ee0e38a7287a7) (w 0x14c6135826d1199 0x28c22cac2d910d1 0xebc3d445d98d9a 0x187e3f584608c2f)) (q (w 0x40e32e86e30205 0x15de28785771535 0x198a310c63f0ec9 0xd3c30f4625818a) (w 0x3f4068462d87c2 0x1f7c32280b50c73 0xd941d986b90cba 0x18b435e8465081e))) (q (q (w 0xd0e1b883410686 0xd0c57d861f0d79 0x40a1a1c3e1069e 0x2bac2b441038392) (w 0x35a1b2c51504f2 0x1274523848103f6 0x138427283750a6a 0xd7407e838d0722)) (q (w 0x1ae432e87df11b6 0x2a6c32283c5080e 0x18b435e836106da 0xc9c1f086b50d8a) (w 0xd0e35f83430d8e 0x14c21aec75b0ea1 0x2114230453184ce 0x40c322461f869e)))))) (q (q (q (q (q (w 0xd141a0835c8c5b 0x8f43ef8786868b 0x3fc2c6435d87f2 0x18ee32e86c10fbe) (w 0x1182021c04312c5 0x112c54d46419026 0xa43df4445888a 0xe2421687be8c8f)) (q (w 0x1af408586408713 0x2a6c1b183610c8a 0xd0c30186b9069e 0x14545ba436386e2) (w 0x156437a80ee885b 0x19ec2a285170a52 0x3be359867b02ce 0x47c45081c10d21))) (q (q (w 0xd6408584db09aa 0x14bc36686c50d6a 0x15b428a8b1682cf 0xe2c323838c8383) (w 0x13242808a9a8a53 0xdc41e08571006a 0xe1c20a40358d66 0x1972280c30d0606)) (q (w 0x208416582f3073a 0xd435e85010d72 0xc0c186836305c6 0x246c38c439d86e2) (w 0xdc409f8a55016a 0x59c07786448a03 0x1b341ce86030d72 0x142433d842d0d92)))) (q (q (q (w 0xdc419980350d7a 0x1acc181830d06c6 0x1b24366850081df 0x1a6435980ef0ada) (w 0xdc417186c50d7e 0x59e2b6842c81df 0xd8e35988ab06e1 0xe761b88b670c05)) (q (w 0x290427284530a51 0xe42216c11f049e 0x135452083210fbe 0x1094216845708aa) (w 0xe7435c8ac3083e 0xe8436086b501de 0xd435e86bf0d32 0xd8c36486cd0d8a))) (q (q (w 0x1bf2077c52f06e2 0x1f4504847b08ea 0x191434c86bf0226 0x13540d881c70936) (w 0x10b203ec69909b6 0x137c2ab841f08ae 0xd541a883af0f52 0xbb417886b900fa)) (q (w 0x1b3407783bf05de 0xd435e83630d92 0x1b0435a86b30d7e 0x142429783710742) (w 0xfbc31d40358d8a 0x2ec105407d8cba 0xe3c273847f15be 0xf8c4178389049e))))) (q (q (q (q (w 0x203c53640ef823e 0xe2c014809303f6 0xdcc08f80ef0b1a 0x11d4240824f11fa) (w 0x1ae41d086c10d6a 0xf0435e810d077e 0x1afc362803506e2 0x17840948aae81df)) (q (w 0x85424d831508f6 0x7143e484d70516 0x1afc07782ed0d32 0x43408f85090d82) (w 0xefc35c86c5006a 0x14bc1b883c10d7a 0x7ee1f1842e81df 0x3bc35f84b500f9))) (q (q (w 0x1af435c810d023e 0xd41b883c1077e 0x47c0fd407d8d8a 0x134435c845f08c2) (w 0x97c29e828b0c06 0x12a431f85690f6a 0x14541d086c10d6a 0x149426086bd096a)) (q (w 0x12c435f86cd0d92 0x3be362803506e2 0xf842b489fd0a91 0x149422f84610836) (w 0x15a41f0880a83f7 0xa2c112825f0ace 0x3bc0fd84d1051a 0x149428a827f0a12)))) (q (q (q (w 0x1b3436484c10d7a 0x1b1401a83710962 0x1b2426086bd108a 0xd41b884b10d9a) (w 0x180c45a8b6681df 0x7ee03e837106fa 0x162c23083510859 0x1ad41e2865d020e)) (q (w 0x3bc1b883a10d82 0x1b1401a81fb0d72 0x93e1f0852f0d7e 0x41c23083510c75) (w 0x93c54d83170cba 0xd40fd86b907c2 0x1f41b888b50d8a 0x106c1108568849f))) (q (q (w 0xcc4083858b0322 0xb241b485490cba 0x145413f85090952 0x7ec35c852506e2) (w 0x139c1044191806a 0x2d412f82d90902 0x18fc31085690762 0x3bc03e824f0322)) (q (w 0x28b432283710a2a 0x1b1401a85250a12 0xdbc37941918d7e 0x6460fd86b90322) (w 0xe340fd87df0d71 0x1ae41f0824f06de 0x1edc145424f83f6 0x13c4228699038a)))))))) (q (q (q (q (q (q (q (w 0x1a42164c6c5006a 0xd541a880fb062a 0x7144fd807b09ae 0x132c1e286990356) (w 0x1ad417982e3074a 0x1914077807d0cf6 0xd42928509145a 0xb240c881af0d8a)) (q (w 0xb0c30f852f06e2 0xd40fd86b90716 0xec416c84808357 0x6aa161c36f09ca) (w 0x1f431f82c31026 0x1ae41b8851501de 0x15220d5c6bf03f6 0xc0c25484cb02e6))) (q (q (w 0x14240c8824f0356 0x64601a852504fe 0x96416183e115a1 0x157c2b5843912aa) (w 0x1f40c886bd0982 0x1ae41b8851501de 0xeca0c8c6bf03f6 0x99c37841ab8d96)) (q (w 0x106c0d582d90d7e 0x3bc0c886c9152e 0xdc4362803500fa 0x1f621c82ea806b) (w 0x21ca077c15f0ab5 0x1e7410a853515d2 0x11b20afc51903fe 0xe2a0c8c4710686)))) (q (q (q (w 0x27020d5c0a1056e 0x15bc0c841fb821a 0x103454d424f8872 0x31e06386248587) (w 0x11744e3810102bd 0xb261be879682bf 0x244c44f88650d7d 0x4043ce8231048a)) (q (w 0x1af4363865d0a32 0x1ad41f0840d0826 0x1292175c3170d82 0x18a444986bf0966) (w 0x60c20f893b1426 0x1b0435a87c102be 0xc5c176c8350f3a 0x1fac48942ef8d7a))) (q (q (w 0xbbe35e851905de 0xdf417789ed0d8d 0xc0c1be857705d6 0x19ec1d242eb860e) (w 0x1f0418e82ec85df 0x11744cc86c7084a 0xbbc18683e116ce 0x23406880b50766)) (q (w 0xbac32e81010592 0xe5401c83de85db 0x13dc17782ed0073 0x19ec1d983b509da) (w 0x34405a82eb06fa 0x24046865d0202 0x2617584450592 0xdac0328033154d))))) (q (q (q (q (w 0x3ec07e804f0c8a 0xce04680d101a6 0x2a6c01980b50771 0xbac00486bd0592) (w 0x197400486bd010e 0x5ec1454009877e 0x434133803f03f6 0x3e295800e8067)) (q (w 0x11a41a083671536 0xef421c856f04ba 0x21e00486c90a2a 0x1ed212ec17b007d) (w 0x14942b18a1f035a 0xb2601a86c6835b 0x68a161c4070585 0xbae40f809f0042))) (q (q (w 0xcc2176c1010cc9 0x188c25142ef9442 0xc7c53642f18b0a 0xffa183c38f071a) (w 0x1b8218ac40505ee 0x199218bc6fb003a 0x1a4a198c6cf047a 0x54319400b8016)) (q (w 0x3416a86d8802b 0x14d209ac511026a 0xb56357865b07f2 0x4ce28881330959) (w 0x5c2093c5a5024d 0x764351434187f2 0x20e433343638d42 0xda638186bb0e3a)))) (q (q (q (w 0xdae203840d1581 0x14ec0cc831d0f09 0x261c47c828d0512 0xe7610a8ae68713) (w 0x45c12b8571030d 0x3845958580830f 0xffe064828887bf 0xe420c4c5150311)) (q (w 0x69443941ab8356 0x103c5ab440583fe 0x11162078b8a885b 0x3c2251c56f135d) (w 0x4545aa40f18866 0x12b61e18778894b 0x4212cc3c104b1 0x11241a24011822a))) (q (q (w 0x98e2798262868b 0xbc2268c48b0bc1 0x122c1ce42f18916 0x140600589a0873b) (w 0x14fa288c2650b1d 0x41c074452991aa 0x46e464811a81d3 0x191a1c4c8d50711)) (q (w 0x14f61c5838d11aa 0x19aa006c00d0029 0x6043d1453f93e2 0x1f022adc241152a) (w 0x146414f816d07fa 0x5b62db86090602 0x1f0454a824507b9 0x146c1e38538848b)))))) (q (q (q (q (q (w 0x35405d8ade878f 0x23d40a843dd81ae 0x85c10a820887fb 0x15405080d28aef) (w 0x10ec33f88748143 0x76400e87068b1f 0x18264c4864e8bc3 0x1e7230fc33b1285)) (q (w 0x1a82073c0e501ce 0x121a310c6af003a 0x1a02312c19d034a 0x4fc3a94435886a) (w 0xdfc20386048c53 0x18ee4cd86728c67 0x162431fca6300cd 0x2a8a320c0ab0b02))) (q (q (w 0x3840d9858710be 0x148c07441b381fe 0x170406b8053039a 0x2d6c2c2858710be) (w 0x2dc3cf87010f8e 0xcc11482390176 0x6cc133810d03f6 0xcc05d867301d3)) (q (w 0x3a20fdc9c90e76 0xce4e480330176 0x29606880a501ad 0x1074180878b0335) (w 0x2082074c66f0842 0x2d4068819b811a 0x101621184048b83 0x1b2428a85c111dd)))) (q (q (q (w 0x24364844d0012 0x7241cd45c18fd6 0x19141b689a88737 0x120a323c3c30736) (w 0xe5a09dc4b70276 0x6142de42d385a6 0x1f041ce85388cb3 0xd7432e439d8a32)) (q (w 0x19be1fa89988cc7 0xb2233ec5090359 0xe2423046638cc6 0x14d21c4c3f5047a) (w 0x19fe1f8845b063a 0xdf404383d10585 0x82c4a28484810f 0xf46274836f09ca))) (q (q (w 0xb12242c2650b09 0x1a0e4c486818052 0x198e35c86630d65 0x21cc13686ab0609) (w 0xfb428c87c1093e 0x1b3436388930926 0x1ae435a86c1006a 0x2a32182c6bd0d8a)) (q (w 0x24c401082c50a9e 0x2244217815502a2 0x60c46881b50272 0x1ad436085390a6a) (w 0xd436383ed03b2 0xb142ee88b08a9f 0xe2c29e80291122 0x138428d851d071a))))) (q (q (q (q (w 0xcec43486be8a3b 0x9e4152468b8d32 0x134c23080fb0d92 0xd436383ed0362) (w 0x19241b986f2854b 0x89434582a50802 0x1b0428e85350a72 0x1b1401a86c707da)) (q (w 0x4fc35f42a58d32 0x29b42678ab28d17 0xe341c58029054a 0x81c10684e903c6) (w 0x1b0428e85350a9e 0xd436383ed04fe 0xa9634c86c50d16 0x14ec3f980e50235))) (q (q (w 0x2c43a5849d0a6a 0x138429e40b187da 0x2d1208dc8f10a6a 0x167c2d385b70bbe) (w 0x5540a88021151a 0x116c1a8811b09a6 0xfb434580b1054a 0x1ad436080350d8e)) (q (w 0x198c18286990d8a 0x16ea058c6bd0d72 0xa7c2e9853507e2 0x138c0f084b704de) (w 0x82c52a820d083a 0x2fc09f82db023a 0x9fc35a86c10d7e 0x1a642e086bb0d8a)))) (q (q (q (w 0x46c41286be8237 0x2c434c85c10d76 0x105c514411b8d7a 0xefc410808d0cba) (w 0x1b12152c3870742 0x35459581b30182 0x43405f8b8101a2 0x1aec1c386b50d82)) (q (w 0x46c3598699054a 0x1aea060c6bd0162 0x1af406080090bb2 0x2c601a86c70162) (w 0x1b1a060c1070711 0xdfc4d1411b86ba 0x1e8449b820c8367 0xdc2152c267027e))) (q (q (w 0xcd216dc0b10982 0x145404343058a56 0x6ca043c6c90162 0x1aec0ec86b90686) (w 0xcd63b886b28367 0x105e1a187710161 0xd9c1b081b31535 0x2c40848757011a)) (q (w 0x6ce20b86b30d76 0x2c40d9836d0c89 0x6441e9874e8367 0x646058856f0232) (w 0x1d21e9c4410161 0xccc28d849d01fe 0xf8416185390a76 0xf4c32e86e30c8e))))))) (q (q (q (q (q (q (w 0x1ad436081910d66 0x2c435d81d90d72 0x6cc36283710d8e 0xdc408186c68323) (w 0x6460c886450d8a 0x11c219ac0b1066a 0xcd4161843d022e 0x6cc0c886b30ade)) (q (w 0x2c435d81d90d72 0x1aec0ec86b90786 0x2c20c8c6c90162 0x40c35941b386da) (w 0xd0c36480b10ee2 0xf040d986450d8a 0x3a081c1910162 0x2734058400f861a))) (q (q (w 0x2c41e086c90206 0x1f7c51441b38322 0x15bc35983358cba 0xd0e05881b30d92) (w 0x19442b81b112cd 0x1dcc16180c70cba 0xe8423383430d72 0x15bc35981150322)) (q (w 0x1b2408180b10366 0x2a9c19a86b8818f 0x15bc3598115018e 0x2c436481910366) (w 0x1b1431680c78206 0x19743ef86388207 0x40c35980870d72 0x21e0c880c70c8a)))) (q (q (q (w 0x64421c867b0381 0x1b1c36485250162 0x8e401f40c7810e 0x1ad436080ff0512) (w 0x97c32e80c70d66 0x64404386c70abe 0x1aca043c6c90162 0xf04363824f06ba)) (q (w 0x2d40c486b9006a 0x2c43648191010e 0x2bec33e40358cba 0x19ec2b582db068e) (w 0x1b240c885150872 0x45c35940c78162 0x31c08d41038162 0x62435c80350206))) (q (q (w 0x1b240c88087016a 0x98a01ac65d0162 0x7dc1c686c707c2 0xd451b836f0fbe) (w 0x2d40c486b90cba 0x19ec3648191010e 0x5f40f940358162 0x472043c4d509b6)) (q (w 0xe72063c0bf0626 0x40e1f48989013a 0x290c214849f0489 0x1ae400486bb1492) (w 0x2c422886b50d82 0x9b413585190d56 0x1b3436288731126 0x9b40814009806a))))) (q (q (q (q (w 0x1bc0684103806a 0x170c0c281cb01a6 0x8140a385b50b7a 0x22444348487093e) (w 0x40c327861f14c2 0x9b4439800903b2 0x1b3444986ab04d6 0x114435a86c10d7e)) (q (w 0xb2428c86c50162 0x1b8c01b4009806a 0x1b1401a82c90012 0xd609c83fc8013) (w 0x48419480f11259 0x103c50383c308e6 0x178c18c85ba806f 0x12c40d887a909b2))) (q (q (w 0x1b9438b85650556 0x1bc27688a480df 0x13941b982790ac2 0x199c04e8391071a) (w 0x128c1f0888f0e2a 0x1a141998a3f087a 0x2c4a037c0370e06 0x10cc00781ed09da)) (q (w 0x240ed80a30812 0x1bc49684090ede 0xde01b87030e36 0xdc208836713c1) (w 0x111c3f640378e26 0xcec240406f844a 0x1024208892c8163 0x46e12b80088207)))) (q (q (q (w 0x24b2090c31f0fc9 0x25920c4c433087a 0x130c0554191816e 0x9540e982aa8157) (w 0x1e1457087e68367 0x7060ff8559067e 0x74e3c281b70fcd 0xb4a0f9c86d10b9)) (q (w 0x78c1d141f7881a 0x1c740ec870e848b 0x7544b98948849f 0x956221800e83ab) (w 0x1952131c6f91279 0x19c4089809b1006 0x1fc38642c381f6 0x1d0c55c83d111de))) (q (q (w 0x2d445582ad089a 0x4fc00585150612 0x1fe161830f0e36 0x1d540d180cb02a5) (w 0xc2413580b70176 0x1d14156c13f0f66 0x1cdc10786ad00fe 0x1fe39881e70dee)) (q (w 0x12fc0a28981034d 0x1be2161c26d033e 0x1f1c0d342c985d6 0x11e40b28948834f) (w 0x1c320b2c3c10992 0xb6e00e82d383b2 0x1c6a187c22f11b1 0xc4e1e083c305a6)))))) (q (q (q (q (q (w 0x8242bb819d1619 0xc844af431f8416 0x2a41c5834b0a76 0xfb43ac882909c2) (w 0x1e0c0ea432983b6 0x22520eac7271572 0x8940fe87e30062 0xd843a285190a72)) (q (w 0xe5c4a481d507c2 0x7dc282836f06fe 0x11440578767059a 0x1c3428982db0e86) (w 0x24bc00a403183b2 0x240ec870d0062 0x15c40b2403180fe 0xb0c55540af84ae))) (q (q (w 0xe441c6812109d2 0x1fcc1a081830462 0x1ff43a283f90a32 0x31439888830ce2) (w 0x1cdc1c2892f0e1a 0x2592090c0af0e86 0x13a41ba87310586 0xd040c18231071a)) (q (w 0x6c37b87370fe6 0x19c41fc87fd002a 0x163c12a841882cb 0x1d1455c85150ee2) (w 0x1c343a1845102ca 0x48400a894b015e 0x1fc00480310e36 0xf6c20389e88063)))) (q (q (q (w 0x2be2288ab903aa 0x97c07c80491505 0x1a41a684b10ab2 0x252403082e5087e) (w 0x1d0c28c81d90e1a 0x3f4338406985b6 0xdb4046865501a2 0x1a420382a70732)) (q (w 0x1c3428980bf095a 0x103423540f983b2 0xea403080690836 0x1d1407c836f06fe) (w 0x2fc0ec870d015e 0x2401885d70e36 0xc6189811700fe 0x141a034c3f50ce1))) (q (q (w 0x14ec3ae820b033a 0x23b418e853512fa 0x11844c284210846 0x1a433881010912) (w 0xb6c3a180bf0e6e 0x1a601887270e36 0x19c4244808f15d9 0x354068801f0932)) (q (w 0x1cdc034810b0e4a 0xb6c3a180bf0dee 0x1a601887270e36 0x19c43be81011015) (w 0x24bc301801507c2 0x2be00487271296 0x38423083751675 0x27440387fb122a))))) (q (q (q (q (w 0x1ab4338810107de 0x1a4057870d01f3 0x1fe018872700fe 0xb9c06b876308c1) (w 0xc6405d8a7a815f 0x35c1ba83730046 0x1fec2c580d108c2 0x4041f7809d100e)) (q (w 0x59619b84608243 0xefc38681210ce1 0x1c9c37b873700fe 0x17ba018c0690062) (w 0xfd43d340698e4a 0x19c203fc82b0486 0x278c326419d93e2 0x75638186a30cce))) (q (q (w 0x7de38f81d90e21 0x8c633381d90cc9 0x95e38a81d90e0d 0x1f42153c18103e1) (w 0xbc18542cd87da 0xb6e2f08714805f 0x151a172c5f90e25 0x8ec2df430b844e)) (q (w 0xcd62c480e88627 0x1e121a1c0a501d1 0xf1c1c4434b8e96 0xd7620e8b68869b) (w 0xdbe12183f50a75 0x74a1b8c2611599 0x6fc29d88f9093a 0x824122820c837f)))) (q (q (q (w 0x76c3a041d39392 0xd221bfc237048b 0x25c05489c90482 0xd8403081a8812f) (w 0x2b2c357406186ce 0x320d4c69b0153 0x193a006c0170026 0x218c33440138a3e)) (q (w 0xe2625c829e8693 0x321cbca6d0355 0x199a1cec40b0826 0xd9c00643a39326) (w 0xf4e16085b8878f 0x76c4e485830fda 0xd1407982bc87b7 0x1f621c807d0982))) (q (q (w 0x135c26e831b148d 0x1861c0806081e7 0x1ab21c0c2610909 0xdb4321839b8736) (w 0xd9c2188ac086db 0x11e41e0847308da 0x3e28a800e86cf 0x102c28580390731)) (q (w 0xdac13b40398a4e 0xfa646f84da84ef 0x11243a883470f69 0x110c16843478a2a) (w 0xd1c5a781ad072a 0x142c351851506fa 0xb4633c856d003a 0xf521fec44d0d61))))))))) (q (q (q (q (q (q (q (q (w 0xf562898979138a 0x1dd2209c07f0d5d 0x25e4491839907ae 0x114428784130012) (w 0xdf428a804d05a2 0xa54148803a8827 0xd3c0d7807a8523 0x13c42384610c86)) (q (w 0xa84151810101aa 0xd9203dc6ad07ea 0x15a403d803b053a 0xe641eb83d90522) (w 0x11444bc83d51246 0x2d402682d10d5e 0x104c1be8515076a 0xec03f80088077))) (q (q (w 0xff428782d10d5e 0x125402c403b8d62 0x354423808f0132 0x1ab41fa80bf0202) (w 0x270c16886af0d3a 0xee358803b0d46 0x1ee354869d0241 0x16201dc03b0d42)) (q (w 0x1264210858100d2 0x12244c2801f011e 0x2fc08089c301aa 0x1ec31086a90d3a) (w 0x1ec35083bf0d46 0x34201dc65b0076 0x223415540698b4a 0x243c382250266)))) (q (q (q (w 0x106442c85a50656 0x13f428b852b0d42 0x158c35783bd07c2 0x157c238846f0aca) (w 0x15bc33c84390a2a 0x196c358803b0d4a 0x76414c86a080f7 0x1a9422086b08267)) (q (w 0x1ac42b781330076 0xec352807b0d46 0x2b0203dc6b104f2 0x11941938345060a) (w 0x764351807b0ade 0xd9c358803b0d4a 0x1a942b781d90d46 0x1a92099c6b10076))) (q (q (w 0x4cc350803b0786 0x27ac1b58770835f 0xec352856f04f2 0x4cc35081af00f6) (w 0x1a9413f82510d62 0x51c32c403b8076 0x29f42c6407b828a 0x196c2d287fb07de)) (q (w 0x122432d41338d52 0xecc062861c828b 0x6be090865a828f 0x2344bc82bb0cb5) (w 0x96c1658821041e 0x211c29c8643044a 0x11442b985190cf2 0xec356854d0a5e))))) (q (q (q (q (w 0x11c5a4420f851e 0x28c443e867f06ba 0x20cc05f811d0faa 0x1ab42a686a90d46) (w 0x83a12dc03b0a32 0x11aa107c25b077e 0x18cc1e1860500c2 0xc445cb83b880c3)) (q (w 0x143c165882104ee 0x1a941e1861d0c66 0x196a12dc37d041e 0x252c0048277905a) (w 0x175c352425b84b6 0x25da12dc25b041e 0xb40b5428f86d6 0xb605f84b310ba))) (q (q (w 0x1aac214826d02d9 0x290c43988930926 0x4c4453416b8a32 0x5242d885e705c2) (w 0x5ac25d84b9018e 0x4c605f8519005a 0x11c5af8555114d 0x5ac09880c70002)) (q (w 0x83c12d86a3005a 0xec354869d0a32 0x2b02098c3870d5a 0x103c2b882590992) (w 0x188435188b7077e 0x5b609886af070e 0x4c431086030d45 0x106c0a3420f870e)))) (q (q (q (w 0xd64321845d1416 0x1ab40808461069e 0xf840b686a5077e 0x18843518b4f05c6) (w 0x1abc107865b070e 0x83c5a789d90262 0x188435183bf0d5e 0x1872098c3870262)) (q (w 0xdf44e28a5d0f9e 0xe540248a5a828f 0x2b041db82c7028e 0xdf41df88b50a2a) (w 0x196c01986a48093 0x1abc3548603081e 0x1ac435384b31126 0x51e098869b0402))) (q (q (w 0x143c0a389690091 0x12617186ad077e 0xfa20a3c1e50011 0x74384416d8976) (w 0x154c01641e58e76 0x1c3443d8a450eee 0x83e0ec8707017e 0x96607f809b16c1)) (q (w 0x220fec1fd0011 0x2b400441f583ea 0x96e2868008815b 0x22148c76f0011) (w 0x19dc00442958f12 0xa764a580088533 0x8820b9c1e702e5 0x61c004422183ce)))))) (q (q (q (q (q (w 0x4d609a8008830f 0xda2150c1e705dd 0x6cc00441e783ce 0x2648080088367) (w 0xa8e2b889750205 0x193215dc0bb1421 0x34c07e804f173a 0x2e740ea42c781a2)) (q (w 0x88a168c04f019a 0x129403280f51076 0xb4406b80fd0c9a 0x8c404e82c7016a) (w 0x51c0fe42c78e06 0x9c41118079031e 0x129403280f50526 0x193407e81d480cb))) (q (q (w 0x3d609f871480f3 0x1e403280b50416 0xe340c384e9058e 0x96c08d86a3013a) (w 0x10241f087030d0a 0x119423181030462 0xdc0fb40658546 0x114438a896514b2)) (q (w 0x76c2b886e50e2e 0xe443e5802b02fe 0xe341ba8a67045a 0xf841188065014e) (w 0x10fc23740378e06 0x15c44de406586c2 0x1e417484aa80f3 0xdc032854b044a)))) (q (q (q (w 0x1c52032c5710e06 0xd84237841b1586 0x13bc35184a90956 0x15c414a85270236) (w 0x19414881f70e36 0x8c201bc117006e 0x26240e0406587f2 0x2d4220850080f3)) (q (w 0xdc032824e8207 0xac48241478e06 0x161c050c0a100aa 0x218c1c882bb06ea) (w 0x1a8c3728531013a 0x60c38b826b0b7a 0x14640a385390f82 0x9b43818037049e))) (q (q (w 0x1d8401e820a830f 0xb120c7c1db012e 0x14e40c783910046 0x25c0a9418f8a32) (w 0x1be406941538346 0x54c09681e903ab 0x16e42ed8187031e 0x1c5c136826b0b0a)) (q (w 0x146429c81830dca 0x1f0438d849d0d46 0xdc1278703028e 0x8bc04b807882a7) (w 0x7fc0c185190f66 0x23341b9886280f3 0x1b9438b827f0382 0x22f204bc1830a32))))) (q (q (q (q (w 0x12e427a8081056e 0x26242008648830f 0x22e409e81870722 0x1e404b8577042e) (w 0x7fc57084cf0972 0x1c6c24e81530ab2 0x14640a385390f82 0xdc12786e50e2e)) (q (w 0x8c203cc6a30e06 0x25e01b824f11b6 0x91a0a3c0f50d45 0x27405d81850b9e) (w 0x81c10684e9071a 0x9fc0c181470f66 0x25e04b87030dca 0x25c4be80f5040d))) (q (q (w 0x1943518037049e 0x1963818037049e 0x1c0c04bc3410461 0x1960328037049e) (w 0x82c27488630461 0x1c0c01b824f028e 0x5540d9880c81eb 0x3d410286a30206)) (q (w 0x19412f82ab0362 0x1e40fb856f022e 0x1e4112809680f3 0x79c3818037049e) (w 0xdc03280f50406 0x19607380d4806f 0x76c1058b6d1541 0x25e04f8b3680f3)))) (q (q (q (w 0x4ac3d9826b00f1 0x237c0364079825a 0x298426b8175042a 0x1aac4398893152a) (w 0xf0403e406d8a32 0xf1a03ec55f0ad6 0x11c400780e786c2 0x8ac189400f8872)) (q (w 0x127c0b78a8c81eb 0x5c04283b88207 0x5e301840d080e 0x1e5c179804b005d) (w 0x1b6a017c37d0596 0x10dc01740318062 0x2c00680e7074a 0x180c20684070782))) (q (q (w 0x31c52a4017802e 0x28c40b5402f827e 0x1c0c01687068097 0x18aa016c70d0a32) (w 0xfb456240858ba2 0x6840d287b2828f 0x5a42ea826e82a7 0x5be16f886a82d7)) (q (w 0x196c22e84210699 0x61e35186a50352 0xb920c7c4e30a6d 0x2fc01741a1881e) (w 0x69611287c8805f 0x520d8c08f0c81 0x56410829d015a 0x2e424b83df0c7d))))))) (q (q (q (q (q (q (w 0x28a2056c08b01c2 0x2cac04580ad0362 0x2cac0ad40ad81c2 0xcd2052c0e9014a) (w 0x108c3bb40b9803e 0x1a740c386ae8363 0x1a9434d865b020e 0x61e22886af07ea)) (q (w 0x6fa0d9c1d90c41 0x6a442b85390a36 0x1abc34e86a90d36 0xf8409886ad0cb6) (w 0xccc00e8115055e 0x1a6a08ac0170d46 0x1a8c0d981310736 0x45432d8643002e))) (q (q (w 0xa3c0468af6822b 0x6fe00b86a3022a 0xdac0df844108d5 0x21f435341bf822a) (w 0x1ac42ba84690836 0x1ab41b5801d037e 0x1a8c0d98131022a 0xdb432d4115802e)) (q (w 0x6cc098869b022a 0x4561e180170d46 0x1a940d984230289 0x61c32d4145822a) (w 0x741d081450076 0x24e20a2c1150d4a 0x146c23080c1066e 0x196c0d483f50a72)))) (q (q (q (w 0x1a74098869b021a 0x30629781150d4a 0x5143518049169d 0x1a8c30180c10d5e) (w 0x2c1414c4049828a 0x30602486a10ae2 0x20041aa83af05bd 0x46a08ac4b309aa)) (q (w 0x45424d854915ae 0x138402380c10d4a 0x1c6442e81f30a2e 0x124350869d0d52) (w 0x1534100855c8183 0x89c5ae41158966 0x30408a869a8263 0x21f40ec86af0a12))) (q (q (w 0x1a82060c0490d42 0x1ab208ac04912de 0x45434d40c18182 0x6b208ac0c10076) (w 0x14242b585150872 0x516024867906c6 0x1a8432d81a9024d 0x514093c6af0092)) (q (w 0x1a9406086b10076 0x9a440240c1822a 0x5e60bc87a2822b 0x6ba060c0c10d4d) (w 0x124350869d0d52 0x6a61ba89f4830f 0x6b62a682010de1 0x12cc0b68a3b0e15))))) (q (q (q (q (w 0x1244b886a0835f 0x139403d838c8367 0x10ac19d84870902 0x94442580e7078a) (w 0x12435083a10d3a 0x1a9435485b50c22 0x9b42de893b0402 0x12cc3558795042a)) (q (w 0x60c2a6869d0d52 0x1ab43e085190a72 0x1ee35380c10366 0xf041d882d90359) (w 0x15242b384f709fe 0x1c2a0d6c27f0d5a 0x156437885e312b6 0x22414083370b6a))) (q (q (w 0x126c44284d515c6 0x106c3548aad035a 0x1ab425982250742 0x137c2f187a8835b) (w 0x6ce49085590b6a 0x92423f80450fad 0x178c2e687a905be 0x6cc10a85b502d2)) (q (w 0x237c0cb870a82d3 0x1cc1028068837f 0x121c2da85c30396 0x6fc0d98169042a) (w 0x221426a817b066e 0x12435083a10d52 0x39430740698966 0xfac190839104da)))) (q (q (q (w 0x107c2128691023e 0x15c42ac86a5042a 0x60c2a484ef0a2e 0x6b434d80690936) (w 0x1aa411286ad0966 0x12435080c10d3a 0x1ec35785090d4e 0x178c344812280d3)) (q (w 0x1ce2da85bf09a2 0x1a94072c2511095 0x13540e5834f06b2 0x16d403985c3110a) (w 0x1a84259869d0926 0x80435483a10092 0x15341d086a90366 0x124c26840738966))) (q (q (w 0x1cc17a833709aa 0xa6c44840738966 0x1a041c64123866e 0x185c2ee84e50716) (w 0x5a62598453127a 0x1a94425879b01c9 0x5f426d834f02d2 0xe8434e86a90942)) (q (w 0x12435084b30246 0x1a941aa816882fb 0x1354044834f01ca 0x1a74354812302fa) (w 0x12cc02486a10742 0xf3c13685588113 0xcdc442831d0d22 0x22403981af037e)))))) (q (q (q (q (q (w 0x1a4356869d0966 0x1a603d86a70182 0x43c26d88870515 0x39c3218b710d4a) (w 0x1ce356834f031a 0x49c25482a10269 0xb3c28182e3074a 0xe0c279867900e6)) (q (w 0x145401d869b09fe 0x30420d80690d62 0x16c59c864280f7 0xecc17980b5009e) (w 0x106c167807300f6 0x1a6c35885150182 0x1a41c184ff0076 0x13c3be82be809f))) (q (q (w 0x30420d8679070a 0x1a401d8126809f 0x1a942d2899c80b7 0x2d434d805b028a) (w 0xec3b280490d42 0x1ac4060841b009e 0xfbc0b2404f80d2 0x124350865b0266)) (q (w 0x1a401d869b021a 0x30402783c10d4a 0x1240ec86a0809f 0x13e02786a300b7) (w 0x15dc10681431199 0xc642c640698176 0x94423c40738722 0x16c351827f0ae2)))) (q (q (q (w 0x1a9420884091582 0x5c203dc04f030e 0x124350865b0152 0x127416a40898a5e) (w 0xcec03d864f0d5e 0x1ab4259885d0902 0x138434e86a90076 0x1a9c1c6837309ca)) (q (w 0x13c1f0818700b6 0x2b0201dc0490d42 0x2d420884090772 0x1a6c0448a290d5e) (w 0xf8432d85a50076 0x1a8c02486a1009e 0xee0c386a500b6 0xf0426480e7095d))) (q (q (w 0x7438840498ae2 0x13e024871f03b2 0xe1c02dc1d9006d 0x1e4c037829080f7) (w 0x1fb2044c037081e 0x1db4148822514be 0x2954258881a8153 0x10b421e803b027e)) (q (w 0x7438380bf0ae2 0x124027808900f6 0x1ec28480a880f7 0x1240278089003a) (w 0x1ec107803680f7 0xf0c09b40498092 0x1262b88049081e 0x151203dc0790fd1))))) (q (q (q (q (w 0x2262928b2302e6 0x2a61368af30f65 0x1c2c3b080470901 0x14e441485b909be) (w 0x1fca060c23711f2 0x2ec2be40e587da 0xc3420a410f816e 0x15ac2a041238606)) (q (w 0x207415441278a4a 0xf8458d8279108e 0x1c4c2b6850b04ea 0x4ce037871b0092) (w 0x15942588a2305b5 0x238c13a832d15f2 0x4b41168509162a 0x1f2c13d84e506ea))) (q (q (w 0x199c1f7880714ea 0x15b434286e50e2e 0x4cc381806f0e26 0x29c333406f8092) (w 0x1be099870300de 0x46c148832d11c5 0x90c334413384b6 0x4de10a8920826b)) (q (w 0xdf445b80390749 0x9b4570403985ce 0x2a2c18e80128287 0x9640cc80048027) (w 0x344146803d0512 0x51604d823501ae 0x192a0b2c10d10a1 0x320b4c64d03b2)))) (q (q (q (w 0xc5a0b8c4430892 0x7640f2417383b2 0x61e21c818882fb 0x952004c56d0011) (w 0xf0c3c141898a2a 0x3e1e0800e831b 0x1820d6c01d041d 0x123454840618016)) (q (w 0x6fe24687ac835f 0x40a0f2c4bb0711 0x76402541038916 0x70624581c08097) (w 0x79e145825d0511 0x1c3a0f9c50f08f5 0x840f741fd805a 0x512100c09f01a6))) (q (q (w 0x3fc04d82350386 0x70e37d873b028b 0x80e0c2876b0b0d 0x1094229816d0f09) (w 0x2c220b6c51907e2 0x81e10587b3008a 0x73a107c43b0e05 0x13c40f9421783c2)) (q (w 0x91e09f87208447 0x23405188210e09 0x9d41a384448493 0x1ca4369850b14a2) (w 0xdf41128243046a 0x139c3de88dc84a3 0x4fc43488b30962 0x26c12887ec84ab)))))))) (q (q (q (q (q (q (w 0x247c37842518cd2 0x2a3c152418b8316 0x97618d89de84b3 0xa601580290345) (w 0x9c61d5833b0751 0x6ec4948ab11549 0x4cc0b3863c8377 0xb9213ac2e50d0e)) (q (w 0x295c383427b9156 0xa3609f87f08503 0xa3e20884090019 0x19aa149c0490d9d) (w 0x3214ac733105a 0x39a14cc435087e 0xf0c238846d080e 0x1e3214ec4410537))) (q (q (w 0x145c3ac42a182f6 0xa0e12f82830ac6 0xa8e39d81210ce5 0x19ca152c3c90795) (w 0x127452341c38386 0x2c50b40c18182 0xabe25888dc8553 0xf941f885330bed)) (q (w 0xafe4168664856f 0x182a162c1210ccd 0x8b40148af10086 0x1dac1c884e5047e) (w 0x29c1f787c514ce 0x1b5c36a86db0cbe 0x2d457e404383b6 0x272416480d0814f)))) (q (q (q (w 0x152c11a8230847f 0xb1e11e8340846b 0x17743c286831551 0x1eac2308529066e) (w 0x272456e811f08ba 0xfb447c852f1436 0x3e607c87268593 0x76437287170589)) (q (w 0x1372162c1d90e26 0xb3e4788af50696 0x5a41c883e10679 0x2dc2c380530046) (w 0x35c22080410176 0x3fc04e8add1452 0x1b9438b856b0462 0xb1c118402383b2))) (q (q (w 0x1ca2011c023049e 0x252020c9c90546 0x99401f4095820e 0x2fc39c80c302b2) (w 0x2c74006403f81fe 0x15b40b385090312 0x27c4394400d8016 0x46c00641678cd2)) (q (w 0x1c0c5bc8664801b 0x254c120872e82d3 0x22a151c7ed0346 0x1fc33242d18202) (w 0x28c07242d58e1e 0x2ac4038828a81cb 0xd4c18085ed07ba 0x1c61ab810d1392))))) (q (q (q (q (w 0x1d41a8842108bd 0x1d608380950116 0x2562dc86f90185 0x188c1f1832301e5) (w 0xe042dc87610ed6 0x4ac096803d040e 0x75c538825504c2 0x4fc4b08a6f0612)) (q (w 0x149429789c903b6 0x205c226866b038a 0x205c118803b01da 0x205c33488170ce2) (w 0xb6451785628187 0xc24544825f016a 0x1f22079c51514de 0x1ccc11b82b10506))) (q (q (w 0x15e428a844d01e6 0x3ce01d827f0186 0x51c4b088f90181 0xfb411b8583124e) (w 0x764079824f0e2a 0xec07689c903b6 0x8dc19440c18186 0x30606180c10e86)) (q (w 0x30439488670fdd 0x1bc36840c18186 0x3044c7804280df 0x3040ec806f1156) (w 0x14fc39940438076 0x23440f480348187 0xfb42c1896b14d2 0x13fc16c8254806b)))) (q (q (q (w 0x3ce28a83b50766 0x25c05b80bb060d 0xf4401a81db135a 0xc2428a81db0a9a) (w 0x29bc12f813f04e6 0xec02180c1089a 0x29b201ac0430186 0x25c05d8391093a)) (q (w 0xc243bd80a301ca 0xd4127871507da 0x10c01d81d903b6 0xd40ce8742806b) (w 0x9ec36940358086 0xd601a80c102ce 0xc2405a83c101e5 0x10e01d80350872))) (q (q (w 0x30618480b501e5 0x2c6c59782a90da9 0x1b42021c0350086 0x764021805b046a) (w 0x5340d14035806a 0x30e0ec871a8087 0x83452b825f055d 0x2141264147827e)) (q (w 0x12c426b8183094e 0xa2c12f821511ba 0x5940e287c9023e 0x21629280350076) (w 0x48c265819509a1 0x12c426b849b0a92 0x894114825f11ba 0x22c3e481410516)))))) (q (q (q (q (w 0xec0e28085020e 0x21601a825b0a4a 0x1bbc1e841078cd2 0x15241f0876b071a) (w 0x237425884d70936 0xa2c112822904be 0x27407087c90282 0x1ba4390810701fe)) (q (w 0x3b40e28515010a 0xd412d85250076 0x41e57a835a810b 0x2272042c44d0109) (w 0x60c34884a712ba 0x50626d84d706a2 0x50425885910ac9 0x2a2c47d811f04be))) (q (q (w 0x1bec2bc810d104e 0x9fc0e280850e52 0x197a042c03b0a9a 0x47e0428035001a) (w 0x404045809d0f21 0x3436b811f07de 0x9d2006c035010a 0x15343698a350312)) (q (w 0x3601a8085001a 0x21628a80a7028d 0xc1a006c00d0081 0x334067820b03c6) (w 0x4fc538805500a2 0x8408182ce814f 0xa340eb8a71096e 0x238444b80d9038a)))) (q (q (q (w 0x2a7c1f688f911aa 0x15e416485150506 0xd4006852f04fe 0xe5a066c44d0076) (w 0x163447d89150126 0x118419b835511aa 0x233a049c3ed08ba 0x6d40de8a57099e)) (q (w 0xf4453480a70192 0x2e0c08083ed027e 0x145401a803b0126 0xd622680cd001a) (w 0x1c8409f83d10691 0xd4006803b0a2a 0xb3c2998202801b 0xa2c11d822b1562))) (q (q (w 0x24540e28add0f92 0x1134006403591f6 0xb6427f821a801b 0x2d421c8629028e) (w 0x19aa049c43901e6 0x24c39986d5058e 0xf04007807d0ade 0x1cca007c03b001a)) (q (w 0x1f439686d5006a 0xf04049800f01f6 0x45c4e4803b001a 0x3e4006c00d001e) (w 0x1f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1805979735667294212),(4,1148557009039663156),(5,163),(6,1148536116707467349),(7,1148541064711929941),(8,123709823836305),(9,1416264757144101284433610294067160748764151856),(10,118211795271732),(11,15101255893),(12,68725651185693),(14,16980287575),(15,2147663877),(17,77077322999152655259574337),(20,4630945797),(22,963886877013680212),(23,69825901289513),(24,917568),(25,572015433302417437),(27,1013427578131193942),(28,76472749417889753648914594),(29,40),(31,34156065577775495415078941),(32,138553498501205),(33,238713322856415241),(36,16980385985),(37,38388006967750141831471170),(38,9076798002144061571207),(39,1144053408674095230),(44,19948751844240868136501252),(45,1013427578131193941),(46,51130847731741),(47,14905478176593689182237),(48,1013431976714739872),(49,572019281995571222),(50,4686035960620042592264),(51,1010193228122421062063626649629),(52,262462633429285465652918976519),(53,4685981960860659458085),(54,38388006967750141965844546),(55,77078356016751510473318441),(56,262472608100423056806730104849),(57,32039928803547739469381652),(58,34156065550753897650855965),(59,876624),(60,38387305779774817938227237),(61,38387305865350358489178150),(63,68725986730013),(65,47830500802579),(66,631424986090592601633240965161),(67,2292184664060767528668248936874000),(68,5192928284428498160179523526049845),(69,508960089374457885),(73,9408852906269714735145),(74,18777495539307656152099649470238605316),(75,29140413915141),(80,382843905705844741),(82,2535581006945450578922961417609248),(84,69827176079407),(85,1703885830509474444964259659137030),(86,153825244086817494131686460180931931275293),(87,534855083965820281250889596948),(88,495452590437032015),(89,563017031214661709),(92,20771479608897131142536888386907684870),(96,77077212327697060853096489),(97,14362214485),(99,69826438160422),(110,1148557009174118593),(111,77076990962235442539315332),(112,22542136090629),(114,563009333559468085),(115,15101280465),(116,1010196855158174857030407831584),(117,1315075283132653589),(118,7181180969),(119,110621398517234025747955790),(120,1148557008301678808),(122,15089999660526313381934),(123,15089828503949330661380),(130,572010484829118496),(131,831929862539108768027209236496),(135,213859440975876),(138,572019281391788079),(141,139101174472756),(142,6308945958),(144,477434892520013853),(145,123160135106767),(146,4161183751),(147,9408979022453854183644),(151,1315075283132653572),(152,35738087759892),(153,1148557006959288372),(154,1008875042450677813),(155,69826370838587),(157,508963389318750249),(161,69827176570927),(162,477417848747499549),(163,77078245372386786352111638),(164,10847144907794660253702),(169,7449518127),(173,1842008535035191302),(175,38388006936217796809031732),(180,963886875000078389),(181,38085074315869460088864812),(182,172884213875445636570832106997983241257004),(183,807175293178268782414738563078),(184,140202699579596),(185,8322211907),(186,68726725271643),(187,102266259734690),(188,32988906004525),(190,8322375767),(194,1824004582758588422),(195,1148541615004549206),(197,65289927034751441219412030),(198,1153045213960839328),(199,68726724984883),(200,2150190453584585924434242635489284),(205,14430150677),(207,3355828239),(208,1139532216122646624),(209,3557064724),(210,851242456342405152),(211,4685968424769251753998),(212,67076786659347),(213,32039928803546090068017158),(214,16979583063),(215,38085258954455229361668140),(216,572017632325853206),(217,2576138398512739563921089086472236),(221,14905446628855235551270),(223,277332120254960645426268094510),(224,21104030036376312076124459336202666028),(225,138546787131445),(231,122106193763040056035655730),(233,3910988990995329368068),(234,1787965337292046340),(235,508963387104108580),(236,712789),(239,722976025442998593239973699588),(242,314474553079813667132507963450),(243,3911007016940120309782),(249,1062973771169169572),(250,846777896022474804),(251,139652339761278),(252,29139205857302),(253,1134976933408022593),(254,1135024768069656660),(255,69827377741886),(256,29140413759493),(263,1013432525932642388),(267,122106193763040056035655739),(272,864796144500572213),(273,8707854111820072910996),(280,14363033628),(287,218256615145492),(290,292768064666509353),(291,123151745097767),(292,1008924520473862165),(295,138552828133500),(296,77077286114673363073630261),(297,138552894382177),(299,14363033702),(300,534855081420025466296696381478),(302,2555846082366163945044986089291842),(305,314468810091802611547631706116),(312,47834259382294),(313,7181492262),(315,8389042216),(318,4169401045560368373789),(320,954823599779553302),(322,68723033800733),(323,262463237744544753136515039236),(327,139103322218702),(328,1148557007965921332),(329,1139534415010627648),(330,16912269365),(331,32040297760945562395926534),(332,77379554494590914934702240),(333,1153045214564884640),(334,1153061707440627872),(335,309519165997544756919495245870),(336,62127776178221),(337,37782842811416859837104132),(338,53882311630898),(339,490925348289355796),(342,4685950432912005832745),(345,123314603001751481291939888),(346,262474421489161483201370275844),(347,20771479601469491128248604711125991468),(348,26374619235),(349,2751627271),(350,1076479072627450006),(351,116556621840437),(352,982956430162043181591093911573),(353,69825900986415),(354,15034138709),(358,116556621946973),(360,62128917159965),(361,14227996759),(362,1135023660840157237),(363,508967236468842544),(365,16980295782),(367,1468220762757849094),(368,1468229558850871302),(370,139103255052384),(373,3557031941),(374,116554742792225),(376,4575296993365510701100),(383,1139528366354497600),(384,15053020595190753755202),(388,56628405936150),(389,46733606740021),(391,68725651234869),(394,12839492374438441811996),(399,307041168638452084350478680086),(407,118761685311583),(408,954868682508107837),(417,2535581006945450578922960612229140),(430,53332421566486),(439,563009333559205917),(440,68723839295520),(445,14351972260597132320786),(447,562985691710398505),(457,38085074315868360040349718),(462,139103053717710),(463,4161183766),(465,117653516066869),(466,981902929958592674),(471,6632662411320140293001569326694466),(476,123709488226454),(486,14757823148216879308818),(489,262463237744585288282276175893),(493,37782842842948655171092521),(494,1842018981268160520),(507,10773132748769539981316),(511,292768064666263573),(512,37936372719621),(513,27381252195),(514,572025878663061551),(535,311992929939422362203222278210),(551,17614360195764927819169330526232313860),(571,26106183779),(580,68725987065885),(585,8523726907),(587,1842020080779714564),(588,5838544903),(595,1639378441399271468),(598,1099002018432434381),(609,22542538678277),(610,13503584176538181550126),(613,16040706222),(616,4575283464424686731308),(634,26391030702085),(637,62125158744081),(643,38085775481295445602713629),(648,35737282281494),(657,572019281593229374),(662,562985690569449504),(664,38387305766268417840873500),(673,876592),(677,5704745013),(685,69827377405997),(690,1153061708313116862),(699,4094124054),(701,105561505751093),(703,1769950938648330244),(704,1787965337157812228),(705,562979093835259945),(707,1823994134176776196),(708,1842008532686258180),(714,109408789782569),(715,262474118076930293647676858374),(717,3318049),(718,26391030824967),(720,3219749),(721,3252517),(724,3350821),(726,3252519),(727,3285287),(729,3350823),(730,1769972931565568044),(732,1783483730447679532),(734,1819512527466643500),(735,1842030525603495980),(740,3350833),(752,16979378263),(754,3252551),(755,3318087),(757,14794766178158820032578),(759,14610298737421724516418),(760,14942268070955837972498),(761,14757800630218742456338),(762,15052948535398095282194),(766,3318097),(768,140204712665261),(769,14765711573),(770,123709823819986),(771,3187055),(772,2150173131189781296628164591108116),(774,3318109),(775,307041168638452088749129302044),(778,3318111),(780,459414994304696340),(781,3219821),(783,69827377619015),(786,56629546967087),(787,3285357),(797,1134975282328281110),(800,10323037385189039406528903849940698339921562222596),(807,262472306053458114634320543810),(809,68726724976693),(823,68725986951197),(831,563017030140936269),(839,252559716987521837668862312452),(840,37480722203628425615786028),(847,2150098844208105591415721020260358),(859,69826370871318),(865,8275532637455916043283586448203842),(892,218257487486980),(896,69825498669118),(924,6912925703),(934,69825297276990),(939,5838733332),(943,51682885394454),(948,1134995625105686592),(949,50583239294995),(950,9408979022453115945148),(957,50583239565331),(959,69827176415297),(965,123314603042287727034376258),(969,1148557008301629628),(970,572025879736934462),(972,572019279445434400),(974,69827377725500),(975,69823350833184),(977,4026966052),(980,12027772588649064611918),(983,69825498636353),(985,4161183782),(992,69827377856604),(993,69823350874150),(995,8523227183),(996,508942496047636512),(997,414377898519330836),(1002,69825498636358),(1003,3557081110),(1004,563017031214399533),(1008,53329065574417),(1012,5704687652),(1014,4026966036),(1017,563009333223923732),(1020,139646433239073),(1021,53332018757661),(1022,7516889109),(1028,53332622934045),(1032,8523595835),(1036,9371954865036054929461),(1040,14430150804),(1042,56630687875113),(1043,53330676514864),(1044,563000534983155732),(1045,68723033915421),(1046,8389042205),(1047,123314344747336099095494722),(1051,47831507435527),(1055,563017031214342189),(1056,864759852227338293),(1061,1013430876867526816),(1067,68723839205405),(1069,495452589698629654),(1076,60480052314153),(1081,69827377872990),(1085,116556756279380),(1086,572025879736934494),(1092,1071978770998018193),(1096,62128782958640),(1097,69827377872958),(1100,508966136890007593),(1101,507923),(1103,572010485097168925),(1104,572010485097603104),(1105,5839044627),(1107,5839044670),(1108,307041168527758110209454997532),(1109,140204712845505),(1111,17594132381715),(1112,14610330271413866733609),(1115,139102651064525),(1116,4094124070),(1120,68723436593188),(1122,69826572509251),(1123,508960090381459488),(1124,7584178256),(1128,38085074315869460290191404),(1130,8389484636),(1131,53881573187643),(1133,68725651234845),(1138,123616465476733269268643844),(1143,1108007568553975958),(1149,46731995906053),(1155,8523702366),(1161,572024229395554336),(1162,2751725575),(1163,46732801286149),(1164,999917878962077719),(1172,14905446628855839596585),(1179,999917878961037335),(1181,122408425186410819356295234),(1182,119688342092277903713206338),(1183,1004420928631717972),(1184,906210194089666827543604756526),(1193,68723436593172),(1195,549493036985049138),(1200,56629211316271),(1202,2150190453584585924434242635448324),(1220,52232909922324),(1221,5838635016),(1223,5704802357),(1224,4026966045),(1225,4362510365),(1229,53329870954518),(1230,53330676203540),(1231,8187830325),(1240,6912761897),(1241,1153061708313141438),(1243,6308945939),(1245,14227628085),(1247,123153825849411),(1249,53332152655892),(1252,67),(1253,572024230469492801),(1256,5838979125),(1258,62128917299217),(1260,118761685901447),(1261,999917329072046230),(1262,35738289143837),(1267,69823350931504),(1272,68725181423645),(1273,563017031214440493),(1275,69823350849558),(1276,69823350874134),(1277,508967236401635369),(1286,51682885287958),(1289,314468809833471633322033012780),(1290,3136252770842604445716),(1293,16912310364),(1294,6308945982),(1298,5838782483),(1300,35736074240020),(1304,572025879535558743),(1308,53332421533776),(1309,62127776063527),(1312,307043285955867485617433182274),(1318,38387564236863727164506116),(1319,14905446628855973748768),(1321,60480052158502),(1322,60480052051990),(1323,60480052076566),(1330,13503521126143398363185),(1334,342311506039324676),(1335,56629010014249),(1336,56628070391816),(1340,12027628455864977121286),(1344,69827176546369),(1347,15089914069593136472110),(1349,53330676531248),(1353,508967235126427693),(1368,1819512527936544812),(1373,123151745458197),(1375,139646433140757),(1377,572019281996005417),(1379,563000534983155748),(1380,14905446628856040955950),(1385,418881500093194260),(1390,62126769430560),(1391,1842018981268070406),(1392,572024230469156911),(1393,572019282331312175),(1402,62129655373872),(1404,1008928926910283980),(1407,463924642386616327),(1409,2555846079644937008643969332379670),(1414,307041168638452088749129244700),(1415,307041168638461097597651427356),(1416,60480052453383),(1427,2150098845719558045365482201071620),(1429,47831507533831),(1434,262474119257666047147430453287),(1437,364829504176177156),(1441,6845800469),(1461,69825095983126),(1462,69822545518633),(1468,53332152852509),(1472,53332152754193),(1473,6845898785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595268 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xec39883c10125 0xb14006c00d001e 0x16c01186d0801f 0x30c00681d9001e) (w 0xfc4463400d801a 0x60c1aa84d0801f 0x15a425884d713f6 0x24fc12f826104ca)) (q (w 0x149408688270516 0x1c1428a854d0e1e 0xec006870d038a 0x1994198827c8047) (w 0xec386802304fe 0x1b3a011c00d0e0a 0xd600680231156 0x16e006870505aa))) (q (q (w 0xeea03ec2ed01a9 0x118405a84cd0b2a 0x145c080853501a2 0x21433282cd09fe) (w 0x14543f0864b0226 0x1c3c13c854d127e 0xec3868705006a 0x3438380230d9e)) (q (w 0x32c2cf83f6810b 0x14d2053c4c3021e 0x7840b5849f059a 0x83410584b70a2e) (w 0x2140538281028e 0x1b843848707027e 0x1c3c02d854d127e 0xec3868705006a)))) (q (q (q (w 0x1c1a011c00d0046 0x3401183c10126 0xd5425340238076 0x199202dc4d7006b) (w 0x5a43824085801a 0x1992049c023001a 0x1c0c38486e1015a 0xec08680230126)) (q (w 0x2b600687050e1a 0x48c0e884cb01b9 0x9e408982ab15f2 0x15b409982910236) (w 0x2e0432580ad0d9e 0x24c38287030e1e 0x2b601d800d0046 0x16a407a84f503bd))) (q (q (w 0x209c07483430476 0x30e0e28a8b021a 0xad427184550165 0x289410580550172) (w 0x1ce45388825023a 0x2ce05f835d027e 0x35405c814d1449 0x21205cc0bf1656)) (q (w 0x1c2401d80b90202 0x1c14381870d0dc2 0x21600680ad0046 0xd543c5829701ed) (w 0x236c0b540b986a2 0x127c33282cd03a6 0x4e402a80b909ba 0x2140a881570b3a))))) (q (q (q (q (w 0x2fc1ae854d0166 0x1b8404980ad0186 0x8c381870d0e12 0x216006803b0e0a) (w 0x83410581e102d5 0x32c0a7807c8197 0x2fc04281b5037a 0x1c1404980ad0186)) (q (w 0x1c3437087090a9a 0x3401187030076 0x199401f825680fb 0x8c38186e10e12) (w 0x1c3403e870f0526 0x9741d44085801a 0x146c44c8af50a76 0x8ec4f9849f09c2))) (q (q (w 0x13d44c54093838a 0x224417040ad80aa 0x4f414389b71146 0x179c13081c5027e) (w 0x30e05f80931562 0x28940aa84990b0d 0x2fc0498ab10186 0x2b40e981c5015a)) (q (w 0x24e05f81c50126 0x2fc4d984b10501 0x21404986cf0ade 0x1c34011870308a2) (w 0x153401d87090dc2 0x30e12f807d001a 0x127c09f862f1281 0xcec023857f02b2)))) (q (q (q (w 0x287444d81d3041a 0x153405680c3114e 0x1c3404286e10e12 0x8c38180bf0076) (w 0x26408840cd801a 0x7c2de898b0b36 0x8240e981e100aa 0x6d40e381bd0186)) (q (w 0x153405f8093019a 0x21422886e10e12 0x1c34011870300fa 0x82a006c03b001a) (w 0x14d2011c1e30102 0x267203ec5390306 0x27242c38185016e 0x2160ea85b88103))) (q (q (w 0x994130823707b5 0x5c401c83b08187 0x2c1be8515116e 0x66c1514039877e) (w 0xe7c335866d0c4a 0x3401c863b1336 0x37c00d825105b2 0xefc1d8804d018a)) (q (w 0x145447780b506fa 0x54005800d002e 0xdf428a83bf009a 0x30414a401b801a) (w 0x6c00683bf0072 0xe6061837e8037 0x14541df804d0029 0x113400d800d06fa)))))) (q (q (q (q (q (w 0x13611b88408037 0x3060d18b0d0fd9 0x30e248848d1501 0x31613681530ab9) (w 0x92a066c1370c1d 0x3660f681ef0256 0x99c1228125164d 0x2c3c0f740dd96da)) (q (w 0x4fc03d40df83da 0x3ce0dc84da80f7 0x9b40cf8a3b034d 0x8bc12085b881eb) (w 0x3e6005817681ef 0x2592005c00b0749 0x40e0ed889b0616 0x21ca089c0bb05bd))) (q (q (w 0x1a7a08dc4b90852 0x76c581411d906e 0x2044143411f817e 0xa72091ca0d136e) (w 0x152c332412b8ade 0xd7415a4133846e 0x76c05f87d50402 0xeb209bc423136e)) (q (w 0x206438841398192 0x11544db82b4827b 0x54c07a414187e2 0x4942cb40f583b6) (w 0x53e1ff81ec828f 0xe7c06d86f90b25 0x2044135821f083e 0x1e8c01389c90a42)))) (q (q (q (w 0x76c0f680910136 0x25940c0806a81b7 0x1e8c0f680270122 0x2a4a013c9c903b6) (w 0x28e41bd406b82f6 0x4bc2cf847709d6 0x12e4212855682ab 0x72c2e485e882af)) (q (w 0x59606d83da82b3 0x199a0b3c2db0e65 0x1ba0b4c673003a 0x32037c01b003a) (w 0x1b5a0b8c01b02d2 0x1cfc39d8a810092 0x1b420bbc491091a 0x2dc06e41818092))) (q (q (w 0x254c04240dd93f2 0x60e149870e810b 0x1a7a0c0c1810e39 0x26c0b44189819a) (w 0x63e0c781ec832b 0x19c20cdc09b0cd5 0x6c38a419d828a 0x5140b4419f8e6a)) (q (w 0x1d1c00d871c834f 0x6560ca86188373 0x3be318893d01dd 0x1c8a0e3c1450cc9) (w 0x1b420e8c48d1462 0x1caa0e9c6df0036 0x36a0eac7130036 0x2c9c0a741df845e))))) (q (q (q (q (w 0xb0c13389f7024a 0x53e048809f03b6 0x6420f1c01b0ce9 0x1cfa0c8c1db12c2) (w 0x199a0f4c7170036 0xa9c0c741e383c6 0x9cc15642018482 0x5fc0d14203827e)) (q (w 0x5e44f342078fda 0x3ac3f641798466 0x202430740eb8f46 0x1e2c0ed80eb054a) (w 0x24ec4ea81cb09ba 0x16fc20185bd09a2 0x16e42d185b50b86 0xb4430780ea8413))) (q (q (w 0x8262dc85a30412 0xae41c885f111ad 0x27c2d585b108aa 0x1a3c0a482eb0052) (w 0x107c44d87b3024a 0x824408826b01b6 0x134408384dc81b7 0x154416b8086820f)) (q (w 0x41c17b85f509d6 0x72c1c885970f66 0x17400180010052 0x68c11f812f01fa) (w 0x76c075860f0136 0x170c2df84030bfe 0x36c2dc85a30b6a 0x10ac1b983cc8007)))) (q (q (q (w 0x16bc15c861509d6 0x4940a485ab0b62 0x124c19f889b0f66 0x14840ee881104d6) (w 0x1a42001c0db0006 0x147c21284d706aa 0x2a406287c701ea 0x193a02ec0030976)) (q (w 0x3d426b8891063a 0x147c2ae84bb0f8e 0x12ec02e814304da 0x49434740038006) (w 0x8b40f6405d8f66 0x24ec033408783ba 0xb4404385bf0b7a 0x35a062c09b0202))) (q (q (w 0xf604d81f9007a 0x1c4a06dc3910be5 0x60c38240f58302 0x3ce1ac80f2820f) (w 0x16fc0d7833f00cd 0x1eca033c101010e 0x7bc09780010292 0x18dc0ee85a10b66)) (q (w 0x626281af0c5e 0x171425381cb15e9 0x5242d585ad0c36 0xcfc4ea87b3024a) (w 0x37a000c00105ea 0x6033800103b6 0x135c2e183590395 0x21c26885b509aa))))))) (q (q (q (q (q (q (w 0xd426d406785a2 0x17140e5803589ae 0x16ac2d6810b0c36 0x2ec02e814905d6) (w 0xc7c05b80df1172 0x19c06081a30fda 0x2502000c1db0002 0x18ac2e281cb094e)) (q (w 0xd641a883550c0e 0x5542cf85a90b46 0x234410e80eb0f46 0x27c048805d02d6) (w 0x60ed80010146 0x1caa033c1710ce9 0x6e407a801b009e 0x35c1758058809f))) (q (q (w 0x28ec0cb805a8183 0x1ecc0cc803480b7 0x92c2e6862700b6 0x2ec05b80c10202) (w 0x54c3f680f30726 0x13c000816103b6 0x404d80668003 0x1f0a000c6d50006)) (q (w 0xe0988267028e 0x27c048826700b9 0x264c0f140038006 0x4c57040038006) (w 0x45413484db1122 0x67c0db8ae30976 0x2cea000c0010006 0x1f2c230877b0056)))) (q (q (q (w 0x4041f787fb007a 0x401840038146 0x40a2866a8003 0x1c6c00d87448003) (w 0x639680008027 0x201ac1210ce9 0x65412740019392 0x600085e10742)) (q (w 0x402dc19b040d 0xacc22a80da8003 0x1c042918811039e 0x6242c38589000e) (w 0x2dc10280310c1e 0x35c06987210202 0x1b540a6814b0092 0x2db403c82bb03da))) (q (q (w 0x66c0d1812d01ba 0x76c1d0872d033e 0x1ccc02d80011392 0x10c4c5400182ce) (w 0xa72003c0bf0fae 0x332021c56f0ed2 0x124c013806b018a 0x9e0ed82c30966)) (q (w 0x1642dc84b701e5 0x35c11f80b705d6 0x40401e8087040e 0xf64e4809b1336) (w 0x272400d80270cea 0x1ea41ac815880b7 0x123424780770a86 0x16c17e815d02c6))))) (q (q (q (q (w 0xc202dc0010062 0xf43334027804e 0x16c00087170e36 0x340d681f6807b) (w 0xf601e83a1003a 0x112c15e88890cad 0x102c1ce87e10016 0x22dc4108603011a)) (q (w 0x2d4101871f077e 0x1bc00e83091362 0x362005c001007a 0xc2a585cb042a) (w 0x25c388810f0146 0x76c53783090406 0xf400589bb001a 0x89c0c840038002))) (q (q (w 0x99c4fc81790512 0x19d4005c9c90186 0x6c086899305d6 0x2a01ec0010006) (w 0xc000810d05d6 0x16e0be87168017 0x340fb405d834e 0x74372805c80cf)) (q (w 0xc01e800b00ce 0xa450a82ea8007 0x21c2dc85a3025e 0x2e3f4854b0146) (w 0xf606684b30061 0x60a02ec1770e45 0xb9407a81d9003a 0x2724101803a80df)))) (q (q (q (w 0x13e02781d2810f 0x1be03783a1010e 0xc0428f89570efd 0x12f423e835f064a) (w 0x2c2043c7c303b6 0x2a040d9855d09be 0xbaa058c2670186 0x12cc17880870212)) (q (w 0xa401283150162 0x2a1c2c385fd0c1a 0x226c09281311592 0x53c0d187ed0586) (w 0x30c0ed826702f2 0x1bc4c9806f0742 0x184a012c0010006 0xcec3d4842b0bca))) (q (q (w 0x157426f851f0902 0xa625f82690ab2 0xe3c1b9842b0e99 0x16f401584bd0c2a) (w 0x5e43f481030162 0x28c01480c304ce 0xe8401280298616 0x96000800300de)) (q (w 0x71a015c3a300dd 0x16c037802b003a 0xac0ec80288057 0x4001806f004a) (w 0x1b9400b86e0804b 0xa60b9898f0dd2 0x1c42012c003004a 0xae00d872b002e)))))) (q (q (q (q (q (w 0x12b427c82210111 0x64c0738469030e 0x49c3b680f10ad6 0x142c0d083c30e3e) (w 0xac03382e5003a 0x2260088656810f 0x7a40a2800d0ce9 0x94043838703b2)) (q (w 0xc037827f0052 0x1bec01340038002 0x9600180010e76 0x92013c1450ce5) (w 0x162012c0030386 0x38c07e80210106 0x1fb43ab898b0e72 0x1c7437d809b0346))) (q (q (w 0x863398729002e 0xf0c14d818d0531 0x8437d82028053 0xc01280010e1e) (w 0x81c161800a8043 0x2e39d80a303b6 0x152c10382c30079 0x2c051873b03b6)) (q (w 0x2e39d86fb004e 0x2c37d873b00f5 0x600180010042 0x43398b790371) (w 0x10c36e400b8006 0x2c0138729001a 0x43a3873b0df6 0x4a40f940018006)))) (q (q (q (w 0x122c07287088007 0x7940b687c08017 0x8644981ff0e02 0x108c30f81390209) (w 0x9e03f81e2804b 0x4da01ec00d0e21 0x14640e884230cfe 0x294c0f6404388a2)) (q (w 0x254c22c82b71476 0x139457f4059896e 0x56c47280d505ba 0x24404f80e9092e) (w 0x11540a083ac80df 0x1b0c15a407b86ba 0x27c588885b02b6 0x1bc064835d0122))) (q (q (w 0x15bc08b802880df 0xf4389871f0053 0x27c40f140838056 0x922041c1d30106) (w 0xd3c03b4087802e 0x28c3f983e11096 0x122c38b80170e12 0x18203bc6d7022e)) (q (w 0xb82030c3e10836 0xddc5b583a7017a 0x2058c2fb084e 0x20b433340bd84ee) (w 0x2642060c0170002 0x3da062c133046e 0xdc36840cd8582 0x2140a68078806f))))) (q (q (q (q (w 0x2a43f4807700f3 0x28c4c78201122e 0x3040628519057e 0x1fa203bc001017a) (w 0x80448b8b6d00f2 0x126c11140858146 0x230432983e10252 0x77c06640a3861e)) (q (w 0x1e40d140a982ca 0x156c5b68519133e 0x1c4a03cc1db012e 0x267c03c80a9010e) (w 0x21e2ad8b6d0a32 0x21c39182530e2d 0x21438240878a5e 0x1e2042c9bb0e46))) (q (q (w 0x77c00585b90582 0x26ec5b6855b010a 0x403b80bd010e 0x1bdc46286ec8017) (w 0x156c13583d280ef 0x1dc4e8800716da 0x241c08b806080ef 0x18603b857b11aa)) (q (w 0x1841d081d90059 0xb600080bd0016 0x3bc0df85e50161 0x108c02180250cfe) (w 0x1c9c28c84051462 0x48a012c1d1000e 0x274405f804b0aaa 0x20fc0e88007013e)))) (q (q (q (w 0xb428c89bf004a 0x1e05e80010016 0x404181e90071 0x2e05e8451000e) (w 0x962c184e3107d 0x4005802703a9 0x674018400b800e 0x2f2013c7370dee)) (q (w 0x12016c0010072 0x20dc09684e70276 0x26c142882b0e6a 0x1601286ff0cea) (w 0x126c302850303e5 0x640c7812907c2 0x66165809b050a 0x1400c80290cbd))) (q (q (w 0x19d2002c1d9007a 0x14121804d0052 0xf405e8001005a 0x9c003800b03b2) (w 0x6608c812a800b 0x142bd80290e7d 0x2c0ec803d0002 0xdbc3364005800e)) (q (w 0x4f201cc48b0e46 0x4ec3904043801a 0x20ac41b869f09ce 0x19a437480250136) (w 0x11543af404b826a 0x7c40f58ac70192 0x1ec267853a809b 0x6d408e80c900de)))))))) (q (q (q (q (q (q (q (w 0x294026812d004a 0x20a402c811c80c3 0x113a02cc0a5004a 0x23404880cf0146) (w 0x4b4335806100b2 0x198416580a5009a 0x10c025807f004a 0x1c0058005004e)) (q (w 0x9408f8001017a 0x2f4013800b000e 0x401c802d0002 0xc0a84001800a) (w 0xa3c008400388ea 0x99c09f8258800b 0x2e0fd81b8800f 0x22a40eb80b90541))) (q (q (w 0xd7403a812904ca 0x2a2c2bb801f122a 0x894068808d03ea 0xec3e481c50422) (w 0x9fc39d86fb017e 0x43a1800b021a 0x1ca400b871c8017 0xfc0b4400b8016)) (q (w 0x961d0873b0df6 0x226c10680471499 0x2fc13386b7114e 0x59a013c1c5015a) (w 0x2c1d08743004a 0x106c16c89da8017 0x18c5618869016a 0x6e439987430966)))) (q (q (q (w 0x59a012c03b0e3a 0x941d0803b005e 0x174c056857e805b 0x784065826f037a) (w 0x2894105820d096e 0x1bec39c813f14ae 0x59c01d80bf0e76 0x2c1d08743005a)) (q (w 0x2d40c5400b804a 0x9625982670d6e 0x541df89d90739 0x2b0a016c0010c06) (w 0xe64e4806304c6 0x59a016c02d0015 0x40404580e10072 0xec38d805b0cce))) (q (q (w 0xe6005801d005a 0x8e413280e10129 0x24545458667042a 0xbfc08681c50f92) (w 0xfe00e86e5070e 0x3e437c82131161 0x12c42638a5709ae 0x117420d856502ce)) (q (w 0xf841ce810101c2 0x9e4300849b0cce 0xfc004856d0522 0xec38d86e500b6) (w 0x2c00e80390e3e 0x1c6a004c001005a 0xec33380ff0f32 0x74016800901ea))))) (q (q (q (q (w 0x6943c940398016 0x199c07f80390e3e 0x24389871b01ea 0xec016800b003a) (w 0x23c24c86408013 0x270c04c80d51436 0x14bc08083f505a2 0x2e00080bf1392)) (q (w 0x99c144823d0ce1 0x19c200ec0090026 0x19aa00ec01d01fe 0x240f185191396) (w 0x2400e81c510ae 0x9c453c401d8076 0x16041bc8a251146 0xb605f89c90bca))) (q (q (w 0x14b401680ed0b71 0x14441b8801f1656 0x24a00fc009017e 0x272433880ed004e) (w 0x7c07f810d0012 0x5ba00ec03b003a 0x2724336866b075e 0x236c50981c0803f)) (q (w 0x227c3e08a1b00fa 0x3c48a801f07ea 0x14644e4852f1226 0x21f200fc0310012) (w 0x9e00a83bf065e 0x5c00080090e42 0x7e018801f002f 0x16d410585e30225)))) (q (q (q (w 0x120c24f861f09ce 0x9ac136806d090e 0x1c5409f87950966 0x2e0a01cc9c90e2e) (w 0x5c0008009004e 0x240188039003e 0x2341f080ae802f 0x20843018015077e)) (q (w 0x416583870056 0x134c0018482802b 0x10bc0ba849b099a 0x78c244866f06a2) (w 0xb2c0f489c9001e 0x752001c009027e 0x1c7c32680030032 0xe09f84fb002a))) (q (q (w 0xe1c00d87f90055 0x75408081e2801f 0x3ec007871f0256 0x5c0e9819f0006) (w 0xe01d801d0062 0x3e05f80651315 0x744063867f1669 0x11440d887d50846)) (q (w 0x19aa00ac519017e 0xfec3e04017805e 0xd6c4644019893a 0xb42fd80190bde) (w 0x3c02b805100aa 0xbc4e48015002e 0xc408d80bf16d6 0xc00e803b0012)))))) (q (q (q (q (q (w 0x5600e8030801f 0x12dc05981bd0195 0x272409f8a5704e6 0xe1c005866b017e) (w 0x24001801d0076 0x2aa005c015001e 0xb42cc40178002 0x1d5c06980550222)) (q (w 0x1ce451284fb002e 0x19ac05f89c9027e 0x1f640654017870e 0x82c25b84e30a0e) (w 0x4fc52b8273041a 0xa4390401b817e 0x5c00d87350daa 0x24001801d0016))) (q (q (w 0xe01d8015001e 0x2b0c21284531481 0x8c2bf40098966 0xb7c1c685e30986) (w 0x120c212804509ca 0x4fc561806310d2 0x4840f1400b8966 0x1ebc388400f8e7e)) (q (w 0x199200ac1d9001a 0x3438887090066 0x244c53240178006 0x6ec10c8493027e) (w 0x30c3cf82891252 0x6e31a810d04ce 0x52402984b30399 0x16b42c085c707ba)))) (q (q (q (w 0x244c49e893b105e 0x86440884931172 0x5ec1f683eb1152 0x171c0e6401d8002) (w 0x1c456f81850f16 0x1174230842500e6 0x1f1c0bd80bb003a 0x79c144889b0242)) (q (w 0x99c061879f1142 0x5c006800f021a 0x71400d400f8006 0x131200dc10d0f3e) (w 0xa840bf833903ae 0x7145458ab100d6 0x293c00d874515ba 0x23ec07680810c6a))) (q (q (w 0x3400b800f122a 0x272400a810d0006 0x1cfc01a400f8006 0x842f98216802b) (w 0x17ac509889b1126 0x57c24e841f1276 0x55c16687c100fa 0x1c3c0fe85190742)) (q (w 0x1c34384800d0e22 0x1c1a00bc0010006 0x19941f383f30012 0x14bc386803b0e22) (w 0x2724001800d002e 0x1be44578580802f 0x38448a845d127a 0x5c33281010116))))) (q (q (q (q (w 0x1c44384870d0076 0x5e001800d1392 0x160426784010355 0x24f444d889300d2) (w 0x55c24e815f0a62 0x1f04018807d0242 0xb3428c88d50f3a 0x3c22889c90082)) (q (w 0x401d8003002e 0x3400b89c9002a 0x24335401b8006 0xfbc1f183eb0ce2) (w 0x2c33540098a5e 0xc409081d91392 0x5c00d803b0012 0x29b2004c9c9001e))) (q (q (w 0x115c07087fb122a 0x2324483866d0352 0x2424882f9091e 0x3c00b803b0062) (w 0x344e48017002a 0x405340098006 0x2e569838c8003 0x1c12007c0090e4d)) (q (w 0x3fc118401583b2 0x170c02981cc802f 0x1f1c2de85b50b0e 0x35c11c82290176) (w 0x3fc4ee8a290516 0x1c44d86710ffa 0xc38687371392 0x1cc400783c104ce)))) (q (q (q (w 0x1e1d080130062 0x1c38d800305a5 0x1394005864e800f 0x21a424189890676) (w 0x1c84005c4b31586 0x1c1400389c91576 0x91c1d087230006 0x2a007c0090076)) (q (w 0x609f80630002 0x3c00480150e25 0x14328400b8006 0xa2c05a81c90772) (w 0x1c1c04e80ff01a2 0x99c01287330cd6 0x12439940058782 0xc002400f8daa))) (q (q (w 0x3a002c00b000e 0x14083805d0002 0x1c00489c90006 0x2c01d83a10a9a) (w 0xb6448c820a800b 0x3e241848709ce 0x21a41e0893714a9 0x1c1c43d820f027e)) (q (w 0x9cc00040138742 0x12e43044001827e 0x29b200ac89303fe 0x543b583910142) (w 0x2d0c1fc80190576 0x4c000872d0cd6 0xe8400489c90006 0x1c005803b000a))))))) (q (q (q (w 0x1c0c0d681fc8003 0x5c14540058006 0x1600080048027 0xec0e282670025) (w 0x7640038003006e 0x6000800b000a 0x161c14780530111 0x2ec02f80d70772)) (q (w 0x28a407f80b5016e 0x13c0dc8abf03c6 0x34395400583d2 0x236c1b9829e8017) (w 0x2afc0f187f3071a 0x3c1f084b7096a 0x13ec32b843b0022 0x141e0819f027e))) (q (w 0xec01e89c9001a 0x2400380010016 0x19a002c3a10006 0x280010006) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u114 (R u100 Z2676 100) 114) 116)
  have u120 := (R u116 (R u114 (R u100 Z2685 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2687 100) 114) 116)
  have u84 := (R u116 (R u114 (R u100 Z2689 100) 114) 116)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2595268 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1352 27),Z2353,Z3697⟩,⟨(R u1 Z408 1),Z1608,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3992⟩,⟨(R u12 Z790 12),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4102⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),Z3321,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1475 85),Z2387,Z3774⟩,⟨(R u12 Z474 12),Z1650,Z2769,(R Z4023 u84 84)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u57 Z3118 57),(R Z4134 u115 115)⟩,⟨(R u21 Z1142 21),Z2170,Z3489,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1518,(R u79 Z2418 79),Z3899⟩,⟨(R u27 Z528 27),(R u101 (R u65 Z1704 65) 101),Z2829,Z4044⟩,⟨Z946,(R u101 Z1985 101),Z3205,Z4161⟩,⟨Z1198,(R u100 Z2254 100),Z3545,Z1198⟩⟩,⟨⟨(R u79 Z331 79),(R u27 Z1554 27),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3947 u78 78)⟩,⟨Z672,(R Z1788 u36 36),(R u57 Z2924 57),Z4081⟩,⟨(R u21 Z1050 21),(R u100 Z2042 100),Z3259,(R u21 Z1050 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2329,Z3641,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,Z3742⟩,⟨(R u65 Z443 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2700,(R Z4003 u115 115)⟩,⟨(R u12 Z794 12),(R u101 Z1892 101),(R u121 (R u114 Z2977 114) 121),Z4118⟩,⟨(R u85 Z1104 85),Z2135,Z3327,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1503,Z2399,Z3816⟩,⟨Z479,Z1655,(R u114 Z2796 114),(R Z4028 u84 84)⟩,⟨Z883,(R u101 Z1934 101),(R u121 Z3138 121),Z4139⟩,⟨(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1522,Z2425,Z3905⟩,⟨(R u12 Z566 12),(R u114 (R u100 Z1750 100) 114),(R (R Z2854 u115 115) u120 120),Z4049⟩,⟨Z959,(R u101 Z1998 101),Z3209,Z959⟩,⟨Z1202,(R u37 Z2281 37),Z3551,Z1202⟩⟩,⟨⟨(R u79 Z344 79),Z1562,Z2482,(R Z3952 u78 78)⟩,⟨Z687,(R u116 (R u100 Z1850 100) 116),(R u57 Z2928 57),Z4085⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2050 100),Z3263,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1305,Z2335,Z3651,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),Z2369,Z3752⟩,⟨(R u12 Z462 12),Z1636,(R u37 (R u21 Z2720 21) 37),(R Z4009 u120 120)⟩,⟨(R Z801 u15 15),(R u101 Z1898 101),(R u121 (R u114 Z2981 114) 121),Z4123⟩,⟨(R u85 Z1110 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3417,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1510,Z2409,Z3821⟩,⟨(R (R Z506 u76 76) u78 78),Z1659,Z2806,(R Z4033 u84 84)⟩,⟨(R Z908 u50 50),Z1957,Z3167,(R (R Z4150 u115 115) u120 120)⟩,⟨Z1182,Z2217,Z3505,Z1182⟩⟩,⟨⟨(R u12 Z149 12),Z1530,Z2435,(R Z3911 u115 115)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u114 Z1755 114),Z2869,Z4069⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z3226,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1216,(R Z2299 u173 173),Z3604,Z1216⟩⟩,⟨⟨Z372,(R u79 Z1582 79),Z2486,(R (R Z3957 u78 78) u120 120)⟩,⟨(R u79 Z751 79),(R u116 (R u100 Z1864 100) 116),(R u121 Z2932 121),Z4092⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),Z3306,(R u85 Z1065 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3666,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1456 21),(R Z2380 u78 78),Z3757⟩,⟨(R u12 Z470 12),Z1643,(R u101 (R u85 Z2746 85) 101),(R Z4017 u84 84)⟩,⟨Z823,(R u37 Z1906 37),(R u57 Z3106 57),Z4128⟩,⟨(R u21 Z1131 21),Z2166,Z3471,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1514,Z2414,Z3854⟩,⟨(R u12 Z516 12),(R u37 (R u1 Z1678 1) 37),Z2814,Z4039⟩,⟨(R u27 Z941 27),(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4155 u120 120)⟩,⟨Z1192,Z2221,Z3521,Z1192⟩⟩,⟨⟨(R Z164 u36 36),Z1541,Z2450,(R Z3942 u78 78)⟩,⟨(R (R Z639 u5 5) u15 15),Z1765,(R (R Z2882 u52 52) u184 184),Z4074⟩,⟨(R u21 Z1044 21),Z2031,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩,⟨Z1235,(R u101 Z2311 101),Z3613,Z1235⟩⟩,⟨⟨Z403,(R u79 Z1589 79),(R u114 Z2586 114),(R Z3982 u84 84)⟩,⟨(R u79 Z775 79),(R u37 Z1876 37),(R u121 Z2937 121),(R Z4096 u120 120)⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R (R Z3316 u120 120) u124 124),(R u21 Z1077 21)⟩,⟨Z1337,Z2348,Z3690,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1353 27),Z2354,Z3703⟩,⟨(R Z429 u137 137),Z1609,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3996⟩,⟨Z791,(R u101 Z1889 101),(R u121 Z2942 121),Z4114⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3322,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1487 85),Z2388,Z3810⟩,⟨(R u12 Z475 12),Z1651,(R Z2775 u50 50),(R Z4024 u84 84)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u57 Z3124 57),Z4135⟩,⟨(R u21 Z1143 21),Z2181,Z3491,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1519,Z2420,(R Z3900 u84 84)⟩,⟨(R u27 Z532 27),Z1712,Z2830,Z4045⟩,⟨(R u27 Z953 27),(R u101 Z1986 101),Z3206,(R Z4163 u120 120)⟩,⟨Z1199,(R u100 Z2260 100),Z3546,Z1199⟩⟩,⟨⟨(R u79 Z334 79),Z1557,Z2462,(R Z3948 u78 78)⟩,⟨Z674,(R u100 Z1796 100),(R u57 Z2925 57),Z4082⟩,⟨(R u21 Z1052 21),(R u100 Z2044 100),Z3260,(R u21 Z1052 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2330,Z3644,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2361,Z3746⟩,⟨(R u65 Z450 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),(R Z4004 u115 115)⟩,⟨(R u12 Z795 12),(R u101 Z1894 101),(R u121 Z2978 121),Z4119⟩,⟨(R u85 Z1105 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1504,(R Z2404 u15 15),Z3817⟩,⟨Z484,Z1656,(R u114 Z2797 114),(R Z4029 u84 84)⟩,⟨Z894,(R u101 Z1936 101),(R u121 Z3143 121),Z4140⟩,⟨(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1524,(R u79 Z2426 79),Z3907⟩,⟨(R u12 Z567 12),(R u114 (R u100 Z1752 100) 114),(R (R Z2855 u115 115) u120 120),Z4065⟩,⟨Z990,(R u101 Z2000 101),Z3210,Z990⟩,⟨Z1203,(R u37 Z2284 37),Z3598,Z1203⟩⟩,⟨⟨(R u79 Z346 79),(R u27 Z1566 27),Z2483,(R (R Z3954 u78 78) u115 115)⟩,⟨(R Z692 u142 142),(R u116 (R u100 Z1854 100) 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩,⟨(R u85 Z1060 85),Z2052,Z3293,(R u85 Z1060 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3661,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1447,Z2372,Z3753⟩,⟨(R u12 Z463 12),Z1637,(R u101 (R u85 Z2736 85) 101),(R Z4010 u120 120)⟩,⟨(R u79 Z811 79),(R u101 Z1901 101),(R u121 Z2982 121),Z4124⟩,⟨(R u85 Z1111 85),Z2161,Z3445,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1511,Z2411,Z3823⟩,⟨(R (R Z507 u76 76) u78 78),(R u37 (R u1 Z1666 1) 37),Z2811,Z4035⟩,⟨(R u114 Z927 114),Z1958,Z3178,(R Z4152 u115 115)⟩,⟨Z1187,Z2218,Z3506,Z1187⟩⟩,⟨⟨(R u12 Z152 12),Z1533,Z2437,Z3913⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1756,Z2875,Z4070⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2020,Z3227,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1222,(R u101 Z2304 101),Z3608,Z1222⟩⟩,⟨⟨Z373,Z1583,Z2487,(R Z3959 u78 78)⟩,⟨(R u79 Z756 79),(R u100 Z1866 100),(R u121 Z2933 121),Z4093⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R (R Z3311 u120 120) u124 124),(R u85 Z1066 85)⟩,⟨Z1331,Z2344,Z3668,Z1331⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1461 21),Z2382,Z3765⟩,⟨(R u12 Z471 12),Z1647,Z2753,(R Z4019 u84 84)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u57 Z3111 57),(R Z4129 u120 120)⟩,⟨(R u21 Z1133 21),Z2167,Z3473,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1515,(R u79 Z2415 79),Z3866⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R u65 Z1692 65) 101),Z2815,Z4040⟩,⟨Z943,(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4158⟩,⟨Z1193,Z2222,Z3522,Z1193⟩⟩,⟨⟨(R u100 Z180 100),Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3943 u78 78) u84 84)⟩,⟨(R (R Z640 u5 5) u15 15),Z1782,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4075 u120 120)⟩,⟨(R u21 Z1045 21),(R Z2033 u36 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1045 21)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u101 Z2317 101),Z3632,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z404,(R u79 Z1595 79),(R u114 Z2592 114),Z3984⟩,⟨Z777,(R u37 Z1879 37),(R u121 Z2938 121),Z4099⟩,⟨(R u21 Z1078 21),Z2086,Z3317,(R u21 Z1078 21)⟩,⟨Z1338,Z2349,Z3691,Z1338⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u27 Z1358 27),Z2355,Z3704⟩,⟨(R u65 Z434 65),Z1620,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3998⟩,⟨Z792,(R u101 Z1890 101),(R u121 Z2944 121),Z4115⟩,⟨(R u21 Z1086 21),(R u121 Z2106 121),Z3323,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z41 1),Z1500,Z2390,Z3811⟩,⟨Z476,Z1653,(R Z2776 u50 50),(R Z4025 u84 84)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1931 u166 166),(R u121 Z3132 121),Z4136⟩,⟨(R u21 Z1144 21),Z2188,Z3493,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1520,(R u79 Z2421 79),Z3901⟩,⟨(R u79 Z551 79),(R (R Z1735 u36 36) u50 50),Z2832,(R Z4046 u120 120)⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),Z3207,(R Z4164 u120 120)⟩,⟨Z1200,Z2276,Z3547,Z1200⟩⟩,⟨⟨(R u79 Z335 79),(R u27 Z1558 27),Z2472,(R Z3950 u78 78)⟩,⟨Z683,(R u100 Z1798 100),(R u57 Z2926 57),Z4083⟩,⟨(R u21 Z1053 21),Z2046,Z3261,(R u21 Z1053 21)⟩,⟨(R u121 Z1271 121),Z2332,Z3645,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2366,Z3747⟩,⟨Z459,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨(R u12 Z796 12),(R u101 Z1895 101),(R u121 Z2979 121),(R Z4120 u120 120)⟩,⟨(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1506,(R Z2406 u15 15),Z3818⟩,⟨Z495,Z1657,(R u114 Z2798 114),(R (R Z4030 u84 84) u120 120)⟩,⟨Z897,(R u101 Z1939 101),(R u121 Z3144 121),(R Z4148 u115 115)⟩,⟨(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1525,(R u79 Z2427 79),Z3908⟩,⟨(R u12 Z570 12),(R u100 Z1753 100),Z2862,Z4066⟩,⟨Z992,Z2009,Z3211,Z992⟩,⟨Z1205,(R u37 Z2287 37),Z3602,Z1205⟩⟩,⟨⟨Z353,(R u27 Z1571 27),Z2484,(R Z3955 u78 78)⟩,⟨(R Z695 u142 142),(R u116 (R u100 Z1858 100) 116),(R u121 Z2930 121),(R Z4089 u115 115)⟩,⟨(R u85 Z1061 85),(R u100 Z2055 100),Z3294,(R u85 Z1061 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2341,Z3663,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1449 21),(R Z2377 u78 78),Z3755⟩,⟨Z465,Z1639,(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨(R u79 Z812 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121),(R Z4126 u115 115)⟩,⟨Z1129,Z2164,Z3446,Z1129⟩⟩,⟨⟨(R u65 Z67 65),Z1512,(R u79 Z2412 79),Z3824⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),Z2812,Z4036⟩,⟨(R u114 Z929 114),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4153 u115 115)⟩,⟨Z1189,Z2219,Z3517,Z1189⟩⟩,⟨⟨(R u12 Z155 12),Z1537,Z2439,(R Z3914 u120 120)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u114 Z1757 114),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4072 u115 115)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,Z3231,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u101 Z2307 101),Z3610,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨Z401,(R u79 Z1587 79),Z2488,(R Z3960 u78 78)⟩,⟨(R u79 Z772 79),(R u37 Z1873 37),(R u121 Z2934 121),Z4094⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),(R (R Z3312 u120 120) u124 124),(R u85 Z1068 85)⟩,⟨Z1335,Z2345,Z3670,Z1335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1462 21),Z2383,Z3767⟩,⟨(R u12 Z472 12),Z1648,Z2767,(R Z4020 u84 84)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u57 Z3112 57),Z4131⟩,⟨(R u21 Z1140 21),Z2168,Z3475,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1516,Z2416,Z3868⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1698 65) 101),Z2823,Z4041⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),Z3198,Z4159⟩,⟨Z1195,Z2250,Z3524,Z1195⟩⟩,⟨⟨(R Z270 u5 5),(R Z1547 u78 78),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3944 u78 78)⟩,⟨(R (R Z644 u5 5) u15 15),Z1785,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4077⟩,⟨(R u21 Z1048 21),(R Z2034 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1048 21)⟩,⟨(R u57 Z1242 57),(R u101 Z2320 101),Z3635,(R u57 Z1242 57)⟩⟩,⟨⟨Z405,(R u79 Z1599 79),Z2607,Z3988⟩,⟨(R u12 Z788 12),(R u37 Z1880 37),(R u121 Z2939 121),Z4100⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),Z3318,(R u21 Z1080 21)⟩,⟨Z1339,Z2351,Z3694,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2356,Z3706⟩,⟨(R u65 Z437 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4000⟩,⟨Z793,(R u101 Z1891 101),(R u121 Z2945 121),(R Z4117 u115 115)⟩,⟨(R u85 Z1103 85),Z2117,Z3325,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1501,Z2394,Z3814⟩,⟨Z478,Z1654,(R Z2778 u50 50),(R (R Z4027 u84 84) u115 115)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R u121 Z3137 121),(R Z4137 u120 120)⟩,⟨(R Z1154 u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z104 1),Z1521,(R u79 Z2424 79),Z3903⟩,⟨(R u79 Z556 79),(R u100 Z1749 100),Z2852,Z4048⟩,⟨(R u27 Z956 27),(R u101 Z1996 101),Z3208,Z4167⟩,⟨Z1201,(R u37 Z2278 37),Z3550,Z1201⟩⟩,⟨⟨Z336,(R u27 Z1560 27),Z2473,(R Z3951 u78 78)⟩,⟨Z684,(R u100 Z1800 100),(R u57 Z2927 57),Z4084⟩,⟨(R u21 Z1057 21),(R u100 Z2048 100),Z3262,(R u21 Z1057 21)⟩,⟨Z1288,Z2333,Z3649,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),Z2367,Z3749⟩,⟨(R u12 Z460 12),Z1634,(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨Z797,(R u101 Z1896 101),(R u121 (R u114 Z2980 114) 121),Z4122⟩,⟨(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3372,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1507,(R Z2408 u15 15),Z3820⟩,⟨Z505,Z1658,(R Z2803 u120 120),(R Z4032 u84 84)⟩,⟨(R Z906 u50 50),(R u101 Z1940 101),Z3158,(R Z4149 u115 115)⟩,⟨(R u85 Z1171 85),(R (R Z2196 u59 59) u171 171),Z3503,(R u85 Z1171 85)⟩⟩,⟨⟨Z141,Z1527,(R u79 Z2428 79),Z3909⟩,⟨(R u12 Z576 12),(R u114 (R u100 Z1754 100) 114),Z2863,Z4068⟩,⟨Z995,Z2011,Z3225,Z995⟩,⟨Z1206,(R u37 Z2290 37),Z3603,Z1206⟩⟩,⟨⟨Z370,(R Z1577 u15 15),Z2485,(R Z3956 u78 78)⟩,⟨(R Z697 u142 142),(R u116 (R u100 Z1861 100) 116),(R u121 Z2931 121),(R Z4090 u115 115)⟩,⟨(R u85 Z1064 85),Z2064,Z3300,(R u85 Z1064 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2342,Z3665,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1452 21),(R Z2379 u78 78),Z3756⟩,⟨Z469,Z1641,(R u101 (R u85 Z2745 85) 101),Z4016⟩,⟨(R u79 Z813 79),Z1905,Z3105,Z4127⟩,⟨(R u21 Z1130 21),Z2165,Z3447,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1513,Z2413,Z3825⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 (R u1 Z1677 1) 37),Z2813,Z4037⟩,⟨(R Z930 u84 84),(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4154 u120 120)⟩,⟨Z1191,Z2220,Z3519,Z1191⟩⟩,⟨⟨(R u12 Z158 12),Z1539,Z2444,Z3917⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u114 Z1758 114),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4073⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u101 Z2310 101),Z3612,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z402,Z1588,(R Z2511 u50 50),(R Z3981 u84 84)⟩,⟨(R u79 Z774 79),(R u37 Z1875 37),(R u121 Z2935 121),(R Z4095 u120 120)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R (R Z3315 u120 120) u124 124),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1336,Z2346,Z3689,Z1336⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1470 u157 157),Z2385,Z3773⟩,⟨(R u12 Z473 12),Z1649,Z2768,(R Z4021 u84 84)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),(R u57 Z3117 57),Z4132⟩,⟨(R u21 Z1141 21),Z2169,Z3488,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1517,(R u79 Z2417 79),(R Z3896 u78 78)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 (R u65 Z1703 65) 101),Z2824,(R Z4043 u115 115)⟩,⟨(R u27 Z945 27),(R u37 Z1972 37),Z3204,Z4160⟩,⟨Z1197,(R u100 Z2251 100),Z3525,Z1197⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3946 u78 78)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1787 u36 36),(R u57 Z2923 57),Z4078⟩,⟨(R u21 Z1049 21),(R Z2036 u36 36),Z3258,(R u21 Z1049 21)⟩,⟨(R u57 Z1245 57),Z2325,Z3639,(R u57 Z1245 57)⟩⟩,⟨⟨Z406,Z1606,Z2610,Z3991⟩,⟨(R u12 Z789 12),(R u37 Z1885 37),(R u121 Z2940 121),Z4101⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),Z3319,(R u21 Z1081 21)⟩,⟨Z1340,Z2352,Z3696,Z1340⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
