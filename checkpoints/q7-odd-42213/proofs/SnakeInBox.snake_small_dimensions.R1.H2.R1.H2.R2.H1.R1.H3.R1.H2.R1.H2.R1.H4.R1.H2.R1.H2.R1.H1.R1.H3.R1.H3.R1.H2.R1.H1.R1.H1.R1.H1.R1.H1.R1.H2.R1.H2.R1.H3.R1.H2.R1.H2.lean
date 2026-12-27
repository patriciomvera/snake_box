import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2611284 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695688745) (lf 53332555817045) (lf 3260747)) (node (lf 112161729912964) (lf 35738222026805) (lf 495453140528185382) (lf 16644333688)) (node (lf 3394471143134332141580) (lf 1153027620231151776) (lf 2056439) (lf 16913072252)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 9445881521099734106302) (lf 6715398561535624495238))) (node (node (lf 2483200005) (lf 106114751733905) (lf 139103322218701) (lf 9663905808)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 16712016103) (lf 13423247412)) (node (lf 1581217) (lf 7822338331541218279556) (lf 17114800375) (lf 136353804124246)) (node (lf 1044931881915957384) (lf 62128917192721) (lf 1157564758855778496) (lf 1044931881915957384))) (node (node (lf 2617434119) (lf 103915996881045) (lf 17114603743) (lf 1335324)) (node (lf 14295408773) (lf 69823216672815) (lf 68727060930637) (lf 15772074038)) (node (lf 29140078338053) (lf 13490512009) (lf 17114816699) (lf 16912449643)) (node (lf 4094009381) (lf 1761367) (lf 3211543) (lf 4094009381))) (node (node (lf 1188959098322862084) (lf 1107989974220161174) (lf 17248821471) (lf 17046683676)) (node (lf 118209782145171) (lf 140200551833775) (lf 140203773452495) (lf 14228676692)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 9335178535360133824700) (lf 30239321546759)) (node (lf 7449485359) (lf 2040023) (lf 3309867) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 62126769446957) (lf 68725987057749) (lf 3178845)) (node (lf 113811198713999) (lf 68723570860085) (lf 135805189808295) (lf 105564391079976)) (node (lf 999887088542466190) (lf 1614019) (lf 2056371) (lf 126458065109076)) (node (lf 26940786663461) (lf 7449862223) (lf 9408965512754617893054) (lf 26940786663461))) (node (node (lf 10000343173) (lf 12550840499) (lf 1135028616763703500) (lf 100065222246416)) (node (lf 12013756563) (lf 139101174472877) (lf 128108608430249) (lf 12080472116)) (node (lf 12953329809) (lf 1468229558850871302) (lf 17114783959) (lf 15033262176)) (node (lf 10994736881380318609442) (lf 114912724066449) (lf 3195139) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 1098977826827436180) (lf 17114587351) (lf 12885426204)) (node (lf 47832446984211) (lf 12953575611) (lf 16980484301) (lf 13087801408)) (node (lf 11611218085) (lf 15638077641) (lf 68726792364093) (lf 16643981424)) (node (lf 12685025453) (lf 14967038151) (lf 3277083) (lf 12685025453))) (node (node (lf 110512261111943) (lf 1531963) (lf 15906660517) (lf 12886237248)) (node (lf 1237141) (lf 1581121) (lf 1076488969238724782) (lf 1925315)) (node (lf 56628540137479) (lf 6241755205) (lf 8523726942) (lf 56628540137479)) (node (lf 11879702695) (lf 1745097) (lf 3277117) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 62126769446929) (lf 68725987057693) (lf 3309933)) (node (lf 927837190414786694) (lf 35738221912093) (lf 9076843046387410583718) (lf 117659019165736)) (node (lf 999903581216882830) (lf 46734412128261) (lf 2040053) (lf 136353669906516)) (node (lf 468400752277372936) (lf 16040714439) (lf 141304358969569) (lf 468400752277372936))) (node (node (lf 13221601413) (lf 12550824083) (lf 53332690001999) (lf 116557896908816)) (node (lf 29139004465157) (lf 1135011022429913260) (lf 1925227) (lf 138550545711156)) (node (lf 319523) (lf 127007083520135) (lf 16577650871) (lf 139653010145376)) (node (lf 1532079) (lf 745557) (lf 3293443) (lf 1532079))) (node (node (lf 13355835527) (lf 34638307581975) (lf 53332690051153) (lf 14362001436)) (node (lf 12282159251) (lf 140200686117047) (lf 1957999) (lf 123158187999296)) (node (lf 99517413499013) (lf 1679555) (lf 68726725247036) (lf 139654889193596)) (node (lf 11611185293) (lf 122609976533143) (lf 3227941) (lf 11611185293))) (node (node (lf 11342585993) (lf 12685107355) (lf 1062977070576468132) (lf 14227767331)) (node (lf 87970997764232) (lf 35738154827808) (lf 508967238281003088) (lf 14228717652)) (node (lf 96218610196615) (lf 14832771277) (lf 141304358985967) (lf 96218610196615)) (node (lf 12819226791) (lf 2040033) (lf 3178821) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 105181121517887267174711324) (lf 3309935)) (node (lf 7674566190327676371080) (lf 68723570810925) (lf 66528037642343) (lf 139649252048936)) (node (lf 53330676293661) (lf 13490495621) (lf 16980549813) (lf 126458199326806)) (node (lf 792726454291169416) (lf 8781650092566125265038) (lf 141304224555201) (lf 792726454291169416))) (node (node (lf 7231862348606289805445) (lf 4026966052) (lf 69825364418639) (lf 15771762704)) (node (lf 12147925139) (lf 35738356211759) (lf 1958123) (lf 13423263798)) (node (lf 1859747) (lf 7896134315035445444742) (lf 1153058410315284712) (lf 139653412798566)) (node (lf 1417261) (lf 1744981) (lf 3178761) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 105015642841255) (lf 53332622934048) (lf 1925148)) (node (lf 1761431) (lf 12819325111) (lf 69826572574799) (lf 12885819456)) (node (lf 6641602578041397330052) (lf 1794255) (lf 9445872513900345131228) (lf 6641602578041397330052)) (node (lf 15906218125) (lf 15101255881) (lf 3162411) (lf 15906218125))) (node (node (lf 1155085) (lf 12550824091) (lf 1892455) (lf 15033720928)) (node (lf 33537319477269) (lf 106115557105825) (lf 2023669) (lf 1638507)) (node (lf 127004935774343) (lf 15906611405) (lf 141304358887615) (lf 127004935774343)) (node (lf 16040452239) (lf 6376104027) (lf 3342663) (lf 16040452239))))) (node (node (node (node (lf 155653) (lf 62126769446959) (lf 68725987057755) (lf 3293515)) (node (lf 9731956871) (lf 35738222026781) (lf 128108608413863) (lf 16912769148)) (node (lf 3394471143134332092428) (lf 9445602264933595480224) (lf 2023651) (lf 17047289982)) (node (lf 8486322024707362447522) (lf 7449747535) (lf 9445881521099733975230) (lf 8486322024707362447522))) (node (node (lf 4630683653) (lf 864788446912544936) (lf 139103053717709) (lf 10939924496)) (node (lf 1543675923) (lf 139100906021045) (lf 15638257865) (lf 116560312827956)) (node (lf 1843361) (lf 1630279) (lf 16712130791) (lf 138552827412566)) (node (lf 1044931881915941000) (lf 12396644407632502292496) (lf 1157563659344150720) (lf 1044931881915941000))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 140202699612375) (lf 11274616860)) (node (lf 14295670933) (lf 11732417495893935570990) (lf 68727060930605) (lf 12214730806)) (node (lf 10773096719422698307588) (lf 14027399365) (lf 16846119099) (lf 16913358972)) (node (lf 7315234853) (lf 6376054807) (lf 3277079) (lf 7315234853))) (node (node (lf 9731907719) (lf 1107986125593821334) (lf 17248821457) (lf 11275624488)) (node (lf 12282159239) (lf 17114325175) (lf 140203773452463) (lf 14362894422)) (node (lf 56628540153895) (lf 5436448837) (lf 9445872510601273245884) (lf 56628540153895)) (node (lf 4228243495) (lf 15101239497) (lf 3326251) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 35737416572945) (lf 53332555767837) (lf 3277149)) (node (lf 11745222791) (lf 35738221977645) (lf 9076870068535266394310) (lf 13087604776)) (node (lf 999903581619568790) (lf 1630403) (lf 1859763) (lf 14227955796)) (node (lf 22542605918217) (lf 14966989007) (lf 141304359002361) (lf 22542605918217))) (node (node (lf 13221568645) (lf 12148170899) (lf 1826911) (lf 105562780467216)) (node (lf 1220629) (lf 139100905971885) (lf 16712016041) (lf 15772057652)) (node (lf 15101075617) (lf 127007486189767) (lf 17114783927) (lf 15772418144)) (node (lf 1433773) (lf 123709085556881) (lf 3227907) (lf 1433773))) (node (node (lf 11208302727) (lf 9002857884217955877012) (lf 17114587343) (lf 1597468)) (node (lf 47832446984199) (lf 140200686117051) (lf 16980484269) (lf 13423345728)) (node (lf 99517145063557) (lf 647245) (lf 8389492828) (lf 16912449648)) (node (lf 11879686285) (lf 16577716439) (lf 3326235) (lf 11879686285))) (node (node (lf 9731907717) (lf 4228358203) (lf 15906414757) (lf 1597603)) (node (lf 1319063) (lf 35738289143856) (lf 1144045712696787118) (lf 1597552)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 8523726910) (lf 88858040197222780681601030)) (node (lf 12819243183) (lf 2040021) (lf 3277119) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 91880723694654925561987088) (lf 68725718556749) (lf 3342701)) (node (lf 1187857) (lf 68723839311917) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 1318945) (lf 178125984538628) (lf 16712114357) (lf 138552693194836)) (node (lf 468400752277356552) (lf 13893165199) (lf 141304358969537) (lf 468400752277356552))) (node (node (lf 11074183301) (lf 6863008549520194945170) (lf 69825498701911) (lf 117657408552976)) (node (lf 46732801187861) (lf 1564735) (lf 893035) (lf 139650057355316)) (node (lf 1351843) (lf 127008023109831) (lf 2039929) (lf 15772467302)) (node (lf 1925295) (lf 696339) (lf 3318163) (lf 1925295))) (node (node (lf 11208417415) (lf 4161200166) (lf 53332690051105) (lf 15033171996)) (node (lf 14429642899) (lf 12953575599) (lf 69826572574823) (lf 126456722931776)) (node (lf 12148121765) (lf 1794253) (lf 141304224768237) (lf 12148121765)) (node (lf 15906218149) (lf 1108007568553853078) (lf 3309861) (lf 15906218149))) (node (node (lf 13490069641) (lf 12819325107) (lf 1099005867595432100) (lf 14228414548)) (node (lf 1270064576834265106) (lf 106115691421873) (lf 508967238281003056) (lf 14362935382)) (node (lf 127005338443943) (lf 14027432077) (lf 141304358985919) (lf 127005338443943)) (node (lf 11745419407) (lf 2040009) (lf 3293509) (lf 11745419407)))) (node (node (node (lf 1409359877) (lf 106114751766697) (lf 139103322218715) (lf 3252619)) (node (lf 7674638247921714299016) (lf 68723570810909) (lf 62129454243881) (lf 100067638165556)) (node (lf 53330676293649) (lf 14295867589) (lf 2007253) (lf 14362173526)) (node (lf 1044931881915957412) (lf 1712209) (lf 141303956119745) (lf 1044931881915957412))) (node (node (lf 1105927) (lf 4026966036) (lf 140202833862871) (lf 9664593936)) (node (lf 14295408787) (lf 69823350956087) (lf 1925347) (lf 116560447045686)) (node (lf 1351717) (lf 8486430125394151096454) (lf 17114833147) (lf 917611)) (node (lf 3288703013) (lf 50583239688212) (lf 3178765) (lf 3288703013))) (node (node (lf 1122313) (lf 100617327796375) (lf 53332622835744) (lf 917532)) (node (lf 12282159239) (lf 140200551866551) (lf 69826572574767) (lf 138551351017536)) (node (lf 1368103) (lf 1925327) (lf 9445872513900345131196) (lf 1368103)) (node (lf 8707709976289488437388) (lf 1843415) (lf 3195179) (lf 8707709976289488437388))) (node (node (lf 9887797121270329483268) (lf 16845856923) (lf 60480119693382) (lf 15436374118)) (node (lf 51129505521685) (lf 141300197728433) (lf 2056437) (lf 1925320)) (node (lf 127005875364007) (lf 14832738445) (lf 140204578824415) (lf 127005875364007)) (node (lf 8781505959783715618958) (lf 14967087323) (lf 3162443) (lf 8781505959783715618958))))) (node (node (node (node (lf 1161947396767268868) (lf 35737416605737) (lf 53332555816989) (lf 3342667)) (node (lf 11745239183) (lf 68723839311931) (lf 127008828350631) (lf 17046986878)) (node (lf 12819030159) (lf 1153027620231053472) (lf 2023603) (lf 117661971955796)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 9445881521099197104318) (lf 8486285992611741450374))) (node (node (lf 4630814725) (lf 797232803100295312) (lf 1008927827197329612) (lf 92368640737296)) (node (lf 10134659219) (lf 106115557138605) (lf 15638257833) (lf 117659824472116)) (node (lf 12953329809) (lf 56630687883271) (lf 16712130743) (lf 139652339056726)) (node (lf 385069) (lf 114912858284177) (lf 3162371) (lf 385069))) (node (node (lf 4765048839) (lf 1098981675319574692) (lf 17114587355) (lf 12080021532)) (node (lf 954862087049461892) (lf 11732696719620923932718) (lf 13429734148749316948012) (lf 138550679928886)) (node (lf 10773132750418740527108) (lf 15638012101) (lf 9372081034554964132026) (lf 17046683755)) (node (lf 7315365933) (lf 52232641372183) (lf 3293463) (lf 7315365933))) (node (node (lf 11342520455) (lf 1107989974220062870) (lf 9445746397716005126304) (lf 12080930868)) (node (lf 14429905047) (lf 17114325167) (lf 131407143362735) (lf 15033983072)) (node (lf 56627600613383) (lf 6241787981) (lf 2089087) (lf 56627600613383)) (node (lf 7449468967) (lf 1843413) (lf 3178801) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 62126769446953) (lf 68725987057741) (lf 3318163)) (node (lf 13892706439) (lf 35738221977629) (lf 9076870068535266394278) (lf 13423149096)) (node (lf 999903581619568782) (lf 1859779) (lf 1126035163149254834) (lf 15772319828)) (node (lf 468400752277372964) (lf 16040730831) (lf 141304359002337) (lf 468400752277372964))) (node (node (lf 10000375941) (lf 12550856883) (lf 53332690034775) (lf 13087408144)) (node (lf 29139004465171) (lf 864795044787683500) (lf 15638012073) (lf 12080513076)) (node (lf 123708011454609) (lf 113812943986823) (lf 16577781975) (lf 136354475212896)) (node (lf 1532077) (lf 1008921229322191048) (lf 3252619) (lf 1532077))) (node (node (lf 13355786375) (lf 1098981675319459988) (lf 9371954918371161194702) (lf 1638428)) (node (lf 1252047976952643590) (lf 106115691372719) (lf 15906480301) (lf 116561118134336)) (node (lf 12148088997) (lf 1486246157188972620) (lf 8389492796) (lf 17046683760)) (node (lf 15906250925) (lf 14967038103) (lf 3211553) (lf 15906250925))) (node (node (lf 11342520453) (lf 4094124059) (lf 1099008067021586628) (lf 1638435)) (node (lf 1319061) (lf 35738289143840) (lf 62129856946225) (lf 16644595832)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 8523595838) (lf 88859811084653856798556166)) (node (lf 11879702671) (lf 16711950537) (lf 3309887) (lf 11879702671)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 68725718556701) (lf 3211631)) (node (lf 97316511015049) (lf 68723839311901) (lf 9076870067985174806694) (lf 15771959336)) (node (lf 35736342732817) (lf 13758963909) (lf 2072821) (lf 139652204838996)) (node (lf 97318121824421) (lf 16040845519) (lf 141304358772929) (lf 97318121824421))) (node (node (lf 13221666949) (lf 1482805) (lf 69825498701903) (lf 123154966773776)) (node (lf 46732801122309) (lf 35738356244535) (lf 909419) (lf 105565330604086)) (node (lf 1368227) (lf 127008023044231) (lf 17249018101) (lf 15435956326)) (node (lf 1925307) (lf 745559) (lf 3326211) (lf 1925307))) (node (node (lf 13355901063) (lf 4161200150) (lf 53332689952801) (lf 15435874332)) (node (lf 1237127) (lf 140200686117039) (lf 62129856897103) (lf 12885778496)) (node (lf 11611185285) (lf 1925325) (lf 141304224768189) (lf 11611185285)) (node (lf 12684992653) (lf 16711868629) (lf 3211559) (lf 12684992653))) (node (node (lf 110512261177481) (lf 12819325083) (lf 1099008066618687652) (lf 14362001443)) (node (lf 14698373275) (lf 141300197744829) (lf 508967238012370992) (lf 15034024032)) (node (lf 100616656707719) (lf 15906480325) (lf 141304358953199) (lf 100616656707719)) (node (lf 16040452263) (lf 1117015867253227720) (lf 3211591) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 139103053766869) (lf 3187075)) (node (lf 7674638256168252850316) (lf 95509714830349899919622172) (lf 66527500754985) (lf 105565196386356)) (node (lf 1297071879269613584) (lf 13758931077) (lf 2007221) (lf 15772336214)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 1157564759124410592) (lf 8560081976655523119240))) (node (node (lf 1543577607) (lf 3557064724) (lf 140202833862863) (lf 136349106503696)) (node (lf 117110136283283) (lf 69823350956079) (lf 2056427) (lf 117659958689846)) (node (lf 29140078370853) (lf 13490512069) (lf 16980598971) (lf 1925232)) (node (lf 4094042157) (lf 14832804037) (lf 3178773) (lf 4094042157))) (node (node (lf 22541129293831) (lf 855784546461073558) (lf 53332488618016) (lf 16643981340)) (node (lf 14429642887) (lf 17114325179) (lf 110620845065368920025317422) (lf 139650862661696)) (node (lf 30239724216359) (lf 1794243) (lf 9445872513900345000124) (lf 30239724216359)) (node (lf 1433647) (lf 16711868617) (lf 3244331) (lf 1433647))) (node (node (lf 95117487743109) (lf 9224227824150620029082) (lf 60480119693350) (lf 1925283)) (node (lf 51131384602653) (lf 869299194305052832) (lf 2007267) (lf 1638512)) (node (lf 127005338427527) (lf 15906480269) (lf 140204578824383) (lf 127005338427527)) (node (lf 1450033) (lf 14967070875) (lf 3195211) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 62125695672361) (lf 53332555767885) (lf 3178833)) (node (lf 13892722831) (lf 33539064504349) (lf 131407143297191) (lf 98967321215016)) (node (lf 855771900466610318) (lf 1153027620096835744) (lf 2056419) (lf 123159530176596)) (node (lf 8486322024707295297670) (lf 7449731143) (lf 9445881518900173848766) (lf 8486322024707295297670))) (node (node (lf 9463472261) (lf 12282405043) (lf 1135030266232520908) (lf 98965710602256)) (node (lf 10403111059) (lf 139101174472885) (lf 136904835915945) (lf 126455917625396)) (node (lf 15101075617) (lf 1468220762757849094) (lf 17114783975) (lf 126458870415456)) (node (lf 876603) (lf 123709085573265) (lf 3187075) (lf 876603))) (node (node (lf 9597689991) (lf 1098981675319574676) (lf 140202699579599) (lf 12214255644)) (node (lf 1237015) (lf 106115691405495) (lf 13429788191944845393964) (lf 139650191573046)) (node (lf 99517413531813) (lf 13490495625) (lf 2072701) (lf 17047576702)) (node (lf 11879686309) (lf 51682885550102) (lf 3326231) (lf 11879686309))) (node (node (lf 13490004103) (lf 9076653868811560468630) (lf 1892579) (lf 12215148598)) (node (lf 118209782145159) (lf 9371810785588751548590) (lf 140203773255855) (lf 15436636262)) (node (lf 56628540203047) (lf 7315529805) (lf 69826438225983) (lf 56628540203047)) (node (lf 7449600047) (lf 16711852233) (lf 3178813) (lf 7449600047)))) (node (node (node (lf 1335431) (lf 62125695639569) (lf 53332555702301) (lf 3178861)) (node (lf 13892968591) (lf 68723839311925) (lf 8781695141208057757862) (lf 116559507521576)) (node (lf 999903581619536014) (lf 1613893) (lf 16980582645) (lf 14227996756)) (node (lf 468396903785332744) (lf 14966972615) (lf 141304359002305) (lf 468396903785332744))) (node (node (lf 11074117765) (lf 12282388627) (lf 69825498701915) (lf 13422952464)) (node (lf 46732801122323) (lf 1135012671898730668) (lf 1117020816129196200) (lf 136351522422836)) (node (lf 303139) (lf 127008023060679) (lf 16577781943) (lf 138553498501216)) (node (lf 1925293) (lf 712789) (lf 3260675) (lf 1925293))) (node (node (lf 11208351879) (lf 1499191) (lf 1843297) (lf 14227767324)) (node (lf 1237139) (lf 12953575607) (lf 1135037413930401964) (lf 117660629778496)) (node (lf 11342749829) (lf 1695949) (lf 8389361724) (lf 139654620758136)) (node (lf 12684992677) (lf 14430036119) (lf 3178789) (lf 12684992677))) (node (node (lf 110512261111941) (lf 12819341499) (lf 1099008067021586596) (lf 1638563)) (node (lf 1220745) (lf 35738289045536) (lf 62129856716849) (lf 17047249022)) (node (lf 100617059377319) (lf 14027432133) (lf 69826371108926) (lf 100617059377319)) (node (lf 16040468655) (lf 1843401) (lf 3350935) (lf 16040468655)))) (node (node (node (lf 873787397950718084) (lf 97318524493969) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 6493974569610265067656) (lf 33538661785629) (lf 1908841) (lf 11275206696)) (node (lf 53328528777233) (lf 14295834821) (lf 16980549845) (lf 123159664394326)) (node (lf 128104984289447) (lf 16040714383) (lf 141304224751809) (lf 128104984289447))) (node (node (lf 13221798021) (lf 33538661720085) (lf 69825364451415) (lf 9664552976)) (node (lf 10182981046450943836164) (lf 69823350956091) (lf 1941739) (lf 13087719478)) (node (lf 1466531) (lf 8486466157489772093634) (lf 17249018089) (lf 138553901154406)) (node (lf 1053944579064430754) (lf 712723) (lf 3350935) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 3691298838) (lf 53332622934096) (lf 876572)) (node (lf 1499287) (lf 17114341567) (lf 62129856897071) (lf 15772155968)) (node (lf 12148056197) (lf 1695939) (lf 139104127525053) (lf 12148056197)) (node (lf 15906349229) (lf 1761493) (lf 3227943) (lf 15906349229))) (node (node (lf 13490266249) (lf 16845889723) (lf 1099008067021340836) (lf 14362632278)) (node (lf 119859250946194) (lf 141300197744817) (lf 508966138500743216) (lf 15436677222)) (node (lf 127005875314855) (lf 13758931085) (lf 141304358887647) (lf 127005875314855)) (node (lf 16040583343) (lf 1794139) (lf 3227975) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 106114751766673) (lf 139103322218709) (lf 3219847)) (node (lf 7674638256168252850312) (lf 106115557187765) (lf 66528037642281) (lf 13087703092)) (node (lf 1319057) (lf 14295801989) (lf 16443416757) (lf 14362214486)) (node (lf 1044928033423917192) (lf 62128917192781) (lf 1157564759124213952) (lf 1044928033423917192))) (node (node (lf 4764803079) (lf 32988905898004) (lf 15101321423) (lf 139647641436176)) (node (lf 12147925125) (lf 69823216705591) (lf 1941613) (lf 123157516910646)) (node (lf 29139809902597) (lf 15638012103) (lf 17114816731) (lf 16644923512)) (node (lf 7315267629) (lf 1098999269653250196) (lf 3293461) (lf 7315267629))) (node (node (lf 22541129293829) (lf 1107989974220161190) (lf 15101321425) (lf 16912449564)) (node (lf 14429905047) (lf 12819292335) (lf 110621361574202983892762670) (lf 1638595)) (node (lf 56628003282983) (lf 1925339) (lf 9445872513899808129212) (lf 56628003282983)) (node (lf 4228259887) (lf 1761481) (lf 3260715) (lf 4228259887))) (node (node (lf 112711552868493) (lf 1548349) (lf 57181517430822) (lf 1335408)) (node (lf 3394345040695296950284) (lf 1153027620231151792) (lf 2007219) (lf 16644636792)) (node (lf 127005875298439) (lf 5436465223) (lf 9445881521099734106334) (lf 127005875298439)) (node (lf 35737416622121) (lf 1810525) (lf 3244363) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97612e850504c9 0x90e12184ff0499 0x6da132c22704c1 0x157a165c2cb05aa) (w 0x11da2afc56309f6 0x94a238c47109fa 0x158e160847782ba 0x173c2ee81430352)) (q (w 0x16942d585a70b5a 0x142c2464753800a 0x134c2b547558a0a 0x145c29d85588eaf) (w 0x2e405f80168eb3 0x33c06a80168eb7 0x8bc11680f68ebb 0xb2416981b68ebf))) (q (q (w 0xfac1f986f08593 0x1bfc1f487108ec3 0xfc437a47638ec2 0xfa4351476587e6) (w 0x163c2ae47678d42 0x187c2fe47698a76 0x1db616b81068ed7 0x1dbe37a83e90e0d)) (q (w 0x1dc61f783e50de1 0x126427a47738ede 0x1bd41ef87168eeb 0xf6c1f786f28eef) (w 0x9823bbc7770ef3 0x1b323bdc52b05c6 0x12423bec6cb07d2 0x4843b6477f865e)))) (q (q (q (w 0x1e0629d855a8edb 0x1e0e35c83e90d75 0x193a3c2c2bb0ad9 0x91a3c3c6450186) (w 0x170406647898a0a 0x1e3610d81b68f17 0x1e3e1ff84bf0ac1 0x1e4637880c30d41)) (q (w 0x1abe35780c30e21 0x1c522d9c5b30b89 0x1c3a2e2c6b30186 0x180a3c9c6ad0186) (w 0x6a41a685e10c1a 0x2f411582468f2b 0x1e5e1598260817b 0x1e6609082d70609))) (q (q (w 0x178e0d485b70bc5 0x9723cdc52b04c1 0x1e7e167879d82ea 0x6da3d0c22f04c1) (w 0xacc17747a38a7a 0x1e9e27f82628f4b 0x171a3d4c227048d 0x71c0db45c78b6e)) (q (w 0x1a0437680168f57 0xf7c1f987208ddb 0x1bfc1f086f28f5b 0xb6c0db47af8f5a) (w 0x14842c585388f63 0x4cc09a819e8f67 0x1ede220810e8f6b 0x98a3dcc12101e1))))) (q (q (q (q (w 0x17840d447bb8a56 0x1ef610a81a08bc3 0x36433b86e30eb9 0x1b84339875c8f7f) (w 0x1f0629882628ebb 0x10443e1c29b0a9d 0x1c8c2cb86ce8f8b 0xbc23e3c29b051a)) (q (w 0xaec12947c98226 0x1f36147854e8f97 0x133a3e7c1190c9d 0xff422647d186ea) (w 0x43c083838f0fa7 0x1f5e18b84728fab 0x18523ecc29b0471 0x137626e834d0ed6))) (q (q (w 0x15fa30ac28d05e1 0x186c2d5476b8a76 0x1f7600285dd0fb7 0x11b423981d3099d) (w 0x7340e981a28fbf 0x151428647e1899e 0xa8c15581b68fc7 0x143ed85fe8fcb)) (q (w 0x20404d47db869a 0x1fa628485888fcf 0x8bc286857304c1 0x1fae07b81108ae7) (w 0x1f7a3f6c15b04ad 0x89c12447ef863e 0x1fce264846e8fe3 0x8c6118853d0a19)))) (q (q (q (w 0x11ba3fac1530489 0x9d417347f7829a 0x16d2173c10f0212 0x7343e845b58b6e) (w 0x53423781a308e6 0xb640e781b68b6f 0x89c1328249048e 0x1fe6116850c8fa3)) (q (w 0xc4a3fdc2cf04c1 0x17ec2f8c5a70be2 0x8b40db47fd869a 0x200610682f08fff) (w 0x14e2401c1fd05e1 0x104432748058a22 0x20262a081b6900f 0x1b32405c4c30a99))) (q (q (w 0xe8422d480d8f96 0x20462898538901f 0x16ae2d685ab0009 0x152a2d6c51108d9) (w 0x152a409c46f097e 0x183c262481586d6 0x205e1a685fb0b4e 0x4d40bd87ff04c1)) (q (w 0x206611382448fff 0x5a13bc2770a19 0x5cc0db481b8456 0x1f763ee81a8903b) (w 0x6a240fc28f0475 0x17fc1a645dd8bba 0x208614f81b68bff 0x934123814b1035)))))) (q (q (q (q (q (w 0x14240f885889037 0x73c12348238302 0x2a60548232904b 0x18ba413c28d0cb1) (w 0x132c23748298742 0x169c2d280049057 0x20b6205865e8b4f 0x169600285f10b49)) (q (w 0x16022f8c40b08b1 0x31c1e3482f85a2 0x5c05285729063 0x89c40c82470066) (w 0x15ce25e88088067 0x1622404c40908b1 0xebc3674833888a 0x20de3e586bc906b))) (q (q (w 0x193a41cc53b0b01 0xa34328483b851a 0x6dc2a987f8907b 0x109e21383be907f) (w 0x95a420c43308b1 0xa6c11d4843818e 0x20c61918830908b 0xefa423c2cf0fa9)) (q (w 0x2ac1df4849863e 0x1a4421986989097 0x213e117850c909b 0x1962428c2dd0b11) (w 0xebc35248538822 0x21561f083eb0d46 0x1f2c42bc3af0d75 0x216e41a86cc90b3)))) (q (q (q (w 0x217639183af0e25 0xdc237882b107d 0x1fe40db483f8642 0x20fc23685530996) (w 0xd3c0bd81350e02 0x15c18583390a22 0x120c291848507c2 0x154e2418523100a)) (q (w 0x154c1ad83e10671 0x15c18583eb07e6 0x20dc0ad88588aa7 0xf842a983eb02b6) (w 0x27403580808aa7 0x20fe08f8837813e 0xfac29c859710b5 0xf8424185230aa6))) (q (q (w 0x21661d787148aa7 0x14e42c5872507d6 0x120c29183e10aa6 0xebc1f587128aa7) (w 0x14441f085530e46 0x217e059823a8aa7 0x1f0c32848618536 0x218e2a9840907c2)) (q (w 0x42413a80a90fc5 0xfcc19c48658faa 0x218a434c38f10cf 0x211c3664863875e) (w 0x104422c81130232 0xfcc19c83930c9e 0x15c18583eb07c2 0x2032423c553089e))))) (q (q (q (q (w 0xd641c988650242 0x1aec1f083f30672 0x4d40ad83eb0e1a 0x8d422780570616) (w 0xc2c1f08866901b 0x211c406838f00ae 0x14442a384850a46 0x1c12406c8630aa6)) (q (w 0x10cc423c3eb07c2 0x1f8a406c863101a 0x9e428647e38466 0x9cc13b486384f6) (w 0x33c3f18863021a 0xce41ac839301ae 0x4d41f083f301d6 0x121402b830b0a46))) (q (q (w 0x144411a85530a8e 0xf4443440eb901a 0x219a139c0570616 0x9cc075835b01b2) (w 0x3ae02b830b101a 0x9ce26182990a99 0x9de38a83af0e49 0x3ac1e8c3eb07c2)) (q (w 0x10243e686ce81d7 0x60416d85888987 0xb6e09a81b10a82 0x5a3e6c54110a1) (w 0x7cc04847e380da 0x46c08c8620901b 0x164c1d784c290a3 0x1b32261c55301d6)))) (q (q (q (w 0x130c075859307d6 0xc2c1c9886690cb 0x844178486780ae 0x3da435c11f0c62) (w 0x21b6087810d019e 0x1f3c12982b310d6 0x1c3c1f9833906b2 0x15c185815b07d6)) (q (w 0x148c43387cd051e 0x219426180eb090e 0x1fa43bd48658aa6 0xfac35d80d705c6) (w 0x3ac43284870a46 0x15c18588690986 0x1172075c85507c2 0x206c0c044c38742))) (q (q (w 0x4d40f882cf05ea 0x3da3f4c0570616 0x43408780cf10c6 0x113c2cf81210fd2) (w 0x144c09a875b0a8e 0xce41c9838f06b2 0x1fa602b830b07e6 0x1fa2410c2a51041)) (q (w 0xf8429180eb090a 0x73c15747e98aa6 0x5dc3f8803305b6 0x15c1858523026a) (w 0x164c2898487090a 0xb6e0ab82488067 0x12163e68547055d 0x9240d1822b0fc5))))))) (q (q (q (q (q (q (w 0x6ac0e781c90302 0x73e09a875b090a 0x73c40d8823048d 0x121c3f485930066) (w 0x4d43ad85530a8e 0xfcc19c838f0a26 0xc2c291848301d6 0x1162019c05707c2)) (q (w 0x148c40240eb822e 0x15a2019c0330906 0xdd423741cf89b6 0x121601987648907) (w 0x20822a9c4150a9d 0x1d6e18283010432 0x156c18084cb0595 0xb2a3e6c53b054e))) (q (q (w 0x1f8e1808307043e 0x156c28481c70489 0x21404f47e9839a 0x206e26985688fe3) (w 0x148c25084670921 0x215627181b69047 0xc040f781c90449 0x71c1214865860a)) (q (w 0x1d0c4104867860e 0x15c1314869854e 0xe44275486b80aa 0x21c6233848c90df) (w 0x1252439c1630901 0xc1243ac4d10646 0x2084164887783d2 0x87c1644879854a)))) (q (q (q (w 0x7ea43dc301060e 0x21e41648219010a 0x7ee43d82a51042 0x21e629582d104bd) (w 0x1c2243ec49d0ded 0x1c6243fc70f09a6 0x7ac3d54881875e 0x220e02684908f57)) (q (w 0x91c12682290f55 0xbec3f8424d860e 0x13f42858244910b 0x13f42858248910f) (w 0x222e1be80809113 0x12322dac5b50009 0x11d2446c4670a4e 0x13e4417488f839a))) (q (q (w 0x5fc131482f89f6 0x1d34107863e9123 0xb6e28e82da9127 0x1ec244ac1570485) (w 0x7d412f47b185c2 0x9940f88262912f 0x14bc1324899844e 0x209641282489137)) (q (w 0x162244ec4d309e5 0x82c31d489f89a2 0x2fc16d48a1841a 0x228e0f4825c85b7) (w 0x9923e8c8990fa1 0x1c3a452c2d10a56 0x18ba453c631041e 0x6da454c6fd041e))))) (q (q (q (q (w 0x156a455c2a90542 0x7bc41c48ad8a2a 0x14242c048af9156 0xb3445183049163) (w 0x22ce167825c9147 0x1bf245ac2950c99 0x35c3bd48b7893e 0x141c23a48b9844e)) (q (w 0x160a45ec5591177 0x22fe2b981b705ba 0x93428484b70ab5 0x9361538301048e) (w 0x14062c285010b0d 0x60a2c2c04f1019 0x4dc1194183826a 0x151625e85448467))) (q (q (w 0xcda274c4b909d1 0xc2c19d43378616 0xce618583388677 0x602190c3090641) (w 0x4d40c34181826a 0x61609a8184830f 0x133a275c4b909d5 0x4cc0ac44cf896e)) (q (w 0x2a613c80a882b3 0x21ba13cc1330f55 0x12cc26345878972 0x131625984c4898f) (w 0x5b20b5c13102d5 0x12d426f41318262 0x50e097814282db 0x1e7a0a2c12f0289)))) (q (q (q (w 0x14543f944df81c6 0x1eae28d87d68f3f 0x22f23ebc5151055 0xaac3f447f38a2a) (w 0x1ffe29787fe8fd3 0x21ea3f0c4b70fc1 0x146c3f7480d824a 0x20ae17d88ae8fdf)) (q (w 0x16da0fdc12503f5 0x14543e645b78a26 0x4be09787528f9b 0x122d8c5b10009) (w 0x16bc00245a98b52 0x16be2ec81a8800b 0x6a22ecc5db0351 0x17ec1a641a98bbe))) (q (q (w 0x177e2fe834c8bb7 0xd322fdc6010699 0x18141a645fd8c06 0x16be30e85ae869b) (w 0x16a22edc61d0bb5 0x187c2ec45a98c3e 0x177e30f85de8bb3 0x175a2e8c61b0ba1)) (q (w 0x186c2fb45d78c36 0x1630b80048bef 0x17ea0d4c6170351 0x18342df45fb8c2e) (w 0x17ce30685f28b7f 0x17f22d8c60d0b61 0x17bc2e545fd8c1a 0x17be37480168b97)))))) (q (q (q (q (q (w 0x5a1abc357002d 0xc2c00b43098612 0xc3618680168617 0x5a1a8c351002d) (w 0x1a2c00b435d86ba 0x180e36f80168c03 0x5a302c6e1002d 0x1bbc00b460d8d92)) (q (w 0x186e37580168c2f 0x5a30ec6e3002d 0x1b9c00b461f8d6e 0x1ade37280168d17) (w 0x5a34fc69f002d 0x192c00b462d8c5a 0x5600a8360802f 0xd82325c66b06c1))) (q (q (w 0x441b0400b8016 0xd8633e864a8023 0x2a22f7c67d0bdd 0x4e418640a9826e) (w 0x18063318600861b 0x1812301c66f0c05 0x19a430646058ce6 0x185e34286168c1b)) (q (w 0x187230dc67f0c35 0x199c30f461d8cee 0x192e33d868a8c3f 0x1a7a335c6790d6d) (w 0x188c316468b8cca 0x5e32080168c47 0x972316c5190fd1 0xbcc415469f8ffe)))) (q (q (q (w 0x12ae25585b685e7 0x197a2dbc58f0f99 0xc2235bc28d051e 0x1242364c0db01a2) (w 0x1b860bb86df8a5e 0x922371c1d70ab9 0x1e6a372c14d0456 0x5dc24646e78f62)) (q (w 0xbcc16a83048dd3 0x1f6a179c3011156 0x1e8a375c3b30762 0x1bbe2af855d039a) (w 0x57e0af81650fb9 0x6da3a9c53b0b05 0xbf23d1c21f0432 0x10bc2b647cd8566))) (q (q (w 0xe741cf834c8fb7 0x1fa628485608fbb 0x1e3e22e878f09ed 0x1ffe25984b509e5) (w 0x18a436086670f45 0x17f430884c69057 0x89c07287fa90df 0x10bc22c47fb8a62)) (q (w 0x1d4a200c40110f7 0xb5c36348af8a52 0xb5c45748bd859e 0x21ea457c58f0892) (w 0x23063ee887b880a 0x1832461c16308fd 0x23160058011002a 0x185a463c16104ad))))) (q (q (q (q (w 0x185e3a3800b0022 0xc0a464c58f0ea5 0xe7c22e48cb85ae 0x12cc2a68740919b) (w 0xb140d485ea919f 0x14a42c448d184d6 0x77c0f0856a91a7 0x235e2c7878091ab)) (q (w 0x181a46cc2c90605 0xb8c3a946078bb6 0x23760ef825291b7 0x154246fc4b30a95) (w 0xa142a748e1837a 0x104021847e91c7 0x239e224875091cb 0x1d1c31f812511b1))) (q (q (w 0x14242ae48d98d0a 0x12d42b448e98496 0x23b615b856c91d7 0x1d2c3a6858f0db1) (w 0x23a628c88e891df 0x10d422d83830ad1 0x23ce15b82ec91e3 0x63a47ac0370611)) (q (w 0x6fc47048f78042 0x23e62d1858291c3 0x21a6153868310d1 0x231247ac13311e9) (w 0x3cc08048c58dae 0x23ee1b3854a8203 0x1782142c28511e5 0xbba479c1ff040a)))) (q (q (q (w 0x4430e48fd857a 0x23fe38e80150016 0x1402480c27f0a9d 0x104422c490385ae) (w 0x104414a854e920b 0x10d421785fc920f 0x1d1c00a86169213 0x242e22487028c2f)) (q (w 0x2082486c3910b11 0x20340fd875b03ee 0x4cc12241fb824a 0x1424124490f826e) (w 0x31c19183d29223 0x1c340fd86309227 0x4430d49158ce6 0xbc248bc73d002a))) (q (q (w 0xaec12a49198526 0x122c0fa81809237 0x10ac22d491d8922 0x24860b1818c923f) (w 0x1622491c1f709d1 0x11419349258892 0xc4c2f98610924f 0x59c1294313898a)) (q (w 0x5a412b45f38572 0xe0c1bf847a8c23 0x27c013809c86ff 0x122c242848c804f) (w 0xa3c2a644858a42 0x24ae08c85f09253 0x72c016837b0101 0x219a496c099013e)))))))) (q (q (q (q (q (q (q (w 0x219e2ca82cb054a 0x20e2126c5190499 0x14ac179492f8a56 0x14bc44842f385a2) (w 0x9c613880f69123 0xbca441c04b1105 0x121c0c242f38b1e 0x20e2498c05703ea)) (q (w 0xe8427b49338b1e 0x24de269856e926b 0x90a49cc1ef0449 0xf24087493b82a6) (w 0x24fe2918538927b 0x1232235c46b077d 0x16b24a0c48b0066 0x225a2d6c4a108ce))) (q (q (w 0x5fc411489783ee 0x25161ca84e89287 0x5ec27188b110f1 0x251e0ad825c9163) (w 0x25024a4c1fd09e5 0x252e29184a108ce 0xbfa4a6c4d90ad1 0xa943fa494f839a)) (q (w 0x4943d182fc8feb 0xa4c47082f092a3 0x1444233850c91c3 0x25560b1825692a7) (w 0x23d24abc2950aa5 0xefc12182470456 0x15bc268894a91eb 0x14040fc810e92b3)))) (q (q (q (w 0x1384195848a92b7 0x534121495d8a4e 0x2586146823a92bf 0x147437249638166) (w 0x259e220850092cb 0x156a4b4c44b0a01 0x132c28a853b0552 0x25b62e8814292d7)) (q (w 0x15824b7c1210601 0x1c4078446988d2 0xaec1764971823e 0x1336266815892e7) (w 0x201629184a11009 0x15fe2bf89230b05 0x1e12491c31708d9 0x2ac11d49758866))) (q (q (w 0x25e616482fc92ef 0x133a4bdc0d501e1 0x119c239497d83b2 0x260615d82ea92ff) (w 0x260e1c5838d0a01 0x133a405c2931015 0x148c4a9498583ae 0x261e0e387d692a7)) (q (w 0x8e24c4c20d09e9 0x46430a498b851e 0x263e08c82ec931b 0x1b9628e80b90dc9) (w 0x2646215839b08c9 0x98a4c9c2d104b9 0x147c124499582ee 0x253c3c049978186))))) (q (q (q (q (w 0x89c28e8248929f 0x2c00a86049333 0x18124cdc70d0022 0x13aa4cec0b9017e) (w 0x8a4122499f83de 0x8543c649a1829a 0x268e297825e8f1b 0xce24d2c5270915)) (q (w 0x269e246848f0a5a 0x1e523fcc52f0ff1 0x5624d4c2bf0582 0x119c37049ab806e) (w 0x26be204854e935b 0x24ba13ac27501ed 0x9bc0db492f8f62 0x75e2ae855903ae))) (q (q (w 0x9be39e800b122d 0x42248bc0d704b9 0x1cc1fa410984ea 0x12944d6427581e2) (w 0x32c4638142935b 0x17842ee85b10ba2 0x26ce0e185509363 0x26d60fc839709d1)) (q (w 0x26ce14c89b30471 0x11f24dbc323078d 0x10cc40d49b989a6 0x26f61ef866c9377) (w 0x1f5a438c17b10e1 0x9fc2b049bf82a6 0x13dc17883ff097e 0x8441d0811b08ba)))) (q (q (q (w 0x270e1ff84569383 0x14024e2c117101d 0xc824e3c4d10856 0x10cc2b449c986ea) (w 0x27362c988109397 0x19c61d783e90ce1 0x19d24e7c5270b05 0x19b633689bd0ce2)) (q (w 0x2682338c12112f1 0xce214fc51d053e 0x25e624686758722 0xefe18b851b077d) (w 0x97a4dec1790671 0x1dc1fa49d1845a 0x101c46649d381e2 0x23362928538880f))) (q (q (w 0x10623f8c2170fe1 0x14bc438441986ca 0xf1c43a856890e3 0x97412f80c70a16) (w 0x133a43ac4330a5e 0xdf44be49d586f2 0x25ae2c7896a86fb 0x27324bec0c31339)) (q (w 0x148c4a0499d8a42 0x268628e89a09283 0x23d2437c4b310dd 0x14bc45848f58a3e) (w 0x23e629388f89163 0x123e24785030925 0x23ea249c2e11161 0x11ac47448b18826)))))) (q (q (q (q (q (w 0x21f4346446b8abe 0x169633685a490fb 0x236a474c58d0ed5 0x163c4e748db8a56) (w 0x5d40cf49cd8a76 0x32412b49cf80ca 0x5160dd814493af 0x6624ecc4110a9d)) (q (w 0xdf401c49db83ea 0xa9c18f847506fb 0x1b40a582431112 0x109a4eec0c30a3e) (w 0x109e1a8835d0612 0x534124813701aa 0x2774061851f0dca 0x1943dc49df854e))) (q (q (w 0x5341248137084e 0x2774061851f0dca 0x1432213c9df054e 0x257a2bac5750ae2) (w 0x2152213c0c3084e 0x215629384950972 0xef61de89d508d9 0x188a4eac3a10df9)) (q (w 0x18e4008800b002a 0x277e0bb887893bb 0x13c427a81bf10dd 0x94c02080cc93c3) (w 0x10dc2b449e384aa 0x17e62fc832893cb 0x19b421b84390f29 0x116c1b2845893cf)))) (q (q (q (w 0x57e336815e93d3 0x122d3c66d0b4d 0x19b42d440058cda 0x1bae33686ea8b53) (w 0x16aa2dac66d0b69 0x19b42d845ab8cda 0x178633685e08b63 0x17722f1c66d0bc5)) (q (w 0x19b42d745dd8cda 0x176633685d88b5f 0x1e520d4c66d0351 0x19b447947958cda) (w 0x234633688d091e7 0x26c24d4c66d1351 0x17ec305466d8cda 0x1d5413144198832))) (q (q (w 0x5dc252848c8c17 0x169c2dc49b188ce 0x50c2d885d28b73 0x14e429086c693d7) (w 0x175c0b54539919a 0x44335416b8bba 0x175e39580150016 0xbb417882b511e5)) (q (w 0xeec11b854e8cd7 0x13e42ac48f38812 0x20724f6c53b1072 0x182420b481d826a) (w 0x844f544178bb6 0xab22edc2390476 0x17fa304c1ab0362 0x16224f5c431085a))))) (q (q (q (q (w 0x14bc4ca49ef8f62 0x27c61f8872a932b 0x22b24f9c1770929 0x26c2456c4b7097a) (w 0x128c49149f58a5e 0x248e25d84b70a36 0x1d1c4fbc4330ad9 0xce24fcc2b305ae)) (q (w 0xcf423849fb809a 0x12e4246848b032a 0x123a4fec4bb096e 0x11bc2368195067a) (w 0x12dc25c89fd09f2 0x127c39e433d8976 0x1ba629786e893fb 0x122a4ffc3e90df5))) (q (q (w 0x12ec25c848d00ae 0x17fc2fb832880af 0xcfe19f83388bff 0x12dc25e85190ab5) (w 0x30c1d7870c9403 0x28160b182529407 0x17ba503c1630321 0x282e0688a0981b6)) (q (w 0x175a506c3f30df5 0xd7c1aa835b13f2 0x283e1f786fa93f3 0xf7c37d49f993f2) (w 0xd544fc88ff1423 0x11b24fcc35f06b6 0x12ec25b83170a36 0x45c205845c9427)))) (q (q (q (w 0x285e07288fe942b 0x1b0250cc9210d81 0x286e0ad816304be 0xe7447983b10ff9) (w 0x16242158457073e 0x1ff62eb859d0812 0x1ff42ca89b90e8d 0xd6c1aa84b9097a)) (q (w 0x1d0c39e84b106be 0x1aac386818d027e 0x146c28885151436 0x7f427c84ff0a3a) (w 0x1a5439e849b13f2 0x14cc1a284ae8ffb 0x14dc39f48f388f2 0x4ec237847511e6))) (q (q (w 0x126c25d84b7031a 0x12ba479c6950e7a 0x282a1a2c3450a6e 0x12dc1a2846f006e) (w 0x1b0412e84790976 0xde0ad869502c6 0x5643d480a51411 0x58c360825d035e)) (q (w 0xe8a1a2c15b0d2a 0x10cc21c83670c0e 0x22742b484f513ca 0x19621d1c4b109a6) (w 0x1d1c2c787430fb2 0x1aac072871d0746 0x24c24d834502ae 0x1a540b186c104ba))))))) (q (q (q (q (q (q (w 0x62c01b847502b6 0x1a5439e84bb096e 0x15a42198a16806f 0x164c2eb874709a6) (w 0xd6c1aa84af0b36 0x24e39e847906be 0x11d404983191415 0xdc0c9813b08de)) (q (w 0x56c0b186c104ba 0x12dc0fe87fd11e6 0x6bc11289f90976 0x1a5439e849b0366) (w 0x494180403785f6 0x1c72049c54f04fe 0x10240494345875e 0x10942ac43a38e1a))) (q (q (w 0x113c1d187430a2a 0x12dc1af8355097a 0x166e25c89668747 0xa9c32c885f0d55) (w 0xd54214460784fe 0x26442b4442986be 0x166c3a384d309ea 0x4b418086070852)) (q (w 0x1c3424d83a30e56 0x6bc11289f903fa 0xdc34a873d0366 0x11d418b84ae8747) (w 0x146c25d84b708de 0x16042958a188b37 0x181e24d84b9097a 0xa9c13f82390d55)))) (q (q (q (w 0x24a3d4c13b115a 0x126c2b484f508a2 0x12bc1de409389a6 0x10ac1cd846507c6) (w 0x6bc096856909ea 0x4b639e851b0976 0x1d0c09680930bad 0x181c3a384d30f52)) (q (w 0x7f41d1859b0276 0x27e41af835b06aa 0x6cc0d7822508f2 0xdc34a873d0936) (w 0x4b64e5871c8127 0xd544e583e111fd 0x134c049835f06b6 0xe8e04989f10e7a))) (q (q (w 0xe8c3a385210b01 0x12e425e80370126 0x13e4237403793f2 0x21a42c78a008127) (w 0x284a1d1c1b30e86 0x1c3437d83bd895a 0x12be38e83e3875e 0x2492290c2890471)) (q (w 0x181e25c84bd0a52 0x12ba3afc75f04c1 0x12be4fc80370c0e 0xe84303ca0f0e55) (w 0x8844ee81fd0eea 0x134c1aa835f06b6 0x12bc3a380370e7a 0xfb41f384248f53))))) (q (q (q (q (w 0x156437d835f06aa 0x1ea439f850f0b2e 0x156625b84bd0e86 0xfb41ee812d0bad) (w 0xd7c1ad83550df6 0x10a4232412d89a6 0x1cac2568a13024e 0x1dd4215839b0742)) (q (w 0x1cfc2a384d31036 0x1cf42578747025a 0xd7c1ad822113ba 0x15640fe803706aa) (w 0x283c2ce40378df6 0x15642578547141a 0xef43864037806e 0xef6491870c825b))) (q (q (w 0xef21eec5270b01 0x13e412443bd875e 0x16d42fc44298a0a 0x12be418826688cb) (w 0x90c23a80350641 0x12ec25b83550a3a 0x4ec049848c8ab3 0x24e0c8819302b6)) (q (w 0x17e61f889410bad 0xcf601b833d0e65 0x1d0c0d988691401 0x12dc25c80928e57) (w 0x26ac23640938976 0x12dc0d787a988de 0x1f6624684f90976 0x127c37d833d0d29)))) (q (q (q (w 0xdc39985f90e7e 0xd541ad835f0976 0xcf437d45f98972 0x98406f8344867b) (w 0x146c02b870d0302 0x4ec23784f909fe 0x12dc0d9815b031a 0xcf43ec84bb0d2a)) (q (w 0x12e40fe873d0bf2 0xdc39989f90976 0x2bc386433d846a 0x1f6625186fa8bf3) (w 0xcf601b833d0e66 0x1e862f78a0b0f41 0x282a3fec5271265 0x89c297826505b6))) (q (q (w 0x1ccc4fc833d0d56 0xfa43864831806e 0x122c02b8339075e 0x12e41ad84bb0782) (w 0x17ba02bc0370e66 0x1faa456c0b9017e 0x23ce006805500a2 0x34029804f0fd5)) (q (w 0x43405c8270924b 0x6542c28429048a 0x6cc49281810442 0x27e41af835b036a) (w 0x484418833d0d56 0xce20cac50509f2 0x65424788f3077a 0xd6c1af83c1036a)))))) (q (q (q (q (q (w 0x27e401b87330972 0x1c741f7844d00ae 0x12344d385270a5a 0x12ec1af835b0972) (w 0x1c720cac0370e66 0x654244832f00ae 0x24f202bc0370e66 0x3640c082210122)) (q (w 0x65402b83390ff6 0x4844fc835b0366 0x3c405c80f680af 0x42c0878091012a) (w 0xd7c1ad81b50366 0x3641e4812113f2 0x15e1ad8057067e 0x15e02b833d0d55))) (q (q (w 0x1ccc02b83350689 0x30c3dc4091806e 0x154026833d0d56 0x136048870d00ae) (w 0x15e13f855310d1 0x1582048c52d0689 0x1cac2cc8519084a 0xd7c1aa84bd0e86)) (q (w 0xf7c2ac4095896e 0x63409d8a030e3a 0x65c34a81fd092e 0x24424a815b0916) (w 0xdc39989ff0e1a 0x1aac02684bb0972 0x6cc32c8057067a 0x27fc386833d0d56)))) (q (q (q (w 0x3c417c824280af 0x1a540c6813b00ae 0x604029804b092e 0x1254245815b032e) (w 0xcf441886ab0122 0x7f425d81b30972 0x1c3402680370e66 0xa5432c403793fe)) (q (w 0x46432c404d85d6 0x12ec25b87f680af 0x12ec25c86e88123 0x65602b82ee8303) (w 0xbaa026c2b30099 0x149c2c44197904e 0x12f415982bb0e8e 0x7042ec42f98972))) (q (q (w 0x14bc4f9432f8baa 0x8e219ec4bb0972 0x217c32c433f8276 0xcfc237851b0e1a) (w 0x1b5c25d84b7104e 0x52c2f7433f806e 0x2421e4c0cf077b 0x36407840918a3a)) (q (w 0xcfc04886aa8853 0xcfe06f825c8123 0x245a244c28f05d5 0xabc122455985c6) (w 0x97a157c1b5035e 0x16a43c5425f89fe 0x1862dc80608bdf 0x88a192c32508fd))))) (q (q (q (q (w 0xdc0d981af0122 0x88c25686fa8123 0x24401b81b3035e 0x24608982ee806f) (w 0x16e627c85050489 0x1e52374c28f135d 0x14419d472b89ae 0x1ee610682ea8f17)) (q (w 0x1fde13f88530a9d 0x15aa307c5af0c1d 0x5842d54831856e 0x4ec2cd41618bba) (w 0x214e20687948b37 0x157a48bc367098d 0xce2499c3ff04fe 0xcf4254825d00aa))) (q (q (w 0x6061ad818102ee 0x12e425e82e30b01 0x25219ec7470a56 0x103c32c409590d2) (w 0x175249ec39f08ba 0xacc17645d58bb2 0x152c1b284f092cf 0x175409843658982)) (q (w 0xaf415b85e08bab 0x22b44b88184856f 0x43c29789250b0a 0x6d40d9826504ba) (w 0x47c06b835f06b6 0x203c17786390566 0x1e1436080570c0e 0x26463038747041a)))) (q (q (q (w 0xbf44d3c2b30ad9 0x10cc01b82a71357 0xc1a4dcc6070242 0xdc3a1859d0fee) (w 0x26e4303844f141a 0x11344c886d70242 0xf041af835b089e 0x264630387470866)) (q (w 0xdc2b687f70f99 0x264439e47cd8c0e 0x206c39e49918d2a 0x89c06b89950e66) (w 0x264430387470866 0x26e43c286c09373 0x1e1630387470866 0x10cc3e681131011))) (q (q (w 0x109c38680950c0e 0x6cc4c887850dae 0x2563038747089e 0x12dc22c893305e1) (w 0x1e1630380570c0e 0x100c13984d910a5 0x1d0c14789cb0a9e 0x16840cb82bd0f0a)) (q (w 0x1aac22784b1041a 0x283447682e9012a 0x1a5430387470866 0x15e02b8606832f) (w 0x1cca0cbc1970e79 0x10cc1e081811036 0x181c21989a70c0e 0x25d430341818e7a))))))))) (q (q (q (q (q (q (q (q (w 0x9cc0c086c084e7 0x1d7a0cbc747032e 0x97402781850a5e 0xb3c06b810f0216) (w 0x616090835f0366 0x4f433689230bf1 0x12c411d82390042 0xedc09f866c8367)) (q (w 0x179c14e80f9047a 0xb0415f84b10b5e 0x168614b865884e7 0x179c22d88c10539) (w 0x16842f185af04e6 0x9fc181859d0a8e 0x10cc22780370962 0x2543558a0d0c0e))) (q (q (w 0xafc15981970dae 0x275a139c7470582 0x4f4399866d02c6 0x8ec11c81b30042) (w 0x48413941b38962 0x1bea139c1970dae 0x6ce16082bf0366 0x1d1c0d982730e79)) (q (w 0x1b042b680950d56 0xd6c227844d030a 0x1d1c21983c106be 0x1a540cb86d70c0e) (w 0xfa4059870c830b 0xbf413f823b0cb2 0x12a40d041b3806e 0x94c49b815b0e66)))) (q (q (q (w 0x1d1c01b81b30566 0x1bec090873d00ee 0x1b5c0c281810d82 0x10cc04a86ab032e) (w 0x181a04ac6070e8e 0x1a541068659131a 0x22e435586d70303 0x8ea0c2c73d012a)) (q (w 0x18e44b880ab104e 0x146428641979382 0x25429584bb097a 0xcf450685a3044e) (w 0x181c22780950aca 0x1dec27f81968367 0x1aac0c284bd01ae 0x181c39e86d70366))) (q (q (w 0xcf450685a3012a 0x181c22780950aca 0x12c01587a0830b 0x2ac09d847501e2) (w 0x12ec25b823b0472 0x13fc17e827f04ba 0x22e43bd81210d56 0x14ac0c282d101ae)) (q (w 0x2482015c095006e 0xbe43ca87330382 0xe7422c842b085a 0x9fc2b0878f07fe) (w 0xae402b82f1127a 0x12dc25884bd056a 0x1464303802b0d82 0x8340ca820d0d56))))) (q (q (q (q (w 0x19aa0c2c73d0c0e 0x16c4030827f0236 0x63409d801d0496 0x58c1928a0713ae) (w 0x160439984f90a0a 0x12c425c84bd07ba 0x181c01586c1012a 0x1cf42d1820d009a)) (q (w 0x1b5c3a18a03089e 0x2152026c607141a 0x6bc0ad8251136e 0x65625d81b50cfa) (w 0x19620cbc073013d 0x11641ce8795080a 0x181c49e84b108b6 0x10c42168794835f))) (q (q (w 0x77c10482b5035e 0x24f425882f105da 0x6be303802b0d82 0x22b44b883c90485) (w 0x11741cd809f0106 0x6bc13f856107fe 0x18e408f807100ae 0x14640c289c10d2a)) (q (w 0x1aac01b84b7097a 0xef415741858c0e 0x13e428280cf01aa 0xacc31c858112e2) (w 0x12f417882ed0422 0x1b5c50180950972 0x6bc13f895e835f 0x168c501869500ae)))) (q (q (q (w 0x113c39e8185009a 0x181c50686d70d56 0x4843fb82fc809b 0x1341d1803705ae) (w 0x13630386ab012a 0x15e0b181950e65 0x1cf436b81810099 0x8e42cd84248303)) (q (w 0x1ff418189ed04fe 0xd7c1aa84b90b1e 0x181c2278037096e 0xe840304037941a) (w 0x2da0c2c60709ea 0x153c30384110812 0x95c06585a70b7a 0x1f64049419593ae))) (q (q (w 0x58c0c581890e66 0x8ec11c813f032a 0x24e026802b0d82 0x6440c6813f0309) (w 0x95c10081e70196 0x12c402b88d113ae 0xac360804d0aca 0x17c0c94057812a)) (q (w 0x16c408e813f041e 0x5742ec85e10b9a 0x95412980cb0192 0xa2414c829b00ae) (w 0x1b0402684b10126 0xf1423f411d8056 0x149c399816304ae 0x4740c2c42b0b12)))))) (q (q (q (q (q (w 0xac36084b9097a 0x11dc2f1411d812a 0xd34144829900ae 0x27a40498403073a) (w 0x1b04258845908b6 0x614303804d0056 0x48401b8743023a 0x1cf40c082e905ae)) (q (w 0x13434a84b9097a 0xae04a802b0d82 0xaa01bc2b50bb9 0x25b42ee402b87c6) (w 0x15e0b48324809b 0xae0158a110e39 0xbac12981890471 0x25600285c28127))) (q (q (w 0x48417e411d93c6 0x1cfc4fe802a8303 0x28441a2402b941a 0x1bec0158695025a) (w 0xfc02281908057 0xe0427a412d8652 0x940c941858712 0x62e1c385688313)) (q (w 0x27320cac2a70c91 0x89c3dd41af85ae 0x6d6278873a8367 0x642107c53b0cc1) (w 0x1b520a2c18f028a 0x17a2125c4b31252 0x6f4139c29d0352 0x138c17288388537)))) (q (q (q (w 0x22e435c429d8a4e 0xa9c2cc8306855f 0xc9610687fe85f3 0x198200fc01f0311) (w 0x9820c4c6471172 0x5fc248432985a2 0xd1600d88f6867b 0x6e00d80210325)) (q (w 0x15b21aac2cf0601 0x4f4097435b857e 0xd7e0418058825f 0xca21c3c26b0ad9) (w 0xb4433443298a56 0xac2958839125e 0xb4433487b08747 0x155c23a43bd8056))) (q (q (w 0x4fc11e43c98a2a 0x21a412143dd816a 0x14ac16888c887c7 0x11de2cc87308807) (w 0x12c62c7858d0da1 0x11de25884770db9 0x642258c8db0d69 0xa5c11f44b780b6)) (q (w 0x132c3f4423f827a 0x12ee28a84728973 0x160a25ec5270ca9 0x14ec2cdc52b05a2) (w 0x163c359869b0d3a 0x23a22d0c6b30d3a 0x9522e1c52709c6 0x219c18040c98192))))) (q (q (q (q (w 0x562095c02b0256 0x83427b45cd8996 0xb2e01582ca8bb3 0xb220dbc02b036d) (w 0xac3f742c98056 0x17a6015869e8bcf 0x12aa2fcc02b0fa1 0xac3ef44ab8056)) (q (w 0x18e601588208c0f 0x9e22dbc02b0b6d 0xac3d842798056 0x19f6015880c8cb3) (w 0x1f9234ac02b1155 0xac45f469b8056 0x1aae015875a8d3f 0x2a360c02b0dcd))) (q (q (w 0xac3f1400b8056 0x1b9e01586ee8daf 0x42377c02b0f45 0xac00a40118056) (w 0x7ee01581fa802b 0x2542179c02b05e5 0xac0eb46fb8056 0x1c36015878c83af)) (q (w 0x27ba338c02b0ce1 0xac40e471d8056 0x1acc0d786a68057 0x237c3a041af8d3a) (w 0x14044da810e8d4f 0x1a2e005868a8e67 0x187a39ec2b90bc1 0xf40c8473f90f2)))) (q (q (q (w 0x16862d086b08e87 0x1ac600580150c3d 0xc1c3a3c2a50595 0xb2c180475b860a) (w 0x1d6c10a821b0c72 0x54008868a8eb7 0xc1c10d82ca8d17 0xb4c182475f8602)) (q (w 0x3c09a873e8f0b 0x1cfe00981370012 0xb8c3bd85090b05 0x1c323bdc52b01ae) (w 0x1d7e3cc875f0542 0x180600580150c01 0x1d7a3c6c70d0609 0x3c00b475f8b1e))) (q (q (w 0x4843af80130012 0x1c3416582fe8f1f 0xa9c14f890f12d6 0x68a17fc58f0a32) (w 0x6da3d0c6710292 0xef42c147a385ca 0x42408747b18a56 0x1e22046c0d5011a)) (q (w 0x12944bf410989f2 0x176c0dd82ea8f13 0xa2c2f045db8472 0x4cc12447bb8502) (w 0xb7439947cd826e 0x1a7e34f81b70a4e 0x1402399c2e512b5 0x258c32347d185ca))))))) (q (q (q (q (q (q (w 0x1a7e399869e8fb3 0x1e22399c14d1031 0x1e723c4c51d029a 0x1054329479d81b6) (w 0x1f7e26889e0882b 0x50a179c73f05e5 0x147439947e38b9e 0xb7c16c81b68e67)) (q (w 0x1f96205866085b3 0x1fa6222844b1189 0x2c00a8011002d 0x1fde11789948fdf) (w 0x1ac2300c0110c01 0xb1c0db46b18022 0xae410182ee858f 0x2036159810e9013))) (q (q (w 0xa7c256870d0345 0x1944bd481d829a 0xc1c10d82c89043 0xb34163482792de) (w 0x5c40328198858f 0x5e4252819e859b 0x26b42c389b090a7 0x4d445948678a5e)) (q (w 0x136e26d84f290d3 0x22ae25389790921 0x11c2456c5870919 0x7dc2c3437d86fa) (w 0x227e215889e917f 0x129c3aa88bf0dc1 0x1494131850b04ba 0x2306253893e917f)))) (q (q (q (w 0x1bb247bc1490fad 0x3da490c0cf01aa 0x1f5c0db4923888a 0x7a434d89a1110e) (w 0x11ba497c19f0346 0x1ed449749339392 0xd44e4492f829a 0x6da01ac47308de)) (q (w 0x51c0db493783ba 0x24f612382430452 0x11f21a3c3470955 0x1eca0b3c4d702ce) (w 0x7942b544ab8a1e 0x1ece190860689af 0x23a249fc9bd0919 0x6da474c4e10a4e))) (q (q (w 0xfec21249518452 0x256e268848e87f7 0x16224afc4e10671 0x22aa4b6c10f136a) (w 0x15e43aa497982ee 0x25ee0bb899504ba 0x25ea435c86b0615 0x1b43f0497b894e)) (q (w 0x7a40c347e186ea 0x131630784c4830f 0x1c02307c3f30d95 0xb7c133497f87e6) (w 0x38c292897884cf 0xb7e28888c081c7 0x149606880db0c05 0x166c417816f1289))))) (q (q (q (q (w 0x166e27f84fb10f2 0x682417c5231155 0xd060bb86e10682 0x233427f89df0b35) (w 0x22ae430864c8b37 0x6da4a2c32312b5 0x125210bc21d042e 0xad439e495b8672)) (q (w 0xa84164878c8e7b 0x1e3609088270552 0x9ce13581c104e5 0x1ac2413c3f30d71) (w 0x4c24bcc4450896 0x4fc0974131865e 0xe541cb82e6825f 0x25ac165432f89ca))) (q (q (w 0x16024cac5831323 0x190434a82cb09c6 0x26c629d82a90caa 0x14ec2c083950ea5) (w 0xc0431682c8936f 0x19d448e42f985f2 0x26e60fa825c8ceb 0xd524dec67f0f19)) (q (w 0x35c45143558242 0x272603380f09147 0x145423685cd08e5 0x273602984908b9b) (w 0x196a4eec8b70d19 0x6824efc643093e 0x1cd24f0c7b50e1a 0x1d324f2c693093e)))) (q (q (q (w 0x1ff24f7c699093e 0x1ff64c8869509c6 0x1ed633780770f69 0x228a4f8c4e30919) (w 0x7bc43848a38242 0x22b6456849090e3 0x180a4f9c4c90f01 0x27e600a800b0022)) (q (w 0x149c0db802b13e1 0x182e297860a8057 0x25124a3c2d9128d 0xb743d1494582b6) (w 0x27c608c82f08f47 0x17a24fec4e91071 0x16c43dd49ff85b2 0x280e205864c9403))) (q (q (w 0x2826222844b13f1 0x1932505c49b1139 0x4bc11c4a0d8166 0x28461598a04941f) (w 0x99a4fec9b713f9 0x80c3dd426782f6 0x135626a872a8407 0x99a395c13d0471)) (q (w 0x7e44ad42678a5e 0xb6a047c08f0116 0x127c19241f9844e 0xc9624c889c85b7) (w 0x1c7244ec49d140d 0x93c179471d8a56 0x166e2c9859a85e7 0x24f24adc58f1361)))))) (q (q (q (q (q (w 0x1f342fc493d921e 0x4ae2ca812a8bf3 0xcba046c00d0119 0x12a41a0432f89c2) (w 0x135625a84d48683 0x232047c1f3011d 0x170c0eb408d86b2 0x134c23241f38ea6)) (q (w 0x714279446589b2 0x7600e80608b87 0x9f2030c191031a 0x4644b940f581ea) (w 0x1284270848484fb 0x2cc32a448588ce 0x25ce0f585008ea7 0x24f24d8c44b0d15))) (q (q (w 0x127434b493d8d36 0x142c1304a078932 0x146449e45038a06 0x142c116802a927b) (w 0xae0bb86591346 0x1bda433c1f710cd 0xbba509c6fd0932 0x108c3004a17856e)) (q (w 0xb444db4601883a 0x10ac21981ae9433 0x286e3fe8768835f 0x1b9e18182190dcd) (w 0x145c29d86e30eb1 0x4dc09a82628dc7 0xf1c2328568943b 0x23f60ff88fc88cb)))) (q (q (q (w 0xadc176820305dd 0x14bc50e89fe8407 0x287609f85b093ff 0x1eaa50fc087021d) (w 0x27a3d5c4670946 0x2886043810f0716 0x22fe0bb897b117d 0x1fba511c5971181)) (q (w 0xada512c41d0846 0x1d5425742b78412 0x15a415984d1091e 0x123e29784330ada) (w 0x12be186830b0dc1 0x1782433c86713e9 0xbc2513c2830522 0x178215bc2ed056e))) (q (q (w 0x25e22f0c287052e 0x149c50d88c90846 0x7ca514c6c7117a 0x14ec293858d0882) (w 0xadc0d287ba83e7 0x199c51441a58406 0x142c4d142038a2e 0xc8c26882b3092a)) (q (w 0x14bc1e385690ada 0x12564a285688883 0x32c12b8045078d 0x4400a8308928b) (w 0xc2618f831b06c2 0x19b21b0c05504b9 0x22fc4664a29827a 0xa4450b48bf894e))))) (q (q (q (q (w 0x2da15bc2b7041a 0xedc2dec5a70b7a 0x2636106898c919b 0x189250bc40f0f29) (w 0x1fda515c20d0422 0xebc3b947f781a2 0x8f41db812e945b 0x32e06588c6825f)) (q (w 0xf0c12a412f825e 0xf0e09782bf070e 0x16c2463c2c70bd1 0x43a517c0ad0162) (w 0x28bc2f0446188c2 0x28ce1f4864c9463 0x28d609d87ab0c99 0x25e250cc52b1431))) (q (q (w 0xfa437e49798a56 0x41c3e9810e946f 0x9323e9c0851442 0x2886090824d8186) (w 0x158c11e80cb1461 0x28ee06182469473 0x12da51ec4d112d1 0x9fc4bb44b783fa)) (q (w 0x10f621e88e892ef 0x17362e6834f0641 0xa6e2de829b0035 0x158c51c8387076e) (w 0x289a474c0cb0866 0x289c3354a3983ba 0x28fe207845c8cd7 0x19ac15c81ff05dd)))) (q (q (q (w 0x198446d86468cd7 0x236e51286610896 0x32c1db82bf141d 0x20da507c8eb0ada) (w 0x1f42520c09d03aa 0x139c4b44a438856 0x22441b42d585aa 0xe6c31280898dde)) (q (w 0x116422b8113022e 0xaa434a82d5109a 0x1a2430086430542 0x108c1ff83c10cc6) (w 0xb2c2738500909b 0x1a524b4c2a90d2a 0x22615482a10112 0x139e27387e90fa1))) (q (q (w 0x1b9a3e8c1131195 0x48418146e78252 0x79c27948cb85ae 0x291e4378795148b) (w 0x27a415b887b0bf9 0x145c425823a856f 0x1a1c426868d062e 0x1a1e13f8689054e)) (q (w 0x8ec06580b10b69 0xfa435c484b876e 0xe8c3ee884b1493 0x9fc27987ff09a2) (w 0x1d6425f86e308b6 0xe8e24f8459080a 0x2ac3ee83bf0df1 0x1e621dfc23b1096)))))))) (q (q (q (q (q (q (q (w 0x9a43ca484b83fa 0x212c156c6d5055a 0xe8c10082070dc6 0x101422d839d13d2) (w 0xebc3b343a388b2 0x212e0928a408dab 0x16f21d1c3a30da9 0x8ec11c80cb027e)) (q (w 0xef44db46d5876e 0xebc36a43bd8a56 0xef4323864504fe 0x195c20c83f70fde) (w 0x11641d785470746 0x1b8c22d839d13d2 0x1ec21d1c7590992 0x1b2a1dec6b50fd2))) (q (q (w 0xe8c15383f787d2 0x1b561f487028747 0x240c15643a38746 0x103c26881e1040e) (w 0x127c22e84f109ee 0x1ec0d38100840f 0x16d42dd85c90fba 0x2b409e85a7000a)) (q (w 0x8ec11c80cb0162 0x212a002c3a1073e 0x14044da807b8dde 0x80c33386290542) (w 0xe8400286b5117a 0x9fc103839b08a2 0x14ec3d8842d0862 0xf1412b41018856)))) (q (q (q (w 0x140426881a790e6 0x6bc2d0899102c6 0x151c080869d0cca 0x69a080c42b093e) (w 0x290c36984d102c6 0x19a425881b7053a 0x132408082a70546 0x127c3718759097e)) (q (w 0x16f2080c6d50856 0x69e065816313ae 0x6be32484bd12b5 0x58c11d8345034d) (w 0x6560ca8644834f 0x1ec40d781a70c8d 0x9fc1d7853b0dc6 0x10ac0808661032a))) (q (q (w 0x1a1c51b849f0746 0x69e0d381ae8203 0x117413f83af000a 0x1624f8459085a) (w 0x100c33389690d61 0x25a434541af8962 0x1a6a101c2a70cca 0x19a434e88c509ce)) (q (w 0x6bc0028203040f 0x1ea002c4590856 0x185c31f82a1010e 0xe8400286dd0d0a) (w 0x1074211845d0736 0x1a1c51b810107fe 0xb541d68a40800b 0x21343ac84c907d2))))) (q (q (q (q (w 0x45c31286ef010a 0x1a6415086950c86 0x1408986630d12 0x115c1da83be80f7) (w 0x1402080c23b01f6 0x13440f0816d1422 0x115430c84f109ee 0x4042d8842b0862)) (q (w 0x4fc065823b015a 0xebc0d3849f0472 0x1d6425f849f04fe 0x3ee07d823a8203) (w 0xef408982f31491 0x1324371853b0202 0xfa41d641018eb2 0x1bbc04288371306))) (q (q (w 0x199431389910d2a 0x132437182a1054e 0x65408b83f70eb2 0xc12080c1130202) (w 0x45c31f86ef0592 0x1a1415082a90cc2 0x40608981010dba 0xc2400a830d0791)) (q (w 0x108c20e80110016 0x19bc18b847482db 0x145c22589690272 0x8e409d816d0aae) (w 0x724111413984fe 0x281429386d282db 0x260c1c682b30ed6 0x21c0d7816d1482)))) (q (q (q (w 0x231408b862b0fd2 0x8d409c86090c92 0x4e6211841d0226 0x81c15389b10405) (w 0x4e6211841d0272 0x224169838b10d9 0x1a5408b863f010a 0x1a1433086170542)) (q (w 0x107421181390dba 0x28dc00281130202 0x2524181400580f6 0x1894280812509a2) (w 0x117422c83a10856 0x7f451e84f280f7 0x1a4c503807b0fa2 0xffc30089b70a4e))) (q (q (w 0x26443c08769097e 0x198c34b86890d32 0x58c421407b8a2e 0x1cd4090810f0113) (w 0x26dc2808527072e 0x1b6413786c31322 0x7f446541018cfe 0xb5c28084d109e6)) (q (w 0x127c22c842b0273 0x21c111883e82db 0x5b4462862b09ce 0xe6c3d881010742) (w 0x14ec22c845d0856 0x1a7c04487348203 0x26dc36185270896 0x1b6413789911432)))))) (q (q (q (q (q (w 0x2822044c1130cfe 0x132425f813907d2 0x260a09cc5170f02 0x6dc043883705ba) (w 0x45c273862b0446 0x4e43348649118a 0x4040898089093e 0x132426584bf00f6)) (q (w 0x157420e83ff0f02 0x22600285170a76 0x1d3444989350c7d 0x12fc26582c90dce) (w 0x16aa080c6850abe 0x641db847f02ca 0xcac196830b0e72 0x13cc26883990646))) (q (q (w 0x29c29e855b097e 0x43c08681fd0dde 0x49434282c911b2 0x11d2053c63f010e) (w 0x156c04e850703a2 0x21c05384cb043e 0x1c0c31f8317024a 0xe7c1d0842b13d6)) (q (w 0x117422c86170736 0x4041ff841d0846 0x1d343a289ef0a2e 0x18fa03dc6dd00f6) (w 0x1a1433081170cfa 0x1404486dd00f6 0x13240ac87f2800b 0x2140928a41004e)))) (q (q (q (w 0x189418b80278432 0x116c407868d0736 0xaa433186950866 0x1ee34482a7109a) (w 0x1e12044c3e90d19 0x45c312809d8432 0x1a54321807b0226 0x1ee33186970d12)) (q (w 0x19fc36188a30d29 0x29e219827f141e 0x10cc50788a31491 0x206c33d410184fe) (w 0x1a54099866f0f56 0x29e21980a70202 0xffc1cd80270c4d 0xc5c22c845b101e))) (q (q (w 0x1ab433286950d42 0xaa403d8433014e 0x5ec43a4027854e 0x1ae41cd8196814f) (w 0x20ac04280fb08ae 0x44c21981170c52 0xa8413f88a30c8e 0x35c45941018d2a)) (q (w 0x40409a8667021b 0x40613f8433141e 0x45c34a809d0c4d 0x1ec08081950cca) (w 0x140138113054e 0x1ee1d7877c804f 0xfa44ea4027804e 0x15b415986e70c76))))) (q (q (q (q (w 0x145c22c845b07fe 0x1401384330cfe 0xf0c11b88e8813b 0x127c4758101941e) (w 0x1b9c31741258866 0xacc28b83e90cde 0x116440783ff0ada 0x9c0028433013a)) (q (w 0x4062198100813b 0xe1c09780f913bd 0xebc2a38a0f0202 0x3e634b873b0866) (w 0x1b0c07c8a210d59 0x1e0a07cc67f06aa 0x2240928355075e 0x1d9a080c3af0a8e))) (q (q (w 0x4be08983af049a 0x4bc09b8a3b0cc9 0x1407c85170202 0x1992002c09d004e) (w 0x1403d4027921e 0x251450e8238800b 0x22204ec73d076e 0x28dc13f80051002)) (q (w 0x276395809c81f3 0x134428089791071 0x1d6425f84c909e6 0x27446d820d0cc2) (w 0x127c17582b30ffe 0x198204ec645041a 0x11544c484d10a02 0xacc08c809d0856)))) (q (q (q (w 0x9fc106849f05d6 0x6344eb801c813b 0x19540b1889d00ae 0x19040db8189053a) (w 0x27415582a30cc2 0x127c106811b0232 0xc9448b84f4803b 0x28d432a409d89a6)) (q (w 0x4f42f18613013a 0x23b43ff85470472 0xbac00e82bd0866 0x464321820d093e) (w 0x1413f8a3701f2 0x1407c81190c8a 0x99c40d8654813b 0x191c34d822701ae))) (q (q (w 0x2604219809d0c82 0x464321820d003a 0x1451b827f01f2 0x88c0f78972803b) (w 0x11741cd883f013b 0x190c08c844b010e 0x13241ff86010c4a 0x1e042ae89c10996)) (q (w 0xba428b86990a76 0x13cc4e3845881f3 0x1e042ae84bf07fe 0x145c23541018a76) (w 0x10b41cf8a46825f 0xffc22c845d0862 0xa4435985c5025e 0xb6c1d78547131a))))))) (q (q (q (q (q (q (w 0x834159810104d6 0xacc08086610a2e 0xbbc4008517041a 0x83c2ae4101841a) (w 0xe6c41b412f8a2e 0x12fc265809d0bb2 0x198404387810896 0x145c2118a250c42)) (q (w 0x46408d812f05d2 0x1407c81010226 0x1802043ca37003a 0x27942ae846712ba) (w 0x27bc50389dd0a76 0x145c0438497093e 0x106200eca37003a 0x116c1ce82b7076a))) (q (q (w 0xebc2a3845913d2 0x28ca043c43311d6 0x224043809d8232 0x28b40028a37003a) (w 0xbd40538694800b 0xbb4104873c803b 0xe7c51f408785e2 0x98411686fa814f)) (q (w 0x3e629782cf003a 0x3c2080c1ad0df5 0x25142da411b80c6 0x103c22b412f876e) (w 0x23ac3a24139873e 0x5b616d873a827b 0x626148820505e1 0xbf437782690585)))) (q (q (q (w 0x742b681cf0566 0x1bdc09481250d72 0x151c337862f0d42 0x7622d83a1075e) (w 0xa9c061811b11e9 0xfa4317801d0252 0x13bc09683c7018e 0x17ac2fa881b0ad2)) (q (w 0x4f436a85fb0bbe 0xe841ce807b0b1e 0x116c1ff8405146e 0x163c36a401d88b2) (w 0x1df40cbc433032b 0x1ea00ec01d075e 0x163c33041a7832a 0x22400e8a32835f))) (q (q (w 0x6ba00ec44f000a 0x23bc05386490866 0x151c00e89e90866 0x277200ec44f000a) (w 0x7600e81af87d2 0xa9c51d82290df5 0xb3c08085e88393 0x3ee07e80fa8203)) (q (w 0x11401f8457028a 0x4b42ff84ef0002 0x145c0e440018272 0x49407c86b8807f) (w 0xf1c063803f0d42 0xacc2e985f50002 0x15b42b485fd0bbe 0xebc2a383b5129a))))) (q (q (q (q (w 0x19bc09c858f027a 0x206c37b81170c5e 0x22451b819507d2 0x65c00e844f000a) (w 0x1ec519844f000a 0x101422c4001835e 0x21bc5224005885a 0xbbc14882830bc6)) (q (w 0x83440087dd073a 0x151c37e89e908b6 0xaba00ec6f9000a 0x26342fe86a10cd6) (w 0x10c438186fd014e 0x1a3437c801d0866 0x19341f48001000a 0x274000401d87d2))) (q (q (w 0x1e62000c1af003a 0x190408b86230442 0x4c004800f0d0a 0x8840cc401d8f1a) (w 0x19bc1d080770c46 0x3c09981350cfe 0x1f7201fc0130012 0x3e622d8459080a)) (q (w 0x178443788d509b5 0x2c411e823b0282 0x21ec07c85fd025e 0x3f64f488f111d6) (w 0x1c43e9869505f9 0x28e404341258442 0x1fc449e412d927a 0x19bc31786a100e2)))) (q (q (q (w 0x2024513413987d2 0x1aa40a0c5fd010e 0xe741d081390186 0x4b209cc39b146e) (w 0x18dc06185fd0f9a 0x28dc1ce83a10c4e 0x145c0028139023e 0x4b64f4845b0002)) (q (w 0x1ae431780d712e1 0x1df20a2c3e90273 0x2c411d41958232 0x5cc34a4197851a) (w 0x69a0d7c7a10342 0x151c350878d01fa 0xfc2278427146e 0xfa4000845b00f6))) (q (q (w 0x3e40cb812e80f7 0x1be403d8a37025a 0x3ec3b3407b87d2 0x1fc434a89aa81f3) (w 0x18bc38180710442 0xe6c01f83e90ebe 0x65421380f908ae 0xebc03d8113022e)) (q (w 0x7203dc001089e 0x1ec519401d8b1e 0x3c4424852480f7 0x6640a482c681f3) (w 0x2ec30181750f3a 0x4a411080f90182 0x1b2c4ea862f00e2 0x3e61f4866f0a2e)))))) (q (q (q (q (q (w 0x180c14689670f39 0x3f606080bb0f22 0xebc07e89d50271 0x1ec1f486b901f2) (w 0x422d845907fe 0x188a07cc3e90c9a 0x30405d8869024a 0x51416780d709be)) (q (w 0xebc3be82f30782 0x44c22781170f06 0x3e404e8a33075e 0x6ba03dc00100f6) (w 0x3e625280710442 0x4962a388ef1379 0x4b625984b50369 0x17f4097ca27010d))) (q (q (w 0x49609286d8828b 0x1e320cac58f1205 0x1d7a0d3c58f0e7e 0x1f7a01fc121007e) (w 0x1e3c0ca803f014e 0x10ac1d7877d0a8e 0x10cc092842d0862 0x1df201fc00100f6)) (q (w 0x41d7803f003a 0x178a00ec07b0866 0xd3415c82b50376 0xa3420782ed0472) (w 0x11740968a330c2a 0x7403d842d0862 0x17f43dd8086807f 0x196c1cf88090cae)))) (q (q (q (w 0x6ec37c866c810f 0xfa405682b9056a 0xa3411d82ed0472 0xfc0438615032e) (w 0x7403d842d0862 0x51201fc01d013a 0x24f432681dd014e 0x19bc37e86a10f22)) (q (w 0x502043c3af0df2 0xfa40434125814e 0x1ec21684310002 0x7404e803f003a) (w 0x7603d84330daa 0x4e201fc1a70ef9 0x193437e80fd1382 0xfc29d85170d72))) (q (q (w 0xfa41d78001003a 0x41d7803f013a 0x1ec21986d5003a 0xfe0028124803b) (w 0x203dc4ad125d 0x43da858f0f1a 0x284a043c01d092e 0x203c31740fd87d2)) (q (w 0x3f400083e901f2 0x125c0008a370f6a 0x10cc36a4125803a 0x21e1fb8087024a) (w 0x28ca07ec0fd0039 0x28dc1ce86f9007e 0x1ae4043845b07d2 0xfc326412587d2))))) (q (q (q (q (w 0xfa451b86b90df2 0xfe04381250862 0x18ba043c3e90d41 0x193408b866f01f2) (w 0x407e83e907ee 0xfe01f809d007e 0x3c3ce865910cd 0xe4447b83e90672)) (q (w 0x3f44fa89ad08ce 0x400e8497007e 0xfa41f286f50782 0x7615e82ea8003) (w 0x179201fc0a30b79 0xe44274409d8b5e 0x25ec3d385388147 0x1be207cc177094e))) (q (q (w 0x27c207ec71b07be 0x5740b04125841a 0x4e64308646825b 0x1b3a0a2c1f110ed) (w 0x97a0b0c6cd0002 0x127c38f419789f2 0x23fc1d7899a834f 0x10d426c856e835f)) (q (w 0x138419989a4836b 0x73e10289188393 0x7760d681b10449 0x2412101c2990e55) (w 0x215c35e4205822e 0x178c30984c6840f 0x83e2c588c08413 0x91a10cc0d71135)))) (q (q (q (w 0x8d413f82950f0e 0x88e2508472843f 0x5ec2f481f70c15 0x1f14327424d8356) (w 0x273c03684ae84bf 0x99e3fb8177033e 0x9a61d780010e0d 0x19e2135c9630c81)) (q (w 0xf5c302426f87ca 0xa0e00780130012 0xa461d783e90c09 0xa7600780090026) (w 0x133a151c3af0ce5 0xa7430142ab8636 0xa7600780090026 0xab60998137132d))) (q (q (w 0x2400982830c39 0x200430d4283801e 0x5c1ed86790232 0x4c00780090c1a) (w 0x1f3433242af84fe 0x18741578026856f 0xabe009800f0012 0x19e40cc81191005)) (q (w 0x4d409983db01de 0x24009860d0c3a 0x198c013827f001e 0x4c0078017055e) (w 0x4d6332851d0012 0xa7409a851d056d 0x2d408e41358cca 0x9ac141411d815e)))))))))) (q (w 0x4c306829d026a 0x180a09ac00f0012 0x24009826b87be 0x4c004861d001e) (w 0x1f141374283801e 0x3c0048013002e 0xbc0010d06 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(2,436899197472735261),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,959356338948464693),(13,468400752277233669),(14,571992890830880815),(15,468412297619251205),(19,134153036390452),(21,77077581330114941900103842),(25,1121523314164293729),(26,73753035303672658330419349),(27,119687567144360528807575596),(31,3099179117818564100100),(38,32038674249289998237212676),(43,468430991934283783),(48,31433842382079911310524422),(61,1139521218791415944),(67,14295662644),(68,14295564328),(70,122059683528839),(71,74357461319992925010387087),(72,88515048620080),(73,2398355985748178935849),(74,153383080083460),(78,1373656164356964396),(81,131407076188334),(83,508960089374457885),(84,100067639189659),(94,1098995419684708499),(100,47832917008403),(101,47832447131655),(113,616563963369094323335022846103),(117,436900847075696657),(122,9224358429639392583858),(124,5172631017428201203796847507783734),(125,51130847731741),(126,876630),(128,69822587372734632858665105),(132,135802303979668),(134,12953510054),(141,720658413684662407),(142,25995041347460474903633926),(146,4169401045560368373789),(149,77077322904563873509294228),(150,262460819782225059435908317188),(151,1000289707807993883234538881053),(152,2150187976193350061137708989063174),(154,1573027),(156,819723857362862133),(158,17046528094),(160,2292174755704676234238282629906461),(161,1315075283132653572),(162,1153027619224346784),(172,810742502202318980),(175,262474420308376188456381071364),(176,9335016377178527531072),(179,508963939410173999),(181,262460819745340580137078677510),(182,66527634661417),(192,106115624304816),(193,1035927981531660455),(194,508963938873499696),(195,1035927981732978822),(196,292758717542432797),(197,69825297244231),(202,1148557009174118593),(203,134702926586022),(210,122106193763037305243082784),(211,963836847757901865),(212,1806001728584532012),(215,981902380739707084),(217,1148518522441482390),(218,572019281593229374),(219,102266259734690),(228,9408884439714182652111),(231,562985690569449504),(235,633901773896676362166604251298),(238,102816216842384),(249,77078356151939224693342370),(252,12282404997),(253,1153027619626958993),(257,68723033874473),(258,563003286043729937),(259,117661972742198),(260,37480722275684918933962796),(263,9408979025203170173097),(267,837766848812695697),(268,127006345191605),(271,73751153519556521301123133),(273,9187577554025196322980),(280,9335160520960952983699),(281,837769598330101906),(287,238715522013962260),(289,103366241058964),(293,105561505751093),(294,1044962119425319062),(302,104465886920854),(303,954831846989529141),(306,1107989974220185750),(307,8560329682331811217570),(308,1139533859148005463),(309,118207298977924),(312,119859452272786),(313,307041168638461097597651427356),(314,614085967227608350223437562001),(315,139652339761278),(316,105015844151461),(318,4685909879624235933725),(321,1335382),(322,572025876515348512),(328,905303798443966551),(333,11327819770381442570396462113670363487287195615238),(335,106115422920873),(337,14228414551),(341,1135037412521058476),(342,14295670947),(355,869299743725289634),(356,106115691282594),(357,1148524020670759074),(358,792729753027379335),(364,105015642783906),(367,140754200354985),(371,628940642424331266672850813070),(377,1148557006153900192),(380,633901772974109457307273543840),(383,1148557006153883817),(388,119861063303365),(393,4132561606656395673604),(400,954875284611965060),(404,1148524020133937302),(407,72241841050086835198623894),(411,1035945575865450695),(412,963883583378350214),(413,1035941177416278150),(414,74357498236005667501957255),(415,118210252169382),(416,8523413686082799534249),(418,468396903785209861),(419,76171514132194375289446569),(422,1837526928123871308),(424,923326993851793540),(427,932334193106534532),(429,69825297080375),(430,986377388634980484),(431,7305658333200229924999),(432,896320791733649543),(434,563012083211108429),(446,76170886807767536089759877),(447,57181517520975),(451,69825297096763),(488,17047691390),(494,46732801286149),(497,7121258459652959666300),(509,1008928926910283980),(512,572010485097603104),(513,1148557008100139191),(515,508960089911697440),(522,1008875042450939989),(523,262472305979671137239970709532),(531,1008923427472842921),(532,118208238616712),(542,1148557008704381135),(544,69822218338743175975985174),(560,9482639868267211178126),(562,314470925601270414219375853572),(564,76473782561665268489617573),(568,129757942939812),(571,1157564200911634496),(577,9003056067342384013476),(578,140204444541135),(580,562985691710398512),(583,70126220757660545743331415),(585,9445881510650816422063),(586,8560329651540451713063),(597,140204713124072),(603,797212457570738214),(604,9335151500565008507053),(605,1139538264241766564),(609,508960090381090833),(610,33853944816841031409844268),(614,8744680027829260558468),(615,138554371571884),(618,34156250045217882449068076),(619,69823149498407),(622,277332120402588647808677019694),(629,139654017433774),(640,1153061708313116862),(641,124807321936022),(656,68723436593188),(674,1144052860663316666),(681,68725181480989),(684,17114259622),(689,69822679736361),(697,1148555905367113890),(698,9482775005948148465842),(703,77380661420849021262217422),(706,113260906021007),(707,139654017376430),(717,9408961001455388909737),(722,342311506039324676),(724,216055242866692),(725,218254266122244),(726,136905037242564),(727,1751958533056086060),(729,3318039),(731,9408978994412616171680),(732,135802303979684),(735,3318037),(737,4169459613796068098093),(739,3350807),(741,3350811),(742,5132024102214232193775095099228292),(744,3252517),(746,262474118076930293647676858374),(747,1008926177124515936),(749,19647332235247981458243590),(750,1783483730447679532),(752,14905446626656480772125),(755,9298203972522273767557),(756,1040435979809554582),(759,387322213545590788),(760,436900846605959197),(761,56629211357231),(763,3252551),(764,9076897063191639670932),(766,1824016129241759820),(769,109960961769604),(770,954843394345042004),(771,9298258019017209512132),(773,8781695141205171814550),(775,16711680064),(776,56628539998215),(782,963850593599782998),(783,819735405523927094),(790,1153060604975915181),(796,869298644079460514),(805,1035908187637710950),(812,1148522920622260386),(822,2150150837085366454556246765879300),(824,869298093988085922),(826,40878608940755437874414784485063458950),(830,1153027620096721041),(842,1139516821281816738),(845,1139514621721690274),(847,77380661294707545201705110),(851,16912310364),(853,77378373754332164943773841),(855,1116974629257904180),(859,138542827675701),(864,9408663734191759048854),(868,887309742778802308),(875,77380661164111952100982929),(879,8560329705973257527462),(880,8560329705973257527465),(882,12148088979),(884,563003285440045109),(885,3911092592480805240836),(886,1116972980930379896),(887,869296994543485073),(893,7121298999747663904913),(902,869296994543542434),(910,77078245444448234050519202),(921,103366375415977),(929,3837138962656239214599),(931,9408708777335999340706),(937,1035883995092918293),(938,1071984270166614182),(939,69826572509246),(941,77380661164108104280064160),(942,116558367064148),(943,9408978994411810865312),(944,2039892),(945,983124),(946,2039904),(948,9408979022452780179644),(949,9445881522749001547998),(950,1148524018187550862),(951,15033172052),(952,1843284),(953,786516),(954,4464621033075656753200),(955,786518),(956,1843286),(957,140754602934455),(959,74357498236005668642955430),(963,81919253839900),(964,127006747828393),(965,1035941177416278159),(968,109961162686516),(969,81921133150260),(970,32039854985043497118449708),(971,1107986125593690175),(972,140754602696880),(973,1148522370866495638),(974,104465886945415),(975,1139538264241840292),(977,140200551743650),(978,105007722922016),(980,73753182904654541010337960),(982,13489864790),(983,983126),(985,623995532835135331207757758596),(987,9408852891972372971662),(988,508942496182009897),(989,14905446628856040955950),(990,8560158541147924643976),(991,10134519894),(992,968374537145335958),(993,68725651185693),(994,68725986730013),(995,77682671352606235182931997),(996,88515048603696),(997,69823350890534),(999,954816452954169377),(1002,628941247698974383220416757902),(1003,1139538264241578148),(1004,819701865788129333),(1005,69825498669118),(1006,15053052129185513554001),(1008,9298226493817871474821),(1009,1747420847360221188),(1010,1143983581094977621),(1011,515044718053547153251739172996),(1013,67103426624814250410000526),(1014,11207630870),(1017,9445872506202152796324),(1018,1098984424098644141),(1020,9224471042172615352503),(1021,118210453495989),(1022,9408979015304142626978),(1024,508942496047636512),(1026,17181909223),(1027,954831846989602900),(1029,68727060570157),(1030,999887088273965119),(1032,1153058410315186357),(1033,9003056067339631960156),(1034,68725651382341),(1035,33853944816848729333661740),(1036,1098981675453816996),(1037,69826572509278),(1038,7416460411876467294344),(1039,68723839246356),(1040,92919471177863),(1041,136904701427878),(1042,1098977826827509908),(1043,16711598134),(1044,900799097895395409),(1046,1134975282328608853),(1047,616563963369094323334083297414),(1048,69826370871355),(1049,9408965512754617868478),(1050,117660629770304),(1053,954809304853487669),(1054,963817603619856437),(1056,572010485164728352),(1057,10133889062),(1058,68723033743380),(1059,16710811732),(1063,9224480056518695641235),(1064,79171347292193),(1065,1040424433662099591),(1066,631419243840446821342454792354),(1067,116560447070262),(1068,139652204838999),(1069,117661972824128),(1070,138552828133500),(1071,46733271146525),(1072,68725181423645),(1073,1108019663919866011),(1074,77380070868302693309612176),(1075,1144041311764406441),(1077,74356280534697629862477956),(1080,1044962119425335471),(1084,1148524020133937318),(1086,1035937876733272169),(1087,1035944471051493460),(1088,126458199326805),(1089,9076843046387410083975),(1090,636364051456599911014700556424),(1091,124807187701924),(1092,124806717800596),(1093,130303671771268),(1094,1148548762434330790),(1095,9003029029250066129060),(1096,1040432131183132807),(1098,103366240927877),(1099,1108016912255041711),(1100,1107986125795221654),(1103,9408965512751395758175),(1104,79169199677481),(1106,1148524020133961878),(1107,954842291477291049),(1108,109960826855465),(1109,109959552081973),(1110,76775866388575340004229286),(1111,140204712845505),(1112,68725181653069),(1113,106115154362518),(1114,109959551918141),(1115,109959283810345),(1116,17114259637),(1117,1130537662727880868),(1118,106115690905654),(1119,9187577554022310420630),(1120,1153058410180960425),(1121,468430990793433129),(1123,8523265057398753345686),(1124,9408979023552426025150),(1126,3210111786588733227012),(1127,16912310332),(1128,38085074315869460290191404),(1129,9408965508355497582782),(1131,9408979022453853921468),(1134,30239858483238),(1135,8389484636),(1136,563000535318634528),(1137,68725651284027),(1138,57181517045767),(1139,1135029716073300092),(1141,8523702366),(1142,69825297129531),(1144,69825498570784),(1145,8191336262859966857351),(1148,5172638446277990141194655717916862),(1149,68725651415117),(1150,571992889958408224),(1151,981902380337037398),(1152,12684599388),(1155,68725986828317),(1156,14942434715138039472204),(1157,122609976541310),(1158,77078245480477032680317118),(1160,1130537659036631188),(1161,1108007568552812567),(1162,9445687834975312445456),(1165,69823350890518),(1166,609136625549358428175966994566),(1167,122602056712224),(1168,136349576364152),(1169,1148540513009492114),(1170,8191336257911895941255),(1171,1468220762757849127),(1172,68726725025845),(1173,436900846606229533),(1174,66800826099900788803485832),(1175,1139538261221646472),(1176,131404995559591),(1177,604184865207686417045010022532),(1178,4169450606599229276177),(1179,102266125434927),(1180,1076457629264707728),(1181,103366241132692),(1183,40878588658345834222744363837555269801),(1184,9187550532977523703905),(1185,1121523314097315975),(1186,51682885427207),(1187,824253300681654311),(1189,136905171460193),(1191,633902378470266619079974944941),(1192,815249950523097250),(1193,137455665471666),(1194,56628540153878),(1195,68725181521949),(1196,9187518950046777983038),(1199,77077839584549018143350918),(1200,35737684910100),(1201,46733606690845),(1202,99517144924307),(1203,105007723020320),(1205,140204712665261),(1206,631424986976103888759909777558),(1207,140750441922748),(1208,92918800089233),(1210,572010484829003831),(1211,12684795957),(1214,99515802632276),(1215,16913473660),(1216,571992890830938160),(1218,138554371571901),(1219,1139538264241610925),(1221,68723839246372),(1223,436884902144081949),(1224,1148557006153965730),(1225,1148524020133838998),(1226,633902378470293669816944828578),(1227,117110136520868),(1228,100617461989524),(1229,981901280825409620),(1230,1148554809747972277),(1231,139654017433777),(1232,103366643851433),(1233,1040435979809603750),(1235,12818833502),(1236,314468809833471633321831620652),(1238,127006882062505),(1239,68725986992188),(1241,68725651185709),(1244,1076464776828543126),(1245,572019281996030039),(1247,1139538264241643693),(1248,626473226744648405331644784657),(1249,121502545199184),(1250,508960090515283985),(1252,905311496099233927),(1253,69826371133527),(1254,74357498236005667501695111),(1256,1107989974488637606),(1257,614085967227608355171910992020),(1258,109957673000977),(1259,47832447107091),(1260,68725986787357),(1261,8818336396986193051784),(1264,8560158547195238596744),(1265,1252047979570192402),(1267,314468810017979606455237853228),(1270,77380661434355422500454590),(1273,9445881522748867059900),(1274,130857387352233),(1275,69825498636350),(1276,119860593524936),(1277,963883583378350217),(1278,77380661434359820144066734),(1279,127005875339414),(1280,262462935623810849065494691844),(1281,109957673099349),(1282,56629010030633),(1285,4685981960860659482665),(1286,109956867465237),(1289,126457259958377),(1290,436895898468065297),(1291,2150175606465544499997794957099037),(1293,77078356151939224357576866),(1295,8191286718314249896081),(1297,9335174031760170688681),(1300,17614035657403322253988199937570127876),(1301,756683909819277361),(1302,786519),(1303,1823986988089516038),(1304,32038784961280736659415046),(1305,1744924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611284,get4 s2611284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c00b83eb0d01 0x9a00bc2830546 0x19e4204851d1202 0x19944cb867307b6) (w 0x187434181370266 0x19944cb8673075e 0x2409b8133002e 0x9a004c00f0026)) (q (w 0x4e33282a70a32 0x2609a80170012 0x15aa00bc09d0425 0x249c23d4027857e) (w 0xdbc050409d88fa 0x152a09bc32106ee 0x7d427542138982 0x272137c4910916))) (q (q (w 0x9e4183409d8bee 0xa4447f42838602 0xd741a8835704d6 0xd5c1ae89f90012) (w 0x223a148c00906a2 0x48c046429d838e 0x5d40cc4123887e 0x229402988788547)) (q (w 0x2fc30e4053844e 0x36c30e42af8172 0x18c30e42b781a2 0x1b430e42d580d6) (w 0x155412342db80ca 0x122216ec5190a12 0x273448e42f5841a 0x7140df82f08607)))) (q (q (q (w 0xc3623386de8617 0x4b207ac54301e9 0x167418043178512 0x144423382228637) (w 0xc9615389848447 0x13ac01989fb0f79 0x148c2bb826f0b3e 0x21942c04033872a)) (q (w 0x27604e85dc8657 0xf3c12685870c15 0x15bc22982ee865b 0x11bc3f0847286a3) (w 0x14c41e94355829e 0x4b412b435d81ca 0xf7c352436f8766 0x18421ccc6a1075e))) (q (q (w 0x14a44ca439f91ca 0x96c1e943a38b1e 0x7560ea8080877b 0x14c411780e104c5) (w 0x1e5414982c281c3 0x15b42b481e7070e 0x1daa149c5fd0bda 0x14ec2c181d703ee)) (q (w 0xb0e0fb84ea83af 0xc821c3c12113a5 0x1812018c03106ee 0xa605280290092) (w 0x12606d80d10c09 0x29619c838f1219 0xdde36682950c9d 0xcf629783350679))))) (q (q (q (q (w 0xe3e2a2835909d5 0x89c1dfc0db1121 0xf0c0fc82908787 0x14bc06885f88787) (w 0xf0a1e2c3c30a3a 0x11d21e1c3c50172 0xebc34843c58062 0x11b21fbc68f0793)) (q (w 0x2184328440f8612 0x1c1435287230833 0x1bc44558700883b 0x103e28d840e8847) (w 0x10b638883af0e41 0xc2420784cd0445 0x1372184c4a108ce 0x784276838907f2))) (q (q (w 0x233c175856d0ad6 0x153c494836d0a8e 0x8b413c41e1851e 0x77c1b3879484f3) (w 0x238c17882ed0aa2 0x166417c41df91c2 0x1132093c127054e 0x46a17cc34f06a6)) (q (w 0x8ac148411b81aa 0x90c28e8157048e 0x103e2878a228713 0x2f215bc0df056d) (w 0x48441040bd8a3e 0x83e287820e887f 0x1a7a104c4b30411 0x35c08044518012)))) (q (q (q (w 0x3e629180f88203 0x77a149c8eb0525 0x260436741df91be 0x2072235c7250d7a) (w 0x4e4362446d80ee 0x122632c89d08273 0x24ca245c00b0521 0x119c28e8789029a)) (q (w 0x15340e18238895f 0xfe42a741c38532 0x12c646e818c87f3 0x12f6251831908e5) (w 0x14b423384a30efd 0x131e05f82428983 0x13361d780010e11 0x84a0c5c3850315))) (q (q (w 0xe042b4421386d2 0x79c24043858706 0xdec05041e383c6 0x120619c826e86f7) (w 0x27ea052c0a510a9 0x27841c88341065a 0x8b43aa86e10e1a 0xd060bb859b0a16)) (q (w 0x7dc19c80550fa9 0x23e2c38391011e 0x24741a780070f65 0x247226cc46704de) (w 0x48404744db8672 0xfa438044d989b2 0x137e17c810e89bb 0x139e11c8a310479)))))) (q (q (q (q (q (w 0x89c05f80b910d5 0x13b61ef870089d3 0x137438983af0e46 0x13ce08f811a89df) (w 0x1f0227bc4fb1221 0x20b43894507844e 0xaa6154894e8a2f 0x278a28dc1eb0449)) (q (w 0xecc1a689a90b8e 0x227c27a434d8762 0x220c48e451f88ae 0x2a4286452593f6) (w 0x3e41e789ac8153 0x99a07cc565049e 0x129401584a50292 0x6dc2b987f88057))) (q (q (w 0xf4c243858884cf 0x121e29d85a2879f 0x115a0efc1df08b9 0x11fa206c40d11f6) (w 0x16ba29cc2571226 0xe64351453d8572 0x150e1d989e28733 0x222a043c0870731)) (q (w 0x6fc00b439983b2 0x1e2a00bc4f109ea 0x2e430e41bf8726 0x414041807d04ea) (w 0xbdc164809f0142 0x26a203ec67703f6 0x15b42b482970706 0xeec1d883630476)))) (q (q (q (w 0x41620584570166 0x1a44375849f003d 0x1c7c0fe8221073a 0xd8c01d8083013e) (w 0x2e405f83bb0c3a 0x1cc1cd871b0156 0xe4e44286388707 0xe0c13a87bf112a)) (q (w 0x1c5c1dc853300e6 0xfd433b81fb0736 0x1b3c08981170c66 0x14cc495845908ae) (w 0x1c5c328840b0772 0x1bec11480f48707 0x204017847081eb 0xbec1928085012e))) (q (q (w 0x7ec0908639054a 0x5443df402f8cee 0x252042c27507c6 0xd342a1803b0622) (w 0x2fc1dd861d0766 0x6d404280ab0172 0x1c942ce81b90a8e 0xacc16b82c905a6)) (q (w 0x1c6c35e802f01ea 0x14cc039867703f6 0x4841f487050e2e 0x2fc44a40858e3e) (w 0xea41a4802e812b 0x19dc0fd83930686 0xbe04a812100e6 0x256087842b0705))))) (q (q (q (q (w 0xd0c1a48085035d 0x1f404b807f074a 0x25416782f70592 0x194430e840b0106) (w 0xbc3df82750172 0x1eb429983ef0e2e 0x48403983e90e0a 0x232017c67703f6)) (q (w 0x25c1b983ad0716 0x1f60418063013e 0x12c2017c02f0de5 0x18e4043407f82ba) (w 0x23614f8086810b 0x205204ac2a7010d 0x18e449d415d86d2 0x160a0dac2d30592))) (q (q (w 0xda14fc5270a7e 0x16fc05b80c90572 0x840a185d30ba2 0x2de4a288cc806f) (w 0x5dc4d1802b10cd 0xa9e1e180868057 0x26a2067c0cf0521 0x70e0e1856d081a)) (q (w 0x153a164c3af0e1d 0xfa438742d38512 0xeec01283128623 0x1c7a189c23d0a96) (w 0x10fc0674343875e 0x33e121814b070e 0xc4637e83430621 0x1bf21a1c38108b9)))) (q (q (q (w 0xc46188834987be 0x1c121b4c8610cb5 0xebc32743878832 0xebc384438b8ca2) (w 0xf8e3fd80868727 0x201a0a8c151098d 0x133438c440d8812 0x9a61348716887f)) (q (w 0x11ba258c59309d5 0x119c28882230556 0x12ba155c1590942 0x12842338789068e) (w 0x5fc1b08942868f 0x38e07188be86c3 0x14fc24283090029 0x1444291884f071e))) (q (q (w 0xaac0d681ab08ce 0x133c3d442ab8786 0xeb61c683ac8613 0x21c4bf86e90ec1) (w 0x3e419644af8786 0x14440bb89ad01c6 0xcb2071c4a108ce 0x5542e640f99262)) (q (w 0x27fc12687d709d6 0xfcc25580e301ae 0x128423389410786 0x183c1f58827095e) (w 0x179c155835681c7 0x12c42c3834f1286 0x165c00484a108ce 0xce2155c8050b26))))))) (q (q (q (q (q (q (w 0x13940fb882306c2 0xf541f382ab02f6 0x12841a0802a83ef 0xe3c286402b8012) (w 0x12c41a78309035a 0x164c1e18523112e 0x165c23389410056 0xaae28884a1100a)) (q (w 0x5641a780070901 0x16b4111860703a6 0x128423385110a46 0x96c12c87ea865b) (w 0xd641ca83970922 0xc240d584b10b0e 0xf0c2888523063a 0x165c25084671282))) (q (q (w 0x8bc01588050b26 0x9342754259845a 0x9643d986c9069e 0x241e183f3065a) (w 0x250401581f70b26 0x1284402859708ce 0xef20fbc2ab0a22 0x3e4248826f072a)) (q (w 0x164c01582ab03ee 0x148c4a080e3100a 0xae41384a108ce 0x1c5a071c8610ca5) (w 0xac3b240f9875e 0x7de2c988c08057 0x19420d2c9090349 0xb44154424d875e)))) (q (q (q (w 0x7de28881f684b3 0x129c2338355068d 0xfc42cf425b8a6a 0x20142b2854705d2) (w 0x42c08f85848553 0x15c43ae80a90222 0xd5424280330af2 0x8d412784671296)) (q (w 0x151c1f983e10a6a 0xf4416f85910e0e 0x148c1f5802b0552 0x2a4088410b894e) (w 0x15e42b8875d00a2 0xd54411882f0066 0xac12784671296 0xf8429a85910e0e))) (q (q (w 0x129c29183eb07e6 0xb7c2a382350216 0x96a019c2a907a2 0x129c29188110a8e) (w 0xce1f58033010e 0x10cc01582bb12b1 0xfc41e88707108e 0xcc1f58713041e)) (q (w 0x148c12d88108067 0x21a054c4a7081e 0x1c4c32780a90f8a 0x1b341f88707081e) (w 0x24fa019c3eb0066 0x4841a7826f011e 0x119c1aa83f30f66 0x103c29183f10a22))))) (q (q (q (q (w 0x7dc25380330772 0xebc1f887168153 0x1ba4019410b8066 0x151c1dc825a8223) (w 0x44404388110066 0x1b2c25385230216 0xb6a054c3f30152 0x42e1d7892f0dca)) (q (w 0x44605987c70475 0x8f408ec0410239 0x7de15d891b0f96 0x42c04381110715) (w 0xebc28788c1094e 0xcc1dc80a910ba 0x95408e82528067 0xce1f080328153))) (q (q (w 0x208a085c0f90e0d 0x1c1a088c8f3124a 0x9ac0d7411d875e 0x107c0058011002a) (w 0xa6418b400b8842 0x83e2cb8804835f 0x96e30783eb0e26 0x96c1dc820f10b9)) (q (w 0x1362107c60f07c2 0x119c250894b133a 0xac12785230a26 0xcc1f98547089e) (w 0x96e3b283eb07c2 0xfac1f085470839 0x1d1c355425b84b6 0x272c1e8426b8dae)))) (q (q (q (w 0x252c40284d10b26 0x83c307876504b6 0x96e0d888f2841f 0x2be05780b5035d) (w 0x1eca0d7c3f30ce9 0x119c288854707d6 0x25442ba42a98942 0x564402859f09c6)) (q (w 0xba409a844f0066 0x252c2338511041e 0x15ec08841358eca 0x8cc4a985450afa) (w 0x93c09a81ad02a6 0x343b2894b0056 0x120c111400d86a6 0x148c33a82a9001a))) (q (q (w 0x151c019802b049e 0x252c25084670a22 0x6ba006c3f30eca 0x12844a5800d000e) (w 0xac127852308ce 0x361f087650066 0x12841f584ab10b9 0xcba088c3e1001a)) (q (w 0x28ac17740918122 0xba41978113023e 0x83c08883d10576 0xac12784670606) (w 0xcc25083910a46 0x1f9c0e887d6826b 0x26e0fe88a10136 0x247402580070122)))))) (q (q (q (q (q (w 0x119c25088230606 0xe3409a874b0d2e 0x93c29183970722 0xaec006803305d2) (w 0x83c08883d10056 0x12e3b2894b069e 0x13ac161825b04dd 0x93c291844d09b6)) (q (w 0xac0888033089e 0x252c25084670096 0x12e1f983e10eca 0x26c1778113011d) (w 0xfdc13783ad00a2 0x149400383eb10ba 0x93c29183f309b6 0xaec0068033089e))) (q (q (w 0x83c015811107a2 0x119c025835306b2 0xf843b2894b0942 0x1b3c14a8650801b) (w 0x2640e580808057 0x442454033813e 0x111c3b54011802a 0x275431d401589c2)) (q (w 0x14615a853c8097 0x23e1e483df0d19 0x22604780890d1d 0xa4a047c44b143d) (w 0x115a048c56d1352 0x21a04dc385086a 0x13ec45d41118456 0x1d04000870a826b)))) (q (q (q (w 0x6b6185892882b3 0x21a0a3c147010d 0x92404341af848a 0x74613280868397) (w 0x21a107c247010d 0x30c0434223854a 0x8ae12180868187 0x312119c51d010d)) (q (w 0x2e404340c5846a 0x2fe05f80868173 0x21a121c519010d 0x89c043414b8296) (w 0x91611a82b0844f 0x21a114c229010d 0x54c043414d829a 0x55e0ab808682a7))) (q (q (w 0x21a120c241010d 0x17e404342479032 0x96e2db80868493 0x21a132c8b9010d) (w 0x2094043426f8c5a 0xa9634d80868527 0x21a154c899010d 0x222404342ab910e)) (q (w 0xb0e4b280868563 0x21a16fc915010d 0x25f404341fb83f6 0xc264cc80868607) (w 0x21a185c9a1010d 0x109c04343178dca 0xcb62dc8086863b 0x21a0fcc1f9010d))))) (q (q (q (q (w 0x6cc043412b8256 0xcbe40e80868367 0x21a1a0c733010d 0x42404343478eb6) (w 0xbfe17f80868213 0x21a1a9c9bf010d 0x87c043407b80f6 0x86610c8086843f)) (q (w 0x21a156c2ad010d 0xb740434325864a 0x2f605e808685bb 0x21a029c053010d) (w 0x8d420e4127824e 0xd561c48086846b 0x21a1abc507010d 0x131c043435989ee))) (q (q (w 0xe26274808686c3 0x21a067c0cf010d 0xabc04343838706 0xbe0178086855f) (w 0x21a07ac0f5010d 0x54404341b5836a 0xe36236808682a3 0x21a135c26b010d)) (q (w 0x3438440878fea 0x119c25e438f8e22 0xe5e046870c872b 0x2bc0c743ad85fa) (w 0x12dc07840af847a 0x21841c543c3860a 0xf463bc87168793 0x149c2c484870a01)))) (q (q (q (w 0xf9e440838e87ab 0xfc62a082290a19 0xf1a1fbc229036d 0xe32207c257092a) (w 0x64232441d8ce6 0x44430280c7128a 0x113c10784f304ea 0xca20fc705076e)) (q (w 0x3d417c899b074a 0x56c12982b3021e 0x1d74198808306be 0x1cc20f80bf0606) (w 0x113c09085650ce6 0x206c38480950486 0xffc16e856081eb 0x24d422b8787097e))) (q (q (w 0x18c445383a1138a 0x165c388849f01ea 0x1a3c04a82430e1e 0x146a07ac3df083a) (w 0x19f4183830104de 0x19cc04a841d01ea 0x103407540f58242 0x342ce82df0c9e)) (q (w 0x1594389856910fe 0x10cc3b980f5089e 0x3ae33981270e0e 0x3ae07583df0e09) (w 0x72a07ac3df0de9 0xc4a093c4f90a0a 0x9be20483bb02ba 0xecc12b839f0bdd)))))))) (q (q (q (q (q (q (q (w 0x9662c7825885bb 0xd3217cc0d907a5 0x1bca189c3bb06d6 0xf9438b439f87d2) (w 0x14602887e2874b 0x194220ec1f9056d 0x255435e441f92c6 0x72a210c691044e)) (q (w 0x25c31944278276 0x1c7a223c1fd0416 0x45c261444b8986 0x11961cf8704889b) (w 0x8ec328846d8166 0x120633b827f010a 0x79e0f281e704a5 0xc2c37983e90469))) (q (q (w 0xb5c24082fd0e1a 0xc2e39286770ebe 0x9fc1f489af0e09 0xc741fa44818e2e) (w 0xbf42ca8481048a 0x6ac0d88215060a 0x1c8c3d785330616 0x1c9416b86770ebe)) (q (w 0x6a42f582c48363 0x91620c84648353 0x2ac12b80c70785 0x1ff438c823b02c6) (w 0x1c8c2c7830104fe 0x19dc38f849f048a 0x6c4348872505ae 0x49c19542c58f5e)))) (q (q (q (w 0x128c446430b86b2 0x6340b186f30e32 0x7f40f7830b0276 0xb5c182826b028a) (w 0x1ebc348871f093e 0x1c5a0a2c677010a 0x1c8c0a2859513b2 0x51613f80950ca2)) (q (w 0x2ac0d88725058a 0x83c114885483df 0xd54119846700aa 0x56c0b180f10e32) (w 0x71c0c9818d00b6 0xbf411581fd0276 0xb5c05581ef04d7 0x19dc162871f093e))) (q (q (w 0x1ebc0d886910e4a 0x127c16b826a83df 0x1ebc34886770e3e 0x26bc3914145828a) (w 0x1baa135c27f012a 0x1c8c0c2801f0426 0xc0417e858f03fa 0x1c5c20583bb04d6)) (q (w 0xec38287790706 0x51415780c30ca2 0x127c16b871b03de 0x1ebc39282c50e3e) (w 0x1c7a00fc1b10d22 0x4441074145841a 0x1ec0158722830b 0x1dda03dc31705b6))))) (q (q (q (q (w 0x10ac1c141b19382 0x47c04183ef021e 0x1c7c24f81b10c66 0xe7c38282330a76) (w 0xabc05f87bf0f5e 0xae174802b0e46 0x4ec0ad849d0319 0x864123825d0e32)) (q (w 0xac39282bb0d7a 0x9fc3d782330566 0x1dda015c0bf0f7e 0x194401582ef0232) (w 0x1944205844a8057 0x18cc07887770226 0x1efc30e84f300ce 0x8ac10781570222))) (q (q (w 0xe7c38282330056 0x55c3df402b84fe 0x1bcc0a2802a8363 0x1a4403d86f28057) (w 0x1c7a015c2e90056 0x1edc235407b8422 0x18cc38b879d0106 0x44c08a81190566)) (q (w 0x51617482f105d6 0x4d4173832d0afd 0xeac1d381d50732 0x1f409b846308be) (w 0x12b408f809f012e 0xa8c0d18633009e 0x7f403d82cd0332 0x19443df8853028a)))) (q (q (q (w 0xba41cf80bf055e 0xc5c16d814d0056 0x56c4218970809f 0x7f403d81990c66) (w 0xc2435e831705b6 0x66203dc14d009e 0x194209ac2170fda 0x7561788145822a)) (q (w 0x19dc06381350c66 0x1af418b82db0056 0x13c0e582290612 0x4d603d814d0466) (w 0x1ec09a87c901e1 0xc5c16d802b009e 0x1ee00387be809f 0x1c9405281b906dd))) (q (q (w 0x1c6c15982b50576 0x1c6411486910cee 0x95412b815b0842 0x642108719072a) (w 0xd6406387050c3a 0xabc0e582b1024e 0xe7c02786bd00f6 0xabc0e581110466)) (q (w 0x10740d8823300f6 0x63c088842680f7 0x296078805b05aa 0x1a4401588010e3d) (w 0x117c04f4127809e 0x60c0f881e9021e 0x4d6041833700b2 0xe64040815308e9)))))) (q (q (q (q (q (w 0x25c04f813706e6 0xacc3db40818466 0x2040fe82eb08d6 0xfbc091813508ce) (w 0x18c32881190e2e 0xba41cf80070106 0x44c03d804f0056 0x3c403986f2800f)) (q (w 0xaba040c07b0226 0x49c1278081000e 0x1c0a28632800f 0x82c0ea4007824e) (w 0xa4c4a380a48103 0x8cc33b8063055e 0x12740408633044e 0x1c35e82a70e32))) (q (q (w 0xac027869100f6 0xe9c01940978f5e 0x20343dc4033869e 0x11d2052c45f0e3e) (w 0x634159813b0a06 0x7f4018839905d6 0x56c052809f0132 0xfbc019833700b2)) (q (w 0xc63d78719093a 0xbc40818079088d 0xc438b81190816 0x3c405582af0106) (w 0x1c140fc8233012e 0x1af415380810c66 0x13c348807b000e 0x47c328839f0056)))) (q (q (q (w 0x13c34880810c66 0xbc36740078056 0x45c2254007800e 0x1c1438b86510816) (w 0x1c319839f0ef2 0x11d40ec8038800f 0x101450b402b82aa 0xc61dc8762805f)) (q (w 0x5aa019c0c90bb5 0xa0411d4039808a 0x13e0dd8238808b 0x16603180dd01e1) (w 0x1ee04a8515041d 0x952040c15706c1 0x2a04bc2530082 0xebc3bc400b8836))) (q (q (w 0xfbc04fc6f10133 0x52c11540a587ca 0x48e08f807c8193 0x49e16084d704a5) (w 0xd9441882bd13cd 0x202c26987571036 0x4de4fa8088826b 0x7820a2c3410111)) (q (w 0x103428b41558576 0x12344af849082af 0x1c5437486dc82d7 0x18c41d786328307) (w 0x63e0a68088831b 0x8ea0d8c5330f5d 0x6e6328846d04fe 0x1af421f812d08f9))))) (q (q (q (q (w 0x1404201829f09a2 0x1da41bc83fb084a 0xa1c28a899111ae 0x8f411d83b3027e) (w 0x19dc38d8651047e 0xe7c38281b90b1e 0x6e638f849f014a 0x1c140dc80b30ca1)) (q (w 0x47c50f41b9873e 0x68e0d1808883ab 0x4440ecc233041d 0x142c10741e18172) (w 0x24041aa41e989fa 0x18c03582910172 0x22432684111152 0x1ae3bb800707be))) (q (q (w 0x103407789010455 0x1ac0c9813b07ae 0x22402d8777000e 0x2e408881ca80b7) (w 0x16c24f831080d7 0x88c0a8405b8112 0x5461ef800681df 0xdfc0e280911215)) (q (w 0x153c45883b10a96 0x151c353842b08ae 0x1c43e86f70de2 0x1ddc061840d02a2) (w 0x242c1c2834c8123 0x152c2598367038a 0x64e2a7842b08ae 0x1ae406e817f06ad)))) (q (q (q (w 0x64c05c80bf0c06 0x54400380910f22 0x2463bb80c3081a 0x3c298838907a5) (w 0xf8c30f400f81ba 0x1ae20bfc0b9017e 0x3e003817f001e 0x1bda04dc09b0699)) (q (w 0xf4c19183351186 0xa4406e87030a52 0xdac25980070136 0x152c2a781c50776) (w 0x2ac00788b70eee 0x30c20680b9017e 0xbdc087400f8eee 0x1e4204dc08300fa))) (q (q (w 0x5440448091001e 0x12e414804a801f 0x16c00781210851 0x2854317400f800e) (w 0x16e3bb804b0c9a 0x26a048c01303f5 0x44403d409b8252 0xdc41fd407b8172)) (q (w 0x364041809b125a 0x16403183b9089e 0x1ec04a80810522 0x13bc02d80910252) (w 0x1660038777001e 0x9ec4318469035d 0x1bbc08383cb0452 0x1f4041809b05ee))))))) (q (q (q (q (q (q (w 0x20414880dd0486 0x4c094807b012a 0x1ddc227809100b2 0x16c003800f09de) (w 0x4e21589c2801f 0x1c00783d70de1 0x1622007c00707be 0xf3404282fb13b6)) (q (w 0x1b406482cb06b2 0x37414880ef0296 0x241a3852901a6 0x1b4161829080b3) (w 0x16602c80f100ca 0xb3202dc0090759 0x16c042824105f6 0x2fc05c829105ae))) (q (q (w 0x166004834700b2 0xcba025c04b08b9 0x44c025405b8012 0x18c03b805a80c7) (w 0x13bc20680590252 0x1ddc227831d05fe 0x1bc202cc007001e 0x12e4338405b9406)) (q (w 0x2340a6870d035e 0xffc00480950486 0x18e227831d02ae 0x132c15583c503b5) (w 0x90c0048671028e 0xc741ef8397012a 0xe5a03dc009089e 0x4a4025407d8012)))) (q (q (q (w 0x1f448083070226 0x14cc227859d00c6 0x241c6807b09de 0x1ddc003800f00b2) (w 0x12e1ef86fe801f 0x612007c00f000e 0x276432e40598172 0x18e13f809509de)) (q (w 0x3a03dc0df0551 0xebc007c00707c2 0x9d405e86ec80fb 0xd52046c9210236) (w 0x4841d786af0236 0x1972031c063001e 0x1d3c2198749138a 0x1cb4031863d001e))) (q (q (w 0x24606a89c880c7 0x3c1e0831d019d 0x167400083f48137 0xf0409081b50602) (w 0x2f61158133001e 0x48405e80910521 0x18e031808103c2 0x1643b68923021d)) (q (w 0x7741198355008e 0xf04490808d01e2 0xb5c17e809b001e 0x166040812100c6) (w 0x23627d8509041d 0x4ac141859300b1 0x764114822b0266 0x20414840598242))))) (q (q (q (q (w 0x44407b876d01aa 0x7b404681091066 0x4ac04d81c7044a 0x8ac09986fb0a66) (w 0x60402c81d90452 0x71c49c408d85ae 0x26c16b81810df6 0x14cc11581330256)) (q (w 0x23402c81d90452 0x354045846080b3 0x54c0da8291036e 0xa0c08881330102) (w 0x48411581d90452 0x6d426f87b28117 0xa4406a80f1008e 0xfcc1f585370102))) (q (q (w 0xa0c04580630b2e 0x76427f82290222 0x7a400783c10242 0x11e02c822b0266) (w 0xe2c378827f0aa5 0x11c04a84ef07ca 0x16600783c107de 0x28ca031c2ad0ce5)) (q (w 0x13bc13f877313b2 0x20603e8047012a 0x254277827f13b1 0x1f44ec864e8117) (w 0x11c04a84ef04fe 0x28cc0458046811b 0xfa437f4047811a 0x11c040811c8117)))) (q (q (q (w 0x1e42023c00f00b2 0x11c00783af07de 0x1860fe806080b3 0x43c1fe827105fa) (w 0x18c404189d70eda 0x58c09082d7089a 0x1c1c35d875d0822 0x3c061807d0f0e)) (q (w 0x14c01d849b00b2 0x11c05f80b90522 0x13bc076825a80a7 0x224023800900a6) (w 0xebc4dd870680a7 0x11c061805310b2 0xe341888059001e 0x1e4402340538012))) (q (q (w 0x14e00783af00a6 0xefa02cc0650111 0x1840c04065844e 0x5f416b89d7010a) (w 0xb7c1af859d02b6 0x1e1c24f844d0c62 0x19435d803b00c6 0x1c24181833100ce)) (q (w 0x14c1c78547001e 0x1f40618707081a 0x22201dc04701d2 0x1f4031803b071a) (w 0x3ac12d87148077 0x18c1f7803b09de 0x14c38480650d76 0x11c061807d0606)))))) (q (q (q (q (q (w 0x1f43c8804701da 0x11c03e8793008e 0xec00683928077 0x3c02380c300a6) (w 0x14cc1d787ae801f 0x11e0cf80888077 0xfa029c3670411 0xfe12a80970042)) (q (w 0xf6c030c3af000d 0xf941f786f100c7 0x3c403986f480cb 0x35c32981150c6a) (w 0x1dda033c0650226 0x30c085807d8782 0x1932032c06500ce 0x1e1c126806787be))) (q (q (w 0x1cc32640818232 0x44c078811910a2 0x19606b80650102 0x20635e8001040d) (w 0xf9a041c3af02b1 0x14141de408d887e 0x5629380148123 0xe8a043c233010d)) (q (w 0x12cc26240958a76 0x2f600688f88137 0x205a061c28f043d 0x341ea40c98966) (w 0x33e293816a801b 0x28a2069c527079d 0x86c04440d5827e 0x3ae10e808881bb)))) (q (q (q (w 0x222076c2150111 0x129404440ef8442 0x41e256808881ef 0x222084c4a90111) (w 0x1d4044407180e2 0x1de03b808880eb 0x222036c06d0111 0x5bc044406980d2)) (q (w 0x4560b880888217 0x22208dc1730111 0x5dc044411d82f2 0x4ce0a480888257) (w 0x2220a3c14f0111 0x5d4044406f80de 0x52e0cd80888293 0x2220a6c1990111))) (q (q (w 0x674044414f8342 0x14bc09584908113 0xe041fc81de82a3 0x384148415988ba) (w 0x524148416b80da 0xca428480d282df 0xf6c05e40d39326 0x2f42848260817b)) (q (w 0x3205ec52f05c6 0x972006c2e509c6 0x50a0b8c10b03d6 0x16bc06685cf0006) (w 0x1eec140828b0b66 0x9540b4823b047a 0xbe2001c2530152 0x336224810f037e))))) (q (q (q (q (w 0x43e0a3831906f9 0x17a20a1c12b10f1 0x544163833900aa 0x31c4d3825c82d3) (w 0x1bc20b9c12b0882 0x51c0a541758002 0x524073825c8297 0x36c0a4899282ef)) (q (w 0x5ae095816a81b7 0x5e60d18187008d 0x9741318279029d 0x97408581b682fb) (w 0x5fe3608659045a 0xc220c0c3af0edd 0x1c40784185831e 0x24c04b8032830f))) (q (q (w 0x8bc19440338572 0x94011823c8327 0x8ec14480d48047 0xa2411d4025847a) (w 0x64e06881928333 0xc320cdc52b0911 0x11a0cec12b01ee 0x110c2eb417d82fa)) (q (w 0x5428a809513e6 0x5613486790ffa 0xc9a0cfc8af04d1 0x16942fa847f0696) (w 0xeec1d985a902be 0xa5c143823d027e 0x57e24e80b30476 0x1454265813308dd)))) (q (q (q (w 0x16403682908343 0x7340e981a280db 0x34405c8248836b 0x6cc05f816e81a3) (w 0x34629580d10492 0x39e0a480e706ad 0x1c5a0b7c4490ef5 0x258c32641b38302)) (q (w 0xe2f98002837f 0x71636581bf0de1 0x2e407581230521 0x25b407887a3017e) (w 0x1c448580d9023e 0x14ec12189c10c5e 0x14a437e80090aca 0x2e650983af0de6))) (q (q (w 0x2fe22c88b502b1 0x2fc075c1190c99 0x1bc405c84ef0812 0x2e637a86cb038a) (w 0x34205fc15908b1 0x346119818501d2 0x2fa091c24b0e81 0x2fe3e7840d06ee)) (q (w 0x2e44b183db0715 0x5641ed885a82b3 0x18c05c41598172 0x75a031c6f102b2) (w 0x36406640b98016 0x18c294812105ae 0x336457870080c7 0x1c4c32781570f85))))))))) (q (q (q (q (q (q (q (q (w 0x18c29983f482af 0x5661d786f080c7 0x1ad2031c09f00c5 0xf7c031409f8fb2) (w 0x5be2d1816e838b 0x7140e3c3af083d 0x7361f780628397 0x72e0e281cb10b5)) (q (w 0x4cc0a3804902fd 0xa3417881fd0346 0x1dc004864f0232 0x25820e9c063020e) (w 0x193c08c812f145e 0x74c35d85f300ae 0x1c1c384870b0e1e 0x2fe05f86cc80af))) (q (q (w 0x4be0d684531365 0x71436680570e09 0x2da02bc1cd0396 0x262c0108037025e) (w 0x12643874037903e 0x15e0e5870900ae 0x4be02b81c500c1 0xebc21f84990e3d)) (q (w 0x1c4c1a983f6835b 0x9fc14a82ab035e 0x5e40fe811505e2 0x8cc06881a3008e) (w 0x1dc3398107031e 0x1c1c08c805700c6 0x11e09786cd0c9e 0x11a002c1190009)))) (q (q (q (w 0x7d40a74047839a 0x26444fe858101da 0x15e004858f0a76 0x1944319840b0899) (w 0x81c068c01f0252 0x15941d781c50366 0x1cda08ac0470622 0x4be3a98655108a)) (q (w 0x24da08ac0990229 0x56c01c81330336 0x12fc23e847b08e2 0xec40ae854b09aa) (w 0xeec1448299061e 0xe6204824f135e 0x4ce32988610e5d 0x217408780ab0071))) (q (q (w 0x64c06d80570522 0x454295800900ee 0x1c6c023831101f2 0x41c0e283af0e32) (w 0x3740bf403980c6 0x51c08781a301d2 0x1dc0c980db0c96 0x125c24c81ad0012)) (q (w 0x18c02383110072 0xe604c81c5022a 0x15e07780750345 0xe60238039001d) (w 0x8e4076813b0345 0x1dc4b7827f0d2a 0x240ab89910b1e 0x1c1c0318107008e))))) (q (q (q (q (w 0x11c00781cd0072 0x11e22280108073 0x5f2031c1bf0d95 0xcf409580df02d6) (w 0x5f203ac0f708ce 0xc34067888300aa 0x4ac293846701ee 0x33e4b1838a80ab)) (q (w 0x8c414881470729 0x42428a81a1036e 0x130408d811d08ce 0x3a61ef806281bb) (w 0x3a60748835038e 0x286c4f984430849 0x243fe8515012a 0x33407440958b1e))) (q (q (w 0x3342a38422819b 0x96413340cd87be 0x50c24981970a16 0x3e62c782d10256) (w 0x3e435e856501a1 0xebc42e87170e3e 0x33407480390012 0x3a61d7823481a3)) (q (w 0x26406683c901a1 0x34629380dc819b 0xd41ba89850455 0x63c119846f08e6) (w 0x204a06ec46701ee 0x3e6233818f0466 0x110c1f8800d036d 0x6840e4879f0022)))) (q (q (q (w 0x149c0048467031e 0xe406680f70486 0x1bc148400d89de 0xd0c0a0401180d2) (w 0x1a6203840b1256 0xe4037c0f701f1 0x3e60068409019a 0x33401c841500dd)) (q (w 0x182006c0f9001a 0x36006806f819a 0xd41ba83250455 0x63c119846f08e6) (w 0x4201ac46701ee 0x133c04381b50222 0x8cc237847306ea 0x460848467031e))) (q (q (w 0x36066800f0019 0x1634121843d0171 0x372043c43b0a4e 0x334006808707b2) (w 0x3603780090072 0xe400480d10de1 0x1c1c05f800d0e26 0x4ac2ac406f801a)) (q (w 0x10c422d40878072 0x140538141073a 0x1635d864f0232 0x1c14387870b010e) (w 0x34366870700de 0x45c48f88c880df 0x3bc31882d70742 0x149c2c7864f0f32)))))) (q (q (q (q (q (w 0x3438787070072 0x1c1c0ab806f80de 0x1f1401b4087801a 0x343b88086806f) (w 0x1c1c17480be810f 0x29e006806f0e26 0x1b3400880350d99 0x3401c806f014e)) (q (w 0x2c0f9400d810e 0xe40048243087a 0xe2005c00d010e 0xfbc005808701ba) (w 0x26e438e400b801a 0x242006c1ab05c2 0x9743cd88d30146 0xd61ef81be8023))) (q (q (w 0x107a006c00d0021 0x1b2a008c3af006a 0x44457806f87be 0x2460dc86ce810f) (w 0x2c00883af010e 0x1b3c0b786b48147 0xebc05180110a66 0xca4284800c814f)) (q (w 0x159445e813901be 0x28c00485651216 0x2172006c3df014e 0xebc051800d0832) (w 0x15944858538801b 0xf7c24f81630a52 0x28c097800d0016 0x8f409f82dc814f)))) (q (q (q (w 0x78c46840b982c6 0x2d42f789af0086 0x281410183af0172 0x1c6c24f83b312aa) (w 0x34053885d0e32 0x440058565075e 0xda43a5400d8146 0x1b42006c0a3001a)) (q (w 0x340088133033e 0x25404f400d8132 0x18a008c139001a 0x11241ef80110806) (w 0x18e17480bc8087 0x1b6c04ac2d101a5 0x10c47380df00c6 0x10e008800d0aca))) (q (q (w 0x14cc0b780df0129 0x4402184490a8e 0x21c2764011801a 0x18e14489ae8087) (w 0x6a42f782010e85 0x18c096825304ae 0x80c20488df0766 0x127c1e085650086)) (q (w 0x2c00883dd006a 0x159423b80148023 0xb4c2ee40158da2 0x4ca021c3b30b56) (w 0xd40068011002a 0x3a2006c3db0692 0x1e6a006c00d0146 0x89c03280df0f4a))))) (q (q (q (q (w 0x441ef86b88023 0x46006800b041a 0x19c08c83b100d1 0x3d4008800b02da) (w 0x46006800f00de 0x4200ac00f00dd 0x182008c34907b6 0x2002006c011001a)) (q (w 0x3438787070f9e 0x46006883b0016 0xd600683df0de1 0xba432783770249) (w 0x19e03f84e680c3 0x44366812105e5 0x1be00686bb0e26 0x2c38380610e1d))) (q (q (w 0x8ea030c06f001a 0x17402f8411119a 0x24d40c8851f0a92 0x127c31888a70742) (w 0x1c1400587070e1e 0x14244c9815b006a 0xb8c29580d70652 0x25dc37d405d801a)) (q (w 0xca4116805d04ea 0x1bc03086cd0242 0x2429982e301ae 0x17600686bb006a) (w 0xb5c4f680130329 0x24d427a84bf09a2 0x127c31888a70742 0x3400587070e1e)))) (q (q (q (w 0x1bbc1bd40138b1e 0x132418a82a10fe6 0x14542c783a913e6 0x23c023845080bf) (w 0x25541ca8708808f 0x17c02380c70eba 0x19c09d851512d6 0xb5c37880730c9e)) (q (w 0x1b342c780130252 0x1c2c00487130022 0x174065870f093e 0xd400687050016) (w 0x1f14006864e8017 0x2e00687070016 0x1c14385800504ca 0x2c00786cd0e0e))) (q (q (w 0x1dc4006870f006a 0xfbc3784005801a 0xbd403282ee8017 0x4606f81d0801b) (w 0x153c2a684130135 0xd61eb80048027 0x1932023c33b06b9 0xa4202ec6cb120e)) (q (w 0x258c330405f8182 0x1c52030c6dd0e2a 0xb3c19f406f8fca 0x9b407940738256) (w 0x28403c80ff0206 0x1c408f85cb01de 0x18bc1cd87dd0d96 0x113422e83b3034a))))))) (q (q (q (q (q (q (w 0x193402d8a0d0be2 0x1c0c37e84070802 0x1e601a86f10df2 0x3c203fc2cf02ed) (w 0x4c411d408781be 0x15bc054800303ce 0x7dc3e582bb0082 0x16a2001c8ed1236)) (q (w 0x2a42e083bb0046 0x8e1d9809713c6 0xcfc17e810b0d29 0x1b7431f88bd01de) (w 0x218408c81170ea2 0x44c01a86610d8e 0x75402340418012 0x1cc167807f0c5e))) (q (q (w 0x1934365811701b2 0x1e4075842b0d72 0x206c03a8654808f 0x1ce298840b0cb6) (w 0x3142b6822f0f2d 0x1c404380a1005a 0x18bc077853101be 0xe6c32686cb022e)) (q (w 0x11c35c807308ae 0x1e407580410226 0xc2298022805b 0x46403086570576) (w 0x1e401a83c105d2 0x3bc17e4003805a 0x8c31f827f0566 0x1bc030811710be)))) (q (q (q (w 0x44c01a83c10cc2 0x45c00b86fc8083 0xafc2b386f90c9a 0x16c22a80230582) (w 0x1e401680030082 0x41432640038782 0x10401a8003027a 0xe3788079005a)) (q (w 0x1c04187813b0975 0x2cc43083bb047a 0x284c32684670816 0xe3788003092e) (w 0x57c269816508f9 0x193402d86fd0dee 0xc1e080fd0e06 0x9fc0804017806a))) (q (q (w 0x113411d86cb0c5e 0x283435c86fd12c6 0x2400b864d00b6 0x24c04b8a00802f) (w 0x1bf2016c5630576 0x2424189836309e2 0xeec01184350ace 0x8fc42f81050bc2)) (q (w 0x193402d8a0d0ac6 0xf0400b86f90e06 0x8f200bc003006a 0x982020c23b04e6) (w 0x2416c81b7045a 0xa444cf814a808f 0xcf4070848d0666 0x14c4233812b02a2))))) (q (q (q (q (w 0x59c04e405b81ee 0x1be004808480c3 0xa92039c0090d29 0x2446340798012) (w 0x216004816880ff 0x132004c00902fd 0x8f40938297050e 0x9f2026c0b310be)) (q (w 0xf840254087851a 0x6ac27280848097 0x14bc09588ad091a 0xc02042c46701ee) (w 0x48416b80ed00e6 0x10b2047c58f0f32 0x17a025c04b0116 0xebc3b1405f8176))) (q (q (w 0x1752025c04b0362 0x6f42e1408b812e 0x16e02d80848127 0x1942042c43f0e6d) (w 0x1c8a04ac65f0002 0x1ca204bc751006a 0x1b3a04cc4b51396 0x1cc204dc6dd006a)) (q (w 0x198204ec717006a 0x1b1204fc651006a 0x58436d40818102 0x8ec0e0823c8143) (w 0xa2c02789808147 0xafc01f8520809f 0x2960528706814f 0x22e15d808b0f95)))) (q (q (q (w 0x5e02580170de1 0x1c6a05ac1590de5 0x1413b40838106 0x2ee0ba86f28173) (w 0xd637980350e05 0x13205ec0050e29 0x1e7c23983210032 0x1454059823d0276)) (q (w 0x1c1c071872f0ca6 0x119c03a86bf07ae 0x1c9c07b852d07be 0x1de40d9809d0e52) (w 0x21c40a740198096 0x674456839113f6 0x3dc297812b026e 0x602026c05508ce))) (q (q (w 0xebc005801907ca 0x1bca005c0190302 0x191a00cc3e907ae 0x11e40058081120e) (w 0x641e0804d0096 0xdc380401987d2 0x641dc82e90246 0x12c00084790016)) (q (w 0x136483809e806f 0xde02580370069 0x21c1eb80950095 0x55400c84790016) (w 0xfa401b801908f2 0x23c1eb87248033 0xde02580190136 0x25c23c87c50015)))))) (q (q (q (q (q (w 0x12c04f804b006e 0x1c407781a2806f 0xdc000870080ab 0x8405b40378096) (w 0x1932038c23b0472 0x11e400580758f8a 0x192201bc3e9006e 0x2c00086db0f8a)) (q (w 0x9fc18d40878096 0x15b403881210566 0x159422785330f8a 0x139a038c04b0866) (w 0x1544fb813b0582 0x2c21988eb128a 0x1c426e405588f2 0xdc00c83b9010e))) (q (q (w 0x12c00084790016 0x10cc0b986b4810f 0x21c23c800b006e 0x16c32340198032) (w 0x6404380370aca 0xfa423c800b0f8a 0x640b986c48033 0x2c0008433010e)) (q (w 0x1bcc025803708f2 0x2d400cc3e907ae 0x12c0028182806f 0x16c0aa885a80b7) (w 0x7f40f2835080b7 0x4ec02280890116 0x1c140fb80a90046 0x13c3e589f702b6)))) (q (q (q (w 0x20c42d82770576 0xdc03b810900b6 0x6400284790016 0xf7c00140458096) (w 0x11e40058045009f 0x12a022c04b0032 0x1c202dc0190172 0x11423c800b075e)) (q (w 0x642a382350a8e 0x27140c6408780b6 0x3c4055804100aa 0x103c16080c70242) (w 0xc44174843313ee 0x2c03b810900b6 0x6401b804508f2 0x10602580870106))) (q (q (w 0x113409d80570319 0xc44059840b047a 0x11423c800b0212 0x640208705006e) (w 0x2c02780190716 0x106025801908f2 0x4ac29780d702f9 0xdc03b8109040e)) (q (w 0x6402780190082 0x2e02584790016 0x1c0200cc3e50365 0x64025800100ea) (w 0x106025804d006f 0x1c6c1dc8051007d 0x20f411d82390042 0x1444c7403f806e))))) (q (q (q (q (w 0x8ec11c8021007e 0x8601b871b107a 0x6ec17881190129 0x104010828b0472) (w 0xdc36783a50096 0x84090801e8043 0x6200fc3e9006e 0x4380802180ba)) (q (w 0x1ae201bc3e90096 0xc7c015401f803e 0xca4004850309fe 0x17c036829101ae) (w 0x1c0c06d819305a2 0x261f48037003e 0xfa400480350095 0x1b2c4ba86b88013))) (q (q (w 0x3ec20b401f8012 0x12cc1b68439086e 0x15342a7856d05da 0x1b2c1dc82bb051e) (w 0x1c04004801f0d72 0x1ae200fc04b0002 0x241dc801900e2 0x1c0400f804b0002)) (q (w 0x7e1f4804b0002 0x18ba010c3e90041 0x524102805f030e 0x35c08681210c9a) (w 0x206c188402b8866 0x6cc1f4802a806f 0x7c004802107ca 0x1bcc025800109ba)))) (q (q (q (w 0xe442c400987d2 0x7e025800b0012 0xae004800b0725 0xac00f8433006d) (w 0x241c3401f945a 0x33c382402b803e 0xe2a01bc009003e 0x10d4030403f8012)) (q (w 0xfc05981050146 0x1c9438f84d3004e 0x1c6438d87050072 0x2400f83d10016) (w 0x1c1400581ad0096 0x2400f802b10ba 0xe840c640278096 0xbf40fe80ef09ea))) (q (q (w 0x42c38f807309a6 0x1c9408682cf0242 0x216c1e887190072 0xac013808110ba) (w 0x2400f80370016 0x126418840098096 0x12c00f87190012 0x2e1ef80098016)) (q (w 0x2400583d70005 0x1f400440038096 0x7fc00e40038006 0xf7c00b40098006) (w 0x22dc1e0877707ae 0x2e025800307be 0x5e00580a10095 0xad405680b10cd9)))))))) (q (q (q (q (q (q (w 0x25840c480670066 0x25435b8119131e 0x5c04187230196 0xc00580810772) (w 0xee41f480bb0096 0x6200bc04b0016 0xa6a00bc0170016 0x35411c823d09ce)) (q (w 0x244392401d876e 0x10cc1ad801c803f 0x12c00580830196 0xe7c00ec0030ac6) (w 0x9e174800b0772 0x9c26e8001003d 0x12c00580810006 0x2c00c801705d2))) (q (q (w 0x7e0538198802f 0x70a013c00b073d 0x9441da83c70316 0x177401285ab068a) (w 0x10cc04c801f076e 0x80c2b187c513ee 0x7e00180cb089e 0x2c00c87c51465)) (q (w 0x2c38f4017802e 0xebc4ba801c8033 0x81c00282770032 0x12c00580170366) (w 0x2bc11b826e8033 0x4b40218257007a 0xf742b1854f0766 0x1c14392840900c6)))) (q (q (q (w 0x6410180050e36 0x2c00b82070366 0x1c52012c04b0006 0x6401283af003e) (w 0x5c10380050366 0xb243bc804b0016 0x2c1c54019802e 0x159c2784025802e)) (q (w 0x8c189834d06c6 0x102c21a82970776 0x81c082885f0166 0x1c1438d81b30032) (w 0x12c00b80050e4a 0x8f2011c0250016 0x354106802d0036 0x7c1ad83b7003a))) (q (q (w 0x1c5438585630866 0xc0d98023075e 0x2c00b8207000a 0x1de400cc0190096) (w 0x1bc41f780188037 0x5e00b801b075e 0x6600580270e09 0x21200dc00b049a)) (q (w 0x11d403f84bf1416 0x140c38f81fd053a 0xb3c06b812105fa 0x145413f830f0276) (w 0x216c11d83bb047a 0x6c4b180b30816 0x1c8c05c80170366 0xc00580190772))))) (q (q (q (q (w 0x2c12287790096 0x6400084dc8033 0x6cc51987c50096 0x116200dc3e50016) (w 0x240c488f1005e 0x23b4385828d0232 0xc00581b30866 0xebc00d80050e2a)) (q (w 0x2c1c5804b0032 0x6c38740098036 0x6200ec019075e 0x26004844f145a) (w 0xb3c023898705f9 0x5ec03980d70242 0x119c29784a3091e 0x216c00e881b011a))) (q (q (w 0x1438a80a50866 0x6c38980170012 0x2c0258019075e 0x2c00d80b48013) (w 0xebc12f40098012 0x1dcc004801b0032 0x22da004c019075e 0xc025800907d2)) (q (w 0x2c0d38008802f 0x127c164804b0006 0x12c00b80030012 0x13bc00080068007) (w 0x6018800307ae 0x82003c003000d 0xc00083d7001e 0x261b380c88003)))) (q (q (q (w 0x1bf4326811900d1 0x3f435c82bb0fb6 0x1bfc01a80010de2 0x52005c00707be) (w 0x2e00580070006 0x2c42b897510b1 0x1c42002c001000a 0x2c0008005075e)) (q (w 0xf04007885a800b 0x2c00ac0030002 0x10bc0044005800a 0x26478845908ba) (w 0x12005c0010e1d 0x16002803b0ec2 0x89a00bc0030465 0xc0a940198006))) (q (q (w 0x7600182468037 0x1e200fc00300dd 0xc15440218006 0x9600181f88047) (w 0xf8a013c003054d 0xc0c7402b8006 0x3e001800e805b 0x1ea017c00300c9)) (q (w 0xc03540318006 0xd600181448067 0x39a01bc0030309 0xc00840398006) (w 0x464ab865c8007 0x1dda01dc00501e9 0x6ca01ec3c1000a 0x1b32002c03b000a)))))) (q (q (q (q (w 0x1a007c001001e 0x143b8803b875e 0xfb43884005807a 0x1c4201ec0010de2) (w 0xcc148403f817a 0x140168017004a 0xe600280390067 0x106005803b8076)) (q (w 0x12402c81710299 0xb400080250066 0xd401080050216 0x210401f4033800a) (w 0x10343b087070e0a 0x1401c802f0e0e 0x10e00080330e26 0x1c4401f84990269))) (q (q (w 0x1c2401c87050e16 0xcc3898005004e 0xf2019c0010082 0xec02180330a66) (w 0x53401488b28067 0x1b3400f80ed0216 0xdc01a802d0002 0x7e01d8033000a)) (q (w 0x8400e801b008d 0x5c01282b70062 0x9600285310782 0x14a014c0010e26) (w 0x20c43ba8a0b0126 0x834017880111fa 0x134c00f80050936 0xc0618966805b)))) (q (q (q (w 0x14c40178019002e 0x13ba00cc0050052 0xacc0014025804a 0x1024004854a8053) (w 0x73c00982950ca6 0xbc00c88fd050a 0x32004c01f000a 0x14c4004820d0052)) (q (w 0x261ed801f000a 0xacc1768295013d 0x24298802f0006 0xe01280050782) (w 0xc01280110031 0x2a001c00707c2 0xb2004c003075e 0x7c004849b026a))) (q (q (w 0x1c2c3848711007e 0xc00280270002 0xebc3b08003075e 0xe00780018006) (w 0x1b6a004c0010029 0x192413f80210aa6 0x8c023801b003a 0x1c298802b01ca)) (w 0x1400b80030012 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h41 h44 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2611284 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1189,Z2330,Z3666⟩,⟨(R (R Z298 u69 69) u78 78),Z1501,(R (R Z2619 u59 59) u179 179),Z4012⟩,⟨(R Z695 u142 142),(R Z1655 u92 92),(R u121 Z2935 121),(R Z4112 u36 36)⟩,⟨Z983,(R u37 Z1960 37),Z3259,Z983⟩⟩,⟨⟨(R u1 Z43 1),Z1225,Z2369,(R Z3896 u78 78)⟩,⟨Z405,Z1530,(R u114 Z2675 114),(R Z4038 u36 36)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1760,(R u121 Z3026 121),Z4130⟩,⟨(R Z1040 u92 92),Z2031,(R Z3315 u120 120),(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1331,(R u79 Z2418 79),(R Z3942 u78 78)⟩,⟨(R u76 Z500 76),Z1571,Z2767,Z4060⟩,⟨Z900,(R u108 Z1853 108),(R u121 Z3144 121),Z4158⟩,⟨(R u21 Z1081 21),Z2170,Z3424,(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1390 u92 92),(R u108 Z2467 108),(R Z3960 u78 78)⟩,⟨Z554,Z1597,Z2849,Z4082⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3209,Z944⟩,⟨(R u21 Z1133 21),(R u108 (R u76 Z2259 76) 108),Z3524,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1197,Z2341,Z3742⟩,⟨Z336,Z1507,Z2640,Z4019⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z4117⟩,⟨Z990,(R u37 Z1972 37),Z3263,Z990⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R Z2380 u78 78),Z3902⟩,⟨(R u65 Z449 65),Z1541,Z2683,Z4044⟩,⟨(R u76 Z820 76),(R (R Z1788 u33 33) u36 36),(R u121 Z3037 121),Z4135⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2050,Z3319,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u92 92),(R u79 Z2427 79),(R Z3946 u78 78)⟩,⟨Z528,(R u79 Z1582 79),(R u114 Z2796 114),Z4066⟩,⟨(R u114 Z922 114),(R u108 Z1861 108),Z3178,(R Z4162 u120 120)⟩,⟨(R u85 Z1104 85),(R u108 Z2201 108),Z3446,(R u85 Z1104 85)⟩⟩,⟨⟨Z177,Z1447,(R u114 Z2574 114),Z3988⟩,⟨(R u108 (R u76 Z595 76) 108),Z1606,(R Z2855 u120 120),Z4094⟩,⟨Z956,(R u37 Z1910 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z956⟩,⟨(R u85 Z1156 85),(R u108 (R u76 Z2264 76) 108),Z3602,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1202,Z2345,Z3816⟩,⟨(R Z349 u69 69),Z1514,Z2644,Z4024⟩,⟨(R u79 Z776 79),Z1730,(R u121 (R u114 Z2974 114) 121),Z4121⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1996 101),Z3296,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1280 121),Z2387,Z3907⟩,⟨Z476,(R Z1551 u78 78),Z2700,Z4048⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R u121 Z3041 121),Z4140⟩,⟨(R u85 Z1066 85),(R u57 (R u41 Z2070 41) 57),Z3325,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1358,Z2437,(R Z3951 u78 78)⟩,⟨(R u76 Z541 76),Z1586,Z2806,Z4070⟩,⟨Z926,(R u101 Z1890 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4167⟩,⟨(R u85 Z1108 85),Z2214,Z3491,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1481 85),(R u114 Z2590 114),Z3995⟩,⟨(R (R u76 Z612 76) u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),(R Z4103 u36 36)⟩,⟨Z968,(R u101 Z1933 101),Z3239,Z968⟩,⟨(R u85 Z1166 85),(R u108 (R u76 Z2268 76) 108),Z3632,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2354,Z3824⟩,⟨Z401,Z1518,Z2652,Z4033⟩,⟨Z793,(R u114 Z1754 114),(R u121 Z2979 121),Z4126⟩,⟨(R Z1036 u92 92),Z2009,Z3306,(R Z1036 u92 92)⟩⟩,⟨⟨Z87,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2399,Z3913⟩,⟨(R u76 Z488 76),Z1558,(R u101 (R u85 Z2742 85) 101),(R Z4053 u36 36)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R Z3100 u92 92),Z4153⟩,⟨Z1076,Z2117,Z3351,Z1076⟩⟩,⟨⟨Z139,Z1378,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3956 u78 78)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1591 79),Z2814,(R Z4075 u120 120)⟩,⟨Z930,(R u101 Z1895 101),Z3205,Z930⟩,⟨(R u85 Z1112 85),(R u108 Z2254 108),Z3517,(R u85 Z1112 85)⟩⟩,⟨⟨Z247,(R u85 Z1490 85),Z2594,Z4000⟩,⟨Z683,Z1646,(R u121 Z2930 121),(R Z4108 u36 36)⟩,⟨Z972,(R u101 Z1939 101),Z3246,Z972⟩,⟨(R u85 Z1171 85),(R u37 Z2278 37),Z3651,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1191,Z2332,Z3668⟩,⟨(R u79 Z331 79),Z1503,Z2630,Z4014⟩,⟨(R Z697 u142 142),Z1656,(R u121 Z2936 121),(R Z4113 u36 36)⟩,⟨Z984,(R u37 Z1961 37),Z3260,Z984⟩⟩,⟨⟨(R u1 Z44 1),(R Z1230 u120 120),Z2372,Z3899⟩,⟨(R u1 Z408 1),Z1533,(R u114 Z2676 114),Z4039⟩,⟨(R u79 (R u76 Z810 76) 79),Z1765,(R u121 Z3027 121),Z4131⟩,⟨(R Z1041 u92 92),(R Z2033 u36 36),(R Z3316 u120 120),(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1335 u92 92),Z2420,(R Z3943 u78 78)⟩,⟨(R u76 Z501 76),(R Z1574 u15 15),Z2768,(R Z4061 u120 120)⟩,⟨(R Z906 u50 50),(R u108 Z1855 108),(R u121 Z3150 121),Z4159⟩,⟨(R u21 Z1083 21),(R u41 Z2183 41),Z3427,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1391 u92 92),(R u108 Z2478 108),Z3982⟩,⟨(R u79 Z555 79),(R u79 Z1598 79),Z2850,Z4084⟩,⟨Z945,(R u37 Z1906 37),Z3210,Z945⟩,⟨(R u21 Z1140 21),(R u108 Z2260 108),Z3525,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1199,Z2342,Z3746⟩,⟨(R u79 Z343 79),Z1511,Z2641,Z4021⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z4118⟩,⟨Z992,(R u101 Z1986 101),Z3291,Z992⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),Z2382,Z3903⟩,⟨Z459,Z1544,(R u114 Z2688 114),Z4045⟩,⟨(R u76 Z822 76),Z1797,(R u121 Z3038 121),Z4136⟩,⟨(R u85 Z1060 85),Z2052,Z3321,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1339,(R u79 Z2428 79),(R Z3948 u78 78)⟩,⟨Z532,Z1583,(R u114 Z2797 114),(R Z4067 u36 36)⟩,⟨Z923,(R u37 Z1873 37),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4163 u120 120)⟩,⟨(R u85 Z1105 85),(R u108 Z2202 108),Z3449,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1449 21),(R u114 Z2586 114),Z3992⟩,⟨(R u108 (R u76 Z598 76) 108),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2856 u120 120),(R Z4096 u120 120)⟩,⟨Z957,(R u37 Z1911 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z957⟩,⟨(R u85 Z1157 85),(R u108 (R u76 Z2265 76) 108),Z3610,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1203,Z2346,Z3817⟩,⟨Z353,Z1515,Z2645,Z4027⟩,⟨Z777,(R (R (R Z1735 u33 33) u36 36) u50 50),(R u121 Z2976 121),Z4122⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1997 101),Z3297,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1282,Z2388,Z3908⟩,⟨Z478,Z1553,(R u37 (R u21 Z2710 21) 37),Z4049⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z3052,Z4149⟩,⟨(R u85 Z1068 85),(R u57 (R u41 Z2074 41) 57),Z3326,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2439,(R Z3952 u78 78)⟩,⟨(R u76 Z542 76),(R u79 Z1587 79),Z2811,Z4072⟩,⟨(R u114 Z927 114),(R u101 Z1891 101),Z3186,(R u114 Z927 114)⟩,⟨(R u85 Z1109 85),(R Z2222 u105 105),Z3495,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u85 Z1484 85),(R u114 Z2591 114),Z3996⟩,⟨(R (R Z644 u5 5) u15 15),Z1634,(R (R Z2881 u64 64) u184 184),(R Z4104 u36 36)⟩,⟨Z969,(R u101 Z1935 101),Z3241,Z969⟩,⟨(R u85 Z1167 85),(R u108 (R u76 Z2269 76) 108),Z3639,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1219,Z2358,Z3854⟩,⟨Z402,Z1519,Z2654,Z4034⟩,⟨Z797,(R u114 Z1755 114),(R u121 (R u114 Z2980 114) 121),Z4127⟩,⟨(R Z1037 u92 92),Z2011,Z3309,(R Z1037 u92 92)⟩⟩,⟨⟨Z88,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2414,(R Z3914 u120 120)⟩,⟨(R u76 Z489 76),Z1560,(R u101 (R u85 Z2745 85) 101),Z4054⟩,⟨Z883,Z1814,(R u121 Z3132 121),(R Z4154 u120 120)⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3372,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1381,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3957 u78 78) u120 120)⟩,⟨(R u76 Z546 76),Z1592,Z2815,Z4077⟩,⟨Z936,(R u101 Z1896 101),Z3206,Z936⟩,⟨Z1128,(R u108 (R u76 Z2256 76) 108),Z3519,Z1128⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1493 85),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4004⟩,⟨Z684,Z1647,(R u121 Z2931 121),(R Z4109 u36 36)⟩,⟨Z980,(R u101 Z1940 101),Z3251,Z980⟩,⟨Z1180,(R u101 Z2304 101),Z3661,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1193,Z2333,Z3670⟩,⟨(R u79 Z334 79),Z1504,Z2636,Z4016⟩,⟨(R u79 Z767 79),(R Z1657 u92 92),(R u121 Z2938 121),Z4114⟩,⟨Z985,(R u37 Z1969 37),Z3261,Z985⟩⟩,⟨⟨(R u1 Z45 1),(R Z1231 u120 120),(R Z2377 u78 78),Z3900⟩,⟨(R u65 Z434 65),Z1537,(R u114 Z2677 114),Z4040⟩,⟨(R u79 Z811 79),Z1785,(R u121 Z3029 121),Z4132⟩,⟨(R u21 Z1044 21),Z2044,Z3317,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1336 u92 92),(R u79 Z2424 79),(R Z3944 u78 78)⟩,⟨(R Z510 u78 78),(R Z1577 u15 15),(R Z2776 u50 50),Z4063⟩,⟨(R Z908 u50 50),(R u108 Z1858 108),Z3155,Z4160⟩,⟨(R u21 Z1085 21),Z2188,Z3428,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1392 u92 92),Z2485,Z3984⟩,⟨(R u79 Z557 79),(R u79 Z1599 79),Z2851,Z4086⟩,⟨Z946,(R u37 Z1907 37),Z3211,Z946⟩,⟨(R u21 Z1142 21),(R u108 (R u76 Z2262 76) 108),Z3545,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1200,Z2343,Z3756⟩,⟨(R u79 Z344 79),Z1512,Z2642,(R Z4022 u36 36)⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1704 65) 101),(R u121 (R Z2945 u105 105) 121),Z4119⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1987 101),Z3293,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1274 121),Z2383,Z3905⟩,⟨Z465,(R Z1547 u78 78),(R u114 Z2689 114),(R Z4046 u120 120)⟩,⟨Z823,Z1798,(R u121 Z3039 121),Z4138⟩,⟨(R u85 Z1062 85),(R Z2058 u120 120),Z3322,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u92 92),Z2429,(R (R Z3949 u36 36) u78 78)⟩,⟨(R (R Z534 u12 12) u15 15),Z1584,(R u114 Z2798 114),Z4068⟩,⟨(R u114 Z924 114),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4164 u120 120)⟩,⟨(R u85 Z1106 85),(R u108 Z2203 108),Z3470,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1455 21),(R u114 Z2588 114),(R Z3993 u36 36)⟩,⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2863,Z4098⟩,⟨Z959,(R u37 Z1913 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z959⟩,⟨(R u85 Z1158 85),(R u108 Z2266 108),Z3611,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,Z2348,Z3820⟩,⟨Z385,Z1516,Z2646,Z4029⟩,⟨Z791,(R u114 Z1750 114),(R u121 (R u114 Z2977 114) 121),Z4123⟩,⟨Z1016,(R u101 Z1998 101),Z3300,Z1016⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2390,Z3909⟩,⟨Z479,Z1554,(R u37 (R u21 Z2716 21) 37),Z4050⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u108 Z3090 108),(R Z4150 u120 120)⟩,⟨(R u85 Z1073 85),(R u57 (R u41 Z2076 41) 57),Z3327,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2444,(R Z3954 u78 78)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1588,Z2812,Z4073⟩,⟨(R u114 Z928 114),(R u101 Z1892 101),Z3188,(R u114 Z928 114)⟩,⟨(R u85 Z1110 85),(R u108 Z2252 108),Z3500,(R u85 Z1110 85)⟩⟩,⟨⟨Z186,(R u85 Z1487 85),(R u114 Z2592 114),Z3997⟩,⟨(R u79 Z660 79),Z1636,(R (R Z2884 u64 64) u184 184),(R Z4105 u36 36)⟩,⟨Z970,(R u101 Z1937 101),Z3242,Z970⟩,⟨(R u85 Z1168 85),(R u108 Z2270 108),Z3644,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,Z2361,Z3866⟩,⟨Z403,Z1524,Z2656,Z4035⟩,⟨(R (R Z798 u12 12) u15 15),(R u114 Z1757 114),(R u121 (R u114 Z2981 114) 121),Z4128⟩,⟨Z1038,Z2019,(R Z3311 u120 120),Z1038⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2416,Z3915⟩,⟨Z495,Z1562,(R u101 (R u85 Z2746 85) 101),Z4055⟩,⟨Z894,(R u108 Z1846 108),(R u121 Z3138 121),(R Z4155 u120 120)⟩,⟨(R u21 Z1078 21),(R u108 Z2154 108),Z3412,(R u21 Z1078 21)⟩⟩,⟨⟨Z147,(R Z1388 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3958 u78 78)⟩,⟨(R u76 Z547 76),(R u79 Z1595 79),Z2829,Z4078⟩,⟨Z941,(R u101 Z1898 101),Z3207,Z941⟩,⟨Z1129,(R u108 Z2257 108),Z3521,Z1129⟩⟩,⟨⟨Z285,Z1496,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4008⟩,⟨Z687,(R Z1653 u92 92),(R u121 Z2932 121),(R (R Z4110 u36 36) u120 120)⟩,⟨Z981,(R u101 Z1941 101),Z3252,Z981⟩,⟨Z1182,(R u101 Z2317 101),Z3663,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1195,Z2340,Z3689⟩,⟨(R u79 Z335 79),Z1506,Z2639,Z4017⟩,⟨(R u79 Z771 79),(R Z1658 u92 92),(R u121 Z2939 121),Z4115⟩,⟨Z988,(R u37 Z1970 37),Z3262,Z988⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1265 121),(R Z2379 u78 78),Z3901⟩,⟨(R u65 Z443 65),Z1539,Z2682,Z4043⟩,⟨(R u79 Z813 79),(R (R Z1787 u33 33) u36 36),(R u121 Z3036 121),Z4134⟩,⟨(R u21 Z1057 21),Z2046,Z3318,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1337 u92 92),Z2425,(R Z3945 u78 78)⟩,⟨Z512,Z1580,(R Z2778 u50 50),Z4064⟩,⟨Z920,(R u108 Z1859 108),Z3158,Z4161⟩,⟨(R u85 Z1103 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3430,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1393,(R u121 (R u114 Z2516 114) 121),Z3986⟩,⟨Z558,Z1601,Z2852,Z4090⟩,⟨Z954,(R u37 Z1908 37),Z3231,Z954⟩,⟨(R u21 Z1144 21),(R u108 Z2263 108),Z3598,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1201,Z2344,Z3810⟩,⟨(R u79 Z346 79),Z1513,Z2643,Z4023⟩,⟨(R u79 Z775 79),Z1712,(R u121 Z2973 121),(R Z4120 u120 120)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1995 101),Z3294,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1277 121),Z2385,(R Z3906 u36 36)⟩,⟨Z469,(R Z1550 u78 78),(R Z2698 u120 120),Z4047⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,(R u121 Z3040 121),Z4139⟩,⟨(R u85 Z1064 85),(R u57 (R u41 Z2067 41) 57),Z3323,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2435,(R Z3950 u78 78)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1585 79),(R Z2803 u120 120),Z4069⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4166⟩,⟨(R u85 Z1107 85),(R u108 Z2205 108),Z3488,(R u85 Z1107 85)⟩⟩,⟨⟨Z183,(R u85 Z1475 85),(R u114 Z2589 114),(R Z3994 u36 36)⟩,⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2869,Z4102⟩,⟨Z967,(R u101 Z1932 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z967⟩,⟨(R u85 Z1159 85),(R u108 (R u76 Z2267 76) 108),Z3613,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,Z2351,Z3823⟩,⟨Z400,Z1517,Z2647,(R Z4030 u120 120)⟩,⟨Z792,(R u114 Z1752 114),(R u121 Z2978 121),Z4124⟩,⟨Z1022,(R u101 Z2000 101),Z3303,Z1022⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2394,Z3912⟩,⟨(R Z481 u12 12),Z1557,(R u101 (R u85 Z2736 85) 101),Z4052⟩,⟨(R u85 (R u65 Z873 65) 85),Z1812,(R u108 Z3095 108),Z4152⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 (R u41 Z2080 41) 57),Z3328,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3955 u78 78)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u79 Z1589 79),Z2813,Z4074⟩,⟨(R u114 Z929 114),(R u101 Z1894 101),Z3204,(R u114 Z929 114)⟩,⟨(R u85 Z1111 85),(R u108 (R u76 Z2253 76) 108),Z3501,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u85 Z1488 85),(R u114 Z2593 114),Z3998⟩,⟨(R (R Z669 u69 69) u78 78),Z1641,(R (R Z2885 u64 64) u184 184),(R Z4107 u36 36)⟩,⟨Z971,(R u101 Z1938 101),Z3245,Z971⟩,⟨(R u85 Z1170 85),Z2276,Z3645,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1222,Z2367,Z3868⟩,⟨Z404,Z1527,Z2665,Z4037⟩,⟨(R u79 (R u76 Z808 76) 79),(R u114 Z1758 114),(R u121 Z2982 121),(R Z4129 u120 120)⟩,⟨(R Z1039 u92 92),Z2025,(R Z3314 u120 120),(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3917⟩,⟨(R u76 Z499 76),Z1566,Z2753,Z4056⟩,⟨Z897,(R u108 Z1852 108),(R u121 Z3143 121),Z4157⟩,⟨(R u21 Z1080 21),(R Z2168 u105 105),Z3418,(R u21 Z1080 21)⟩⟩,⟨⟨Z153,(R Z1389 u92 92),(R u108 Z2466 108),(R Z3959 u78 78)⟩,⟨(R u76 Z548 76),(R u79 Z1596 79),Z2832,(R Z4080 u36 36)⟩,⟨Z943,(R u101 Z1901 101),Z3208,Z943⟩,⟨(R u21 Z1131 21),(R u108 (R u76 Z2258 76) 108),Z3522,(R u21 Z1131 21)⟩⟩,⟨⟨Z289,Z1500,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4010 u120 120)⟩,⟨(R Z693 u142 142),(R Z1654 u92 92),(R u121 Z2934 121),(R Z4111 u36 36)⟩,⟨Z982,(R u37 Z1959 37),Z3258,Z982⟩,⟨Z1187,Z2329,Z3665,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
