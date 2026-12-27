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
private def s2613628 : Store4 := (node (node (node (node (node (lf 57349) (lf 91880723694654925561987088) (lf 47834259308566) (lf 141304358772929)) (node (lf 114910844559497) (lf 16845873339) (lf 1843297) (lf 3277117)) (node (lf 158336117121040) (lf 106115691421873) (lf 7315497005) (lf 1736788)) (node (lf 1044931881915957412) (lf 14027432077) (lf 16577781975) (lf 1044931881915957412))) (node (node (lf 13221568645) (lf 12282405043) (lf 1794139) (lf 3293443)) (node (lf 1220629) (lf 106115557187765) (lf 15235326117) (lf 3244363)) (node (lf 99517413531813) (lf 46734412128261) (lf 140203773452463) (lf 100067638165556)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 16980599003) (lf 4094009381))) (node (node (lf 13355786375) (lf 1098981675319574692) (lf 68725987057749) (lf 3293463)) (node (lf 1252030384766599174) (lf 69823216672815) (lf 468430992672604198) (lf 3228003)) (node (lf 56628540153895) (lf 127008023044231) (lf 679987) (lf 139650191573046)) (node (lf 4228259887) (lf 6510223437) (lf 9445872513900345131228) (lf 4228259887))) (node (node (lf 9731907717) (lf 1107989974220161190) (lf 69825498701915) (lf 3227943)) (node (lf 1237129) (lf 140200551866551) (lf 7047274537) (lf 3219847)) (node (lf 819750800968704134) (lf 181425459019852) (lf 9224480056518695862450) (lf 136353804124246)) (node (lf 16040452239) (lf 14698602707) (lf 141304358887647) (lf 16040452239)))) (node (node (node (lf 1106053) (lf 97318390276241) (lf 16577716439) (lf 141303956119745)) (node (lf 7674638256168252850316) (lf 1548349) (lf 53332555735073) (lf 3244351)) (node (lf 1843361) (lf 141300197728433) (lf 15906480301) (lf 2031736)) (node (lf 385069) (lf 14832738445) (lf 17249018101) (lf 385069))) (node (node (lf 13221666949) (lf 12282388627) (lf 6376087635) (lf 3178761)) (node (lf 1243039678052057092) (lf 139101174472885) (lf 1099008067021586596) (lf 3178845)) (node (lf 12148088997) (lf 14295801989) (lf 139654017433774) (lf 123157382692916)) (node (lf 11879686309) (lf 14027448463) (lf 1144052860663316666) (lf 11879686309))) (node (node (lf 13355901063) (lf 1098981675319459988) (lf 12839492374438441861196) (lf 3178785)) (node (lf 14429642899) (lf 11732696719620923899950) (lf 128108608413863) (lf 3195245)) (node (lf 10846928735012546469894) (lf 5436399685) (lf 2007267) (lf 126456722931776)) (node (lf 7449468967) (lf 6510223377) (lf 9335178535360133824700) (lf 7449468967))) (node (node (lf 94567664820356) (lf 9076653868811560468630) (lf 69825364451415) (lf 3162411)) (node (lf 155037179535378) (lf 17114325175) (lf 991337) (lf 92368640737296)) (node (lf 26940786663461) (lf 14631420108) (lf 2072821) (lf 136354475212896)) (node (lf 26941189333009) (lf 51132995510293) (lf 140204578824383) (lf 26941189333009)))) (node (node (node (lf 1409359877) (lf 797232803100295312) (lf 16711868629) (lf 1157563659344150720)) (node (lf 1543675923) (lf 35738221977645) (lf 53332488618016) (lf 3178821)) (node (lf 15101075617) (lf 1153027620231151776) (lf 7449927759) (lf 100066832859176)) (node (lf 1433773) (lf 6376005711) (lf 8523849851) (lf 1433773))) (node (node (lf 1543577607) (lf 33538661720085) (lf 14967070875) (lf 3195157)) (node (lf 12147925125) (lf 1135012671898730668) (lf 1099008067021340836) (lf 3211615)) (node (lf 11611185285) (lf 6912860231) (lf 495455339618631728) (lf 139650057355316)) (node (lf 12684992677) (lf 16040845519) (lf 68727664902236) (lf 12684992677))) (node (node (lf 1140924423) (lf 34638307581975) (lf 139103322218709) (lf 3326241)) (node (lf 12282159239) (lf 140200686117051) (lf 9076870068535266394278) (lf 3162479)) (node (lf 96218610196615) (lf 5436383241) (lf 2023651) (lf 117661971955796)) (node (lf 11879702695) (lf 123159329734800) (lf 69827243532351) (lf 11879702695))) (node (node (lf 11745239183) (lf 8254890043) (lf 140202833862871) (lf 3309867)) (node (lf 855771900466610318) (lf 35738356260913) (lf 16712016103) (lf 117657408552976)) (node (lf 468400752277372964) (lf 7315529805) (lf 2007221) (lf 138553901154406)) (node (lf 35737416605737) (lf 50583239688212) (lf 9445881521099197104318) (lf 35737416605737)))) (node (node (node (lf 4630683653) (lf 3557187603) (lf 1843413) (lf 3219847)) (node (lf 14161207443) (lf 11658630518499585720364) (lf 1859683) (lf 3227975)) (node (lf 29139809902597) (lf 1613893) (lf 69826438291535) (lf 123156577386536)) (node (lf 1417261) (lf 5302181903) (lf 8523833403) (lf 1417261))) (node (node (lf 4764917767) (lf 32988905898004) (lf 53332555817045) (lf 3326229)) (node (lf 954862087049461892) (lf 35738356211759) (lf 56631493189671) (lf 3318163)) (node (lf 30239724216359) (lf 56630687948871) (lf 1007699) (lf 123157516910646)) (node (lf 15906218125) (lf 663631) (lf 141304224768237) (lf 15906218125))) (node (node (lf 2751602697) (lf 34088551759894) (lf 1135030266232520916) (lf 3260709)) (node (lf 12282159239) (lf 12953575599) (lf 9076870067985174806694) (lf 3309935)) (node (lf 127004935774343) (lf 57179973910536) (lf 2056371) (lf 138552693194836)) (node (lf 12819226791) (lf 5704933395) (lf 69827176415294) (lf 12819226791))) (node (node (lf 13892968591) (lf 4501284810151336230938) (lf 17114587355) (lf 3277107)) (node (lf 999903581216882830) (lf 35738289143856) (lf 136355080093864) (lf 1376296)) (node (lf 97318121824393) (lf 6241755149) (lf 16712130743) (lf 139654889193596)) (node (lf 35737416572945) (lf 47834326425623) (lf 141304359002337) (lf 35737416572945))))) (node (node (node (node (lf 155653) (lf 106114751783081) (lf 51682885550102) (lf 141304224751841)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 53332690051153) (lf 3326269)) (node (lf 158336117375009) (lf 141300197744829) (lf 1639378441399271468) (lf 1753174)) (node (lf 1044928033423917192) (lf 15906480325) (lf 16577781943) (lf 1044928033423917192))) (node (node (lf 10000375941) (lf 12550840499) (lf 6376104027) (lf 3318163)) (node (lf 46732801122323) (lf 139101174472891) (lf 15906709669) (lf 3260747)) (node (lf 95119098552453) (lf 1459212463857246212) (lf 131407143362735) (lf 105565196386356)) (node (lf 7315234853) (lf 14027448519) (lf 16980598971) (lf 7315234853))) (node (node (lf 11208351879) (lf 1098981675319574676) (lf 68725987057741) (lf 3326231)) (node (lf 1252047976952643590) (lf 11732417495893935570990) (lf 495453140528185382) (lf 3309923)) (node (lf 56627600613383) (lf 126458200178887) (lf 67076786634802) (lf 116561118134336)) (node (lf 7449485359) (lf 794705) (lf 9445872513900345131196) (lf 7449485359))) (node (node (lf 11342520453) (lf 1107989974220161174) (lf 53332690001999) (lf 3260711)) (node (lf 1319061) (lf 17114325179) (lf 8121032807) (lf 3309947)) (node (lf 1035923583082487942) (lf 1695949) (lf 16980582645) (lf 138552827412566)) (node (lf 8781505959783715618958) (lf 14430134419) (lf 141304358887615) (lf 8781505959783715618958)))) (node (node (node (lf 1204357) (lf 106114751766673) (lf 14967038103) (lf 1157564759124410592)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 53332622934096) (lf 3277119)) (node (lf 12953329809) (lf 141300197728417) (lf 138554371571884) (lf 2064508)) (node (lf 483373) (lf 15906480269) (lf 17249018089) (lf 483373))) (node (node (lf 13221798021) (lf 837769598330101906) (lf 8255168603) (lf 3211529)) (node (lf 12147925139) (lf 139101174472877) (lf 1062977070576468132) (lf 3244381)) (node (lf 11342749829) (lf 116561924366468) (lf 7449976881) (lf 126455917625396)) (node (lf 12685025453) (lf 14966972615) (lf 2072701) (lf 12685025453))) (node (node (lf 13356032135) (lf 1499191) (lf 12839492372788973043788) (lf 3211553)) (node (lf 1237127) (lf 11732696719070832541742) (lf 127008828350631) (lf 3244397)) (node (lf 10847144907794660253702) (lf 7047012421) (lf 2007251) (lf 136352327729216)) (node (lf 4228243471) (lf 123159329751244) (lf 9445872510601273245884) (lf 4228243471))) (node (node (lf 112161729912964) (lf 1531963) (lf 69825364418639) (lf 3195179)) (node (lf 155037179789339) (lf 17114325167) (lf 8121032745) (lf 98965710602256)) (node (lf 22542605918217) (lf 1679437) (lf 16980549845) (lf 138553498501216)) (node (lf 3288719401) (lf 50583239802948) (lf 9445881521099734106334) (lf 3288719401)))) (node (node (node (lf 2483101701) (lf 1466419) (lf 1761493) (lf 3162371)) (node (lf 3422724115) (lf 68723839311925) (lf 17248821471) (lf 3195205)) (node (lf 123708011454609) (lf 9445602264933595480224) (lf 7449927727) (lf 105564391079976)) (node (lf 1532077) (lf 7449747535) (lf 8389615707) (lf 1532077))) (node (node (lf 2617319431) (lf 32988906012708) (lf 14698569883) (lf 3227925)) (node (lf 14295408773) (lf 1564735) (lf 1892455) (lf 3244383)) (node (lf 12148056197) (lf 6912925767) (lf 60480119504944) (lf 105565330604086)) (node (lf 11611185293) (lf 16040714383) (lf 68727664902204) (lf 11611185293))) (node (node (lf 2751537159) (lf 34088551858214) (lf 139103322218701) (lf 3178789)) (node (lf 14429642887) (lf 106115691372719) (lf 8781695141208057757862) (lf 3211631)) (node (lf 127005338443943) (lf 57179973926980) (lf 2023635) (lf 123159530176596)) (node (lf 12819243183) (lf 1728595) (lf 69826438225983) (lf 12819243183))) (node (node (lf 13892722831) (lf 4228341811) (lf 140202833862863) (lf 3326251)) (node (lf 999887088542466190) (lf 35738356260897) (lf 15638257833) (lf 126453501706256)) (node (lf 468396903785332744) (lf 6241755205) (lf 16443416757) (lf 139653412798566)) (node (lf 26941055115281) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 26941055115281)))) (node (node (node (lf 4630814725) (lf 3959873587) (lf 2040021) (lf 3227907)) (node (lf 12013756563) (lf 11658900736126696767540) (lf 23757373539) (lf 3342663)) (node (lf 29140078338053) (lf 5704884293) (lf 69826438291503) (lf 126455112319016)) (node (lf 3288703013) (lf 7449862223) (lf 8255135803) (lf 3288703013))) (node (node (lf 4765048839) (lf 103915996995749) (lf 68725987057755) (lf 3211543)) (node (lf 1237015) (lf 69823350956087) (lf 61029808136231) (lf 3342687)) (node (lf 25841275035655) (lf 56630687883271) (lf 1007667) (lf 126456051843126)) (node (lf 8707709976289488437388) (lf 6510223439) (lf 141304224653501) (lf 8707709976289488437388))) (node (node (lf 9740061023700435124228) (lf 105015642841255) (lf 1135030266232471756) (lf 3309861)) (node (lf 14429642887) (lf 140200686117039) (lf 1908841) (lf 3342703)) (node (lf 100617059360903) (lf 647245) (lf 1859795) (lf 139652204838996)) (node (lf 11745419407) (lf 6107619411) (lf 69826371108926) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 12819341499) (lf 17114587351) (lf 3309875)) (node (lf 1318945) (lf 35738289143840) (lf 1941613) (lf 1474612)) (node (lf 97318121808009) (lf 14027432133) (lf 17114783975) (lf 97318121808009)) (node (lf 4362477609) (lf 52232641372183) (lf 141304359002305) (lf 4362477609))))) (node (node (node (node (lf 155655) (lf 106114751783057) (lf 14967038163) (lf 141304224751809)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 53332690051105) (lf 3162431)) (node (lf 1319057) (lf 141300197744817) (lf 16980484301) (lf 1835104)) (node (lf 1044931881915957384) (lf 13758931085) (lf 16577650871) (lf 1044931881915957384))) (node (node (lf 13221601413) (lf 12148170899) (lf 6241869907) (lf 3326211)) (node (lf 46732801122309) (lf 139100906021045) (lf 15637979301) (lf 3293515)) (node (lf 11611218085) (lf 14295867589) (lf 140203773255855) (lf 116560312827956)) (node (lf 7315365933) (lf 14966989007) (lf 17114816731) (lf 7315365933))) (node (node (lf 13355835527) (lf 1098977826827436180) (lf 68725718556749) (lf 3244315)) (node (lf 1237139) (lf 11732696719620923932726) (lf 131407277777095) (lf 3342691)) (node (lf 56628540203047) (lf 117661570228358) (lf 2023669) (lf 117660629778496)) (node (lf 4228243495) (lf 6510223377) (lf 9445872513900345000124) (lf 4228243495))) (node (node (lf 11342585993) (lf 1107986125593821334) (lf 69825498701911) (lf 3309863)) (node (lf 1220745) (lf 12819292335) (lf 66527500754985) (lf 3342715)) (node (lf 1035927981531652230) (lf 1794253) (lf 2040053) (lf 139652339056726)) (node (lf 1450033) (lf 981902380739747986) (lf 141304358756543) (lf 1450033)))) (node (node (node (lf 1204359) (lf 106114751733905) (lf 14430036119) (lf 1157564759124213952)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 53332622934048) (lf 3326271)) (node (lf 15101075617) (lf 869299194305052832) (lf 1957999) (lf 2080894)) (node (lf 483375) (lf 8707854109071898083468) (lf 1153058410315284712) (lf 483375))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 4501428942933745877018) (lf 3244303)) (node (lf 14295408787) (lf 139100905971885) (lf 1099005867595432100) (lf 3277149)) (node (lf 99517413499013) (lf 1630279) (lf 60480388137040) (lf 136351522422836)) (node (lf 11879686285) (lf 16040714439) (lf 68727732019293) (lf 11879686285))) (node (node (lf 7305658333200028598407) (lf 34638307680279) (lf 139103322218715) (lf 3244321)) (node (lf 1499287) (lf 106115691405495) (lf 131407143297191) (lf 3309933)) (node (lf 10847144912193109417990) (lf 4765294601) (lf 2007219) (lf 138551351017536)) (node (lf 7449600047) (lf 114912791199888) (lf 2089087) (lf 7449600047))) (node (node (lf 1216014783430647814) (lf 4228358203) (lf 12913288357932669026382) (lf 3244331)) (node (lf 14698111123) (lf 9371810785588751548590) (lf 860201) (lf 105562780467216)) (node (lf 26940786663433) (lf 5436448837) (lf 16980549813) (lf 139653010145376)) (node (lf 4362477615) (lf 50583239802900) (lf 9445881521099734106302) (lf 4362477615)))) (node (node (node (lf 4630585349) (lf 3691421747) (lf 1843415) (lf 3187075)) (node (lf 3422740499) (lf 68723839311917) (lf 17248821457) (lf 3227973)) (node (lf 1351717) (lf 1153027620231053472) (lf 8523735119) (lf 116559507521576)) (node (lf 1532079) (lf 6375989319) (lf 8389615675) (lf 1532079))) (node (node (lf 4764803079) (lf 32988906012692) (lf 9224371956933029675162) (lf 3277077)) (node (lf 14295670933) (lf 35738356244535) (lf 61029808365639) (lf 3277151)) (node (lf 810742502202318980) (lf 5839052807) (lf 59380607877168) (lf 116560447045686)) (node (lf 15906218149) (lf 1712209) (lf 68727664771132) (lf 15906218149))) (node (node (lf 1140924421) (lf 34088551858198) (lf 139103053717709) (lf 3195173)) (node (lf 14429905047) (lf 12953575607) (lf 9076843046387410583718) (lf 3244399)) (node (lf 100616656707719) (lf 57179302821896) (lf 2023603) (lf 126458065109076)) (node (lf 11879702671) (lf 5839167571) (lf 69827176546398) (lf 11879702671))) (node (node (lf 11745222791) (lf 4228341787) (lf 17114603743) (lf 3178801)) (node (lf 999903581619568790) (lf 35738356162593) (lf 136904835915945) (lf 138548129792016)) (node (lf 468400752277372936) (lf 7315497029) (lf 17114800375) (lf 138555109113976)) (node (lf 3288703017) (lf 1761367) (lf 9408965512754617893054) (lf 3288703017)))) (node (node (node (lf 10000343173) (lf 3691405331) (lf 2040033) (lf 3252619)) (node (lf 14161240211) (lf 11658900736126696767532) (lf 1892579) (lf 3162443)) (node (lf 1315075283132653572) (lf 5167947781) (lf 13503584176538181550126) (lf 138549740404776)) (node (lf 4094042157) (lf 6375989263) (lf 13946306041455445753914) (lf 4094042157))) (node (node (lf 9597689991) (lf 103915996881045) (lf 68725718605909) (lf 3227927)) (node (lf 47832446984211) (lf 69823350956079) (lf 495453140528414790) (lf 3162467)) (node (lf 56628003282983) (lf 12027736550504854511622) (lf 811091) (lf 136351656640566)) (node (lf 1433647) (lf 6510223437) (lf 141304224522429) (lf 1433647))) (node (node (lf 9731907719) (lf 100617327796375) (lf 1826911) (lf 3326245)) (node (lf 14429905047) (lf 17114341567) (lf 8121032807) (lf 3252619)) (node (lf 127005875364007) (lf 745549) (lf 1859763) (lf 123159664394326)) (node (lf 16040452263) (lf 5839151123) (lf 141304358985967) (lf 16040452263))) (node (node (lf 26940249612297) (lf 12685107379) (lf 17114587343) (lf 3178813)) (node (lf 53330676293649) (lf 35738289045536) (lf 8389501005) (lf 1490998)) (node (lf 128104984289417) (lf 14832771277) (lf 17114783959) (lf 128104984289417)) (node (lf 3288670225) (lf 51682885648454) (lf 141304358969569) (lf 3288670225))))) (node (node (node (node (lf 141838207991812) (lf 106114751766697) (lf 14967038151) (lf 141304224555201)) (node (lf 7674638247921714299016) (lf 16845856923) (lf 53332689952801) (lf 3211583)) (node (lf 1581217) (lf 106115557105825) (lf 16980484269) (lf 1884262)) (node (lf 1044931881915941000) (lf 15906611405) (lf 2039929) (lf 1044931881915941000))) (node (node (lf 11074183301) (lf 12550856883) (lf 8255152219) (lf 3350935)) (node (lf 1243022085866012676) (lf 106115557138605) (lf 1099008067021586628) (lf 3342667)) (node (lf 99517145063557) (lf 13758931077) (lf 131407076245678) (lf 117659824472116)) (node (lf 3984766962290204639244) (lf 16040730831) (lf 17114816699) (lf 3984766962290204639244))) (node (node (lf 11208417415) (lf 9002857884217955877012) (lf 12839366271999406669900) (lf 3326235)) (node (lf 12282159251) (lf 11732696719620923932718) (lf 131407277777063) (lf 3178861)) (node (lf 56628540137479) (lf 126457663250566) (lf 2056437) (lf 123158187999296)) (node (lf 3154436111) (lf 663569) (lf 9445872513899808129212) (lf 3154436111))) (node (node (lf 756683911430455428) (lf 1107989974220062870) (lf 69825498701903) (lf 3326247)) (node (lf 87970997764232) (lf 140200551833775) (lf 7047274537) (lf 1179664)) (node (lf 1384489) (lf 1794255) (lf 16712114357) (lf 126458870415456)) (node (lf 35737416622121) (lf 1744981) (lf 140204578824415) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 864788446912544936) (lf 9076798001593970114710) (lf 1157564758855778496)) (node (lf 1204243) (lf 68723570860085) (lf 53332622835744) (lf 3350935)) (node (lf 12953329809) (lf 1153027620231151792) (lf 8523735143) (lf 98967321215016)) (node (lf 163831125229612) (lf 1695823) (lf 2056315) (lf 163831125229612))) (node (node (lf 1105927) (lf 29140480991253) (lf 14967087323) (lf 3178773)) (node (lf 117110136283283) (lf 864795044787683500) (lf 1099008066618687652) (lf 3342685)) (node (lf 12148121765) (lf 5839118407) (lf 60480388137008) (lf 138550545711156)) (node (lf 15906250925) (lf 13893165199) (lf 68727731888189) (lf 15906250925))) (node (node (lf 1122313) (lf 30239992635415) (lf 139103053766869) (lf 3293473)) (node (lf 1761431) (lf 12953575611) (lf 9076870068535266394310) (lf 3342701)) (node (lf 100617059377319) (lf 5436399625) (lf 2056439) (lf 139650862661696)) (node (lf 4058562945784431820814) (lf 123159329751184) (lf 69827243663455) (lf 4058562945784431820814))) (node (node (lf 9731956871) (lf 4094124083) (lf 12913288357382577635406) (lf 3260715)) (node (lf 119859250946194) (lf 1581121) (lf 8121032745) (lf 116557896908816)) (node (lf 26940786647049) (lf 6241787981) (lf 2007253) (lf 136354877866086)) (node (lf 3288719377) (lf 46734747664404) (lf 9445881521099733975230) (lf 3288719377)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 2040023) (lf 3195139)) (node (lf 3025491222364862709779) (lf 68723570810925) (lf 9445746397716005126304) (lf 3342661)) (node (lf 29140078370853) (lf 1153027620096835744) (lf 8523735087) (lf 117659019165736)) (node (lf 12483674284) (lf 7449731143) (lf 8523833435) (lf 12483674284))) (node (node (lf 2617434119) (lf 29140413874196) (lf 1810525) (lf 3293461)) (node (lf 117110136283269) (lf 69823350956091) (lf 61029808365607) (lf 3293535)) (node (lf 1368103) (lf 6912794631) (lf 1007715) (lf 117659958689846)) (node (lf 15906349229) (lf 6510223439) (lf 68726725247036) (lf 15906349229))) (node (node (lf 2751537157) (lf 30239925518358) (lf 1008927827197329612) (lf 3227941)) (node (lf 118209782145171) (lf 140200686117047) (lf 9076870068535266164902) (lf 3285391)) (node (lf 127005875314855) (lf 57179973926920) (lf 2056403) (lf 136353669906516)) (node (lf 16040468655) (lf 6107603027) (lf 69827176546366) (lf 16040468655))) (node (node (lf 13892706439) (lf 8254906427) (lf 140202699612375) (lf 3195187)) (node (lf 999903581619536014) (lf 35738221944865) (lf 16712016041) (lf 139647641436176)) (node (lf 468400752277356552) (lf 7315628109) (lf 16712130791) (lf 139654620758136)) (node (lf 4362477613) (lf 52232641470487) (lf 141304359002361) (lf 4362477613)))) (node (node (node (lf 11074084997) (lf 11289668611578937106450) (lf 136354475983060) (lf 3260675)) (node (lf 7748434236364146507923) (lf 11658900734477227950124) (lf 15906660517) (lf 3195211)) (node (lf 1315079681447600132) (lf 5704818693) (lf 140203773452495) (lf 139649252048936)) (node (lf 7315267629) (lf 7449731087) (lf 17114833147) (lf 7315267629))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 53332555767885) (lf 3277079)) (node (lf 47832446984199) (lf 69823216705591) (lf 495453140528414758) (lf 3195235)) (node (lf 30239321546759) (lf 127008023109831) (lf 811059) (lf 138550679928886)) (node (lf 3288719399) (lf 663629) (lf 139104127525053) (lf 3288719399))) (node (node (lf 11342520455) (lf 855784546461073558) (lf 53332690034775) (lf 3211559)) (node (lf 118209782145159) (lf 12819325111) (lf 860263) (lf 3187075)) (node (lf 127005875298439) (lf 745551) (lf 1728691) (lf 126458199326806)) (node (lf 16040583343) (lf 14295916691) (lf 141304358953199) (lf 16040583343))) (node (node (lf 2951695242168969052172) (lf 12685107355) (lf 9371954918371161194702) (lf 3244349)) (node (lf 158333969637392) (lf 35738154827808) (lf 8389500973) (lf 1572928)) (node (lf 792726454291169416) (lf 15906513101) (lf 17114783927) (lf 792726454291169416)) (node (lf 4362477585) (lf 51682885648406) (lf 141304358969537) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff23bdc33307f9 0x1cea3bec33908c6 0x1554133477f89ba 0x1534124425f84be) (w 0x884131423f847e 0x1e062c885d884cf 0xfaa3c1c3d507fd 0x65a3c2c5b10a72)) (q (w 0x1762168c2d105b6 0x151c2e347878a72 0x14fc12b45c78b96 0xccc20145cb8982) (w 0x12ac2a484b08f13 0xb0409c82528957 0x194c336811d031e 0x184c30d86150c3a))) (q (q (w 0x5e418644b1800e 0x1e2e0f0807a82f3 0x1e362aa855d09a1 0x9523c7c50f0bad) (w 0x85412a47918a76 0x15ac2cf85c08f27 0x1e5e1ea83ec8f2b 0x1e6605580b1001d)) (q (w 0x3143cdc0cb001d 0x198e36b86628f3b 0x1e7e3b5810d0e99 0xb3e16782d9032d) (w 0x1e862cf85fb0b89 0x1d323d1c3d507f9 0x1d3a3d2c5ff0bee 0x1e963d287790c0a)))) (q (q (q (w 0x3c23d3c6e10d3d 0x167c2e247a985ba 0xaa42b687a08f57 0x167c15685c48f5b) (w 0x137429947af8bf2 0x1ddc2fd874a8f63 0x97a3bac7a50eea 0xba413147b385d2)) (q (w 0x1d3c39987b58afe 0x1ee629c85d48f6f 0x41c3d447bb87fa 0x1ef62cf85c28f53) (w 0x1eaa3dfc2bb0bb1 0x18ec06047ab8bf2 0x1bec05a87008f83 0x1f162aa82428f87))) (q (q (w 0x65a3e3c63b0185 0x71c12947c9840e 0x85411b41c78396 0x159c2b1872e8f97) (w 0x188e31186408f9b 0xd8433886b90d49 0x8941214641831e 0xe7c3dd47cf815e)) (q (w 0xaa42e243998732 0x41c16e8314873f 0x63c31386728fa3 0x1f4e2bf82628ce7) (w 0xb543eac15504bd 0x1f6616e80f68faf 0x18f23edc2d1061d 0x1534132463d8dba))))) (q (q (q (q (w 0x1f7e11082428fbb 0x65a321c6270c85 0xb840cb47e18352 0x15d42fb858c85c3) (w 0x1ca408887228fc7 0x1f9e1ea83ee8fcb 0x10d23f4c5970bb1 0x41c07344358b42)) (q (w 0x1fae2bf82648b43 0x61a338c671031d 0x1f623f6c2070242 0xffa3ecc10d08ea) (w 0x31c00747ef8f0e 0xbf23f9c0d10fe3 0x17dc3b282bb03f6 0x1fde2c885b48feb))) (q (q (w 0xf2c1bd837f094d 0xdfe15d825286f7 0x1fe63a185ff0eb5 0x8ca3fdc2930fed) (w 0xe0c28547fd842a 0xeac218847e8fff 0x16d2400c0f701e2 0x150411a48038a76)) (q (w 0x201e23283fc900b 0x1194404c3c3091d 0xdfc29d87be9017 0x854129480d88ca) (w 0x20462cf85ea901f 0x19b4409c6dd0c35 0x1a441914815800e 0x205e1b0869d0c2a)))) (q (q (q (w 0x129c25681b50a15 0x6bc0da81869033 0xab40cb481b8a16 0x157c2de83f2903b) (w 0x14d22dec245047e 0xa9440e481f89f6 0x1a82410c243103b 0x204e1b080071026)) (q (w 0x1f02411c4fb0b65 0x186600386170c32 0x3e23e0c2b304a5 0x4dc12b40f981de) (w 0x209e1948818904b 0x201a414c2210489 0x1414254480787aa 0x3cc14182ec9057))) (q (q (w 0x189c31242ed81ee 0x27e112809e8c4b 0x61c25681af0ffd 0x20b609486278952) (w 0x65a417c0a107e1 0x91412182df0362 0x1582418c22104ce 0xb541314833844e)) (q (w 0x20de1138196906b 0x203a41cc5910b61 0xf0c245483b8576 0xff241fc45d107b) (w 0x14ec129484188ba 0x21160fd82fe9087 0x1632423c3c30921 0x101c2f548498aca)))))) (q (q (q (q (q (w 0xbfa203c58d0a8e 0x169c0cb484b8526 0x13b40fd8174909b 0x13b41e18356909f) (w 0x214e10a825690a3 0x16ca42ac4ff0b65 0x159c2c648578a56 0x187430d800690b3)) (q (w 0x18762b284a68c37 0x216e11b854107d9 0x12b427d83190f09 0xdd42d8485d8952) (w 0x218641b826290bf 0x884120486382ba 0x219e112800e90cb 0x63a434c153032d))) (q (q (w 0x4cc4334815902a 0x21b611f886b8486 0xcaa437c12f10c9 0x12b401088718706) (w 0x159c094882d0952 0x21ce10a8234905b 0x110424848758526 0xd4a43cc3c310ef)) (q (w 0x19b40c7487b8786 0x21f629f82528cdb 0x21fe1f685390b61 0x65a350c6a106c1) (w 0x49c43348818542 0x16d2433c2490486 0x22161f588838a72 0x90a443c5090951)))) (q (q (q (w 0x6c41214027804e 0x26e04d822a9113 0x12a2445c5070b91 0xc641f7488d8a0e) (w 0x224629d85d8911f 0x1a449c43f07d5 0x12b2309c6150c26 0xb5c2f64615911e)) (q (w 0x225623c85f4911f 0x1a7c37086870585 0x201c3d2489786c2 0x1cda44dc7451133) (w 0x201c398489d9076 0x1bf4406870c913f 0x228e1ea84009143 0x962452c59f0bd9))) (q (q (w 0x16e441948a78566 0x207443348a9832e 0x2082433c56302a6 0x12b2410c1610442) (w 0x159c43648ab8652 0x22b60fe817490db 0x98a457c2e90be9 0x200c11a48b18a9a)) (q (w 0x22ce10982349007 0x22d61ef82290ac1 0x65c45bc2e30be9 0x17dc44f48b9909a) (w 0xcb4392872f0e4e 0x1cd2392c4170836 0x22a393c80d100e 0x13c02c86f7020a))))) (q (q (q (q (w 0x227e393871f109e 0x1bc404580fb0fe9 0x1cdc427804f00b2 0x17dc20b889f0e2e) (w 0x1fd444d87428feb 0x219c41081d102ba 0xe8c19681370c0a 0x1e6420b8345075e)) (q (w 0x22643ac47f58096 0x654158886c9043 0xbbc3cc81610322 0x12c1968821105a) (w 0xf92410c4cb0992 0xa041338561018e 0x90c0d8819704f6 0x2084110815d1052))) (q (q (w 0x1c943cc87f50ec6 0x15dc20b834506ce 0x106c3e684cb0096 0x1f3426485770b1a) (w 0x1c9606680e68503 0x20623b1c4ed06a5 0x132c19687630632 0xf0c0ab871d0992)) (q (w 0x12c1a2856506c6 0xf944544763882e 0xac00584a9111a 0xf942b047cd8656) (w 0x65c09a82270016 0x129c25685b90a0e 0x57411687630f9a 0xd142b2836706c6)))) (q (q (q (w 0x55c26584170096 0x212426485770502 0x132e20d84c90aee 0x227419681370e4d) (w 0x132c140841b026e 0x1840354281882e 0x22b2044c08b0112 0x201c3a145b980b2)) (q (w 0x106c2c686050e8a 0x132419685770502 0x4dc4504281882e 0x17dc3d287650996) (w 0x15dc20b82810b1a 0xa062b2870b0992 0x1c0a265c04f06ad 0xeac1a24727882e))) (q (q (w 0xcb440387268ec7 0x1f3620d87008f4b 0xa142b047a58f4a 0xa5c2d947f5850e) (w 0x7e417f482189fe 0x1e963d2870c9053 0x11bc1b087a70d61 0x19442786f888df)) (q (w 0x6b445c47a7809e 0x1e9c045808503a2 0x20b607d81370f4f 0x3a433c5a7116d) (w 0x20b4373486d80c6 0xd141d583a3075e 0x1ea416c0fd0096 0x3f4373407b83b6))))))) (q (q (q (q (q (q (w 0x1e94266882c9133 0x4143d3482d8aee 0xd141d583a3075e 0x1e94266804b026e) (w 0xf2437343a38aee 0x20b41d184410922 0x1e942ff86ff0502 0x1242140c4170f9a)) (q (w 0x22021d1c3c901fa 0x4cc12247a5854e 0x6440ca82b08f4f 0x13242bb8848905b) (w 0x145c2ea42818502 0x226e20e876c9103 0x101c2a387630bd5 0x15dc025889b0b1a))) (q (q (w 0x101e14084cd0992 0x226a3b1c3830951 0xf1c29a489b8502 0x226c2fe8704913b) (w 0x98a203c281080e 0x14f425e45fd819a 0x1e9244fc4011137 0x228618a8311040a)) (q (w 0x22a62e184a30481 0xc4418b820b05a1 0x15640d48240915b 0xb3a45bc1af0b86) (w 0x143c2ea48b9825e 0x13c424e84d49177 0x14840cb48bd8aee 0x75c0d58210917f)))) (q (q (q (w 0x2192460c3150622 0x8fa013c221004e 0x16320d4c3170352 0x11d42f748c389e2) (w 0x1a4e3708692918b 0x992461c5771185 0x14a2463c0490096 0x146c32048c9875a)) (q (w 0x14f426048cb8a32 0x233e24e84d0919b 0x1752468c1410985 0xcb426c48d38b22) (w 0xd6246bc50d11ab 0x236e02c88d9878e 0xb3c46ec1d10629 0xb3a46fc2a70f4a))) (q (q (w 0x238618883170416 0xb3c102807103c5 0x238415387a511be 0x17142ac824283c7) (w 0xfac1f784370142 0x238e0ae826091bf 0x1302472c8cd0801 0xb340cb48e7865a)) (q (w 0x15fc16b826091d3 0x7400f823e91d7 0x7e27d84ae803b 0x13523f0c1d30fc1) (w 0x88c3f048ed8082 0x92618b82430492 0x13e2477c50f11a5 0x157412048f189b2))))) (q (q (q (q (w 0x15ec26a48f38a92 0x15242ae824491eb 0x1896312800691ef 0x98247cc05906b1) (w 0x223a46ec2d311ba 0x992447c5470a8a 0x15c43d348fb82be 0x23f619984008f4f)) (q (w 0xb8247fc3330985 0x77413042e185ce 0x167c17385ed1203 0x76413249038afe) (w 0x238a482c22104ce 0x160c13348e38b06 0x22264448244920f 0x242609b82b304bd))) (q (q (w 0x17d2485c50f0a5d 0x2c43d3490d8a1a 0x24461998748921f 0x244e12f81db01ed) (w 0x74412f491585ca 0x24661708266922f 0x2462418c9051061 0x15fc13349198afe)) (q (w 0xccc1aa491b85ae 0x23fe28788fe923b 0x240e11089031039 0x1bba48fc1fd0de9) (w 0x10c041492183fa 0xb3c18a4923807e 0x11c130410d821a 0x249e28784c2924b)))) (q (q (q (w 0x65a494c1d71099 0x14d2495c2ab0546 0x2292496c4fb076a 0xc52497c92b03ae) (w 0x136248bc2d3122e 0xb5412f49318a1a 0x24d62c885d69267 0x24de11080cd0f69)) (q (w 0x21340cb82e30bdd 0xaa412483109273 0x17c42a785f28493 0x17ce1d9878a8be3) (w 0x99a03dc04300f5 0xa1404d478b8af2 0xa162b687ae8137 0x20aa3d7c0d90fad))) (q (q (w 0x15a444647d78ad2 0x17f62bc85fc9057 0x22c2446c56f1155 0xab445b48ab8af2) (w 0x16f62b685bc9163 0x2382431c58310c5 0x11ac1cc48b78216 0x209e2b788268733)) (q (w 0x23fa470c309125d 0x42c0f1492f89be 0x237e2b688de83c7 0x1a310c621000d) (w 0x187c00346178c2e 0x187e334818e800f 0x63a334c66b031d 0x19e410f418f8cde)))))) (q (q (q (q (q (w 0x19be33b821e8cd7 0xd8210fc67b043d 0x1a7c1b046778d3a 0x19ee35183608cf3) (w 0xd8234ec6a506c1 0x1b0424d43618d4e 0x1a8e362849a8d3f 0x126a352c6bf0935)) (q (w 0x1af424d46a78d86 0x1af6372859c8937 0x1a122cec6e30b39 0x1b7c36846858dbe) (w 0x187e36f861e8d7f 0x126a33bc6df0ced 0x1b84318449b8dbe 0x195637086548c63))) (q (q (w 0x185a360c6e10d91 0x1b8433446178dc2 0x19be370866e8cd3 0x1a9233cc6e10cf1) (w 0x1b7431946a58dc2 0x195e36e86568c67 0x1a52330c6dd0cc1 0x1b7434c46958dba)) (q (w 0x1a7e36e869e8d33 0x1a32cc6d70cb1 0x1b5c0c740078dae 0x19ee36b867a831f) (w 0x193a31bc6b90c6d 0x1ae435b464f8d72 0x188635c86208d6f 0x1a3234ec6b90d39)))) (q (q (q (w 0x1a3c32e468d8d1e 0x191e34786468cbb 0x18e2333c68f0ccd 0x1a3c34146398d1e) (w 0x194634786508d07 0x22c2013c567004d 0x218c12f468f8ada 0x1b0e27688da8d73)) (q (w 0x1c2a180c30111c1 0x85c40a46c58526 0x8e411a81190432 0x1b462c184d48d93) (w 0x6dc2e246d782ae 0x4a411282448dbb 0x1b8617087d28dbf 0xbf2371c3330e55))) (q (q (w 0xa4c37d46e583fe 0x2276274889c90c7 0xc52458c1ab1251 0xb6e495830105b6) (w 0xc44102820b11d1 0xb4c18a4301862e 0xc04495820511b7 0x238618c83f28603)) (q (w 0x99216dc2db0621 0x23a62c280df1246 0x248e1ec83d71025 0x103a494c3c306b1) (w 0x167c2f7493b88ba 0x82c1028196927b 0x82e23087e8840b 0x24fe1dd83c106c1))))) (q (q (q (q (w 0x5d24a0c5590b91 0x1b34281494384a2 0x87412a46cd8d3a 0x251e06e8834928b) (w 0xfaa4a4c5850442 0x15f449e494b8872 0xb140c682c8929b 0xb5416e8740858b)) (q (w 0x253e2a082548593 0x254608a804f02ed 0xa7c340c18f0d01 0x11ec16e894c853f) (w 0x504260494d8bf6 0x25561c385c492a7 0x24f24abc13f04ad 0x13ec29649598bf6))) (q (q (w 0x257616e831292b7 0x14b24afc3c10921 0x19f414c49618a1e 0x258e13882998c3e) (w 0x2596163818f0d15 0x258c2d8496784da 0x86c2a149638b6e 0x25ae2ca85b492d3)) (q (w 0x175a4b6c57d0be9 0x176a4b7c1c10386 0x25ba4b8c1c10386 0x210e0e081bf1086) (w 0x13024b9c2e91279 0x6fc12c49758a7e 0x70412949778382 0x25ee0ce85b692f3)))) (q (q (q (w 0x13024bec28d12d5 0xaa4385497f8072 0x15b415487de9303 0x25fe01b897e9307) (w 0xb1a4c2c47b0ef1 0x16642ec498784ee 0x17524c5c2b71313 0x2636233848f0726)) (q (w 0xd824c7c01702e5 0x67c4bd499186ea 0x264e30885ee92f7 0x1e124cac5990bad) (w 0x20524cbc36d06e2 0x164c2da4999852a 0x79c0f886709337 0x267e15e82fc933b))) (q (q (w 0x1fda4d0c68b0595 0xf5c1f549a38512 0x269e16f8196934b 0x103a4d4c13b02e9) (w 0x118434e48e791ce 0x118435049ab88ce 0xf5c4a549ad88ce 0x26be06e87b49297)) (q (w 0x14ba4d8c5f70f79 0xeb42fa49b38a3a 0x22840ef87a4936b 0x78e08588b703c6) (w 0x103a4dbc5590489 0x1cfa4dcc0bb065a 0x9342a149bb8882 0x2bc05b800e937b)))))))) (q (q (q (q (q (q (q (w 0x133c0ee8160816f 0x77c293416189aa 0x25564aa89b0937f 0xedc1a98395091d) (w 0x270623d85f49363 0x270e15c814504a5 0x14dc2fa850d097d 0x13424e2c5b50b1e)) (q (w 0x1734203c4cf080e 0xa4c2d949c78aea 0x13141d683469393 0x26604c83e4898b) (w 0x116622d836508b1 0x97a22dc3c5091d 0xe24035448f8176 0x21404581ad0046))) (q (q (w 0xb4415381a88047 0x15b4124406b8c02 0x8420d4c607010b 0x15fc16d41ad835e) (w 0x6b42e3424985ae 0x160c47d41ad862e 0xfe01f88ec85b7 0x9221c4c5070b85)) (q (w 0x13340b142498bf6 0x2292025c04b03ba 0xc6400f48ed8bf6 0x144419884bc91f7) (w 0x273628785da9397 0x17d24e7c4e30e35 0x160c0b145f38be6 0x15642f949d183b6)))) (q (q (q (w 0x2336466877a8be7 0xacc05d825f026e 0x138c3c089d38f12 0x4bc11f49d58666) (w 0x2766286886693af 0x170a4edc5770b19 0xa0426849dd8946 0xb942fe4281899e)) (q (w 0x2786199880693bf 0x18724f1c3d50ef5 0x240230ec4f1093a 0x57c45e490183be) (w 0x15e4492878a93cb 0xec429349258442 0x27a6023816293cf 0x97a4f5c3c30a69))) (q (q (w 0x79429749ed826e 0x13c424e828093df 0xe641d049f18aee 0x21321ccc515065e) (w 0xb842f885ef1202 0x42c102830c8743 0x27d62ff85ee93e7 0xbfa180c1130601)) (q (w 0xfb24fbc29512f6 0x1582214c4230852 0x150a4fcc565093a 0x6dc15849fb8b22) (w 0x215e42b85d68563 0x27f62ed850d13e1 0x27fe2f881e101ed 0x8fa500c5690b89))))) (q (q (q (q (w 0x15c436f4a038252 0x281e23e85f0940b 0x15a42cf82ab0b85 0x195c08e4a098a0e) (w 0x283608383109417 0x39a24fc49f0b91 0x90a507c10500ca 0x16443df4a118ace)) (q (w 0x285615d878e9427 0x4d206dc0db081d 0x13c44244a178a12 0x106c1f24a198aee) (w 0x155409482449437 0x17ac4df85ee943b 0x50440645eb8aea 0x26fe2328a12901b))) (q (q (w 0x39a50fc2cf0619 0x143c49a4a218196 0x289623a84969447 0x12b2513c1b90a15) (w 0x181c1cf4a29893a 0x28ae15d82f8873f 0x95242ac29510a9 0x28be10a8a2d8576)) (q (w 0x28c60ff83c70a65 0x27e2519c1b70a15 0x7ec29949f98aee 0x28de1498232946b) (w 0xfaa51cc28905f5 0x3f43724a3b8882 0x15c405586de8dcb 0x28f609b84c08dbf)))) (q (q (q (w 0x9a251fc81f0b91 0x15fc4574a418b0a 0x290e16b825e915f 0x912522c15704c9) (w 0x912523c0b50ae6 0x4a4524c2210ae2 0xad404888149497 0x293612989c304ae)) (q (w 0x902527c1d70a51 0x1f22528c1290446 0x160c13047c98406 0x29562bd84ce94a7) (w 0x1902419c5831065 0x4d252bc2bf0582 0x7240a44a598056 0x1b5a52dc4bd0982))) (q (q (w 0xdcc1a94a5d893a 0x297e27e83bf0b62 0x18924e5c4df1395 0x2212530c0a3014a) (w 0x2bc04f4a638882 0xa0c077409f87be 0x6dc13d8196815f 0x97a141c5c50b82)) (q (w 0x2bc0794a65819a 0x3ce14b85b4815f 0x85410c801b0c31 0x299e1f482350472) (w 0x47252ec4f314b9 0x188432b80bf12ae 0x16da534c6710cda 0xecc2934a6b8346)))))) (q (q (q (q (q (w 0x29ac1194a6d83c2 0xec2004a6b852e 0x1e0a537c0bf04ae 0x119445d4a7188ca) (w 0x17d422e83fe94e7 0x233e0ae88ce94eb 0x9123dcc7b907fd 0x15ec4624a778abe)) (q (w 0x29ee27b858c94f3 0x172253ec12f1055 0xbfc21b84fb0512 0x3f453fc4910a6a) (w 0xd4a540c1ff0792 0x11742f84a8386ea 0x155c2074a858a1a 0x29ce2c88a72950f))) (q (q (w 0x2a262c884650ba9 0x1e5a545c5ff10b1 0x41c50f4a8d8882 0x15c41508a50943f) (w 0x2a461a4848a951f 0x1344549c3ad0689 0x34402f80e6952b 0x2a660ac8344952f)) (q (w 0x29ea4afc43f12bd 0x15e42c64a7b8af2 0x2a762cb85429537 0xd62467c583119d) (w 0xe2c5134a9f809e 0x28262fd8a088717 0xa02513c5751515 0x15d44fa42818aee)))) (q (q (q (w 0xe7e2b6839e93eb 0x2552528c57114a1 0x181c18049558b3e 0xe6623583988603) (w 0x264a1d0c57f0741 0xd8c1e749938af6 0x154426b43cf87a2 0x17dc4aa43d189a6)) (q (w 0x135e222899689a7 0xe624aac4650ef5 0x10fc1b043998772 0x13bc4e749978872) (w 0x2a2e3518542939f 0xccc05e824d0c4a 0xff41ff8781066a 0xf541f583d5063e))) (q (q (w 0x2a862fc8810849b 0x94a4b9c57f12e5 0x12fa551c26d04de 0x70c0e0887d90fa) (w 0x2a9e19984bc954b 0xff41a983d311c1 0x2aa601b84c291c3 0x1a9c19a850f0802)) (q (w 0xe641b0869d0c4a 0x14f41f64aab8a7a 0x1cfc49b8778955b 0x5540c14aaf8e5e) (w 0x2405c4ab180be 0x1ac423640b9801a 0x87412b4ab38cf2 0xfaa55bc0bd156b))))) (q (q (q (q (w 0x266242fc44510be 0xfb41f585b50032 0x2ae60e4851c9333 0x2aee309862f014d) (w 0xcbc3d1839106ad 0x2afe0cd811e957b 0x5fa560c653023d 0xe2c0164ac383ba)) (q (w 0x23dc1548329095e 0x15cc0318127047e 0x1b7c3cd438b816a 0x17c2d0479b8716) (w 0xe2c05a86df001e 0x17742b0438b8f36 0x14842fa45df8bbe 0x15ec45f84d88f37))) (q (q (w 0x2b162fb8810917f 0x2b1e05e80bf1575 0x2b260df81c90a65 0x23aa565c2dd1189) (w 0x67c3664acd82ae 0x16d2567c52d0a66 0xdc0614ad1852a 0x1752569c25504a6)) (q (w 0x175a56ac59708d2 0x11ac3204ad78f22 0x17e44b94ad988d2 0x2b7628385c095b7) (w 0x2b7e2a4855b07e5 0x52a570c0650de5 0x1ab2571c6210cca 0x1e341324ae58cf6)))) (q (q (q (w 0x55c27984d095cf 0xf1437a4ae9893a 0x2bb6530836095d7 0x2bbe08e86210cb5) (w 0x2a6c2c685750e81 0x19b4330814895e3 0x2bd61e1853295e7 0x2bde2ba85770ee5)) (q (w 0x2be61db832f06a5 0x50412b853f097d 0x15742a6801e95f7 0x154c06a8262803f) (w 0x5c57745538abe 0x14b257ec233046a 0x2bfe28a85d50722 0x2c06235832f07f9))) (q (q (w 0xccc19a8a610d45 0x26860c789a09607 0x1a82582c0911575 0x20da583c46308be) (w 0x97c1318837829e 0x20dc3704b098af2 0xb842fa483784be 0x2c3618d88129617)) (q (w 0x2352522c5831489 0x160c5744b0f826e 0x2c4e22083ec9623 0xd1258ac4650f01) (w 0x1a7c3504b178082 0x36e1a080da9633 0x99258dc34509b1 0x12dc1294b1d81aa))))))) (q (q (q (q (q (q (w 0x2c7e0a08252896f 0x9362c884650499 0x2c7a590c14102e9 0x13fc3204b1f842a) (w 0x2c960a088529647 0x27a613089e904c5 0x129a593c33306a5 0x150a52cc4a914b2)) (q (w 0x1a7c2a14b2987ba 0x2cb62e885429657 0x23b2597c0bd07fd 0x3441a248ed8af6) (w 0x12402280f89663 0x10c07c4b33801a 0x94a59ac00d008e 0x6843344b379122))) (q (q (w 0x14dc5534b398cbe 0x190259dc50f0f1e 0xfec12c4b3d8572 0x2d0606780e6967f) (w 0xbe25a1c0d504bd 0xba45324b458526 0xa2c1488672968f 0x2d2e3c3877a9693)) (q (w 0x25d60a0897506fd 0x1f1a34dc6250d35 0xccc46647c78c2e 0xcec05f88e4919b) (w 0x2d3632b866c91cb 0x2d3e2c9843d0b61 0x123a5a8c0a30c31 0x2cfc59b448f8566)))) (q (q (q (w 0x25d60a082bb12ea 0x8ca59fc6730db5 0xa4c5314b53822a 0x2d56289864094c7) (w 0x176a5abc5910b65 0xf541f54b598576 0x2d760a088fe96b7 0x122a497c141125d)) (q (w 0xd1a5afc3c308ca 0x7ec17c4045808a 0x2d8e08a84ae96c3 0x27525b2c43b0915) (w 0x85c11949d588ca 0x2da610d825296cf 0x26524d2c43d1349 0x4fc30d4b6b856e))) (q (q (w 0x108c2d84b6d8cda 0xa3c2d94b6f8b26 0x145c3364b718b2a 0x2dd60ce864096e7) (w 0xa545bbc1f705f1 0x2dee0cf852c96f3 0x3a413c4b7d8a66 0x9e616a831481d3)) (q (w 0x197a075c27501d5 0xbd42994b7f8cd2 0x2e0e1b785349703 0x13f42d8836f0a59) (w 0x2e1e30085f0970b 0x2e261c8839506a5 0x19c25bfcb7f0295 0x217a5c5c2bd056e))))) (q (q (q (q (w 0xc7c312485f87aa 0x2e3e1cb8360971b 0x8ca5c8c6010fa1 0x10dc5af4b938336) (w 0x2e5e29b84be972b 0x2ada5ccc50f1176 0x7342994b9b8282 0x2e7e1fa841e973b)) (q (w 0x19b25d0c0bf0c35 0x68c4f54ba3856a 0x2e96505866c93d7 0x12fa5d3c14711c9) (w 0x8ca5d4c1c5039a 0x2eae17c880f02d2 0x2eb656980070c7d 0xfc25d7c4410b69))) (q (q (w 0x69429a4bb1863e 0x2ed61a683ea9767 0x14ca5dbc0a50c35 0x2c125dcc39b0722) (w 0x1e0c1fe8bbb8072 0x11d456d4bbd87aa 0x2efe00d817695b7 0x10025e0c3950801)) (q (w 0xc44514bc38676 0x2f160a1833b02ea 0x234a5e3c4270a85 0x1ab42244bc9872e) (w 0xd7c224467b8cf6 0x266e21e899a8d5b 0x1bfa5e5c2a90dfd 0x2f3638686fd1236)))) (q (q (q (w 0x1e843b989070e81 0x2b6c3a749078592 0x241a5e7c7470e66 0x241e2b68bcf0552) (w 0x5cc0bb81bf0299 0x2f3e2358bce97a3 0x11ac20080bb120d 0xec0b94907872a)) (q (w 0x47c0c5821e97a7 0x2f5611087ea843f 0x47c0ba81890299 0x2f425ebcbd1157e) (w 0x12ec1cb83610cce 0x2f6e2878ace97b3 0xc4a5e6c2ef1799 0xdd41f54bdd83ca))) (q (q (w 0x2f862cf870c97bf 0x2f5a2cec59d0a85 0x185c310865f0cb6 0x2f9618d836097c7) (w 0xf54200839508d2 0x1cfc3d6874097cf 0x5cc55f817497d3 0x7ac4bd896297d7)) (q (w 0x2b6c39849638a6a 0x2fb6390872f0e52 0x1902340c6810539 0xd825f7c8d3072e) (w 0x11a4235859110be 0x197c25e8bd097e3 0x6fc32086690736 0x2e3a5f9c17302ee)))))) (q (q (q (q (q (w 0x2e2c2ec85db084e 0x7345f74b8f8c42 0x225a5f7c8d30f02 0xbac4524897839a) (w 0x19c25fac57b0a42 0x19845eb4bf78436 0x2fe633b86a10ca6 0x2fee2a1824f17d5)) (q (w 0x1a8c329866717ad 0x24dc39c4bfd8936 0x150c2138bf897ff 0x2fe65f1809517fa) (w 0x1a8c32d842717f5 0x2f4312862106c2 0xcbc1a6833317f2 0x2fe601c837307aa))) (q (q (w 0x2fe25fdc6230181 0xf541fe8783063e 0x6c0fd817697f3 0xcbc4094c01802a) (w 0x2fe41f74c03863e 0xe7a5fcc3d507da 0x9943b687790a9e 0xe7e5f482211236)) (q (w 0xe7c3988a430e41 0xaa43038316873f 0x2fa45c8877897d3 0x1eb43b64b918222) (w 0x1bea5c8cb910ed6 0x18945c74bcd979a 0xce409e8640971f 0x301e1388542980b)))) (q (q (q (w 0x1c325dfc015177d 0x98a604c6fd126e 0x24244e64c0b85ae 0x57c26a49099732) (w 0xb341698196939b 0x263e008898e981b 0x303e008801702ed 0x304e5de8c1183f6)) (q (w 0x1bfa5fdcbfb1339 0x1d9a60acbf91826 0x15542ae85db1262 0x50446f82430c0e) (w 0xaa44c186fd04a2 0xf541fe832d0ada 0x15c43ef48df826e 0x234a498c9810e7e))) (q (q (w 0x24c4222843d17b2 0x5c0b980390142 0x8b45fc8bbd0022 0x24c63c183d507fa) (w 0x1e7c11f88b90619 0x24c412887811302 0x303c0b981e511be 0x2845de8011002e)) (q (w 0xbbc3c18bf907d2 0x186245cc22d182a 0xf541fe88df8072 0x4440d449318f06) (w 0x19b20d4c9830e72 0x4445f441e983d2 0x645dd4bd9883e 0xf543c183eb07fa))))) (q (q (q (q (w 0x22e41168bf9182b 0x45c14882389173 0x5dc1788890982f 0x5400d82370472) (w 0x30660528b509123 0x305c1b98891171d 0xa44515489187de 0x186c310866d133a)) (q (w 0x2fe46098722971f 0x67411c4c1b9172 0x165c1b04c1d822e 0x307e2ed85d9072e) (w 0x1ae44d3c2e5134d 0x127425785071843 0x1ccc2b483330e92 0x19cc60f4c238632))) (q (q (w 0x19ea178c1e705e2 0x17642ed8597072e 0xccc0a68174984b 0xaf43368661069a) (w 0x5364c582f1184a 0x8d408a81171846 0x2ec4988219046e 0x16ac3c183fd0072)) (q (w 0xf541f683ef06e6 0x300c15f87e885e3 0x2f43e581170962 0x1e0c1fe8039042a) (w 0xf541f683ef06e6 0x2f42178c2f10fd3 0x6fc33686611176 0x5cc29d8217033a)))) (q (q (q (w 0x308e11b823902ee 0xbc408c80150f96 0xf541fe803907de 0xe45a842f18f06) (w 0x2943c183d507fa 0x300c5818a9c96a3 0x309e05183d50636 0x262c41d8139171d)) (q (w 0xf541fe80390dfe 0x306c05180a50f06 0xe460d82f11832 0xbc63c183d507fa) (w 0x1bea5c7c01917c5 0x4643f448b99172 0x9b433647e98f96 0x150c44085d90d3e))) (q (q (w 0xccc2b485c50b1e 0x8dc11a81170512 0x181c1fe89310432 0x22061ea83ed086e) (w 0x220408c80151845 0xfbc3c183fd0072 0x176a440c7e907aa 0xccc5e84be38a2e)) (q (w 0x29430c4c1b869a 0x2d444404c238072 0x30ae10a8c269853 0x12c2616c2bf1311) (w 0x2802258c215022e 0x50435185430b1e 0xa2414e819d02e2 0x10dc61684b10466))))))))) (q (q (q (q (q (q (q (q (w 0x30a410a8c2b07d6 0x28c530861b0cfe 0xe43038881014a 0x16ac3c183d507fa) (w 0xbc645c82f105de 0x1c12440c507095d 0x5343a642f185e2 0xdcc3c183fd0072)) (q (w 0x8d41ea83ed07de 0x10f41478bee829b 0x86411a814d1403 0xff408c81171262) (w 0xf541f683ef06e6 0x10f414b8bee829b 0x86410b88910e9a 0xe40a682370472))) (q (q (w 0xfbc1b9878307fa 0x5d20a6c3d507da 0x97c0f28137069a 0x1cfc3cf82d5061a) (w 0x8d41448a0105de 0xff43c180bb0432 0xf541f683ef06e6 0x234c14e4a01829a)) (q (w 0x198433e8bd10976 0x6fc60e866d0c3e 0x8e40b98177042e 0xe408c8015046e) (w 0xf541f7878307fa 0x8dc08b8a0097df 0xbbc5f789310432 0xff401c8c19029a)))) (q (q (q (w 0x19b20a6c78307aa 0x28063c082970582 0x30b425882330e16 0x2f43f480a50c36) (w 0xbc445c814d042a 0xf543c183fd0072 0x198c3be8bd0829b 0xbc631d863f0cf2)) (q (w 0x19b4602866117a1 0xbc4060477d82e6 0x5c1f5894b087e 0xe45de80110032) (w 0x1e0c04883d507fa 0x22e60fa867285e3 0x10fc2ec8c1f0b32 0x5cc1f5897104a2))) (q (q (w 0x4400c8017181e 0x1e0c5fc82f1177a 0xbc60a683d507fa 0x17662cc826d0bb1) (w 0x5d45c581c90bb5 0x1a0c1a68971053a 0x10e44cb869d0c82 0xcbc2ec8441087e)) (q (w 0x45c4988219046a 0xfb41f783fd0232 0x2fbc498497187aa 0x25c411b82191122) (w 0xf541fe803907da 0xff401c8c190f06 0x5c2448c78307aa 0xaec128829d033a))))) (q (q (q (q (w 0x307c21f8b5e9263 0x12c41198a011262 0x298430d867f185a 0x85405e87e9014a) (w 0xff401c82f11122 0x5360a6878307aa 0x7ac0ba81c90a61 0xe408c861885e3)) (q (w 0x545fd81768fd3 0x1fa411b821711be 0x15fc60547e98072 0x85c178866c9123) (w 0x109c21e85430a06 0xccc60183490d4e 0x186c310834d0d9e 0xf5408c81170c4a))) (q (q (w 0x197c60d48df86e6 0xff401c83ef0c2e 0xa72498c78307aa 0x187c3be867d087a) (w 0x5cc0bb8c1d037e 0x8e410b8931002a 0xdcc3f488df046e 0xff401c83ed07de)) (q (w 0x5d23f4c78307aa 0x79c1a683491592 0x1aa4197867691bf 0x1a7a498c3730892) (w 0x237c2a1866d0666 0xa2c1498931084e 0x126a46fc11707aa 0x150c14e867d0666)))) (q (q (q (w 0x25c61ea8427087a 0x280619783331631 0x24c42d78bef8a86 0x14742964bfb86e6) (w 0x1a7c36586d50a06 0x150c0c683330692 0xd7c213843d12e2 0x6361b983d517f6)) (q (w 0xcbc500869d0b39 0x1b5635385428d97 0x8d408b88df0319 0xfbc3f48219046e) (w 0x2fe41ea83fd07da 0x7ac336418d829a 0xddc28147e983ea 0x111421e86a091bf))) (q (q (w 0x7a60f981e892e3 0x2e3a0f9c28f16cd 0x90a5b3c333069a 0x1ab25c7c2211206) (w 0x24461146ad86b6 0x632605c3fd180b 0x24430c4b5196a2 0x2d44609818c983b)) (q (w 0x5345e686fe831b 0x6345a887830176 0x2d463538bc6831b 0xfb41f783731806) (w 0x2f1e19983d5042a 0x2f36407816b06b1 0x1af422482b506de 0xf545818543084e)))))) (q (q (q (q (q (w 0x304e1f486af042a 0x308e0b881390cd9 0x1af2526c1411499 0x30ae2138c2984e2) (w 0x16fe2b485bf095d 0x30be55187e902e1 0x1f2a618c13902e1 0x2f1a619c0a50232)) (q (w 0x250a5e3cc330c42 0x7ec1f582f9069a 0x18941ea82311826 0x2f405f8bc71866) (w 0xa2c4ce8c229287 0x304e10a82330522 0x25c42db8bdf06c1 0x304c11889431336))) (q (q (w 0x188430d862507aa 0x2f405f8bc71866 0x5ac4074943865e 0xdbc13b8bcc97bf) (w 0xfa421384490d7a 0x7040ba44278d5e 0x166c5348139101e 0xfac1a6831b06c2)) (q (w 0x8541ea8117084e 0xd340bb4427865e 0x30ac14e83eb033a 0xf54213823304e2) (w 0x2f941f54271842a 0x150c13889710b26 0x19fc1ea82151606 0x186c3128943065e)))) (q (q (q (w 0x2f405f8bc71866 0x1b60e5806c84e3 0x150a0e5c3750b6d 0x2f643b5442784ee) (w 0x2fe22cdc7470e52 0xf541fe8271177a 0x19fe0c68783029a 0x19fa4a1c53b0b61)) (q (w 0xff41388bf91822 0xf540c6814d0f06 0x1cc43008a24978f 0x1bfc2cd81071722) (w 0xfd41f38587178e 0xfac21b8c0f03ca 0x9c45fc867f0032 0x6340a6878307fa))) (q (q (w 0x165445c459b87aa 0x10f434f83610a86 0xed41b7859b12e2 0xfac607832f06b2) (w 0x93c0a081390032 0x19fc00b801102e6 0x5341fe827117f2 0x6361ea818d0f06)) (q (w 0x8d2127ca9107d5 0x300c10c86cb180e 0xfbc138c3d51402 0x10e421f899714c2) (w 0xe4127832f07aa 0x166e1ea878307fa 0xff42cd8441049d 0x5360c6814d07aa))))) (q (q (q (q (w 0xfa45de80111251 0x5360c6814d17f2 0xf541f58a9107f9 0x9c20a6c14d031a) (w 0xcd4601418d866a 0x25cc39c424f8636 0x166e01a8bd284e3 0x100401b803102e5)) (q (w 0x7e4080459b8b36 0x8c45c582f905f6 0x15fc37e41f9822e 0x14d4241867a8cff) (w 0x10a460b83730d9a 0x7ec5dc83ed07de 0x28961ba85349173 0x2a4633d83771705))) (q (q (w 0x1bf2138c2710ed9 0x9c43868b8395b6 0x1c142fc870c84e3 0x2a42138c45d04e2) (w 0x1c2a548cbb90846 0x28941b0427184e2 0xdd43664a25927e 0x8c417f84870a6a)) (q (w 0x2894530859b022e 0xf5445c81fb1772 0x8c42cd4bbd88be 0x265c2428a6105fe) (w 0x7ec5dc8bbd07d6 0xbe25dec3d51172 0x174c1ba86cd0522 0x7ec5dc8a350a6a)))) (q (q (q (w 0x29840fc859a978f 0xdb41b0869d0ca2 0x9c41f58469178e 0x2ee445c8bbd1522) (w 0x9c60a683d503f6 0x22e62bf82d712b1 0x25625dec6070ed9 0x17e43a3467f8cfe)) (q (w 0x2ef43a74bc78bf6 0x22bc3994bbd978e 0x1cca5e6c59f0bf6 0xb2433f4bd392e6) (w 0x17ec37f467f97a6 0x1c2c22e870d0cfe 0xd5a5ecc271029a 0xdcc33d4bf980a6))) (q (q (w 0xf541f683ef180f 0x308e232846908d6 0x5324a0c5071281 0x2b62611cbd91846) (w 0x5d42a181eb0b32 0x14c01b8117045e 0x93c53084010b36 0x11a41ea8aab06c2)) (q (w 0x30ae05180a508d6 0x41c13c8607083d 0x14d413cc1e50dfa 0xf9c615836d06ea) (w 0x9e45484c2b87ea 0x308c37f8c2b07d6 0xf541fa83e70b0e 0x2f640a6846504e2))))))) (q (q (q (q (q (q (w 0x12bc0d7830c84f3 0xfbc11a83190512 0x18448f81749847 0x308c05080e7009e) (w 0x1534114800f0262 0x160c35c82630426 0x10c0ed8163093a 0xb5412f80f7026e)) (q (w 0x1d3439f80cd0f3e 0x9c45ec846504f2 0x84e0a6845d07aa 0x184a138c6190801) (w 0x24c43548401017a 0x25a13cc3730892 0x2f42004097817a 0x2c1c30d818d123f))) (q (q (w 0x10a41b9827908ca 0x29bc61983ed07de 0xd5a0c6c3d5042a 0xe541c882b517be) (w 0x10ac35d846d0d7a 0x2934351854303f2 0x18845308c13022e 0x28c30986490c36)) (q (w 0xf5410a8a6f031a 0x9dc35e41f99866 0x203c26186a30a86 0x30a42a14277842a) (w 0x5040b586a30466 0xe441cd835704ee 0x1aec10a846d072a 0x9e62b484ac84ef)))) (q (q (q (w 0x1de43a68b870ed5 0x2a8c119811504f2 0xacc2868513058e 0x50458f84f90986) (w 0x2c0c24c86a70966 0x117413b842b0a86 0x1c345862114c2 0xf5410a83190146)) (q (w 0x2c7c2e984c284f3 0x11ac5f2468b8282 0x9e6530827908d2 0x9de53083d504ed) (w 0x50435ec5d11515 0xd4a526c25704aa 0xdbc13b8a4d07f6 0x9e41f584230892))) (q (q (w 0x2984357858703f2 0x29bc619814d031a 0x7e610983d5042a 0x265c13bc31b07d5) (w 0x186c0fc8463160e 0x5340c680a314c2 0xf5410a8a6f1866 0x15ec383418d8426)) (q (w 0x84e2cf85ef03f3 0x79c13ccbb906c1 0x46460b86c90c4a 0x112611a82190472) (w 0x1904029899d1351 0xe6c51a46c98d3a 0x112436489a98722 0xa4c60b8235042e))))) (q (q (q (q (w 0x86460182708893 0x232c261427187aa 0x1a7c358813d08da 0x4f635086790c82) (w 0x1a8c261816b06ad 0x5bc0b581ce8d93 0x1a3433982c506ae 0xe741cd846b0d92)) (q (w 0x2fec2a1813d0722 0x8d408b828f0b5e 0x11242208271046e 0xfbc21483ed088a) (w 0x7ac0ba427187aa 0x4ee32080530276 0xe44200803106ad 0x4ec224c395073b))) (q (q (w 0x2a2e2cd8117042e 0xa3c5fd839d0275 0x166c08b8a8b046a 0xfb4222844104e2) (w 0x4ee1ea83ef0852 0xa5c0df877d17e5 0x5cc0bb853f042e 0x46400a82370472)) (q (w 0x10a4222813b0002 0x4ee1ea83ed07de 0x197c30c8c1b0801 0xf54117859b0c2e) (w 0x2f02138c0a3014a 0x166c30d89710c32 0xe7605180a507aa 0xf54117827107d6)))) (q (q (q (w 0xdd413c422f8276 0x25f44ce899b0b6e 0x10ac2a142718526 0x10041278b0304f3) (w 0xf5405180a50c32 0x15fc16b85ee8efb 0x4ec117877c9517 0x2e1e2248ab28efb)) (q (w 0x1fdc4cd81cb07aa 0xfa43be859b0462 0x5340c6813b07aa 0x2f7e029885097b3) (w 0x6343be8bd9066a 0x304200477d829a 0xd8431f8bd9872a 0x2941ea8a61000e))) (q (q (w 0x14c1aa4be58146 0x2e2c2364bf3866a 0x19e435881fb05f2 0x111421184410d3a) (w 0x249a60dc9a91827 0x150c34f81430676 0x19e4358846d0b22 0x108c22083d512e2)) (q (w 0xb14074433b888a 0x1a7c34486450cda 0x14b40f585ad0a86 0xc401b81750986) (w 0xe441cd846b0802 0x2f9460d833b072a 0x11141ce81170462 0x8bc3be83eb0846)))))) (q (q (q (q (q (w 0x6340a6813b0146 0x189436440e987aa 0x4f405e83910736 0x16bc5fd85430802) (w 0x11042228117051e 0xfbc3e58429046a 0x8545378c3307da 0x2e244b8413b87aa)) (q (w 0x4ec051861b07d2 0x30cc1ea821514de 0x5041188c2e845f 0x10ac2a186a31336) (w 0x298461980a30c36 0xf5410a8a6f0276 0x7a46188670858b 0x16dc07f8231051e))) (q (q (w 0xdb41ba849114d6 0x1aec10a836108da 0x8cc0b78bb883d3 0x7040b8433b842a) (w 0xa5c3388139101e 0x150c2ca833b0462 0xe6c1ab88d10d46 0xb140f483950722)) (q (w 0x192411783eb04e2 0x184c310861b17e2 0x53409d80a314c2 0x8545378c33031a) (w 0x2f5a074c0e907aa 0x4ee20088fd069a 0xc7c0c6c625012a 0x1a741b0865b0cca)))) (q (q (q (w 0xfb41f783730852 0x198c5e841e987aa 0x186431f801b002a 0x100425e80950182) (w 0x14fc0f483950736 0x87a0f4c3d507de 0xe445fc421f8cb6 0x166c10f869d072a)) (q (w 0xdcc0f480050002 0xf541f683ef0852 0x2aca0f4c0e9029a 0x7ec548421f86e6) (w 0x87e4d4821e845f 0x9c62e7850f0da9 0x1b34162c1a302ed 0x9c451a852f06a2))) (q (q (w 0x87c235869d03f6 0xdcc0a6842903d2 0x7a61ea83ed07de 0x14c5f580370801) (w 0x1a7432d8335043f 0xfb219dc0010892 0xf541f78429180e 0x16b602189d0873b)) (q (w 0xe7a1cec39d0299 0x241c5e784c3026e 0x10045f68aaf0176 0xe741ca839b08d6) (w 0xf541f6843703d2 0x24320f4c0e9029a 0x15fc1cecacf05d2 0xe7e39887210b3e))))) (q (q (q (q (w 0x19fa2d7c1fb14fd 0x2b3c28685af179a 0xe7c2b6870d0b3e 0xfb42418485087e) (w 0x117c231845d07aa 0x5340f48465155e 0x1fcc48c41e981d2 0x15c411087a71112)) (q (w 0xe7e397873f0ef2 0x24432d86650275 0x18645b384008277 0x2ffa322c01907aa) (w 0x2544073467f9706 0x1db408480cd1492 0x2fb40fd867f0e82 0x2a2a33fc0a1073e))) (q (q (w 0x1cc439087230b3e 0x1ccc5c7874e8d13 0x2ef4344856d0352 0x28422e839f0cfe) (w 0x1a7409d86448cff 0xf5400c831b0676 0x4ec54883ea8277 0x11ac23483d503f6)) (q (w 0xea403d46898cfe 0x97c07b83150102 0x33430380e7092e 0x1c8439187e505aa) (w 0x6a437f407b8e52 0x4ec1f5843700f6 0x28422e83d50d12 0x1ee33f846b08d2)))) (q (q (q (w 0x160c09d891d0ee1 0x424073804f1062 0x1cfc3b58571019a 0x11a4235807b0e5e) (w 0x3a40a680a10cfe 0x4ec1f5407b83d2 0x1c8c2868a350906 0x15fc17489590bea)) (q (w 0xf5439887210b3e 0x117c232846308ba 0x117c231813a8103 0x1c342cf85ae8353) (w 0x6a41f58483090a 0x2042b6846507aa 0xea649b874e8353 0x17ec18845af9306))) (q (q (w 0x1d0416482a9020e 0x2040d485af0e66 0x119455784650142 0x3a40a681e900f6) (w 0x125c49685c080f7 0x1cc42cf85f903f6 0x19ea040c5690e52 0x1174084808108d6)) (q (w 0xdcc2148729086e 0x2061ea83ed07de 0x1b8c0d4c50d11a1 0xb742bd85f10e56) (w 0x7a6303859f1596 0x100412a8a011659 0xd8431280bd043a 0xc7c0f4873108d6)))))))) (q (q (q (q (q (q (q (w 0x1ca419d80810e46 0xfbc1b9842908ba 0x2a82040c3d507da 0x16be40e857b0a42) (w 0x251233fc9a91565 0x30043124689817a 0x1a24235833b06c2 0x1d22364c67f0576)) (q (w 0x15b43d687ab0b5e 0x22dc28283cc8b5f 0x42415484970b8e 0x1d1a1e6c5af0e9e) (w 0x23441e6876d0f5a 0x2acc1c783950736 0x1a221e6c45d177a 0x2e3436ac21d165a))) (q (q (w 0x5ca3bec3d50d4e 0x2adc312801b002a 0x22dc0a0877c916f 0x241e34e83610efb) (w 0xf3423583d50676 0x10dc21480810d92 0xf541f683ef06e6 0xc440ea87a48103)) (q (w 0x18045c882dd0fb2 0x100405d8a350e9a 0x2acc1ca83910736 0x7563b581090ef2) (w 0xcec0ea846b120d 0x10dc1b980810e5e 0xf541f683ef0852 0x7ec6078aba8103)))) (q (q (q (w 0xf36008835883ab 0x1db43a781110109 0x1ac1884085977a 0xd45f546c98222) (w 0x185c05f813f0802 0x141c09a49078caa 0x247607486fa9233 0x249e12c813f03a9)) (q (w 0x29e2496c1fb0a69 0x75434487070566 0x23f419a859f0bf2 0x13ec5b1494587aa) (w 0x25460fd853502ee 0x260e3b98959893a 0x260c4a289590ecd 0xfec1a488fd069a))) (q (q (w 0x251618c856d07aa 0x17c24acc09103a9 0x1304286853f0f82 0x13e24c1c14111a2) (w 0x26a625784ab093a 0x256620080bf12b1 0x3a40a683d5128a 0x114c2268368928b)) (q (w 0x1ec4a28080889b 0x114e48e814d01d2 0xf54117c22f07d5 0x1892229c14d08a6) (w 0x1a245f38259027e 0x247600c8ac70576 0x752493c2bb124d 0xaec3448927017e))))) (q (q (q (q (w 0xd344a841d58102 0xc6439785710692 0x23f43b84927893a 0x25641ea83fb124e) (w 0x2040ea845307aa 0x8bc0a680e900f6 0x14c20eac14d07aa 0x2ae433687e9058a)) (q (w 0x150c5f5821b0272 0x186c30986a30ca6 0xcd41a4834d0c4a 0x1ac4369846d0856) (w 0x1cc2117c3d5120e 0xacc1094085810a 0x6422e822f0d12 0x23f40508085177a))) (q (q (w 0x1002117c3d507f6 0xf5411782c5958e 0x7a4391422f8032 0x7a422685ae83d3) (w 0xe3c1ca8983083e 0xf9c5de8085045e 0x7a6050845d07ea 0x1fa434e85010a5d)) (q (w 0xafc353869f0cda 0x1a2436a81390ba6 0x11a41ea824f156e 0x161c04081e908d6) (w 0x84c16e86fe845f 0x2840428bbd08ba 0x75403d814d0102 0x84e0b380e90b56)))) (q (q (q (w 0x4434682f1058d 0xddc1b786bb0436 0x11b412c82571576 0x23941ca83fb1566) (w 0x84c0a08983156e 0x2140f483eb0846 0x11742c383d5177a 0x1ec04080a103aa)) (q (w 0x59c0a680e90b56 0x7a61b783cc810b 0x10042d5867b158e 0x11ac23480e90102) (w 0x1ec1f5814d010a 0x84e1ea81670b56 0x2fcc33d81e91575 0xfac042846b08d2))) (q (q (w 0x16ac03d808107aa 0x7a60b3814d01d2 0xd640b6816b034d 0xdbc34186730536) (w 0x4e415f837906ee 0x2adc344867b149a 0x2040ea81e90126 0x214235846901d2)) (q (w 0xf542d5807b07d6 0x59c0a6821307f6 0x9c410d87e8834f 0xdb41ba852d0a6a) (w 0x189430d862106c2 0x8bc2008091017e 0x2041ea81a70032 0x16ac0ea80e900f6)))))) (q (q (q (q (q (w 0x534042846b08d2 0x263c55d408582ce 0x50455b88e5034f 0x534040808503d3) (w 0x59c2d5807b01d2 0x117c2318b0c810b 0x84e00c814d010a 0x2fc117c24f0801)) (q (w 0x16ac03d83d50426 0x59c0a6808508be 0x9c64c385428427 0xc6c50084270d95) (w 0x2f404986890802 0x16ac03d83d50426 0x534042845f08ca 0x16ac567421382ce))) (q (q (w 0x2adc4c780a68537 0x50455c829a85e3 0x1b6431782f10537 0x120c21f869d0cee) (w 0x3a41ea821307d6 0x119423185ab00f6 0x59c0a6808508be 0x1b6414d88b68427)) (q (w 0x10fc34e833b132e 0x84c1f683ef0906 0x16ac03d80e907aa 0x21422f846508c6) (w 0x2aea042c167029a 0x9c434442138032 0x22dc31281390126 0x1a7c19d868d0032)))) (q (q (q (w 0x11942318361160e 0x5341ea831b08be 0x47a138c16701d2 0x4ea14dc6350cb2) (w 0x117c23180e904e2 0x47a138c167029a 0x28ec385411f8346 0x9c604283d504e2)) (q (w 0x126c2a1826f0cd5 0x266c08f86530cb2 0x1ec09d842b16de 0x11242cd80050032) (w 0xf540b3814d01d2 0x150c1a68bfc884f 0x191404880930802 0x640b380e907aa))) (q (q (w 0x3a40a6813b0856 0x2f02224c42702ce 0x5342138449183a 0x87a213c3d50032) (w 0x18d433b8659072a 0x1400080a70c5e 0x28044fd8ab2843f 0x2aec2008093072a)) (q (w 0x188c5ec4449983a 0x2f4432f86650cf2 0x11240018011002e 0x7ac29a4449843e) (w 0x1122229c52d0a3a 0x109c1f58423088a 0x53407483d500f6 0x100224dc27102ce))))) (q (q (q (q (w 0xf54298c0bf066a 0xb1c13685b48b5f 0x10ac2a186a30d1a 0x69452b42c79566) (w 0xb1c23487f71072 0x24c55b86890272 0x10041ca85af1576 0x3a40a683d5158e)) (q (w 0xfa424d827102ce 0x14843d242c78032 0x180416e85f10622 0x189434f86d48b5f) (w 0x11ac19d83610d42 0x1e7c2d7877908d2 0x1cbc3a687710ed6 0x117407483d5058e))) (q (q (w 0x9c40428167029a 0xb1e18d80190936 0x1b2418a81d70f49 0x1de2322c6010222) (w 0x1dc43b5879f0b5e 0x2acc222872f0e9a 0x2b622d7c42308ba 0x2aec10d8c0f03ea)) (q (w 0x4fc09c86d50a86 0x25c431c82f10d3e 0xf545f88591088a 0x19ae0b3814d01d2) (w 0x3a40a685af0e16 0xfac138808502ce 0x9c61ea849b058e 0xe541c882c706a5)))) (q (q (q (w 0x25a2138c14d04e2 0x24405342c78b2a 0x641b0863911fa 0x2f1432c8abe8937) (w 0x29c55d86350b36 0x16be0b380e907aa 0x126c1b6837512c5 0x3a41ea84411476)) (q (w 0x53422f846304e2 0x7a403d463582ce 0x9c40b380e90c6a 0xea61d4873283d3) (w 0x17c431aca6d01ed 0x33417486010cb3 0x1c8439187e50e62 0x23744f446838e52))) (q (q (w 0x1b56110857f05ae 0x17c246ec1110e09 0x180446e806b0c8a 0x1a0c37f870d0e0a) (w 0x1e94066891280d7 0x288c15986fd0fbe 0x191637f81070ae2 0x39c02786e306a9)) (q (w 0x191439087e5019a 0x1ac234846b0276 0x59c0a6845d01d2 0x7a413884b30142) (w 0x191605d88fc80d7 0x3a40d3468381ce 0x50455b88e502ce 0x1a0a035c06b04e2))))))) (q (q (q (q (q (q (w 0x184c3298beb009e 0x50455b898f11ca 0x7a4035807b0f3e 0x3a41ea80a104e2) (w 0x5ca035c08502ce 0x132c073408593da 0x8420f4c8dd034f 0x78c1888075054e)) (q (w 0x180416e87d90fa2 0x2ac382870d001e 0x100405d81e90162 0x10a455983950722) (w 0x2a3446e8445029a 0x1bfc0b383d507da 0x59c07486fb00d6 0x50455c8ace83d3))) (q (q (w 0x1a7445b82718db2 0x120c21f89970676 0x118c22f83ed07de 0xf540f4807b0102) (w 0x1ac0b380e9029a 0x98c2d680f683d3 0x88406682d504be 0x41c0b386fd0b5b)) (q (w 0xcec3be46838df6 0x3a41ea8bf10d3a 0x59c0a6846b08d2 0xfbc34186d9888a) (w 0x117407483d50f2e 0x5340f486ff00d6 0x20403d468382ce 0x1ac0f484650d06)))) (q (q (q (w 0x1ae0b380e9029a 0x117c23180e90275 0xf5451d8167029a 0x4ee5cd85ae8103) (w 0x1a2412c813f0425 0x5dc08f85b683d3 0x195c4ce834d052a 0x118c583869d0c82)) (q (w 0x16da109c97d08be 0xdb41ba849105e6 0x10040f482b90426 0x28ec00c8081158e) (w 0x3a40a683d50882 0x29a040c06b02ce 0x84e002859b0536 0x109c2d7809111f9))) (q (q (w 0xa6e1ea83eb0032 0xd3620083951565 0x20407483d5160a 0x11140b3814d0846) (w 0x108c222821f1822 0x3a40a683d50536 0x5c214dc06b02ce 0x9e4236442784a2)) (q (w 0x63c33686b50d3e 0x2aec0498ab70272 0x2b1c20083950426 0x16dc1ba8ab2831f) (w 0x2040c782951336 0x10041ca813b12fa 0x3a41f58019158e 0x5341ea806b0536))))) (q (q (q (q (w 0x2b1c1a6413b82ce 0xa6c04080e907aa 0x11140b3814d0846 0x2cac336413b8276) (w 0x1ac608813a831f 0x87c58288fc8277 0x2042c8885f0892 0x4ec1ea80e908d2)) (q (w 0x1ac6088167029a 0x25d433583ea8103 0x4ec2358081123a 0x59c074814d07aa) (w 0x164080408180d6 0x534214867e8277 0x2041f68445151a 0xfba109c06b07aa))) (q (q (w 0xf5403580811802 0xa3414a813c843f 0xbfc09d8176827b 0x304c2d981f10346) (w 0x6342a18a01027a 0x2fc432e86670ca2 0x87c109846b0b22 0x10a41f780e90676)) (q (w 0xfb42228a8d029a 0x59c03583d50102 0x4f615c86708277 0x10a41f786d90cfd) (w 0xf541f68445151a 0x534040806b0276 0x93c04986ca8103 0x7a415a840108ca)))) (q (q (q (w 0xfb41f58019158e 0x7540a6845f07aa 0x59c040807b01d2 0xdd4496413b80d6) (w 0xf541f5813b06da 0x1a74138413b80d6 0xfbc19d88b6831b 0x265c31c818d05e2)) (q (w 0x117c09d8483087e 0x1ec0ea846308ca 0x5341ea806b0102 0x5d2035c16701d2) (w 0x295c559407b8062 0x17e414283a08103 0xa843e440e98442 0xb7430083150622))) (q (q (w 0x53610a8a6e8277 0xa9c168418d94c2 0x7a618a831703ab 0x81c3d282d10621) (w 0x16da0f4c1e90406 0x15c41448245003e 0xb4200fca030252 0x84e1888317040e)) (q (w 0xd5a10fc481083d 0x1ac37c427180a2 0xa6e5358afc84f3 0x3fa178c3e7083d) (w 0x66c51241ef83de 0x5341198a6115fa 0x28c03583d5042a 0xfd424082f08677)))))) (q (q (q (q (q (w 0x1804382434d8b0e 0x2ec0d343a18426 0x2acc1ca83910802 0x16d42db842b06ea) (w 0xf541d0828907d6 0x2841a688dd0e16 0x69e3cb870d04f2 0x3341d0c2e9106d)) (q (w 0x1ed42ac85ee8893 0x166e2bf80cd05d2 0x7be32681ef0cd9 0x1ed450785f301ed) (w 0x15fc54b80cd05d2 0x51428984c28b5f 0x1bfa2f9cb030d4e 0xd7423641a7834e))) (q (q (w 0xa8c3e4465186b6 0x41c109c7d10426 0x1f2418a466b8bf6 0x84e2fd82128cff) (w 0x69e0d3866b04f1 0x2a3c50487c90fb5 0xbc2341c5fb0552 0x1f22178c58707ea)) (q (w 0x1f2236ccbe9151e 0xb3618b8311059a 0xa8c49587c911b5 0x69c38642cd859a) (w 0x1df61758196834f 0x15b41758a1d1279 0x17ba3cfca03103a 0x3da3ecc57f05c2)))) (q (q (q (w 0x1de0658077015e 0x1bfa057c5070f79 0x15143e241a7834e 0x6361ea818c8f8b) (w 0xbf430d80bf12ed 0x19c23edc2b90d12 0x85414d47df93ee 0x20de149814d0146)) (q (w 0x12aa3efc97d0fbd 0x16d427d853b16a6 0x236e3ed87de916f 0x52a46ec97f14b5) (w 0x1a2455b82b90936 0x18cc33080a7000a 0x6422f8463160e 0x12042c3861091cb))) (q (q (w 0x282a483c1a705de 0x14ec583823314d6 0xa4c2db85b506ea 0xbea489c71d0e1e) (w 0xa4c3ef82ff0382 0x249e390873f123b 0x6343ed87df0e5d 0xf541f58019124e)) (q (w 0x271439547db8f2e 0x1ecc431813702ae 0x15fc39780cd05d2 0x1f7c48e870a8fbf) (w 0x2c1c1b0869d0fb6 0x118c22e836d090e 0x1e5c00c891308be 0x1f6e03583d507d6))))) (q (q (q (w 0xd8437e818d11c9 0xf541f5845f08c6 0x249e14985b690c7 0x1e424a2c7210e7e) (w 0x1e4642f85b705e6 0xdd400c872f158e 0x30224a8c3d507d6 0xf541f5806b11ca)) (q (w 0x239611681a70f2e 0x1e424acc01f0e7d 0x1e461ea83eb06ea 0xf541f5831b11c9) (w 0x258e29d823291cb 0x1bd450780bb045d 0x25144a880a3124e 0x124407e886306ea))) (q (w 0x244c050845f0fb6 0xfac3cb801911ca 0x166c03581a707aa 0xcea117c90708ba) (w 0xcee0c68a2505ee 0xfac18c80a1003d 0x7e3bc871f07aa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,103366240837765),(15,5152356015815866450788696126193685),(17,66800826099900788803485832),(19,1121499673590669445),(31,9076843046387410083975),(34,126457663250575),(37,131404995559591),(53,544992735355641897),(54,1216014784571498502),(59,8191336267255999774855),(61,3837138962656239214599),(64,237713202851774116047855476780),(66,57430728615622984956411912),(68,62871669684270893737582734),(75,26297162090371741957390355),(76,981902380739747991),(77,100067639189659),(79,959366236768223379),(87,9445881522748866920621),(91,117110136283270),(92,116560313360519),(109,9076838537839242788999),(116,77078356066365883635130549),(117,155037179830299),(121,563017029805056045),(124,67103426624814250410000526),(134,1153045212618424492),(143,1315111018065862660),(157,9408852893623049855136),(158,14905261980171605827628),(166,391858251249393671),(176,609136625549358428175966994566),(188,58337681405923517195878537),(198,15089828512194930057237),(199,36876001003364285214474284),(211,311997463743309831686675144768),(212,8818012098223959105577),(214,5192923322692747399739050514710672),(227,30239925592079),(229,563000536124137532),(234,1148524020670898357),(241,140750441848977),(244,9445881489759290073248),(247,14610109568643242491937),(249,68723436593188),(252,17114783846),(258,106115355779217),(261,69825498669118),(265,1148557006153785504),(271,136353804877921),(279,42374253844861777413074525289292947541),(287,103366241058964),(292,1148557006153900192),(294,38388006895682650913808439),(295,3320805793169309999122),(303,104465886920854),(307,1107989974220185750),(312,468418346409402375),(315,50583239802957),(316,756671264831758421),(320,9187550532977523703905),(321,77380587633871626241040558),(322,9408979012007419617453),(332,2361457992901419450412),(333,309512817329044212311671324678),(335,4575067281746565644332),(344,1135037411111706810),(354,26297162157928486891855876),(355,563003834994483255),(356,106115690905654),(358,9445872482560169549984),(359,12953575596),(360,140200686117036),(365,1040432131183132807),(368,140200551833772),(374,628940642424331266672850813070),(376,123153423196245),(384,1139534413736370321),(413,11053765903109790856375539433099851025700964540437),(422,66526963753045),(432,224306412503116),(445,9003056067343659180238),(447,571992890495352870),(452,9445872513900344737965),(453,117110941851817),(460,8523538511),(462,347129557624247974542355485007525714706508),(463,9297825615172019339316),(464,1148518521837527190),(465,53332488495121),(468,864790642713690166),(486,468418346275217413),(487,15034097808),(488,1071984270166769830),(515,75264709141079201391853694),(531,31434395847458016482066455),(532,52232909922324),(538,9335052421375286984858),(548,140200014872745),(550,139103322218702),(553,906210193905181372408134221865),(556,138553499295956),(557,53332622442513),(567,4649007398023202455628),(583,100616454529047),(589,2089311044680355616084878648836117),(591,76473782561665268489617573),(597,129757942939812),(600,2576009637333004807194080471728132),(603,4095641109555126394930),(610,131407277514886),(613,75323526479942),(617,9408979025203169960124),(619,68725181653069),(664,47834259185671),(681,118211661512887),(717,140754602934455),(718,1000293637481139055464473378866),(720,106112939622536),(726,8191223664072585445536),(727,9408839377325804224660),(732,57177356419089),(734,77682818922115706425475220),(735,9335070436322008604836),(739,1153060608667254972),(741,3837386676579804168214),(748,69825297096763),(751,77682892848727232232439986),(757,77380661420850670529659086),(760,1153061708313116862),(761,8194351001327570362138974526758933),(766,136901949841586),(777,213856219611140),(778,73753035303646262333161492),(779,216055242866692),(780,243207025469734916),(781,218254266122244),(782,136905037242564),(783,213858904293420),(784,222652312633348),(785,3318039),(786,224851335888900),(787,76171329691788977974313096),(792,3219733),(793,3252501),(794,8818579617206003564694),(795,3318037),(796,3350805),(798,3252503),(800,3320765255823988736044),(801,3350807),(802,83020040822866),(803,3350811),(807,3318049),(808,1576329145255452749),(810,3219749),(811,3252517),(812,77380661330763831890411670),(814,3350821),(816,3252519),(817,3285287),(819,3350823),(820,216057927548972),(821,140204712665257),(822,217707194990636),(823,14499402080404399087634),(824,222105241501740),(825,224854020571180),(827,213861052039244),(828,216060075294796),(829,4575224926977527496780),(831,9445602264933461205152),(832,4575080794195117850668),(833,1148557006153883817),(834,3187007),(836,47832917008403),(837,314468205850253729818286137385),(838,3350847),(839,1153060604975915181),(841,3219781),(842,3252549),(844,3252551),(845,179771359150084),(846,222657145061452),(847,26643054691),(848,217709342736460),(849,27381252195),(850,26374619235),(851,27112816739),(854,1567320846489067599),(859,3318111),(860,1040435979809554582),(862,123315119533106292343693362),(863,3187055),(864,3219821),(865,4563738641),(866,138542827675701),(868,77380661308229890700910740),(869,2555890646393894291860466189156402),(870,4575283472122610548780),(872,8560329705973257527462),(874,633902377621486702610177392800),(875,8560329705973257527465),(876,9335065917328211648672),(878,77380587633871627382128813),(879,12148088979),(880,1148518522240204950),(881,1035926876180766772),(882,53330676531217),(914,100616052572296),(915,2039894),(945,9003056067342384013476),(954,1157494381789249600),(957,56631157776466),(958,140200551858348),(959,1035927977974374454),(960,69827377741886),(961,51682885672982),(962,563009333223923780),(963,69825297276990),(964,56631157776406),(965,1121500773102297238),(966,1071984270166614182),(967,69827176489022),(968,2535529007720960182887612149932054),(969,34088551882774),(970,9445881522748330311893),(971,50583374045204),(972,12147925126),(973,77078245480481981489201327),(974,1237124),(975,77380661434346622716027028),(976,9408979022452780179644),(977,51682885673030),(978,106115557138606),(979,99517748904069),(980,1148524018187550862),(981,9408979022453115945148),(982,1148557007965921461),(983,106115154387079),(984,544996034964226096),(985,140200014823574),(986,140200014921878),(987,7084351447509968093238),(988,572017632124526614),(989,572017632124526662),(990,9445881522748867313852),(991,572024229194113079),(992,105007051849766),(993,9999908916),(994,135802303979668),(995,387322213545590788),(996,106115355779241),(997,30240126828564),(998,2039892),(999,1098995419684708499),(1000,140754602696880),(1001,1148522370866495638),(1002,855784545856962695),(1003,1139538264241840292),(1004,9445881521098123042988),(1006,1108020210789826710),(1007,42374254082565006110300928146957410356),(1008,105015844151461),(1009,1148557009912496360),(1010,810736450055700532),(1011,47834460618772),(1012,217707195015209),(1013,1148518522240155798),(1014,8560158544446727987336),(1015,572008835561537558),(1016,100615448477828),(1017,12282159236),(1018,9076897086833086128283),(1019,69827377725500),(1020,9482747966750613733440),(1021,572025878327337013),(1022,32989040255012),(1023,138554371514540),(1024,628941247698974383220416757902),(1025,563000534983155732),(1026,45633759518740),(1027,572010484829167686),(1028,6510329888),(1029,69825498636320),(1030,38387195238940657437827113),(1031,34088551882790),(1032,9445881522749001547998),(1033,3320765255821304053764),(1034,2140029502323630850052),(1035,3320792278522472734724),(1036,9298258019017209512132),(1037,9298226493818341236872),(1038,139100905971886),(1039,130299107868720),(1040,68727664451629),(1041,130300517498940),(1042,91812912316438),(1043,9298203972522273767557),(1044,292766963879641105),(1045,1139538264241578148),(1046,138551351550127),(1047,81919790981188),(1048,9076897063191639670932),(1049,75566866777478066511241399),(1050,1107991623487602838),(1051,20771053631250106002682759470681227285),(1052,69827377856604),(1053,571992890495377446),(1054,6510329948),(1055,14966071388),(1056,122601385640006),(1057,69822679752751),(1058,35738154770464),(1059,6510313504),(1060,140754200477928),(1061,562985691106377760),(1062,140204578291884),(1063,35736879677448),(1064,53331011903496),(1065,30240126844950),(1066,68727664549933),(1067,4686036011750017957937),(1068,1153058410315186357),(1069,414377898519330836),(1070,73753035303646265017598037),(1071,563017029469773901),(1072,9076653868811292082326),(1074,1098981675453816996),(1075,1148553160883421371),(1076,1040433780048076967),(1077,9002857884217083330694),(1078,92918531563654),(1079,1098981675453817005),(1080,130306356584580),(1081,32989040254996),(1082,562985691240636436),(1083,563003285440167968),(1084,68725986992160),(1085,57181114777668),(1086,4058752127206357917734),(1087,563009333223923732),(1088,9335151503864080212132),(1089,68725651431484),(1090,563000536661000252),(1091,9003056067342383816868),(1092,1098977826827509908),(1093,9335178535359059820717),(1094,1044959372659425413),(1095,9445881518350417797303),(1096,1148524020133937302),(1097,436895898602676292),(1098,9408965512754617868478),(1099,274849892430330134443007098934),(1100,79171347292193),(1101,495453140528291910),(1102,66527701630993),(1103,4058752127208035762198),(1104,9445602264933125587089),(1105,47834460635158),(1106,9445881522749001547966),(1107,105007051751446),(1108,633901773896676369313228562610),(1109,1121531010141839510),(1110,9445881489759759761553),(1111,1148555359906676919),(1112,1148555909729329329),(1113,98410317651988),(1114,75566940623001156706558099),(1115,70124929224335269256724533),(1116,1148557008100139191),(1117,69827176489054),(1118,136904701427878),(1119,77077544414117043620905126),(1120,77380070868302693309612176),(1121,140754200461543),(1122,9445881521099733999806),(1123,1107994922022486151),(1124,139654017376430),(1125,38387490413869084560539692),(1126,468430992404308006),(1127,1071984270166646959),(1128,4058752127206894788649),(1129,69827377872990),(1130,9076870067985174544455),(1131,9076838540034976899143),(1132,57179168186376),(1133,8195076442048793898928589091635204),(1134,727940178971584252433408524311),(1135,1639378441399410732),(1136,4949452701289053749914950640992326),(1137,1040435979809603759),(1139,4990022472863264745527480802885670),(1140,532369531816794499237045960839),(1141,1148524020133937318),(1142,9408979019154983493822),(1143,69827377815646),(1144,614092617205154558101236809894),(1145,124807187701924),(1146,9408884439714182512806),(1147,124806717800596),(1148,468418346275381265),(1149,1099002564899086405),(1150,56630687973398),(1151,572014334193623078),(1152,1108016912255041711),(1153,9445881522745175892149),(1154,1107986125795221654),(1156,6752183940747769995358),(1157,572016533284118576),(1158,9408965512753543889007),(1159,12148162693),(1160,1035933473250533440),(1161,343034536893896134274706743554657862615044),(1162,999899734335553686),(1163,9445602261084432236694),(1164,9335119953376042066052),(1165,1148524020133961878),(1166,14905532212092636405792),(1167,391858252256043027),(1168,954842291477291049),(1169,3136320334185749331972),(1170,1121500773102297223),(1171,563009333223759925),(1172,57181114761224),(1173,139101174472878),(1174,486445939729899561),(1175,572013783363805225),(1176,37480242601799905857560645),(1177,106115154362518),(1178,69827377872958),(1179,17114259637),(1180,9445881518899099713708),(1181,9076766473646993752159),(1182,9445881522749001416894),(1183,224306882363473),(1184,9335151500565008507053),(1185,68726725247027),(1186,76169042061271781012414518),(1187,1108003718786638002),(1188,118210453495989),(1189,53332421550148),(1190,140204712845505),(1191,45633893752854),(1193,3837386691973973729321),(1194,572013784035156050),(1195,247725470047715335),(1196,623981023880422862660215472182),(1197,130299510718544),(1198,9445881489759759892640),(1199,53332018831392),(1200,572016533284118608),(1201,67623992074276),(1202,4648867771589467684908),(1203,4648867771589669011500),(1205,68725651243067),(1206,9408965508355497582782),(1207,69827176046639),(1208,1783494178157273166),(1209,1153061709319749815),(1211,30239858483222),(1212,247725470584791078),(1213,68725651152941),(1214,68725651284027),(1215,468430992672219143),(1216,106115557138556),(1217,633902377325937933076073472041),(1218,1135029716073300092),(1220,69825297104955),(1221,69825297129531),(1222,572024229395554336),(1223,468396903785209861),(1224,1837528577391312965),(1225,5172638446277990141194655717916862),(1226,69826370846779),(1227,1837521980522930254),(1228,20771662115917615945649282286008549382),(1229,68725584339004),(1231,571992890025566240),(1232,4648863265240792809516),(1233,103912372674652),(1234,68725584339012),(1235,12819292332),(1236,9150684068624542793892),(1237,1824027674583752780),(1238,1783495277937418316),(1239,140202162446514),(1240,468427692862636064),(1241,906210193905181372407999758382),(1242,77078245480477032680317118),(1243,1130537659036631188),(1244,9076798001593969074199),(1245,9297978721614351212598),(1246,4501446951832817950743),(1247,4686035998007800373303),(1248,9408965512754617835710),(1249,463906499438460975),(1250,42374132388109497791028127430919815206),(1251,9408961004756541432034),(1252,563017030878896181),(1253,6913015887),(1254,74357498236005667501957255),(1255,126455112474729),(1257,55312193634059060834254911),(1258,55313042283380487756718167),(1259,103366241132692),(1260,1148553159809392751),(1261,1153058410180968679),(1262,77380587633871627113431205),(1263,136901480038575),(1264,572013784035156053),(1265,56631157776469),(1266,1121523314097315975),(1267,131407076384942),(1269,468427690782072869),(1271,97314161918056),(1272,136905171460193),(1273,869299194305134737),(1274,9408965514402811355326),(1276,1126036811544150194),(1278,9187518950046777983038),(1279,77380661294717441678770326),(1280,445905846972022855),(1281,103366241099924),(1282,99517144924307),(1283,1153061708312993982),(1284,140204712665261),(1286,140750441922748),(1287,92918800089233),(1288,1121499673456427156),(1289,572025878461554743),(1290,572024229798092855),(1291,8744680027829260558468),(1292,17181909223),(1293,1121516168345706642),(1295,106115489988780),(1296,87970863448199),(1297,69827377815614),(1299,1148554809747972277),(1300,1099005867930976420),(1301,571992890830938160),(1302,571992890495352854),(1303,571992890495377430),(1304,60480119382033),(1305,138554371571901),(1306,495453138984640553),(1307,562985691106394148),(1308,103908211408928),(1310,752158319288533062),(1311,626473226745130336671731679280),(1312,7932955736241568268438),(1313,1148524020133838998),(1314,1040432131183288470),(1315,117110136520868),(1316,100617461989524),(1317,100617462030484),(1319,139654017433777),(1320,103366643851433),(1321,1040435979809603750),(1322,9408911461862038323398),(1323,38386715538020300621275180),(1324,73753182904654541010337960),(1325,727940178971584252433408524294),(1326,127006882062505),(1327,563017030610559046),(1328,1842018980395655174),(1329,4612122914325050957877),(1330,12752183462),(1331,28110661563314022130049030),(1332,1764713253186827332293595865694212),(1333,563000534513369133),(1334,16040902799),(1336,572010484829167638),(1337,572025879065796695),(1338,631424986976139899957829845014),(1339,1098994319703179412),(1341,1153058410180567209),(1342,1139538264241643693),(1344,76473782561597640269111313),(1345,490949539357368390),(1346,1153061705090981983),(1347,9261373532570748764310),(1348,572025879535558743),(1349,9445881521098123124919),(1350,563003285574426644),(1351,106115422920873),(1352,4575260957424149569584),(1353,131406002446470),(1354,609136625549358436973200851078),(1356,8523359645637123842215),(1357,1153058410180968631),(1358,572011034853392434),(1359,75323526479940),(1360,9408979023553500029150),(1361,33539064520742),(1362,3837386668333064380454),(1363,495453140528414807),(1364,4058752127206894526471),(1365,314468205702657268577730707460),(1366,54432000286740),(1368,1044935730206638215),(1369,4649011904371877331020),(1370,30239120080915),(1371,47832447107091),(1372,13503584176538181550119),(1373,234198726703366148),(1374,468422195707240456),(1376,1747425245675167748),(1377,8818336396986193051784),(1378,9408979025203304448222),(1379,3209981195393813356548),(1380,57179973738535),(1382,9408879915220948369577),(1383,37480759160173565156376652),(1384,563017029805154349),(1385,10256777048639016419346),(1386,69826371084375),(1387,572017629976780822),(1388,38386900045993434027507756),(1389,140204712927415),(1390,9445872513900345000109),(1391,1022438075987951764),(1392,1035920832222511120),(1393,30829305680793252013326340),(1394,191870819483724),(1395,74357719601440899416244374),(1396,1108016365720494249),(1397,1134986279256858705),(1398,27203967239144242988359686),(1399,1623493642813708484612),(1400,9445854496202494558262),(1401,17531416839961858464342022),(1402,60480119644208),(1403,136905774579814),(1404,468427693399597124),(1405,4058752127205888040982),(1406,18135842874295424141901830),(1407,572024230133956687),(1408,69824827506767),(1409,3652847186496081797141),(1410,234199826416320516),(1411,1783478785128718412),(1412,9187334333253415149718),(1413,77078245480485829779841196),(1414,27203967239140392348729348),(1415,9076870067985173766183),(1416,130857387352233),(1417,563003285440184340),(1418,572025878663061566),(1419,117661570228361),(1420,459421593857802316),(1421,609138438938087858917432672390),(1422,1108003718115508390),(1423,463904850171043881),(1424,3837386668332997222408),(1425,37782953658532082909397038),(1426,463901001746030614),(1427,468430991934488644),(1428,549493036447842323),(1429,1787996129121157170),(1431,423386199232012307),(1432,963883583311110295),(1433,8191336262859966857351),(1434,8191336257911895941255),(1435,572008833883758630),(1436,1328595429071634469),(1437,572014334193623102),(1438,222852783929048802568889098284),(1439,201764276387884),(1440,118208238616712),(1441,118210252169382),(1442,562985691710398512),(1443,17114259622),(1444,1842007985816510510),(1445,572013783833829438),(1446,161082346160172),(1447,68726725238869),(1448,14905428629852707766322),(1450,33551491928951996283306028),(1451,69827377856572),(1452,572017632124346423),(1453,50583374045252),(1454,4685941425714160394281),(1455,69825498677335),(1456,35738289143849),(1458,563003286044237904),(1460,34088820334630),(1461,69826370871355),(1462,143617668984422448746939432964),(1463,68726725271643),(1464,68726724976693),(1465,1783495278876639276),(1466,27203708975711765798461486),(1467,35738289143853),(1468,68723839320109),(1469,495453138984509485),(1470,60480119504941),(1471,30829748429675369062522886),(1472,4058752114562175590433),(1474,563017031013433421),(1475,2555841130606006790011438410334215),(1476,57180980633668),(1477,1819524072808636460),(1481,270245118056210477),(1482,121504558489687),(1483,554003234286264358),(1484,572014334193680422),(1486,468418345939894319),(1487,136354475966551),(1488,14647106637931078631428),(1489,14610114074992051601452),(1490,2140029502325107499012),(1491,468430991934283783),(1492,468430992672546863),(1493,19647332235249081842548777),(1494,25994192765705135744663556),(1495,563017030140862524),(1496,50583239294981),(1497,468418345805676589),(1498,414377900465774601),(1499,14647097629632178044934),(1500,57180980633648),(1501,319784162389303300),(1503,468412297619251205),(1505,463918595878076423),(1507,1157565308946088000),(1508,572025878461669447),(1509,139100905971776),(1513,77380661434346623453364278),(1514,1148518522441482390),(1517,314474250516281330905391939660),(1518,9445602264933595349041),(1519,53331011903495),(1520,16980598910),(1521,69825297104943),(1522,1927051767851252924138447939215366),(1527,36875558304037710206656562),(1528,15053115190025522962517),(1529,468422194566078471),(1530,1153061709319823535),(1531,1819484489450373164),(1533,1947341606001908485562255991611442),(1537,222855504344233872805989597190),(1538,3136266277794537988117),(1540,12147736630),(1541,232759024658543927256024277013),(1542,106115691372716),(1543,468400752277233669),(1546,3468402264857574277141),(1547,292763115857453076),(1548,3136189716049103593478),(1550,243207025671061508),(1551,15053115172981817532478),(1552,127005875339414),(1554,314474250221092894978391728190),(1555,2576081446922891215255984782090246),(1558,69825297080375),(1561,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc40c68991124d 0x8bc3bc8741003e 0xf541f5879700d6 0x7e0d3846308be) (w 0x1ac1178a4b0e3d 0x1f6e00f87970142 0x247450780fd0ded 0x8bc3bc8731019a)) (q (w 0x1f6c489801f0142 0xf541f587970032 0x249a00fc06b034e 0x1de4398869d06ea) (w 0xfac3ed822f003e 0x69c1ea846308be 0x1ac4ac8710803f 0xfac18c87970142))) (q (q (w 0x13c55e422f87aa 0xe5416246f781ce 0xfac00c822d058b 0x9623edc79707aa) (w 0x18bc01d861f0572 0x1a8a431c0a71576 0x150c15c84b90ce6 0x218c0498689156e)) (q (w 0x10ac5688ac70802 0x8bc3ed88639566 0x8b400f81a712fa 0x1e5c1ea83eb0032) (w 0x12bc11182b0845f 0x280c2b888f7048a 0x1ac117871d0252 0xc6405081a705de)))) (q (q (q (w 0x8be3cb83d507d6 0x1e4435986b711b5 0xd6c00c8ac708da 0xac61ea83eb06ba) (w 0x8be11783d504ed 0x1cea13bc4f31451 0xe6c25584bd09e6 0x8cc08a8ab3072a)) (q (w 0x16d44cd853b0a6e 0x1c844a2829309f6 0xc6400f806b0e22 0xf540d3822f07d6) (w 0xf5441b83ec86bb 0x218c1ea82c48d67 0x7c035835d0d66 0xf541f683eb0032))) (q (q (w 0xac2162c1a712fa 0xb141ba8945124e 0x8bc1f583ed003e 0x52a117c3d5034e) (w 0x95c15c82b18972 0x402162c3fb04aa 0x66c0d182ff113a 0xd7610a823315fa)) (q (w 0x12e614582910ce1 0x1b82117c22f0e15 0x29243d3812f0fe6 0x1e5c050806b0e3e) (w 0x284525822f0442 0x16d23c8c22f0f2e 0x2e1c5f247a792c6 0x249c14983751336))))) (q (q (q (q (w 0x1e44125870f0fb7 0x8bc3cb83d507d6 0x20de03581a7003e 0x1e4422e87df0e61) (w 0x1f6c1178837034e 0x69c1ea879707d6 0x1c2c117824b003e 0xb1415a859c803f)) (q (w 0x1404986890802 0x14d2117c0a7158e 0xdb41ba849105ea 0x24c34482b50d96) (w 0x8b456384010b56 0xf543cb83eb0032 0x8b45638401049e 0x1e5c1ea83eb0032))) (q (q (w 0x7c0d3845f0dfa 0x1554175893c858b 0x19622cec245103a 0x24e40cb857b05c6) (w 0x1b2e17589fe8cb3 0x1b2c40e83890cb1 0x17e42cf856d0212 0x1e4617585f08713)) (q (w 0x1e7c47b85bb095d 0x1e7e2b681291406 0x125c07383b50995 0x23f419981090176) (w 0x12bc27985bb0ee6 0x280c47b84ad0b7e 0x9e43cf876d0252 0x2842b6845d07aa)))) (q (q (q (w 0xb141f683eb0632 0x1c7a162c01f07aa 0xb945324497926e 0x90c40e8497029e) (w 0x15b403587970142 0xb1600f82c50442 0x125e2bd82eb0f35 0x18cc330818d045d)) (q (w 0xf54583869d06c2 0x1242265c45f08c6 0x1bec265836d0676 0x1ac231845f0dfa) (w 0xfac00c801f0b56 0xf540d382c507da 0x2af40ff805a8677 0x1962265c06b1772))) (q (q (w 0xb1437d45bf8d96 0x19660848704858b 0xd7414582910cd9 0x2acc21585430be6) (w 0x194430d806b0996 0x18a410a818d0d76 0x53431086130c92 0x1bf416280a307aa)) (q (w 0xfb41f580190676 0x1b9a0d3c3d5034e 0x12441e482c5820a 0x16bc37c433b81f6) (w 0x1e5c19d80a108ba 0x19642d7435d80d6 0x28422e806b0e32 0x7c1ae879715b6)))))) (q (q (q (q (q (w 0x1bfa00fc70d034e 0x4a443241a78f5a 0x69e0d3870a86bb 0x69c1f783cd045d) (w 0x1ad435b86310cc6 0x11141b783730d62 0x1ac1ea8ab308da 0x1bf400f8423086e)) (q (w 0x4ec37f41a7869a 0x196403586f90e0a 0x185c31584ca8277 0x1bdc05087e7063e) (w 0x228c05d80bf017a 0x69c1ca86590276 0x207209dc6fd069a 0x4a413b41a78d96))) (q (q (w 0x9de18c822f8ae2 0x1ed41ca80bb1145 0x111411084231566 0x10ae09d834d003e) (w 0x132e06881550fd5 0x17ce03580e90e39 0x3a1cfc24b073d 0xe7c05580b10996)) (q (w 0xbc421585f301d2 0x10dc22e813b0442 0x1eaa074c6fb003e 0x15a4141413b8ad2) (w 0x167c2fc85ef05ce 0x10ae06887d4873f 0x132e00f84410e09 0x186c34480eb012d)))) (q (q (q (w 0x63411b83ef0036 0x191c1ea814d042a 0x10fc35086fd012f 0x7c2118463132e) (w 0x19ac37f40eb81d2 0xe72318c70b0be7 0x3ac2bf870b0b3e 0x11742318483087e)) (q (w 0x3ae265801f0846 0x29b4293836701f1 0x64c0ab8229073b 0x1ecc3da85f50322) (w 0x167c06682e90892 0x1c6422e87390afe 0x132c075876b00d6 0x191e53083ee8893))) (q (q (w 0x2acc23683730d76 0x25c355446d8846 0x108c23686ad0d5e 0x1124328c3d5029a) (w 0x3a400f84cb01d6 0x1126329811c81d7 0x1bf437f86010b35 0x198e08886fe8997)) (q (w 0x132e075845d0995 0xd641a9803508d9 0x284459446d9712 0xa4c06685af0f6a) (w 0x1be437e810908ba 0xe7c38545af80d6 0x132c37e857f0b5e 0x3a400f843708ba))))) (q (q (q (q (w 0x2b6c388439f81d6 0x84c39f44cb8e3a 0x1ac26542138e66 0x184c14b84488997) (w 0xfa418f8a670f96 0x108c559839108da 0xe5420080bd088a 0x1204211806b1566)) (q (w 0xe7c22283d5029a 0x11b6075801f01d2 0x1942158c2b10a85 0x3ac240801f08da) (w 0xd7200fc0e9073e 0x29743b940e98ae2 0x7e00f870c81d7 0x1e0a1aec1110599))) (q (q (w 0x11f41b4439f8176 0x1322d7c47908db 0x1ca2026c15100ea 0x9dc48846519496) (w 0xf541f5827787fa 0xf5460a83ec8d57 0x291419987068d5b 0x1ac37c86fd0442)) (q (w 0x1b7c00746af8176 0x2ec073805f00c6 0x28460183ee8d63 0xe41ea82790d62) (w 0x196405e843d088a 0x1e0c1ea83fd0d5e 0x12b2356c6fb0d5a 0x11d41c446af89e6)))) (q (q (q (w 0x1abc3b843898e3a 0x15c4094833311ee 0x69c50146af8632 0x1abc2fc84750212) (w 0xfac1fe80a10712 0xbc43c180bb07da 0xd34356806b07aa 0x1b8c1fe41a7803e)) (q (w 0x141c257849d0713 0xfac18c81250ad2 0x1cbc035870f07aa 0x1b2c371857b1272) (w 0x2ec1fe84750212 0x1ca439785f90f06 0xd3435683d5034e 0x55400741a7803e))) (q (q (w 0x11d408485be8d6b 0x132142c5f9050a 0xa14385404d80be 0x1ab417887830176) (w 0x69c21b801f069a 0x10f45fd41a78df6 0x8d41f683ef07fa 0xfbc10c824e850b)) (q (w 0x1ab64cd83d5046a 0x3064359832f12e1 0x1ab404880a50c36 0xa2409d46ad8526) (w 0x1ace52e87708277 0xcb41998a5d0e0d 0xf5437e86f907fa 0x150a35bc01f00d6))))))) (q (q (q (q (q (q (w 0xfac1278b030b26 0x186c1fe832f12e2 0xf5435b8215029a 0x69c05280a3003e) (w 0x1aee1148a448d6f 0x1ac35b86310df1 0xb5c10383148c63 0xe8437f86b78c02)) (q (w 0x198c37e86f9073e 0x198e178801f00d6 0xf5433182150509 0x18c40d3834d003e) (w 0x1c740888248850b 0x2b72331c7130e22 0x1bde1f684370ad2 0x167c5e3839f0742))) (q (q (w 0xf5408887330e9a 0x1bda1cfc06b0cc6 0x1adc3a6859f178e 0x84c3c180bb0742) (w 0x1ac1ea8663073e 0x6c0d08aee873f 0x2f43e5823507de 0xe7c10a814d0f06)) (q (w 0x1ac1ea8631050a 0xbc40d3834d003e 0xe403586ac850b 0x2ae415c880e873f) (w 0xad440746318a3a 0xbf2331c14b0ce2 0x203c3318101037e 0x24e415981991462)))) (q (q (q (w 0x1c1c318857b118a 0x11d4199832f0d96 0x1964385859f0bf2 0x1b6c325865f180a) (w 0x29453086170c42 0xe405d806b0146 0x1e0c1ea83fd073e 0x69c1788285003e)) (q (w 0xe7c2654101869a 0x7c3c183d507fa 0x11d60d382f1050a 0x299a265c6b30e7d) (w 0xccc26584370276 0xfbc1f68039065a 0xff41cf847507aa 0x404178801f0f06))) (q (q (w 0x4ee0d3828507aa 0x8d400d829115dd 0x4ec10a80bd0f96 0xff401c810107de) (w 0xf540d382850f06 0x7e386801f00d6 0x14ca080c587083d 0x7b417e413b8a26)) (q (w 0x7140a541a78572 0x2fba142cab70d12 0xa24411439f887a 0x1fcc12f44758952) (w 0x174416082b08997 0x1a9a158c25504ae 0x17541398543096a 0xe5c44b44b58b22))))) (q (q (q (q (w 0x17461ea83fd0baa 0x12d42e880bd049d 0xff42ea83970d3a 0x1e0c222843d07de) (w 0xf542c887810f2e 0x4dc5cc45d1803e 0xd76303835c8c63 0x2b6451186a7058d)) (q (w 0x16cc0de84ff14ae 0xf5450182890f4a 0x11a42c8885f0d3a 0x7c52586fd08d6) (w 0x198c4c08a028cc7 0x2fbc20046ad8142 0xc7c31280bd043a 0xbc3d783ef0dfa))) (q (q (w 0x2c4222800f17e2 0x164433187970156 0x1ab400f846907aa 0x1ab636c870a8cc7) (w 0x9e41788663020e 0x1ace02f8a208cc7 0x198e37d86630dfd 0x283418b8207059d)) (q (w 0xa8c3e4810c8d6f 0x43630386b70556 0x5ee11f817b0619 0x1b9c365c3e911b1) (w 0x1940bd82890fee 0xacc05d80e7009e 0x7c3c085d10f06 0x1b6613c8663020e)))) (q (q (q (w 0x2ec07382cf02f5 0x5ee3c1823f0242 0x13c37a86af11b1 0x2ec0738a0f07fa) (w 0x5ec15483d50f06 0x9e433181070db2 0x1ab635682f082f7 0x1abe0a8805f02fd)) (q (w 0x5ec05085d10d59 0x5ee3318279020e 0x5ec084834d0e8d 0xd641e386ec8d5b) (w 0xfa4073804f00ca 0x17443c186ab0176 0x5ec35682790cc6 0x1d345e58a028d57))) (q (q (w 0x1aae13c817b0d56 0x2841ea827707dd 0x198c13c817b0d56 0x9de1a687e482f7) (w 0xc340bc817d07a1 0x1e0446982b30a1a 0x5f6086872e82f3 0x1b2c3fb417982f2)) (q (w 0x5f4331801f0ba2 0x1b8c37581790512 0xff40278065065a 0xf543c180bb01ce) (w 0x198c13b82f10e46 0x5e60bd801f04f2 0x4340bd834d0e51 0x5e405085d10e5e)))))) (q (q (q (q (q (w 0x198c0bd872304ee 0x7240a5410d84f2 0xfac0fb8a9082f3 0x185c3348bf10642) (w 0x52c32f86670cf2 0x12ec0e4821b0076 0x100456b825504b2 0x441aa417b87aa)) (q (w 0x2c320bec31f07de 0xefc1e64277863e 0x19e430b832107de 0x12ec0e4814b0cbe) (w 0x176c59b8597072e 0x1ac15d87bf017a 0x1e0c1ea83fd0072 0x1ac0bd4321803e))) (q (q (w 0x1a24235846908ca 0x11d20bdc01f0576 0xd362b8823f11ee 0xd321e6c5170bad) (w 0x292c39d812909e6 0x196435883d511fa 0x9e400f84650b22 0x39c06686fc869b)) (q (w 0x19ec1b78359009e 0xc41aa43d18cb2 0xf4223ac3350802 0x11ac234846507d2) (w 0x2b3a25dc34d003e 0x10042a183490b9e 0x18bc05380910126 0x1a7433b849b0d4e)))) (q (q (q (w 0xd3423584690636 0x7c25d83eb0032 0x191439d409387aa 0x12b403184f301ce) (w 0x4a436f88f7001e 0x1ce408486b30ae2 0x29e18c83d51496 0xfba1a4c9a714c9)) (q (w 0x11941ea8093014e 0x269a049c279003e 0x10ac0aa817f0356 0x3c09480e900be) (w 0x60a053c0ab0162 0x5220acc15909e6 0x14dc261878f057a 0x1cec1998a5b0a1e))) (q (q (w 0x4a4017805f02b2 0x2ac03580a7001e 0xdcc34e86650162 0x24c050879707de) (w 0x11ac234810d07aa 0xfba049c279003e 0xf5413b817d158e 0x43400f82bb0d12)) (q (w 0x24c0bd83fb017e 0x7c086846908d6 0x18f44b889988127 0x16443c080c1057a) (w 0xf541fe80391316 0x2d420a4c01f0f06 0x188c1f583d10cde 0x1864060831f0c76))))) (q (q (q (q (w 0xff419980391316 0x2c043c180910292 0x434049801f07aa 0x161c1fa83e7043e) (w 0xf542c8839e8183 0x39c359886c8293 0x5ee328873882b3 0x1864047810902b1)) (q (w 0x87c01c817b0176 0xf9c06083ef063e 0xf541fe858707ea 0x23e13c80930f06) (w 0x9e404780a70df9 0x3063518a9c811f 0x4340498321011d 0x2324574408f8df6))) (q (q (w 0x1c92049c58314ba 0x19641b78359009e 0x11d41f780a117ca 0x11a4232808f07aa) (w 0xd743b8410d803e 0x43437e41598e92 0x39a086c3d507d6 0x8ca0bdc0a10cb2)) (q (w 0x14ac17c421f8346 0x68c08e42798bae 0xd3614982390b66 0x4dc0ab88ff0e0d) (w 0x16441a686ff1266 0xfa4047801f00d6 0x5621a6c31f019a 0x566196833314ba)))) (q (q (q (w 0x1974232834d0cf5 0x11ac234837306c2 0x2b821a6c10d003e 0x2aac1e3897f0126) (w 0x93c027840106ae 0x1e5c051817b14c2 0x23c00f85cd07aa 0xc7c08480cd122a)) (q (w 0x117418d83610636 0x11ac086834d08ca 0xf9c20f801f08d2 0x522084c58707ea) (w 0x1bf2086c24f0432 0x6c08e41098212 0xa4c2d982390346 0x1ac08486f88293))) (q (q (w 0x93e49583108213 0x28c052861b12e1 0xb0a1a6c3ef07d6 0x195c34384b50292) (w 0x10f44b886790d3a 0x7342c8885f07d2 0xe44698397069a 0x20520a4c3d507fa)) (q (w 0x3cc2ec80a3014a 0x7340a487f707da 0x1e0c1fe88d30072 0x1ac1ea85910f02) (w 0x526084808f003e 0xfba1aec0c10cf5 0x23c1ea87831816 0x8640c7439f8212)))))))) (q (q (q (q (q (q (q (w 0x165c53386190522 0xf546128931057a 0xc7c4c5803906e6 0xf541fe84810666) (w 0xf543c183fd02b2 0x524084808f003e 0x68c29a4149873e 0x52417841598472)) (q (w 0x302c3c141498dfa 0x5241ea83ed0212 0x10f40864109811e 0x2c042c8885f069a) (w 0x24ac0d6410d87aa 0x63e0d0811c8293 0x42603581090df1 0xac412a86670d79))) (q (q (w 0x8541ea83fb0666 0xac61b78352835b 0x2f4312827706c2 0x1ac0d6840102fa) (w 0x23c08483d5029a 0x5f600f846b08d2 0x176a0d6c21506b9 0x2e4a0bcc80f02f2)) (q (w 0x1b4336807f033a 0x16c0bc82c1057e 0x6b41b7837906b2 0x1934314865f0206) (w 0x186c30986170c5a 0x1ac1f780a5031a 0xccc5808321042a 0x5343d1801f021a)))) (q (q (q (w 0x23c3c180bd07aa 0x1894060406b8212 0xccc035831f04ee 0x53410a801f1602) (w 0x1e0c05e87a307aa 0x1a82035c109011e 0x265c21f8439012e 0x7c1ea8b0100d6)) (q (w 0x1ae0be8109011e 0x1b6234846b04ed 0x28c0a683eb003e 0x4241ea806b07da) (w 0x309c3d1407f811e 0x1ac1f583ed00fe 0x7c1ea814d042a 0x20c200fc109011e))) (q (q (w 0x2a5426a406b819a 0x2324268407f89ea 0x4400c8928811f 0x3060ef88c8812f) (w 0x1ca2081c1a50531 0x29c5254109883a 0x43622e890c814f 0x5361ea8b130e09)) (q (w 0x1b5a0bec01f0e11 0x97c27a878d0182 0x3062bc82650aba 0x29ea053c0a70df5) (w 0x13d44ed418d8aca 0xbc602f800e835b 0x3ba190c47906d1 0xdc41a940ef88f2))))) (q (q (q (q (w 0x23cc415819686bb 0x61c0e8881d14a2 0x167411f43798306 0x936220824c873f) (w 0x12a41e8c1b70ffd 0x159c50188f7095a 0x12a2215c12909ee 0x10740a6447590e2)) (q (w 0x1c2c0be842b0142 0x23dc2dd84a8829b 0x4a41bc442b847e 0xde403182f086f3) (w 0x5340be84f70dbe 0x12a40148870829b 0x15541228029895a 0x4840cb42f18aa2))) (q (q (w 0x126e121823f0446 0x12d63a485ff0ee5 0x2d6a25dc4fd1645 0xf5447e459d8882) (w 0x186c583848a8b77 0x1cac2dd80bd017e 0x14344ad45cf8882 0xc7c2e789f10c3a)) (q (w 0xf0c2ce83190636 0x29c390841d0e52 0x7c0a6872d0e5e 0x117416e89f48b3b) (w 0x53420e872c8b9f 0x2d6439145d1803e 0x27c40d6850d0c0a 0x158c39088070dc6)))) (q (q (q (w 0x1cc4232801f0e5a 0x18a62b187e28c33 0x7c39684f70c32 0x1744394859d014e) (w 0x2b2457140a7829a 0x14d41c9852e829b 0x174629285f48b3b 0xff230cc32b1031)) (q (w 0x2162316c33908d6 0xbc627b812905e2 0x2a8231eca9909a1 0x65a322c51f0af6) (w 0x10bc22b46518446 0xbc62b382f08cbb 0x170c1888507059d 0x198e2358a128b87))) (q (q (w 0xd12332c1570181 0x29b42fa46678a3e 0x178c12f466f81ee 0x1fa33dc1571622) (w 0x15e424e807f82ae 0x3062343ca5d0092 0x10740be46a79552 0x1aac17786108d57)) (q (w 0x1ac622087fa8d5b 0x291412f85e30f19 0x231c00746b382ae 0x1ace27a86b28d7b) (w 0x5ea365c2b51679 0x1aac382417b809e 0x1b8e177860c8db3 0x1bae1c180631035)))))) (q (q (q (q (q (w 0x8a425684a9001e 0x1ed437acab10aba 0x13dc37183a1024a 0x1aac35680cd0aca) (w 0x1aae0e881648743 0x3a371c1870306 0x32c06286e30256 0x189c095879c8dc7)) (q (w 0x13dc07086e3093a 0xe8435680e18aca 0x1b8e1d186f28c4f 0x59c2dd80bf0535) (w 0xa4c40180a3042a 0x283c3718441014e 0x29c14988030142 0x28c4373429b8882))) (q (q (w 0xa6c4f8850d141e 0xa4c37e88030142 0x1b643138441014e 0xa6e38586ad0742) (w 0x5f438286090dfd 0xd3613b834c8743 0x19021d0c29b0741 0x259a21ec445087a)) (q (w 0x1bfa304c257038a 0x117c1a646278536 0x1bd21a6c3d508c6 0x81c18681b109ee) (w 0x41c4558b0904c6 0x5f4313857905aa 0x3860be80e1019a 0x1c321a6c0bf0699)))) (q (q (q (w 0x1b8e2ff86ad88ca 0x20f237ac44116bd 0x11040be86270dc6 0x25543b846e38742) (w 0x191a37bc5ff0cca 0x10fc21c89971806 0x2f4245832f07aa 0xf0c3c183fd0a62)) (q (w 0x1bdc39f846507aa 0xf54371877501c2 0xe8414d80a7003e 0x9a2070c17d0c4e) (w 0x15e403f429b85ca 0x15940d6407f81b2 0x14c617485fc8743 0x15d4313c4f71091))) (q (q (w 0x223c0a789e68c8f 0x15342a388eb1516 0x1b8e54d854d159a 0x1b6237bc77b0e75) (w 0xd342dd46f58dea 0x2bdc3bd83ed0146 0x13dc2b2858d15e2 0x5f407080a707aa)) (q (w 0x1c2c37a86d90882 0x494104817e81c3 0x97a1a4c0650692 0x55c588809303be) (w 0x11a42cb88ba869b 0x2f41f782770deb 0xf5431688fd017e 0x197c15d81788c5b))))) (q (q (q (q (w 0xa4408e41798c2e 0x18aa38ec235046e 0xae440a46558caa 0xad409e4725856a) (w 0xa8c167867e827b 0xa8e08386b70556 0xc7c310865b0e39 0x45430a467f87de)) (q (w 0x18563e5849d09e6 0x1c12340c1a10d01 0x1ade0be80e10c06 0x1194396c5f70e19) (w 0x1cbe35b80e102fa 0x199438347758f06 0x1dec0be80e10bee 0x2ec37e872f07aa))) (q (q (w 0x25540bc479b8eea 0x1dd405f80bd07aa 0x59c3cd86b70e5e 0xf541f780a7014a) (w 0x1e7c18f81788f3f 0x1adc0b383d512aa 0x1dd405e80bf0e5e 0x181437f80a70f36)) (q (w 0x17dc386817d01c2 0x1c120bcc17d01c2 0x278438346b7883a 0x5f42b181ad0e5f) (w 0x38636c817901c2 0x1d0236cc41d0e71 0x5e40be818d0c8e 0x6b43b9418d81c2)))) (q (q (q (w 0x191c070870c8eeb 0x1d3a070c17902fa 0x278431385750546 0xa8c3a4462782f2) (w 0x158c0bc81ad0c4e 0x5e60bc82a28c4f 0x189c0bc841d0e8d 0x52e59c814a82f3)) (q (w 0x2f0a258c1190961 0x107438c4627817e 0x1a2e34583fc8e33 0xf5419989e10e32) (w 0x230c3b3471982f2 0x158c46187068f37 0xbb238cc7190f3f 0xbb629183b10766))) (q (q (w 0x77c0f088011179 0x23e23d5c52903ba 0x27843cf43c5878a 0xb5448a824e8f5b) (w 0x1e8c22e8107019a 0x1e7c3d683330db2 0x13c43a4424f8e32 0x1d1c36cc58d13c2)) (q (w 0x93c399841d0af2 0xb42127c5630e32 0x1e8e2f787199412 0x1ebe16888411279) (w 0x24ac16885210bd9 0x1f562cf82ab0e0e 0x115c168842f1279 0x158c26987a11412))))))) (q (q (q (q (q (q (w 0xaac3d747db883a 0x1c343cf83330fb6 0x1c323cfc3d507ce 0x17aa3cfc79f0aea) (w 0x10be22b8367085e 0x167c2b184d30f42 0x93c3cf45eb883a 0x17b41d8893c849f)) (q (w 0x93c37f479f8b3e 0x28442ac89dc849f 0x38c2e147af847e 0x1ebe2b187ae8b87) (w 0x1f6e39589550e51 0x16341ea84f10f5e 0x1cc23efc41d0ac6 0x158c2c687df0f5e))) (q (q (w 0x13c44aa872a8fbf 0x1f8e15487310e52 0xf542c6841d0fbe 0x24bc39047df8ac6) (w 0x1c8638787310e56 0x1f7c2bc85770f8a 0x1c8615487208f8b 0x1f7c2bb85790f8a)) (q (w 0x168c11188a88f8b 0x1cc22d1c68f032e 0x74c27885a30fb6 0x16341ea8311062e) (w 0x107407187e30ac6 0x38e2b183d50b1a 0x38c2a785630b85 0x38c2bb85790e42)))) (q (q (q (w 0x38e12781790f8a 0xf9c31484f10bd5 0x17b429083888b47 0xaa449582d10b9e) (w 0x167c2ba85a30556 0x38e12783d501c6 0x10743a385630db1 0x134c21785c48b47)) (q (w 0x10be278859f0ac6 0xccc2cf81a90bd9 0x240c39982eb0353 0x13c43a4842f103a) (w 0x163420e85a30e9e 0x10be389856307ce 0x1d3c3a48b5d0e65 0x10bc2ba85770af2))) (q (q (w 0x93c07187130e46 0xbb43d540e382f2 0x93e549816082f3 0x38e07186050dfd) (w 0x21ba217c1dd04bd 0x24e2269c9a7103a 0x24f4175881d015e 0x158c302858c815f)) (q (w 0x168e37f80e309b6 0x15dc27682a30e35 0x168c07184df0c0a 0x1d2426f80e28547) (w 0x38e2d182a30aee 0x33448b417d82fa 0x129c48c84ac8547 0x38c38445a38ad2))))) (q (q (q (q (w 0x170e02384d481c7 0x23b22f5c7c90309 0x1b6638c892b0a42 0x5f2390c52109a1) (w 0xa8a071c0e309d2 0x138c00f417d820e 0x23e04784d48547 0x1c823d5c5050f79)) (q (w 0x1c862bd819710d2 0x2b9a3e2c4e9003d 0x6c425447df8b06 0xb8e171877c8363) (w 0x12e23bec5271149 0x138448547e38c42 0x1f9e25882328fcb 0x1cea0bcc17913e1))) (q (q (w 0x1fae286850f13e2 0x28d23fdc10502f1 0x13b44f887ff8a1a 0x1c1a40dc0e30786) (w 0x2b12411c81b13c6 0x1c342ba87ff8ffe 0x38c1e184ed08ba 0x208e35b86f91046)) (q (w 0x230a3bec79f0ef9 0x12cc3cd48378ac6 0x269c13e85fc8f37 0x17042e28507055e) (w 0xacc3c7427d8ac6 0x9f42ac858f0bfa 0x18b439c8797086e 0xbbc3d6879b0ece)))) (q (q (q (w 0x9f607188230ac6 0x9f214dc15d0535 0x1a9c2dd427d883a 0x143c19984ed0496) (w 0xabc3458738855f 0x13b439787670666 0x9f441183d5106e 0x2bb213ec6f9083a)) (q (w 0x10fc21c8bf315f2 0x2e2c17c42af87d2 0x17062768af48b77 0x1a742dd462d83f6) (w 0x145434e84b9182e 0x10fc21c862d0a2e 0x1c1407181fb0f2e 0x2d7a2ddc6030e5a))) (q (q (w 0x16ec38284ed055e 0x9f613e86030e5a 0x1be2157c1ed0971 0x11743ff427d84fa) (w 0x1cc42ba84ed0712 0x38c1ea881b0786 0xe2613e870f0212 0x7ec4f8850d15e9)) (q (w 0x13b424087db01c6 0x1c3c1c4810907aa 0x1484467410984fa 0xe26084870884fb) (w 0x22ba2ddc51116a9 0x180e17480cd0c6a 0xa6a31ac1170465 0x10cc1f2429b8b06)))))) (q (q (q (q (q (w 0x14c0ba409d813a 0x1a2e28688ae8867 0x1e403a81e11635 0x786110890e80f3) (w 0x2c2a353c4e51641 0x17fc371470f8afe 0x1cbe2fd87d48dc7 0x1da364c6010d91)) (q (w 0x147c1764077801a 0x1e60ed807885db 0xa123cbc1451549 0xd9c03b4005800a) (w 0xa1608385ac80ef 0x8842fe89df09a5 0x204a269c6fd0ac6 0x27f22d6c3bf00ae))) (q (q (w 0x134c15d870508ca 0x203438345fd81c6 0x24bc3b3479b81c6 0x107426985fd0f36) (w 0x1fec37444d38df2 0x134c41145fd8dca 0x1a1c33244d38212 0x13dc314870c8ccb)) (q (w 0x1994383468789a6 0x1eb626f83f50b9a 0x1ce41f7834b100d 0x38420e83d50f5a) (w 0x2fc05e867e8697 0x59c1ea82150f06 0x27f4395467f88ca 0x19fe15d84650cfe)))) (q (q (q (w 0x19fc39486150ecd 0xd2c2b183d509be 0x384269868701c6 0x10aa1a5c41d09a6) (w 0xde409482f101ca 0x134c27b834b0ac6 0x1564134434b87ce 0xd2c38442698a9e)) (q (w 0x10ae0d2852e8697 0x13b41a985ad06a9 0x153e59f851c89a7 0x2842b1857900d5) (w 0x18b2035c34b0212 0x1e6a084c0e30fd6 0x119408482bb13fa 0x17f438d410981c6))) (q (q (w 0x29c43bd82bb0176 0x1c3423281090e22 0x38c17783d507ea 0x1ae384806b0e0a) (w 0x17dc2ba856d015d 0x4261ea86f6815f 0x17dc2ba81a90e0d 0x2bc22e810905d6)) (q (w 0x1ebc278881d1206 0xd2c050858d09b6 0x17dc2ba83890ada 0x11744f1410980d6) (w 0x1634278871b015e 0x15b42ba85f70212 0x1742035c06b0712 0x1c22057c47d05d6))))) (q (q (q (q (w 0x147c4e3406b80d6 0x5c2084c49d09e2 0x107403541a983f6 0x74c2f8406b8e12) (w 0x1dd426f80e08713 0x1ac39686470ac6 0xfd433286fc8b1b 0x1c1c2c685cd00d6)) (q (w 0x636035818d09be 0x2b8222dc0fd08b5 0x2ec16280e702f2 0xbbc1fa8a710dca) (w 0x1c1415d824b0b9a 0x28403580e309be 0x16340c680e10696 0x1ae384841d00d6))) (q (q (w 0x3860fb81ed0ce5 0x98a071c81d0935 0x1aa0bcc5510aba 0x15b4071406b8f8a) (w 0x1574113872081c7 0x6360ab82e114a6 0xda2049c1df0125 0x1e7a162c44f08aa)) (q (w 0x1b643d0434b85ae 0x167c36e87948937 0x79c4cf45518ad6 0xbec15782fc83cf) (w 0x46431042af9716 0x16b603980f68b1b 0x17460d1819b0a69 0x3060ab86b30181)))) (q (q (q (w 0x6b20e9c1d3032d 0x7dc5c545f78c0a 0x24e0498b108bfb 0x17f617d85fd05fd) (w 0xabc2fe81890971 0xa2417b8a3e855f 0x85e10b82348bfb 0xacc26c855d14a5)) (q (w 0x1ee43c3832d0a1a 0x18562c183ff0806 0x1e1c28688d507f9 0x2b240e7462d8bb6) (w 0xb040e388430a2e 0xf0c14e867d0c3e 0xa7623285d909d2 0x2fc12b803b0805))) (q (q (w 0x1996274852c8c8f 0x2c44196850d0f75 0xc941b4467d94ba 0x1a1e024825e8cff) (w 0x2a6a36ec11714d1 0x1b72060c4f50182 0xf1c13846dd842a 0x1b961ed83fe84e3)) (q (w 0x18bc05446f788d2 0x14045b9462f8c26 0x1fa41df85350a66 0x5c11945018d42) (w 0xf7459747218c5e 0x100c01b884e8e53 0xffa395c33500a6 0x1cb63178c1d07ba))))))))) (q (q (q (q (q (q (q (q (w 0x1cb23bac4ed181d 0x7ec3ba84650e56 0xb0409c880e8e57 0x1e6e20c87048eeb) (w 0x7fe0fd81ff0dd1 0x3a35dc0c70d75 0x255a3d6c0ad0166 0x303435c47af817e)) (q (w 0x85439088728f73 0x1eee24980f68e43 0x1f56035879b0e01 0xf0c5af88df1259) (w 0x1f6e08b86730d9e 0xd2a395c72b0471 0x15043bd434b8afe 0x1fae41284d48fd3))) (q (q (w 0x19123fdc50d140d 0xd8c195447388e6 0x9443c345a38b46 0x191646687890ef6) (w 0x11f438689730df9 0x1f9a3ffc2c50e1a 0x8543d78729057e 0x1ebc4c484b08fcf)) (q (w 0x85439487e70466 0x9fe13f80f08963 0x24ac16885250be1 0x16bc3c847e78556) (w 0x3ec4ae45258a4a 0xb7408383128f23 0x190415a8710901b 0x1c7c0fb83c112e6)))) (q (q (q (w 0x16bc3ec43c18382 0x2adc31747118e66 0x204e10a87af0282 0x1bfc0fcc1f90e5d) (w 0x21cc4c788128e5f 0x2f2c37d48138282 0x1ac409872e9037 0xda2397c4eb0512)) (q (w 0x208e5e987e78fce 0x1c8c1b485251039 0x1ac40981f88a4b 0x1ca431741f98512) (w 0x1f641a583209027 0x1c442a8859f0dfa 0x14142a8859f0e5e 0xc86386881b0f2a))) (q (q (w 0x208a0fcc4eb03f1 0x11542278437107e 0x1f9a0fcc6ff03f2 0x113c0fc852508da) (w 0x1be4190870d08aa 0x14344f7831283f3 0x117437485f10216 0x42e248848d0792)) (q (w 0x1e440f287fb0a5d 0x15ec38d84dd0216 0x13ec21b82c50f3e 0x1c7c38c87bd0f42) (w 0x2032085c56b0e26 0x17c4286852f03ca 0x10dc41f431385ba 0x17143de84fb0626))))) (q (q (q (q (w 0x13ac37f856b0b3e 0x42e38681f90216 0x7e6495817d0df9 0x7e2189c0cd1265) (w 0x206c14484650962 0x7e637f810b0df2 0xc8645d85390ef5 0x2f721a5c80b0215)) (q (w 0x13ec2838535059e 0xf0c5af84370b8e 0x7e408580fb09d2 0x8ca085c6ff0696) (w 0x1ca410a86470b1a 0x256c3ca41f9827a 0x124438d843709ba 0x17c41e0857b0a1a))) (q (q (w 0x1174231845f0bde 0xbfc17d82b31012 0xa24085871f0b3e 0xa2408588451016) (w 0x7e410a86348697 0x14342d785f083f3 0x1e5427d85050a5e 0x7e43ff81fb0e1a)) (q (w 0x7ec27582f90566 0x17c438641f98df6 0x11742438a350a1a 0x13ac17c82b303f2) (w 0x19b20fcc28903f6 0x2adc009861b13d6 0x5043538ba702e2 0x6f45fa82b50e0e)))) (q (q (q (w 0xa9438681971812 0xa2417c81f9055a 0x1caa0fcc4eb03f6 0x262c03585ab0fb6) (w 0x7e415e8a2b08ca 0x1be40fd84eb05f2 0x1bec08582890696 0x97c3188706854b)) (q (w 0x207411080cd0536 0xbe415982a50dfa 0x13ac0fc8a2b08ca 0xa241a586f903f6) (w 0x75c1c441f98216 0x2a14246420f841e 0x171427d84370a5e 0xacc386859f0f7a))) (q (q (w 0x268214dc56b03f6 0xa6c17e42a5839a 0x2f842e2429b83f6 0xed4044434b8ad6) (w 0x13ec283820f125a 0x1c3403987bd08fa 0x15ac22a82c50dce 0x3ec07e834b05de)) (q (w 0x7e408586f90536 0xf0c496407389d2 0x2e5427585c709f6 0x42c0fc80730df2) (w 0x22605a83f280e7 0x4f2039c0730e09 0x42e17f82fb03ee 0x27ca0fccae50895)))))) (q (q (q (q (q (w 0x174073420f8326 0xd4c02b83228537 0x1b32162c3c310a2 0xccc229851d0312) (w 0x19e434886d3058a 0x6261e18acf0cee 0x1bfc23285fb0e19 0xb1624080731012)) (q (w 0x83e16a820f0d71 0x15c30d864d01fd 0xdcc5f989290d86 0xd2e1ed83dd03f2) (w 0x19a402b81f502e9 0x16e407f43898c2e 0x94415f83890c96 0x9cc2a143898e52))) (q (q (w 0x192435286850586 0x26a2139c0ff0c96 0x5dc18c84fb022a 0x7f402c88f90a6a) (w 0xed61c48b368587 0x176411c87c301cd 0x3fc60e864b0cd2 0x5b40278057076a)) (q (w 0x24a428b81f502de 0xddc1b9852d0a6a 0xff419a80fb03f2 0xe641a583ff0176) (w 0x16ac03583c30916 0x7341c4827282df 0x5bc2cb820b15aa 0xff41ff83350586)))) (q (q (q (w 0x1c341cc83210696 0x1ac2d583c30916 0x1be416285870ad6 0x1ab424080730bf6) (w 0x5be24080730bf6 0x8e633b864901fd 0x141c29689d9032d 0x167c24b857b09f6)) (q (w 0x13a40b786fe84e7 0xddc49686f882df 0x16ac1e1849103f2 0x2024231845f00d6) (w 0x14c30942c582de 0xff41ab801507ba 0x112c1978af90d52 0x109c165434b83f2))) (q (q (w 0x1a3446f818b0346 0x147436986db0d82 0xf6c0e683ff0ef6 0x17f41a582f906be) (w 0x122c496843706ee 0x1ac2d583c315ea 0x183c2e6859f03f6 0x1204039858705de)) (q (w 0x15ac0b782c50df2 0x17d409b88a68317 0x1c1c24e857b09b2 0x1bf419683fb0666) (w 0x14341ba88af06a6 0x1be451a892d0312 0x117c231846508ba 0x183c2cf806b0b56))))) (q (q (q (q (w 0xbbc162818b090e 0x1204039858702de 0x334507407389d2 0x25e04b862e82df) (w 0x5be37e816f0dcd 0x1f2c0d0829d0e19 0x16ac335809710e6 0x191c039872900d6)) (q (w 0x1bea0c4c6ff042a 0x6243e1881b1406 0x171a0c4c07300d6 0x14d42cf84fb0c1e) (w 0x10dc14482f70bfa 0xf0c04b848b10e6 0x15ac03582150c8e 0xbbc39484810b0e))) (q (q (w 0xde204bc8090312 0x1bec383806509e6 0xa76199818b8dce 0xf0c245843711c2) (w 0x62407e80970f86 0x1cc2b5806b1012 0xc8433e8706812f 0x1bf437f82490e1a)) (q (w 0x3ae07587408313 0x25c40480fb0311 0x2b435a418980e6 0x1b9c0b783490166) (w 0x2ce07e80ad8dfa 0x1cc04b88090312 0x62605e8ba0812f 0x9261c5866b0e61)))) (q (q (q (w 0xd5c1a980150645 0xccc55c8256858b 0x1b4c56782c507f6 0x119458386790d2a) (w 0xb2e1e1845f08c6 0x4dc24e84f311e9 0xfec19982570e92 0xdcc3358353065a)) (q (w 0x16ac1e184910596 0xd26232870d00d6 0x1e4c36982b50cd1 0x7dc1fd83330a3a) (w 0x14b429a835303da 0x1194165837706e6 0xf0c248821508c6 0x8541a4806b0b56))) (q (q (w 0x1321a4c073012e 0xca400783430f3a 0x15542de8497015e 0x167c122839f01c6) (w 0x1d3c09480b50dbe 0xd4a026c56b0e46 0x16ac0fc8373053a 0x15ac540849100d6)) (q (w 0x11941a48249009a 0x118c22f83f508ba 0x1c342cf8073012e 0x38e04b84650786) (w 0x7e61628695160d 0x2b214ec35306e6 0x167c2b585f31502 0x1242056c07301c6))))))) (q (q (q (q (q (q (w 0xccc075429d853a 0xf0c14e40eb865a 0x2b423280eb00d6 0x2b604b807301c6) (w 0x247a071c66b0e91 0x2e9c31780eb87ba 0x3ac30b429d8666 0x1f4075c05b0c56)) (q (w 0x5416583750a6a 0xccc5d3835306ae 0x1cc0b3806b0b56 0x85404b80ad090e) (w 0xcb41fd87ea8597 0xc6413984a68687 0x13cc2bd834306a6 0xb2c0718273893a))) (q (q (w 0x121c22e80730ad6 0x38e10a8097015a 0xa7402d86550e39 0x2e9c1a98357002a) (w 0x1c1a02dc2150666 0x38c07e805b04e6 0x59c2b5806b042a 0x2b4243845d00e6)) (q (w 0x54075405b812e 0xccc5d3835306ae 0x13407e818b01c7 0x59c1fa805b0492) (w 0x121c232845d00e6 0x11943868097015a 0x33433d404d812e 0x16ac109860312e6)))) (q (q (q (w 0x3ec04b845d00e6 0x2cc2cf804d015a 0x1c3402680ad00e6 0x42a026c09708ca) (w 0x47202dc69d0972 0x13a40264073802e 0x25e26e8706809b 0x1c12056c4e30ee5)) (q (w 0x23f2026c419009a 0x24431740b3929e 0x42e0fd8a2a81d7 0x149a0c5c61f0ce9) (w 0x1f745784213875a 0x9260ab84f50d66 0x153412f85e313b5 0x20141f642738f1a))) (q (q (w 0xb2e09c8b6c853b 0xd0e30d89710c5d 0xd26196850d11e1 0x107438b84eb0ec1) (w 0xc040be81488697 0x5260888607059a 0x1bc41e385690585 0x107403587170696)) (q (w 0x44430382cd0602 0x52422887d50ea2 0x176a0a4c4150902 0x2c9a0bec4670a2a) (w 0xcfc52a42cd89be 0x167c30743018a3e 0x22a1a5c5c70b92 0x65410841138226))))) (q (q (q (q (w 0xa5c31a42118326 0xde6409872c86bf 0x109434f89bd07fd 0x14540e684bb0cda) (w 0x234c3c088bb185a 0x9521c4c4ff0b22 0x19c410d82c707ee 0x1a741e68a230d3e)) (q (w 0x11ac2118a570d42 0x13fc1bb85910712 0xe2621d836086ef 0xe7e39b806b0e69) (w 0xb0a1dac01f0e89 0x1b3c28143c1878e 0x1f0c12144258ce6 0xc82213c22d0512))) (q (q (w 0x13c4256444b88ca 0x1ae40ef87de889f 0x232228c19102ba 0x164c25d408d820a) (w 0x2ac443644558b2a 0x123635d81570306 0x12c6035804d0ea5 0x142a158c3730561)) (q (w 0x2945d64503864a 0x2eda282c2150146 0xf641f6451d8146 0x227a292c0a30a3f) (w 0x123e2878a23091e 0x26520c5c18b0401 0x13f43c24201857e 0xe1c25745278636)))) (q (q (q (w 0xaec42b8a2a870f 0x13f42d845518b22 0x149e22285268ad7 0x135426781dd0a51) (w 0xc443f0831683bb 0xc5445883108b1b 0x2dc1f943158be2 0x122a05bc573086e)) (q (w 0x2222cbc3c308be 0x14e420040898ae6 0x2e2c5f186708b5f 0x246c02388ea8b73) (w 0x3f441445bd8442 0x176622087788b8b 0xcbc34e45f380d6 0xef422184908bfb))) (q (q (w 0x50427081a88c0f 0x18ae14987fc8353 0x582318c1fb1689 0x67c17f45c38b86) (w 0x12743684635834a 0x19a614782ca8cab 0xc42304c60904a9 0xdb4191466b8c16)) (q (w 0x159424e844e86db 0x127457b8406889f 0x17b646085ec880f 0x103422888c90fbd) (w 0x130c09b848e8ceb 0x12a437584ac891f 0x86c165467b8256 0xb7408383148cfb)))))) (q (q (q (q (q (w 0x251a18ac45d0b9e 0x7d429a45cf8af2 0x161420741f589da 0xb2c12b468581ba) (w 0xb12346c54107b2 0x15f43d146a58d2a 0x97420746ad8bf6 0xc6c44946b38abe)) (q (w 0xd6401a833c8d6b 0xedc245433d86a6 0x35c13246bb88ce 0xd52360c5850452) (w 0x2042367c35706da 0x167c2f7828303be 0x1b460ef85288507 0xe1601283850655))) (q (q (w 0x15fc2fa855904c1 0x9ec0d581d28da7 0xf6c1ee84d283a7 0xff429e88dc84f7) (w 0xeac4da46df8806 0x223400743ab868a 0x1ba4099800e8dd3 0x160c1a089cc8dd3)) (q (w 0x16a41b385288683 0x88406882da8dd7 0xb6c0f0800e85b7 0x160c063883085b7) (w 0xb6a378c2db0ae2 0x12ba16dc6f10156 0x1ac38b4385870a 0x4bc44046f18e2a)))) (q (q (q (w 0x19fc25347118ae2 0x13c413988c68e2b 0x9ce024815f0b06 0x1d8238ac56f0e29) (w 0x113a38bc75700d6 0x127433f8715142e 0x9e44e4471b89e2 0x1f8213cc2930b22)) (q (w 0x9b4081471d844e 0xd8c1b2847e8207 0xdfe29d837e8e3f 0xa6a203c4f1080d) (w 0x15c4435429b8196 0xc741ae4723847e 0x19c415886211072 0x16ca1aec51b1196))) (q (q (w 0xbe614a82f9033e 0xfdc10d84b7058d 0x1a24059846906ba 0x2ce5d383330f02) (w 0x1ca43bd83db06b9 0x2e9c05982bf0ba6 0xdc454140b38666 0x234a1aec2b11072)) (q (w 0x17da25bc781039a 0x12cc203451b8ac6 0x158e2b987ce880f 0x2cea2fbc5791069) (w 0x334107472b89be 0x9262bb8248841f 0xf02280c4ed0a01 0x13b416143c182ce))))) (q (q (q (q (w 0x1cb627187708587 0x4ac0c687f30699 0x249a1a6c48d024a 0xa4c18c83e9116e) (w 0x1cc658c85428e5f 0x15c4117812908e9 0x68c3fe422f893a 0x20e223ac29716ae)) (q (w 0x19dc35484bb088e 0x1d0c3e28744888f 0x5c23a8c74b0d53 0x9b412a417192f2) (w 0x2c411f426f84de 0x1ac02687548f0b 0x1e561ca8bc88f23 0x234a2b5c3730ad5))) (q (q (w 0x130a1c9c3930722 0x7720e2c1c5039a 0xd941f2479f868a 0x172e0a085ca8f43) (w 0x4a454787c90301 0xeae1d588be8f47 0x17ac1d68675162d 0x1574113878d0dae)) (q (w 0x20022f5c1570dc6 0x1e40ef83450092 0x58203cc8c9075a 0x11e42f746d7868a) (w 0x305c36644798b4a 0x1c7e38f80f68dc7 0xccc23289d31695 0x2c405586bc8f1b)))) (q (q (q (w 0x151c4db46bd8442 0x152e2a58a768f7b 0xfb41eb83d904ed 0x190c56947cf87e2) (w 0xf5c1ec836114ae 0x119425b43d78a82 0x122c08685328c87 0x27404d8560821b)) (q (w 0x9242068a5c8137 0x16d204ec5cd0496 0x40e2c888390206 0x1232124c5691115) (w 0x13cc0c684f3024a 0x65c4268832831b 0x103c26685f4881b 0x13362cf8610891b))) (q (q (w 0x6fe0df81c30985 0x110c24583710b61 0x7e624181f88387 0x14f412b89b90981) (w 0x187a261c54107a6 0x13fc0fa45418572 0x1f6629c86b48fab 0x122a3edc4610975)) (q (w 0x20f21ddc3bb08c6 0x67c0c547dd8882 0x1120c5c52d0a66 0xe9403b4045875e) (w 0x22c04183810796 0x5c203bc06f00ba 0x1e9437d41718272 0xe9654786fa833f)))))))) (q (q (q (q (q (q (q (w 0x275a154c2a90df5 0xb6616c82cf0f4a 0xebe2bd85a50bdd 0x2a434482b91745) (w 0x47432d86570c6e 0x191c1bc4637802e 0xd4c46b85328c8f 0x294c0c680928d13)) (q (w 0xb6c37d409382ae 0x87610e867c831b 0x1c2a33ec221148d 0x5923d2c06b151a) (w 0x70c52b416583b2 0x7662c884750f02 0x2c4a3efc28f12d5 0x2ca23f3c40f07a6))) (q (q (w 0x1f143ad42198432 0x1f1438047eb8eca 0x1f143aa47fb8e06 0x6dc0d847ff8ebe) (w 0x6de4a486fa8363 0x1c02096c12d0f09 0x1e443af48018882 0x12c6258875c8f23)) (q (w 0x12a2402c5ff0a51 0x12742b2844f0a06 0x8ba281c13509e2 0x1a1c4f2422f89e2) (w 0x1cbc442415f82be 0x9cc3068a188d0f 0x9ce177848113ca 0x286413185e30c19)))) (q (q (q (w 0xa042408577018e 0x1cbe11484f1093a 0x9ce1778273001e 0xda203fc07f0181) (w 0x1bac2d281090e36 0x12742b28577116a 0xb6c28181930322 0x4262858a588183)) (q (w 0x15940ee8a1b0819 0x574193861d0a12 0x241b1834509aa 0xd9424e84f10aee) (w 0x2e139800b082e 0x15941d9837b0119 0x13c424e82810902 0xdee1d383ca811b))) (q (q (w 0xa041bd808d010d 0x21e24084f1093a 0xc643858a630e01 0x15940058819104e) (w 0x13c424e82db0df6 0x27433a400b84e6 0x15940ab8a5d00fe 0x19d203fc4f1093a)) (q (w 0x4c42d1404b8096 0x3084228882b0a52 0xb6c314807f019a 0x2c278849d0502) (w 0x1bb2005c41b0dfa 0xc9c0d786c3010e 0x12a418c8021004a 0x1c4c2b28131089e))))) (q (q (q (q (w 0x57c397800f069a 0x1ac50c860d0bc6 0xa04240841b0e02 0x1032010c4f1093a) (w 0x9f401081090f42 0xd34035860d0e5e 0xfd420d87011432 0xb6c278849d0aca)) (q (w 0x105c3a240218902 0x2e00586fd0042 0x279441380c1001d 0x127440288c906c6) (w 0x28642ff860509e2 0x22f40af83448043 0x840ae852303be 0x17ac04940218822))) (q (q (w 0x2642fb402589e2 0x64c37585610b9e 0x20141b183670212 0x17fc16d85771202) (w 0x127414080250042 0x15942788a190c0a 0xd8c004879e80ff 0x113c40c81b5026a)) (q (w 0x12742b285770c3a 0x96c07c408789e2 0xec41d984d504ba 0x64440288c906ce) (w 0x15942bb83270212 0x13c424e828105b6 0x9450c85ff0c0a 0x14a2046c2270452)))) (q (q (q (w 0x18643f9836308a2 0x17fc16d8087011a 0x127414080250042 0x15942788a190c0a) (w 0xec4359402180fe 0x8402584d503ba 0x28642ff802500fe 0x12742bb82810016)) (q (w 0x1daa005c6fd09e2 0x2c35b4021883a 0x962ff81ac8017 0xdea025c9ab055d) (w 0x1ac381407f8702 0xb4c47140878e02 0x24e26b8640811b 0x9204cc45f0dc9))) (q (q (w 0x19ec11740258aca 0x2762c484f5093a 0xd8c0ee80790c79 0x127433d8619020e) (w 0x146c2bb841d0aca 0x9427a87cd07ce 0x19643ce80f4804b 0x178c2f085dd0136)) (q (w 0x127433d8407013a 0x2c12585770aca 0x17343e683e709ea 0x942d583a10c1a) (w 0x10743ae4025883a 0x1f34012802100d6 0xa4c34388028043 0x3ec43b40258882)))))) (q (q (q (q (q (w 0x27404d879d01ea 0x19ec2f185e10bba 0x159424e89f11432 0x15dc126870d0786) (w 0xf9c27a800b0496 0x1c0c01087cd0b56 0x26e01b85048043 0xaec517883b046e)) (q (w 0x21c385409d842a 0x863e683e70042 0x85412a809b04a5 0x8620b80208137) (w 0x30615d82b90a9d 0x3e612a821d04b1 0x4265998b351179 0xa4c0aec2151755))) (q (q (w 0x6b614b866882bf 0x1bfc38586051431 0x22b40ea88a083bf 0x17fc544870c83ab) (w 0x1c9c4f88a190a1a 0x77e0ef86ff0d6e 0x186210ec1951665 0x12742b285ab0836)) (q (w 0x19442ef422f89e2 0x106c1f2860d0a42 0x120401081351432 0x12742b281df05de) (w 0x4d61b286b713e2 0x16a42f485e70211 0x8ac38a83e513f2 0x4d40c98509025e)))) (q (q (q (w 0x13c424e800b0496 0xd8c00686b713e2 0x1d8c227400d86ca 0x15dc127822f001a) (w 0x16ac010800b0496 0x27c4278849d0aca 0x24127400d8d6e 0x127427889f1001a)) (q (w 0x84005824b0aee 0x1c2a004c4170d6e 0x3600484f10c52 0x3ec08281ff05f9) (w 0x1c3415d82ef05da 0x12742e181df001a 0xeb42bb800b0496 0x1adc4f8802109e2))) (q (q (w 0x1b4410e81dc8213 0x15dc23f86d70a52 0x3401084810496 0x13c424e81090016) (w 0x42620b86b713e2 0x7ec17e80fb00f1 0x106c38586f103ba 0x2401084810aee)) (q (w 0x2c006870d0576 0x1274084836703be 0x105c35b89f109e2 0x2e0fe81768013) (w 0x363a1806b0e89 0x95407c84ff1285 0x1e628a84ba8043 0x16ca084c4670f9d))))) (q (q (q (q (w 0x16ea09ac297043e 0x64e297853506de 0x14ca0eec2b50a81 0x17fc18a41df92de) (w 0x8760f28af483ff 0x2e7205bc0b70df5 0x11f42d6421f92ee 0x11ac16084468457)) (q (w 0x234c49a8201170a 0x200a117c59115aa 0x1e2c37d424f8526 0x89611286fa84b7) (w 0x77a013c0270df5 0x66c4b141df8a2e 0xa4431a82ff1392 0x9ce1e187d484bb))) (q (q (w 0xd6213ec641088e 0x1002140c56b077e 0x71413d8731012a 0x2e141a783510c36) (w 0x145c1e681df0a02 0x14c1cc859109de 0x1a8c10c427b80ae 0x7d449682990ce6)) (q (w 0x186c5c283bf0a1e 0x12ec5ab850104fa 0xe642c884ef04f6 0x2caa0fac05700a6) (w 0x19c43368621012a 0x12dc1ff834f0faa 0xf6c23483fd0642 0x15c029859103ea)))) (q (q (q (w 0x48609086fa812b 0x1bea0fac2410df5 0x99c37d4219848a 0x90e12186fa8483) (w 0x1bea122c2a10df5 0x2d437d4267854e 0x91e12386fa816b 0x1bea11fc23f0df5)) (q (w 0x2ac37d427b8ae2 0x2c605886fa8157 0x1bea13ec5670df5 0x15cc37d42998ada) (w 0x49e09386fa8543 0x1bea110c2210df5 0x88c37d423b8476 0x4a609486fa8447))) (q (q (w 0x1bea097c12f0df5 0x8f437d41338266 0xa9e15686fa847b 0x1bea156c7ed0df5) (w 0x20c437d42af90ca 0xb6e48d86fa85a7 0x1bea00ec01d0df5 0x1a3c37d42ed926e)) (q (w 0xc8644486fa862b 0x1bea193c81d0df5 0x23cc37d434d920a 0xd8e47b86fa86a3) (w 0x1bea1b2ca050df5 0x249437d41e383c6 0xdbe3cc86fa86cf 0x1bea1bdca470df5))))))) (q (q (q (q (w 0x292c37d409f813e 0xe8652486fa8703 0x1bea1c5c38b0df5 0x8b405c43a7944e) (w 0x7860f086fa8173 0x1bea116c6c90df5 0xea437d43ad97aa 0xa1614286fa8753)) (q (w 0x1bea1d8c6d50df5 0x7a437d40e981d2 0xece60486fa83d3 0x1bea1dfc6830df5) (w 0x29f437d42f185e2 0xf9621386fa8797 0x1bea044c0890df5 0x16f437d44078ac6))) (q (q (w 0x109e37486fa8823 0x1bea227c7230df5 0x1e8c37d447d8e22 0x12de3de86fa88ff) (w 0x1bea26bc54b0df5 0x1af437d44f18f0a 0x140633e86fa89eb 0x1bea16cc2d90df5)) (q (w 0x75437d412d825a 0x2e275800a83ab 0xc34281c3a50f91 0x4dc1a484aa8a13) (w 0x13ec29983570a92 0xf040ba8319022a 0x2364005889d078e 0x13a42c381fd00b2)))) (q (q (q (w 0x2c3c1ab400b82ce 0x10643fd434982ea 0x9b44b78b748a17 0x2d5c57f852f16de) (w 0x16445c288d3126a 0x17d426685f084db 0x88c2b044cd8af6 0xe1c1f9451b8b4e)) (q (w 0x8ee192855f0476 0x1882192c1e10fe5 0x47a1c3c2cb0866 0x8ba08fc4ff169a) (w 0x1ac385422f9512 0x13fe20a87fa87e7 0x14a62a285550431 0x103a2a0c7fb0e11))) (q (w 0xdd41eb454b819e 0xf021ebc3ed07e2 0x13ac0bb43c18b0e 0x1f6a2b0c1fd00b2) (w 0x1104493456383be 0x1ff40ee84488acb 0x224c0a50136 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(4,2040039),(5,135248050724881),(6,1139528367697559616),(14,103363288014900),(15,66527433515093),(16,37782326343120140485443588),(17,66800826099900788803485832),(18,8559852253486671994933),(19,1121499673590276148),(20,9003056067342853505173),(31,9076843046387410083975),(34,15436669071),(37,38386973868998526354497568),(38,139102516093015),(45,222852783929048798170506969120),(53,16979255381),(54,38386900045998382567800838),(57,1315075283132653589),(59,1008903084292841607),(60,38388006958742391746936878),(61,3837138962656239214599),(63,131406673617037),(64,237713202851774116047855476780),(66,57430728615622984956411912),(67,16980295892),(68,990909030104334388),(70,1040437629077045423),(71,76775866388575340004229286),(73,309512213788597724866498904108),(74,314474553374853472174760861705),(75,15436030057),(76,53332421566486),(77,3173222820734921252885),(78,38386567995586860485615652),(79,959351393092788276),(83,761165517469425716),(85,10000425012),(86,1144040757646008425),(87,1148555360443424943),(88,10000310324),(89,314474553005995162341541863468),(90,14295408692),(91,7859258839083149664308),(92,116558232870965),(96,274853519207739438184538759212),(109,9076838537839242788999),(112,224854490431537),(113,31435871731116694447652880),(116,103366375317556),(117,378315014492176388),(119,1148540513009492114),(121,563017029805056045),(124,2287643987311497232388),(128,123159665344633),(129,38388006873149258003284014),(132,38386973869007323789426694),(133,571992890830938153),(134,5172633493306766785719396249239600),(137,68009752068149049088393352),(143,37782953514402599168942084),(144,95119098552372),(147,92919806599220),(148,11342749748),(150,103365703934004),(151,11611185204),(153,11074052148),(154,563017027187785773),(157,468430991464464431),(158,1819489987813892140),(164,139103321989303),(165,252558206272996199300352745478),(166,257522358731418487443280674820),(172,31435023059277269992579092),(174,2398355985748178935849),(175,4611978786491718869033),(176,609136625549358428175966994566),(178,1035932929870848134),(183,92918665101328),(184,3837170492802037260324),(188,124807321936022),(189,82469814706185),(190,69825498570814),(196,1787976884513071108),(197,272378243665860954894954201104),(198,15503646772),(199,1315084628981489668),(201,267426484357400283168182239276),(207,106115557081140),(211,35737819275296),(212,463906499438387236),(214,309503447969474753250602401796),(216,1099005867595374765),(219,118210453495860),(223,468430990793383983),(225,563017030140936269),(226,468430990793498671),(227,30239925592079),(229,563000536124137532),(233,12819341489),(234,9445881489757880590388),(236,314474552489441285133971152949),(238,1751935993403334700),(239,572024229865324591),(240,12282011700),(241,140750441553972),(243,571992889958408224),(244,9445881489758484693044),(247,14610109568643242491937),(249,68723436593188),(250,1098981675118133300),(252,257520848127785008541058302022),(255,140204444229727),(256,69826370822199),(258,106115355779217),(261,69825498669118),(263,1040437629412630673),(264,102816216842384),(265,131407076188334),(267,32989308690452),(268,1098976176620339252),(270,97314161885281),(271,3837283089940084023318),(272,12282388532),(273,12550823988),(274,12013690932),(277,9408771827179080302737),(278,9408852893623519445044),(279,38388006954236043139383351),(284,3320765255824391282704),(285,604183051339310117938885984308),(286,103914923008052),(287,103365100077108),(288,1107989974219931700),(289,1098981675118002228),(290,106115557187636),(291,9002857882567748780084),(292,1139548159443697837),(294,4686035998007800537143),(295,563000535318700052),(301,1121500773102043188),(302,562985691106353184),(303,104465886920854),(307,106115557072948),(308,1130507972356915350),(310,572025879535648872),(311,33539064520726),(312,57179302404103),(313,68725986664489),(315,3320796782121629925382),(316,572025876515373109),(317,2007092),(318,16712114228),(319,7010614031154278482062),(320,563017030610558984),(321,77380661434359821083853020),(322,999905232430628916),(332,16980549684),(333,87970863521927),(334,414377898989232148),(335,4575067281746565644332),(336,16443416628),(337,66527366406229),(338,4649079440771954163756),(339,139100905906228),(340,139101174472756),(342,8560158540048412770356),(343,1098981675453677620),(344,57180846399558),(353,9150684031233361780753),(354,11953958580309893677126),(355,563003834994483255),(356,106115690905654),(357,17531453724441157293981700),(358,56630687957060),(359,12953575596),(360,140200686117036),(361,9076897063189559279668),(364,106115691085876),(365,1148524020133707828),(368,140200551833772),(369,17114325164),(374,17114259508),(376,1153058408032968756),(380,563017027993190445),(384,9408884439714182652111),(393,12953510054),(394,1153060604707446836),(400,1098976177224319028),(402,12282159156),(403,139100905914420),(413,10805321820),(414,98531291680774055686422596),(416,8560329705974398378119),(417,37782363308647188701167620),(420,4990062091780815244786372289306632),(421,626472622282292606750177099964),(422,1107986125392363572),(424,124807187562548),(430,572025879132741702),(431,562979093835259945),(432,224306412503116),(433,124805576818740),(434,92918665863220),(435,1121500773101920308),(438,1459212464192790532),(439,10000318516),(443,4686036004605272973367),(444,3468379745205874638852),(445,117109935079476),(447,572024777003687974),(448,100616656551988),(450,9003074081741362987149),(451,8214633398538551623253020993798148),(452,15053106167432971141196),(453,117110941753396),(457,69827377635407),(460,8523538511),(462,591804860204249767501827850386),(463,1139528367697477686),(464,100616321007668),(465,53332488495121),(466,106115422822452),(467,1148554809747972148),(468,864760401983094836),(469,347129557624270270462335984005355933057158),(470,1148518521434718260),(471,9445881510652762874046),(472,633902377621486702609304911924),(473,8456159284),(474,7896071221203576725568),(477,53332488675407),(479,1148557006153785396),(480,1098944836511539217),(482,468427692124217361),(485,1139538264241578036),(486,69827176153135),(487,15034097808),(488,138554371514557),(491,2576135918400793430707230954848276),(498,1098976171250917428),(505,8322211925),(515,117110606028852),(518,631423173033954123608812273836),(520,1148524020133584948),(530,4575283464424686731308),(531,8560307180824805031988),(532,52232909922324),(533,495453137709432877),(535,1076464776828543126),(537,468400752277372935),(538,9335052421375286984858),(542,37782363340203724858834988),(547,2576175533691123951939648359972910),(548,1744497695367980596859885213515797),(549,69825901371479),(550,139103322218702),(551,103364026220596),(552,1044962119425319062),(553,906210193905181372408134221865),(554,563017580701925422),(556,138553499295956),(557,53332622712849),(566,140202699604172),(567,4649007398023202455628),(569,1148557008704381135),(570,572025875844210733),(572,1153061708849963198),(574,1139534963693428788),(575,1044941227764793396),(582,42374213577181429352227435052864430230),(583,453124442385403416657292615750),(587,1148555359436914863),(589,9408979022453518598337),(591,76473782561665268489617573),(597,129757942939812),(600,1139533865389334624),(602,9482747976646218530880),(603,137999716352052),(604,1819489987679658030),(605,4612176960270029504558),(609,609133602643964089856338354214),(610,131407277514886),(613,104465886920836),(614,631424382218050680967256342718),(617,27203708948694015183831046),(619,116009483796532),(632,103365099954228),(634,1107994922022248500),(639,15101231225),(640,117110270623796),(641,106114751733812),(642,25995041347460474903633926),(644,7121298999746523037748),(645,15101247609),(653,77078097897519442973646900),(654,1787975784867209222),(655,50583239294995),(658,50583239565331),(659,8389304397),(660,135800693096500),(664,140204444147890),(672,16644751572),(677,1108007568553951430),(679,38085258954455229361668140),(680,572025876515356727),(681,118211661512887),(688,66523205238801),(689,21104030036376312592727884936371617850),(690,4612172460519162650677),(710,9445602263833949544608),(715,53332488708183),(717,140754602934455),(718,59380607868976),(720,106112939622536),(726,8191286718314249896081),(727,67625804152854),(732,14905541220391402815532),(733,4095641104608263618604),(735,9445881505701604622486),(736,60479649480745),(738,436884902009708561),(739,1153060608667254972),(741,3837386676579804192790),(744,57179973722149),(748,9372080965826292457557),(758,5192928283521803565768476363849872),(760,1153061708313116862),(761,9371513496330056687701),(766,1824007332947394631),(769,9408965503957450809504),(771,68725986926624),(772,38083524775852071021019158),(777,213856219611140),(778,69822218338743175975985174),(779,216055242866692),(780,76171329691788980860321924),(781,218254266122244),(783,213858904293420),(784,222652312633348),(785,3318039),(786,224851335888900),(787,463918595878346759),(789,562985691240636452),(790,609136323133165828765366542398),(791,378313914779222020),(792,562985691710398505),(793,3252501),(795,215426956676192526798804000789),(796,3350805),(800,3320765255823988736044),(801,572025878663061551),(802,4685941425714630418487),(803,28412966872745219692077060),(807,3318049),(810,1044962120432017574),(811,3252517),(814,1008928926910283980),(816,3252519),(817,4686035992509705363511),(818,66527836340304),(819,9408915964910768808070),(821,628949711434202874278854492320),(822,217707194990636),(823,631424986976103888759909777558),(824,222105241501740),(825,224854020571180),(827,213861052039244),(828,216060075294796),(831,119861063303365),(832,4575080794195117850661),(834,999917328870719671),(836,609136323133165816120043143216),(837,1148555358832615535),(838,210474894029341685010047090692),(841,3219781),(842,3252549),(844,3252551),(845,179771359150084),(846,222657145061452),(847,26643054691),(848,217709342736460),(850,14647183215071488213062),(851,4464575966839121977352),(852,963886881375723584),(853,1035927981732978822),(854,9408979025751449460929),(855,792729753027379335),(856,4686035998007666155573),(857,74357129229051205103542439),(858,53332018872397),(859,2039904),(860,1040435979809554582),(861,69825498677327),(863,3187055),(864,118209782268051),(866,138542827675701),(869,27203708975713965157310508),(870,4575283472122610548780),(871,11953958580309222031364),(873,9408911456361728368806),(876,1148557008704118973),(878,1764713253186938012756388855562244),(879,727940178971566247381821734952),(880,1148518522240204950),(881,2515288688985080321183351654653972),(890,69825901322327),(891,69825095983126),(903,9408965508355497320620),(907,1139547059529613432),(908,140204712665279),(910,860288146155643045),(911,628941247699001404818180980878),(912,3099323250600973582342),(914,19647369106213181461676036),(915,2039894),(916,51682885427219),(917,69825901289534),(918,1135033558257049705),(920,36876001039406278252265522),(936,1117010369560707136),(954,571987392802971689),(957,56631157776466),(958,77380661434359820144066734),(959,1035927977974374454),(960,69827377741886),(961,51682885672982),(963,69825297276990),(964,56631157776406),(966,6752080345311889596503),(967,69827176489022),(968,1139537163924217958),(969,34088551882774),(970,69827377619015),(971,468430989786751023),(973,1744992),(974,1237124),(978,53332153114644),(979,563000534983155748),(980,1148524018187550862),(981,9445881522748867059900),(982,14295408774),(983,391843407506776071),(984,544996034964226096),(985,140200014823574),(986,140200014921878),(987,7084351447509968093238),(988,1040437629076996246),(989,9482639868267211178126),(991,572024229194113079),(992,105007051849766),(993,9999908916),(994,8120885333),(995,387322213545590788),(996,106115355779241),(997,30240126828564),(999,414377900196921350),(1000,140754602696880),(1001,1148522370866495638),(1002,68724845813801),(1003,1139538264241840292),(1004,67626475364429),(1006,68725987065941),(1007,68725651234869),(1008,105015844151461),(1009,19647295310230786880356356),(1010,572016533216559145),(1011,4990022472862822023681256242978836),(1012,56631157776435),(1013,1144031967324389497),(1015,572008835561537558),(1016,100615448477828),(1017,12282159236),(1018,9076897086833086128283),(1019,69827377725500),(1020,9482747966750613733440),(1021,14363033721),(1022,32989040255012),(1023,1035945576267456614),(1024,116556621946973),(1025,563000534983155732),(1027,572010484829167686),(1028,6510329888),(1031,34088551882790),(1034,2140029502323630850052),(1035,3320792278522472734724),(1039,130299107868720),(1040,68727664451629),(1046,138551351550127),(1047,81919790981188),(1052,69827377856604),(1053,571992890495377446),(1054,6510329948),(1055,14966071388),(1058,35738154770464),(1059,6510313504),(1061,562985691106377760),(1062,140204578291884),(1064,53331011903496),(1065,30240126844950),(1066,68727664549933),(1069,414377898519330836),(1070,73753035303646265017598037),(1072,9076653868811292082326),(1075,1148553160883421371),(1076,1040433780048076967),(1081,32989040254996),(1082,562985691240636436),(1084,68725986992160),(1085,57181114777668),(1086,4058752127206357917734),(1087,563009333223923732),(1089,68725651431484),(1091,9003056067342383816868),(1096,1148524020133937302),(1098,9408965512754617868478),(1100,79171347292193),(1101,495453140528291910),(1103,4058752127208035762198),(1111,1148555359906676919),(1116,1148557008100139191),(1117,69827176489054),(1125,38387490413869084560539692),(1126,468430992404308006),(1128,4058752127206894788649),(1129,69827377872990),(1135,1639378441399410732),(1136,4949452701289053749914950640992326),(1139,4990022472863264745527480802885670),(1140,532369531816794499237045960839),(1141,1148524020133937318),(1142,9408979019154983493822),(1143,69827377815646),(1148,468418346275381265),(1149,1099002564899086405),(1150,56630687973398),(1152,1108016912255041711),(1156,6752183940747769995358),(1163,9445602261084432236694),(1168,954842291477291049),(1169,3136320334185749331972),(1171,563009333223759925),(1172,57181114761224),(1174,486445939729899561),(1175,572013783363805225),(1178,69827377872958),(1181,9076766473646993752159),(1183,224306882363473),(1184,9335151500565008507053),(1185,68726725247027),(1189,53332421550148),(1190,140204712845505),(1193,3837386691973973729321),(1199,53332018831392),(1200,572016533284118608),(1202,4648867771589467684908),(1203,4648867771589669011500),(1206,9408965508355497582782),(1213,68725651152941),(1214,68725651284027),(1215,468430992672219143),(1217,633902377325937933076073472041),(1218,1135029716073300092),(1221,69825297129531),(1222,572024229395554336),(1223,468396903785209861),(1225,5172638446277990141194655717916862),(1226,69826370846779),(1227,1837521980522930254),(1229,68725584339004),(1232,4648863265240792809516),(1233,103912372674652),(1234,68725584339012),(1235,12819292332),(1237,1824027674583752780),(1238,1783495277937418316),(1239,140202162446514),(1240,468427692862636064),(1241,906210193905181372407999758382),(1245,9297978721614351212598),(1247,4686035998007800373303),(1248,9408965512754617835710),(1249,463906499438460975),(1250,42374132388109497791028127430919815206),(1253,6913015887),(1255,126455112474729),(1258,55313042283380487756718167),(1273,869299194305134737),(1280,445905846972022855),(1290,572024229798092855),(1295,106115489988780),(1297,69827377815614),(1301,571992890830938160),(1302,571992890495352854),(1303,571992890495377430),(1305,138554371571901),(1306,495453138984640553),(1307,562985691106394148),(1308,103908211408928),(1310,752158319288533062),(1312,7932955736241568268438),(1313,1148524020133838998),(1319,139654017433777),(1323,38386715538020300621275180),(1327,563017030610559046),(1333,563000534513369133),(1334,16040902799),(1337,572025879065796695),(1338,631424986976139899957829845014),(1344,76473782561597640269111313),(1347,9261373532570748764310),(1348,572025879535558743),(1359,75323526479940),(1361,33539064520742),(1363,495453140528414807),(1366,54432000286740),(1370,30239120080915),(1371,47832447107091),(1373,234198726703366148),(1376,1747425245675167748),(1377,8818336396986193051784),(1380,57179973738535),(1383,37480759160173565156376652),(1385,10256777048639016419346),(1388,38386900045993434027507756),(1391,1022438075987951764),(1397,1134986279256858705),(1398,27203967239144242988359686),(1401,17531416839961858464342022),(1402,60480119644208),(1404,468427693399597124),(1405,4058752127205888040982),(1406,18135842874295424141901830),(1410,234199826416320516),(1411,1783478785128718412),(1416,130857387352233),(1417,563003285440184340),(1418,572025878663061566),(1422,1108003718115508390),(1423,463904850171043881),(1424,3837386668332997222408),(1426,463901001746030614),(1432,963883583311110295),(1435,572008833883758630),(1440,118208238616712),(1441,118210252169382),(1443,17114259622),(1444,1842007985816510510),(1445,572013783833829438),(1447,68726725238869),(1451,69827377856572),(1453,50583374045252),(1456,35738289143849),(1458,563003286044237904),(1460,34088820334630),(1461,69826370871355),(1464,68726724976693),(1467,35738289143853),(1468,68723839320109),(1469,495453138984509485),(1470,60480119504941),(1471,30829748429675369062522886),(1472,4058752114562175590433),(1474,563017031013433421),(1476,57180980633668),(1483,554003234286264358),(1487,136354475966551),(1490,2140029502325107499012),(1491,468430991934283783),(1492,468430992672546863),(1495,563017030140862524),(1496,50583239294981),(1497,468418345805676589),(1498,414377900465774601),(1500,57180980633648),(1501,319784162389303300),(1503,468412297619251205),(1517,314474250516281330905391939660),(1519,53331011903495),(1531,1819484489450373164),(1538,3136266277794537988117),(1542,106115691372716),(1543,468400752277233669),(1551,15053115172981817532478),(1558,69825297080375),(1561,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7260e481cd101d 0x16d453585951749 0x159e1c5841e839b 0x13ac0f581c90a65) (w 0x12dc29485ec8ad7 0x15c611282428adb 0x4c425781b90059 0x4c60f5813a805b)) (q (w 0x144419c889b07f9 0x12ec136413b88c6 0x9b601a86248373 0x7dc11981a30a5d) (w 0xf0c56441a38522 0xce6145821683ef 0x14b21fec3c30cc9 0x34c07344bb8772))) (q (q (w 0x15a4121452f80ba 0x4cc27845738552 0xc6c1de835289e3 0xe445bd8bb88aef) (w 0xf8c06b840e8723 0xdc3c940d78b0a 0x29ac2244589901e 0x1126149824f042a)) (q (w 0xedc24581ed1771 0x474329861f0cee 0x943d386b509b6 0x2ebc29c85930b2a) (w 0x164e12780a50526 0x164c2d1c53b14d5 0x1a6a2c9c293175e 0xcf41ec8035014a)))) (q (q (q (w 0x1ad42bb83f11252 0x1f3a052c3c30636 0x20bc12345a98a3a 0x10ce2778432848f) (w 0x1c5a2d9c41909fd 0x10642d98415083a 0x16f6093823e8b67 0x23f21c3c3870ce1)) (q (w 0x41403b45c387ba 0x93612683f28b9f 0x161c16185450015 0xaf456c454582ce) (w 0x288c4778b8516d6 0x17762c888550a1e 0x37c0ad82e51481 0xb9658886f882b7))) (q (q (w 0x12f2074c0e90df1 0x14dc5cb851d0076 0x25f42da88030cda 0x44136403b8526) (w 0x11fa136c35906a6 0x11fe27983a510d2 0x11fa13cc2bb04f1 0x1cd2156c4f3055a)) (q (w 0x2004385447f9376 0x1d6c0358764897b 0x134433384d48bbf 0x1cd43e287368bc3) (w 0x179e09486f88bc7 0x1c0a082c1050b59 0x61c37c45ad8826 0x1c0c20a8704830f))))) (q (q (q (q (w 0x17ae13d82428bd3 0x90e2a4855d0485 0x20042a4c7f70e19 0xc5a2fbc01d0512) (w 0x12043fb82890c16 0x20040f285ab0b0e 0x183608384130e1a 0xcb406483e31275)) (q (w 0xf0c428800f0916 0x15f4027805d00c2 0xf8c0fe86e687c7 0x7f420984bc83fb) (w 0x1c0c37c860d0b56 0x9ec10c41fd8bd2 0xf8e08a80ab044a 0x17dc23d84970cdd))) (q (q (w 0x99c0cf8413059e 0x2c400e8529096e 0x152200ec0cf020e 0x8fc207828908f6) (w 0x394067852909ae 0x19c20980411002 0xf8c0074041803a 0x45400e804100ba)) (q (w 0x17a438181fd02ee 0x86200ec6f9009e 0x72020c0ab044a 0x4b200ec6f909de) (w 0x200441f406784ce 0x1f9a072c5e9016a 0x34c050858509ea 0xdbc2f487030dfa)))) (q (q (q (w 0x30c137868c825b 0xbc18f80070c7e 0x6941f683d907e2 0xfb429c85b5001e) (w 0x2c4050812d10fe 0x17a405a88010156 0x4b618280f6800f 0x1f0a0bbc06f00ee)) (q (w 0x1e37c80e5000e 0x1c072c1071681 0x1b9a003c703003a 0x17a41e186f90a8a) (w 0x6962b086e6803b 0x15ca0bbc10f02ed 0x19720fec0ab044a 0x1bc0bb802306fa))) (q (q (w 0x1741f38481019e 0xaa4278800f0a5e 0x740f1810f03fa 0x1c0c2f480070e16) (w 0x1fd424f81f48047 0x10142048223050e 0x5dc182820501e2 0x34c14c807700de)) (q (w 0x7f415484f1001e 0x12040f18023021e 0x1c0c003870b0bd2 0x104c3804007803a) (w 0x17d2003c703000e 0x102c0cf83091586 0x18c2de82d1096e 0x34c0078067024e)))))) (q (q (q (q (q (w 0x760f4857d0192 0x17c0318365001d 0x1aba00ec01d01ce 0x14240cf823d0612) (w 0x2c4055800f05ba 0x200419d81e9003a 0x17a41c583bf0e16 0x287a00ec703000e)) (q (w 0x4a43e481f51282 0x10dc1548299074a 0x6ea011c38b097a 0x4842838351070a) (w 0x140c1548299143e 0xcec18b40678716 0x32414485488193 0x120430580230a06))) (q (q (w 0x74033870b0b0e 0x1e38485e9000e 0xd3200ec0ab0ae1 0x105c003402381aa) (w 0x105c38440078e06 0x107c203800e80cf 0xfd42b340c98536 0x13420f40d3800e)) (q (w 0x41c16c83110c16 0x3c6384800707ea 0x743d480ef01ed 0x84413d844f007a) (w 0xfd43ce80c901ce 0xb7418680d3000e 0x17fc278810701e2 0x88c11f822d0b1a)))) (q (q (q (w 0x1eea064c1070bd6 0x3c0cb80cb00ea 0x894278812f05b2 0x8fc2f582230b1a) (w 0x1c7c30c4075820e 0x32c073803d05b2 0x106c2c584f1001e 0x163403a80f10c0a)) (q (w 0x17ac2a68223044a 0x90c00383f5020e 0x150201ec0c9047e 0x1c1fa841d0832) (w 0x2d5c1bb87f680eb 0xfd403a841e8193 0x3c61f380ef800e 0x128c034838d08d9))) (q (q (w 0x17c409984a50b4a 0x75c2b685ed079e 0x11641228307040a 0xe9c2ba82a907ce) (w 0x1f4413382d1033e 0xbc401e80f100ea 0x1c22034c3e701e2 0x45437c841b034a)) (q (w 0x1f2410283070ada 0x99c16887d1048a 0x1a60348701007a 0xafc5b2807916ad) (w 0x119458a83c911a6 0x1c38686e70dfa 0x6f4154870b0512 0x32439c410f833e))))) (q (q (q (q (w 0xa24003810f0eda 0x7a064c2a90e16 0x1a4064410f89d6 0x1a60f1803d00ea) (w 0x1d415485870c15 0x3262e6803d00d2 0x1c2c4d1841b1001 0xf406487090552)) (q (w 0x12d426f80a68193 0x1c17780090ff2 0x29c03a80d2814f 0x1152053c0690716) (w 0x34e2da85b70776 0xcb4383807702c1 0x23e41a982cd0dce 0x14a426b80890632))) (q (q (w 0x10c433f41218df2 0x27c11580f70112 0x1dc21380c507be 0x48408a81a500e2) (w 0x3a038c6f909d6 0x129409980b707be 0x225411d83688113 0x22425b837b015e)) (q (w 0x15ec29086e700ee 0xf0c03884f90a8a 0x6f437c80d3086e 0xd8a038c2a10512) (w 0x10dc0388adf0942 0x1c2c144870d01a6 0xc0c18480750552 0x32405380690616)))) (q (q (q (w 0x3bc0cf81bd000e 0x1c32038c709007a 0x1a406480710bfe 0x2382034c0750e0a) (w 0x1fc2038c46b0726 0x1c2412d807586ce 0xf41338c0d03c2 0xe04034407780d2)) (q (w 0x1be408787008113 0x1de00380770112 0x15fc05d890114e9 0x16d4386858f05b6) (w 0x22611087f71106 0xf0c19986a50d41 0x110c21d87070276 0x30341f382890112))) (q (q (w 0xaa4385800704ce 0x67c046838b139e 0x1a4110803d00ee 0x10443f882da8113) (w 0x1db4287848e813f 0x1c0f08333013e 0x2343b3838b139e 0x1a41108077033e)) (q (w 0xf4154870b0112 0x106c03b40898e12 0x7a41d840778112 0xc9448b40898c02) (w 0x1dc088803d033e 0x124c142403d80d2 0xf403480770702 0x143c199848e807b))))))) (q (q (q (q (q (q (w 0x1d6c03bc4e900d3 0x2d40a480890e16 0x1c3e281110966 0xb040dc4089807a) (w 0x1bd4511820108d6 0x143c26e85911176 0x1cd42d9870b011b 0x2d400387c50112)) (q (w 0x164353409f807a 0x75437c86ef1242 0x27c3f5860103d2 0xfd43e280890e6a) (w 0x444003803d016a 0x7a02cc41d0e12 0x1f0c01e408989ca 0x2843d28704813f))) (q (q (w 0xf402c8007013e 0x27e056801e80b3 0x17c37c40a78eee 0x124c0968112815b) (w 0x32c0f1806f092a 0xf41b7805d0222 0x1c01e80b5173e 0xf1c16186f8800f)) (q (w 0x17402f82ac80bb 0x1d5400386ef04f6 0x2d4078836f00b2 0x243834007807a) (w 0x1e02c8007007b 0xf41ea81ff0ef5 0x1c1c225870c807b 0x1adc01e800900b3)))) (q (q (q (w 0xfcc393403d8e4e 0x106c01e870080bb 0x17e27b86f8807b 0x134a037c1830df1) (w 0x214c1dc836d07f2 0x184c0d6856b0d22 0x8543d781190dba 0x2be14783db07ba)) (q (w 0x6414085fd06a9 0x5c4317867100ae 0x1c8414780af0f96 0x13bc29c83dd07b6) (w 0x2be10a835f0f5e 0x150c2c884551365 0x2adc34f86db02d2 0x85436e866d0ce6))) (q (q (w 0x108c50040b78232 0x21cc2da837909fa 0xa3c2ca8b71058e 0x5d2062c2150f5e) (w 0x15ac09c81eb069e 0x13bc19980c5016e 0x464057821506be 0xadc0f88672816f)) (q (w 0x79c5a482fb05fe 0x3261b88424818b 0x3aa065c4fd12c1 0x3ae2c480d3802e) (w 0xc8408a89a70109 0x13bc110827b0742 0x107420a8540810b 0x226438240ef8832))))) (q (q (q (q (w 0x3ec05880e700c2 0xb4a030c0cd01de 0x23a2078c27d0af2 0x3bc38241118366) (w 0xabc3f0811081df 0x90419389a705be 0xa64043858502b6 0x4243c041118442)) (q (w 0x2842c282410566 0x1c0a017c7c3005e 0x1f0c050802f0f4a 0x3c088870b097a) (w 0x2d405588990e1a 0x18406682ed01f6 0x1be40428708805f 0x13c07e824b02de))) (q (q (w 0xbc07880fb01ce 0x1c2017c0cd01de 0x1341cf4061865e 0x155435940718e6e) (w 0x3be2cf86ac810b 0x264a078c4e10261 0xa4c1f240fd8012 0x44633183f28213)) (q (w 0x1e2089c0090999 0x15ec2f040798a2e 0x4a62bd848c8243 0x2ca096c1190db9) (w 0x81c37c40b389c6 0x4ce10486f88263 0x1be2091c1230df1 0x83437c41498406)))) (q (q (q (w 0x58627986f882b7 0x1be2032c0650df1 0x49c37c406380c6 0x53e0a786f8824f) (w 0x1be20a8c1510df1 0x55c37c415382a6 0x49609286f882af 0x1be2095c12b0df1)) (q (w 0x60437c415582aa 0x5d60bf86f882df 0x58a0bbc1850df1 0x59c27c416382ce) (w 0x5fe00f822e82cf 0x6062c1815709a9 0x12c20c1c56f095d 0x3a0c2c3f50b66))) (q (q (w 0x2c720cfc0630d82 0x55400741a58b0a 0x22442ac8128835b 0x3f2094c5531486) (w 0x156413140fd882a 0x3f62c182e901fa 0x6ce17585210225 0x119c24181df0c81)) (q (w 0x1d220dcc5910886 0x4720ddc009007a 0x187c06186530006 0x12e414582910c46) (w 0x9540a38235046e 0xe10a82530136 0x3dc2ab80450a95 0x1c92022c47b0cde)))))) (q (q (q (q (q (w 0x30e12b880f0072 0x1ae208ec15711d5 0x60460683450092 0x6f628884ba828f) (w 0x60a0eac1550995 0x1574316418395be 0x2ec12f82650566 0x75e2c181570c2a)) (q (w 0x5d20b7c12b02dd 0x37c12f41238246 0xa445bb40df82aa 0x20b40b1826083bf) (w 0x14fc3e0896c83c7 0x50446889530a1a 0x3440aa8a4283d3 0x2c4093823e81a3))) (q (q (w 0x67e0ab819e824f 0x7c60c386ab00dd 0x97c132871d02ed 0x97c0a7819682ef) (w 0x7f637082e1044e 0x48a0ffc2291121 0x1034007813100c6 0x15342ae855f0452)) (q (w 0x48e08e80d102ae 0x6600d80190f95 0x1f2c439828f0259 0x8061478216825b) (w 0x80e200839507fd 0x6542ac855d0755 0x47406881570322 0x47616b857b0246)))) (q (q (q (w 0x1952091c0c703fd 0x21120cac15702c2 0x42601782210212 0x21f20bbc17700dd) (w 0x49444341ff8282 0x169c1b48521032e 0x17bc1d785f10a8e 0x1fc0414205893a)) (q (w 0x29b43d881e50116 0x4dc473407f8a1a 0x12640bc81a50bca 0x3542be855d0ab6) (w 0x141c09284a88107 0x18c007408b8ad2 0x6d40c34125815a 0x131404241a5835e))) (q (q (w 0x1ecc4d788af01be 0x18442cf847b05d2 0x20c04580d50b0e 0x7f42c3861109d2) (w 0x107c37e870701aa 0x2ac16940838b0e 0x2c40d640ab818e 0x15fc05582d3075a)) (q (w 0x644174877c8157 0x1bf406a80b183fa 0x2c2063c0830afa 0x31c038857f019a) (w 0x11fc2c940b18106 0x31e39987350e7e 0x31c06fc47b0b35 0x1ce2058c0b10106))))) (q (q (q (q (w 0x20e04180b101be 0x107a058c3b50e85 0x2aa041c5870106 0x20c37e80d504f6) (w 0x1cd400f87368157 0x13a404180ab05da 0x2ae07083608107 0xfa4212828b10e5)) (q (w 0x26c428881bd0722 0x2024248842300b6 0x8544e1895f0786 0xa02dc70709d2) (w 0x2dfa001c2151386 0x21cc145800303ee 0x203c2c4809b0332 0x3ec33782b305c6))) (q (q (w 0xfd4067847b00b6 0x167c2d584e90afa 0xfa4136405b8e02 0x6745d940c78146) (w 0x20c02d86fe81c3 0x1c2c220844880b7 0x12f40e6419987ea 0xa4c43a89c3002e)) (q (w 0x6643ac87550c56 0x20c02d86ff042a 0x16e2c3841f0e0a 0x28e20ccc5e702e9) (w 0x13ec212834b056a 0x11bc1cd83910a5a 0x69c2488423086e 0x7c2c3895f1012)))) (q (q (q (w 0x14344e041a78786 0x15f415982f515ea 0x173c37341ad8b3e 0xa9c093801d001e) (w 0x33c23d866f05c6 0x7614c859f0afa 0x19bc17181331131 0x3ec067847b003a)) (q (w 0x13a42e68a81034e 0x1c2c14c859f0afa 0x6642e78164803b 0x19403f81330be2) (w 0x33c2df87071132 0x1f74248845d01f6 0x16ac30884410786 0x1c0c1258587003a))) (q (q (w 0x124200ec4e9003e 0x74380407f9002 0x1c1437f808300b6 0x17bc2c78bae803b) (w 0x7202dc2b305e6 0x13f42dd401d89fe 0x1134141403b8076 0xb7406780448107)) (q (w 0x7600e857d020e 0x2bd4426850d12d9 0xc340f281310292 0x4c00887ca808b) (w 0x1fea008c0191252 0x184406f401d803a 0x9742428a6a8267 0x5c10a86370c8e)))))))) (q (q (q (q (q (q (q (w 0x14d20b2c8750c56 0x24e5a7859d0126 0x12a418c855d048d 0x2c4a0ccc27b0956) (w 0x1d720d7c4411106 0x2e920dac7670546 0x21cc3e58201052e 0x1ad40f68424837b)) (q (w 0xf4c0d18af50a5a 0x44c13587f50a1a 0xb8c0cb80fb01ea 0x17342b4808b034e) (w 0x6cc24e82150af6 0x1c2a07ac3c3004a 0x11ec37f80f5004a 0x740b086fd019e))) (q (q (w 0x1c0a07ac70509d2 0x58401281a387e6 0x1aa438280f5003a 0x67c0bb402581ea) (w 0x12741a0815701aa 0x942bd80f582c2 0x1240bb419f803a 0x58432a8121007e)) (q (w 0xfe0ab857b093a 0x105400e8025033e 0x55c5a140258ff6 0x9400e86fd05ae) (w 0xc3c286821c8093 0x4862fd86d911da 0x53600883c30299 0x4820bbc1610039)))) (q (q (q (w 0x9438584e90e32 0x11dc22b4121803a 0x15a4077849b0f56 0x432077c5fb0db2) (w 0x163c04d81cd0382 0xa245d781af0ffa 0x4410a83f5008a 0x124407d87dd08ba)) (q (w 0x11622084e90786 0x1624282851f0299 0x112086c4e9101e 0x15ec259810d0566) (w 0x11041fa8025003a 0x40438281210092 0xc0416e8204808b 0x15ec3008471093a))) (q (q (w 0x7401280450ff6 0x28cc11f402582ee 0x12a425680290706 0x12740b085e704f6) (w 0x179c13d885c808b 0x88c0fa4049893a 0x146c0d98196821b 0x1f5c1b4847707c2)) (q (w 0x12742f3808b0602 0x940b082990af6 0x122045c70b003a 0x9400e804982c2) (w 0x110402441218882 0x1c14090808a829b 0x9400e814d0346 0x22e01280070e0a))))) (q (q (q (q (w 0x17e414c84730105 0x22c02284710af6 0x1c043fd801d004a 0x55c5a1811c804b) (w 0xcd4138408385ae 0x181c58388088117 0x21cc32d818e8243 0x1ca41bc86210f96)) (q (w 0x2a410f81bc829b 0x19840c480050f26 0x10bc38740058c66 0x2120bbc19105ce) (w 0x97c3e9896d0426 0x50e0a18432810b 0x2d2433689970b51 0xf0c0a180f10a22))) (q (q (w 0x50e14581fb0b82 0x77c0a188af0e75 0x167c2fa82b316c2 0x11ec0fd85c10a1a) (w 0x50e01287050afa 0x1c0a042c1770109 0x1bf20a1c06b0286 0xbbc2c3861101be)) (q (w 0x1d7c5d489a0833f 0x1654275810f0c62 0x1e9c2da81170a6e 0x67c38584410526) (w 0x67e0a180250b9a 0x67c39c80df0369 0xbbc2c381430c22 0x10941ad854e81bf)))) (q (q (q (w 0x10e446f81928287 0x19b428e851f0d8e 0x46401880c303ba 0x1a9c0f482b5022e) (w 0x270c58f8b250352 0x167c2d582150282 0x11ec38384eb03f6 0x1c14043802501be)) (q (w 0xcb454385ee8187 0x2c944c182b30176 0x211208cc57d163e 0x1dc4149863100b6) (w 0x37c2be847b0232 0xbbc2c380c30c22 0xea08cc02509d6 0x266c2b289c312fa))) (q (q (w 0x1d7c220829306be 0x13ac08781190e16 0x30c01280df042a 0x2ec0bd86a68077) (w 0x1dac59281fb10ea 0x37c061803b0ece 0xcdc5ef403b804a 0xec4a686fe8187)) (q (w 0x1cca06fc06b0e06 0xec2c387450266 0x466012810f01be 0x5ee22e87dd1309) (w 0x35444885590109 0x5ec2e682c90dfa 0x1c0c08c80df0b9a 0x5c2042c025021e)))))) (q (q (q (q (q (w 0x271458989670462 0x130c385844106be 0x15f410a85cd02f6 0x13ac58f82b30282) (w 0x21401280df0076 0x443e3403b8e0e 0x4662758b250186 0x1d7c2208525021e)) (q (w 0x43c042803b0e16 0x105438280df004a 0x2160ed81628077 0x1c1201dc03b0ff5) (w 0xacc089850d0b82 0x170206fc1fb16c2 0x940fd859f0d16 0x22e437f86fd0e0a))) (q (q (w 0x3f2089c47b0dfa 0xb5c09440fd85de 0x35407e874d0253 0xec2e68113130a) (w 0x35409440fd8dfa 0x11ec2d585870266 0x3f601d86fd01fa 0xa2c2b581431259)) (q (w 0x37c1e185c10522 0x3f401d84b30b9a 0x9427581fb05de 0x16c38240df8e0a) (w 0x16ac318884b0c22 0xec2bd858701be 0x11ec01281fb05de 0xec07786fe81bf)))) (q (q (q (w 0x2eba01dc70b01be 0x1ea077c28f0b2a 0x214c4b287c703d6 0x149407782cb101e) (w 0x173401d835f0882 0x37c10a84eb07ea 0x1c1401280fd1866 0x940878703082a)) (q (w 0x1ee08787028077 0x37e01d85cd0765 0x2d8407d82b30cdd 0xbcc0d340fd908a) (w 0x10dc0cc41138b9a 0xb8c09785070492 0x44c17e80fb0cde 0x11ec06780fd0512))) (q (q (w 0x1c2be858702ce 0x9427581fb01be 0xec385859f0532 0x7a42618bb48227) (w 0x4a62be86a70282 0x24b421b84fb0695 0x3f4144834f0252 0x1a9c23d80cf03d2)) (q (w 0x161c06f81130ece 0xa642cf80070afa 0x9427581fb0e16 0x2c143e740fd8076) (w 0x4dc02b805304b2 0x1a22089c4d90692 0xf2c08983190992 0x122c5dc849d08fa))))) (q (q (q (q (w 0x219c2e48197086e 0x24b428681ad09f6 0x17341e18af5034e 0x7ec14c859f0afa) (w 0x11ec0d9832709d6 0x9407e80df000e 0x1bfc382803b0e16 0x24a06fc03b000e)) (q (w 0x1a9c2898013023e 0x2de40fd81ff0352 0x25f437e870709d6 0x15f4017805b0882) (w 0x161c177861110f2 0x9401d80df0b56 0x17341d4405b88f6 0x2c1455a4093800e))) (q (q (w 0x14ac4a140fd9576 0xd457d82570d4e 0x2c4c4c780fd0072 0x24c0a089830986) (w 0x161c00387490c22 0x94275857d0076 0x16c06f84410b56 0x21e406f403588f6)) (q (w 0x269447d8b4e8073 0x2e2447d852c80b7 0x4bc02d846f0736 0x16fc293849d04f6) (w 0xfd42e6848b019e 0xf0c22084eb01f6 0xec2c380070c22 0xd406f85ab004a)))) (q (q (q (w 0xd6382847b0072 0xd201cc05302e5 0xd440144035882a 0x9401a807a8077) (w 0xd66078bb0804b 0x4b2012c0250e01 0x16e10a87af0c5e 0x180c13480430109)) (q (w 0xbf203dc0cd01ee 0x1cca042c631005e 0x3541204093800e 0x3de0ee8ac081bf) (w 0x3f639f82d70e99 0x92089c21506bd 0x18e434b41298826 0x257c02586fe8267))) (q (q (w 0x257c5ed87068287 0x1c3423387010786 0xf0c03f81639012 0x1c3203fc4210252) (w 0x4ac01441718252 0x3940b0849d0ad2 0xa625e88090286 0x4ae0ab82d51685)) (q (w 0x26b434a80290589 0x494007832d0562 0x33c06d80ed081e 0x117421b84bd086a) (w 0xf0c0b888090922 0xa603f858107c2 0x4941ab832d01ad 0x584267404f809e))))))) (q (q (q (q (q (q (w 0x103c567855b0a1a 0xf0c220843f019e 0x1fe211845d0b02 0x1f2c439831f031d) (w 0x33e24880c7067a 0x20241c7807f0e01 0x58c19f83c30922 0x202424884231002)) (q (w 0xa41b481290786 0x33c09586fc8053 0xfd41e184b30286 0xc8a03fc80908ce) (w 0x1d0c09586fd0022 0x58c259833d00fe 0xd8432b86950d32 0x12c4d684611002))) (q (q (w 0xf0c404849108ce 0xdac0b8812907ea 0x35407340298052 0x1f2c34088728097) (w 0xbdc40f85c680ff 0x2a7c07240cf8512 0x16e206bc0a107d2 0x1a7406780ab02b2)) (q (w 0x7240a588728157 0xdc2ed809b0006 0x28b404e883b0576 0x1d22001c98b042a) (w 0x7242ed403781ea 0x12a06dc07f0582 0xc6c494404f809e 0x14cc0c58a5700fa)))) (q (q (q (w 0x39615f82c116fa 0x18ec1f880190c2d 0x8542c48ad30136 0x30b406d40e78a4a) (w 0x1c1a06dc4850882 0xc6c07a85d71196 0xbcc0d0828b0a72 0xa741f683f110b6)) (q (w 0x2842c2848508c2 0x3ec44c80650096 0x5f428a8b8081db 0x12042c3860f0156) (w 0x10e421f898b05de 0x1ac438584370912 0xfb417987868157 0x28407680ab053a))) (q (q (w 0x226437e80650096 0x12e0b880fb0252 0xd1a01bc585006d 0x4ac16a86f3020a) (w 0x14401984c1006e 0xf4c342832d06ae 0x2e455683ed0f9e 0x3ec06e804f0142)) (q (w 0x121c37e846708ba 0xa40b8804b090a 0x242407a87068067 0xcc37e858501aa) (w 0x1214073403382e2 0xfd438682bb0006 0xe01980290252 0x122437f80d701b5))))) (q (q (q (q (w 0xa401981710006 0x119c24380e4806f 0xdc07385d308c2 0xa4019800302e2) (w 0x1c0401b883d07ea 0x31c1f7400389d2 0x15c491836107d6 0xd4c1ac836b0662)) (q (w 0xac18c832b1296 0x10b2014c4a9094e 0x265413a84610872 0x109436689230b32) (w 0x5b41ac831b063e 0xa424c89cb097e 0x17041fe8b7d09f6 0xf0c061850f01e2))) (q (q (w 0xf0c2b187dc8053 0x20e435d802b8b22 0xa2019c44101de 0x1c2a014c5ab0ad2) (w 0x59c38380290066 0x4a4001870d0b0e 0x28d415286308053 0x3fc0fd8348806f)) (q (w 0x16a4286864900a6 0x11844d68acf0cee 0x1aec248848b014a 0x12e1e1849d0966) (w 0x10e421f80c70dc5 0x28d428a804b132e 0xcc00583c3125a 0x12e1fa85810dfe)))) (q (q (q (w 0x1ee438582ab041d 0x2c373804b01aa 0x1c3401986fd0b02 0x2e09480030052) (w 0x119c24280c5132d 0x28c08b83868053 0x2d8443987fd056a 0x15ac27d85c70512)) (q (w 0x1de41e181fb0a6a 0x183c22084371866 0xce240858705de 0xbf460f848906ad) (w 0x5740b581691692 0xaec41d8029013a 0x4a41fa80330eea 0xe5c3664029887e))) (q (q (w 0x5a442885c10a6a 0x1fc0708aa302d6 0xf0c2b588730f96 0x162449187308067) (w 0x166415f898d163e 0x30cc10a807f01b6 0x1dd421f84390882 0x189409f80388097)) (q (w 0x10e452b8997022e 0x14743264039887e 0x26c41ac80ff00a6 0xfa41e28039076e) (w 0x30cc02580a30136 0x10a418d80328073 0xce1e1848b07e2 0x174c56781190149)))))) (q (q (q (q (q (w 0x1aec29280330136 0xce1e1848b08c2 0xcc41c87df0055 0x16243f1402b8d76) (w 0xce3ba82bb02ba 0xfd438680290071 0xa6001800b0252 0x30cc29280330055)) (q (w 0x4a41fa80290e1a 0x1702005c0030016 0x12a2014c51703d6 0x269c430402b82c2) (w 0x1d1c220874c8067 0x17643ad40398e86 0x6e00d83228097 0xcfc0078a4f02dd))) (q (q (w 0x6041a086c109a2 0x5842c2849d02ae 0xa3c14b866c809f 0x26ac49f80ca80a3) (w 0x148c0a3406588c2 0x55c04784d10322 0x1fe24e81610b06 0xae24e856f0055)) (q (w 0xe74457409d89f6 0x8a411385590147 0x55c2bf82e904c6 0x29606687b3029e) (w 0x2c82055c18901f1 0x112c3a440b989ce 0x1c0c02c87048187 0x166384800900ce)))) (q (q (q (w 0x1c24033841b010d 0x31620d84bc810f 0x118c313831b15d9 0xf545ad824f08be) (w 0x106c4008701107a 0xf437f80090e0e 0x5dc051403d8e16 0x3342ac82270452)) (q (w 0x2422e853105d2 0x28c062883c8147 0x19c381803d0dfa 0x1c1404380590e12) (w 0xf420e8708807b 0x111456c88ba807b 0x26436540598b22 0x2745ab406784aa))) (q (q (w 0x2760ce842a810f 0x1752032c06511dd 0x1fa051c51508ce 0x2c380407f809e) (w 0xcf400d81f28017 0x110434a86990ce2 0x12444d689ab08ca 0x6e1e186071012)) (q (w 0x1c0a062c7910ee1 0x14d2063c70b009a 0x1f7c53584fd03de 0x22c0a68485160e) (w 0x44002864d01fe 0x1ff2045c3c3042a 0x80c2008609016e 0x15ac02d80af017a))))) (q (q (q (q (w 0xf0c3ea82150022 0x10ec2cb405b807a 0x114c27e8678815f 0x2de32486bf0c96) (w 0x2dc1ad832f0589 0x205a05bc64b0d26 0x32e1ab8015802a 0x1d6206ac0e315e5)) (q (w 0x4a43a040d78b66 0x4a43a240db8e6e 0x4a43b640dd8e9e 0x5c438140e58eba) (w 0x1c6038873e81cf 0x3b643981a10f95 0x95204dc2bb0135 0x85415f81f301d6))) (q (q (w 0x162404d80d281d7 0xaec51788750ffa 0xe6c3bd409b8526 0x14dc29c8343154e) (w 0x2f453581350236 0x8545d380ed0ffa 0x3b614b803d09c6 0x23f444182b103f1)) (q (w 0x138c00f83330f12 0x7e43f440ef807a 0xccc401823501eb 0x41601e84e3003e) (w 0x34c57e80f50f4d 0xf4271801f0666 0x45e07781050122 0xef422181cb06a5)))) (q (q (q (w 0x3b42d781348233 0x21ca076c333042a 0x1d4a039c7fd00e6 0x942ef411b81ae) (w 0x1e40dc88388253 0x4ae49a87810416 0x19209ac0250eb5 0xe22032c03d09ba)) (q (w 0x168c079413f8886 0x45427d818281e7 0x1f7c0f98b71086e 0xd7c29d8820822b) (w 0x28605081148287 0x23c2918b3108a1 0x160c0ab82e5032a 0xf2047c49d02c2))) (q (q (w 0x45638284150a16 0xfd437e803f011d 0x2d1c386408f8b5a 0xf0c2e88636828f) (w 0x85411a823309d2 0x23c1f386c5007a 0x39c01e804d022a 0x34c11a414b807a)) (q (w 0x31c01e414d8466 0x23c13c814f8826 0x39c01e408f8296 0x55e1fa80c68297) (w 0x4820acc03d0296 0x13a41e1808b000a 0x532002c03d022a 0x191a045c215017e))))))))) (q (q (q (q (q (q (q (w 0x85411a8233002e 0x142748010802f 0x23c0a5803d022a 0x160ac84b307ce) (w 0x143a7803f0e65 0x1c3201fc3f5011e 0x1401f86fd023a 0x13c3b2403f87ea)) (q (w 0xfc06d80dd0106 0x16047803d000a 0x41c15982890cd5 0x12042c38781002e) (w 0xfe01e84650b9a 0x13408a83e702ae 0x23c00286ff007a 0x11940eb8732809f))) (q (q (w 0x23c0278115000a 0x173403f86fc8107 0x16b4041804f000a 0x26fc1268742800b) (w 0x1fe3588734809f 0x1408a84810201 0x30143c14083807a 0x23e40384650f4a)) (q (w 0x45400280030105 0x59437f4005807a 0x66c039408387ce 0x195c5a487fd05fe) (w 0x121c1de8b0706c2 0x117c23182151386 0xe8c1b981f880e7 0xccc03980e306a6)))) (q (q (q (w 0x116c1e180e280e7 0x1cb4062874d00e6 0x1341f380050106 0x7140e74073807a) (w 0x5140e387970392 0x1cc3cd4083842a 0x36e002870680e7 0x18240c4801910f5)) (q (w 0x66177821500a2 0x2e9c04585c30e41 0x64028c03d09c6 0x138c199808301da) (w 0x6601e83e701b6 0x65c008826b1029 0xc3405e81490262 0xbbc10a82890c12))) (q (q (w 0x41c0418ba700a2 0x463bc833305ba 0xc340ad8aeb01c1 0xb7400880510512) (w 0x643968779020e 0x1341f3800501b6 0x39c3cd8073007a 0x4cc0544011807a)) (q (w 0x24400080310d9e 0x53407a80f28003 0x4640828001022e 0xf9c000c33301de) (w 0xf400280970526 0x663cd86ff01b6 0x4dc466845d0149 0xf40268779028e))))) (q (q (q (q (w 0x6439680c500e2 0xf40268011000a 0x13044bf80d48033 0x14dc2d7807d037e) (w 0x297c5b8853512f6 0xd5c1ba84430c0e 0xf0c09d887b0196 0x1439d8333015e)) (q (w 0xf9c002877f0f36 0x1b4a018c03d0022 0x117429e850d147a 0xccc3c488fd113e) (w 0x1534194802c80a3 0x33444881fd02f2 0xb5c3d68125001e 0xc438680d10246))) (q (q (w 0x2ec2d0402d8032 0x48c02887ad024a 0x1c43bc80d101fa 0x14016872d018a) (w 0xbbc01e804d0022 0x4601e80e70032 0x1d2439984750165 0x200cc03d1512)) (q (w 0x26fc14980db0efe 0xf41f380050032 0x1e6a000c1150022 0x1d3415d8b4b08ca) (w 0x1400080c500e2 0x601e804d0022 0x1b7c32f86f50cf1 0x234c199851906ba)))) (q (q (q (w 0x119401f873b0efe 0x1e6c016c005007a 0xf4026801107ce 0x119432240018002) (w 0x314038879b0063 0x4400280010e5a 0xf2000c03d009a 0x4406d879b13aa)) (q (w 0x1e343cd403f8002 0x1cb406280010022 0xf4002804d007e 0x29c3ad40018e06) (w 0x644df807e8023 0x161c00e8011022a 0x6601e80050002 0x1c40c284e30061))) (q (q (w 0xc601e870b018a 0x16ac01e87c50059 0x440188019022a 0x14000801d0b0e) (w 0x27c3ad4011807a 0xf40028001003a 0x7604787548033 0x452016c4e30f19)) (q (w 0x92c0008005003a 0x4200ec0190022 0xf400e801900ee 0xfcc016811a803b) (w 0x4400c801d018a 0x1c0c01e80050002 0x2002c4130003 0x454002803d0006)))))) (q (q (q (q (q (w 0x1c14209800a8003 0x42778415007a 0x26c3a24003807a 0x26fc37f40058006) (w 0xd62002c14f000a 0x5ac493837106ea 0x118c429813f00ce 0xad400b80d30ce6)) (q (w 0xa4c43a8a370572 0x8543d7811302be 0x140a5805b0002 0x160a7800107ce) (w 0x2d5c15b843b00f1 0xa4c58a8a890fee 0x1e6c00286fc8017 0x19407f801a800b))) (q (q (w 0x4633886730c9e 0x4200bc0eb0401 0x5c05183c30a8a 0x44c1f387750b22) (w 0xbbc0a5803d0002 0x100c3ca81d88023 0x186c4c782510132 0x5c394866d025a)) (q (w 0x44c3ba8b1508ca 0x5e00082150f5e 0x5c00082ef00b5 0x53c3cd83e70022) (w 0x8e400d4005800a 0x119453980a30386 0x2bc0a185910c86 0x4ec33c40118002)))) (q (q (q (w 0x110c07f864b016e 0xf0c000883d1012 0x1437e4017815e 0x1601e80030ff6) (w 0x1b9a00cc0030e05 0x1c140a782930b8a 0x28419c401b8002 0x8ac1e1867f006e)) (q (w 0x1c342bf8479019a 0x6c002824b0016 0x1342c386110286 0x3ec31882b305de) (w 0xf400c8705108a 0x10640a782930002 0xf41e080008017 0x4600880188037))) (q (q (w 0x10344f984c70361 0x89c03d85f5092e 0x11740bc85590abe 0x5c06683130f6a) (w 0x44386857f05ae 0x7c2b7801b0dce 0x640838005018e 0xc382803d0002)) (q (w 0xe20c800b0dfe 0xc00c801f0e01 0x401e84ef007a 0xe20980c68003) (w 0xe001841b0e11 0xa244df80870185 0x179c00180b5047e 0x163cd85ad0002))))) (q (q (q (q (w 0x12005c3510951 0xa002c001000e 0x9cc3204011937e 0x40c21b843b00c2) (w 0x2c5415f82c10386 0x1194008874b09de 0x2d4001859104f6 0x142d6879b0002)) (q (w 0x13ac287817e800b 0x9541fb87308023 0x11a42c884470436 0xfec1378094802f) (w 0x13f452f828116ae 0x442c88781002e 0x13ac0bf85170732 0x400380048023))) (q (q (w 0xac1e884ac800b 0xc2d5827b02c2 0x205a00bc0010bce 0x38c08c835700aa) (w 0xf0c199813b059a 0xf9c27480af0e0e 0x106438282890e06 0x8fc00180170826)) (q (w 0x405a85e706c6 0x3dc5b440198e12 0x3c43538013023e 0x40fd81410352) (w 0x15c09e80aa8027 0x2be449486a10d3a 0xcbc21b88e08037 0x2efc40b84630776)))) (q (q (q (w 0x1f5449684fd0036 0x9ec0fd83c3015e 0x39c27780b507ce 0x400180050032) (w 0x400386fe800b 0x1c243cd80050033 0x95409c8bf6800b 0xc7434e808104b2)) (q (w 0x6e37b87ef01f2 0xd5c16681190029 0xf0c09d80af0666 0xa2400b84e90e76) (w 0x140411f83630e0a 0xc1f380b50832 0x104c38180010bce 0x5e00286fc802b))) (q (q (w 0xf9c01681090e91 0x1b8200ec001000e 0x4bc00e870d019a 0x634001827b0a02) (w 0x5438280010442 0x10642d68005002e 0x172a001c41b0e12 0x1d43da40058666)) (q (w 0x56000822105d2 0x5e007806303e1 0x544193810d032d 0x2b40c3806f062a) (w 0x54c193401d8002 0x5c031812700de 0x4020801d001e 0x1e3c3ec8ace803b))))))) (q (q (q (q (q (q (w 0x1c1c1e1817d0a1e 0x1c0437e82bb0416 0x136c0b0870d0006 0x179c13d870b003a) (w 0x424082ef0c1e 0x1fdc2a8847e803b 0x2854383402b8b56 0x1c342c886fd005b)) (q (w 0xc00e85ab008a 0x94384401d8002 0x4aa00ec003003a 0x164401582f9051a) (w 0xc277870b0576 0x842198b048057 0x10a42a780c10272 0x24b43ea846f0026))) (q (q (w 0x1f7429380350736 0x7ec2e0897d0786 0x1c2c015875b0096 0x400184ef004a) (w 0x8600187008027 0x9bc01a8bbb07ad 0x1b3414f84370aee 0xa449680e1019e)) (q (w 0x40fd85ab0786 0x7ec5b0817d05fa 0x4c240860f0042 0x7427782bb0416) (w 0x1c34001802505de 0x1c2437e8003004a 0x1c3a540138032 0x764df86fc8033)))) (q (q (q (w 0x7400183f30e01 0xa8c0248772803b 0x4a43ad85f30e16 0xc01283f5003a) (w 0x38414f401d8002 0x4e45158c2d0786 0xaec27581fb166e 0xa60008465137e)) (q (w 0x1d6a015c10f0e69 0x740158029021e 0x7600180250026 0x9ec0d581a50015) (w 0x2e00085e7030e 0x117c02980bd04ed 0x2e40028b5b08c6 0xfcc22083d50ef6))) (q (q (w 0x74384400589da 0x1d3c02783f2803b 0xc01280070e86 0x7404980130002) (w 0x400e80190002 0x9ec01d823e8027 0x8200cc0010006 0x8443c801300ba)) (q (w 0x179c02f8018803b 0x9fc0cb40198002 0x74c0e88043008e 0x2b40c3800b00de) (w 0x17c00c8041002e 0x3ec004827b0bce 0x1c1a005c0010026 0x7ec20b8703000a))))) (q (q (q (q (w 0x7400980090016 0x62447e40058042 0x2d6c18f831b160e 0x341ea80390ef6) (w 0xc00384170e06 0x140dd80210902 0x1637e80010026 0x882005c00104f5)) (q (w 0x4097400d8002 0x5e00082ae8027 0xbb200cc001004d 0x4193401d8002) (w 0xa600081e0804f 0x6da015c0010319 0x42f340318002 0x1e0008006806b))) (q (q (w 0x8a017c001005d 0x402040238002 0xe600080e8806f 0x37a01dc0010089) (w 0xc01d40018002 0x1d2400487508077 0xfe0028704807b 0xdfc1e64041882a)) (q (w 0x1ffa021c2bb0272 0x614385808d0076 0x10438180050006 0x1dbc15d872a808b) (w 0x1c5c003803b0e96 0x1040018703008a 0x1fea01dc03f083a 0x1043b080410006)))) (q (q (q (w 0xf42e987be808b 0x1c2c8817f0022 0x7c0c2870b011a 0x13b402080050006) (w 0x1b41f540118076 0xf5402187bf087a 0x2f405f81110b22 0x1c2c01d8295051a)) (q (w 0x1c3a580410e2e 0x11400180110eae 0x6c21e83ea803f 0xa3414a801f0086) (w 0x1d2c15d81110216 0x1d5c38583d5000e 0xc02280110e2e 0x4601d8041000a))) (q (q (w 0x10438183f301ad 0xb200dc003007e 0x6c00885910012 0x2449781ba8013) (w 0x10401d80110e06 0x4609a87568013 0x1d9200dc0e50ed1 0x240018025082a)) (q (w 0x7e00280090036 0x1d8400284150035 0x1502004c009003e 0x26001800907ea) (w 0x2600480050d6d 0x1042f1841d0e79 0x1400487390006 0x13f456c88d2800b)))))) (q (q (q (q (w 0xdc00740098b62 0x1401a800b0052 0x6e26f8068801f 0x5540ea81d302e9) (w 0xd4014800f015a 0xca007c0050072 0x8c01380170026 0x161400580290fe6)) (q (w 0x274064400b800a 0x79c5b587b10fca 0x13840fd802f108a 0x4e287800f000a) (w 0x2005c00b0e15 0x16140fd80850566 0x6005800f000a 0xac3b980890eed))) (q (q (w 0xc008800f000a 0x600087028017 0x62005c01d0015 0x1774009401783c6) (w 0x1d5c008800f09c2 0x1401580030eaa 0x16400440118002 0xbf415e82b710aa)) (q (w 0x7ec017850f0b22 0x44087876f07e6 0x3c002802b0002 0x2600280010016) (w 0x1104002802f108d 0x6000802107e6 0x5417480d9002d 0x107400087048017)))) (q (q (w 0x139405840018012 0xfd400387490e96 0x3c002802b0006 0xc437f40098002) (w 0x400280090e06 0x43a284170013 0x1d0c00d83f28023 0x43a480110006)) (q (w 0x1eda009c0050056 0x1ac009874f0016 0x92c00187430022 0x4007802b001a) (w 0x1c00280090af2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1203,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨Z398,(R u85 Z1482 85),Z2435,Z3602⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1634,(R u56 Z2769 56),(R (R Z3950 u14 14) u78 78)⟩,⟨(R Z1037 u92 92),(R u101 Z1935 101),(R u121 Z3039 121),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1265 121),Z2276,Z3325⟩,⟨Z459,Z1527,(R u114 Z2577 114),Z3665⟩,⟨Z920,Z1730,Z2850,Z4034⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),(R u121 Z3137 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u92 92),Z2341,Z3428⟩,⟨(R (R Z533 u12 12) u15 15),Z1571,(R (R Z2618 u59 59) u179 179),Z3769⟩,⟨Z945,Z1811,(R u57 Z2928 57),Z4064⟩,⟨(R u21 Z1131 21),(R u56 Z2025 56),Z3205,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1389 u92 92),Z2385,Z3501⟩,⟨(R u108 (R u76 Z600 76) 108),Z1592,(R u56 Z2654 56),Z3868⟩,⟨(R Z983 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2945 121),Z4130⟩,⟨(R u85 Z1171 85),(R u121 Z2102 121),Z3245,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1220,(R u108 Z2202 108),Z3309⟩,⟨Z403,Z1500,Z2450,Z3609⟩,⟨(R u79 (R u76 Z810 76) 79),Z1647,(R u114 Z2798 114),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u21 Z1044 21),(R u101 Z1940 101),(R u108 Z3090 108),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1277 121),(R u37 Z2287 37),Z3351⟩,⟨(R (R Z481 u12 12) u14 14),Z1539,(R u114 Z2589 114),Z3742⟩,⟨(R u114 Z924 114),(R u114 Z1758 114),(R (R Z2856 u117 117) u120 120),Z4041⟩,⟨(R u85 Z1103 85),(R u101 Z1988 101),(R Z3155 u117 117),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u92 92),(R Z2353 u14 14),Z3469⟩,⟨(R u76 Z542 76),(R Z1578 u15 15),Z2630,Z3811⟩,⟨(R Z957 u17 17),(R u36 Z1819 36),(R u121 Z2932 121),Z4072⟩,⟨(R u21 Z1142 21),(R u56 Z2031 56),Z3209,(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1393,Z2394,Z3517⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1598 79),(R u56 (R u36 Z2664 36) 56),Z3900⟩,⟨Z990,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 (R u114 Z2977 114) 121),Z4138⟩,⟨Z1188,Z2135,Z3252,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1231 u120 120),(R u108 Z2252 108),(R Z3316 u120 120)⟩,⟨(R u1 Z408 1),Z1511,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u76 Z822 76),(R Z1655 u92 92),(R u56 Z2812 56),Z4018⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R u57 Z3106 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1305,(R u101 Z2317 101),Z3413⟩,⟨(R u76 Z499 76),(R Z1550 u78 78),(R u114 Z2593 114),Z3752⟩,⟨(R u114 Z928 114),(R u36 Z1771 36),(R (R u56 Z2882 56) u184 184),Z4049⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1358,Z2367,Z3475⟩,⟨(R u76 Z546 76),Z1583,Z2642,Z3818⟩,⟨Z968,(R u36 Z1831 36),(R u121 Z2936 121),Z4114⟩,⟨(R u85 Z1156 85),(R (R Z2063 u100 100) u120 120),Z3227,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1456 21),Z2414,Z3524⟩,⟨(R u79 Z771 79),Z1608,(R u114 Z2675 114),Z3908⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1908 37),(R u121 (R u114 Z2981 114) 121),Z4152⟩,⟨Z1193,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3261,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1245 57),(R u108 (R u76 Z2262 76) 108),Z3320⟩,⟨(R u65 Z447 65),(R Z1521 u14 14),Z2488,Z3645⟩,⟨Z897,Z1712,Z2823,Z4025⟩,⟨Z1076,(R u37 Z1971 37),(R u57 Z3118 57),Z1076⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3420⟩,⟨(R Z510 u78 78),Z1558,Z2610,Z3756⟩,⟨Z941,Z1782,(R u57 Z2924 57),Z4056⟩,⟨(R u85 Z1112 85),(R u56 (R u36 Z2017 36) 56),Z3186,(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2378 u78 78),Z3493⟩,⟨(R u79 Z555 79),(R u79 Z1587 79),Z2646,Z3824⟩,⟨Z972,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2941 121),Z4122⟩,⟨(R u85 Z1166 85),(R u57 Z2074 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1470 u157 157),(R u79 Z2424 79),Z3559⟩,⟨(R u79 Z776 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2698 u100 100) u120 120),(R (R Z3943 u14 14) u78 78)⟩,⟨Z1021,(R u37 Z1914 37),(R u121 Z3029 121),Z4167⟩,⟨Z1199,Z2185,Z3293,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1213,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3302⟩,⟨Z400,(R u85 Z1487 85),Z2437,Z3604⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1636,(R (R Z2778 u50 50) u53 53),(R (R Z3951 u14 14) u78 78)⟩,⟨(R Z1039 u92 92),(R u101 Z1937 101),(R u121 Z3040 121),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1268 121),(R u37 Z2278 37),Z3326⟩,⟨Z469,Z1530,(R u114 Z2580 114),Z3666⟩,⟨Z921,(R (R Z1737 u33 33) u50 50),Z2851,Z4035⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R u121 Z3138 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1337 u92 92),Z2343,Z3430⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1574 u15 15),(R (R Z2619 u59 59) u179 179),Z3773⟩,⟨Z946,(R (R Z1812 u97 97) u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4068⟩,⟨(R u21 Z1133 21),(R u56 (R u36 Z2028 36) 56),Z3206,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1390 u92 92),Z2387,Z3503⟩,⟨(R u108 (R u76 Z604 76) 108),(R u79 Z1595 79),(R u36 Z2655 36),Z3871⟩,⟨(R Z985 u81 81),(R u101 Z1889 101),(R u121 Z2973 121),Z4131⟩,⟨Z1180,(R u121 Z2106 121),Z3246,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1222,(R u108 Z2203 108),(R Z3311 u120 120)⟩,⟨Z404,Z1501,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u79 Z811 79),Z1648,(R (R Z2803 u117 117) u120 120),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R u108 Z3095 108),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1282 u81 81),(R u37 Z2290 37),Z3352⟩,⟨(R u76 Z488 76),Z1541,(R u114 Z2590 114),Z3745⟩,⟨(R u114 Z925 114),(R (R Z1760 u97 97) u100 100),(R u56 Z2863 56),Z4043⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z3158,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R Z2354 u14 14),Z3470⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1579 u15 15),Z2636,Z3813⟩,⟨(R Z959 u17 17),(R u36 Z1821 36),(R u121 Z2933 121),Z4076⟩,⟨(R u21 Z1143 21),(R (R Z2058 u100 100) u120 120),Z3210,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1447,Z2399,Z3519⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1599 79),(R u56 Z2665 56),Z3901⟩,⟨Z992,Z1905,(R u121 Z2978 121),Z4139⟩,⟨(R u56 Z1189 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3258,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1235,(R u108 (R u76 Z2253 76) 108),Z3317⟩,⟨(R u1 Z414 1),Z1513,(R u108 Z2467 108),Z3633⟩,⟨Z823,Z1656,(R u56 Z2813 56),Z4019⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z3111 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3415⟩,⟨(R u76 Z500 76),Z1553,Z2594,Z3753⟩,⟨(R u114 Z929 114),(R u36 Z1773 36),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4050⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2369,Z3488⟩,⟨(R u76 Z547 76),Z1584,Z2643,Z3820⟩,⟨Z969,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2937 121),Z4115⟩,⟨(R u85 Z1157 85),Z2064,Z3231,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1458 21),Z2416,Z3525⟩,⟨(R u79 Z772 79),Z1609,(R u114 Z2677 114),Z3911⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z2982 121),Z4153⟩,⟨Z1194,Z2168,Z3262,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1248 57),(R u108 (R u76 Z2265 76) 108),Z3321⟩,⟨(R u65 Z449 65),(R Z1523 u14 14),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3651⟩,⟨Z900,(R u36 Z1723 36),Z2824,Z4027⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),(R u57 Z3124 57),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1319,Z2332,Z3424⟩,⟨Z512,Z1560,Z2613,Z3757⟩,⟨Z942,Z1785,(R u57 Z2925 57),Z4058⟩,⟨Z1128,(R u56 Z2019 56),Z3199,Z1128⟩⟩,⟨⟨(R Z162 u12 12),Z1378,(R Z2381 u78 78),Z3495⟩,⟨(R u79 Z556 79),Z1588,Z2647,Z3825⟩,⟨Z979,(R u37 Z1873 37),(R u121 Z2942 121),Z4123⟩,⟨(R u85 Z1167 85),(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1475 85),(R u79 Z2427 79),Z3560⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2753,(R (R Z3944 u14 14) u78 78)⟩,⟨Z1027,(R u101 Z1932 101),(R u121 Z3036 121),Z1027⟩,⟨(R u56 Z1200 56),Z2188,Z3294,(R u56 Z1200 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1216,(R u108 Z2197 108),Z3303⟩,⟨Z401,(R u85 Z1490 85),Z2439,Z3606⟩,⟨(R u79 (R u76 Z808 76) 79),Z1641,(R u114 Z2796 114),(R (R Z3952 u14 14) u78 78)⟩,⟨(R Z1040 u92 92),(R u101 Z1938 101),(R u121 Z3041 121),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),(R u37 Z2281 37),Z3327⟩,⟨Z479,Z1533,(R u114 Z2583 114),Z3668⟩,⟨(R u114 Z922 114),(R u114 Z1755 114),Z2852,Z4039⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),(R u121 Z3143 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1338 u92 92),Z2346,Z3445⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1576 u15 15),Z2626,Z3774⟩,⟨Z954,(R (R Z1813 u97 97) u100 100),(R u121 Z2930 121),Z4069⟩,⟨(R u21 Z1140 21),(R u36 Z2029 36),Z3207,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1391 u92 92),Z2388,Z3505⟩,⟨(R u108 (R u76 Z606 76) 108),(R u79 Z1596 79),Z2656,Z3872⟩,⟨(R Z988 u81 81),(R u101 Z1891 101),(R u121 (R u114 Z2974 114) 121),Z4132⟩,⟨Z1182,(R Z2112 u97 97),Z3247,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1225,(R u108 Z2205 108),(R Z3314 u120 120)⟩,⟨Z405,Z1504,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3612⟩,⟨(R u79 Z813 79),(R Z1653 u92 92),Z2806,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u21 Z1050 21),Z1957,(R Z3100 u92 92),(R u21 Z1050 21)⟩⟩,⟨⟨Z87,Z1288,(R Z2299 u173 173),Z3385⟩,⟨(R u76 Z489 76),Z1544,(R u114 Z2591 114),Z3746⟩,⟨Z926,Z1765,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4047⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),Z3166,(R u85 Z1105 85)⟩⟩,⟨⟨Z139,Z1353,Z2358,Z3471⟩,⟨(R u79 (R u76 Z544 76) 79),Z1580,Z2639,Z3816⟩,⟨(R Z962 u17 17),(R u36 Z1822 36),(R u121 Z2934 121),Z4077⟩,⟨(R u21 Z1144 21),(R (R Z2060 u100 100) u120 120),Z3211,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u21 Z1449 21),(R Z2406 u15 15),Z3521⟩,⟨(R u79 Z657 79),Z1601,(R u56 (R u36 Z2666 36) 56),Z3903⟩,⟨Z995,(R u37 Z1906 37),(R u121 Z2979 121),Z4140⟩,⟨(R u56 Z1191 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3259,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1239 57),(R u108 (R u76 Z2256 76) 108),Z3318⟩,⟨(R u1 Z420 1),Z1515,(R u108 Z2478 108),Z3635⟩,⟨Z883,(R Z1657 u92 92),(R u56 Z2814 56),Z4023⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u57 Z3112 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,Z3417⟩,⟨(R u76 Z501 76),Z1554,Z2606,Z3754⟩,⟨(R Z930 u81 81),(R u36 Z1774 36),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4054⟩,⟨(R u85 Z1109 85),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2372,Z3489⟩,⟨(R u76 Z548 76),(R u79 Z1585 79),Z2644,Z3821⟩,⟨Z970,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2938 121),Z4117⟩,⟨(R u85 Z1158 85),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u21 Z1461 21),(R u79 Z2418 79),Z3545⟩,⟨(R u79 Z773 79),Z1614,Z2682,Z3916⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z3026 121),Z4165⟩,⟨(R u56 Z1195 56),Z2170,Z3263,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1251 57),(R u108 (R u76 Z2268 76) 108),Z3322⟩,⟨(R u65 Z450 65),(R Z1524 u14 14),(R u121 (R u114 Z2516 114) 121),Z3661⟩,⟨(R (R Z906 u17 17) u50 50),(R u36 Z1725 36),(R Z2832 u53 53),Z4032⟩,⟨(R u21 Z1078 21),(R u37 Z1973 37),(R Z3129 u53 53),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1331,Z2335,Z3425⟩,⟨Z528,Z1562,(R (R Z2615 u59 59) u179 179),Z3765⟩,⟨Z943,(R Z1791 u33 33),(R u57 Z2926 57),Z4062⟩,⟨Z1129,(R u36 Z2022 36),Z3200,Z1129⟩⟩,⟨⟨(R u76 Z172 76),Z1381,Z2382,Z3496⟩,⟨(R u79 Z557 79),(R u79 Z1589 79),(R u56 Z2652 56),Z3854⟩,⟨Z980,(R u37 Z1875 37),(R u121 Z2943 121),Z4124⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),Z3239,(R u85 Z1168 85)⟩⟩,⟨⟨Z370,(R u85 Z1478 85),(R u79 Z2428 79),Z3598⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2767 56),(R (R Z3945 u14 14) u78 78)⟩,⟨Z1034,(R u101 Z1933 101),(R u121 Z3037 121),Z1034⟩,⟨(R u56 Z1201 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3296,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1219,(R u108 Z2201 108),Z3306⟩,⟨Z402,(R u85 Z1493 85),Z2444,Z3608⟩,⟨(R u79 (R u76 Z809 76) 79),Z1646,(R u114 Z2797 114),(R (R Z3954 u14 14) u78 78)⟩,⟨(R Z1041 u92 92),(R u101 Z1939 101),Z3052,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),(R u37 Z2284 37),Z3328⟩,⟨(R (R Z480 u12 12) u14 14),Z1537,(R u114 Z2588 114),Z3670⟩,⟨Z923,(R u114 Z1757 114),(R (R Z2855 u117 117) u120 120),Z4040⟩,⟨(R Z1102 u150 150),(R u101 Z1987 101),(R u121 Z3144 121),(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z128 65),Z1339,(R Z2351 u14 14),Z3449⟩,⟨(R u76 Z541 76),(R Z1577 u15 15),Z2627,Z3810⟩,⟨Z956,(R (R Z1814 u97 97) u100 100),(R u121 Z2931 121),Z4070⟩,⟨(R u21 Z1141 21),(R u56 (R u36 Z2030 36) 56),Z3208,(R u21 Z1141 21)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1392 u92 92),Z2390,Z3506⟩,⟨(R (R u76 Z612 76) u92 92),Z1597,(R u36 Z2657 36),(R (R Z3896 u14 14) u78 78)⟩,⟨Z989,(R u101 Z1895 101),(R u121 Z2976 121),Z4134⟩,⟨Z1187,Z2117,Z3251,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1230 u120 120),Z2222,(R Z3315 u120 120)⟩,⟨Z406,Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u76 Z820 76),(R Z1654 u92 92),(R u56 Z2811 56),Z4017⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,Z3105,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z88,Z1296,(R u101 Z2304 101),Z3412⟩,⟨Z495,(R Z1547 u78 78),(R u114 Z2592 114),Z3749⟩,⟨(R u114 Z927 114),(R u36 Z1770 36),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4048⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z3168,(R u85 Z1106 85)⟩⟩,⟨⟨Z141,Z1355,Z2361,Z3473⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1582 79),Z2641,Z3817⟩,⟨Z967,(R u36 Z1825 36),(R u121 Z2935 121),Z4078⟩,⟨(R Z1154 u151 151),(R (R Z2062 u100 100) u120 120),Z3225,(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1452 21),(R Z2408 u15 15),Z3522⟩,⟨(R (R Z669 u69 69) u78 78),Z1606,(R u36 Z2667 36),Z3907⟩,⟨Z1001,(R u37 Z1907 37),(R u121 (R u114 Z2980 114) 121),Z4151⟩,⟨(R u56 Z1192 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3260,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R u108 (R u76 Z2259 76) 108),Z3319⟩,⟨(R Z429 u137 137),Z1518,Z2485,Z3641⟩,⟨Z894,(R Z1658 u92 92),(R u56 Z2815 56),Z4024⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u57 Z3117 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3418⟩,⟨Z505,Z1557,Z2607,Z3755⟩,⟨Z936,(R u36 Z1775 36),(R u57 Z2923 57),Z4055⟩,⟨(R u85 Z1111 85),(R u36 Z2016 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3491⟩,⟨Z554,Z1586,Z2645,Z3823⟩,⟨Z971,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2940 121),Z4121⟩,⟨(R u85 Z1159 85),(R u57 Z2070 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z344 79),(R u21 Z1462 21),Z2420,Z3555⟩,⟨(R u79 Z775 79),Z1620,(R u114 Z2688 114),Z3917⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1913 37),(R u121 Z3027 121),Z4166⟩,⟨(R u56 Z1197 56),Z2183,Z3291,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1256 u17 17),(R u108 (R Z2270 u100 100) 108),Z3323⟩,⟨Z455,(R Z1525 u14 14),(R u114 Z2574 114),Z3663⟩,⟨(R (R Z908 u17 17) u50 50),(R u36 Z1727 36),Z2849,Z4033⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),(R u121 Z3132 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1335 u92 92),Z2340,Z3427⟩,⟨Z532,Z1566,(R (R Z2616 u59 59) u179 179),Z3767⟩,⟨Z944,Z1808,(R u57 Z2927 57),Z4063⟩,⟨(R u21 Z1130 21),(R u56 (R u36 Z2023 36) 56),Z3204,(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1388 u92 92),Z2383,Z3500⟩,⟨Z558,(R u79 Z1591 79),(R u56 (R u36 Z2653 36) 56),Z3866⟩,⟨Z982,(R u37 Z1879 37),(R u121 Z2944 121),Z4126⟩,⟨(R u85 Z1170 85),(R u121 Z2100 121),Z3242,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z377 u136 136),(R u85 Z1481 85),Z2429,Z3601⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2768 56),(R (R Z3946 u14 14) u78 78)⟩,⟨(R Z1036 u92 92),(R u101 Z1934 101),(R u121 Z3038 121),(R Z1036 u92 92)⟩,⟨(R u56 Z1202 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3297,(R u56 Z1202 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
