import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12886237248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 1695949) (lf 1024121)) (node (node (lf 756683911430455428) (lf 12885778496) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992677) (lf 14698569875) (lf 3522833)) (node (lf 1237015) (lf 105015642742935) (lf 69825498701915) (lf 3408201)) (node (lf 121506840682645) (lf 140200686117039) (lf 1071983720075411622) (lf 3359103))) (node (node (node (lf 4630683653) (lf 16912449571) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 7315628109) (lf 17114816731)) (node (node (lf 11745222791) (lf 16643981379) (lf 11745222791) (lf 11745222791)) (lf 12819226767) (lf 999917878962176198) (lf 3522845)) (node (lf 100615582834823) (lf 16845889723) (lf 17114603743) (lf 3424599)) (node (lf 999903581619536014) (lf 1441187619047604256) (lf 136355080093864) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 5302181903) (lf 210015244632158)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 14967087323) (lf 3195179)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 1585320401457250336) (lf 3539297)) (node (lf 10805813393) (lf 1859779) (lf 1135037413930401964) (lf 117657945423896))) (node (node (node (lf 2751537159) (lf 12214362166) (lf 2751537159) (lf 2751537159)) (lf 1433763) (lf 53331750412305) (lf 3260675)) (node (node (lf 46730922074117) (lf 16643981419) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 51132995575837) (lf 3309885)) (node (lf 1270064576834265106) (lf 9298023808194401632412) (lf 127558517031076) (lf 3457393)) (node (lf 123705863905425) (lf 118211393151111) (lf 7449747505) (lf 10469670940)))) (node (node (node (node (lf 1597573) (lf 688163) (lf 1597573) (lf 1597573)) (lf 11342749829) (lf 1695939) (lf 1024053)) (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 3211543)) (node (lf 47830433718279) (lf 104465886920854) (lf 69825364451415) (lf 3539273)) (node (lf 8117414157133615939732) (lf 17114325179) (lf 7047274537) (lf 3473791))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 15906513101) (lf 2072701)) (node (node (lf 26940249612297) (lf 17046683715) (lf 26940249612297) (lf 26940249612297)) (lf 1450033) (lf 999917328870719638) (lf 3195173)) (node (lf 14429642899) (lf 35738222026781) (lf 140202699579599) (lf 3391835)) (node (lf 35736342732825) (lf 869299194305052832) (lf 1958123) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 128104447385737) (lf 14966989007) (lf 1720444884026638398)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 9224371956933029675162) (lf 3326251)) (node (lf 119307280507029) (lf 139100906021021) (lf 123709890961569) (lf 3457383)) (node (lf 12953329817) (lf 11953868503918561476612) (lf 7449927727) (lf 15771828248))) (node (node (node (lf 22541666230281) (lf 123157516910646) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 794705) (lf 3449251)) (node (node (lf 46732801187861) (lf 17046683755) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173652) (lf 139103322218715) (lf 3440961)) (node (lf 120407060603027) (lf 35738356211759) (lf 61029808136231) (lf 3252619)) (node (lf 1335331) (lf 963883583311200390) (lf 1657385143260479536) (lf 10469859356)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 1925339) (lf 16712007896)) (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 188022797295638) (lf 3424537)) (node (lf 10256632912558071889926) (lf 4094124059) (lf 123710025195735) (lf 3260747)) (node (lf 14966595735) (lf 17114325167) (lf 991337) (lf 85771570872336))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 13758931085) (lf 139105067180221)) (node (node (lf 6493974569610265067656) (lf 15435874388) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 136904298930329) (lf 3309863)) (node (lf 14429905047) (lf 68723839311925) (lf 9371954918371161194702) (lf 3211615)) (node (lf 53330676293661) (lf 106115624206496) (lf 8389501005) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 1044928033423917192) (lf 13893165199) (lf 140204511576254)) (node (node (lf 15944596496403) (lf 136354475212896) (lf 15944596496403) (lf 15944596496403)) (lf 864788446912544912) (lf 53332555816989) (lf 3408183)) (node (lf 720660063086346376) (lf 106115557073053) (lf 1013431976714698912) (lf 3309933)) (node (lf 15101075617) (lf 5839118407) (lf 110621361574202983892762670) (lf 10469269532))) (node (node (node (lf 79790579942186610048679940) (lf 136351656640566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 123709085573265) (lf 3383707)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 123709890863261) (lf 3547567)) (node (lf 33537319477275) (lf 69823216672815) (lf 13208364209916567142438) (lf 3449251)) (node (lf 1368227) (lf 5436399625) (lf 1657384043480219696) (lf 139648446742556)))) (node (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 6241787981) (lf 16712007896)) (node (node (lf 9731956871) (lf 15436636262) (lf 9731956871) (lf 9731956871)) (lf 16040468655) (lf 122610110881943) (lf 3244315)) (node (lf 118207768879251) (lf 12685107355) (lf 140202833862871) (lf 3375445)) (node (lf 855771900466610318) (lf 35738221944865) (lf 16712016103) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 5436465223) (lf 1139548160517701820)) (node (node (lf 7674638256168252850312) (lf 16912449620) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362477609) (lf 136354476007576) (lf 3457321)) (node (lf 18143619768341) (lf 33538661785629) (lf 1585320401457348688) (lf 3440993)) (node (lf 53330676293649) (lf 581699) (lf 16980484301) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 136351522422836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 1712209) (lf 3187075)) (node (node (lf 15944596496389) (lf 15772467302) (lf 15944596496389) (lf 15944596496389)) (lf 12550856883) (lf 53332555767837) (lf 3522871)) (node (lf 972865490711134344) (lf 139100905971885) (lf 15906709731) (lf 3342703)) (node (lf 106113677893777) (lf 6912794631) (lf 140203773255855) (lf 100066027552796))) (node (node (node (lf 84122371432581) (lf 12885590080) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 123159329751184) (lf 3326223)) (node (lf 99516071190661) (lf 170427993604118) (lf 1008927827197264028) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 106115691372719) (lf 131407143297191) (lf 3187075)) (node (lf 29140078370853) (lf 1477237857080344584) (lf 1859795) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 11611218085) (lf 1679555) (lf 991317)) (node (node (lf 1155085) (lf 15772155968) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 981902380672499858) (lf 3490067)) (node (lf 30238247673875) (lf 104465887019174) (lf 53332690001999) (lf 3424585)) (node (lf 121508719730829) (lf 17114341567) (lf 1908841) (lf 3383707))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 7315496973) (lf 17114816699)) (node (node (lf 13892706439) (lf 16644595832) (lf 13892706439) (lf 13892706439)) (lf 16040583343) (lf 999917878962176150) (lf 3211553)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 140202699612375) (lf 3473751)) (node (lf 999903581216882830) (lf 1441187618913386528) (lf 893035) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929608) (lf 7449862223) (lf 210015244632126)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 14832853203) (lf 3244331)) (node (lf 1261025489527685128) (lf 139101174472891) (lf 1585320401323032608) (lf 3359079)) (node (lf 12953329821) (lf 1613893) (lf 1957999) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 13087719478) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 6510223437) (lf 3293443)) (node (node (lf 46732801155093) (lf 16644923512) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995749) (lf 68725718556701) (lf 3350935)) (node (lf 10537361555) (lf 1564735) (lf 129757540286628) (lf 3482023)) (node (lf 123708011454617) (lf 127007486173319) (lf 7315726385) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 1335380) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 1794255) (lf 696373)) (node (node (lf 112710479126669) (lf 688195) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1761367) (lf 3277079)) (node (lf 47832447000599) (lf 855784546461073558) (lf 69825364418639) (lf 3162443)) (node (lf 8117414157133615939724) (lf 12819292335) (lf 8121032807) (lf 3506559))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 14027432077) (lf 8389500989)) (node (node (lf 82209907429036952849072136) (lf 17047249022) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622121) (lf 136904298930391) (lf 3227941)) (node (lf 118209782145171) (lf 68723839311931) (lf 14967038159) (lf 3440987)) (node (lf 53328528777241) (lf 106115624304816) (lf 1925347) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 16040730831) (lf 140203773386943)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 1810525) (lf 3391797)) (node (lf 88520954929289) (lf 106115557138605) (lf 1013431976714764496) (lf 3506535)) (node (lf 15100813465) (lf 13758931077) (lf 8523735119) (lf 136349643374616))) (node (node (node (lf 1677860873) (lf 126456051843126) (lf 1677860873) (lf 1677860873)) (lf 1053944579064430754) (lf 6510223377) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 17047576702) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 99517749035156) (lf 123709890977949) (lf 3473729)) (node (lf 14698373275) (lf 69823350956087) (lf 1612349146718330950) (lf 3375481)) (node (lf 303139) (lf 1035941177349128326) (lf 13577299093589848621104) (lf 15771861020)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 1053962173398220994) (lf 2040040)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 188022327394326) (lf 3473689)) (node (lf 10256777044238822162438) (lf 4228341787) (lf 140202833862875) (lf 3293515)) (node (lf 10403111055) (lf 9371810785588751548590) (lf 8121032745) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 11274977320) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 15906611405) (lf 139105000063196)) (node (node (lf 7674566190327676371080) (lf 876628) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703017) (lf 136354476007638) (lf 3326247)) (node (lf 118209782145159) (lf 35738221912093) (lf 1843297) (lf 3318163)) (node (lf 35736342700049) (lf 106115489988768) (lf 8389500973) (lf 92369177608216))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 16040845519) (lf 140203706269886)) (node (node (lf 29138736029715) (lf 138553498501216) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 51133398294557) (lf 3424567)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 1013431976446263456) (lf 3342701)) (node (lf 88521223381137) (lf 6912860231) (lf 140203773452495) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 123709085556881) (lf 3211529)) (node (lf 99516339626131) (lf 34638307581975) (lf 139103322218653) (lf 3178821)) (node (lf 33537319477269) (lf 106115691405495) (lf 131407277777095) (lf 3473785)) (node (lf 1466531) (lf 5436383241) (lf 2056419) (lf 11274616867)))) (node (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 7315529805) (lf 17114833147)) (node (node (lf 113809185431687) (lf 1925187) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 119311441649815) (lf 3277083)) (node (lf 10268893319) (lf 16845873339) (lf 15101321431) (lf 3391829)) (node (lf 999887088542466190) (lf 1441187619047702576) (lf 15638257833) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 6376005711) (lf 139104060407996)) (node (node (lf 1543675923) (lf 17046683732) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 1794139) (lf 3506473)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 12986944728738600452128) (lf 3473761)) (node (lf 10625756950164750401552) (lf 1614019) (lf 16980484269) (lf 10201096216))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 6510223439) (lf 3195139)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 68725987057741) (lf 3391803)) (node (lf 972865490711117960) (lf 139100905971869) (lf 15906709669) (lf 3375473)) (node (lf 123705863938193) (lf 56630687883271) (lf 1076488969238724782) (lf 105563585773596))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 123159329734800) (lf 3440913)) (node (lf 99516339626117) (lf 1396149973036613654) (lf 1135028616763637916) (lf 3227975)) (node (lf 85837127663781805736230924) (lf 12953575607) (lf 1071984270166999238) (lf 3219847)) (node (lf 29139809902597) (lf 1477237857751449608) (lf 1859763) (lf 12214255651))))) (node (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 1794253) (lf 991285)) (node (node (lf 9887797121270329483268) (lf 136352327729216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 6241820741) (lf 3178773)) (node (lf 47830433718291) (lf 104465887019158) (lf 69825498701911) (lf 3457353)) (node (lf 6936696433977169445004) (lf 12819325111) (lf 8121032807) (lf 3408255))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 14027432133) (lf 16846119099)) (node (node (lf 927837190414786694) (lf 16912449603) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 972895731106496662) (lf 3244321)) (node (lf 118209782161559) (lf 1548349) (lf 14967070935) (lf 3490135)) (node (lf 1318945) (lf 106115691421873) (lf 909419) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331913224) (lf 100949364644900102929432590) (lf 210015244501054)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 14967070875) (lf 3260715)) (node (lf 1261025489527668744) (lf 103916399665309) (lf 123710025212121) (lf 3408231)) (node (lf 15100813469) (lf 5704884293) (lf 8523735143) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 12214501430) (lf 1677795333) (lf 1677795333)) (lf 1925295) (lf 663629) (lf 3326211)) (node (node (lf 29139004465157) (lf 16912449643) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 12550643867) (lf 35738356244535) (lf 129757942939812) (lf 3506545)) (node (lf 123708011454609) (lf 127008023044231) (lf 7315529777) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 12148056197) (lf 1925327) (lf 2039929)) (node (node (lf 95118293049477) (lf 1597524) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 52232641372183) (lf 3375385)) (node (lf 47832446984211) (lf 1531963) (lf 12913153249393756520526) (lf 3195211)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 66527500754985) (lf 3539327))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 14832738501) (lf 68726792364093)) (node (node (lf 82209907429036952849055752) (lf 14362001492) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719401) (lf 123709622509721) (lf 3309861)) (node (lf 12282159239) (lf 35738221977645) (lf 17114587351) (lf 3277149)) (node (lf 35736342732817) (lf 106115624304800) (lf 2056427) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 12080283700) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957412) (lf 14966972615) (lf 140204511707358)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864788446912544936) (lf 53332555817045) (lf 3522869)) (node (lf 88520954912905) (lf 106115557138589) (lf 8302034753247350751392) (lf 3539303)) (node (lf 12953329809) (lf 112163408068740) (lf 8523735087) (lf 138548666662936))) (node (node (node (lf 2751602697) (lf 12214689846) (lf 2751602697) (lf 2751602697)) (lf 1417261) (lf 663569) (lf 3514795)) (node (node (lf 83418980840616371454885892) (lf 138555109113976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846776247694688404) (lf 139103053766813) (lf 3506497)) (node (lf 981886983818403986) (lf 69823350956079) (lf 1612349146718330918) (lf 3408249)) (node (lf 319523) (lf 5436399685) (lf 1657385143260282928) (lf 136349911810076)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 1679437) (lf 2040024)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 1540282755446259734) (lf 3490073)) (node (lf 10268893331) (lf 1414164371881811994) (lf 15101321435) (lf 3342667)) (node (lf 12819062935) (lf 1581121) (lf 860201) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 15906480269) (lf 139105000063164)) (node (node (lf 7674638247921714299016) (lf 1925204) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362477613) (lf 123159866687640) (lf 3375401)) (node (lf 7896026202252887867526) (lf 68723839311917) (lf 53332690051153) (lf 3375457)) (node (lf 53328528744465) (lf 1597507) (lf 7315497005) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 16040714383) (lf 1148555359906676926)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 53332555767885) (lf 3473719)) (node (lf 972865490711134356) (lf 139101174472861) (lf 1013430876934635680) (lf 3211631)) (node (lf 106113677893785) (lf 6912925767) (lf 140203773452463) (lf 92369446043676))) (node (node (node (lf 92918464454791) (lf 139650191573046) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 123159329751244) (lf 3293453)) (node (lf 86321931657349) (lf 170428463505446) (lf 139103053652125) (lf 3227973)) (node (lf 51131384602653) (lf 12953575611) (lf 131407277777063) (lf 3506553)) (node (lf 1859747) (lf 7046995977) (lf 2056403) (lf 11275624488)))) (node (node (node (node (lf 2483134469) (lf 16643981347) (lf 2483134469) (lf 2483134469)) (lf 56628540203047) (lf 6241755205) (lf 16980599003)) (node (node (lf 11745239183) (lf 1597547) (lf 11745239183) (lf 11745239183)) (lf 11745419407) (lf 118211661586583) (lf 3293467)) (node (lf 12282175639) (lf 12819325107) (lf 140202833862863) (lf 3473749)) (node (lf 999903581619568790) (lf 1441187619047702560) (lf 136904835915945) (lf 9664364560))) (node (node (node (lf 4764852231) (lf 15771959336) (lf 4764852231) (lf 4764852231)) (lf 10920688686960707141640) (lf 7449747535) (lf 2089087)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 4362477585) (lf 6376104027) (lf 3522857)) (node (lf 10330320810210796666888) (lf 95509714830349899516968988) (lf 1585320401457348640) (lf 3490145)) (node (lf 10625756967207516209168) (lf 1630403) (lf 15906480301) (lf 13087473688))) (node (node (node (lf 22541666164743) (lf 139650057355316) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 663631) (lf 3227907)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 53332555702301) (lf 3244349)) (node (lf 1270064574820999186) (lf 139100905906333) (lf 129757943185604) (lf 3408241)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 1144045712696787118) (lf 10469531676))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 14698602707) (lf 3457297)) (node (lf 702645114753925252) (lf 1396149973036613654) (lf 1826911) (lf 3342663)) (node (lf 121506840682651) (lf 140200686117047) (lf 1071984270166999206) (lf 3391869)) (node (lf 10773096719422698307588) (lf 1477237857751433224) (lf 1728691) (lf 12215148598))))) (node (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 12148088997) (lf 1925325) (lf 1024085)) (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 51132995510293) (lf 3277077)) (node (lf 30238247673863) (lf 100617260679318) (lf 69825498701903) (lf 3490121)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 860263) (lf 3441023))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 14832771277) (lf 9372081034554964132026)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 999917878962077846) (lf 3178789)) (node (lf 12282159251) (lf 35738222026805) (lf 17114587355) (lf 3539287)) (node (lf 18143888220177) (lf 106115557105825) (lf 1941739) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 97318121824421) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 14698569883) (lf 3309867)) (node (lf 88520954929301) (lf 139100906021045) (lf 123710025179345) (lf 3424615)) (node (lf 10805780625) (lf 5704818693) (lf 7449927759) (lf 10201423896))) (node (node (node (lf 2751537157) (lf 117659958689846) (lf 2751537157) (lf 2751537157)) (lf 1532067) (lf 6510223437) (lf 3350935)) (node (node (lf 46731190509573) (lf 16913358972) (lf 46731190509573) (lf 46731190509573)) (lf 103366241173668) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 14698127515) (lf 69823350956091) (lf 1892455) (lf 3539313)) (node (lf 8265006124671490523280) (lf 1035945575865442498) (lf 1657385143260479568) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 1794243) (lf 25233924200)) (node (node (lf 112711552835717) (lf 14362001475) (lf 112711552835717) (lf 112711552835717)) (lf 7449468967) (lf 188022797295686) (lf 3408153)) (node (lf 47832446984199) (lf 4228358203) (lf 12913288357382577635406) (lf 3244363)) (node (lf 12819112087) (lf 17114325175) (lf 7047274537) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 15906480325) (lf 1711436585126035516)) (node (node (lf 79724190736521) (lf 15033172052) (lf 79724190736521) (lf 79724190736521)) (lf 4362477615) (lf 136903762043033) (lf 3227943)) (node (lf 14429642887) (lf 35738221977629) (lf 17114587343) (lf 3293533)) (node (lf 53328528777233) (lf 869299194305052832) (lf 1941613) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 16040714439) (lf 140204511707326)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 68725987057755) (lf 3359031)) (node (lf 119307817394325) (lf 139101174472885) (lf 1013431976714764448) (lf 3178861)) (node (lf 15100813457) (lf 1630279) (lf 69826438291535) (lf 139648178307096))) (node (node (node (lf 2751668233) (lf 15772074038) (lf 2751668233) (lf 2751668233)) (lf 3288703013) (lf 6510223377) (lf 3547567)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 103366241058964) (lf 139103322218701) (lf 3522881)) (node (lf 1286173) (lf 69823216705591) (lf 1612345848116068390) (lf 3424633)) (node (lf 1351843) (lf 4765294601) (lf 1657385142991847472) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 1925155) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 5436448837) (lf 16712007896)) (node (node (lf 1216014783430647814) (lf 15435874371) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879702671) (lf 119311441748167) (lf 3522841)) (node (lf 100615582834835) (lf 12819341499) (lf 123710025162959) (lf 3359055)) (node (lf 14966841487) (lf 35738356162593) (lf 8121032745) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 1695823) (lf 139104999932092)) (node (node (lf 7674638256168252850316) (lf 16643981396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 136354006220952) (lf 3424553)) (node (lf 1253401) (lf 68723839311901) (lf 53332690051105) (lf 3408225)) (node (lf 53330676293657) (lf 565315) (lf 13429788191944845393964) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 3162371)) (node (node (lf 46731190509587) (lf 15435915366) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 68725987057749) (lf 3506487)) (node (lf 972861642219094152) (lf 103915996946589) (lf 1892579) (lf 3285391)) (node (lf 123705863938201) (lf 5839052807) (lf 131407143362735) (lf 98966515908636))) (node (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 114912791199888) (lf 3211535)) (node (lf 99516339658901) (lf 170428463505430) (lf 1135030266232520908) (lf 3293509)) (node (lf 85835946946058649289785356) (lf 140200686117051) (lf 128108608413863) (lf 3539321)) (node (lf 1351717) (lf 1477237857751449668) (lf 2056371) (lf 12080021539)))) (node (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 7315497029) (lf 16980598971)) (node (node (lf 13892722831) (lf 1925315) (lf 13892722831) (lf 13892722831)) (lf 16040452263) (lf 122609976533143) (lf 3391773)) (node (lf 14429659287) (lf 12819325083) (lf 15101321423) (lf 3359063)) (node (lf 999903581619568782) (lf 11806208975238779502624) (lf 16712016041) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 136350717116456) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929636) (lf 6375989319) (lf 69826438225983)) (node (node (lf 1234000593027235859) (lf 126458199326806) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751783081) (lf 1558297154291458074) (lf 3162411)) (node (lf 1261025489527685140) (lf 106115557187765) (lf 12986944728738600452128) (lf 3514795)) (node (lf 10805813401) (lf 1728707) (lf 139104127393965) (lf 10201235480))) (node (node (node (lf 1677795335) (lf 105565330604086) (lf 1677795335) (lf 1677795335)) (lf 1925293) (lf 6510223439) (lf 3252619)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 68725987057693) (lf 3277117)) (node (lf 1270064576834273307) (lf 7084401006900703232156) (lf 129757943185572) (lf 3441009)) (node (lf 106113677861009) (lf 127008023109831) (lf 7449976881) (lf 13087506460))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 14430134419) (lf 3490065)) (node (lf 810733704834072708) (lf 100617327796375) (lf 53332690034775) (lf 3375433)) (node (lf 86322065875085) (lf 12953575599) (lf 1044962122311188646) (lf 3416479)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 137454121795762) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce2479c3d5091d 0x23de34888f58ee2 0xbba47cc2d30609 0x9aa47dc0fb040a) (w 0x12521bbc3770702 0x50c34686710e3e 0x23fe29484a091fb 0x1bfc480c7830e3d)) (q (w 0x19ac3a4856e9207 0x86424a866b8e46 0x1b3a482c3d50b1e 0x242634689078f06) (w 0x243609f890b85ee 0x1dfc3be490f81c6 0xdc410982f49223 0x1b0c0fe82571227))) (q (q (w 0x197432c865f0d4e 0x4fa48ac0010cae 0x171432149178216 0x24c04d80b49233) (w 0x17d4326491b8826 0x247e480868c923b 0x1e1c32249218922 0x18ca334c7210cd2)) (q (w 0x1e0c3c049238c36 0x58c0798184924b 0x45408d8014924f 0x24ae33484909253) (w 0x24b642d892310b9 0x9aa497c1cb02b1 0x562498c37506fe 0x1dfc34f49338392)))) (q (q (q (w 0x24d630d86368d3f 0x122438f87830e31 0x7444424719891e 0x1dfc373493791a2) (w 0x24ee3bd870c9273 0x1cd249ec34f1269 0x25063c0893f8f06 0x16142f749438a82)) (q (w 0x251e1c18650928b 0x1d8c39149498a5a 0xe3c184494b8e92 0x253e1c78304929b) (w 0x1c7a4a8c77f0e35 0x14ee29d893f927e 0x15fa4a9c93f091d 0x1cfc39e4955845a))) (q (q (w 0x15044acc6ed12af 0x217a4aec39f12b7 0x128a4afc889129e 0x186c31a49618a36) (w 0x25961b5864492c7 0x4424b3c7830dc9 0xb1413541118d12 0x25a60df819a8d13)) (q (w 0x18e24b5c6cf05e9 0x1d6a4b6c4cb0b5e 0x25c63a1896f8f06 0x1c4a4b9c5f70c69) (w 0x95c1ff86c70e66 0x25de16b82e892eb 0x18da220c441091d 0xe0c1d84979869e))))) (q (q (q (q (w 0x199c364497b8392 0xe0c0d046c984ae 0x25fe115805892fb 0x9aa4c0c35b0c6d) (w 0xd8c1d049838c3e 0x261e0df8152930b 0x26263f080f71099 0xe824c5c2d305d1)) (q (w 0x263e2a0898d92b2 0x1b2a4c8c27904d5 0x228c00a46cb8efe 0xd6c17448a3903e) (w 0x265611283089327 0x1e021c3c38704d5 0x135c3e6496792ce 0x7bc0f88250932f))) (q (q (w 0x1dbe3b8876e9333 0x146c253499b8dd2 0x267e3c18742933b 0x13224d0c5fd060d) (w 0x1b1c12b49a38c3a 0x72c29085528d8f 0x1e064b78780934b 0x13224b7c4f31301)) (q (w 0x25f20b4c48102d2 0x2462240c1d10a42 0x1c7c248497d92ce 0x56a38fc7350ce2) (w 0x24a24d3c1d501ee 0x26a608f880f1122 0x24a6446880b1251 0x7c40f983070ff9)))) (q (q (q (w 0x264e16989929357 0x21d409081170029 0xd541d949ad9156 0x6bc29f49af83aa) (w 0x25ae338896a8a7f 0x1df24d8c36b05e9 0x1dc4374477d9272 0x131429849398d6e)) (q (w 0x13160d08199089a 0x123a298c6250bfd 0xbd436b866d0e4a 0x1c82312c36b0a0a) (w 0x26ce3c387218ee2 0x1dc438149b5891e 0xfec4dcc739136f 0x19324dec5411377))) (q (q (w 0x1dc436949bf8c36 0x191417a87870da7 0x270e036878e9383 0x15742b082830b81) (w 0x9fc1418252938b 0xd6413549c78b82 0x272e3b886b69393 0x273e11f89cd8ebe)) (q (w 0xba44e4c3471391 0x274e4ab854093a3 0x123a4eac2d305d5 0x1dfc38049d78a0a) (w 0x13b4264471b8e36 0x16e42af49d982ce 0x277610582e693b7 0xd261a4835d04d5)))))) (q (q (q (q (q (w 0x6840cd831f0725 0x1996333866493bf 0xba41c2828104d5 0x199e16988f905d6) (w 0x14e24f0c2d90bfd 0x1c924f1c78b12ae 0x3cc4bb49e58e7e 0xc141b1864492ef)) (q (w 0x27a616c826a93cf 0x17fa4f5c0fb1325 0x15dc30949ed8c3a 0x27c6234854093df) (w 0x27ce29e89590739 0x150a4a9c9530a79 0x24fc29e49f588d2 0x19b4392849293ef))) (q (q (w 0xbe24fcc2fb0dae 0x19b6392866d0dae 0x9aa18ec31d0bfd 0x69426247258c46) (w 0x1cfc38349fb8202 0xfec4ffc6bb13fb 0x16542348a018486 0x19bc34b4a038572)) (q (w 0x24c2502c1450d2f 0x70c1d983b106a2 0x28262378540940f 0x2505c0dd0fad) (w 0xeaa32ec65f0cba 0x67232fc29b0526 0x1a40a14a0d82ca 0x14c623e8530941f)))) (q (q (q (w 0x7c411889e90609 0x284e06784889423 0x1ada50ac2d305cd 0x19bc35e46b791ea) (w 0x1b6633786d88d7b 0x8a413548f585ea 0x11a42ca83fa942f 0x62a50dc06f1433)) (q (w 0x19bc3664a1d82ca 0x1b361058a148cdf 0x95a50fc46907ed 0x1bc1fc46c38d86) (w 0x1c3e38783fe9443 0x9aa511c33f04d5 0x1d82512c357068a 0x289e39d87618ec6))) (q (q (w 0x1322514c5430be2 0x1326310852702ce 0xba2515c03105d1 0x1b3c4d842818502) (w 0x1d8c38246718ce2 0x282a516c6930e0b 0x2241444a0b81c6 0x28c65168144945f)) (q (w 0xe82519c5bb0c71 0x28c450c4a358dd2 0x23dc2a14a3180de 0x157a51cc145146f) (w 0x6ac3ed4a3b8b76 0x24240a14a3d836e 0x2544347490985f6 0x196432b8000947f))))) (q (q (q (q (w 0x1966305885a8caf 0x1ae2520c66d0925 0x290e34986b98ec6 0x245c522c91f0925) (w 0x136429e4a478216 0x292e1b188f89493 0x50a392c5ad0e49 0x1dc43484a4d820e)) (q (w 0x4fc527c6e90d23 0x14144fb89d694a3 0x294e30d864e93ef 0x1f6252ac60b109d) (w 0x1940a24a5789b2 0x17862f0854094b3 0x7c411a82d313a1 0x296e037814293a3))) (q (q (w 0x2976142831b06c1 0x51252fc38f0ca9 0xef41f44a6181be 0x28b6516814287d3) (w 0x1d02531c3890ca9 0x25642a14a05940a 0x29960e380b892b3 0x185a533c60b1171)) (q (w 0x10ac23a4a69895e 0x1ad2535c0b90162 0x1b3e3678a6d8f06 0x22ea537c60b10f1) (w 0x182c4564a718c16 0x29d602d83fa94e7 0x14e253bc1011481 0x16c0a84a79927e)))) (q (q (q (w 0x24ec3984a7b8202 0x298a287c50f07fe 0xa7405246238c46 0x1cfc37683a2814b) (w 0xe8a39ec5430e7a 0x181c426493b856e 0x288e1a58a2294c7 0x120a53ec20d05d5)) (q (w 0x12c43084a7f8192 0x1584217855e9503 0x27364e682429507 0xe8a528ca510745) (w 0xc12542c3370352 0x290c0a24a87823a 0x2a2603785950486 0x1654545c06f0485))) (q (q (w 0x227c53f85fe951b 0x29fe2d684110b56 0xec41d682c31445 0x2a4606e87d8951f) (w 0x2a4e31a855b05cd 0xdda54ac0c101f9 0xd3c31a83ad0b76 0xb241bb4a978c36)) (q (w 0x185254cc3ad0766 0x9e41734a9b8956 0x2a7613f86350bee 0x17ba54fc5c50c81) (w 0x1dc43c34aa18f02 0x2a964d986489547 0x2a9e2cc85570afd 0x9aa554c0890319))))))) (q (q (q (q (q (q (w 0x9ec1674aab8baa 0x2ab61d883ad0532 0x285238dc71b07f9 0x1282515c2d31456) (w 0x1292557c47d0a22 0x228a558c12b08fe 0x1cfc3a54ab38256 0x2ade2cc8612956b)) (q (w 0xd461a0835104d5 0x4f255cc5210ca1 0x252c249413d8d2e 0x2ad43834abb8ae2) (w 0x257e080895e8e0f 0x2ad602a8057060d 0x285406080311145 0x177255ec2d305d2))) (q (q (w 0x240c1fc4abf889e 0x2b0e2ab857c9583 0x17a4562c7710ebd 0xa6c11b4ac78e8e) (w 0x2b262fe89a1060a 0x15b2565c75b0bdd 0x2b1c2b64acd8422 0x2b3e0248158958f)) (q (w 0x1d1c3b887870c91 0xecc1bc83508c93 0x19242b64ad18762 0x2a8e55187468c93) (w 0x154a3a4c7630e91 0x4944d54ad38a36 0x1444275854e95ab 0x1d0e536874295af)))) (q (q (q (w 0x29b60ac802702a9 0xbba56cc5990c2d 0x2b143814adb81ee 0x2b1614983b08e07) (w 0x2b761a58a231262 0xeb41d982c91261 0xa9e04e82a695bf 0x288c56e89310586)) (q (w 0xba256ecadf0696 0x8c41814ae18bee 0x2b96480876a95c7 0xc8a573c37304d5) (w 0xdf41814ae982ca 0x9c01482ee95d7 0x2bbe30188b895db 0x16bc2b14af18c02))) (q (q (w 0x2bd631a88e695e7 0x264257bc5c51161 0x12c2bf4991852a 0xbbc16a899095f3) (w 0x68257dc3b305d2 0x17ec1734afd89fa 0x2c0623683fc95ff 0x1552581c5fb05d5)) (q (w 0x10d40494b058852 0x19963328000886b 0xff2583c27f0ac5 0x2b141814b0980da) (w 0x1241834b0b86f2 0x2c3e1198306961b 0x682588c3d513f1 0xe341c34b13813a))))) (q (q (q (q (w 0x2c561318360870f 0x193c58bc29f0605 0xc1a58cc61b071a 0x2c6e16988f90536) (w 0xfea58ec9670c8d 0x11b42e285ef0e06 0xa0614082ea963f 0xc22590c5190945)) (q (w 0x17a2591c21106c6 0x170c32a4b258b8a 0x2ca607c8a7c964f 0x682377c6f10ddd) (w 0x2cae1c58309053a 0x23e2596c2930611 0xb40c64b2f870e 0x2cce13c82cc9663))) (q (q (w 0x1e3a333cb1b0ccd 0xdf447c4b358576 0x17141ea8aba966f 0xb4c58c89c89577) (w 0x2cee15d87a89673 0x2c259ec2bb0f39 0xec259fc049009e 0x3f25a0c1d11262)) (q (w 0xc0a5a1c00b0006 0x1dc43a34b4580a6 0x1dc61788ad48e8f 0x9aa56ac2990e49) (w 0x294a5a3c3530686 0xec25a4cb470532 0x1e62596c379165a 0x266c1d04b4b8576)))) (q (q (q (w 0x2d3e37783a0969b 0xb4c5a8c11d129d 0x2d562f9856296a7 0xe243284b578c66) (w 0x18d25acc72504d6 0xba457d85f70b4e 0x29257dc34f075a 0x16b431340a5809e)) (q (w 0x176e2d485da8c4f 0xfaa1f3c3bd07cd 0xefc24143eb877a 0xf361dd83cc8907) (w 0x8e211ac1f10469 0x7c411b423983e2 0x17762d485dc846f 0x83a2e0c5a70b81))) (q (q (w 0x18c452e420f83de 0x26460f7899094bb 0x16da55fc5a9157d 0x7b411045b78b46) (w 0x88e0f682228443 0xf721e4c3b70791 0x16942e843dd8772 0x7f60f581fc8ba3)) (q (w 0x26b20ffc1eb03fd 0xd6454e49ad904e 0x271e2d389c6953b 0x2b7a4afc10b12bd) (w 0x142c2204adf839a 0x2aee2c38aba8883 0x2c7a56ec1cd15b9 0x3c48d4b1f8b0e)))))) (q (q (q (q (q (w 0x24560f589149237 0x2331c6630001 0x1984000465b8cb6 0x2fe34180be8003) (w 0x95a330c6bf04ad 0x1b1412b46838d82 0xc5636d831484af 0xffa35fc70b07fd)) (q (w 0x1c441ff46c18e1a 0x1b6e38983fe8d8b 0x11121ffc71507fd 0x1ca425f44458e2e) (w 0x12fe39584be8e17 0xc52222c7830889 0x1dfc38543158efe 0x19f63b1867c8e17))) (q (q (w 0x1a5233fc73f0cfd 0x1cfc05f46958e7e 0x1a8637886a0817f 0x1982340c6f10d01) (w 0x1de435f46618ef2 0x1aa63bd86a88d7f 0x1a0a32dc77b0cb5 0x1dec36046838ef6)) (q (w 0x1aae3b486aa8d83 0x1bd2357c7690d5d 0x1da437d46f18ed2 0x63ab80008deb) (w 0x1b1212bc75704ad 0x1ccc33a46c58eae 0x1a76399869c8ceb 0x1cba37bc7330ded)))) (q (q (q (w 0x1ccc33146fb8e66 0x1b6e39986da8cc7 0x1aca33cc6e30cf1 0x227c00a46b38dc6) (w 0x102620480148dc7 0x521dfc3bf0029 0x200c00a43bb8776 0x1c4644e80148e1b)) (q (w 0x521dac3b50029 0xf0400a43bd877a 0x100e20180148783 0x52207c40f0029) (w 0x223400a47139062 0x1c5e43b80148e2b 0x52394c8a70029 0x224400a472b9156))) (q (q (w 0x1cce43180148e5f 0x5239fc8990029 0x225400a47578f7a 0x1da642580148ec7) (w 0x523bcc79b0029 0x4c20940158fbe 0x1dee40384128027 0x104a004c0090825)) (q (w 0x206c3bd400f801e 0x1b8e40d86e28827 0x1c42386c1e90e19 0x20141da47119032) (w 0xf060fa83c0876b 0x1c52389c7f50e25 0x200438b47159016 0x1ca641187288e2f))))) (q (q (q (q (w 0x1cba395c8270e55 0x1ff4399472f901e 0x1cfe40a873e8e67 0x1d8a3abc7b10ead) (w 0x1fe43b447639022 0x1de63c987788ed3 0xc2200ac7d30029 0xe945a4477b9422)) (q (w 0x1e0e001891a8eff 0x2400780131145 0x45c1dd479391c6 0x45c451479b8242) (w 0x1b6417b47bd8242 0x3a401c78d0fbf 0xc12403c5130a3a 0x266c1ce481b870e))) (q (q (w 0x212e1ea88529063 0x2b52431c5c510a5 0xeb4328865304f6 0x21de29683830762) (w 0x2d1c3bf83810761 0xb0c1648ae68703 0xec23bfc3b3075a 0x2d1c161888d86f2)) (q (w 0xe041d648918efe 0x22560db89f48703 0x2c233cc679012d 0xb9a44cc2950542) (w 0x11a41fe489d8062 0x51451f8488913f 0x260a453c4d901ba 0x22ae31d863704fe)))) (q (q (q (w 0x17a248dc61b0ca1 0x8fa4c1c5af0b86 0xb0c1354a118422 0x40c32e42c98592) (w 0x2b562808644947f 0x2b9e22f846707fd 0x12925a4c5f70c71 0x3640a24b5b8bea)) (q (w 0x150c4b685f096bb 0x2d8616a8ae896bf 0x2d8e1d782c90c3e 0x2d960a182f30485) (w 0x2d9e2e184fd0c99 0x2da62f7863f0a81 0x17a25b5c2b90745 0x8fa5b6c5a30b4a))) (q (q (w 0x27625b7c1ed03d6 0x276630e852508fa 0x3325b8c6970ecd 0x58c16b847f0252) (w 0xb243d34b7381e6 0x2d925bac81f11c6 0x2da25b2c6bd0d2e 0x1a2a5b4c7410ece)) (q (w 0x16da089c1130002 0x14f2345c6db0ea2 0x13342808ad51282 0x2dde08182f68ea3) (w 0x2de6098837b0609 0x140429e4b7b85a6 0x21d25bfc4cd16fb 0x1e4a5c0c37b0706)))))))) (q (q (q (q (q (q (q (w 0x294c48d84530a46 0x2e160fb82ec9707 0x2d7a5c3c05b0489 0x1bac376876112ae) (w 0x95c36f4b898742 0xe0c48d42578676 0x1a1a5c5c52d0dbf 0x13445be40018002)) (q (w 0x1e640e087da8d0f 0x2e3610c856e96fb 0x2e0c5c7c4330c6d 0x1e4a5c1c61b12c6) (w 0x128c5c8c52b0a4a 0x2e5606886629727 0x1c5a5cbcb710bd5 0x2e66004800f0026))) (q (q (w 0x23ac004800f0e55 0x2e7623385429737 0x2e7e2d185a50bcd 0x191251fc107147d) (w 0x14ac2534ba1924a 0x4a409788a29747 0x2ace0998ab2974b 0xa9a5d3c931075d)) (q (w 0xe3c48d42a78716 0x16a414f89c89753 0x7ac1204bab83e2 0x40764bad83da) (w 0x3b629688888003 0x2ebe03180e10289 0x2ec621f84430ad5 0x2ece1a7834d0fdd)))) (q (q (q (w 0x1dda5dac34f1315 0x14b43284bb78d2e 0x2eee29688f09773 0x23ac3d581cd174d) (w 0x1bc1204bbd904e 0x2f064e482ec977f 0x28525e1c45b0e1d 0x3442734bc5869e)) (q (w 0x1b1432e872d01aa 0xf741fd4bc78e1e 0xbb42fb86369793 0x2f362d286409797) (w 0xe725dbcbb70c1d 0x1bc1fd4bcf864a 0x150421e864097a3 0x2ec0004bd38a0e))) (q (q (w 0x2f5601a83ba8003 0x29325ebc06f0289 0x290c1224a4d80ba 0x27f43ba4bd9828a) (w 0x2f560f78bd497b7 0x266e1d1899b0c1d 0x2e625eec1310615 0x141c3224b999106)) (q (w 0xaac15886c697bf 0x24007872e97c3 0xff25f1c8c30026 0x90a4dcc5411372) (w 0x1fb25f2c3a11272 0x1bbc1ce4be7866e 0x26ee4dd854297d3 0x2fae34886e90739))))) (q (q (q (q (w 0xe825f6ca4f0289 0x13b43c94b1d963a 0x241c17b4bef89ea 0x1a4c38283fc97e3) (w 0x2fd61ef858097e7 0x19025fbc2190481 0xf3c2534bf98b86 0x141c28086da97f7)) (q (w 0x141c280870e97fb 0x25ae4b586b497ff 0x2e6e47580131735 0x253a600c52d1175) (w 0x290c0a14c038262 0x2d941d04a438486 0x15043a08c058dde 0xa8c5114c078572))) (q (q (w 0x73456f8add151e 0x7cc0f782e695bb 0x302e2fb82ea9813 0x15020c0c18101f9) (w 0x303e0a28c0d91ee 0x1292608c4d710e5 0x2b743ce4c1387ca 0x302260ac80b116a)) (q (w 0xbb260bc7d3069a 0x27b42094c1985aa 0x306e1e083bd03e6 0x8d25f8c36b17e1) (w 0x30762bf857b053e 0xe8251ac6911469 0x2fc61b58bf10dca 0x2b2260fc21917c9)))) (q (q (q (w 0x1276178849d1356 0x190a44ec89d05d1 0xa8c2ed49ab924a 0x308e48d89bf1843) (w 0xe825c7cb8f12c5 0x26043ec497d92fa 0xefa612c4cb09b2 0x25043204c2788fe)) (q (w 0xb4c60149418a7a 0x2b8e1c58ae29807 0x1772614c6cf0481 0x14b432a4c2b8896) (w 0x1282617c363185b 0x2ec42a04c31879e 0x10f421c856a9763 0xe34181443d9762))) (q (q (w 0xee41db83f69763 0x2e401280b69867 0x30de1128302986b 0x15b261cc5230941) (w 0x27bc2be4c3b8b86 0x113c1f54c3d8af6 0x127c1f445738ae6 0x120a24fc055089a)) (q (w 0x12bc30a4c3f8192 0x310e23485389883 0x2822622c9570ee9 0x6c45244c47836a) (w 0x31262ed864e9493 0x1852625c4830bfd 0x2c0404c4d8962 0x313e0ac80ff0103)))))) (q (q (q (q (q (w 0xe02628c27f059d 0x314431d438186fa 0x1d842f74c518766 0x2c7e1ea8b1e98a7) (w 0x145c62ac04b07d5 0x2be262bc4a3094a 0x1c7c29e4af98092 0x316609284a28e3f)) (q (w 0x18d262dcc450a81 0x1e40ad4c5d8b76 0x318648088f298bf 0x318e09289a10949) (w 0xfaa632c46f0be1 0x319e25284a3089a 0x46c0ac4c6988fe 0x15aa635c073038e))) (q (q (w 0x191a636c5c707a6 0x289c2a14c6f8b8a 0xb3a639c5ef18e3 0x48c0ac4c758532) (w 0x162c41c4c7780e6 0x554023815a98f3 0x23cc5b3856a98f7 0x47c0aa4b6787aa)) (q (w 0x31fe1aa87d498fb 0xbba640c9710ae1 0x170c3114c838416 0x32162ad86348c47) (w 0x321e07780f50e25 0x2a9647985c51549 0x27da644c38b150d 0x1e40a84c8b87aa)))) (q (q (q (w 0x155c2ae4c8d81ea 0xa4c0584c8f8b32 0xa8c58b4c91813a 0x324e1198aa6962f) (w 0x2d161698b4511f1 0x176a64acaa30ad9 0x8da64bc29f0aea 0xb245034c9980a6)) (q (w 0x14c38943418682 0x326e18283030182 0x32762cc85571879 0x172c1e884410889) (w 0x1e042f344419202 0x1e062e28a9f088b 0xd421a0c34115bd 0xe0c1d686530532))) (q (q (w 0x29f264fca070386 0xd2c4ee4ca181f6 0x73416483a89947 0x329e0358b1e994b) (w 0x124a654c06b1601 0x314c3494cab9202 0x28541b9899098a7 0x32be37f83fa995b)) (q (w 0x32c6184804f0341 0x1b320f2c1e51121 0x7b417a489186ae 0x32d608584929967) (w 0x229a65bc5570bfd 0x36c09f48a78356 0x32ee0db813e9973 0x122265ec0dd148d))))) (q (q (q (q (w 0x19a265fc0dd09b2 0x3272334c50506d6 0x225c3238cc18b86 0x330e4f28aa50f16) (w 0x1c9a524c5051491 0xa940d04cc58fbe 0x180c4454cc78ca6 0xee42c88a1e9993)) (q (w 0x332e3ba89fd076e 0x332c666c5910c1d 0x32d4572860e9997 0x333e10382ee95cb) (w 0xfe2665cccb1125 0xd340b64bdb97b6 0xa0c10743198632 0x33461aa863a841f))) (q (q (w 0x2e32669c1c902a9 0xd5431b4b8d8772 0x335e290865299ab 0x33663b589011969) (w 0x16ec30d83530c69 0x337630d896e99b7 0x337e067890b1975 0xe8a670c5b90c71)) (q (w 0xe4455c4ce38dde 0x160c3094ce58c36 0x33a6238855299cf 0xeb230cc59f0c31) (w 0x11342524ceb8392 0x16e431d4ced8946 0x2586255896099df 0x33c60e3807f02a1)))) (q (q (q (w 0x32fa679c59f105d 0x163c5c64cbf92a2 0x33d615b83a0971b 0x2462510ca21105d) (w 0x1542514cf786d6 0xee450f4cf98942 0xf842534a1f876e 0x224a67ec12f19f7)) (q (w 0x4bc2544cff943e 0x340e1e685609a03 0x34161fc89031969 0x184a683c1c50a9d) (w 0x1ac0a14d098b3e 0x193461086509a17 0x189610c86249843 0x18da686c3e10951))) (q (q (w 0x1dac3074d0f8bea 0x2c16582863a9a23 0x33ea689c1a90739 0x155c2b04cfb8246) (w 0x345e28f854c9a2b 0xe6a4d1c5111345 0x11b42f74d1986d6 0x18544504d1b857a)) (q (w 0xa142e04d1d9992 0x348623e8cf89a3f 0x30ca691c59d0c2d 0x1ba2692c74b13fa) (w 0x167c5104d27936e 0x1c8c38286130b06 0x12c444787bb196a 0x33244508d1d0956))))))) (q (q (q (q (q (q (w 0x288643083b70772 0x166444b8d251719 0x224c234858310c2 0x21863098cf31442) (w 0x123a5c6c2b90bdd 0x330e28283b91986 0x23cc2c389031865 0x267c2b74c3388d2)) (q (w 0x34961b5864299e7 0xbda694c9430c8d 0x28846654d2b8202 0x1502430c8611142) (w 0x6c41ce4a2189fa 0x2724519826a9997 0x34b610882429467 0x1572697c47d0945))) (q (q (w 0x83e2fc8561041e 0x2282698c22d04a1 0x16bc2f84d339992 0x34de4c2830a9a6b) (w 0x1dea69cc11d10c1 0x218444d8805070e 0x34ec14185609a77 0x33244508599191e)) (q (w 0x330a69dc5571a72 0x223c141877b06c6 0x166464785611126 0x347444d84b1095e) (w 0x22a42ab88611a72 0x15ba661cd331a76 0x22a44cf894d0422 0x30cc50f85050dfe)))) (q (q (q (w 0x12bc449888f0b0e 0x225c66488a10962 0xee468e8d391986 0x17f41824a1f90c2) (w 0x330e11683069867 0x318e024804b18c5 0x33fa5a7c363169d 0x27f4664c6150962)) (q (w 0x16645b3889699ff 0x181c452861b0c26 0x222c1dc89d71152 0x224a3a5ccff0e96) (w 0x33223a5c74b189a 0x1d2e3a587230e0a 0x1d2e3a58c41111d 0xd42ca8d31105d))) (q (q (w 0x224e2c188610056 0xc2416c82a304d5 0x20141168203060e 0x20ba44dc8611136) (w 0x10bc2af889b0b2a 0x155c449879b079a 0x160c2c38897193a 0x287c43088050e96)) (q (w 0x3c4175474b9a66 0xe3c185479b840e 0x226e16983069127 0x1c5250fc20713a9) (w 0x22d400780090026 0x2d861c48b6096cf 0x332607880f90e29 0x129c25183e5184d))))) (q (q (q (q (w 0x3bc07a8714984f 0x81c16a82e699ff 0x1a2615f86889a3b 0x34c61b7837112e9) (w 0x38c3ed8981108d 0x2d943934d3381ba 0x42c10c89090922 0x34ee1ad87da9a73)) (q (w 0x2ee2636c58718d9 0x1d5a5dcc61b0722 0x1f24004800f0026 0x13a423e89a29a7b) (w 0xe2c1c28a329347 0xc7e18f816c9467 0x34fe483810b05ed 0x18cc142831704d5))) (q (q (w 0x941254d418c6e 0x9c1254025805a 0x11f461c402d8062 0x261e08d89869873) (w 0xa0218fc31f0335 0x16f42b14d4381f2 0xa9422a85da9a8b 0x352628284909a8f)) (q (w 0xae42b7874316dd 0x160c2cc881307aa 0x12bc406861303da 0x352e30388088adf) (w 0x353636c878d1231 0x28ac17480c10e19 0x2d1418182251392 0xb4c40b81e911f2)))) (q (q (q (w 0x45c594870c9a9f 0x9aa6a8c2d30242 0x2724173820b070a 0xb4c40b81e90716) (w 0x6a415c8a5083d3 0xc941a787d10ffe 0x3043868a2b13d6 0x1fcc0808b45019e)) (q (w 0x23e46a887af1a9e 0x49c38647d183d2 0xb4c5a287d114fa 0x4fa0f4c1e911f2) (w 0x352c410470d97d6 0x15b20f4c1e90fa3 0x26ea40bca8d0e86 0xde461b482188d2))) (q (q (w 0x30de2e2856c97d7 0x207640e86031011 0x352e102802704a1 0x4fa561c2311585) (w 0x14143204d4f976e 0x249452586449aa3 0x354e03481449497 0x355636a87490ad9)) (q (w 0x34426abc5fd05d5 0x19b42484d11920e 0x35661058a3a8cdb 0xbe436a86b9177d) (w 0x1fcc0f581ed0216 0x1fec30985831a12 0x7241d941eb83d2 0x1ffa5dfc2a9069e)))))) (q (q (q (q (q (w 0x1ae45b78bbf0572 0x160c68487f30daa 0x2dbe0f587af0c26 0x33aa2b7c56f0c29) (w 0xd8c2b787ff069e 0x34243f98b6f1966 0x7ac3d781e90ff6 0xd8c529882483d7)) (q (w 0x15b465985c30b8a 0x1ad44098907133e 0x1ebc0378bad0b32 0x7a43fd81ed1882) (w 0x184c2c18d090fe6 0x7a640e81eb101a 0x132c2d783250c71 0x6e42a185f11336))) (q (q (w 0x30da0f5c2bd08de 0x7b64d886d50e92 0x2d7a2b7c7470ad9 0x11a42f747af88d2) (w 0x1fee25786188fe7 0x12a23ffc42f0799 0x1f42406c6550bea 0x13f454f41e983d2)) (q (w 0x204e23585428fa3 0x347240ec1c9174d 0x69c0a24825867e 0x15f422783e896df) (w 0x2e7626a8b9c974f 0x35225d6c4f30c6d 0x2efe08586698cd2 0x2ba261bc4490aa9)))) (q (q (q (w 0x2da41d04cb385b2 0x1fdc30588089ab7 0x1f40ad41e983d2 0xd601a83cc8fef) (w 0x1eea404c4ef1609 0x2c634474b8e96 0x2c1630d8b8e8f77 0x1102345c5a30d15)) (q (w 0x70c5b144418a16 0x11ec200847896c7 0x11ee16b879a88f3 0x11023cdc5051549) (w 0xd545b1444188ba 0x2e3e0db8c0696c7 0x602603c2011789 0xffa0c0c0030016))) (q (q (w 0x2e52634c4cd09aa 0x31e25cac1e901b2 0x1bc4e14c798b2e 0x25ae4b5823e9387) (w 0x357630e84ed1301 0x32d26afc42f0c75 0xf540a0891f923e 0x153a6b0c10b00de)) (q (w 0x248409f4d63896e 0x359618782f49243 0x5026b3c3d50ad5 0x186c2ff4d698216) (w 0x35b61ea84929ad7 0x5b26b7c47d0951 0x35c60d081a3037e 0x7a432b868501d5))))) (q (q (q (q (w 0x1a1613781fe81d7 0x55262fc0f918bd 0x19526b9c11901e2 0x16a45554d758baa) (w 0x30dc2a74aab8b02 0x35de28c84a8986f 0x1a2a6bcc3831571 0x35ee2f385ef04e6)) (q (w 0x129a4a1c943153d 0x129a6bec05300ae 0x191a6bfc0470096 0x14243204aa19542) (w 0x360e0e7819a9b03 0x7a4284850b12e9 0x11cc23880089b0b 0x150420c853c9b0f))) (q (q (w 0x195e0f486569b13 0x199232dc1e90cb5 0x7a432e466583d2 0x198e0f486628cbb) (w 0x1b22363c1e90d8d 0x7a436146c983d2 0x19860f486608d87 0x44a341c1e90d05)) (q (w 0x7a44ba411383d2 0x2f860f48be092eb 0x2f1a12bc1e904ad 0x7a40004bc783d2) (w 0x28fe0f48a3e8003 0x1efa0f4c1e91a61 0x2572698c8ad095e 0x1b143964d8b88d2)))) (q (q (q (w 0x363e2cd857c9b1b 0x1ea26c8c07f0495 0x2fa43c64d9388d6 0x1b0c357822097d3) (w 0x1abe2348aa08443 0x3746cac10b1241 0x2400787629b2f 0xffa6ccc8cf0026)) (q (w 0x13b469e4d9b8cca 0x114c69e4d9d89ea 0x10cc529891b0982 0x367e1a78963127a) (w 0x15b26d0c6030f7d 0x336c1bb4da3933e 0x367e3d887c91b3e 0x18ca6afc42d1abd))) (q (q (w 0x36c3f04da58bee 0x12b42aa4da781c6 0xa140c64da983c6 0x7c450b4dab850e) (w 0x32c263816c942f 0x48c6bf81529b5b 0x309c1f584a69b5f 0x44632d81109b63)) (q (w 0x36ce12c826306bd 0x1c3a075c0bb01d5 0x27a26dac50309fe 0x206e184881b044a) (w 0x366a4f4c3870ca9 0x272c3c34db7878a 0x169c2d686349b73 0x157401a855e9b77))))))))) (q (q (q (q (q (q (q (q (w 0x238e30188e2806b 0x16ac2d384070069 0x36f61088580806b 0x3402471c8e31169) (w 0x23d43bb4d0187ca 0x22d26dfc60f11eb 0x370e4738dc18c0e 0x37160ac80c102b5)) (q (w 0xbd26e3c60b1169 0x1a5c0a04dc98432 0x16ce2d989749b97 0x16242b887431519) (w 0x371c42b47438b8a 0x37044738dbb069e 0x370611b83029b77 0xc126e3c2190485))) (q (q (w 0x370264cc3031932 0x23ca6e0cb4505a6 0xf541fb494b9296 0x373e03482429b9b) (w 0x35c26e8c10d0921 0x374e005805500a2 0x2c029804f1ae1 0x14e0298ace9ae3)) (q (w 0x2b3e0db810b17e1 0x2e861d08ba10dc9 0x36ec132825f0599 0x26864d084a284bf) (w 0xc1a5f8c3d51955 0xc2253fc2d314fe 0x3dc1b04dd58262 0x2f921b0c2e705d6)))) (q (q (q (w 0x124a6ebc1b700de 0xb326ecc3db021e 0x6dc1d042cd8476 0x1b8e07786e29bb7) (w 0xd8c1b58dd510dd 0xd42cf825e9bab 0x23d610c88f484bf 0x2bd26eec06f0489)) (q (w 0x169c2d683250662 0x129462a815295eb 0x97e12f88e29bbf 0x1d626f0ccf30ed5) (w 0x15c1f547598d92 0x37962e489749bc7 0x193216fc2df0745 0x19362d485ad0a42))) (q (q (w 0x250a6f3c99f1acd 0x22d26f4c50508d2 0x42c55d4deb89ae 0x2c2414ded8432) (w 0xb4c53f85ff046e 0x16ac20882650b5a 0x29fe01a85990b3e 0x35443c3872111e5)) (q (w 0x141429c4d518a0a 0x25c46b34def88d2 0xd42cf883c92e3 0x2ad41c98dd2907b) (w 0x128c25385fd07d6 0x9a413284fd023e 0x912134c411081a 0x158c35e839383ee))))) (q (q (q (q (w 0x26e42a083c30e82 0x1fca208c5ab0b4e 0x26dc3b08bd10ad2 0x375c1d086e90dd6) (w 0x104427e865506c6 0x16a42d6859911b2 0x11a415c80350b06 0x220c0db883d00de)) (q (w 0x1bac6ad44119b76 0x1fca4dcc6b90d7a 0xf0c2e283fd0e06 0x7dc2cc856311b2) (w 0x104447589b9048a 0x16ac2d3806f036e 0x20f415c80350b06 0x10462348dbb1106))) (q (q (w 0x18cc0cb8183016d 0x16b452989bf12c6 0x60e12f85a70b52 0xd8c27e832512b9) (w 0x16a452989bf12c6 0x220c41e82b90b4e 0x193a0cbc4691b76 0x16a42d6898f06c6)) (q (w 0x220c234883d0572 0x37ac2a1425f9b76 0xd8c1d086ed12ae 0x239c12f84fd0caa) (w 0xae42d485ad032e 0x11a46dd8883107a 0x1fac0c18dc2832f 0x6940dc87a50362)))) (q (q (q (w 0x14cc2038475032e 0x60e6dd8883081a 0x12bc3b2826913a5 0x37a42e288c30fe6) (w 0xae401a858311b2 0x11a46dd8883107a 0x60c47584110f92 0x1b8a0cbc0350b32)) (q (w 0x47c635815514da 0x69420887c9095e 0x6c43f581b90f4a 0x65e6dd8883032e) (w 0x17143f98c610eb5 0xd42c1859911b2 0x36ec441883d0572 0x23ac0cb88c30a0a))) (q (q (w 0x193446741838306 0x2c8c58e41978306 0x21bc08085c50e86 0x65c69c88fd11d6) (w 0x185425588c307aa 0x36ec44182b90b06 0x166446c8183119e 0x65e41e803500de)) (q (w 0x97e20685ad1841 0xc240808a450285 0x864437897d06c6 0xae41ea87430422) (w 0x20f40378dbb1106 0x166446c825f11d6 0x9a601a819709fa 0x25f46ea8d7d046d)))))) (q (q (q (q (q (w 0xae413282691186 0x20f411d8dbb1106 0x166412f88eb11b2 0x9960cb84fd006a) (w 0x38c134cbed0745 0x21bc53f885715ea 0x12ac45a88c31bda 0x1bc12f88eb04ca)) (q (w 0x65c27e859911b2 0x36ec44182b9006a 0xd641e8183119e 0xdac085880312c9) (w 0x16b42798632832f 0x26d454f425f8b4e 0x101e3818bd084cb 0x6a43f5825f1b85))) (q (q (w 0x233c6dd8883006a 0xf5413240358306 0xd462687c884bf 0x27d201ac183119e) (w 0x35346e44183940a 0x24646dc8a8c84cb 0x103615c836b0432 0x104648c89670735)) (q (w 0x28fa028c05107d5 0x28fc36145a780ca 0x16ae081813e8b53 0x19022d6c0d31b35) (w 0x22e7c5070b9e 0x15a412146418042 0xff420e85428c9b 0xd9c32146e388c6)))) (q (q (q (w 0x1d0e03783fc8e07 0x238a3d2c2b90735 0x4243324035806a 0x106c2db47c9820a) (w 0x20f657385408fd7 0x215e2f782730bcd 0x143a437c925153d 0x10642f848838886)) (q (w 0x10ec21f83f6916b 0xdb41b386c69187 0x23662e28570919f 0x261a471c4f319a1) (w 0x8442b848e780e6 0x23f610882fa91d7 0x150a4aec92512c9 0x20c430749678362))) (q (q (w 0x261e01583cc9063 0x33d24c7c2770be1 0x10ec2f749b58372 0x14845d4443b8886) (w 0x5ce0b9839a9373 0x237a4e9c2750d8d 0x232c3f388dd19ba 0x1b1439684e4948b)) (q (w 0x1cb61a78d3a89cb 0x2ed45e2803101f9 0x29fe02182408063 0x90a57ac2550445) (w 0x1a141214b238572 0x5940cc46858482 0x337615e85f099a3 0x2d8c3298c75075d))))) (q (q (q (q (w 0x70c1c1834d19b6 0x26e442e4c75806a 0x358a67ac85b10a2 0x1d8a69cc1dd09e6) (w 0x264a69dc23301e2 0x7fc11f4d4d81ee 0x358e1a783b29ab7 0x1f3a6bec2b916d9)) (q (w 0x367e3da87cd1b3e 0x33526dcc37d0609 0x8cc2bf4cd58c36 0xde40f8826a9b77) (w 0xd4182830706e6 0x6400f82449b87 0x26403980589ba7 0x37a60f18d629bab))) (q (q (w 0x37ae0fc832d05c1 0x19126f8c5cd0c8d 0x16ec2b14df386de 0x37de04c80589beb) (w 0xab4121828f0bd5 0xdf44008386851f 0x1acc11145eb806a 0x1ace1e883d507fe)) (q (w 0x221a04bc291012d 0xd442388011782 0x233427987e89783 0x29fe01d8a7e9bf3) (w 0x124c01f80390481 0x107c2f8403994fe 0x139421088b494ff 0xffa272c43b097a)))) (q (q (q (w 0x246a45acae714fe 0x7c41814a7f86fa 0x2ea442f4dfb83e6 0x37fe02d82429bfb) (w 0xce60fc833905c1 0x1942700c10d0925 0x8642b84e0386fa 0x21604281769c0b)) (q (w 0x26fa703c32516bd 0x43417b4e098baa 0x124c01d86849c17 0x1aa432d810f042e) (w 0x383615c85f08077 0x9aa1bbc03506ed 0xd43c1426b806a 0x24c601a89308f07))) (q (q (w 0x199a3bdc0350ef5 0xd45034667806a 0xd2601a8348940f 0x2712512c0351449) (w 0xd451149c5806a 0xd4601a83509447 0x274254bc035152d 0xd456849d1806a)) (q (w 0x264601a899095a3 0x2b7a1c3c035070d 0xd45a04adf806a 0x2d1e01a8b469683) (w 0x2d624e4c0351391 0xd459c4b59806a 0x2cbe01a8b2e9673 0x22547c035151d))))))) (q (q (q (q (q (q (w 0xd43bf4009806a 0x2a6601a8a988eff 0x22aa5b1c03516c5 0xd416448ab806a) (w 0x3e01a800e8593 0x201a009c0350025 0xd456e4807806a 0xe0601a838095bb)) (q (w 0xd02652c0351949 0xd464f4341806a 0x79601a81e4993f 0x28ca656c0351959) (w 0xd46a04a33806a 0x1a2601a86889a83 0x20726c3c0351b0d 0xd44f4481d806a))) (q (q (w 0x285e01a8a1693d3 0x44201ac0351035 0x1f0a40dc74b0176 0x262a707c1c903a2) (w 0x243b44e11869a 0x38561b486c69c27 0x1cca70bcaeb0e65 0x1cfa70cc0090026)) (q (w 0x386e0048013001e 0x2df40e681c30f21 0x38761a5837696fb 0xeb270fc3b10766) (w 0xb145118e2186ee 0x384a70fce1f057e 0xbaa709c013001e 0x385a711c1f303de)))) (q (q (q (w 0x7cc003800d03e2 0xe3c01a4e178022 0x253c2fb8650806b 0xeb2712c11d071e) (w 0x1c4a713cb8103a2 0x1a22714c0090026 0x38b66b18e2b904a 0xecc1d683730d11)) (q (w 0x2d1c344888c9c5f 0x92a446ce2f0686 0x9aa718c2991756 0xc7c0d04e338722) (w 0x258a051c11b0146 0x166c68a431f8b76 0xc9c19686c69a2b 0x38d60d98790864f))) (q (q (w 0x333a71bc3d70925 0xe4448d4e3986b6 0x388c6678e3b9392 0x194c6a381a09c7b) (w 0x331e1c88cc69c7f 0x331c4e48c5d16b1 0x1ed2720c61b0396 0x3a650587ad01d2)) (q (w 0x194a6bac3911ae9 0x331c5ac4e438b86 0x38de0878e369c8b 0x391e0df81c70f21) (w 0x2852724c3491269 0x81c68a4e4b840e 0x393604e80b09a2b 0x9aa70bce170701))))) (q (q (q (q (w 0x1ee2727c38b070a 0x2cdc4af4d9f9b3e 0x39462768b9892bf 0x394e11380a100b1) (w 0x24009800f0029 0x8b42978c489cab 0x253c4a68e250bee 0x6e45044c49871e)) (q (w 0x2a4654887b69c4b 0x257e08082d312bd 0x1d5a72bc9c90c6d 0x39663d680f301f6) (w 0x1fc03e847b0ef1 0x16e46d24e5b80ee 0x35d42f98aaa9cbb 0x38a2555c26b142e))) (q (q (w 0x3c70c4e29801e 0xdce1b9826a9c33 0x1fc272fc4d90fe1 0x398606780dd1326) (w 0xffa731c5c90bdd 0x2dfc6c487c90872 0x141409c80e10a82 0x2f1441141398772)) (q (w 0x2b844bc443983de 0xc8c1354e65869e 0x272472789949ccf 0x744446499586b2) (w 0xfb61f68d7a9cd3 0x39ae03b811b02a1 0xecc736c2c51261 0x1a245a04ceb99d6)))) (q (q (q (w 0xdca737c3530686 0x3024716437386f2 0x39c64e48a149c5b 0x1d8a6dbc3c71b6d) (w 0x1992739c127025a 0x92a73ac0d501c2 0x94273bc9c9052a 0x8be1178e798b36)) (q (w 0x51273dca1f0e65 0x28341354e7d836e 0x17342f44a0d9c9e 0x3a065a383ac9cff) (w 0x3142741cac1091d 0x10641fb4c51968e 0x8b42b688d68833 0x3a1618385a50422))) (q (q (w 0x38bc56882bf06a1 0x7bc4ea87f89c5f 0x4b409388a29d0f 0x2e9e5d3857e9d13) (w 0x1f2a745cabf0af9 0x17ba746c7ed01ba 0x11bc6394e8f944e 0x1fc406e87ce9d23)) (q (w 0x3a5609380149d27 0x3a5e3f280dd0f85 0x255c2488139091d 0x1ef4597413993ca) (w 0x2fae5f58a229d33 0x2c9a172c2e51ced 0x305c4004b2789fa 0x2fae1698bea982f)))))) (q (q (q (q (q (w 0x2a7a73bc08d0309 0x329c3d34e9b8f16 0x2b8c15482c111b6 0x3043e580fd005a) (w 0x89450f82d3023a 0x392c4e4835b132a 0x2ec44774995903e 0x392c4e48225132a)) (q (w 0x2656169881f11da 0x171439187491acd 0x1e2448c4bb19ada 0x180c68489949d3b) (w 0x80c51d49958c0e 0x3a8668488589d3f 0x228a4cac603132a 0x2d82751c1150236))) (q (q (w 0x32d2392c26b0e4a 0xafc3924b618cd6 0xe0c0e183a9058a 0x11cc0494cb5869a) (w 0x8a405c80b1004a 0x27241ac809d0582 0x3a9628f8792804b 0x3c407c80a31145)) (q (w 0x3aa603b88a29d4f 0x1fb2755c5270f25 0x3ab626584d91302 0x1e9c72d82c10495) (w 0x1f44514eaf840e 0x32ba758ce6b02a2 0x236a759c44107a2 0x3abc01282111576)))) (q (q (q (w 0x72c40f89c90f4e 0x1e4c2778e5c804b 0xbac71e851d0a26 0x1a246f44e3d840e) (w 0xd6c56d4e5d904a 0x3abe2dd826a95b7 0xb941f3844d0341 0x272411380a11ca6)) (q (w 0x394e14a81a085cb 0x13bc2a28ea70f25 0xb9c2fb863709d2 0x1dc117892f05ca) (w 0x72c75880f91146 0x81c56d847b103e 0x151651d826a85cb 0x35b41088e7911b5))) (q (q (w 0x1b94483890105fa 0x940d682bd073e 0x3e403e82ef064a 0x122c17281011d46) (w 0xdac1038adb0fda 0x9640f8e5d110a 0x38f407c8ea305c9 0x122c438802511de)) (q (w 0x347457f8544804b 0x94412982931392 0x236c0d28c8a85cb 0x3a8c03b822f02b2) (w 0x69438f42fd9146 0x1f40ab815b0202 0x81c28282fd01f2 0x4346db42fd88f6))))) (q (q (q (q (w 0x254448084890926 0x13fc28187370e6a 0xf5423589530a86 0x236c3d380cf034a) (w 0x8bc635815702b2 0x228c751803700ee 0x64471886548a8b 0x55c0ad89c9031e)) (q (w 0x151407c807d05de 0x11ec17e88ef0c36 0x2b6c3f684d9103e 0x9446884b3040e) (w 0x96245887110c2 0x3a340d4836b0e19 0xd3c1ad88850fda 0x3f20c8c7cb064a))) (q (q (w 0xb9c2fb82d712de 0x181c476819105de 0xbf63e5810b040e 0x68a2a2ce3b05dd) (w 0x27241c88653054a 0xb5c06080c305ce 0x14844b7854501fa 0x207c17e88ef0c36)) (q (w 0x30e103860711da 0x15842cd8bb111b5 0x6441778aff0066 0x180c3e5810b040e) (w 0x6941ea8a4685fb 0x27246ba8cc711b6 0x38ca497c61b103e 0x34744b1891b0b76)))) (q (q (q (w 0x14844b78e8d125e 0x4d417e88ef0c36 0x21c406180050006 0x181c476848b103e) (w 0xea2061c6030f96 0x1e9c1b1868903b2 0x32ec6238645110a 0x1a5c39a878b01fa)) (q (w 0x24044f280cf05ae 0x347417782e70e4e 0x14140c882fd0922 0x1f2c0858207103e) (w 0x2aac46d41358c06 0x32f427e83cf07aa 0xd1c51e87ed1b2e 0x207c1a7835b06b2))) (q (q (w 0x166c57c822e8323 0x6dc52383d511b6 0x3f44518cb5110a 0x33c3e58207103e) (w 0x27d449f8d6c845f 0x166c0d584d911b6 0xcc47d85610fda 0x8bc1038aff05de)) (q (w 0xbbc57f82e705ae 0x81c09a88ef0322 0x234430187cb0216 0x23b443880250186) (w 0x964ca86030c0e 0x30f2061c1150e65 0x170209ac59d0baa 0x6462b0855f085e)))))))) (q (q (q (q (q (q (q (w 0x1584117c7ff0abd 0x3dc51282ee85fb 0x1516711854491f7 0x37ba497c6ef0ecd) (w 0x237c3f388cb09b2 0x81c4cc82e4927f 0x35b44d9891885cb 0x26666e58726932b)) (q (w 0x26ce4b7835b15c1 0x15842af80330ffd 0x2aae30388dc8fff 0x925d8c60710e5) (w 0x28d448b40259a12 0xf6c10f89f89917 0x16ce2d885b287b7 0x221a4fcc60711a5))) (q (q (w 0x3cc3ec4cb58c0e 0x13c40094d1d8e66 0x17742bd4d9789d6 0x24bc1d04dcb8452) (w 0x180c0128ea09c63 0x214c4318d66804b 0x1f5c1aa88469acf 0x38f623880909c77)) (q (w 0x1ac15e8a350285 0x2ae630d8ab8946b 0x124272ec2af0741 0x176432a4e79998a) (w 0x13243c9852f1d43 0xf5c56044c98bfa 0xf446824ac19c6e 0x2b065608e7507fe)))) (q (q (q (w 0xfea5f9cbf30285 0x6cc51a4d058e0a 0x341e2798d06946b 0x1a32717c1dd1c5d) (w 0x10e44004ea797e2 0x3ad62e989be9d63 0x155c75bc59b0ffd 0x3aaa75cc3d511b6)) (q (w 0x130427c4eab8a5e 0x333c57f87fe9d77 0x3afe27e89469d7b 0xd8c662ccc51ad9) (w 0x13bc7094ec19236 0x16ec4984ec389d2 0x39fa762c635075a 0x17c0a04e7f855e))) (q (q (w 0x6846a386549d8f 0x3b2e30580249d93 0xef2061c11b0185 0x240c1fb4ecd956a) (w 0x3b3e14982389207 0x542768c25304a2 0x84417c4a7594ea 0x3b5663087349da7)) (q (w 0x3b5e22c82a90bdd 0x32be1ea8cab195d 0x29e62348a7911e5 0x327276cc50504bd) (w 0x6d44094bf997f2 0xd412c8c489027 0x1ac15e8268806b 0xe2c1854c498366))))) (q (q (q (q (w 0x3b7608b83069db7 0x3b7e0dc82bd0741 0x3b8623781b912b6 0x3b8e27484ef0f25) (w 0x294a70ac3651c29 0x3922772c5d50722 0x338c3b34e4989e6 0x3b9e08d872a99c7)) (q (w 0x11bc15e8e8f1c49 0x3bae62688ca9dd3 0x2d6201ac11d0069 0x289c2a04eed8a5e) (w 0x16ec7764eef8bce 0xd2431b86351b3a 0x39426cec7b10c36 0x39b41d64e5189ea))) (q (q (w 0x39b60e88e6f0766 0x39be12186cf1b91 0x20da776c2951155 0x232a778c7b3189a) (w 0x2adc3f34ef3956e 0x85c1eb8a409deb 0x114c22a89de9def 0x13145534ef98bae)) (q (w 0x177414f82a3054a 0x13160368b00854b 0xdda580c59910fd 0x3bf63288efb99b6) (w 0x336c1aa81d51c41 0x440f98c4a9c43 0x75427683ad06ee 0x246a625c9350c36)))) (q (q (q (w 0x1f4c27c83770982 0x24d466d85591896 0x31343098963160a 0x102c2608c208ab3) (w 0x2c1449a8c4b89f2 0x5bc2ac4eff8c36 0x246a2accc4d1dfe 0x3bfe30d864f08a6)) (q (w 0x1304261831d0ca1 0x18dc2dd8b9904d6 0x186c4008963160a 0xba42fb8c84863b) (w 0x152425a44c385de 0x1ed457d8e650c2a 0x3b644284c858f62 0x16642618f0190a6))) (q (q (w 0x2172781cc4d0c26 0x3c0e3098f030986 0x21442cc8ed910a5 0x3c0c782c34f10ba) (w 0x122c6428613189a 0xeb454e8930990b 0x1ec47078f039ac6 0x185425a8533069e)) (q (w 0x2a4a707c7b50916 0x2a74135861f05aa 0x3c0442e4a939812 0xecc14a85991526) (w 0x53c7828613075a 0x383c30a8613189a 0x1562642c60b190a 0x1566309848b0b32)))))) (q (q (q (q (q (w 0x11a447981a50a75 0x175414c88530762 0xddc75f84d90c9e 0x1fe442887d7168e) (w 0x15641a98355069e 0x186c6cf86150962 0x182c3148c850c7a 0x184c76c8b008a77)) (q (w 0x312a580cc4d10fa 0x2c1431b84c301ee 0x3812625c5990c36 0x246c2e184fd1296) (w 0x252e1ea861b0c9e 0x272459c885f0722 0x22242cc887f1896 0x20b43098c4d1602))) (q (q (w 0x14ec3dc88471002 0xa9229dcecb0c16 0x2f542ae42a59df2 0x28340b185bb1476) (w 0x175c22a845312d2 0x2c0608e85570b32 0x17741f4829f154d 0xe2c55f4b019602)) (q (w 0x2c041198c930612 0x1d843f94b01823a 0x383e76c887e990b 0x354a507c1b5141d) (w 0x282447b8d53836a 0x12d430a4ebf836a 0x3c1608589049df3 0x14cc09b848b1df1)))) (q (q (q (w 0x26642484f078a76 0x3c2e0d38a889e13 0xb224ccc9991ad9 0x7343bf83b10686) (w 0x37ec7404f0d86f6 0x3c3e1db8db69d03 0x744740cb2d1d01 0x37b44224f1186f6)) (q (w 0x152430a4f1390a6 0xd3c6048afb1cca 0x2662789c0cf1e26 0x35844224f1580de) (w 0xdfc5494f1790a6 0xd3c0e88d63075a 0x3c4c78b8a938c26 0x4dc2458ef9156e))) (q (q (w 0x2a4c41b4d638c16 0x2a4e3058d631052 0x2b442fb8b0b1155 0xd545d684f303ba) (w 0x3745da8e870fae 0x4047404b0b819e 0x214c4cc837b03a2 0x370c4718a949ac7)) (q (w 0x2f14515820b0ab6 0x358c1a782d3176a 0x184c09b806f156e 0x82c1b948e39616) (w 0x2ed45e28a2b1936 0x20a43fa834f05a6 0x182c5498ef911c6 0x4dc765848b1e0e))))) (q (q (q (q (w 0x197c64c48e38a76 0xa7c1844a938606 0x21741a782e8952b 0x282a585c5f70c36) (w 0x384a64dc355069e 0x282c1bb84ed1dfe 0xbba505c85d0ff2 0x16ec50586130ab6)) (q (w 0x2c2c31b86350866 0x2d02505cc9b019e 0xc241a98b470526 0x26640808b811c4e) (w 0x184c2cc806f11be 0x2c2e41388d510ea 0x1664037899911bd 0x35e44284c9b8c26))) (q (q (w 0x152454b4d638c36 0x24f430a8ef90a93 0x326c6b1834f1812 0x4dc245810b1416) (w 0x182c78388e30a76 0x2c2c30d8d789937 0x122c64d8ef91416 0x3c1c471853b026e)) (q (w 0x152430a4a0b8c16 0x20dc3058829127a 0x3c1c50588430fea 0x21fa2a4cecb11c6) (w 0xd2418e48e3953e 0x155c64e85d30baa 0x14145fc4a0b9002 0x141409c878b11c6)))) (q (q (q (w 0x25ba471c5490a76 0x1cb4067887d15c2 0x211c29d80dd0fb6 0x238e47185490c16) (w 0x1bc4cc8ab710fd 0x3b2c416853b11c6 0x272436648e38a92 0x23e458d8b0b9c9e)) (q (w 0x238c080810b10be 0x182c42388010a76 0x30ec4df48e38a92 0x39e436a84fd0e92) (w 0x17ac42f82f70432 0xd8c50585bb10fe 0x1cb472889631dfe 0x14ec06e8d330fb6))) (q (q (w 0x182c4238ecb105a 0x152447188890c36 0x174c4e4831c8bd7 0x155c64e8ee5063b) (w 0x14bc7284a0b9002 0x24847828a3d1bfa 0x272418f8b5897f3 0x28f218fc91b0722)) (q (w 0x13f44908bf91302 0x17ac505887f063e 0x2004765882d0a76 0x222430d860b108e) (w 0xc722f5c54911c6 0x13f42ab89bf1c12 0x1bc4cc8f0910fe 0x21f44b787db01ba))))))) (q (q (q (q (q (q (w 0x3b2c416853b0bd6 0x186c30588471002 0xc762a488e31112 0xc74085895f10bd) (w 0x211c29d88e31112 0x2f1a18ec5490c16 0x2e745bf805d08be 0x3840a1871f0a82)) (q (w 0x240439a87270d2e 0x2f3202ec5050922 0x141424889e50f16 0x21541a785588a77) (w 0x14ec47485498c16 0x122c77c831d1102 0x3b6446b453b8a66 0x156618e86130b32))) (q (q (w 0x184a2f5c29f0bb5 0x25343278eff192e 0x404085886d1702 0x1f1a471c8e90c36) (w 0x156447488e30a92 0x14ee18e88810a76 0x4040858f1110d9 0x39922a4cc4d0f8e)) (q (w 0x156606780dd1bf2 0x166441d8f1511ad 0x1f1c30985591a12 0x15264668549189a) (w 0x14ec2a4860b10a9 0xc76673831d1102 0x214a29dcae904d5 0x28413545498c16)))) (q (q (q (w 0x10cc26087928143 0x17545a38963126a 0xddc48d8a531dfe 0xfb22acc81f19b6) (w 0x1244249863f0a16 0x19b21f6c3c505ee 0x2162285c10f042e 0x8cc451466d8c16)) (q (w 0x257e26c87ec91c7 0x7241a7881f1e05 0x180c3e5860b10b2 0x6c2444a0b863a) (w 0x2e065a383ae96ff 0x3bec5a385d514a5 0x2fe62ea857c979b 0x3a7c3448a170499))) (q (q (w 0x30ee2ab8825040e 0x176a64bc78d153d 0x4745964c9b8532 0xc743364b2d8392) (w 0x339e745857e99b7 0x33c74681c315f5 0xdcc1814d33903e 0xc2c118853a9ac7)) (q (w 0x34e669c8e8c8a77 0x3a326bccd5505f1 0x31d627e881f18ea 0x336a6fcc37b1bf5) (w 0x4dc6994cdb8c06 0x37f6085806f1e12 0x24043b083ed0911 0x1a343498951120e))))) (q (q (q (q (w 0x153c0a084cb0d1e 0x142446889371a72 0x18a46fe84fd0a0a 0x336c09b848b096e) (w 0x42c037831d1142 0x6945ec43ed9416 0xdcc1d583ad0552 0x1bc40f834f0416)) (q (w 0x21c46998bc503ee 0x282c09b859507da 0x3af21f6c31d19b6 0x3b2c2c18937840e) (w 0xd3c1f68d33907e 0x180c18e88e119b6 0x266463a890487db 0x4dc085855911b6))) (q (q (w 0x1566336806f0476 0x2cdc1c081811579 0x24f41a7881f176a 0x21c42ac8d328303) (w 0x23bc336834f0302 0x282c09b831d11c2 0x2fe20c0c60307da 0x22121c0c26b142e)) (q (w 0x60618e81810c06 0x14ea18ec4ed0c6d 0x32cc13543ed9c9e 0x15660d487e48a77) (w 0x18921c4c3891c65 0x13cc49a462587aa 0x282e77587c4920b 0x1dea50bc5db14a5)))) (q (q (q (w 0x11842a0477b9c9e 0x2cde08e815888c3 0x3aba5dac4fd1751 0x393c29d4bf98c3e) (w 0x18ca29dc6390b76 0x1f1263ac5b909ea 0x32ce2e185c5193a 0x30c66dc2a51939)) (q (w 0x34e620d868a9a67 0x170c2e28c9d10d5 0x36560db8d949bfb 0x8f412285890445) (w 0xdb435888cf04ea 0x4ec1d083a30cc6 0x17437686bb0212 0x4e456780d501c2))) (q (q (w 0x60415c8629036e 0x71c66d41398a0a 0x6dc0378c0e8277 0x8f61b18dc88447) (w 0xf5447984871205 0x28c2481c46914f2 0xf341074a31836e 0x16640f98007196e)) (q (w 0xd2418e8d98841f 0x186c63a820f1c92 0x155c61e85d50ba6 0x2fe431d420f8b32) (w 0x285a567c3490c6e 0xc5c1af4a179dfe 0x32de234822297f3 0x3b6a713c5af1c19)))))) (q (q (q (q (q (w 0x6a41344e338462 0x25c446b426980de 0x237a4b8c5a516da 0xf3c1ea8211154e) (w 0xae40db8a311512 0x17c41e2868a9ca3 0x3996382876107ee 0x393c13582d9150d)) (q (w 0x3a06497839a9cf3 0x117422085cb1595 0xfc46968aa69597 0x1d842478b8d079e) (w 0x1e1c3c486bd0e42 0xae42ca8d810f1a 0x3606157832687e3 0x132c3b08e271259))) (q (q (w 0x16542478a790e46 0x389e429884b08d2 0x21143ad899f1c09 0x246c2e1838f171a) (w 0x212c71384fd137e 0x21742ca862910a6 0x389e0c08ab708d2 0x1ed267accf51e2d)) (q (w 0x21443148cf5189a 0x2a9c40383e899eb 0x350410885b91236 0x6a47618a89125a) (w 0x30f43da85d30baa 0x16642ab87d70962 0x214467a820f15b2 0x1fe4314848b1c4e)))) (q (q (q (w 0x186c41481810572 0x3922107c60b10ba 0x31343fc80e919ca 0x21741078e2710a2) (w 0x1f5a107c60b1052 0x255c4228a491602 0x1e5c3b2836b038e 0x170c77487f30d5e)) (q (w 0x122c11187b5193a 0x60431e82b90ff2 0x14cc78084690a0a 0x27fc44f48078b2a) (w 0x206a580c0191ba6 0x374c4eb849107ae 0x1d6c1b586bd1202 0x170c3f986af0ece))) (q (q (w 0x21544038139193a 0x14140c082b91092 0x201e2ca85331e02 0x359a40dc4f3159d) (w 0x4146db83f90e0e 0x215403789990212 0x212c42985951092 0x11642038b8c93af)) (q (w 0x3a40e784f30aa2 0x1ed465389d70f2e 0x97c27e8509189a 0x2adc43188531096) (w 0x83c565880710a2 0x182c41485950572 0x171c6f2420f8302 0x1e5e107866c880f))))) (q (q (q (q (w 0x6e4403c95b0745 0x256e68b85dc9097 0x28c4111848d14a1 0x275e23482b9036e) (w 0x120a672c3cd0ac5 0xc8c065c0cb098e 0x228a191c2d913c2 0x148c6b7448380e6)) (q (w 0x27861698b28898f 0x35f2061c11d0185 0xe946564b298b26 0x32b62c68dc6874b) (w 0x3aa088c74b0221 0x289439240eb8e96 0x33d61788e168e4b 0x199a262c5950989))) (q (q (w 0x2c0514d179c46 0x28e0e48cea8017 0xf6a2d9c5a30b65 0x166c61d43db821e) (w 0x101e2d284069877 0x3aca4f3c5f713cd 0xf5c3594ceb88ba 0x359e2908e408d67)) (q (w 0x22d2264c5f70991 0x2db427243b7876e 0x22d61ad897689cb 0x2a6b7c34f1c59) (w 0xee4359400b8816 0x13261c884c88773 0xeda29dc3490a75 0x1bc5ec43b796da)))) (q (q (q (w 0x38246a046b38352 0xd8c17b4b6d9236 0x13f4346891b120e 0x35a60378d689afb) (w 0x6fc1068ee70549 0x2a0464e88b515b6 0x13642a142a58b32 0x393c06083049503)) (q (w 0x28ac174820b01fa 0x2c6a6dbc2d3142a 0xc944e48a510202 0x2c641c78c989bcb) (w 0x206c6db4b1985a6 0x26640808b1b1392 0x1f3c728806f11aa 0x82c73c4e09904e))) (q (q (w 0x26b458d89c9142a 0x209c4218e0913c2 0x6041788b1911be 0x5424d6cab7041e) (w 0x29de07b81d314ee 0x13642a18cf30e69 0x29dc3f88cf38362 0x280c02d806d0f56)) (q (w 0xf5410c88d508d2 0x6046b087cf0b1e 0x21d46b087cf189a 0xc7a53bc8df1086) (w 0x27245824d6189fa 0x14bc29383911a7a 0x6046b08d949c13 0xf545184e178fea)))))))))) (q (q (q (q (q (q (w 0x148418f4e278302 0x1ff471388691c5b 0x39066b08a789c4f 0x1edc6268869184a) (w 0x186c43587fd1c4e 0x35a46be8f089c4f 0x35f6713806f0216 0xe8c37689571501)) (q (w 0xc941ad87e70362 0x232c62582b908d2 0x6043e28c4d0c26 0x1ec4704831e9503) (w 0xae4234873c9c13 0x2722724c7d30362 0xc947248e518722 0x1f4c7284e4986b6))) (q (q (w 0x312c1ad8e4909b2 0x14cc4a58e090c26 0x3826540858f0302 0x39263d88e2d0f85) (w 0x39462e187491c09 0xe444798a530e46 0x312c18f89c909fa 0x392462686131022)) (q (w 0x2a041ea858f1c12 0x2a0653b8e271afa 0x20dc0d4896f0fa9 0x186c0c08e17148e) (w 0x1f5426c8e409afb 0x184c41b8c4b06b6 0xf546be87b3189a 0x2a0441c882b0fea)))) (q (q (q (w 0x83c55b89ad14ee 0x39cc72788f8935b 0x27ae40889eb1122 0x1f946db81a91bc9) (w 0x4dc40882b913d6 0x29de2ad863a93d7 0x2a061ad84f3142a 0x2b1a625c5c50c91)) (q (w 0x141465b4ac78b5e 0x27aa6f2c8691afb 0x27ae0c08de51afa 0x3bd46db832504d1) (w 0x2a2a6bec137102a 0xfe410887090d7a 0x4140848f0f060e 0x97c4cc85090202))) (q (q (w 0x33ac4b88d7d07aa 0x160c55b8a810572 0x60403782d30c26 0x111c2bd4d7d93d6) (w 0x386428f85d70aa2 0x206c0e2863b0b72 0x1ff41ad8d5d09e6 0x260c2be47fd8aae)) (q (w 0x1a4c108855f0ec2 0x1acc0a28a8903ee 0x155c3fe87d90352 0xae42ca806f0b32) (w 0xfe46f386fe8d67 0x142408281091e1e 0xf5412f89990b8a 0x165467586b310d6))))) (q (q (q (q (w 0x1bc4f58d7d10da 0x242c6b446b38302 0x604359836b0216 0xc1c6a18d3a8d67) (w 0xb4c08e877b1a2e 0x52418247fd9022 0x324c2bf836313a2 0x170c58b8abf0d5e)) (q (w 0xb4c31e8505193a 0x1ff456c85570b32 0x2b6425a85950572 0x1f120a4c1810916) (w 0x242e3e187fd9db2 0x2a1c0d88b4f0e81 0x18f476c87e7127e 0x2a1c6448b0a9307))) (q (q (w 0x353415c89831022 0x1acc16981491216 0x83469941498302 0xe5424581bf15b6) (w 0x21a4282825f10d6 0x2502485c1810c7a 0x1f640d884d91bfa 0x21a4485c5051216)) (q (w 0x1acc0c081490f6e 0x4041088aba8293 0x27247278b1b0606 0x260e5408db706b2) (w 0x184c3d88ab71416 0x14cc35982d3189a 0x31343db49998292 0x52635981491332)))) (q (q (q (w 0x165415c8cb31541 0xdac3e1850508d2 0x27460338d9a9333 0x330435749eb88ca) (w 0x2be40a846af8a0a 0x1abc0df87630236 0x22d410685950572 0x16640c080f715b6)) (q (w 0x1af45084a818aae 0x25942e1878d0afa 0x3c3c2b083f103ee 0x2b2c2ab85990786) (w 0x43408782b90b2a 0x12221f8c36b1256 0x1bbc4a8839b02ea 0x191c58e878d0f0a))) (q (q (w 0x138426989d09423 0x15ec1e787191d06 0x4341f88a110b86 0x16641b5892b021e) (w 0xae42ca8acb0aae 0x382c01c8f0e87e3 0x1d6c36c86bd1202 0x38dc78740398ece)) (q (w 0x1ad448389011c16 0xe470683f3048a 0x15742b085af03ee 0xe615c85950786) (w 0x1d842f48d390bdd 0xccc0ba84890e3a 0x1b921f9c39b0742 0xbea1f9c3f31356)))))) (q (q (q (q (w 0x1bbc36c83a113f6 0x1e8402d8a6489a7 0x134c38484c507f2 0x111c22882930536) (w 0x84402b83e9046a 0x170c2bd857d079e 0xfc4284803907e6 0x2b2c35788cd0fca)) (q (w 0x155c54085950572 0x1d2c24586290b32 0x266431e836b05e2 0x8d60c086b30292) (w 0x54410680730e7d 0xfc607b8adb116a 0x1f9c49f81b11319 0x4043d181c707e2))) (q (q (w 0x189428286691dc2 0x60415c863d06d6 0xfcc272848887e3 0x267c78789510eb6) (w 0x15c4284810d0e8a 0xf6c55285c51576 0x232c1edc21907aa 0x1654565897107e2)) (q (w 0x18a44cc82350572 0x5241b586b30e96 0x2b2c1ed42358302 0x1f1c3e285950572) (w 0x2adc626836b0e96 0x18a40a482350a66 0x184a0a4c6b30302 0x3b6441b8c4d1306)))) (q (q (q (w 0x20ac1698ab71072 0x1e5211ac1490fea 0x1ecc09dcee10276 0x14143348d950202) (w 0x18f41ca848b106e 0x8d41b582f10292 0x11c471443db8302 0x357431d85510b72)) (q (w 0x23f21f9c35b09e6 0xf3c3468aa7120e 0x1f540d48cbd122e 0x13f43ca81cf07e6) (w 0xdac085892b146a 0x52411a818107b6 0x5241ed85331de2 0xf6c76c883887b7))) (q (q (w 0x42c4ca44d38292 0x20e40c0823506d6 0x1eca11ac14907b6 0x134c41b8235189a) (w 0x52610789ad0292 0x52211ac5831d95 0x1ac0a241499a12 0x161c3e243db8366)) (w 0x13867238cda89a7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(4,119860593524869),(5,8191286701821307068551),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,6235476935654773530676),(22,792726454291046533),(24,76471679358095995268432018),(26,1148518521636143257),(28,2587194075903345389230837563911765368165031977),(29,534980711300385830223629119782615781621764),(40,126457663250575),(41,972869339471618183),(46,1416266117774925908274344416602885155409018901),(64,756685561167683716),(66,386605299501656585157741767432309592686596),(75,1216014784571498502),(80,837764099563708551),(81,869298093518241945),(82,113260906021007),(95,1932058535269662739),(97,84122774044726),(101,14363025563),(116,810733705034899477),(117,15717068780757343856017412),(118,1004420927289540672),(136,1992356458997280194564),(137,25994340335139282386731012),(154,9408961000907847622825),(156,42039411495190236232469323698804039701),(157,1557201814543410985984074090350923907183442200767993724968),(158,15975024496765919461384),(164,1139547600761561108),(180,9224371956933029240979),(185,96716463925149483609071637),(192,139094060081216),(193,3579082699059235029000),(200,1135034664614199460),(203,4685896380920317272089),(242,9335065917328345809041),(244,2576128490155799620174094440783916),(245,7464798320405253631381003559247889),(246,4685941425712683999270),(254,1315075283132653572),(255,1315079681447600132),(263,9335173996571569872981),(272,262460819745340580137078677510),(273,29319919473864321951539220),(279,1044959371585683588),(282,1049431629024125013),(283,1035923583082487942),(284,1035927981531652230),(286,1396220894757969961),(299,307041168527758110209454997532),(303,69825901346903),(306,572013781686083625),(308,19647258394221893283684372),(309,102266259734690),(320,99517749108884),(327,911213333409656503150812930056),(338,345768926677932161135300684160440670036094),(339,8781474434586324025489),(356,869296994543485073),(358,864788446912544809),(367,96716463884617087231197205),(370,1139538261221646472),(382,127558516768900),(394,1878035133500973082),(396,8043649714781443809426),(398,1139548159376588957),(399,1148557008100040866),(401,75566202618110426616389815),(403,14905446628856040955950),(412,11363433064927097757716),(416,106113745002641),(420,1139514621251829917),(424,869298643609600157),(432,623979815102177205570130706585),(441,869299743725289634),(443,1148524020670759074),(448,631419546256495266526410383522),(451,1148522920622260386),(452,140200551743650),(457,10921215642752396894216),(466,869299743725363377),(474,80273342496835),(475,1010270297069634516180458315824),(476,262470492369517728868474404903),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(484,1459212463857246212),(486,13691822212),(493,1261043631469527057),(494,12027736550504854511622),(499,126458200178887),(500,117661570228358),(501,126457663250566),(502,5071174386037333283627667668836502),(504,344403975172576473114575079948916735008809),(505,5132006769843612505041670100885544),(511,15053020595190753755202),(513,923326993851793540),(515,33551491928950896100589612),(516,932334193106534532),(518,4685936901221664497689),(519,986377388634980484),(520,4685936901222134415408),(521,119860593524899),(524,12101532537847171039300),(538,1067447680156934276),(540,869295345544487036),(541,1657381843852976176),(542,108211847831768195266109472),(544,227057674674255),(546,1724939137671037008),(560,12986944728737727643665),(572,15034097808),(573,99517144965267),(576,1148541612990840974),(577,74959046177398833338679416),(590,69521167678161807717236870),(591,14966907031),(607,1891563526716874778),(609,1139538811447320724),(610,180324470693905),(611,1148538315932745878),(612,631424381553846272381607452792),(617,126454038601752),(624,345768261698833564651084169286617785401360),(626,7464233774709171003056370552799260),(645,423386197419958279),(647,311992929939422362203222278210),(664,1017933926738911410),(669,76473782453554685089693853),(671,106389051217826614903808017),(674,9408979010355534790804),(676,126455917625429),(684,8264843959344669401113),(695,1896075923242672166),(697,131407277514886),(723,14647012062339038109705),(724,2150098843603716468584700197396484),(725,10330424396850718212115),(726,17614096554156082120614521895129235460),(729,37782953658532082238308398),(731,1639378441399271468),(736,138554371571884),(743,1720444883556900943),(744,13503584176538181550126),(749,131407076245678),(750,139654017433774),(752,12987007780782785044512),(757,131407076245671),(780,16711876777),(785,140202632241263),(786,38387195238940657437827113),(787,1144052860663316666),(800,207994783005536658841307095046),(804,38387453524891684802379814),(806,732894054785826105828969881608),(811,1751936540138848260),(812,138550545711189),(813,1769950938648330244),(814,1787965337157812228),(815,106115489980583),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,824258248483979412),(820,4685909891719199383574),(821,1544791853705510950),(822,136351522422869),(823,3547445),(824,1860056469454905382),(826,3318029),(828,1842015131635146758),(830,3481873),(831,3514641),(832,3547409),(833,1769972931565568044),(834,732948758678933967724783665156),(835,12987079838376621506589),(836,869296994543542434),(837,37480722203628425615786028),(840,3449113),(842,3514649),(843,3547417),(846,3318043),(847,3416349),(848,3547421),(852,3219749),(853,3252517),(855,616563959716143544150228713520),(859,2892073),(860,3481897),(862,3547433),(863,14352044320389790793794),(864,14499618272979467206722),(865,1783483730447679532),(866,14794766178158820032578),(867,1819512527466643500),(868,1842030525603495980),(869,3416373),(870,103366375415981),(871,2548009),(873,3449143),(876,3547447),(877,14942340130748496445506),(879,140204712902849),(881,106397573658627413568126984),(887,3547457),(888,3252549),(890,3252551),(891,3318085),(893,3318109),(897,1720444884026400827),(898,3481929),(899,2941257),(901,1878052727834763290),(902,19647332235236435579551764),(903,14610298737421724516418),(904,80273342496875),(905,756685010740740136),(906,80273342496852),(907,864771401797632064),(909,1535784652907249672),(911,3579091739247999451158),(912,3449175),(914,9408654724793481052317),(916,1134987379439861884),(917,1143994578694602878),(918,1139514621720789020),(919,963850593599782998),(921,819735405523927094),(926,29319845686888028388589600),(927,1035908187637710950),(929,12101532530699741241369),(931,3449191),(932,3481959),(933,548888),(936,4685909893919564873760),(939,684627416702812184),(940,1652879341253935148),(944,3481969),(945,1008886589873487968),(948,810728206269186100),(951,3449209),(952,118209782243481),(956,657604719426961424),(957,1040432130780577942),(958,3121473),(959,7121289989798019465361),(960,4685959440663499751504),(961,4422080338314117699579800034803847),(969,1117012568181407864),(971,9334863241596990316629),(973,572013784035156030),(978,1441187619047702569),(983,7464798320405253933122178592931872),(989,1035946675980648595),(990,9150409303414520447096),(996,15089828501747556081668),(1000,210021687222375),(1007,238048428613654),(1013,1639378441399312428),(1017,1657385142991986736),(1019,7969754636150751002757),(1021,136903627448473),(1022,8486186890875252695064),(1023,127558516768917),(1025,210560637919254),(1027,29319919473864323226796064),(1028,9335065929974206136480),(1030,77077802650529023699435670),(1033,1585320401322582033),(1035,33249297426066786541158425),(1037,1139534412461129885),(1038,7121289985950399873177),(1040,3837359667077674434568),(1042,106115422920873),(1048,4464580475937247166496),(1054,1010265461440143036158426234912),(1061,29319919473864323226796049),(1067,1657385142991847469),(1072,1491011),(1073,1035926878865449012),(1079,227057674805342),(1083,1148536115432800416),(1089,311994441502547770308997775426),(1094,9334921796641772290208),(1096,100617462063261),(1097,1148518522240155798),(1098,1585320401322909721),(1100,7047444454062500708488),(1101,100617462005910),(1102,103366241173637),(1103,1477237858892283912),(1105,1116972980930379896),(1107,3579051193653321211912),(1109,9335043396581027332258),(1121,1477237858758156356),(1127,14905541226988472623148),(1132,13208440771110232440870),(1137,74961924036119613473325176),(1139,7969700589106596290695),(1141,13208620918393929523270),(1145,188023401332823),(1146,1697913688528707625),(1147,2892057),(1148,104465887043734),(1149,6678505071188846551193),(1151,9408812373322977894598),(1152,3383639),(1153,31435871776160389450604565),(1154,1148557008301424797),(1155,3383607),(1156,18740379517029239962648584),(1157,2821383226073652810819927247740586659185958966),(1158,2287643980713353723924),(1159,25691961310803128658108438),(1160,3416445),(1161,1396185707164590121),(1162,421971238626495623837783320726126714732548),(1164,210015244574782),(1165,140204712902846),(1166,140203706269907),(1167,1265559328744988697),(1168,3468379716618840883220),(1169,140204713017564),(1170,3383679),(1171,6936791011218812985484),(1172,84122774044756),(1173,572008835561537558),(1174,8707854093673433104436),(1175,3023169),(1176,106115691282594),(1177,972883632652992648),(1178,140204712886460),(1179,127555966771369),(1180,2629929),(1181,11806208974137992675345),(1182,1148557007965921461),(1184,4685968444013859799072),(1185,4685936918816468107296),(1186,13577348634285194215472),(1187,140204511576257),(1188,140204511518913),(1189,631425891603865744495417417769),(1190,140200014823574),(1191,140200014921878),(1192,3416405),(1193,3579091739247999762464),(1194,8560329705973257527465),(1195,3514721),(1196,1445708812874547232),(1197,628945781576720897590479405216),(1198,1860056471401144375),(1199,9150287688079015387221),(1200,1121520016703504534),(1201,140204713017532),(1202,1720444882952658999),(1203,12986944727638283395101),(1204,8191061518541202309262),(1205,31434358953969869062979620),(1206,1139548157295566941),(1207,1139548159779184797),(1209,139104060145843),(1210,262470492037476332793191841836),(1211,103366241001619),(1212,1139548159443738805),(1213,140200685994137),(1214,4685936901222134317088),(1215,59848580340445931772117127),(1216,1139548159443640477),(1218,1441256888481480736),(1219,13691822217),(1220,689132662241525788),(1221,103366375415956),(1223,13577272056596035665965),(1224,105015844151461),(1225,1139511323186667668),(1227,9297843613625530097688),(1229,4464580475937112850464),(1230,1013428677844189334),(1231,3383655),(1232,8191327264456335212694),(1233,1139534415481462938),(1234,1148541614534819993),(1235,7969862734086948462728),(1236,84122774044758),(1239,1139516820409262233),(1240,1396185707835744294),(1241,1139534412930850964),(1242,11806353092076256960529),(1243,3449161),(1244,140204712927415),(1245,31435650392705809076453384),(1246,31435650401713008331194376),(1247,140204713033950),(1248,572008833883758630),(1249,83572547723273),(1250,1135034664614461636),(1251,9298226493818341236872),(1252,1139514621721690274),(1253,3449129),(1254,13614165527149926465544),(1255,13614165527149926465572),(1257,14905446626656816316453),(1258,100617461989524),(1259,29319661151890546828189716),(1260,139102919516317),(1261,1139538264241840292),(1262,103366241173677),(1263,628940642424331266672850813070),(1264,100617461899397),(1265,1724931989905834064),(1266,3514711),(1267,14094442976435948740702),(1268,77078245444448234050519202),(1269,2150158271677774269919746559385606),(1270,1139534965237235890),(1271,136904701436071),(1272,193520556818464),(1273,29319919527907518889558048),(1274,193520556802080),(1275,4685909894469454970912),(1276,138553498271829),(1278,3514697),(1279,2695465),(1280,31435023104310517017395208),(1281,3578983638010448625672),(1282,1589788262325714952),(1283,106114684567709),(1284,1585320401456857105),(1285,1121522757898338328),(1286,549700692219197857197966205078),(1287,10330613552982870114321),(1289,1531305793096949828),(1290,103366375415972),(1291,1148557008636985518),(1292,1477234008789426184),(1293,1477234008789426201),(1294,8117414171977224265868),(1295,100617462030484),(1296,1585389670891126816),(1297,869298644079460514),(1298,851279847053607069),(1299,3023201),(1300,32644834489262066062721056),(1301,103366375415941),(1302,1481701871268839432),(1303,71333560125763489279221905),(1304,3578983638010448519188),(1305,76473782453559083740340386),(1306,292768062317445137),(1307,1265564827779727392),(1308,29319845686869884097691656),(1309,1139538264241578148),(1310,864776896871931929),(1311,14647012062339038109700),(1312,391851654179504150),(1313,257506036793998641153001570312),(1314,69519912916717590018785308),(1315,3210048751038095368212),(1316,106390158035979087915786269),(1317,15237834863131768119390),(1318,10330424401798990340103),(1319,2629913),(1320,19647258394216945212899348),(1321,140204713033918),(1322,117659824472149),(1323,6715317457704702353462),(1324,1261025489527668741),(1325,1261030437799796758),(1326,1130533811484336284),(1327,1148555359906676919),(1328,10330415389651463372805),(1329,12080619572),(1331,16912449589),(1332,136904768675993),(1333,67707446749699107198189704),(1334,972865490711134341),(1335,12885426229),(1336,17046683701),(1337,14362001461),(1338,812137028449373353370882539590),(1339,1139538813594861733),(1340,463924094242095191),(1341,720660062951104521),(1342,99517748904069),(1343,1148557008100139191),(1344,2821383227237579168336291891874638072377753641),(1345,127558517104804),(1346,11806479192864883712025),(1347,104465887019161),(1348,1771072099553707761684),(1349,10920940892388331929625),(1350,1333091880732508185),(1351,7121298995897762578577),(1352,6715317487940734992405),(1353,69520355926840925008314536),(1354,1076464776828543126),(1355,9408978994412616171680),(1356,9408708775684919787665),(1357,16711950551),(1358,139100369068205),(1359,210015244574814),(1361,3137895),(1364,66497856833787026402869393),(1365,138553900974165),(1366,8818412966426128416912),(1367,1013430327178879174),(1368,972895730301067411),(1369,9150553435095270719608),(1370,109413689344135),(1371,2040039),(1372,140204712927422),(1373,572013783363665942),(1374,74960337616136971368841336),(1375,139654017376430),(1376,1182081067942341869590793875923554139732353032),(1377,1071984270166646959),(1378,869299193432563872),(1379,8744252144078855471142),(1380,69521019978091384634785926),(1381,572014333119815728),(1382,1612380483202383975),(1383,1139531663682060445),(1384,7121267467951591915677),(1385,1013428677844271264),(1386,1720444883154198590),(1387,8302021240249377882269),(1388,16711999704),(1389,1139510222534189209),(1390,106115020112017),(1391,106115489874065),(1392,138001327235220),(1393,127005875388591),(1394,4464580488032411901977),(1395,15053020599039849799746),(1396,9224227824150620029085),(1397,1148524020133937318),(1398,103366240837765),(1399,16912449657),(1400,2064505),(1401,124257968619629),(1402,10847144912193042309126),(1403,126452360929364),(1405,9334921795541790883988),(1406,855771900198109279),(1407,124807187701924),(1408,31435650284601823887269893),(1409,124806717800596),(1410,140204712763580),(1411,1017921279804940452),(1412,12101532530699741241361),(1414,824256598411124871),(1415,1040432131183132807),(1416,3800421126440300625942),(1417,8191210148874247389329),(1418,9298023808193663434908),(1419,131403921899695),(1420,9408979014753715658920),(1421,100617462079638),(1422,38387453479834795660148768),(1423,4685936913315822444552),(1424,9408852906269715611798),(1425,10920940901734180765704),(1426,13577375654783514107952),(1427,1148555356684542047),(1428,1657391190507003945),(1429,999899734335553686),(1430,106115154436249),(1431,9408663735841026490518),(1432,66497856797758229383905413),(1433,864788446912512165),(1434,684626311486185496),(1435,972878135564640392),(1436,9408978992213727289506),(1437,1134986279256465449),(1438,79170474745897),(1439,6494006103054195196039),(1440,1013416030843011234),(1441,85772108734599),(1442,104465887043719),(1443,1139516821281816738),(1444,1139540462862303411),(1445,864770297587703849),(1446,1697892797807722528),(1448,140200014921881),(1449,140200014946457),(1450,138004548583588),(1451,1139540462862368932),(1452,1148539962448511138),(1453,1130522268155822230),(1454,10330320812410021150725),(1455,61151627840759840220136887035445510176),(1456,31435871731111196889497625),(1457,76471679389621193062719633),(1458,8782540868951955669640180626825224),(1459,119860593524820),(1460,1069618581174700982469275287584),(1461,1441187618913329184),(1462,77078356178960822256238754),(1463,10330307299411780313096),(1464,3023129),(1465,118209647976595),(1466,9150454357554480742416),(1467,1396149973036507155),(1468,118210453495986),(1469,118210453495989),(1470,88514981232656),(1471,12544200348018799616005),(1472,76471679389618445088997536),(1473,77078356169944824760729720),(1474,846776247694557221),(1475,10921089541962830520356),(1476,42041906434595767819830522822932168736),(1477,140204712845505),(1478,13577299091389214629929),(1479,2109610787560103620623638798213128),(1480,1117015317564457080),(1481,74961370777936233655091320),(1482,14942159953224739758086),(1483,10367565624764386639920),(1484,981897982156210240),(1485,1144034165945630846),(1486,1585320400853245984),(1487,202317321011280),(1488,4685896368825487982624),(1489,972895730905170070),(1490,1117010915222388856),(1491,8560329705974331129990),(1492,140204712902839),(1493,1139542110049312935),(1494,1139548159779242141),(1495,10330559509787811454981),(1496,138550679609398),(1497,869298644079050780),(1498,140204712583263),(1499,18858582120),(1500,140204712845487),(1501,1135029716073300092),(1502,76773910835514902993420304),(1503,4685909891719199383577),(1504,475422778704764485921533329460),(1505,119687567288490562035482690),(1506,1139516820879220900),(1507,168797668150216573936684183442075429158916),(1508,6653437518339196800118881595228166),(1509,9335043396581295685780),(1510,9408979015304142626978),(1511,1441255788969967648),(1512,12101532530699875459097),(1513,14094897809208430420000),(1514,108312969494662),(1515,1261030437799796756),(1516,257506036793989633953746812936),(1517,1697914238821498888),(1518,968378385771675814),(1519,1720444883154100286),(1520,14905446628855839596585),(1521,981902380337037398),(1522,257511175503540295367743766536),(1523,9150287690829337731133),(1524,1724914395572043808),(1525,7121294493398921978018),(1526,1445673074249859080),(1527,9335169515514481582200),(1528,227056064061462),(1529,31435023095294520595759112),(1530,8781690634858913194150),(1531,89464348038150891455676424),(1532,7084410015749225414812),(1533,999917878961684551),(1534,122408425186410819356295234),(1535,119688342092277903713206338),(1536,122609975935060),(1537,140202162446517),(1538,8782540869556418579447495214178312),(1539,9334921796642577686697),(1540,12617949347),(1541,138000857333908),(1542,1265564827913945120),(1543,29319919473846178935898120),(1544,9297978721614351212598),(1545,8523368657784918950023),(1546,106115019472912),(1547,99516741582876),(1548,846779546430898324),(1549,626461136084909589234153734276),(1550,70126220951332925597876358),(1551,2109625634075198725154377962881032),(1552,1148555359369806030),(1553,1148557008637247694),(1554,626473224457558381117762609206),(1555,69823657410009289765077124),(1556,11474343210751126437896),(1557,139654017458350),(1558,1148555359906619582),(1559,1148555359906619455),(1560,999917878962176071),(1561,116011228913814),(1562,7674638256168252850309),(1563,1013430876934627488),(1564,1148538315999994054),(1565,9335092938925975871650),(1566,1121527164670107874),(1567,119861130453143),(1568,16711868569),(1569,193520556818524),(1570,3088737),(1571,1585320401456799761),(1572,292766962805800977),(1573,4685941425714630213670),(1574,16711950489),(1575,35892807135917601857824742879635046532),(1576,626464157919708154860464767120),(1577,1265571975410614320),(1578,126457663250569),(1579,69521536635570077949935753),(1580,8191327264458147291289),(1581,1697910392141512736),(1582,139104999669933),(1583,7969808679346279424133),(1584,227056064118871),(1585,7969961814377993674887),(1586,13577290084191100600337),(1587,8486475169637499846790),(1588,123314344747336099095494722),(1589,118757524643975),(1590,24025817167),(1591,1720444883556876350),(1592,1661881594988331040),(1593,33249297399069380650074144),(1594,139104999809181),(1595,7969961801733610020999),(1596,126455112474729),(1597,972865490711117959),(1598,972895727750684820),(1599,9334921799940239065116),(1600,13614192579538177277990),(1601,103366241132692),(1602,1914090321752105008),(1603,6198813158030546354216),(1605,215421214167868895066453123092),(1606,5903665252851260727429),(1607,136905037242564),(1608,6457112614906776092808),(1610,1724939137402593318),(1611,237503035269214),(1612,8486358058452854882472),(1613,131407076245681),(1614,16712057063),(1615,1148539963723497629),(1616,99517748977797),(1617,106115020243117),(1618,7121298999747663904913),(1619,4685936913315822510097),(1620,1477237856945774609),(1621,227054990180374),(1622,89464975227449398050234376),(1623,3837386685927330594824),(1624,8191210153272293900423),(1626,138551350698048),(1627,3579091724401505411092),(1628,10330415389651731947542),(1629,10330613566177009647636),(1631,15385021453371428806681),(1633,1040432131183288470),(1634,463918594536169494),(1635,1148539962515521686),(1636,815235655193903188),(1637,11806353092076257116189),(1638,3080313),(1639,103366241099924),(1640,7010605009111415439502),(1641,972883632652992660),(1642,1148557007965921437),(1643,140203706294462),(1644,1697904892972556313),(1646,13577290084189959888913),(1647,45036065741763300741554198),(1648,1139548159443837116),(1649,1661864000654540832),(1650,1062973770564927620),(1651,9371990951566763212966),(1652,8302034751047723122833),(1653,572014333119815688),(1654,972895731106570390),(1655,139102986543292),(1656,761192459732680849),(1657,2109625643747453944900888922734621),(1658,1148557006153900192),(1659,1720444883556638775),(1660,999917878962176135),(1661,8191327264457945718919),(1662,999917878962151559),(1663,707149264137011284),(1664,1040453574143393927),(1665,1044959372055445636),(1666,1914087021606387720),(1667,1139534415682797725),(1668,2039977),(1669,1261025489527685137),(1670,8191322758109539254407),(1671,139102986592444),(1672,20871848040),(1673,11806208975238779346969),(1674,127006747828393),(1675,100617461874836),(1676,11806488200064943972400),(1677,1657385142991724561),(1678,55012803184930330922893340),(1679,138554371571901),(1680,999919528296767623),(1681,136904701575337),(1682,1720444884026400823),(1683,2695489),(1684,38387453493361538668937248),(1685,170434436251703),(1686,10921224649951651635208),(1687,999919528296767638),(1688,1121515609998917656),(1690,1657454961980211248),(1691,792336940066679315466660741152),(1694,981897982155882520),(1695,1860034479021023257),(1696,9335178522162974015650),(1698,1017926228882333860),(1699,16040902799),(1700,1540300898059345942),(1701,8560104494653659848837),(1702,1139511323186667673),(1703,4464580457792821968916),(1704,572017632728588375),(1705,10330613552982870097937),(1706,1400679964231917606),(1707,116010624778388),(1708,1139538264241643693),(1709,6004316231097827095129925926305796),(1710,139102919237789),(1711,139101979844796),(1712,1148557005348421727),(1713,7121267469051774681250),(1714,1396149423549374502),(1715,77078356066343339754201238),(1717,1148557008368713906),(1718,188023401275414),(1719,1139516820744904864),(1720,67103426624814251550908551),(1721,7969961813278951940243),(1722,1148555359436914863),(1723,9408852905719624155286),(1724,4058752127205888016406),(1725,7464233776522854857858349510787138),(1727,999917878961578119),(1728,14905446628856040955953),(1729,8302034716959037333646),(1730,2576128491667288936085707345477676),(1731,1013429776952729733),(1732,1585320401457225760),(1733,29319919406308679548796960),(1734,12876304794493026664514),(1735,1071983720075174054),(1736,6494015113553259995281),(1737,1134986279256858705),(1739,1013431426018943123),(1740,1008926177124515936),(1741,262470492037476332790507159556),(1742,9408978983965645013016),(1743,5608377720134768689176),(1744,10201538584),(1745,1860047126223708198),(1746,139104060407987),(1747,85765463941141),(1748,8302025743298779947161),(1749,8744747577974843482260),(1750,116010960257179),(1751,67103352950413652806238343),(1752,549710667369995814319500083332),(1753,864795044384989340),(1754,119687567288493311217205314),(1756,1148524020133937302),(1757,8560329705973257527431),(1758,1071983720075411495),(1759,544992733677674534),(1760,8486358058453056209064),(1761,869295345343234198),(1762,972865490711109768),(1763,89464348038150891925479432),(1764,1396172513494884393),(1765,628943666177924516973473243303),(1766,12101532543345400348740),(1767,89464347790445215167488017),(1768,1540282755446136851),(1769,10920940892388331790341),(1770,7305658334849832984711),(1771,257520847020840731086673985561),(1772,1540287703248461831),(1773,11806353092076257017881),(1774,10920940892388331913241),(1775,4665489063924366846413394807013524),(1776,1697914241036107814),(1777,126457663250599),(1779,1860047126223708247),(1780,9335065917328211706009),(1781,11363487112520941248532),(1782,4685936913316292403225),(1783,1585336894333091927),(1784,1720444882952634415),(1785,1720444882952609847),(1786,1139534963693428900),(1787,7305658333200229924999),(1788,12953510051),(1789,12752183459),(1790,1121496371297116214),(1791,10921089541962830520358),(1792,1540278906014588947),(1793,1148555358832697527),(1794,108202919607636518030991401),(1795,61151627840759837121052348107725340704),(1797,1396163717401862163),(1798,13577290084189959888937),(1799,8486367034860347514944),(1800,869295345544437908),(1801,981897982156111924),(1802,14905446628856175190060),(1805,1035947774888738918),(1806,9408708777335999340706),(1807,9408708771837098868896),(1808,9408978994411341062297),(1809,12148039828),(1810,1585320401457127441),(1812,981897982156013608),(1813,869294245764472994),(1814,1148557008301367458),(1815,8301904128514037399709),(1816,1661864000788758560),(1817,1040432131183337622),(1818,5756032705080064180249),(1819,188022327271431),(1820,1139510222869733524),(1821,9334903780586948034588),(1822,68009789024702986265403524),(1823,9408875427564709216406),(1825,140202632265839),(1826,9408839371278020509846),(1827,88520953921552),(1829,103366375415977),(1830,6494042131851214160008),(1831,105015642783906),(1832,128457186346152573771636777),(1833,8191151602079091572878),(1834,981897982155915292),(1835,9335178522162302927010),(1836,6678405983748827086872),(1837,815244451555385360),(1838,1441187619047596064),(1839,9371648620262064889941),(1840,628950011267387356729242230805),(1841,13577272069241694453807),(1842,578500628909123507763237431365358043136044),(1843,619027450555899340452879679642),(1844,9335065917328345866402),(1845,761196308224704647),(1846,1139534413736255650),(1847,257522660298858163390787141640),(1848,9334876759546322518178),(1849,1008906931979452512),(1850,15089819494548301324294),(1851,56825896815999337094086789),(1853,54710129003671902177230902),(1854,10330613566177009631240),(1855,13577375654783513796655),(1856,1661864000788856880),(1858,108205613165573941303795816),(1860,1116993323036344440),(1862,9150287705672744869909),(1863,1589831148581290032),(1864,33249297399069378502459409),(1865,9371648634557662142485),(1866,6752210975541687255068),(1867,8264843990133075779605),(1868,5172628522505696250155073262354552),(1869,235304012013662),(1870,233104988758078),(1872,9408965499558397722799),(1873,1116976830361927800),(1874,9150598493086273863800),(1875,154488296628246),(1876,74959636504734939191738488),(1877,1148554259388268664),(1878,626473226892528611492075642965),(1880,824258248550875200),(1882,1148557008704356559),(1883,1040455770079264917),(1884,74959636554276183219036231),(1885,1008928926910218396),(1887,3579091711206292094993),(1888,77078356052789654884638742),(1890,9335178507319365615776),(1891,1261021641035644935),(1892,77078245408419437501218966),(1893,761166618121920597),(1894,7342628397935618048132),(1895,1035927981732978822),(1896,70126183859670450447646854),(1897,170435509936150),(1898,194070715285591),(1899,1657439573716615272),(1900,69825901371479),(1902,824256599484997779),(1903,1441205211435089937),(1904,436900845264027665),(1905,9335169517714511872120),(1910,9335043398231032996002),(1911,33249445004549917436936224),(1913,136904230879328),(1914,136899667476508),(1915,391843406902640647),(1916,136904231796888),(1917,1148557006153965730),(1918,9408979025751449280674),(1919,140204712779966),(1921,9334921799391356666016),(1924,3468379712770348843016),(1925,14508622639542324716273681),(1926,1139516820879065233),(1927,32039855016569794759639046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a2aec1490cd9 0x145475246b38bee 0x141465b87ca8e33 0x6040a488ef11a2) (w 0x1cd40808a4a8e3b 0x13640d88a490e3e 0x14142ae8d4d0fda 0x1d160c0814911de)) (q (w 0x3ae41ad895f13ed 0x23bc1038a1f1c96 0x5243a287cb036e 0x1c7441f855d0302) (w 0x52443888d10e8a 0x1d165eb883e8e3b 0xc1c44e80f111c5 0x236c58d89c91a2e))) (q (q (w 0x207c24888f30202 0x9dc2f448b585a6 0x393c5898a0c91c7 0x245e1088d3691fb) (w 0x1a5454481010dda 0x20fc3a282b91242 0x81c75b8a1e927f 0x97c46d8557127e)) (q (w 0x361249fc8ef05a6 0x18fc13a8b8d08ca 0xe841d1836706da 0x1a545ec87610dda) (w 0xae403785950d26 0x2284470883f0e8a 0x272457188da8e8b 0x1d147658e4b0b0e)))) (q (q (q (w 0x60440f88e1127e 0x157443882d311de 0x206a3a2c1490f96 0x3c2446d81011c66) (w 0x23bc169881f04be 0x392c41f806f0e3a 0x1d140d487ed06b6 0x1f2c2ae88710302)) (q (w 0x2740cf493f8292 0x18740b38a330a76 0x153423884730f26 0x1e9c279893f09fa) (w 0x6940d481b30fda 0x122c3e584b70e8a 0x21c42ae8181103e 0xefa3a2c71d0292))) (q (q (w 0xc1c2ff80f10466 0x155c3de89e71a2e 0x279446d878b13c2 0xb4c40f88b504be) (w 0x1574438874511de 0x393c65848b58292 0x227407888a30416 0x2cac4e482e705d2)) (q (w 0x22d427e811d0396 0x21c4169871d0e8a 0x1c760a4855d103e 0x6043e5819711dd) (w 0xbb20cbc1490e3a 0x3dc1ad857f14ee 0x132c75687ed0bee 0x123c6f78a49079e))))) (q (q (q (q (w 0x1e2c2ab872112ae 0x27044b282110f0e 0x236c28281970aba 0x1c741b588d10f36) (w 0x1d160a488ef0302 0x345417289db130d 0x91418889d28f37 0x3c3c1f7870b0cc6)) (q (w 0x228a1f7c485078e 0x6340b180871baa 0x1e9c3f680f70312 0x122426284cb02ea) (w 0x123c19283cf07de 0x1c844db83a10736 0x84c37786bd12a2 0x1e343c287870422))) (q (q (w 0x27040e58101021a 0x65c495850b12ca 0xdac2ae88a111c2 0xae4565871d0e8a) (w 0x52447785950302 0xe6c0ba84e4832f 0x1b941f7c4890742 0x1b5448389510ec2)) (q (w 0x27ac1fc44858da2 0xfba262c59507ee 0x27f437789510eca 0x3c3c26287090e02) (w 0x1654086810f091a 0xc440af43ef8572 0x1b1405f869b02e2 0xf1478783a10736)))) (q (q (q (w 0x1b5c48384850dca 0x14241f782f71dee 0x165415c8acb032e 0xdac45088e10c52) (w 0x1c740c087450a66 0x1e6a05fc14911de 0x160c2c388db0aae 0x20fc765815f840e)) (q (w 0x5242ae88e1017e 0x65e33588f2817f 0x2c6c59789c913b9 0x162411f431185a6) (w 0x35d446d821907df 0xccc13a87ed0e4a 0x1d045ce897504da 0x1a5c1b283690d72))) (q (q (w 0x32ec6458a510d26 0x207c45088e1036e 0x6a409f44858572 0xf601e809689cb) (w 0x52404bc81f0621 0xc4608080bf0aba 0xda41e887590ba1 0x1fcc706827706ca)) (q (w 0xe8c1d088f3091e 0x1cec37789010ec2 0x16542a087410e6a 0x25a21e8c4690572) (w 0x58c04580af1d56 0x1cc03c88a3124e 0x1e9c1ad80f702a6 0x6940d881b90fda)))))) (q (q (q (q (q (w 0x1cec70383a2815f 0x27f438286ef0eca 0x13fc78784c50e12 0x2bc1e8848d0a06) (w 0x122c29984690966 0x186c31e88a111c2 0x4040c082b90b2a 0x42c3e5810f021a)) (q (w 0x123c6b388d0891f 0xc44438810b0f96 0x15740a4881f0202 0x1a2c1474311817e) (w 0x9d435c87610772 0x2fcc5ec8693078a 0x28c4544850309fe 0x88c4eb806f027e))) (q (q (w 0x11a415c8595036e 0x25c4f087bc84eb 0x238431482750f96 0x2fc2ae81811142) (w 0x25e0a488710622 0x21c404b89b911a1 0x25e0a4883f017e 0x13f428184ff0909)) (q (w 0x25b2111c4690446 0x1fb4706853906b6 0x24040d887610e6a 0x238424883d10e46) (w 0x9d623481810b2a 0x9dc1b283690d91 0xe8c1d08489076e 0x1cec37789510ec2)))) (q (q (q (w 0x150c51487410e6e 0x1d6c5f888da851f 0x16bc39285f11aea 0x3dc0df86391b56) (w 0xede30d881f06b6 0xee623484cb12be 0x654059844b0ca9 0x21c5f78185013e)) (q (w 0xd6c07b83b700f2 0x2bc3f687a71d46 0xa3c0d281b10372 0x13f428184ff0772) (w 0x12cc11187cb04ea 0x2384245853308d2 0x2fc30d863d0aba 0xc440c082b90b2a))) (q (q (w 0x25e04b8149107e 0x2344057c81f1c59 0x5242ae80bf012e 0xe041a38c18812f) (w 0x81c2ab8a3b0ffe 0x3b2c2c1858711b6 0x52440f88e1012e 0x67204bc0bf0aba)) (q (w 0x1743ea40bf82ce 0x398406e87dd0fd2 0x17606789930c52 0x1eb428284d90e3d) (w 0x33c4c9805d0f9e 0x6c40db87ac80bb 0x40474b805d0293 0x21b409c882a80bb))))) (q (q (q (q (w 0x8fa111c86110ea 0x20f2147c2f90d9e 0x1c7c48084cd0e6a 0x1a5c52643118922) (w 0x124418887271cea 0x17468b43118216 0x1760c080cf1326 0x1a5c24387411129)) (q (w 0x1bc234814317e6 0x42c33488430b2a 0x88e0c081b70446 0x1f1415c85950d5d) (w 0x1f3c3db862506d6 0x1740c082230f66 0x1d0c3ef87088447 0xe601c8ac108ca))) (q (q (w 0x142446585990aae 0x24ac2ca8ded19d6 0x21a4037836b0216 0x1f0c466883711aa) (w 0x83c02e88610446 0xa3a02ec0970302 0x345a111cadb03ee 0x25c10780cf023a)) (q (w 0x864501428f80ba 0x3ac46f806707aa 0x4dc245816f054a 0x21d408782dd072a) (w 0x1cec2da8e648703 0x36d428184ff091a 0x19741e885431452 0x1fc407381b109b2)))) (q (q (q (w 0x18a405d810f0702 0x21d447481370e96 0x210c15c859508d2 0xa9446f43818302) (w 0xe5424582230432 0x1742111c8750302 0xec3f983690eaa 0x24043b083a11ada)) (q (w 0x1cd439d86ef0d7a 0xf442a185030e82 0x39c06b81b109b2 0xae41c082230fe2) (w 0x23a443a84690b2a 0x60409b874b1086 0x242c0c0403b85ba 0x26d452484e08447))) (q (q (w 0x1e343c586ef12ae 0xfc464e85c30c8e 0x88c1b5892b0202 0x60428283950916) (w 0x40409d88388447 0x20ac334825f06d6 0x122c01d85050446 0xe8201dc181072a)) (q (w 0x8644b5413b82e6 0x2b6c54081f71196 0x60415c859506d6 0x88e2b38ef282e7) (w 0xa961ea821911b1 0x1b944cf82231196 0xae40b987e50276 0x2354434836b0b2a))))))) (q (q (q (q (q (q (w 0x83c147803b106e 0xee04b805d0302 0x238404b81390f95 0x44202ec83f1142) (w 0x13644fb871f0082 0x1fb407380d70362 0x141404b82f11a9a 0x4ea020c1370302)) (q (w 0x27cc377832917c2 0x6c426c86630e82 0x39e28280e71492 0x16541fe89ff1ba5) (w 0x8400c82b908d2 0x2ec08780e701d6 0x104438836b1256 0x17409b879705ba))) (q (q (w 0x234447785050302 0xec47088a1107e 0x3743e9403b812e 0x29e443540418f62) (w 0x6c41e8405d984a 0x18f44a588d70fce 0x13f402e83910302 0xd6c4e48b39063e)) (q (w 0x388c2c184c30b32 0x186c04b80cf0c26 0x240a02ec03b0f2e 0x166441c831f09fa) (w 0x1743fa86130b06 0x17601d8797012e 0xc2c2c0849f13d1 0xc8c13582310baa)))) (q (q (q (w 0x280a073c3870aae 0x224c108806f07aa 0xb4c07388db1d12 0xd6c40f861b0916) (w 0x2fbc26440e78302 0x19541ff85d9082a 0xdc13583911cea 0x140c27f88a305aa)) (q (w 0xc444bb82e909fa 0x82c10680e710e2 0x3a340db835b05de 0x186c04b80cf0f96) (w 0x238401d87970302 0x17441f881f1142 0x11bc4ac8ede81cf 0xe4475040eb8372))) (q (q (w 0xa0474c41118a5e 0x4e640f82d313c2 0x9d20b9c07902a5 0x207c30d848f1ac2) (w 0x33c073813910e2 0x1e5c02e883f012e 0x2c6202ec03b0c7a 0x394432740e7956e)) (q (w 0x13f447983910e46 0x130c4e483d5063e 0x21a43098ef30b06 0x25c067879701ce) (w 0x234441b88110c36 0x1f5201dc03b00ba 0x91202ec7b301ba 0xf5415c8cab0d6a))))) (q (q (q (q (w 0x39e06e806f1dea 0x142409ccf0f0989 0x97c565821b0dfe 0xf5415c8abb1956) (w 0x1f1c3d68a0b01ae 0x166408080e70e96 0x184c33381f70b06 0x3a4c02e8a9113aa)) (q (w 0x14cc06789b30082 0x175c61e40e78302 0x7142a8421b9736 0x15440d289088447) (w 0x15f422684470422 0x307213ac5d70af6 0x9d400780131836 0x60410d836b00de))) (q (q (w 0x86e08584f305e2 0x9d610c83d516c1 0xc46522828f8b2a 0x1542191cc2905f5) (w 0x1e8c27e81cf08e2 0x86470d8a351256 0xdac03785950646 0x18a4085821b0622)) (q (w 0x13cc0b781810a66 0x25bc2fa85f31aba 0x63471e85508437 0xc4669e81c50a3e) (w 0x1e5427e81cf07e5 0x210c1b58a351256 0x206c188810b0436 0x82c10685b90ab6)))) (q (q (q (w 0x2f2c31d81ef03ee 0x604279835b1aba 0xc4610c8b108437 0x24ac67585090071) (w 0x1f9c2ab85990b2a 0x42c3f4806f0622 0xdac178886101ba 0xa943e240398302)) (q (w 0x4ec372899f156e 0xe43d682b90b2a 0x86c749805d06d6 0xec04b80cf01ce) (w 0xec626820f0302 0x25bc0208e2c8073 0x83c01c8c4d0c36 0x277a01cc03b012e))) (q (q (w 0x1c642a840419ca6 0x2b844c0405d838a 0x38c279885906b6 0x25c06787cb1d1a) (w 0xea073c0390076 0x1e4a057c039015e 0x16e4048805d08e2 0x2f2c31d818d041a)) (q (w 0x206c1ad8d5d04b2 0x97a02ec81f09e6 0x272446d8b2b09fa 0x47414082e90ef6) (w 0x4e2048c81f05a6 0xbdc3228509091a 0x240449289b71c6e 0x4ec37286e9120e)))))) (q (q (q (q (q (w 0x35c048887106d6 0x23bc565805d0fda 0xae42ca8797015e 0x25c06781cb0302) (w 0x20fc45088e10076 0x236a01cc0e70072 0x342401c403b9232 0x1f1406e87e680bb)) (q (w 0x25e02e866c8123 0x2be15a82af0d91 0x25a06bc5d707d1 0x238401c8ecb02be) (w 0x22dc01cc60300ba 0x25e747854080bb 0x4fa073c37d1dfd 0x2f3449a413991ee))) (q (q (w 0x1bc2348c0e8277 0x17655b805c82bf 0x6061d782c31155 0x512107c06f1409) (w 0x1bc2cb821b976e 0xc4601c8878854b 0x44003800d0e29 0x40403781408647)) (q (w 0xede302884c8703 0xee60f981f1060d 0x9aa1e8c5970c1d 0x36041d043f18462) (w 0x1721f9c8cf073a 0xe4426805d8c0a 0x64c6c380b2889b 0x27c0d0419382ce)))) (q (q (q (w 0x2d9a247c51f090b 0xeca24fc4e909de 0x9aa261c3ad1dda 0x341434944c5852a) (w 0x138615a88ce8993 0x2552285c4f30fc1 0x64a2aec3c1077a 0x1b1a0c9c087038a)) (q (w 0xe8a2dac3290666 0x12fa270c39d09c2 0x14845b644bf8a12 0x95419345d18c36) (w 0x22ea12ac3f309c2 0x9bc1d143f39572 0x2132137c32d05c2 0x16442f344e18072))) (q (q (w 0x199e30288b68c4b 0x15fa334c1b71061 0x77426140d781ae 0x21c0b187148cd7) (w 0x316a34dc189031a 0x19aa357cccd08d2 0xb7c122466b86aa 0x1a5435c86ed05bf)) (q (w 0x1b1615c81430d26 0x1d0a367c1b31a15 0xd9c5f046d18b2a 0x4a385c3a3073a) (w 0x1654362416982d2 0x1af416f46c580de 0x12342a042df8dde 0xb7c38487411436))))) (q (q (q (q (w 0x11a40db82b90d8a 0x50a362c59500de 0x311444a4719981a 0x1424248471d999a) (w 0x15043438bc28e3f 0x8458047219b12 0x13744ba40218b2a 0x11a415c88068e4f)) (q (w 0x1d5604c80b28e8b 0x2d1a3acc07d1d51 0x1dee1d883b30536 0x25323cbcefb1dfd) (w 0x740fe479b823a 0x1f4e06d892083fb 0x1e9a3eec10b141d 0x2e5c50747df80d6))) (q (q (w 0x20a2403c46f0576 0xe446a0483d9a12 0x13240a248a18c36 0xfea455c3d50993) (w 0x3b4c2bf48b5945a 0x240e0d38d0a91b3 0x7bc0f9834f05cd 0x67c063816c9213)) (q (w 0xd8c72140c78342 0x242e1548dfe82db 0x24862ca85871071 0x3ad2493c0cf0281) (w 0x6ac3e2492b8a3a 0x13742a1493f8fce 0xaac1d0494b88c6 0x1cb471d42ab86da)))) (q (q (q (w 0x8f611e86528e5b 0x1fe24aac2330605 0x228432849599812 0xae42c9899a9143) (w 0x25a6232897492cb 0xe8c1ce82b51c29 0x25b66c684e692d7 0x2d724b8c07302a1)) (q (w 0x18c530497780c6 0x260e4928bd280c7 0xe8a4c3c7c90925 0x1682158c3330562) (w 0x7dc2b185650aae 0x17c412283c30b5e 0x168615d806d1612 0x16ec2f3862304d5))) (q (q (w 0x188e30d8d750b5e 0x263627f84d10a79 0x150429e84d115cd 0xec41508b46932b) (w 0x1fc0ef80b90766 0xda472e42a18596 0x1b6c4ccc96b0b6a 0x1fc2cd82e49357)) (q (w 0x7c46c8877885cb 0x44003800d03de 0x26ce2da896a935b 0xfec1fb801b0791) (w 0x274e622860e93a3 0x1c43398e010cb5 0xf3c24688d893af 0xfec00d89d691b3)))))))) (q (q (q (q (q (q (q (w 0x1d2c1ea8dd907ee 0x1b6c193896a8037 0x275e4a589aa87ef 0x32e24eec3d519b1) (w 0x11a45cf49e78216 0x27de22687c493d7 0x379a4fdc4fd11e5 0x24243fc49ff8b8a)) (q (w 0x32ac17985709213 0x249467b4a05933e 0x2846307876b141b 0x34fa50fc3d515c9) (w 0x29643314a2d86d6 0xdac5a64a33972a 0x28c251ac60f0572 0xd9c4ba46c58d8a))) (q (q (w 0x6c40dc87909477 0x210c1b5882a948b 0x1bb448b8a8c9493 0xae434986950d72) (w 0x292e22785da922f 0x1acc254829f0af2 0x15e632886530bea 0x215252cc6031165)) (q (w 0x182c4594a618c0a 0x29de60188c094cb 0x2ce450a855b12c5 0x29dc42a455b8c26) (w 0x29de474886d14ca 0x29e609288f914c1 0x2a062d2858b0ad9 0x298618382d314c1)))) (q (q (q (w 0x2a060928a810422 0x298411683d11075 0x1dbc3a38a8111ae 0x29e41b186430f0e) (w 0x298643681250b4a 0x191a53cc58313d5 0xc244d0836309fa 0x235c2bb84a69503)) (q (w 0x1694323891909fa 0x14ac4f78de29543 0xc142fe84a3094a 0x24945408aa106c6) (w 0x233430b8a790eb6 0x12bc09285a5189a 0x185c53088e08c2f 0x91c1d5461790da))) (q (q (w 0x296454d88e0848f 0x4cc38849ef9182 0x4c41824a598256 0x2c0a530c64306c6) (w 0x126c2bf82051a96 0x348c2ce822d14b2 0x3a1252cc2d31986 0x27ac3ad899f0262)) (q (w 0xb4c52c88d70b0e 0x29862d28a6094b3 0x345c44080cf1cf9 0x1e3434b813116f6) (w 0x296441d806f14c2 0x298252cc2d31182 0x1644307876b124a 0xb4c4608a5911c2))))) (q (q (q (q (w 0x215252cc7c7119a 0x185c4f78a5914ca 0x185e43688c114ee 0x2b1242ac5950fe5) (w 0x102c23b49ef8536 0x24bc2f64a59880a 0x73c52c854a8bdb 0xeda497c4e90a9e)) (q (w 0x26041db4a5992f2 0x24ba4c0c61d09d2 0x378a530c60d096e 0xb4c4e4830b1c66) (w 0x12a4302884d0c6e 0x22ec1b588650262 0x20c440583631236 0xc9431b4a658b22))) (q (q (w 0x296443c4a6594ca 0x2962532ca6514b3 0x1efc3f08a650352 0x102c4c08a6108fa) (w 0x29624c0c4e90c3a 0x26fa52cc61d09d2 0x22c2530cb8d0b86 0x11dc053801b0ba2)) (q (w 0x4dc202840b14c2 0x27f43b589011016 0x183c3b987610eea 0x164425688ad14b2) (w 0x72c2a88459125e 0x20ca530c4e91302 0x18cc2d78e0d05ca 0x27fc23b88b1089a)))) (q (q (q (w 0x13a430e84050816 0x1d843b584ad115a 0x298445d84590ee6 0x296430781cb0aa2) (w 0x13a449789810b22 0x18dc59589c885cb 0x21940e583b7023a 0x18744c0880b05ca)) (q (w 0x7d42ff42e589d2 0x15c185498183e6 0x2741648b8094b3 0xdec09881a108ee) (w 0x268c202840b02d6 0x260428884e90aa2 0x10160e8847d0c3a 0x268e4268039109d))) (q (q (w 0x144c7014a618c0a 0x29de15d8a8894cb 0x13a44bc8a73109d 0x1e7253cc61d080a) (w 0xe438a4a8180d6 0x2cf44e18b1e9543 0x22c445d81e50f3a 0x4dc552c0391016)) (q (w 0x25e42268a65154f 0x299653c861d09d2 0x29946fc888d1065 0x299653c803903a2) (w 0x299445b8c4d0f7d 0x25e45308a790072 0x101630e840509d2 0x20cc24f80e71549)))))) (q (q (q (q (q (w 0x2a9a530c44d111a 0x18cc2dc8b6701ce 0x1efc202844d14c2 0xeb2202c88d1066) (w 0x2f141a7820b06e6 0x2a92202c40514c3 0x298422688330c36 0x202c0e88405111a)) (q (w 0x299632f8302880b 0x82c1b983ab059e 0x7945e282d3069e 0x22da21cc6290872) (w 0x2a961db8a799536 0x2a9e2028439115a 0x2ae65b3849f19dd 0x301c018812b1b85))) (q (q (w 0x202c7178aa505a6 0xc62028aa7115a 0x207a202c6031145 0x39a475887f90c0a) (w 0x2a9654d83950c52 0x3424553c6031189 0x2a9655280310072 0xc401c8a550872)) (q (w 0x2a6c21c866c94ab 0x10e652a8aa50062 0x155c2c081f107e1 0xc4301843887e3) (w 0x10e600980fe8063 0x19b640780391015 0x11dc4048b2d168d 0x7940f18c370aaa)))) (q (q (q (w 0xe45b34a558062 0x31343334aa597c6 0x268c30589a30062 0x31441bc83ad069e) (w 0x22340f28a55095a 0x19b252ac03103c6 0xc452a87718ee2 0x313401c8aa694ab)) (q (w 0x1dc45304aa78062 0x22c2530c03103c6 0x1e74036844d163e 0xe445d8833167a) (w 0x2aec55388ac9577 0x1dc444681e514c2 0x2a9e01881e319ea 0x4940aa8a6d189d))) (q (q (w 0x7945308aa7095a 0x29542798771111a 0xfaa018c03103c6 0x21620f2c447001e) (w 0x310433347718c06 0x1dc43058667909a 0x2d9a333cc410cce 0xf8402c485988e6)) (q (w 0x48c02980730136 0x14e2568ab90e2a 0x3b8a446c51719d1 0xb3c029888d0c06) (w 0x2bec14a84e901f2 0x256454e83ad0986 0xb746f4834f1ae6 0x310425681e30cce))))) (q (q (q (q (w 0x11cc016809280a7 0x2d1c150877b1132 0x26b44d7815b06a6 0xb2c03f83b30762) (w 0x10e2049c1e3014e 0x35bc23b8da909d2 0x26bc256809303c6 0x363a049c053057e)) (q (w 0xec415189ef0be6 0x315c31981e3057e 0x3fc08c8dc508fe 0x24c2778da90852) (w 0xafc4d784ad1ade 0x1da2049c1e300a6 0x46445180ff8c0a 0x12b4049815518f6))) (q (q (w 0x78c0298d6f1882 0x24c01687f68127 0x12b40f182bf13de 0x1444497402d80a6) (w 0x10940f78b568127 0x20246d48b470852 0xa860f184ad09de 0xa8470986050f25)) (q (w 0x35bc0498c41005a 0xb6256805303c6 0x154c223811f094d 0x12b4016851703c6) (w 0x14e30183b6805b 0x512150c60b0ed1 0x1d0434b80e116fe 0x3732165c73712a2)))) (q (q (q (w 0xf7c2bd43b78b0e 0x3a2418544258ba6 0x1824476442985a6 0x130e28c891a8873) (w 0x97612e8263059d 0xbd2333c4cf07fd 0x17f4250428b8516 0xef41df84a08ef7)) (q (w 0x202626b87148fef 0x2192497c6010e51 0x21e24d6c8670072 0x11b42d049af8c06) (w 0xb9628a82e48b43 0x16de36487530b6d 0xe6a3a9c46b1379 0x320442a4a558662))) (q (q (w 0x170c3274a618b12 0x22ec1ea82b914c2 0xd44194aa79db2 0x2d441c785f7154e) (w 0x3b6445d880b0422 0x4dc55b88b11a62 0x253430a84b1115e 0x22c46988ed91176)) (q (w 0x12c44578137156e 0x114c2f540358c2a 0xc242fb86510c9e 0xd443c837d1b72) (w 0x34c44578ed91176 0x22c409b86150962 0x104201ac11d156e 0xac4e344118572))))))) (q (q (q (q (q (q (w 0x36c75384e4938f 0x2a9e01c88ae89cb 0x15fa55cce2b0495 0x384a55dc1f103ea) (w 0x19b2560c5290a46 0x96c1b0466d9536 0x99e13381ef03e6 0x934768807f05a1)) (q (w 0x7c40f7800d04b6 0x1824411424d84c2 0x9362cf824c86c3 0x96c31485990321) (w 0xee20c8c1f503de 0x1c00887330186 0xe466440c3801a 0x340f982eb04ce))) (q (q (w 0x99e620880f03de 0x30c17885670499 0x9943894ac5903e 0x1c5c061836b158a) (w 0x30e0088007001a 0x295441189fb137d 0x1b941ea85710b86 0x1b5c483874913ca)) (q (w 0x31044078dc90daa 0x99c3b480c30e56 0xae42c48219103e 0x3400380110e2e) (w 0xd8c50b836084cb 0x1cac2b3826104ca 0x207c13387690186 0x3400380110f62)))) (q (q (q (w 0x99412687f484cb 0x207c3d8856705e2 0x99615c8712849b 0x1cac1268b510e65) (w 0x1c00681f30186 0x208a061c7b10022 0x30c40a81911542 0x1ec440f8c41101e)) (q (w 0x30e00680070022 0x1cca0c8c6071015 0x345d3424d85ee 0x1062133c1f503e2) (w 0x17944e84361883a 0x107628c89be8833 0x157a2f2c4730a99 0x158a38bc1f503de))) (q (q (w 0x11f420947498b72 0x148c29484128f63 0x274627a8ce08827 0x68422884551019) (w 0xc8e301832288ab 0xf642b840c38186 0x167c3fa421f843e 0x8641ea8a40901b)) (q (w 0x27ee305880a93cb 0x14e4520c4fd0941 0x2a8627e8c3094ab 0x208a562c44707d5) (w 0x202c4848ae18c0e 0x208a571c0c313f6 0x13f436f41918322 0xc9419889588dbf))))) (q (q (q (q (w 0x7d40f78a828663 0x10dc3008d7a9507 0x1fd4210859b0bb6 0x1dcc3b08b8d0bce) (w 0x1c743578ccd097a 0x160c2e1880504c2 0x11a41ca80c3036e 0x2b9e021811295cb)) (q (w 0x374c50d80bb091a 0x26dc0a181451516 0x1d9c3af86970d7a 0x1bc15c8b8d012e) (w 0x2b9440f859f0e26 0x201400680070022 0x30c0db85830b86 0x1d9a05dc469072a))) (q (q (w 0x1bc15c8b8d180a 0x30c0db8469101a 0x12362e18583072a 0x20366368aa317bd) (w 0x2562551c36b1d39 0xc9421084bd07ee 0x255c1ce89f50a82 0x24643c6878b0dde)) (q (w 0x201455187610bce 0x11a42e2836b1032 0x161c1ca80c3036e 0x2a8e71887f287ef) (w 0x2a8c157880d07ed 0x30c0db836b0b8a 0x17021fbc587072a 0xe82406c55f1506)))) (q (q (q (w 0x6dc15c8a1b1a4e 0x7d40f78af295cb 0x18fc329882695e7 0x2be61b184fd0b86) (w 0x2014580cbfd119d 0x230c4ba4b099032 0x2ec2b183650786 0x2c2441386530e2e)) (q (w 0xad415785af0842 0xd8c57c87f30bce 0x206440281f503de 0x1abc25e84fd08d2) (w 0x1dd44fe871d036e 0x30c30787730ec2 0x1c4518591072a 0x51238bc00d0022))) (q (q (w 0x33c68e813f0b4e 0x16d43fc82ed142a 0x7cc36d870f064e 0x20140f7800d000e) (w 0xc941ca80c31032 0x179c1e18af28b4f 0x110e23484431186 0x110c2d384d50e29)) (q (w 0x27f43b08ddb055e 0x1dcc25e86ef0d2e 0x1abc38e87770eea 0x442c888310c1e) (w 0x30c0db800d000e 0x1ec460d4443872a 0x2054397858107be 0x26fc41385c50a0a)))))) (q (q (q (q (q (w 0x3400380110b86 0x169e27e81f503e2 0xee2132c2651545 0x441fb87330262) (w 0x1cfa1fbc00d000e 0x123408582671d82 0x209c4df8ba90e66 0x1c008848b0a0a)) (q (w 0x13f41ca80c3001a 0x7bc24685608f63 0x2ec309448d83ea 0x308c20083cd091a) (w 0x207c27e8827137e 0x1cfc1fb80070886 0x110c40f87b10e5e 0x2ee0068011000e))) (q (q (w 0x16741e78ae50e25 0x1c008857d0b02 0x30c0fa81f1001a 0x167413243f7872a) (w 0x3400380110b06 0x9961ca80c3036e 0x186c30884971301 0x99455d8abf091b)) (q (w 0x1cbc05d83f70b86 0x3400380110f62 0x2ee221881f04c2 0x99c55d848d104d) (w 0xfdc2e182650c8e 0x10042d78ce484cb 0x7bc2e185db0bce 0x1cfc2c3826103ea)))) (q (q (q (w 0xfde00680070022 0x26fc2098bcf1609 0x209c479872f07ee 0x1d84132873f18de) (w 0x1cec3778901124a 0x2ec2a087410e6a 0x11a400680070022 0x207c1ca80c3036e)) (q (w 0xcc41ce40bb8886 0x30c0db87410dde 0x99605d8823072a 0x208c132880913e9) (w 0x3400380110176 0x2ee1ca80c3036e 0x441b58bdd0e65 0x7c4006800703e6))) (q (q (w 0x1664406426586c6 0x994413852d1236 0xd8c0fa81ef04b6 0xcc605d8717102a) (w 0xcc4133c59904cd 0xcc605d8717102a 0x37ec0678a470e65 0x7cc00887f905d6)) (q (w 0x30c0f7800d000e 0x6dc30483d5072a 0x285c41183950186 0x2ec1b18ed9104e) (w 0x7ce13083310ace 0x208c1fbc6070e29 0x1cbc1328827142e 0x34008800703e6))))) (q (q (q (q (w 0xcc42b380bb06c6 0x37e439940bb84c2 0x200400680070022 0x96c40641f38176) (w 0x228a12dc1f503de 0x1bc57142618c02 0x167c1e18713113e 0x16bc12d85630b06)) (q (w 0x1ce448889b70c5e 0xc9426f85390e6e 0x242460b89591046 0x3400380110ff2) (w 0x200423481f503de 0x996191881f0176 0x1fd2191c60b0e29 0x27ec13243319a12))) (q (q (w 0x104e5418d0284cb 0x7d40f780070b06 0x12361aa8d5e8887 0x9d6389827515c5) (w 0xcc224bc7611af5 0x209a198cae300de 0x209a38bc5070dbe 0x10123d8c5011716)) (q (w 0x202c00680070022 0x9d2198c331101b 0x96c39f85830b3e 0x34003801104ce) (w 0x4401c84050916 0x202c0f9800d000e 0x39d4081814084b7 0x26dc10f83fd1e1e)))) (q (q (q (w 0x1d6c3af8697133e 0x16e42d385e70ece 0x7d40f785630b5e 0x7cc2348819100a) (w 0x110c57183311016 0x96c39787170f62 0x9940068011000e 0x520f9c0bb1002)) (q (w 0x227c2468701197e 0xcc440583c3079a 0x110c05d880115c6 0x99e0068011000e) (w 0xffc4db83c507f9 0x20142f381f30ebe 0xcc440584691032 0x1cbc38b87b10886))) (q (q (w 0x16bc05d880104b6 0x9942b185b90b4e 0x99c2b085990e7e 0x4440681f503de) (w 0x202c570800d000e 0x6dc15c8bd88177 0x7d63108c2083e7 0x2ec408866d0321)) (q (w 0x44006880b080a 0x4c4449400d800e 0x64625584a08177 0x96e10885810e7d) (w 0x190c17d85c30b8a 0x12a408081310e66 0x341df83bd0782 0x12b408f899c84cb))))))))) (q (q (q (q (q (q (q (q (w 0x180c54d879284cf 0x1c542018409081e 0x101438a4275801a 0xef425282fb895e) (w 0x34f44d4800d077e 0x103c13a8d99036e 0x122c00684030812 0x110e17d8d3c8663)) (q (w 0x1ca2246c52d0951 0xcd470a44a187ee 0x130c3948e7b12d6 0x1da4067871106c6) (w 0x1bc38986ef01c6 0x1a5c0a1805f0cc6 0x3540708ccd0eee 0x16446bb81011a9e))) (q (q (w 0xcc41df81911146 0x1c543fb84ad0eae 0xed400683bd0a32 0x24141958728866b) (w 0xad415783250d86 0x197419a83a1073a 0x1bbc34b814300be 0x35407087771caa)) (q (w 0x1d5c6a78ccd01ba 0x228c38a84ad0b22 0x35dc0c887f70202 0x103c1da87110a32) (w 0xefc2018409077a 0x2902195c331001a 0xcd630686af0972 0xcd42d3cd090f25)))) (q (q (q (w 0xcc41df83bd026e 0x100c204832b1b32 0x93219ac00d081e 0x12a436c8101024a) (w 0x1abc66684fd0eee 0xefc1de8c411146 0xcd43ab424d801a 0xe8415c8713049a)) (q (w 0x10241958d990662 0x936006840f0806 0x13f409a8d411235 0x150439f84cb0e26) (w 0x11a42c388950b2a 0x160c30884af0eae 0xcac6cc83310782 0x3420784030812))) (q (q (w 0x188c61041358c36 0x150426584fd1b4a 0x12bc3ab8469112a 0x10241958d990662) (w 0x1bac3b0840f0806 0xf0400683bf0bfe 0x1bb44ab81350c36 0x4d6202824d0c2a)) (q (w 0x12a4126c4fd0d5d 0xcd600683bf077a 0x24bc09ac1350e29 0x27142cf8712880b) (w 0x1d0437783a10572 0x100c19883c113ea 0x1ca400683bb1012 0x4d41958d990c23))))) (q (q (q (q (w 0x103c20484050f26 0x1ca209ac00d0806 0xd8c29683f71236 0x16742ae4135826a) (w 0xcac437873e8657 0x354573432b801a 0x165450d8a8b0286 0xae45d7806f02be)) (q (w 0x1af44db832b0e26 0x1d0439a87390d2e 0x366438a84690a82 0x4c4254896109fa) (w 0xef420783b505e2 0x341df84030812 0x4d439583310916 0x31bc2e1825a8657))) (q (q (w 0xef41e08b1d0ce2 0xe843728925001a 0x40452d425b86d6 0x1a4412d84fd0952) (w 0xef415c83a10dd2 0xdac198800d077e 0xcac39981350e56 0xfde36982f684b7)) (q (w 0x275c72a8cdf1c71 0x18441fb86e90e72 0x141c38a890f0ed2 0x12a46cc81010a02) (w 0xed438884fd0322 0x100c20483bd081e 0xdac198800d077e 0xcac39981350e56)))) (q (q (q (w 0x15ea202c25b0e26 0x31bc2e1873f0b3a 0x341de83c10c8e 0x184608083f68abb) (w 0x129425589f11b31 0x1e1c3c589570c22 0x96c38984050aba 0x103c195873306d6)) (q (w 0xefc2018409077a 0x4d43958331001a 0x96c66688a284b7 0x191c2f08d988657) (w 0x40425484fd0a36 0x24944ab83a105ee 0x1dac3ba86ef0db2 0x103c1b5832b0eee))) (q (q (w 0xefc2018409077a 0x4d43958331001a 0xcae09884a8826b 0x12a428d83351b31) (w 0x10241de840f0262 0xcc400683bf0806 0x4d4399825b1146 0x10242018443026b)) (q (w 0x129212dc00d081e 0x34f41df83bd023e 0x103c2048403026a 0x12a209ac25b001a) (w 0x122c1df83bd1352 0xcc624589a884b7 0x341df83bd0949 0x198a17dc2fb0662)))))) (q (q (q (q (q (w 0x15fa198c0d501c2 0xef41e0859b1b96 0xcd631e800d0812 0x1aa432d82170d09) (w 0x3842d081bd0d46 0x50c07180dd01aa 0xcd4389806f0282 0x146c25487150202)) (q (w 0xefc1de83b51b32 0x100c2078409026a 0x1af434b860d001a 0x1d843ba89fd0eee) (w 0xbec3ab8ccd0ee6 0x121c25c8a54837b 0x85e0a087150a66 0x1a5c00683bf077a))) (q (q (w 0x227c23489570eee 0x1d5c666877513fa 0x245219ac8a305f6 0x2a3412082b30046) (w 0xcd417981070206 0x1b641da871106de 0x1bc44f87770d7a 0x1d5c666877513fa)) (q (w 0x3fa19ac8a305f6 0x1ccc451810111f2 0x11a444f8335042e 0xd8c00683bf077a) (w 0x27f43bb869700de 0x1d5c666877512ae 0x395207fc8a305f6 0x38c06e87691c22)))) (q (q (q (w 0x12a210bc0cf0e2a 0x85c0a081010a36 0x3fc6cc81bd0e66 0x1bc66687770d2e) (w 0x16642cd88a30e26 0x2e641df83bd0b06 0x100c2078409026a 0x3fe17d8757001a)) (q (w 0x15fc2bd829f0bb9 0xef41e080ff037b 0x3fe31e800d0812 0x2fac18182471429) (w 0x9cc0f4421785a6 0x251425e84210a0e 0x1d844098a090bce 0x183c3ba877312ae))) (q (q (w 0x11bc0da85c50b0a 0x1ccc56e87790b4e 0x2e641da8711042e 0xbec3ab8363026a) (w 0x9d46cc80ff0e7e 0x3420784030812 0xaec5b28b68842f 0x1de40378469036a)) (q (w 0x1d5c09a8b9915ba 0x102413a8d9905f6 0x1624006840f0806 0x3fc39f82170e26) (w 0x98c1a78626848f 0xb4c6e08a930bfe 0xf0410b82470e66 0x102409a8b99077e))))) (q (q (q (q (w 0x18f40068403081e 0x325a07fc0ff06c6 0xc8c3b442178db2 0x2dec15040ff81fe) (w 0x102409a8b990e2a 0x91e0068403081e 0x129408088030c89 0x64425584fd04eb)) (q (w 0x3fc00683bf077a 0x9d217dc2470e66 0x1ccc07f83bf077a 0x1de2123c00d048e) (w 0x6f213acc4715ba 0x2494637873f0b32 0xef41e082750e6a 0x3fc31e81351732))) (q (q (w 0x366412384af0eae 0x103c201840905f6 0x91e38a82a1001a 0x9d61a7833f0c4d) (w 0x2e6431383210759 0x100c2078409026a 0x26441d942a1801a 0xa8430f8323875a)) (q (w 0xba417380fd0386 0xefc1e085ff04ea 0x103c20481351732 0x3b1213ac00d0806) (w 0x344bc84f90386 0x65413e818a8543 0x70c50383ad1262 0x37409e87408317)))) (q (q (q (w 0x540da881300d6 0x135c56e818b0ef2 0x404150872909ee 0x100c2048d990e2a) (w 0x158a035c00d081e 0xd3c1a582e30b82 0x1da413a85f700d6 0x96c3ab87150c16)) (q (w 0xbec12384fd0952 0xefc1de83bb0782 0x103c20481351732 0x1ae31e800d0806) (w 0x15ec13285831a21 0x13f42e185c50e7e 0xef41e086450c86 0x3403588a301fe))) (q (q (w 0x16140de873e81ff 0x10241de83c10b06 0x1ac451863d001a 0x1dac49280fe827b) (w 0x4f403588a30c1e 0x2adc2968c2080d7 0x34035872b0812 0x1d0434b890281ff)) (q (w 0x73400a89f50ef2 0x40443b8c9f034a 0x2e641df83bd0952 0x100c2078409026a) (w 0x14b4035872b001a 0x1ca426b806b0e56 0x1cac38a80ff0c36 0x14640c840ff80d6))))))) (q (q (q (q (q (q (w 0x3fc6208d3c827b 0xefc1de813d1b32 0x34201840f0812 0x1ca207fc06b0e56) (w 0x2e2c497413d8c0e 0x103c20481351732 0x3407f88a30806 0x612035c06b0e56)) (q (w 0x2c5c1f840ff8112 0x1c54552813c8317 0x103c201840900d6 0x9e4583413d801a) (w 0x147c0e5800a837b 0x96e2888cf8848f 0x9960a186410289 0x23b213aca5d0ac5))) (q (q (w 0x9f601c82798c0e 0xa8640f8e4f0851 0x7fa171c27d116d 0x198c35386b115ea) (w 0x7c08581050cae 0x9140a28143007e 0xae42ca806f1516 0x7fe30087cc803f)) (q (w 0xbee08b81210e5d 0xcd603c80730e5d 0x6a4317877d16d5 0x6e449d43b5866e) (w 0x100e26b88f08783 0x101623184db0a85 0x1eea207c06f0e31 0x6ac0c144298b32)))) (q (q (q (w 0x118e0e1818c8887 0xfba288c2c306a1 0x149469743ef8572 0xae42ca8aa28abb) (w 0x113c22984a68b4f 0x17860378bf688a7 0xfe02f803f0285 0xf22308c5971bb9)) (q (w 0xcc0c643c9882e 0x17cc2b183cd005e 0xd3c68f44178c72 0x188e28d8db08be7) (w 0x193a0fac40b03e9 0x13f46c5462f955a 0x10b46478c210572 0x26fa320c8470802))) (q (q (w 0x16642ed46478a5a 0x190427c840b0c26 0x186c1b1883d0a66 0x5bc6d98647064a) (w 0x268c4b1863d125a 0x323c50b464190b6 0x3bfc2918e13085a 0x268c6d986411236)) (q (w 0x216c4b1863d125a 0x216c4d18b8b02de 0x191e62087b48c83 0x216c4d186410356) (w 0x14a42ec89be8c83 0x31d41a484ed1c26 0x24b44b186410fae 0x268c30d863d0ff2))))) (q (q (q (q (w 0xa8c5ac45d990b6 0x16ec560891b137e 0x216c4d187f90b72 0x2a6c42845d98bb2) (w 0x176642d89a30bb2 0xbe2320c9251231 0x216a10bc219042e 0x190439a44e189c2)) (q (w 0x196e23486578a86 0x1a162358a3707b5 0x309c09781290fed 0x3a426c81828253) (w 0x3424414806f026e 0x1a8e42687d70356 0x163c43184691719 0x1a8c32346a790a6))) (q (q (w 0x992323c4e1109e 0x5145458487007e 0x1ed403781b70e86 0xae423485951092) (w 0x1d9c35e86971052 0x15ba132c75f136e 0x190c42287870432 0x70c1d6836306f6)) (q (w 0x163c2ec885d10c6 0x191c1aa8ab710a6 0x15be684882910b6 0x1714353826518e5) (w 0x214c2c784690572 0x9963da81b71052 0x381410889a11089 0x13f425383cf0ae2)))) (q (q (q (w 0x267c492811f153e 0x1a9c132875b095e 0x5bc2b7884710c6 0x2174270884f0c8e) (w 0x2adc429858f0bb2 0x329a132cd091052 0x268c42d44e1857a 0x69e0d38a768adf)) (q (w 0x9944288a9b0add 0x15be0ed855484cb 0x9921dac4e30769 0x10bc4e345d994c6) (w 0x826104855f0ac2 0x163c50d87070ae1 0x193c64d83aa8ae3 0x83e10789f48c8f))) (q (q (w 0x190a351c2bb1b9d 0x14443bf46a7992a 0x4e42a1451195a2 0xfaa354c1010273) (w 0x1972358cc391a42 0x150a369c06500be 0x247447f470793a6 0x34ba388c44b088e)) (q (w 0x14fa389c4af023e 0xbfc254453f88de 0x146461142ff8bfa 0x1c6603987548e2f) (w 0x1cae283845b0a71 0x1cce16d812b060d 0x128c1e784fd1379 0x2ffc390473f894a)))))) (q (q (q (q (q (w 0xfec1e483f88ed3 0xfee04c80b687f3 0xb0c16483511439 0x1df630d88a08587) (w 0x26d23bfc12f1a19 0xa8c2ee47b186d6 0x1f5e1b583a08f6b 0xbe01784310799)) (q (w 0x30401380470e29 0x1fde2fb83028863 0x1c523fcc11f1265 0x1312400c121022e) (w 0x1292262c31704f6 0x3342401cced18aa 0x20160e082c906ea 0x2e3412185c31b79))) (q (q (w 0x36c3f148098572 0x23ac5ee480d8f82 0x128c25385fd079e 0x180c47648158262) (w 0x155c10582fc9033 0x209e151830a85fb 0x262a414c2311586 0x32447c4317862e)) (q (w 0x23e2062c0c5062e 0xc6c190898b0182 0xb4c2ab80c50bfe 0x21e419b87e0818b) (w 0x1f2c1da883e8193 0xc5e45b87ed110a 0x1411882fd04d5 0xc1a002c0c50022)))) (q (q (q (w 0xbf600282d30182 0x82c2af828505d9 0xc6e30388b6850b 0x2c5c13543b58c02) (w 0x142be82fd050a 0xb4c2ab8011018a 0x8343ff8a7c800b 0xf8c41485dc818b)) (q (w 0x8cc2bf857d00aa 0x1cba17ec55705a6 0x1417e87150072 0x22ec30188ee85fb) (w 0x8c406b8ac287c7 0x8343ff82ed1392 0xb4c2ab82fd0006 0x17041a3826a81af))) (q (q (w 0x1ffc1e5828505da 0xef410685610abe 0x15ec56181f10466 0x1416985570afa) (w 0x32c4e48e6683e3 0x35ac30d85d5070e 0xb4c2ab8d5901ae 0x1ffc14240cb83e2)) (q (w 0x35e16985570416 0x155c1198ab50afd 0x32c00284a105a6 0x341698557018a) (w 0x165c5ed83d0818b 0xf946dd40cb80de 0x157c1a385c083e3 0xcc5ea83cb05da))))) (q (q (q (q (w 0x1aa142c5570776 0x9ac1428561041a 0x15fc55d823101ae 0x3140f8800505a6) (w 0x18c42e042858aae 0xbb4004847d0bfe 0x15842af87ff0796 0xb4c06b83bd041a)) (q (w 0xf7c2ab81f1000a 0x104a002c0c5050a 0x155c002800703de 0x31623e89ec800b) (w 0x83400483cb0e91 0x1ae399806a81af 0xb4c2ab80c501ae 0xf7c1f280050aee))) (q (q (w 0x1ccc6508ecc83df 0x142bb800d05a6 0x180c18b88ec83e3 0xb4c18142858b5e) (w 0xa1217ec0050aee 0x7c4002859b0b32 0xf2c2b141f183de 0x155c0f8806b041a)) (q (w 0x7c61f280050aee 0x82c2de808f0511 0xe943998ecd1446 0x7c4169837906e6) (w 0x142bb800d05fa 0xcc68f8562811f 0x3b341068a7d113a 0x3416985570e66)))) (q (q (q (w 0x9a20f8c0050aee 0x1fb474682698572 0xa163e5883f110a 0x23e0f7808f03e1) (w 0x22e2035c9e100d5 0x12ec06b81ef8c02 0x119422e86f30d7e 0x1dd44fe8bd10792)) (q (w 0x222c2ab80cb0c1e 0x22dc39983bd002e 0x1ac04788330f7e 0x122c1f283df0c2e) (w 0x166c2cc858305e2 0x142bb83cf001a 0xb4c1bd8302802f 0xf244c386f880d7))) (q (q (w 0x27f43088bd10046 0x1dac3ba86bd1202 0xae4065860f0eee 0x23c0358878811f) (w 0x22b444583cf0f7e 0x27844008306811f 0xb4c41988b7011e 0x15dc2cd85990b06)) (q (w 0x3b32047c017000a 0x32e16989e11dba 0x21ec06e81a90e19 0x264c01c87e30f82) (w 0xdcc1c383250c4e 0x34169828105d2 0x9d20f8c32106c6 0x83407d889d0066)))))))) (q (q (q (q (q (q (w 0x7c4060806b077a 0x4042058c3f0bfe 0xc0c55a830707d2 0x15dc06582d30aae) (w 0x5e00b8005001a 0x360a019c6030509 0x23a035c1670a2a 0x245c0a24017802e)) (q (w 0x82c1ac82ec811f 0xfc411888268197 0x5c00682d304d6 0xcfc0c58a2283e3) (w 0x34169898b0502 0x2c8c41a4275802e 0xc5e1058d4485fb 0x1b32190c2b90bd1))) (q (q (w 0x2c3a1d2c3731446 0x2c5c1d241218242 0x160400682d312aa 0xeee00b85570466) (w 0x3447c8b1b0749 0x288c1a5818a877b 0x30409e889d067e 0xb4c13a83bb077a)) (q (w 0x4f2060c017001a 0x62e16989e10242 0x9d61a2835703e1 0xd8c2f4862b0735) (w 0xeee2c0830b0b86 0x20ca1dec0f10315 0x1a5c1c043c98c06 0x4f21c0c60f0eee)))) (q (q (q (w 0x345a1e5c0f301f6 0x27843de83bd877a 0xfb21f4c0050b32 0xbb4066820b0bea) (w 0x34169827502c6 0x22dc5f38032819b 0xfa447680cd110a 0x3042cc8af10b36)) (q (w 0x8cc1504033800a 0x1664106820b027a 0x9d414240cd800a 0xcc06682ed064a) (w 0x166c1f488b705a6 0x304002859915e2 0x27541068e888067 0x142cc8af10066))) (q (q (w 0x9d601785628067 0x1342f480b30b5e 0xf2c2e181db008e 0x7dc3f6858111a2) (w 0x1e9c108845908d2 0x2a2c4048ddd150a 0x1c143b086ed0b42 0x50434986950d72)) (q (w 0x1bc15c85570202 0xeea023c0cf107e 0x1d843768a8b0422 0xb4c34986950d72) (w 0xf340de404d8572 0x30ac0448401016e 0x160444982a10bba 0x3ec1e582330132))))) (q (q (q (q (w 0x6a43d387ed1c66 0x1340a283db034a 0x1bc01980cf008e 0x221447683e90f96) (w 0xb4c2ab8af1107e 0x142cd85990b06 0x105a019c0c1002e 0x13cc2ee85bb0802)) (q (w 0x6dc46888930542 0xc2c151835b034a 0x1bc047404785a6 0x8cc0238580809b) (w 0x2dcc07d83cb019a 0x33c02681a90fda 0x20fc00b82d30aae 0x231406088850b36))) (q (q (w 0xfa43e580330072 0x11e0028599116e 0xbb42ff847f0199 0x32c0f883470c3e) (w 0x23141698557008e 0x166401988b70072 0xe44628131000a 0xcc0028599116e)) (q (w 0x1361188e70808f 0x16042eb89c905cd 0x4f410680d7009a 0xb4c2ab80c50266) (w 0x1360198017001a 0x23e3df80390f81 0xae4308835b1709 0x33c01c80dd0fc6)))) (q (q (q (w 0xd6c279869a819b 0x1e743f088af025a 0x16840d281a9036e 0x33444588ad003e) (w 0xb4c16e8381019e 0x27f43bb86bd0d2e 0x183c3b987610eea 0xe441a40cd811e)) (q (w 0x26bc06681bd9066 0x159c0c5804d019b 0x142cd85990b06 0x13602380330182) (w 0x13409581170199 0x166c2cc85830ace 0x11c01980c1000a 0x13cc4ad8580809b))) (q (q (w 0x11641088e331126 0x202454687e1115e 0xae40d281a9036e 0x222c456801f00de) (w 0x12dc04786030ace 0x1af434b82d305ba 0x183c3b987610eee 0xef200fc1bd135e)) (q (w 0x357c18b40cd809a 0x145c0f8801306b2 0x17fc25484b90c3e 0x7c062847f1562) (w 0x304023804d019a 0x160c2cc859b002e 0x155c1698033000a 0x16043da830a822f)))))) (q (q (w 0x31406b813d0466 0x11c02680cd003e 0x16642cd80170182 0xb4c01980050b06) (w 0x37d20c5c1170aae 0xc8444441f18416 0x18d42d783c90c86 0x175c18589c906c6)) (q (w 0x3416985c30aea 0x1dac49284a90bea 0x145c30787730ec2 0x134066801f0316) (w 0x155c2cc80c10066 0x142cd8583002e 0x285808e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555024665588318212),(2,127558852468917),(4,119860593524869),(5,8191286701821307068551),(6,163),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,127006949171381),(13,56831149707677812535844767440579002384),(15,189339731944718190658513456596302641989177874712567912),(16,436875554885640197),(18,6235476935654773530676),(22,1139534415212847257),(23,1613965),(24,139103321989303),(25,138553968746677),(26,136901479833684),(28,16979255381),(29,14094429491474046320702),(30,1216014785108762639),(31,1261029338288168967),(32,628940642424331268322118254734),(35,127005875413112),(38,127005875413143),(40,126457663250575),(41,1474681),(46,139103723774005),(49,10330415394599735599109),(53,8302021207809422663822),(64,756685561167683716),(66,386605299501656585157741767432309592686596),(71,139102583455768),(72,8486204919017993052181),(73,1139534415481471191),(75,33249297399070480161701920),(80,837764099563708551),(81,869298093518241945),(82,113260906021007),(87,1842030526073356337),(93,1148536114761842854),(95,8191340761509778399382),(96,127006546518197),(97,12886237208),(98,1139534965237276850),(99,67103426624814251081171086),(100,864776898751397949),(101,1139510223473844372),(102,127005875413145),(107,9335070434673412186245),(115,1148557007093506231),(116,810733705034899477),(117,436899745752399889),(118,1004420927289540672),(127,56825896815999337094086801),(136,140204511453359),(137,25994340335139282386731012),(139,127005875413139),(144,1040432131183157383),(148,8523395679932774629508),(154,968354193227153473),(156,29319845686869884097708052),(157,9408979015305954599074),(158,9798992004),(164,702645111263600673),(175,3579091711206761898004),(180,75566055071188231870718099),(182,140202631618623),(185,65287897906426778783719557),(192,626464157919780223449618972817),(193,3579082699059235029000),(197,1144041312771039413),(200,9187491980683735875782),(201,68007870329103000978653317),(203,3837386689776091447334),(211,1512804166774619799569),(222,139102583586856),(242,1035947775090065607),(244,2576128490155799620174094440783916),(245,7464798320405253631381003559247889),(246,4685941425712683999270),(247,16912425044),(248,1139534963693494445),(249,257520847020746148896355549192),(250,140203169399003),(254,1315075283132653581),(255,138548666638360),(260,1135034664614174853),(263,3579082704007507157012),(267,4685936917164583100438),(269,4464580457792821952520),(271,13208364209916567019527),(272,262460819745340580137078677510),(273,1013431976714698909),(279,1044959371585683588),(282,1049431629024125013),(283,1035923583082487942),(284,1035927981531652230),(286,93701159931590116928577577),(291,1013423726082072711),(294,122603667464224),(298,122113314269300151913193504),(299,307041168527758110209454997532),(301,8302021240249378291847),(302,102816216842384),(303,69825901346903),(304,1116972980930379901),(306,136901278269492),(307,123709488152729),(308,2398346968101818671124),(309,102266259734690),(311,96725429056282854917668884),(314,129757540024461),(316,138555109081173),(318,136347495620693),(320,99517749108884),(322,9372022476764087771317),(325,1396149973036703791),(327,463918594066292761),(338,544958097047887892),(339,8781474434586324025489),(341,11806488200064071442464),(344,11806208965891655467037),(353,544751954487240800017577025676),(356,869296994543485073),(357,13023815693936053395461),(358,864788446912544809),(367,8782540869556344792471200375939080),(369,16643981399),(370,1139534415480692820),(381,7896030706402270937174),(382,732925186986868935812146577416),(383,8191322751510859112615),(392,139101106528320),(394,1878035133500973082),(396,8043649714781443809426),(397,16644022392),(398,1139548159376588957),(399,1148557008100040866),(401,869298094659117216),(403,14905446628856040955950),(405,999917328870719671),(408,14942245541958624911366),(410,7895895594564756512854),(412,11363433064927097757716),(416,106113745002641),(420,1139514621251829917),(424,869298643609600157),(432,1477237858623922246),(441,869299743725289634),(443,1148524020670759074),(451,1148522920622260386),(452,140200551743650),(457,10921215642752396894216),(466,7121303500598176759970),(474,2031741),(475,1477237308465479748),(476,12282257558),(479,950348591616016516),(480,11806353092076122742801),(484,11275280424),(485,99516339626118),(486,13691822212),(488,25233924137),(494,12027736550504854511622),(497,17047683198),(499,126458200178887),(501,126457663250566),(503,10920936398134553395236),(505,1139534413534576724),(507,231451358846998),(508,99143871166979901547937796),(509,7674638256168252833927),(511,15053020595190753755202),(513,9372080965826292457557),(514,1585335794821341216),(515,33551491928950896100589612),(516,932334193106534532),(518,4685936901221664497689),(519,29319919473851127208026134),(520,4685936901222134415401),(524,812186592784456873911494688817),(526,1148557009174143191),(530,9408884439714182652111),(532,9187528006182219464851),(536,83023128240212),(538,1067447680156934276),(540,138555109081141),(541,1657381843852976176),(542,108211847831768195266109472),(544,227057674674255),(545,3579082697409967587336),(546,1724939137671037008),(550,139103724535895),(553,1076479072627450006),(554,77077212323189069018562710),(560,12986944728737727643665),(561,8117436690524915531916),(572,15034097808),(573,99517144965267),(576,1148541612990840974),(577,74959046177398833338679416),(578,8191286718314249896081),(582,1148536116573946006),(583,8301967182756507205777),(587,8620331123931000072023342834090050),(590,69521167678161807717236870),(591,1139534415615606868),(607,15495837029652341907482),(609,1148557008301646014),(610,105016045478050),(611,1148538315932745878),(612,31435023104301719850483720),(617,126454038601752),(624,4685936913316963360785),(626,31133049881308641494245398),(645,1139534415614607388),(647,311992929939422362203222278210),(648,7121267460254876278929),(664,1017933926738911410),(669,76473782453554685089693853),(671,12986944728738600034321),(674,9408979010355534790804),(676,126455917625429),(684,8264843959344669401113),(685,9408979025199076122786),(686,120411020517526),(695,8302025743848535466129),(696,33249260505569135985737753),(697,131407277514886),(700,9408839394919399743638),(720,911223011752837758627680165905),(723,4058720581118245281824),(724,2150098843603716468584700197396484),(725,10330424396850718212115),(726,17614096554156082120614521895129235460),(729,37782953658532082238308398),(730,14905446628856040898589),(731,37480722275684918933962796),(743,1720444883556900943),(744,9408979015306290364578),(748,16711581748),(749,131407076245678),(752,89464348038150891455676441),(754,68010268698602297154076817),(757,131407076245671),(758,1445715960773869616),(761,1067465274826399925),(779,7181353014),(780,16711876777),(785,557138307605708095968894828676),(786,1657391190708682832),(791,77078245241768657626071184),(800,227057674805310),(803,77078245408410641609769148),(804,38387453524891684802379814),(806,732894054785826105828969881608),(811,38387195238943407223586848),(812,138550545711189),(813,4685936918816333742112),(814,1787965337157812228),(815,106115489980583),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,1010196854899879905402200621122),(820,36573843402994766265679897),(821,9335065932172423872669),(822,139104932864163),(823,3547445),(824,1860056469454905382),(826,3318029),(828,1842015131635146758),(830,3481873),(831,3514641),(832,3547409),(833,1769972931565568044),(834,29319845619315889687134225),(835,12987079838376621506589),(836,869296994543542434),(837,37480722203628425615786028),(840,3449113),(842,3514649),(843,3547417),(845,544750442702754458628971872340),(846,3318043),(847,3416349),(848,3547421),(849,10920940888539839799313),(851,4685968447862754230310),(852,45640528773177699329056788),(853,3252517),(855,66526963810336),(856,77077507502626044578029774),(857,1130507972356915350),(859,2892073),(862,3547433),(864,14499618272979467206722),(865,1783483730447679532),(866,29319661174411294549549081),(867,1819512527466643500),(868,1842030525603495980),(869,3416373),(871,1261043631469543441),(872,1477224662806372377),(873,1787965337627672585),(876,3547447),(877,14942340130748496445506),(879,140204712665183),(881,106397573658627413568126984),(887,3547457),(888,3252549),(890,3252551),(891,3318085),(893,3318109),(897,1720444884026400827),(898,3481929),(899,4464580493531446640672),(901,1000352270494106844473351020576),(903,14610298737421724516418),(904,9408839395470833492175),(905,1121518367704539289),(907,9408979014756534509774),(908,7674566194725924208775),(909,1535784652907249672),(910,544988887400325145),(911,1540300897656692758),(912,8032705751221024315005588545470493),(914,9408654724793481052317),(915,17614238568165740544017971682778382365),(916,1134987379439861884),(917,1585336894333091919),(918,1139514613868953628),(919,963850593599782998),(926,29319845686888028388589600),(927,4381532852079793546508650368204808),(929,12101532530699741241369),(930,3579091724402780610592),(931,3449191),(933,548888),(936,4685909893919564873760),(937,31435650401707508222795784),(938,7674566190327542120583),(939,684627416702812184),(940,9150346253019401756792),(944,3481969),(945,1008886589873487968),(948,8032705751221024314995692940820509),(951,3449209),(952,136351522136116),(956,657604719426961424),(957,999917878962077875),(958,1148557008100360354),(959,999917328870793351),(960,4685959440663499751504),(961,4422080338314117699579800034803847),(969,1117012568181407864),(971,1148557007093506210),(973,140200014823577),(978,1441187619047702569),(983,7464798320405253933122178592931872),(984,96718751479049957876768785),(989,1035946675980648595),(996,15089828501747556081668),(1000,210021687222375),(1001,28412966733120985450618902),(1003,11806488200064608370720),(1006,84628386433217748785111057),(1007,1116971880478351369),(1013,1639378441399312428),(1017,1657385142991986736),(1019,138001461469350),(1020,972895729965277320),(1021,136903627448473),(1022,8486186890875252695064),(1023,127558516768917),(1025,8486475169637499846793),(1026,58337201673477412225163406),(1027,272379453477272894502632341521),(1030,7895909108658213396501),(1033,1585320401322582033),(1034,7261652348774667935541383610040423),(1035,33249297426066786541158425),(1036,138555109113941),(1037,1139534412461129885),(1038,7121289985950399873177),(1040,3837359667077674434568),(1042,106115422920873),(1048,4464580475937247166496),(1061,29319919473864323226796049),(1066,1657385142521823273),(1067,1657385142991847469),(1068,8302016732800855711828),(1072,1491011),(1079,227057674805342),(1083,1148536115432800416),(1089,311994441502547770308997775426),(1094,8302007728900203085969),(1096,100617462063261),(1098,1585320401322909721),(1100,7047444454062500708488),(1101,100617462005910),(1102,103366241173637),(1103,1477237858892283912),(1105,1116972980930379896),(1107,3579051193653321211912),(1109,257522661221307948269782073352),(1114,31435023104301719850500104),(1127,14905541226988472623148),(1132,767592950577887046731829927991),(1137,13577299091387939422253),(1139,7969700589106596290695),(1146,1697913688528707625),(1147,2892057),(1148,104465887043734),(1149,6678505071188846551193),(1150,549700692145365843807141281937),(1152,3383639),(1154,1148557008301424797),(1155,3383607),(1156,139101174259764),(1157,10921269704093625294886),(1158,2287643980713353723924),(1161,1396185707164590121),(1165,140204712902846),(1167,1265559328744988697),(1168,15436415081),(1169,140204713017564),(1170,3383679),(1171,1261089810957910024),(1172,84122774044756),(1173,1148557008704381135),(1176,106115691282594),(1177,972883632652992648),(1178,140204712886460),(1179,127555966771369),(1180,2629929),(1182,1148557007965921461),(1183,8486204919017993150497),(1184,4685968444013859799072),(1185,4685936918816468107296),(1186,13577348634285194215472),(1187,140204511576257),(1188,140204511518913),(1189,1585320400316006429),(1190,140200014823574),(1191,140200014921878),(1192,3416405),(1193,3579091739247999762464),(1195,3514721),(1198,1860056471401144375),(1199,9150287688079015387221),(1200,1121520016703504534),(1201,140204713017532),(1202,544971293066600480),(1203,12986944727638283395101),(1204,262470492148165804434703892524),(1205,122113314174702019414515744),(1206,2515281262251981731506388558430236),(1207,1139548159779184797),(1208,5903647236803349586055),(1209,139104060145843),(1210,262470492037476332793191841836),(1211,10330361346456203501573),(1213,140200685994137),(1214,4685936901222134317088),(1215,59848580340445931772117127),(1217,15238595941778422620192),(1218,1441256888481480736),(1220,689132662241525788),(1222,12986944727088997072925),(1223,13577272056596035665965),(1224,105015844151461),(1226,1010265461440143036156815343645),(1227,9297843613625530097688),(1228,122113314174702019078783005),(1229,4464580475937112850464),(1231,3383655),(1232,8191327264456335212694),(1234,1148541614534819993),(1235,7969862734086948462728),(1237,53171269989667405922270528087676682269),(1238,139102583701558),(1239,12885893184),(1240,1396185707835744294),(1241,1000352269719158940294329925661),(1242,11806353092076256960529),(1243,3449161),(1244,140204712927415),(1245,31435650392705809076453384),(1246,31435650401713008331194376),(1247,140204713033950),(1248,572008833883758630),(1249,83572547723273),(1252,1139514621721690274),(1253,3449129),(1254,13614165527149926465544),(1255,13614165527149926465572),(1256,1139548158437064861),(1258,100617461989524),(1259,479170743894688358749754958936048268476445),(1260,139102919516317),(1261,1139538264241840292),(1262,1697913690206429209),(1263,628940642424331266672850813070),(1264,100617461899397),(1265,1724931989905834064),(1266,463918594066292758),(1267,84628017354219986402648089),(1268,77078245444448234050519202),(1269,202317321011297),(1271,106114617499808),(1273,29319919527907518889558048),(1274,193520556802080),(1275,9334863232799689334808),(1276,138553498271829),(1278,3514697),(1279,1860056472072544343),(1280,31435023104310517017395208),(1281,3578983638010448625672),(1282,1022571721747150195295640870967),(1283,106114684567709),(1285,1121522757898338328),(1286,1860056472005124151),(1287,10330613552982870114321),(1288,4686017987458655330359),(1289,1531305793096949828),(1290,103366375415972),(1291,1148557008636985518),(1292,1477234008789426184),(1293,1477234008789426201),(1295,4464580496829645774873),(1296,1585389670891126816),(1297,869298644079460514),(1298,851279847053607069),(1299,3023201),(1300,32644834489262066062721056),(1301,103366375415941),(1302,15237582609869884022809),(1303,71333560125763489279221905),(1304,3578983638010448519188),(1305,1002816059063645395572853194758),(1306,38387859353240413074169888),(1308,29319845686869884097691656),(1309,21103644591356310488466182758950354988),(1310,864776896871931929),(1311,14647012062339038109700),(1313,257506036793998641153001570312),(1314,702640713217089569),(1316,9371765736939972976680),(1317,131407076188334),(1318,10330424401798990340103),(1319,2629913),(1320,19647258394216945212899348),(1321,140204713033918),(1323,6715317457704702353462),(1324,7342659925882862485639),(1325,1261030437799796758),(1327,1148555359906676919),(1328,33249260505569136455524390),(1330,7121298999747462709423),(1331,16912449589),(1332,136904768675993),(1333,67707446749699107198189704),(1334,972865490711134341),(1335,12885426229),(1336,17046683701),(1337,14362001461),(1338,812137028449373353370882539590),(1339,1512804168423887241233),(1340,123709487513684),(1341,720660062951104521),(1342,99517748904069),(1343,1148557008100139191),(1344,79170474549257),(1347,104465887019161),(1348,1771072099553707761684),(1350,1333091880732508185),(1351,7121298995897762578577),(1352,6715317487940734992405),(1353,69520355926840925008314536),(1354,1076464776828543126),(1355,9408978994412616171680),(1356,9408708775684919787665),(1357,16711950551),(1358,139100369068205),(1359,210015244574814),(1360,972895731105652807),(1361,33249297399054536035139616),(1362,1139530566855147724),(1363,139103254085719),(1364,66497856833787026402869393),(1365,138553900974165),(1367,1013430327178879174),(1369,9150553435095270719608),(1371,2040039),(1372,58337349278960148035158152),(1374,74960337616136971368841336),(1378,126457864577158),(1379,8744252144078855471142),(1380,69521019978091384634785926),(1381,572014333119815728),(1382,1612380483202383975),(1383,1139531663682060445),(1385,1013428677844271264),(1386,1720444883154198590),(1387,8302021240249377882269),(1388,16711999704),(1389,1139510222534189209),(1390,106115020112017),(1391,106115489874065),(1393,1335320),(1396,9224227824150620029085),(1397,1148524020133937318),(1398,103366240837765),(1399,16912449657),(1400,2064505),(1403,126452360929364),(1405,9334921795541790883988),(1406,855771900198109279),(1407,124807187701924),(1408,2576128492272046993798201755557932),(1409,124806717800596),(1410,140204712763580),(1414,824256598411124871),(1415,1040432131183132807),(1418,9298023808193663434908),(1419,131403921899695),(1421,100617462079638),(1424,9408852906269715611798),(1426,13577375654783514107952),(1427,1148555356684542047),(1428,1657391190507003945),(1431,9408663735841026490518),(1432,66497856797758229383905413),(1433,864788446912512165),(1434,684626311486185496),(1435,972878135564640392),(1436,9408978992213727289506),(1437,1134986279256465449),(1438,79170474745897),(1439,6494006103054195196039),(1440,1013416030843011234),(1441,85772108734599),(1442,104465887043719),(1443,1139516821281816738),(1444,1139540462862303411),(1445,864770297587703849),(1448,140200014921881),(1449,140200014946457),(1450,138004548583588),(1453,1130522268155822230),(1455,61151627840759840220136887035445510176),(1457,76471679389621193062719633),(1458,8782540868951955669640180626825224),(1459,119860593524820),(1461,1441187618913329184),(1463,10330307299411780313096),(1464,3023129),(1465,118209647976595),(1466,9150454357554480742416),(1467,1396149973036507155),(1468,118210453495986),(1469,118210453495989),(1470,88514981232656),(1473,77078356169944824760729720),(1475,10921089541962830520356),(1476,42041906434595767819830522822932168736),(1477,140204712845505),(1478,13577299091389214629929),(1479,2109610787560103620623638798213128),(1480,1117015317564457080),(1481,74961370777936233655091320),(1482,14942159953224739758086),(1486,1585320400853245984),(1488,4685896368825487982624),(1489,972895730905170070),(1490,1117010915222388856),(1493,1139542110049312935),(1494,1139548159779242141),(1495,10330559509787811454981),(1496,138550679609398),(1497,869298644079050780),(1498,140204712583263),(1500,140204712845487),(1501,1135029716073300092),(1502,76773910835514902993420304),(1503,4685909891719199383577),(1504,475422778704764485921533329460),(1506,1139516820879220900),(1507,168797668150216573936684183442075429158916),(1508,6653437518339196800118881595228166),(1509,9335043396581295685780),(1510,9408979015304142626978),(1515,1261030437799796756),(1518,968378385771675814),(1519,1720444883154100286),(1522,257511175503540295367743766536),(1524,1724914395572043808),(1526,1445673074249859080),(1527,9335169515514481582200),(1530,8781690634858913194150),(1532,7084410015749225414812),(1533,999917878961684551),(1534,122408425186410819356295234),(1535,119688342092277903713206338),(1536,122609975935060),(1541,138000857333908),(1543,29319919473846178935898120),(1544,9297978721614351212598),(1545,8523368657784918950023),(1546,106115019472912),(1551,2109625634075198725154377962881032),(1552,1148555359369806030),(1553,1148557008637247694),(1558,1148555359906619582),(1559,1148555359906619455),(1561,116011228913814),(1562,7674638256168252850309),(1563,1013430876934627488),(1565,9335092938925975871650),(1568,16711868569),(1569,193520556818524),(1571,1585320401456799761),(1572,292766962805800977),(1573,4685941425714630213670),(1574,16711950489),(1577,1265571975410614320),(1580,8191327264458147291289),(1582,139104999669933),(1583,7969808679346279424133),(1584,227056064118871),(1585,7969961814377993674887),(1586,13577290084191100600337),(1587,8486475169637499846790),(1588,123314344747336099095494722),(1589,118757524643975),(1592,1661881594988331040),(1593,33249297399069380650074144),(1594,139104999809181),(1595,7969961801733610020999),(1596,126455112474729),(1597,972865490711117959),(1598,972895727750684820),(1599,9334921799940239065116),(1601,103366241132692),(1602,1914090321752105008),(1603,6198813158030546354216),(1606,5903665252851260727429),(1608,6457112614906776092808),(1612,8486358058452854882472),(1615,1148539963723497629),(1616,99517748977797),(1617,106115020243117),(1618,7121298999747663904913),(1620,1477237856945774609),(1621,227054990180374),(1622,89464975227449398050234376),(1623,3837386685927330594824),(1626,138551350698048),(1634,463918594536169494),(1635,1148539962515521686),(1636,815235655193903188),(1637,11806353092076257116189),(1638,3080313),(1639,103366241099924),(1641,972883632652992660),(1642,1148557007965921437),(1643,140203706294462),(1644,1697904892972556313),(1646,13577290084189959888913),(1648,1139548159443837116),(1649,1661864000654540832),(1651,9371990951566763212966),(1654,972895731106570390),(1656,761192459732680849),(1657,2109625643747453944900888922734621),(1659,1720444883556638775),(1660,999917878962176135),(1661,8191327264457945718919),(1662,999917878962151559),(1663,707149264137011284),(1664,1040453574143393927),(1667,1139534415682797725),(1668,2039977),(1671,139102986592444),(1673,11806208975238779346969),(1674,127006747828393),(1675,100617461874836),(1676,11806488200064943972400),(1677,1657385142991724561),(1682,1720444884026400823),(1684,38387453493361538668937248),(1685,170434436251703),(1686,10921224649951651635208),(1688,1121515609998917656),(1690,1657454961980211248),(1699,16040902799),(1700,1540300898059345942),(1702,1139511323186667673),(1703,4464580457792821968916),(1704,572017632728588375),(1705,10330613552982870097937),(1706,1400679964231917606),(1707,116010624778388),(1709,6004316231097827095129925926305796),(1710,139102919237789),(1713,7121267469051774681250),(1714,1396149423549374502),(1718,188023401275414),(1720,67103426624814251550908551),(1721,7969961813278951940243),(1724,4058752127205888016406),(1725,7464233776522854857858349510787138),(1727,999917878961578119),(1732,1585320401457225760),(1737,1134986279256858705),(1739,1013431426018943123),(1741,262470492037476332790507159556),(1742,9408978983965645013016),(1743,5608377720134768689176),(1744,10201538584),(1745,1860047126223708198),(1747,85765463941141),(1750,116010960257179),(1751,67103352950413652806238343),(1753,864795044384989340),(1754,119687567288493311217205314),(1759,544992733677674534),(1761,869295345343234198),(1763,89464348038150891925479432),(1764,1396172513494884393),(1768,1540282755446136851),(1769,10920940892388331790341),(1771,257520847020840731086673985561),(1774,10920940892388331913241),(1775,4665489063924366846413394807013524),(1776,1697914241036107814),(1777,126457663250599),(1781,11363487112520941248532),(1783,1585336894333091927),(1784,1720444882952634415),(1785,1720444882952609847),(1787,7305658333200229924999),(1790,1121496371297116214),(1793,1148555358832697527),(1794,108202919607636518030991401),(1797,1396163717401862163),(1798,13577290084189959888937),(1799,8486367034860347514944),(1802,14905446628856175190060),(1805,1035947774888738918),(1806,9408708777335999340706),(1807,9408708771837098868896),(1808,9408978994411341062297),(1810,1585320401457127441),(1812,981897982156013608),(1814,1148557008301367458),(1818,5756032705080064180249),(1823,9408875427564709216406),(1825,140202632265839),(1826,9408839371278020509846),(1827,88520953921552),(1829,103366375415977),(1830,6494042131851214160008),(1831,105015642783906),(1835,9335178522162302927010),(1836,6678405983748827086872),(1837,815244451555385360),(1839,9371648620262064889941),(1841,13577272069241694453807),(1845,761196308224704647),(1846,1139534413736255650),(1847,257522660298858163390787141640),(1849,1008906931979452512),(1850,15089819494548301324294),(1851,56825896815999337094086789),(1855,13577375654783513796655),(1856,1661864000788856880),(1862,9150287705672744869909),(1864,33249297399069378502459409),(1865,9371648634557662142485),(1866,6752210975541687255068),(1867,8264843990133075779605),(1869,235304012013662),(1872,9408965499558397722799),(1885,1008928926910218396),(1887,3579091711206292094993),(1891,1261021641035644935),(1892,77078245408419437501218966),(1893,761166618121920597),(1895,1035927981732978822),(1898,194070715285591),(1899,1657439573716615272),(1900,69825901371479),(1903,1441205211435089937),(1904,436900845264027665),(1911,33249445004549917436936224),(1916,136904231796888),(1917,1148557006153965730),(1918,9408979025751449280674),(1919,140204712779966),(1921,9334921799391356666016),(1925,14508622639542324716273681),(1926,1139516820879065233),(1927,32039855016569794759639046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x270c12182b91695 0x27c23880b48543 0x272444e813c816b 0xa142c082310466) (w 0xb4c0198017001a 0xbb2142c1170aae 0x4f427c820d0796 0x8c411989c91cae)) (q (w 0x12e45ad84530b02 0x340c58401050a 0x134066801f018a 0x166c00b80c1008e) (w 0xcc00285830b32 0x62e08b855705a6 0x8cc2c0864b0615 0x31429480d7027a))) (q (q (w 0x11c02680cd003e 0x16642cd80170182 0xb4c01980050b06 0x8c60c581170aae) (w 0xe1c06b80fd0195 0x12e4261892b12de 0x62c30d8231094e 0x33400f80c5022e)) (q (w 0x3040198047009a 0x16642cd800d002e 0x155c16980050b06 0x5e30488c6800b) (w 0x7e2c88595107d 0x22dc019c27d1189 0x22dc01c88c4808f 0x30630588b6809b)))) (q (q (q (w 0x3160e8834f1e05 0x9741678297018d 0x33606d8b6e818f 0x4f208bc11b12e1) (w 0xbbc10682e905ae 0x72c2588b368237 0x8c6301827c8317 0x1c4a119c12505f5)) (q (w 0x3461d427d8a4a 0xb3e0e7848e850b 0x1c4212dc47d04b5 0xde41d242fb8a52) (w 0xc86279866a862f 0x21621a3c52f08a9 0x168c2db438188e2 0xeee0068e44874b))) (q (q (w 0x27fa1dec1c111f9 0x186c4e843db8b0e 0xfb62c785e087d3 0x32ba161c1d90585) (w 0x70434d43f18b0e 0xa2e1b8828a8827 0x377a1b8c1b50d09 0x178c20c441799da)) (q (w 0x11560d889d68833 0x88a247c23b0b41 0xe1a111c4eb0a2a 0x2409e4387801a) (w 0x14960b381630943 0x155c68a8207045d 0x22c42c68832845f 0x15de12c8b148aeb))))) (q (q (q (q (w 0x5140a181071ce9 0x199473a85aa8aff 0x15fe2bf806500be 0x10a653484af0851) (w 0x6a41b58be91a49 0x16861a683ac8b03 0x29b40ac804b0c45 0x47c13384ad0396)) (q (w 0x168e01c88b084cf 0x15322d5c6d30d85 0x22fa2dbc4710a2e 0x7940c845c18b46) (w 0x64670d85170a96 0x796458835b0a91 0x17d42dc84ab0321 0x24c0f28bad0c76))) (q (q (w 0x6462e084f30956 0x236c0f2c6031161 0x6fc05f41918322 0x154a2a4c5270a2f) (w 0x161c76542fb85f6 0x8bc32c45d591ca 0x23742ce85570412 0x231c45c88410baa)) (q (w 0x167425586188b3b 0xaf43eb459d9082 0x2adc46e45d58366 0x162410c81ec8baf) (w 0xa3c54d88c68bbb 0x175c2ce8c4d0f9a 0x393c4488b428bc3 0x2c6c18382371a2e)))) (q (q (q (w 0xb4c411810111f2 0xa9c3d445e3800a 0x2c5c15482b70422 0x28941228241110e) (w 0xba43f781f71766 0x50406780dd13aa 0x35b4480868d0d6a 0x1446e858f0bc6)) (q (w 0x8ec411826505a6 0x167403785e110e6 0x12ac4638c4d0f9a 0x185445c860b1172) (w 0xa9e2c48b248483 0x16762cd855711b1 0x167446e45a38b46 0x124c6b688330b46))) (q (q (w 0x124e08586010922 0x23c22cec2db150d 0x9044698ed916a2 0x178612088188b47) (w 0x178e07c80f10e51 0x8c22ffc5951081 0x141410b45d78bae 0xa3c42042178216)) (q (w 0xf540cb46118bae 0x21042eb82190bfe 0x188e08089e4832f 0x54407b8cf30fdd) (w 0x1b43d481c70c46 0x17fc2348a0300b6 0x86430887cd07aa 0x234c42086590bae)))))) (q (q (q (q (q (w 0x9ec06345d78bc2 0x25ec64f83ad0c42 0x7241c1865115ba 0x141447885d7110e) (w 0x18443e6819709fa 0x178446988230cb2 0x18842938650818f 0x286c2d187cc832f)) (q (w 0x210411887230e0a 0x178446980c710e6 0x4044a745a387aa 0x31c43985a31ada) (w 0x182c13282d311e2 0x168e06388730462 0x9942d1800511b9 0x31c43982310c16))) (q (q (w 0x166476c88dc818f 0x8c42f088d3018e 0x31c3098230818f 0x155c104822e818f) (w 0x9942c1858711ba 0x31c30580250462 0x1cc39440c791ca 0x71c08b420980f2)) (q (w 0x31c3fd88c6822f 0x99657788ed1172 0x2c822ccc0290e51 0x168e256811908fe) (w 0x1af446e8b3b1b8d 0x6bc2a0874115b2 0x21cc3d48d9309fa 0x318c03987ef1afe)))) (q (q (q (w 0x56407b85e300b6 0x234c132884102aa 0x29a42c184af0482 0x31c4638aef11da) (w 0x31c463811f1172 0x16646ab45d79172 0x16662518d7f08fe 0x12946ab8b3b0725)) (q (w 0x26f43a083cf0d7a 0x9944208d930a82 0x160c12088d3034a 0x166427e805b14d2) (w 0x12bc2eb814b029a 0x53645c80c7118e 0x52c0a684290411 0x175c45c80c7118e))) (q (q (w 0xf141d2414b91da 0x2dac15884890652 0x1d0439b86ef12a2 0x28a463985430b92) (w 0x2b6446e82b908d2 0x12bc0d281df110e 0x13642c180c7118e 0x25a0a6c24111a6)) (q (w 0x13f446e8b3b0c9a 0xf3c35e84a715b2 0x1b42a189bb0e82 0x13640a687a91b26) (w 0x55c06780f70fde 0x175c0d282651082 0x160c12088d3095e 0x22e406388c714d2))))) (q (q (q (q (w 0x231c476814b023e 0x25e57788b9018e 0x255c56a8bdf08a9 0x1dac3ba86ef124a) (w 0x21841b5860f0eee 0x181c063414b85e2 0x14e459385ee829b 0x1dcc3b0877512ae)) (q (w 0x99610c86a68413 0x1cf21c9cb171931 0xcde0d8833709be 0x1dc2214c36b1995) (w 0xbc14444558bb2 0x116e22d85408b33 0x21320b9c0f502e5 0xda4330445588aa))) (q (q (w 0xa1e14384348b93 0x14221ac1071d8d 0x180c456405188a2 0x11d4224800a88a3) (w 0x1cc05c80b10856 0x203c56e400b8132 0x112630388ac8857 0x23e223ac34f0759)) (q (w 0x246a119c9e10466 0x288c22a45d79df6 0x178641284548bb3 0x9922f1c34f08a9) (w 0x288c64145ff86d6 0x1c1a308c37f1262 0x1b8c3b4462388d2 0x183c3ba89fd12ae)))) (q (q (q (w 0x188631086508c4f 0x296a18ac36f0629 0x1ddc06c8697147e 0x6ac31383d1054a) (w 0x3bec32340d980de 0xa96006861b0f2e 0x1152315c4d91171 0x7341d84005800a)) (q (w 0xe40a646318592 0x45608a813c829b 0x191e46380c71171 0x191a325c52303e9) (w 0x182c457464d8c12 0x22bc01c89f88cb3 0x8e614d82388cc3 0x191a332c60b1065))) (q (q (w 0x31ec09e466b8c0e 0x4cc095813c8d0b 0x1ae630188ba8d37 0x1f3235fc6030fc1) (w 0x137c3f046cd812e 0x180c45746e389ae 0x1be66c4896c8de7 0x2192382caa71179)) (q (w 0x182c22a470d9762 0x1c4e02a81a08e23 0x16b22f6c5ed0745 0xc9c38545ad81be) (w 0xd43df43278556 0x2fe29380be8e17 0x20ca049c4ab0125 0x90446947158c0e))))))) (q (q (q (q (q (q (w 0x952394c6090e47 0x11cc2aa473397fa 0x1cf60978c128aab 0x13f4282894710e9) (w 0x1da62398e288e93 0x1dc63f080390fc5 0x1ed61ef852b0951 0x22d23dec5af12c5)) (q (w 0x1cfc080840f1542 0x13d45b3440f80de 0x13cc2b7473f89da 0x5cc03983be8adf) (w 0x4540aa415382a6 0xefe15e884a822b 0xf5e08783d70929 0x1c8a24ac9251a49))) (q (q (w 0x22bc01c87cd8c0e 0x4d45524801917a 0x13bc004800f0026 0x202663b813c8013) (w 0xc6409e80450331 0x47c53687f91ae6 0x47c5d147f98392 0x35cc57686849033)) (q (w 0x7544d380f7069a 0x2a6470e8a8e8d0b 0x1c660e387189047 0x452174c2e908a9) (w 0x4560e38c6b18be 0x3dc62f8c7b0269 0x74c22a84af1ae6 0x2741c8819e826b)))) (q (q (q (w 0x1c9451280fe904b 0x3fe0798163104a 0x20940c280890e49 0x3e00784a0904f) (w 0x12862788d9709d6 0x1552007c013001d 0x2234007401383b6 0x4e0ed801315ae)) (q (w 0x14940c3808708ed 0x172c69441878006 0x29345ce8d9a83b7 0xe443d4477975e) (w 0x14a44df44eb90f2 0x359412b44f18ba6 0x174e38a88408aab 0x20a62da81071465))) (q (q (w 0xfde178886107ee 0x20f627e83631235 0x3a422c4950dc9 0x2c1431b84c18982) (w 0x13d400748478c36 0x1a540a0484989da 0x23dc40946d78dae 0x181c458484b9aa6)) (q (w 0x213e0d48e34909b 0x17221f7c21907dd 0xd3422a45c986ca 0xe4303884090a3) (w 0x2a6c41a48539066 0x144c0fa485390a6 0x278c54f41f5956e 0x6941548c728a27))))) (q (q (q (q (w 0x11541a784750756 0x171432183630c16 0x11a42c387151082 0x20e442988371066) (w 0x15fc41543ab956e 0x14dc3b38b790d2e 0x173c54f85e718d2 0x18dc31d85f70b5e)) (q (w 0x132c26c87d506aa 0x171441d882f0756 0x11a42c387151082 0x20d425787b31066) (w 0x20e442988371db2 0x31fc31d43ab956e 0x1f522bfc4cb09b2 0x204c0d587950682))) (q (q (w 0x179c2d7857f0a86 0x1e243c5876112ae 0x12bc41987b30756 0x3b642c38469106a) (w 0x2adc41c85c50fea 0x1c544208853106e 0xa941a787108757 0x2adc41987151082)) (q (w 0x2ba2152c3ab1086 0xd361a682d506ea 0x20fa152c2a50c29 0xeae15283758c06) (w 0x20ca2bfc11f19a5 0x227422a43ab8756 0x216629784848e23 0x50603280df0281)))) (q (q (q (w 0x216e1528605107d 0x1eca42ec3c9107d 0x12543b54863836e 0x20fc63c860e892b) (w 0x129c02b849c911b 0x15e0928c591342 0x20d224ec50308b5 0x3dc22a4503829a)) (q (w 0x224e47c845481ef 0x12bc3dd8153082d 0x1f543ca87b3023e 0x6940d881b9036e) (w 0xa944168ab70fea 0x102c29186b082a7 0xb5e16b8454882f 0x2c60cf84c50161))) (q (q (w 0x1152358c46f066d 0x314226489d9456 0xea2450c48b0e0a 0xbcc1b189331216) (w 0x352425986450202 0x72445080c50a0a 0xd3c405848b0c1a 0xeba322c60300a6)) (q (w 0x1c140d285531dae 0x50c27e83630c7e 0x42c24882f71a92 0x191404784b700de) (w 0x1a5c36c848b0c1a 0x249448087770d7a 0x183c3b987610ed6 0x3aea248c053069e)))))) (q (q (q (q (q (w 0x246c2dc873f093e 0x3bec49e89631dfe 0x14c1a784911176 0x14a1a7c6031016) (w 0x14e1a783c9050a 0xa160d480db04dd 0x146c4ec83810aa1 0xd3e0b7850b039e)) (q (w 0x22c55b8719096d 0x147c12f800f1162 0x12461c088ad09fa 0x142c0e783810aa2) (w 0xd6c48288bb02de 0x11546ae8455069e 0xd3c1e58412869f 0x5bc285845506b6))) (q (q (w 0x146c24888ba869f 0x73c11185510a42 0x22c2111c16f0a16 0xd8c2268865198a) (w 0x67c4568101025a 0xe040b389d900d6 0x73c04c82230a8e 0x2c2035c34f05ba)) (q (w 0x61c1a48027013a 0x5a409e8bad010e 0x151c1c085250c3a 0x73c405847308e2) (w 0x1ae035816f0a16 0x73c0b7850b0aa1 0x97c458406b80d6 0x146c45d88ad089a)))) (q (q (q (w 0xb7403584fd0a42 0xe042b7406b869e 0x1ac2a7806b0a2a 0x1ae0b781cf0a16) (w 0x1152058ca3d1a9d 0x80422a416986ae 0x8061738454833f 0x1152111c2eb08a9)) (q (w 0xd2c22a42e7867e 0xbb6176845485d7 0x1152177c2ef08a9 0x3cc22a40fb81f6) (w 0x3c6078845481e7 0x115207cc0f908a9 0xb4c22a4205840a 0xcfe16e835e85a7))) (q (q (w 0x115216ac2d508a9 0x81c22a4345868a 0x82e1058454840f 0x1152106c20d08a9) (w 0xd6422a434b86b6 0xd5e50a8454869f 0x11521accd1708a9 0x275422a435b944a)) (q (w 0x113654b845486bf 0x1152248caed08a9 0x2a7422a44b796a6 0xa0614084548a2b) (w 0x115228fc9c908a9 0x2af422a45259672 0x153e59784548a8f 0x11522a9cb1b08a9))))) (q (q (q (q (w 0x2bfc22a456f94fa 0x191658184548c7f 0x115238ccb7308a9 0x2d8c22a48a195f6) (w 0x230e5e28454916b 0x115246ccb7b08a9 0x2ecc22a48eb927a 0x23de5e5845491e7)) (q (w 0x115247ccbab08a9 0x25bc22a48fd982a 0x240e56e845491ff 0x1152482cb4508a9) (w 0x333c22a48919122 0xc6618c84549217 0x1152487cca108a9 0x11ec22a49119992))) (q (q (w 0x24566ae845488f7 0x115248bcd7308a9 0x278422a491998be 0x24b616e8db2923b) (w 0x1152497cd4d08a9 0xb74074489b9136 0x24ce72c845481d3 0x115249dcd1508a9)) (q (w 0x392c22a47258e4a 0x251e70f8454927b 0x11524aace5b08a9 0x151422a48fb91f6) (w 0x256656d84548a8b 0x11524adce2d08a9 0x24dc22a431f863e 0x25be16e8bf8926f)))) (q (q (q (w 0x115216ec2dd13ed 0x156c22a49719572 0x25e672b84548ab7 0x11522f9c5f308a9) (w 0x31422a4317862e 0x35e06b8454818b 0x1152117c22f08a9 0xf2c22a40cb8196)) (q (w 0x46e08d84548797 0x11520f8c1f108a9 0x25c22a45a18b42 0x26066058454812f) (w 0x1152119c23308a9 0x10ac22a46cd8d9a 0x184630884548857 0x115223ac47508a9))) (q (q (w 0x1a1422a47f98ff2 0x208e41184548d0b 0x115208ac11508a9 0x209c22a40ff81fe) (w 0x261e6518454904f 0x22c21a6c34d08a9 0x1a2222ac8b7156e 0x49c39745e18bc2)) (q (w 0x244c2d4498b825a 0x211c32845a985f2 0x232430d8efb1dfe 0x294c4644913901e) (w 0xbe24c9c5c30b8a 0xaa440b42f98dae 0x2adc45f85890762 0xbd41b785a88daf)))))))) (q (q (q (q (q (q (q (w 0x35540fdc1fb03f2 0x29dc3cf45a98b8a 0x4dc0e181cd101a 0x69455b88bf0432) (w 0x223c46085a8902f 0x2adc45f85890432 0x193c2e186d68b53 0x1824463861b1df6)) (q (w 0x203c40b85a91192 0x16a655b88bf0432 0xbd41b189930dad 0xfb440b86b5120e) (w 0x16a455b88bf0432 0x342441a42f5802e 0x313446245a985ea 0xd6c55487248daf))) (q (q (w 0xb541a282ec902f 0x209c412835a868b 0xcbc1b18892904b 0x209e15c8b6b0742) (w 0x264e10c858d1b7d 0xfce1b1836b07e5 0xfce1f9805310f1 0x127e495849f1269)) (q (w 0x11524cec0f905dd 0x31a4d0ca9f0c02 0x1dec11140c78072 0x269e0f089189347) (w 0x381217dc51905f5 0x23d44cf83631c86 0x1afc3f648f58ed6 0x56407783349353)))) (q (q (q (w 0x3dc1ac40ef82aa 0x271e1b5865a938b 0xd224e4cd091189 0x18cc31a88490222) (w 0x6e455143498c36 0x182c69849d1857a 0x6fc35887e293a7 0x20d40e3879f056e)) (q (w 0x22f40e4887b1392 0x1e6c46446b18dae 0x84410c85c510ce 0x272c3b082fd171a) (w 0xcbc1e086e90dd6 0x6fc3f181c910f6 0x1b455b88bf0b1e 0x1e7c23589c9106a))) (q (q (w 0x231436b88bd038e 0x219c2ad88c88783 0xbf45c682190b8a 0x1ba437589cb0ec2) (w 0x20d455b88bf101e 0x8641ab88668f37 0x20d412282fd03ee 0x108c14883a485fb)) (q (w 0x1d9c05680ab0be2 0xbf435d86bd0cfe 0xe8c158830f064a 0x2adc45f879b136a) (w 0xa464638835056e 0x22b41b184d90cb5 0x11ac1e08290856f 0x2adc45f858f00da))))) (q (q (q (q (w 0x20d436b88bd118a 0x72443d81a51392 0x71c3cf81bf0fc6 0x17145c642918d62) (w 0x1af4696830885fb 0x274408e876706c6 0x2adc45f85c5171a 0x272441a806d118a)) (q (w 0xc3e36b88bd08d6 0x3d428b8d710e5d 0xcd43f184fd02a2 0xc244138a9f05b2) (w 0x1bbc49283050b3a 0x4743b3875b06c6 0x11a42e28b8d1546 0x2adc45f830f0f3e))) (q (q (w 0xa4441a86d7117a 0x20d415c88c51392 0x274c07740f59392 0x6e43f1879f023a) (w 0x22f409b80f50362 0x3be46282910dae 0x285a07ac38f14a5 0x4741c7894d053e)) (q (w 0x3bc46480f5156e 0x368c3ad40ef918a 0x1b5c45e885501eb 0x219c55b88bf0432) (w 0x20d415c88c501de 0x1ef42f8430f9392 0x1b943d28469064a 0x372436a89070ec2)))) (q (q (q (w 0xc3c2e18a5306c6 0x22f455b88bf0572 0x219c4e488350dae 0x7b446288c901de) (w 0x22fc07788670432 0x272441a88c5156e 0x2adc45f858f002e 0x3be4e48835118a)) (q (w 0x332c15582b11475 0xadc54341ed8362 0xb4c46487e30362 0x22fc407855b125e) (w 0x3bc36b88bd156e 0xade22488c7118a 0x294c4b183910a3d 0x28a446485c30b5e))) (q (q (w 0x3bc40789c718e6 0x231455b88bf0b12 0x11a44e488350572 0xadc4338449118e) (w 0x6c426c86d7117a 0x2322187c6d7117a 0x1d9c4d88e0d0f7a 0xfbc35a86bd120e)) (q (w 0x3bc1a5895903ee 0x1b5c45e84690b12 0x20d410c8449118e 0x219c4628ab7117e) (w 0x22b2077c9c9056e 0x3be07787e3061e 0x145414a825d04d5 0x11d42f1842b0766)))))) (q (q (q (q (q (w 0x21ec14889c9101e 0xaec74840ef81de 0x3bc22488c68523 0x40457e40ef94e6) (w 0xade4c0862e852b 0x3ba119c3630465 0x165c06c430f88a2 0xcd61568e6281b3)) (q (w 0x29621e0c4d10e4d 0x2dc46a9405580aa 0xfbe15d846f0be2 0xb82211c68b0be1) (w 0x1a7c3658177003a 0x11640e7854c803b 0x11a469441778f2a 0x12ac12f88348857))) (q (q (w 0x116630588928893 0x4c441a446b9066 0x88228bc833018e 0x10e324856b0086) (w 0x10a110c1b70855 0x1e1c3a385c51076 0xd5a021c2f1153e 0x147c135842b8416)) (q (w 0x1fd4186860b0aa6 0xc9431d455b9066 0x39fc15785af0736 0x11ac1b1855b0086) (w 0x1d843c686ef0a2e 0xeac4168a9f0f12 0x1162021c7151082 0x9dc1cd83630262)))) (q (q (q (w 0x171402182b50bd2 0x1d843c686ef106a 0xeac4168a9f0f12 0x10e38a8833018e) (w 0x31c41a8c410f65 0x1714110446b9066 0x6a41fb8d128443 0x20ec22480130faa)) (q (w 0x1b645bb86970f0e 0x87423585d50f2a 0x20fc31e8a491896 0x10c41588350792) (w 0x20b454f878d0dde 0x1c5441980c70756 0x4c11088368027 0x18f40218a4908d6))) (q (q (w 0xeac41683c9107e 0x159c49040138e2a 0x16e471440138026 0x6f449185290a46) (w 0x210c3fa85d30efa 0x2adc42e40138026 0x6f61b68df08087 0x87604380fb0319)) (q (w 0x4c41c8ab706e9 0x11a431240139066 0xfde22e85e68443 0x1126039812302a1) (w 0xcc400c80a900e1 0xf143398489113e 0x1a0c36384d5173a 0x1fcc2d982731af6))))) (q (q (q (q (w 0x255c3b0821f0442 0x1dcc4a8899f13fa 0x22343b6876b0eea 0x161c417883b107e) (w 0x20cc23488390b8a 0x321c67d8e288033 0x1ecc3ea84af04fa 0x271c0a981b70362)) (q (w 0x1b241d28c69082a 0x20b4419882f1076 0x1c62e98629054a 0xad413b8e810fe5) (w 0x20b42e2858700e2 0x19043ad4071854a 0x292403885e70153 0x20ac00c82a5105a))) (q (q (w 0x20e42e285870c7a 0x218c2f6401988d2 0x224c40a832d095e 0x1fd413682b51c9e) (w 0x267c152882d0262 0x54a038c5e70eb6 0xf145ce8489019e 0x1b244ba8c690443)) (q (w 0x1d944a8895700e2 0x20bc41d85e70eba 0x1c641984690b0e 0x116202bc4af00ad) (w 0x1b24634865b06c6 0x6dc419882f1076 0x1fca13ec2a5105a 0x9f415a827719c6)))) (q (q (q (w 0x1c402b87b3036e 0x17142c382a5105a 0x6600c81311072 0x20cc280850706ea) (w 0x96c1f5405789fa 0x2922038c4ab155e 0x190412dc363102a 0x9f62e2863d133e)) (q (w 0x346c3ca81cf0bc9 0x1c4714827d0eb6 0x17142c384fd086e 0xa9441684ab1072) (w 0x15342db876884fb 0x13f428681cf0976 0x1a0c39888370916 0x17bc2f3879504e6))) (q (q (w 0x20dc255883b1a36 0x2a2139c2a5105a 0x18f43ad899f04b6 0xa9441684ab0b8a) (w 0x346c0bb827284b7 0x12ac416827d04b6 0x15c41b885d054a 0x17142c3801309fa)) (q (w 0x38a202bc0431072 0x152c239847100e2 0x12ac4168d1b0f2a 0x1d84301883f054a) (w 0x161c41986430f12 0x2362038c8390b8a 0xd9c415882d10b6 0x882038c07106de))))))) (q (q (q (q (q (q (w 0x1d844ab8d7b09aa 0x1e143c4878b12a2 0x174c41686290e06 0x1404283885d054a) (w 0x20bc038883708d2 0x17142c384fd1066 0x2a43f940719072 0xa94416836d055e)) (q (w 0xdd4110c5c50b0e 0x17ba139c8391066 0x96c1578d1b02ee 0x217415284ab105a) (w 0x20e42e2858709fa 0x1c402b8273106e 0x17ba021c0130086 0x1df42e94057855e))) (q (q (w 0x4c27e80431086 0x4e41985030fea 0x10e419885306e9 0x12a2038c20d05d9) (w 0x22520bbc47f0256 0x170c3d985e7144e 0x26fc4908c410b5e 0xf2441f8ab712c6)) (q (w 0xd2c714852908d2 0x4c26584ed09ea 0x20d44208043106e 0x20b44198715018e) (w 0x14b4611425b8756 0x2adc32584f90802 0x20d442080430026 0x96c4198715018e)))) (q (q (q (w 0x96e332883306ea 0x140438182210031 0x20b454f85c509fa 0x20fc55b82a51072) (w 0x1ce4492876f199a 0x20cc06388350e6a 0x54c4e3882a8033 0x20e426580f7125e)) (q (w 0x54e152882d156e 0x271c32d82331055 0x132c0a987d50362 0x210402188370026) (w 0x20d4332825b1086 0x20e44198715018e 0x2174152882d156e 0x6449285ce82a7))) (q (q (w 0x4c26589f50e6a 0x20e412d88430e2a 0x54c3d981b7156e 0x20dc42e82a5105a) (w 0x284c17640138086 0x14d402b89748033 0x187c1a640438a0e 0x26274800880af)) (q (w 0x18140478a9b0f95 0xb4626804c82a7 0x4a0a9c60502a6 0x19b42d4828f1cda) (w 0x3020a9c04d02a6 0x11520a9c1531536 0x18140a982218c16 0x1e4c55b8e1a82a7))))) (q (q (q (q (w 0x369c07487be8467 0x54c48480c481d3 0x4c2c18936818b 0x178c17441538b2e) (w 0x16640f8425b85ae 0x6a4035877084e7 0x1bc36781430f3a 0xf443bb86970216)) (q (w 0x50e062803910f2 0x31401c82b910f1 0x27941f985c084fb 0x1ddc36c859705ee) (w 0xff2152c03907a2 0x8c22084bf12d2 0xca424f86631176 0x16d40ba81710666))) (q (q (w 0x84c179839b064a 0x91465682430b82 0x165c45982f110c2 0x1af4377876f0ed6) (w 0xf443ba89fd0eee 0x434062803910f2 0x1dc413e82a5021e 0x1e72011c03900d6)) (q (w 0x165c3068023091e 0x1dd44fe87770d7a 0xe41e887730ec2 0x14841ea88f48047) (w 0xdac1f986b90b82 0xe443c83d10b2e 0x84c6ad410d818a 0x1a940dd85b50666)))) (q (q (q (w 0x198c32e805d0d5a 0x1704036806700c2 0xe841cd89930046 0x50c13e810d1c16) (w 0x1ddc37786d90d7a 0xbc4430859707a2 0xe443c88b30a66 0x26740474023818a)) (q (w 0x1745168207045e 0xe6c192849f1176 0x1bbc3b5859b07e6 0xe443c860f0eee) (w 0x16ec1dd4061818a 0x19e35c852112c6 0x35b419281010c82 0x1842e086ef0736))) (q (q (w 0x1dac48080230026 0xe443c860f0eee 0x170c66b410d818a 0xd8c1b58a050d72) (w 0x17041ea810d021f 0x21e4307876b00c2 0x8c00980c50072 0xb9405a8aa4821b)) (q (w 0x8bc4ed802f0056 0x1e7402e82071276 0x21e42ab859b057a 0x17615480c50072) (w 0xe0405c80991221 0xaf43ce895519e2 0x40404782e50c0a 0x17041ea8d6d19b2)))))) (q (q (q (q (q (w 0xaa43b5890100ba 0x164430781a5021a 0xe443c80230026 0x17403040b5818a) (w 0x183c087876a80bb 0x186062803910f2 0x23c0e583db00cd 0x35b466c83250202)) (q (w 0x17041ea8061073a 0x1bbc48080b500ba 0x164430787770ed6 0x31443c80230026) (w 0x257437240238072 0x2e0e3800a80bb 0x186c50b892d0c6d 0x18c331832680c3))) (q (q (w 0x19e04781fe80c7 0x24f400940b58916 0x43e26c87ac821b 0x50e77e8e211d75) (w 0x1fba0b8cc1110c9 0x21920bac6e30c56 0x257c22a41bb94ae 0x23220e5c567156e)) (q (w 0x21920ffc8bb0072 0xe43cf422f8c06 0xc5c54942438f3a 0x9161698ab70bc6) (w 0x82c4c58e4f0609 0x203c1698357113a 0x3740808a5084fb 0x147c3b885530352)))) (q (q (q (w 0xae413e83250696 0x22b411d824509d6 0x177445f427d901e 0x342400942a5956e) (w 0xbce103801285cb 0xc9e200840b09f1 0xc8430680ef1df1 0x19dc01e4321901e)) (q (w 0x1b0405586431436 0x13743408925136e 0x1d6c3af85010a0e 0x31944a18c730ece) (w 0x162403482bb08de 0x1e7a01ec5c50356 0x23242d7803d15be 0x223c46089350c76))) (q (q (w 0x1f0455b88bf101e 0x354a01ec60d01de 0x1e7c15d846f18a6 0x23242e289310c62) (w 0x3bc3e0880f0c36 0x2adc45f85890c1a 0xfbc318879e865b 0x203c2d4886706e6)) (q (w 0x1f0455b88bf0b12 0x18cc2d7860d01de 0x178c1a1880d065a 0x3bc45e803d06a6) (w 0xc843f180130c1a 0x3140188866807b 0x3bc17a87c0865b 0xa443cf42f58c1a))))) (q (q (q (q (w 0x178c48985c51206 0x4c2c4880f05ea 0x22f40d58ab7117e 0x3bc3e083210fc6) (w 0xcb401e84cb0c1a 0x914406820e8523 0x22f40d58013101e 0x3bc3e083210fc6)) (q (w 0xcb401e84cb0c1a 0x1a4a01ec29110ce 0x2a240a28569190a 0xae42c4806f1462) (w 0x9f43e04245836e 0x29cc009860d01de 0x22b4305895a84fb 0x4c15288c9101e))) (q (q (w 0x9f4433803d10f6 0x375c41e8b8e8523 0x1f0417ac46900de 0xae42c4860d01de) (w 0x22fc10c82a51192 0x9f44338013156e 0xf443d8291117a 0x9f615c82f4807b)) (q (w 0x211c0078c75067d 0x246c0cb825904c6 0x186c55b8a171dfe 0xa462228642832f) (w 0xf2152c5c51089 0x11b466e403d9a12 0xc8622888c485eb 0x4a196c1c70909)))) (q (q (q (w 0x1804468425384a6 0xbbc2f180971882 0x25a19fc0f9041a 0xd9e2f1834d8c0e) (w 0x12bc1b6c60311a1 0xdd610682ee86e7 0x180404b438181f2 0xcfe19f830e8757)) (q (w 0x25a1e4c601116d 0x2a6c0f188a1076a 0xc3c00380f9067e 0x245c1308096800f) (w 0x2a6c0f1802d095a 0x1c18786f3005b 0x98462088d084c3 0x1e1878007005a))) (q (q (w 0x178c475843312c5 0xc3c620836c805b 0x146c6bf4261915e 0x78c256812302b2) (w 0x1e187800704c2 0x88a0f1c5fd05d1 0x96a130c0f105ae 0x3dc08d425b81e2)) (q (w 0x54459e8b8685af 0x1af416b81230892 0x25640fb83d10eee 0x178c00980f703aa) (w 0x27f46568bc883ab 0x1dd437a85070d7a 0xf4431386af0eee 0x236443242d788d2))))))))) (q (q (q (q (q (q (q (q (w 0x2cf40d7806d05ae 0xb5e45980370f3a 0x1f8416b80a711f9 0x4c09b874b1176) (w 0x180404b860303aa 0x4f2053c30f000e 0x178c053891106ea 0x180c300809704b6)) (q (w 0x180404b85e302a6 0x186c0168142814f 0x25c48480a711d6 0x29e00385330c02) (w 0x16ec31f82750511 0x178c006881d033e 0x29c1d5800d0bc2 0x28c4f785d8814f))) (q (q (w 0x1fec3ac89710392 0x29c006847b040e 0x19e437e40a3861e 0x173434083dd0156) (w 0x26ec3a085cb0b8a 0x6bc036854318e6 0x136448187a70576 0x11a401b881f0fda)) (q (w 0x2282003c007014e 0x72400f800701ee 0x28c009825b1146 0x22dc1c088ef103e) (w 0xc6c04b4007814e 0x1e05380070287 0x29c00385e30285 0x7560928552800f)))) (q (q (q (w 0x81e08c81231145 0x77c48b89191011 0x9746d641df895e 0x24c43fc8199103a) (w 0x200c2fe847d130e 0x4f40918159008a 0x1a1409b8ae3122e 0x77c55b84af0392)) (q (w 0x11407c857e808b 0xc3c0518007095e 0x116620831a800f 0x29c18785e3012e) (w 0x29c022830e8147 0x25c77d8b82808b 0x28c620881f008a 0x1e18780a7000e))) (q (q (w 0x55c02581e30949 0xe82022c0ef0246 0x7c15c87f302da 0x1bbc48587610026) (w 0x11a42a187410e76 0x1d5421384f68147 0x2094044881702ce 0x1e9c03983bb198e)) (q (w 0x6940d881b90fda 0x30c31484d70146 0x14b40918885026e 0xbb2051c8d1116e) (w 0x2242fe8b3f1666 0x4441c484a900b2 0x2643c981a107c2 0xfa44ec8cf100e6))))) (q (q (q (q (w 0x6c40dc87ed0f4e 0x221409b80c3034a 0x2e2202cc61b0246 0x7c0d082b906c6) (w 0x1ce67880990026 0x3b8426684d51105 0x1d92053c9d101d6 0x170c0558b8d0cfe)) (q (w 0xd8c0d08655012a 0x4c00f806d014e 0x39ac15e84690c7a 0x4dc3a580730f4e) (w 0x11a409188e1110a 0x28c04b80590c36 0x12b446888b70a5a 0x7e00380ef008a))) (q (q (w 0x1d84490848f0025 0xf9435e890b136e 0x12a43a087390e76 0x1e9c26c85fd0a86) (w 0x6fc0e387ed05d2 0x1642348123003e 0x22dc29680a3012e 0x3bc02284ad11a2)) (q (w 0xc8c177401f800e 0x1160e482e905aa 0x4f202cc6190025 0x1ce63d815b0052) (w 0x178c04b860105c5 0x2560038c4d008a 0xc62051c3670089 0x24a40a881990102)))) (q (q (q (w 0xadc3298527041a 0x1a241648299052e 0x17641bb897b074e 0xb9c17580a31016) (w 0x24944d04081808a 0x1b8c282853f0e6a 0x1c3f088bb0f3a 0x22bc2f1809710a2)) (q (w 0x2542f180970c0e 0x3448180450102 0x2060a68006808b 0x25657b8d5108a9) (w 0xeaa051c70b116d 0x3141d540a78062 0x29e30180a710ca 0x122c053804d0285))) (q (q (w 0x1132053cc4d000e 0x4dc57180970392 0x22ea055c8b70c02 0x29c45780ab1db2) (w 0x3b6445740ab800e 0x2082075c007014e 0x6bc036844d02ea 0x208c4a3879d0026)) (q (w 0x184c30a8583029e 0xf5405580eb1176 0x3dc0038989115e 0x29c09b8ae3008a) (w 0x4a053c007029a 0xb4c090407780ee 0x164402983aa8157 0x2ac432800708aa)))))) (q (q (q (q (q (w 0x11448880a71162 0x11630580078102 0x1a040c2191401 0x4643dd40a78c12) (w 0x4a055c4af156e 0x310432340eb8ff6 0x46676c88f08223 0x11546208ed901dd)) (q (w 0x219406288af0c1a 0x4860228111006a 0x294c50b829912f5 0x2b8c09088bb1df6) (w 0x1140888137156e 0x167c0094045814e 0x4461288012814f 0x153a090c0fb05d9))) (q (q (w 0x106c1d24123824a 0x53e55b88be8287 0x55e2c3859111b5 0x4b4093890f0ead) (w 0x12dc0a482d3129e 0x160c765839282cf 0x180c3e5861319ae 0x5b61c787c705a6)) (q (w 0xb4c38885771931 0x1f040b687be8333 0x224c0b387c30262 0x224a0b3c4b7071e) (w 0xb4c487416d871e 0x1e720d7c7e51ce6 0x4f20e4c7a70c06 0xb4c0968127121e)))) (q (q (q (w 0x8d40cc41df82da 0xe543f089a90c26 0x49c00a87e30fd2 0xe3c4dc8131025a) (w 0x6a40b681af03be 0x520b3c167036e 0x1f0a00ac7630362 0x59a0b6c1490ab2)) (q (w 0xb4c5864167800a 0x180c01941af823a 0x183c1ea8de08067 0x22b445b88b10aea) (w 0x37dc4bf82110066 0x26a40d681c90132 0x99c1f381af0316 0x30c1698247161e))) (q (q (w 0xce08e8395026e 0xd6407c80f10279 0xd62019c11d0066 0xcc07b818b823a) (w 0x1e840d687e48067 0xa42a988fb148a 0x69407c815100f2 0xcc1ca81370186)) (q (w 0x1c141a641af823a 0x546358373115e 0x1e840c580f1115e 0xcc4e287e5035a) (w 0x26220c5c1af023a 0x5343f141ad8c06 0x31ac0d687ed095e 0x3c44c48a45002a))))) (q (q (q (q (w 0x6c40d7803301ee 0x5608e818b06b2 0x393a019c56f0ead 0x64c0c2411d9122) (w 0x224a0c2c0870922 0x62e1dc811d823a 0x64e3c781b70f41 0x6b60d981b90f85)) (q (w 0x1d8c1ab8991167d 0x3ec079835b0112 0xc1c2a98e4f070a 0xb4c408889306b2) (w 0x6dc061811c835f 0x64c0d28395035e 0xc0a08ec015035a 0x393c1ad80291922))) (q (q (w 0xa041748223010e 0x30c49987570053 0xa20d7c16f05a6 0x6dc4088e7301f6) (w 0x4740968127035e 0xe5416981ad0326 0x61a014c015034a 0x30d423884730942)) (q (w 0xa4c09e809d01f6 0xe2c1818127025a 0x3ec0c2411d85a6 0x49c096835b027a) (w 0xa40d2811d001a 0x49c49980328053 0x5bc00a82d3025a 0x49c48787788067)))) (q (q (q (w 0xa401981b3025a 0x1f2a014c18b05a6 0x1daa019c7ed0352 0x2d0c1ac411d8c82) (w 0x61600a8029025a 0x61e01481a90d7d 0x1804366851f0855 0x4c42a988931c9e)) (q (w 0xe540c380c300ce 0x18645644067802a 0x30c09889610956 0x1c2a061cab7072a) (w 0x30c04782410c0e 0x19c019818502da 0x1042061c0150052 0x1c440cc832506c6))) (q (q (w 0x4c3f3839505a6 0xc1c2a98236830f 0x2adc0c3418b85a6 0x61e55b818b1d2a) (w 0x61c2c380250fc1 0x1f9c3f487e30ee2 0x18640c54025956e 0x1fc401281310956)) (q (w 0xcc55b80c30352 0xa40b6818500ce 0x62200ac01502ce 0x3a012c16301e6) (w 0x3232014c5230a52 0x47c246406783a6 0x59e06388b28187 0x16820b6c52b19f9))))))) (q (q (q (q (q (q (w 0x74c0b9418583ba 0x61e54d877082e7 0x14420c4cab71841 0xb4c6b1418b83b2) (w 0x6662c483348327 0x72008c01101fd 0x16342ff401d81ca 0x6b623783be81ff)) (q (w 0xd220d7c1c11049 0x16c420c41b3801a 0x74e16280128393 0x4a0ecc2c70025) (w 0xafc009419f833e 0x77e2cd801283bb 0x4a0f1c2c10025 0x1f4009407f80fe))) (q (q (w 0x1ee03d801280fb 0x4a03ac0750025 0x8940094205840a 0x89611380128447) (w 0x4a113c2290025 0x80c0094229845a 0x8b612480128407 0x4a115c22b0025)) (q (w 0x93c00942358496 0x8de11d82368027 0x158211dc59504f9 0x14c2e0424785e6) (w 0x1c12029c48b135e 0x266a124c48b0046 0x5a473b424b836e 0x3ec0c78389032a)))) (q (q (q (w 0x238455b88d682d3 0x18741aa831c831f 0x1f14022887e849f 0x26411b4251956e) (w 0x9762e383f684b7 0x307a133c07f02b1 0x9d62c3806f0572 0x9f625380510341)) (q (w 0x81607c820505dd 0xa061298ecf0221 0x4f215bc22304d5 0x6840b181650142) (w 0xbcc1af40a1833a 0x8b4130813c82cb 0x64a116c07700fa 0x64e17585d90446))) (q (q (w 0xafe27784e9001d 0x21e4062803110c9 0xafe15f877c8583 0x43212dc09d04b5) (w 0x147400742c58326 0x2240ec8288858f 0x80c2af42898406 0x1f409e42038b76)) (q (w 0x9fc141825285af 0xa0e0cf835684ff 0xb9e296838f1d91 0x8ae11581331135) (w 0x22f2141c34f0505 0x149408642eb8cc2 0xe3c0988578860f 0x3418343198a5a))))) (q (q (q (q (w 0x2be05783fe860f 0x8bc302830715e1 0xc8e138898e863b 0x30b219ac2f30469) (w 0xd8c1cb87f30b86 0xcfe30d87730ec2 0x2a0cfc19f11f5 0x3dc488838903b2)) (q (w 0x1fc0e381511d92 0x22e430d81eb0f3a 0x1d843ba8957001a 0xd262c8860f0ee6) (w 0x26240df843f14e9 0x12f426f86e30a1e 0x27f43578543080a 0x11a4307877512ae))) (q (q (w 0x331c0cf87e0869b 0xd340d281b10776 0x122c600811f0692 0xbc4430800d0c7a) (w 0x183c3b9876113d6 0xc7430286030b22 0x9dc1b284068693 0x3b7c20f899b09fe)) (q (w 0xaf471282f51a36 0x22b400d83b70372 0x180c45884690692 0x24044fe89570ec2) (w 0x1dac3ba87730dde 0x21842c8860f0eee 0x26bc09b831d05e2 0x10841d242f58de6)))) (q (q (q (w 0x19542e185e710ae 0x13f41b1836506d2 0x9741b0850e8693 0x18e425385af079e) (w 0x19a417b83250202 0x218431e848b0692 0x1d843ba89fd05e2 0x13f426584690ee6)) (q (w 0x1b640db86af097a 0xd2630d860f0eee 0x22e41a484931159 0x1dac48087770db2) (w 0x1bdc4b543498c1e 0x10fc12e81c90c5a 0x136c4ee850f0876 0x6dc35784bd0692))) (q (q (w 0x180c3df88b10e3a 0x1bbc4fe876113d6 0x183c3bb87750ee6 0xbc443085910c7a) (w 0x183417a84b9063a 0x3a0e4c6f3135e 0x268a05fc347017e 0x113c22982f3028e)) (q (w 0x25c38b841d05f6 0xa1a04bc519095a 0xaa431a80b7186a 0xe6c28f81a5109e) (w 0x351c151844b073a 0x130c20e88ff06c6 0x51e006861b0e2e 0x75c6d782d702b5)))))) (q (q (q (q (q (w 0x3a0adc4ad01ee 0xfec05c808b0136 0x11cc238800e8137 0x25a04dc09b04bb) (w 0xa1e0e486050c02 0x1ddc377814715e1 0x164414387bf0c1e 0x72430188790c0a)) (q (w 0x25c0ad80c8828f 0x26ca04bc5190b46 0x6a42f48a33055e 0x16bc4328b77043e) (w 0xc1c1b185c30a16 0x130c20e89350c6a 0x222c45988b90c36 0x1a5c4cf87610c02))) (q (q (w 0x1dac3b986ef0db2 0x25c3df860f0eee 0x7243028147064a 0x180c45888790b22) (w 0x8c1838864812f 0x25c3028af1115a 0x1c9204bc1c90c06 0x1e5c00740c9833e)) (q (w 0x7743924147805a 0xe0c0e183a903a6 0x105c0a38af082b7 0x183430280070972) (w 0x51e301880b012e 0x51c0cfc2c115e1 0x51e04b83950c06 0x21920e4c80b0589)))) (q (q (q (w 0x1efc2c581c9143e 0x51c30188b1115a 0x25e04b8605000e 0x71c2a48859001d) (w 0x7262dd8288828f 0x62143c523001d 0x15942af83c30bf6 0x6c44c640198b5e)) (q (w 0xc0426282348513 0xb1663a800e855f 0x1e5c3258b05001d 0xbd62f182d7801a) (w 0x13e20adc85102b5 0x4ec58285231092 0x13c40068bcd0bae 0x276c14385448277))) (q (q (w 0x77c17984250ffe 0x6c438342878aae 0xc0616a820085f7 0x8a414183870605) (w 0x17cc177422985a6 0x157c2b087ff085e 0xa0e2ab81df05e6 0xafe28c892b057d)) (q (w 0xa244a5849d1355 0x181414342898362 0x452143caf1012e 0x124c3df41159312) (w 0xa240f5879d022a 0x1b6448089570ec2 0x1dac3ba87730dde 0x12cc2c88ccd0eee))))) (q (q (q (q (w 0x22bc44588b30c1a 0x8a4432861b115a 0x180c14380970c0a 0x56c75d891a822b) (w 0x21e401688eb0706 0x180c302800d022a 0x242e8411595e2 0x45404b800d1256)) (q (w 0x180c08a819f15e2 0xe3454a89e88013 0x292c17f409784b2 0x25c18483050caa) (w 0x96c05240978bee 0xb9c1a381a10d66 0x8da052c38f0262 0x15432a830b053e))) (q (q (w 0x45614e823680ab 0x1d3c5c687eb0bd1 0x16e4491415b8b86 0x30c2fe80ca833f) (w 0x7dc1a2422987be 0x84414d826b047e 0x1c94114800e847f 0x8a607b89d907d2)) (q (w 0xd8c2e4815b0ca9 0x56e15c83a10562 0x8a212dcbf51091 0x2cc417642298a3e) (w 0x12e467c428781f6 0x18fc3ff429b827a 0xac61e5811a853b 0x28ba173c2d50a61)))) (q (q (q (w 0xbfe1a5820b0b76 0x225412284870e85 0x2144158430788d2 0xd1619287ae863b) (w 0x2fec50d434992ca 0xd363df88af0972 0xc66301831910c9 0x1d843ba89570691)) (q (w 0x164c307861b0ee6 0x15521a4c0090572 0x9b445882190332 0xe441c487a50452) (w 0xfa40a38469067e 0xd240d887e10696 0x1d840f5879d023e 0x1dcc37786d912ae))) (q (q (w 0x3430787770eea 0x2418c85931166 0x22bc30288b90c36 0x119c1d241478c06) (w 0x170c2f48b8d04ee 0xd8c1b283690caa 0x1bbc3b083a11802 0x92c30787770ee6)) (q (w 0x186c0a387bf036e 0xc642c9863d1172 0x2430182b9115e 0x4ec16b41478c02) (w 0x51c5c588788277 0x258a0a3caf10c06 0x22c428f8219158e 0xafc15c85c30546)))))))) (q (q (q (q (q (q (q (w 0x22e4160841d0986 0xc643018593001a 0x180430281470012 0x8a630284b6828f) (w 0x6bc09e819502e5 0x1cfc104852f0022 0x12cc47384130996 0x1e74006860d08d2)) (q (w 0xd2c4c482b91c8e 0x1ddc37782890fc2 0x1d840f5822910ca 0x183c3ba89570ee6) (w 0x21e445c861b0b26 0x22b44578605000e 0x24459888b028e 0x92a008c6010c06))) (q (q (w 0x255c45c861b068a 0x183c3b987610eea 0x443df81b70b26 0x180c45780090572) (w 0xb426088ea82e7 0x5cc43c8a7f01ce 0x39e30188b90c0a 0x22d475d862109f1)) (q (w 0x21e401688eb0706 0x21943ee879d02e6 0x22b400688b901ce 0x1ddc34b8605115e) (w 0x51c00887bf0c1e 0x180400486030b26 0x2192008c9b90013 0x51c45680110046)))) (q (q (q (w 0x180c45c86030012 0x4602781148013 0x224a004c6010011 0x1ec09e4023824a) (w 0x12c19a402d80ea 0xfaa025c3eb1bc6 0xc12027c0510e26 0x22ea03ac00d012e)) (q (w 0x43c3df407b9cbe 0xe6469a863a812f 0x11a417e40e7864a 0x45662087b6821f) (w 0xc2413682d9056d 0x31d40144125860a 0x76a0b9c77d0c36 0x47c0ac41958a0e))) (q (q (w 0x2241c480a082b3 0x5620d7c00d010e 0x9ba03fc07f037e 0x10f20acc6ef0cde) (w 0x5ca0edc7410e9a 0x1bbc12a4173801a 0x25b427381db0df6 0x1df42dc802883b7)) (q (w 0x3445d81eb9246 0x76c28089428413 0x11a414841db88d2 0x4c4619832a8453) (w 0x8a41b1836b10ca 0x1d7c4db8361079e 0x108477785e709fa 0x11a444588b303b6))))) (q (q (q (q (w 0x1efc698807e83b7 0x122c0dc81b70f3a 0x5bc31481da80ff 0x132c1048af708aa) (w 0x182c060807f156e 0x1fc2c3845480ff 0x2f4042407f8c16 0x95409f8a330cea)) (q (w 0x1bbc34b86a102b2 0x303c3a0805f00ca 0x36c62481b10a82 0x10a2042c469065e) (w 0x136445b4159854a 0x25ba0edc07f0fda 0x24d401480610b7e 0x3455b89230efa))) (q (q (w 0x28c0ac81ba8053 0x1ec3f0832f08aa 0x182c26583950052 0x10a030c07f03b6) (w 0x24943b0870310ae 0x21439986e50dd6 0x6c426884dd08d2 0x22cc44580610b0e)) (q (w 0x182c57b87e108aa 0xe54265802900f6 0x10e0ed8ab700fe 0x176197805d0851) (w 0x10c030c60914cd 0xd8c09288ce8087 0xb7c3a0407f801a 0x2e342e3868a824b)))) (q (q (q (w 0x1b2c3b083390be2 0x11a45b586e70dd6 0x163c0d8832f0572 0x1d846f5842282b3) (w 0xae437386eb0d96 0x1d842e38b8c83b7 0x76e2c486eb03b6 0x18a114c1731175)) (q (w 0x6dc54680d3007e 0x1c2c37786970d7a 0x177408788650ece 0xae444588b30452) (w 0x28c432403f8b12 0xa403d8da70bba 0xe5426588b9007e 0x88406086090086))) (q (q (w 0x2194122870a807f 0x132c45c82290bba 0x1374268815880c7 0x18c45287ef0147) (w 0x1fc445480a282b3 0x1c0c19c89748147 0x1b2c22f8535037a 0x1b9437381db124a)) (q (w 0x134419781b10746 0x2bdc3f082b909ba 0xa405188b31116 0x132c01f806302b2) (w 0x2adc3048043072a 0xfe30582210182 0x162021c1911195 0xd740e440638956)))))) (q (q (q (q (q (w 0x29629680a48147 0xfc3058a9b115d 0x293c5eb403f916e 0x182c01f41598742) (w 0x6460f08266807f 0x21e443e84d7110d 0x3a6c4fe8a1a837b 0x14456280b28393)) (q (w 0x78e0f18e4c83b7 0x201c3c082970529 0x6042d783af0f3a 0x2b3c0e1863b06fe) (w 0x886006858906aa 0x51428384970d25 0x137426881ab02be 0x11a444587e11b4e))) (q (q (w 0x1624234822100de 0x2adc265845515ee 0x126c22b415f8c52 0xa6423c852b0342) (w 0xebc0c0800f052e 0x70c31d837f0b72 0x341aa824f159e 0x18dc32f87f68303)) (q (w 0x8861aa8acf06f2 0x57a114c37914c9 0xb9401f8a6f0c16 0x7e44e782a682bf) (w 0x86413281e90566 0x10dc17285c50b12 0x16e4114800f0f6e 0x2adc3e2874b159e)))) (q (q (q (w 0x18dc2fb824f0f8e 0x341aa863b0b5e 0x133426a84d90f5a 0x29bc265815f0f7e) (w 0x34110415f807e 0x57e0af865883f3 0x88646e84d71161 0x8644f581fb07d9)) (q (w 0x8a64cb87be83f7 0xa20afc15f00c1 0x7aa014c88902e6 0xb245de4173801a) (w 0x7ae00683550f56 0x7ac125c1b514ed 0x7ac10c88de83d7 0x7e412c826310ea))) (q (q (w 0x132c0b9807b159e 0x824071800d156e 0xb9401f84cb0052 0x1f3c66a80968053) (w 0xfc26580290f72 0x25e20188ba8053 0x17dc58b823715d5 0x1d470186530266)) (q (w 0x193a03ac37d156e 0xc1418485f70bd6 0x7ac24c861483d7 0x2adc1be80750a52) (w 0x7ae6a3865280eb 0x7e61c181c31c7d 0x82660082f90202 0x93e1e983d90b59))))) (q (q (q (q (w 0x1c242e186d90479 0x30041278a1b0ae2 0x136c267806f0412 0x25c0ba88b91166) (w 0x7e2104c2210432 0x1bc17c81011776 0x5d410480e309ae 0x5c41108219012e)) (q (w 0x2adc04b807510c2 0x346008c9e812f 0x345dd8c9e82e3 0x6f404b82e483f3) (w 0x57c01f80290452 0x17d402784a88053 0x25242968383068e 0x1bc17c81010386))) (q (q (w 0x232c03a88690432 0xb943e180e3156e 0x1c8c45784e30fca 0xa443e88d502e6) (w 0xa601f84cb02be 0x302027c77f0279 0x1f7c3a940298052 0xc443840758f4e)) (q (w 0xfc4428439018a 0xa60148a9b0052 0x29ba018c5f50e79 0xfc01480c1008a) (w 0xf1c03288a68053 0xc4c05e85aa807f 0xe8c09c8145051a 0x36c665828502f2)))) (q (q (q (w 0x2c0204bc1b7065e 0xa14665853d1296 0x1a5c36586ed0e82 0xcbc0db868f0d2a) (w 0x17f4008830a817b 0x9aa008c0510656 0x344984051801a 0x57e0068a0681c7)) (q (w 0x2b7a0bcc00d06a1 0x345a041bd801a 0x8a60068b468413 0x21da11ec00d0a3d) (w 0x3445a424f801a 0x98e006840884ab 0xd02132c00d1949 0x3464f4267801a))) (q (q (w 0x9b60068e4e84d7 0x23ea137c00d0e49 0x347864277801a 0xa26006895a850b) (w 0x206a146c00d063d 0x3429d4291801a 0xa5e00683bc852b 0x25e2151c00d1df5)) (q (w 0x340c542a5801a 0x4a600681288317 0xe2215bc00d062d 0x3416142bf801a) (w 0xb2600688048587 0x240a16bc00d0c21 0x343be42d9801a 0xbe6006863085bf))))))) (q (q (w 0x282091c00d0245 0x3406440a1801a 0xabe00682ae8193 0x5a20c9c00d0325) (w 0x3411f4169801a 0x8644e68854801b 0x68211fc5950b8a 0x38c1d640118022)) (q (w 0x1b415d823e85fb 0x111c6fb88a2860b 0x58c44c80b9010e 0xcb40cd89df0082) (w 0x47c0df852b013e 0x173 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555024665588318212),(2,15503646772),(3,12953264180),(4,2089081),(5,8264934064328472141959),(6,49185310210178036726575789556455833641),(7,14631420108),(8,569519521387219274613153513513),(9,8560081975006121230376),(10,100609676443681),(11,138552827101237),(12,841869351348310657406776025140),(13,56831149707677812535844767440579002384),(14,126032730542822310992363525),(15,5172628524015820398903995317010484),(16,436875554885640197),(17,968378385771470900),(18,8117414157133615882292),(20,118205553811509),(22,80274080735272),(23,1613965),(24,1130530514560278663),(25,9150287705672744706081),(26,136901479833684),(28,16979255381),(29,14094429491474046320702),(30,139104932773974),(31,436895895045480453),(32,628940642424331268322118254734),(33,1139537160098857056),(34,16711688345),(35,16644751480),(37,8486430124842850615336),(38,139104865665144),(39,8191322758109539221636),(40,12483674284),(41,76469022671121575190200375),(42,42374213537564627163338301114913308713),(43,1139516821147459636),(44,16711876648),(46,38386973864488878742085661),(48,2064437),(49,136904298913832),(51,707149264204210309),(53,1139534411320139860),(56,846774596413726772),(57,7969736621752241520786),(58,5030394144708540402765141693956121),(59,84121834545192),(61,1144000075715584093),(62,84121834528808),(63,1000310865633429868947255582760),(64,257522660963008507887502041096),(66,21103644608692306741739965123565690905),(71,139102583455768),(72,8486204919017993052181),(73,1139547610023682263),(74,8486074297036277735508),(75,29233467447985926032251665867828891703705776398361),(77,557138910629564697202163515527),(80,67102393526067036201074820),(81,1139505824017817640),(82,9408875423715948757033),(83,16712015912),(84,202868418994238),(85,136903627317395),(87,262470492037476332793661702193),(88,475416127657131489626027114516),(90,83571004596248),(92,2832532236048576030862349203709158975528304760),(93,1148536114761842854),(94,46691709480437441972014520205010247705),(95,77076954019223093321638038),(96,16643981365),(97,1148536116573946009),(98,139103321989175),(99,8322211925),(100,9408623190248964653096),(101,1139508573870653492),(102,10330415388002196004872),(107,9335070434673411792948),(108,2576165633193382391273614012031001),(113,12953575596),(115,911200341589166318399332524065),(116,85772107948053),(117,136903627317288),(118,1004420927289540672),(119,117658012811350),(120,84122639949876),(121,86321663205428),(122,1661888742619406374),(123,86321931657268),(124,84122639835188),(125,86321663090740),(127,38387859380282902230523945),(134,103366374359080),(135,111225861345971598904533033),(136,1044926384022028328),(137,25994340335139282386731012),(138,1121514516929495064),(139,84122572824711),(140,9372080964727183515735),(141,103364026220596),(142,207266465505342),(144,6936777502618954014772),(145,9408807852128613900340),(146,7159948101264211158555420273057800),(148,1040453574210543748),(154,75263565078111625100664884),(156,29319845686869884097708052),(157,9408979011457328357564),(158,9798992004),(160,1261037034399776773),(161,4575283467173465800748),(163,17114521721),(164,702645111263600673),(165,314473343895708103675260362781),(166,712789),(167,136903559790678),(169,103362214043700),(171,16644882537),(172,19647332181198188323217428),(173,33618106124972089155614881401853520484649327132701),(175,12953452701),(178,100615246479400),(179,8322375767),(180,9408699751442496397364),(182,118761685901447),(184,9408807857625165185108),(185,140204712886487),(186,138548934877277),(187,999917328065290387),(188,106115557081245),(192,76472823222881546642399389),(193,3579082699059235029000),(194,1013416031782412340),(195,1139547610023165980),(196,1148555360644874446),(197,106115154288785),(199,8053940326),(200,8302007694811517296680),(201,869298644212678696),(202,4685909887871848267808),(203,9408979025199680176181),(204,1657381293090267177),(207,140204712886477),(211,1512804166774619799569),(214,436900845264011281),(215,77077212075463599038013581),(217,140204713017501),(221,819740900598718518),(222,12953550993),(228,38387195238944506063953945),(229,1040417283883409501),(233,106114751766568),(234,968374536943902772),(236,97318390079528),(237,69520577152638178315796614),(238,106114751782952),(239,15638257704),(241,6457081081462711713832),(242,15436030054),(244,2576128490155799620174094440783916),(245,1148544363716395151),(246,3568292112821534100119627774984186879459794973),(247,16912425044),(248,1139534963693428788),(249,257520847020746148896355549192),(250,140204444491995),(252,77078319127825792795394172),(253,4103759115848628589321479396445008436421533721),(254,1315075283132653581),(255,139654957023358),(256,103366039732276),(257,1139538264241578024),(258,846760851511083048),(259,9150553418602596302968),(260,123708011577516),(261,11611185204),(262,11074052148),(263,3579082704007507157012),(267,38387195238940656766623769),(269,4464580457792821952520),(270,66497856775238581174181940),(271,13208364209916567019527),(272,1135033556780458077),(273,100617059360808),(274,96218475716648),(275,127005338427432),(276,139101174472878),(277,968374534258720808),(278,1049422835011190824),(279,12214804534),(280,16643711061),(281,981897982155620454),(282,792724804889280552),(283,1035923583015108649),(284,1035932929870848134),(285,631425888172595680008607154201),(286,139100905914420),(287,38387195238923064110817288),(288,138555177050236),(289,139102583390224),(290,3800466164084902141972),(291,1044959371517657128),(292,1139477232621379639),(293,3578853018776774017041),(294,122603667464224),(295,140202162528416),(296,136896043286552),(297,1044931881580167208),(298,9334921800489257541684),(299,307041168527758110209454997532),(301,626469599488083186614915088541),(302,123709689569425),(303,69825901346903),(304,90170222338100),(305,113809252466820),(306,869299194305134737),(307,12953297041),(308,2398346968101818671124),(309,140202632290461),(310,12819292332),(311,1148513574035103796),(313,626468994840534777035561926708),(314,31132238211059699708854297),(315,783716505653289012),(316,138555109081173),(318,69521425955105634350530710),(319,1067480666646577192),(320,70126183859667699789512744),(321,127006545444904),(322,139101174423697),(323,66497856856305024539598900),(324,140204712927284),(325,1396185707164606511),(326,140204712902708),(327,463918594066292761),(328,139103321833629),(330,9335178522162437144733),(331,8191178622027387027601),(333,614085967522769793689597395076),(334,1044938478650040372),(336,89467594885833178573250598),(337,140204712665279),(338,1139548159443583028),(339,13577375654783446548521),(341,11806488200064071442464),(343,57733181580107307199561768),(344,103364630200372),(347,106115691372596),(351,17114325164),(352,139103321096256),(353,8117436684477601554572),(354,1139548159309627549),(355,1148541615004664012),(356,7121240435907661799566),(357,13023815693936053395461),(358,864788446912544809),(359,1013423728363749521),(361,12282388532),(362,12550823988),(363,106115691085876),(364,12953198644),(366,9334737104521325355032),(367,140204712902876),(369,16643981399),(370,2039848),(371,1017933926738911284),(372,103366039601204),(373,15034138720),(374,846774597487591476),(375,103365100077108),(377,11073388584),(378,9408979014755863240756),(380,106115624288401),(381,36573843403009610880655389),(382,106115489956000),(383,9334845229949743407156),(384,103366643712052),(386,4685936918813850542097),(387,7140220300587030974845206449692697),(391,14362550358),(392,139101106528320),(394,15385156547615750807578),(397,16644022392),(398,106113409269812),(400,16644751446),(401,1657381842846195757),(403,123160135065756),(406,8191286718313780134033),(408,14942245541958624911366),(411,4612122911576070422557),(421,139100905775156),(422,6653244435965270668816502047277097),(427,103366375276596),(428,100615381483572),(438,136354475016277),(440,3579082717201176887313),(451,140200551833772),(474,2031741),(477,1148539962314195094),(480,2150175606465101724096830399414301),(484,16644022356),(485,86321663098932),(486,13691822212),(491,1540282755446136839),(497,17047683198),(500,1148557006959247517),(504,463918595743858696),(508,99143871166979901547937796),(518,4685936901221664497689),(519,4381532852078096414519323231780889),(536,83023128240212),(538,1261038133911388167),(545,3579082697409967587336),(552,14362288214),(554,8053899348),(557,1585320401457242144),(560,12986944728737727643665),(561,8117436690524915531916),(570,1139516821348810804),(571,32156158269903500777275019645563742640222649917458),(576,1148541612990840974),(577,74959046177398833338679416),(578,8191286718314249896081),(583,111233277801860073661997073),(586,1697926885889548343),(592,123709890871453),(609,1148557008301646014),(611,1148538315932745878),(612,31435023104301719850483720),(617,126454038601752),(624,4685936913316963360785),(626,31133049881308641494245398),(629,139102583783488),(649,4685936918816468205648),(650,139100100599860),(675,74960337616120477553459252),(681,100617059221556),(686,120411020517526),(695,97866468073524),(696,33249260505569135985737753),(697,131407277514886),(704,38387453349227657217417241),(723,4058720581118245281824),(730,14905446628856040898589),(736,139103657705574),(746,11806488200064608182289),(749,131407076245678),(750,572013781887410217),(753,139101174472756),(779,7181353014),(785,544992736026787872),(799,124807187562548),(800,227057674805310),(802,124805576818740),(803,16913186940),(806,16913186869),(811,38387195238943407223586848),(812,15033172021),(814,1787965337157812228),(816,15033172055),(817,1823994134176776196),(819,1010196854899879905402200621122),(821,16913186901),(823,3547445),(824,1860056469454905382),(830,3481873),(835,12987079838376621506589),(837,37480722203628425615786028),(840,3449113),(843,3547417),(845,118209782145156),(846,3318043),(848,3547421),(849,10920940888539839799313),(851,4685968447862754230310),(852,45640528773177699329056788),(853,3252517),(859,2892073),(860,17046683769),(862,3547433),(865,1783483730447679532),(866,29319661174411294549549081),(867,1819512527466643500),(868,1842030525603495980),(870,138546787024920),(872,1477224662806372377),(873,1787965337627672585),(876,3547447),(877,14942340130748496445506),(879,140204712665183),(887,3547457),(888,3252549),(889,15033376864),(892,3925099952609621029030692009547774545323360284),(897,1720444884026400827),(898,139103255052384),(899,4464580493531446640672),(901,136901479268376),(902,16912924726),(903,14610298737421724516418),(908,118208037281844),(909,1535784652907249672),(910,544988887400325145),(911,1540300897656692758),(912,8032705751221024315005588545470493),(913,138555176222816),(916,138555175993397),(917,1585336894333091919),(918,1139514613868953628),(927,1139532215585316948),(929,12101532530699741241369),(930,3579091724402780610592),(931,3449191),(932,75564984988835240177492022),(933,548888),(936,4685909893919564873760),(944,3481969),(952,139102583488540),(957,999917878962077875),(961,4422080338314117699579800034803847),(969,1117012568181407864),(978,1441187619047702569),(984,96718751479049957876768785),(986,1040449725517127830),(996,15089828501747556081668),(998,138555175993429),(1000,210021687222375),(1001,28412966733120985450618902),(1003,11806488200064608370720),(1022,8486186890875252695064),(1023,127558516768917),(1024,136904231796832),(1033,1585320401322582033),(1034,7261652348774667935541383610040423),(1036,972895730905170073),(1040,3837359667077674434568),(1044,3122248618485311190618611559118967102001831954),(1048,4464580475937247166496),(1060,139103053660317),(1061,3579082704007037354001),(1062,15436062822),(1064,106115556941876),(1066,1657385142521823273),(1067,1657385142991847469),(1072,1491011),(1079,227057674805342),(1096,100616925061172),(1097,104465886789684),(1098,1585320401322909721),(1101,100616455241780),(1102,103366375022644),(1105,1116972980930379896),(1109,257522661221307948269782073352),(1121,1139516820879081524),(1132,118210453495860),(1137,13577299091387939422253),(1145,869298640253255708),(1147,9335043396580154703924),(1148,1139542110049198132),(1150,106108509650960),(1152,3383639),(1154,104465886666804),(1155,3383607),(1158,2287643980713353723924),(1159,97867072053300),(1162,139102919041076),(1165,140204712902846),(1166,100615582687284),(1167,1265559328744988697),(1170,3383679),(1171,1261089810957910024),(1172,84122774044756),(1180,2629929),(1183,8486204919017993150497),(1184,4685968444013859799072),(1186,13577348634285194215472),(1188,140204511518913),(1189,1585320400316006429),(1192,3416405),(1193,3579091739247999762464),(1195,3514721),(1196,1139500876215558196),(1201,140204713017532),(1203,12986944727638283395101),(1205,122113314174702019414515744),(1209,139104060145843),(1211,10330361346456203501573),(1214,4685936901222134317088),(1217,15238595941778422620192),(1218,1441256888481480736),(1219,106114818875444),(1220,689132662241525788),(1226,1010265461440143036156815343645),(1228,122113314174702019078783005),(1231,3383655),(1234,1148541614534819993),(1235,8302007694811181654068),(1238,139102583701558),(1239,12885893184),(1240,1396185707835744294),(1242,11806353092076256960529),(1243,3449161),(1246,31435650401713008331194376),(1247,140204713033950),(1248,572008833883758630),(1249,83572547723273),(1253,3449129),(1254,13614165527149926465544),(1257,1121515609998663704),(1260,139102919516317),(1261,1139538264241840292),(1266,463918594066292758),(1267,84628017354219986402648089),(1269,202317321011297),(1273,29319919527907518889558048),(1274,193520556802080),(1276,138553498271829),(1278,3514697),(1281,3578983638010448625672),(1285,1121522757898338328),(1286,1860056472005124151),(1287,10330613552982870114321),(1288,4686017987458655330359),(1292,1477234008789426184),(1296,1585389670891126816),(1300,32644834489262066062721056),(1304,3578983638010448519188),(1305,1002816059063645395572853194758),(1306,38387859353240413074169888),(1308,29319845686869884097691656),(1310,864776896871931929),(1311,14647012062339038109700),(1313,257506036793998641153001570312),(1318,10330424401798990340103),(1321,140204713033918),(1325,1261030437799796758),(1327,1148555359906676919),(1328,33249260505569136455524390),(1333,67707446749699107198189704),(1336,17046683701),(1340,123709487513684),(1341,720660062951104521),(1344,79170474549257),(1348,1771072099553707761684),(1352,6715317487940734992405),(1357,16711950551),(1361,33249297399054536035139616),(1365,138553900974165),(1369,9150553435095270719608),(1371,2040039),(1381,572014333119815728),(1382,1612380483202383975),(1385,1013428677844271264),(1400,2064505),(1403,126452360929364),(1428,1657391190507003945),(1434,684626311486185496),(1441,85772108734599),(1444,1139540462862303411),(1450,138004548583588),(1453,1130522268155822230),(1455,61151627840759840220136887035445510176),(1458,8782540868951955669640180626825224),(1461,1441187618913329184),(1466,9150454357554480742416),(1467,1396149973036507155),(1468,118210453495986),(1470,88514981232656),(1477,140204712845505),(1479,2109610787560103620623638798213128),(1480,1117015317564457080),(1481,74961370777936233655091320),(1482,14942159953224739758086),(1488,4685896368825487982624),(1490,1117010915222388856),(1495,10330559509787811454981),(1496,138550679609398),(1498,140204712583263),(1500,140204712845487),(1503,4685909891719199383577),(1504,475422778704764485921533329460),(1507,168797668150216573936684183442075429158916),(1518,968378385771675814),(1519,1720444883154100286),(1522,257511175503540295367743766536),(1526,1445673074249859080),(1527,9335169515514481582200),(1534,122408425186410819356295234),(1535,119688342092277903713206338),(1543,29319919473846178935898120),(1559,1148555359906619455),(1563,1013430876934627488),(1568,16711868569),(1569,193520556818524),(1571,1585320401456799761),(1573,4685941425714630213670),(1574,16711950489),(1582,139104999669933),(1584,227056064118871),(1587,8486475169637499846790),(1589,118757524643975),(1592,1661881594988331040),(1593,33249297399069380650074144),(1594,139104999809181),(1598,972895727750684820),(1620,1477237856945774609),(1621,227054990180374),(1626,138551350698048),(1635,1148539962515521686),(1637,11806353092076257116189),(1638,3080313),(1642,1148557007965921437),(1648,1139548159443837116),(1651,9371990951566763212966),(1659,1720444883556638775),(1660,999917878962176135),(1663,707149264137011284),(1664,1040453574143393927),(1667,1139534415682797725),(1671,139102986592444),(1676,11806488200064943972400),(1677,1657385142991724561),(1682,1720444884026400823),(1684,38387453493361538668937248),(1685,170434436251703),(1699,16040902799),(1703,4464580457792821968916),(1705,10330613552982870097937),(1724,4058752127205888016406),(1725,7464233776522854857858349510787138),(1742,9408978983965645013016),(1743,5608377720134768689176),(1744,10201538584),(1754,119687567288493311217205314),(1761,869295345343234198),(1768,1540282755446136851),(1769,10920940892388331790341),(1774,10920940892388331913241),(1783,1585336894333091927),(1785,1720444882952609847),(1790,1121496371297116214),(1798,13577290084189959888937),(1799,8486367034860347514944),(1802,14905446628856175190060),(1847,257522660298858163390787141640),(1862,9150287705672744869909),(1865,9371648634557662142485),(1867,8264843990133075779605),(1872,9408965499558397722799),(1887,3579091711206292094993),(1898,194070715285591),(1900,69825901371479),(1916,136904231796888),(1919,140204712779966),(1925,14508622639542324716273681),(1927,32039855016569794759639046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e08b80671145 0x57c0e181d305f9 0x19bc350809682c7 0xbf617280c0812f) (w 0x1efc07484430fc1 0x21e4133879c81d3 0x22c4122884b04cf 0x7ec0894309956e)) (q (w 0x1a5c35e876114b6 0x1d0439d83d90db2 0x34c03789f51042 0x6dc13340d381be) (w 0x165418480d3036a 0x34e55b888b1162 0x66415682151399 0x1bc06980e881bf))) (q (q (w 0x140434540d38f7e 0x14e442b85e7078a 0x1cdc3ae87430e56 0x34a074c4690e02) (w 0x4c400840d38c16 0x34e24580d28023 0x1962089c71b0911 0xbf453884ab01a6)) (q (w 0x21e2069c0c10052 0xafa0ccc1b71292 0xae409241fb8b76 0x66443c8895048a) (w 0x1654305806f1162 0x3672092c61b156e 0x261452941999772 0x31cc3a085c30dde)))) (q (q (q (w 0x4944e942158a86 0x1964030848b1716 0xa425580d305fa 0x5b413140298182) (w 0xa430a80c080c3 0x34e01a88648053 0xa60608c410051 0x267c49287d11029)) (q (w 0x6d403a41258b8a 0x3b544ca40758f4e 0x19436987c91b6a 0x139426e81050992) (w 0xf5423481b701b6 0x98e76a854080cb 0x1a32133c1b70fa5 0x3b5439042ad98c2))) (q (q (w 0x141415681450da6 0x139408280db036e 0xa8e1518efe855b 0x57c0b181dd02f1) (w 0xec40ee822882c7 0x163c4de4179875a 0x141402e41dd87aa 0x1e603c84828453)) (q (w 0x2c0d081d9057d 0x142005c1c70132 0x6743c9809d02d6 0x5ae0e3832d0342) (w 0x7f40b084d102f5 0x39400e86ab05c2 0xd9415a86630d86 0x37441eb869d06d2))))) (q (q (q (q (w 0x24044b58ccb0746 0x1cd4377866f0d42 0x11a42a087410e6e 0x254a00ec32f0362) (w 0x202072c1b109be 0x2372040c58f07aa 0x182455b88c70232 0x21aa08cc0c10052)) (q (w 0x58655b82510216 0x2adc12889e710d5 0x1f9c76c87f082f7 0x1eac76c87a0833b) (w 0x1f120d0c79f0f46 0x1d0434b80cd03ba 0x36c45540cd8a82 0x33428287cf11be))) (q (q (w 0x184c2c182e51386 0x2adc014803d033a 0x46423480c1034a 0x30455b81a105d6) (w 0x7660e680cd8052 0x17443682ad10d5 0x1eda02ec50510c2 0x176707805d0452)) (q (w 0x222443a810b09c9 0x67402e87cf11be 0x2adc014803d05d6 0x464394405d8182) (w 0x76606081d900ba 0x2f44f98a3300fd 0x235c3a2808509ba 0x3b641978ab7112e)))) (q (q (q (w 0x99c08481050202 0x383c03fc7fd0a0a 0x1a5c04b4085956e 0x150c04bc7410dde) (w 0x2224234858700ca 0x1f3c46f88a911d2 0x2adc0ce81cd010a 0xf40ec80cd034a)) (q (w 0xa417580c10052 0x2143948119010b 0x2adc03f40858182 0x71c0d681a080ff) (w 0x114707832f0a0a 0x3bc3308ab7033a 0x7fc06080850052 0x3bc33081190052))) (q (q (w 0x682042c029010a 0xdec14281791d7e 0x279c435807f10fe 0x150406d87410d2e) (w 0x2adc76c846905ba 0x304014803d0a0a 0x1fc76c893e80ff 0xa401e819d010a)) (q (w 0x5e203fc0c1156e 0xa3c085890d06c6 0x36c042805d10ea 0x237c0ce87cf0356) (w 0xa401e8ab700fe 0x270c264405d8182 0x2f61bd828502f2 0x19603280971129)))))) (q (q (q (q (q (w 0x161c02e80bd1112 0x36c0d583d508d2 0x1f3c46f88a911d2 0x21455b819d00fe) (w 0x1760608029007a 0xbaa03fc91f13cd 0x46402ec02900ba 0x176060805d0e52)) (q (w 0x30455b8ed90b81 0xa40ff802901de 0x17407786610232 0x2884328405d8052) (w 0x243434b83630e82 0xb740b0817b01b6 0x98a042c3950c36 0x21623480850dbe))) (q (q (w 0x214435874904c5 0x216234861b156e 0x42c4868363032d 0x25e04282dd01b6) (w 0xaf448089b70035 0x1ee439a87390572 0x132c03f854318e6 0x11a44df82df0b86)) (q (w 0x98a00dc58707aa 0x11a404b801b09fa 0x161c032401b810a 0x21b43db886b10be) (w 0x2adc23480850036 0xa4060803d10c2 0xa455b85c08037 0x2ed413140658182)))) (q (q (q (w 0x30401e846900ca 0x6e02e801b0052 0xa400d81ab011d 0x6c01487708037) (w 0xf402283108037 0x622032c0c10052 0x1fe30d82df064e 0x13f43a288b30039)) (q (w 0x174032832f00fe 0x6c09b874b0072 0x26b40608029007a 0x6c443c401d8052) (w 0x6c0228039003a 0x1dc40608029007a 0xf401c801b006a 0xa417580c10052))) (q (q (w 0x6c014864c8037 0xa401e80168037 0x1143e740178182 0x11443c401d9112) (w 0x31c16040358f7e 0x6c2998723002e 0x1f0200bc6090182 0xe0c0f5404581de)) (q (w 0x17608084810a42 0x36c197826905c9 0x162032c0170182 0x216047807f8962) (w 0x3042998ab71415 0x26fc2258188812f 0x7fc30d8521134a 0x26b404785dd0962))))) (q (q (q (q (w 0x3043918085012e 0x6c30480290a66 0x1c2a00bc065002e 0x3040148045018e) (w 0x5e03280170c12 0x30429981870e45 0x5e30480170036 0x21e200dc03d118d)) (q (w 0x6c063801702c6 0x90a01ec0290182 0x21bc0c58735188e 0x170410b8505135a) (w 0xa8c39f4065956e 0xd403281ff19aa 0xf445c88af10f2 0x30400d80c7002e))) (q (q (w 0xf54362403d8052 0x50437883f880cb 0x119434686ff0e1e 0x2b2c1f88cab0a12) (w 0x1bc1ea858904be 0x25e37c853c810b 0x30409b84b500b1 0x170445780650052)) (q (w 0x31c01e88b9156e 0x16601480c10036 0x7fc0d981fb032d 0x23c06982fd0bba) (w 0x2adc45c85c100b2 0x30400d80c7002e 0xf601e83950052 0x7d416f819f058d)))) (q (q (q (w 0xa5c3ce405983fe 0x97c270810109fa 0xae444588b3010a 0x26b4148825900b2) (w 0x14cc02184f3051e 0x9041608017156e 0x30400d80c7007a 0xb1202cc2fd0052)) (q (w 0x17740ff81f50c36 0x34c0eb8c3700fe 0x164160808f0962 0x14cc12084f30086) (w 0xa400d80c7007a 0x182400b80c1156e 0xa64d6870c802f 0xe601c82c10e09))) (q (q (w 0x5a01ec14d0089 0x9c447140178c0a 0xd4c07182f880b3 0x1e72032c1bd0686) (w 0x2202035c7e100d6 0x23a44728d25018a 0x22e203fc5a50c2e 0x2446a40858582)) (q (w 0x4628d8010817b 0x1a1c5fe845b0db5 0x370a060c1b11296 0x1f9a066c12b05b6) (w 0x22ba021c8dd0086 0x9b45ee40db810a 0x416295848481df 0x6d415d846f0159))))))) (q (q (q (q (q (q (w 0x1fc466406980d2 0x2b600488ba80ff 0x542084c4db0ccd 0x206208cc1bf19fe) (w 0x16d40f6412b87be 0x5460d886228283 0x2a6087836b0151 0x5862ca87d90fce)) (q (w 0x58e028801705cd 0xa2c17b8b771051 0x1bbc36c86970fae 0x6a430788310eee) (w 0x7ec4b1417986d6 0x17142d3417b9236 0x84c1e0418786d6 0x28e41948333087e))) (q (q (w 0x6dc1348a311512 0x11a40378b8f0572 0xc3c3e0418b8b2a 0x67631f855e832f) (w 0xa020cfcda10f95 0x1420d0c13d00fa 0x1454112823d0602 0x5c03b82530222)) (q (w 0x444113823c835b 0x4f40d0807d040a 0x1f600b8261035a 0x140426e8329015d) (w 0x6543838aa31062 0x11a41b581b11a52 0x22cc43287e115ee 0x65630180af90c2)))) (q (q (q (w 0x6543f8807b02a1 0x13640d8865682a3 0x23bc3f6836b08d2 0x54446d88b710e2) (w 0x256403e858303be 0xed400b82f30d9a 0x22dc30386cc82a3 0x620cac017028e)) (q (w 0xaa41128a29047a 0x68403b82530222 0x1cdc4a882f304c2 0x35a00cc0170a86) (w 0x3e429485230c8a 0x89411c813d0caa 0x17c42e182a9046a 0x186c17982610bce))) (q (q (w 0x2b3411a40f9802e 0x5c17982a90bbe 0xe7c2e18c2e835b 0x8f407c81ad18e6) (w 0x1d04377861b064a 0x1cec3b08735133e 0x6411688db0a86 0x25643f684d90362)) (q (w 0x6b600b88b705e6 0x158c02885af01f1 0x33c24483c303e2 0x80431f82ef05aa) (w 0x55c00c822d035a 0x1cec3b0873712a2 0x1fb426c81b10a86 0x11a445b82f312b2))))) (q (q (q (q (w 0x77c03e4019802e 0x51c0ca801901f3 0x5c0cb82f302a2 0x2d241764019833e) (w 0x13643f380f70696 0x5020a3c0170996 0x3044a586870556 0x96c07340c18362)) (q (w 0x11a42ab87e10742 0x2bdc06082b90f4a 0x190c5ef82110b86 0x1b6437786031362) (w 0x255c3b589250eee 0x1dcc3b08b290eea 0x21841b585970c1e 0x13a060c01915e2))) (q (q (w 0xbb42fa852b041a 0x18ec4b986351092 0x5c07b834b0e32 0x1fc403d82fa809f) (w 0x11a470685af009e 0x1d8400480c10f9e 0x2bc42cb860f0ee6 0x1ee11784510032)) (q (w 0x5ac05c86bd0019 0x38345c8800f0ece 0x1e42d785bb0b72 0x3dc38c804f122a) (w 0xe843d381b10fda 0x21c41b582b90f62 0x5c08f83950c7a 0x1fb40e58966801b)))) (q (q (q (w 0x383446d85af009e 0x1bb43b08957021e 0x181c366800d0dd6 0x11a445b85950f96) (w 0x82c13b400d802e 0x47c0df83bb198e 0x1fb400b88c50a5a 0x11a43e586cd066e)) (q (w 0x1e40ed404f802e 0x17f43d380c30f6a 0xafc17689b5011a 0x3c05f820d06c6) (w 0x6fc00f83e9027a 0x3dc1a589d90e32 0x7e00b88c5023e 0x13640d88c7102b5))) (q (q (w 0x2384296801f0fda 0x11a445b8595118a 0x1fb200fc61b0c52 0x150c5af84d90696) (w 0x47c0334079802e 0x6c43f680f70e32 0x255c24787a700f2 0x1bb44db89cb0ec2)) (q (w 0x186c00f86e90dd6 0x11a400688ef009e 0x1f2c46282b90b2a 0x6403d88b710e2) (w 0x1c4d7400d802e 0x7e6d080170033 0x6600b800d0031 0x3682027c2250221)))))) (q (q (q (q (q (w 0x1c44240198032 0x3400c80678f96 0x77c057400d802e 0x31c03e89590b06) (w 0x5c179848b0c8e 0x6600486b90c02 0x37cc234832304ad 0x1bbc49287611a32)) (q (w 0x1dac3b982130362 0x183c4e08ba10eee 0xdac0b385930572 0x1ae400b85050c02) (w 0x240068019045e 0x67200cc00d016a 0xbcc129827b04fe 0x641714079802e))) (q (q (w 0x19c00f800d801a 0x22ea006c017001a 0x8bc3018009177e 0x7e06c87e08033) (w 0x3ec007852b0535 0x18ec68788f70b72 0x5c38c89d90696 0x1f842c8814a80cf)) (q (w 0x22cc299813700ce 0x2445d86011172 0x1c7203dc01705e6 0x28d203dc07b0996) (w 0x22b445d807b0b26 0x8bc30181b70012 0x118200cc00d0032 0x354c51f8bc717fe)))) (q (q (q (w 0x86a03dca4d141e 0x1e740da81531502 0xbbc06780e304ca 0x5c179820105aa) (w 0x16ec0e9827280fb 0x7bc2f1863f00fa 0x203ec01705e6 0xaec6a98a0f1ba6)) (q (w 0x9341a6408d802e 0x25a057c533025e 0x42c28289830e3e 0x87409e80af115a) (w 0x4dc526808d0f3a 0x1ddc35e86971166 0x255c4fe876b1202 0x18a42c9860f0eea))) (q (q (w 0x22ec0e1802502de 0x23600b85e30012 0x4145ad8ce1001d 0xb2417f80e30972) (w 0x2644ec812f07ca 0x70c012821d027a 0x22b2012c0170bc6 0x21bc458802500a6)) (q (w 0x2340da85370f3a 0x2445d81370a66 0x1f42c9860f0ed6 0x7c265887915e2) (w 0x21e403e88bb1166 0x218400680090032 0x14e00b8056803f 0x4bc49380710279))))) (q (q (q (q (w 0xf3c1a6877b0202 0x1bc6218a1909fa 0x4dc29987190972 0x37bc45d4057802e) (w 0x178c02b40718012 0x3446a74057802e 0x14f45ff8a3f0cba 0x6ac4a58977149a)) (q (w 0x1c445680570fc2 0x27f44ab8af1003e 0x183c3bb87750d2e 0x22cc43c807d0b26) (w 0x6400488611176 0x2ebc03d4019801a 0x7e26a84cd036a 0x6611786030031))) (q (q (w 0x23b202bc29d05dd 0x4dc26584d700ce 0x22145df88c50a66 0x48414d4067916e) (w 0x5c38c85fb0bf2 0x9bc750800e80e3 0x5c30d89d9057e 0x1c44ed820300f7)) (q (w 0x23b4462834b0a5a 0x5c17988b7018e 0x1a4439d801e80e3 0x20c034867b0cfa) (w 0x1ea00fc4cb08c6 0x23bc2dd85b90a5a 0x231426580670c76 0x23b41a588b7018e)))) (q (q (q (w 0x21c0304067802e 0x14404e81e314d6 0xcec1d0830d0552 0x1b744b583231c2a) (w 0x28fc33180a30382 0x1e9c02d83f50206 0x28e409f84350912 0x4dc25c88e106e2)) (q (w 0x5bc47684690a66 0xb2c06388c50e32 0x1a5c37781b7116e 0x1d8439b89510e82) (w 0x18600b88950e76 0xdac63a8d2b1725 0x22dc06388c511de 0x1952034c8ed110a))) (q (q (w 0xa6c67c857302d2 0x14b403884a30ef6 0xbb42fb85fd00d2 0x1d0436c8061019e) (w 0xd2c38c8067112a 0x4dc25c887110c2 0x23144768533001a 0x221417988b7018e)) (q (w 0x2662030c0170032 0x40c3a086630dde 0x28e409c889500be 0x1fb474684d9007e) (w 0x218444281b700c2 0x238445b800d026e 0xfe00c846910e2 0x12c03a808b0585)))))))) (q (q (q (q (q (q (q (w 0x13f45c88bef079e 0x4bc67c816d094a 0x14cc09b84b9063a 0x55c45b80c7118a) (w 0x178c10085fd0506 0x12e00b82f311da 0x13640d586a918cd 0x17f402587ed1686)) (q (w 0xa0c1778201019e 0x4dc25c803f0bc6 0x23b42348533001a 0x6445b80c7118a) (w 0x7ca01fc01705e6 0x80417481f7019e 0x12e41a5840f0bfa 0x231447684690a66))) (q (q (w 0x165403788b7018e 0x22140db8137007e 0x12e00b800d0032 0x12c3f68e8d0315) (w 0x238445b8861110a 0x3409b803f10e2 0xa1c5d2404b8032 0x13f41e7877b094e)) (q (w 0x17e00b8c0f0992 0x312c15983d303d1 0x236c10c823f0392 0x6d429b87a7004a) (w 0x132c26684d500be 0x1bc47088b7026e 0x4ec47781c30b2a 0x5c23485330bc6)))) (q (q (q (w 0xbfc07183a880bf 0x17c42587a716ea 0x5c2f181c300a6 0x38c5c8827c80bf) (w 0x2240458025174a 0x7c0c687a7010e 0x23bc0e188e10996 0x17c06785e30276)) (q (w 0x23b445b80c7118a 0x5c29981370972 0xbfc0718254803f 0x103c0da87a716ea) (w 0x4dc25c82ed0bfa 0x5c02985e30a66 0x18e401888da804b 0x3c27e85b90a26))) (q (q (w 0x2e940b680a117de 0x82c10680e3027a 0x17c067801f004a 0x12e438c81c313b2) (w 0x4ec4778595026e 0x231429988ed0bc6 0x5c23488b7018e 0x3a3426c8442801f)) (q (w 0x1bc025800f0fda 0x3409b8861007e 0xc6c00c8871116e 0x13f4072400d8032) (w 0x61c075400b8016 0x183422a8ed9115a 0x294c1c882a4801f 0x298410a85c30996))))) (q (q (q (q (w 0xb941ea82190572 0x22ec620861b0036 0x11542c38469001e 0x46a00cc0170c1a) (w 0x26243ce834b022e 0x640d881b90fc2 0x5c3df80350d9a 0xb4400587e08033)) (q (w 0x1e408882930192 0x1dc1ea892904a6 0x9840d080450006 0x14cc17980a701d6) (w 0xe543068455156e 0x343df8019006a 0x12bc63e400b802e 0x279453d8080803f))) (q (q (w 0x26240df801f008a 0x2c15c83370fc2 0xd400788bb08d2 0x6430684550f7e) (w 0x462007c017001a 0x280c4f2805b0202 0xf5445d800b0432 0x4d408b8045012a)) (q (w 0x6e43f089890f3a 0xd43df800f0362 0x343068ab708aa 0x5c02b400b802e) (w 0x660c387c4801f 0x51c07b81bf00e5 0x383426c85af02c2 0x12bc50684690a86)))) (q (q (q (w 0x1d844ab80190156 0xe8437286eb0dda 0xdac17285950572 0x31c02286cd156e) (w 0x5c006860d0016 0x5cc26582148033 0x31043e78469003f 0x6417285950572)) (q (w 0x183436680c7008a 0x181c00b800b001a 0x310400640198016 0xbcc053800e804b) (w 0x6643e74031802e 0x5241a580310152 0x11401287c509a6 0x183455b86cd018e))) (q (q (w 0x5c00c800b001a 0xf200cc00b0c0e 0x34005860d1882 0x13640c087ac804b) (w 0x19459a8c730996 0x367c30a85c505ca 0x2adc26985330d9a 0x5c12887b908d2)) (q (w 0x1454071403f8c0e 0x178c23a83b30097 0x181c00b87b90d9a 0x9401e803f034a) (w 0x34306800b0032 0x2c08a800c8017 0x2194006860d007a 0x1adc351400b8016)))))) (q (q (q (q (q (w 0x2f7c23b40199026 0x2494348895716ee 0x1b9437486ed120e 0x6dc1b587d70ea2) (w 0x181c00d40258572 0x6e063801a807b 0x201fc2e50019 0x290c45c8107066e)) (q (w 0x914037823b0042 0xae42ca88bb08d2 0x5c0db85dd0432 0x1c243a083068003) (w 0x6dc13a806f16ca 0xfc2ca80010572 0x237a000c00b10c2 0x165415c8025003e))) (q (q (w 0x181c46e801b05ca 0x40c788b108d2 0x343068ab710c2 0x1b42000c00b036e) (w 0x31cc3af8487136e 0x21940db8dfd021e 0x91415c858708d2 0x3455b886b007e)) (q (w 0x6a010c0010016 0x21940db8873003e 0x2adc435858708d2 0xfc15c800b001a) (w 0x181c000802110ea 0x23f2000c00110ca 0x2adc17a88bb060a 0x183422a828f115a)))) (q (q (q (w 0x60a00fc01705ca 0x4243f081ab172a 0xea436386c910a2 0xf641b1836f039a) (w 0x1e7415482b307a6 0xc1411f85710d4e 0x37c10c88b315ee 0x5c2c4806f08d2)) (q (w 0x960b888ba8043 0x940ba801911f9 0x22b400f88b90042 0xb9410c8589051e) (w 0x183455b845510f2 0x7a4353401f802e 0x35e2010c4cd09aa 0x960898f0f0206))) (q (q (w 0x1a6419e815d0629 0xcc432e86e10d8e 0x140401280e101aa 0xacc01080e90a26) (w 0x37c11f83d307b2 0x2204234806f0ae2 0x14e00b85c50432 0x8fc1e982b30041)) (q (w 0x8642ca806f0ae2 0x3d44f540218b8a 0x8642e2802100af 0x33c16b40218b2a) (w 0x140415480250752 0x15c4289823f07a6 0x840e1846900de 0x14c428831d006e))))) (q (q (q (q (w 0x165410c805702de 0x181c00b801f0b8a 0x12c0af4021803e 0xde00b81c308ea) (w 0x7c010887f1556 0x13641074021956e 0x28f43ed80dd0097 0xc140de879080a7)) (q (w 0x5c26b84d911e6 0x1fbc5be847480bf 0x9406780dd05ae 0x144c1e983d90a02) (w 0x64234806f0ae2 0x14c2e2805700be 0x86400f85950042 0x6600f8607002e))) (q (q (w 0x1f9c048893f0095 0x4dc55b80210032 0x1cb40bd4019803e 0x181c00b8889110e) (w 0x7c147887b01da 0x23c2010c16f0032 0x181c00d803703f2 0x8600c801f0042)) (q (w 0x9600b82d90f51 0x9417a80650f55 0xbd43f74025802e 0x5c09b8e9301ba) (w 0x12c12580248097 0x14c3038ab70036 0x6400f82190042 0x6940488a388043)))) (q (q (q (w 0x884296824f04d6 0x1bc30a84b505ea 0x8443f88df08d2 0x218400f803f0032) (w 0x4dc0068ab70a66 0x6600b80010016 0x2194303803710e5 0x7e00c800110be)) (q (w 0x1cec3b086071af5 0x27d41e285070a02 0x2a440d581131282 0x1bc00f87d90376) (w 0x4dc4308dfd08d2 0xfc2c4800b10ca 0x3455b801910d6 0x12d417a8bb0803f))) (q (q (w 0x217c00f88750c2a 0x4dc000801910ca 0x14cc0068ab70016 0x5c1004001802e) (w 0x3600b82e88017 0xbba00cc01705d9 0x5c078401f802e 0x9600b82d28043)) (q (w 0x82a01fc01705a9 0x5c106404b802e 0x15e00b85e280a7 0xd5a02fc0170695) (w 0x5c4494061802e 0x1a600b835880cf 0x8f2038c0171139 0x5c2a34073802e))))))) (q (q (q (q (q (q (w 0x1e600b855280eb 0x1c6203dc0170add 0x5c461407d802e 0x21e00b88f88107) (w 0x2242044c0171209 0x5c487408b802e 0x24600b891c811b 0xa2204ac0171781)) (q (w 0x5c1464097802e 0x28600b82b6813b 0x32a051c01701ad 0x5c00240a7802e) (w 0x2a600b8184800b 0x1b32055c0171135 0x5c07940af802e 0x2e600b8986816b))) (q (q (w 0xb6205fc01711b1 0x5c1e540c1802e 0x32600b821c8187 0x91a065c017134d) (w 0x5c17940d1802e 0x1e00b800681ab 0x48a00ac0170029 0x5c0ea40d7802e)) (q (w 0x37e00b826081b3 0x592070c0170219 0x5c11540e3802e 0x39e00b819281cb) (w 0xac2074c0170505 0x5c01140ed802e 0x1cc03b804e802f 0x35406f800f0342)))) (q (q (q (w 0x8e635813c801f 0x13e4658ab706d9 0x1bca03bc0d501f1 0x5e403540f18002) (w 0xa3c456406b9172 0x180c06d40f38c0e 0x340207bc00101eb 0x7c00580c30bfa)) (q (w 0x333408e88ca8017 0xdac07588d100ee 0x7e000800710fa 0x7c027c5dd009d) (w 0x1c43e88af015e 0x22bc30380010f86 0x16043f2401f8002 0x232c192805f0b8a))) (q (q (w 0x3c44688ab70062 0xdb2061c01f0002 0x30c43e80570062 0x22ba018c001115e) (w 0x44698031009e 0x3a5c0d387a0809f 0x86401b80650fca 0x3c44688ab71196)) (q (w 0x234c018804f10fa 0x7c09b8001115e 0x7e00088af0c0e 0x445e80010cc1) (w 0x6443ce401f803e 0x1d8417b8d1b0202 0x33dc3c687890db2 0x12b4458859115ee))))) (q (q (q (q (w 0x3ac45b836b003e 0x7c3df808500ee 0x642018c603015e 0x346c3d380cb040e) (w 0x3c2c186410eb6 0x236c2e284ad01d6 0xdac03b80630f96 0xc403187cb110a)) (q (w 0x3e00f80af018a 0x3ac18d40318c02 0x7c03180310f96 0x284407b400f801e) (w 0xc60f286010b22 0x314442836b0075 0xc400f806311da 0x26c04c8040806f))) (q (q (w 0x324695802d027a 0x13cc02f89d900fa 0xb60e7851b018a 0x1fb40198a331331) (w 0x2ddc10f87a7005a 0x1b6434b87470baa 0xdc3c687870dde 0x23b4062888506d6)) (q (w 0x4dc470863d10c2 0x55c46d85c5001e 0x181c00f80630062 0x7c0318031116e) (w 0x14401f8018805b 0x15f410886708033 0xc63b584950b86 0x78c028803f0129)))) (q (q (q (w 0x221c3cc81cf0406 0x1dd44fe8ca90062 0x1ffc0078591199a 0xac01783c301d2) (w 0x3542af842f079a 0x155c0ef80d1003e 0x58c119400f805a 0x15ec2be83df044e)) (q (w 0x89c00c402f8ace 0xa640094019810e 0x80c017801919ce 0x1ffc031800f11da) (w 0x157c21783cd0056 0x34400f863d01aa 0xed4016855703be 0x3fa007c01f00c6))) (q (q (w 0x3c30188b115ee 0x236a009c00101ea 0x177400740199536 0xac54d88848057) (w 0x7c05780c50032 0x2fb43eb40198026 0x10c06e81a900de 0x415c85dd1162)) (q (w 0x23b2015c019001e 0x974569402d8e46 0x1af40a282a1034a 0x3742b6874d0d2e) (w 0x4dc28d8d070fb6 0x1bc10c80930956 0x21fc2e28589018a 0x36c01680c5110a)))))) (q (q (q (q (q (w 0x400980190056 0x28a009c01f001e 0x146c09581290aba 0x662568557023e) (w 0x32015c01f0026 0x66c02080b702fe 0x340404c812f0bfa 0x146c4ec80ed04ba)) (q (w 0x2bc0158da0801b 0xac00c87ca8057 0x7c0098ab7015e 0x1fc301806a8033) (w 0x1dac37789250baa 0x21842c9860f0eee 0x7c31e848b0002 0x1752015c00f0032))) (q (q (w 0x7dc3d38ddd1272 0x17c00581c5001a 0x18f428d8595072a 0x7c55b800f0572) (w 0x3a3401981588017 0xac01688b70016 0xdac15c8019026e 0x4c55b800f0002)) (q (w 0x3600080f50017 0x3401680c51109 0x40098ab70016 0x36300800b803e) (w 0x3453c86070015 0x6c026400b803e 0x3e303800d8c8e 0x1142009c14f1189)))) (q (q (q (w 0x92457840198016 0x2c02380010032 0x3c2a00dc2e50033 0x1f8c154879f01ba) (w 0x74405483b10182 0x1034353887b06c6 0x11400982190b8a 0x4e3068595115a)) (q (w 0x31c04285dd0b81 0x640098ab70c8e 0xae00f800b0036 0x183422a85dd0069) (w 0xac00d80190c0e 0xbc147884c805f 0x6455b80130056 0x2e005801f0036))) (q (q (w 0x2342009c0ad116d 0x180c0094019817a 0x181c016401b8016 0x4c4778001012e) (w 0x400c801b0016 0x6e17280198016 0x7e036846d0101 0x2354296809d13f1)) (q (w 0x2a6c00088af0016 0x84011402b8032 0x4040f080cb02aa 0x12c400f89e50f56) (w 0x743e788df0572 0x18340228ab70016 0x401582eb0032 0x16c737401d8036))))) (q (q (q (q (w 0x27c16780b306c6 0x148410c84a1035e 0x2d540c44021839e 0x13ec20085bd085a) (w 0xeec2a8804b0042 0x7c3c781cf04ba 0x1743dc85210572 0x23c26989e50202)) (q (w 0x740fa8c4d0f8a 0x6c00082eb008a 0xac00c860d156e 0x640008800803b) (w 0x1f3445d401f8056 0x64005800103fe 0x3cc391400b8056 0x6c015801d012e))) (q (q (w 0x64000801f0016 0x404b8723109a 0x6455b801f0016 0x21c200cc22f0017) (w 0x2c43480191536 0x600580290002 0x4f2005c6030019 0x406a809101be)) (q (w 0x23405a813c801b 0x6600080e3004a 0x22e4080807900e5 0x3842c286010162) (w 0x641ca80e3019e 0x343df80051162 0x36457800101ca 0x3600682e5116d)))) (q (q (q (w 0x2acc00cc027055d 0x1cc11180790606 0x354012860311da 0x181c00080e301c2) (w 0x36172800d0037 0x1e41818431055d 0x38406a80250446 0x7ba00ec00101c6)) (q (w 0x38445b801d00e6 0x34031801d8002 0x3600680630036 0x2a00dc2e50039) (w 0x6c303801b001a 0xc0c00c869a8017 0x36012822300f2 0x21e400680731969))) (q (q (w 0x38407180d501ce 0x13aa006c00b0002 0x2c06a80010106 0x6c006866b001a) (w 0x5c1b1897c8017 0x2c15c8001002a 0xa9c02c8142801b 0x2dac1558703128a)) (q (w 0x1dcc37789250ec2 0xae400a87770ed6 0x171400580010b12 0x22dc009860f0033) (w 0x400288b10b12 0x4c4034401b8016 0x1c2c4578245019e 0x2c00d801d9536))))))))) (q (q (q (q (q (w 0xf2400080051162 0x2c00288b1003a 0x12c030401b8002 0x180c00d401d80e6) (w 0x33c05380ee803f 0x945f281590422 0x236c2c7806f002a 0x860058001000a)) (q (w 0xd8c320875b021d 0x1446d8589002e 0x5e468800b0002 0x21541b181250eb5) (w 0x5c3e584b90042 0x162447682b911a2 0x7c46d85c50016 0x2a2200bc001000a))) (q (q (w 0x4410881c51d1a 0x1f2c010836317ba 0x236c4768017001a 0x540028025003e) (w 0x2c15c801b0002 0x36400e80d6801b 0x5f414a40118002 0xb343c140158002)) (q (w 0x5407e81e7014e 0xc02484010896 0x5dc0d182370bb6 0x1546a3829f098e) (w 0x2ec29680a514be 0x140128131071e 0x186c00083950016 0x23b400688ef0022)))) (q (q (q (w 0x1cc62e4003803e 0xc261838d070e 0x7c47688ef0c36 0x6c3038001001a) (w 0x2d0c045826c8007 0x1e411b8c410002 0x4c403380690156 0x4001800b000a)) (q (w 0x8dc0458b428007 0x19c055807904da 0x14098800d80d2 0xc82008c0010016) (w 0x1400640158006 0x52006c0010016 0xe00188ad007a 0x162430786010031))) (q (q (w 0x1445888b70026 0x54118800b0002 0x2c134870a8027 0x2343f08071064a) (w 0x49c09e807b019e 0xbc4069800d025a 0x5340008013004a 0x20c57840038006)) (q (w 0x19c099813d00a6 0x22dc05080b9019a 0x40128879115a 0x15c13c400d8006) (w 0x284033813300ea 0x43018885118a 0x2bc2006c00d0006 0x2fc45640138072))))) (q (q (w 0x56001800110f2 0x1dac43785050025 0x14458858d0c1e 0x2c000848b0006) (w 0x180c006800907c6 0x42004c00d05c6 0xc43d80091882 0xe0018879029a)) (q (w 0x18345bc800f0029 0x401280090006 0x1c77c8008801b 0x824006848b0006) (w 0x22418182370526 0x2c00180a10172 0x8025000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h106 h114 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,(R u101 Z1889 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z190 u100 100),Z4073,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1107 85),(R u121 Z2109 121),Z3399⟩,⟨Z512,Z1384,Z2385,Z3653⟩,⟨Z710,Z1588,(R Z2646 u123 123),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R u37 Z1913 37),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z343 79),Z4097,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1169 85),(R Z2217 u123 123),Z3458⟩,⟨Z546,(R u85 Z1488 85),(R u79 Z2418 79),Z3719⟩,⟨(R u79 Z775 79),(R (R Z1631 u28 28) u64 64),(R (R Z2698 u100 100) u120 120),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),(R u37 Z1971 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R u101 Z2304 101),Z3519⟩,⟨(R (R Z589 u28 28) u44 44),Z1529,(R (R Z2460 u44 44) u64 64),Z3764⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1704 65) 101),(R Z2803 u120 120),Z3930⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4051,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1065 85),Z2020,Z3323⟩,⟨⟨Z474,Z4156,Z474,Z474⟩,(R (R Z1309 u25 25) u28 28),Z2347,Z3603⟩,⟨(R (R Z644 u5 5) u15 15),Z1550,(R (R u114 Z2591 114) u122 122),Z3829⟩,⟨Z821,Z1809,(R u56 Z2869 56),(R Z3950 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3995 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z925 114),(R u101 Z1894 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z287,Z4078,Z287,Z287⟩,Z1128,(R (R Z2139 u41 41) u44 44),Z3424⟩,⟨Z521,(R (R Z1392 u92 92) u123 123),Z2394,Z3660⟩,⟨Z720,(R u79 Z1595 79),(R u56 Z2654 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1934 101),Z3158⟩,⟨⟨Z370,Z4101,Z370,Z370⟩,Z1182,(R Z2222 u123 123),Z3489⟩,⟨(R u79 Z551 79),Z1503,Z2425,Z3735⟩,⟨Z789,(R Z1653 u92 92),(R u101 (R u85 Z2742 85) 101),Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1031,(R u101 Z1986 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,Z2325,Z3525⟩,⟨Z595,Z1536,Z2474,Z3789⟩,⟨(R u79 Z809 79),(R Z1737 u50 50),(R u56 Z2813 56),Z3935⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,(R u85 Z1073 85),(R u56 (R u36 Z2028 36) 56),Z3333⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,(R (R Z1337 u92 92) u122 122),Z2358,Z3616⟩,⟨Z651,Z1558,Z2613,Z3854⟩,⟨Z830,(R Z1813 u100 100),(R (R u56 Z2881 56) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R u101 Z1901 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4084,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3434⟩,⟨(R Z533 u15 15),(R u21 Z1455 21),Z2409,Z3666⟩,⟨(R u79 Z757 79),(R u79 Z1599 79),(R u56 (R u36 Z2664 36) 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1938 101),Z3193⟩,⟨⟨Z400,(R Z4117 u106 106),Z400,Z400⟩,Z1193,Z2268,Z3505⟩,⟨(R u79 Z557 79),Z1513,Z2429,Z3752⟩,⟨Z793,(R (R Z1657 u92 92) u128 128),(R u56 Z2767 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1039 u92 92),(R u101 Z1997 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z460,Z4138,Z460,Z460⟩,(R Z1232 u120 120),Z2333,Z3574⟩,⟨(R Z612 u92 92),Z1540,(R Z2485 u128 128),Z3816⟩,⟨(R u79 Z813 79),(R u36 Z1770 36),Z2832,Z3941⟩⟩,⟨⟨⟨Z162,Z4062,Z162,Z162⟩,(R u21 Z1078 21),Z2046,Z3341⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,Z1341,Z2370,Z3620⟩,⟨Z674,Z1571,(R Z2619 u59 59),Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),(R (R u56 Z2885 56) u64 64),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R u37 Z1907 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u79 Z331 79),Z4090,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1159 85),Z2203,Z3445⟩,⟨Z542,(R u85 Z1481 85),Z2414,Z3707⟩,⟨(R u79 Z771 79),Z1620,(R u114 Z2675 114),Z3903⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,(R u37 Z1959 37),(R Z3209 u122 122)⟩,⟨⟨Z404,(R Z4122 u106 106),Z404,Z404⟩,(R u56 Z1200 56),(R (R Z2275 u100 100) u106 106),Z3512⟩,⟨Z566,Z1517,(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114),Z3925⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u85 Z1060 85),Z2011,Z3318⟩,⟨⟨Z470,Z4149,Z470,Z470⟩,(R u121 Z1274 121),Z2342,Z3579⟩,⟨(R Z616 u92 92),Z1544,(R u114 Z2568 114),Z3825⟩,⟨Z817,(R u36 Z1775 36),Z2852,Z3945⟩⟩,⟨⟨⟨Z178,(R Z4068 u106 106),Z178,Z178⟩,(R u85 Z1103 85),(R (R Z2062 u100 100) u120 120),Z3390⟩,⟨Z499,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2377 u106 106),Z3641⟩,⟨Z694,Z1584,Z2639,Z3866⟩,⟨Z894,(R (R u36 Z1842 36) u44 44),(R u121 Z2942 121),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z922 114),(R u101 Z1890 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z247,Z4074,Z247,Z247⟩,(R u85 Z1109 85),(R Z2112 u106 106),Z3408⟩,⟨Z515,(R (R Z1389 u92 92) u123 123),Z2387,Z3654⟩,⟨Z717,(R u79 Z1589 79),Z2647,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,Z962,(R u37 Z1915 37),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z344 79),Z4098,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1170 85),(R Z2219 u123 123),Z3470⟩,⟨Z547,Z1496,Z2420,Z3721⟩,⟨(R u79 Z776 79),(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1014 u28 28),(R u37 Z1972 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R u101 Z2307 101),Z3521⟩,⟨(R (R Z590 u28 28) u44 44),Z1530,(R (R Z2461 u44 44) u64 64),Z3784⟩,⟨(R u79 Z806 79),Z1712,Z2806,Z3931⟩⟩,⟨⟨⟨Z155,Z4052,Z155,Z155⟩,(R u85 Z1066 85),(R u36 Z2022 36),Z3325⟩,⟨⟨Z475,Z4157,Z475,Z475⟩,Z1319,Z2348,Z3613⟩,⟨(R u79 Z645 79),Z1553,(R (R u114 Z2592 114) u122 122),Z3830⟩,⟨Z822,Z1810,(R u56 Z2872 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z927 114),(R u101 Z1895 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z288,(R Z4081 u106 106),Z288,Z288⟩,(R u21 Z1130 21),Z2170,Z3427⟩,⟨Z522,(R Z1393 u123 123),Z2399,Z3661⟩,⟨Z721,(R u79 Z1596 79),(R u36 Z2655 36),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1935 101),(R u58 Z3176 58)⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,Z1187,Z2255,Z3491⟩,⟨Z554,Z1504,(R u79 Z2426 79),Z3737⟩,⟨Z790,(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2745 85) 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R u101 Z1987 101),Z3257⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,Z2329,Z3564⟩,⟨Z596,Z1537,(R Z2482 u128 128),Z3791⟩,⟨(R u79 Z810 79),(R u114 Z1757 114),(R u56 Z2814 56),Z3937⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4058,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),Z3335⟩,⟨⟨Z480,Z4161,Z480,Z480⟩,(R (R Z1338 u92 92) u122 122),Z2359,Z3617⟩,⟨(R u79 Z660 79),Z1560,(R (R Z2615 u49 49) u59 59),Z3858⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u56 Z2882 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4085,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3436⟩,⟨(R Z538 u15 15),(R u21 Z1461 21),Z2411,Z3668⟩,⟨(R u79 Z761 79),Z1601,(R u56 Z2665 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4023 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R u101 Z1939 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z401,(R Z4118 u106 106),Z401,Z401⟩,(R u56 Z1195 56),(R (R Z2270 u100 100) u106 106),Z3506⟩,⟨Z558,Z1514,Z2435,Z3756⟩,⟨Z794,(R (R Z1658 u92 92) u128 128),(R u56 Z2768 56),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R u101 Z1998 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z462,Z4139,Z462,Z462⟩,(R u121 Z1265 121),Z2336,Z3575⟩,⟨Z613,Z1541,(R Z2486 u128 128),Z3817⟩,⟨Z814,(R u36 Z1771 36),Z2849,Z3942⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,(R u21 Z1080 21),Z2052,Z3352⟩,⟨Z491,Z1358,Z2371,Z3632⟩,⟨Z683,Z1580,Z2626,Z3862⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u121 Z2939 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,(R u37 Z1908 37),(R u121 Z3132 121)⟩,⟨⟨Z333,Z4092,Z333,Z333⟩,(R u85 Z1166 85),Z2205,Z3446⟩,⟨(R u79 Z543 79),(R u85 Z1482 85),(R u79 Z2415 79),Z3708⟩,⟨(R u79 Z772 79),(R (R Z1628 u28 28) u64 64),(R u114 Z2677 114),Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R u37 Z1960 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4123 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u56 Z1201 56),Z2276,Z3514⟩,⟨Z567,Z1525,(R Z2457 u44 44),Z3761⟩,⟨(R Z799 u15 15),(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z3926⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u85 Z1061 85),(R u36 Z2016 36),Z3319⟩,⟨⟨Z471,Z4151,Z471,Z471⟩,(R u121 Z1277 121),Z2343,Z3591⟩,⟨(R Z617 u92 92),Z1545,(R u114 Z2580 114),Z3826⟩,⟨Z818,Z1785,(R Z2855 u120 120),Z3946⟩⟩,⟨⟨⟨Z179,Z4069,Z179,Z179⟩,(R u85 Z1104 85),(R (R Z2063 u100 100) u120 120),Z3394⟩,⟨Z502,(R (R Z1366 u28 28) u59 59),(R Z2380 u106 106),Z3645⟩,⟨Z697,(R u79 Z1585 79),(R Z2641 u123 123),Z3868⟩,⟨Z897,(R (R u36 Z1843 36) u44 44),(R u121 Z2943 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,(R u101 Z1891 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z270 u5 5),Z4076,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),(R u58 Z2134 58),Z3412⟩,⟨Z516,(R (R Z1390 u92 92) u123 123),Z2388,Z3656⟩,⟨Z718,(R u79 Z1591 79),(R u56 Z2652 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,(R u101 Z1932 101),(R u121 Z3150 121)⟩,⟨⟨(R Z349 u69 69),Z4099,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R Z2220 u123 123),Z3471⟩,⟨Z548,Z1500,(R u79 Z2421 79),Z3722⟩,⟨Z777,Z1634,(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1015 u28 28),Z1983,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1219,(R u101 Z2317 101),Z3522⟩,⟨(R (R Z591 u28 28) u44 44),Z1532,Z2462,Z3786⟩,⟨(R u79 Z807 79),(R u36 Z1723 36),(R u56 Z2811 56),Z3933⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4054 u106 106),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1068 85),(R u56 (R u36 Z2023 36) 56),Z3327⟩,⟨⟨Z476,Z4158,Z476,Z476⟩,Z1331,Z2353,Z3614⟩,⟨(R u79 Z647 79),Z1554,(R (R u114 Z2593 114) u122 122),Z3831⟩,⟨Z823,Z1811,(R u56 Z2875 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z929 114),(R u101 Z1896 101),Z3052⟩,⟨⟨Z290,(R Z4082 u106 106),Z290,Z290⟩,(R u21 Z1131 21),Z2188,Z3432⟩,⟨Z528,Z1447,(R Z2404 u15 15),Z3663⟩,⟨Z723,Z1597,Z2656,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u101 Z1936 101),Z3178⟩,⟨⟨Z379,(R Z4114 u106 106),Z379,Z379⟩,(R u56 Z1189 56),Z2256,Z3495⟩,⟨(R u79 Z555 79),Z1511,(R u79 Z2427 79),Z3746⟩,⟨Z791,(R (R Z1655 u92 92) u128 128),(R u101 (R u85 Z2746 85) 101),Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4039 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1037 u92 92),(R u101 Z1995 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R Z1230 u120 120),Z2330,Z3570⟩,⟨Z602,Z1538,Z2483,Z3792⟩,⟨(R u79 Z811 79),(R (R Z1760 u100 100) u106 106),(R u56 Z2815 56),Z3938⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4059,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1076,(R u56 (R u36 Z2030 36) 56),Z3337⟩,⟨⟨Z484,Z4165,Z484,Z484⟩,(R Z1339 u122 122),Z2365,Z3618⟩,⟨(R Z669 u69 69),Z1562,(R (R Z2616 u49 49) u59 59),Z3859⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),(R (R u56 Z2883 56) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,Z1905,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨(R u79 Z539 79),(R (R Z1470 u25 25) u61 61),(R u79 Z2412 79),Z3670⟩,⟨(R u79 Z762 79),Z1606,(R u56 (R u36 Z2666 36) 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,(R u101 Z1941 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z402,(R Z4119 u106 106),Z402,Z402⟩,(R u56 Z1197 56),(R (R Z2271 u100 100) u106 106),Z3508⟩,⟨Z562,Z1515,Z2437,Z3758⟩,⟨Z795,Z1659,(R u56 Z2769 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R Z3263 u123 123)⟩,⟨⟨Z463,Z4140,Z463,Z463⟩,(R u121 Z1268 121),Z2340,Z3577⟩,⟨(R Z614 u92 92),Z1542,(R Z2487 u128 128),Z3820⟩,⟨Z815,(R u36 Z1773 36),Z2850,Z3943⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,(R u21 Z1081 21),(R (R Z2058 u100 100) u120 120),Z3378⟩,⟨Z496,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2375,Z3635⟩,⟨Z687,(R u79 Z1582 79),Z2627,Z3863⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1834 36),(R u121 Z2940 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4011,(R u1 Z41 1),(R u1 Z41 1)⟩,Z954,(R u37 Z1910 37),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1167 85),Z2211,Z3447⟩,⟨(R u79 Z544 79),(R u85 Z1484 85),Z2416,Z3712⟩,⟨(R u79 Z773 79),(R (R Z1629 u28 28) u64 64),Z2682,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4029,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1010 u28 28),(R u37 Z1961 37),Z3211⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u56 Z1202 56),(R u37 Z2278 37),Z3515⟩,⟨(R Z587 u44 44),Z1526,(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R Z801 u15 15),(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z3927⟩⟩,⟨⟨⟨Z149,Z4049,Z149,Z149⟩,(R u85 Z1062 85),(R u56 (R u36 Z2017 36) 56),Z3321⟩,⟨⟨Z472,Z4152,Z472,Z472⟩,Z1288,Z2344,Z3601⟩,⟨(R (R Z640 u5 5) u15 15),Z1546,(R (R u114 Z2588 114) u122 122),Z3827⟩,⟨Z819,Z1791,(R Z2856 u120 120),Z3947⟩⟩,⟨⟨⟨Z181,Z4070,Z181,Z181⟩,(R u85 Z1105 85),(R u121 Z2102 121),Z3395⟩,⟨(R Z507 u106 106),(R (R Z1367 u25 25) u59 59),Z2382,Z3651⟩,⟨Z701,Z1586,(R Z2642 u123 123),Z3874⟩,⟨(R Z906 u50 50),(R (R u36 Z1844 36) u44 44),(R u121 Z2944 121),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z924 114),(R u101 Z1892 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z284,Z4077,Z284,Z284⟩,(R u85 Z1112 85),Z2135,Z3417⟩,⟨Z520,(R (R Z1391 u92 92) u123 123),Z2390,Z3658⟩,⟨Z719,Z1592,(R u56 (R u36 Z2653 36) 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u101 Z1933 101),Z3155⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,Z1180,(R Z2221 u123 123),Z3488⟩,⟨(R u79 Z550 79),Z1501,(R u79 Z2424 79),Z3724⟩,⟨Z788,Z1646,(R u101 (R u85 Z2736 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1016,(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R u101 Z2320 101),Z3524⟩,⟨Z592,Z1533,Z2466,Z3787⟩,⟨(R u79 Z808 79),(R u36 Z1727 36),(R u56 Z2812 56),Z3934⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4055,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1069 85),(R u56 Z2025 56),Z3328⟩,⟨⟨Z477,Z4159,Z477,Z477⟩,(R (R Z1336 u92 92) u122 122),Z2354,Z3615⟩,⟨(R u79 Z648 79),Z1557,Z2594,Z3832⟩,⟨Z829,(R Z1812 u100 100),(R (R u56 Z2880 56) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R u101 Z1898 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z292,Z4083,Z292,Z292⟩,(R u21 Z1142 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3433⟩,⟨Z532,(R u21 Z1449 21),(R Z2408 u15 15),Z3665⟩,⟨(R u79 Z756 79),(R u79 Z1598 79),(R u36 Z2657 36),Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u101 Z1937 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z380,(R Z4115 u106 106),Z380,Z380⟩,(R u56 Z1191 56),Z2259,Z3501⟩,⟨(R u79 Z556 79),Z1512,(R u79 Z2428 79),Z3747⟩,⟨Z792,(R Z1656 u128 128),Z2753,Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u101 Z1996 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,(R Z1231 u120 120),Z2332,Z3572⟩,⟨Z604,Z1539,(R Z2484 u128 128),Z3810⟩,⟨(R u79 Z812 79),Z1765,Z2823,Z3939⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4060,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1077 21),(R u56 Z2031 56),Z3339⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R (R Z1340 u92 92) u122 122),Z2369,Z3619⟩,⟨Z671,Z1566,(R (R Z2618 u49 49) u59 59),Z3860⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),(R (R u56 Z2884 56) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨Z35,Z4006,Z35,Z35⟩,Z944,(R u37 Z1906 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4089,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1158 85),Z2198,Z3439⟩,⟨Z541,(R u85 Z1475 85),Z2413,Z3680⟩,⟨(R u79 Z770 79),Z1614,(R u36 Z2667 36),Z3901⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,Z985,Z1958,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z403,(R Z4121 u106 106),Z403,Z403⟩,Z1199,(R (R Z2273 u100 100) u106 106),Z3510⟩,⟨Z565,Z1516,Z2439,Z3759⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R Z2778 u50 50),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,Z3317⟩,⟨⟨Z466,Z4148,Z466,Z466⟩,(R u121 Z1271 121),Z2341,Z3578⟩,⟨(R Z615 u92 92),Z1543,(R u121 (R u114 Z2516 114) 121),Z3823⟩,⟨Z816,(R u36 Z1774 36),Z2851,Z3944⟩⟩,⟨⟨⟨Z175,Z4066,Z175,Z175⟩,(R u21 Z1085 21),(R (R Z2060 u100 100) u120 120),Z3384⟩,⟨Z497,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2376 u106 106),Z3639⟩,⟨Z692,Z1583,Z2630,Z3864⟩,⟨Z883,(R (R u36 Z1839 36) u44 44),(R u121 Z2941 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R u37 Z1911 37),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z335 79),Z4094,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1168 85),Z2214,Z3452⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),(R u79 Z2417 79),Z3716⟩,⟨(R u79 Z774 79),(R Z1630 u64 64),(R u114 Z2688 114),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1011 u28 28),(R u37 Z1969 37),Z3231⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4126,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1213,(R (R Z2299 u41 41) u61 61),Z3517⟩,⟨(R (R Z588 u28 28) u44 44),Z1527,(R Z2459 u64 64),Z3763⟩,⟨(R u79 Z804 79),(R u101 (R u65 Z1703 65) 101),Z2799,(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4050,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1064 85),(R u56 Z2019 56),Z3322⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,Z1305,Z2345,Z3602⟩,⟨(R (R Z642 u5 5) u15 15),Z1547,(R (R u114 Z2589 114) u122 122),Z3828⟩,⟨Z820,Z1808,(R u56 Z2863 56),Z3948⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3397⟩,⟨(R Z510 u106 106),Z1381,Z2383,Z3652⟩,⟨Z702,(R u79 Z1587 79),(R Z2644 u123 123),Z3875⟩,⟨(R Z908 u50 50),(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
