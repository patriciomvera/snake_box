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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 963883583311200390) (lf 13577299093589848621104)) (node (node (lf 756683911430455428) (lf 123157382692916) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532067) (lf 663629) (lf 16711950529)) (node (node (lf 99516339626131) (lf 15772418144) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 105181121531399715726917660) (lf 3359031)) (node (lf 33537319477269) (lf 69823350956091) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 1695939) (lf 696373)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 51132995510293) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 139654620758136) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396149973036613654) (lf 69825364418639) (lf 3522881)) (node (lf 12819112087) (lf 12819292335) (lf 991337) (lf 3449251))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 15906513101) (lf 1711436585126035516)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 972895731106496662) (lf 3277079)) (node (lf 14429905047) (lf 12819325107) (lf 17114587343) (lf 3260747)) (node (lf 53328528777241) (lf 12953575601) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402121) (lf 100949364644900102929432590) (lf 17114816703)) (node (node (lf 15944596496403) (lf 15033172052) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 14967070875) (lf 3211559)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 1892579) (lf 3211615)) (node (lf 15100813465) (lf 11953868503918561476612) (lf 69826438291535) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 5436383241) (lf 2056419)) (node (node (lf 9887797121270329483268) (lf 136351522422836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 663569) (lf 139654621561024)) (node (node (lf 99516339626117) (lf 15435915366) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 139103053766813) (lf 3506487)) (node (lf 121506840682651) (lf 69823216705591) (lf 1071984270166999238) (lf 3342703))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 1925339) (lf 16712007896)) (node (node (lf 13892706439) (lf 13087801408) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 188022797295686) (lf 3383707)) (node (lf 118207768879251) (lf 104465887019174) (lf 15101321435) (lf 3342661)) (node (lf 12819062935) (lf 9371810785588751548590) (lf 16712016103) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 13758931085) (lf 139105067180221)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 123709622509721) (lf 3473689)) (node (lf 13745439023113) (lf 16845856923) (lf 53332690051105) (lf 3375445)) (node (lf 35736342700049) (lf 869299194305052832) (lf 13429788191944845393964) (lf 100065222246416))) (node (node (node (lf 1677860873) (lf 126455112319016) (lf 1677860873) (lf 1677860873)) (lf 8560081976655523119240) (lf 14966972615) (lf 140204578824383)) (node (node (lf 15944596496389) (lf 16643981396) (lf 15944596496389) (lf 15944596496389)) (lf 864788446912544936) (lf 53332555817045) (lf 3375401)) (node (lf 972865490711117960) (lf 139100906021021) (lf 127558517031076) (lf 3440993)) (node (lf 106113677893785) (lf 5839118407) (lf 131407143362735) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 1477237857080344584) (lf 1859763)) (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 123159329751244) (lf 3195139)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 139103053652125) (lf 3277117)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 1071983720075411622) (lf 3457393))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 6241787981) (lf 17114816731)) (node (node (lf 82209907429036952849072136) (lf 126456722931776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 119311441748167) (lf 3440913)) (node (lf 100615582834823) (lf 855784546461073558) (lf 15101321423) (lf 3408201)) (node (lf 855771900466610318) (lf 35738221944865) (lf 136355080093864) (lf 3359103))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 2089087)) (node (node (lf 10403094675) (lf 1925315) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 123159866687640) (lf 3277083)) (node (lf 1261025489527685128) (lf 35738222026781) (lf 1585320401457250336) (lf 3424599)) (node (lf 10625756950164750401552) (lf 1614019) (lf 139104127393965) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 16040714383) (lf 17114833121)) (node (node (lf 46730922074117) (lf 126458199326806) (lf 46730922074117) (lf 46730922074117)) (lf 864788446778294416) (lf 53332555767885) (lf 3522857)) (node (lf 10537361555) (lf 106115557073053) (lf 61029808136231) (lf 3539297)) (node (lf 106113677861009) (lf 6912794631) (lf 1144045712696787118) (lf 10201235480)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 12148088997) (lf 1695949) (lf 991317)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 14430134419) (lf 3293443)) (node (node (lf 47830433718279) (lf 16913358972) (lf 47830433718279) (lf 47830433718279)) (lf 170428463505446) (lf 53332690001999) (lf 3408193)) (node (lf 8117414157133615890572) (lf 17114341567) (lf 7047274537) (lf 3252619))) (node (node (node (lf 1543577607) (lf 688163) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 7315628109) (lf 2072701)) (node (node (lf 114910844559503) (lf 138551351017536) (lf 114910844559503) (lf 114910844559503)) (lf 12819226791) (lf 118211661586583) (lf 3490067)) (node (lf 14429642899) (lf 1414164371881811994) (lf 17114587355) (lf 3539273)) (node (lf 999903581619536014) (lf 1441187619047604256) (lf 1941739) (lf 3473791))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 7449747535) (lf 210015244501054)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 3288670225) (lf 6376104027) (lf 3244321)) (node (lf 119307280507017) (lf 35738221912093) (lf 15101305049) (lf 3391835)) (node (lf 12953329821) (lf 1613893) (lf 7449927759) (lf 136349106503696))) (node (node (node (lf 92918464454789) (lf 12080144436) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 663631) (lf 17114603713)) (node (node (lf 83417800140907063963435012) (lf 138552827412566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550856883) (lf 53332555702301) (lf 3260715)) (node (lf 12550627475) (lf 139100905906333) (lf 13208364209916567142438) (lf 3457383)) (node (lf 1335331) (lf 118211393151111) (lf 7315726385) (lf 10201423896))))) (node (node (node (node (node (lf 1106053) (lf 10469269532) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 1035941177349128326) (lf 1657385143260282928)) (node (node (lf 756688309476966532) (lf 126455917625396) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925307) (lf 6510223437) (lf 139654890193120)) (node (node (lf 86321931657349) (lf 136354475212896) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 51131384602653) (lf 35738356211759) (lf 131407143526599) (lf 3342701))) (node (node (node (lf 9463472261) (lf 139648446742556) (lf 9463472261) (lf 9463472261)) (lf 12148056197) (lf 1794255) (lf 2039929)) (node (node (lf 11745239183) (lf 138550679928886) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 139654889193596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 105015642841255) (lf 12913153249393756520526) (lf 3547567)) (node (lf 14966595735) (lf 140200551833775) (lf 8121032745) (lf 3473785))) (node (node (node (lf 9597689991) (lf 15435874339) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 14027432077) (lf 16980599021)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 999917878962077846) (lf 3375385)) (node (lf 118209782145159) (lf 12819325083) (lf 9371954918371161194702) (lf 3293515)) (node (lf 35736342732817) (lf 12953575585) (lf 8389501005) (lf 10939924496))) (node (node (node (lf 1677795333) (lf 11274977320) (lf 1677795333) (lf 1677795333)) (lf 128104447385737) (lf 14027448519) (lf 17114718399)) (node (node (lf 29138736029715) (lf 15435874388) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 14698569883) (lf 3227943)) (node (lf 972865490711134356) (lf 106115557187741) (lf 15906660517) (lf 3318163)) (node (lf 12953329809) (lf 13758931077) (lf 110621361574202983892762670) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 7046995977) (lf 2056403)) (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 6510223377) (lf 138555109933248)) (node (node (lf 702645114753925252) (lf 15772467302) (lf 702645114753925252) (lf 702645114753925252)) (lf 103366241173668) (lf 139103322218701) (lf 3522871)) (node (lf 86322065875085) (lf 69823216672815) (lf 1071984270166999206) (lf 3375473))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 1053962173398220994) (lf 17114833147)) (node (node (lf 13892968591) (lf 12885590080) (lf 13892968591) (lf 13892968591)) (lf 3288719399) (lf 188022797295638) (lf 3211529)) (node (lf 10268893319) (lf 104465887019158) (lf 123710025162959) (lf 3227975)) (node (lf 12819062927) (lf 1581121) (lf 15638257833) (lf 3219847))) (node (node (node (lf 10134610055) (lf 1925283) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 15906611405) (lf 16980484317)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 3288719401) (lf 136903762043033) (lf 3490073)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3391829)) (node (lf 53328528744465) (lf 1597507) (lf 16980484301) (lf 105562780467216))) (node (node (node (lf 2751602697) (lf 11275165736) (lf 2751602697) (lf 2751602697)) (lf 1044928033423917192) (lf 16040714439) (lf 140203773386943)) (node (node (lf 29139004497941) (lf 16912449620) (lf 29139004497941) (lf 29139004497941)) (lf 797232803100295312) (lf 68725987057755) (lf 3424553)) (node (lf 1270064574820999186) (lf 106115557138605) (lf 129757540286628) (lf 3473761)) (node (lf 123705863938201) (lf 6912860231) (lf 140203773255855) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 10469670940) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 1477237857751449608) (lf 1728691)) (node (node (lf 112711552835717) (lf 13087719478) (lf 112711552835717) (lf 112711552835717)) (lf 11879686309) (lf 114912791199888) (lf 3227907)) (node (node (lf 30238247673875) (lf 16643981419) (lf 30238247673875) (lf 30238247673875)) (lf 103366241058964) (lf 1826911) (lf 3309885)) (node (lf 8117414157133615939732) (lf 12953575607) (lf 1908841) (lf 3482023))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 7315529805) (lf 17114816699)) (node (node (lf 82209907429036952849055752) (lf 12885778496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 119311441748119) (lf 3457297)) (node (lf 118207768879239) (lf 1531963) (lf 17114603743) (lf 3424585)) (node (lf 999887088542466190) (lf 1441187619047702576) (lf 1925227) (lf 3383707))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 1695823) (lf 69826438225983)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 4362477613) (lf 136354006220952) (lf 3293467)) (node (lf 1261025489527668744) (lf 35738221977645) (lf 1585320401323032608) (lf 3473751)) (node (lf 10625756967207516209168) (lf 1630403) (lf 1135037413930401964) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 17114833089)) (node (node (lf 46732801155093) (lf 14362173526) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 68725987057749) (lf 3162411)) (node (lf 12550643867) (lf 103915996946589) (lf 1612349146718330950) (lf 3359079)) (node (lf 123705863905425) (lf 56630687883271) (lf 7449976881) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 10469859356) (lf 4630585349) (lf 4630585349)) (lf 11342749829) (lf 1679555) (lf 991285)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 14698569875) (lf 3326211)) (node (node (lf 47832447000599) (lf 17046683755) (lf 47832447000599) (lf 47832447000599)) (lf 170428463505430) (lf 69825498701911) (lf 3440961)) (node (lf 12819112091) (lf 12819325111) (lf 8121032807) (lf 3375481))) (node (node (node (lf 4764803079) (lf 1335380) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 7315496973) (lf 8389501021)) (node (node (lf 114908697043081) (lf 139650862661696) (lf 114908697043081) (lf 114908697043081)) (lf 11745419407) (lf 122609976533143) (lf 3178773)) (node (lf 118209782145171) (lf 12819341499) (lf 140202699579599) (lf 3162443)) (node (lf 999903581216882830) (lf 1441187618913386528) (lf 1958123) (lf 3506559))) (node (node (node (lf 22541666164743) (lf 100066832859176) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929608) (lf 6375989319) (lf 1720444884026638398)) (node (node (lf 14161240211) (lf 17046683715) (lf 14161240211) (lf 14161240211)) (lf 4362477585) (lf 1558297154291458074) (lf 3178789)) (node (lf 88520954912905) (lf 68723839311901) (lf 15101272273) (lf 3440987)) (node (lf 15100813469) (lf 5704884293) (lf 7449927727) (lf 138548129792016))) (node (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 6510223439) (lf 16980582625)) (node (node (lf 83418980840616371454885892) (lf 139652339056726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388627) (lf 68725987057693) (lf 3309867)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 1612349146650951718) (lf 3506535)) (node (lf 303139) (lf 127007486173319) (lf 7315529777) (lf 15771828248))))) (node (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 4765294601) (lf 1657385142991847472)) (node (node (lf 1155085) (lf 12080472116) (lf 1155085) (lf 1155085)) (lf 1053944579064430754) (lf 794705) (lf 139654890193088)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 4094074917) (lf 139103322218715) (lf 3424567)) (node (lf 85835946946058649289785356) (lf 69823350956087) (lf 127008828350631) (lf 3211631))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 1925327) (lf 25233924200)) (node (node (lf 13892722831) (lf 139650191573046) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 1761367) (lf 3514795)) (node (lf 10268893331) (lf 100617327796375) (lf 12913288357382577635406) (lf 3178821)) (node (lf 14966841505) (lf 17114325175) (lf 860201) (lf 3506553))) (node (node (node (lf 10134560903) (lf 15436374118) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 14832738501) (lf 16980599005)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 999917328870719638) (lf 3408153)) (node (lf 1253401) (lf 16845889723) (lf 1843297) (lf 3342667)) (node (lf 53328528777233) (lf 12953559217) (lf 8389500973) (lf 92368640737296))) (node (node (node (lf 2751537157) (lf 117659019165736) (lf 2751537157) (lf 2751537157)) (lf 792726454291169416) (lf 14966989007) (lf 17114587327)) (node (node (lf 46730922074131) (lf 876628) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3309863)) (node (lf 972861642219094152) (lf 103916399665309) (lf 129757943185604) (lf 3375457)) (node (lf 15100813457) (lf 112163408068740) (lf 140203773452495) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 10773096719422698307588) (lf 1477237857751449668) (lf 2056371)) (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 123709085573265) (lf 3162371)) (node (node (lf 810733704834072708) (lf 136354877866086) (lf 810733704834072708) (lf 810733704834072708)) (lf 103366241173652) (lf 123709890863261) (lf 3391803)) (node (lf 121506572181645) (lf 106115691405495) (lf 1044962122311188646) (lf 3408241))) (node (node (node (lf 11074117765) (lf 12214255651) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 1679437) (lf 16980599003)) (node (node (lf 927837190414786694) (lf 117660629778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 188022327394326) (lf 3293453)) (node (lf 12282175639) (lf 100617260679318) (lf 140202833862871) (lf 3342663)) (node (lf 14966546575) (lf 35738356260913) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 14832738445) (lf 16980484285)) (node (node (lf 1234000593027235859) (lf 1925187) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 4362477615) (lf 136904298930329) (lf 3522841)) (node (lf 1261025489527685140) (lf 1548349) (lf 1585320401457348640) (lf 3473749)) (node (lf 53330676293657) (lf 565315) (lf 16980484269) (lf 13087408144))) (node (node (node (lf 2751668233) (lf 15771959336) (lf 2751668233) (lf 2751668233)) (lf 1044931881915957384) (lf 13893165199) (lf 1148555359906676926)) (node (node (lf 46731190542357) (lf 17046683732) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912544912) (lf 53332555816989) (lf 3457321)) (node (lf 1270064576834273307) (lf 106115557138589) (lf 129757942939812) (lf 3490145)) (node (lf 106113677893777) (lf 6912925767) (lf 1144045712696983726) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611218085) (lf 1477237857751433224) (lf 137454121795762)) (node (node (lf 112711552966797) (lf 12214501430) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 123159329751184) (lf 3252619)) (node (node (lf 47830433718291) (lf 16644923512) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 53332690034775) (lf 3350935)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 8121032807) (lf 3506545))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 6241755205) (lf 16846119099)) (node (node (lf 79724190736521) (lf 15772155968) (lf 79724190736521) (lf 79724190736521)) (lf 11879702671) (lf 122610110881991) (lf 3490065)) (node (lf 118209782161559) (lf 4228358203) (lf 140202699612375) (lf 3457353)) (node (lf 999903581619568790) (lf 1441187619047702560) (lf 893035) (lf 3408255))) (node (node (node (lf 13356032135) (lf 17046683683) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 5436465223) (lf 210015244632158)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 136354476007576) (lf 3522845)) (node (lf 119307280507029) (lf 35738221977629) (lf 123710025212121) (lf 3490135)) (node (lf 10805813401) (lf 1728707) (lf 1957999) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 100067638165556) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1712209) (lf 17114800353)) (node (node (lf 46731190509573) (lf 15772336214) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 53332555767837) (lf 3195179)) (node (lf 14698127515) (lf 139100905971885) (lf 1612349146718330918) (lf 3408231)) (node (lf 123708011454617) (lf 98531217821735768159698950) (lf 7449944113) (lf 123155503644696)))) (node (node (node (node (lf 2483200005) (lf 15771861020) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 1794253) (lf 1024085)) (node (node (lf 1216014783430647814) (lf 12214689846) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11611185293) (lf 981902380672499858) (lf 3350935)) (node (node (lf 47832446984211) (lf 17047576702) (lf 47832446984211) (lf 47832446984211)) (lf 170427993604118) (lf 69825498701903) (lf 3473729)) (node (lf 14966595739) (lf 140200551866551) (lf 66527500754985) (lf 3408249))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 14027432133) (lf 8389500989)) (node (node (lf 6493974569610265067656) (lf 688195) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 999917878962176198) (lf 3277077)) (node (lf 12282159239) (lf 12685107355) (lf 14967038159) (lf 3195211)) (node (lf 1318945) (lf 106115691421873) (lf 1925347) (lf 3539327))) (node (node (node (lf 1677795335) (lf 105564391079976) (lf 1677795335) (lf 1677795335)) (lf 10920940892388331913224) (lf 5302181903) (lf 1720444884026638398)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 14967087323) (lf 3195173)) (node (lf 119307280490633) (lf 95509714816837451367415836) (lf 15101272225) (lf 3277149)) (node (lf 10805780625) (lf 5167947781) (lf 8523735119) (lf 139647641436176))) (node (node (node (lf 92919001391241) (lf 12080283700) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 53331750412305) (lf 16980582593)) (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 51132995575837) (lf 3326251)) (node (lf 1286173) (lf 1564735) (lf 131407277777095) (lf 3539303)) (node (lf 319523) (lf 127008023044231) (lf 1657385143260479568) (lf 136349643374616))))) (node (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 5436399625) (lf 1657384043480219696)) (node (node (lf 24740957921293) (lf 15772057652) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 6510223377) (lf 139654889996480)) (node (node (lf 99516071190661) (lf 139653010145376) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 123709890977949) (lf 3473719)) (node (lf 85837127663781805736280084) (lf 69823350956079) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1794243) (lf 16712016089)) (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 52232641372183) (lf 3547567)) (node (lf 100615582834835) (lf 105015642742935) (lf 123710025195735) (lf 3293509)) (node (lf 10403111055) (lf 17114325167) (lf 8121032745) (lf 3539321))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 15906480325) (lf 16980598973)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 136904298930391) (lf 3424537)) (node (lf 18143619768341) (lf 12550824091) (lf 53332690051153) (lf 3359055)) (node (lf 53330676293661) (lf 12953559201) (lf 7315497005) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957412) (lf 16040730831) (lf 140204578824415)) (node (node (lf 46731190509587) (lf 1925204) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766673) (lf 1810525) (lf 3326247)) (node (lf 972865490711134344) (lf 139100906021045) (lf 129757943185572) (lf 3408225)) (node (lf 88521223381137) (lf 1630279) (lf 140203773452463) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 10773132750418740527108) (lf 1477224662940811272) (lf 1859795)) (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 123709085556881) (lf 3187075)) (node (node (lf 810733705035423876) (lf 138553901154406) (lf 810733705035423876) (lf 810733705035423876)) (lf 99517749035156) (lf 139103322218653) (lf 3244349)) (node (lf 6936696433977169445004) (lf 12953575611) (lf 1071984270166769830) (lf 3441009))) (node (node (node (lf 13221601413) (lf 12215148598) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 5436448837) (lf 16980598971)) (node (node (lf 26940249612297) (lf 123158187999296) (lf 26940249612297) (lf 26940249612297)) (lf 4228243471) (lf 122610110882003) (lf 3326223)) (node (lf 14429659287) (lf 104465886920854) (lf 15101321431) (lf 3375433)) (node (lf 14966841499) (lf 35738356162593) (lf 16712016041) (lf 3416479))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 15906480269) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 1597547) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 136354476007638) (lf 3244315)) (node (lf 1261021641035644936) (lf 35738222026805) (lf 12986944728738600452128) (lf 3359063)) (node (lf 53330676293649) (lf 581699) (lf 15906480301) (lf 9664364560))) (node (node (node (lf 79790579942186610048679940) (lf 136350717116456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044931881915941000) (lf 16040845519) (lf 17114833145)) (node (node (lf 29138736029701) (lf 123159664394326) (lf 29138736029701) (lf 29138736029701)) (lf 864788446912512144) (lf 51133398294557) (lf 3506473)) (node (lf 1270064576834265106) (lf 139101174472885) (lf 1892455) (lf 3514795)) (node (lf 123705863938193) (lf 5839052807) (lf 1076488969238724782) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 12175328519692063703106) (lf 1024121)) (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 14698602707) (lf 3260675)) (node (node (lf 30238247673863) (lf 16912449643) (lf 30238247673863) (lf 30238247673863)) (lf 34638307581975) (lf 69825498701915) (lf 3375425)) (node (lf 8117414155484147122316) (lf 12953575599) (lf 860263) (lf 3539313))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 7315497029) (lf 9372081034554964132026)) (node (node (lf 97317584773263) (lf 136352327729216) (lf 97317584773263) (lf 97317584773263)) (lf 16040468655) (lf 119311441649815) (lf 3522833)) (node (lf 12282159251) (lf 4094124059) (lf 14967070935) (lf 3490121)) (node (lf 999903581619568782) (lf 11806208975238779502624) (lf 909419) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 17046986878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331929636) (lf 6376005711) (lf 210015244632126)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 4362477609) (lf 1794139) (lf 3211553)) (node (lf 88520954929289) (lf 68723839311925) (lf 15101321433) (lf 3539287)) (node (lf 10805813393) (lf 1859779) (lf 8523735143) (lf 15771762704))) (node (node (node (lf 84122371432581) (lf 105565196386356) (lf 84122371432581) (lf 84122371432581)) (lf 1417379) (lf 6510223439) (lf 17114800321)) (node (node (lf 46732801187861) (lf 136353804124246) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 68725987057741) (lf 3244331)) (node (lf 120407060603027) (lf 139100905971869) (lf 1612345848116068390) (lf 3424615)) (node (lf 8265006124671490523280) (lf 127008023109831) (lf 7449747505) (lf 126454038577176)))) (node (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (lf 12148121765) (lf 1925325) (lf 1024053)) (node (node (lf 9731956871) (lf 15772074038) (lf 9731956871) (lf 9731956871)) (lf 15906218149) (lf 6241820741) (lf 3416479)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036613654) (lf 69825364451415) (lf 3506497)) (node (lf 10805764239) (lf 17114325179) (lf 7047274537) (lf 3424633))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 14832771277) (lf 68726792364093)) (node (node (lf 7674566190327676371080) (lf 1597524) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 999917878962176150) (lf 3211543)) (node (lf 14429642887) (lf 16845873339) (lf 17114587351) (lf 3244363)) (node (lf 35736342732825) (lf 12953575613) (lf 2056427) (lf 83572547584016))) (node (node (node (lf 2751537159) (lf 11274838056) (lf 2751537159) (lf 2751537159)) (lf 97318121824421) (lf 7449862223) (lf 17114816751)) (node (node (lf 1220629) (lf 14362001492) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 14967070931) (lf 3309861)) (node (lf 720660063086346376) (lf 95509714830349899516968988) (lf 8302034753247350751392) (lf 3293533)) (node (lf 12953329817) (lf 5704818693) (lf 8523735087) (lf 85772107743256))) (node (node (node (lf 684626317392527492) (lf 117659824472116) (lf 684626317392527492) (lf 684626317392527492)) (lf 1925295) (lf 6510223437) (lf 16980385985)) (node (node (lf 99516071190675) (lf 15033262176) (lf 99516071190675) (lf 99516071190675)) (lf 6863008549520194945170) (lf 68725718556701) (lf 3522869)) (node (lf 33537319477275) (lf 35738356244535) (lf 131407277777063) (lf 3178861)) (node (lf 1351843) (lf 1035945575865442498) (lf 1657385143260479536) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da2492c3ed0951 0x24a636389278f42 0x42410e83730625 0x24ae179832a843b) (w 0x24b608482170625 0x14c40dc805308e5 0x1d3a497c2b3056e 0x24ce39789318f66)) (q (w 0x1d4c35187790aed 0x24de3d98700926b 0x24ee18d89398d86 0xc6249ec0f3029a) (w 0x9cc49fc38b0452 0x1a5436d86f7041a 0x434686930d1e 0x2506308858a841b))) (q (q (w 0x195a4a1c11b0299 0x28406049458bae 0x1b0a4a3c42b0132 0x252e25589499262) (w 0x1d4435087b70cb1 0x253e09784be929b 0x254607f81070029 0x63a4a9c7b30f61)) (q (w 0x524aac1710202 0x22c4abc1250256 0x256e4a684aa92b3 0x22ba4aec66f1119) (w 0x22e24afc67d0cf6 0x25864af89050d02 0xa124b1c1e102cd 0x59a4b2c38f072e)))) (q (q (q (w 0x1ecc3a4496783be 0x1d2625484a30e9e 0x22e238cc7af0e31 0x22ea4b4c6770cde) (w 0x25ae4b489230cfa 0x1d9239ec7ab0e79 0x25be3d8896d8f66 0x165430249718aa2)) (q (w 0x248433988b692e7 0x1d4a4bac96b123e 0xcba4bbc7790f26 0xe941954979874a) (w 0x25f63d7874a92f7 0x25b43a7497f8ece 0x16324c0c4a912db 0x1dbc3b649838486))) (q (q (w 0x15444c3c71f130b 0x262e29784be9313 0x1c5a4c6c3850cb1 0x1afc090498f8f66) (w 0x1afe49b87168243 0xa124c8c3b90632 0x7540d9499385c6 0x265e3808318932b)) (q (w 0x266627385c10c9d 0x1dcc4cdc7b30f15 0x13b427c8416933b 0x26863b28550933f) (w 0x105c37d87630e85 0x90419649a384e6 0x269e17b830c934b 0x1bf222ec45d0951))))) (q (q (q (q (w 0x1d1437ec2730d3a 0x26ae12080569353 0x253a4d6c37d0771 0x7540b0494f8a7e) (w 0x204c082887c935f 0x26ce179830c9363 0xa124dac9870771 0x235400a49b78526)) (q (w 0x25fc2a948d5909e 0x26ee1bb830c9373 0xa124dec23b065d 0x263c3d849bf873a) (w 0x7fc100826a931f 0x1e7e3d0879e9383 0x14bc26149c38e36 0x271e3d98772938b))) (q (q (w 0x13924e4c6130659 0x142421549cb8c5a 0x1bee37d8272939b 0x13923d8c99b0f61) (w 0x25120bbc49b02ee 0x1d3c255449b931e 0x5a24cdc7650d52 0x255a4e7c1e9020a)) (q (w 0x2746097883d1186 0x255e45f883b12ad 0x804101832d105d 0x26ee17989ba93a7) (w 0x229409881270029 0x1afc1da49d591ba 0xe1416b89908d7f 0x159a4ebc66f11f6)))) (q (q (q (w 0x15924ecc2070b82 0x276e248843d0882 0x276612b89d90c0d 0x26424cbc6a9132d) (w 0xe1418c4991870a 0xae415883c893bb 0x22ac33b88ec93bf 0xe1435f831893c3)) (q (w 0x1c6638c87ac8d7f 0x1eb637587a10e35 0x150a4f1c4470ba5 0x6e40d8846909c2) (w 0x18d631a861489c3 0x1c2435287550951 0x27961c2851b0632 0x1d424f3c0c50f7d))) (q (q (w 0x27ae3db89e98f42 0x160431449ed8952 0x1f7c1aa83ba93df 0x27c60dc81d7037a) (w 0x1a8c375879113b1 0x276638d871d0d42 0x1da44f9c7a10e65 0x15444fbc41313eb)) (q (w 0x1c163d0870493f3 0x196418c89fb8f6e 0x27fe03587be93fb 0x28062e083d90ac9) (w 0x15942b4829f0ba5 0xa6414f826e9407 0xdd41424a058ba6 0x28263d086ea940f)))))) (q (q (q (q (q (w 0x181c12b8a0b8f1e 0x15942b485c1040e 0x281e1b38a06941b 0x26142a84a0f861a) (w 0xcac1a286369423 0xcaa509c2fb0c2a 0x198617d86150cc2 0x12a250ac2f3061d)) (q (w 0x18743ff4a178a36 0x1cc250dc7f11433 0x18a250ec74b0f5e 0x15142528a1f89a2) (w 0xa642b34a218b02 0xac417782ed04be 0xd1c1a081ba84bf 0xb943148285096e))) (q (q (w 0x18543fd85810402 0xac42c284970c5a 0x1f9c4ec89f09447 0xc8e191832505e6) (w 0x97c51187e5049a 0x89c10082c70562 0x19f43f5858100aa 0x125c3168615090a)) (q (w 0x97e2c28a210fe6 0xc8e16b82270645 0xee402c81bd0189 0x1aa4374871704b6) (w 0x1fa41c283190e02 0xc8e11382d70646 0x192c00a81770131 0x15a42b2821b042a)))) (q (q (q (w 0x104c1ec80590182 0x18b41f383d3081a 0x27644cb872e93b3 0x1f9412187e9070a) (w 0x15411382010646 0xc8e24285850b02 0x89c12189910fd1 0x13940ba87de93b3)) (q (w 0x27c62a984e709ea 0x104c39986a10ed2 0x73c4ec87e500d6 0x97c19187bf05b6) (w 0x19f43f587f107ce 0x1854242866f1002 0xfdc21584970c5a 0x28843f983d30ff6))) (q (q (w 0x1424272425f8b0a 0x71c3ef832382ea 0x265c3b249d98c5a 0x1fa41c289d913e2) (w 0x97c2d287e50486 0xf4c21584970c5a 0xfdc3f887fb044e 0x19f43f58a210fe6)) (q (w 0x97e242866f1002 0x89c12189dd0fd1 0x280430349d98fd6 0x1f942d282d7081a) (w 0x1c04399879113b2 0x1dac35486a10d46 0x16041f387650ed2 0x276624287eb0b0a))))) (q (q (q (q (w 0x27c61ec85cb0ac9 0x18a2500c5cb0acd 0x1852511c5810962 0xa14512c2fd0c5e) (w 0x159c1f18215002a 0x8fc513c5cb0aca 0x1fec02a820107a6 0x279a514c5810b0a)) (q (w 0xac40de81cf00b2 0xe1412683b904b6 0x1f941138201062a 0x1f7c04780be93cf) (w 0x73c0e380590f7e 0x28ae1dc825b037a 0x6e2516c21f0615 0x15440a08a2f837a))) (q (q (w 0x1fa4515837d0ca6 0x1e3c377860513ce 0x1a84352871b0ed2 0xb5c20687330e6e) (w 0x288c51487e50b4a 0x89c1f3825f13e2 0x1fcc2c2858100aa 0x200433e87eb1442)) (q (w 0x6e212fc4850cde 0x276c12f49e783ae 0xfdc2c285810a8a 0xa1212fca210fe6) (w 0x276a1b4c36906f2 0x14444e649f18a8a 0x17440198450939b 0x3442158285002a)))) (q (q (q (w 0x6640ca817502e6 0x5da511c9cd06d2 0x22c21580150c5a 0x5de4e68a23011e) (w 0x13d40e389d90aa5 0x5da4ecc4850fd6 0x27c44ec87df03ae 0xf4c12f82bb015a)) (q (w 0x16142c080550402 0x1fcc1fb87f10ff6 0x19bc400867d1442 0x5401882a684bf) (w 0x65431780d1050a 0x110c05c864f0332 0xda40bb84910882 0x273410082bb015a))) (q (q (w 0x6cc1a183a88173 0x1a7434d40d18372 0x15a414c89e282ef 0x110610c856704de) (w 0xc341cd829b0509 0x1a6e179892b061e 0x185234ec1010029 0x12dc31449d985f2)) (q (w 0x26142a549e38372 0x97c50d49f18f76 0x28863b7875484bf 0x544d3c101134d) (w 0x4044dd4a29925a 0xcac1be86589457 0x28ce17c82849463 0x1fa251ac1091375))))))) (q (q (q (q (q (q (w 0x18543db82f3131a 0x1d4426f862d0d42 0x144c25284a90a86 0x12d431444df9002) (w 0x1fac26f87f30d43 0x1f9c3ff867d0cde 0x11a41f386210c3a 0x16142c0854504be)) (q (w 0x18b430a425f8fe2 0x1d4631087f089bf 0x15a251bc61d0fe1 0x12142a84a3987b2) (w 0x28f64c383b49477 0x26042a64a3f8a9a 0x290606287ca9303 0x1532521c4850aa5))) (q (q (w 0x187c43e4a4592da 0x1a943aa84ac948f 0xc72524c31f0e12 0x1d563aa86a50e12) (w 0x1382525c6330509 0x1ce2526c111037a 0x1dbc39b4a4f8d4e 0x104c529c6ef14a3)) (q (w 0x16942428a5584b6 0x75c0da4a5785ae 0x1b3635386cc94b3 0x122c2a84a5b82a6) (w 0x297e076880894bb 0x1a4e34a86930001 0x1a562518a1d081d 0x542530c1730369)))) (q (q (q (w 0x125c31a4a6380ce 0x91c519832a8c6b 0x107c5094a658402 0xd400a83e5083a) (w 0x128a509c5650ace 0xbcc1854a6781be 0x1bae49386ea94d3 0x299417c83450c29)) (q (w 0x249e1238201050a 0x1c2a535c6a70de1 0xbdc00a470b8d4e 0x29be11f828494db) (w 0x29c624285a50825 0x5cc0ca4a7380da 0x1bfe35386fe94eb 0x29b234ac4850d29))) (q (q (w 0x29de189830d0446 0xefc53cc21f14d1 0xf9253dc92b124e 0x159c2b48029088e) (w 0x21da53ec2190882 0x185253fc06d14ae 0x103217ec63305fa 0x1bdc1394a81890a)) (q (w 0x1cfe39f84168def 0xa12541c1e30159 0xd941424a8586c2 0x85c5364a8786e6) (w 0x1e42536c313061a 0x2a263b587918f26 0x1392545c5530c0e 0x2a36318853902ea))))) (q (q (q (q (w 0x2812547c06d14ad 0x15a422383e50052 0xbf41424a918ace 0x2a4410d8215002a) (w 0x21c411f86290962 0x2464491896b151e 0x89c10083e707a6 0xbf62c2858100aa)) (q (w 0x5414284991449 0x2232512c21b042a 0x125c30a82f50c42 0x17342e582850856) (w 0x8fc51285670c86 0x19bc48e8a8f10e6 0x8041f383d312d6 0x16142c08055044e))) (q (q (w 0xf9217ec2fd07ee 0x29ac12c4a93806a 0x1b42d28a710e72 0x188442c4a9590ba) (w 0x181c3538796952f 0xc418646a78e42 0x1f144f388069533 0xee42a982db09ea)) (q (w 0x1c0435487170eca 0xaec15c83850632 0x89c100824d10b6 0x20e013808293cf) (w 0xf6427a80ed0d29 0x10ac5118451100e 0xbec30a86450c5a 0x1f140348221002a)))) (q (q (q (w 0xf9c1e980bd092a 0xa74149886d0a8a 0x87c0874451853e 0x43c5158a96821f) (w 0xbec195819b01ba 0x3720cdc3d3002a 0xcac05c81ab021e 0x540cd82fb08a2)) (q (w 0x279c12389270442 0x2a540e68a8f10da 0x89c100854507ce 0x20c25a867d040e) (w 0x18a425b84b1090a 0x97c1fb861d05fa 0xf4c02a85810b0a 0x66e14d830c821f))) (q (q (w 0x107c2dc83e50ac9 0x15410083d3144a 0x86c11f85850b02 0x1c044ee410f821e) (w 0x191c30a44518d52 0x227c14244958616 0x8041a683750d7e 0xcc2b44645844e)) (q (w 0xf4c322869594da 0x1f2a4f3c0550402 0x22d4034828505ca 0x80402c826f13ce) (w 0x121451c840e93cf 0x54c36486a30e6a 0x279e1f389e71447 0x22d414283750d29)))))) (q (q (q (q (q (w 0x37c536469587a6 0xf4c34a864513ce 0xa12322c0550402 0x70445a880d043a) (w 0xbd400a8645039a 0x8041e9849505ee 0x2e4068421d80aa 0x70445a880d0173)) (q (w 0x19162a281bd039a 0x1b2434ac7930e69 0x2e60eb80b893cf 0xd040dd80b70369) (w 0xa143178615068e 0x1a413787cb05ca 0x21dc0798a2300b2 0x3cc52f40b7916a))) (q (q (w 0x36606c82fe944b 0xa9a515c6430acd 0xd1c1424a39811a 0x190c2e684e50c2a) (w 0x289c2b3842b0c96 0x8fc1e9805509cb 0x289e10085810b0a 0xd5406c8a591039)) (q (w 0x1f5c1d486150d7e 0xa0c2df889f110e 0x191405b8227144e 0x8741e980550ca2) (w 0x16042c28243047e 0x227a513c3e70402 0x279c0a94a599322 0xb6c52c84e494bf)))) (q (q (q (w 0x87432280b7144e 0x18a425a84b70962 0x89c10083e707a6 0x19441fb858500aa) (w 0x160433e823f0486 0x8763108876816f 0x7342a884510ec9 0x1916310887489cb)) (q (w 0x187417e810f016d 0x26e425140b784be 0x6e40eb87c49373 0x24f44c8811105b6) (w 0xb6c4c84a27870a 0x29660dc81d70f8a 0x1f140eb808b0331 0x264400a82db0212))) (q (q (w 0x21641bb8a590272 0xf4c0e68a8f144e 0x37c1894a2787ce 0x44418e4a599446) (w 0xddc52c81bd0372 0xe241064a5987ce 0x53c18c8113022e 0x296453f80f30416)) (q (w 0x1b24377825b05a2 0x1aa435186a50e02 0x29c439787350e6e 0x217454a85a500da) (w 0x289c41888a71166 0x2a3c42d4a2787ce 0x27345134a59911e 0x1d2c2514a2787a6))))) (q (q (q (q (w 0x15a43b383d90d3e 0x201c27a80ed0aa6 0x1a7e24281cd151e 0x1b40e080ed1445) (w 0x1d2e34f885d101a 0x9fc15d82b9144d 0x1541008315049a 0x1d2e1f382270e96)) (q (w 0x273453fc5cd0c9d 0xee24e6c3d310da 0x28ac4e64a958e36 0x18a425b84b1124e) (w 0x1a7c123836907ee 0x80443685810b0a 0x27361f38227151e 0xae42728513144d))) (q (q (w 0x27341268a590576 0xf9c547869f10da 0x160402a82270402 0x1a7e24283f70b0a) (w 0x89c52c86a10e95 0x124406346a187ce 0x28041f28029005e 0x72c16387cb0ad2)) (q (w 0x3cc511825b037a 0x1bbc2d2854507a6 0x1b453887370d4a 0x12523a5c3e710ba) (w 0x21dc17986290962 0x89c34f86a10e96 0xbf41fb85850b02 0x2dc087825f0c3a)))) (q (q (q (w 0x1b452f8a70816f 0x2de33e80b6821f 0x54c24ac9290aa5 0x1a862e685668d3f) (w 0x1d2e0e681c11019 0x24e618f893902a1 0x932362c97d0d89 0x1a3400049cd94fa)) (q (w 0x1884445468d8d1e 0x278e0f189e28d1f 0x5e40da8a830375 0x85400a828512ca) (w 0x8041e98a910436 0xfdc2c2858100aa 0x12dc25a823f1232 0x1f6a0bcc5810c52))) (q (q (w 0x1bbc12d82d913c6 0xaec15c87370d4a 0x9342d2806d14e2 0x18a425a817910e2) (w 0x154113820107ce 0x19442a286870b02 0xe4c1e4417985fa 0x54c0de8a130546)) (q (w 0x29a2509c06d01e6 0x249c509888b06d6 0xb1c31484b70962 0x1bbc12c825b040e) (w 0x1cdc35186a50d92 0x1b453888b90e6a 0x90c4388a8f0b4a 0x194405b891902f2)))))))) (q (q (q (q (q (q (q (w 0xf9c1e9861d05fa 0x160402a82270402 0x12b205bc25f0b0a 0xc434e41798eaa) (w 0xbcc5438a69061a 0x16042a28a1e85fb 0x1e4c37640b7816e 0x12b2351c6c90d3b)) (q (w 0x1a9608d89431292 0x1982376c4f50a99 0xc400a80d3019e 0x19861798a69061a) (w 0x292a39ac37d1255 0x91c17e49278b7e 0x45c0a842fd8402 0x1b1e3d086c69427))) (q (q (w 0x289e0a68a238e36 0x28ae40589e51045 0x291628d8a45142d 0x54a525c4f51015) (w 0x1d3c50b4a5980c6 0x2a0e2a887650d52 0x204c4cf83511351 0xb4c166834d1452)) (q (w 0x1d941dc83b50aa6 0x239445e88390e2e 0x218c272851d08a2 0xf4c1c28a8f090a) (w 0x154113820107ce 0x22ac0e6866f11da 0x139612f80b70cfa 0x267e1218a8f10c5)))) (q (q (q (w 0x89c1f384e5112a 0x97c05b867d1156 0x89c1f3899e89cb 0x97c05b867d1156) (w 0x1f3c11f80b8933f 0xb5c16d881310c6 0xfdc25a84b706aa 0x279446f86bf1322)) (q (w 0x139443e899f112a 0x22ac47681cd0c52 0x15141f383d311ce 0x97c2c08055044e) (w 0x2e6337867d016e 0x2762272c4851505 0x15424cfc2850c86 0x281c53645f78bee))) (q (q (w 0x283a4d4c201047e 0x283e100824d05e6 0x12b2541c7650a99 0x1b40a84a918e9e) (w 0x2a4608d8a90952f 0x2a6e151833f06f5 0x97c11383e7151d 0x2a3c53e8862951f)) (q (w 0x239c2c2858107a6 0x28a2547c0b9016e 0x28a6100823f150e 0x218c1f3872f14e5) (w 0x2a7612f80b7047e 0x169403682d914a9 0x12d44f187cf090a 0x18a411383e711be))))) (q (q (q (q (w 0xae415d88ab0b02 0x2a3c12f823f10c6 0x2a743548a91016e 0x97c1f38247112a) (w 0x13ec541425f816e 0x239c53e46a98382 0x278c53d824c93c7 0xf4c46f84b70962)) (q (w 0x239c2c280550402 0x2a3c45585810c52 0x97e12f80b70172 0x97c4f1c4a509a1) (w 0x291c2c085450c52 0x2de05b80b911d6 0x19b205cc61f11d5 0x3bc0a9425f874a))) (q (q (w 0x2a0e08884e094f7 0x30a547c3d30801 0x279c0a84a91811a 0x219428d887293cf) (w 0x296e52d8770953b 0x28324c3c9870aa5 0xb5c2d2840d07b2 0x1ecc121872f10b2)) (q (w 0x12144f2874f10ea 0x19bc43b888d142e 0x89c445887f0cfa 0x18a4265858507ce) (w 0x154254fc0b70b02 0x1f243b280c5037a 0x1d3c02c806b0f66 0x216c50b848514ae)))) (q (q (q (w 0x312550c9e50a36 0x1ac3ee8aa383ba 0x2a844398a5700b2 0x3140de89d69543) (w 0x295c02c806b0fa2 0x132c5508865112e 0x6f452049d78cde 0x29c42a8805900d6)) (q (w 0x1d3c3d9872f0eca 0x22b450b851b090a 0x91c4eb896b10ba 0x19f44d48a0f0562) (w 0x118c21283e7044e 0x18a4265840108da 0x15410089510b02 0x277a4d4c3d3016e))) (q (q (w 0x29f4410824d06da 0x152c2a884f5037a 0x285c3a787b30eca 0x8044b588b90a36) (w 0x3123a7c48511d6 0xdec3ed89d783ce 0x295c53b805900d6 0x21c413a827d0562)) (q (w 0x8044a88227049a 0xf9c3a78a7d0756 0x16142c0805507a6 0x49c24e474f816e) (w 0xcec19f892b0c2a 0x2854186829b050a 0x23e43a782f3048e 0x11b454f89511352)))))) (q (q (q (q (q (w 0x1004212842308c6 0xf4c10086290996 0x2dc2c2858100aa 0x139628d84e48e9f) (w 0x18a24d4c62111d5 0x2dc2c08a418996 0x2a86310874e953f 0x159c350849d133d)) (q (w 0x267e1f28035000a 0xbe4002849d0c29 0x190c2e68285044a 0x295a552c5650ad2) (w 0x267c5524aa780d6 0x10642118aa111d6 0xf4c1008a9f0802 0x90c123830100aa))) (q (q (w 0x267e2c085850e9e 0x267c2128a410801 0x2dc2c0805507a6 0x2f42218490933f) (w 0x1ecc3744aa1818a 0x27944324aa58e02 0x256405f4aa990b6 0x1f244acc0d100fa)) (q (w 0x6f40e381cf1456 0x80411389e509ca 0xeac32883d307ce 0x20544ac87d089cb) (w 0x25661d581c7039e 0xb6c3e8807d0189 0x25664ac83b9058e 0xb6c40a81e70fa1)))) (q (q (q (w 0x6f435f83b906aa 0x1c043d9871712b2 0x139444b838513ba 0x11b423184690402) (w 0x194402a83d30802 0x1d3c05b823f044e 0x1f22272ca9f133e 0x295c02c806b1546)) (q (w 0xbc1f246bf93ca 0x1ac3e880c1141a 0x121452b85a500b2 0xf4c1f382d70d7e) (w 0xac423684630832 0x89c272824d1552 0x16142c083e70402 0x2a7c200899f016e))) (q (q (w 0x22aa272c05507a6 0x1c0633e86bf8c42 0x23b2272c74f09ca 0x19bc3a787c98c42) (w 0x188446f44e589ca 0x13944d4874e92b3 0xd241a3861489cb 0x267e08881788e9f)) (q (w 0x2836088805902bd 0x1d82515c61f09c9 0x149629284170e7a 0x18cc126839d0cd9) (w 0x2b21cec20104fa 0x1c7c1dd40ad8576 0x18ce2a9876d0ede 0x139239ec2d50775))))) (q (q (q (q (w 0x187443e476d8c3a 0x6dc092817a9553 0x2aa42724aab8372 0xdac5424a2b9456) (w 0xe7414d837a950b 0xbf41218a150cc2 0x161402a83d30402 0xc3a17ec6770b0e)) (q (w 0x77c4ef46618446 0x29b418682f3049a 0xf4c02a820112a2 0xf1c1df8aaa93bf) (w 0x22ac4ef836d06c2 0x11b423484230eda 0xf4c05b8a2b0802 0x275a1dfc055153e))) (q (q (w 0x2a9c52b87cf00b2 0xac411f837b10c6 0xeac113827504fa 0x1a1c17e89cc8edb) (w 0x11a44a885450b0a 0x118c236876d0756 0x10941f384e50c72 0x15454f83d30802)) (q (w 0x160405b82011456 0x80453b42fd877e 0xefc30e82fc877f 0x28ac05b820112a2) (w 0x2de27283d300aa 0x174c5018a930acd 0x220217ec4010832 0x106450143bf8c3e)))) (q (q (q (w 0x131c208840107b2 0x248a272c3d307ce 0x2dc483867b0c3e 0x254622385668edb) (w 0x133431449cd8ad2 0x277e529841093af 0x96c3788a4f09c9 0x247416b806d0b4a)) (q (w 0x3b40df86a489cb 0x90c51488a51046 0x23ec47684e510e6 0x275c40089ef098e) (w 0xf9c113876d111a 0x16142c0805507a6 0x1a0445d867b123a 0x96a272c0b7120e))) (q (q (w 0x1ac30386f19416 0xa6406087d30912 0xa1401a85670b82 0xe741f28029005e) (w 0x11a4231846d1406 0x132c20085a50832 0x80411382470c52 0x16142c0805507a6)) (q (w 0x94c33789010b0e 0x2dc33b88af05ae 0xbf21cec4e50cea 0x9d431483d30996) (w 0x154100839d049a 0x19bc48085850b02 0x139433a80b704a6 0x16142c08a0285fb))))))) (q (q (q (q (q (q (w 0xf6420c866f1202 0x1bbc3b787370822 0x22bc16b806d04b6 0xbf43fa85a50cee) (w 0x19d405b822707ce 0xe94272439d89ca 0x27be51383ba8edb 0x19d4337861f1209)) (q (w 0x1002505c0b709ca 0x22044958629096e 0x1541e9876d1416 0x2dc27286750b02) (w 0x113c060439d873a 0x280c2b485650106 0xf6423a84890fa6 0x1dbc39b84110826))) (q (q (w 0x1b42d2825b0dde 0x24042c2858107ce 0xac417e87f505ae 0x22bc1ce824d0576) (w 0x94c113866f0cee 0x139433a80550402 0x6fc1dd4083816e 0xf4c53e42fd86b6)) (q (w 0x19bc48085850b02 0x139433a808310ce 0x19bc48283bf016e 0x20e05b84e50cea) (w 0x54a1cec12d0655 0x1b42d2825b0d46 0x10061fb84d0877f 0x1694272c06d04b5)))) (q (q (q (w 0x1db624484128b0b 0x1812505c5d70ca9 0x28a632a8a278f62 0x1972515c7a10f6d) (w 0x15842c64a4f93d6 0x179c1424a6d8b52 0x287650e841494ef 0x29f61798a9914d1)) (q (w 0x12f2549c22311a9 0x130254cc4970a4e 0x235254fc13b0932 0x1dbc3bd4aa78276) (w 0xd8c1b882849557 0x15e44bb84ac86c7 0x1cde555873686e3 0x25de02980550659))) (q (q (w 0x29a4067803111a9 0x17c2555c2f3061a 0x24cc2084aad88d6 0x2ac62b0858a955f) (w 0x93a559c7a10f1d 0x184c4e4832b0572 0xe2c28f89a2956b 0x115c21985c50712)) (q (w 0x18142ff86570caa 0x1ecc3d0878b0f6e 0x8bc2bc87730eee 0x1e2c30247738bae) (w 0x2ae61138574956f 0xc3a55dc04702cd 0x2af60838169004e 0x1ddc3d087b70cb9))))) (q (q (q (q (w 0x1dda55fc5750cbb 0x1e4c3bc4a2b9456 0x2b0609a89d28ef3 0x2b0e0b3802502c5) (w 0xc4a562c5a90c51 0x13345624ac7820a 0x1cce55987329593 0x1ac24484150c0e)) (q (w 0xb1605182c49567 0x1e6a565c2470651 0x5cc1a54acd9262 0x940138312959f) (w 0x2b4e30c88ea95a3 0x17042b54ad58c2e 0x2b662eb88e295af 0x16324dbc2b3136d))) (q (q (w 0x18441854adb8092 0x2b7e244841495bb 0x2570c611061d 0x14b4261417782ee) (w 0x2b9614c856a95c7 0xcb2573c06b0829 0x92c1964ae9808e 0x2bb61f68a4895d7)) (q (w 0x26fa577c3ed0af1 0x9f41bd49bf8746 0x2bce15e832895e3 0xbcc49582b90659) (w 0x2bde4c7865a95eb 0x175c30287330825 0x66c1874af98912 0x2bee29684be8337)))) (q (q (q (w 0x19b257ec5d70bfd 0x41c3304aff8baa 0x1c8639187209603 0xe8419782bb0371) (w 0x2c164df892a9607 0xba2583c02d0331 0x2bd434d4b098526 0x2c2e16c87be8d37)) (q (w 0xdc62eb83ed06e1 0x1f3a586c2d90fb5 0x13405e4b0f85b2 0xc0854b11808e) (w 0x1441944b138016 0x1dde3d08776962b 0x1e8616c84891451 0xcba3b6c06b0ed9))) (q (q (w 0x4b40b14a298726 0x2c6639083b8962f 0xbcc58dc12d12f5 0x2c7e304856a963b) (w 0xbfa056c04d0159 0x16fc31b42ff8406 0x17be2dd85ee8c6f 0xffa2f6c5bb0bd9)) (q (w 0xf4c20143ff87a6 0x12761ea849c8807 0x9321f2c3d107c9 0x804128424d8402) (w 0x93e100824e84a3 0x174a2f8c5bb0be1 0x7fc11245d38b72 0x3661a380d8844b)))))) (q (q (q (q (q (w 0x26da1a3c6491535 0x16ec55649b783fe 0x17262da85c89537 0x8e211ac1fd0469) (w 0x7f411b423983fa 0xf861e683e0846f 0x178a1fac3cf07e9 0x7ec10745e38b6e)) (q (w 0x275642b89d4841f 0x1172502c5b91409 0xb64559445d8a42 0xdc62cb8370955b) (w 0x2be215ac2b5125d 0x3c4a3492f8b2e 0x1dce2cc8772928f 0x20fdc1fb0419))) (q (q (w 0x1a44000420d8d32 0x634b80008d23 0x9ca066c6b90199 0x1bd413946978de6) (w 0x9ce37c82728d33 0x105a19cc70d0671 0x1d0420b46b98e76 0x1bd63a184168de7)) (q (w 0x118220bc745082d 0x1d6426d44618e8e 0x136e3ad84da8df3 0xce2230c7b308c1) (w 0x1ebc37c43398f5e 0x1ace3c986b28df3 0x1b2a35ac76f0d69 0x1dbc06646cb8ede)))) (q (q (q (w 0x1b5639186d4819b 0x1a5a35bc7230d6d 0x1ea435c46978f52 0x1b763d586dc8d73) (w 0x1a62348c7ab0d21 0x1e6437146998f56 0x1c363cc872a8dc7 0x9ca000c7870001)) (q (w 0x1e1c37942738f0e 0x1ab63b186ac8de7 0x1c9a369c7630da5 0x1d8c3af47238ec6) (w 0x8363b1820c8e4f 0x1aba37ac7630de9 0x1c5437346af8e2a 0x1c5646880148dcf))) (q (q (w 0x52210c4210029 0xf4400a43d587aa 0x1cae41a801487a3 0x5239dc8cf0029) (w 0xf4c00a43cb8796 0xf5e1eb801487a7 0x5220dc41b0029 0x218400a4427884e)) (q (w 0x1d0e45f80148e83 0x523a2c8a90029 0x237400a474791b2 0x1d6e46180148eb3) (w 0x523afc8930029 0x1fbc00a47639196 0x1e1e46380148edf 0x523c9c87b0029))))) (q (q (q (q (w 0x204400a47998f9a 0x4e009842a802b 0x10aa004c0090855 0x212c38a400f801e) (w 0x36610180d88857 0x1cea38ac1f90e55 0x20dc1e5472b9092 0xf5e10283d68797)) (q (w 0x1d0a39dc8270e81 0x20cc3a247419076 0x1d1642987468e87 0x1d6a3a3c8570eb1) (w 0x20bc3af4759907a 0x1d7e42287628eb7 0x1e1a3b1c7e30edd 0x20ac3c9476f9082))) (q (q (w 0x1e4e3e187988f0f 0xcba00ac8050029 0x1694556479994ca 0x11062d784408f53) (w 0x1d0a3d5c003128d 0x20823d7c131024e 0x23523d9c35506ae 0x2454004800f0026)) (q (w 0x4c409383d08f87 0x4c409388d48f9b 0x2016385831a8fdf 0x270c1da48118f7a) (w 0x20d61f68882905f 0xc3a425c5d71105 0x195a430c2f3042e 0x734521487b8baa)))) (q (q (q (w 0x22a608884c09127 0xc2a04ec6af0139 0x121420a46af8062 0x54c36284a2917f) (w 0x95a362c4f501da 0xb8414248c3844e 0x44c34948c785ce 0x233e28b86589197)) (q (w 0x234623d8483082d 0x193a46cc1010e81 0x182c26048dd8c1a 0x29960748152928f) (w 0x2ab62a989990c0d 0x96a559c2f5159d 0x2c860a88af9862e 0x2c8e30286530aa1))) (q (q (w 0x17fa592c2d70775 0xc8a593c5b50b6e 0xc8e3168537092e 0xbdc24c813901b9) (w 0x1f62594c10102e2 0x2cae4278915118e 0x2c8653586cd1641 0x2c8e3b887971645)) (q (w 0x48e09180010d81 0x1b0637a87810b91 0x15323c0c51d082d 0x13a428b88cf12de) (w 0x2cb6089831a919f 0x504597c3930655 0x2284599c2f31663 0x2cde28b854c966b))))))))) (q (q (q (q (q (q (q (q (w 0x81c1884b3989d2 0x2cf615b8b089677 0x2ab259fc05904b9 0x1c7438f8791130a) (w 0x9cc3884b418772 0x435e427386ba 0x1af62768b368003 0x1c463e581d71019)) (q (w 0x1f0a59bc22f0aed 0x8325a1c53d0a6e 0x4c3a14b4581c2 0x17f25a3c009001e) (w 0x120c2a94b498b82 0x16d42db85fc9697 0x232e08b88ca969b 0x19625a7c20714d1))) (q (q (w 0x14f42614b5192a6 0x4e409f88d496a7 0x2a9e0a18aa696ab 0x281a162c3a10589) (w 0x2d5e10085bb057a 0x54a000c00101f5 0x2d6603080fb81e2 0x2d6e22d845f0ae5)) (q (w 0x2d761b7836d1041 0x248a5afc6cd0f4d 0x281c1884b618a7e 0x2d9623b873e96c7) (w 0x140a5b3c36f14d1 0x1a4c3ae80e501c2 0x104a5b4c73f0de6 0x2d7c3124b6b87ea)))) (q (q (q (w 0x2db6036841296bf 0x14742a884590ca9 0x6064800096df 0x54a5b8c03507a1) (w 0x16c5094b7380da 0x54c351825c9427 0x2dde52887a496eb 0x18925b8c1ff16e1)) (q (w 0xcc24e1c3bb1386 0x144c2614b798282 0x2d1e45a8b4696f7 0x19625bdc3e716f5) (w 0xb3c37d4b7d8a3a 0x3c3ac4b7f8592 0x2e0647a80130012 0x15444fac9f50829))) (q (q (w 0xee43d6825a9707 0x2e1e1ad881e970b 0x154a5c4c7210769 0x1c6c1da49f793ee) (w 0x288c0a94b8b8d8e 0x2bde57b83b8971b 0x2e3e28885090f85 0x10525c8c9370635)) (q (w 0x9625c9c6c90d2a 0xf9c2614b95845e 0x2e661ec8410972f 0x2e6e28e85170de9) (w 0x2e7628e85170e7d 0x23b24cbc9970dd1 0xf9c4544b9f8a7e 0x2e860a0897a9153))))) (q (q (q (q (w 0x1a8e12d86a302a1 0x1dc43908b210771 0x12425d1c2d70aa2 0x7fc1854ba588c6) (w 0x24a42a84ba78406 0x13025d5c1531753 0x27d42a54bad87fa 0x2ebe17a831093eb)) (q (w 0x9325c8c3851721 0x2ec62c68589057a 0xee254ac6c71529 0xe145c88bb38e2e) (w 0x1bae375825a9723 0x2ad25dac22f1709 0x274e18a84b913a6 0x195a357c6af0619))) (q (q (w 0x126c1dc4bb792a6 0x2ee624c83d48937 0x25be2a6896f0ca9 0x2b2a5ddc2f31741) (w 0x119c2f84acb8742 0x2efe29f866c977b 0xf9c25e4bc186fa 0x103402e83f49787)) (q (w 0x2d6c2a84bc5882a 0x2f1e02c826896b7 0x83446582330639 0x15ca5e4c6fb0dee) (w 0x11665ad845908aa 0x10325adc3a30651 0x30a5e5c3cf079a 0xca25e6c0c50046)))) (q (q (q (w 0x20c2c54bcf8476 0x2f4e3288bd18b12 0x15f62be846b0805 0x14c23484bb151d) (w 0x2f5606b849c8977 0x1e925ebc4850a95 0x72c52e4bd9930a 0x1bb60e386ec97b7)) (q (w 0x2625eec111065d 0xa5c015844d031a 0x24ba015c0bf018a 0x124201418d87da) (w 0x11360238ada852f 0x12fa497c99b0a99 0x2f642a8499b826a 0xaf42c3824e95b7))) (q (q (w 0x1dc0b44bdf80aa 0x2f8e498892497c3 0x2f9609a89c90981 0x100a5f3c48b0c0d) (w 0x2fa626084bf08d2 0x4ac0b34beb8932 0x15ca5f6c07103ba 0x196a5f7c5d907d6)) (q (w 0x2a242a94bf18bae 0x59a5fac60517e7 0x11325fbc0710266 0x166c4344bf98ac2) (w 0x58c022816897f7 0x2ffe097816297fb 0x1cea600c21f0625 0x162a601c0fd0206)))))) (q (q (q (q (q (w 0x293a602c589016e 0xe72527c9250bae 0xfb45224c078742 0x40c03b815e9813) (w 0x16a42b085649817 0x303e1ec85c1181b 0x304605182b10179 0x29b2579c2c115e5)) (q (w 0x2c544954c138496 0x28ac2ba4b1585e6 0x305e028824e982b 0x30662d485611809) (w 0x17741f4845d08c1 0x1ec42fe445d9262 0x1ec6084866088c3 0xf2260dc36b1459))) (q (q (w 0x63260ec1e3118e 0x1a456f4c1f80d2 0x308e49884ac9843 0x3096534838d136d) (w 0x6e2613c72f0825 0x195a614c32f009a 0xdcc53c4c2b9456 0x30be08d84ac985b)) (q (w 0x22f2618c5610c29 0x187446b4c338c3a 0x1b160e086c4986b 0x53261bc1c10aa5) (w 0x3b43524c39839a 0x3b427a84a29877 0x146c1c2894c987b 0x30fe2ea8c18929b)))) (q (q (q (w 0x293c3dd88c90cb6 0x146c3764c419442 0x310e30c88bc8ddb 0x1892622c5a10c49) (w 0x19b2566cc2f159a 0x8641894c478c56 0x2dde5bb84109893 0xcf619e836d02f5)) (q (w 0x30ba625c1df02c5 0x30e2626c79b1262 0x193a627c0df1276 0x8c0b04c518b96) (w 0xeea629c1030332 0x11a42604c558e42 0x158c3274c57897e 0x25fe4bf8c3c8ac7))) (q (q (w 0x57a4c5c4c71315 0xee262cc1dd00fa 0x30cc46b4c5b85aa 0x317e1c2894498bb) (w 0x318625e8053097d 0x2a061e683cf1501 0x4fc631c3f90985 0x319e54088c498cb)) (q (w 0x22f232ec65d0ae5 0x1312634c8790c42 0xf942b44c6b827e 0x1302637ca0118db) (w 0x24cc6174c7180a2 0x4ac0dc4c738822 0x54263bc1e118eb 0x8bc4f24c7980d2))))) (q (q (q (q (w 0x31ee4b283c893cb 0x318a63ec79b0c49 0x15842b44c638266 0x3206298855e98ff) (w 0x320e08d83850635 0x321616d84890c09 0x18a2643c2a30ba5 0x29445e54c898b5a)) (q (w 0x322e2cb85730ef6 0x3172646c9f30e35 0x317662188d30cf6 0x12a2647c2d70c09) (w 0x310628d83cf1882 0x24942cb89331795 0x271c2bb4933890a 0xf3c2eb8c8a9923))) (q (q (w 0x324e1c286569917 0x1cbc4a98c3f1122 0x232433e88a71796 0x317446284851916) (w 0x30cc46b866f11b6 0x193401983129123 0x15a42b38a0107ca 0x25c432d4bcb8432)) (q (w 0x15845e58c68992b 0x22442c985a510be 0x236c2428c8b1192 0x231461988d70cde) (w 0x44418d489198ba 0x21ee43d8c189867 0x224462ecc4311a5 0x31a60e383b49123)))) (q (q (q (w 0x29fe5038a7f0509 0x12fa645c22704b5 0xbec1964c97892e 0x326e121826a9933) (w 0x3276621862911a5 0x231446d851b1265 0x30d661a867b0cde 0x236c16b85d715ed)) (q (w 0xdf41e18665114e 0x1540b3832f037a 0x144c23484030092 0x232442f84c1097e) (w 0x19721e1c891026a 0x199428988db0bae 0x25dc19584c306fa 0x4d41e18ab50c26))) (q (q (w 0x232445e8c351182 0x20dc1e785af158a 0x197664e85931122 0x26b419848a798ba) (w 0x32760968890935b 0x233441b89bf0f31 0xa7c2b44c9f9122 0x234c2d48c0d193e)) (q (w 0x327e2b08c9d1886 0xa7c3cc837d1881 0x30342b488c51182 0x233426684cb0b52) (w 0x15844488c9d114e 0x310662e8c9f11b6 0x271c4bc82270aed 0x2a0428d872f11b6))))))) (q (q (q (q (q (q (w 0x231446085971266 0x310c46984cd0996 0x229c64e8c411192 0xcba397c891079e) (w 0x184c19548a7872a 0x2a06121832c9267 0x2f96023804917c9 0xeca58cc37d1631)) (q (w 0x30d44644c41858e 0x319a61ac8bd158a 0x235a621cc35099a 0x285c46d861d0cde) (w 0x30d246dc8bd079e 0x236e46d88c5099a 0x236c3a986951885 0x130c0d2816691b7))) (q (q (w 0x2ad41958977008e 0x16bc1e186131392 0x4d42658ac50c52 0x224441b88db1182) (w 0x169464d885e8787 0x164c4488029006a 0xbe416082849183 0x90c10a832d065e)) (q (w 0x236e44888cd106e 0x159c46d85a510bd 0x23043e683e5088e 0x165c4648c190ac2) (w 0x164c32e84cd118a 0x1cbc44888370786 0x3fc18743c398ba 0xa74112465d8432)))) (q (q (q (w 0x1f361d283308e5f 0x2852460c2f30659 0x4c3a048c58432 0x2326473800f0012) (w 0x1d0246dc39f1565 0x2ee2559c0ff020e 0x2ee626184bf07fa 0x30d607e81030e81)) (q (w 0x310e286808f0321 0xc2a62ec2b70be1 0x264a633c21905ea 0x136420b499385ba) (w 0xe2c4d14c9d8872 0xd41124c9f8712 0x159c2b2829b1943 0x328e2b089828537))) (q (q (w 0x1d8a5f7c59717dd 0x1fec004800f0026 0xe841cd8a7e994b 0x329e1a1817a94ff) (w 0x32a649b811b0635 0x992655c33b0509 0x992011c02d0046 0x26ba656c031004a)) (q (w 0x329c0d949af8256 0x32be083819a994f 0x32c609a84c90985 0x17ba651c5ab1945) (w 0x12aa659c2c308e2 0x187441c4cb58a36 0x32e60f08162996f 0x32ee38587bd1289))))) (q (q (q (q (w 0x32f626681e102d1 0x29f418680cf0e29 0x2c54194823b140e 0xbcc42381f91256) (w 0x49c5808714997f 0xa12660c2f30262 0x281c185821f0736 0xbcc42381f90742)) (q (w 0x6fc16b89ee83f3 0xd341b788031062 0x33c38a8a7d146a 0x20940888b1501be) (w 0x24ac66087e1197e 0x4dc38a47e183f2 0xbcc58a87e10cc2 0x5320fcc1f91256))) (q (q (w 0x32dc42847159716 0x27da0fcc1f90fc3 0xe445e74803890a 0x21462eb8574908f) (w 0x20e25c5c52d1961 0x32de4268bcf8c32 0x32fe10b802504d5 0x532558c2471561)) (q (w 0x146c32a4cc196be 0x254c39a86589987 0x331603381528e6b 0x331e38387790ae9) (w 0x31f2664c613061d 0x7f44ee8c7d926e 0x213441888550b42 0x20b433d867f0ce2)))) (q (q (q (w 0x1d542554ccb83f2 0x333610f86a08eab 0x139c2e0834d0c9d 0x73c2a986071386) (w 0x1312667c2db0916 0x21422c1c6150b06 0x21464ee87070ef2 0x139c2a54cd183fa)) (q (w 0x32de33e8cb699a7 0x210c38587bd10f5 0x21541c28cd113ba 0x7f45e7884d0cde) (w 0x332c41f81f9105a 0x30520fcccb71062 0x2ab20fec9450bae 0x15845e5482d890a))) (q (q (w 0x7e42cb88430b26 0x20c42d288249063 0x132c56241f983f2 0x20c62428604904b) (w 0x132c41fc5af0c51 0x213622383e49087 0x182c26248558052 0x7e43f0487b8cda)) (q (w 0x1f862898a0a83f3 0x31ea5e7c4870aa5 0xd846334c7b83be 0x162c2358a8e996f) (w 0x2d2e2788b4a9997 0x2b3a4a6c94d1969 0x2c8c1dc4cd185f2 0x20a431088389647)))))) (q (q (q (q (q (w 0xd41f241f983f2 0xf0e1e187ec806b 0x32723f6c1ef1885 0x2c5f548298b6a) (w 0x1b062da86c09073 0x2f2a22ec52108b9 0x9d41784bcb8b5e 0xbdc32e42ef85de)) (q (w 0x117623c845c85e3 0x105a32ec1cd1745 0x2d125d1c4e909e2 0x2fea5a2c1f901d2) (w 0x1b44ff4beb8b4e 0x2fee0a0888e93ff 0x30ba4cbc99704ad 0x1b41f6814f1292))) (q (q (w 0x252c0a649498236 0x310e19a83189297 0x53a64ec3ed0ae5 0x18ac30a4cd58236) (w 0x1d4120826a99af 0x336e1f684ac99b3 0x5ea66ec4970989 0x337e0dc81bb03aa)) (q (w 0x7e434686bb01f1 0x1aee144820e81f3 0x58a5f0c10717c1 0x19b2670c12901fe) (w 0x185c47c4ce38bce 0x16442dd8a7699cb 0x47408f80f894ef 0x143c3274ce78236)))) (q (q (q (w 0x33ae29684c499d3 0x17f4302828d0d81 0x25c64b88a0a99db 0x64c15f82a11955) (w 0xa860da89950322 0x130a15fcbb70f15 0x130a655c05100aa 0x196a677c0450092)) (q (w 0x147c32a4a27944e 0x33ce0f281b299e3 0x7e428f85211345 0x123c246800899eb) (w 0x1544218854c99ef 0x1dce0fc877299f3 0x1a42346c1f90d19 0x7e40bb469183f2))) (q (q (w 0x1a4e0fc869282ef 0x1bea106c1f90419 0x7e437e46fb83f2 0x1bde0fc86f68dfb) (w 0x1a6234bc1f90d2d 0x7e4091469983f2 0x268e0fc89a28247 0x9ca5bfc1f916fd)) (q (w 0x7e45b4427383f2 0x60fc800096d3 0x2f22465c1f91195 0x7e464f4bc983f2) (w 0x237c26587f083f3 0x8343728236993f 0x33f6379875c99f7 0x162a67fc9410659))))) (q (q (q (q (w 0x34062b082430b56 0x1ef2681c4870fb5 0x1f40b34b899712 0x1b8c11a4d0583ce) (w 0x121451342358dee 0x341e03a81668dc7 0x3b4684c11b1295 0x24007876e9a17)) (q (w 0x105a686c9010026 0x18643f84d0f82ee 0x344e4e385749a23 0x65e0cb819d0331) (w 0x676136802704cd 0x66268ac0eb1025 0x29ba152c2a50546 0x138c0bd4a6f8402))) (q (q (w 0x4d4195417b81b6 0x100c2614d178c26 0x8842b64d199772 0x48634881209a37) (w 0x347612283fd0b19 0x1cfa07cc0c901f1 0x28ca68fc5190a2a 0x28ce197832b0476)) (q (w 0x343a690c9bf0cd9 0xcc0b44d2387b6 0x1eda692c3e50052 0x195c12b8d279412) (w 0x34a62eb8599045e 0x159401ac0350acd 0x34b630c89149a57 0x16f42dc841f1a55)))) (q (q (q (w 0x34be11385909a57 0x239a698c049151d 0xff46354d2d9a5a 0x246430e88e698d7) (w 0x34ce117831891cf 0x34d62b786230b61 0x16143138d250ff5 0x159c2b58d35122a)) (q (w 0x16e420f8257040e 0x245643685990b7a 0x15e269ac6cd029d 0x17144d14d37972e) (w 0x34e612783288b8b 0xcaa69dc22f04b5 0x34e260bc329182e 0x103269ccb1505e6))) (q (q (w 0x32842b24d3d87da 0x40c0af4ca18ace 0x14c0278cde9a7f 0x4940b14d418016) (w 0x13466f4d4381fe 0x2aea66fc00b00a2 0x46c5c84abb80a2 0x2d4438b4b91839a)) (q (w 0x351e2638a8e9a8b 0x308a4e4c9c9097d 0x4bc0af4d4987da 0xd3c1a986fc9a97) (w 0xc3c082837a9a9b 0x1b45c24d4f8616 0x8bc4ee4d51839a 0xfcc08f84ac9aa7)))))))) (q (q (q (q (q (q (q (w 0xba612982e89aab 0x10aa6abc1cd0771 0x49462c4d5981fa 0x19944ca4d5b81fa) (w 0x2fc0af818b0362 0x9726aec09f0256 0xa5c0b04d5f80da 0xdf45ee4d618982)) (q (w 0x31c602a8c7097bb 0x1e226b1cc910f35 0x15420147898dfa 0x359e2ed89a29acb) (w 0x221a181c3030775 0x271c64e4d698c3e 0x146c24289709ad7 0x268624289a09adb))) (q (q (w 0x35be117811b06e1 0x330c3db89e91249 0x22a418e4cc38a36 0x239a454c22f0af2) (w 0x35944e44d718cfa 0x130c02a8ab49ae7 0x152a6bac9c9097e 0x32726bbc4850a36)) (q (w 0x16bc436499d933a 0xea46a0486d9a56 0x130c309840312ee 0x9fc289812f097e) (w 0xa0e21484250506 0x29ac214c20704b9 0x15441ec87710ad6 0x35e62de85b91706)))) (q (q (q (w 0x1e445b685711061 0xee438d871d13e6 0x144c336837d1aa2 0x16fc2d4890b1af2) (w 0xb5c69585930b76 0x734436806d090a 0x2c8a2ddcd71116a 0x16fe34e8a6b0e3a)) (q (w 0x175c20a87331061 0x16a42b5890b07b2 0x24742df825d040e 0x16e403681cd0b76) (w 0xb5c69585930b7a 0x12146b888b510da 0x16fe33788e68b77 0x132c3ca82831421))) (q (q (w 0x35b42eb88f51062 0xb5c69585931216 0x12146b888b510da 0x16fc48e85bb0ff6) (w 0x3562141cd2b0b52 0x4bc5f681631586 0x6f42dd87fb0996 0x71c40e81cf0fae)) (q (w 0xa0e6b888b50506 0x175c4188be30f15 0x34ac2c985a91216 0x35c445a886d05ae) (w 0x247414188f50a36 0x263c50542838b7e 0x221c48c83570776 0xe1444f8d390cf6))))) (q (q (q (q (w 0x24742eb8af706fa 0x22d416b827f0cea 0x94c14189011ae2 0xeea2ddc90b10da) (w 0x20444c6481d971a 0x2722443c3850236 0xfb447a852f0282 0x227c2b583d90822)) (q (w 0x974113822f040e 0x1edc53589f30b0a 0x1b42de85b90f7a 0x16a469c8d6891cf) (w 0x9fc43682531a56 0x25141be8385113e 0x164c33d891911ce 0x19d448e886d05ae))) (q (q (w 0xa0c4808d71116a 0x239e69585a91216 0x239a4f6c9ed1415 0x27b2473cd2b0c4e) (w 0x326421549ed87da 0x6343eb8bed049e 0x4b44b18ac300b2 0xfb43b9889f03c2)) (q (w 0x94c46685b304fe 0x8bc48a427f9216 0x2f9421545b384a6 0x4d441c81671586) (w 0x1ef453585b3113e 0xb5c2dd8a0b037a 0x242c4368d71116a 0x1fec2668d2b0b52)))) (q (q (q (w 0x2474141890111ce 0x34942b5442b8b7e 0x34a424d8207037a 0x16f42dc841f070a) (w 0x35cc658441f85ae 0x144c20f889f026a 0x35c445a84250856 0x242c2df891d10da)) (q (w 0x1fec2668d2b0b52 0x107e141890111ce 0x246420f827f11e9 0x35c445a82d70cf6) (w 0x239c3fd84cd10da 0x16fc48e82831202 0x290a13fcd2b0b52 0x32ec699428394b6))) (q (q (w 0x25146938584883f 0x109616b8385045e 0x10ae4a2898f0765 0x232a2d9c04f0805) (w 0x232c37b45b980c6 0x16f6089814c8b77 0x16fe28e85e10ca9 0x96a2f0c01f0001)) (q (w 0x10d42a946f78ae2 0x195a3b9c47f082a 0x1b420a47d78702 0x21b616b83b28ff7) (w 0x5da13fc27f1a59 0x172244fc1150232 0x23442a848b58866 0x181414685fc919b)))))) (q (q (q (q (q (w 0x23d64a98a0a91cf 0x14920b7c0cb02dd 0x1a64370490188be 0x242e21886068dc3) (w 0x245622b845b0819 0x1bea370c6e1046d 0x15e248cc3870702 0x1c44d7491d8bae)) (q (w 0x26be1138578931f 0x1ec69f4a11865e 0x20be41786249647 0x181a5c6c02907c9) (w 0x73c62d4be38522 0x117c22b860498b7 0x6060c083b288af 0x140264cc28f0df5))) (q (q (w 0x962280c6f30eba 0x9c411c475d8082 0x349616b825a9977 0x1aee12c86bb04b5) (w 0x181a693c1730361 0x3fc3b74d2985b6 0x4144dd4d2b8496 0x34e610782569a5b)) (q (w 0x163269fc3950655 0x8041424d518496 0xcac196838d0722 0x7412e4d5984fe) (w 0x1c402b4d698032 0xe2432c4d6d813e 0x35ce2e6856a9ae3 0x18026bcc09f00ad)))) (q (q (q (w 0xab6165825b055a 0x8e2300c4390b91 0xfa41f684170dce 0x20cc5b188b89af7) (w 0x1d725b1c27f10ee 0xe412c475d8076 0xe63ae84ad007a 0x242a3aec4370c0d)) (q (w 0x1cba280c5010872 0x1364280402d805a 0x1d7420b450188ae 0x804194472f91a2) (w 0x16412d475d8406 0x242e08e84ac91a3 0x6126bec22f0af1 0xd3455640898112))) (q (q (w 0x35fe08e831a830b 0x8b4256803b0d75 0xee36e8691023e 0x181a6c0c5cd0449) (w 0x9fc1424d8385ae 0x1eae13f87aa850b 0x1e624b2c27f12c9 0x9fc34d479984fe)) (q (w 0x110613f84408d37 0x2a1a1b4c27f06d1 0x9fc5014a8784fe 0x2a1613f8a849407) (w 0x283a1b1c27f06c5 0x9fc4db4a0f84fe 0x26fe13f89be936f 0x2c12503c27f140d))))) (q (q (q (q (w 0x9fc0044b0584fe 0x231e13f88c68013 0x4a007c27f001d 0x9fc60e401384fe) (w 0x309613f8c24983b 0x264a53fc27f14fd 0x9fc67b499384fe 0xa8613f82a099ef)) (q (w 0x28ca63dc27f18f5 0x9fc6904a3384fe 0x9fe13f8a6e9a43 0x29be1e180c90241) (w 0x2cba6c2c36d1365 0xcba6c3c2f3025a 0xe0c37d4d89827a 0x363607f87429b17))) (q (q (w 0x1d7a6c7c0130e89 0x36460048013001e 0x1c440f181d90f81 0x80c0ff830e8e23) (w 0x24009873a9b27 0x365e21b85fc9b2b 0x366615b8b5704c9 0x6e26cdc3a70509)) (q (w 0x2a609580a9194e 0x363a653c5ab18fd 0x1bea6c7c009001e 0x201a6cec34f06a6) (w 0x3cc4404d9f86b6 0xfbc2564da18fea 0x36961bb8c489b47 0x28943ef80f70fcd)))) (q (q (q (w 0x338e1d38ce281ef 0x1f026d1c11f1b45 0x29a26d3c1d503ba 0x8646534da98432) (w 0x36ae05180bc994f 0x36b61f38ca31069 0x64c04681730509 0xa126d7c3690332)) (q (w 0x21626d8c3a10736 0x36ce42d88071a5a 0x15a6dac21114d1 0x526dbc23d014e) (w 0x36e60048013001e 0xa826ddc1cf14b9 0x4243b142a182e2 0x1e4a6dec7df0202))) (q (q (w 0x1d403e807b05e2 0x370617d8a809b7f 0x9fc671860914ed 0x3c6ca4a77850a) (w 0xe361c682849b2b 0x208a6e1c4f51045 0x371606f80ed1376 0x2a026e3c5db0c09)) (q (w 0x115420b4dc985e6 0x154459c8cf9113e 0xf3c28d814701e2 0x7fc5b3885288ab) (w 0x36261208d889b97 0x26f26e6c34b0509 0x373e1ba8a071b62 0x374603a812b02bd))))))) (q (q (q (q (q (q (w 0xe32150c1250541 0x281c534438d8722 0x348e1ef8d229ba7 0x375609b813d0edd) (w 0x375e07280f102ed 0x36a2150c0110541 0x3766422890f140e 0x9924dec3a11379)) (q (w 0x9aa6edca070566 0x377e1228ddd8b56 0x54a63fc21918fd 0x2a6c6804de1839a) (w 0x29841424de39946 0xdf45084a619b62 0x379655784a89423 0x2422218c4310819))) (q (q (w 0x16dc11382430aea 0x4b465c4de7865a 0x4f409b88d49973 0x332e665858c9bd3) (w 0x2a6c2c54deb8b5a 0x207c07687fc9bdb 0x37c654486049bdf 0x37ce41180ed1001)) (q (w 0x1d126fac1370029 0x37de09881270cf6 0x37e640b80ed0fe9 0x12a26fdc1190419) (w 0x28844c284ab08aa 0x37f63f78b0488ab 0x36d2423c8471509 0x36d61d08db1150e)))) (q (q (q (w 0x2bfa184c3091bb5 0x36d41944aff8a26 0x36d61798a870476 0x376e4a28a2b0af1) (w 0x19d450f4dff8bae 0xbcc4234e018b5e 0x380e048818e908f 0x2a6a702c7bb1415)) (q (w 0x16b44a089830582 0x381e1968611065e 0xb7c4868c1f0fb1 0x42c6568acb058e) (w 0xbcc09680cf0ffa 0xddc6e7823b118a 0x307e4278da9140e 0x8ec60f8b5b1241))) (q (q (w 0x213c48f8da9140e 0xddc4294b5b85e6 0x327260fcda91b6a 0x336c2eb87530ef2) (w 0x90c1b88dd8995b 0x42c65f82270476 0x16bc46289d7019e 0x5542684db58222)) (q (w 0x373e2d788c50c52 0x18745ad84a51b6a 0x1ee44a24db58c32 0x37fa705c7791c13) (w 0xdf46ec822707da 0x37244958af5065a 0x18741798c1f1b6a 0x19d433d8922983f))))) (q (q (q (q (w 0x5747004db59b9e 0xdec491829504de 0x18a419d8a07150e 0x16bc46282191b52) (w 0x24ac57a832d0402 0x36a21bdc2f31b6a 0x307c1bd8dcb108e 0x187430c84a516b6)) (q (w 0x195461f888286f7 0x85435048479416 0x27a46d684a896b7 0x223428d88470f6e) (w 0x222c33d866f1102 0x186430e837b1112 0x49409588d486f7 0xa1449388da983f))) (q (q (w 0x36b60e78bce91b7 0x236a6dac935185d 0x7641e482e305ba 0x2621ccc36d0732) (w 0x31405e8023091e 0xdd405182df047e 0x2a446a4023940e 0x1f0a6e4c0ff020e)) (q (w 0xb7c1324dcb8a72 0x36fe10c87d91b7e 0x37440af807b11a9 0x11741f48c269b9f) (w 0x89c1b8890c984f 0x281c3ec8dbf0046 0x2432011c1e1109e 0xddc5634dbf99b6)))) (q (q (q (w 0xffc23481b8958f 0x8f40538db70612 0xacc0dc4309940e 0x8f405382651b6f) (w 0x193c2e68557050a 0x15546e487c29bb3 0x18346ec85050a16 0x258c1848c670616)) (q (w 0x41c46a80751bbe 0xbc442781e11b9e 0xa12184c219158e 0x377448645058d42) (w 0x24c41908cdb044e 0xb6c1db8717126e 0xc4c1a680230386 0x44460f810700f6))) (q (q (w 0x2b1c40f84a50612 0x19fc45b83850432 0xc2633889208047 0x1412011c8a10046) (w 0xac45038c6715ba 0x3022190c26b04de 0x377c0b3890d037a 0x141646a8c1f00ea)) (q (w 0x5a408881bd125d 0x1414083807b02ca 0x141617882190a36 0x128c256811d1a45) (w 0x1d9c3b2897d1262 0x26042a985150a32 0x37c0de83ed090e 0x5940b3890d0fb2)))))) (q (q (q (q (q (w 0xdc03a8ddf17da 0x19b2285c8d5183e 0x281c0d081a31b32 0x1ec189816502d2) (w 0x2484315850b020e 0x13d442782f10a0a 0x133c10c8ac7103e 0x228444880231206)) (q (w 0xe1438a4023894a 0x22dc40f8def037e 0x1ff41a6836f06ee 0x16ac5108dbe8a0b) (w 0xf9418d85690e12 0x33a445b85cb070a 0x183417b810b0cfe 0x14141898add0616))) (q (q (w 0x46c10c861d123e 0x187448f83090ffa 0x16ac656890c8a17 0xc4c56e80330ad2) (w 0x1ff408d82190a0a 0x142c18485558c32 0x186430e891f1142 0x264c0f683c88613)) (q (w 0x196445b87d906fa 0x1eec0858c3917b6 0x37c17b86cd0eca 0xc2c3ab89311442) (w 0x15542558c670626 0x864427851b0a0a 0x141630c87fd0236 0xf9c1f68a771219)))) (q (q (q (w 0x207c6858c3b0a26 0xddc1ba83670e96 0x377a285c84f06de 0xfb448685ab089a) (w 0xe6445b81cd0d4a 0x864427810b11aa 0x336a1ccc0df0ffa 0x13d44868a4312da)) (q (w 0x15a440f85ab0382 0x2b741898033125a 0xc2c17b83990432 0x2484285831315ba) (w 0x1ff408d82190a0a 0x8c18489030c32 0x186430e891f1142 0x4943ad402386f6))) (q (q (w 0x1ec03a87448613 0x141622385d28733 0x1412285c5690ace 0x2b842b485670546) (w 0x141610c85af1892 0x15a42aac84d0acd 0x414543831292db 0x2f6e2d789d694ef)) (q (w 0xf7c08e86931a3d 0x128c66d84a907b6 0x1dd43bd897d1442 0x377c48783ed0aee) (w 0x37c0838745006e 0x29dc410850509ea 0x2f6c11382b1120a 0xbc41cc826f04d6))))) (q (q (q (q (w 0x228c42985af0432 0x8c1bd88910c3a 0x2f6e39087968733 0x302632b85d50b15) (w 0x206447e84f51aed 0x19342b34c3b9222 0xc82633c31315c2 0x31ba190c2191382)) (q (w 0xc8403d807507ae 0x8c2d7821905e2 0x27ac4a242f18732 0x34d43ab439999b6) (w 0x110442a856693d7 0x8642d7856118fe 0x159c019884c90ab 0xe14705484d8ad2))) (q (q (w 0x1fdc2eb87eb193a 0x243a637c7e91002 0x18744514c7f8c3a 0x9ac02c814e993b) (w 0x1b343bc8577044e 0x46c61787570ea6 0x31bc63f83ed193a 0x141434080df0432)) (q (w 0x19ec42a85af0cea 0x12942d7862909a2 0x8e178802306f6 0x2922178ca951285) (w 0x99a1f9c3f30466 0x30145038b57056e 0xa12282cae10626 0xc3418982f50422)))) (q (q (q (w 0x170c2e24577950e 0x1de630e89048b8b 0x202a4a1c61d1171 0x4a524c75b0202) (w 0x1622637c5070a1a 0xee2656c23f0be2 0x18744454ce997b6 0x222433d8d0b8046)) (q (w 0x1f1a69ac6190046 0x34437181dd05b6 0x21dc2378471070a 0x8fc2ea867d0be2) (w 0x20d40888a6d1832 0x21d450b84ab07ce 0x223428d86191112 0x30342ea8b48906b))) (q (q (w 0x1eec4234d999832 0x146c41a8a21108f 0x19bc30c8889111a 0xdec30c88890fce) (w 0x8c69a88811a16 0x46c4a68876906b 0x19bc446867d10ea 0x342c69a8881106a)) (q (w 0xdec01186191112 0xdee54a81508047 0x19b241ac2cd0771 0x1f0c2a08a958bd6) (w 0x2aba546c613151a 0x31ca557cda307de 0x2abc6eb841707d2 0x2e4e5c98150955f)))))))))) (q (q (q (q (w 0x104a685c3e51405 0x16ac4264d358d2a 0xfb448685611b7f 0x372e2a08dca9b93) (w 0x373e6248add1099 0x381a6ecc05d029d 0x32cc3364ddd8486 0x90c6f54ddf8372)) (q (w 0x28ca700c5611bd7 0x18840114a339b62 0xc2609583089c17 0x383619786631281) (w 0xf4a707c2431502 0x16b47074e1192ee 0x2c8e0ea8b229c1f 0x9ac709c2b104a1))) (q (q (w 0x89c18e4e1584de 0x4dc09e87449c2f 0x386e2d58c9a9c33 0x27b2607cc0f0bf9) (w 0x72c5e74e1d8a36 0x1a416d881c979f 0xe841984e1f8392 0x388e093832c9c43)) (q (w 0x38960e782db0771 0x389e17282df0509 0x122c0e789891c49 0x19fc28d89029c53) (w 0x38ae31c88b712ea 0x362a716ca8f0b21 0x31543cb4d8b86fe 0x38060988e0098ab)))) (q (q (q (w 0x36ea717c12b0e8d 0x38c624582db1be2 0x496092812b0e85 0x15c16f8a9b1831) (w 0x91604f824504da 0x2a262fe8a890aa1 0x219a719c4a10a95 0xfbc0bc4e358cf6)) (q (w 0x11c40684e37845a 0x29b271cc5e908de 0xaf416082c309c2 0x1ac56f4e3b8be2) (w 0x38f60358a7095bf 0x38fe4418e1d1101 0x159271dce391c75 0x5c42e686a116e2))) (w 0x11c4237899514c2 0x4b42b085a90bd2 0x2a3c15e8a6c94c3 0x530ca610be2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,6235476935654773530676),(21,66800826099900788803485832),(22,98967322140813),(26,1062977070576533701),(28,103374078517964623246032903),(29,534980711300385830223629119782615781621764),(65,1121523314164293758),(68,386605299501656585157741767432309592686596),(78,1842015131635146758),(84,549711271537550547573542109319),(86,113260906021007),(91,1121523314164293729),(92,16912121909),(102,1932058535269662739),(104,628940642424331266672850813070),(108,100067639189659),(123,810733705034899477),(124,163423802254450953630540414980),(125,10330559504839539228677),(135,3578983624815705006100),(144,19949268380100378662846468),(145,25994340335139282386731012),(146,864775251229179968),(183,1270064576834265111),(187,1842008532686258180),(188,391851654179504150),(189,116010960257179),(192,96716463925149483609071637),(194,61151627840759837121052348107725340704),(198,4685936913315822444552),(203,8228238752157111845004),(205,99517749108884),(206,1044931881915957381),(252,2576128490155799620174094440783916),(253,421971238626495623837783320726126714732548),(254,572014334193418278),(262,1823994134176776196),(263,1315079681447600132),(270,105565196558400),(274,810742502202318980),(282,262460819745340580137078677510),(283,10847144907794660253702),(284,10847144912193109417990),(290,42208039760636388160805745999159025761),(294,819750800968704134),(295,1035923583082487942),(296,1035927981531652230),(303,1148555359906676919),(313,307041168527758110209454997532),(319,1040433780048076967),(321,3579082699059235029000),(322,102266259734690),(331,126457663250569),(333,8707908162161957306536),(336,67103500276666613709832339),(338,8744747577974843482260),(342,911213333409656503150812930056),(346,68009752131199995640807559),(351,202868419051582),(354,8781474434586324025489),(372,864788446912544809),(375,105564995911824),(376,215421214167868895066453123092),(382,11806479192864883712025),(383,837769598330101906),(385,96716463884617087231197205),(388,819739254955474998),(400,1139538261221646472),(401,139102919516317),(412,1878035133500973082),(414,8043649714781443809426),(419,1130533811484336284),(433,869298643609600157),(436,1139514621251829917),(440,572013783363665942),(445,19647332181193240051105800),(454,869299743725289634),(460,572013783363862550),(462,104465887019161),(479,1771072099553707761684),(481,548888),(485,80273342496835),(488,887298196832829572),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(496,1459212463857246212),(498,13691822212),(505,3800421126440300494855),(506,12027736550504854511622),(511,126458200178887),(512,8523404687681248616600),(513,126457663250566),(523,15053020595190753755202),(525,923326993851793540),(527,572013781686083625),(528,932334193106534532),(530,4685936901221664497689),(531,986377388634980484),(532,10921215642752396894216),(533,4685936901222134415408),(536,12101532537847171039300),(544,9298280533713791295624),(550,1044962122310688903),(552,1860056469454905382),(554,8701468188776658409987367395074069),(555,1657381843852976176),(556,108211847831768195266109472),(558,227057674674255),(560,1724939137671037008),(586,1265564827779727392),(589,4685936901222134317088),(590,119861130453138),(605,14966907031),(621,1891563526716874778),(623,1139534965237235890),(624,628941247698974383220416757902),(626,10920940892388331929625),(640,61147003087371706902721048117766389788),(642,42041886261163274119500206725678661729),(645,1135034664614199460),(658,311992929939422362203222278210),(682,1044959371585683588),(689,9335178526013210984613),(699,6678505073937625620628),(702,131407277514886),(705,619042261483807790925434208406),(706,1333091880732508185),(729,126457663250575),(732,14647012062339038109705),(733,2150098843603716468584700197396484),(734,10330424396850718212115),(735,1720444883556900943),(738,309517956961044677848063229998),(740,1639378441399271468),(745,138554371571884),(752,207994783005536658841307095046),(753,13503584176538181550126),(758,139654017630382),(759,131407076245678),(760,139654017433774),(763,12987007780782785044512),(768,1639378441399410732),(793,29319845686888028388589600),(794,1017933926738911410),(795,1144052860663316666),(802,100067638419510),(814,2109610787560103620623638798213128),(816,99517748904069),(838,1751936540138848260),(839,138550545711189),(840,1769950938648330244),(841,1787965337157812228),(842,3481929),(843,1751958533056086060),(844,1769972931565568044),(845,824258248483979412),(846,3481897),(847,29319845686869884097691656),(848,1139538264241578148),(849,257506036793998641153001570312),(850,3210048751038095368212),(851,1445714860993806384),(852,15200680120022714261529),(854,3318029),(855,103366241173637),(857,3481873),(858,3514641),(859,3547409),(860,14352044320389790793794),(861,732948758678933967724783665156),(862,12987079838376621506589),(863,12885426229),(864,37480722203628425615786028),(866,3579051193653321211912),(867,3449113),(869,3514649),(870,3547417),(873,3318043),(874,3547421),(878,3219749),(880,262474118076930293647676858374),(881,38387453524888386267496496),(883,3350823),(885,13023869716791220813832),(886,106390158035979087915786269),(888,13614165527149926465544),(889,14794766178158820032578),(890,14942340130748496445506),(891,732894054785826105828969881608),(892,1878052727834763290),(893,1819512527466643500),(894,1842030525603495980),(895,3547445),(896,139104931545141),(898,3449143),(901,3547447),(902,3252551),(904,88514981232656),(906,19647332235236435579551764),(908,3121473),(912,3547457),(913,3318085),(915,3318109),(917,80273342496875),(919,67798091974239577311694488451628417072),(921,3023177),(922,15237834863131768119390),(923,2941257),(925,756685010740740136),(926,11806208974137992675345),(927,14610298737421724516418),(928,80273342496852),(929,864771401797632064),(930,1134987379439861884),(931,1143994578694602878),(932,28413151353713249686683668),(933,864776896871931929),(935,124258908332187),(936,10200981528),(938,423386197419933718),(940,963850593599782998),(941,819735405523927094),(942,12752183459),(943,1035908187637710950),(945,684627416702812184),(950,1477237857080123409),(951,1008886589873487968),(953,106397573658627413568126984),(955,3449191),(956,138553498271829),(960,1010197459362789713817104908354),(963,810728206269186100),(964,1652879341253935148),(968,3481969),(969,657604719426961424),(972,1040435979809554582),(975,3449209),(976,4685968447862150078481),(980,59378191638545),(981,4422080338314117699579800034803847),(982,2629929),(983,7084373967159050666048),(984,99517748977797),(985,1134992872366907445),(993,1117012568181407864),(996,17046683701),(998,1148518522240155798),(1003,1720444884026400827),(1008,210021687222375),(1014,8301958157414907936913),(1015,9150409303414520447096),(1021,12101532530699741241369),(1025,3837359667077674434568),(1026,238048428613654),(1032,210560637919254),(1038,19647258394216945212882952),(1042,136904701567129),(1044,15053034108739421585474),(1046,7464798320405253933122178592931872),(1047,4464580475937247166496),(1048,1657385142991986736),(1050,1441187619047596064),(1052,1035946675980648595),(1055,16711876777),(1057,136903627448473),(1059,129364249988031787475648564),(1061,1035926878865449012),(1062,127558516768917),(1064,4685941425712683999270),(1066,1135044010798653609),(1072,824258248953725061),(1078,1441187619047702569),(1085,77077802650529023699435670),(1091,4685896380920317272089),(1096,1491011),(1097,1585320401322909721),(1103,15089828501747556081668),(1107,1148524020133838998),(1108,59489240893207201812493318768545947689),(1114,1639378441399312428),(1119,1477237858892283912),(1120,100617462005910),(1121,10921224649951651635236),(1122,100617462030484),(1123,869296994543485073),(1124,119860593524820),(1125,14647012062339038109700),(1126,1010265461440143036158426234912),(1127,4685909893919564873760),(1128,10921089541962830520358),(1130,1116972980930379896),(1132,6678428501746964791380),(1133,77075957791451526288654493),(1134,1139540462862303411),(1139,1657385142991847469),(1146,227057674805342),(1152,311994441502547770308997775426),(1157,1540278906014588947),(1162,1477237858758156356),(1164,14905541226988472623148),(1166,13208440771110232440870),(1170,188023401332823),(1171,1148555905367113890),(1172,2892057),(1173,104465887043734),(1174,846776247090651269),(1175,3579091739247999451158),(1176,3383639),(1177,116011228913814),(1178,1544791853705510950),(1179,3383607),(1180,18740379517029239962648584),(1181,154485544902678),(1182,25691961310803128658108438),(1183,1396185707164590121),(1184,1071984270166614182),(1185,138551350698048),(1186,210015244574782),(1187,1130522268155822230),(1188,3800421122591070298132),(1189,3468379716618840883220),(1190,4685909891719199383574),(1191,1148536666665402521),(1192,1044959372122824868),(1193,3383679),(1194,6936791011218812985484),(1195,84122774044756),(1196,14362001461),(1197,572008835561537558),(1198,1139547607003021364),(1199,139104931807296),(1200,136897519943744),(1201,1013428673683046536),(1202,106115691282594),(1203,972883632652992648),(1204,140204443664448),(1205,136897654390848),(1206,127558516768900),(1207,4685968444013859799072),(1208,4685936918816468107296),(1209,13577348634285194215472),(1210,69277555032128),(1211,109413689344135),(1212,140200014823574),(1213,140200014921878),(1214,3416405),(1215,13023838211936606199833),(1216,3579091739247999762464),(1217,8560329705973257527465),(1218,3514721),(1219,1445708812874547232),(1220,1445708813008764960),(1221,1121520016703504534),(1222,1720444882952658999),(1223,7969700589106596290695),(1224,4685765758937796493344),(1225,869296994543542434),(1226,8191061518541202309262),(1227,31434358953969869062979620),(1228,1139548157295566941),(1229,8191327264458147291289),(1230,1661888742619406423),(1231,680091377186824230),(1232,226505905651744),(1233,262470492037476332793191841836),(1234,824256599686299783),(1235,103366241001619),(1236,16912449589),(1237,59848580340445931772117127),(1238,792336940066679315466660741152),(1239,13208620918393929523270),(1240,689132662241525788),(1241,103366375415956),(1242,1589806406750830624),(1243,105015844151461),(1244,29319845709414273399390228),(1245,1139511323186667668),(1246,100617059377302),(1247,1148522920622260386),(1248,127554691555464),(1249,4464580475937112850464),(1250,1013428677844189334),(1251,3383655),(1252,8191327264456335212694),(1253,9335052421375286984858),(1254,127558517104804),(1255,7969862734086948462728),(1256,84122774044758),(1257,69521167678161807717236870),(1258,9371635123209427206198),(1259,136904768757913),(1260,1126024165750956215),(1261,1044959373397991630),(1262,1396185707835744294),(1263,1337626268631859208),(1264,136897654063168),(1265,123159866179671),(1266,314467903397401868480129982505),(1267,1481701871268839432),(1268,3449175),(1269,1544748417559986184),(1270,69825901346903),(1271,19647258394216945212899348),(1272,1724931989905834064),(1273,3449161),(1274,31435650401719606072344584),(1275,31435650392705809076453384),(1276,31435650401713008331194376),(1277,3137847),(1278,572008833883758630),(1279,83572547723273),(1280,1139538264241840292),(1281,1135034664614461636),(1282,9298226493818341236872),(1283,1139514621721690274),(1284,3449129),(1285,210015244574814),(1286,720660062951104521),(1287,76471236595698683505442950),(1288,886420382019098321365909422143),(1289,10330424401798990340103),(1290,100617461989524),(1291,1540300898059345990),(1292,138548666343448),(1293,16912678936),(1294,1535784652907249672),(1295,1121523865598214296),(1296,3514711),(1297,2629913),(1298,810733700538114069),(1299,38387453524886736060530736),(1300,106115154362518),(1301,3137895),(1302,103366241173677),(1303,999903580948381729),(1304,14094136728912508477534),(1305,824253301151514774),(1306,1139511323186667653),(1307,10201571352),(1308,71333560125763489279221905),(1309,193520556818464),(1310,1589806406750928928),(1311,29319919527907518889558048),(1312,136904768675993),(1313,193520556802080),(1314,4685909894469454970912),(1315,12080619604),(1316,55012803184930330922893340),(1317,6715317457704702353462),(1318,628941247698974383219207839767),(1319,572013783833829438),(1320,3514697),(1321,2695465),(1322,31435023104310517017395208),(1323,3578983638010448625672),(1324,1261025489527668741),(1325,1589788262325714952),(1326,1585320401456857105),(1327,1481701871268823048),(1328,2832539047345782565393822882524452758012240006),(1329,10330361346455935041553),(1330,10330320812410021150725),(1331,1531305793096949828),(1332,103366375415972),(1333,3547433),(1334,136904701427878),(1335,1992356458997481521156),(1336,1477234008789426184),(1337,1477234008789426201),(1338,8117414171977224265868),(1339,6678505071188846551193),(1340,103366375415981),(1341,10330415389651463372805),(1342,103366375415941),(1343,76473782453559083740340386),(1344,1040432131183288470),(1345,628941247698974383220416692247),(1346,869298644079460514),(1347,851279847053607069),(1348,33249445004549917436936224),(1349,32644834489262066062721056),(1350,42374213582129864299169622234565419128),(1351,117661570228358),(1352,62870636653085369849487502),(1353,9150400302811999944824),(1354,9408965499558397722799),(1355,1261030437799796758),(1356,1013430327178879174),(1357,139654017376430),(1358,9371909852130196578344),(1359,972895730301067411),(1360,67707446749699107198189704),(1361,7674638252319962153096),(1362,2548009),(1363,9150553435095270719608),(1364,12080619572),(1365,74960337616136971368841336),(1366,61151627840759840220136887035445510176),(1367,1182081067942341869590793875923554139732353032),(1368,1071984270166646959),(1369,815235655193903188),(1370,69521019978091384634785926),(1371,1855543526596149296),(1372,1612380483202383975),(1373,972869339471618183),(1374,7969808689242353901701),(1375,38387453524891684802379814),(1376,968374536138596406),(1377,972865490711134341),(1378,16711999704),(1379,1139510222534189209),(1380,136904701649049),(1381,127005875388591),(1382,4464580488032411901977),(1383,9224227824150620029085),(1384,103366240837765),(1385,16912449657),(1386,2064505),(1387,124257968619629),(1388,126452360929364),(1389,1697910392141512736),(1390,124807187701924),(1391,1477237856945905681),(1392,124806717800596),(1393,9408852906269715513494),(1394,1017921279804940452),(1395,12101532530699741241361),(1396,824256598411124871),(1397,1040432131183132807),(1398,3800421126440300625942),(1399,13208364209916567281702),(1400,9298023808193663434908),(1401,131403921899695),(1402,100617462079638),(1403,38387453479834795660148768),(1404,732891937652792580756763500552),(1405,9408852906269715611798),(1406,13577375654783514107952),(1407,1148555356684542047),(1408,99517748945029),(1409,999899734335553686),(1410,9408663735841026490518),(1411,66497856797758229383905413),(1412,864788446912512165),(1413,684626311486185496),(1414,1134986279256465449),(1415,79170474745897),(1416,6494006103054195196039),(1417,85772108734599),(1418,104465887043719),(1419,972878135564640404),(1420,1950163646374346784),(1421,140200014921881),(1422,140200014946457),(1423,138004548583588),(1424,8782540868951955669640180626825224),(1425,761194658957279365),(1426,1441187618913329184),(1427,202317321011248),(1428,118209647976595),(1429,9150454357554480742416),(1430,1396149973036507155),(1431,106115154460822),(1432,118210453495986),(1433,118210453495989),(1434,9150553440594842026038),(1435,13208337187766832390185),(1436,12987079838376621940768),(1437,846776247694557221),(1438,1076465875937460389),(1439,10921089541962830520356),(1440,42041906434595767819830522822932168736),(1441,1117015317564457080),(1442,14942159953224739758086),(1443,981897982156210240),(1444,1657454962383061072),(1445,1585320400853245984),(1446,202317321011280),(1447,103366375415845),(1448,227057674731582),(1449,972895730905170070),(1450,1117010915222388856),(1451,1139542110049312935),(1452,10330559509787811454981),(1453,1139538264241578153),(1454,869298644079050780),(1455,18858582120),(1456,1135029716073300092),(1457,475422778704764485921533329460),(1458,119687567288490562035482690),(1459,1139516820879220900),(1460,168797668150216573936684183442075429158916),(1461,6653437518339196800118881595228166),(1462,12101532530699875459097),(1463,14094897809208430420000),(1464,108312969494662),(1465,1261030437799796756),(1466,257506036793989633953746812936),(1467,1697914238821498888),(1468,968378385771675814),(1469,972895727079120967),(1470,1720444883154100286),(1471,14905446628855839596585),(1472,981902380337037398),(1473,31435650401713008196976648),(1474,257511175503540295367743766536),(1475,9150287690829337731133),(1476,1724914395572043808),(1477,9408852905718818726041),(1478,13691822217),(1479,9335169515514481582200),(1480,38386973832963681350451225),(1481,31435023095294520595759112),(1482,89464348038150891455676424),(1483,999917878961684551),(1484,1477288986652753928),(1485,122408425186410819356295234),(1486,119688342092277903713206338),(1487,122609975935060),(1488,140202162446514),(1489,123314344747336099095494722),(1490,123159329734855),(1491,12617949347),(1492,1265564827913945120),(1493,29319919473846178935898120),(1494,8523368657784918950023),(1495,846779546430898324),(1496,70126220951332925597876358),(1497,1855518784765689888),(1498,2109625634075198725154377962881032),(1499,227057674862654),(1500,69823657410009289765077124),(1501,140202162446517),(1502,139654017458350),(1503,1148555359906619582),(1504,1148555359906619455),(1505,999917878962176071),(1506,6653437518339196800118881595719705),(1507,8560081976655523119113),(1508,421967749342159459622661945971799740268548),(1509,1139547610090479785),(1510,7674638256168252850309),(1511,1585320401322582033),(1512,9187550532977523703934),(1513,9408961004756541432034),(1514,119861130453143),(1515,193520556818524),(1516,3088737),(1517,3023169),(1518,100616454529047),(1519,131404995559591),(1520,7969808679346279424133),(1521,13577272056596035665965),(1522,7969961814377993674887),(1523,13577290084191100600337),(1524,8486475169637499846790),(1525,126455112474729),(1526,118757524643975),(1527,24025817167),(1528,1720444883556876350),(1529,1661881594988331040),(1530,33249297399069380650074144),(1531,7969961801733610020999),(1532,127558852092039),(1533,968379483134885942),(1534,972865490711117959),(1535,972895727750684820),(1536,103366241132692),(1537,6198813158030546354216),(1538,9187550532977523703905),(1539,100617260753049),(1540,115460976102903057294024766),(1541,5903665252851260727429),(1542,136905037242564),(1543,111230362923486585471762501),(1544,6457112614906776092808),(1545,1121523314097315975),(1546,1724939137402593318),(1547,8486358058452854882472),(1548,136905171460193),(1549,106115020243117),(1550,7121298999747663904913),(1551,1116976830361927800),(1552,1477237856945774609),(1553,227054990180374),(1554,7121303503347090104497),(1555,4685941416917597806600),(1556,8191210153272293900423),(1557,197370860912702),(1558,100617462063261),(1559,1540278906014588953),(1560,137454457340082),(1561,170434436251703),(1562,707149264137011284),(1563,12986944727638283100185),(1564,10330613566177009647636),(1565,871586562932964408473254813781),(1566,12544222866020157857817),(1567,136904700715105),(1568,1441249191900201020),(1569,1396149423549374502),(1570,3080313),(1571,1148557009174118590),(1572,103366241099924),(1573,972883632652992660),(1574,1697904892972556313),(1575,45036065741763300741554198),(1576,1139548159443837116),(1577,544758906216522944908151144581),(1578,1661864000654540832),(1579,972895731106570390),(1580,761192459732680849),(1581,11806353092076256960529),(1582,139654017433777),(1583,1720444883556638775),(1584,999917878962176135),(1585,8191327264457945718919),(1586,999917878962151559),(1587,1139538261221605524),(1588,11806353092076257116189),(1589,1040453574143393927),(1590,1044959372055445636),(1591,1013431426018943123),(1592,972895731106242695),(1593,31435281358738545006813192),(1594,8191210140627440353415),(1595,8302034736750447935623),(1596,1261025489527685137),(1597,7121289985950399873177),(1598,20871848040),(1599,138553900974165),(1600,8302025743848535875744),(1601,11437553330685716389913),(1602,1657385142991724561),(1603,138554371571901),(1604,136904701575337),(1605,10921224649951651635208),(1606,2695489),(1607,13577299091389214629929),(1608,1860043827621445670),(1609,1720444884026400823),(1610,38387453493361538668937248),(1611,999919528296767638),(1612,14905446626656816316453),(1613,8560329682331811217544),(1614,138550679609398),(1615,1121515609998917656),(1616,8707908162161353261224),(1617,127006882062505),(1618,981897982155882520),(1619,127006747828393),(1620,1860034479021023257),(1621,999917878961823879),(1622,628943666177924516973473243303),(1623,815249400700018821),(1624,8302034750497363517593),(1625,16040902799),(1626,1540300898059345942),(1627,106115422920873),(1628,1013428675696337044),(1629,10847144912193042309126),(1630,1121520012542247048),(1631,8560104494653659848837),(1632,4464580457792821968916),(1633,572017632728588375),(1634,10330361346455935025169),(1635,1400679964231917606),(1636,116010624778388),(1637,8560329705974331129990),(1638,1139538264241643693),(1639,7464798320405253631381003559247889),(1640,9224227824150620070045),(1641,1585388571379613776),(1642,10330568524683177787400),(1643,1148557008368713906),(1644,8560113501852780404871),(1645,188023401275414),(1646,999919528229519510),(1647,67103426624814251550908551),(1648,7969961813278951940243),(1649,1148555359436914863),(1650,138552827387990),(1651,215421516141055859897210675204),(1652,1661864000788758560),(1653,9408852905719624155286),(1654,7464233776522854857858349510787138),(1655,999917878961578119),(1656,1720444884026613847),(1657,8302034716959037333646),(1658,2576128491667288936085707345477676),(1659,1013429776952729733),(1660,1585320401457225760),(1661,252559716987521837668862312452),(1662,12876304794493026664514),(1663,8781695141205171814550),(1664,130857387352233),(1665,1134986279256858705),(1666,7969754634501483577489),(1667,7969754636150751019143),(1668,3468379729263694389268),(1669,1135034664614461572),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,10201538584),(1673,1860047126223708198),(1674,702607724915138581),(1675,968389931113570457),(1676,549710667369995814319500083332),(1677,1062977068563013765),(1678,8560329705974398263431),(1679,119687567288493311217205314),(1680,77078245444448234050519202),(1681,262470492295739758674184388614),(1682,10920940901734180765704),(1683,7010605009111415439502),(1684,13577290084189959888913),(1685,4685791270896170439204197865914464),(1686,1139511323186667673),(1687,1071983720075411495),(1688,117661570228361),(1689,1396172513494884393),(1690,1914087021606387720),(1691,7261652348774667755357265938145318),(1692,6004316231097827095129925926305796),(1693,89464348038150891925479432),(1694,12101532543345400348740),(1695,1148524020133937302),(1696,67103426665348848495566983),(1697,972877036053012627),(1698,176480139853886),(1699,9187491977934352736390),(1700,227056064061462),(1701,968361891083747464),(1702,15089914069593136472110),(1703,623979815102177205570130706585),(1704,8560329705973257527431),(1705,11437553339481809412137),(1706,1540287703248461831),(1707,11806353092076257017881),(1708,869295345343234198),(1709,761194658957254801),(1710,631412290081829153766563184775),(1711,10920940892388331913241),(1712,4665489063924366846413394807013524),(1713,1697914241036107814),(1714,126457663250599),(1715,2251609940426824538008949281472556),(1716,10920940892388331790341),(1717,1860047126223708247),(1718,7305658334849832984711),(1719,4685936913316292403225),(1720,1720444882952609847),(1721,1139534963693428900),(1722,569519521424225352751793848470),(1723,1585336894333091927),(1724,7305658333200229924999),(1725,17614096576439003012277370320161398790),(1726,108202919607636518030991401),(1727,1396163717401862163),(1728,9335119953376042066052),(1729,13577290084189959888937),(1730,869295345544437908),(1731,106115154485401),(1732,104465886945415),(1733,14905446628856175190060),(1734,58035117751989548841205824),(1735,1135026966690889852),(1736,1035947774888738918),(1737,12148039828),(1738,981897982156013608),(1739,13577299091389214728261),(1740,111230362923533864471896144),(1741,1148522920823586978),(1742,14905446628856040955950),(1743,6198808639032118452264),(1744,8264952076524132671509),(1745,188022327271431),(1746,1139510222869733524),(1747,88520953921552),(1748,103366375415977),(1749,6494042131851214160008),(1750,1585320401322909713),(1751,626464157218677832465591206033),(1752,105015642783906),(1753,76470756885714495001133084),(1754,31435871731111196889497625),(1755,8191151602079091572878),(1756,981897982155915292),(1757,1585320401457127441),(1758,6678405983748827086872),(1759,1040455770079264917),(1760,1040432130579153043),(1761,9371648620262064889941),(1762,628950011267387356729242230805),(1763,13577272069241694453807),(1764,74959636554276183219036231),(1765,1148554259388268664),(1766,619027450555899340452879679642),(1767,1044938479791055012),(1768,761196308224704647),(1769,9334876759546322518178),(1770,1008906931979452512),(1771,15089819494548301324294),(1772,1261021641035644935),(1773,38387453524891683191767078),(1774,9372067512757542789270),(1775,77078245408419437501218966),(1776,10330613566177009631240),(1777,1144041311227461801),(1778,3837346153530013548552),(1779,108205613165573941303795816),(1780,1116993323036344440),(1781,75264155684703895750516870),(1782,76775349875234925918404774),(1783,9150287705672744869909),(1784,1589831148581290032),(1785,9371648634557662142485),(1786,6752210975541687255068),(1787,75263934130086690006532220),(1788,8264843990133075779605),(1789,122406949266701350246432772),(1790,5172628522505696250155073262354552),(1791,4685941425713019600934),(1792,75264155630643656852185239),(1793,56825896815999337094086789),(1794,235304012013662),(1795,76775977064509790529831062),(1796,233104988758078),(1797,761166618121920597),(1798,77077581330114942369841302),(1799,9408961000904961892502),(1800,7342628397935618048132),(1801,1035927981732978822),(1802,70126183859670450447646854),(1803,170435509936150),(1804,1135007721545826428),(1805,1040432130579267720),(1806,69825901371479),(1807,292766962805800977),(1808,824256600089084054),(1809,824256599484997779),(1810,1441205211435089937),(1811,837766848812695697),(1812,436900845264027665),(1813,9335169459981694722112),(1814,71939609680763667063554182),(1815,9371635123210366779518),(1816,4058752123909970599953),(1817,106389051217822766613438485),(1818,1139547606197469224),(1819,391843406902640647),(1820,628945781798023266483953729686),(1821,42208039777967550740231174173559619734),(1822,1477234008789426193),(1823,8486511179187494772788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304c19783a11535 0x29860968a610496 0x20c2720c67d0439 0x1dac16c8e438f22) (w 0x88c6334e458f96 0x129471d8155024a 0x18e44b4867d0cf6 0x257c60c8ac50b52)) (q (w 0x1a6c6098d8c824b 0x2c0457987af1536 0x39123d7c83305e6 0x4940de855103ba) (w 0x121460c85d50f5e 0x146c33e885d12d2 0x49631c896b12be 0x39040928e1d1161))) (q (q (w 0x257c705867d0fd6 0x298a092c63912d6 0x72c66247af8396 0x27ae4f584aa94c7) (w 0x33161f3822714d9 0xcba691c3cd1a45 0x30fc4584d8d857a 0x28843dd8a0b0caa)) (q (w 0x29e232ac51b0956 0x2bd4720cdb1140e 0x44408d888f1256 0x16c23d8b689c8b) (w 0x24bc2a88b4b1672 0x1d5c36680f102a2 0x146c25589310eca 0x257c33e865488f7)))) (q (q (q (w 0x494722863912d6 0x19f431088771066 0x195670e8908824b 0x496092867d1165) (w 0x1412722c6211109 0x22c410c8561109a 0x164c2d2859710ba 0x19f4092821d1066)) (q (w 0x8765678284824b 0x220a092c12512bd 0x29c14245058c42 0x47c116875492bf) (w 0x391e31088888eab 0x207a724c24b11a9 0xb1c57c4e4b89ea 0x59c1e488a100b2))) (q (q (w 0x1964088837d1256 0x29ac49889530956 0x18646bb87710eca 0x269c5fe8a9295f3) (w 0x13d440f8105158e 0x77c1b7861915f2 0x240c26786211112 0x21bc33f89751c56)) (q (w 0x129430c8e0b0ffa 0x15a2549c1250c72 0x128a57cc5651b02 0x1442c64d818036) (w 0x312410c884c9c9b 0x164c2d2886f0ac2 0x2434310888906de 0x2a4e30c8a93024a))))) (q (q (q (q (w 0x27064e0899304d9 0x99a727c5e70b15 0x8645ad899304fe 0x1f9a728c561196e) (w 0x18644894e538c42 0x391a549ca93024a 0x38744814e55824a 0x49431c867f12ea)) (q (w 0x2ac2549c6191526 0x37b42c64e57856e 0x39661c683289bdb 0x87619882470439) (w 0x396e1c98de91255 0x3952663ccc70639 0x8646e74e558c32 0x21bc70585931b9f))) (q (q (w 0x1d9471987fa9cbb 0x27ac3a989310d2a 0x38ce036811b0956 0x228417986af1cb5) (w 0x12141b785a51c66 0x19fc71589031cba 0xdbc54981251226 0x393a549c6191caa)) (q (w 0x22da13fc28504fe 0x4960928a930c32 0xa1210ecdb10439 0x6fc40b4a9399a2) (w 0xe7e1cf8d9a99a3 0x1e624f2c3ed13c9 0x11f42a84d9b9b62 0x38ae096816688fb)))) (q (q (q (w 0x38ce03381c916e9 0x193c2e68db11525 0x175c60c87f69527 0x27ec5f84e4f8baa) (w 0x38ec60c49fb9a66 0x1b0272dc3091cab 0x306444d4e5d8866 0x2ec272fc5d50bae)) (q (w 0x7346844e6187ce 0x9742cc82389a13 0x1b9448c828f04aa 0xee41dd820d070e) (w 0x1c7c37781190292 0x2e4407280f108f6 0xb5c31c81cd08aa 0x395211cc51b024a))) (q (q (w 0x1b45d5425583ba 0x7340874b91839a 0x398e2428b90821f 0x2be2710c2471c41) (w 0x399e0018e6587ca 0x207603681bf1039 0x162c2c4824b151d 0x26744844e698be2)) (q (w 0x24424cec5b7164e 0xf9c1f6822714da 0xb5c0e6810f077e 0x181c1ed86c09cd7) (w 0x39b634a8791081a 0x36c414282f90739 0x39c65ed83b29cdf 0x11e422e85dd156d)))))) (q (q (q (q (q (w 0x101c6458a6c956f 0x1e442548c8f07ce 0x1edc3dc8a6b13d2 0xb5c2d28cf10f7a) (w 0x33c61668d9c880f 0x20224aec62112b9 0x261443a86ed14c2 0x1f1c3ca838503ba)) (q (w 0x175471888310dc6 0x12945c887e71832 0x49432882d71056 0x151471f84850a36) (w 0x294c45f4a618b4a 0x39ce00c8d691c63 0x285c25583ef14dd 0xe1453589311ad2))) (q (q (w 0x20c437187970f16 0x298411c8c190baa 0x49416b8879110a 0x16942a28e3f0a36) (w 0x29be33d888094c3 0x188442c895d14c2 0x38fe2f38ab094c3 0x391a6b3c5d91acd)) (q (w 0x26241dd4e7594c2 0x320664085f09313 0x43c5c884a713dd 0x39de24282d7039a) (w 0xa7404883e50ad5 0x138c24e4095812a 0x27641a580db81b6 0x190c04a429d85f2)))) (q (q (q (w 0x15843068e21050a 0x138e03888d48697 0x2ac05382c31c59 0x337629a8cdc8157) (w 0xc22580c2f31601 0xef46124309825a 0x30962ce8d3a877b 0x3e2090c3c30241)) (q (w 0x2a1c46d40f98786 0x15de6c9857691b7 0x1a6a56fc5a515bd 0x2c0544d939b26) (w 0x2a62f28e388017 0xfca2e2c5b50b89 0x16ac72843f3823e 0x359e2db8d669c5b))) (q (q (w 0x28c2055c2bb0155 0x11e46134a318c1a 0x35760eb8d5c984f 0x2a321f7c3ef1af5) (w 0xf343974a8d8c1a 0x140659385008e5f 0x2a6bdc377134d 0x3f4150400b8846)) (q (w 0x35760388d5c8543 0x2a321e7c3cf07dd 0xda454943ef874e 0x1cbe593872e951b) (w 0x19bc3a389771825 0x2a4e1798a351af6 0x13d424285d517e9 0x169416b81c71832))))) (q (q (q (q (w 0x19bc33d8823120e 0x19bc4394a939526 0x29840928a93164f 0x38e60368cd49527) (w 0x29b411382d70b09 0x24c434e8c2f07ce 0x30be71c86c30d92 0x7541118e2f1c75)) (q (w 0x241c60c8d7b158e 0x154a717c5a913ae 0x38bc41181c709ea 0x17546478795130a) (w 0x241c2428c190b4a 0x16a4617880113ae 0x4941d584a5114a 0x29845498b270cde))) (q (q (w 0x2c9e1be8d569527 0x42c6d880cf0655 0x29a453e830d043e 0x44457a4c2f85e6) (w 0x38ee1a68a0713de 0x2004735867b120d 0x29a410f8e6e9ca3 0x2c044ea8af5140e)) (q (w 0x19bc42b88731ca2 0x27565308125062a 0x4140f3899f02bd 0x154c6488764933f) (w 0x208c648c1c709ea 0x16403587dd133e 0x8bc483848514ae 0x2524400859f07da)))) (q (q (q (w 0x21cc452867b024a 0x2a4c4ea866f1222 0x36c4495494994c2 0x210451a8c2d1baa) (w 0x30bc0df8e3a933f 0x210416b899f102e 0x175c55f499f828a 0x28d628d8e6293ab)) (q (w 0x28d44cf4a939132 0x267e33d81251526 0xe1408d893b1c71 0x34aa4cfc125133e) (w 0x366c6c9832d195e 0x28d642082f3025a 0x71c27a85d512dd 0x5541954a939832))) (q (q (w 0x304c2c6837d141e 0x17545798a9b0dc6 0xbcc328851b1832 0x28d456285610b52) (w 0x2b1426885a505ae 0x1fda507c125094a 0x1dc251ac7f51c3a 0x30ec1ce81c71632)) (q (w 0x2c663288e1d1032 0x21041ce8c071c81 0x28d469682d71632 0x4944cf82f3141e) (w 0x2b1c1118e5a941f 0x226c1d584a503aa 0x194444c851b13da 0x397c4b74a35824a))))))) (q (q (q (q (q (q (w 0x28d440581c709ea 0x1fa444c896f8a36 0x19ec4cf8125141e 0xb5c7278a26941f) (w 0x1fd428d84850b4a 0x1946874a35870a 0x1b8a617c4811633 0x57a657c51b187e)) (q (w 0x7543b7812b089a 0x88c2d282d7195e 0x4940828ac71af6 0x230a695c5610b52) (w 0x17543de858b14d6 0x15a42038207131a 0x15842d483d91a46 0x47c16b85a5156e))) (q (q (w 0x101e1c2895b023a 0x25f41d981830945 0x2bdc3de87b50e42 0x13bc58c48c38cb6) (w 0xf9c3a48de509fa 0x101c46185d50b12 0xe144ad811f023a 0x169455b85610b52)) (q (w 0xe4691440785ae 0x1c2c53589311afe 0x348a01cc7970f16 0x24dc4988d7f1b46) (w 0x360c204825d0dd2 0x15a42e082070072 0xb5c2d283d90aca 0x17fc72e86048073)))) (q (q (q (w 0x60c251874d0f22 0x10261d983b906b2 0x10262048bb70e2d 0x1c2c1dc8a4d063d) (w 0x16455144ef8e42 0x1ce456f84110fa6 0x11b415882b909de 0x154547824d08c6)) (q (w 0x16242c583e7044e 0x147c01c84090baa 0x32bc47f8817080e 0x34ac2d282d7156e) (w 0x129431c85a90ac2 0x19441c283150786 0x4944cf8a0f146a 0x88c038875e880f))) (q (q (w 0x4145638d7b02be 0x30ec0e389b489df 0x1f540ee84ef1032 0x146c4a68e290222) (w 0xb5c328838513ca 0x140425144ef824a 0x348c4be878b0812 0x147c08e8775138e)) (q (w 0x293c2eb83710af2 0x23f411783ed07e6 0x169455b899d09de 0x18e451a840705ae) (w 0x283c1c2899f0786 0x2b121b8c67b024a 0x1026252840789a2 0x146c2048a931b65))))) (q (q (q (q (w 0xc0433d812510ce 0x387471a440986e2 0x10261b8840910d2 0x95671482550f89) (w 0x253468481110fca 0xeac25288670a36 0xe1418a83710ca2 0x102633d81250812)) (q (w 0xdc42048e1d10d1 0xe1408d83988813 0xdc42048e348733 0x22021b8ca611292) (w 0x2d6c14244098c42 0x13f654686090c5e 0x19ec2528145143d 0x1d267008ddc8acb))) (q (q (w 0x1d360e4806902a5 0x15923bac67b09a1 0x1d2428245658b5e 0x16bc31484d10b2e) (w 0x19ec3228651094a 0x23fc3a486548a0b 0x382c3fc889d0cf6 0x159432884a50a0a)) (q (w 0x19162cb87f68a0b 0x395232ac4d11912 0x1bb408887d59b4e 0x27a44c284ab1b76) (w 0x175432d87b70f76 0x1884461c8831832 0x19441d584a50a36 0x165c2048385062a)))) (q (q (q (w 0x14142b284a50caa 0x10261b8895d024a 0xdc42048e451c15 0x5743ba44098cf6) (w 0xc8410c8c670c52 0xdc42d7840902bb 0x10267238371894a 0x1ff2282c60d0661)) (q (w 0x2484481851b1cc6 0x1cd22b2c12506e2 0x1bb449787650222 0x34b440f84f5038e) (w 0xdc4490851b0812 0x392c5224655824a 0x23146d48dc906ee 0x1ff40e689210432))) (q (q (w 0x102409283710caa 0x240c32a856510de 0x21ba2b2c3711142 0x3fc724465596e6) (w 0x281c6c9832d0d5e 0x2494088890d15ea 0x1cd6179884f0956 0x26b23bac2910bfd)) (q (w 0x44438f8949844e 0xb5c4a586cb077e 0x23124a5c86f0caa 0x15844a582191b7e) (w 0x248417989ed121a 0x323c2408cf4918b 0xe041c38653051e 0x1e4438f83b90776)))))) (q (q (q (q (q (w 0x169436486cb16ea 0x21bc32a82d700da 0x243232ac8d31226 0x36a42cb8a071596) (w 0x244c46286551c16 0xbcc4908125109e 0xdc43fe84091142 0xcc40d7855e8cab)) (q (w 0x23541f2824b087a 0x65410f81090ad6 0xd2c14289550332 0x3884546862f0c86) (w 0x27ac48681110ac2 0x2484179884f13da 0x143c0de84a509a6 0x36a4437806d0aca))) (q (q (w 0x19540df881f06ee 0x1ff420488a1024a 0x28c0db41af86e2 0x18b40ba8a7f151a) (w 0x157c246848f0f86 0x1f6428781af0a26 0x6f40df81c9103e 0x12943fe84d30caa)) (q (w 0x22842048125109e 0xf520d7c56506e2 0xcb430a80ff0496 0x15843f78a311b26) (w 0x288448687bb1602 0xbcc427873513da 0x102445081af1242 0x36c4614434b86e2)))) (q (q (q (w 0x1abc07f88d5043e 0x2c0c503830b061a 0xd2c289812d03c2 0x22841798565035e) (w 0x6be1b88409109e 0x4943fe88871241 0x1a221a5c371035e 0xdc4092843d8756)) (q (w 0xc845008b8c8acb 0xcdc64c4321994e 0x101437c820d04ba 0x101624f83df1a46) (w 0x5c40458d6d11a9 0x207c08281930332 0x2b7c27381830fb2 0xd341f384050946))) (q (q (w 0x27cc1dc83b30952 0x1c84535897d13d2 0x1ed43db82270452 0x784088811d0f7a) (w 0x256c3aa898d13fa 0x102446989130696 0x2adc0d78565070a 0x24842d2812505ae)) (q (w 0x60c280434b86e2 0x101625183b90766 0x24dc4be87910e2e 0x104224fc7030e0e) (w 0x14062d2840d185e 0x1c844be87950809 0x140439c873114a2 0x47408f84a71a46))))) (q (q (q (q (w 0x5b2202c2d70b4a 0x334368817f066e 0x348c1dc83b30de6 0x24dc24f871707b6) (w 0x101418d8e370e12 0xb5c55b834b0a3e 0x234c48986390b4a 0x4942b28545070a)) (q (w 0x3361b88921035e 0x165c48685610641 0x382c0b6c2190b26 0x102448980cd10de) (w 0x24d449240cd86e2 0x2c145038a2c835f 0x95a190c2f315ea 0x243411783378b32))) (q (q (w 0xa3c40f88db19c6 0x2d2c4d1828706b2 0xdfc1c1869d0ee2 0xbc44f786c90d9a) (w 0x234c48981cd1872 0x532178c2d7109e 0x213c190434b837e 0x33420483710643)) (q (w 0x1e242f144058222 0xa441bf838307d2 0x249425488311b06 0x24c43c883bb0772) (w 0x1dc43b2876b0e42 0x121416b85a50aa2 0x2d46e5899487d3 0x23544aa8171011e)))) (q (q (q (w 0x4140b0807100ee 0x73c40f87d906ee 0xeea05ac1bd038e 0x1c843ca876b030a) (w 0x140439c8a510d2a 0x129c28c85151a46 0x121426780b507d2 0x234c48984a50a8a)) (q (w 0xb5c2d2862b0ca2 0x47c08e8111024a 0x240a0c2c11b0ffa 0x22840c2849f8ce2) (w 0x3342048371080a 0xf3c36082ac880b 0xf6c147869d0f22 0x14545c98b750d92))) (q (q (w 0x53408783bf0a32 0x7345c88e7700da 0xa3e24282d70b4a 0x1ff41908b010fdd) (w 0x234c4898639051e 0x10140668409024a 0x33424f83711142 0xbc2147c37110de)) (q (w 0x2e4428985190a2a 0xddc4cc42ad890a 0x1d9440f8d830a96 0x1d4c49881c70f22) (w 0x169448984ab07d2 0x1bf2178c485024a 0x1cbc148837f0706 0x1e441dd83b90946)))))))) (q (q (q (q (q (q (q (w 0x1d9c3b5872112fa 0xc862a98a8b0ee2 0x338c3c58d491219 0xa942e088db0c0e) (w 0xddc08281d50c9e 0x392c152c62b109e 0x19b21e7c48509ce 0x2940d480bf08ce)) (q (w 0x1dc0458b8f031e 0x307c1bb8105054a 0x73c05a881f0fb2 0xf3c19081bd038e) (w 0xbc428985190a2a 0x121426782ad0ffa 0x102448984a50a8a 0x1694066862b0ca2))) (q (q (w 0x21bc202812505ae 0x33424f828f06e2 0xd9c5d740b586e2 0x1584350884d04fe) (w 0x164c2cb890d0432 0x213c48980b51c16 0x2d6066840906e2 0x201a066c1750369)) (q (w 0x3b4407881b08f6 0x37c4dd86391b8a 0x146c27a892e851f 0x26ec14788010fbe) (w 0x7343ef428f81be 0x37e414782ad838e 0x8e442d428f8222 0xc8644888a5113a)))) (q (q (q (w 0xdc618e8aa504ad 0x24c427487651199 0x284a1e7c4ab125e 0xf3c3ab8dd70d9a) (w 0xdea1e7c11b0956 0x364a1bdc0670392 0x49406f89bb051e 0x12843b88892851f)) (q (w 0x12140a88b930d9a 0x253443985a500da 0x4940e683210236 0xb5c2d28cae8643) (w 0x1fa44f283850fee 0x49419087e51002 0x201439c4321851e 0xe455784810ff6))) (q (q (w 0x147c47e85a90ac2 0x256c2d28d6f184e 0x226403683850236 0x1fd447f8867120e) (w 0x298414788910642 0xdc201cc0b5024a 0x364a147cac7040e 0x2d453080df025a)) (q (w 0x8bc52b43218072 0x3e4488806507da 0x514252817d1c5e 0x229408f83010756) (w 0x1dac2e38e6c86e3 0x347c28c8515094e 0x1a4c1f485531516 0x208c07a81c709ea))))) (q (q (q (q (w 0x18e4064811f06e2 0x229448d81450786 0x21cc16b85a5090a 0x38bc4884371824a) (w 0xeac252828f045e 0x178a147c8a5024a 0xec41883830f0a 0x24c43c883b919b6)) (q (w 0x1d943b5872114d6 0xfa42a985190ee2 0x3d407381c709ea 0xb5c1b8828f1046) (w 0x246c45284850b4a 0x4940a283c310e6 0x25bc092403b8602 0x316c37687d4851f))) (q (q (w 0x1ef43dd8721130a 0x13bc60c85d50cb6 0xa3c1c2895b0222 0x49428d83ab094a) (w 0x44412a8868851f 0x216c4a689ed070a 0x129401d851b051e 0xee201dc1250756)) (q (w 0x8bc4cb41818302 0x2b1c695820711fa 0x49416b85a5070a 0x77454184ac84ab) (w 0xf9c54d82c30582 0x1ac536858b0fa6 0x81c12b825d044e 0x12942b085a918ce)))) (q (q (q (w 0x8bc48e428f8b4a 0x282414788fd07da 0x1c5c38d8931138e 0xb5c12a88170302) (w 0x241c44c83850b4a 0x2984190803b10ce 0x2d406f8039024a 0x2d411c87fc8073)) (q (w 0xee43788d31226 0x2914497803f0241 0x3d407381c709ea 0x2d418a8d2d103e) (w 0xfe0a281250a36 0x1c841a88b7f0301 0x13d41068771147e 0x146c07a86ed038e))) (q (q (w 0x10545298d6881eb 0x6416b84850b4a 0x47c07a80f9003e 0x22841c2895b0192) (w 0x51473a8301007e 0x248428d81250076 0x244c469886f1206 0x19bc01cc0b50072)) (q (w 0xfe718825c8077 0xcc42c884bb1a41 0xa7414282470bce 0x295a07ac9bf0ac2) (w 0x1f34113806d07da 0xbcc07a890d1bd2 0xddc427862b094a 0x2e3c1f740f5824a)))))) (q (q (q (q (q (w 0x19b420b85eb085a 0xdc14283a71bae 0x146428a88d505ea 0xf3c4d3830d0a26) (w 0x87c11180f51142 0x37bc0e683770626 0x18ac05a80df0ffa 0x244c01c8e75024a)) (q (w 0xec437884f11a6 0x122c4c38e2481eb 0xe9c54a40f9839e 0x66c6fe41218a82) (w 0x8e642782f31602 0x6a412ac07702c1 0x63c33683e505de 0x2542f2856b054e))) (q (q (w 0x2e3c288864b043e 0x144c67182a511b6 0x1694242818505e2 0x18ac25281d5099e) (w 0x8e445082d7109e 0x21bc05a80df01ea 0xddc09283ab0076 0x158401c86511cea)) (q (w 0xfb40c28178851f 0x2284147890d045e 0x2d406f80f50472 0xec01c8e7510de) (w 0x19b41be8180830b 0x144c3b885d50e42 0x12141f4855317ea 0x18ac32880b50b4a)))) (q (q (q (w 0x4940e382d71226 0x22840c2881f09ea 0xec43780f50472 0xe405a80df1cea) (w 0x16a42f28bd28077 0x19bc48140f58ac2 0x140201cc0390076 0xfb46da403b9a46)) (q (w 0x2bb20c2c5a5045e 0x19ec01c4239845e 0xa761c289fa851f 0x27b2068cdb701a1) (w 0x243458182a58a26 0x66c1868d9b140e 0xbbe42782f3025a 0x196428f84a70075))) (q (q (w 0x254c4f98da30636 0x1c5c38d89371262 0xbbc45083850302 0x6e4152890c8077) (w 0xbcc6f48db11c42 0x320c4504181909e 0x29c37489370302 0x169446a828504ba)) (q (w 0x64c0b8817300da 0x81c10f822303b6 0x37bc28783770626 0x213c05a80df0ffa) (w 0x22dc16b86711242 0xa3c01c886f0cfe 0x2d4437441819cea 0x16944ad8ce71ad2))))) (q (q (q (q (w 0x2562e68094854b 0xc6c6c187910e0d 0x1f642b584890b82 0x88c045802f19ce) (w 0x5f418088d3002e 0x277c6b442ef8b4a 0x339c2538d230032 0x1a543b640c98192)) (q (w 0x12b406287530fb2 0x156c2c883e70092 0x25a178c5a503d6 0x5842af80bb0886) (w 0xb0415980c905e2 0xdc053824918ee 0xa141778c1f11aa 0x6644278561012a))) (q (q (w 0x7ac0c9817302e2 0x2adc28780df06ee 0xa9428f85130b4a 0x60469688a1070a) (w 0xb5c73a830102fa 0x234c437867f116e 0x19c449080b51226 0x8e204ac28f0072)) (q (w 0x25448683f30192 0x169455b82a50a3e 0x5f469688a1070a 0x24844698913016a) (w 0x19fc45b82d70ce2 0xc04147803910de 0x243204ac1811cea 0x2adc01d4097928a)))) (q (q (q (w 0x244c06f81e10b4a 0xb5c338892111a6 0xe4437867f116e 0x207c07381811cea) (w 0xe605a828f012a 0x211a01dc171031d 0x19bc446851b08aa 0x25605a80f3110a)) (q (w 0xca413682f91c4d 0x368404a8e528177 0x220a04ac67b016a 0x2d633785970e92) (w 0x21d41c285971185 0x19bc446851b016a 0x188444088850046 0xeac01c8095094a))) (q (q (w 0x57204ac67b024a 0x16bc01c8095094a 0x3b440c40958072 0x25472340b58fee) (w 0xb4c16686fc8193 0x4962f48a8e81cf 0xe4705816d0191 0xe630c80951226)) (q (w 0x1754198837d0cb5 0x4442c6858f0c22 0x254c50b84ab07ce 0x9fa04ac51b1262) (w 0x26fc194861105f2 0xb046f140c98486 0x43c66283be82bb 0x2e620b6c2d7039a))))))) (q (q (q (q (q (q (w 0x19ec470418187ce 0x5b601c816d03d7 0x23a211cc48d0abd 0x218c0b6827f8072) (w 0x5b601c87f10072 0x1542147c67d1155 0x24a40a642a59be2 0x5b401c828e85df)) (q (w 0x1b42428baa82db 0x5b60b6827e85e3 0x54a190c06d14b5 0x1b42d3837196be) (w 0x1c0068740879f 0x1b40a743e98022 0x186c43e43ef8222 0xcb2202c03907e7))) (q (q (w 0x1892204c2030402 0x91c14244558b4e 0xed467883b888f7 0x186c0b6449f9232) (w 0x366a0b6c03910fa 0x33dc05f44a98812 0x6e20d3c175034e 0x16b450f44bb814a)) (q (w 0x13be01c84a511d2 0x14061218e0f1c0d 0x16b46f580531305 0x163e15982848acb) (w 0x23a20b6c4ef02d9 0x1b22277c0390cf6 0x1a424485c79a6a 0x13bc0b645e38e9a)))) (q (q (q (w 0x13be169891882db 0x204a0b6c40502d9 0xf4c4c145e58a1e 0x84c64d45eb87ae) (w 0x5760ae8d008cab 0x69e04581db034d 0x1b461a883590df5 0x13be1da84ef0775)) (q (w 0x367226dc51f09b5 0x9c624f84ef04e2 0x19c4476449f841a 0xc1c14483ba89df) (w 0x101413f428986a6 0xc1e4988cb484ff 0x1fc2202c03910f9 0x182460446ed8072))) (q (q (w 0x1be62d085fc8de7 0x3bc0a5805b093d 0x186c474405b81c6 0x9c46fd81508297) (w 0x3bc38b86c300b6 0x734417405b81c6 0x4640a3849e8e07 0x163208cc0e301de)) (q (w 0xe40a54125824a 0x22c0b88740893f 0x1392397c1930332 0x121456d4735844e) (w 0xb1c5934749988a 0x1643e7826d0176 0x1b0c3b281511b76 0x44428d81cd0e2e))))) (q (q (q (q (w 0x90c28088e1012a 0x2254455883b0cf6 0x9fc33e85ad0072 0x2ee181825c812b) (w 0xf343b887210231 0x146c2428b830aa2 0xc1c2d281470292 0x7aa02dc1cd00b6)) (q (w 0x239445e805b0072 0xe4147803910c6 0x16e04a816d04fe 0x25601c81eb04fd) (w 0x9fc04a894d051d 0x16e01c805b0236 0x1fea08cc1c918f1 0xe045bf41478b4a))) (q (q (w 0x10120a4c3bb076a 0x29ac05d405b80b6 0x2ea40a840bb8e42 0x7ae33788ec82db) (w 0x16e24f805b0072 0x9fe6228bd91125 0x12aa181c05b0809 0x75c6d743cd8a3e)) (q (w 0x154435e8b64893f 0x7c73946bd99f2 0xc0c376401f8b4a 0x1bb627c89a28607) (w 0x1d5624282d71311 0x1d5e16b82db0f89 0x2fa3b6c1271b81 0x155c0dc4785813e)))) (q (q (q (w 0x1f5609689788f13 0x54a402c0690fb1 0x279c20945c78b8e 0x211e70b858c901f) (w 0x7fc101836f0615 0x221e16388d09103 0x230e2d2859710d1 0x53a462c5971161)) (q (w 0x10641f248cd81be 0x7043fb48d195f2 0x13e42a948d39032 0xb241dc447f88fe) (w 0x92c19442c9870e 0x24965d3882a923b 0x24be16b85a31385 0x362a49ac4811345))) (q (q (w 0x252e1dd83b505a6 0x57a4aaccfd0a05 0x184532495d80e2 0x261e0308a7a92df) (w 0x12b24c4c95316dd 0xb3c1dd489f913e 0x15842d842cf86b2 0x1704103856b0ada)) (q (w 0x2b9c303825d07b2 0x15322d8c2d900d6 0x20d24c6c51509da 0x20d64a586d10706) (w 0x1b444a549958dea 0x103400d83e0932f 0x242c34849998826 0x211a485c06f0d56)))))) (q (q (q (q (q (w 0x242a253c3e7094e 0x355420684130036 0x252a00dc3c307da 0x2652423c6f51b3a) (w 0xfb4626490b88fe 0x267e2428b4c933b 0x20aa4d3c5d71ad5 0x254c62f48819102)) (q (w 0x26d6312879b135b 0x8324f2c3851951 0xa6a4f3cb4514b2 0x73c3e0429b8c9a) (w 0xe1442d47c1838e 0x25242c249e990e6 0x1b24365869d0e3e 0x11ac2f7494985ae))) (q (q (w 0x27ee30e88e493d7 0x22124fec61911c9 0x18844724a0f8c36 0x22145dd88f2942f) (w 0x287e48d889d142e 0x283a510c61f1109 0x15d2516c1351256 0x283a2bac5b70b36)) (q (w 0x89c507c32d05e6 0x21aa2bac1350aea 0x2424507824308aa 0x1edc3cf87770aea) (w 0x16dc516837d0cae 0x267a2bac89d026a 0x144c32d4a0f8b26 0x28b619789c906fa)))) (q (q (q (w 0x144c48485810985 0x28c62db865b128a 0x130429e80b71ac9 0xdf41958613097e) (w 0x1e2c4a98a2d1462 0x19ec47f8629141e 0x283e26581350b6e 0x31c423485810805)) (q (w 0x184c31484bf0982 0x11a626581350656 0x164c55f8ac51211 0x89c26586290b6e) (w 0x2422518c46906fa 0x18a42c985811bb6 0x28c428984c307ce 0x89c26581350b6e))) (q (q (w 0x2882234c46906fa 0x245c234832d05e6 0x244a234c135141e 0x11a644e84690aea) (w 0x245a2bac5a90b11 0x19ec48949fb93f6 0x1caa4fdc9fb13fa 0xcaa4fec13b0286)) (q (w 0x283e32b837d0282 0x163410b8cbf15c1 0x16b412189fd096e 0x85e1798a811912) (w 0x1e2c4e381411bcd 0x85c4848597133e 0x16dc507421785e6 0x22cc06f8de093fb))))) (q (q (q (q (w 0x1b340a08b331b26 0x21ac03689fd0f7a 0x85e17988f3042e 0x18943cd895313f9) (w 0x23cc10b89130b42 0x85e3fc88ff05e6 0x13f23fcca171109 0x1fe227ec9bd0b5e)) (q (w 0x287c23489fb042e 0x8e210bc89d11e6 0x169441842398a62 0x1fe609a833088d3) (w 0x162c2c480550499 0x180e5ed8602849b 0x1f3a44ec0550661 0xe43a0406980d2))) (q (q (w 0x27ee30c88d491e7 0x15842c8820108f5 0x2e0401c88c888f7 0x222630c888893fb) (w 0x1e1a507c48f1191 0x18641f94a178c36 0x287e310878687e7 0x1b340788d8102a5)) (q (w 0x28863b3897d0ee2 0xcc2518c5971a79 0x1a2251ac2f31bd2 0x15d251fc64f0c56) (w 0x9f417545758ac2 0x13ac20b42eb84f2 0xaae155831889d7 0x12f2522c6130979)))) (q (q (q (w 0x1d02526c3d307aa 0x185c3a24a4f89e6 0x225c01c889494a7 0x296e30c88aa94b3) (w 0x17222d8c4890b61 0x2aca2e4c6fd0f06 0x78465c832d1576 0x13341798b0112ae)) (q (w 0x32ac0d28aba94c3 0x4d4196892b1566 0x327c09a869b05e6 0x6960a2883b11be) (w 0x23b434dce1d11c5 0x2c740d28a6111c2 0x364c1258ab2834b 0x694179812d065a))) (q (q (w 0x146c6a283b4834b 0x22ac4768355038e 0x327c4708b2f1636 0x69443e8145099a) (w 0x204c562832b06fa 0x2986196824b186a 0x15a2532c1c7051d 0xc43088a7b8b52)) (q (w 0x6940be810d0066 0x38f2086ca6105f6 0xb047344a8393e6 0x304c67f84cb08d6) (w 0x92c19785a9158a 0x19440868813186a 0x2132086ca610c22 0x383412587410062))))))))) (q (q (q (q (q (q (q (q (w 0x23b453082fb0c22 0xc65628627021a 0xc601881551589 0x4c40ac86550e81) (w 0x16b4280876d0192 0x43656288ed1076 0x57c17d80770e81 0x1f3c096839d1aba)) (q (w 0x6f40e381cf1026 0x323c3cb87210776 0x30644ed85d50cc6 0xd5c16b856101ea) (w 0xc40d2887d13c2 0x43443185a5090a 0x1334470866f11d6 0x4362d488ed158a))) (q (q (w 0x33fa01dc03b0e81 0x9d412387990582 0x5660d28a4682ab 0x21f41aa8a650ea9) (w 0x1dc01d4655834a 0x1f3c254808d00e2 0xee0de81cf02be 0xda401d8c3f0549)) (q (w 0x12142d286551026 0x564475828f05ae 0x20ec28d8ddd10c6 0x55408686510062) (w 0x237a018c5a9025a 0xc62d480311482 0xc60188ac911c1 0x237a01dc48713f1)))) (q (q (q (w 0xd5c1d9410d9aea 0x82424185c882b3 0x1e2c12b8c8f0bfe 0xcbc11388f50dd2) (w 0x1b8c1be8381070e 0x95e16b859911ca 0x95c289851b0219 0x238447688ab15b2)) (q (w 0x23ac33d866f0cfa 0x238c0d2887d1076 0x43641f88630062 0x95e31c83ab0d0d) (w 0x2b0c19780470e81 0x77c1c9896705f6 0x2aec3a04655965e 0x94195832f05f6))) (q (q (w 0x32e44b181e106fa 0x238c32882570856 0x20fc43182d70062 0x43432a88ab06ae) (w 0x1f3a086c1a510fa 0x164035816703ba 0x253c46f83ed14ae 0x19d4309822711c2)) (q (w 0x4344768b1b12f2 0x20fc43186551156 0x2e2086c03111c6 0x387447682578cde) (w 0x238c64f81a510fa 0x133447081450062 0x10aa018c12d021a 0x16b464d410d85ae))))) (q (q (q (q (w 0x19560148a04834b 0x9ac66c807b0bd5 0x2382331c76d0486 0x8142c646e38072) (w 0x9dc6a747558402 0xa0614081ff0406 0x99c70a807d05d9 0x8040ff800d04ee)) (q (w 0x187c429476d84f6 0x1db62d7876c8f33 0x19bc14087990f0d 0x281600680070022) (w 0x9dc31c85a90a15 0x1d6a285c20503fe 0x3400380111582 0x187c140882a948f))) (q (q (w 0x390c3834a618c72 0x1d7c69982d70bae 0x442d78ac50e76 0x164c1c2800d000e) (w 0x132c33d86291082 0x29844298a4710ae 0x1c0088743140a 0xc242044707801a)) (q (w 0x3400380110eb6 0xa0401c8ab28613 0x7fc0068203061e 0x1db2140c707107a) (w 0x213c18483150ade 0x1db420f873a8edb 0x343a18309070a 0x1e62184c011000e)))) (q (q (q (w 0x1e1c18487470cde 0x443f1884f0502 0x1cea140c00d000e 0x23cc429430985ae) (w 0x20f414088450a16 0x443f1884f0e0e 0x20ea140c00d000e 0x2f1c413441f8c3a)) (q (w 0x20c46478413058e 0x294410081ff090a 0x104e3d187910f4a 0x814100800d1995) (w 0x10c621a84308a17 0x157a21ac5fb1331 0x172c2b54707891e 0x1db62888c508e87))) (q (q (w 0x6e4236847110f5 0xa0430c83e88f33 0x8cc1f885788503 0x8bc1f681788467) (w 0xfa6310883a82f3 0x1f8e2a585130979 0x100a43dc5131785 0x2f74611446388c6)) (q (w 0x214a4ccc953128a 0x20ec4408a058c3a 0x214a1f4c28107d2 0xd5c492441f883e) (w 0x7fc4e64a47869a 0x10409149cd840a 0x2fbc5158b7c94c3 0x29961c28e089457)))))) (q (q (q (q (q (w 0x10e426c88471249 0xed45218551069a 0x1ef43dd8721130a 0x29943c885fd128a) (w 0x175c1c28849106e 0xeac14081cd090a 0x33a441848478b2e 0xb345158846924b)) (q (w 0x7341c285d7124a 0x211e2cb83ab0502 0x28ae2b389cd0ba5 0xb5c5398c8d0771) (w 0x7fc56b4a65839a 0x311c3454a93840a 0x144c2ea865310ae 0x20dc292465386fa))) (q (q (w 0x16ac2094aa39092 0x2a8c229845b0bde 0x9ec42b862b0cda 0x7343a484d90a26) (w 0x10e4647882706fa 0x18943d187910bfa 0xa0413f84850b42 0x4400388f30756)) (q (w 0x2e6c48c4413801a 0x1a2a479c849106e 0xb4c21c88f30826 0x151432988310bfa) (w 0x9fc0e68749090a 0xa0431287a30f22 0x1c46a85a10756 0x54a209c00d0022)))) (q (q (q (w 0x29240a685b98b72 0x20ac1888a6901be 0x1bd439f8d9d0da2 0x7fc00680070406) (w 0xeac1408849106e 0xf645494653869a 0x121422f89150bfa 0x194c278874088bf)) (q (w 0x1e446ab82cd08be 0x136439086cd14a2 0x9fc3d387a50f46 0x168441786250e92) (w 0x73400680070022 0x249222fc3ab0502 0x50420443098612 0x1c00888470eb6))) (q (q (w 0x19bc42b4653801a 0x213a41bc51b0deb 0x1d7c329845f0dea 0x117c42788370eb2) (w 0x194e0068011000e 0x16b41f38a650e75 0x1c008858b0b22 0xa041028201001a)) (q (w 0x16b418448378756 0x3400380110b26 0xc261d58281039a 0xc243aa866f1535) (w 0x9ec32988370baa 0x1bd213dc45f109e 0xc2641b85d50cb6 0xc243af8bf10de9))))) (q (q (q (q (w 0x9ec2a8876512a6 0x121400680070022 0x213c1d58281039a 0x291c1da427b88be) (w 0xa040e687710e42 0xc2613d88530756 0x214c1848a4f1485 0x34003801104f6)) (q (w 0x9ee1d58281039a 0x441c28b790eb5 0x80400680070406 0x16a4515430986fa) (w 0x9dc18488570cde 0x104c422820503fe 0x16a4285420584f6 0x9ec2098845040a))) (q (q (w 0x37c352875a840b 0x44415830f0eba 0x7fc00680070406 0x187c1f683ab0502) (w 0x214c1d58281039a 0x104c70e88570cde 0x80e102827b06fa 0x214c102c61d0e81)) (q (w 0x1d6418488570cde 0x3400880070406 0x2352101c27b0826 0x18843a042778c2e) (w 0xc264e68c6c84f7 0x27ea209c3890cad 0x20ec00680070022 0x80c33e883288bf)))) (q (q (q (w 0x80e41d8a0508be 0x117e0e682d716e9 0x107a285c0eb1039 0x27ec10188410cf6) (w 0x1c008800d1076 0x80e0a087cc801b 0x107e16d81c90775 0x1d7a329c4c70979)) (q (w 0x175c352c2270b22 0x1d6c32b831f0baa 0xf5c26281110282 0x1bd600683d507a6) (w 0x1d76264812f1389 0x109c30c867b0f85 0x343a0841b0842 0xf4c32982769067))) (q (q (w 0x20cc3a2800d07aa 0x27ec3a048338a5e 0x1304422c4cb106f 0x274400683d507a6) (w 0x20cc68681cd194a 0x3420d8421084e 0x21146524847894a 0x215e29f84c49093)) (q (w 0x1d22479c2050e89 0xf4c26289158a26 0x1cea4e2c00d07aa 0xee416b8a030b5e) (w 0xf5c52187710e42 0xf44527841b108e 0x20da4e6c745001a 0x81610287450cde))))))) (q (q (q (q (q (q (w 0x1d7a2f5c5ad0bd5 0x17ae00685eb11ea 0x13940a880e514c1 0x1b417885a514e6) (w 0x17ac39d82d716b2 0x1da43668a6b13e6 0x12142a887710eca 0x262c2898d0d0e82)) (q (w 0xf2c18a8141098a 0x106c21083d3084e 0x211c252800d07aa 0x1a92178c2050e8e) (w 0x2bdc2288bf10baa 0x254c00683d307ae 0x17ae1c283b90e2e 0x144c2628111152d))) (q (q (w 0xee438d86c70bd6 0x341ea83d305ae 0x8143a38385108e 0xc6a2f5c2f10eb6) (w 0x313c6d246a58e0a 0x1c6c3b4890b1b72 0x24f43c389cd0d4a 0x44428b851d0e82)) (q (w 0x144c32984c51a1a 0xf4c21383cb0e56 0x341ea841b0842 0x8143a38385108e) (w 0x17ac39d82f10eb6 0x1d7c2d685888e0b 0xf5c32d8bf10baa 0x1a9241bc00d07a6)))) (q (q (q (w 0x28ec686490b8222 0x261448584c1098e 0x1c1441b87b70f76 0x1d6c1c285eb0e76) (w 0x10841e9842705e2 0x211c00683d50836 0x2352178c2050e8e 0x34322f5c2f1188a)) (q (w 0x144c297865b0bee 0xee418d8111098a 0x1c843858953130a 0x17ac3d3879b0f4a) (w 0x10841e98427070a 0x211c00683d50836 0x1312102c2050e8e 0x271468645eb8282))) (q (q (w 0x109c0a084c50a5e 0xf5420d842107a6 0xbc446a8847001a 0x2124102c2050eb6) (w 0x3421384210836 0xf4c09784c085e3 0x106c1028ca507aa 0xbc400684270842)) (q (w 0xbc625289d0840b 0x341ea83d30981 0x832178c84505e2 0x16322fbc0e501e2) (w 0xf4c1eb85ab195a 0x196e328800d0842 0x1b74348822d0d75 0x3c42d881d30dae))))) (q (q (q (q (w 0x54407980ed01ca 0x196c39d806d029e 0x14bc26287410222 0xf541e983cb1a1a) (w 0x106c2138421040a 0x29ac3668623001a 0x1e443d28a510f4e 0xbc43b18c450f46)) (q (w 0x128426a87e283a7 0x8b60a787410a8a 0x1b3400683d507a6 0x22fc24289850f4e) (w 0x1d8c62287a514a2 0x7ea32dc8d505e2 0x161412c82d10042 0x196c18b81170226))) (q (q (w 0x1c2c1e5872b0712 0x1b445f87a714d6 0x1d8c62287a514a2 0x285a0fdc8d505e2) (w 0x1d6c46a81111256 0x121445f81fb045a 0xdf400683d507a6 0x29443d386cd00da)) (q (w 0x1d8c62287a5130a 0x36e20fdc8d505e2 0x3cc07687871b0a 0x1312116c0df0e82) (w 0x8b40a781110a5e 0x7ec68681d30eb6 0x1b462287a70d9a 0x16a42d588d50e76)))) (q (q (q (w 0x2d1c1ea83d30b26 0x106c2138421040a 0x74e1788763001a 0x16342c482bd0be1) (w 0xf4c1eb81d303f7 0x74e328800d0842 0x10e428e828d03f1 0x29742fe897309b2)) (q (w 0x1e8c4c28791179e 0x175c2ca86250f4a 0x2d1a116c48b0396 0x106c21082051666) (w 0x307232dc00d084e 0x1a0c3c9836f0c5e 0xf2c3958623045a 0xdf43288205168e))) (q (q (w 0x74c3af82f10ec6 0x106c21088331a1a 0x196c3ad800d084e 0x1aee3138a028d23) (w 0x2d1c33e83d107ae 0x106c2138421040a 0xb1c72146d7801a 0x68c50583c90f72)) (q (w 0x175c25e84c10a26 0x1b5c314859306c2 0x1a443e1867d0c6e 0xf541e983d70c2a) (w 0xdf43288205168e 0x20cc68681d30ebe 0x34213841b0842 0x16bc454873a8347)))))) (q (q (q (q (q (w 0x1ef43db870b0eee 0x18a428985931416 0x341ea83d3097a 0x1aec0e9875f0bae) (w 0x2d1c1e883d70cfa 0x109c20d8421040a 0x12f632d875b001a 0x8b41b78c1d0f25)) (q (w 0xbd425e88d50d06 0x1cac32d875b0346 0x19441028b470796 0x1d7c178876306fa) (w 0x10844198d0d03a6 0x68e00684270836 0x68e0d1827b0f0d 0x2d1c3a08b33143d))) (q (q (w 0x106c2138421040a 0x204432c41d3801a 0x131c28984c10222 0x341ea83d30ca6) (w 0x74e0e9875b0346 0x152c527867d0e89 0x1d7c2d481fa845b 0x8b43b2895317e2)) (q (w 0x8145a383d307ae 0x343424281a30ca2 0x109c20d842103a6 0x1b5c52641d3801a) (w 0x74e00681d30a26 0x162437a859318f9 0x144c2ea85d70ebe 0xf4c1eb86590cae)))) (q (q (q (w 0x340e988d50346 0x16540fd875e845b 0x10841e983d70b26 0x74c46a8651001a) (w 0x1e6c4a9822c84f7 0x9ec0e988d50c4a 0x81433b8b4683a7 0x3420d84270842)) (q (w 0x1d12116c1d30e8e 0x19cc529427b8c3a 0x109c2108205168e 0x3411688d50836) (w 0x63a0e9c1d30e8e 0x2bcc23d422d811a 0x1d044fe827a85e3 0x109c20d842103a6))) (q (q (w 0xa4c572427b801a 0x14c40f0800a8527 0xf5e2938c608797 0x109e0a885e102a5) (w 0x247a1a3c3470ad5 0x149e01c84bd8c3a 0x17864278db11469 0x83a329c52711d1)) (q (w 0x83436d86e51976 0x7408d81150d1a 0x9740a98151007a 0xb5c2d2806d09ca) (w 0x45630b87fe803b 0x83e07f81070eb1 0x196e09381310eb1 0x1a3603b80710eb1))))) (q (q (q (q (w 0x6fc32087191649 0x16bc6e7464186b6 0x1aee0e7873c8d23 0x191e30686470619) (w 0x5b236bc9e7132d 0x16a441c416d80da 0x1b760e082828db7 0xcda372c1d90331)) (q (w 0x14dc64b433785ae 0xb5c2d289248deb 0x56616b81588e0b 0x1c66235846f0985) (w 0x10362068b7b0a95 0x542395c06d1729 0x2ec201ec05d007a 0x169c6af473b9c9a))) (q (q (w 0xa860ea82a08e7b 0x6621f0c42f07c1 0x15ac1f2802f0066 0x29ea217c64f0c12) (w 0xdbc64346098ac2 0x1d6e2b08bd08e8f 0x243a3afc52f1a31 0xe142154787958a)) (q (w 0x204616b8bf48fc7 0x2512419c66f1115 0xe14615483792a6 0x1016202888a908b) (w 0x61c1a5851702dd 0xeb436686d511ea 0x290c5fa87710eca 0xe0440480f709ea)))) (q (q (q (w 0x1f9c0e684850b2e 0x1e445a482a682df 0x290c5fa876b058e 0x139c5464187890a) (w 0x5bc1b48091030e 0x132c10987e7039a 0x24645f481a30da6 0xa1c306861305f6)) (q (w 0x28cc4de832b0b2e 0x21d40a08d891096 0x2214415837d070a 0x15bc202887f1116) (w 0x5be419888d10fa 0x61e445882b09f9 0x1edc36685b90d49 0x8cc6eb86570f7a))) (q (q (w 0x2e8c2cb8875108a 0x32542788b9d0a3a 0x221443c84850bae 0x68c0a081868347) (w 0x5bc273840510fe 0x61e43e8833111a 0x2c8c1508d071499 0x1f9c265812f03aa)) (q (w 0x21fc41584e7030e 0x5bc64a8513080a 0x20cc44684850bae 0x154c41b8764830f) (w 0x61c40441a3890a 0x20cc44681a309ea 0x34120b7c16f10fa 0x1f9c3e384cb025e)))))))) (q (q (q (q (q (q (w 0x71c0e681cf1012 0x101443f816f030f 0x121c24a874c82df 0xa8633e88768427) (w 0x36620b7c88b02de 0x30f41a5c3d90816 0x1b344be879102a6 0x290c3b887670ed6)) (q (w 0x21dc0c380f709ea 0x222c0b788830cfa 0x2024242840510fe 0x322207bc87d028a) (w 0x3dc3f343698996 0x21fc0b7888306d2 0x2a6c67f40f7880a 0x2a021d6c4b702aa))) (q (q (w 0xeb44c186110282 0x29b444144958486 0x2df45b444fd82de 0x1ef461c85531696) (w 0x17403186cb130a 0xc7c49c87090e16 0xc7e1c288cf090a 0x16e62a88b4b1739)) (q (w 0x310c16982cd04e5 0x1c843858d57076a 0xfd4031840e8d4b 0x2df438688cb1a46) (w 0x1ce43b887bd0b72 0xc7c08b81130d4a 0x233c242888510f2 0x3640dd431f870a)))) (q (q (q (w 0x2a6c2c182c10586 0x21fc3de8c190de6 0x21d41c285ad080a 0x5bc441867d10ee) (w 0x103e419888d1116 0xb3467d806301f5 0x1b346ab8b2d007a 0x12c420787210e16)) (q (w 0x89c27e84b5096e 0x125443a8385063e 0x16b4129887910fa 0x21dc0c38833111a) (w 0xda43f3888b0cfa 0x101443f816f1106 0x220c64480f702fa 0x4e452640f782de))) (q (q (w 0x323a07dcbb9027e 0x220c2cf884b090a 0x212c24288108273 0x3dc42c88830b3e) (w 0x21dc0e38833111a 0x21f427a888b0cfa 0x30fc5fa416f9012 0x169424282d7030f)) (q (w 0x71c43e84f502de 0x222c404867d10ee 0x61a0b7c0f710b2 0x121407b88590b4a) (w 0xa6c3258c52830f 0x30342b085a901f6 0x10342a583d90a26 0x1e3c3ca89f3130a))))) (q (q (q (q (w 0x132c0978c3f191e 0x61c0de81cd0fce 0x101443f888b1056 0xb5c24285a502de) (w 0x109a0c3c0f710b2 0x54c27284a1007a 0x1f9c03681cd0ff6 0xb5c24285a510f2)) (q (w 0x1e5c53586cd10b2 0x209414dc78f13e6 0x5f4202887f191e 0x216424285a502de) (w 0xa840c38c3f01ee 0x19f444541879116 0x4e414d8bf48543 0x167c24282d70bae))) (q (q (w 0x1f9c0e688591106 0x89c4e488748537 0x130c1f385791afa 0x254c0978a0b0a26) (w 0xa6c3c584cb138e 0xa8443b884b0272 0x101443f816f02fa 0x220c2cf8833111a)) (q (w 0x29bc07b8859030e 0x13fc32040f79116 0x5be55480f68273 0x159c2b484470ca9) (w 0x1cdc2bc41878436 0x290a14dc59f14e6 0xf9c6be42a18642 0xc8660a8656863f)))) (q (q (q (w 0x154a202c175036d 0x103608882ef85de 0x103e265812f192d 0xc9630983250989) (w 0x109e28e84770a95 0x12562b085ab1a39 0x13f617d813b0659 0x12fc1f3851313f1)) (q (w 0x2e7435e44ff8982 0x160e04f80c28af3 0xb84463836314e9 0xd0e1a1858e85c3) (w 0x30406281e70131 0x16e616085f08133 0xf92320c3850771 0x1d02017c02f0892))) (q (q (w 0x19560678025008a 0x1d02352c12f12cd 0x163a35ec131024e 0x13022c7c33b052a) (w 0x349a14bcc57052e 0x1b4e0eb88c7071e 0x323c12d85d51a5d 0x26bc5bc46f385ae)) (q (w 0x12fc261861307ce 0x186448f47378282 0x158410f896c8f8f 0x202616083308fcf) (w 0x26ca408c2471562 0x35c495433b8676 0x24aa069c0d30676 0xcfc1a289b3019e)))))) (q (q (q (q (w 0xbcc2b080d30c2a 0x1ff409c886e81a7 0x35e474881f116e 0x1412387e70509) (w 0xcb209cc0d30022 0xcee09c82f3019e 0x87c2b382a30621 0xcfe30e88e88547)) (q (w 0x2bcc14247e78c2e 0x4e42c5833b0546 0xbcc2b0801101a6 0x88c426866081a7) (w 0xfec40885f08273 0x92c2c6858b00a6 0x1d6219dc56105e6 0x34c19d87410072))) (q (q (w 0x23b430c89208677 0x91c0928ab087f7 0x88c4268311140e 0xbcc2b0833b0006) (w 0x174c1b38284824b 0x21341f182a30622 0xf4c11185690ace 0x162455882010496)) (q (w 0x34c17985610b16 0x36c5038dcc8403 0x335c31585e7137e 0xbcc2b08ccd024a) (w 0x213415140db8402 0x4961798561043e 0x158412589770b19 0x36c06988f305e6)))) (q (q (w 0x3417985610272 0x169c5bb845481b7 0xff46a8413980da 0x159c1b385d28403) (w 0xcc5b883e30622 0x74a151c56107a2 0xa1415185690446 0x16343aa8247024a)) (q (w 0x36c10080d305e6 0x19242e942a38ac2 0xc4400484970c2a 0x15a42b3884d07c6) (w 0xbcc09283d30446 0xfdc2b0820101a6 0x69c0db0546 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555024665588318212),(4,119860593524869),(5,8191286701821307068551),(6,163),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,56831149707677812535844767440579002384),(14,49187115171296974351216741020197978137),(15,436875554885640197),(17,6235476935654773530676),(21,66800826099900788803485832),(22,98967322140813),(23,1613965),(24,136901479833684),(26,1062977070576533701),(28,16979255381),(29,31435650401707508222795784),(30,1261029338288168967),(31,31435650284601823887392776),(45,76473081297118850762317849),(52,79170474549257),(65,1121523314164293758),(68,386605299501656585157741767432309592686596),(74,139100301295703),(75,14094429491474046320702),(76,4219246330294658315468693994274948),(78,1842015131635146758),(84,72241841050086835198623894),(85,1040455773099253903),(86,113260906021007),(90,8486204919017993052181),(91,1121523314164293729),(92,16912121909),(93,8782540869556344792471200375939080),(100,77077581330114941900103842),(102,8191340761509778399382),(104,628940642424331268322118254734),(105,1044962119425368226),(107,614076294123698772429903954028),(108,100067639189659),(115,1842030526073356337),(122,140204444541135),(123,136901278269492),(124,436899745752399889),(125,8523395679932774629508),(134,4685936901222134415401),(135,3578983638010448519188),(138,138548666638360),(140,1261043631469543441),(144,140204511453359),(145,25994340335139282386731012),(156,544974042382540825),(163,1477224662806372377),(164,1000352270494106844473351020576),(165,16643686453),(170,1044962119425319062),(172,11806479192865823432745),(174,1144041311764406441),(182,29319919473851127208026134),(183,16711581748),(187,1842008532686258180),(188,463918594066292758),(189,116010960257179),(192,1477290092405784584),(194,463918594066292761),(195,1135034664614174853),(198,4685936913315822444552),(203,8228238752157111845004),(205,99517749108884),(206,1044931881915957381),(209,4685936918816333742112),(210,9187518980837935972488),(211,68007870329103000978653317),(215,3837386689776091447334),(233,118207298977924),(245,139104932053076),(252,2576128490155799620174094440783916),(253,9371990951566763475142),(254,572014334193418278),(256,8560329705974398378119),(257,1148536114761842854),(258,968354193227153473),(262,1823994134176776196),(263,7896021699202881994838),(265,29319845619315889687134225),(267,7181353014),(270,5071174386037333283627667668836502),(274,810742502202318980),(278,56825896815999337094086801),(281,13208364209916567019527),(282,262460819745340580137078677510),(283,10847144907794660253702),(284,8302025743848468381841),(290,42208039760636388160805745999159025761),(294,71939646596776408078729384),(295,1035923583082487942),(296,1035927981531652230),(298,65287897906426778783719557),(299,140204443336757),(303,1148555359906676919),(312,122113314269300151913193504),(313,307041168527758110209454997532),(315,1116972980930379901),(317,9798992004),(319,544988887400325145),(320,12886237208),(321,3579082699059235029000),(322,102266259734690),(324,96725429056282854917668884),(327,139104931708992),(329,124257968726189),(331,8486475169637499846793),(333,33249260505569135985737753),(334,4685936917165254303785),(336,3579082704007507157012),(338,33249297399070480161701920),(341,1396149973036703791),(342,702645111263600673),(346,68009752131199995640807559),(351,202868419051582),(354,8781474434586324025489),(356,11806488200064071442464),(359,11806208965891655467037),(368,544751954487240800017577025676),(372,864788446912544809),(373,102816216842384),(375,29319845686869884097708052),(376,69822771831168171773386924),(382,11806479192864883712025),(383,837769598330101906),(385,1139537711398584407),(387,1860056471602651158),(388,1044959369371082884),(399,108206203155103788065808425),(400,4685968447862754230310),(401,139102919516317),(402,8191322751510859112615),(411,10920936398134553395236),(412,1878035133500973082),(414,8043649714781443809426),(415,16644022392),(417,860284847150874779),(419,75868433991950390195945628),(421,111230362923479437035479049),(433,869298643609600157),(436,1121523315238051993),(440,4464580457792821952520),(445,19647332181198187853430801),(454,869299743725289634),(460,4685936913316963606553),(462,104465887019161),(463,140200551743650),(470,628943666177883989524696457382),(478,869299743725363377),(479,1771072099553707761684),(481,548888),(485,1013423726082072711),(486,1540300897656692758),(487,544958097047887892),(489,896305396087570564),(490,950348591616016516),(491,8302021240249378291847),(496,1459212464192790532),(498,13691822212),(500,1335320),(503,1261090911543304212),(505,1474681),(506,12027736550504854511622),(509,17047683198),(511,126458200178887),(512,8523404687681248616600),(513,126457663250566),(514,8191340761509778399374),(515,1121523315842400408),(516,12282257558),(518,45640528773177699329056788),(519,1121518367704539289),(521,1720444884026351671),(523,15053020595190753755202),(525,923326993851793540),(527,1441187618913198097),(528,932334193106534532),(530,4685936901221664497689),(531,1585336894333091919),(532,10921215642752396894216),(533,4685936901222134415408),(535,626468994619245912341550989469),(536,1477237858623922246),(538,812186592784456873911494688817),(542,139654621560897),(544,9298280533713791295624),(550,1044962122310688903),(552,1860056469454905382),(554,25233924137),(555,1657381843852976176),(556,108211847831768195266109472),(558,227057674674255),(559,257520847020746148896355549192),(560,1724939137671037008),(561,126457864577158),(564,1657385142521823273),(573,8781690619463804051628),(574,12986944728737727643665),(575,1585320400316006429),(586,127008022798471),(589,4685936901222134317088),(590,119861130453138),(591,76472675441733133644497041),(595,767592950577887046731829927991),(596,127005875339414),(605,8191286718314249896081),(606,138555109081173),(621,15495837029652341907482),(623,1139534965237235890),(624,628941247698974383220416757902),(625,74959046177398833338679416),(626,10920940892388331929625),(629,1010196854899879905402200621122),(631,139103321440340),(638,118209782268051),(639,4381532852079793546508650368204808),(640,1121523313090568342),(642,1130507972356915350),(645,19647258416743740516573209),(658,311992929939422362203222278210),(659,136347495620693),(682,1044959371585683588),(689,9335178526013210984613),(690,75264155684703895750516887),(698,136905171460294),(699,815247201408360596),(700,8032705751221024314995692940820509),(702,131407277514886),(705,7674638256168252833927),(706,1333091880732508185),(711,105016045478050),(728,911223011752837758627680165905),(729,126457663250575),(732,139654017433791),(733,2150098843603716468584700197396484),(734,10330424396850718212115),(735,1720444883556900943),(738,37782953658532082238308398),(739,31435023104301719850483720),(740,37480722275684918933962796),(745,138554371571884),(752,74960153139684088222875768),(753,3837238055041308459025),(754,1139534415614607388),(757,999917328870719671),(758,139654017630382),(759,131407076245678),(760,139654017433774),(763,14942245541958624911366),(768,1639378441399410732),(769,1445715960773869616),(772,136904701411492),(793,29319845686888028388589600),(794,1017933926738911410),(795,1144052860663316666),(800,11806488200064608370720),(802,126454038601752),(803,139105066721428),(809,16643981399),(810,83023128240212),(813,7896030706402270937174),(814,2109610787560103620623638798213128),(816,99517748904069),(817,70126220757662197494333593),(838,7895895594564756512854),(839,138550545711189),(840,136901815607465),(841,1787965337157812228),(842,3481929),(843,1751958533056086060),(844,1769972931565568044),(845,1035897739793850452),(846,3481897),(847,29319845686869884097691656),(848,1139538264241578148),(849,257506036793998641153001570312),(850,972895729965277320),(851,1445714860993806384),(852,15200680120022714261529),(854,3318029),(855,103366241173637),(857,3481873),(858,3514641),(859,3547409),(860,14352044320389790793794),(861,11806353092076122742801),(862,824242854582845524),(863,12885426229),(864,37480722203628425615786028),(866,3579051193653321211912),(867,3449113),(869,3514649),(870,3547417),(872,14905446628856040898589),(873,58337201673477412225163406),(874,3547421),(875,3568500365629460897857599763771208290642575366),(877,9187528006182219464851),(878,3579082697409967587336),(880,262474118076930293647676858374),(881,139103254085719),(882,8117436690524915531916),(883,3350823),(885,13023869716791220813832),(886,17614238568165740544017971682778382365),(888,13614165527149926465544),(889,61150491971345420812053598246099296264),(890,120411020517526),(891,732894054785826105828969881608),(892,1657391190708682832),(893,1819512527466643500),(894,1842030525603495980),(895,3547445),(896,139104931545141),(897,36573843402994766265679897),(898,4058720581118245281824),(899,68010268698602297154076817),(901,3547447),(902,3252551),(904,88514981232656),(906,19647332235236435579551764),(908,1076479072627450006),(912,3547457),(913,3318085),(915,3318109),(917,89464348038150891455676441),(919,544750442702754458628971872340),(921,3023177),(922,10921224649951651635225),(923,7261652348774667935541383610040423),(925,70126220951332925597876375),(926,10921017453581997211673),(927,14610298737421724516418),(928,80273342496852),(929,1139534964297597092),(930,1134987379439861884),(931,1067465274826399925),(932,66526963810336),(933,864776896871931929),(934,1261043631469527057),(935,124258908332187),(936,10200981528),(939,92368640942129),(940,963850593599782998),(941,1121527164670107774),(942,123709488152729),(943,557138307605708095968894828676),(945,684627416702812184),(950,1139548158437064861),(951,1008886589873487968),(953,106397573658627413568126984),(954,13577299091387939422253),(955,3449191),(956,138553498271829),(960,1010197459362789713817104908354),(962,7674566190327542120583),(963,1135044009791553638),(964,8302012218752780910734),(968,3481969),(969,657604719426961424),(972,77077212323189069018562710),(975,3449209),(976,4685968447862150078481),(980,59378191638545),(981,4422080338314117699579800034803847),(982,2629929),(983,10330613552982870114321),(984,99517748977797),(985,1134992872366907445),(992,702640713217089569),(993,1117012568181407864),(995,138555109113941),(996,17046683701),(998,1148518522240155798),(1002,140200014823577),(1003,1720444884026400827),(1008,210021687222375),(1009,4685936901222000156720),(1011,2031741),(1014,8301958157414907936913),(1015,9150409303414520447096),(1020,7932955736241568268441),(1021,12101532530699741241369),(1025,3837359667077674434568),(1026,1116971880478351369),(1028,8818367923833254756502),(1031,31435023104301719850500104),(1032,8560329682332415287446),(1038,19647258394221893283684372),(1042,136904701567129),(1044,15053034108739421585474),(1046,7464798320405253933122178592931872),(1047,4464580475937247166496),(1048,1657385142991986736),(1050,122113314174702019078783005),(1051,227057674805310),(1052,1035946675980648595),(1055,16711876777),(1057,136903627448473),(1062,127558516768917),(1064,4685941425712683999270),(1066,1135044010798653609),(1067,1148536116573946006),(1072,824258248953725061),(1078,1441187619047702569),(1085,972895731105652807),(1088,139101174259764),(1091,10921269704093625294886),(1092,136351522136116),(1096,1491011),(1097,1585320401322909721),(1102,7342659925882862485639),(1103,123625283020393905364606980),(1107,1148524020133838998),(1114,1639378441399312428),(1119,1477237858892283912),(1120,100617462005910),(1121,15436415081),(1122,126456722956352),(1123,869296994543485073),(1124,119860593524820),(1125,14647012062339038109700),(1126,1261089810957910024),(1127,4685909893919564873760),(1128,76473118397802823852294276),(1129,8486204919017993150497),(1130,1116972980930379896),(1132,6678428501746964791380),(1133,9408654724793481052317),(1134,1139540462862303411),(1139,1657385142991847469),(1146,227057674805342),(1152,311994441502547770308997775426),(1162,122603667464224),(1166,1040435979809603719),(1170,33249297399054536035139616),(1171,1148555905367113890),(1172,2892057),(1173,104465887043734),(1174,846776247090651269),(1175,544971293066600480),(1176,3383639),(1177,116011228913814),(1178,262470492148165804434703892524),(1179,3383607),(1181,154485544902678),(1183,1396185707164590121),(1184,1071984270166614182),(1185,138551350698048),(1186,210015244574782),(1187,1130522268155822230),(1188,695777617002347549699636199449),(1189,122113314174702019414515744),(1190,4685909891719199383574),(1191,1148536666665402521),(1192,1044959372122824868),(1193,3383679),(1194,2515281262251981731506388558430236),(1195,84122774044756),(1196,14362001461),(1197,572008835561537558),(1198,5903647236803349586055),(1199,837764099563708551),(1200,136897519943744),(1201,1013428673683046536),(1202,106115691282594),(1203,972883632652992648),(1204,140204443664448),(1205,136897654390848),(1207,10330361346456203501573),(1208,4685936918816468107296),(1209,13577348634285194215472),(1210,69277555032128),(1211,109413689344135),(1212,140200014823574),(1213,140200014921878),(1214,3416405),(1215,13023838211936606199833),(1216,3579091739247999762464),(1217,8560329705973257527465),(1218,3514721),(1219,10330415394599735599109),(1220,15238595941778422620192),(1221,1121520016703504534),(1222,12986944727088997072925),(1223,7969700589106596290695),(1224,4685765758937796493344),(1225,869296994543542434),(1226,53171269989667405922270528087676682269),(1228,124828343131208804029096006),(1229,8191327264458147291289),(1230,1697913690206429209),(1231,202317321011297),(1232,226505905651744),(1233,262470492037476332793191841836),(1234,824256599686299783),(1235,1860056472072544343),(1236,16912449589),(1237,59848580340445931772117127),(1238,1860056472005124151),(1240,689132662241525788),(1241,103366375415956),(1242,4686017987458655330359),(1243,105015844151461),(1244,29319845709414273399390228),(1245,1139511323186667668),(1247,1148522920622260386),(1248,8560158547195238596744),(1249,4464580475937112850464),(1251,3383655),(1252,8191327264456335212694),(1253,9335052421375286984858),(1255,7969862734086948462728),(1257,69521167678161807717236870),(1258,4685941425714630213670),(1259,136904768757913),(1260,1126024165750956215),(1261,1044959373397991630),(1262,1396185707835744294),(1263,1337626268631859208),(1264,136897654063168),(1265,123159866179671),(1266,15237582609869884022809),(1267,1002816059063645395572853194758),(1268,9371765736939972976680),(1269,131407076188334),(1270,69825901346903),(1271,19647258394216945212899348),(1272,1724931989905834064),(1273,3449161),(1274,31435650401719606072344584),(1275,31435650392705809076453384),(1276,31435650401713008331194376),(1279,83572547723273),(1280,1139538264241840292),(1281,1135034664614461636),(1283,1139514621721690274),(1284,3449129),(1285,210015244574814),(1286,720660062951104521),(1287,8302016732800855711828),(1288,886420382019098321365909422143),(1289,10330424401798990340103),(1290,100617461989524),(1292,138548666343448),(1293,16912678936),(1294,1535784652907249672),(1296,13023815693936053395461),(1297,2629913),(1298,810733700538114069),(1299,38387453524886736060530736),(1300,106115154362518),(1302,945851479941213921694813511790),(1303,999903580948381729),(1304,1477237308465479748),(1307,10201571352),(1308,71333560125763489279221905),(1310,1589806406750928928),(1311,76473708738658527365038268),(1312,136904768675993),(1313,193520556802080),(1314,999917878962077875),(1317,6715317457704702353462),(1320,3514697),(1322,31435023104310517017395208),(1323,3578983638010448625672),(1324,139102583701558),(1325,12885893184),(1327,1481701871268823048),(1329,10330613552982870097937),(1331,1531305793096949828),(1332,103366375415972),(1333,3547433),(1334,136904701427878),(1336,1477234008789426184),(1337,1477234008789426201),(1339,6678505071188846551193),(1340,103366375415981),(1342,103366375415941),(1343,76473782453559083740340386),(1344,1040432131183288470),(1345,1896068774134882321),(1346,869298644079460514),(1347,851279847053607069),(1348,33249445004549917436936224),(1349,32644834489262066062721056),(1350,76473782453554685089693853),(1351,117661570228358),(1352,62870636653085369849487502),(1354,9408965499558397722799),(1355,1261030437799796758),(1356,1013430327178879174),(1357,139654017376430),(1358,9371909852130196578344),(1359,972895730301067411),(1360,67707446749699107198189704),(1363,9150553435095270719608),(1365,74960337616136971368841336),(1366,61151627840759840220136887035445510176),(1368,1071984270166646959),(1369,815235655193903188),(1370,69521019978091384634785926),(1372,1612380483202383975),(1373,972869339471618183),(1374,7969808689242353901701),(1375,38387453524891684802379814),(1377,972865490711134341),(1378,16711999704),(1379,1139510222534189209),(1380,136904701649049),(1382,4464580488032411901977),(1383,9224227824150620029085),(1384,103366240837765),(1385,16912449657),(1386,2064505),(1388,126452360929364),(1390,124807187701924),(1392,124806717800596),(1393,9408852906269715513494),(1396,824256598411124871),(1397,1040432131183132807),(1399,13208364209916567281702),(1400,9298023808193663434908),(1401,131403921899695),(1402,100617462079638),(1403,38387453479834795660148768),(1405,9408852906269715611798),(1406,13577375654783514107952),(1407,1148555356684542047),(1408,100617461899397),(1410,9408663735841026490518),(1411,66497856797758229383905413),(1412,864788446912512165),(1413,684626311486185496),(1414,1134986279256465449),(1415,79170474745897),(1416,6494006103054195196039),(1417,85772108734599),(1418,104465887043719),(1419,972878135564640404),(1421,140200014921881),(1422,140200014946457),(1423,138004548583588),(1424,8782540868951955669640180626825224),(1425,761194658957279365),(1426,1441187618913329184),(1428,118209647976595),(1429,9150454357554480742416),(1430,1396149973036507155),(1431,106115154460822),(1432,118210453495986),(1433,118210453495989),(1434,9150553440594842026038),(1435,13208337187766832390185),(1436,12987079838376621940768),(1437,846776247694557221),(1438,1076465875937460389),(1439,10921089541962830520356),(1440,42041906434595767819830522822932168736),(1441,1117015317564457080),(1442,14942159953224739758086),(1445,1585320400853245984),(1447,103366375415845),(1449,972895730905170070),(1450,1117010915222388856),(1451,1139542110049312935),(1452,10330559509787811454981),(1454,869298644079050780),(1456,1135029716073300092),(1457,475422778704764485921533329460),(1459,1139516820879220900),(1460,168797668150216573936684183442075429158916),(1461,6653437518339196800118881595228166),(1462,12101532530699875459097),(1464,108312969494662),(1465,1261030437799796756),(1466,257506036793989633953746812936),(1468,968378385771675814),(1470,1720444883154100286),(1474,257511175503540295367743766536),(1475,9150287690829337731133),(1476,1724914395572043808),(1477,9408852905718818726041),(1479,9335169515514481582200),(1483,999917878961684551),(1485,122408425186410819356295234),(1486,119688342092277903713206338),(1487,122609975935060),(1488,140202162446514),(1489,123314344747336099095494722),(1490,123159329734855),(1493,29319919473846178935898120),(1494,8523368657784918950023),(1496,70126220951332925597876358),(1497,1855518784765689888),(1498,2109625634075198725154377962881032),(1502,139654017458350),(1503,1148555359906619582),(1504,1148555359906619455),(1506,6653437518339196800118881595719705),(1508,421967749342159459622661945971799740268548),(1509,1139547610090479785),(1510,7674638256168252850309),(1511,1585320401322582033),(1514,119861130453143),(1515,193520556818524),(1519,131404995559591),(1520,7969808679346279424133),(1521,13577272056596035665965),(1522,7969961814377993674887),(1523,13577290084191100600337),(1524,8486475169637499846790),(1525,126455112474729),(1526,118757524643975),(1527,24025817167),(1529,1661881594988331040),(1530,33249297399069380650074144),(1531,7969961801733610020999),(1532,127558852092039),(1533,968379483134885942),(1534,972865490711117959),(1535,972895727750684820),(1536,103366241132692),(1537,6198813158030546354216),(1538,9187550532977523703905),(1539,100617260753049),(1541,5903665252851260727429),(1542,136905037242564),(1543,111230362923486585471762501),(1544,6457112614906776092808),(1547,8486358058452854882472),(1548,136905171460193),(1549,106115020243117),(1550,7121298999747663904913),(1552,1477237856945774609),(1554,89464975227449398050234376),(1555,572014333119815688),(1558,100617462063261),(1560,137454457340082),(1561,170434436251703),(1562,707149264137011284),(1563,12986944727638283100185),(1564,10330613566177009647636),(1567,136904700715105),(1568,1441249191900201020),(1569,1396149423549374502),(1570,3080313),(1572,103366241099924),(1573,972883632652992660),(1576,1139548159443837116),(1578,1661864000654540832),(1579,972895731106570390),(1580,761192459732680849),(1581,11806353092076256960529),(1582,139654017433777),(1583,1720444883556638775),(1584,999917878962176135),(1585,8191327264457945718919),(1586,999917878962151559),(1588,11806353092076257116189),(1589,1040453574143393927),(1591,1013431426018943123),(1593,31435281358738545006813192),(1594,8191210140627440353415),(1597,7121289985950399873177),(1599,138553900974165),(1600,628945781576720897590479405216),(1602,1657385142991724561),(1603,138554371571901),(1604,136904701575337),(1605,10921224649951651635208),(1607,13577299091389214629929),(1608,2109625643747453944900888922734621),(1609,1720444884026400823),(1610,38387453493361538668937248),(1614,138550679609398),(1615,1121515609998917656),(1616,8707908162161353261224),(1617,127006882062505),(1618,981897982155882520),(1619,127006747828393),(1620,1860034479021023257),(1621,999917878961823879),(1624,8302034750497363517593),(1625,16040902799),(1626,1540300898059345942),(1627,106115422920873),(1628,1013428675696337044),(1630,1121520012542247048),(1632,4464580457792821968916),(1633,572017632728588375),(1635,4058752127205888016406),(1636,116010624778388),(1638,1139538264241643693),(1639,7464798320405253631381003559247889),(1640,8264843959344669401113),(1641,1585388571379613776),(1642,10330568524683177787400),(1645,188023401275414),(1646,1148538315932745878),(1647,67103426624814251550908551),(1648,7969961813278951940243),(1650,138552827387990),(1653,9408852905719624155286),(1654,7464233776522854857858349510787138),(1655,999917878961578119),(1657,8302034716959037333646),(1660,1585320401457225760),(1665,1134986279256858705),(1669,1135034664614461572),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,10201538584),(1673,1860047126223708198),(1674,702607724915138581),(1675,968389931113570457),(1677,1062977068563013765),(1678,8560329705974398263431),(1680,77078245444448234050519202),(1681,32039855016569794759639046),(1682,10920940901734180765704),(1684,13577290084189959888913),(1686,1139511323186667673),(1688,117661570228361),(1691,7261652348774667755357265938145318),(1692,6004316231097827095129925926305796),(1693,89464348038150891925479432),(1695,1148524020133937302),(1696,67103426665348848495566983),(1697,972877036053012627),(1699,9187491977934352736390),(1701,968361891083747464),(1702,15089914069593136472110),(1705,11437553339481809412137),(1707,11806353092076257017881),(1708,869295345343234198),(1709,761194658957254801),(1711,10920940892388331913241),(1712,4665489063924366846413394807013524),(1713,1697914241036107814),(1714,126457663250599),(1715,33551491928950896100589612),(1716,10920940892388331790341),(1720,1720444882952609847),(1721,1139534963693428900),(1723,1585336894333091927),(1724,7305658333200229924999),(1725,139100368904339),(1727,1396163717401862163),(1729,13577290084189959888937),(1731,106115154485401),(1733,14905446628856175190060),(1734,1076464776828543126),(1735,1135026966690889852),(1736,1035947774888738918),(1737,100617461874836),(1738,981897982156013608),(1739,13577299091389214728261),(1742,14905446628856040955950),(1743,6198808639032118452264),(1745,188022327271431),(1747,88520953921552),(1748,103366375415977),(1749,6494042131851214160008),(1750,1585320401322909713),(1752,105015642783906),(1757,1585320401457127441),(1758,6678405983748827086872),(1761,9371648620262064889941),(1763,13577272069241694453807),(1767,127555966771369),(1768,761196308224704647),(1769,9334876759546322518178),(1770,1008906931979452512),(1771,15089819494548301324294),(1772,1261021641035644935),(1775,77078245408419437501218966),(1780,1116993323036344440),(1782,9371990951566763212966),(1783,9150287705672744869909),(1785,9371648634557662142485),(1786,6752210975541687255068),(1787,75263934130086690006532220),(1791,4685941425713019600934),(1793,56825896815999337094086789),(1794,235304012013662),(1797,761166618121920597),(1799,9408961000904961892502),(1800,7342628397935618048132),(1801,1035927981732978822),(1804,1135007721545826428),(1805,1040432130579267720),(1806,69825901371479),(1807,292766962805800977),(1808,1040432131183337622),(1809,824256599484997779),(1810,1441205211435089937),(1812,436900845264027665),(1813,972878135564640392),(1814,9335092938925975871650),(1817,257511174986999933356833144849),(1818,1139547606197469224),(1820,10330568524684251570196),(1823,1148545463831945391),(1825,1914090321752105008),(1835,1044962119425335471),(1836,7121267469051774681250),(1839,9187298273665976377398),(1840,70126220951324128565051463),(1842,76473118397801174584852612),(1843,76473118397801174584852615),(1848,1661864000788856880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c00381ff0611 0x125c26f40078ac2 0x241f1874281a7 0x13f40e940db8446) (w 0x158406980db024b 0xff4003858105e6 0x1ec470841d387ee 0x160400682f309fa)) (q (w 0x35c48f42a3800e 0xca206bc5c10c32 0xc26003858105e6 0x1c2d585a901ad) (w 0x15aa06bc1d30546 0x35c092822307c6 0xff400385810ac2 0x173c04982a681af))) (q (q (w 0x13f47088a85043e 0xbcc1c8838d077a 0x1604006830901ae 0x321c2b54093800e) (w 0x88c33086af0066 0xbcc2b084fd1c22 0x35e0038581001a 0x37bc151c2d71039)) (q (w 0x1ff443788b7103e 0x74c04980d68613 0x35e58081248127 0x36c092c61711d5) (w 0x11e439286b909ae 0x29445b683e10902 0x158409c86250f4a 0x13f41e98017117a)))) (q (q (q (w 0x24c43187f111d2 0xff41fb821701ae 0x16a42c98315094a 0x16041f3800d0b56) (w 0xe4c1944017800e 0x227c394409385e6 0x1cf45b6802107c2 0x1e94535893114a2)) (q (w 0x4e431287a70f36 0x24c45540d785ae 0x22f41f387f101ae 0x1af419640d791be) (w 0x218c47480d71602 0x16ac2d4859305e6 0x35e00b80070b02 0xbcc5808e231c21))) (q (q (w 0x3b40df87148273 0xe440a87f3115a 0x26fc1a686371376 0xbcc0cd830d071a) (w 0x74e1a2837d001a 0x4243578033068d 0x33c04983d30446 0x108c5ea861503a6)) (q (w 0x25dc1968a8f0222 0x4e417985610652 0x5c003800d0b02 0xce30c8308802f) (w 0x24e0ba852919e5 0x54a00bc01701ad 0xdd418840d79292 0x91c4044139843e))))) (q (q (q (q (w 0x34179828508f6 0xbc454241d3802e 0xbcc4d9819b06c2 0x17c219dc017001a) (w 0x21921a2c6370846 0xb5c2ff43479a4a 0xe345428a788727 0xef60988aea871b)) (q (w 0xbcc48e8af30719 0x15841258591001a 0x2bd41c643d1802e 0xbc21e9c00d1256) (w 0x1abc1b08a8506d6 0xf441e980cf04f6 0x5c00682f30676 0x2c041de827a819f))) (q (q (w 0xdcc0e942f185e6 0x18f41d9433b86ca 0xcc42ea837d0bfe 0x3fc17843618b22) (w 0xf4630c886286cb 0x18943d386cd07dd 0x404084827a87a7 0xd961b28d9287c3)) (q (w 0x1c2d48b010fde 0x87c305821c87df 0xcec0b8831101ba 0xca06ec00d05e6) (w 0x37445b88e9170e 0x2b542d583ef123e 0xce00380cf0b52 0x87c13d824b0bc1)))) (q (q (q (w 0x37600385a90446 0xc441a6833b0611 0x23a4179803301ba 0x16a456a85ab07de) (w 0x37a2019c0cf000e 0x2b540198a150446 0x15aa019c0070b52 0x2fc2e0821d805e)) (q (w 0x7bc022804b0bfe 0x164448183e10baa 0x11d42428207103e 0x357c17e87d9044e) (w 0x1c7c2d884e50de6 0x1b2c34e86950f22 0x1584088814f0d92 0x37c437806d05ae))) (q (q (w 0x13941138360808b 0x1b2c34e87910e3e 0x12e16b82f30d92 0x106406183e50525) (w 0x17842f88bbd011a 0x92c04f85910f9a 0x207c710810907c2 0x1d340de81bf0fb2)) (q (w 0x37c022804b02a6 0xfbc3fe806d0066 0x2b5443788b7123e 0x16a42c982f30ac2) (w 0x33c00b80070b56 0x173420c842e8067 0x1f342f0850f0be2 0xddc0de81cd1206)))))) (q (q (q (q (q (w 0x11617983310582 0x1642025c06d01ad 0xf8406e824b008a 0x6fc40f8b290212) (w 0xbcc2b080df0096 0x22dc2d5886f002e 0xcc01c88f7019e 0x16a447483ef0ffa)) (q (w 0x126406e4045800e 0xd9c31783110c2a 0x1584022813903a6 0x23a401c88f705e6) (w 0x50400385a90066 0x16a4474803911ee 0x374a022c033000e 0x281c185404b848e))) (q (q (w 0x36c02585910bd2 0x34c0a1827b0446 0x5c00682f30ac2 0xe43f9404b8066) (w 0xddc59d40d78fe2 0x3b440a82d70e7a 0x1cba06ec0df0072 0x238409e83770a1e)) (q (w 0x6fc0e687cf1026 0x237c00e85b1037a 0xf4c06f80dd117a 0x29ac36682f30602) (w 0x1e443d28a510f4e 0x37606b86250f46 0x74e431803910c9 0x12c06eca5b01ba)))) (q (q (q (w 0x16a42c9856f05e2 0xcc06780070b56 0x49c06e404b808a 0x164c2b7804b0276) (w 0x33c00385ab0b52 0x1642025c0450066 0x38843e6850f1902 0x204c4708475044e)) (q (w 0x6fc0e686f30b0a 0x7403682d7037a 0x18642b788bd11be 0xbcc18084d301ae) (w 0x1e443d38a6b0d9a 0x74c52d86250f46 0x3760258364803b 0x2a7c262855709a9))) (q (q (w 0x12c06e801d0932 0x16ac00b80cf008a 0xcc00385930b52 0x16e419842938ac2) (w 0x36c13d824b0b22 0x12c06e801d01a6 0x16ac00b80cf008a 0xcc00385930b52)) (q (w 0xbc6149856105e6 0x22ea184c21f1ae5 0x193a19dc6570726 0xcec1e843618ab2) (w 0x281c1be83610b82 0x17542bf85e90662 0x1314305800d05e6 0x1e8c3c8879b12a6))))) (q (q (q (q (w 0xbc429584c30c4a 0xcc02580dd003a 0x5c2b085a9019e 0x11400385ab0b26) (w 0x281c357827a85e3 0xbc42c882470496 0xbcc0198017001a 0x33c34482930ac2)) (q (w 0xcc2178c0070b52 0x9ec12585910cd6 0x74069853b01b6 0x33c022804b01ba) (w 0x164c2d485ab002e 0x15841798033000e 0x1352125c2f10526 0xbc412584c30ce2))) (q (q (w 0x11402580dd003a 0x16ac00b80cf0066 0x158400385930b52 0x18543348330800f) (w 0x760e38bf4802f 0x21ba019c61f11f1 0x23da022c5a10b4a 0x33e474804b8a4e)) (q (w 0x376474803911ed 0x3032125c62111d1 0x11a2149c44f0892 0x27fc5858a710e66) (w 0xbc459e80c085e3 0x18da178c5d50fca 0x150a19dca9b04fa 0x1d6a1b0c419083a)))) (q (q (q (w 0x4ac4ae43658b52 0xc3417b827a86cf 0x38aa1c9c3130446 0x149a1e9c1e1099a) (w 0x4d432d43ef8c32 0x103e29b840e885f 0xf5a224c00d1c59 0xe441c643d7892e)) (q (w 0xe462a08798871b 0x1722227c48d141d 0x165c4d3447b8b6a 0x1396315876c89bf) (w 0xb8227ec59f0e55 0xb5471941ed83da 0xdee16a837a85c3 0xaaa293c1d70e5d))) (q (q (w 0x72c10942ab8716 0xe2e62b8d608427 0x16c221ac5f90869 0x344df455984a6) (w 0x1606004827a8aff 0x15522d8c17502e2 0x15562b08ca70432 0x16d6471859d10c5)) (q (w 0x375a2e4c27515e1 0x17860a98151022e 0x1744658b691871 0x1cfc20b85e100c6) (w 0x13c427484f3039a 0x5dc6eb85bc8bf3 0x16f62f0806300ba 0x178628783770331))))))) (q (q (q (q (q (q (w 0x18f652084cb0db5 0x652324c3350635 0xe5c4b28363011a 0xe145c48c9286c7) (w 0x3c40a7465b837e 0x1243af406180c2 0x13240f08ac302ce 0x238a334c12f0eba)) (q (w 0xb042f6466b8072 0x4fc1fc81b908e6 0xf8404585e08bdb 0x1a760f78b2904f6) (w 0x14ae246852b0abd 0x238a35cc66b11e1 0x19ec48686bd8c32 0x1bce0ea80cc8db7))) (q (q (w 0xa7448747158a72 0x165c705429d958a 0x15543474725922e 0x243c2d68561030e) (w 0x23e447588710e4a 0x1c94263883e8e4b 0xb6c320472590e2 0xa7439247298392)) (q (w 0x133429989230a26 0xd3462080c2853b 0x1fb42868197035a 0x1f6c410848f011e) (w 0x6f40e481bf1b1e 0x544294853101be 0x32a438b86c31c72 0xa743ff811b00da)))) (q (q (q (w 0x1c942998923070a 0x368c0308176832f 0x24c436384171afe 0x1c5c38d851f126e) (w 0x309c47583b312b6 0x235c48b85a505ae 0x1b41c2811b085a 0xdec3ed40618e4a)) (q (w 0x112c6064177891e 0x1c940c2890f088a 0xa7633a8922835b 0x542030c7ff00c2) (w 0xdee036811b1276 0x6641f08bf90f09 0x1f6c4108627011e 0x6f40e481bf0abe))) (q (q (w 0x65c1c2817706f6 0x1c940c2890f0236 0x1841a687ff035a 0x6343c34061853a) (w 0x1c9426682d500d6 0x2fb46a1827a82ef 0x63626681f317c2 0x248c0c681770fb5)) (q (w 0x18603081778cea 0xf9463980031cc1 0x15842d48a0307b2 0x94c07b80610b4a) (w 0x614487806d062a 0x1a3a030c6210e4a 0x23ac03087ff02ee 0x18409788f880c3))))) (q (q (q (q (w 0x2af20bbc54512c2 0x3dc2668df705e6 0x6340bb88a2831b 0x21420bbc62103c2) (w 0x258a0c6c599045e 0x3fc0838745008e 0x13341798d93065a 0x65e31080f702ee)) (q (w 0x1c5c49b8d530f0d 0xb5c26681bd0772 0x65c45183850e4a 0x19d4491854512c2) (w 0x1843ae88f8835b 0x2b0c07f87450092 0x228c0d6816702c6 0x5dc31080f7032e))) (q (q (w 0x23ac2a28961099a 0x65e39d80a882ef 0x2b14487822f03f9 0x1c942d28385098e) (w 0x18447c86751246 0x2c4a030c54512c2 0x93c6c98db1185a 0x4444958af5065a)) (q (w 0x6b600382f310a6 0xb5411382c50fb5 0x96445c8af3058e 0x81c5ae8a8704ba) (w 0x3b450a830d1042 0x1b0c374814f01be 0x167c0d68cdb1262 0x3dc1798007121e)))) (q (q (q (w 0x184451825310a6 0x5dc3ff872500da 0x188447584c711f2 0x1ba42c2414f91d6) (w 0xb5c196822709be 0x20843d9850a835b 0x2dd41a68b4e83fb 0x6fc076881d01ee)) (q (w 0x7f6036882103fa 0x184c562897713a5 0x504297898b0986 0x228c0a7872504a6) (w 0xbcc347425980c2 0xa7603088a311d6 0x248c56281ad121d 0x258412c88f90e4a))) (q (q (w 0x151403088a3029e 0x19d414e81770ffe 0xbcc3d881fc829f 0x23ac0a78e190d1e) (w 0x1ffc39285a505ae 0x184451896102ee 0x44459740618a8a 0x5de2cc8afc829f)) (q (w 0x6b62d58561094d 0x6b448741fd8cd6 0x12b466d886303fa 0x6b608d86170956) (w 0x248a0fec2fb0739 0x1844828e1d1636 0x11ac1d68d3084b3 0x250431489831382)))))) (q (q (q (q (q (w 0x90c33b861105f2 0xb1603087c6853b 0xdee08380ff0e89 0x2cba222c5a510e1) (w 0x14c270444b9c32 0x11ac05582c1151e 0xc68540ab9536 0x15840fd8bb10832)) (q (w 0x129e5478bb08583 0x12b646d821f14ed 0x12b441084f50039 0xeac16b86870bce) (w 0x1754222887110a6 0x1a3c48784851832 0x76162890507de 0x138616081df0155))) (q (q (w 0x129400e88b912d2 0x30642b085a9062a 0xb14482890f07de 0xb14252890f080e) (w 0x614438401d87de 0xfb40d74407803a 0x21c400e822f088a 0x142e0888178835f)) (q (w 0x57c0828c911041 0x1ac3ed81dd0a16 0x11142428a5700b2 0x8bc20387ff07da) (w 0x2414438868f003a 0x6bc28d8975058a 0xfbc31182c5120a 0x6be4b483ee803b)))) (q (q (q (w 0x241425589311341 0x29f42254407858a 0x53c20381c116ba 0x146c1f780f705e6) (w 0x22e431082c5120a 0x6bc491801d1146 0xfbc6c380f6829f 0x228c0a787ff0c42)) (q (w 0x1ffa0a7c8b9003a 0x1d4c34a8a7304b2 0x74451887107de 0x6be1f682c5120a) (w 0x6bc66d811112f5 0xbcc491801d1146 0x6be1f7862101ee 0x1a1a12cc00701ed))) (q (q (w 0xb140a783ab0ca2 0x6be00e88a3035e 0x6bc487862104b1 0x7600e88a307de) (w 0x243c2b081870aa9 0xfbc07b85930b2e 0x245c00e86210046 0x3de1b081b8803b)) (q (w 0x61e03b80710e89 0xbcc08380ff1c21 0x9660ee8366835f 0x23ac00e884311f1) (w 0x1d12162cad3123e 0x2c3469d4361804e 0x1dc45628a6b121e 0x340c28981c50aa2))))) (q (q (q (q (w 0x208467788a30fb6 0xdec02c8be500e2 0x21c40b18167020a 0x132c0308905058a) (w 0x2b4c48f8a410b26 0x4bc475801d11f2 0xd9e475801d11f2 0x33bc24c83611991)) (q (w 0x2c342144361897e 0xf9c53584c11992 0x340c2a889f90ee2 0x24140de82c510e2) (w 0x164520859300c2 0x55c0ad83610a26 0x7447c84cb06ce 0x18f40c3415b91d6))) (q (q (w 0x7447c815702b6 0x55e48f836711d6 0x128c1a883db08f5 0x1c844be8b25059e) (w 0x154c2ed87710ece 0xb5c2428a8b17ea 0x7c445c8ac5121e 0x7447c84cb037a)) (q (w 0x18448284f50b26 0x2c3437b82a482b7 0x130c5628513121e 0x27dc3b883e714d6) (w 0x1f6c681806b0aa6 0x41441084f502b6 0xb14438816501be 0x24142658367037a)))) (q (q (q (w 0x23e4520859300c2 0x55c09788eb003a 0x23ac00e88f9123e 0x187400e415795a6) (w 0x152c57f860482b7 0x1e8c3c887a5130a 0xb161178320830f 0x81c53681810c11)) (q (w 0x282412d8d5f044e 0x7ea0c0c06d13e6 0x13ec319436187ce 0x2ec21b3c1c706b6) (w 0x31a21bdcd31089a 0x6043c74407870a 0x30642ea8c8f0853 0x11162d282d7090a))) (q (q (w 0x112e70784b71945 0x11362d582150cc5 0xa6403f80291a35 0x11341338e1b05ca) (w 0x16ac02980c9042a 0x30da03fc2431946 0x2762064c48509f6 0x19b2226c285124e)) (q (w 0x2222255c4c50b0e 0xbc153416f82de 0x11de23b85508a17 0x14c61bc85cd147d) (w 0x21f212ac10304a9 0xe0c34b416f82de 0x18ce02382508bb7 0x16ca31ec1171bb1)))))))) (q (q (q (q (q (q (q (w 0x186446f446d88da 0x1244232800a8b67 0x1c406280bd0886 0x3fc186400b813e) (w 0x187446f40bd85ee 0x2c04217892a8887 0x198e542816e88cb 0x5ba335ccb702dd)) (q (w 0x187c0b7468f86de 0xb161c282c48d2f 0xe5c4b28a851801 0x26143b98578872f) (w 0x15e631287a514a2 0x2a5a19cc3890671 0x1e9c07486cd1196 0x7042bc8455079e))) (q (q (w 0x13d447540e980da 0x123415a80c4879f 0x73451e8892856b 0x2a0403f815c8def) (w 0x5ba03fc2430652 0xe40ad415d800e 0x23e400e88ea82b7 0x1cae30e88ec8e4b)) (q (w 0x2382397c61f0e49 0x187c03047338c42 0x238401c87788e7b 0x94615c82508e7f) (w 0x23823a1c62110c5 0x187439247458c3a 0x1d4e5fe827a8e9b 0x1d560a1813b04f5)))) (q (q (q (w 0x1d6e0b78a251a29 0x204a3aec61911d9 0x19fc672475f8c32 0x1dce0ab87fe8edb) (w 0x13ce27984fb1025 0x25523c3c61911c1 0x1b8c477479999f2 0x1ece33b85f08dc7)) (q (w 0x216a214c4291061 0x9d465047c7888a 0x18840b747cd8be2 0x1f1a3f7c8950fdb) (w 0x132c3f485611796 0x19f44478ac514b2 0x131c52c47c78fde 0x327456287c71132))) (q (q (w 0x88c65047c7912a 0x280c2e983e50ace 0x9d41248a8f0832 0x1584126858b0b12) (w 0x180e30183ba8493 0x12142d28c0f117d 0x16a42b08c050baa 0x36740a447ef8f22)) (q (w 0x132c39241498592 0x1c34b48098c52 0x20ae01887f0903b 0x218c24282d70c05) (w 0x211640487fe9067 0x2112280c5650a01 0x13422b2c5a9103a 0x2b142a28565028a))))) (q (q (q (q (w 0x174e2e98ca08acb 0x5c33380b70989 0x185468584190be2 0x9ec17d84991022) (w 0x30142b282010eaa 0xcaa00bc5a90ac2 0x11344df86130966 0x2de2d485611c7e)) (q (w 0x187c2b2c44510e1 0x7ec16183e705e2 0x301426580b70be2 0xa4c562800d0756) (w 0x16a42a2841913b6 0x9c60685cf0ac2 0x5c1f186090436 0x113230ac00702de))) (q (q (w 0x30342e781fb093a 0x2a3c2c6824707c6 0x15842d480030832 0x1430a841d001a) (w 0x125c255449d802e 0x7740cf84d112f2 0xe9429c80c70c62 0x11c44ed80090be2)) (q (w 0x16a42b08c050a8a 0x67e2338490818f 0x30140cf80c70181 0x31e2a285a90ac2) (w 0x20ca248ca371089 0x7342b283570c3a 0x170460285d50922 0x2dc401481a50ace)))) (q (q (q (w 0x16a42b0849d1406 0x5bc00b8003000a 0x187c4044017800e 0x16a4003816f002e) (w 0x140422583ac802f 0x1584121883f1946 0x2f7c1d641a58b52 0x30c425984a88487)) (q (w 0x159c350844b8c86 0x2b14268820116e2 0x1c73280050a8a 0x15842d48017034a) (w 0x30342e6844a8923 0x106423783250922 0x1344121858d03f6 0x15846028545158a))) (q (q (w 0x19bc0d280170b52 0x1c3f64243802e 0x90e12187c68897 0x1a842f8822111a1) (w 0x69409684a902aa 0x301400382430cde 0x1f1c00b85a90ac2 0xbec24c8c30802f)) (q (w 0x16a42b0820116e2 0x80622588aa82ab 0x332110c6950fdd 0x8043e340cd8a72) (w 0xeb43974017802e 0x19f4562824714da 0x16a4003816f0cee 0x1c397816e8403)))))) (q (q (q (q (q (w 0x1ea43e742438cfa 0xa64063862110c6 0xbc2b380290b82 0xd1412181551a16) (w 0x174c501827907b2 0x5bc10087b30832 0x16a42b08c05000e 0x1f1c33b867d158a)) (q (w 0xa7403f40c7802e 0x5c063800d0b52 0x20744b040178f8e 0x131c343407f8756) (w 0x1cf434340c7958a 0x806003816f00fe 0x169406085e30fa5 0x1fd447089db01e6))) (q (q (w 0xb0c33d8867115e 0x27641428e571562 0x172c004862d092e 0x1fc520800d0ac2) (w 0x894013802d02de 0x18240038c0d053e 0x90e1fb83e70b52 0x20c30984b90661)) (q (w 0x194471f844d137e 0x16a42b082430402 0x3034304829f001a 0x2de05b8ac48107) (w 0x1f4c07985a505c1 0x219c45787f511c2 0x11c40608ac5098e 0x2c2405b81fb177a)))) (q (q (q (w 0x20c2c68589048e 0xb414f8225004e 0x15846068609040e 0x3403f800702de) (w 0x22016c5a91482 0x277c2c2400987c6 0x1fd416b806d0b4a 0x2b142638867115e)) (q (w 0x162c2c4822707ce 0x1fc2d48a410ac2 0x1cca03fc02d07b2 0x197c54d4083898e) (w 0x32840aa8275128e 0x1c2d485610ace 0x30637a8d0c816f 0x174c0fd82751535))) (q (q (w 0x111c060867b0cea 0x1fc0418719016e 0x16a42b0802d0282 0x1f1c00b800702de) (w 0x1fe30e8862805b 0x241205bc61d1155 0x11ac6a340c180c2 0x5c40e80c082ab)) (q (w 0xe447742018f8e 0x2562112c4cd0062 0x2b1410082250606 0x5c003816f005a) (w 0x187c06040178f8e 0x1f1c0d28016805b 0xddc4968204802f 0x2e6c13841a59af6))))) (q (q (q (q (w 0x89609f8bac8403 0x2052121c48f1b29 0x1312123c8130072 0x203a13cc3f70a7a) (w 0x13fc088816d10f6 0x1444464416d80da 0x42446c429d8a12 0x56c47d42e19026)) (q (w 0x2ec420c8e668607 0xd162b08a9b0be2 0xc0c340867b018d 0xeb64128302818f) (w 0xeb44008445120d 0xf841c943e3818e 0xdb433e82c107fa 0x94c2d483e31176))) (q (q (w 0x5bc1818017062a 0xdb434843e38c42 0x21cc310816f1176 0x12540d2444b87c6) (w 0x18840b783030d0e 0x112c1d583e310e6 0xa422041a5818e 0x15842aa8ca71796)) (q (w 0x88436443038b52 0x21cc036822182a6 0x37cc310816f0606 0x241c0d288230382) (w 0x31e1d68801018e 0x58412a807107a9 0x31e06388ec82c3 0x187c0b7863910a9)))) (q (q (q (w 0x121461f8c94834b 0xeb628d8017070a 0x44459182450e81 0x1f3c03e8d5b129a) (w 0xeb40e381cf048e 0xda406388e1193e 0x23ac337867b1912 0x16b400b81a50fe2)) (q (w 0x91633e8854834b 0x22ac33e88eb0d2e 0x254c64941a5834a 0x5bc31081a486d3) (w 0x19ec50d41a58606 0x187406043ad8fea 0x23bc470803907c7 0x11061d68ac50996))) (q (q (w 0x1102225cbf704f5 0x53a1d6c3ad1592 0x132c45680390c3a 0x53e0d28ac51156) (w 0xcf413d80430361 0x4bc56186a519c2 0x4bc5a9433d83be 0x338456887528883)) (q (w 0x7a44e7810506da 0x209433e8724889b 0x19dc2704491829e 0xc542b085a91832) (w 0x69431c8545002e 0x12440a783ad104a 0x3d42f48344829f 0xd162d48017062a))))))) (q (q (q (q (q (q (w 0x1fac3f8867d1431 0x12b4409414f829e 0xb5c24285e706ce 0xeac14085450d0e) (w 0x53c0d288630c72 0x187c0b783ad1832 0x254430444918c3a 0xc36186816e893b)) (q (w 0x4145f08bfd0409 0x28da102c4cb19c2 0x19bc39244918922 0x1ffa254c8250922) (w 0x12a624884a90cde 0x169401f805905e1 0x81c16183e707b2 0x17c40fd8c0d13b6))) (q (q (w 0x10642e58a010526 0x16a42b083ab0a8a 0x1ffc16b83ad1832 0x6943f2814f0922) (w 0x2a40de8704807f 0x1012178c46b0e76 0x289c0de82ad0a26 0xb5c24285a50e0a)) (q (w 0x108c2f885b90586 0x53c06387e5070a 0x30642ea8017034a 0xbc46524405875a) (w 0x30642ea803f080a 0xc543f285610b52 0xe140d283ab075a 0x53c00b84a9018e)))) (q (q (q (w 0x169415f8830807f 0x31c1d682d7070a 0x175400b814f0952 0x2a742658440857f) (w 0x6f40ee875715ee 0x31c1c283ab0152 0xfc1d6814f0952 0xc542b0873b0baa)) (q (w 0x6942d4846b002e 0xafe1d68c19057e 0xbc62d48a41007d 0x16e40fd827d1a81) (w 0xc542a184a70be2 0x5c25481a50a8a 0x16a42b082bf007e 0xafe17883ad1832))) (q (q (w 0x146c38d8a830fa1 0x2aa178caf70772 0x26416b82f1037a 0x31740cf83e7009e) (w 0x74c7328ccd03f6 0x129c1bd80030e4a 0x12440d28545062a 0x5c25480c7070a)) (q (w 0x1074211803f029e 0x17542d48561057e 0xfc41283ad1832 0x266102816e807f) (w 0xe9c0db40ab83ce 0x2a1c116414f8146 0x4040b8814f11b6 0x63c04688da833f))))) (q (q (q (q (w 0xb0c06141a5829e 0x21c20e9cc5d0be2 0x5c43a542059b3e 0x816102885c845b) (w 0xafe456835b1029 0x141c007c00f0b01 0x3a178c50d18de 0x9f412640138026)) (q (w 0x1074618833b0c6e 0x158413d8d0b05ee 0xcee00b83150582 0x16c40c8808b0925) (w 0x2d2c68741918006 0x74a1adcb591426 0x15844ed800f0526 0x16a42b0849c801f))) (q (q (w 0x22ac01c88ac83a7 0x13c2dc81b88527 0x9240aa805308d6 0x15742ab88550582) (w 0xc5426886750cf6 0x5bc01f8145002e 0x1d12027c5a9158a 0x5560608ac5098e)) (q (w 0x294433783610821 0x9741f286ef0832 0x159c1ec82070446 0x16a42b0816f181a) (w 0x28ba124c03f00da 0x12d432082b90576 0xd942c5824d096e 0x17042ff85d50aea)))) (q (q (q (w 0x60438d878f0492 0x219c0aa85a505ae 0x13c2638303115e 0x5c18a85610b52) (w 0x13e562816f007e 0x55645784c71159 0x74c2b38c870625 0xff419d8223109a)) (q (w 0x19dc0c0c2c10962 0x15842d483030cfa 0x5c18a873f11de 0x1a040b7804f158a) (w 0x604268404f809e 0xfc0a28017062a 0x15840278545158a 0x5bc33e85a90cee))) (q (q (w 0x604122816e8303 0xfc0a289e28303 0x74e0278545158a 0x9ca122cc4304e5) (w 0xb3416985f50826 0x1c844f98641178a 0x105c3b8876907b6 0x16f452186f70e5a)) (q (w 0x233c18a88910bf2 0xe145be8485039a 0x310c08b82368493 0x105c4d186e70c92) (w 0xed45a582cd05a6 0x1b3438f87710c82 0x254c5be82490d96 0x233c18a8891126e)))))) (q (q (q (q (q (w 0x154211bc1cd070a 0x1d942de8b4b0f02 0x233c24282370d86 0xc54448886b10c6) (w 0x15bc2228385039a 0x8de0278017007e 0x17542d28429007d 0x65a124c04f1832)) (q (w 0x1c443e5800f0802 0x2ca4191824905b2 0x21742b085a91832 0x51431c84d1046e) (w 0x5f42a28ac502de 0x194400b8315007e 0x22e2007c04f0302 0x11140c080b7816e))) (q (q (w 0x21c20cbc03f009e 0x3c0cb823780fe 0x19bc438400f83a6 0xfa0cbc8630c3a) (w 0x13c0cb81d3888a 0x60405b800f018e 0x3e00780c70cde 0x2de1f08d1d09a1)) (q (w 0x1a1c1fe8d7b04f5 0x6742c6826d1a62 0x8fc15b85e90bce 0x158460c80b70aee) (w 0x1514562803f028a 0x16b40b78181009e 0x74c027400f801e 0x22ac0768220816f)))) (q (q (q (w 0x1d2c03680b7101a 0x13c01f8181001e 0x54c1a584a2816f 0x1dac366897d0f22) (w 0x121452187710ece 0x13c27a81810e96 0xfc007880701da 0x279a007c0b710c6)) (q (w 0x2f2a05bc6d1022e 0x13c2a286870ac2 0x13e007816f0302 0x13c337885502dd) (w 0xda438b400f801e 0xc0402d8958809f 0x16e01f8145001e 0x16a42b080351819))) (q (q (w 0xb0c25a81ba806b 0x19bc2f885b903f6 0xc5406c82ff01aa 0x16c00b800f0602) (w 0x35660c85a90ac2 0x254c3108c931155 0x239437040d98d86 0x1884145834f007a)) (q (w 0x1c2c32083b513ba 0xe1464987bd0e42 0x3640dd822d0d7e 0xb0c25b84b504f6) (w 0x94c33e84950552 0x31c2f885b903f6 0x303433787cd0012 0x35406980130b96))))) (q (q (q (q (w 0xc0401f80170ade 0x158460c85d5001e 0x131c399805b0b52 0x1cca004c00f00b6) (w 0x3c33785f11832 0x16c004827d098e 0x2644163826e8013 0x18243998029039a)) (q (w 0x125424c827b0436 0x5c0638a6d044e 0x131c2008589068a 0x16a42b0803f028a) (w 0x3d4007830100b6 0x3c33e86bf0012 0x1d6c0eb8068818f 0x1b2c0a6815101e6))) (q (q (w 0xc740db8709037a 0x30c426283410222 0xa1431780c70e9e 0x89c15e846f08e2) (w 0xd453685890b9a 0x3400484190802 0xc040a285610b52 0x131c01f8017001e)) (q (w 0x3a004cac500b6 0x3c00489a90c3e 0x298c4948bce8013 0x5e30e88e2801f) (w 0x176a01ac22f066d 0xdb40b7403f86fe 0x31e30e887080b7 0x21c2069c9f11415)))) (q (q (q (w 0x2b3a06ac07f0cfa 0x3661b682f5071e 0x354079c61910dd 0x6060978c4a81eb) (w 0x5ba07ac0f510c5 0x150425d419d8d5e 0x35430d886e83a7 0x86e1e8886e83f7)) (q (w 0x1e6a110c1cd0fc9 0x2fac312422d86d2 0x1544e9424990de 0x4d44cd89c90986) (w 0x9364c28a4280ab 0x2192136c51908ed 0x4140b7427382b6 0xae6495816e84fb))) (q (q (w 0x132c41c81610715 0x201c3e287e5025e 0x6f40e381cf039a 0x35442e8009104e) (w 0xb0629e8d9482c3 0xd9a161c2f702dd 0x29f40b742f78916 0x33ac309830a85ff)) (q (w 0x17ac305864e8607 0x134c18183a90d0a 0xcde33f86e28607 0x221c1e4433b894a) (w 0x44418b837d12ce 0x146c65a84cf0cb2 0x188c0ef833b0cfe 0xcee1f9836f094a))))))))) (q (q (q (q (q (q (q (q (w 0x35c08d8cb5066d 0x1e9c53584a50676 0x18943cd89531262 0xcdc33988ec866f) (w 0x11241f943378c32 0x2b3219bc33707a2 0xd8a19dc3ed0b36 0x25941738a910356)) (q (w 0x64c4d884d285cf 0x23a430d816f06ee 0x17940ba83230cf6 0xc0a1a0c1e502fa) (w 0xacc4db83430ba2 0x6a43c280c30092 0xf844d881ab02e6 0x5bc1bb85e1032a))) (q (q (w 0x7940be85e505ce 0x155c33d808f1076 0x52e33d814a832b 0x127c29380710569) (w 0x17940f2883b020a 0x416052837702fa 0x17b423980070151 0x134c34e83f9027e)) (q (w 0x65446480a5020a 0x156c2ab814b02de 0x794338867f0cf6 0x27c09f81b9014b) (w 0x79429783230d3a 0x155c63a84d28153 0x2a40f280a50cf6 0x2961a0809f02de)))) (q (q (q (w 0x294054c3e10a4d 0x5f42f2816f06ee 0x29633d88e90c36 0x1b340038cd51129) (w 0x1fc402c8c450f4e 0x2a406f89b10f0a 0x25418083770bc2 0x19ec47489ed11c6)) (q (w 0x113c00988df011e 0x14cc294852f11da 0x29411c85450a26 0x1e0f2817d0bca) (w 0x22542c8833b11c5 0x29fc02980510b72 0x26c404981b70fe2 0xddc0548193013e))) (q (q (w 0x18b411c883b02de 0x237c33d88e90ce2 0x5d44e5860f0646 0x1794052855f089e) (w 0x186c00381e502fa 0x3302003c67b11d2 0xdcc0b740518e96 0x296108816e8127)) (q (w 0x5ba054c30b02dd 0xdac0b74105861e 0x5d6188816e8297 0x5ba0cac31302dd) (w 0x4040b741098212 0x3fe07f816e8203 0x5ba083c10702dd 0xbd40b741ab85e6))))) (q (q (q (q (w 0x84610c816e836f 0x5ba10cc21f02dd 0xddc0b7421f8446 0x8e61ba816e8447) (w 0x5ba159ca6902dd 0x2a1c0b742b59b26 0xbce50a816e85cf 0x5ba17acad102dd)) (q (w 0x66c0b74303963a 0xc2e503816e8337 0x5ba187caab02dd 0x2bd40b74311960a) (w 0xcee330816e8627 0x5ba1a0cadd02dd 0x2cd40b7434395c2 0xd2e594816e868b))) (q (q (w 0x5ba1a7c86102dd 0x2ccc0b7436196ce 0xd965ae816e86c7 0x5ba1b4cb5702dd) (w 0x30b40b7436b962a 0xdbe624816e86db 0x5ba1b9c7b102dd 0x33840b743759566)) (q (w 0xdee5f0816e86ef 0x5ba1c5cb0102dd 0x23040b7438f9a5a 0xeb66de816e8753) (w 0x5ba1f9cca702dd 0x36a40b7440191b6 0x104653b816e880b 0x5ba20ecac702dd)))) (q (q (q (w 0xc0404a44239b9e 0xc063a3816e812b 0x5ba214c64702dd 0x36c0b7438d871a) (w 0x11162aa816e81b7 0x5ba09cc13902dd 0xe4c0b743e187c2 0xc26184816e8727)) (q (w 0x5ba0abc15702dd 0x11940b741af835e 0x113e3b9816e8893 0x5ba107c20f02dd) (w 0xb840b74397872e 0x2f605e816e85c3 0x5ba19ec33d02dd 0x67c0b7444d889a))) (q (q (w 0x6960d2816e833f 0x5ba232cc1b02dd 0x2447140d981b2 0x19ac4c9416f91d2) (w 0x4f409b875888d7 0x11c652f88be88df 0xe2418e893f0b75 0x82610582090632)) (q (w 0x82e11882cd1321 0x3bc03183dd08e1 0x2cb42098bc91346 0x14742cb893712a6) (w 0x175c2428c950a2e 0x17f46a688288633 0x1d943c583b51126 0xb4c28e83190e2e)))))) (q (q (q (q (q (w 0x7341058925192a 0x12141c285d70b2e 0xc663b688ee8417 0x93a18ecabb0eb1) (w 0x59c1968abb04c2 0xf7634088f684c3 0x2cda18cc8ef0632 0xd0c2b34413938e)) (q (w 0x6940a782e688e3 0x137421f87c2829f 0xd541be82b8834b 0x10fe16b8b250772) (w 0x22aa239c38509dd 0x652239c473066e 0xe400e4477820e 0x124609a82b4803b))) (q (q (w 0x207a249c1f306f5 0x3f434644958ebe 0x25d20b1c16302ce 0x3f420d449d8c3a) (w 0x133465c40fd8206 0x277433a88fa8837 0x8bc12d86e9126e 0x23c416a841b112e)) (q (w 0x106e43280590012 0x167c20d83191159 0x1ec34688650fa2 0x2447888ef004a) (w 0x25641074005800a 0x15140028003197a 0xc6613e82b4800b 0xafe4568357057e)))) (q (q (q (w 0xcbc17d81e10639 0xafc215837d0656 0x175c1628897085e 0x23e447d859905ae) (w 0xf74456867b0cea 0x133400488f110ca 0x133441f88f7000a 0xe140d1400591ee)) (q (w 0xc7633788fa857f 0x23c40e38357857e 0x84420e43dd8012 0x23dc1ee841b902a) (w 0x106a1eec00511de 0x1447783dd09ea 0x110c47c88ad0c42 0xb6c0e7892487bb))) (q (q (w 0xf761ee88de8837 0x327a215c83f11ed 0x10ac0a2849f8c42 0x10bc4d2442b91ee) (w 0x83e0d58107041e 0x83c1a7842f0569 0x83e1ee88970856 0x83c221867d11f1)) (q (w 0xbdc40a420f91ee 0x7743e882d503aa 0x77c456820f10ca 0x23ea17bc00511de) (w 0x8bc2eb88970faa 0x1e441a38c8f044e 0x1aec38d871d1412 0x20540ef88ad06aa))))) (q (q (q (q (w 0x24478859f03aa 0x121c107886500d6 0x1447781dd0fa2 0x175c18e434f91ee) (w 0x23c438e8791191e 0x225a1eec8650012 0xd1c103822f0566 0x11ea1a3c86504ba)) (q (w 0x2c4303843b055e 0x29ac35a87970166 0xcd41a683470dde 0xf7462d83bb059e) (w 0x219416a800911e2 0x13d40d142af91f2 0xaba19ac8df06fa 0x167c0358487069e))) (q (q (w 0x23bc47b800911e2 0x6f41078865000a 0x75440a81df115a 0xabe17b81dd0fa2) (w 0xcba17bc5d7191d 0x1e5c1be8a6b1916 0x175c647841b025a 0x1ac47b800911e2)) (q (w 0x23bc243820f10ca 0x337c3ac4347800a 0x144c0af81030de6 0x282c17c868d102a) (w 0xcac0fe832f087e 0x1e2c1be872112a6 0x323c492812d0f2e 0xd1c3e884850bae)))) (q (q (q (w 0x14477800911e2 0x23dc10782af10ca 0x40e107886505ae 0x1f44096849f02c5) (w 0x40c0e381cf102a 0xabc00288ef028a 0x40e47b831d11ee 0x23da0b1cd130f15)) (q (w 0x225c1178851063a 0x23dc00488f10206 0x167c019820f10ca 0x219447b800911e2) (w 0xcd41ce4033841e 0x6ac47d8815038e 0x24478866f071e 0x23dc019800511de))) (q (q (w 0x23c2081c44311f2 0x23e447b800906ae 0x23bc08188970886 0x23bc0e384f5000a) (w 0x277418e4005800a 0x81c01a86e9126e 0x110c47c8033083a 0x244788865045e)) (q (w 0x83c081889711ee 0x205400288de8067 0x19f445640058066 0x23e2002c8f7000a) (w 0x1122002c0050886 0x16cc002403386fa 0x3a62d380e88207 0x1bb20fec2cb1b8d))))))) (q (q (q (q (q (q (w 0x14c44e420f89da 0x11d40f2855e80a7 0x14dc16042af8f8a 0xbe62428c948583) (w 0x25c219acb891289 0x219c3f28485039a 0xf4443784c70996 0x188415c434790ca)) (q (w 0x21921abc863069f 0xe76431801d0282 0x2afc2b980410469 0x8d60e682f88083) (w 0x1ddc2eb886b0081 0x10618a8a0b0f6e 0xb0458b80fd100d 0x25c40de81c717da))) (q (q (w 0x15420d84850f8a 0x15bc413867b10ce 0x3f61e8886f0bae 0xa14160c2190565) (w 0x188417cc3130616 0xf7643188270666 0xd1c6ab80fd0fc9 0x104166867b10ce)) (q (w 0xe741ab837d07ba 0x1c8443283d110de 0x3d442e8a0b0f7a 0x1fc431801d10e2) (w 0xdf40a0834e8083 0xb4c2ff82910766 0x1c8443285d70082 0x282c3dc87910f7a)))) (q (q (q (w 0x218c00e80f510ba 0xa441d9404180fe 0x2aa07ec2d30bfe 0x13d43c188071a9a) (w 0xec42fd854f0c02 0x219c71287c51062 0x74432886b0cf6 0x3f607e887110c6)) (q (w 0x3f42fe84851c69 0x188404c40fd90e2 0x19ec4338c69100e 0xecc1da8757037a) (w 0x219443887e501fa 0x2663908863003a 0x21ba07ec5d70469 0x1fc43883d10cf6))) (q (q (w 0x8d407e8866846b 0x27a44ea82310132 0x1e444c2804110b6 0x282c3de87b90f76) (w 0xf4443785d70ca2 0x10603f80f510ba 0x106020856f1185 0x2666ef8531073d)) (q (w 0x3f61e8819710dd 0x31a020c04110e6 0x2410d40c78ce2 0x22c0848198832f) (w 0x21a400480f28463 0x1be2020c8630082 0x11e42fe4347890a 0xe76264899a86af))))) (q (q (q (q (w 0xec6038813302bd 0x17dc00c80af00dd 0xf6c35584a3117e 0x1a6437d84f11696) (w 0x20c42e2828d19da 0x26143c88233068e 0x1e8c4be89c714a2 0x9243ce879b0f4a)) (q (w 0x165c42f886b10de 0x218c24288690bae 0x300c6318d948033 0x1f9440384cb081e) (w 0xafc0b081cd038e 0x1bf423d8ba3085a 0x2174431885f10d6 0x1be11b863901aa))) (q (q (w 0xb4c1488e711061 0x21742eb859700de 0x20dc3c5406f81aa 0x27a403785fd015f) (w 0x216c00c80d510ba 0x21a42eb85970ca2 0x8843014019890a 0xae439b83530996)) (q (w 0x209c14382d31b62 0x271c06a885d0282 0x582037c5fd0f16 0xf6c5a584a301be) (w 0x1bf44d18ba30443 0x1e544be898500de 0x217c43585fd0f1a 0x1be43184850b2e)))) (q (q (q (w 0xd3a02ac4cb00a9 0x1bf45d181a306fa 0x734431885f10d6 0x20c2124c0d510ba) (w 0x924169829118aa 0x1bc02a87e5039a 0x175c2cb80d510ba 0x6600c814110d2)) (q (w 0x218c28b851d01e6 0xf5c20140558a26 0x27a2037c4c71532 0x20dc124c37d0e6e) (w 0xb4e2eb8651138e 0x32143e281e50e0d 0x1bc6ca82d30f16 0x175c2cb851308a6))) (q (q (w 0x35442e84c710d2 0x157c295824285a7 0x144c29181e509ae 0x1a643b08867094a) (w 0x18142fe87c5051a 0x219c263886b190a 0x2ba121c0d510ba 0x19443c589c70492)) (q (w 0x35442e84c70bae 0x321415782428493 0x131c42e82d30492 0x154433821b01aa) (w 0x175c2cb80410a26 0xed202ac19710d2 0x6f40f7867b040a 0x7be06a885d0abe)))))) (q (q (q (q (q (w 0x123c246806f1b29 0x217464287c503de 0x186443780d5098e 0x1ef43dc87210f22) (w 0x175c2cb88630cae 0x7ec1b1406f90d2 0xe241c0885b10ba 0x13c4110406f80de)) (q (w 0x25f43c8898519da 0x1f5c3da87b90f76 0x35411b885d0c72 0x121428b851d0436) (w 0x218c42f806f10ce 0x21a42eb85970a26 0xb34057883080df 0x165c06a885d070e))) (q (q (w 0x218c07981ef8bae 0xabc30240f390d2 0x217412482cd190a 0x144c10d80d5098e) (w 0x219c43485d70b2e 0x65c037805501e6 0xb3430240558082 0x201c097809880df)) (q (w 0x154c3f281bd038e 0x1214315854504fe 0x21bc62287a5130a 0x3d442e82370cde) (w 0x144c02a8873032e 0x149204cc8270082 0x21ac04c84e909e2 0x154252804110be)))) (q (q (q (w 0x271c5f7404190c6 0x19bc4378c450f36 0x154439819710d2 0x219a020c2370082) (w 0x1544398041018e 0x106431827310c6 0x131202ac21f02e9 0x6204cc4990276)) (q (w 0x144c28b87d703de 0x21a442e8a0b0bae 0x3114437800901aa 0x1d943b489530f3e) (w 0x66431801d10ca 0xe3c0b082bf10b5 0x2443484e704fa 0x216a063c0d510ba))) (q (q (w 0x71c15f81a30066 0x10427380c7100e 0x21cc438823510ce 0x74432874301fa) (w 0x24434886300fe 0xce10d80d510ba 0x1d9400c89530b7d 0x1fc02084e71486)) (q (w 0x2443480fd10e6 0x217401987e5039a 0x8d4433821b01aa 0xce53381748033) (w 0x14742a3806f1345 0x1be31780d88083 0x5ba03fc67b0495 0x246c840c78c42))))) (q (q (q (q (w 0x164c21140d58f86 0xc3206cc5a70032 0xc22079c2c30d1e 0x1c12340f58a16) (w 0x4640a887cf037e 0x1e9c366811b00da 0x19fc01c88ab08aa 0xe416b88aa81fb)) (q (w 0x11cc35c41198cfe 0x1c2c2d3831b02f2 0x54601c84550f4e 0x117426d89350829) (w 0x19c410688ed0042 0x60c0bf835906a2 0x8a418b83b30da2 0xc54448825d04b6))) (q (q (w 0x1e7c3cd85a711ca 0x29443d38a6b0e42 0xe445584550f4a 0x54408f811d0cfe) (w 0xe400382470232 0x842ac87ce8043 0x1e9c53585a70c46 0x1e8c3c887a514a2)) (q (w 0x1d72010c03908aa 0x47e1c2811d8ce2 0x54633f80391156 0x1b441ac82291a71) (w 0x25436f86d903a2 0x19402f820d0d26 0xee41d9802100d6 0x3f408c81511afe)))) (q (q (q (w 0x1e9c390870b14d6 0xc5444885a708aa 0xe445588e50a8a 0x11dc06b40218cfe) (w 0x2544f28211088a 0xecc1a6867111da 0x1e6c2a285ab08e6 0x22ac31287a70e42)) (q (w 0x47202fc67f0072 0x6402f86b9106e 0x47c312879b0042 0x17e33f80391156) (w 0x8441f9802904dd 0x1ae42d58095088a 0xb1c33888ed09be 0x18943cd854500be))) (q (q (w 0xe401080190b42 0x17e0ee800a8043 0x1964c3820d0291 0x6204ac0d70229) (w 0x18740b740fd880a 0x13cc1e78820822b 0x47652588948233 0x47e476803911f5)) (q (w 0xcaa0a4c6191129 0xbfc10c846f1b62 0x54641e81ab0566 0x6fc076811113dd) (w 0x88c18582470626 0xa4c16b8151069a 0x54641e88df0cfa 0x586004818d11e1)))))))) (q (q (q (q (q (q (w 0x1b220bfc2110031 0xefc0a985711c86 0xb5c2cc806d021e 0x5443f94153839a) (w 0x256400c8623000a 0x640b0831c82a3 0x54444b867d115a 0x586230865682a3)) (q (w 0xdac15c813704f5 0x65e33d88ee8307 0x20fa027c5d7009d 0x188c002854509a2) (w 0x34a20a8c19702a2 0x16cc47b41978912 0x74613780188347 0x5a410f83c70329))) (q (q (w 0x18740ab41ef820e 0x7bc17a868f03f7 0x186448141ef91c2 0x652108c4cb040b) (w 0x41c347821b843e 0x8d6083821a8443 0x88411bc61702ad 0x40c0f784cb1206)) (q (w 0x88630b88e883df 0x1a0433f87e702ad 0x55a0f7c1ef0487 0x19fc264837704ee) (w 0x1e1c124c68103ea 0xdda12dc1ef0206 0x240c26580bd078e 0x7bc124876f04b6)))) (q (q (q (w 0x144c3d041ef8206 0x1d467787d30032 0x77c099816700e2 0x23f42c989070bae) (w 0x242658a410cee 0x238408181ef040a 0x96e34782368493 0x33ba12ec6110619)) (q (w 0x132409981670a5e 0x40c0f7824903ea 0x7d6309830c83df 0x92607f82c30209) (w 0x6e2137c38d0571 0x9ce04f800b0782 0x9ca13bc1df1a95 0x3fc079427383e2))) (q (q (w 0x1d3c2b180a881e7 0x6c425781b70692 0x27c13983c1118e 0x4cc03881670016) (w 0x3cc347823504f6 0xe4a005c88103e2 0x2c3c59f428d84fa 0xa3409983b102be)) (q (w 0x81c22a87a714d6 0x6413e81e9083a 0x30945b541e98d1e 0x1c3428e8a6b14a2) (w 0x15e43a487a70f4a 0x2252146c48508aa 0x714035828d06c6 0x239401b87cf161e))))) (q (q (q (q (w 0x2c2898cd2851b 0x11543d2898504e6 0x121409980190a8a 0xf0c4768813051a) (w 0x18640f48019028a 0x40c0f7861702ae 0xdd410d827a83d3 0x55c079868f03d2)) (q (w 0x1a3c06c86190c2e 0x55c339861702ae 0x87415341e98c2e 0x31ec05285cd0682) (w 0x34235868f001a 0x7a60f482370437 0x151431c88430d05 0x55a10ec10303de))) (q (q (w 0x11ea10dc21d0436 0xa9405985df010e 0xb640e2806b17ce 0x6940154087890a) (w 0xec4038800b013e 0x1e446b880870fb2 0x1d943b586b712a6 0x2d0c2a5842d0ee2)) (q (w 0x18e42a285130a7a 0x207c242834503be 0x2c404e872c8017 0x175c2ef86b707ea) (w 0x2fd44fb87710bba 0xb640e2806b0aa6 0x13d400582730fb2 0x4cc01b8545103e)))) (q (q (q (w 0x7bc0f48103090a 0x2d0c5c78c508017 0x10a402181b90a7a 0x2c13e839704ee) (w 0x235409981df008a 0x213c10d801901e6 0x40c47482351242 0xcfc0ab400b83d2)) (q (w 0x2e0f4800b0057 0x7a4005868f0055 0xae09a83128017 0x21e094813311a9) (w 0x7c41bb837b0895 0xbac0bd409d8996 0x259419e81b118f6 0xa5c309849708ca))) (q (q (w 0x9ec09981670086 0x11340a283e906ee 0x27400484cb03be 0x2740838180813b) (w 0x40c10d800b0996 0x2c33b833e8017 0x19441d5897503d2 0x1302005c1e90016)) (q (w 0x4cc0b2804903ea 0x18e4345409d800a 0x2c44584817481e7 0x131402b808d0c26) (w 0x6e41fc8121073e 0x3164038809f0f86 0x207c3ec84e50646 0xa040de81c7039e)))))) (q (q (q (q (w 0x18ac09988b7028a 0xb5c1be8b4080af 0x27c00c80450372 0x13c4480412198b2) (w 0x106c07c8e2909d2 0x323c35a879481f3 0x19b404d85d50162 0x1ac07c837d0372)) (q (w 0x12143288019008a 0x4843ec8dd105b6 0x244c45b81450786 0x15c31584850266) (w 0x23a429f80f302ae 0x1404e84c91206 0x156400c40458016 0xdbc4f987911186))) (q (q (w 0x1da43b583fd14d6 0x184c2a984c50ee2 0x207c18687d909ea 0x4cc02281d503ba) (w 0x3cc0ab8057090a 0x132448188e90a7e 0x1160058005013a 0x15e347833f123d)) (q (w 0x77c13d84cf17f9 0x8d405e800b094a 0x27633c86770137 0x2ff2058c83f0031) (w 0xa1409580a70f12 0x8d410c839704f6 0xc340db82c303fe 0x9ea053c1df032a)))) (q (w 0x2f65fe8169004e 0x10c1cb80f71a15 0x8d413d812b02be 0x26c33e80bd0c4e) (w 0x77c18682c3014e 0x7fc12e800b094a 0x21c09d032a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555024665588318212),(2,117658012811350),(3,1139534411320139860),(4,2040039),(5,106113140441140),(6,163),(7,3579082704007037354001),(9,14631420108),(10,702641815212294172),(11,15436062822),(12,1376296),(13,56831149707677812535844767440579002384),(14,8322211925),(15,436875554885640197),(16,9335065928869056536631),(17,6235476935654773530676),(21,968374536943902772),(22,138555175993397),(23,1613965),(24,136901479833684),(25,841856052795360005665344487476),(26,10920936398135492943908),(28,16979255381),(29,31435650401707508222795784),(30,1261029338288168967),(31,14352044306644888641580),(32,275381894395271001202869048054582712822321811342966828),(33,869298092444385332),(34,5172628524015820398903995317010484),(37,136353804124245),(39,1445725306287038519),(40,475416127657131489626027114516),(41,896320791733747847),(42,846774596413726772),(43,1116998823144521780),(45,106115556941876),(47,8264934064328472141959),(48,138555177050236),(50,3568500369119495685656052648375407914512433158),(52,79170474549257),(55,1139516821147459636),(63,139103321391157),(65,1121515618656059445),(67,9150553418602596302968),(68,386605299501656585157741767432309592686596),(73,103915459944500),(74,117657945710616),(75,14094429491474046320702),(76,999917328065290387),(82,95119098552372),(84,103366039732276),(85,75263565078111625100664884),(86,113260906021007),(87,202868418994238),(88,16711876648),(90,8486204919017993052181),(91,3122248618485311190618611559118967102001831954),(92,16912121909),(93,8782540869556344792471200375939080),(94,7969736621752241520786),(96,138555176222816),(99,8053899317),(100,1585335794820947993),(102,9408825870374608806038),(103,16644751480),(104,628940642424331268322118254734),(105,4685936918816468205648),(106,981897982155620454),(107,139102583455768),(108,103362214043700),(109,9335070434673411792948),(110,139104865665144),(115,1842030526073356337),(116,2576165633193382391273614012031001),(121,136354475802749),(122,626468994840534777035561926708),(125,8523395679932774629508),(126,103366374359080),(127,84122639949876),(128,86321663205428),(129,14362550358),(130,97867541938228),(131,84122639835188),(132,86321663090740),(134,4685936901222134415401),(135,3578983638010448519188),(138,8389591142),(140,138548934877277),(142,819740900598718518),(143,139654957023358),(145,25994340335139282386731012),(146,16912425044),(156,1139508573870653492),(163,1477224662806372377),(164,12214804534),(165,106115557072948),(167,5172564143276018026594486747013172),(168,139104932773974),(169,3800466164084902141972),(170,9187455935386055524416),(171,138548733771828),(172,11806479192865823432745),(173,712789),(174,15503646772),(176,4685968450061844742206),(177,1661888742619406374),(182,4381532852078096414519323231780889),(183,8053899348),(186,846774597487591476),(187,13577375654783446548521),(188,463918594066292758),(191,11073388584),(193,104465886642228),(194,463918594066292761),(195,7647099845561589250858339072081968),(198,572013781887410217),(200,544756791260619565993779429509),(202,103365100077108),(203,1657384043480096785),(205,97868145918004),(206,103366039478324),(207,631416521395998294261552521268),(209,16644751446),(211,68007870329103000978653317),(213,12282388532),(214,846844683086724166980513103897),(215,7342628389138921070644),(219,12550823988),(232,1044931881580167208),(233,9408771827179080302737),(245,139104932053076),(246,66498041319243261519470732),(252,2576128490155799620174094440783916),(253,138548733452340),(254,13577272069241694445609),(256,53171695959888906963146080612969259040),(257,1148536114761842854),(258,136354475016277),(260,51510160965148391471071185977613787161),(261,2576128494085509465159893655134233),(262,1823994134176776196),(263,2150175606465101724096830399414301),(264,8265118744348786950229),(265,3579082717201176887313),(267,7181353014),(268,11611185204),(271,11074052148),(272,16644022356),(273,139100905775156),(274,1040450275608510599),(278,1697926885889548343),(280,66497856775238581174181940),(281,13208364209916567019527),(283,138548733747252),(284,139100905906228),(289,123708011388980),(290,51510100117918069358780894998945906716),(291,139102583488540),(292,90170222338100),(293,16643981365),(294,235851754471456),(295,1035923583082487942),(296,1035932929870848134),(298,65287897924442826694860933),(299,140204443336757),(300,84122572824711),(301,869298642199978036),(303,1148555359906676919),(304,4726370955357657052963518199046294),(310,1585320400987480096),(311,869295344269312052),(312,122113314269300151913193504),(316,1040449725517127830),(317,9798992004),(318,86321931657268),(319,544988887400325145),(320,12886237208),(321,3579082699059235029000),(322,102266259734690),(324,96725429056282854917668884),(327,139104931708992),(329,139102583783488),(331,8486475169637499846793),(333,33249260505569135985737753),(334,1139532215585316948),(336,3579082704007507157012),(337,2398346968101818671124),(341,1396185707164606511),(342,702645111263600673),(345,103366375276596),(346,100615381483572),(348,104465886789684),(352,103366375350324),(354,38387453524891682856165417),(356,11806488200064071442464),(359,11806208965891655467037),(368,671110017394835484),(371,851275997957562420),(372,864788446912544809),(375,29319845686869884097708052),(376,123709890871453),(377,100616321007668),(378,103363288014900),(379,111225861345971597763682345),(380,9334890271443910836276),(382,11806479192864883712025),(383,103366375022644),(384,1067465274826399796),(385,140200014716980),(387,1860056471602651158),(388,1139534963693428788),(389,1139514621251829812),(390,103366039601204),(391,74960337616120477553459252),(392,9408663730892552978484),(393,100617059221556),(396,824245053740466228),(399,108206203155103788065808425),(400,4685968447862754230310),(401,139102919516317),(402,8191322751510859112615),(410,4685936901222134415392),(411,76473081355648604629033015),(412,15385156547615750807578),(413,97866468073524),(415,16644022392),(416,124807187562548),(417,124805576818740),(421,118208037281844),(427,1657385143260479567),(429,32156158269903500777275019645563742640222649917458),(432,1139516820879081524),(433,118210453495860),(434,869298640253255708),(435,4612122911576070422557),(436,1139542110049198132),(437,104465886666804),(438,100616925061172),(440,4464580457792821952520),(441,97867072053300),(442,689132665597231156),(453,100615582687284),(454,869299743725207604),(456,9408807865323961450646),(457,103364026220596),(459,869299742315806772),(460,4685936913316963606553),(462,8302034750498168823961),(463,140200551743650),(468,100616455241780),(470,5608481308422950846488),(478,1040432131183157383),(479,1771072099553707761684),(485,1013423726082072711),(486,1540300897656692758),(489,1121520014555553928),(490,950348591616016516),(496,86321663098932),(497,138555175993429),(498,13691822212),(503,16643711061),(509,17047683198),(511,126458200178887),(512,9408623198495906701364),(513,126457663250566),(515,96718751479049958212427805),(516,12282257558),(518,45640528773177699329056788),(520,6420205617060791918644),(521,15237479035874883067945),(523,15053020595190753755202),(526,1139500876215558196),(527,1441187618913198097),(528,932334193106534532),(530,4685936901221664497689),(531,1585336894333091919),(536,1477237858623922246),(538,99143871189497900087951409),(542,139654621560897),(544,972895730905170073),(551,138546787024920),(552,1860056469454905382),(555,1657381843852976176),(556,108211847831768195266109472),(559,257520847020746148896355549192),(561,126457864577158),(562,106114818875444),(564,1657385142521823273),(566,15436669071),(568,1062977066415325236),(573,4575283464424686731308),(574,12986944728737727643665),(575,1585320400316006429),(584,968374535467466804),(585,8302007694811181654068),(586,16644276252),(589,4685936901222134317088),(590,69277286309952),(597,5172633488774476053746941877870742),(605,8191286718314249896081),(606,138555109081173),(625,74959046177398833338679416),(626,1148557006959247517),(629,1010196854899879905402200621122),(638,10920936392636995239961),(642,1130507972356915350),(658,311992929939422362203222278210),(659,66497856761722834489753684),(684,111233277801860073661997073),(702,131407277514886),(703,140200551833772),(705,7674638256168252833927),(706,1333091880732508185),(711,105016045478050),(729,14362288214),(730,1035920281392980052),(734,123622995615119366364069913),(738,37782953658532082238308398),(739,31435023104301719850483720),(740,1135012671898640540),(757,999917328870719671),(759,131407076245678),(763,14942245541958624911366),(793,1035927981531652233),(794,1017933926738911410),(798,1261038133911388167),(800,11806488200064608370720),(802,126454038601752),(809,16643981399),(810,83023128240212),(813,38387453349227657217417241),(814,2109610787560103620623638798213128),(817,869298643609600052),(820,1013428127484100761),(839,139101174472756),(841,1787965337157812228),(845,1035897739793850452),(847,29319845686869884097691656),(849,257506036793998641153001570312),(851,1445714860993806384),(852,15200680120022714261529),(854,3318029),(857,3481873),(860,139103657705574),(862,15436030054),(863,12885426229),(864,37480722203628425615786028),(866,3579051193653321211912),(867,3449113),(870,3547417),(873,58337201673477412225163406),(874,3547421),(875,3568500365629460897857599763771208290642575366),(877,139103657795686),(878,3579082697409967587336),(881,139103255052384),(882,8117436690524915531916),(885,13023869716791220813832),(888,13614165527149926465544),(890,120411020517526),(893,1819512527466643500),(894,1842030525603495980),(895,3547445),(896,139104931545141),(897,36573843402994766265679897),(898,4058720581118245281824),(901,3547447),(906,9408825870374407446678),(912,3547457),(913,3318085),(914,16913186940),(915,3318109),(916,11806488200064608182289),(917,17046683773),(921,15033172021),(922,10921224649951651635225),(923,7261652348774667935541383610040423),(927,15033172055),(930,15033409632),(932,66526963810336),(933,864776896871931929),(934,16913186901),(936,10200981528),(938,118209782145156),(943,10469974044),(945,684627416702812184),(951,1008886589873487968),(954,13577299091387939422253),(955,3449191),(956,138553498271829),(963,15033376864),(968,3481969),(969,657604719426961424),(972,3925099952609621029030692009547774545323360284),(981,4422080338314117699579800034803847),(982,2629929),(983,10330613552982870114321),(992,702640713217089569),(996,17046683701),(1003,1720444884026400827),(1008,210021687222375),(1009,4685936901222000156720),(1011,2031741),(1020,7932955736241568268441),(1021,12101532530699741241369),(1025,3837359667077674434568),(1026,1116971880478351369),(1045,136901479268376),(1046,7464798320405253933122178592931872),(1047,4464580475937247166496),(1048,1657385142991986736),(1050,122113314174702019078783005),(1051,227057674805310),(1052,1035946675980648595),(1055,16711876777),(1057,136903627448473),(1062,127558516768917),(1067,1148536116573946006),(1078,1441187619047702569),(1096,1491011),(1097,1585320401322909721),(1107,1148524020133838998),(1114,1639378441399312428),(1122,126456722956352),(1125,14647012062339038109700),(1126,1261089810957910024),(1127,4685909893919564873760),(1129,8486204919017993150497),(1130,1116972980930379896),(1134,1139540462862303411),(1139,1657385142991847469),(1146,227057674805342),(1162,122603667464224),(1175,544971293066600480),(1176,3383639),(1177,116011228913814),(1179,3383607),(1185,138551350698048),(1187,1130522268155822230),(1189,122113314174702019414515744),(1191,1148536666665402521),(1193,3383679),(1194,2515281262251981731506388558430236),(1195,84122774044756),(1199,837764099563708551),(1200,136897519943744),(1202,106115691282594),(1204,140204443664448),(1205,136897654390848),(1207,10330361346456203501573),(1208,4685936918816468107296),(1209,13577348634285194215472),(1212,140200014823574),(1213,140200014921878),(1214,3416405),(1215,13023838211936606199833),(1216,3579091739247999762464),(1218,3514721),(1220,15238595941778422620192),(1221,1121520016703504534),(1222,12986944727088997072925),(1223,7969700589106596290695),(1226,53171269989667405922270528087676682269),(1228,124828343131208804029096006),(1229,8191327264458147291289),(1230,1697913690206429209),(1231,202317321011297),(1236,16912449589),(1237,59848580340445931772117127),(1238,1860056472005124151),(1240,689132662241525788),(1242,4686017987458655330359),(1243,105015844151461),(1244,29319845709414273399390228),(1249,4464580475937112850464),(1251,3383655),(1258,4685941425714630213670),(1259,136904768757913),(1264,136897654063168),(1267,1002816059063645395572853194758),(1269,131407076188334),(1270,69825901346903),(1273,3449161),(1274,31435650401719606072344584),(1280,1139538264241840292),(1284,3449129),(1285,210015244574814),(1286,720660062951104521),(1288,886420382019098321365909422143),(1289,10330424401798990340103),(1294,1535784652907249672),(1296,13023815693936053395461),(1297,2629913),(1300,106115154362518),(1302,945851479941213921694813511790),(1304,1477237308465479748),(1308,71333560125763489279221905),(1311,76473708738658527365038268),(1312,136904768675993),(1313,193520556802080),(1314,999917878962077875),(1320,3514697),(1322,31435023104310517017395208),(1323,3578983638010448625672),(1325,12885893184),(1329,10330613552982870097937),(1333,3547433),(1336,1477234008789426184),(1337,1477234008789426201),(1348,33249445004549917436936224),(1349,32644834489262066062721056),(1350,76473782453554685089693853),(1354,9408965499558397722799),(1355,1261030437799796758),(1360,67707446749699107198189704),(1363,9150553435095270719608),(1366,61151627840759840220136887035445510176),(1370,69521019978091384634785926),(1372,1612380483202383975),(1377,972865490711134341),(1386,2064505),(1388,126452360929364),(1393,9408852906269715513494),(1396,824256598411124871),(1397,1040432131183132807),(1399,13208364209916567281702),(1405,9408852906269715611798),(1411,66497856797758229383905413),(1416,6494006103054195196039),(1417,85772108734599),(1423,138004548583588),(1424,8782540868951955669640180626825224),(1426,1441187618913329184),(1429,9150454357554480742416),(1430,1396149973036507155),(1432,118210453495986),(1436,12987079838376621940768),(1441,1117015317564457080),(1442,14942159953224739758086),(1445,1585320400853245984),(1450,1117010915222388856),(1452,10330559509787811454981),(1456,1135029716073300092),(1457,475422778704764485921533329460),(1460,168797668150216573936684183442075429158916),(1465,1261030437799796756),(1468,968378385771675814),(1470,1720444883154100286),(1474,257511175503540295367743766536),(1477,9408852905718818726041),(1479,9335169515514481582200),(1483,999917878961684551),(1486,119688342092277903713206338),(1487,122609975935060),(1488,140202162446514),(1490,123159329734855),(1493,29319919473846178935898120),(1497,1855518784765689888),(1498,2109625634075198725154377962881032),(1503,1148555359906619582),(1504,1148555359906619455),(1510,7674638256168252850309),(1515,193520556818524),(1521,13577272056596035665965),(1524,8486475169637499846790),(1526,118757524643975),(1529,1661881594988331040),(1530,33249297399069380650074144),(1533,968379483134885942),(1535,972895727750684820),(1539,100617260753049),(1541,5903665252851260727429),(1544,6457112614906776092808),(1547,8486358058452854882472),(1550,7121298999747663904913),(1552,1477237856945774609),(1561,170434436251703),(1562,707149264137011284),(1570,3080313),(1576,1139548159443837116),(1579,972895731106570390),(1581,11806353092076256960529),(1583,1720444883556638775),(1584,999917878962176135),(1586,999917878962151559),(1589,1040453574143393927),(1599,138553900974165),(1602,1657385142991724561),(1607,13577299091389214629929),(1609,1720444884026400823),(1614,138550679609398),(1615,1121515609998917656),(1621,999917878961823879),(1624,8302034750497363517593),(1625,16040902799),(1632,4464580457792821968916),(1633,572017632728588375),(1635,4058752127205888016406),(1639,7464798320405253631381003559247889),(1640,8264843959344669401113),(1646,1148538315932745878),(1655,999917878961578119),(1672,10201538584),(1673,1860047126223708198),(1675,968389931113570457),(1680,77078245444448234050519202),(1681,32039855016569794759639046),(1691,7261652348774667755357265938145318),(1695,1148524020133937302),(1708,869295345343234198),(1711,10920940892388331913241),(1713,1697914241036107814),(1714,126457663250599),(1715,33551491928950896100589612),(1716,10920940892388331790341),(1723,1585336894333091927),(1724,7305658333200229924999),(1729,13577290084189959888937),(1733,14905446628856175190060),(1734,1076464776828543126),(1739,13577299091389214728261),(1747,88520953921552),(1749,6494042131851214160008),(1750,1585320401322909713),(1752,105015642783906),(1757,1585320401457127441),(1761,9371648620262064889941),(1770,1008906931979452512),(1775,77078245408419437501218966),(1782,9371990951566763212966),(1783,9150287705672744869909),(1785,9371648634557662142485),(1786,6752210975541687255068),(1791,4685941425713019600934),(1793,56825896815999337094086789),(1794,235304012013662),(1801,1035927981732978822),(1806,69825901371479),(1807,292766962805800977),(1810,1441205211435089937),(1836,7121267469051774681250),(1839,9187298273665976377398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c04dc6170ca5 0x2c34080430d1e 0x55c04d800a813b 0x10a04dc0430d1e) (w 0x56c00540a784b6 0x2b64661816e81ef 0x24005861d01f3 0x29c02b868f02ae)) (q (w 0x19dc39540578086 0x1a3c0ab80570136 0x1d140ab40578086 0x27402180570d1e) (w 0x15e41588e88087 0x23a430b867302ad 0x26c70e88ec8137 0x26e005824311c2))) (q (q (w 0x2c1218e1d11c1 0x56c1d5809b13c2 0x1d400c409b8016 0x2760d583bc80eb) (w 0x5bc2d08337046d 0x238c04e88950016 0x3dc02183750136 0x2952021c6210017)) (q (w 0x187c005409b845e 0x240948838813b 0x210c00c40a78996 0x19f402188ea81ef) (w 0x16bc00c4043813a 0x4861358018813b 0xc42094c10902e9 0x10cc23d412b826a)))) (q (q (q (w 0x55e00488f08267 0x5962cb85a11219 0x4f409b83730ec5 0xc0c15681ab12f6) (w 0x186433a87fc82d3 0x6742e48c1682f7 0x5ec3f841818356 0x5a618181690fea)) (q (w 0xdca0bdc3a50571 0x69640b8dd50356 0x6c63ec86190f9d 0x4f409b837304f5) (w 0x12520efc17b0356 0x5ec0d281df0cea 0x5a60b481cd037e 0x563b781c70029))) (q (q (w 0x5ee1568cd10fe9 0x69609681ab15d1 0x358a025c6190095 0x238c2da862507da) (w 0x89c02588df11d2 0x6c404f8d791356 0x6941e984950386 0xf2c575866907fe)) (q (w 0xeac0a282810356 0x3fc13d404b825a 0x4b402582b5020e 0x69609682b48097) (w 0x205a025c04b04fa 0x10443e087d30386 0x57c03b80270626 0x51414081bd020e))))) (q (q (q (q (w 0x6c6096804b0756 0x84447086e303f5 0x3fc470801517da 0x205c0e187d3034a) (w 0x6c4096804b0632 0x70e30c89b0834b 0x207c265815b1029 0x1f0400a8bed0386)) (q (w 0x12c13e80ff1362 0x69415a81c70362 0xcec3b14015825a 0x3fe1b68db08097) (w 0x22c17a81a7031d 0x3fe07f82b8825b 0x7343e9418f8812 0x73c3fa41a58f7e))) (q (q (w 0x26dc58841a78392 0xb9c046876f0566 0x36c41cd81090202 0xae415a832d0626) (w 0x3fa0d8c1ab1082 0xeac0d881cd0502 0x540d381a5037a 0x9c608832881ff)) (q (w 0x4140458db105ce 0x1d8c013c19b061a 0x5f40d58281075a 0x37540848026820b) (w 0x4dc08281cd1082 0x69c0d280ff027a 0x540de83ab0356 0x123c1788190804f)))) (q (q (q (w 0x28c0848bcd091a 0x4dc09e82b104f6 0x3fe0d583a10652 0xb9c13d81090259) (w 0x3fc0068137027a 0x12a013c027037a 0x6ac09e8137075a 0x1e4a025c17d002a)) (q (w 0x72409e813706e6 0x63c0d580270096 0x207c0df87fc804f 0x3fe41b879a8097) (w 0x9c09e8b130569 0x6fc3af4105802a 0xc2c160412d804e 0xae46d88617089e))) (q (q (w 0xa0404a81410626 0x25600a83ab025a 0x262c263883f1569 0x241d582810282) (w 0x18430e882a825b 0x4140bd812d01ae 0x5401380950096 0xd341be810c80c3)) (q (w 0xeac0d5819d0302 0x93a06bc0191032 0x4360d5832d0626 0x4346fa800901ad) (w 0x8c40940d78012 0x205412380d70b2e 0x8e00488191036 0x504263883f0219)))))) (q (q (q (q (q (w 0x1840df88230046 0x41404a804b0012 0x540b4802702f6 0x5c40808192802b) (w 0x9e58f864e8047 0x215a030c1e71815 0x14f46324095825e 0x4160f3825481af)) (q (w 0x7f2086c1ab1cb1 0x24345412d8b32 0x46008819e82d3 0x53a0bdc59d0589) (w 0x170c21a414f83ae 0x63e17180188303 0x620c8c2e50031 0xb7400c40a5814a))) (q (q (w 0x66e2d580188327 0x620cec2df0031 0x1ec00c407d80fa 0x1e603c801880f7) (w 0x62039c0730031 0x8f400c419f8476 0x69e11f8018834b 0x620d8c2150031)) (q (w 0x90400c41c384c6 0x77e13380188393 0x620f3c2650031 0x94c127401984d2) (w 0x206129808083d3 0x1ae20f7c17f0ad1 0x7c62528a5b066e 0x8625280210dc5)))) (q (q (q (w 0x12aa0fac1cd1385 0x345c4538d3f0c1a 0x19b42c38cb083f7 0x24c701416982d2) (w 0x4240d0839f0352 0x244c00489088127 0x1fdc02188b08343 0x27c0f441fd8012)) (q (w 0x8462ec835683ff 0xcba10ac07d02cd 0x266c2608d650cca 0x86e62b8009026a) (w 0xe8c3328cab03d1 0x2904196832b013a 0x2ed210ec009026a 0x8d62cb806d05ae))) (q (q (w 0x34da11bc9c71571 0x282c5168513044e 0x8ee2eb89c712a6 0x8f6261846d0371) (w 0xae411d837d1765 0x18a42c980150282 0x74470981208477 0x9062cb8dfe847f)) (q (w 0x5c40b9895f04f5 0x9ea0b8c1b50372 0x20da093c131024e 0x4c62eb89c71422) (w 0x9ea0b9c17f05e5 0x1d403d81c30492 0xca42c781de836b 0x198c0cf810c8387))))) (q (q (q (q (w 0x6bc248410d8296 0x6be33f88aa8297 0xa9a0ffc0a303fd 0x90e0d8808d0322) (w 0x6c62e681b10acd 0x91e14c829f03a1 0x377a127c0a50565 0xea2129c53f074a)) (q (w 0x93a0e4c1c90286 0xc2c07e42398472 0x8e42bf8329033e 0x1a2c0a4861b0356) (w 0x105a11cc00d0c46 0xa2c5f140e781ce 0x9560bf81e6849f 0xebc41885d5177d))) (q (q (w 0x18ac3d1879106fa 0x296052841084b7 0xdd41cf819100bd 0x7740af8ddf04fa) (w 0x18ac66787cf00fa 0x1e944c2800d11d6 0x168431287a30f22 0x188c5cf812f01e6)) (q (w 0x3ce30d86190ca2 0x1454148837f1acd 0x321471284371386 0x73c16d8dbb032e) (w 0x3cc46f801b1462 0x1e4430c88e3090a 0x1c844988a51130a 0x1e9c3cd87a50f46)))) (q (q (q (w 0xc5444885a10c4a 0x1e1c52d81450472 0x239c21c847a8037 0xe0c33685d50bfa) (w 0x3ce289837d06fe 0xf9c10884310a49 0x44432784c30b82 0x3cc381831b069a)) (q (w 0xc544488651094a 0x1e8c3c887a514a2 0x136428984e7090a 0x1e9c38581cd0e92) (w 0x237a079c62b0c4a 0x1c2c47580f3035a 0x18943cd89310f4e 0x18fc391894a81e7))) (q (q (w 0x115c22d82110302 0x3cc27b899d0a4a 0x9fc0e6874909b2 0x267c30c87f111c6) (w 0x1e8c3908a510f22 0x194431287a70f4a 0x8e418a88910b42 0x296c311801b09aa)) (q (w 0x334009401b8f0e 0x28400940cd8722 0x2862c180c5011e 0x316247848d0025) (w 0x19c456a40a18142 0x19c4475401b8036 0x6061138aee81e7 0x77a052c0a50801))))))) (q (q (q (q (q (q (w 0x19cc56a4197844e 0x74c009401b8036 0x90a0d6c1dd0e2a 0x52c5c541d38b9a) (w 0x1844019414b801a 0x17042b6856707b2 0x8460e3898c8067 0x8e6193858f03cd)) (q (w 0x90e426864d0329 0x66c2b0817f0ace 0x111c180819484bb 0x5fc2b38569109a) (w 0x2652131c5610336 0x71c108847f04da 0x6c30d825c8423 0x19cc455401b95aa))) (q (q (w 0xe8c6c68d2084bb 0x27ac192426584ea 0x994197832b0cda 0x2b2133c60d04cb) (w 0xe440dc850503fe 0x104a056c14104a6 0x2b20ffc4c307ce 0xaf40f440ad874a)) (q (w 0x14e029866d0662 0x7a2129c1db0159 0x22d42ff42698576 0x9ae2ea877f191e) (w 0x7ee09a839503f5 0x9b64bc86130955 0x9b20b4c1690ff1 0x9b65d081410c1a)))) (q (q (q (w 0x21b40de837d1bbd 0x184c09c4273964a 0x100400983f7012a 0x9d613e832309ca) (w 0xdf401f826b0cd9 0xfe16b83b9059e 0x5d2135c30b04e9 0x3182084c109160e)) (q (w 0x213213ac27b09aa 0xf841c942778682 0xa060db863484ff 0x2bec571860b00a5) (w 0x173451c428d8a5a 0x94a14cc2230432 0x12843fd42538a5a 0xa7e242889302a6))) (q (q (w 0x20b2152c05b04fd 0xabe49782a7869a 0x26143c8861b002a 0x168c31287a50f46) (w 0x6c16b88e1112a 0xaee30c88eb0c56 0x50c3aa82e100a9 0x185c15d42bf8356)) (q (w 0xe540fd82648577 0x7ee09a8d3f0c1a 0x238426a8b9714e5 0x186c1b142658fe2) (w 0x186444a82bb1156 0xdf40b4828c8577 0x184c33888eb02b2 0x7ec1ce88ab0c16))))) (q (q (q (q (w 0x34264814b026a 0x9b4129414b8a5a 0x204c296815906fa 0x1fc433888eb05fa) (w 0xb5c44a82bb0296 0xcc20acc6190036 0xd341be82bf0e6a 0x6ac00a8b250772)) (q (w 0x29ac16b82fd02b2 0x52c3f8867111d6 0x168c31287a70e42 0x186400d88950576) (w 0x52c33c88aa8297 0xaba0a5c2bb0c32 0x1e8c3c887a5130a 0xb5c2d186250c56))) (q (q (w 0x4b412241598036 0x9ac14388e3045e 0x96c1d3839f10da 0x88c27281ad090a) (w 0x4bc0ac81c71026 0x26143c88ccf0f9e 0x1e943d187210e16 0x239400686250f4e)) (q (w 0x18ac00d814b0b46 0x1864470861b11d6 0xa44241847a82b3 0x19b42ea85ff191e) (w 0x2e7c1be837f0706 0x1e8c39087910772 0x7340fa86250f4e 0x23ac31581590fe2)))) (q (q (q (w 0x23840a585a30ca2 0x185c00d861905ae 0x52e56a861904ba 0x185c0a5861901e5) (w 0x52e30d830281e7 0x53c13d81a90209 0xa740c385410022 0x133c4c7852709ce)) (q (w 0x1f3c0068623090a 0x88c4d882d71b4e 0x1e9c39082111026 0x1e44667814b112a) (w 0x18943d289850f46 0x22ac475862b0b46 0x237c470861b0016 0x6c47288bd01e6))) (q (q (w 0x7d2008c6170c32 0x2614475862b054e 0x18943d187910f4a 0x443f881cd0b46) (w 0x1864470801b05ae 0x185c30c88eb04ba 0x4630c88eb0ce2 0x4200dc04d04d1)) (q (w 0x2c3f440118c2e 0x4d415c404d911e 0x52e1d288a2820b 0x1ce039807904f5) (w 0x100c6b2804904a9 0x34133832a8093 0x370c47640798282 0x85a0acca43029f)))))) (q (q (q (q (q (w 0xbda0b4c5b71926 0x19bc4524187890a 0x2d8403c41a99142 0x1e645189230296) (w 0x1f40ea812f02cd 0x1c8437f828880fb 0x1dc43be84588297 0x1c9c3908270835b)) (q (w 0x6b64aa8503035a 0x12140d6851712e1 0x5862428160835b 0x22540a089330bd5) (w 0x5840fac37d070a 0x1e3c4f9843107ce 0x10e454485fd0a26 0x121445e88e5035a))) (q (q (w 0x1fc464f807c82c3 0x12940e781cd0f9e 0x5f431c816080fb 0x240f58ad902de) (w 0x1f6310824b00fa 0x1f40b0c59702dd 0x32c044407d8c42 0x9c40a689e70d5a)) (q (w 0x1c8436686d50296 0x2eac3b8805d00c6 0x3ac70f81c70aa2 0x101a044c48506aa) (w 0x13d4474404f809e 0x472065c07d103e 0xd540b78057009e 0x1884337814f1026)))) (q (q (q (w 0x102027c07d0196 0x254c3c887d711ce 0x22410087170e3a 0x71c27684f9090a) (w 0x239445e804f0b2e 0x188456c881302de 0x2403e866f029e 0x66c2b340418196)) (q (w 0x15e30f89a8809f 0x2ec3b840418082 0x38c01e806480fb 0x1b3453581cd0b0a) (w 0x22543cb882b0e42 0x23940f5818d030e 0x23ac2cc82d7117a 0x31c125861f0082))) (q (q (w 0x22540a9882a807b 0xf447581eb031a 0x31c125861f0082 0x874309821a807b) (w 0xf2020c4cb026a 0x1b6c47e403d8c42 0x2261bc81d280cb 0xb2056c53f0159)) (q (w 0xf431088e10cf6 0x288c5b9403d91d2 0x188401e40bb8772 0x31e0f98214807b) (w 0x32e7028a5114e5 0x2fe2368463017d 0x1c02075c19d1b55 0x82427e403d807a))))) (q (q (q (q (w 0x15a09ac22f133e 0xea01ec24b007a 0x89201dc7d9100a 0x10c35f414b8c16) (w 0xf7c03186c4835b 0x1c8436686d680c7 0xcc20e9c1170226 0x11b42f586130036)) (q (w 0x7ce00682848037 0xb9a0fdc00d12c9 0x343314201801a 0x846006830a8413) (w 0x108210ac00d07a9 0x3460e421b801a 0x8960068db0843b 0x2a32122c00d0801))) (q (q (w 0x3407d4253801a 0x956006838c81f7 0x7b212dc00d073d 0x3436941ed801a) (w 0x99e006839684bb 0x9ba134c00d05f1 0x34095426b801a 0x5c600681708257)) (q (w 0x8e2052c00d0149 0x340864239801a 0x70e00681c2821b 0x11a2006c00d0125) (w 0x16942eb822f0de2 0x6e00d81b88127 0x24a136cac304f5 0x2352137c06b05b2)))) (q (q (q (w 0x20da030c25900c2 0x4c428983e703ea 0x22544a981411416 0x584449820b0eca) (w 0x1fc447188bd11ca 0x18841258009007a 0x1c043e4824b0106 0xa3a02bc0570496)) (q (w 0x20e00488e302a6 0x1e4454b81350245 0xfc438586cd14d6 0x290c40187710ed6) (w 0x38e07780e300da 0x20c07181cd051d 0x2445e88e30b4a 0xb2c11586f08107))) (q (q (w 0x20c05c40e3825a 0x145c36040838fe2 0x152c47385fd07b6 0x1d9c3c687fb084e) (w 0x6a05cc4850e62 0x2874251401b8282 0x92c310825681df 0xb5c03e405780ae)) (q (w 0x22ac44981cd02a6 0x1f6310806d11c6 0x15e02b80b10495 0x238a091c0d70435) (w 0x20c476412d8c42 0x1f2041c4a50c42 0x242d280830cee 0x92c01e80570ea2)))))))) (q (q (q (q (q (q (q (w 0x15e004812c807b 0xb401e807f0e65 0x2252016c24b007a 0x3dc12540318062) (w 0x6343e4403d805a 0xc202bc1ad00ae 0xf402b807d8c42 0x243a02bc24b005a)) (q (w 0xc1401a407f802e 0x7fc38b86e904e6 0x4bc4a7853f0c16 0x132c337807f0b4a) (w 0x15c03e81ad0012 0xb601e824b005a 0x1cda01ac61d12d1 0x175c4e389530fc2))) (q (q (w 0x77c31981d0807b 0x271c0c0899880af 0x28c203ec3ed0bae 0x271c528878b1b2e) (w 0xea03fc4810ef6 0x13a01dc7d90396 0x1a9c1dd404f8ac2 0x1c403b82148107)) (q (w 0x1de03b84e280e3 0x17c0dc819104b5 0x260202fc1dd013e 0x26a096c1c709f6) (w 0x1a6a04dc59f07da 0x10c45541318012 0x143f940438fe2 0x151433d80c0800b)))) (q (q (q (w 0x5460a888f8826b 0x2c20b0c7990a99 0x19bc08f418189a2 0x54400e88eb0262) (w 0x74470824b005a 0x4d4016824b02a2 0x1b8a016c61f0496 0x1201cc039035e)) (q (w 0x186c016411f82b6 0x4c61458774805b 0x1e40980070f9d 0x245c649867f1165) (w 0x4d62db82171236 0x39a0c8c1af11d5 0x39e2fe85ff08f2 0x6a0d6c011120d))) (q (q (w 0xbec6ac401b8a5e 0x194487413b8276 0x6be0c888e080cb 0x12ea0fac22516f1) (w 0x122c05941ff8a7a 0x19e03381cb05b2 0x23b2059c13511fd 0x13dc27541358022)) (q (w 0x75461a815e8417 0x8561fb844082bf 0x2be0c38385015d 0x85e2d2880b1032) (w 0x86e0f9802d0501 0xaac18d8b2d016d 0x1c8438586cd0c82 0x6fc312882f0f4e))))) (q (q (q (q (w 0x175c38240b7870a 0x261444941bf870a 0x116c114820e8457 0xefc34f835106b2) (w 0xb5c0e682a3021e 0x1694242806d0cba 0x95417f8182821f 0x22ea0c1c02d0d1e)) (q (w 0x40c3f9420f8cde 0x8a61a085668207 0x17241b382c700ad 0xc1c28d86a88497) (w 0x9c668887fc84af 0x1ee13d807b047d 0x113a11fc5450879 0x3cc47482738c3a))) (q (q (w 0x8440194281805a 0x48416381a51516 0x92403d807503a2 0x154c3b3897d02fe) (w 0xd0c06d4033805a 0x19b4083853b0a6a 0x79c0d2825104f6 0x17f430385d5058e)) (q (w 0xb4315817f0492 0x17cc55c81e6820f 0x946016817f058e 0x2fd41db85d51781) (w 0xd34108810704a2 0x271c3b887210c56 0x154c3b587910eca 0x71c01981b5121a)))) (q (q (q (w 0x5fc20e881f09ea 0x41a128c02d11d2 0xc242b581f30b82 0x6dc06f84a307b2) (w 0x9440548341032a 0x25f40b28033036a 0x154c3b587910ece 0x107440f84f5038e)) (q (w 0xb424288e902fe 0x66c121804e8067 0x3cc14080330ac2 0xb4081817f047e) (w 0x23740ba403384e2 0x13d440c827d0446 0x36b2079c02d09ce 0x1ae03582d50dd6))) (q (q (w 0xeac2a280110d11 0x151432886888207 0x1a2a0dac3ab020f 0x2fa11fc3ab0a8a) (w 0x1f6404a827900ee 0x5d462d80910c26 0x33410f837d04b6 0x114272827b0026)) (q (w 0x88c191834b03aa 0xb447b812f04fa 0x71c5f9803e808b 0x14fc022881f09ea) (w 0x23a42d288f71226 0xfe3158639090a 0x2ab427a8223103d 0x182022c02d0aa6)))))) (q (q (q (q (q (w 0x207c13e834b025e 0x15643ec8045038e 0x27cc5048791130a 0xfc38d871d0e3e) (w 0x6d4490823f0c56 0x23dc16b85a5090a 0x40c47488a10ffa 0x296a019c02d0066)) (q (w 0x3444016803f8016 0xb4019803e808b 0x1860d28120807f 0x22da01fc03f1a21) (w 0xfc03bc7fd0016 0x8a2019c02d0066 0x5fc0e88295048e 0x40c329403f805a))) (q (q (w 0x1dc02280338066 0x204a019c02d0066 0x2e7423e404581d2 0x1ebc53188cb16d2) (w 0x1a41b840779426 0x8743e781cb01b2 0x6dc0ca80df03f6 0x1a6016817f0152)) (q (w 0x1a42e6818f01e9 0x5fc092868f0682 0x35a40004069805a 0xb416c8a630f5e) (w 0x4fc48a82648123 0xf340b040958a8a 0x237c08d851b1312 0x1f3c118827b012a)))) (q (q (q (w 0x23940a28a130122 0x24c43d38a6b0d9a 0x1e944c28a510f36 0x5f431c85a30c4a) (w 0x4447681d90046 0x4a048c02d0d1e 0x13540ff894718a2 0xff412e829903f6)) (q (w 0x9ec04f8323027e 0x1a3c0ec80230462 0x7c446f4023805a 0x1f3c47a88e30046) (w 0x151404881cb0a92 0x1e6c00888ed028a 0x2b5403485a30c4a 0x239402284e71156))) (q (q (w 0x40c455806911da 0x11644880330022 0x9ea037c02d00dd 0x44409f88cd00aa) (w 0x144c1f38265148a 0x13540368bd714e2 0xb40a285450696 0x446bb88ec80ab)) (q (w 0xb434780548123 0x1a4c0708cc080ab 0x284c2a68b9d1196 0x204c0e0847f12de) (w 0x11404888df00aa 0x1b34528898515aa 0x168c31287a70f4a 0x23b447288ab00d2))))) (q (q (q (q (w 0xcc08180111122 0x72c5ac8076808b 0x105a02ac4f109d2 0x112034cb390b7a) (w 0x652022c1490c32 0x4a413a407784ee 0xb41a586110c1e 0x91454a80128123)) (q (w 0xb4315832304b6 0x24450081b1012b 0x247c47b82230a7e 0xb40bf88e9003a) (w 0x1b1c3b58054817f 0x21403386b10d66 0x25202ac4e70dca 0x24842e685cb0a7e))) (q (q (w 0x15142738107147e 0x88c474801d11ee 0x48a033c02d123e 0x28c0758aa10116) (w 0xee419982c703e6 0x252c1278d8b06ba 0x83404481d70e1e 0x16420581131196)) (q (w 0x53431e84a30fb2 0x135448982130d3e 0x247c2428545028a 0x7447b834b02fa) (w 0x1c840e688e91442 0x1d9c4be87710d9a 0xb4449876b0f22 0x15f4006866c810b)))) (q (q (q (w 0x12fc522827518c2 0x184c344853f017e 0x21406f81750c1a 0x2244111834b00ce) (w 0xcc0a284d51142 0x7447b891f0a8a 0x11445b817f11d2 0x1c8441a400d805a)) (q (w 0x1740898771041a 0x18c34f82ef1126 0x3440f8def09ea 0x51444888b7039a) (w 0x228448988e90066 0x7b2006c045090a 0xf9c024803b011e 0x13042898b43171e))) (q (q (w 0xa9409f8c6101ae 0x23dc2a2814509aa 0x98c0b288e9003a 0x247c34780a90c26) (w 0x2fa201dc02d02fe 0x2c4c27a81c1081a 0x37c309803b103e 0x1a3c13181950152)) (q (w 0xcc0a284d5001a 0x23dc48f84850a8a 0x5fc02288e9003a 0x37c22f400d805a) (w 0x184c054830d040e 0x151426a822302da 0x7447b891f090a 0x342d2806d11d2))))))) (q (q (q (q (q (q (w 0x11445b81cd028a 0x43a01dc02d0066 0x22dc01d881f1bde 0x228448988e91122) (w 0x1140198145001a 0x130c0848b548077 0x171c28983e7148a 0x7e2024c02d1756)) (q (w 0x32c4ea82d107d6 0x8c486822f0126 0x1240e585490fb2 0x51427384e909e2) (w 0x1694036891311d2 0x1a3c339892103b2 0x12601684850a8a 0x2d542b5864b0461))) (q (q (w 0x17601681b90122 0x2d0c2e58511004d 0x7ec1e4402780ba 0x3c3ec8b2b0532) (w 0x1a3c0ec806f0092 0x2d0c11e400f805a 0x23c0118b5503f6 0x6643ec808b011a)) (q (w 0x76448984e700aa 0x37c34786731242 0x23a400e88f7001e 0x15140a284d5123e) (w 0x2e945224023805a 0x1b9406185130a22 0x9c1ec802f13ea 0xa640fd81f30146)))) (q (q (q (w 0x5b40e587d91656 0x51426a81750c26 0x1bc347806d0a8a 0x2432013c02d03b2) (w 0x172c069864f0296 0x5c45c780130a26 0x7ec13d8b5501ae 0x8c0138219043e)) (q (w 0x764191800f01be 0x16940a284d50696 0x247c34786731242 0x23a400e88f70a8a) (w 0x1b72007c02d090a 0x3c40f8def09ea 0x2244006806d0076 0x22844748033028a))) (q (q (w 0x36022833f008a 0x3e02f85130259 0x1b1c4c28b4b00d1 0x4e0e6871b0e3e) (w 0x387446f81bf01ed 0x7ac011c62302de 0x88c12c8392804f 0x73c40989b10f9e)) (q (w 0x10c2278027038e 0x204a013c02d0fe2 0xac405282ed001e 0x255c0e8803f0242) (w 0x14001807507da 0x27407b824900f6 0x5bc004854502fe 0x9c02183ab0c46))))) (q (q (q (q (w 0x3e016800d0fe2 0x26a019c4cb17fd 0xcc0028179141a 0xd9c40989b103aa) (w 0x23b4242800f05ae 0x5bc3f880430046 0xb400680270c46 0x164088815e8047)) (q (w 0x3c1178a5702f2 0x1407c83ed11da 0x26c43e780ab04b2 0x8c0e381cf1026) (w 0x240b780430fe2 0x3e016800d0c46 0x26e2011c02d00ed 0xd0c1ec84f501be))) (q (q (w 0x88c2b3856d0fbe 0x3dc24280230c9a 0x14227817f013a 0x9e0168623003a) (w 0x2f201dc1bf0fed 0x3cc01fc27d03aa 0x360c27a85c1042e 0x132c4d684850aa6)) (q (w 0x1e444c2803b014e 0xee438b871d0e3e 0xe1401385a505ae 0x74002844f0012) (w 0xb40068623001e 0x11633788008077 0xfe016803f0839 0x1f740ee8bed04d9)))) (q (q (q (w 0x4bc01f814f00d6 0x132c3378911045e 0x9c2d28045014e 0x113c00e80050076) (w 0x3c00686230012 0x9e007861d005a 0x29c01f82171045 0x2407b84cb0cde)) (q (w 0x8a01dc1c7001a 0x126016817f013a 0x88c02480af0089 0xec3fb8645055a) (w 0x24227801d000a 0x9c007800d0c46 0x33bc0404027805a 0x253c0b38ac300e2))) (q (q (w 0x29c343812f0a7e 0x6f41d585450996 0xd2c03981d0808b 0x18a410084d1033a) (w 0xb40bf809d0092 0x3c30e802680ab 0x188c07b811e804f 0x130a02cc00d001e)) (q (w 0x1d9428989c7063e 0x203427a855301a6 0x22ec2eb812f007e 0x2c0fe85450d0e) (w 0xa5a02ec02d0996 0xd402e405f80e2 0x2400588c5014e 0x16408f802d090a)))))) (q (q (q (q (q (w 0x9c006800f0c46 0x1f2c02f8166806b 0x2c40681c5025e 0xca02cc02d037a) (w 0x132c053805904fa 0x47c01681bd0012 0x9c0078623006a 0x19f42274033801a)) (q (w 0xcc30e802d0fd6 0x3e006800f004e 0x397c5fa803f0239 0x165c24286230352) (w 0x29c26580091136 0x1fa400680f705ae 0x9cc016800f009a 0x9e016800f112a))) (q (q (w 0x3dc013803b0089 0x3c3f4804d001a 0x34311811f005a 0xd6a007c00f112a) (w 0x1b1c4c28b2d16fa 0x1c6c38f893712a6 0xe1432088cf0e2e 0x542013c2d7039a)) (q (w 0x740a840338c3a 0xee1c28334806b 0x20c38f863b0499 0x1543e782db083e) (w 0x514024834d039a 0x19bc47584850a8a 0x92c409403f91da 0x23b433788eb007e)))) (q (q (q (w 0x2424285970076 0x5fc00781cd0756 0x34024834d013a 0x2df4009403b805a) (w 0xed438b895302d2 0x4e1a681cd070a 0x20c06f85c108e1 0x1543ed82db1c3e)) (q (w 0x7340a284850b2e 0x15140248223069a 0x1874016809d02fe 0xfe01d800d001e) (w 0xbbc3b882a903a5 0x208c24281590422 0x246c343814f1be6 0x7341d581450a8a))) (q (q (w 0x8ac38f4045805a 0x172402b82c70776 0xfc022866f0232 0x1344252803b0026) (w 0x2740248629069a 0x242a2889102fe 0x7341d58145001a 0x201dc02d001e)) (q (w 0x1a8c475811706ce 0x54c036866f003e 0xb5c2d288ed090a 0xb40e6818d045e) (w 0x1ce43b8829e8003 0x73411a806d1642 0xec2d2800105ae 0x6007800d1122))))) (q (q (q (q (w 0x12433780131221 0x238c30e890f003a 0x19bc48840138012 0x18744878013004e) (w 0x224400081a111c6 0x3c00686230012 0x290c1ec897e8003 0x202c08e80138ada)) (q (w 0x3c0e682230c9a 0x5fc0248001112a 0x3274016800d013a 0x51a00fc001112a) (w 0x2fd43c784a113e6 0x22540e68e5f030e 0x54c16b8597090a 0x34004889b003e))) (q (q (w 0x228a00fc001001e 0x7c452800d0cde 0x444a861d0002 0x77c11b87648003) (w 0x82440981930192 0x2b64024859700b6 0x19dc33e88ed11d6 0x5bc004817f013a)) (q (w 0xa0a00fc02d0c46 0x82c40981c1168a 0xf2437d86fd00b6 0xfc41be838903c6) (w 0x1f3c16382d107d6 0x9bc049829b0642 0x38c11788e515b2 0xb42cc806d090a)))) (q (q (q (w 0x7c33e88eb13c2 0x188c004816f1156 0x16c1118686803f 0x19340094027805a) (w 0x1d2c406868709ea 0x4e2a28651004e 0x165c5218d130ec9 0xb42eb83650382)) (q (w 0x4640ef82270c3a 0x9c009867d078a 0x12400f85450ca2 0x1274016809d02fe) (w 0x31fa009c01f0c46 0x4c013c8b10cfa 0x34000801f0012 0xc82009c00f1122))) (q (q (w 0xee27484f103f2 0x3bc6918113198d 0xd7c0b58338807f 0x1a4c38986fb0d9e) (w 0xfc07880e50bee 0xec05c80d30a2e 0x24c1f583f105a2 0x1214036829b01c6)) (q (w 0xb42eb822f1166 0xfac168803a808b 0x1694036829b0126 0x267a01dc5d7045e) (w 0x175c01d804d82c6 0x99a01dc5a5045e 0xb1c01f83c901be 0x34c04983eb0a2e))))))))) (q (q (q (q (q (q (q (w 0x764242806d0536 0x16c15280370076 0x8bc026817d008a 0xb400f85d70b4a) (w 0x7c013801f0c3a 0x13d415040278012 0x1d2c40680ed006f 0x11633e81188077)) (q (w 0xfc076867d1041 0x34c1f583f10a2e 0x114242806d0536 0x9c01d85d7009a) (w 0x1874117801f0b4a 0x234c01b403b803e 0x9c01d8819016a 0x9e00f81450012))) (q (q (w 0x9c00f861d12d5 0x3c00688910026 0x19f464e400f8002 0x4007888f112a) (w 0xb40544001801a 0x3e016830c801b 0x652009c02d02e9 0xb40d5401f805a)) (q (w 0xde01681b6804f 0x87a01dc02d0431 0xb4347403f805a 0x1360168222808b) (w 0xae202ac02d0565 0xb415a4057805a 0x16e01682fe80b3 0x84202ec02d0411)))) (q (q (q (w 0xb4187405f805a 0x19e016831280c7 0xd2a034c02d0675 0xb41b0406b805a) (w 0x1c6016836880df 0xdb203bc02d06d5 0xb41b94081805a 0x216016838a8107)) (q (w 0x952044c02d16c5 0xb406d408b805a 0x23e0168138811b 0xea2048c02d02b9) (w 0xb42274093805a 0x26e0168100812b 0xd8a051c02d08c9 0xb41f040a5805a))) (q (q (w 0x2a60168230814f 0x9a2055c02d0925 0xb40f740af805a 0x2e6016817e816b) (w 0x9aa005c02d0015 0xb400a40bd805a 0x2fe016812a802b 0x922015c02d0055)) (q (w 0xb407e40c9805a 0x33601681728197 0x722069c02d0475 0xb408640d7805a) (w 0x36e016826281b3 0x412070c02d04fd 0x1d4030402d805a 0x324011807b00be))))) (q (q (q (q (w 0x2410240618172 0x1934011407591fa 0x8e05c804f0336 0x1a027c0010f0d) (w 0x6ba003c8eb016e 0x2de000807b8c32 0x31aa071c4c70161 0x7c00680a70c26)) (q (w 0x311407f88fc801b 0xe1407b89030046 0x7e000800b115e 0x7c03ac18d00e9) (w 0x2c45788e1012a 0x238430e80010fea 0x196c40b400b8002 0x23f41a6804d0bae))) (q (q (w 0x13c48180090092 0x812005c00b0002 0x2c45780450092 0x2382005c00111c2) (w 0x4482800b00ea 0x13c4b089028017 0x238430e80010016 0x439f400b8002)) (q (w 0x2e005800111de 0x321408880c70f9d 0x1ee438587910636 0x168456c8c5f0f7a) (w 0xe1400584c911c6 0x64401180f711d2 0x186404a800b0fe2 0x2ac04380c6803f)))) (q (q (q (w 0x20dc3c58c850fb2 0x132407b80610b26 0x19ec3fe890d0bae 0x19ec45b83850046) (w 0x2c04a867f003e 0xcfa011c617003f 0x38c01187fd01ee 0x2da00fc01f0016)) (q (w 0x1af430b85a1136a 0x22dc1c280968047 0x2c071891f0cfe 0x27c068404f8046) (w 0x30cc039827b0142 0x134191806b0152 0x794297867f0a1e 0x12c4f3883480c3))) (q (q (w 0x8cc3ec8061103e 0x1b343bb8729165a 0x1ef43db87210e16 0x19fc45b8385009e) (w 0x244c3288891123e 0x24342eb801f028a 0x2c071802302ca 0x38c01188e90c3a)) (q (w 0xdc00940238016 0x89c228401383e6 0x1e6c11685d50b16 0x7cc01b8088809f) (w 0x1f2c0f281b101d6 0x2944610804f1172 0x7c2d08c450f4a 0xbc1ec80db109a)))))) (q (q (q (q (q (w 0x159c22383e50052 0x66c05a800b0172 0x35200fc0230ac2 0x162c1fb81a70436) (w 0x4a017c56f0b12 0x62009c071034e 0xbc0098ded056e 0x38c00f891f0362)) (q (w 0x111c1f28029109a 0x2c32880b90ace 0x8c2b0819b016a 0x4e00580e30fce) (w 0x18644718ad902f5 0x66000807b0026 0x19200fc67b116d 0x8e0098001031a))) (q (q (w 0x7a014c0c1123d 0x6401180290cfe 0x23200cc00b0002 0x14bc10a80fb0dea) (w 0x7e2648561025e 0x3a011c00b0032 0x6cc06880c30316 0x31ac04f813f0c26)) (q (w 0x14bc19180e1018a 0x2540118d10801f 0x8c00f87fc8047 0x2c00c8009012a) (w 0x2cc30c8006803f 0x1e6c39089530e52 0x22442d186250f4e 0x2c32884a50002)))) (q (q (q (w 0x1ca2003c013003e 0x81c3ec8d5f0f5a 0x13400681db001e 0x194429785a50756) (w 0x2c004801305ae 0x37bc02580ba801b 0x1c01488e9001a 0xe1416b801f028a)) (q (w 0x6400480130002 0x36000807b000f 0x34014867f116d 0x400c8009000e) (w 0x3630b80078016 0x1c009818d022a 0x22ac34088e8801f 0x4c30e80068027))) (q (q (w 0x1e005800f001a 0x36392803501b9 0xb1c0cb400f8c3a 0x660ab88f68027) (w 0x2b5200fc0070b65 0x33c000801f0042 0x4c190401f800e 0x175c009c7e3070a)) (q (w 0x8632287f70fd6 0x5542eb85970025 0x22aa009c6230032 0x4c30e816f0732) (w 0x19ec34087250042 0x1241a680b113ae 0x7c0048623013a 0x1c00580010172))))) (q (q (q (q (w 0x109434088ac8027 0x1631180050032 0x740c8818d0d71 0x7c00280090e4a) (w 0x6600580070026 0x188c0b7818d0085 0x64009801f0c3a 0x740c28016803b)) (q (w 0x7c00480050032 0x16003800b0026 0x240a003c13511d1 0x18640034009835a) (w 0x1874014400b800a 0x1c49080010ce2 0x4004800b000a 0x19bc3bc4009800a))) (q (q (w 0x2400088e1120e 0x19ec1f1400b800a 0x2c002800111da 0x2400586750012) (w 0x228a004c149000b 0x24450861d0cf6 0x40028899112a 0x1630c800c8003)) (q (w 0x2e404280c904f5 0x26c13d40098002 0x406680270106 0x444033805e8017) (w 0x165430b805111d6 0xeac06680df0196 0x1fc404888e30016 0x238400080d70012)))) (q (q (q (w 0x17c5d086868013 0x23a404e81c3033e 0x32c05c80270012 0x8e2004c0010756) (w 0xca4553800b804a 0x247c02f819f00ce 0x32c05c80270c32 0x3630e8001019a)) (q (w 0x24403c40138012 0x17c3438651062a 0x9c05c81c3033e 0x4009809d0196) (w 0x26004861d0756 0x19c19486550471 0x32c05c8027033e 0x492009c001019a))) (q (q (w 0x32c474801300be 0x2407180178002 0x2600480e3001a 0x4065801300bd) (w 0x8840188180801b 0x23ac0008009062a 0x17140734013801a 0x147c1c3838100fe)) (q (w 0x9042bd878b0a42 0x1f44f682270bae 0x70c476859707da 0x4c00b809d0cea) (w 0x238c46f800d11d6 0x24401388e5117a 0x2400080cb0172 0x340048004801b))))))) (q (q (q (q (q (w 0x1d52002c00d0c3a 0x67c03383290016 0x17c4a14009804e 0x2e406c88ab0012) (w 0x1400080cb019a 0x403782928013 0x2e00480050172 0x67c0f386551451)) (q (w 0x2e4455805d0326 0x1400080cd0196 0x24005874c800b 0xdf424d4005800a) (w 0xb5c0008015005a 0x4c40994009800a 0xb243eb897302ee 0x1c844a98791164a))) (q (q (w 0x543d3879b0f46 0x14000859905ae 0x1c312800b8bae 0x244471859911d2) (w 0x162006c0050002 0x54c06f80138282 0x3433d882b11c2 0x244471800511d6)) (q (w 0x2006c2210002 0x34c47640138026 0x54c4708675098e 0x20ac16b801301be) (w 0x1404888e3001a 0xec02a400d8002 0x1864006401380be 0x37c04781f4802f)))) (q (q (q (w 0x9c5c280bb044e 0x24342cf806d002a 0x6600280010122 0xdf441b878b030d) (w 0x2444868599005a 0x7648180050002 0x11a41be803d0f15 0x743fe84d50032)) (q (w 0x166448f82d71206 0x5c48685d7000a 0xefa00ec0010122 0x6c11381db1bde) (w 0x1ff400c837d16f2 0x243448f801d0012 0x540488027002e 0x1416b800d0002))) (q (q (w 0xac00980be8013 0x62412940138002 0xba43d540158002 0x5408581f7011e) (w 0xc023841908ce 0x2640dd81e90bde 0x14c65982bd19ba 0x80c29f80ad04be)) (q (w 0x2440138141074a 0x18ac00083ab000a 0x247c00489210026 0x247c4908671002e) (w 0x3430e8009002e 0x2630e800c8007 0x2ba006c0410d0d 0x4e00080570736))))) (q (q (q (q (w 0x458980810449 0x19c0f48013001a 0x50402b80590126 0xc1d580050122) (w 0x204589400d8002 0x24c033822503d2 0x504009c05900ae 0x5600080050122)) (q (w 0x151433d80090181 0x20aa001c003001a 0xc0d1400982b6 0x140488012801b) (w 0xcc00640138002 0x982001c00311be 0x275c0938c0703c2 0x2a00bc085099a))) (q (q (w 0x1c2cc86250c2e 0x404888e311d2 0x1e00683ef000a 0xd3400282a31055) (w 0x37c041881300b6 0x4f409b827b00d2 0x9c18a80310026 0x5a003c001000e)) (q (w 0x2e0008091004e 0xe001815b000d 0x9ec01f806f15a9 0x28c09d80570286) (w 0x22ac46f88e90116 0x1e0018001004e 0x50c03180450979 0x22dc47b808b00ae)))) (q (q (q (w 0x1c00180010c32 0x3601c8ad4800f 0x445580a511bd 0x146c00640138006) (w 0x1674312879b11ea 0x1294001809111c6 0x441fd80050002 0x1c3298619000e)) (q (w 0xe6c0578686800b 0x2fec00a80570016 0x400283150ca2 0x250a003c003115a) (w 0x22ac0028007041e 0xc455815b0006 0x2cc40078012800f 0x9c00280070c46))) (q (q (w 0x14004800b8002 0x95c40940098002 0x9ec041811111c2 0x22c03b80bd026e) (w 0x40c18725004e 0x2c00484a5000e 0x12940c187250c3a 0x1a0400080070016)) (q (w 0x2782004c005000e 0x60c39280030c3a 0x129400380050002 0x90016) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u56 Z2882 56)⟩,⟨⟨(R Z190 u100 100),Z4041,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1069 85),(R u56 (R u36 Z2023 36) 56),(R u128 Z3309 128)⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,Z1288,Z2353,Z3572⟩,⟨Z683,Z1557,Z2630,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z928 114),(R u101 Z1894 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,(R u85 Z1110 85),Z2135,Z3333⟩,⟨⟨(R Z533 u15 15),Z4166,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1367 u25 25) u59 59),Z2399,Z3619⟩,⟨(R u79 Z756 79),(R u79 Z1596 79),(R u56 (R u36 Z2664 36) 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u101 Z1934 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u85 Z1170 85),(R Z2220 u123 123),Z3427⟩,⟨(R u79 Z557 79),(R u85 Z1484 85),(R u79 Z2428 79),Z3666⟩,⟨Z790,(R u128 Z1641 128),Z2753,Z3896⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,Z1025,Z1983,(R u128 Z3241 128)⟩,⟨⟨Z460,(R Z4115 u106 106),Z460,Z460⟩,Z1216,(R u101 Z2317 101),Z3500⟩,⟨Z613,Z1527,(R u121 (R u114 Z2516 114) 121),Z3752⟩,⟨(R u79 Z810 79),(R Z1737 u50 50),Z2823,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,(R u36 Z1831 36),(R u121 Z2939 121)⟩,⟨⟨(R Z270 u5 5),Z4047,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),(R u56 (R u36 Z2030 36) 56),(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,Z1331,Z2365,Z3578⟩,⟨Z701,Z1566,(R Z2641 u123 123),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,Z941,(R u101 Z1901 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u79 Z344 79),Z4066,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3341⟩,⟨Z542,(R (R Z1389 u92 92) u123 123),(R u79 Z2412 79),Z3641⟩,⟨(R u79 Z762 79),Z1601,(R u114 Z2675 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,Z981,(R u101 Z1938 101),Z3193⟩,⟨⟨(R u1 Z408 1),Z4089,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,Z2256,Z3436⟩,⟨Z567,(R u85 Z1493 85),Z2439,Z3707⟩,⟨Z794,(R Z1653 u92 92),(R Z2778 u50 50),Z3902⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4027,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1038,(R u101 Z1995 101),Z3252⟩,⟨⟨Z470,(R Z4121 u106 106),Z470,Z470⟩,(R Z1230 u120 120),Z2330,Z3508⟩,⟨(R Z617 u92 92),Z1536,(R (R u114 Z2591 114) u122 122),Z3760⟩,⟨Z815,(R u36 Z1770 36),Z2851,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121)⟩,⟨⟨Z290,Z4051,Z290,Z290⟩,(R u21 Z1085 21),(R (R Z2058 u100 100) u120 120),Z3319⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R Z1339 u122 122),Z2375,Z3602⟩,⟨Z719,Z1584,(R Z2646 u123 123),Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3987,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,(R u37 Z1907 37),(R u121 Z3143 121)⟩,⟨⟨Z378,Z4072,Z378,Z378⟩,(R u85 Z1156 85),Z2198,Z3394⟩,⟨Z546,(R Z1393 u123 123),(R u79 Z2417 79),Z3653⟩,⟨(R u79 Z771 79),Z1620,(R (R Z2698 u100 100) u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,Z988,Z1957,Z3211⟩,⟨⟨(R u65 Z437 65),Z4094,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u56 Z1195 56),(R (R Z2271 u100 100) u106 106),Z3446⟩,⟨(R (R Z590 u28 28) u44 44),Z1503,(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨(R Z799 u15 15),(R u101 (R u65 Z1692 65) 101),Z2799,Z3908⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R u128 Z3293 128)⟩,⟨⟨Z474,Z4126,Z474,Z474⟩,(R Z1234 u120 120),Z2340,Z3515⟩,⟨(R u79 Z645 79),Z1540,Z2613,Z3764⟩,⟨Z820,(R u36 Z1775 36),(R Z2856 u120 120),(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z924 114),(R u101 Z1889 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3325⟩,⟨⟨Z521,Z4159,Z521,Z521⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2387,Z3615⟩,⟨Z723,(R u79 Z1589 79),(R u56 Z2654 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3995 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,(R u37 Z1913 37),Z3158⟩,⟨⟨Z389,Z4077,Z389,Z389⟩,(R u85 Z1166 85),Z2211,Z3408⟩,⟨(R u79 Z551 79),(R (R Z1470 u25 25) u61 61),(R u79 Z2424 79),Z3660⟩,⟨(R u79 Z775 79),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3884⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R Z1013 u28 28),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4100,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u56 Z1201 56),(R u37 Z2278 37),Z3471⟩,⟨Z600,Z1514,(R u128 Z2473 128),Z3735⟩,⟨(R u79 Z806 79),Z1712,(R u56 Z2812 56),Z3915⟩⟩,⟨⟨⟨Z179,Z4036,Z179,Z179⟩,(R u85 Z1062 85),(R u56 (R u36 Z2017 36) 56),(R u128 Z3300 128)⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,(R u121 Z1274 121),Z2344,Z3522⟩,⟨(R u79 Z656 79),Z1546,(R Z2619 u59 59),Z3789⟩,⟨Z830,Z1809,(R u56 Z2872 56),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z191 u100 100),Z4043,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1073 85),(R u56 Z2025 56),(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z496,Z4138,Z496,Z496⟩,Z1305,Z2354,Z3574⟩,⟨Z687,Z1558,Z2632,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3960,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z929 114),(R u101 Z1895 101),Z3052⟩,⟨⟨(R u79 Z334 79),Z4063,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),(R (R Z2139 u41 41) u44 44),Z3335⟩,⟨⟨(R Z538 u15 15),Z4167,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1378,(R Z2404 u15 15),Z3620⟩,⟨(R u79 Z757 79),Z1597,(R u56 Z2665 56),Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,Z971,(R u101 Z1935 101),(R u128 Z3186 128)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,(R u85 Z1171 85),(R Z2221 u123 123),Z3432⟩,⟨Z558,(R u85 Z1487 85),Z2429,Z3668⟩,⟨Z791,(R u128 Z1642 128),(R u56 Z2767 56),Z3899⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4023 u106 106),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1031,(R u101 Z1985 101),(R u128 Z3246 128)⟩,⟨⟨Z462,(R Z4117 u106 106),Z462,Z462⟩,Z1219,(R u101 Z2320 101),Z3501⟩,⟨(R Z614 u92 92),Z1529,(R u114 Z2574 114),Z3756⟩,⟨(R u79 Z811 79),(R u114 Z1757 114),Z2832,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u36 Z1834 36),(R u121 Z2940 121)⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,(R u21 Z1078 21),(R u56 Z2031 56),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R Z507 u106 106),Z4149,(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R Z1336 u92 92) u122 122),Z2369,Z3579⟩,⟨Z702,Z1571,(R Z2642 u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z346 79),(R Z4068 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1130 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3352⟩,⟨(R u79 Z543 79),(R (R Z1390 u92 92) u123 123),Z2413,Z3645⟩,⟨(R u79 Z764 79),Z1606,(R u114 Z2677 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,Z982,(R u101 Z1939 101),(R u128 Z3198 128)⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u56 Z1189 56),Z2259,Z3437⟩,⟨Z576,Z1496,(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨Z795,Z1659,(R u114 Z2796 114),Z3903⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4028,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1039 u92 92),(R u101 Z1996 101),Z3257⟩,⟨⟨Z471,(R Z4122 u106 106),Z471,Z471⟩,(R Z1231 u120 120),Z2332,Z3510⟩,⟨(R (R Z640 u5 5) u15 15),Z1537,(R (R u114 Z2592 114) u122 122),Z3761⟩,⟨Z816,(R u36 Z1771 36),Z2852,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3950 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R (R u36 Z1843 36) u44 44),(R u121 Z2944 121)⟩,⟨⟨Z292,Z4052,Z292,Z292⟩,(R u85 Z1103 85),(R (R Z2060 u100 100) u120 120),Z3321⟩,⟨⟨Z515,Z4156,Z515,Z515⟩,(R (R Z1340 u92 92) u122 122),Z2382,Z3603⟩,⟨Z720,(R u79 Z1585 79),Z2647,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3988,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,(R u37 Z1908 37),(R u121 Z3144 121)⟩,⟨⟨Z379,Z4073,Z379,Z379⟩,(R u85 Z1157 85),Z2200,Z3395⟩,⟨Z547,Z1447,(R u79 Z2418 79),Z3654⟩,⟨(R u79 Z772 79),(R (R Z1628 u28 28) u64 64),Z2700,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,Z1958,Z3231⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1197 56),(R (R Z2273 u100 100) u106 106),Z3447⟩,⟨(R (R Z591 u28 28) u44 44),Z1511,(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨(R Z801 u15 15),(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),Z3909⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u128 Z3294 128)⟩,⟨⟨Z475,Z4127,Z475,Z475⟩,(R u121 Z1265 121),Z2341,Z3517⟩,⟨(R u79 Z647 79),Z1543,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨Z821,Z1785,(R u56 Z2863 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z925 114),(R u101 Z1890 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z300,Z4058,Z300,Z300⟩,(R u85 Z1107 85),(R u121 Z2109 121),Z3327⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2388,Z3616⟩,⟨(R u79 Z753 79),(R u79 Z1591 79),(R u36 Z2655 36),Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,(R u37 Z1915 37),(R u58 Z3175 58)⟩,⟨⟨Z392,Z4078,Z392,Z392⟩,(R u85 Z1167 85),Z2214,Z3412⟩,⟨Z554,(R u85 Z1475 85),Z2425,Z3661⟩,⟨(R u79 Z776 79),(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3885⟩⟩,⟨⟨⟨Z149,Z4018,Z149,Z149⟩,(R Z1014 u28 28),(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4101,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1202 56),(R (R Z2299 u41 41) u61 61),Z3488⟩,⟨Z602,Z1516,(R u128 Z2478 128),Z3737⟩,⟨(R u79 Z807 79),(R u36 Z1723 36),(R u56 Z2813 56),Z3916⟩⟩,⟨⟨⟨Z181,Z4037,Z181,Z181⟩,(R u85 Z1065 85),(R u56 Z2019 56),(R u128 Z3302 128)⟩,⟨⟨Z484,Z4132,Z484,Z484⟩,(R u121 Z1277 121),Z2345,Z3524⟩,⟨(R Z669 u69 69),Z1550,(R (R Z2620 u49 49) u59 59),Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u56 Z2875 56),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1822 36),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z247,Z4044,Z247,Z247⟩,(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2028 36) 56),(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,(R u58 Z1306 58),Z2358,Z3575⟩,⟨Z692,Z1560,Z2636,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,Z930,(R u101 Z1896 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4064,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),Z2170,Z3337⟩,⟨(R u79 Z539 79),Z1381,(R Z2408 u15 15),Z3632⟩,⟨(R u79 Z760 79),(R u79 Z1598 79),(R u56 (R u36 Z2666 36) 56),Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,(R u101 Z1936 101),(R u128 Z3187 128)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,Z1180,(R Z2222 u123 123),Z3433⟩,⟨Z565,(R u85 Z1488 85),Z2435,Z3670⟩,⟨Z792,(R u128 Z1647 128),(R u56 Z2768 56),Z3900⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4024,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1036 u92 92),(R u101 Z1986 101),(R u128 Z3247 128)⟩,⟨⟨Z463,(R Z4118 u106 106),Z463,Z463⟩,Z1220,Z2325,Z3505⟩,⟨(R Z615 u92 92),Z1532,(R (R u114 Z2588 114) u122 122),Z3758⟩,⟨(R u79 Z812 79),(R (R Z1760 u100 100) u106 106),Z2849,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z906 u50 50),(R (R u36 Z1839 36) u44 44),(R u121 Z2941 121)⟩,⟨⟨Z287,Z4049,Z287,Z287⟩,(R u21 Z1080 21),Z2046,Z3317⟩,⟨⟨(R Z510 u106 106),Z4151,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1337 u92 92) u122 122),Z2370,Z3591⟩,⟨Z715,Z1580,(R Z2644 u123 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3985,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1905,(R u121 Z3137 121)⟩,⟨⟨(R Z349 u69 69),Z4069,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3378⟩,⟨(R u79 Z544 79),(R (R Z1391 u92 92) u123 123),Z2414,Z3651⟩,⟨(R u79 Z765 79),Z1608,Z2682,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,Z983,(R u101 Z1940 101),(R u128 Z3199 128)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4092,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u56 Z1191 56),Z2268,Z3439⟩,⟨(R (R Z588 u28 28) u44 44),Z1500,(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R u114 Z2797 114),Z3905⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4029,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1040 u92 92),(R u101 Z1997 101),(R Z3263 u123 123)⟩,⟨⟨Z472,(R Z4123 u106 106),Z472,Z472⟩,(R Z1232 u120 120),Z2333,Z3512⟩,⟨(R (R Z642 u5 5) u15 15),Z1538,(R (R u114 Z2593 114) u122 122),Z3762⟩,⟨Z817,(R u36 Z1773 36),(R Z2854 u120 120),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z922 114),(R (R u36 Z1844 36) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z293,(R Z4054 u106 106),Z293,Z293⟩,(R u85 Z1104 85),(R (R Z2062 u100 100) u120 120),Z3322⟩,⟨⟨Z516,Z4157,Z516,Z516⟩,Z1341,Z2383,Z3613⟩,⟨Z721,Z1586,(R u56 Z2652 56),Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z957,(R u37 Z1910 37),(R u121 Z3150 121)⟩,⟨⟨Z380,Z4074,Z380,Z380⟩,(R u85 Z1158 85),Z2201,Z3397⟩,⟨Z548,(R u21 Z1449 21),Z2420,Z3656⟩,⟨(R u79 Z773 79),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R u37 Z1959 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,(R (R Z2275 u100 100) u106 106),Z3458⟩,⟨Z595,Z1512,Z2462,Z3722⟩,⟨(R u79 Z804 79),(R u101 (R u65 Z1703 65) 101),Z2806,Z3911⟩⟩,⟨⟨⟨Z175,Z4034,Z175,Z175⟩,(R u85 Z1060 85),Z2011,(R u128 Z3296 128)⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R u121 Z1268 121),Z2342,Z3519⟩,⟨(R u79 Z648 79),Z1544,(R (R Z2616 u49 49) u59 59),Z3786⟩,⟨Z822,Z1791,(R u56 Z2866 56),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3956,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u101 Z1891 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4059,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1108 85),(R Z2112 u106 106),Z3328⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2390,Z3617⟩,⟨(R u79 Z754 79),Z1592,Z2656,Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u101 Z1932 101),(R u58 Z3176 58)⟩,⟨⟨Z400,(R Z4081 u106 106),Z400,Z400⟩,(R u85 Z1168 85),(R Z2217 u123 123),Z3417⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),(R u79 Z2426 79),Z3663⟩,⟨Z777,Z1634,(R u101 (R u85 Z2745 85) 101),Z3886⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4019,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1015 u28 28),(R u37 Z1971 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,Z1213,(R u101 Z2304 101),Z3489⟩,⟨Z606,Z1525,(R u128 Z2480 128),Z3746⟩,⟨(R u79 Z808 79),(R u36 Z1725 36),(R u56 Z2814 56),Z3917⟩⟩,⟨⟨⟨Z184,(R Z4039 u106 106),Z184,Z184⟩,(R u85 Z1066 85),Z2020,(R u128 Z3303 128)⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,(R u121 Z1280 121),Z2347,Z3525⟩,⟨Z671,Z1553,Z2626,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R (R u56 Z2880 56) u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u36 Z1825 36),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z261,Z4045,Z261,Z261⟩,Z1076,(R u36 Z2029 36),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,(R (R Z1309 u25 25) u28 28),Z2359,Z3577⟩,⟨Z694,Z1562,Z2639,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u101 Z1898 101),(R u128 Z3095 128)⟩,⟨⟨(R u79 Z343 79),Z4065,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,Z2188,Z3339⟩,⟨Z541,Z1384,Z2409,Z3639⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),(R u36 Z2667 36),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,(R u101 Z1937 101),(R u128 Z3188 128)⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,Z1182,Z2255,Z3434⟩,⟨Z566,(R u85 Z1490 85),Z2437,Z3680⟩,⟨Z793,(R u128 Z1648 128),(R u56 Z2769 56),Z3901⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R Z1037 u92 92),(R u101 Z1987 101),Z3251⟩,⟨⟨Z466,(R Z4119 u106 106),Z466,Z466⟩,Z1222,Z2329,Z3506⟩,⟨(R Z616 u92 92),Z1533,(R (R u114 Z2589 114) u122 122),Z3759⟩,⟨Z814,Z1765,Z2850,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z908 u50 50),(R (R u36 Z1840 36) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z288,Z4050,Z288,Z288⟩,(R u21 Z1081 21),Z2052,Z3318⟩,⟨⟨(R Z511 u106 106),Z4152,(R Z511 u106 106),(R Z511 u106 106)⟩,(R (R Z1338 u92 92) u122 122),Z2371,Z3601⟩,⟨Z718,(R u79 Z1582 79),(R Z2645 u123 123),Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3986,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u37 Z1906 37),(R u121 Z3138 121)⟩,⟨⟨Z370,Z4070,Z370,Z370⟩,(R u21 Z1143 21),Z2197,Z3390⟩,⟨(R u79 Z545 79),(R (R Z1392 u92 92) u123 123),(R u79 Z2415 79),Z3652⟩,⟨(R u79 Z766 79),Z1614,(R u114 Z2688 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,Z985,(R u101 Z1941 101),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R (R Z2270 u100 100) u106 106),Z3445⟩,⟨(R (R Z589 u28 28) u44 44),Z1501,(R Z2459 u64 64),Z3716⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),(R u114 Z2798 114),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z162,Z4031,Z162,Z162⟩,(R Z1041 u92 92),(R u101 Z1998 101),(R u128 Z3291 128)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,(R Z1233 u120 120),Z2336,Z3514⟩,⟨(R (R Z644 u5 5) u15 15),Z1539,Z2594,Z3763⟩,⟨Z818,(R u36 Z1774 36),(R Z2855 u120 120),Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z923,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u121 Z2102 121),Z3323⟩,⟨⟨Z520,Z4158,Z520,Z520⟩,Z1358,Z2385,Z3614⟩,⟨Z722,(R u79 Z1587 79),(R u56 (R u36 Z2653 36) 56),Z3832⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z959,(R u37 Z1911 37),Z3155⟩,⟨⟨Z387,Z4076,Z387,Z387⟩,(R u85 Z1159 85),Z2205,Z3399⟩,⟨(R u79 Z550 79),(R u21 Z1455 21),(R u79 Z2421 79),Z3658⟩,⟨(R u79 Z774 79),(R Z1630 u64 64),(R u37 (R u21 Z2716 21) 37),Z3883⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R Z1011 u28 28),(R u37 Z1960 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1200 56),Z2276,Z3470⟩,⟨Z596,Z1513,(R u128 Z2467 128),Z3724⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1704 65) 101),(R u56 Z2811 56),Z3913⟩⟩,⟨⟨⟨Z178,Z4035,Z178,Z178⟩,(R u85 Z1061 85),(R u36 Z2016 36),(R u128 Z3297 128)⟩,⟨⟨Z478,Z4130,Z478,Z478⟩,(R u121 Z1271 121),Z2343,Z3521⟩,⟨Z651,Z1545,(R (R Z2618 u49 49) u59 59),Z3787⟩,⟨Z829,Z1808,(R u56 Z2869 56),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z927 114),(R u101 Z1892 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u79 Z331 79),Z4060,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1109 85),(R u58 Z2134 58),Z3331⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,(R (R Z1366 u28 28) u59 59),Z2394,Z3618⟩,⟨(R u79 Z755 79),(R u79 Z1595 79),(R u36 Z2657 36),Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u101 Z1933 101),Z3178⟩,⟨⟨Z401,(R Z4082 u106 106),Z401,Z401⟩,(R u85 Z1169 85),(R Z2219 u123 123),Z3424⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R u79 Z2427 79),Z3665⟩,⟨Z789,(R u128 Z1636 128),(R u101 (R u85 Z2746 85) 101),Z3895⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4020,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1016,(R u37 Z1972 37),(R u128 Z3239 128)⟩,⟨⟨Z459,(R Z4114 u106 106),Z459,Z459⟩,Z1214,(R u101 Z2313 101),Z3495⟩,⟨(R Z612 u92 92),Z1526,Z2483,Z3747⟩,⟨(R u79 Z809 79),(R u36 Z1727 36),(R u56 Z2815 56),Z3918⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4040,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1068 85),(R u36 Z2022 36),(R u128 Z3306 128)⟩,⟨⟨Z488,Z4135,Z488,Z488⟩,Z1282,Z2348,Z3570⟩,⟨Z674,Z1554,Z2627,Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1812 u100 100),(R (R u56 Z2881 56) u64 64),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
