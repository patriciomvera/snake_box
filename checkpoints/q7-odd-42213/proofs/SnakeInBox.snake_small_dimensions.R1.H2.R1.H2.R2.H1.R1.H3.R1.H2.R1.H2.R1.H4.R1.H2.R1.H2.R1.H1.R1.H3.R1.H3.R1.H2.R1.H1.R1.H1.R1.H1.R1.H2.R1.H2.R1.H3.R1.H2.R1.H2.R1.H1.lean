import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2611507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (lf 11342749829) (lf 1630279) (lf 131407143526599)) (node (node (lf 92368641532036) (lf 105563719991326) (lf 92368641532036) (lf 92368641532036)) (lf 1433647) (lf 14966989007) (lf 2056371)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 12819292327) (lf 123709622509781) (lf 3293443)) (node (node (lf 103914386186389) (lf 983147) (lf 103914386186389) (lf 103914386186389)) (lf 69823350956087) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (lf 96218610196615) (lf 1035945575395639430) (lf 860201)) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 663629) (lf 17114816699)) (node (node (lf 3691175943) (lf 126456722931776) (lf 3691175943) (lf 3691175943)) (lf 12819341499) (lf 53332555816989) (lf 3277077)) (node (lf 10551960982613777399830) (lf 140200686117047) (lf 9371954918371161129118) (lf 3375433))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (lf 15637749925) (lf 1679555) (lf 16980484269)) (node (node (lf 6493974569610265067656) (lf 1335416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14430134419) (lf 1153060609606779068)) (node (node (lf 153933104447496) (lf 983107) (lf 153933104447496) (lf 153933104447496)) (lf 35738221977629) (lf 139103053766869) (lf 3326245)) (node (lf 8191210140627843104910) (lf 1441187619047702576) (lf 123709890896033) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 14832738501) (lf 140203773255855)) (node (node (lf 14161207443) (lf 11275272232) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 990909030104334484) (lf 1153061708313116862)) (node (node (lf 837756402579759250) (lf 14362173526) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 69825498701915) (lf 3178801)) (node (lf 303139) (lf 565315) (lf 15637979301) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 5839052807) (lf 1044962122311188646)) (node (node (lf 95117487743109) (lf 117658348077086) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 16040714439) (lf 137454121795762)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (lf 12953510069) (lf 1794139) (lf 3482023)) (node (node (lf 121506572181645) (lf 17046683755) (lf 121506572181645) (lf 121506572181645)) (lf 34638576148511) (lf 123710025162911) (lf 3473729))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 5436383241) (lf 1925227)) (node (node (lf 96217938911367) (lf 1597603) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622121) (lf 663569) (lf 8389500989)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 12819325107) (lf 53332555767837) (lf 3424537)) (node (lf 88521357615247) (lf 105015911309471) (lf 193520556818524) (lf 3490121))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 1794243) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 17046986878) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 51132995510293) (lf 69826438225983)) (node (node (lf 18790645768) (lf 17046683715) (lf 18790645768) (lf 18790645768)) (lf 68723839311901) (lf 139103322218709) (lf 3326247)) (node (lf 106113677910173) (lf 12953575613) (lf 141302345441441) (lf 3244381))) (node (node (node (lf 2751537159) (lf 123155772080156) (lf 2751537159) (lf 2751537159)) (lf 90673421238059478307602444) (lf 14832738445) (lf 1144045712696787118)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 103915996995733) (lf 188022797295686) (lf 141304358772929)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 53332690001951) (lf 3506485)) (node (lf 1466531) (lf 1728707) (lf 127558517031076) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 98531217821735768159698950) (lf 8121032807)) (node (node (lf 112711552868493) (lf 10604183582) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 16040714383) (lf 1024085)) (node (node (lf 954848892909928580) (lf 15772074038) (lf 954848892909928580) (lf 954848892909928580)) (lf 12886393012) (lf 16846135515) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 139654889193596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 140202699612375) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 1477237857080344584) (lf 1958123)) (node (node (lf 927837191354310790) (lf 15033172003) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288703017) (lf 123159329751244) (lf 141304224768189)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 16845856923) (lf 68725718556701) (lf 3391773)) (node (lf 122606352326807) (lf 140200551833775) (lf 123710025212121) (lf 3244363))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 6241787981) (lf 8523735119)) (node (node (lf 1812111379) (lf 11274838056) (lf 1812111379) (lf 1812111379)) (lf 864788446912512144) (lf 117112149942421) (lf 1720444884026638398)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 139103322218653) (lf 3506473)) (node (lf 123708011454623) (lf 17248559295) (lf 9445746397716005126304) (lf 3211615))) (node (node (node (lf 2751602697) (lf 10469965852) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 5436465223) (lf 1657385143260479568)) (node (node (lf 1946329093) (lf 117659824472116) (lf 1946329093) (lf 1946329093)) (lf 846776247694688404) (lf 122610110881991) (lf 141304291655872)) (node (node (lf 10478020865789331144716) (lf 15033368672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 7084401006900703232156) (lf 69825364451415) (lf 3424567)) (node (lf 29139809902597) (lf 5167947781) (lf 61029808136231) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 127008023044231) (lf 66527500754985)) (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 663631) (lf 17114833147)) (node (node (lf 5838659603) (lf 13087801408) (lf 5838659603) (lf 5838659603)) (lf 1531963) (lf 9224371956933029675162) (lf 3440913)) (node (lf 52228882915351) (lf 106115691405471) (lf 122609976598687) (lf 3211591))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 745549) (lf 8389501005)) (node (node (lf 10035389090457605734408) (lf 1925155) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288670225) (lf 14430150867) (lf 141304224653501)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3522847)) (node (lf 105014031999119) (lf 9371810785588751548590) (lf 123709890961617) (lf 3359055))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 121510330671253) (lf 140203773386943)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 139103053652125) (lf 3260715)) (node (lf 123708011454609) (lf 17248559281) (lf 15906660549) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 10940039198) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 5302181903) (lf 1657385142991847472)) (node (node (lf 5704425477) (lf 15772057652) (lf 5704425477) (lf 5704425477)) (lf 170428463505430) (lf 999917878962176150) (lf 3195139)) (node (node (lf 88521223397525) (lf 15772467302) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244511) (lf 69825364418591) (lf 3244349)) (node (lf 99517413531813) (lf 117111747289221) (lf 13208364209916567142438) (lf 3260783))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148121765) (lf 5839118407) (lf 131407143297191)) (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 16040730831) (lf 1859795)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 12819292311) (lf 14564376788) (lf 3326211)) (node (node (lf 103914386186381) (lf 1925240) (lf 103914386186381) (lf 103914386186381)) (lf 35738356146207) (lf 123710025195679) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 5436399685) (lf 8121032745)) (node (node (lf 96217938927759) (lf 12885426211) (lf 96217938927759) (lf 96217938927759)) (lf 16040452239) (lf 6510223437) (lf 16846119099)) (node (node (lf 5838659591) (lf 12885778496) (lf 5838659591) (lf 5838659591)) (lf 12685107379) (lf 68725718605853) (lf 3277079)) (node (lf 10551960982613777399822) (lf 106115691307167) (lf 1843297) (lf 3408201))) (node (node (node (lf 4764803079) (lf 9664225296) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 1794253) (lf 15906480301)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 14698569875) (lf 1139548160517701820)) (node (node (lf 18790662164) (lf 1597560) (lf 18790662164) (lf 18790662164)) (lf 68723839311925) (lf 121510733455517) (lf 3211559)) (node (lf 8191210140627843072142) (lf 175926223028284) (lf 141302345474209) (lf 3490135))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 15906480325) (lf 1144045712696983758)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 990910679573102740) (lf 1148555359906676926)) (node (node (lf 981871590655615122) (lf 15772336214) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557073053) (lf 53332690034719) (lf 3244337)) (node (lf 319523) (lf 581699) (lf 15906414757) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 6912794631) (lf 1071984270166769830)) (node (node (lf 112709673787525) (lf 123155906297886) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 13893165199) (lf 1024121)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (lf 12282405033) (lf 6376104027) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 17047576702) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705591) (lf 140202833862863) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 7046995977) (lf 893035)) (node (node (lf 113811198697607) (lf 14228414548) (lf 113811198697607) (lf 113811198697607)) (lf 3288719401) (lf 6510223377) (lf 68726792364093)) (node (node (lf 84023517546408279781031942) (lf 139650862661696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819325083) (lf 68725987057741) (lf 3473689)) (node (lf 122606352326811) (lf 140200551866551) (lf 1585320401457348688) (lf 3539273))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 8523735143)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 6241820693) (lf 210015244632158)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 123709890928797) (lf 3375401)) (node (lf 123705863954589) (lf 106115691421857) (lf 9445746397716005191888) (lf 3277149))) (node (node (node (lf 2751537157) (lf 126454307012636) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 15906480269) (lf 7449747505)) (node (node (lf 1946329107) (lf 12080144436) (lf 1946329107) (lf 1946329107)) (lf 12685058213) (lf 188022797295638) (lf 141304224555201)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 69825498701903) (lf 3522869)) (node (lf 1859747) (lf 1859779) (lf 129757540286628) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 127008023109831) (lf 860263)) (node (node (lf 95118293049477) (lf 138549069316126) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 8781650092566125265038) (lf 1024053)) (node (node (lf 1237015) (lf 12214796342) (lf 1237015) (lf 1237015)) (lf 12215287976) (lf 16846151899) (lf 3293453)) (node (lf 8117414155484147122316) (lf 69823216607263) (lf 122610245099679) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1477237857751449608) (lf 1925347)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (lf 4362477613) (lf 114912791199888) (lf 139105067180253)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (lf 9224227824150620029082) (lf 105181121531399715726983244) (lf 3490077)) (node (lf 105014032031895) (lf 140200551833759) (lf 123710025179345) (lf 3260747))) (node (node (node (lf 13355786375) (lf 139647641436176) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 7315529805) (lf 8523735087)) (node (node (lf 1812127763) (lf 13087604776) (lf 1812127763) (lf 1812127763)) (lf 864788446778294416) (lf 121510599237829) (lf 141304358887647)) (node (node (lf 102814874558611) (lf 14227955796) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 139103053717709) (lf 3522857)) (node (lf 106113677893777) (lf 12953559217) (lf 9445746397715736690848) (lf 3244383))) (node (node (node (lf 139273) (lf 138548935098396) (lf 139273) (lf 139273)) (lf 12684992677) (lf 6376005711) (lf 1657385143260479536)) (node (node (lf 3557007381) (lf 123157382692916) (lf 3557007381) (lf 3557007381)) (lf 1499191) (lf 119311441649815) (lf 141304157438144)) (node (node (lf 10478164980977407000588) (lf 138553498501216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9298023808194401632412) (lf 52232909938719) (lf 3473719)) (node (lf 10773096719422698307588) (lf 5704818693) (lf 1612349146718330950) (lf 3342701)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 1035945575865442498) (lf 7047274537)) (node (node (lf 9961593105863934074886) (lf 12080021539) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11745419407) (lf 6510223439) (lf 16980599003)) (node (node (lf 2080563207) (lf 116561118134336) (lf 2080563207) (lf 2080563207)) (lf 4228358203) (lf 1810525) (lf 3457297)) (node (lf 52231030431767) (lf 140200686117051) (lf 140202699579551) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 92368640737296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 745551) (lf 8389500973)) (node (node (lf 88520417992841) (lf 1335403) (lf 88520417992841) (lf 88520417992841)) (lf 4362477585) (lf 14698586323) (lf 139104127525053)) (node (node (lf 819742003734659206) (lf 15436636262) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723839311931) (lf 105181121531399715324264476) (lf 3178789)) (node (lf 7010483411371519295630) (lf 9371810785588751483038) (lf 141302345474265) (lf 3391829))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 14027432133) (lf 140203773452495)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 990910679573217476) (lf 1153061709118554334)) (node (node (lf 120407194820755) (lf 139652204838996) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3309867)) (node (lf 1008911880453079196) (lf 17248559265) (lf 15235326117) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 7449862223) (lf 1657384043480219696)) (node (node (lf 5704687637) (lf 12080578612) (lf 5704687637) (lf 5704687637)) (lf 170427993604118) (lf 972895731106496662) (lf 3227907)) (node (node (lf 88521223397517) (lf 15436021862) (lf 88521223397517) (lf 88521223397517)) (lf 69823350956091) (lf 105785658228184424664121374) (lf 3277117)) (node (lf 95119098552453) (lf 13758931077) (lf 131407277777095) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 12148056197) (lf 6912860231) (lf 1071984270166999238)) (node (node (lf 9887797121270329483268) (lf 13087522846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 14027448463) (lf 1859763)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 12282290327) (lf 15034163414) (lf 3350935)) (node (node (lf 121506572230797) (lf 16912449643) (lf 121506572230797) (lf 121506572230797)) (lf 69823350956079) (lf 123710025162959) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 4765294601) (lf 15638257833)) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 794705) (lf 9372081034554964132026)) (node (node (lf 5838921751) (lf 15772155968) (lf 5838921751) (lf 5838921751)) (lf 12685107355) (lf 53332555767885) (lf 3375385)) (node (lf 10551960982613777367054) (lf 140200686117039) (lf 53332690051153) (lf 3424585))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 1695939) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 8043744303020015894674) (lf 1153060608667254972)) (node (node (lf 153933104447496) (lf 16912449603) (lf 153933104447496) (lf 153933104447496)) (lf 35738221912093) (lf 139103053766813) (lf 3227943)) (node (lf 8191210140077751713934) (lf 175926223028272) (lf 141302345441489) (lf 3539287))) (node (node (node (lf 2751537159) (lf 116558702215196) (lf 2751537159) (lf 2751537159)) (lf 7315234853) (lf 13758931085) (lf 1144045712696983726)) (node (node (lf 14161240211) (lf 139649252048936) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 1761367) (lf 141304359002337)) (node (node (lf 981886983952629915) (lf 14362280022) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472877) (lf 53332690001999) (lf 3375413)) (node (lf 1351843) (lf 1614019) (lf 129757943185604) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 56630687948871) (lf 1071983720075411622)) (node (node (lf 95118293082253) (lf 126454441230366) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 16040845519) (lf 991317)) (node (node (lf 117110136283269) (lf 126456051843126) (lf 117110136283269) (lf 117110136283269)) (lf 12953510057) (lf 6241869851) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 16912449656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 123710025097375) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 1477237857751449668) (lf 909419)) (node (node (lf 113811198828687) (lf 14362001443) (lf 113811198828687) (lf 113811198828687)) (lf 4362477615) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 53332555702301) (lf 3490073)) (node (lf 88521357582479) (lf 140200551866527) (lf 193520556818512) (lf 3162443))) (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 1679437) (lf 7449927759)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 864788446912544936) (lf 5704818709) (lf 210015244632126)) (node (node (lf 87421711769747) (lf 117661971955796) (lf 87421711769747) (lf 87421711769747)) (lf 68723570745373) (lf 139103322218701) (lf 3424553)) (node (lf 106113677910161) (lf 12953575601) (lf 8302034753247350751392) (lf 3293533))) (node (node (node (lf 73733) (lf 10469859356) (lf 73733) (lf 73733)) (lf 12685025453) (lf 8707854109071898083468) (lf 7315726385)) (node (node (lf 3556941843) (lf 13087703092) (lf 3556941843) (lf 3556941843)) (lf 12685058197) (lf 188022327394326) (lf 141304291885280)) (node (node (lf 51129237020685) (lf 15033262176) (lf 51129237020685) (lf 51129237020685)) (lf 139100905971869) (lf 53332689936415) (lf 3359031)) (node (lf 1351717) (lf 1613893) (lf 129757942939812) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 118211393151111) (lf 7047274537)) (node (node (lf 918828891648401540) (lf 139648580960286) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 1712209) (lf 696373)) (node (node (lf 2080563219) (lf 138550679928886) (lf 2080563219) (lf 2080563219)) (lf 12886393000) (lf 14698569883) (lf 3293455)) (node (lf 8117414157133615890572) (lf 96114251522628260181950494) (lf 140202699612319) (lf 3293509))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 1477237857751433224) (lf 2056427)) (node (node (lf 44533509398537) (lf 15435874339) (lf 44533509398537) (lf 44533509398537)) (lf 35737416572945) (lf 123159329751184) (lf 139105067180221)) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 122606218076311) (lf 140200551768223) (lf 141302345490649) (lf 3293515))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 6241755205) (lf 69826438291535)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 121510599237781) (lf 140204578824415)) (node (node (lf 120407060603027) (lf 15772319828) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 121510330736797) (lf 3162411)) (node (lf 123705863938193) (lf 12953559201) (lf 9445746396616225063072) (lf 3277151))) (node (node (node (lf 2751602697) (lf 139648446742556) (lf 2751602697) (lf 2751602697)) (lf 11611185293) (lf 7449747535) (lf 13577299093589848621104)) (node (node (lf 5704491029) (lf 126455917625396) (lf 5704491029) (lf 5704491029)) (lf 34638307581975) (lf 122609976533143) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 139653010145376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1564735) (lf 69825364418639) (lf 3506487)) (node (lf 10773132748219717271556) (lf 11953868503918561476612) (lf 1612349146718330918) (lf 3162479)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 963883583311200390) (lf 991337)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 53331750412305) (lf 16980598971)) (node (node (lf 3691241495) (lf 117660629778496) (lf 3691241495) (lf 3691241495)) (lf 4094124059) (lf 53332555817045) (lf 3522833)) (node (lf 10551816850382935736334) (lf 106115691372719) (lf 140202699514015) (lf 3293511))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 114910844559501) (lf 1925283) (lf 114910844559501) (lf 114910844559501)) (lf 91880723694654925561987088) (lf 14295916691) (lf 1153060609606910172)) (node (node (lf 963857191810515078) (lf 1925187) (lf 963857191810515078) (lf 963857191810515078)) (lf 33539064504349) (lf 123709890978005) (lf 3227941)) (node (lf 8191075032088930599054) (lf 1581121) (lf 123709890961569) (lf 3359063))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 15906513101) (lf 140203773452463)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 990910679573217428) (lf 1153061709118554302)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138605) (lf 1826911) (lf 3326251)) (node (lf 1008911880453062800) (lf 9445602264933595480224) (lf 15906709701) (lf 3440993))) (node (node (node (lf 92368171745412) (lf 98966650126366) (lf 92368171745412) (lf 92368171745412)) (lf 15906218125) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036613654) (lf 999917878962077846) (lf 3252619)) (node (node (lf 103914654638235) (lf 138553901154406) (lf 103914654638235) (lf 103914654638235)) (lf 35738356211759) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 11611218085) (lf 14295801989) (lf 131407277777063) (lf 3309935))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 6912925767) (lf 1071984270166999206)) (node (node (lf 86321394720901) (lf 116558836432926) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 14966972615) (lf 1728691)) (node (node (lf 99516339626117) (lf 116560447045686) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 15034163412) (lf 3449251)) (node (node (lf 103914654638229) (lf 16913358972) (lf 103914654638229) (lf 103914654638229)) (lf 69823350956063) (lf 140202833862871) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 5436399625) (lf 15638249640)) (node (node (lf 113811198713999) (lf 1335363) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 6510223377) (lf 2072701)) (node (node (lf 47830836371463) (lf 12885884992) (lf 47830836371463) (lf 47830836371463)) (lf 16845873339) (lf 68725987057749) (lf 3408153)) (node (lf 88521357615255) (lf 140200686117023) (lf 1585320401457348688) (lf 3457353))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (lf 8560081976655523119240) (lf 1794255) (lf 1135037413930401964)) (node (node (lf 7674638256168252850316) (lf 17046683683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 1744981) (lf 2089087)) (node (node (lf 18790662152) (lf 16913031292) (lf 18790662152) (lf 18790662152)) (lf 68723839311917) (lf 123709890928845) (lf 3309863)) (node (lf 88521357631633) (lf 175926223011888) (lf 123709622460577) (lf 3178845))) (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (lf 7315365933) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 52232641372183) (lf 141304359002305)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472861) (lf 69825498701911) (lf 3391797)) (node (lf 1368227) (lf 1630403) (lf 129757943185572) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 56630687883271) (lf 1908841)) (node (node (lf 112710479126669) (lf 15771877406) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 14966972559) (lf 991285)) (node (node (lf 810733704834072708) (lf 12214689846) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953493673) (lf 14967087323) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 17046683768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (lf 127005875298439) (lf 1477224662940811272) (lf 1941739)) (node (node (lf 927837190414786694) (lf 14362632278) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 123709085556881) (lf 141304224768221)) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 68725987057693) (lf 3522841)) (node (lf 105014166282391) (lf 105015642808479) (lf 193520556802128) (lf 3195211))) (node (node (node (lf 10134560903) (lf 9664659472) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 5436448837) (lf 7449927727)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 1531274456545656852) (lf 210015244501054)) (node (node (lf 102815008792731) (lf 123159530176596) (lf 102815008792731) (lf 102815008792731)) (lf 95509714816837451367415836) (lf 123709890863261) (lf 3457321)) (node (lf 123705863954577) (lf 12953575585) (lf 9445746397716005191840) (lf 3342685))) (node (node (node (lf 2751537157) (lf 15771861020) (lf 2751537157) (lf 2751537157)) (lf 11879686285) (lf 1695823) (lf 7315529777)) (node (node (lf 5704425491) (lf 116560312827956) (lf 5704425491) (lf 5704425491)) (lf 12148056213) (lf 1540282755446259734) (lf 141304291885248)) (node (node (lf 51131384569877) (lf 15772418144) (lf 51131384569877) (lf 51131384569877)) (lf 139100905906333) (lf 69825498701855) (lf 3408183)) (node (lf 29140078370853) (lf 5704884293) (lf 1892455) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3506553) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137479) (lf 127007486173319) (lf 8121032807)) (node (node (lf 918828892453707908) (lf 11274616867) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 6510223439) (lf 25233924200)) (node (node (lf 3691175955) (lf 139650191573046) (lf 3691175955) (lf 3691175955)) (lf 12886376616) (lf 16846119067) (lf 3326223)) (node (lf 1302559) (lf 106115691405495) (lf 140202699579599) (lf 3342661))) (node (node (node (lf 13221666949) (lf 9663963152) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 647245) (lf 1941613)) (node (node (lf 10035389090457605750792) (lf 15436374118) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4362477609) (lf 123159329734800) (lf 141304224653533)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026805) (lf 105181121531399715726983196) (lf 3359007)) (node (lf 105014032031887) (lf 7084410014100092207262) (lf 141302345490641) (lf 3342667))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 7315497029) (lf 69826438094895)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 119311307415701) (lf 140204578824383)) (node (node (lf 120409073885339) (lf 14228062292) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 139103053717661) (lf 3244331)) (node (lf 123708011454621) (lf 106115557105825) (lf 1892579) (lf 3318163))) (node (node (node (lf 335881) (lf 10603487262) (lf 335881) (lf 335881)) (lf 15906218149) (lf 6375989319) (lf 1657385143260282928)) (node (node (lf 3556941829) (lf 12080472116) (lf 3556941829) (lf 3556941829)) (lf 170428463505446) (lf 999917878962176198) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 15435915366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35738356244535) (lf 52232641437727) (lf 3522871)) (node (lf 10773132750418740527108) (lf 14295867589) (lf 1612345848116068390) (lf 3211631)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 1035941177349128326) (lf 8121032745)) (node (node (lf 96216999387271) (lf 12214255651) (lf 96216999387271) (lf 96216999387271)) (lf 12819226767) (lf 6510223437) (lf 17114816731)) (node (node (lf 5838725143) (lf 123158187999296) (lf 5838725143) (lf 5838725143)) (lf 4228341787) (lf 68725987057755) (lf 3227925)) (node (lf 10551960965571011592206) (lf 106115691372703) (lf 8265145767599913156766) (lf 3342663))) (node (node (node (lf 1543577607) (lf 100065222246416) (lf 1543577607) (lf 1543577607)) (lf 11342749833) (lf 1695949) (lf 16980484301)) (node (node (lf 97317584773257) (lf 983075) (lf 97317584773257) (lf 97317584773257)) (lf 106114751783081) (lf 14698602707) (lf 1153060609606910140)) (node (node (lf 1543675913) (lf 1597547) (lf 1543675913) (lf 1543675913)) (lf 35738221977645) (lf 139103322218715) (lf 3309861)) (node (lf 8191210140627843104918) (lf 1441187619047702576) (lf 141302345474257) (lf 3424599))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 14027432077) (lf 131407143362735)) (node (node (lf 12013723795) (lf 15771959336) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 972894631594852500) (lf 1153061709118423230)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 106115557138589) (lf 53332690034775) (lf 3391789)) (node (lf 1335331) (lf 1597507) (lf 15906709669) (lf 3473761))) (node (node (node (lf 92368641532038) (lf 100066161770526) (lf 92368641532038) (lf 92368641532038)) (lf 8707709976289488437388) (lf 14027448519) (lf 2056403)) (node (node (lf 83418980840616371454885892) (lf 139650057355316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388631) (lf 999917328870719638) (lf 3260675)) (node (node (lf 121506840682651) (lf 139653412798566) (lf 121506840682651) (lf 121506840682651)) (lf 35738356211743) (lf 123710025195735) (lf 3326271)) (node (lf 12148088997) (lf 954875284410613892) (lf 128108608413863) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a24c9c37f0785 0x155c4384995880e 0x265e19a83410d86 0x266639488130fb9) (w 0x9624cdc3910d9d 0x124a1cdc39b074a 0x5a42c681c300ba 0x26761298293052e)) (q (w 0x1c9438787bd09dd 0x119404a499f828e 0x268e2b484ee9343 0x1ef24d2c59709ed) (w 0x1fac2fb49a7905a 0x13bc384c7c10e12 0x26a6203861b0422 0x1c944d5c82d0ed9))) (q (q (w 0x50c4d7c2f9135b 0x26ce2b7899a9363 0xbda4dac8231041 0x92c4dbc38f0416) (w 0x1bf439d875703e6 0xc37a86fb0dee 0x26ee34286069373 0x1b324dec1250285)) (q (w 0x7fc17849bf8c96 0x3124e0c68709a2 0x270e22580970142 0x27160bc80d702c1) (w 0x6340ca832502d1 0x27264d38724938f 0x272e039814709d6 0x1efc383882f0d9d)))) (q (q (q (w 0x16342c1844a8e0f 0x273e09482f8939b 0x20aa4e8c6990d79 0x4a427649d3905a) (w 0x275e38384ea93ab 0x59a4ecc1290af2 0x268a4edc2dd05b6 0xe8c12c49a3823e)) (q (w 0x208c39849dd8732 0x1a6437386c08e63 0x22440e8892693bf 0x208c3c249e192e2) (w 0x279640e87ae93c7 0x277a4f3c6990d81 0x20b43ec49e986c2 0x16b44f6c82b13d7))) (q (q (w 0x1a641b586c093df 0x184433c49f18dca 0x263c373892693e7 0x208c3dd49f5931a) (w 0x27e64f587bc93ef 0x89430449fb89d2 0x27fe3f187e093fb 0x280e2d68a018f16)) (q (w 0x16ae41889ff0b55 0x1afa502c70b1061 0xe043674a078d32 0x282e41687829413) (w 0xcca506c6e513cd 0x26ac3c14a0f8d3a 0x284e1e282f71423 0x1b0a162c2c504b1))))) (q (q (q (q (w 0x200250ac51b0c6e 0x1a0435f4a17905a 0x1cce38587329433 0x10f43ad87d70f69) (w 0x11e42744a1b8496 0x28761b086c088f3 0x1d7612587050eb9 0x1b0250fc4b909b9)) (q (w 0x1a7412c4a2186da 0x28961ba83c49447 0x962513c55709b9 0x208c3b3426b84d6) (w 0x23044a180169453 0x28ae0a680169287 0x20aa1d5c3ab04b1 0x28b61e28a0b9416))) (q (q (w 0x1e1c408c8131021 0x1f9e41687e6945f 0x92a518c69b0a31 0x1524506475b8eb6) (w 0x20ae50b882a9467 0x112a50bc5511441 0x1754243850f08c2 0x55428c4a358ba6)) (q (w 0x282c4df44c38986 0x1c3c3de84ea946f 0x5a51cc7d90f7b 0xf0a442c879110a) (w 0xff426f4a3b9422 0x116c22e85e4947b 0x284e1c08a1288b7 0xbda51fc3f709b5)))) (q (q (q (w 0x28ec17b4a418702 0x278c4104a438702 0x1d3440987869043 0x1a2435784dc93c7) (w 0x291e3518688948b 0x292621e89e50fed 0x1efa525c1ed0bcd 0x293641787bf9026)) (q (w 0xe1c1e24a4f89d2 0x294e40987a494a3 0x295e2198a558fba 0x1a6436d4a598b5a) (w 0x1dc6409877094b7 0x1b3c17b8a5d905e 0x1d5c40686fa94bf 0x1e441fa4a618006))) (q (q (w 0x298e21e87ad0dee 0x17942f482770c8d 0x29961b5825884ef 0x200c3a6c8130e99) (w 0x29961ac8a6494cf 0xbea4f5c9eb0ed9 0x13a2534c70f0eda 0x208c3d14a6b8ace)) (q (w 0x151428c47a38f76 0x18fc2f347bb82a2 0xd6c1b7825894db 0x29c60ff85e694df) (w 0x16b44f6c9ed0d9d 0xcac1dc4a738ade 0x1c0a53ac1c3037a 0xb6407347038e0a)))))) (q (q (q (q (q (w 0x29de16d86888e0b 0x1f0a351c4bf0d46 0x29ee3ba8a798fc6 0x297a53ec69b0d11) (w 0x16b253fc56f0722 0x28041e14a81894a 0x27ee4fd85a89507 0x13b2542c4a50b5d)) (q (w 0xbf43ba870b0f86 0x1c2c3ba82fa950f 0x1a8412c470b8f86 0x210c0e388609513) (w 0x2a363f187a89517 0x8ec2198a8f8ea2 0x2a4615b8621094a 0x524397c70d0e5d))) (q (q (w 0x2a5608981469527 0x1bee37e86fb0005 0xa4614c829107b9 0x51a37ec14f037d) (w 0x12fc5234a9780e2 0x2a660898142948f 0x1dda3a9c70d0ea5 0x2a6e17b87778e1a)) (q (w 0x10ca54ec22304b1 0x1dc54fc4a50c42 0x2a8e0a781909543 0x92a386c70d0ed5) (w 0x29542d7476b94c2 0x1a8416f868894c3 0x2a9e252842c954b 0x1b8a3abc7570495)))) (q (q (q (w 0x1dc2184aa986ea 0x1ec63d8843c9557 0x9621a8c35104b1 0x2012556c36906ae) (w 0x2abe3ef8805900e 0x1654558c1510a31 0x208c3934ab38d3e 0x1db452047678ece)) (q (w 0x201c3d3470f8e1e 0xb8255ac72b0f4f 0x23413f4ab781c6 0x2aee55a81489573) (w 0xf1255ec6410d85 0x15742d64abf8f0e 0x1dc039883a9583 0x1dc55d8a9e9587))) (q (q (w 0x2b1e4cc85ae958b 0x19042f34ac98292 0x2b3608e82fc9597 0xa567c9f70e4d) (w 0x6fa37ac6f70dea 0xe4456646f7829a 0x2b4638584ec959b 0x1cac3a7c8070e9d)) (q (w 0x26f44e484ec95a7 0x28143654ad5824a 0x18d454447c38f86 0x2a260908146940b) (w 0x1ca256bc1510895 0x2b663c387299026 0x2b761e28adb8286 0x1b7256fc37f05f9))))) (q (q (q (q (w 0x47c43f4ae18d32 0x10761f3841c95c7 0x2a02572c27b06e1 0x1b40a44ae78fb2) (w 0x3a428d84dc95d3 0x2bb625c84f895d7 0x17a2577c66b0b59 0x2b640a34af187fa)) (q (w 0x2bd608984ec95e7 0x2bde13d832706e5 0x52257cc3b30dc5 0x5340c74afb81ee) (w 0x2bfe04680c695fb 0x6540c780871455 0x16b2515c4d709a6 0x51a4fcc4ef13f2))) (q (q (w 0xff42714b01956a 0x2c1608981c29607 0x2c1e46b856711c9 0x2c2625e82dd0d11) (w 0x2c2e081814d01cd 0x1f92586c4bd05ba 0x12944fc4a939526 0x30422f84b0961f)) (q (w 0x20b43a54b118192 0x12f4513476d8eda 0x2c561c889d89627 0x6f258bc151031d) (w 0xcbc3444b1981ae 0x27943e843318662 0x2ba4f2c57d087a 0x1e2c1e340af8536)))) (q (q (q (w 0x1f862d787e10fc6 0x212a1a8c35d06a1 0x26b40a1435d80e2 0x122c56b49ad85fa) (w 0xf9c4e681c3037e 0x17a423185e6939b 0x2c6e1f684e295af 0x19ca58ec47f0b99)) (q (w 0x299c11d4b1f8c6e 0x2b6e56d83c694cf 0xf1a590c4b909bd 0xe1c3674b238692) (w 0x4a45434b258af2 0x2c9e5698148950f 0x2ca603b86210476 0x1884595c0770475))) (q (q (w 0x101c2bc84ee965b 0x2cc62548432965f 0x322599c0ad0381 0x192c3654b358146) (w 0x2ce6409882e966f 0xeee126824f0775 0x96259dc08d0329 0x1e8c21a4b3d8cba)) (q (w 0x2cfe2c284f68f47 0x2d0625f857f09ed 0x2d0e09884c109f5 0x1b7a5a2c1311285) (w 0xd425a3c3a10b0e 0x1fb25a4c361130e 0xd8c12c4b4b8fc6 0x163c36f435386a6))))))) (q (q (q (q (q (q (w 0x1ea65a587a886c7 0x5062198ab50281 0x65255ac4890cd1 0x175c3034b4b84ea) (w 0x2d3e4098802969b 0x2d462fa87e90ce6 0x17e24cdc5791335 0x2ce43f44b538c92)) (q (w 0x1fae40387ea9673 0x137a5aac5890ba5 0x10043064b578bc2 0x1e965a787a496b3) (w 0x12a421a8b4f8cf6 0x28c1524b5b80ea 0x2d7e4d3880e96bb 0x13aa5b0c14f0665))) (q (q (w 0x14045764a4d949a 0x2d1e3748b4696c7 0x25625b2c14f031d 0x17aa5b3c68b0d1a) (w 0xa4c1354b698c6e 0x2dae029860884d7 0x10d25b6c3ed0869 0x11742ea4b6f8952)) (q (w 0x2dce235809696e3 0x25ea381c7030005 0x1d421a4b758422 0x2de615c885296ef) (w 0xeaa5bdc0a30385 0x282c36843ab8762 0x19e43d284329417 0x13e25bec4a90c96)))) (q (q (q (w 0x192c3394b7f8b0e 0x2e0e32486e29703 0x6523c6c78f0f19 0x293459240318062) (w 0x204c3f44a4d8af2 0x204e2a484dc8fd3 0x2e161b2835504b1 0x21025c3c5d70c09)) (q (w 0x1e3c39c4b898572 0x2e2e51783c48e73 0x28b25c6c78d0789 0x17aa5c7cb25070e) (w 0x2e4e35e8b918cfa 0x281412c83ad0dbd 0x2e5e2bc86ce972b 0x2ba4d0c0331341))) (q (q (w 0x7a417040af80ae 0x1a9631a86a485c3 0x199a331c6310cc5 0x18c433246678c62) (w 0x106e1f3841a8ccb 0x131220fc3e7083d 0xf941ff44c587d2 0x8c60f3823087ff)) (q (w 0x19a2210c3e70841 0x18bc32346698c62 0x81e0f282068c8f 0x2bda55bc32f156d) (w 0x7941354af78d6a 0x2ad63188ab484d7 0x86231ec62b0c79 0x78c10e421983c6))))) (q (q (q (q (w 0x86e0f1821a843b 0x10421fac3e107e9 0x18b432c441187c6 0x7ce0f081f28cb3) (w 0x7d20fbc1e103ed 0x47c59741f583c2 0x28d61f28a34965f 0x11e24e6c1cb1399)) (q (w 0xae45ad44798aea 0x267614a899c96b7 0x2df2515c3e51455 0x444e14b7d8c26) (w 0x26e60f089b89387 0xa380c7010005 0x1bfc00146f98df2 0x1bfe3aa824a8007))) (q (q (w 0x9a2125c7590495 0x1eb421e42698ebe 0x1d663d7843c8eab 0x10f23afc7b30879) (w 0x1edc21e47ad8f6a 0x11f63dc847c887b 0x11f239bc82d0e6d 0x208c134447d905a)) (q (w 0x1c6e403871a84d3 0x1cd2396c7e30e59 0x1e3c38e47358f1e 0x1e3e40d87f48e3b) (w 0x1d5237fc81b0dfd 0x207437c47559036 0x1d6640e87588df3 0x1cf238fc80d0e3d)))) (q (q (q (w 0x20343a2473d901a 0x1e4e40687928e8b 0x1fe23cdc80d0f35 0x1fec00147af8ff6) (w 0x92e3fd824a8007 0x1c4a3afc7fb0ebd 0x1f5c38a47138fae 0x1e563eb87948e2b)) (q (w 0x1f323cec7d70f39 0x1f5c38047b38fae 0x1eb63eb87ac8e03 0x1c5a3bfc7810efd) (w 0x1e043a047178f02 0x1d263c087488e83 0x5a222c445002d 0xf9400b43e987d2))) (q (q (w 0x1e0649f801687cb 0x5a1efc3df002d 0xfac00b43e787ce 0x1106220801687d7) (w 0x5a224c449002d 0x24bc00b47b591a6 0x1ee648c80168f6f 0x5a3e6c947002d)) (q (w 0x24cc00b47d79296 0x1fd648280168fc7 0x5a3fcc93b002d 0x23b400b47fb926e) (w 0x20364228016900f 0x112a00bc863002d 0x22a42254015802a 0x2e005844a9037)))))) (q (q (q (q (q (w 0x206a008c0110895 0x7a455b444b917a 0x1e0645d87809037 0xfaa1efc8a707bd) (w 0x22643da43eb83d6 0x1ede45587b68f6b 0x1f323dcc8a50f71 0x23243eb47cd918a)) (q (w 0x1f8e45787e28faf 0x1fe23fac8a10fe9 0x22cc3fd47f9916e 0x201e44e88068ff7) (w 0x5a406c8391019 0x18845ad401790ae 0x208e006899c903b 0x270a416c1c71455))) (q (q (w 0x544a14839800a 0x21164c1800b0022 0xbe2431c37f139d 0x22f641988a98eee) (w 0x234e2c0858b0021 0xf0a476c27b0d81 0x101c47a4905945e 0x15dc2b987ac9233)) (q (w 0x24be32588f48aef 0x10d2499c335078d 0x2b3c2674937894a 0x14a407a81491277) (w 0x251e5308434927f 0x288a4a5c55d09fd 0x267636286c104e2 0x1dae10682130ed5)))) (q (q (q (w 0x9624e1c6990dbd 0x1bea511c2c90586 0x15843674a2b822e 0x126c251843c94c3) (w 0x2b3e08087b6956f 0x5225adc67f09f5 0x285433d4b9981e2 0x158c2d44b9b8b5e)) (q (w 0x2e7e16b8b60973b 0x2e861ee8a230d3a 0x2e8e0a382f50475 0x2e9633c86c90b59) (w 0x19ca5d3c2b7078d 0x8da5d4c62b0c5a 0x1eea5d5c1e303c2 0x1eee34d8593097e))) (q (q (w 0x2eb6260812f01cd 0x2ebe080814d05b2 0x23044c18a23109d 0x1d4c3978ba29763) (w 0x1f944058ba49747 0x4ac0018722974b 0x1eb43f8863c8257 0x1fc608b82f88e47)) (q (w 0x16a25d9c74f1029 0x2ede28e8bb58ac2 0x21fa5dcc59b1385 0x22525ddc917074e) (w 0x2eee5dd839f0742 0x50a5dec51d1739 0x21125dfc0ef022a 0x7b41784bc18b22))))) (q (q (q (q (w 0x2f1634e86c09787 0x1dee1a7824b0ef5 0x270a5e3c09d0385 0x1b9c2cd8bc9874e) (w 0xe00187209797 0x25a390c5211769 0x15bc3684bb588ca 0x42c26e4bcd8722)) (q (w 0x119c3604bcf8aae 0x119c2a0884497a3 0x2f4e34c8a070d82 0x2f562cc85931089) (w 0x3ac3804bd789f2 0x4400a87b897b3 0x21c0654bdb8016 0x2c00887d697bb))) (q (q (w 0x1b9c4e14bdf9316 0x2f8e31b867097c3 0x2f1a5f2c64b0be5 0x2340604bc7826a) (w 0x128c2d74be7813a 0xe361c686ce97d3 0x2fae032811b028d 0x2fb6315862d0ce1)) (q (w 0x28aa5f7c47b0ce1 0x1dc0a34a2b8242 0x2fce16c868897e3 0x2fd60e981c91069) (w 0x1b3a5fbc11d05f1 0xdd41ee4bf993a6 0x4bc09a894297f7 0x2d1609c8b4497fb)))) (q (q (q (w 0x2ffe14282890d99 0x300614282890da1 0x522601c6e7140d 0xb5418a4c0581d2) (w 0xebc5ae4c0785e2 0x30261d989c296bb 0x79c318829d14c9 0xe00180fe9817)) (q (w 0x522606c1ed180d 0x17ca607c06b01f2 0x21ca608c47708f6 0x2062609c36106be) (w 0x305e0a38c158e5e 0x30664c8859b1125 0xbc260dc0770471 0x125c3d84c1d94ca))) (q (q (w 0x30861b08a06983f 0x1f2c07780eb0a71 0x308e3d8875f0df6 0xbc4612c6810d81) (w 0x1b3a614c361184f 0xa1c0d24c2b86f6 0x305434b41a5850a 0x138260ac147050f)) (q (w 0x1dc2194c2d8972 0x16b423a86ca985f 0xdec1e14c318ad6 0x30d606780029867) (w 0x52261bc03907c9 0xde41e14c3980ee 0x129c21a4c3b8676 0x30fe1158306987b)))))))) (q (q (q (q (q (q (q (w 0x2a22620c0e905e1 0xfb46164a8980ca 0x311608687cc9887 0x311e3a788150d2d) (w 0x524624cad30479 0x313654688169897 0x2d261b088c51691 0xc1a627c0e91885)) (q (w 0x7240b44c51845e 0x12e408584e098a7 0x30de0f28c3698ab 0xf1c517ca2f0d2d) (w 0x316609b830698af 0x2f6a62dc55d09f9 0x100462d4bdb924a 0x31762b586ce98b7))) (q (q (w 0xbea62fc3830789 0x8241834c61823a 0x31964cc814698c7 0x301a619c33b1865) (w 0x1f8a633c10b06da 0x258c00a800b0022 0x16b452a843498d3 0x1df63be839498d7)) (q (w 0x31b61e289e30475 0xd244384c6f86fa 0x2d165a284f898e3 0x13fa639c78d0785) (w 0x295c2d74c758972 0x31de104823894af 0xfb43978c051859 0x16b46358c058fca)))) (q (q (q (w 0x30ae6158a1a98f3 0x31ee39487870785 0xf1263ecad90291 0x15144224a0b9416) (w 0x1a743614c7f8ab2 0x320e4d582f89903 0x10d25bac60d16e9 0x31da642c72b0f4e)) (q (w 0x84411c4c7783da 0x32262268844990f 0xf72645c74f0479 0x19243654c8d839a) (w 0x32c0d680c4991f 0x26ce52e89b2835b 0x324627b805d0275 0x2fac5df8c0f0df5))) (q (q (w 0x324e1f6843097d7 0x1eb2437c36d10dd 0x1ec264ac56b0ac2 0x15f264bc56b0ac2) (w 0x545ef457d8a16 0x166c4434bdf9316 0x2b4c0a34c9992b6 0xf1264dc23b15a7)) (q (w 0x16b43f2878d1746 0x11fc2584ba3856e 0x327e29785a8993b 0x13fa3ccc7990821) (w 0x328e0898ca18802 0x524652c9990b59 0x32a620c84fa994f 0x32ae085810d002d))))) (q (q (q (q (w 0x1e0a656cab70b5d 0x4141f34caf9906 0x32ce16b82f09963 0x32aa65ac7e50b5d) (w 0x29f42254cab820a 0x32de1f583e703d2 0x2afa65cc3811905 0x1e0c1e24abf8e52)) (q (w 0x199a65dc3811972 0x270c52d8cbd8542 0x324664884f8997f 0x1a9251bca370789) (w 0x13041f44cc18a22 0x331604781949987 0x282a663c09d0181 0xbc2664c56f070e))) (q (q (w 0x47444444d989b2 0x333624186689997 0x16b261ec0731879 0x333e24b842d08ee) (w 0x3102668c067028d 0xdfc17c4c41866a 0x13da66ac11d19a7 0x89c1234cd78802)) (q (w 0x10b4033841099b3 0x30442d64cdb886a 0x337603182469823 0x1c04515821705f5) (w 0x17ca66fc75b0eae 0x3046608847508e2 0x33860648029018d 0x13da671c56d0b59)))) (q (q (q (w 0x47456f4ce58b22 0x17ec244841e95bf 0x121c27a841c99cf 0x3740b444f580ba) (w 0x38607084c499d3 0x205a675c4a50b4d 0xa404b4ced93fe 0x25a014c0c70192)) (q (w 0x9bc01784690312 0x13a20c4c0c30192 0x201433844698aba 0x2df62038b7c99df) (w 0x2daa678c6370bd9 0x28e42d44b6b80a2 0x33ce32086be9473 0x6ea67ac6e715c1))) (q (q (w 0x269c4ca4cf78146 0x33ee255867a99f3 0x33f632684050be5 0x16ba67fc64b0da1) (w 0xb3a680c679155e 0x12ec2704d03852e 0x341e34788ca9a0b 0x2e1a684c5e309c1)) (q (w 0x15a42d64d0b8c92 0x4b409987b49a1b 0x344625c84fa9a1f 0x344e08681050f69) (w 0x13ba59ccb390be9 0x155c4ef4d15880e 0xa9c3394d1786ce 0x46409187029a33)))))) (q (q (q (q (q (w 0x11f268dc43d09d6 0x269c328840308f2 0x11f6415867088f3 0x287a415c07316f9) (w 0x1cc5b74a1f8a02 0x347e4d384ec9a3b 0x1b12690c7a10865 0x15742754d238a92)) (q (w 0x349e09c8d109a4b 0x6c60d881b50319 0x13b20dac1e305ed 0x26ac4074d29824a) (w 0x34b62eb86889a57 0x34be26d803709b9 0x50a49dc93b0285 0xdfc1e24d3181e6))) (q (q (w 0x159c1c087069a67 0x22a645487c49a6b 0x1b8469bc2a30385 0x34ee346892c9a73) (w 0x1a5a69ec68b1289 0x35064078d3f8c3a 0x350e1f18d29134e 0x2a9a6a2c5011262)) (q (w 0x2a341f083e30c3a 0x1a5a6a3cd3f102e 0x1b8a5afcd2916be 0x2b40e14d498d32) (w 0x2c762c28b1c9a97 0x1b826a6cc4d0861 0x188c2184d4f8b16 0x1b126a8c3e107c6)))) (q (q (q (w 0xd9c3604d5386ce 0x313662686969aab 0x354603b86231aa2 0x16346a54d5791a2) (w 0x35662ab86c29a97 0x356e40789a71a51 0xd9435f4d5d9262 0x7ca6afc6410d32)) (q (w 0x1a6450b41f38e7a 0x13e42808d3a9ac3 0x350e6a189310b12 0x1b0a6a3cd471269) (w 0x12b42e94d638c7e 0x27264e481429acb 0x359e27c848709f5 0x1b126b4c9c909d9))) (q (q (w 0x118426f4d6b8c7e 0x32bc1e14d6d89ba 0x35c61c88bf69adf 0x138a6b9c1d70ba1) (w 0x17427c4d758a8e 0x105427e4d7789ee 0x4d427f4d79826a 0x35f61ff85e89af7)) (q (w 0x173a6bfc05b09f5 0x15742e54d818396 0x1cc0a34d83892a 0x1b6c65e86de9b0b) (w 0xdd404c81c2997b 0x362620a84fe9b0f 0x362e34e851702cd 0x1a5a6c6c67f0d81))))) (q (q (q (q (w 0x18dc6ac4d8f901e 0x364e19286c09b23 0x5826cac3650d81 0x19fc6bb4d939b26) (w 0x2dc65b886c49b2f 0x36660eb835f031d 0x240c3468d451259 0x366e13e86469a8b)) (q (w 0x28c26cec5d70bd1 0x357434b4d9f8afe 0x1a3449688130972 0x240c30e8d4507c6) (w 0x1bac50e4d3d9a7a 0x4746a188829a8b 0x24c425c81430226 0x203c39789a71a52))) (q (q (w 0x18741f186971032 0x240c69e8d3b01d2 0x160434f85189207 0x120424186e09a77) (w 0x350e6bb83e69a7b 0xbe26aec67f0d79 0xe0417c4da18722 0x19e26d2c1251b47)) (q (w 0x191a6d3c2bb0952 0x12fc6bb4da984f6 0x36b652987869b57 0x19e2481c9031281) (w 0x201433b4daf856e 0x36c63f385f68cef 0x1b426d9c3810d99 0x44c17c4db593de)))) (q (q (q (w 0x36e630786969b6f 0x240e4a089031a8d 0x1b6a6a3c34118ad 0x15a42d44dbb8912) (w 0x36fe20f84f69b7b 0x37065328abd04b1 0xf0a6e1c4bf09f1 0x28941834dc58682)) (q (w 0x157424a85d09b8f 0x372e2a484da9b93 0x15246e6c6e513a1 0x37461f189a29b9f) (w 0x8726e9c5870db5 0xecc1834dd58e8a 0x23ac1858d569baf 0xcca6abc9030d1e))) (q (q (w 0x543db4dd982b2 0x376e4aa80110016 0x330a5cfc3ad173d 0x330e27e84f90832) (w 0x153e2a7808f0319 0xb126eec2970cd1 0x142c21e42c5857e 0xe3c50d4ddf88b2)) (q (w 0xe41034de18716 0x17dc14682189bc7 0x175c4fe4de58be6 0x33f63098cfc9bcf) (w 0x320612c8a6f1901 0x37a625e81050e09 0x367a58cc0d51631 0x37026cfc53f097e))))))) (q (q (q (q (q (q (w 0x59a6e0c3af0752 0x1b941b14deb8656 0x37be1d58ae09bdb 0x26ac6f8c12505f1) (w 0x9ec19082589be7 0x33926fac6c10d7a 0x190c2f54ce5897e 0x379e3128de69bef)) (q (w 0x37e615184910ccd 0x2c926fdc56709d5 0x50a6fec78313a6 0x129452b4c7b98f6) (w 0x38062b786ce9bff 0x306a701c68b117d 0x293260dc1e103c6 0x8ac5a64a4d823e))) (q (q (w 0x38161438142969b 0x225a60dcc471835 0x22fc1858c478c46 0x22d62fa88b49c0f) (w 0x382644b8c1b117d 0x522703ce070616 0x161c4e14e0b80e2 0x29040da88c706ea)) (q (w 0x1fac2fa4e0d83c6 0x26ac6c747eb8ee6 0x18740f18a411c1f 0x1b9445f88a3118e) (w 0x2906703889f0dd6 0x383417d81251159 0x26ac6a04e0d83c6 0x227c5208e0d1a83)))) (q (q (q (w 0xc3c44b4a419c0e 0x187452088a31836 0x306e10283fe9483 0x13aa520ca41117d) (w 0x80c565470b8e16 0x1dd43968bf09c1b 0x323441b4e1185f6 0x8e45d58071054e)) (q (w 0x78c34b88190ea6 0xc3c44b8c4703c2 0xdd41c088a306c2 0x78645f8e07113e) (w 0x227c0f08d410369 0x21da0f0c8bf1c0e 0x227c0f181e114fe 0x78652088b11c0e))) (q (q (w 0x6d443b83751771 0x231c6a081e318c2 0x381c44f88ad03c2 0x350417d41e1917e) (w 0x227c45f81e1024a 0x1b0a0f0c1e31c0e 0x146c31b8837866a 0x12ac2d7867b18ae)) (q (w 0x180427f48978576 0x1a5c45f46018d12 0x2ce253fc9ab101e 0x22d25d5c9bf0c96) (w 0x22d60f186490cba 0xe04451830f1c11 0x28525dcce07113e 0x1294542867114ca))))) (q (q (q (q (w 0x166c3718649116a 0x27fc4028125115a 0x203c40b88150fce 0x22fc1bf869710ee) (w 0x231c37386991146 0x6d417d83751772 0x22e40ef81e314fe 0x29044588e07113e)) (q (w 0x187445f41b583c2 0x157437041b5836a 0x297436641df8c92 0x78e23183fe83c3) (w 0x21de371867f09fd 0x227e08984011295 0x16ba451c55d166d 0x380c46148ad8a5e))) (q (q (w 0x129c2d741b5836a 0x22d6244841c9163 0x230e4fe88b98c0e 0x2fa2463c40115e9) (w 0x27fc5404a158a4a 0x297633f84e09483 0x49453fcd351bf5 0x2ee61608b3495eb)) (q (w 0xf0a5f4c4810ba9 0xb6c5b04c47870e 0x22fe34788be98c3 0x204a5b8c54d16e1) (w 0x226a646c4b90a02 0x366a0dac1b5117e 0x1b9c6af489b88d6 0x153e0ea854e917f)))) (q (q (q (w 0x208a6a0c62b1bbd 0x18ac3914823888e 0x11e62ba84788e47 0x2025d0c1c91741) (w 0xb4a03fc07f000a 0x12d2040c2d1049a 0x11e2168c4b7087e 0xd9c5d042d38932)) (q (w 0x1474292843c88f3 0x6d40788bd8896b 0x309c33f8d08896f 0x155c5d0c6c10d8a) (w 0x8e25ecc10b06da 0x296a6afc21300ca 0x27242754d9b8dca 0x1a6c2a28a209393))) (q (q (w 0x380e23186c49bbf 0x381e203811909d9 0xbda704c5030b9d 0xa242fa4e138636) (w 0x385e20385f29c2b 0x1a2270cc1250289 0x4642754e1b8d32 0x34ae69582f89c3b)) (q (w 0x15ee3ac87d10af5 0x1f623e8c40709d9 0x4346584e1f9a3e 0x388625f84fe9963) (w 0x7da711c28d0cb1 0x15a44b44e2584ba 0x159c44a4e278ade 0x1b8a713ce271112)))))) (q (q (q (q (q (w 0x15e42754e298cba 0x2cf2716c1291c57 0x173a59ec60d0c62 0x15443614be997d2) (w 0x38c62c384fe9c5f 0xd8a719c5011b95 0x9843914e35874e 0x2cda71bc6710cf2)) (q (w 0xed459949ef93de 0xe0465783c09667 0x13c02984fc9c73 0x16240978cc29c77) (w 0x1b2a71ec013000e 0x73c0de4e3f8ae2 0x38ae08f8e2a9c83 0x15ce08f857309d5))) (q (q (w 0x6d42b885751435 0x12bc256800a9c87 0x391e3728c089c8b 0x1382724c6410d79) (w 0x47c0a34e4b8d06 0x16b422885a89c9b 0x1dae0da876a9c9f 0x1be237ac1b50de9)) (q (w 0x6d438146f9836a 0x1bee0da86fa8e07 0x1d6a380c1b50e01 0x6d43ae475b836a) (w 0x1d5e0da87568ebb 0x92a37fc1b50dfd 0x6d4095424b836a 0x30ae0da8c2a8257)))) (q (q (q (w 0x1dea50dc1b51435 0x6d45f5477b836a 0x308e0da8c2297d7 0x30d2001c1b50005) (w 0x6d45154c35836a 0x337e0da8cde9457 0x378268dc1b51a35 0xe1c70041b5836a)) (q (w 0x1c043a3821a9bc3 0x1d7e3af87ca9c03 0x1160d080450345 0x68606780d10341) (w 0x175c11286250c0d 0x31ce63988328f97 0x19e26f0c3871bc2 0x4944e44e51894a))) (q (q (w 0x2c00887fa9ca7 0x10f272ac96f002a 0x1f9c2fa4e578e06 0x17d634b8211101e) (w 0x3966260813109f1 0x6ae0c981ab0329 0x1af2230c4611c05 0x3cc4324e038d02)) (q (w 0x9ec0ca4e5b81f6 0x79c54e4e5d84fa 0x39428a8166953b 0x1d543e385349cbf) (w 0x9ec13883dc8a6b 0x398e08f89c89cc3 0x3996126825306e1 0x89c733c4190c11))))) (q (q (q (q (w 0x15942af87b09cd3 0x39b61d586e29cd7 0xdfc17c8a111325 0x39c608684e09cdf) (w 0x18325acc20916b1 0x1a3c4c14e73844a 0x18bc31a86be9ceb 0x39e634689829cef)) (q (w 0x2cb273dc2090c19 0x18cc3188c2f16b2 0x39fe029841c9cfb 0x261a740c6250bcd) (w 0x17c3024e838d16 0x10646bd4e858c0e 0x3a1e34689549af7 0xbda744c68f11f1))) (q (q (w 0xd8435f4e8b8422 0x1a2c347898711f2 0x512746c62f0c6a 0x18ec50d4e8f8e5e) (w 0x3a4e108823a9d23 0x39da74ac72d1a61 0x9544c38b490dce 0x3a5e203842c9cef)) (q (w 0x18cc31a84b90d11 0x10043054e9985aa 0x2db603b8b6c9d37 0x3a7631786350d79) (w 0x378e2f38de30bc9 0x223a74fc40109d1 0x15742b486e30766 0x32ea750c6310c6a)))) (q (q (q (w 0x34d42774cbb824a 0x2fe43c14d358ace 0x1a5a752c3c51d47 0x152c2e84ea79716) (w 0x18cc3178a709d53 0x38ca538c68f11f2 0x12e46974e338972 0x18c47394eab8a92)) (q (w 0x166c3714ead8c66 0xdfc1c0888f1316 0x3abe318863506ea 0x374e31886351ba5) (w 0x3ac619b833f0eb9 0xc1a759c3471435 0xb3275ac3750226 0x163c3714eb78466))) (q (q (w 0x18d41ba86dc9d73 0x47c4cf4ebb8c62 0x3afe03b823c9d7b 0x1a3447c8e9912a9) (w 0x35fa760c9110d1e 0x36c44074d7f80be 0x1ffe3ae87fe9b63 0x286a761c05f083d)) (q (w 0xb941e34ec58c9e 0x28ee51d8df09d8f 0x27ba764c7e71c2d 0x1b42765c567094a) (w 0x159c0928381117a 0x3b364d387d0917b 0x37966f287010e8d 0x159c69a85f114bd))))))))) (q (q (q (q (q (q (q (q (w 0x22f60928381117a 0x297e25285670b4d 0x2cda63ecc7d078d 0x2a12527c407149e) (w 0x3b3e0798d359526 0xf1c51b878d1749 0x16420f4ba5894a 0x3b4e0368a2a9da3)) (q (w 0x1b2a76aca2b0ead 0x30d232ac56b0caa 0x1e5c1fa4ed7804a 0x14042e64ed98e06) (w 0x4b45854edb8b12 0x16ba585c4bd05ba 0x3b7624f843508aa 0x1b3276fc60f14e1))) (q (q (w 0x15247434ee186f6 0x260c31786350d86 0x1e344b783c7066a 0x260c30f86971032) (w 0x260c74188df056e 0x3a363758e8c9d0f 0x1ac3804ee39306 0x1dc21a4ee58292)) (q (w 0x24947718e829dcf 0x3a1e4b789831d0e 0x19e43258e7d12f1 0x205c54688190ea6) (w 0x187c34b8815100a 0x23e273ec4a51306 0x1b0c5a48ee39cea 0x19bc49285af0a36)))) (q (q (q (w 0x95431a8e7d056e 0x1a5c40b89ff0c5e 0x260c46f861f1d0e 0x31dc2f54e7d930e) (w 0x3b9c20083ed0c1a 0x192c4bc8077185e 0x18cc31786310ce2 0x205c54688190ea6)) (q (w 0x187c34b8815100a 0x3a1c73e84a51306 0x31de4c1868b11be 0x244444783b31d71) (w 0x18d42758125023e 0x146c41b488f8c62 0x18bc31a85a9078e 0x205c4ff88190f1a))) (q (q (w 0x3a1c46f861f0d2e 0x33d449248379306 0x31dc4c58631106e 0x20de4c18e8306ea) (w 0x31dc4c58e771dc5 0x46409187029cef 0x24943458e769cfb 0x1e34741c3c51cef)) (q (w 0x237c30f86971032 0x2aa241bc983106e 0x31dc4c586310c6a 0x1e3474188370aba) (w 0x237c30f86971032 0xadc73b48379306 0x20de4c188df106e 0x13a44bc84011d59))))) (q (q (q (q (w 0x1f2c4bc48df966e 0x2aa63728eba92f3 0x249263bc5491d39 0x3abc7604e779d1a) (w 0x36e45384e839306 0x18c459b897894e3 0x20dc538880f13a6 0x262c1c089111306)) (q (w 0x269c46f46319552 0x203c6f9891113a6 0x237e4c1883714e2 0x18c446f888f1315) (w 0x20dc538880f134e 0x261c4c18e771306 0x223e3728dd28c63 0x20dc5388bf9101d))) (q (q (w 0x223c4c58e831306 0x260c31889631cee 0x260c345898712de 0x223e15983c08c63) (w 0x98433848df868e 0x290440b49798cf2 0x20da538c6971483 0x2cda554c9831dbe)) (q (w 0x374e4078bf993a6 0x260c3188aa914e1 0x2aa622c86708c63 0x20dc73a830b11f1) (w 0x262c6d28924906f 0x255463b86e50dd6 0x1ddc41b89111cf2 0x261c4c186971032)))) (q (q (q (w 0xab43ad483792de 0x23e4174868898ef 0x12e436184dd0d1e 0x39e44aa85490a02) (w 0x18bc31a883712c6 0x25bc4c389830c66 0x159c750898a85d3 0x49402082fa8c67)) (q (w 0x18a46118a84906f 0x18c42af8565127a 0x21bc3614629803a 0x128c2d7851b0a5a) (w 0x18a2437c62f0c6a 0x4940a18147106e 0x1ddc31886331222 0x27fc43788190e5e))) (q (q (w 0xba44c18697102e 0x146c5424629930e 0xcd4319c6c30c63 0x18bc31a8eaf0786) (w 0x24945a4863290df 0x258c74c891110de 0x18bc12a86350c52 0x205c4ff88190f1a)) (q (w 0x39e44aa89830d2e 0x260c74482e9130e 0x260c34589830c3a 0x11cc23b842c84ab) (w 0x1d6a314c3ed05d3 0x363a317c38506f6 0x15446a946338fce 0x42458146358dd6)))))) (q (q (q (q (q (w 0x23e610485f890df 0xf02488c0330329 0x11d450d4925945e 0x2416482869688eb) (w 0x16ba49ec2670cf5 0x318c11b49558a36 0x11ec239867892c7 0x25be2c78e4688e7)) (q (w 0x25fa4c1c6e51385 0x25ac435897d1ac2 0x22044b7892a930f 0x8724c5c91f1202) (w 0x28be11c823d0506 0x2f82581c0710479 0xb546eb4c63874e 0x358648a88931322))) (q (q (w 0x8ea6c7c2490439 0x389411d4e47856e 0x53c0dd4e758472 0x39e615d867a9cef) (w 0x11e43708d0307b9 0xe9c1af86e7117e 0x23fa681c2550392 0x21f447e88f312de)) (q (w 0x15447044e8391ce 0xc1a704c1d70dd6 0x1bac1ee899d0522 0xadc5d44e8784aa) (w 0x3a266ea87569753 0x1822746c3091229 0x8c11e4e99845e 0x1b9450b4e9d803a)))) (q (q (q (w 0x3a8634c890b10ba 0x3a1a73ac73f1ce9 0xe2c3674c25984a 0x3ab632085ea9d0f) (w 0x19d2757c09d00c1 0x3ae6155823b051a 0x9541d088a50755 0xde41c187569d77)) (q (w 0x10f43a4821c9d83 0x17aa76fc403080e 0x27a44b946bb8d76 0x24a2771c97511e6) (w 0x95447488a5183a 0x3ba61d08be0983b 0x247a775c6eb12e9 0x24aa776c6e70dca))) (q (q (w 0x2202775ceed1dd6 0x1b7a776c9011812 0x1a42184eef8742 0x8442fc4ef18812) (w 0x247c18488f29de7 0x1e5439f4ef59216 0x3be604281709def 0x239c47486991ddd)) (q (w 0x23fc47486e711fe 0x3bf632e8d9a9df7 0xf0a77fc2b70cf5 0x9541cd4f0182de) (w 0x96612a82588737 0x28d241cc2551071 0x9544ee4a3584aa 0x29be12a8a6e93bb))))) (q (q (q (q (w 0x9da556c2551559 0x9541a8427784aa 0xd4e12a835286a3 0x9aa4e6c2551399) (w 0x9541d5426b84aa 0x2e1612a8b848757 0x2e52532c25514c9 0x9540054b9584aa)) (q (w 0x11e612a84788017 0x288a4cec2551339 0x9540084a2384aa 0x5612a80148023) (w 0x3702469c25511a5 0x9546fa4dc184aa 0x37be12a8dee9beb 0x3202162c2550589))) (q (q (w 0x9547224c8184aa 0x39b612a8e6c9c8b 0x196212ac2551539 0x2a76338867b0512) (w 0x21f44748c6311fd 0x3c1613281f69e07 0x19c432c82ab0cf5 0x3c2600588069e0f)) (q (w 0x15ea785c37d0eb5 0xe260da8a1b0712 0x1fd22bdcee3123d 0x1f32771c00b002a) (w 0x443fc4f0d802a 0x1b6a787c00b002a 0x10042764f118cfa 0x540088f089e27)))) (q (q (q (w 0x2c00a87b49e13 0x115e22b86709e2b 0x1b7a78bc3b504b1 0x19045034ebb9d76) (w 0x3c6e043803a9e33 0x3c326cec6251b39 0x1d6a786c00b0022 0x13b278ec337067e)) (q (w 0xed469c4f1f8812 0x38a61da8e289a73 0x279a69ccd391729 0x33bc40a49e794de) (w 0x3c8619d890499df 0x302791c1ff1b39 0x1b944f34f258146 0x3c9e0a7825893cf))) (q (q (w 0x29bc0ca818f011a 0x3cae69d80149e53 0x21ea093c1271e3d 0x3c7e47188cd12de) (w 0x3cb61d783a904b1 0x167a797ce8d11f9 0x167e4e18ae1091a 0x3cc611080a900c1)) (q (w 0x5a799ce5d0d85 0x3cd600580150022 0x2f6a79bc2730d89 0x29943604f398c7e) (w 0x3cf624a84349e77 0x279a79fc6250c09 0x19f459e4f419dfa 0x3d0e12c82551c52))))))) (q (q (q (q (q (q (w 0x3c3625684af1e19 0x3c527a0c5511e81 0x447714f158022 0xe5e1cb82589dc7) (w 0x9627a2c64f0cf1 0x86a5b2ca6f16ca 0x11c421e4f478516 0x16b45db8e4f1cfa)) (q (w 0x11c61f1856701f2 0x242a7a4c0d5100d 0x4b43dc4f4b8612 0xccc12c4f4d8266) (w 0x3d462118e369e9f 0x1fea1cbc39d072d 0x1c0a1cec12d0266 0x1b327a9c0ef01f2))) (q (q (w 0xfc2184f558ca6 0x203c4d3840909da 0x1fd27abc817151a 0x2ad43e54f598616) (w 0x1bf412c4f5b9bce 0x29bc79946fd9e5a 0x1a1418383af1e5a 0xebc69b4f338cfa)) (q (w 0x34de4fe8607156a 0x250a7aec4510859 0x18227afc133025a 0x2ad430348b99172) (w 0x3d8e07a88709ec3 0x13a27b2caaf0cf1 0x29e44ff84eb08e2 0x3d9e6fc81c088e3)))) (q (q (q (w 0x2b2a049c0930315 0xc2c47d4f6983fa 0x12bc4224f6b8d1a 0x28145cf4f6d895a) (w 0x347c4004b9f84b2 0x1c263848d289edf 0x21127b8c5691471 0x11742e84f738b1a)) (q (w 0x3dde2ca88449eeb 0x34825f3c07917cd 0x9627bcc2d30806 0xa4c0e14f7b8c82) (w 0x3dfe2038ad49efb 0x10042038f4312f5 0x78c2f34f438aba 0x202a7c1c5e91f03))) (q (q (w 0x19243034f858f1a 0x1f127c4c6cd1f0f 0xdc0f14e8f9d1e 0x26f20f1c5e90bce) (w 0xacc3ad4f8b957e 0x2f9e1638be69f1b 0x27e27c7c837028d 0x3e462b2849b081a)) (q (w 0x2172748c6391d21 0x2dba7c9c7f50202 0x3e56401807314a6 0x3e5e11186690c09) (w 0xf12415c2a71055 0x5444224f859f0a 0x3e6e305897a9f33 0x1cc15d8abf028d))))) (q (q (q (q (w 0x3e761b482f0957f 0x10044bd86491e7d 0x10b479fc7d10ce2 0x1e9c4028a79092a) (w 0x1dd431b81cb0b9a 0x38bc448855d0ee6 0x1a144ec89d705f2 0x2834178898f0d02)) (q (w 0x3a47b184c906da 0x140c0ff868d024a 0x3e7e28d84c709ca 0xbe43ba872d1379) (w 0x3e7c7d1c1251f43 0x3e7e3468971131a 0x29e424a8f3f1a51 0x18dc0e585cd100a))) (q (q (w 0x22442ae87730eea 0x27644eb82f91c5e 0xbc44c786810d0a 0x3d8c1b68551141a) (w 0x7fc346812501d2 0x276626384e50a06 0x133c0a284251a51 0x1dd44fb872d14f2)) (q (w 0x3e7c4ec82f90ede 0x1a344b8898d024a 0x276634c8dec8edf 0xe041bf898f1122) (w 0x25c44c6876f06ea 0xab41e2476f8d1a 0x38dc3128d0a9bdb 0x101c201880512f6)))) (q (q (q (w 0x50c56a872b0802 0x149428e84a50996 0x2a12265c68d024a 0x494685c2f913d6) (w 0x1b8a265c76f0996 0x21142ce8f3f8cc2 0x394a7cfc6871566 0xbc40748ad51e86)) (q (w 0x18fc5cf82531f3e 0x21c41b686c30c82 0x7fc460851b0a52 0x3e347284f438d32) (w 0x19c32488050e02 0x12944a386e30fbe 0x3bc07c84cd150a 0x157453f898f0d32))) (q (q (w 0x133634681251472 0x24ec39784231969 0x3d0c266814315aa 0x1a340928a7f131e) (w 0xddc1bf837d1122 0x26343b784cb06ea 0xc3c49389130d22 0x132e3468f6b1206)) (q (w 0x10ca266cc85028d 0x132c47d476f8f4e 0x3b3439244cb8d1a 0x29fe18488a49277) (w 0x211256ac65b1b35 0x162c4224c858cb6 0x16747bb4cb58b02 0x3dae287855a9e87)))))) (q (q (q (q (q (w 0x7540a380731079 0x22a645487d09eef 0x33c27c6c0670289 0x37e43714cf187da) (w 0x1a542654fa58386 0x3e9e10482fa8997 0x1f327d4ccf90fb1 0x398a7d5c12d0266)) (q (w 0x347c6904fad8ad2 0x7cc7604d21880e 0x3ebe37d8ec083e7 0x3ec603982bb18f9) (w 0x22427d9c3af060d 0x29ec4314fb5962a 0x163c6c0486393aa 0x36060a8818c93ab))) (q (q (w 0x1036207840d1cad 0x395e361863f1089 0x9627dbc7a50ce1 0x25c27dcc2c70582) (w 0x249c4fa86eb0ace 0x1c043174fbb8d4e 0x3efe15983c69f7b 0x3f0629f854d1089)) (q (w 0x3c2a7e1c41d0c19 0xed45704f0b86ee 0x196c52d4fc58cba 0x279e2a889e69f8f) (w 0x26727e4c3350329 0x15e47314fcb857e 0x159c604898e9f9b 0x3ba44c74fcf8aba)))) (q (q (q (w 0x22427e8c55d0af2 0x10ca7e7c5691f9e 0x1ddc6d14fd3894e 0x2df615d8b7c9fab) (w 0x10327ebc11f0285 0x3f662748a15177a 0x3b8e2ca859d1dc5 0x16b27edca6f0d81)) (q (w 0x169a7eec671155e 0x124453a4fdf8992 0x2dba7f0c65f091a 0x22fc1cd4b6f80ea) (w 0x3f9624689c29fc7 0x39427f3c6990dba 0x288c1ee4fe9900a 0x3fb674784ea9fd7))) (q (q (w 0x512747ce8f0fa1 0x3c645ca4c499892 0x2e564e183b514ca 0x308a7f7c55d1391) (w 0x28545db80650936 0x3e40a38a390b5a 0x269c3ec87c50e5e 0x9625dbc56709d6)) (q (w 0x74443d4ff196c2 0x3fd605482589fe7 0x277c233850f1089 0x3f9c32e8b85140e) (w 0x22fc1cd89c319ea 0x15d47a84ff79182 0xbe427584ed0d92 0x1a5447d4f5187de))))) (q (q (q (q (w 0x3fee00f84ce9ff3 0x18847fec30f11c1 0x40065c283dc9fff 0x33d2801c61f11c9) (w 0x33d67f18b850cba 0x277c4e1850f0b3d 0x1974303459f9fc6 0x401e30f88daa00b)) (q (w 0x1822804cecb12e1 0x2edc4b84f619ec2 0x3d8c4a0898103ae 0x26043538bb6a017) (w 0xc2448981251282 0x403e2b38e52a01b 0x276a808c11f1121 0x276e0e181bb0b06))) (q (q (w 0x3fc6183822b1fe1 0x3d8a809c63f140d 0xbea704c4c71c12 0xc2448947eb8fd6) (w 0x15a46818890a02b 0x13947b18e0912e2 0xf72681c55d1182 0xc244664fcb9f96)) (q (w 0x1d9e3b382e6a02f 0x211280cc68d1ff1 0x25c45b8855117d2 0x3d8c6ef900b201a) (w 0x131c28186a71fda 0x49403b836109ca 0x20147a884ce96e3 0x1cac4fb89ab134e)))) (q (q (q (w 0x51428d87270e4a 0x25c44f08e090b9e 0x15742bc85670ae2 0x131c28186a716e2) (w 0x1dc4a0901909ca 0x40643109015024a 0x3b9a5b8d0191ffa 0x269c3d387d91fbe)) (q (w 0x4942758fed0f82 0x1294310901500ee 0x23847ff84ca8f83 0x1bac7dd89710f82) (w 0x1a3480c898116e2 0x3a3c68189a88f83 0x8cc0928ff712f6 0x244c7fe8ff900ee))) (q (q (w 0x27d44c78ff90612 0x1f0634687c10d4e 0x26a612c82552009 0x96412a865f0c0d) (w 0x229434d869d17b6 0x1f04346892696e3 0x340e7968ff08f83 0x3022630cc6104b1)) (q (w 0xeb478b4e099e86 0x3a3e2a88a0c875b 0xb3278bc65d1bdd 0x3d4606580c3052a) (w 0x3c7224ec49d0b59 0x3dea7efc20b0e02 0x3cb46304fed8d3a 0x1af2630c6c30c82)))))))) (q (q (q (q (q (q (q (w 0x378a7f8c63f0ab2 0x51a6f1c6bd0cfa 0x185410e4ff780ca 0x18bc1318235047a) (w 0xf1c38083850e8e 0x1d44091813f078a 0x3bc07c8bb70f16 0xadc35384711976)) (q (w 0x329a10ec5670f82 0x754064447180ee 0x1b047f686c4976f 0x12942384cbb94de) (w 0x3ff631b8efe9fdb 0x31f27d9c22b1f65 0x3cdc5654c7d80ee 0x39146704f378c82))) (q (q (w 0x40161a08c7c9fff 0x3c72805c6c90cf1 0x2a3c49b500d855a 0x32ea547c01d1d3a) (w 0x19745a650158aa2 0xe0c6ea8ec0a033 0x19347624dd586fe 0x280e50183c69d8b)) (q (w 0x1d444d389ff1fb1 0x2b6a7ecc5690e96 0xadc562847109ce 0x1454262501b894a) (w 0x29dc19980e581ca 0x1a411d451585b6 0x2a41518fc280d3 0xcc5da4fc3815a)))) (q (q (q (w 0x38862c88e20976b 0x2cca755c5011d55 0x1ba471a4b338b3a 0x2ea630f8ba89c6b) (w 0x3a4a80ec6111701 0x2ab45cf4e938c32 0x2dbe3108b6e973f 0x3a427f0c65b1fc1)) (q (w 0xf8c2064e918c56 0x3b163168ec4881b 0x38527e1c29b1f85 0x12647bc4e15842a) (w 0x2dc633e8b709ef3 0x3e7a76fc4091dbd 0x71c5f34f9f8d02 0x3dc608f8f7097cf))) (q (q (w 0x3e7a76fc3e31dbd 0x29bc6304f9f876a 0x3cce0f58f3298c3 0x37d25d2c6131749) (w 0xbe280fc9c31dfa 0x408e4d5902186ea 0x1c92812c0771c31 0x163c5ca4a6994d2)) (q (w 0x2a1e1bf8a86a04f 0x2d427d1c3811f45 0x3da412c4b518c6e 0x40a6630867d0d3a) (w 0x34da815c0730291 0x1a041834d37844a 0x3dce2c18f72a05b 0x70c0df80ad1f31))))) (q (q (q (q (w 0x40b4717863f1ee6 0x72c814821f075e 0xcd41a088710aa2 0x30e44704e2f9182) (w 0x40a613386729f33 0x1bf67968b7b0df9 0x1e2c5bdc2091b8d 0x27243968b290226)) (q (w 0xc2c4708f99056e 0x1284721502f85aa 0xe1436482631b5e 0x1e2c1e283c706f6) (w 0x1cac3968c4b100a 0x3e6415b80770c42 0xc2c4a0898111c2 0x244c4c787c1205e))) (q (q (w 0x3e8c4c7502f9ff2 0x1faa7d1d02f0f82 0x40be108864b0c2a 0x281a5c6cb8d0f55) (w 0x2f4634c8e0917a2 0x28344f88f1714c9 0xeac5328f18a063 0x398c2ae86df0762)) (q (w 0x84430a82369e33 0x21c45cf8e2912f6 0x286c12d834504c6 0xdf43a787e5142a) (w 0x2b6c395872f06ee 0x25044c081431f16 0x157c44882b71182 0x394c2ae85690aca)))) (q (q (q (w 0x394e7d186991ff2 0x244a669ccd31121 0x139c5624f8b824a 0x4042819c4a508e2) (w 0x3e8c819897112de 0x1ffe3ff8658a023 0x3ae27c5d0111f15 0x1d3c4028edf0e46)) (q (w 0x312c39583ef04c6 0x2ca42b2855f099a 0x406c03b8143158a 0x129415b862108e2) (w 0x1f044a089810d4e 0x3c6444843ef9f16 0xfbc4b8896f0dca 0x1a647fc88c11226))) (q (q (w 0x1f021f7c8e11f46 0xfbc4708f8b1ca6 0x1ddc8138cd288e3 0x1f0446084eb0f8a) (w 0x1b941f788e11f16 0x3fe47d1847112e2 0x1b9446090268f8b 0x101c1088a8699a7)) (q (w 0x15344228ad512f6 0xefc19a8a0d0a7e 0x334c448837f195e 0x11c44b887c50aba) (w 0x238415b8f8b07de 0xefe7d18ff90f82 0x78c4d483591965 0x25ec0ff85d71596)))))) (q (q (q (q (q (w 0xefc265860f0c26 0x3fe44608981098e 0xb5c4d443bf9f46 0x11c60a881be87df) (w 0xefa3e2c2111485 0x23844a08981043a 0x39b210ec971131e 0x1974183860d09ea)) (q (w 0x175c28a82590456 0x357c6114a438756 0x3f647c8851d0a4a 0x3bc07c811f1ee2) (w 0x101c5484a878c2a 0x3d7c6eb820900ee 0x290c4bd8a871122 0x131c35384e505aa))) (q (q (w 0x25044c08699077e 0xc543e0836d1182 0x301c0f68203040a 0xefc0748f6306da) (w 0x8747fc87c1077a 0xed479f421d91c2 0x8744b84a438b3a 0x8442038708843b)) (q (w 0x1742657c621150f 0x194c5054cb3895a 0x357e7be8a7499a7 0x394e0e58f730ba1) (w 0x3dcc0568f5f0385 0x293444881cb1e5a 0x81431f8845062a 0x3a3c61386c5131e)))) (q (q (q (w 0x9341de836d1bbe 0x154480a87c111f6 0xefc0748f6301f6 0x21126efc8c1043a) (w 0x15745274eb9895a 0x3cb47d981c312f6 0x3b7e46082d51ebe 0x26ac76f8da51225)) (q (w 0x96411e80a90e96 0x53c03b86211286 0x22440e5818f029a 0x7b41018205171e) (w 0x3d8c2a8836d180e 0x263c46083bf01d2 0x1bac49382b70dca 0x3fe410e8ddf11c2))) (q (q (w 0x36964df897a843b 0x377e15982ad0eb9 0xdb44c783ef05e1 0xc2c4898f6315ea) (w 0x175c7b48ff903fe 0x3a44b8861312f6 0x183c3e088c1077e 0xfbe4c0821d0996)) (q (w 0x3ae2265c65f0839 0x2afc2e6884f08be 0x63c0ca81510a06 0x275c448855d0396) (w 0x3a3c4c78381162a 0x244c1b68551024a 0x131c272830b1ec6 0x1f0410e83bf01d2))))) (q (q (q (q (w 0x236210ecff907de 0x187c44c43bf8c3e 0x876346821c87df 0x192418383750da1) (w 0x44c304860b0d0a 0x274c53584eb0802 0x96222fc567134e 0x1b023e0ca65178a)) (q (w 0xb6c4d449d78cfa 0x18bc669875a978b 0x3ae608c89c899a7 0x403419b833f19a5) (w 0x3b7e09184ea99a7 0xc5a78cc4ad0b99 0x154c78a4f71877a 0x3d942d64f7d8a82))) (q (q (w 0x2c4e0818b129ecb 0x3c0a7c5c3a11fcd 0x3c0e2ae85670ad2 0x329a7d1c9990285) (w 0x155c6a94fd98ace 0x404667a89de9aa7 0x40567e78fed11c1 0x40544708fbb1fd9)) (q (w 0x267280acf711226 0x2d7280dc3dd0586 0x2e141e9822b191e 0x1c944e986eb2036) (w 0x18dc5c94b5d873e 0x312c33d83ed03da 0x1dc15c84a916de 0x397c3444b6f8c42)))) (q (q (q (w 0x70409682ff1b16 0x2e142ae80a30386 0x406c5ae836706aa 0x1bac4f08891073e) (w 0x255c2a49011131e 0x23044938971043a 0x263c5b7884f1c56 0x1c944d388c12022)) (q (w 0x175c39588050f4e 0x25c42a489270dd6 0x23847cc821d12ae 0xbfe7b88913202a) (w 0x522549c0771525 0x1dc3118b5d850e 0x2e4e34788e696df 0x23b634c88ed13a1))) (q (q (w 0xbfa647c68f11d1 0xbfe17f8d0716de 0x8746c5c68f11dd 0x3e6632d86e29cbf) (w 0xecc4958dc511fd 0x1a3c47f501586ea 0x40d63118696a067 0x962535c3e314d5)) (q (w 0x190469150378456 0xf0c80683c4a073 0x341a81dc62f201b 0x4240ca503da06a) (w 0x34942e6503f810e 0x410e05281c2a083 0x15346ed50458b1a 0x120406450478a7e))))))) (q (q (q (q (q (q (w 0x17aa824c0a50386 0x1372825c63f07ee 0x2c24826cd2f021e 0x40b2827c69b0976) (w 0xf74360899d0456 0x414e34788f2a0a3 0x1b0482881e72059 0x1a147e189daa0a3)) (q (w 0x41441b38b851f66 0x44c08f887d073e 0x2274375854909ca 0x415610e8956a0a3) (w 0x40564c790151f31 0x3d0c3718ab31909 0x263a642c6450de2 0x92c3be50579bf6))) (q (q (w 0x13a43e1898e8497 0x2244200864917a2 0x3f3c7318de70f96 0x15042a988448efb) (w 0xc1c5e286f08f87 0x44c08f88911e5a 0x10046b488c1044a 0x175c3128de71ed2)) (q (w 0x91a5e2c2ff0efa 0x122473f8e091bba 0x18946f387cb2096 0x3f3c73188910bae) (w 0xb9c0f6822509ca 0x3776149825897a3 0x2f4435c85d71d01 0x2f1419a82e703da)))) (q (q (q (w 0x2ee25e2c2ff20aa 0x9ec12c8371038e 0x213c18382db1c06 0xf1c1e180b506ea) (w 0x146c24a877d066a 0x16b444880630226 0x3f5c0a481430b52 0x8947e788c1124e)) (q (w 0x15742b39014816b 0x1abc3e185a910e2 0x413a357c51b0aae 0x321432288450a0a) (w 0xdbc282904c8efb 0x96432d877d0d86 0x1a1434382db05ba 0xecc6eb8e290dc6))) (q (q (w 0x15742b3898f0d32 0x224408986af1502 0x2d44608fd70286 0x28a439689ff0f0a) (w 0x8942728bc50ed2 0x23ec4b882ff20aa 0x1abe2ae8a80816b 0x2ad205ac0b51225)) (q (w 0x1a0430389fd1f66 0x1df611286c113ae 0x175c8258f731a6d 0x44c4ab82e703da) (w 0x87408f889112de 0x1b41598fbc978b 0x1e140a483c70786 0x2f463b48a290e5a))))) (q (q (q (q (w 0x73c4b785d71a6d 0x26045e88bc4990b 0x263c09181191282 0x3ec442781cf12de) (w 0xcd45e2c11f1122 0x249c4ab85490efa 0x22444b7811311f6 0x2f46312821d023e)) (q (w 0x3ec44278fef1909 0x255c2a4877d066a 0x230a642c21d12de 0x4cc2eb88c3844a) (w 0x249c2728c851c13 0x2c944c74c8597a2 0x8744ab8549141a 0x1a647f786de9cc7))) (q (q (w 0x311c63d898f06ea 0x274c3c58e63066a 0x398e7eb87250e5a 0x398c44886251909) (w 0x23ea5e8c92717a2 0x44c5e28c859c5e 0x38246424bc591f6 0xc1c3428d36990b)) (q (w 0x31ec4e483750aba 0x213c0e786e5044a 0x2f146428e091f62 0x39947ad4bc589ca) (w 0x2f165e28926990b 0x12a43b7c76f0e55 0x2f12704d02b00e6 0x3f344484bc58c4a)))) (q (q (q (w 0x2f44372898f178a 0x2d617f80b51226 0xbfc05a830d1225 0x2f1622f87d8816b) (w 0x2f460a18eb50785 0xf1c0a482a719b9 0x398e159862e9c5f 0x2a062b38bc51501)) (q (w 0x3c242a9863f13a1 0x23fc604859d0b2a 0x23cc7d6887d1502 0x2a061128e5f0d1e) (w 0x1a1416d8f691351 0x397e1388246978b 0x3a062eb820115e1 0x3ad6099812d100e))) (q (q (w 0x21f475a8bc51bad 0x23bc44e88f31f5a 0x89410e86f10d1e 0x2a0617f80b51502) (w 0x2f162a4855110c9 0x6ec231818109c1 0x380c4fe82a3139a 0x3ecc34286871376)) (q (w 0x72c1b78a6f1e5a 0x9624e6c549044a 0x2f4471782db04e6 0x1df419a89cd1cca) (w 0x25bc2a4889d044a 0x1df42db8d368efb 0x20f43c681cf1772 0x39fc69f902b1032)))))) (q (q (q (q (q (w 0x175c4b78eb51eb6 0x16de3e58de70912 0x1df639688171a7d 0x1a3c47784e50b6e) (w 0x3c4c6f345b7843a 0x47c7eb8725134e 0x16de34785b710fa 0x1b944f388ed1e2d)) (q (w 0x16dc6474bb98a92 0x16de54082ff016a 0xce41a28c770789 0xc1c5e883751503) (w 0x1cbc0a181130f1a 0xce41a2875a98ef 0xf0c73183c6991f 0xcf41a5875a9c07))) (q (q (w 0xbfc31285b6867b 0x3b8a17fc2ff061a 0x2eec8088be10aa6 0x163c80f434b922e) (w 0x3c722dbc6990dca 0x2eee81d8e030492 0x22841a54e638e02 0xbfc5c9434b90fe)) (q (w 0x1e475740b5816a 0x894312845e85ff 0x1df63be89bc88bf 0x40c4034b93816a) (w 0x2bf60818afc9d6b 0x1ef2771c4ad1bb5 0xbcc1884f13824a 0x9741e34fad816a)))) (q (q (q (w 0x3c4a7dec33f05ce 0x18941234fcd8ace 0xd54173825503da 0x7027e7c33506ca) (w 0x175c536801502b6 0x250c275865f0aba 0x8fc03c807b054a 0x2e147e780a3048a)) (q (w 0x255c2a482cb2036 0x3fbe10e86eb1182 0x174430584830965 0x157420085d714da) (w 0x91411f89cb09da 0x213c7e583d31f9e 0x82444889e11fde 0x37c417d8e2d06ea))) (q (q (w 0x1c9451489ab134e 0xef409289bd0e4e 0x255c2a488c10b46 0x25c211fc21d0dd6) (w 0x3e8211fc23f201e 0x40443e18fe706ea 0x255c11f89f5131e 0x1a9c7d683bd1182)) (q (w 0x2d410e8b93024a 0x3e861bf8a3a847f 0x8fe5c9823f11f5 0x2d411f82f30625) (w 0x8fe2a49010816b 0x3f6a5c9cf371bc5 0x19f47c44de38aae 0x3eb6008841c9f13))))) (q (q (q (q (w 0x2732642cc8510b9 0x23043128e811ebe 0x34da4e6c9131122 0x175c6f388c300ba) (w 0x18743384d378c4a 0x321434789cc9f9f 0x12247d649cd8d82 0x9541fb86090c0e)) (q (w 0x19fc34e869b09c2 0x27347d6c6250bae 0x1b1c2eb86251e6e 0x72c69b49cd8a92) (w 0x32147d686c09fb7 0x18942a485d71e6e 0x3a7e74f8de6990b 0x2d407480f31399))) (q (q (w 0x15247d649cd89ca 0x91c25d8d089fdf 0x122414b8b6b0022 0x379c3e58f5b1186) (w 0x24023e5c6250bae 0x9544e687cb149a 0x1b0435e8ff106b6 0x189479b8c851fde)) (q (w 0x1b1c07484e50bae 0xd6e2a480b501e6 0x25c24e6c68f10e1 0xd6e1ad8c858d1e) (w 0xf92684c0f31399 0xfdc2258011002a 0x1947314f3787fa 0xc5a032c0ed01ee)))) (q (q (q (w 0x1a3c4ab435b86b6 0xd6e10e835b1cc7 0x1a3c489845f15cd 0xd6e18b835b0ace) (w 0xfb42008e4b13f9 0x392a22fc4350866 0x1024461843107da 0x128421e8703007a)) (q (w 0x13ba22fc4e508be 0xf8c27449fd8086 0x70c2da8812a01f 0x40567d98fc30d0e) (w 0x15742bc8fdb1121 0x3cc43886c709ca 0x160c79b84e2a03f 0x34dc46184170b6a))) (q (q (w 0x72c2eb86251bce 0x8745e286c709ca 0x40ee07480f310e2 0x41360338409133d) (w 0x41343808dfd1775 0x407c81d8891023e 0x244c4c08941124e 0x2d407680f70d1e)) (q (w 0xd6e1ad86c70de2 0xc5a265c4cb0c11 0xd6e10e8e6306b6 0x18d436086411fdd) (w 0x26841cb901a9bfb 0x407e1b381951cba 0x289c80f81d70a09 0x354c360867f09c2)))))))))) (q (q (q (q (q (q (w 0x255c43883670aae 0x139434789131182 0x2d407980e9043a 0x5343db503b86b6) (w 0x413e0c78195010e 0x18842828b1b18d5 0x3a4272813f094a 0x8744ab8557016a)) (q (w 0x415618688e112e2 0x188449b85051635 0x1ef43d08b1b80ee 0x155c18688e120aa) (w 0x255c4388fbb12e2 0x40ec375868f1226 0x1394079835b077a 0xd6e05a80e9043a))) (q (q (w 0x1cc41e81cf1a6d 0x189422f4d378d8e 0x13942ae85711a6e 0x3ac47588f701d2) (w 0xb4c74f8a8d01e2 0x18744078817134e 0x23a4526887d1a7e 0x216c10e88ef0a92)) (q (w 0x23ec47380b5062e 0x157474f445f86b6 0x34fc40789a71fb6 0x2caa69bc6c709ca) (w 0x34dc18b4e9f8412 0x23a4526887d11ce 0x117e22f835b11f6 0x159c520ca411a7d)))) (q (q (q (w 0x117c47988fb1a6f 0x48c7fb445f86b6 0x3fde091904c9f77 0x21f40e89051028d) (w 0x1dc10e88ef0af2 0x41440e8887ca077 0x23bc81d84eb023e 0x290281dc8cb043a)) (q (w 0x269c81d88f31e06 0x40f440c880f0e5e 0xef447d88e7061a 0x29721adc35b08be) (w 0x75c31a86c1203e 0x117e2ab83670dd6 0x155c34d84bb1561 0x197c74d8d28a03f))) (q (q (w 0x28c063808f108a 0x18947b48b650582 0x72c2ab88c10bae 0x22442ae901f1eda) (w 0x20cc3ba8a79164a 0x255c4388da30eee 0x49455f884f043a 0x3ca411189710702)) (q (w 0x2afc42789710396 0x20cc59288910702 0x155c0928da30eee 0x2304438821d12ae) (w 0x368c3ba8a7909d6 0x1dd453c8dfb024a 0x49434789271b46 0x8d41078fde9d37))))) (q (q (q (q (w 0x1d3c3c182e500ca 0xadc3b989ab1c72 0x260449388e11b46 0x4940748e9b0d1e) (w 0x3dc07982f31206 0x4946fd406581da 0xb966f9880e846b 0xa6fdc3811a7e)) (q (w 0x37ec474420f841e 0xd6c05a806511f6 0xd9c3758dfc80cb 0x1c1c82b4dfb8aae) (w 0x1c1e2b381250d8e 0x1c2c7008041028d 0x3f343928707071e 0x159c1798903024a))) (q (q (w 0x13941198dfb12e2 0xc4c10e89570bde 0xbcc074868f10e2 0x3dc079835b00ca) (w 0x37ca020c0b501da 0x21f40e88fcb06ea 0x34fc40789a71c5a 0x23bc2a486eb113a)) (q (w 0x3eb435e4707843a 0x174424a8fcf0c6e 0x1524272855d0d92 0xd94172821d11de) (w 0x21f478981d10e0e 0x20544d388051c5a 0x3a43758d3f101e 0x34fc7e6880e8e0f)))) (q (q (q (w 0x23ec189870711e6 0xd6c17980650082 0x3b1c11e4041816a 0x1cb43a7878b00cb) (w 0x1dc31081470e56 0x3f34573435b856e 0x1c2e3108ee68e0f 0x21d4434896f10a9)) (q (w 0x3c5dc87ca95cf 0x3fbc7f888c30d7a 0x8942ab85d71ed2 0x263a3e5c4e50c4a) (w 0x23926fec8c11772 0x1dc3e588991772 0x34fc40c872f028e 0x12ec79b47cb9bfa))) (q (q (w 0xeac7f38a2709c6 0x22cc4ba850511da 0x1f2e2ab84e50f96 0x36426fec68f1bf9) (w 0x192432e867114de 0x1dc46c82250c1a 0x13b40a38401084e 0x1a0c39789a7100a)) (q (w 0x289c40c880f102a 0x141434c8d3f0c3a 0x37f437889711166 0x3a427289cd0f96) (w 0x1f2e05a80f30082 0x197436e83751209 0x3a3c4f386e5066a 0x245c485861d0d32)))))) (q (q (q (q (w 0x1f2c450891310ba 0x1f2e05a80f30082 0x217c4528bb91255 0x1043e58901123e) (w 0x21a23e5c0b501e6 0x8fe43a8857047e 0x25d4464845f122d 0x217222fc23f1a2e)) (q (w 0x3fbc7f84ae795ce 0x160c5ef86251ed2 0x8947ed8f330b1a 0x40526c8c1cb0aae) (w 0x36447998f5b075e 0x22540e58317044a 0x3646573855708be 0x36444b788791771))) (q (q (w 0x2b9c05a80e909ca 0x375c112831692df 0x222c51386871b23 0x13944b789750a0a) (w 0x2b9c05a80e908be 0x242c2db887e92df 0x155c4b788a1122e 0x1f2c089811f15ce)) (q (w 0x3cc02080e908be 0x1a3c4c7445f816a 0x1b741ba89ce8f97 0x206432e88810eee) (w 0x229469f89e70b6e 0x25be3728699124e 0x2b8443c865d13cd 0x28ec1ba837f06c6)))) (q (q (q (w 0x3a3c372833512de 0x32142ab87cb0d32 0x2d40798041139a 0x25d46fd831286c7) (w 0xbcc1b1823f1a2e 0x10407484e508be 0x376a11fc0b501e6 0x2fa42ea8581095e)) (q (w 0x1cc42381d51e82 0x2064443872f1c9a 0x34fc3728bc513aa 0x256c432894f0a06) (w 0x139411f89571156 0x2d40798041043a 0xd8e1478b1e847f 0x155c4768f171bc5))) (q (q (w 0x1043e5445f8d32 0x1fdc6a08a9c8f97 0xfb47ab86f90e06 0x2904282856509c6) (w 0x139430e84a5150a 0x201440b89ff0b46 0x21bc7af496f902a 0x379c47049cd9b22)) (q (w 0x1f742008a531636 0x47c2b48d0d13f2 0x1a3c25289cd1122 0x141451386871a2e) (w 0x155c07485a309ca 0x2d411f87cb1a12 0x139b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,515044718053547161499015979150),(24,66497856797758229383905413),(32,1139537711398379607),(34,10551960982613777399815),(50,6491103965106261106212972758474760),(52,10920940892388331929607),(63,11275468937),(64,105564995911824),(73,56825896815999337094086789),(87,113260906021007),(90,1139537711398051860),(112,981902380739747991),(114,117661972979867),(147,188022327074823),(149,212945636025492529259076435972),(160,3837283093786159906824),(196,66800826099900788803485832),(208,10551960982613777358867),(210,10551960975468025602070),(213,67405731857672160349945996),(214,62870636590030026458628232),(216,67405731727066671241920652),(218,2576128490155799620174094440783916),(239,1153061705090981983),(240,170982581846078),(241,1044959372592316565),(249,262462935697557289666426953732),(250,1315079681179164676),(251,1315079681447600132),(259,810742502202318980),(263,13958232730964579545593444893926244356),(268,10846928735012546469894),(269,10847144907794660253702),(270,16979255381),(280,1035923583082487942),(282,1540300898059345975),(287,9335092931773445365813),(293,311992928758686608703401328670),(298,1040433780048076967),(300,102266259734690),(308,126034501461787381667758092),(309,105015844151461),(315,1135034664614461636),(323,18858582120),(328,9445602263833211363488),(354,869296994543542434),(360,15034097808),(361,227057674674255),(368,837769598330101906),(370,207263780814903),(372,1477237858758156356),(383,59848063818106017361830023),(408,124258908332187),(414,14905446626656480772125),(421,626467483203667434126161920030),(424,869298644079460514),(425,869298643609600157),(429,292763115588861973),(430,1008885487810977801),(433,13577871048540749692975),(452,144295676237479092629783422816950273032236),(454,1720444882952609823),(459,869299743725289634),(461,1148524020670759074),(462,8264965591174996852832),(469,1148522920622260386),(470,1148522919883980959),(477,1144019871287582878),(479,1008898683628757088),(495,80273342496835),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(503,92369916469353),(506,1459212463857246212),(511,116561924366468),(518,262474421489161483201370275844),(520,12027736550504854511622),(525,126458200178887),(526,117661570228358),(527,126457663250566),(528,126458200121478),(542,15053020595190753755202),(544,923326993851793540),(546,932334193106534532),(548,986377388634980484),(549,119860593524899),(555,13577299091389214728261),(557,127558517137613),(559,633902378470208083279465431197),(560,1153060606586691772),(564,188031454339142),(568,67103463518288104782012566),(569,1657381843852976176),(570,2251609936497483573855380341899308),(572,5192923314532387405344066262769809),(574,1724939137671037008),(590,1585320401457242129),(602,123314344747336099095494722),(603,1823994134915096582),(609,9224371956933029240979),(610,981902380739747986),(613,591805464999363113123002499206),(614,468418346275225608),(620,66801010733996155004666020),(634,14966907031),(650,619038331847659695132846284983),(666,2150173130585465956269840052797468),(679,8301958157414907936913),(697,188022595969055),(699,122407650373614628820762655),(701,67707963033333395198836788),(702,105785658223679725256687646),(719,5192928284427686368317447809024158),(725,1724931989905834064),(731,77078356093389130666623135),(762,4464607518978239553577),(768,619042261483807790925434208406),(788,1477288986652958799),(791,14905541226988472623148),(792,23624130657),(793,24093073512),(794,1139540463197888669),(798,1639378441399271468),(803,138554371571884),(810,1720444883556900943),(812,13503584176538181550126),(817,139654017630414),(818,139654017630382),(819,131407076245678),(820,139654017433774),(827,1914090322020401200),(849,1017933926738911415),(850,1144052860663316666),(855,23624147041),(861,9335070436322008604836),(890,1751936540138848260),(891,67102393472023290916814995),(892,1769950938648330244),(893,1787965337157812228),(894,4503148070054836992469201363058833),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,7748447747163028619411),(899,572010485298946103),(900,3837386685926659776550),(901,180325276221481),(902,3547445),(903,1860056469454905382),(905,3318029),(906,3318031),(907,3350799),(909,3481873),(910,3547409),(911,3252501),(912,1585336894333083677),(913,37480722203628425615786028),(916,3449113),(918,3514649),(919,3547417),(920,3416349),(921,3514653),(922,3547421),(923,3383583),(924,3547423),(926,3252517),(928,3350821),(930,3252519),(932,3350823),(934,3449129),(935,3481897),(937,3547433),(938,14352044320389790793794),(939,1783483730447679532),(940,14499618272979467206722),(941,1819512527466643500),(942,1842030525603495980),(943,12876304794493026664514),(947,1265544484197007380),(949,2150190453584585897409895756611588),(950,2548009),(951,1265568675265036296),(952,3449143),(955,3547447),(957,307041168527758110209454997532),(958,66526292402196),(959,3350847),(960,80273342496875),(966,3547457),(967,3187055),(969,3252549),(970,3318085),(972,14462706768234515324934),(973,3252551),(974,3318087),(977,1535784652907249672),(978,3023177),(979,3481929),(980,2941257),(982,14942340130748496445506),(983,3285359),(984,14610298737421724516418),(985,3318109),(986,756685010740740136),(987,954843394345042004),(988,864771401797632064),(989,1139531116677685405),(990,227055460081686),(991,3449175),(992,77380587498728999716487330),(993,1139532216055480440),(994,4685936901222000156713),(997,9372085527155850272821),(998,1134987379439861884),(1000,188023401275414),(1003,1143994578694602878),(1008,3579082725450198777904),(1009,963850593599782998),(1011,3383655),(1012,3449191),(1013,4058752127205888016406),(1016,170428463505427),(1018,819735405523927094),(1020,1035908187637710950),(1021,1008886589873487968),(1023,311994441502579288907440308268),(1026,3481969),(1027,810728206269186100),(1030,657604719426961424),(1032,3449209),(1033,9335065929974743187604),(1037,100067639189659),(1038,59378191638545),(1040,3121473),(1041,557135889458790364289495687303),(1045,797206959945867281),(1046,4401810305995681375456423547379846),(1051,1396163716931723271),(1052,4422080338314117699579800034803847),(1058,119860593524856),(1073,391851654850732063),(1079,990910679572783237),(1083,77077802650529023699435670),(1090,711649014467035166),(1095,1441187619047702573),(1099,7464798320405253631381003559247889),(1101,16913375373),(1103,968389374981496855),(1105,210021687222375),(1108,463918594536169494),(1110,1585335794821365789),(1112,193520556802065),(1114,131406002446470),(1116,8560329705974331129990),(1118,4685936918815998222391),(1119,140204712665261),(1121,70126220951341721758015622),(1123,188029844250711),(1129,1148541615004549255),(1135,1441220604597878829),(1142,1153061709319733421),(1148,13208620918393929523270),(1153,1491011),(1154,544992733879058492),(1160,66498188942734347585355909),(1164,1035926876180766772),(1170,4464580475937247166512),(1175,1035926878865449012),(1177,175934544551984),(1179,1477237858892283912),(1181,154488296628246),(1182,13577272056596035665965),(1183,436895897662758920),(1185,80273342496888),(1187,3837359667078345818120),(1189,968389381894357087),(1194,193528878342224),(1201,6004063715210746853849495322828836),(1207,4203989953799610384419519896867223113960669188),(1212,1657385142991847469),(1217,1148557008301703358),(1219,633894820027031418338370387996),(1221,76471642207855933670211614),(1225,1441187618913443871),(1226,188023401332823),(1227,626473226449950868908974514229),(1228,2892057),(1229,1720444882482815007),(1230,77380587498732848208527522),(1231,423386198426435592),(1232,108313439240333),(1233,1540284404713701407),(1234,9408812373322977894598),(1235,3383639),(1236,631419546256495266526410383522),(1237,3383607),(1238,279253416017051668),(1239,154485544902678),(1240,34088551628820),(1241,1400689309610598431),(1242,3416445),(1243,1396185707164590121),(1244,421971238626495623837783320726126714732548),(1245,1071984270166614182),(1246,153937466810388),(1247,210015244574782),(1248,7859263343236157448361),(1249,1153061709319749822),(1250,837758051981418645),(1251,544759509646406076895413289100),(1252,51682885156884),(1253,51682885156881),(1254,76473081445754687137177653),(1256,1153061709319864540),(1257,3383679),(1259,1153060608063275196),(1260,1148557008301441183),(1261,4564012633351515192303627992744078),(1262,869299742987010207),(1263,1148557007965921468),(1264,725145517147291678),(1265,2629929),(1266,2555846082063747991168796903096350),(1268,1148557007965921461),(1269,2892087),(1270,194072325898302),(1271,572013784035213392),(1272,9408979012007419617453),(1273,13577348634285194215472),(1274,1157494381789249600),(1275,3416405),(1276,3579091736498750930966),(1277,436900847076171846),(1278,12617996332612538408967),(1279,3514721),(1280,2892097),(1281,3579091732649453518896),(1282,1148555905367113890),(1283,1153061709319864508),(1284,1720444882952658999),(1285,4685968442362645954608),(1286,1148557008301686972),(1287,9334908288592877338778),(1288,2629943),(1289,571992890495336486),(1290,193520556744781),(1291,9445872513899069612189),(1292,1153060608666992819),(1293,262470492037476332793191841836),(1294,9445872513898734166197),(1295,1013430876867567764),(1296,9445872513898734067869),(1297,869296994543485073),(1298,175934678769712),(1299,9335025395928627650708),(1300,3416373),(1301,1787965339640979460),(1302,210560839303216),(1303,6004321182859828938078344638955526),(1304,9335052421375286984858),(1305,1148557008301629628),(1306,77379554463061318557016224),(1307,572013781887467568),(1308,436900847076171798),(1310,972894631594459269),(1311,990910679573217485),(1312,8120967262),(1313,1148555357825917087),(1314,636377653089677302541762052244),(1315,1017933926738911410),(1316,13540387581146570522690),(1317,129757943185445),(1318,69824827367455),(1319,69825901346903),(1320,1441221704109391903),(1321,3449161),(1322,2892105),(1323,3837359667078345834504),(1324,3837359668177857462280),(1325,1153061709319880926),(1326,1130524467044843668),(1327,1585336894333091927),(1328,1720444883154198590),(1329,262470492258846274375257702404),(1330,1139514621721690274),(1331,13614165527149926465544),(1332,154485075001366),(1333,1540300898059345987),(1334,1139538264241840292),(1335,1139514621251829917),(1336,66527433597022),(1337,572010484359217183),(1338,5152281742740121736583994464714894),(1339,1126024165750956215),(1340,3514711),(1341,2810167),(1342,1139534965237235890),(1343,100617461981248),(1344,122113314174702019548782621),(1345,194068164886588),(1346,23623114844),(1347,468430991934283817),(1348,153935319212039),(1349,725166955677581328),(1350,3514697),(1351,31435650284601823887269893),(1352,3578983638010448625672),(1353,23689764884),(1354,18791718920),(1355,153934379532305),(1356,18791718932),(1357,238048428613670),(1359,1477234008789426184),(1360,180326417088553),(1361,66497856896837421320347788),(1362,1148542163887808659),(1363,1477237858892300356),(1364,13577299091390087168077),(1365,1477237857080344617),(1366,851279847053607069),(1367,3023201),(1368,75566055071195379098968221),(1369,9408830389920510238877),(1370,139654017376430),(1371,15053020599039849799746),(1372,71333560125763489279221905),(1373,22078980104),(1374,1139548159443697837),(1375,35738288832529),(1376,193529012559952),(1377,11275468809),(1378,53331011903508),(1379,154487894016080),(1380,436899746758688776),(1381,1139538264241578148),(1382,1396185707164516383),(1383,64079746868077093224218708),(1384,391851654179504150),(1385,19931512840),(1386,9408979015306290381007),(1387,127558517104804),(1388,2629913),(1389,292766964349321236),(1390,292768063860949012),(1391,1396151622304055327),(1392,1153061709319880894),(1393,819741999438938135),(1394,8744621485983115149468),(1395,76470314042282625911210012),(1396,18790645765),(1397,972894631594008597),(1398,999917878962200726),(1399,1585328098240086065),(1400,1044959372659425413),(1401,21542125576),(1402,572010484829003831),(1403,1130533811484336284),(1404,9408965508355497320607),(1405,153935184723973),(1406,66498779238544706425299091),(1407,62870636653085369849487502),(1408,22078996488),(1409,10920940892388331913233),(1410,8191210140627843006487),(1411,9371909852130196578344),(1412,1126024165952250003),(1413,959367336615452819),(1414,7859137221553789517971),(1415,436900846740488214),(1416,67707446749699107198189704),(1417,1139529467276009619),(1418,69824827285535),(1419,66499000599473590939918484),(1420,8191075032088595030158),(1421,812156373734639159427990298665),(1422,68010194893611054185111712),(1424,972895731307806868),(1425,1441220604597764125),(1426,1720444882482896927),(1427,19931496456),(1428,26391030841364),(1429,1333122667527872550),(1430,162730942472230),(1431,1540300898461999135),(1432,1477237857079926792),(1433,9408771818932743168154),(1434,62870636662092569238446216),(1435,210015244574814),(1436,1724939137402593318),(1437,66497856833787026402869393),(1438,631419243840446821342454792354),(1439,8302007728900404797638),(1440,1013430327178879174),(1441,972895730301067411),(1442,67103352950441142610067576),(1443,9408965501208202059959),(1444,869298644079460476),(1445,66497856833789775383339156),(1446,1071984270166646959),(1447,1481743658012770352),(1448,8744252144078855471142),(1449,13208945174268497936422),(1450,77379554463065167451390111),(1451,8597155632980245651604),(1452,1071983720074371111),(1453,1130522268155822230),(1454,66527432966152),(1455,544992735355519031),(1456,75564874335441879278280861),(1457,1013431976379195542),(1458,5131994375935777747448446611333268),(1459,16913170553),(1460,124257968619629),(1461,1044962122310688903),(1462,1477288986652835881),(1463,8120508436),(1464,5132071145749814730407088525484096),(1465,1067447680156934276),(1466,589327770314307554101868961831),(1467,12101532530699741241361),(1468,1143993478645424169),(1469,96720817879224513078886439),(1470,4685936913316963295240),(1471,9408852906269715611798),(1472,13577375654783514107952),(1473,1148555358832672879),(1474,1139516821281816738),(1475,130857454854342),(1476,864770297587703849),(1477,207262304419888),(1478,180874025353264),(1479,572004985794330655),(1480,138004548583588),(1481,633901773380113488207689449640),(1482,77380661434346622715969695),(1483,1720444882482872351),(1484,153933574111237),(1485,7464798320405253933122178593194032),(1486,1585320401323122719),(1487,77075699505508196780597405),(1488,77380587498746592842129556),(1489,257520848090832961501909032968),(1490,4685936918814521786416),(1491,175926223011881),(1492,1657391190507003945),(1493,572014334193418278),(1494,7932901679850289528979),(1495,968373436358566035),(1496,869296994543140880),(1497,3088681),(1498,108313439338637),(1499,68009751991577410062631048),(1500,631425893117043754574095335581),(1501,14906410433264178700341),(1502,1585320401255964703),(1503,153937332396051),(1504,9408843898520101027960),(1505,846776247694557221),(1506,1139534415614607388),(1507,67103315944335515105501319),(1508,9445881522747390566559),(1509,1148557007630377119),(1510,14093884489946423025695),(1511,9335025395928627847325),(1512,792366256702326462952864448532),(1513,77380661434341676591579256),(1514,1004420928095117432),(1515,65289927305009753146703992),(1516,1153060607123431581),(1517,981897982156210240),(1518,62870636594536924620849285),(1519,1144034165945630846),(1520,1148557008100139198),(1521,1657454962383061072),(1522,1612358492567167046),(1523,6383334645262242160775),(1524,9445746396616225054880),(1525,14647975849154721423391),(1526,202317321011280),(1527,13577290084190966644815),(1528,18790817814),(1529,1126024165750907027),(1530,869283249304879120),(1531,170428463505439),(1532,227057674805342),(1533,9445602263833278414911),(1534,968361341193584760),(1535,210015244132399),(1536,1720444882952527919),(1537,1148557009039663292),(1538,13024392226168759689224),(1539,7084396500551491420308),(1540,9445881522747390484639),(1541,1139542110049312935),(1542,7084396500551491289125),(1543,153937332477957),(1544,13209454081026391023695),(1545,869298644079050780),(1546,66527432982536),(1547,25300221960),(1548,9298163434072474353694),(1549,954875284410507429),(1550,475422778704764485921533329460),(1551,119687567288490562035482690),(1552,9445881522748330090677),(1553,20605184100368234123130393486312914948),(1554,348491185126494597327568999548712610168982),(1555,77380587498732848476881044),(1556,77380587498735597255950484),(1557,519972560299795235629690440237428496515116),(1558,990910129817288852),(1559,1477237857751449641),(1560,1720568580225638479),(1561,1441221708136063035),(1562,207993875794555024665588318212),(1563,108312969494662),(1564,18790817812),(1565,1441220604597854239),(1566,1477237858892283921),(1567,8523251546600273993878),(1568,815249400095285269),(1569,990910129816895557),(1570,76170185763930494244798588),(1571,1441221704109490207),(1572,31433842382078812067364872),(1573,3837138962656104972296),(1574,22079807592),(1575,990910129816248341),(1576,8523251546600273789063),(1577,65893578449967793822720146),(1578,8117535783463230546077),(1579,544992733879042096),(1580,7932955736241568268447),(1581,972895727079120967),(1582,1720444883154100286),(1583,1441187618108071967),(1584,626473225859519980254772060317),(1585,1148557008100139167),(1586,23689609224),(1587,76472417268391341102235805),(1588,981902380337037398),(1589,3837359668177857445896),(1590,31434469665959508711882760),(1591,257511175245285881634546302984),(1592,702630269400129597),(1593,210560839303228),(1594,999917329072046230),(1595,8783283669247839916746620264488980),(1596,544758604907153010367893471240),(1597,292768064666255380),(1598,292766964349476884),(1599,1139532215585316984),(1600,76473265944715673285705885),(1601,227053312335894),(1603,89464348038150891455676424),(1604,119860592836685),(1605,15680200863405396230152),(1606,1139534415213011092),(1607,14905446628856040898589),(1608,67103352950441142543171730),(1609,1477288986652753928),(1610,122408425186410819356295234),(1611,119688342092277903713206338),(1612,8228216247351033626654),(1613,3837138962656239206408),(1614,123159329734855),(1615,1585335794821480477),(1616,999917328870326343),(1617,999917328869679127),(1618,154487894032464),(1619,436900846270316552),(1620,8523368657784918950023),(1621,959366236432547868),(1622,123323420585954960334340162),(1623,56630687752233),(1624,7859209291242790887558),(1625,77379554490089513927573649),(1626,1148541615004549240),(1627,626461136084909589234153734276),(1628,1860056469454905366),(1629,9445872497402972487837),(1630,9445881521098660233422),(1631,9445881522747927675086),(1632,1144052860663341242),(1633,69823657410009289765077124),(1634,66498484090639526938181777),(1635,53198639737299335484866695),(1636,4685968444011913281567),(1637,963857187447693335),(1638,139654017458350),(1639,12987985065750416711748),(1640,18790662151),(1641,122106193731505510781788213),(1642,170428664832031),(1643,999917878962176071),(1644,70126220726137000102527111),(1645,812187197062890234389511913540),(1646,8560081976655523119113),(1647,51509735027119074660969475826635653124),(1648,7674638256168252850309),(1649,1585320400517718047),(1650,1148538315999994054),(1651,131407277514886),(1652,981886983952621719),(1653,193520556818524),(1654,3088737),(1655,1697917539906814032),(1656,127554355568709),(1657,1153060609606516909),(1658,9408979015304142626978),(1659,57430433512784046031290513),(1660,227056064118871),(1661,13577290084191100600337),(1662,24025817167),(1663,1720444883556876350),(1664,4058752123909836505136),(1665,41543060570417834259477853543242899606),(1666,990912328840544404),(1667,98967321780264),(1668,10469416981),(1669,436899745551015958),(1670,1585320400987488287),(1671,6752265023136403062824),(1672,972895731307823254),(1673,7859128219301800099880),(1674,1540287703718486038),(1675,1148557007496159389),(1676,1657421977034260584),(1677,6936846556150277352341345514569732),(1678,180326886834193),(1679,227054990180374),(1680,3837386685927330594824),(1681,9445872506202488479932),(1682,188031454339094),(1683,7969961830873688367239),(1684,188022327394359),(1685,207262103035926),(1686,137454457340082),(1687,990910679573217413),(1688,153935184896022),(1689,1441187618577842207),(1690,53332488126472),(1691,69827109331031),(1692,633902377326244210292368334998),(1693,9408852908469007302810),(1694,1153061706366836926),(1695,3080313),(1696,15053034108739421585474),(1697,549710667370013849059780083844),(1698,9335178524913699397813),(1699,4464580475936643088413),(1700,1148557009174118590),(1701,68009715161149554038136982),(1702,1697914238821498888),(1703,9445881514501254799550),(1704,8120721449),(1705,9445872506201683009693),(1706,9445872513898734166173),(1707,991299),(1708,9335178530960543547549),(1709,207263780880439),(1710,1153060608667254995),(1711,5152281742740121750094793346826382),(1712,623976489818163862212545265694),(1713,1139548159443837116),(1714,77379554490087314904318097),(1715,972895731106570390),(1716,47833453608980),(1717,1153060607593390268),(1718,972894631594926228),(1719,292768064666525718),(1720,170432825581599),(1721,77379554490089513994952861),(1722,8302007727800557535380),(1723,999917878962176135),(1724,8191327264457945768071),(1725,8523395679382683246727),(1726,8560307180278941778052),(1727,972895731106242695),(1728,66499000473372251483439244),(1729,9445746396616224137297),(1730,18790662161),(1731,8191075032088661450767),(1732,8191322758109539254407),(1733,116560313131092),(1734,1153060607593439420),(1735,10847144912193042309126),(1737,633901773896568241688337932434),(1738,9445872513898734166189),(1739,1130525566757953671),(1740,68010194790009567702106260),(1741,1148557009174143198),(1742,127006747730084),(1743,1139534415481462938),(1744,1396185707164459030),(1745,1396185707835744278),(1746,1720501510016532542),(1747,1657385142991724561),(1748,138554371571901),(1749,999919528296767623),(1750,2695489),(1751,13577299091389214629929),(1752,1697914241036107814),(1753,1720444884026400823),(1754,4685968444013859700798),(1755,170434436251703),(1756,25234841721),(1757,9445881521098123239623),(1758,1585320401323089951),(1759,69521425955105635693084806),(1760,626473225859556014000868442271),(1761,999919528296767638),(1762,1441187619047645213),(1763,96720817879233314876301360),(1764,9445746396612466040913),(1765,9335065929974743187652),(1766,1148557009039925468),(1767,1148557009039925461),(1768,1540284404713676831),(1769,207266465505374),(1770,262474118335261271873208705030),(1771,9408663734191356371094),(1772,75564874335441879278280851),(1773,981901280825409620),(1774,860289795288826018),(1775,1842030526073356337),(1776,572010483352567839),(1778,59485062437010571816014483202435497988),(1780,959366236768223379),(1781,981889732597473426),(1782,175926223028271),(1783,77380661434355418943291554),(1784,170430141284407),(1785,227054990114871),(1786,77380587633858430155210914),(1787,1017926228882333860),(1788,16040902799),(1791,468427693735067656),(1792,252559716987521837668862312452),(1793,14906410433264178700348),(1794,66527432982548),(1795,188023401275411),(1796,57179302428689),(1797,153934379515921),(1798,1139538264241643693),(1799,20871848040),(1800,30239321538582),(1801,1396149423549374502),(1802,13208337187765825708079),(1803,1612349146718330967),(1804,1261055728110698504),(1805,1148557008368713906),(1806,188022797295635),(1807,194069641347094),(1808,1148538315932745878),(1809,13503584176538181550119),(1810,1315079681783144452),(1811,1144031963700273247),(1812,9408965504507206557855),(1813,188025011888159),(1814,1540300897387995167),(1815,6491064389714467633450172342042644),(1816,9408852905719624155286),(1817,1139534415213011140),(1818,1148555359034024095),(1819,7464233776522854857858349510787138),(1821,999917878961578119),(1822,8523409190731656716435),(1823,1720444884026613847),(1824,68010268423848631332905102),(1825,2576128491667288936085707345477676),(1826,1013429776952729733),(1827,10920940901734180765704),(1828,1153060609606779053),(1829,1022438075987951764),(1830,153937466613768),(1831,193520556818509),(1832,1657385142991986736),(1833,633893310308972276954982228088),(1834,1008926177124515936),(1835,76473782453573928690876536),(1836,999917878961954963),(1837,116558701961237),(1838,8744747577974843482260),(1839,71637414880632635242348680),(1840,9445800424966601416864),(1841,14227767349),(1842,864795044384989340),(1843,8560329705974398238855),(1844,8560329705974398263431),(1845,119687567288493311217205314),(1846,77078245444448234050519202),(1847,292766964819157014),(1848,8117526774614708363397),(1849,8781690634857772146857),(1850,1000345016090395721732169203716),(1851,57430876234641815261855886),(1852,13577290084189959888913),(1853,1071983720075411495),(1854,1842020080779714564),(1855,117661570228361),(1856,1044962121438535813),(1857,54406311020664021645164574),(1858,1071984270166999175),(1859,1720444882952609847),(1860,262474118076966323544475885574),(1861,1396172513494884393),(1862,1135013221117165622),(1863,1148557008301424797),(1864,37782953658532082238308398),(1865,89464975227449398050234376),(1866,235848801165334),(1867,12101532543345400348740),(1868,8560329705973257527431),(1870,10920940892388331790341),(1871,1333157305902301225),(1872,77078355872688551347273756),(1873,176480139853886),(1874,572008834085142576),(1875,544992733879058480),(1876,77379554490085665703985309),(1877,1139534415213011077),(1878,1139534963693428900),(1879,59847953106111429574983815),(1880,15089914069593136472110),(1881,20771337592410081520240230993746149422),(1882,64381941429492603098791988),(1883,864788446912544809),(1884,51682885140499),(1885,77380661420835823968157760),(1886,423386198426509320),(1887,1333122667527872548),(1888,14610298723676822274079),(1889,126457663250599),(1890,33551491928950896100589612),(1892,1860047126223708247),(1893,69825901371479),(1894,227056064061462),(1895,436899744946823176),(1896,126457663250575),(1897,1787965339640979465),(1898,262463237744594295481530769412),(1899,207994783005536658841307095046),(1900,25390246427791075900964868),(1901,68010194889106355112902815),(1902,12987985065750416695304),(1903,188022797295623),(1904,1720444884026400827),(1905,68010121088617062100770900),(1906,122414069709922598025052166),(1907,1477237857751433257),(1908,1148557008100139191),(1909,1157564200911634496),(1910,633902378470167539329960165406),(1911,9445881521098123124919),(1912,12101532534548031938567),(1913,108202919607636518030991401),(1914,1008859097384534068),(1915,2662693),(1916,47193029724323313617874886896212115460),(1917,76472749255711228795732020),(1918,9408979015306290380975),(1919,13577290084189959888937),(1920,11806335077677747380245),(1921,76471199355393227235000372),(1922,1315111018065862660),(1923,7464832944337719897384996607475753),(1924,981897982156111924),(1925,14905446628856175190060),(1926,9298172442926566744188),(1927,1035947774888738918),(1928,1153061708313157854),(1930,981897982156013608),(1932,68010268698602297288294545),(1933,59243416400319521383055493),(1934,14905446628856040955950),(1935,77077322791938689929117726),(1936,4612231011161266962491),(1937,127006747828393),(1938,53199193144132843315757192),(1939,6420241645857945133211),(1940,5131994375935408803559223275454609),(1941,631417430230410524706970222739),(1942,860288145685758111),(1943,1135013217291386932),(1944,59848285192545700758487175),(1946,981897982155915292),(1947,119861063303365),(1948,9335119974269313351744),(1949,77380587633858429484122274),(1950,1477295583722504200),(1951,9408965499558397722799),(1953,1148540514217484408),(1954,13577272069241694453807),(1955,10847144917140509089798),(1956,6641507992001781465140),(1957,1008912431550562358),(1958,7084373970457585549376),(1959,619027450555899340452879679642),(1960,515041091128496350622567727240),(1961,1842018981268070406),(1962,210015244238895),(1964,6678482543293225795638),(1966,12101532537847171039300),(1967,824246153117728888),(1968,9371990951566763212966),(1969,85769960726549),(1970,4058752123909970722864),(1971,72241804224151581202047130),(1972,1139538264241578153),(1973,8265145769249046364316),(1974,1013429776952729720),(1975,202865734369302),(1976,12080971841),(1977,1013432525396369528),(1978,77379997225459182223335584),(1979,84633109218593665676902422),(1980,572014333119815688),(1981,1139541010336301218),(1982,9335047913926496157736),(1983,56630687752212),(1984,8560307180278472016004),(1985,1044959372592316548),(1986,202864257908784),(1987,1044962122310926447),(1988,115461677083684206663426110),(1989,9445881522746383933623),(1990,153933104447495),(1991,11438242381428032716807),(1992,463924093772226582),(1993,55012803184930330922893340),(1994,202866875203601),(1995,628943666177924516973473243303),(1996,9408965504507206820030),(1997,8781695123062088728678),(1998,6678523090535292575892),(1999,631415918482700567427897598072),(2000,391848905736118303),(2001,23689609236),(2002,631424986385772032009985843350),(2003,170435509936150),(2004,194070715285591),(2005,9297983259302731743356),(2006,5132071145447177492181350767468692),(2007,2150098845719631791801134055735300),(2008,35738154598417),(2009,8523220018653901873302),(2010,711638568166678583),(2011,1481744757793030224),(2012,837766848812695697),(2013,153937466695687),(2014,11807303351597028188180),(2015,175926223011885),(2016,1139534415615606904),(2017,8523413693229088104591),(2018,9445881522747994398879),(2019,9445881522747994783951),(2020,8117288054694178029629),(2023,1657391190708682832),(2024,76471679358062456069611551),(2025,12101532540045724098568),(2026,1950128462002315286),(2027,153937466613780),(2028,4685909891720205729800),(2030,4058770142156972343376),(2032,591805161882311353947127013526),(2033,1148557006153965730),(2034,9445881522748531531966),(2035,1153061709319626942),(2036,1914090321752105008),(2037,633883637795520633611060773009),(2038,53332622516244),(2040,1153060609606656157),(2041,8301904120267162320926),(2042,6862963503626974257287),(2043,6308945927),(2044,12080578645),(2045,12544200348018799616005),(2046,13577871048541890682921),(2047,68010120926460533521105029),(2048,633901771793504319193440600224),(2049,1144006672785547369),(2050,2398315446753523114004),(2051,1035920281392980070),(2052,1008876143573262423),(2053,111225861345967199717154864),(2054,14906410421716555120693),(2055,188022797295683),(2056,9408979015305954599074),(2057,1153061709319610556),(2059,869294245159551016),(2060,1148545463831945391),(2061,5192923322692747408753945948192913),(2062,13577375661930608123952),(2064,170437120548886),(2065,227061969379350),(2066,1261055728110870548),(2067,77380661434348271983411359),(2068,13577299091387939422253),(2069,18790645777),(2070,1130507972356915350),(2071,572013781216206870),(2072,5192928284427944672288918715408546),(2073,139650057355385),(2074,25233924137),(2075,8523233532201361793186),(2076,9445872500154369015981),(2079,66498779238544706290983045),(2080,846818997066093715233740349462),(2081,67103020796430335752716433),(2082,68009715161141307633746065),(2083,9335065932723455115348),(2084,512564606734553706001419346056),(2085,1139534964834541732),(2087,36558070220434978329843901458767986772),(2089,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611507,get4 s2611507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0405183b50549 0x71c794865d0446 0x275632d8f36939f 0x272c1ba855d0dc6) (w 0x27ac68649cb957e 0x273c44889e799aa 0x272c427835b11c2 0x244c49384a5024a)) (q (w 0x12ec4e6868f1182 0x13942828a2709c6 0x155c34c85a301d2 0x2d411f8d091a2e) (w 0x494571423f8f96 0x87411f8e6286b7 0x1e343a98064847f 0x1f2e652814680cb))) (q (q (w 0x34fa4e5c5490b6d 0x23ac07485ef12de 0x23cc05a80f101d6 0x227402088ff1396) (w 0x8fc47d821d11de 0x34fc6768a8492df 0x25bc4f5c51b139b 0x10447f89cb11e6)) (q (w 0x23ec10e88ef113a 0x154c784496f847e 0x232c4e7883c9477 0x27fc4028b1b112e) (w 0x34fc40b8815151a 0x272c47986990c3a 0x345c4748557113a 0x13944b7885b11f6)))) (q (q (q (w 0x87447780b501d2 0x25be11f804111fe 0x216c2ae89fd096d 0xacc5dc86df0eb6) (w 0x239c1ba83790706 0x264c1e183c71c9a 0x203c3c6872f134e 0x23ac47b8d3f1032)) (q (w 0xcd4372811f0d32 0x152480888e9141a 0x2d444e821d11de 0x21f447d804111fe) (w 0x23ea020c23f12de 0x23cc2b480b59482 0x8fc4b7887d0082 0x25be2a08a3a8083))) (q (q (w 0x1c8a4e5c3f50861 0x15c4275426584ca 0x27f60e38f28939f 0x393c2d68721183d) (w 0x18840128a8e9477 0x2a7615b8d46951f 0x280e25282b71405 0x2b8e15b82bb1075)) (q (w 0x1b0435e82db15c9 0x30a572d02d060e 0x2fa479b4b1b813a 0x1b0c7e18f7a963f) (w 0xc1c81682db13b6 0x3f8c7f349db8bae 0x49407989c89773 0x307e0748a269393))))) (q (q (q (q (w 0x4a46f88e950ee9 0x32960b18332990b 0x17aa684c125152d 0x1cc42744d989b2) (w 0x364625d86889a8f 0x378e0f481eb0896 0xede126824f076d 0x441f4810f09c1)) (q (w 0x3cdc22580150016 0xed46fa4de78c7e 0xe446424dfb8d32 0x1dbe3b781489bfb) (w 0x35523b3c7670291 0x2c042194e398aae 0x3a567d386089603 0x395274dc0771c99))) (q (q (w 0x353a763c5410aa6 0x1a3c2bd43a5874a 0x3f8c7f386a71d8e 0x3b1e48f89751166) (w 0x23d448c82110e11 0x22744658efb2022 0x16041de86c70d1e 0x345c6e78de70c3a)) (q (w 0xe9277dc54913d2 0x1a3c44e43a58cc2 0x28344f483a5170a 0x3740b34f138a92) (w 0x183278bc1c30382 0x3ca632f822d082e 0x3492799c3612065 0x24044c58ebb023e)))) (q (q (q (w 0x262e47686990d8e 0x64a7a0c0d5021d 0x1c94726419398a6 0x19fc6e54c539be6) (w 0x3d6e15b8ebe9eaf 0x348c36085dd1ead 0x162c79c4f578a92 0x35746e54f399b9e)) (q (w 0x35762a48f371bce 0x447bdc44b07d1 0x2c4c437867f1fe2 0x152479b8d5d1b96) (w 0x188430988da9abb 0x3e9e07481449b97 0x3af256ac58b15a9 0x37245804ebd8af2))) (q (q (w 0x18fc6ed4dc9933e 0x1640e14fc38d7a 0x3f3629685ae9f97 0xaa41e24fdb893e) (w 0x12dc75c8ee48553 0xaa61c282a89dcb 0xa27efc3611a0d 0x3227f7c0c704f2)) (q (w 0xed44405015854e 0x407e2ae85690dc2 0x2e141cd86610dc1 0x407c2d4503b86ca) (w 0xddc466503d8cc2 0xacc2518c091436 0x234446e88e510f6 0xa3c339504d850a)))))) (q (q (q (q (q (w 0x41563918a1b20a3 0x24aa7efcfdf119d 0x7347f74f339e66 0x139c3f550579446) (w 0x1a3c78150599de6 0x192410890589e07 0x9647e2901f1242 0xd644528eed1102)) (q (w 0x1f9c4768f0306c2 0x157430f8697101e 0x3f7c5208f330ad2 0x227481d8f0891db) (w 0x40f45324eed86c2 0x3bb445288e917b6 0x27fc2d4855d0d1e 0x3bb630f8697102e))) (q (q (w 0x214c1aa80a520ad 0x24ac4648e2717be 0x16bc24a84ab1dda 0x1a5c40b89ff0b52) (w 0x15042a9861f09ca 0x3f7c476851b0aae 0x277c7f38f7c91db 0x226446788e51fc6)) (q (w 0x139443c859e97bf 0x16a42ae85691792 0x146c34b881713fe 0x2f7c30f86990d82) (w 0x2e54440459f91da 0x27fc2d4855d0ad2 0x22944748697102e 0x1a64360851b0b3e)))) (q (q (q (w 0x23b45ef861f0d1e 0x2e562b48a408b3f 0x2de65bc8cfb10a5 0x27745bc81cd2035) (w 0x232436286370c82 0x3c407586fa96f3 0xc2448b89bd1512 0x15942af84a30f62)) (q (w 0x2de428d85a90b5e 0x27fc4028b95112a 0x206440b88150e5e 0x21d44a489890d2e) (w 0x2f7c34788ff17b2 0x23b42cf892b2006 0x8443f5459f9a6e 0x1b7414c86068fd7))) (q (q (w 0x184480385d70cba 0x27fc7e642998c1e 0x41341bb88171436 0x315c48286970566) (w 0x299442c82810532 0x30244668d0717b2 0x15942af856910f6 0x239434c8a410aba)) (q (w 0x167c468889911ba 0x187c62b4299866a 0x34dc14c48ed856e 0xa6619a859f11da) (w 0x239434c86310d81 0x2de634b881713fe 0x146c33981df0b51 0x1a6450386c10c6e))))) (q (q (q (q (w 0x157c251905483bf 0x146c2d485af0aca 0x26f4147824a9793 0x2e8431b80e90ce6) (w 0xd1447f8bc90d8a 0x2ea439786a7153a 0x23b45ca89490636 0x1e341e2837503be)) (q (w 0x205440282b71032 0x92e34b881713fe 0x92c43a8bd92065 0x1e341e2837503be) (w 0xadc40b89ff1032 0x2de434b8815100a 0x77e30e82990b3e 0x1a6c6898f291e29))) (q (q (w 0x22643608ba10f82 0x34dc0ef424b8bae 0x21a45ec905283bf 0x77c1b090528533) (w 0xcd41df8c568b3f 0x23642cf891f056e 0x289436e459f83be 0x1e3440286730c92)) (q (w 0xadc34c8819102a 0xefc46c8ec70d2e 0x167c4ba8a070c6e 0xd740a346dd83be) (w 0x201480e435d839a 0x3ca434b896b102a 0x4343e08e550ff6 0x190431f869b020a)))) (q (q (q (w 0x1b044eb8ba10c6e 0x1faa3fdc8b30d8a 0x2d6427747eb8c96 0x2a762eb812505f6) (w 0x192454e86c91be5 0x20643bb86370ce6 0x2054402880f134e 0x4943f5896b0d2e)) (q (w 0xf74161884a953b 0x8f44ee825900e2 0x1a7426c81ed0406 0x175c54e86bf0d02) (w 0x222c1ae87eb12d6 0x1cbc45981251c5a 0x203c4d388190ea6 0x23cc77a87fb0d2e))) (q (q (w 0x40841ee4a9d923e 0x494716888b06ba 0x269c40c872f0eee 0xa9c77a8697101e) (w 0xefc46c868f153a 0x77c48f86dd0b3e 0x1b2476f8ee486bb 0xaa41e38673191e)) (q (w 0x1cbc4d38805078a 0x206440788150f1a 0x25b449a86370d2e 0xe047534a9d856e) (w 0xe743a9896296f3 0x1a5c44588191e5a 0x8145bc890b149a 0x1a0426c81ed0406))))))) (q (q (q (q (q (q (w 0x1fec54e86bf0cfa 0xefc459868f11e6 0xd7415b86dd0b3e 0x77c14c81df11b2) (w 0xf0c1598f0a83bf 0xd8c3614299878e 0x315c1e28335191e 0x52400d817086bb)) (q (w 0x6e39a872f01e2 0xcd43d684a31735 0x2121b1cc5706ba 0x21618f81770036) (w 0x2e620bbc75f0a71 0x1ac57d439d80d6 0x13664e98c30877f 0xf1a2cfce7d09d9))) (q (q (w 0xd8a36ec345055e 0x20643c6851b0a42 0x2054402881713fe 0xc2402043638d2e) (w 0x1b9c69b88e48ebf 0x1fee2d181df119e 0xfd24b1c56719f1 0x129454f842d00de)) (q (w 0x1964124872280df 0x1fdc03784071e0e 0x18b43aa87590f22 0x2a346a884a51c6e) (w 0x1a5c40a8805102e 0x159c2b2855f00df 0x1fec10e86a71482 0x16bc22a8ee68fef)))) (q (q (q (w 0x2a344ff87f70946 0x188c3fd8697102e 0x175c31347f78ff6 0x18dc0f685eb0bda) (w 0x2ddc33d823d07da 0x23d23fdc2b900ea 0xbcc18a4a9d8d1e 0x157c29085a895f7)) (q (w 0x2de6391905096ef 0xf141a283390eba 0xadc4768ab70936 0x205440288190f1a) (w 0x205c4ff8e4f0b5a 0x2de46474b958d2e 0x10c6114b79868a 0x39f40a1814709de))) (q (q (w 0x286c482831f0036 0xd7415682b3191e 0x1a9c46e8ab70f5a 0x201440c872f0f1a) (w 0x403c7ed8b77102a 0x16a428d880f134e 0x205c4ff85ad0936 0x2ea45ca401b8d2e)) (q (w 0x269c353900f0036 0x2ddc40a8805101e 0x6e34b881713fe 0x2be464782991199) (w 0x38dc1b18649055a 0x20643c686a70b5e 0x1eb434c8815100a 0x27fc7ed88d111ba))))) (q (q (q (q (w 0x24121aec697102e 0xacc6478a1b010a 0x1eb440c8735055a 0x27fc7ed87550e22) (w 0xf12042c697102e 0x16940428c5716f2 0x237443d87ad06ba 0x20643c686a711a2)) (q (w 0x27fc34c88971fb6 0x1a5c40a8805102e 0x15942b4806f0aba 0x1bc436386990036) (w 0x8743538b771fb6 0x1fdc1de85a303be 0x6e34b881713fe 0x2340748e2916c9))) (q (q (w 0x101c060814311b6 0x19ec21682a709ce 0x3b7422c845500c6 0x12943da8177013a) (w 0x1414589886f139a 0x155c44b883b038e 0x2c1c42c887b0d32 0x1a9c468889911ba)) (q (w 0x1fdc2d1821d09ca 0x27fc54688190e5e 0x1a5c40a8805102e 0x157c2b2855d0036) (w 0x388a037ca410ad2 0xe5411b86730422 0x98c133877f0ffa 0x415455b87ad0492)))) (q (q (q (w 0x1bf2042c4a30636 0x13b46ac81130c82 0x218444188431516 0x2141f18903114e) (w 0xcd434c8b9b112e 0x2ea447686f1078a 0x157c2b4806f056e 0x29042ae85670aca)) (q (w 0x168c0ef86a70036 0x1d4c3c687f7077a 0x27fc40789a71032 0x1a5c40a8805102e) (w 0x1be2968c228037 0x6a042c01107d1 0x148455b401b8c3a 0x37b2124c5ad0b52))) (q (q (w 0xd7614c8c8f06fa 0xc2c47443638f5a 0x323c14c43959202 0x1dfe6fd86e08e23) (w 0x10cc216801f07e9 0x1fde6768696803f 0x218600f87931cd5 0x3a52437c42d08aa)) (q (w 0x270a273c40109ce 0x3f6c1b14a8b86ea 0x2de62038d5a96ef 0x5da5cac1250fa1) (w 0x13ba5ccc67108b2 0x39ac5e4c5ad084e 0x7407586fb1fb6 0x2f3c4e084e297bf)))))) (q (q (q (q (q (w 0x1414604c10b0aae 0x269c5e44c3186da 0x1a5c40b89ff101e 0x2fb62528bec9793) (w 0x27fc40789a717be 0x33b640a8805102e 0x269c27680411231 0x2e642d74919901e)) (q (w 0x2054402881713fe 0x21b45c184a51733 0x1fc41ba89191862 0x15942af8ced0006) (w 0x20dc00e8bc90aba 0x1a9c0928143028e 0x6c2d1821d09ca 0x1cbc3bb86991206))) (q (q (w 0x1a3c17986971032 0x24ac187903290db 0x203c4d384eb0ace 0x21b400d81250d2e) (w 0x23fc3788bd89233 0x20dc5ef88750d1e 0x50c11a81471312 0x1cbc4d389ff024a)) (q (w 0x206440788170eee 0x21b448c83bd0d2e 0x20de2d182f31206 0x21b634b8cf9101d) (w 0x2e0a48cc041153a 0x220c1d985f30d32 0xf8e1f189031292 0x15945cc8fdb1c6d)))) (q (q (q (w 0x201440b89ff0abe 0x19242528697102a 0x21f41d986990dc6 0x1a3c47388ff11ee) (w 0x1a5c40787e707c6 0x157441b821d0d4e 0x2a7448c85690ace 0x21bc4e648838082)) (q (w 0x205c54684a5080e 0x21b410e890f0d2e 0x6c441830b106e 0x29ac2ae83e290db) (w 0x269c3f3900f1ba2 0xf8e4368697101e 0x217432c8fdb1491 0x1b0c31b8c090ce2))) (q (q (w 0x14145cd851b055a 0x168c27284a5139a 0x157c2b2890f0036 0x157443f8e2914ca) (w 0x220c45089170d32 0x2054402881713fe 0x15a41a589010d2e 0x29c42b383e3121a)) (q (w 0x42c4fe434b906e 0xc2c1a543e38aae 0x240a1a5c01b1106 0x6c441834b0616) (w 0x2704344401b8c3a 0x1a644d4835905ae 0x20de30b88f48697 0x2aaa436c3811209))))) (q (q (q (q (w 0x6c829486f880e 0x24660748b6e9107 0x3bca4e0cff3119d 0x192c4418f4b0c66) (w 0x23640ef8eeb123e 0x17b2319c01b080e 0xfb40f684e30d6e 0x24644378505047a)) (q (w 0x205c3a98a8d00ee 0x18cc15b86971032 0x13944b581df11b2 0x18ce313861d0036) (w 0x2394524c64b1c2d 0x29c67898efa94d7 0x203c555c64b1d91 0x29c48198bc98d2e))) (q (q (w 0x262c4954a718c3a 0x203c4d38a871792 0x187400d8a710d2e 0x341c3198a9d0a92) (w 0x3bac5e489209317 0x6c4c58a718dd6 0x7024c5c6330c3a 0x15744e0887b06ea)) (q (w 0x293c59780ab0d9a 0x3c5468987c10c96 0x2ae2a4889911ca 0x21bc1f682ef0bd1) (w 0x59c055836113ae 0x2e8431f8641020a 0x1a744f48bd90c4e 0x269c1b08d230d36)))) (q (q (q (w 0x205c546880f13a6 0x262c2a48d450d2e 0x2432055c61d0c66 0x2e8407490250612) (w 0x206439780ab11b6 0x152430e83610d2e 0x3ce2055c98b0c66 0x1a644f88ebb0b02)) (q (w 0x73c2e849c18a92 0x293c597855d1102 0x12a442089c11256 0x2a1c6178901092a) (w 0x203c40b89a7151a 0x233c49084070d2e 0x18cc2a4861d0156 0x187400d8a711316))) (q (q (w 0x47c68f40ab8c66 0x203c3538d5b1e3e 0x101c40787e714d6 0x84c0f88ed89317) (w 0x2f24596823d1d06 0x30bc726844f056e 0x3544543807710de 0x1a9c2038e071316)) (q (w 0x1d4c397801b043a 0x2a3440789a71032 0x18cc0558697102e 0x39f43cb49c18c3a) (w 0xe740a383f513e3 0x8f471f826494e3 0xadc24c864b203a 0x39342278a7115ce)))))))) (q (q (q (q (q (q (q (w 0x2a1c03b886f185e 0x2a34402898b1aa2 0x2054397875313a6 0x1a5c40c880f102e) (w 0x6c10e86a7080e 0x18cc30e89c117b2 0x1f9c53542658156 0x84c0138ed89317)) (q (w 0x30bc596823d0942 0x381c03b886f1383 0x262c6a882b7080e 0x205c3a989a7151a) (w 0x87434b8819101e 0x18cc13286e50c3a 0x24cc50642658156 0x3b9a499c2b70a92))) (q (q (w 0x323a4c5ceff19e2 0xaa47788a6b896e 0x21ac5388b6f078e 0x262c2508f7118ce) (w 0x25fc03b823d03da 0x1d4c54688051266 0x205c40a878d0e5e 0x25dc15b86971032)) (q (w 0xef413288db1272 0x187431386330156 0x12ec55940ab843a 0x374c6c1867884cb) (w 0x1a5c3258815100a 0x24ce2ae8bf88c67 0xc5a4c5c133060d 0xc3c44e4a8785c6)))) (q (q (q (w 0x2b9e0948cb89567 0x1c42597c0250861 0x37925e4c143096e 0x23ca5efc4071c0e) (w 0x6c48f868f061e 0x30262038b5e97f3 0x1a3c479830b1216 0xc2c4854c318036)) (q (w 0x30c630b8c309973 0xe54187830d11cd 0x2ac347840716be 0x269c5ca43958c3a) (w 0x33b608f87d0972b 0x1d1c37c84b715d1 0xa2c1e24cf18e86 0x1e346788219055a))) (q (q (w 0x3a8448b4cf98e5e 0x2d4c3bf4cfb8616 0xd6c67c86e50b1e 0xc2c48188a1122e) (w 0x3a0c766812319f6 0x101c7038b9519da 0x1524119801b0d4e 0x1f9c4d388191862)) (q (w 0x1a3c5558697101e 0xe540558697101e 0xc2c48643958c3a 0xc3c54e477f824a) (w 0x2f2254ec0ab072a 0xa040928aab9f1e 0x261c1858a65121a 0x1b94506868f11ea))))) (q (q (q (q (w 0x25dc49c86a712fe 0x6c4b58549116e 0x1cbc3bb878d0156 0x2a7449086971032) (w 0x368c4864939872a 0x1a3c47a877f0616 0x1a5c40c87771272 0xe540558a9d1242)) (q (w 0xae458140ab8c3a 0x124424681c0872b 0x59c10483750c1a 0xb6416b82fb05f2) (w 0xce4482477f8d0a 0xe046f9493986f6 0x21ec6878fb292ef 0x2394372903092ff))) (q (q (w 0x2e9a4c3c899119a 0x2ba43804a9d866a 0x8bc63b4ae9896e 0x4644668ae905aa) (w 0x216401e8143137a 0x3a439788dd1a26 0x8bc4c54b038216 0x2d4e18788a49317)) (q (w 0x3c0f588c31141 0x31de17582469863 0x4944c48aab10e9 0x2ba2555c2f31206) (w 0x33b60a18c8f0232 0x243c67ccae90eb5 0xd14156830b1206 0x24141e281230232)))) (q (q (q (w 0x1cbc3c681431272 0xbc21a2c6971032 0x33ee36189398bc6 0x2064397812517e1) (w 0x23647a58d079a7e 0x344e00d8883123e 0x303257dc3bd15f5 0x33c47d98a2f14ca)) (q (w 0x51c07581130246 0x1cbc1de85ef16de 0x188c34b88190ea6 0x138a606c2d500ee) (w 0xdb46338d590bc6 0x19fc60688690aae 0x2bec48582d5148a 0x141403b8e4d1116))) (q (q (w 0x24d405585d709ca 0xef444181df1166 0x344c34b88190e5e 0x246400d88d90c46) (w 0x32e20efc01b11b2 0x203c1a5897512ee 0x220c791861d0d2e 0x77c3128f6917f2)) (q (w 0x2ac2eb801b1166 0x220e02080aa83bf 0x291603b81251829 0x2e841b08d07119d) (w 0x2fe60ef88830a92 0x77c5fc86eb0629 0xa1c8124bf985e6 0x4092606c8cf0c46)))))) (q (q (q (q (q (w 0x1a5c12588190e5e 0x1b1430e863f0c82 0x3a460686eb06c2 0x77c441854917f2) (w 0x2a547d9424b8156 0x20643978e4d1102 0x188c03b82d50d2e 0xd8453288cf1202)) (q (w 0x92c05585491742 0x17aa5d0c1df1106 0xbac3dc8bf987fa 0x39344408fb30266) (w 0x1ae43588a651612 0x1ac616a80ab0bae 0x276a606c1330f71 0x220479681cf1e9a))) (q (q (w 0x276e272816b1c9a 0xf8c57e8c0d1f65 0x217c0ea8e2b1102 0x8e4420820913b6) (w 0x7b41018205072a 0x1d4c4d386b105e2 0x1a5c40c880f0e5e 0x240430e807705aa)) (q (w 0x2e843758eeb119e 0x77c44185490036 0x233a00dc24b0156 0x6c0748b6f202e) (w 0x228200dc24b1106 0x220c125801b14fe 0x3722125cafb0037 0x73c09180670812)))) (q (q (q (w 0x21ec5e88ae3096e 0xb5411583c71c06 0x21644c388cd149a 0x1cbc3c688dd11a2) (w 0x1e3454e86971032 0x152430e86971032 0xdb419a824b0156 0x77c00d888314ca)) (q (w 0x10261028bf887c7 0x233452682d512fd 0x102454e86b1930e 0x187434b88190f1a) (w 0x175c53283e30d72 0x77c00d88830a92 0xfa21f1c24b0156 0x29dc6878b0918a2))) (q (q (w 0x96443d869d0752 0x23343588a4d05aa 0x152405585d7130e 0x1a5c40c87531eb6) (w 0x18740f68203040a 0x220c12583e3180e 0x92e0ef801b077a 0x1a5c40c88d11605)) (q (w 0x92c0748b6f0c3a 0x92e055801b1106 0x28bc39f8e25078d 0xbc46788ae9066a) (w 0x3a40758123024a 0x1d4c5b7839d028e 0x215c40c878d0e5e 0x2264633869700ee))))) (q (q (q (q (w 0x7a40f288a707de 0x220c17185ef0496 0x6e055801b077a 0x1a5c15b83811715) (w 0x31c0318f3c8497 0xb040e780a318ee 0x9545da8d851082 0xfb41ac836d14ca)) (q (w 0x26ec14b82468753 0xf8e12a825916d6 0x1ac616c82d70f72 0x2a3471683a91101) (w 0x203c40b872f134e 0x24040928d3f1032 0x18947b4830b19f6 0x2d4c1878f230bae))) (q (q (w 0xea426886888753 0x2dc41a5892b0d62 0x3da47408b530c3a 0x412c2a4830f1e46) (w 0x220c31285d703fe 0xea605581df0036 0x1e343bb872f1555 0xf0a358cd3f1032)) (q (w 0x1ac41c089770f06 0x1ac6140836d066a 0x380c25b812319a1 0x20643c6872f1c5e) (w 0x217448789171a7e 0xdb453282550d62 0x18947b4833506b2 0x1ac648181ff0bae)))) (q (q (q (w 0xb6416b83e307c9 0x3eb43588cfa87c7 0xea42a484e50616 0x3c8c1f181df0696) (w 0x3a047b4888303fe 0x2ac2eb801b0c4a 0x1ae6074877c8d63 0x1e343978ced1c5d)) (q (w 0x34fc1a28819070a 0x217448789170c3a 0x89c18589030d72 0x41408583e5007a) (w 0x3a041a586b101d2 0x175c0ff8f231ed2 0x2ac00d88830c4a 0x2b546f143458752))) (q (q (w 0x203c4bb88c90d32 0xd14618861d0d2e 0x412c31284e50752 0x6c44185d703fe) (w 0x2f7a00dc0ab03be 0x1d82055c9a70fce 0x1e2c1b141df8dfe 0xd2e1bd8a1a868b)) (q (w 0x1d3c3c58b7b1659 0xdee15b872b0e5a 0xa7430184890ccd 0x1b8433f902d09fe) (w 0x20145d443a98dbe 0xc244918697102a 0x1ac630e830b11ba 0x2604358868f11ed))))))) (q (q (q (q (q (q (w 0x1940a446b1921e 0x140427b46b98e5e 0xadc80247618972 0x215e4088d3e8efb) (w 0x136a441c19b0285 0x243e25c88a19e6e 0x17324c3c0fb0285 0x3c624ddc5830a7a)) (q (w 0x188472849db8b1a 0x29fe3728cbe945f 0x374192817d02c1 0x367c6e186c1034e) (w 0x5f629f85cf0d36 0x69e22184470965 0x14fc2e781cf0b96 0x2aae12b8160953b))) (q (q (w 0x1a3410e817d12c9 0x246c00d891c95f7 0x14641ac89c49607 0x6c25d881311e2) (w 0x256a5b8c53f0d36 0x293430e89051516 0xcd45b88887129a 0x764581869b0d82)) (q (w 0x173c2e58a9d034e 0x1a3c57d817d0a7e 0x146419289c482fb 0x14fc34d84bb1026) (w 0x1a6c0be86c112ae 0x2bec54e853f0b9e 0x271650e8d8a82fb 0x10ca545ca211b15)))) (q (q (q (w 0x2a340a38a9d9946 0x2bee40c88170e5e 0x2a2e34d853f1515 0x14045b8c68f11e1) (w 0x1a6c5108a8b0036 0x362a510c17d0a7e 0x140a545cb710036 0x24225bdc17d0036)) (q (w 0xa94033821f1792 0xa9c32488d7028e 0xf1c3388eff0226 0x1e3439788050386) (w 0x241440c881506ea 0x12540d380a31a7e 0x18dc36083350ba2 0xa044b089310d7a))) (q (q (w 0x69e34d853f0c3a 0x1e3410fc2bb078d 0x73c42486971032 0x22bc5328335034e) (w 0x1a6c29f861d0d82 0xe1c70d8968834f 0x38c27085d9120a 0x69c4448161020a)) (q (w 0x219c25d85190c3a 0xcd41ac8b7b129a 0x351458186c10d7a 0x288429f869b1516) (w 0xe1c4e1895a834f 0x3ecc7614a2186ea 0x1b0416a8a65060e 0x4dc27f868f11de))))) (q (q (q (q (w 0x221c4ad8381120e 0x22ac1ba8a211386 0x1b02510c61d120a 0x246a510ca21066a) (w 0x12fc2808a21138a 0x14fc34d8447034e 0x7ac34441a782fa 0x4c55549c583d2)) (q (w 0x17e02f83069443 0x962545c69b1b25 0x3654555c397187e 0x57c07184ff083e) (w 0x2884545800d01ba 0x14fc22381d103ae 0x15fc25f869b1b3e 0x2aac20f4a218dd6))) (q (q (w 0x111c006815f01c6 0x5841928c2482bf 0x13cc724839702be 0x1bac6cf817d0d36) (w 0x364a0afc57f0a7e 0x1a6c0af84ff0262 0x15fc29f84bf1b3e 0x288c800415f8dd6)) (q (w 0x70c25981618146 0x111c0ae839f026e 0x35540af43258886 0x17446cf869b064a) (w 0x27142bf853f0dd6 0x57e51084bf0d36 0xc96477821d11e1 0x2874478868f12c9)))) (q (q (q (w 0x6c34783249443 0x2aae2c08eee9517 0x2dee00d821d0f6d 0x14fc5c5c3d50d81) (w 0x28825d0c6eb0d36 0x57c375869b0a7e 0x2c165828d209443 0x224424a84b302c2)) (q (w 0x293c2ae8fd10ba2 0x25ec4c780770c36 0x110c22383c91182 0x1b041aa8ba11556) (w 0x1a6c29f8a1d0082 0x23820b0ca210dd6 0x2a2c0b08ba1861a 0x57c29f8a1d1442))) (q (q (w 0x23ea0afc6eb0d36 0x398c0b0c8ef0036 0x12542428b049443 0x15747e885d11122) (w 0x25ec4c78a4f00ee 0x379c1cb8f8b1b96 0x2e8436086bd06ca 0x288400d85491c72)) (q (w 0xc340af83090082 0x189c5c94a8b8dd6 0xc2433e830d0d6a 0x213a582c5490dd6) (w 0xe5c80d83dd1056 0x1b14320897b131e 0x1a6400d8549160a 0x398c37583090082)))))) (q (q (q (q (q (w 0x586545830902c2 0x22ac1cbc01b1181 0x101c3af897a9057 0x7644278073133e) (w 0xef44f08fd1023e 0x20ac0b0801b0b46 0x204a0b0c3091442 0x12e42808eab021e)) (q (w 0x11845f4844a8ebf 0x1d7c2a4836703ae 0x22bc45585011c66 0x255a415c6eb0026) (w 0x3572510c3091b16 0x14047558b450b0a 0x350a545c9650972 0x35742c287611cb2))) (q (q (w 0x2c1625c85011d56 0x57c5828b711515 0xc244158a210dd6 0x250a0afc16102be) (w 0xc247fc41618d1a 0x79c81b482b82be 0x20aa510c5d70c1a 0x376a0afc15f0d1a)) (q (w 0x1832415cc69043a 0x2c1627b8a8b8d06 0x2d1623f8011083d 0x23ea5b8c68d1225) (w 0xf947194b938d1a 0x376c00880150896 0x35925d0c4af1c8a 0x1a3c4034ba98b0a)))) (q (q (q (w 0x5f62bf817c97bf 0x201a5fcc68d1b15 0x1dc6324c0d8d2a 0x3e47fd8148984b) (w 0x1f6c4fb87e50e5e 0x9962a182649863 0x2fca61fc6131d2d 0x3cdc4a184bb0d3e)) (q (w 0x1814304865b044e 0x2fce3128e810bae 0x1f0c1138e5f0c8d 0x2812628c41d1cfe) (w 0xb64178868904f6 0x250c6588223097a 0x230424484170c0e 0x9c40298cd898cb))) (q (q (w 0x1a2416c83e31286 0x319479b84bb0d3e 0x23040ff8bf30bce 0xf8e3128e810bae) (w 0xcbc5e986d30a31 0x9c432389a90646 0x23042f18c51048e 0x1a24029841907ee)) (q (w 0x181c79b84bb0d3e 0xc8e2eb8625044e 0x21c444885691391 0x143c2a18971038a) (w 0x4a44fc49c98a7a 0x3d0c4b88891094a 0x272428c8d3b0aba 0xb6c19783291226))))) (q (q (q (q (w 0xc8c2f381fd1352 0x106402c805d12ca 0x23ec1fb86251182 0x1a7c344840107c6) (w 0x4a679b84bb0bae 0x164466184d30a31 0x250c20e80df01c6 0x12ec34f86890252)) (q (w 0x3a042eb88c11e6e 0x13cc21040e38c4a 0x196c20986048253 0x4e409883e485b7) (w 0x51c00e81428647 0x85c20787088653 0xb547af8306865f 0x103e1c08d6e87c7))) (q (q (w 0x1ca43f883290e05 0x10863c187871356 0x260a4e4c6931319 0x1a6437849838b0e) (w 0x37625f9c6c50d86 0xb3a628c69d06aa 0x136a632c24f04a6 0x1372633cf370a8e)) (q (w 0x147c21e4c779962 0x287e0858a1e9973 0x130416e813101cd 0x336614182f6997f) (w 0x13da676c68709ed 0x1f5a678c3e707d2 0x33ee1ba83811306 0x20643c6872f17a1)))) (q (q (q (w 0x7a407a83150d2e 0x1a2c3e64bd183ce 0x344e34687b69a1f 0x34de484821d120d) (w 0x1fea69dc68d1605 0x160c0d347fb8952 0x1d743f9863c9a87 0x1fce75183c28c7b)) (q (w 0x2c3a6a2c3411bc1 0x3b143384b0f880e 0x3cc49d81429aab 0x87400d894e9ab7) (w 0x79c0f586089acb 0x165c2c88f089b07 0x23c400d83249b17 0x364e03b8c14864b))) (q (q (w 0x1fe26cac7b507de 0x79c3064da38c96 0x12e44e24dc983d6 0xa9c66e8898938b) (w 0x12947288daf0866 0x205c54681e703ca 0x22e266ec815100a 0x22e60f581e7001e)) (q (w 0x7a6e5c4551eb9 0x1a2c4624dd18cde 0x27126e9c8af16f6 0x161c6cd4dd98d32) (w 0x37961a489049bc7 0x37b60f581e50bcd 0x112a6f9c63f0bd5 0x124443b4dfb897e))))))))) (q (q (q (q (q (q (q (q (w 0x17e243bc1c30916 0x22b270bc2170816 0x157466b4e25894a 0x389e20f84fe99af) (w 0x2b5a716c47f083d 0x38da56bc1eb03ca 0x1894333846f0d16 0x36bc338889908b2)) (q (w 0x34fc2858815100a 0x229c12889cd1482 0x2304252860f0c92 0x38fe7c28e509c5f) (w 0x391615b8b8d1541 0x2da60f581e516d1 0x35263708d490de5 0x157432486c91192))) (q (q (w 0xde44f24e4986ea 0x393645d88a71436 0x11dc333862519b9 0x1a643718e4d08de) (w 0x142c2ae82511192 0x36bc44c83751482 0x116472882ad0566 0x1a5c40a88050ce2)) (q (w 0x2dec4e684a50c3a 0x337600780130012 0x22ec4538c950c5d 0x1b847178dec9c9b) (w 0x39344648cdd0de6 0x19c4159863708b2 0x168c1ba8e491ca2 0x2734520855d094a)))) (q (q (q (w 0xef434b8815100a 0x4c00489430c3a 0x2fbc50d4cdd801e 0x3c8429586ab17df) (w 0x142c48288bb114e 0xab41598815100a 0x1a5c40c878d078a 0x50c76981489c5f)) (q (w 0xbc418580e91f26 0x1ec478e8c8f113a 0x3c00481e90f5a 0xcd445d88a703ca) (w 0x19c41f68b689c93 0x2da6252847b05d2 0x19246e48da31191 0x1edc5cc84011bb2))) (q (q (w 0x392429685251b96 0x23145bd87e316d2 0xadc15688991c5e 0x1cbc5468805078a) (w 0x205c40a850b0f1a 0x1a5c52089cd1032 0x24009861d120a 0x129445d88a7001e)) (q (w 0x104c6fd8cb696d3 0x3c00480130c1a 0x23025ccc1eb03ce 0x316443c4b6996d2) (w 0x4c1c083870fea 0x79c007800903d2 0x33745b4487986ea 0x32de345894296d3))))) (q (q (q (q (w 0x337600780130012 0x23020efc1df0579 0x33744624da39482 0x18940898d9499bb) (w 0x2e6455a8d8309fe 0x412c2ae82511286 0x12e466e81eb03ca 0x368c46485670fc6)) (q (w 0x2e6600780130012 0x37b4313868f1565 0x20544028fcf0c6e 0x2da445284a50d2e) (w 0x2e643fc864b0c26 0x232400780090026 0xe5c4574ab39182 0xe2c36643979bb2))) (q (q (w 0x33741cb8ab2915f 0x240098160872f 0xe5c0b0c8ab001e 0x2ace2c38b62872f) (w 0x2d6c31f854d0d79 0x161409d841f0896 0x5f400780130b12 0x2d560e88b548897)) (q (w 0x23225b4c69f1979 0x14042a48dd90c66 0x315c19a82f10222 0xe5c45981e503d2) (w 0x250c3088b7b0fc6 0x18ce00780130012 0x3cdc22584ad0b95 0x14042a48e3302fa)))) (q (q (q (w 0x4c178830b0222 0x112e0f2800903d2 0x24141858cfb0fe9 0x226422583351733) (w 0x18cc15d82b7101a 0xe5c45985ef0c22 0x3c4a18b7b0fc6 0x2412225c0090026)) (q (w 0xc2c3fa861d19f6 0x2dec3f183971166 0x3c00980091286 0x18cc1f78bd08c67) (w 0x5c1de89431156 0xfbe0048013001e 0x274c4088db91f11 0x21e41e187830f0e))) (q (q (w 0xfbc6ec89c51192 0x250c5bd87e303ce 0xfbe00780130012 0x3d5c79b84130c11) (w 0x4442808e3302fa 0x22dc1f7833505e2 0x79c0f281e90896 0x1f8c1cb88b303d6)) (q (w 0x4c004894316f6 0x246417841eb801e 0x22945a98b490f6a 0x9440f281e903d6) (w 0x4c00489430d4e 0x2a041e141eb801e 0x1b467d81170e02 0xc2c0a487f5007e)))))) (q (q (q (q (q (w 0x206444c878d0e5e 0x187469f8b6f1c0a 0x2dec3f188bb114e 0x3c00980091286) (w 0xbc407483971166 0x1bac3dc81e503d2 0x5c1cb88b303d6 0x5e0048013001e)) (q (w 0x315c15b8b991131 0xcd41f787f90c22 0x7ac37587b9002e 0xe5c4598b7b0fc6) (w 0x24009800f1286 0x4dc6eb401799ba 0x7ae2a58a1e83d3 0x5c1cb88b302c2))) (q (q (w 0x4c00489431ba6 0x3c4a18bdf001e 0x1bf2007c0130012 0x18343fc4017826e) (w 0xbf4324864b0412 0x44c09b87f50d9a 0xfa41f383eb09fe 0x1a443db4161801e)) (q (w 0xd1c78542518f9a 0x260c3e68f590532 0x3ec403878106ea 0x1c0403b87b50f1a) (w 0x2064397814700ce 0x381407780f91a7e 0x250c30e8e310226 0x161c3b087b707d2)))) (q (q (q (w 0xe5e1ef800f07ce 0x1d5c747833b0f99 0xf0c15982ad066a 0x19c37d8397078a) (w 0x3cd43c6872f028e 0x3d407780f91032 0x1edc30e8e051a7e 0x38c43b081131286)) (q (w 0x11241ef87810b0e 0xfa4220844507ce 0x44c4a540ef801e 0x30b40748e051482) (w 0x3c1f483e707ca 0xe5e2ae8a4081f3 0x3c1f483e709fe 0x187428d80f887df))) (q (q (w 0x250c34687b7139a 0x110422280ef1caa 0x32b207cc00f0892 0x1dc417c444b977a) (w 0x1dc669f89428c67 0x16243688aef1ca9 0x47444284ff0aba 0x27fc1e282f90226)) (q (w 0x205c3c6877713a6 0xe043b88819101e 0x110422283e70892 0x3e43eb800f07d2) (w 0x1fe43248e728ee3 0xf9c1f58cff0da2 0x215c4174811801e 0x3a9415b87b51022))))) (q (q (q (q (w 0x39542808d129023 0x33c409b88850ade 0xf9c224855d09fe 0x3c1f48441088a) (w 0x1fd44a180f90fae 0xfbc72a48578ee2 0x221409b84ff0b12 0x112442b8811070e)) (q (w 0xfa4220844507ce 0x250c07c87d7001e 0x182207cc7710fea 0xf9c1f586251f2e) (w 0xfbe363800f088a 0x44c1f78bf10f69 0xf9c72a858909fe 0x1104224844507d2))) (q (q (w 0x34fc40c872f001e 0x34fa1f7c391110a 0x26e23b8c943182e 0x2cb411c82b1004e) (w 0x1dc417a8121022e 0x1ddc1ef87810716 0x1dc49b88190ea6 0x250c69f8817151a)) (q (w 0x2f6c1848bde87bf 0x1104224844501f2 0xf7c3fa8943001e 0x1dc628084de87bf) (w 0x3ec3c0c309100d 0x204607487710f6e 0x39541f787f516de 0x18944a187b507be)))) (q (q (q (w 0x2f6c1f483e50c1e 0x1104224844501f2 0xa7433443df801e 0xf7c1f7c6090c0a) (w 0x3c22283e707d6 0xc243fa43df8d8e 0x3e41878bda8feb 0x3c2248441088a)) (q (w 0x203c49984fe90af 0x250c3f586970226 0x185400783e907ce 0xf7c3fc88570f6a) (w 0x111407c8bdb0fea 0x2f7c00784410892 0x11042248445108a 0x140426d43df801e))) (q (q (w 0x1fd665b87cc8fd7 0x3c1f28e331a25 0x383a3fac7f51286 0x1fe430281610c1e) (w 0x15bc324864b110a 0xfac36786cd0aba 0x1fd472a83df07ce 0x112422284411286)) (q (w 0xfbc3fc4161801e 0xf9c1f5860f0c22 0x250c363800f088a 0x203c4e9816087bf) (w 0x5861ef89430d2e 0x161c72a83971285 0x111422481610fae 0x1e021efc00f0882))))))) (q (q (q (q (q (q (w 0x18c427046cf930e 0x18c600783e907ca 0x4ec63186910f99 0x3a431887b70d9e) (w 0x111407c8bdb0286 0x13fc08984410892 0x3c1f483e707be 0x206439781610fae)) (q (w 0x1f52318c81713fe 0xc343da46cf8f5e 0x4ec408814500ee 0x303209dc113032e) (w 0xd447f54781861e 0x189c3fd865d101a 0x1d4c3c087b50626 0x20544028817151a))) (q (q (w 0x38d435085010f6e 0x1ba40e883a70dc2 0x187409d8885026e 0x206439786311caa) (w 0x3e45ed894309ee 0x11241f284450882 0xfa41f383df09fe 0x1e060b087d7001e)) (q (w 0x22143c08bcb04ed 0xfac3188e550276 0x111407c8bdb07ca 0xf7c27f84410892) (w 0x1f5c00783e907ce 0x34fc40c872f02c2 0x2340c5413b9286 0x17ac1398b4a82c3)))) (q (q (q (w 0x152c27042739cba 0x250c5bd8d0e87bf 0x1114220813b18d2 0x35da1f5c00f0892) (w 0x15fc6bb44498b0a 0x1a2428b80148c63 0x5223c0c5d70826 0x301a3d7c1471dae)) (q (w 0x81420483091b52 0x17aa3eac5d70616 0x395a3fac2eb15ee 0x1f0c270867f0976) (w 0x1044ab82ef05d6 0x12f4198480d843a 0x1a444c648119bd2 0x203243cc21d10af))) (q (q (w 0x964510865f1e6e 0x2216460869d0d36 0x1afc32d85490de1 0x17842ef880d0d86) (w 0x250c117860d0c12 0x8142eb88851612 0x7fc18a82eb0406 0x230479683e2901b)) (q (w 0x1cac15b8c8a87c7 0x22163078e9b00ee 0xc1c52683ab131d 0x2244442860900ba) (w 0x8144a1822f07c6 0xb542eb88c103da 0x229e34f8d90914b 0x17a245bc87912ad))))) (q (q (q (q (w 0x2b6c07d895701c6 0x91c1538b8f131e 0x8941a18053082e 0x104188898d1186) (w 0x249c08f85d711f6 0x218c4b240e392ca 0x38c18589130802 0x188421840e3924e)) (q (w 0xfb403b872b0f4e 0x38c47085e91d36 0x38e20089650bae 0x9c7118f050ce5) (w 0x2cac218873f0ffa 0x1d3c3d388050aee 0x12844cf8ebd0932 0x1dc580872b056e))) (q (q (w 0xc5c74d888505c6 0x38c307862511c2 0x17bc4a08981124e 0x38e2008965023e) (w 0xf1c3c3872917e1 0x7da18bc2b701f7 0x1c0439d87471b1e 0x8c09281190dea)) (q (w 0x8f40a481470092 0xadc31080771656 0x1cee08e8a968047 0xd243568821174d) (w 0x218e57487109043 0x19c05548bb822e 0x2b4c11e40ab80da 0x127c29585ae9187)))) (q (q (q (w 0x1f2e03b87ca9193 0x246606584850181 0x1dc767493383a6 0x261e2c98dc29297) (w 0x26e615b86211c7d 0x2716108840715a1 0x27e250fc569161d 0x51a4fcc565092e)) (q (w 0x85e033821714d2 0x1f5e09781350fad 0x2a0647281ff2065 0x263c34b8ad18c46) (w 0x263c177903295a7 0x143c2438f3695df 0x2bde25c8cc309f6 0x2d26302848d09ed))) (q (q (w 0x7fc37d80ed11fd 0x127c2b188e50f62 0x16bc2d4807700ce 0x1cbc4ff81470652) (w 0x2b4c7028819102e 0x187428d89491312 0x2254089898f09ba 0x12e426f80390fae)) (q (w 0x264201cc95b15de 0x2d4e4098b4b8d16 0x2d4c4ba846f0071 0x256c4c784b915de) (w 0x2dee345898e8073 0x26442a080391e6d 0x12e426f84dd16f6 0x13f201cc95b15de)))))) (q (q (q (q (q (w 0x169a5bdc489091a 0x27fc252842d18b6 0xfb45698817151a 0xe44c7861d0a36) (w 0x2bbc25c84df09ba 0x2d4c4ba403992b6 0x2bbc4ad84b90072 0x1dc6434039931e)) (q (w 0x2d4e65084308b4f 0x2e664ad84b907da 0x263c5cc80771501 0x2f4640b8ad29733) (w 0x14044ba8a41131d 0x2e6401c855d12b6 0x2f7e34080e69733 0x205c5468ad11731))) (q (q (w 0x51a568c98f15a6 0x30b2569c0670092 0x263c5778ad113d6 0x256c01c850112ea) (w 0x2b4603b8afa8073 0x1cb45e84aef8aba 0xe40898077028e 0x2a01cc98f1502)) (q (w 0x2cfa540c5550a86 0x2b0457d4b3f8826 0x205c4ff84250846 0x2b0629e8d04884b) (w 0xd361a6863b0d59 0x2d2a5ccc6231d7d 0x256c01c89690036 0x113c1fa4039931e)))) (q (q (q (w 0x2d2e2bf8dc2889f 0x13725e8c5931e6d 0xff478d4c078a86 0x12f408284dc981b) (w 0xd406c83e6982f 0x2ed423585ec98b7 0x1a2c47d4c63812e 0x322e1fb8d74990f)) (q (w 0x2c25b4c44716d1 0x3c443064cad8546 0x330e4e989be996f 0x2b1e2538ac72055) (w 0x34d266ece011c25 0x140874cfb8a52 0x24bc2528dae821f 0x1eba497c8f50c36))) (q (q (w 0x52459584c915a6 0x188447580771dce 0x1cbc46582b7094a 0x200c529880b0ea6) (w 0x2f8e4048be28993 0x33fe27e84011541 0x20244ff84c91509 0x132647488cb125e)) (q (w 0x2082497c387146d 0x12a426648218a62 0x343e09b8b629a0b 0x17e2689c68b11f9) (w 0x1ea630d8aa10f52 0x35d608e82111c21 0x112a549ca931509 0x16645e8444b8eba))))) (q (q (q (q (w 0x2ce659c86cc97a3 0x19ea6c7c1511e11 0x1ec26c8c6210562 0xc946894beb97d6) (w 0x368e6338f089b2b 0x36427c85130d11 0x37c34440d981aa 0x137426f851115ee)) (q (w 0x3662eb84b901b2 0x146206fcfa30b5d 0x3cdc2c9815b17be 0x2bde25c84d709a6) (w 0x3d224d4caa51351 0x2d2c31884dd1a5e 0x12e459f8da30a7a 0x36600380d8954b))) (q (q (w 0x1a24334825305c1 0x144c6c5860d1a4e 0x12e46bf8d770832 0x2dbc46542e18886) (w 0x3a401a8d9d17bf 0xb8440383fd09be 0x175c25c889d01b2 0x17943128bde81b3)) (q (w 0x35b426d80e908ce 0x12e406c8f091e6e 0x1f2c46540d98bae 0x2d242ae8625094a) (w 0x359c209811309ee 0x12e455288f301b2 0x109449b40d98bae 0x34fc40b8a8d1542)))) (q (q (q (w 0x187425c88cb00ee 0xb8606c850111e6 0x1a24584881b0a31 0x17a42698f370d3e) (w 0x18942eb89a903fa 0x26a62b78a40884b 0xb6c2124aa191fe 0x109631285d70972)) (q (w 0xb7c2268a471e11 0x181c3c88255003e 0x1b403386490dea 0x2a3440284331f9e) (w 0x131c4758817102a 0x100406684a50c3a 0x179431b8d9d03fa 0x12e427f841315ee))) (q (q (w 0x1094550887d025e 0x1404479889d072e 0x3647348e81100e 0x1a5c17086250bae) (w 0x300450d40d98c3a 0x33946d5841e84ab 0x109609b84fe85c3 0x1bea37ac4911959)) (q (w 0x2a960368aa180ce 0x1fdc2d74af795f6 0x20da5efc51b1693 0x23ca41bc60f170e) (w 0x20dc5fc85491692 0x146c24a848308fe 0x20dc4b78bf8906f 0x25be7b386e2906f)))))))) (q (q (q (q (q (w 0x20de47d88371a25 0x2e1e22184470961 0xc946cf80d70ebd 0x18dc677869697f3) (w 0x204c5fc81810d86 0x192c5c385011b3e 0x12ec41b849511fe 0x23ec19286110d36)) (q (w 0x362c53f84b08c23 0x23f447d83250c22 0x111c47785ef190e 0x36419246118886) (w 0x184447a8d1311de 0x15bc1c386d0864b 0x164c2cc8f088c23 0x2e1e097880694ff))) (q (q (w 0xb0c0e680a31fdd 0x321e3738bb897f3 0x5a656c56f0b59 0x1ec5ee4017838e) (w 0x174c41b85ce97bb 0x33be1c88db499cb 0x952693c6fb1475 0x97c4e9838d14c2)) (q (w 0x3a9434b8905101e 0x32b212ac56f070e 0x204c6894d7f894a 0x10042ae8a589b17) (w 0x28f227dc4fb09f2 0x42475a4a3d8972 0x368e06c88fa9b3b 0x2eb25c3c135170d)))) (q (q (q (w 0x12945a4415982b2 0x23cc4f588fa975b 0x12e46c584b909ba 0x154c6894d8b91f6) (w 0x12e451f4dab91f6 0x150c5584a3f9b56 0x13f46cb84151e12 0x35fc43e8a7f026a)) (q (w 0x28fc6c584b91b3a 0x187434b881713fe 0x340874ab191f6 0x36ae51587b0821f) (w 0x1874702811315d9 0x2bb66c588fb01d2 0x21f408a806d1a4d 0xfc576855d14fe))) (q (q (w 0x2ac442d8e050292 0x206440b872f13fe 0x187447b88eb0d2e 0x28fc6c580e911f6) (w 0x15fc2c28f0894ff 0x2bb60898b629563 0x3a447d861d1c0a 0x29fc4798ab11b16)) (q (w 0x3c9c0de4a3f947e 0x4d404e8be71e62 0xe8c0e14a7f838e 0x21b447483530146) (w 0x2274616882d066a 0x239c51f88fb0c3a 0x36740e384b9084a 0x1a5c40c872f1532))))) (q (q (q (q (w 0x29fc47d861d1533 0x21f45ef8a7f913a 0x30f441e89ff195a 0x10b4200843500c6) (w 0x205c5468ee71196 0x187428088f30d2e 0x36aa558ca3f11f6 0x1c847028fdb199e)) (q (w 0x10944738ab110b6 0x10d4216806d0802 0x2a3425c88f711d6 0x205c4ff8cad10fa) (w 0x23cc47d861d0d2e 0xfd2558ca3f0a02 0x16b464b806d0f26 0x23dc4758fdb0292))) (q (q (w 0x27fc40c872f098e 0x23ec30e8697102e 0x2ac451f850111e6 0x201c0fd803a97bf) (w 0x2c345f3808d1b3a 0x7ee44e8017026e 0x29fa586c5431b01 0x294061883708fe)) (q (w 0x71c0318b0d1e12 0x32b443e8073107a 0x187434b881713fe 0x28fc28088f311f6) (w 0x29fa41bcbdf10b6 0x5340c28807082a 0x71c03180a5037a 0x1cc41e8087170e)))) (q (q (q (w 0x3c242a18c2c830b 0x32b443e8837030a 0x187434b881713fe 0x28fc28088f311f6) (w 0x2f7c42d8ab107da 0x10546c781bc830b 0x367453f8135013a 0x20f40e3818509aa)) (q (w 0x32b443e806300e6 0x187434b881713fe 0x28fc28088f311f6 0x5120c2cbdf10b6) (w 0x1cbc25c8185153a 0x1a5c40b8a8d1032 0x5120c2c8fb0c3a 0x232c03b8c2f1946))) (q (q (w 0x206439784b9030a 0x187434b8817151a 0x140447984a511f6 0x36844734185947e) (w 0x95446588e9061a 0x32b47278bf1092e 0x1ddc47b88eb0ade 0x205c4ff88190e5e)) (q (w 0x1ec212ac1130d2e 0x3ac39081471542 0x127c24b8bdd10b6 0x6447b88eb092a) (w 0x100f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,549710363957796167558068674705),(13,139102516093015),(15,99143871166979902219583558),(17,732945131827845787275086954537),(20,515044718053547161499015979150),(24,66497856797758229383905413),(28,139649050722388),(32,139103724535895),(34,10551960982613777399815),(47,7342659925882862485639),(50,1072087508490764745174706987016),(52,10920940892388331929607),(55,168797668231353643618377823241895214628868),(63,11275468937),(64,105564995911824),(66,65894242622850079749456004),(73,56825896815999337094086789),(85,1022569908321455216064475758601),(87,113260906021007),(90,98962556829748),(108,8523364153083766448180),(111,436899746758705172),(112,981902380739747991),(113,69823362185530272497205279),(114,117661972979867),(119,77077323003619972412899393),(124,968354193227153473),(125,292766964349476886),(135,98966516703367),(147,188022327074823),(148,1035947224662728838),(149,212945636025492529259076435972),(157,118207298977924),(160,3837283093786159906824),(172,7932942222692631871635),(175,139103321989303),(176,56825896815999337094086801),(187,2515281262251981731506388558430236),(190,9445872500154771898583),(194,549710365064744937062173933588),(196,66800826099900788803485832),(201,36558191927280464109599749622318907532),(208,10551960982613777358867),(210,10551960975468025602070),(211,77380587521269540861190228),(213,67405731857672160349945996),(214,62870636590030026458628232),(216,67405731727066671241920652),(218,2576128490155799620174094440783916),(239,262462633281657466569179332624),(240,170982581846078),(241,1044959372592316565),(244,9408807852129016660127),(245,1013428127954018461),(249,262462935697557289666426953732),(250,1315079681179164676),(251,1315079681447600132),(253,2475675395267122368985206349940810590958190644),(259,810742502202318980),(263,13958232730964579545593444893926244356),(267,56628539998215),(268,10846928735012546469894),(269,10847144907794660253702),(270,16979255381),(271,175926223011857),(280,1035923583082487942),(282,1540300898059345975),(287,1139537711398051893),(292,123323420585954960468361245),(293,4686017987456105111593),(296,1135023664128901252),(298,445704055778445338673282449439),(300,102266259734690),(306,1148538315798208669),(308,126034501461787381667758092),(309,105015844151461),(313,68312426258419626032734356),(315,1135034664614461636),(323,18858582120),(328,9445602263833211363488),(332,14906410421716555104311),(340,1441221704109383721),(354,869296994543542434),(360,15034097808),(361,227057674674255),(365,9408884439714182652111),(368,77077507502626044578029774),(370,207263780814903),(372,1477237858758156356),(383,59848063818106017361830023),(395,35738154770454),(401,7932987261437885997188),(402,8080615255571071402036),(404,18790662149),(407,468430991934283783),(408,124258908332187),(414,14905446626656480772125),(418,8681133780854952417782217212092445),(421,21103644591356310488466182758950354988),(422,1711436584051908637),(424,869298644079460514),(425,869298643609600157),(429,100066162040855),(430,14906410421716555063325),(433,6490633543660572011995914073202717),(445,10367894426023178543145),(452,144295676237479092629783422816950273032236),(454,1720444882952609823),(458,1333122667058069521),(459,14966268001),(461,1148524020670759074),(462,153934379589637),(466,9445881507353221144751),(468,77380661294731186580938902),(469,1148522920622260386),(470,1148522919883980959),(475,864796144030818462),(477,1144019871287582878),(479,153935184994309),(495,8301994215351803682964),(497,55315034743434373644714104),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,9798992004),(503,9371990951566763475142),(506,1459212463857246212),(511,116561924366468),(516,1062973771169046661),(518,262474421489161483201370275844),(519,571992890830938134),(520,12027736550504854511622),(525,126458200178887),(526,117661570228358),(527,126457663250566),(528,123624508162562818603925510),(530,8191322758108935544991),(542,15053020595190753755202),(544,923326993851793540),(546,932334193106534532),(548,8302007728900404797575),(549,58488181990142461536291120857374621727),(551,1459212464192790532),(555,13577299091389214728261),(557,127558517137613),(559,633902378470208083279465431197),(560,1153060606586691772),(564,188031454339142),(568,67103463518288104782012566),(569,1657381843852976176),(570,2251609936497483573855380341899308),(572,5192923314532387405344066262769809),(574,1724939137671037008),(590,1585320401457242129),(602,123314344747336099095494722),(603,1823994134915096582),(609,9224371956933029240979),(610,981902380739747986),(612,569510453152200969752318214172),(613,591805464999363113123002499206),(614,468418346275225608),(620,1860180168674123855),(627,767592950577887046731829927991),(634,14966907031),(637,534855084482396673157794234376),(650,619038331847659695132846284983),(666,2150173130585465956269840052797468),(679,8301958157414907936913),(697,188022595969055),(699,122407650373614628820762655),(701,67707963033333395198836788),(702,105785658223679725256687646),(719,15090976931200427900932),(723,10920940922625841242148),(725,1724931989905834064),(731,77078356093389130666623135),(762,4464607518978239553577),(768,619042261483807790925434208406),(776,14093884489946423107615),(788,1477288986652958799),(791,14905541226988472623148),(792,8302021240249378291847),(793,231451358846998),(794,1139540463197888669),(798,37480722275684918933962796),(803,138554371571884),(810,1720444883556900943),(812,13503584176538181550126),(817,139654017630414),(818,139654017630382),(819,131407076245678),(820,139654017433774),(827,1914090322020401200),(849,1017933926738911415),(850,1144052860663316666),(855,23624147041),(856,876598),(860,130870057188814055807459336),(861,9335070436322008604836),(871,3006815),(878,1441187617906696221),(890,131402243891334),(891,67102393472023290916814995),(892,1769950938648330244),(893,1787965337157812228),(894,4503148070054836992469201363058833),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,7748447747163028619411),(899,572010485298946103),(900,3837386685926659776550),(901,180325276221481),(902,3547445),(903,1860056469454905382),(904,122113314174702019078897693),(905,3318029),(906,3318031),(907,3350799),(909,3481873),(910,3547409),(911,3252501),(912,1585336894333083677),(913,37480722203628425615786028),(916,3449113),(918,3514649),(919,3547417),(920,3416349),(921,3514653),(922,3547421),(923,3383583),(924,3547423),(925,1261038134985220113),(926,3252517),(928,3350821),(930,3252519),(932,3350823),(934,3449129),(935,3481897),(937,3547433),(938,14352044320389790793794),(939,1783483730447679532),(940,14499618272979467206722),(941,1819512527466643500),(942,1842030525603495980),(943,76472860093849494552281234),(944,1013431976379195590),(947,270245117116448776),(949,2150190453584585897409895756611588),(950,2548009),(951,468418346409426952),(952,8302003224201265709204),(955,3547447),(957,307041168527758110209454997532),(958,292763115588919316),(959,3456929962904943368284155977807455041161191446),(960,571993285661201328016884719763),(966,3547457),(967,3187055),(969,3252549),(970,3318085),(972,14462706768234515324934),(973,3252551),(974,3318087),(977,1535784652907249672),(978,3023177),(979,3481929),(980,4058747620308732420134),(982,14942340130748496445506),(983,693271811987972809492684406790),(984,14610298737421724516418),(985,3318109),(986,756685010740740136),(987,954843394345042004),(988,864771401797632064),(989,1139531116677685405),(990,227055460081686),(991,3449175),(992,77380587498728999716487330),(993,1139532216055480440),(994,4685936901222000156713),(997,436900846270488598),(998,1134987379439861884),(1000,188023401275414),(1002,623991603125146213725712318597),(1003,9371914350785645805694),(1008,3579082725450198777904),(1009,963850593599782998),(1011,3383655),(1012,3449191),(1013,8302025743299115630788),(1016,170428463505427),(1017,572008834085142588),(1018,75868433991950390196084892),(1019,23690420328),(1020,1035908187637710950),(1021,111233277801816093196886033),(1023,311994441502579288907440308268),(1026,3481969),(1027,263423249372284593068664838728269730682409535028772885),(1030,5132021622404628132868495837691991),(1032,8338887690853832376467),(1033,9335065929974743187604),(1037,100067639189659),(1038,59378191638545),(1040,4612172453920750510109),(1041,557135889458790364289495687303),(1045,9335034403677772824780),(1046,4401810305995681375456423547379846),(1052,4422080338314117699579800034803847),(1058,119860593524856),(1067,16912416853),(1072,446468079780826202061856875920495798173762),(1073,53174799168548895386719700154031685638),(1078,4686017987456105152567),(1079,12101532543345400250409),(1083,631416523351564853400065794198),(1084,8053776469),(1089,1261060126694170644),(1090,8596574587253111947295),(1095,1441187619047702573),(1099,7464798320405253631381003559247889),(1101,16913375373),(1103,968389374981496855),(1104,8117549295912521187534),(1105,210021687222375),(1106,38385170507433198205419235626860421161),(1107,1148542164492001458),(1108,463918594536169494),(1110,1585335794821365789),(1111,1720444884026351671),(1112,193520556802065),(1114,131406002446470),(1115,14228062295),(1116,127558852722851),(1117,53174799168548895386719700154031726598),(1118,4685936918815998222391),(1119,140204712665261),(1121,3837138962656104988680),(1123,188029844250711),(1124,193522435891277),(1129,1148541615004549255),(1135,1441220604597878829),(1142,66524816048169),(1148,13208620918393929523270),(1153,1491011),(1154,544992733879058492),(1159,8117549295912655429838),(1160,66498188942734347585355909),(1164,7637744768020833730696),(1170,4464580475937247166512),(1175,572013781887352863),(1177,62569032400989367489888392),(1179,1477237858892283912),(1180,8744644003431160627348),(1181,154488296628246),(1182,13577272056596035665965),(1183,436895897662758920),(1185,80273342496888),(1187,3837359667078345818120),(1189,436899744946921501),(1194,193528878342224),(1201,1860056472005386327),(1207,631424986385772032009985843354),(1211,1860056470931382327),(1212,1657385142991847469),(1215,571983613073922168831363842078),(1217,1148557008301646014),(1219,986407080079646870),(1221,8523251546600273862791),(1225,1441187618913443871),(1226,188023401332823),(1227,626473226449950868908974514229),(1228,2892057),(1229,1720444882482815007),(1230,77380587498732848208527522),(1231,423386198426435592),(1232,108313439240333),(1233,1540284404713701407),(1234,9408812373322977894598),(1235,3383639),(1236,69827109330975),(1237,3383607),(1238,279253416017051668),(1239,154485544902678),(1240,34088551628820),(1241,1400689309610598431),(1242,3416445),(1243,1396185707164590121),(1244,495449289687285801),(1245,68010158000121807321170079),(1246,153937466810388),(1247,210015244574782),(1248,3657725124163509827740766249787777183035572232),(1249,1153061709319749822),(1250,463918594066292758),(1251,544759509646406076895413289100),(1252,16912416821),(1253,812186592599899356783402090500),(1254,8120967260),(1255,1540300897656692758),(1256,1153061709319864540),(1257,3383679),(1258,9408915964911037358277),(1259,1153060608063275196),(1260,1148557008301441183),(1261,68010194893606652984156305),(1262,869299742987010207),(1263,1148557007965921468),(1264,725145517147291678),(1265,2629929),(1266,2555846082063747991168796903096350),(1267,3579060207452061884447),(1268,1148557007965921461),(1269,14832050273),(1270,194072325898302),(1271,572013784035213392),(1272,1463717712080592900),(1273,13577348634285194215472),(1274,1157494381789249600),(1275,3416405),(1276,436896997912920086),(1277,436900847076171846),(1278,626464157218677831915835392145),(1279,3514721),(1280,2892097),(1281,436900845264011305),(1282,1148555905367113890),(1283,1153061709319864508),(1284,1720444882952658999),(1285,4685968442362645954608),(1286,1148557008301686972),(1287,9334908288592877338778),(1288,2629943),(1289,571992890495336486),(1290,193520556744781),(1291,9445872513899069612189),(1292,1153060608666992819),(1293,262470492037476332793191841836),(1294,9445872513898734166197),(1295,463924093771833366),(1296,8781690619463804051628),(1297,869296994543485073),(1298,175934678769712),(1299,9335025395928627650708),(1300,3416373),(1301,1787965339640979460),(1302,210560839303216),(1303,1657385142521823273),(1304,9335052421375286984858),(1305,1148557008301629628),(1306,77379554463061318557016224),(1307,572013781887467568),(1308,436900847076171798),(1309,980554901272097694702830632989),(1310,972895731307413637),(1311,7969961830872479948852),(1312,8120967262),(1313,1148555357825917087),(1314,544992735355396137),(1315,1017933926738911410),(1316,1612358492567167063),(1317,129757943185445),(1318,69824827367455),(1319,69825901346903),(1320,1441221704109391903),(1321,3449161),(1322,2892105),(1323,3837359667078345834504),(1324,3837359668177857462280),(1325,1153061709319880926),(1326,1130524467044843668),(1327,1585336894333091927),(1328,1720444883154198590),(1329,262470492258846274375257702404),(1330,1139514621721690274),(1331,13614165527149926465544),(1332,154485075001366),(1333,262463238002875734110222065670),(1334,1139538264241840292),(1335,1139514621251829917),(1336,5679290115979549802664140252356616),(1337,572010484359217183),(1338,5152281742740121736583994464714894),(1339,1126024165750956215),(1340,3514711),(1341,2810167),(1342,1139534965237235890),(1344,995412629462950021),(1345,194068164886588),(1346,23623114844),(1347,12886278197),(1348,153935319212039),(1349,1071983719068778662),(1350,3514697),(1351,436875554885640197),(1352,3578983638010448625672),(1353,53332488298516),(1354,18791718920),(1355,153934379532305),(1356,1361020683474641809658115554475927862383356536357522931732),(1357,238048428613670),(1359,1477234008789426184),(1361,66497856896837421320347788),(1362,218257487446025),(1363,1477237858892300356),(1364,13577299091390087168077),(1365,77380661420837475651690679),(1366,851279847053607069),(1367,3023201),(1369,1148541614467752086),(1370,139654017376430),(1371,15053020599039849799746),(1372,71333560125763489279221905),(1373,22078980104),(1374,1139548159443697837),(1375,35738288832529),(1376,1013430326977396884),(1377,11275468809),(1378,53331011903508),(1379,53332488126481),(1380,436899746758688776),(1381,1139538264241578148),(1382,1396185707164516383),(1383,64079746868077093224218708),(1384,113949449821436902342524969),(1385,18790801415),(1386,1148557008704381135),(1387,15570935971),(1388,2629913),(1389,292766964349321236),(1390,292768063860949012),(1391,1396151622304055327),(1392,1153061709319880894),(1393,92368640942129),(1394,42540427859498684541034913448173207702),(1395,15237582609869884022815),(1396,14943123743886230568966),(1397,972894631594008597),(1398,1013431976379195415),(1399,113949191544443597551697961),(1400,1044959372659425413),(1401,21542125576),(1402,572010484829003831),(1403,8053050086542650369411048725299218),(1404,9408965508355497320607),(1405,113949449821436902342524936),(1406,66498779238544706425299091),(1407,62870636653085369849487502),(1408,468418346409443336),(1409,9335016377178527531072),(1410,71939609662750368669941926),(1411,9371909852130196578344),(1412,1126024165952250003),(1413,959367336615452819),(1414,66196547657539709675143308),(1415,463924094242054166),(1416,67707446749699107198189704),(1417,1139529467276009619),(1418,69824827285535),(1419,66499000599473590939918484),(1420,8191075032088595030158),(1421,62870046294216368882516103),(1422,68010194893611054185111712),(1423,633893310309017319551949906080),(1424,972895731307806868),(1425,1441220604597764125),(1426,1720444882482896927),(1427,19931496456),(1428,26391030841364),(1429,1333122667527872550),(1430,162730942472230),(1431,12101532525199028715525),(1432,1477237857079926792),(1433,9408771818932743168154),(1434,62870636662092569238446216),(1435,210015244574814),(1436,4685968447862754230310),(1437,66497856833787026402869393),(1438,631419243840446821342454792354),(1439,8523409190731657134287),(1440,1013430327178879174),(1441,972895730301067411),(1442,1035947775090065607),(1443,9408965501208202059959),(1444,544992736026787920),(1445,1013430327178879126),(1446,1071984270166646959),(1447,1481743658012770352),(1448,8744252144078855471142),(1449,812155769087243862340228644872),(1450,77379554463065167451660447),(1451,8597155632980245651604),(1452,1071983720074371111),(1453,1130522268155822230),(1454,66527432966152),(1455,544992735355519031),(1456,75564874335441879278280861),(1457,1013431976379195542),(1458,5131994375935777747448446611333268),(1459,16913170553),(1460,1153061707776245979),(1461,1044962122310688903),(1462,1477288986652835881),(1463,8120508436),(1464,12214509622),(1465,1067447680156934276),(1466,589327770314307554101868961831),(1467,58492522448082075042694697135748079645),(1468,207264854761527),(1469,1076479072627450006),(1470,4685936913316963295240),(1471,9408852906269715611798),(1472,13577375654783514107952),(1473,1148555358832672879),(1474,1139516821281816738),(1475,7932910687049342812212),(1476,864770297587703849),(1477,9445872513898734166177),(1478,180874025353264),(1479,572004985794330655),(1480,138004548583588),(1481,12080291892),(1482,227056064061495),(1483,1720444882482872351),(1484,1333132013376708644),(1485,7464798320405253933122178593194032),(1486,1585320401323122719),(1487,77075699505508196780597405),(1488,626465669999504546960073957460),(1489,257520848090832961501909032968),(1490,4685936918814521786416),(1491,175926223011881),(1492,77379554463065167384281233),(1493,572014334193418278),(1494,66527433597020),(1495,968373436358566035),(1496,869296994543140880),(1497,3088681),(1498,108313439338637),(1499,68009751991577410062631048),(1500,9445881522746383933602),(1501,14906410433264178700341),(1502,1585320401255964703),(1503,153937332396051),(1504,9408843898520101027960),(1505,846776247694557221),(1506,1139534415614607388),(1507,67103315944335515105501319),(1508,53174799168548895386719700154031718406),(1509,1148557007630377119),(1510,14093884489946423025695),(1511,9335025395928627847325),(1512,1004420928699408543),(1513,77380661434341676591579256),(1514,1004420928095117432),(1515,65289927305009753146703992),(1516,1153060607123431581),(1517,981897982156210240),(1520,1148557008100139198),(1521,1927670940025290832),(1522,1612358492567167046),(1524,9445746396616225054880),(1525,5679337159514763458467752835358751),(1526,202317321011297),(1527,4103484136126525053443514676682186144065372204),(1528,18790817814),(1529,9335115473969160388796),(1530,869283249304879120),(1531,170428463505439),(1532,515044718680813029445344657553),(1533,9445602263833278414911),(1534,968361341193584760),(1535,210015244132399),(1536,1720444882952527919),(1537,1148557009039663292),(1538,13024392226168759689224),(1539,8080646798916378140820),(1540,544992736429400119),(1541,1139542110049312935),(1542,64381351133681695375556741),(1543,153937332477957),(1544,13209454081026391023695),(1545,869298644079050780),(1546,66527432982536),(1547,990910679572979859),(1548,9298163434072474353694),(1549,954875284410507429),(1550,475422778704764485921533329460),(1551,9335025395928627650581),(1552,9445881522748330090677),(1553,20605184100368234123130393486312914948),(1554,23689764886),(1555,77380587498732848476881044),(1556,77380587498735597255950484),(1557,519972560299795235629690440237428496515116),(1558,990910129817288852),(1559,1477237857751449641),(1560,194069977014277),(1561,1441221708136063035),(1562,207993875794555024665588318212),(1563,108312969494662),(1564,18790817812),(1565,1441220604597854239),(1566,1477237858892283921),(1567,1477237308465479748),(1568,815249400095285269),(1569,990910129816895557),(1570,76170185763930494244798588),(1571,1441221704109490207),(1572,31433842382078812067364872),(1573,3837138962656104972296),(1574,22079807592),(1575,990910129816248341),(1576,76471679389624492671361171),(1577,391847256132935688),(1578,8117535783463230546077),(1579,544992733879042096),(1580,7932955736241568268447),(1581,7342610376390283010182),(1582,1720444883154100286),(1583,1441187618108071967),(1584,626473225859519980254772060317),(1585,8560063959507563290756),(1586,102816216842384),(1587,68010121106633660036661453),(1588,981902380337037398),(1589,3837359668177857445896),(1590,31434469665959508711882760),(1591,257511175245285881634546302984),(1592,702630269400129597),(1593,210560839303228),(1594,999917329072046230),(1595,544758907139085351666620579974),(1596,544758604907153010367893471240),(1597,292768064666255380),(1598,292766964349476884),(1599,1139532215585316984),(1600,76473265944715673285705885),(1601,227053312335894),(1602,3210012722242485739549),(1603,1148557007093506210),(1604,119860592836685),(1605,1013428677710028948),(1606,1139534415213011092),(1607,14905446628856040898589),(1608,67103352950441142543171730),(1609,1477288986652753928),(1610,122408425186410819356295234),(1611,119688342092277903713206338),(1612,8228216247351033626654),(1613,3837138962656239206408),(1614,123159329734855),(1615,1585335794821480477),(1616,999917328870326343),(1618,5071142200200959281524266887250066),(1619,436900846270316552),(1620,8523368657784918950023),(1621,959366236432547868),(1622,1585336894332993567),(1623,56630687752233),(1624,7859209291242790887558),(1625,77379554490089513927573649),(1626,1148541615004549240),(1627,77380661366797578859495590),(1628,1010196854899879905402200621122),(1629,9445872497402972487837),(1630,9445881521098660233422),(1631,968374535534575763),(1632,1144052860663341242),(1633,227057674805310),(1634,66498484090639526938181777),(1635,53198639737299335484866695),(1636,4685968444011913281567),(1637,963857187447693335),(1638,139654017458350),(1639,12987985065750416711748),(1640,18790662151),(1641,122106193731505510781788213),(1642,170428664832031),(1643,972895731105652807),(1644,1396149973036703791),(1645,812187197062890234389511913540),(1646,421967083977700032731452289480930111832068),(1647,51509735027119074660969475826635653124),(1648,7674638256168252850309),(1649,1585320400517718047),(1650,77379554490087313092378676),(1651,131407277514886),(1652,981886983952621719),(1653,193520556818524),(1654,999917878962077875),(1655,38387453493361538668879903),(1656,67103352950414751847989380),(1657,1153060609606516909),(1658,9408979015304142626978),(1659,57430433512784046031290513),(1660,5679337152260212272467214726217734),(1661,436895895045439496),(1662,24025817167),(1663,99140108535664046445961257),(1664,4058752123909836505136),(1665,41543060570417834259477853543242899606),(1666,468411746118410248),(1667,66526292402217),(1668,1261055728110870545),(1669,436899745551015958),(1670,1585320400987488287),(1671,8302034750498370150559),(1672,972895731307823254),(1673,138550545686580),(1674,1540287703718486038),(1675,1148557007496159389),(1676,1657421977034260584),(1677,6936846556150277352341345514569732),(1678,180326886834193),(1679,227054990180374),(1680,3837386685927330594824),(1681,9445872506202488479932),(1682,188031454339094),(1684,188022327394359),(1685,207262103035926),(1686,137454457340082),(1687,990910679573217413),(1688,153935184896022),(1689,1441187618577842207),(1690,53332488126472),(1691,1139528367697477686),(1692,633902377326244210292368334998),(1693,1139528366354800704),(1694,1153061706366836926),(1695,3080313),(1696,15053034108739421585474),(1697,77380587521267887567216724),(1698,4685909879623765975069),(1699,9664659465),(1700,9408911457463387553982),(1701,68009715161149554038136982),(1702,1697914238821498888),(1703,9445881514501254799550),(1704,8120721449),(1705,9445872506201683009693),(1706,61146678563865985865969347980081709100),(1707,991299),(1708,9335178530960543547549),(1709,463918593931976726),(1710,633901772974222062693268439220),(1711,5152281742740121750094793346826382),(1712,623976489818163862212545265694),(1713,1139548159443837116),(1714,1139533859148005463),(1715,972895731106570390),(1716,47833453608980),(1717,1153060607593390268),(1718,972894631594926228),(1719,292768064666525718),(1720,170432825581599),(1721,77379554490089513994952861),(1722,56628540153887),(1723,999917878962176135),(1724,8191327264457945768071),(1725,8523395679382683246727),(1726,8560307180278941778052),(1727,193522570108959),(1729,127558852591779),(1730,18790662161),(1731,8191075032088661450767),(1732,8191322758109539254407),(1734,1153060607593439420),(1735,62267206792470830632886324),(1736,1657384041869320233),(1737,66527433138198),(1738,117659824758836),(1739,1130525566757953671),(1740,68010194790009567702106260),(1741,1148557009174143198),(1742,7859123709654858776628),(1743,1139534415481462938),(1745,1040449725718233140),(1746,1720501510016532542),(1747,1657385142991724561),(1748,138554371571901),(1750,2695489),(1751,13577299091389214629929),(1752,1697914241036107814),(1753,1720444884026400823),(1754,4685968444013859700798),(1755,170434436251703),(1757,9445881521098123239623),(1758,1585320401323089951),(1759,69521425955105635693084806),(1760,626473225859556014000868442271),(1762,1441187619047645213),(1763,96720817879233314876301360),(1765,1477237858623922246),(1766,1148557009039925468),(1767,1148557009039925461),(1768,812186592784456873911494688817),(1770,262474118335261271873208705030),(1771,9408663734191356371094),(1773,981901280825409620),(1774,860289795288826018),(1775,1842030526073356337),(1776,572010483352567839),(1777,1148557009174143191),(1778,4612231011161266962461),(1779,626469296850763880140341936284),(1780,959366236768223379),(1781,981889732597473426),(1783,77380661434355418943291554),(1784,170430141284407),(1785,1139534964297597092),(1786,77380587633858430155210914),(1787,1017926228882333860),(1788,16040902799),(1790,4685864838129934131229),(1791,468427693735067656),(1792,252559716987521837668862312452),(1793,14906410433264178700348),(1794,66527432982548),(1795,188023401275411),(1796,57179302428689),(1797,153934379515921),(1798,1139538264241643693),(1801,1396149423549374502),(1802,13208337187765825708079),(1803,13208364209916567019527),(1804,1261055728110698504),(1805,1148557008368713906),(1806,188022797295635),(1807,194069641347094),(1808,1148538315932745878),(1809,13503584176538181550119),(1810,193522435891229),(1811,69521425950599287017750662),(1812,9408965504507206557855),(1813,188025011888159),(1814,126457864577158),(1816,9408852905719624155286),(1817,1139534415213011140),(1819,7464233776522854857858349510787138),(1820,9445872513898264404125),(1821,999917878961578119),(1822,8523409190731656716435),(1823,4058752123908024418352),(1824,68010268423848631332905102),(1825,2576128491667288936085707345477676),(1826,436887651124494377),(1827,10920940901734180765704),(1829,1022438075987951764),(1831,193520556818509),(1833,633893310308972276954982228088),(1834,1008926177124515936),(1836,999917878961954963),(1837,116558701961237),(1838,8744747577974843482260),(1840,9445800424966601416864),(1841,14227767349),(1842,864795044384989340),(1843,8560329705974398238855),(1845,119687567288493311217205314),(1846,77078245444448234050519202),(1847,292766964819157014),(1848,8117526774614708363397),(1850,1000345016090395721732169203716),(1851,57430876234641815261855886),(1852,13577290084189959888913),(1853,1071983720075411495),(1854,1842020080779714564),(1855,117661570228361),(1858,1071984270166999175),(1859,1720444882952609847),(1860,262474118076966323544475885574),(1861,1396172513494884393),(1862,1135013221117165622),(1864,37782953658532082238308398),(1865,89464975227449398050234376),(1868,8560329705973257527431),(1869,153937466695711),(1870,10920940892388331790341),(1871,1333157305902301225),(1873,176480139853886),(1874,572008834085142576),(1876,77379554490085665703985309),(1877,1139534415213011077),(1878,1139534963693428900),(1879,59847953106111429574983815),(1880,15089914069593136472110),(1881,20771337592410081520240230993746149422),(1883,864788446912544809),(1884,51682885140499),(1886,572004986129735688),(1887,1333122667527872548),(1888,14610298723676822274079),(1889,126457663250599),(1890,33551491928950896100589612),(1893,69825901371479),(1896,126457663250575),(1897,1787965339640979465),(1898,262463237744594295481530769412),(1901,68010194889106355112902815),(1902,12987985065750416695304),(1904,1720444884026400827),(1905,68010121088617062100770900),(1907,1477237857751433257),(1908,1148557008100139191),(1909,1157564200911634496),(1915,2662693),(1916,47193029724323313617874886896212115460),(1918,9408979015306290380975),(1920,11806335077677747380245),(1924,981897982156111924),(1925,14905446628856175190060),(1926,9298172442926566744188),(1927,1035947774888738918),(1930,981897982156013608),(1931,549711270910478344857154977934),(1934,14905446628856040955950),(1936,4612231011161266962491),(1937,127006747828393),(1938,53199193144132843315757192),(1940,1040455772629491847),(1941,631417430230410524706970222739),(1942,860288145685758111),(1943,1135013217291386932),(1947,119861063303365),(1949,77380587633858429484122274),(1951,9408965499558397722799),(1952,810733704968315012),(1953,1148540514217484408),(1954,13577272069241694453807),(1955,10847144917140509089798),(1957,1008912431550562358),(1959,619027450555899340452879679642),(1960,515041091128496350622567727240),(1961,1842018981268070406),(1962,210015244238895),(1963,77380587557299986947023036),(1965,1333122668668723236),(1967,824246153117728888),(1968,9371990951566763212966),(1969,85769960726549),(1970,4058752123909970722864),(1973,8265145769249046364316),(1974,1013429776952729720),(1975,202865734369302),(1977,1013432525396369528),(1978,77379997225459182223335584),(1979,84633109218593665676902422),(1980,572014333119815688),(1981,65894242622850078675615876),(1982,9335047913926496157736),(1983,56630687752212),(1984,8560307180278472016004),(1985,1044959372592316548),(1987,1044962122310926447),(1989,9445881522746383933623),(1990,153933104447495),(1992,463924093772226582),(1994,202866875203601),(1996,9408965504507206820030),(1997,8781695123062088728678),(1998,6678523090535292575892),(1999,631415918482700567427897598072),(2000,391848905736118303),(2002,631424986385772032009985843350),(2003,153941627289608),(2004,194070715285591),(2005,9297983259302731743356),(2007,2150098845719631791801134055735300),(2008,35738154598417),(2010,711638568166678583),(2011,1481744757793030224),(2012,837766848812695697),(2013,153937466695687),(2014,11807303351597028188180),(2015,175926223011885),(2016,1139534415615606904),(2017,633901773896568274677445279828),(2019,9445881522747994783951),(2020,8117288054694178029629),(2021,67102725648525156399890567),(2025,12101532540045724098568),(2026,1950128462002315286),(2027,153937466613780),(2028,4685909891720205729800),(2029,193520556679197),(2030,4058770142156972343376),(2032,591805161882311353947127013526),(2033,1148557006153965730),(2034,9445881522748531531966),(2035,1153061709319626942),(2036,1914090321752105008),(2038,53332622516244),(2040,1153060609606656157),(2042,6862963503626974257287),(2043,6308945927),(2046,13577871048541890682921),(2047,68010120926460533521105029),(2052,1008876143573262423),(2053,111225861345967199717154864),(2054,14906410421716555120693),(2056,9408979015305954599074),(2057,1153061709319610556),(2058,7674566190327676338225),(2060,1148545463831945391),(2061,5192923322692747408753945948192913),(2064,170437120548886),(2065,227061969379350),(2066,1261055728110870548),(2067,77380661434348271983411359),(2068,13577299091387939422253),(2069,18790645777),(2070,1130507972356915350),(2071,572013781216206870),(2074,25233924137),(2076,9445872500154369015981),(2079,66498779238544706290983045),(2080,846818997066093715233740349462),(2081,67103020796430335752716433),(2082,68009715161141307633746065),(2083,9335065932723455115348),(2084,512564606734553706001419346056),(2085,1139534964834541732),(2087,36558070220434978329843901458767986772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f6c2d68af7192d 0x20de40b89ff01d6 0x21c58689331e11 0x734403883710b6) (w 0x12e447b88eb0596 0x27fc40c872f01d2 0x1ec0898697102e 0x61412a887d170e)) (q (w 0x23ec28088f30c3a 0x97c1e24807947e 0x1a5c7ea8818906f 0x20f440383129267) (w 0x239c49988e91b0a 0x13cc12a887d084a 0x206439784b90226 0x187428088f30d2e))) (q (q (w 0x363a403ca3f11f6 0x29fe0e181bf014a 0x134c0468fc91209 0xe7c0fd801711d2) (w 0x29fc1ba87f111ce 0x2fc44658777113a 0x23ac001885b00c6 0xca40a38067098e)) (q (w 0x3a44038d85107a 0x187434b88190e5e 0x7ee0c28a3f11f6 0x27fc0fd8d7f10f9) (w 0x14044798697102e 0x7ee51f88fb0c3a 0x23a42b783870341 0x7ec0e381d310fa)))) (q (q (q (w 0x131c475885b0006 0x51c03383290e72 0x20643978d85107a 0x140447981850d2e) (w 0x68651f88fb0c3a 0x1bec0fdcc971475 0x19c0d080eb1fb6 0x23dc4758329028e)) (q (w 0x205c4ff88190e5e 0x140447981850d2e 0x68651f88fb0c3a 0xe7e219844f0861) (w 0x325c3c986fb0096 0x33c26388f711d6 0x27fc0d0813f1dba 0x61434b8817151a))) (q (q (w 0x23ec30e850111e6 0x324c6164a9d947e 0x28ec28d86fb0096 0x187447b88eb0b52) (w 0x28fc47d850111e6 0x33c07480f1153a 0x2a344ff81a1027e 0x18740c28697102e)) (q (w 0x12c3d74a9d91f6 0x2a862538c3d0866 0x125c1ba8a610f61 0x10cc38f81c714fe) (w 0x46c02580ff10fa 0x4fc47b88eb0002 0x2d4a000c85b019e 0x2a8441e80010f5e))))) (q (q (q (q (w 0x68409f8edd153a 0x274c54689ff100e 0x206440788170e5e 0x131c47581850d2e) (w 0x1404479861d0972 0x30b2000ca3f11f6 0x216c2aa80e907ee 0x12c4e540ff8002)) (q (w 0x1e4c37d8067028e 0x3fc07580f103f6 0x205c3978a8d13fe 0x23dc47586971032) (w 0x1404479861d098e 0x42268a3f11f6 0x23ec30e8b5c81ff 0x23ac64b8aa5030b))) (q (q (w 0x28fc28088f311ee 0x1fda0d0c001089a 0x7ea38fc8fb0c3a 0x205c08a89ff154a) (w 0x23ac43e86971c0a 0x113447d861d11ee 0x140447981850002 0x28ea3d7c0ff147e)) (q (w 0x23ac0d08aa50e3e 0x1404479818511ee 0x30b20d0c0ff147e 0x3641fb841f021e) (w 0x344c2a9843f11f6 0x239c212816b11f6 0x1ebc0d08e05022e 0x447d861d0972)))) (q (q (q (w 0x1fdc6bf41a181fe 0x1404479861d10fa 0x13223d7ca3f11f6 0x6f40a78a231f72) (w 0x14c3d781c70182 0x13cc6d1841f00b2 0x28fc28088f3113a 0x68442d808f087e)) (q (w 0x26fc47a44c98002 0x4d404e81c306ea 0x203c4e98a99038e 0x3fc47d861d0d2e) (w 0x40d0885b0aaa 0x95427f40018992 0x23cc30e84b910fa 0x132451f88fb0a02))) (q (q (w 0x3fc06c800081ff 0x310c61e400191f6 0x2d2440b851b151a 0x129c0c280e90d2e) (w 0x1874000883d00e6 0x28fc47d850111e6 0x140425288f28003 0xd4c55140ff947e)) (q (w 0x16b20c2c2c31446 0x42ae871f01fe 0x651f850111e6 0x270c7f385911bcd) (w 0x1b9c35e83650736 0x14bc47e869913be 0x146c00088ff113a 0x1cc58040ff90b6)))))) (q (q (q (q (q (w 0x76441e84950802 0x1d8467281130b96 0x14045bf85870dd2 0x187400088ff0972) (w 0xff461641a191f6 0x3fc68b8d1284ab 0x23fc47d81a111e6 0x1a5a07fc51b0002)) (q (w 0x3aca0d0c61d1a56 0x30ec1e283c70706 0x23cc2ae80b486cb 0x2d600088ff0b0e) (w 0x1b7c6fa82a114b5 0x2ddc0bb44c98d32 0x19c41d5847b11ce 0xcd436186370c8a))) (q (q (w 0x23dc4758375120a 0x1a64226851b113a 0x205c4ff88190f1a 0x129434b8815100a) (w 0x23ec47e8a410a16 0x279461188828e3f 0x316c12347af8a16 0x199c67386010c06)) (q (w 0x6fa087ce65021e 0x13fc08781c70302 0x30b40748e050226 0xba42b683ed10fa) (w 0x2fcc19a89050f5e 0x19c433c8637054e 0x232c38f86e30c92 0x18c03b806d00ce)))) (q (q (q (w 0x225c5208afb107a 0x23dc47585a3094a 0x12e426384e5113a 0x10fc05a88e90a36) (w 0x447f8699089a 0x27fc54688190e5e 0x1a5c40a8805102e 0x23ec30e88fd01fe)) (q (w 0x23f426486e511e6 0x146c00088ff113a 0x220c43e410f816a 0x30b406080e9038e) (w 0x241406c8f371bf2 0x19247dc86710d56 0x227436f86e10d42 0x20643978443087e))) (q (q (w 0x18c5208815100a 0x20f404780771196 0x2d42528afb00e6 0x23a430e84b90d2e) (w 0x146c00088ff01fe 0x366087852f10b6 0x237c35582ad17dd 0xdd448283c51e42)) (q (w 0x20142528a4101b2 0x1a5c40c88150f1a 0x23ac47986f30a3e 0x43c353844d11ee) (w 0x3fc47d861d11d2 0x137406a80ee81b3 0x14045bf8d771a5e 0x23fc06c80ef8972))))) (q (q (q (q (w 0x2d407f88e90002 0xdfc0d040d98a36 0x4d409c887d11ce 0x125c671410f8226) (w 0x23ec08788e88303 0x3ddc2e6410f81fe 0x2064397850115da 0x146c47d83251a7e)) (q (w 0x4ea0d0c0b5098e 0x130c6ce860184aa 0x322261c51b016a 0x13fc02c80c502f6) (w 0x232c7dc84c3021e 0x18c0398077107a 0x68447984a515f6 0x131c28c832502ae))) (q (q (w 0x23ec69f861d0972 0x5ee44e851b016a 0x2d425c810f1b11 0xc0668600821f) (w 0x131c47581131c0a 0x2bec033806d02d6 0x187425c8d3f094a 0x3c24479810f1b3a)) (q (w 0x2d447d80d902f6 0x1a9c379410f8a36 0x12246e586db02ee 0x142c08784ff0802) (w 0x23dc47588f31482 0x447f84b9098e 0x205c546816b0c3a 0x2d447d80ff1a7e)))) (q (q (q (w 0x3640bd8f0908de 0x2c740898f76821f 0x43c2808b7f0ec2 0x23fc25c817b1e12) (w 0x206439780d90002 0x146c05a88fb1a7e 0x43c34c8d12821f 0x43e47d800111fe)) (q (w 0x308c57b81151c09 0x1b427287b113ca 0x5ee34b8afb00ce 0x9e406281a90195) (w 0x18dc0ae8bf306e2 0x21f433882a70a32 0x11ec2398f090962 0x18c0bd846f0ada))) (q (q (w 0x290444b8afb107a 0x1a644ff8805094a 0x1a5c47e8817102a 0x23cc29785210a5a) (w 0x23fc25c88f711d6 0x2d447d861d0002 0x43c42d80d90a36 0x3ba06cc0ff11d2)) (q (w 0x2d407f88e90a36 0x2d606c800111fe 0x1b8a06cc32b1bb9 0xa8433440ef89e2) (w 0x43e1c083c481ff 0x576019846507fd 0x71c51183991ced 0x6861048f8682f7))))))) (q (q (q (q (q (q (w 0x36bc11d86491cf5 0x3cc43341a9856e 0x100447c8c58864b 0x4dc27c84fd0d0e) (w 0xfe4045846c8657 0x45408d8fae8117 0xf1c0a382af06e3 0x241440c878d0e5e)) (q (w 0x1bea157c623206a 0x1bfa232c1150236 0x14da261c38306f2 0x1c1221cc53b0872) (w 0x80c7c14519860a 0xa8418345378bae 0x180e1158b4d0a77 0x342eb88b50c11))) (q (q (w 0xbac7c146db8982 0x19fc00385d70a2a 0x181a28ac4c1097a 0x175c28a83010db6) (w 0x1b6e098841c8a2b 0x182430383070912 0x1454344832d001a 0x78a37fc5d705aa)) (q (w 0x1bfc28c810505de 0x14562eb85150662 0x21c4493882111c1 0x41429b451992ae) (w 0x80c2f3827b05e2 0xb542eb822b04b2 0x14de28a8013000e 0xc1c34486d701fd)))) (q (q (q (w 0x122416a80d501b6 0x175c29b86070c12 0x179c13d82f081b7 0x1a444ab46ff8406) (w 0x180a3d7c68b0e3f 0x36c37f82590db6 0x14dc30486070912 0x175c00680130a2a)) (q (w 0x180c33440db85aa 0x1824303805d082e 0x14562eb82d5045e 0x14543db821d0fc5) (w 0x132c5a6451581b6 0x78c1788a650456 0x175c28a8005040a 0xd6412c44cb85aa))) (q (q (w 0xfec37f82f10c8e 0x8142f485e703c6 0x2d340f3822f07ce 0xb542eb86070c0a) (w 0x29947a741e781b6 0x1a6432e83ab01ca 0x175c70684cb1c36 0x179a072c1e705aa)) (q (w 0x110c32382771836 0x175c5028689098a 0x132e07280db05aa 0x175c10181e30dfd) (w 0x2ad4304451585aa 0x9440f385d7045e 0x145426580e501b6 0x179c1fd864684a3))))) (q (q (q (q (w 0x175c12882050bd2 0x1072072c51501ca 0x197c301860900ba 0xb542eb80e50456) (w 0xf92072c00f03ce 0x8140f3c5e915e2 0x181c302822f07ce 0x39445c80db0bae)) (q (w 0x132e10283ea84a3 0x13442f441e783ce 0xeac34482030dfe 0x180c1838ab50dae) (w 0x79c117860900ba 0x22e406d82d50bae 0x79a072c25101ca 0x40d2128c5d701b6))) (q (q (w 0x14de03b86231a9a 0x230429b830b0f69 0x360c2f4840107da 0x36c128800903ca) (w 0x106474c42518bae 0x179c1ac86468c07 0xdc61b83fb05e2 0x4ea36bc5d707ca)) (q (w 0x96436b85e9040a 0x18246c1822b0a2a 0x180c12880db05aa 0x191a36bc5d701ca) (w 0x2c25f86890d6a 0x179c0f183fb05e2 0x14541f382050bd2 0x180c12880db05aa)))) (q (q (q (w 0x39436b84130bae 0x79456b8d7c81b7 0x180c12880db0012 0x1a92004c5d701ca) (w 0xcb4321863f0756 0xbbc65f40db8886 0x79625f8a7c81cb 0x81400583fb1be5)) (q (w 0x1dc5c6843084a3 0x1a3449388e1056e 0x278c75f451587da 0x238444882b714a2) (w 0x2102301c927131e 0x125415b846d011e 0x2eda36bcc2f1d7e 0x1b5c41d46db895e))) (q (q (w 0x1b6c56184330952 0x206440b8753151a 0x15645f986030d2e 0x964382829f02ca) (w 0xbac177826b1e5a 0x14542f581ed0406 0x18fc03e8375065a 0xc2418386891c36)) (q (w 0x4ec09884c1002a 0xb542eb81e504a2 0x100400786250c1e 0x104c20c80090bfe) (w 0x382c620821e84d7 0x2b0c6268432853f 0xa7c49345158952 0x1d4c11e81ed0612)))))) (q (q (q (q (q (w 0x10cc3d5878d0e5e 0x23846a382b90952 0xea14fc2d50a2a 0x36c3444515820e) (w 0x4ec09884c1060e 0x7b42f5889b0a2a 0x20641f68753047a 0x1dc15b86970a6e)) (q (w 0xa7c427883b1082 0x183c16a85d700fe 0xc2420c84010c4a 0x1b5e004800f0bfe) (w 0x1a941d582031f39 0x1c14183868902a6 0x175c09884c10202 0x24a236dc00f05aa))) (q (q (w 0x1c1648286ff8d16 0x23844938e4512e1 0x3cb40b4854f0e0a 0xa920b4c44306ea) (w 0x31644e380bb017e 0x2ab41ab846702d2 0xbc42f5833506d2 0x8141fd81070a2a)) (q (w 0x1b5c04786db07ce 0x183c16a85d70612 0x17ec200800f0c4a 0x110c20c80090bfe) (w 0x2fe28c898c8177 0x146631b81698d1a 0xf9c10283fb0bd6 0x175c18383090262)))) (q (q (q (w 0x17fc007862505aa 0x9ac05d84190012 0x2431285188daf 0x17aa28cc26b0176) (w 0x233a1fdc20507f6 0x20643c683c50a6e 0xd2463e46db8d2e 0x2634470892710e2)) (q (w 0xbb413f82a70db6 0x375c0b28cbf01d2 0xeac1ba82d50606 0x17ac1f6815d001e) (w 0xcb435283ab0406 0xfec09d84c10d12 0x183c16a85d70a32 0x17fc200800f0c4a))) (q (q (w 0x2ec22184190012 0x2ee18486d704d6 0x3ec21fdcda90bd5 0x146642789271ec6) (w 0x205c4208a8d1a39 0x73c28c8697120a 0x205c546842c8a33 0xadc63e46d78d2e)) (q (w 0x1b6e47089271ec6 0x14642e884950dae 0x1bbc19a83bb06d2 0x2b0c15743bb86ea) (w 0x20ec4208843106a 0x6340ea829f109e 0x141c1dd8f2d06e6 0x1ac4007830309f2))))) (q (q (q (q (w 0xa7e19a830905e6 0x10b40ea84a511b1 0x2a342188ac300ee 0x2e9a157c697102e) (w 0xc5c49343bb95e6 0x6360c682af11c2 0x314157cac3028d 0x1b5c40c84950e5e)) (q (w 0x9b405886db0d2e 0x44c0c68373049a 0xcd414f830718b2 0x1a7c28b85110a26) (w 0xb401b868905e2 0x291c25f83ed02ba 0x64102800b0bd6 0x189430782d50bae))) (q (q (w 0x106400485ff0802 0x9ac05d83090826 0x1e0407285ea8163 0x2c409d83ff0982) (w 0x2ec20c82d50bae 0x39608081688163 0x3941f3810702d1 0x18dc2ef8da905e2)) (q (w 0xb5405d83090162 0x1064004800f0c4a 0x3bdc22740b184d6 0x30bc013826303ee) (w 0x1d4c54683c11732 0x1a5c40c88170f1a 0x246c1ba82b70a6e 0xb8c0988309060e)))) (q (q (q (w 0x1a2c4ac40bb85aa 0x1d54284825101cb 0x113c25084990f22 0x1a5c40b8a8d185e) (w 0x6449685d70a6e 0x23544ab80bb07ce 0x106420986b10162 0x3c312860f05e6)) (q (w 0x2c600485ff0802 0x9c227859f0f2d 0x269c5468b99185e 0x206440788170ea6) (w 0x2ee15b85370d2e 0x100405d83091235 0x23544ab894d125a 0x2c400486250c1e))) (q (q (w 0x259410e80be8177 0x17ac31b80bf8d1a 0x5a61028107006e 0x30a0c6c68d0db5) (w 0x1bcc0ae802d039e 0xa9437085eb0102 0xdb455686a51b52 0xbc419a8327031a)) (q (w 0xf9c09e820502d2 0x111c21f84f5001e 0x17420e847f0916 0xbac1b683fa827b) (w 0x249c442889084d7 0xa7e312896511c2 0x9ac3fa43fb8d1a 0xffc1fd81ed05e2)))))))) (q (q (q (q (q (q (q (w 0x4f4003812d01aa 0x10fc22380e10d12 0x175c181805d083a 0x17fc2fd862505aa) (w 0x2ec18480b10012 0x40413582f081c3 0xffc2f58637017e 0x1c006841d087e)) (q (w 0xbc40b48110817f 0x30209ec18d066a 0x9f44b8884f0396 0xf8c7228e0904e2) (w 0x238407189271122 0x17fc20086250c1e 0x39020b4c3090012 0x5a228cc1510b06))) (q (q (w 0x38418383750d1a 0xf9c02c805301d2 0xc2405f813d020e 0x18942ff80b10176) (w 0x2400785d705aa 0x235c29b896480b3 0x38c6eb889082d3 0x5a410e868d0d4a)) (q (w 0x110c2628689065a 0x1642f583ed07fe 0x3841838401020e 0x2ec18480bf027a) (w 0x2431285ff0162 0x224202cc5d705aa 0x3cb434680e381c6 0x4f402c82f106d2)))) (q (q (q (w 0x3c31285d7017e 0xc1c05d83090162 0xb5400485ff01c2 0x80c79683fa80b3) (w 0x384183805903da 0x17fc16a80bb0612 0x1660588009001e 0xc1c02e812d07cd)) (q (w 0xb5410282031e5a 0x263c03b8ebc8163 0x239205dc8e11122 0xf0415b887b172e) (w 0x2064407878d13a6 0xeac1d780bb0d2e 0x203a05dc24d06ea 0x183c07186971a3e))) (q (q (w 0xc1c08983090802 0x2fe16a80090bfe 0x138c0e081cf0a09 0x1f5413586bb02ce) (w 0x2fc09683e707fa 0x111c24582a50102 0x13d402e841d087e 0x2ec18382ed05d6)) (q (w 0x183c16a85d704a6 0xc242fd84010c4a 0x2400785ff00b2 0x4b405f4081866a) (w 0x107421f87d507ce 0xc1c17682eb00ba 0x29942ff805905aa 0x2ee004800f0102))))) (q (q (q (q (w 0x1dc1e08dad0861 0x216205fc92511c2 0xadc47088e31bca 0x9ec2f583ed017e) (w 0xdd419082590406 0x2045568a650176 0x189430785d7066a 0x206004800f0802)) (q (w 0x6c05dc68b11c5 0x189415b88e1017f 0x3d42070c0590012 0x269c463413d812e) (w 0x243078697101e 0x1a5c40c878d1b8e 0x242ff860f05aa 0x2c414f40e181c2))) (q (q (w 0x3c2ff830903da 0xdec0a4426b8012 0x3a40868f5f0643 0x1dc13582f101c6) (w 0xb5404080e111c2 0x2402c83090c4a 0x19641318e028103 0x1d0433981f7051a)) (q (w 0x1e5c3ca86370f1e 0x126422785eb0f22 0x3afc61781ed004e 0x1d4c5468805165a) (w 0x206440b88150f1a 0x5a415b83ed0d2e 0x20446b896112ca 0x183c17185d70bde)))) (q (q (q (w 0x16426384010c4a 0x2c0c37f40818012 0x131c1848081124e 0x119c005408180b2) (w 0x38612a84090a22 0x17ac2aa80b102c9 0x145c1fb80db09c2 0x37a440883070f02)) (q (w 0x1a2407083e70262 0x106420984b91962 0x175c2ff80590102 0x166004800f05aa) (w 0x1554352859b02c9 0x12e41fb84e10aa6 0x155c5f940818a2e 0x5941b786410612))) (q (q (w 0x165c2cc8a210d4a 0x14040408015091a 0x20445a184ff0a2e 0x1a2402c81311bd2) (w 0x2062eb82d50972 0xbc435984671b51 0x2c612a82050812 0xc1c24686d501fd)) (q (w 0x4e411784ff0c1a 0x2c608680b081b7 0x2c409d81050101 0x175c25c868901b6) (w 0xbc2040c05905aa 0x14ea058c20306d6 0xb5412c8a210456 0x315a06dc059001e)))))) (q (q (q (q (q (w 0x278c59140e195c6 0x23844c68871165a 0x249a070cae301c2 0x170c06580e10dfe) (w 0x2102071c6f30b7e 0x205c54680e11a3a 0x1a5c07089268277 0x17142e480cb0276)) (q (w 0x82437980e3182e 0x375c32d859d0dc2 0x5941f68f370766 0x9b413c807d0bd6) (w 0x1a9419a827b06d2 0x80c05882f10612 0x37a4408851701b6 0x24312860f05aa))) (q (q (w 0x2c24082800d000e 0x1cbc15740e18bae 0x2e9c56c8e9a81c7 0x259447089271122) (w 0x4ee07188190d2e 0x75475484951dcd 0x138460b83ed0a0a 0x1a9466086ef0a26)) (q (w 0xc9c08284bd06e6 0x520b2c817151a 0x23920b4c69b2096 0x9ae46b897f164a) (w 0x96400382d502ca 0x203c4e9800f064e 0x2204715892a82cb 0x203c4d38165123a)))) (q (q (q (w 0x238403b84cc82cb 0x3aa424a81650d2e 0x305c1f6850503aa 0x3304377851309c2) (w 0x197c0b483730d4a 0x12f40078259167a 0x4ec02c83050c1a 0x44c09681050612)) (q (w 0x183c312808101c2 0x175c58483270012 0x1704795416585d6 0xfdc666848303b6) (w 0x9e43fa80c50182 0x594126836904da 0x1f406e8b09097a 0xc1430686f5000e))) (q (q (w 0x4ec00680590bae 0x384089812d0612 0x2430786250102 0x152c2dc813c81bb) (w 0x138428285bd0a8e 0xbc42f0820316ae 0x183c16a813b01ba 0x4b408984bd0102)) (q (w 0x3431280e100fa 0x41418480070012 0x1cbc7a882ae81bb 0x152c2dc8819012e) (w 0x141434b85bd0a8e 0x80c5ab829f09c2 0xcd417881ed0bc2 0x20430782d501ba))))) (q (q (q (q (w 0x1f40968113097a 0x24006862501c2 0x1e0828309000e 0x19a206ec6a11679) (w 0x2752070c6a5088e 0x8bc30680e10d3e 0x9ec3fa840907ca 0x93c10182f106d2)) (q (w 0x3c16a85d7049a 0x9aa070c00700b2 0x1cbc4e9814700ee 0x1f5434b8819101e) (w 0x96435281130886 0x3c312860f01b6 0x175c16a86890102 0x2062096c0090dfe))) (q (q (w 0x152c34b802901c6 0x44c27085050b7a 0x10fc24885e116ae 0x19a466682f1060e) (w 0x94c193832d059a 0x183c30680dd025a 0x164004800f0c4a 0x175c16a86890102)) (q (w 0xc9c26582f081bb 0x3742fe822f1442 0x1c02c800901c2 0x3762eb82d50d12) (w 0x3cdc634855309c1 0x6c51082590cbe 0x37434d869d0162 0x1a240408059001e)))) (q (q (q (w 0x211206ec5d705aa 0x288412c904b0cbe 0x1a6c34e80b1101a 0x16400782d50bae) (w 0xf8a071c08112ca 0x2e3c22188910faa 0x17f432e898f0d4a 0x1640078a2104b2)) (q (w 0x238415b808112ca 0xf8a096c0090c4a 0x81414f8943045e 0x4b419382f103da) (w 0x37449380e301c2 0x1a2400380810012 0x3aa206ec5d705aa 0x4ea070c1b10396))) (q (q (w 0x14140708ce90a9e 0x226c2aa845d09c6 0x44c1b986ef1b52 0x412c04240e1866a) (w 0xbac2f580e104a2 0x21625d8f37001e 0x259a070c5530d85 0x2472071c68b149a)) (q (w 0x203c4d380e31c56 0x3d6c44040e38d2e 0x20643a980e310f6 0x4414f80e10d2e) (w 0x177c01c83e90266 0x21417881ed040a 0x36c12c865d0cbe 0x183c16a85d71442))))))) (q (q (q (q (q (q (w 0x164004800f0c4a 0x19fc0038081098e 0x224a01cc0dd0976 0x216444801b0d16) (w 0x49c3ad84b71fad 0xadc46e88d710b2 0xf1c1c1825d078e 0x2064397878d120a)) (q (w 0x355c34b880f134e 0x7b4178833506ae 0xadc5cc40e18632 0x49c05f88d6824f) (w 0x38434b88190ea6 0x24312860f05aa 0x1bfa05fc0390102 0x21405f80e19a76))) (q (q (w 0xcd418b40bf8102 0x224408f81ed05e2 0x25944708927053e 0x2431282d5017e) (w 0x1ca401140bf8102 0x21c459187870e9a 0x17bc45282f106ae 0xadc4a082d505c6)) (q (w 0x49e004862511c2 0x49c4c6880d2095 0x1642eb8965124e 0x49e01c80070102) (w 0x355c345802311c5 0x1d4c39782e30bde 0x4b600d86971032 0x1bfc0968e4711ad)))) (q (q (q (w 0x10fc12883070412 0x11ac01d80630976 0x1d4c0408625040a 0xfa420486971032) (w 0x37400382d51316 0x183c1fb85d7001e 0x80c6fb412d8012 0xeac4c580be8277)) (q (w 0xb54117860d0cd2 0x94c21f8059001e 0x175c1fb813b0072 0xadc339413d8612) (w 0x18c0898c1482cb 0x49c796803b025a 0x81420480bf08d6 0xc2406e813d07d2))) (q (q (w 0x1c004800f0c1e 0xee2eb83f70276 0xeac4c582ed1949 0xb5412986690d42) (w 0x29344c740bf801e 0x38144b289271122 0x36c08981330612 0x8bc30680bf167a)) (q (w 0x3a4086810b0882 0x24007860f0076 0x10fc003808100b2 0x175c1fb813b0886) (w 0x2fe07089268077 0x37600888a701fd 0x25a447289490045 0x1a5c40c87530e5e))))) (q (q (q (q (w 0x203c4e986cd01c3 0x28b436641278d2e 0x49c470898f056e 0xc2405f80dd0cb6) (w 0xb5417185ef06ea 0x192401d86250c1e 0x1642eb822f0c1a 0x282a05fc0090102)) (q (w 0x224415b83870af2 0x3764b288e1131e 0x38409383870109 0x17bc32480dd05c6) (w 0x175c30686250c1e 0x262c004808100b2 0x21616a822f017e 0x34ec44080e31255))) (q (q (w 0x2043078085124e 0x2fc184898b0012 0x229c008408185aa 0x8bc30680810cb6) (w 0x175c16a803b00b2 0x19041ac80388103 0x10243ea830905e2 0x2041f5810d040a)) (q (w 0x1c16a85d70076 0x145c71886a4800f 0x32fc34485070662 0x36a01cc4c11686) (w 0xe201dc35706d2 0x16416a85d70262 0x1c5b34039800e 0x19cc35483c08103)))) (q (q (q (w 0x1834183864906ea 0x2fe34688d4810b 0x246a06ec1131c09 0x41c1f540e18d1a) (w 0x19fc68140e38202 0x53417880e70406 0x39e00782d50076 0x249c4ab8c710319)) (q (w 0xbc40f6829e824f 0xe4093803b01ce 0x18944c6800705aa 0xe600483090102) (w 0xc1c1f183ab0c05 0x81410183eb045e 0x3c30782d503da 0x39e18480090c4a))) (q (q (w 0xbc419a803b0db5 0x255c16a803901ce 0x240408625000e 0x2bcc52840398612) (w 0xbc419a83ba8077 0x1dc184892705aa 0x24040862511c2 0x230a093c0390226)) (q (w 0xe4089812703da 0xc2449382b70c1e 0x20431288e100ee 0x5742f540398012) (w 0x15433980c30c6e 0x38c32481d5009e 0x7b4438860d12e2 0x213c1048495094a)))))) (q (q (q (q (q (w 0x2cac0d48ebf1646 0x1e9c402878b0ff6 0x514395872d0e9e 0x1dc15b85d70226) (w 0x21202ac0e911c2 0x20143c58b2b0412 0xb54395872d0e9e 0x3a402a8149056e)) (q (w 0x249c4c680770072 0x183c2eb808111c2 0x1c02c80090c4a 0x1dc19040398612) (w 0x189447082d501d2 0x1560048309124e 0xbc434484c101cd 0x2c406d83590d3a))) (q (q (w 0x259416a85d700aa 0xe40038957043a 0x1d3c74f860c80ab 0x51c4c7872b0cb6) (w 0xfac44882510076 0x44c0988139026e 0x259403b81e500aa 0x2384493821d056e)) (q (w 0x183c16a85d712ae 0x1c02c80090c4a 0x96201dc0390612 0x58c2f58641141e) (w 0xbc407180370606 0xc14306865f14ca 0x4dc1f5820504a2 0xb542eb81e50272)))) (q (q (q (w 0xde01c8059001e 0xadc5cc836d1785 0x3a410e80f510ce 0x24b4011894c80ab) (w 0xb8c06e80550047 0x20643a9872f05aa 0x87446b40558d2e 0x34ec02a808191aa)) (q (w 0x183c2f7803700ab 0xc2400380090c4a 0x15201bc03b0072 0x183c2f780370262) (w 0xc2400380090c4a 0x8a01bc03b0072 0x1cbc171868d0bde 0x34ec34b88190ea6))) (q (q (w 0x118409d40238102 0x161406d801506d6 0x13fc283869d0b6a 0x7942608b430d12) (w 0xc2401d80370046 0x183c3128059000e 0x175c16a80390012 0x183407f830680ab)) (q (w 0x79412883eb045e 0xc2401d80370046 0x183c3128059000e 0x175c16a80390012) (w 0x80c756408180aa 0x1b340b2892a810b 0x1afc2dd86c281bb 0x18dc06e80be81cf))))) (q (q (q (q (w 0xc1c532837501ce 0xb5432485fd0cbe 0x274c27f867f001e 0x1a5c40a8805101e) (w 0x8c040858509fa 0x1c1848039006e 0x24312860f00b2 0xadc5c440dd8076)) (q (w 0x31207ac0770476 0x20ea093c0a5095a 0x58c09380f52056 0x38c017802b0666) (w 0xc0406d82cd01d2 0x39c102864105e2 0x8ac1178a6507d6 0x1d4c06e860d0412))) (q (q (w 0x19fc34b88190e5e 0x3c2c284ff09fa 0xec01b802303ca 0x189402c80070612) (w 0xb5401c80090c1e 0xbe04080550bae 0x156c10280e305e1 0x8bc5328f3b07d6)) (q (w 0x2d6c5bd860d0456 0x10fc01786f10a0e 0x8c0f2800f0102 0x1c184803b006e) (w 0x24307862500b2 0x1542eb82d50072 0x183436c8306805f 0x165c12883eb045e)))) (q (q (q (w 0xec01b802303ca 0x189402c80070612 0xb5401c80090c1e 0x20601780550bae) (w 0xeac12881110161 0x260c56a86e5142e 0x1a6404084fd0a0e 0x8c0f28055005e)) (q (w 0xc2401c803b006e 0x18940078059000e 0x175c16a80090c1e 0x2679b85e4800f) (w 0x8e30e862111c1 0xbe4ab887912c9 0xde4ab821d12c9 0x3c5201cc69512ad))) (q (q (w 0x2ea201dc53d0a8e 0xa5478b405583b2 0x52202ccc65059e 0x3eec37d408181e6) (w 0x3d1c17d40db873a 0x1b9426440dd85f2 0x14f42a3884481cf 0x4b6346887881eb)) (q (w 0x411a09ec6e71f15 0x1ba41d241658a92 0x4a602e812882d3 0x5620c6c5891a1d) (w 0x73c822415985be 0x6c634f8aaa8353 0x18c20edc39918a1 0x12e43b8422b897e))))))))) (q (q (q (q (q (q (q (q (w 0x9462ce8876845f 0x18f212ec4ad1741 0x424606426b8c56 0x9e630d886e84db) (w 0x34e213dc6131491 0x71c37e4295801e 0xabe20189f8853f 0x612166c61b0b4d)) (q (w 0x184c690418583a6 0xbae0e3904e859f 0x3412180c38f19b1 0x48410b430380e6) (w 0x2ae03b80aa842f 0x1dfa182c66d1ba1 0xf845384321888e 0xcb611987fa864f))) (q (q (w 0xeaa1acc61712f9 0x1ba46b94373801e 0xe9600583ea86f7 0x175c79181ff1f01) (w 0xf8e31188e287c3 0x39b21f3c56f19dd 0x93e12782530cce 0xfee00681311c4d)) (q (w 0x113e2a8836d0329 0x27741a9808d0321 0x161c6bb43a38746 0xe046398db28923) (w 0x87400d8950898b 0x13d655287568997 0x70c24982a10cc9 0x113a288c135082a)))) (q (q (q (w 0x2ebc1f580e3010e 0x132c4bd451383aa 0x365c6df451792be 0x311a29dc67f087e) (w 0x23d22a7c3871d46 0x1a34347895103d6 0x356228bc97b0a2e 0x3094542459f94de)) (q (w 0x238c00d88d48b4f 0x16fe1c088a88b77 0x51a2e0c2bb021d 0x1db417e45c3935e) (w 0x18545c042fd965a 0x8be1fe822e8b93 0x139e31285d709cd 0x139c4be45df8996))) (q (q (w 0x13b43e885bb0bbe 0x139e092868b09d6 0x1c9439787e509b1 0x1a7c0a8896e8bbf) (w 0x17f673582488bf7 0x17fe25b81171c09 0x27fc5308c5d16ed 0x203c40b878d13a6)) (q (w 0x180e1c086971032 0xbcc48182b71c01 0x2a2c27f462b8242 0x18ac00c87cd0832) (w 0x3b84104855d0c92 0x1dec5d78e131d0e 0x97c1c087f110e6 0x224c089897d130a))))) (q (q (q (q (w 0x1a3c30188fd023a 0x240c4c289671266 0x1ddc180886d05e6 0x8d440c878d021e) (w 0x1a5c40789a713a6 0xbcc48186028c57 0x2adc6e58b488c07 0x1d243ac879d0822)) (q (w 0x317410d87430e8e 0x205c546877b1c26 0x274c53089a7046a 0x484347825f101e) (w 0xc0417989031266 0xe043bb878d021e 0x180c43686971032 0x2132208c68b0bde))) (q (q (w 0x3c3c15d841505fe 0x1d0c3fc8759089a 0x824700821b0032 0x1dec3dd8e1318ba) (w 0x236c5d7868b0c56 0x257c44688f510d6 0x274c53089a7046a 0x474089825f101e)) (q (w 0x240c49981210d1e 0x1e34087830105e6 0x20641c087770fe2 0x1044301886d0d2e) (w 0x8d62ab8c548033 0xeea17fc4e51b29 0xcec6b743bb823e 0x18ae3c68c328823)))) (q (q (q (w 0x18c61a4852f0fc1 0x296231ec3810785 0x27ea201c4970806 0x2ac3ec46658abe) (w 0x19a65478c348157 0x1b8a336c623185d 0x6c2234c67f08d2 0x281453b41b18dd2)) (q (w 0x365447d46a584b2 0x1aee0ae827e8d53 0x5240a3811b1ea5 0x2efc21e87b1154a) (w 0x1b5e24b85ac8dab 0x2ef450a81810da9 0x23bc00086a88dab 0x169421640019726))) (q (q (w 0x23c405a89cc8d53 0x2e4c47788f311f6 0x39a05ac8fb05fe 0xa242fc42ff8a92) (w 0xbfc68942898506 0x26c068819e85ff 0x22742c382fe81a3 0x447f8b9311de)) (q (w 0x1032000c8fb016a 0x46ca40b58652 0x387405a400191f6 0x2d62b489a3023e) (w 0x2dca0cfc63b1b21 0x4847c642ff84fa 0x19e413081de881b 0x122c76841df8ce2)))))) (q (q (q (q (q (w 0x122e346894c84c3 0x393c2d6825f08e9 0x18446008a61071a 0x1e344e989ff188e) (w 0x3a9440c880f102e 0x3f8c5f0438d870e 0xd461a8800088eb 0x2308ca5d1c71)) (q (w 0x16040d346d9861e 0xd861b08000834f 0x4236dc1051889 0x7ea224c22b0892) (w 0x205c54689ff1dba 0x9449b46fd8d2e 0x131c0a38b5d186a 0x2a3440c872f128a))) (q (q (w 0x2a2403b8697102e 0xf8c34b88190e5e 0x3a344b982e311c6 0xdd417289668e0b) (w 0x1f32172c1eb0d2e 0x54e0a98ea911a6 0x44116865f0549 0x21443e6808f013e)) (q (w 0x238c2eb832d0812 0x205c54688190ea6 0xf8c34b8815100a 0x226c0c7815115fa) (w 0x288c12c810b032a 0x25f41968851011a 0x4940ca88c5205e 0x2a3440c875305ca)))) (q (q (q (w 0x1a5c40a8805102e 0x224c0c7814f07c6 0x3a340f58967162a 0x152c0eb810b11c6) (w 0x8b660988730e0a 0x23c51180bd02a5 0xf7454b8851207e 0x1cbc11689910dd2)) (q (w 0x63c46286971032 0x75c085854b032a 0xb940f58967024a 0xf8c60988730e0a) (w 0x364a05ec8e31d1a 0x3a341f18893023a 0x2914471415391c6 0x8b6746896707c6))) (q (q (w 0x2fc2172c69f0dbd 0x2064078872f1456 0x1dc37e903516de 0x129457d8d3e8dbf) (w 0x25cc03b86df1832 0x12e40cb8945130a 0x1c162c48b628dfb 0x4d43e686db045d)) (q (w 0x8b437e8705025e 0x3a341f188e302a6 0x15a43e540bd817a 0x2f605e898c82a7) (w 0x6161a981851e49 0x8b625688230191 0xd4a117c543162d 0x60e0e3818319ee))))) (q (q (q (q (w 0x3121a9ca831509 0x165c5e043e3810e 0x1bf600380008db7 0x1ee2382cca907d5) (w 0x2da23a0cc171a5e 0x40c1f547498b22 0x26cc6b8476d8212 0x1dfe18480008ee3)) (q (w 0xc243c0c68f0001 0x4e409883ea8613 0x1ede34688648f1f 0x253a3dcc68d12a1) (w 0x1a2c4b947cd8d1a 0x1f8672781768fab 0x2572265c4cb12bd 0x1740e147e39aca))) (q (q (w 0x1a9680c86a48feb 0xb92238c59508e1 0x2bf41f545818b02 0x32545dd4595a07e) (w 0x1fe670e80da8fef 0x1d723fdc1351951 0x1e3c3824807868e 0x20362cc84fe8e0b)) (q (w 0x335c58048118826 0x1dc27d81130f96 0x54e08f815289f7 0x2b3a169c2d31a35) (w 0xbc2410c865020e 0xc5a411c2d9020a 0xddc20843178692 0x14bc1a483528823)))) (q (q (q (w 0x1be637c8798906b 0x353a3ccc9d31b65 0x3e4415483d8cb6 0x15240058011002a) (w 0x11fc65b40f98a9a 0x64c0ca48438cb6 0x213625d8c068327 0x70242dc4a513cd)) (q (w 0x582436c0a3076a 0x5344368b9f155a 0x49466541618202 0x2e0058f7a90db) (w 0x134634384d11271 0x324061826f012d 0x30e4d78d84812f 0x5600a80110749))) (q (q (w 0x1ec4137c6511b69 0x4740a343a5992e 0x196c2cb8a5a90df 0x1c9c6688bc890ef) (w 0x21e617989030f0a 0x2a10dc1210435 0x148451c400b8022 0x48457440118abe)) (q (w 0x143c00a487d991e 0x15142ac80148a1f 0x15042a980148a8b 0x32b2446d011110b) (w 0x225e2b7839113da 0x15412e81650ba9 0x1ddc6b845d583b2 0x2664458489d9066))))))) (q (q (q (q (q (q (w 0x3a472548a59c16 0x22a66dd8cbc914f 0x3f4a45ac6390369 0x245cc83b1586) (w 0xec45048c586be 0x16ae2d58b368077 0xd7c16b839916c1 0x227644e8bcc86bf)) (q (w 0x296a1f3c64b07cd 0x231e2cb89a50912 0x132426d85911e6d 0x235c25c88c71efa) (w 0x238444c86e70036 0x1a2c47044db8176 0x232e34688e0918f 0x8c34b48d391aa))) (q (q (w 0x1a2c2dd48df91c2 0x239a474c8d711cf 0x23ae46b88e79196 0x146c5ce48ef91c2) (w 0x455289e90f62 0x50c698814701d6 0x2f2c43d811d0302 0x23bc7ed88c711c6)) (q (w 0x206440b872f13fe 0x239446e88d111be 0x238468b80be918f 0x237e47088590176) (w 0xe9c2cd812f0ded 0x42412a46f78392 0x239446388de91df 0x119c6108780918f)))) (q (q (q (w 0x1e0246fc6e711c2 0x164478a88df13d2 0x2ec470813d1dd2 0x16ea46fc8cd11c2) (w 0x237c47548f18d1a 0x16762ce904291bf 0x237a479c67f09bd 0x231e47288e1118e)) (q (w 0x2364470850111d1 0x136c46588d5118e 0x239447088cb11aa 0x308c5158cd089b7) (w 0x3b4c70248c781e2 0x7a463c8c716ba 0x233421288df8802 0x325c2978793118e))) (q (q (w 0x23744688fdb1692 0x21ec252861d098e 0x2a3440c872f1352 0x238469f881713fe) (w 0x12e42b0856b0aba 0x231e26d86c7160e 0xf0c1e28289191d 0x324670807c8513)) (q (w 0x3040298e2c80fb 0x23a6130808d15fe 0x1f9c2008be511b5 0x238426d8697101e) (w 0x21641b3859491eb 0x23e64ff8a8491ef 0x16b247dcbad11c1 0x21ec0e688f7118e))))) (q (q (q (q (w 0x235c20c89a9094a 0x22e44ff88e30b76 0x1a5c40b8a8d11ea 0x2354470840109b6) (w 0x231e47d851b1196 0xf240c281370305 0x106462a85950626 0x2c1c169418383a6)) (q (w 0x18c036818311ae 0x21ec216843307da 0x237446889a9094a 0x203c4d386c71132) (w 0x146c46588d51172 0x205c54684011b96 0x238447a84db0d2e 0x231c29788590a3e))) (q (q (w 0x2bf43da418391f6 0x15bc1c64185a07e 0x50c0d280d085a7 0x1b40338aa508ca) (w 0x372c2d2801e81a3 0x6962638817151a 0x5240a3802508c9 0x1e440d280d10862)) (q (w 0x1d543d883650e2e 0x1cbc3c68177087a 0x2a346e588190e72 0x3460b584c7102e) (w 0x604068850b1481 0x2cc4ff88dd11a2 0x1a5c40b8a8d1172 0x6962008183119e)))) (q (q (q (w 0x1f40518a6f0175 0x71c44c85ad092a 0x1e0203ec2a710f6 0x169421683ed18aa) (w 0x61419a8c5700fa 0x27fc0d2887b038e 0x2a34200851b1172 0x60c4678697102e)) (q (w 0x1e0203ec41911c2 0x9543da41859962 0x19c21e8703019a 0xfb42188ccf00da) (w 0x23744688185185a 0x372c28d89ff1132 0x1a5c40b8a8d0802 0x2164290841911c2))) (q (q (w 0x1f647080bf00fa 0x138c1f686a909d1 0x216434780010216 0x1a342dd88d50a5e) (w 0x146c03e88d70a0a 0x2a3440789a70b46 0x10044708697102e 0x2fe540825480fb)) (q (w 0x1f6470807d1399 0x22e405980d11399 0x1b5446a8181151a 0x2064397881713fe) (w 0x1a5c20088d111ba 0x1d62068c183119e 0x86442c87431fb6 0x17cc569828d01a2)))))) (q (q (q (q (q (w 0x29042b18cd50bee 0x100446e88d10302 0x1cbc3bb807d11b6 0x27fc40787e71032) (w 0x60c4678697102e 0x2794364828881a3 0xa7a0c2cfdb0f5a 0x13cc4fe8315049a)) (q (w 0x21642ab8bcf0216 0x16ec46b84b9030a 0x17cc608800111aa 0x2374468868f0d1a) (w 0x20643c684011132 0x205c4ff880f0fce 0x238c43d88cf0d2e 0x10a42d7850b0aba))) (q (q (w 0x2a3445c807d11b6 0x205c4ff80d10802 0x10ca03ec1830d2e 0x2a34200807d094a) (w 0x2a345538697102e 0x29042008697102e 0x1e64407407d8d16 0x2ee40980ba81a3)) (q (w 0x20c1c1eb0001 0x147c332410b8216 0x15541fb84e2830b 0x7140bc81c2834b) (w 0x111c2c882e082f3 0x8662cc8f1483d7 0xc52144c2d90001 0x19fc361428d8766)))) (q (q (q (w 0xa341dc86ef084a 0x2ffc33c428d8a06 0x402c1e242d98ca6 0x205440288190f1a) (w 0x261400d895285c3 0xee66b58014871b 0x2914478830f0f01 0x185c5af430f8d4e)) (q (w 0x3cc7de4429880e 0x2bfc0db83a289b7 0xa32164c9dd0592 0x14c14980d90c8a) (w 0x53c58d80c700f2 0x113c0c880e3036e 0x2f14164800106da 0x23c45581cf02d6))) (q (q (w 0x1c7f040d98b6a 0x105409a85110926 0x376c05285030a26 0x16d4731800101b2) (w 0x73c37286eb0b8a 0x174404e81350386 0x16243dd825d0a26 0x3660b58bc5039e)) (q (w 0x140a0dbc4af1dc5 0xbaa06cc00101b2 0x1a3c06c40e381c6 0x386448340d992ae) (w 0x34fc40c872f000e 0x38c0748b1b00c6 0x2544020836d089e 0x25340478957149e))))) (q (q (q (q (w 0x16244ad81b7002a 0x276c2ae858f0b06 0x73c0b58bc501b2 0x18342148950800f) (w 0x17402d80ff120e 0x27428c81c11b82 0x22ac000836d01c6 0x255c372869b13b6)) (q (w 0x1a0c3dd894d0b9e 0x17340db81511462 0x73c0b58bc501b2 0x1e4ab868f000e) (w 0x2020c3690001 0xbc400040d983f2 0x3fe083800081c7 0x2080c1010001))) (q (q (w 0xbb40004105820a 0x4360868000820f 0x20a8c2ef0001 0xb5400041f98616) (w 0xa3616b800084bb 0x2149c3570001 0x80c00041ff83fe 0x81610280008407)) (q (w 0xc42164c2e30625 0xb8c10342d585c6 0xb5e1b68000840f 0x2175c36b0001) (w 0xb8c40d42ed955a 0xbc6532800085df 0x2185cbcf0001 0x11e40004311975e)))) (q (q (q (w 0xd5e62a80008627 0x21b4c9e90001 0x309c000436b9852 0xe8e605800086db) (w 0x220accab0001 0x36640004479942e 0x13ce50e800089d3 0x2281cbd90001)) (q (w 0x39c400045119962 0x14661718e648a27 0x22c1cd610001 0x3c8c00045af9e96) (w 0x16ee5cf80008b6b 0x22e6d0270001 0xb8c11f45cf9c1a 0x17de1718ae4847f))) (q (q (w 0x3572322c7c10001 0xc84000466585c6 0x102620480008643 0x3d02354cc770001) (w 0xb8c3af46ef85c6 0x1d0e60b800085c7 0x228ac5150001 0x4ec00041e783ce)) (q (w 0xf861f080008277 0x2058c0b10001 0x113c0004085810a 0x8d611a8000889f) (w 0x23a0c7410001 0x208400047599046 0x2f605e80008ebf 0x20b0c1610001)))))))) (q (q (q (q (q (w 0xd7c00044d189a2 0x9d414480e28003 0xf344ee8deb018e 0x9d60d480a51c82) (w 0xd7e11d8b590865 0x521e6c0730101 0x24da2a1c5430aaa 0x26dc76a47819576)) (q (w 0x7bc17b838b05f6 0xab450941ef83e2 0xfc43c04791842a 0x337c50d80f700da) (w 0x26ac4e987f1115e 0x36d42b0856b0c26 0x35021f8c64b094a 0xf0c54286711d62))) (q (q (w 0xfc43c187d91002 0x38fc6da82b30ad6 0xe0432586130f22 0x87444443f1894a) (w 0x19247364781910e 0x1a8414686888f23 0xbb459d85ba8d13 0x2740a684408f33)) (q (w 0x16740e181bf108a 0x3c1d98f5f0bf6 0xa3414980e28883 0x1676280890e8527) (w 0x33c22fdcbf906a1 0x3aac40980d51aee 0x140455985870972 0x1ed619d880681ab)))) (q (q (q (w 0x1f0605b8d870789 0x1e1c4d387290ff1 0x393c61547f98f06 0x177c4e987e50e42) (w 0xaa436e87250e5e 0x201e0758eb88bbf 0x19cc30a86fd12f5 0x1b0c3ae8637051e)) (q (w 0xcd41a083391226 0x92424d8363078a 0x146c29082b7174e 0x1b742d485ad1c9e) (w 0x263c64f898d0d32 0x1cbc2ef88050fca 0x26043fc80db0e56 0x221a06dc8071282))) (q (q (w 0xe041bf895b13b2 0xc3c48d428f86ea 0x8fc36c428f851e 0x25444ab861f11aa) (w 0x2b540b28a0c8937 0x255c24d830e8bbf 0x185c34b430f929a 0x34dc0af8b028937)) (q (w 0x1d762728d650036 0x224c4b3818d1229 0x2c0a3fcc95912e6 0x57c48d8881031a) (w 0x1bac0be8b1e9037 0x1404719854903a2 0x241c484887f1202 0xc24485481b9036))))) (q (q (q (q (w 0x206e3fc881b123e 0x24a44ac868f0179 0x24a4186881b0eba 0x1a3440d875d122a) (w 0x2f61c28393071e 0x38cc6b38b4b1e6d 0x2f6a1c2c4b90a02 0x140459f857f18ce)) (q (w 0x14f45ed43938972 0x1a3c3a0475d8a8e 0x2cfc1c98d770eba 0xe4e49384b90a02) (w 0x36ba3aec2bb1c7d 0x1b741a5481b8c96 0x144a1a5c3c30552 0x188c36f482187fa))) (q (q (w 0x208e1558f448dbf 0x242245cc5490fc5 0x2a1adc35b10da 0x17a005c4bd0976) (w 0x1a2c4be405d80ba 0x21b63bf892680bf 0x231e10482111f35 0x29a2465cfb5131d)) (q (w 0x244a46ac1430412 0xaac19e48f18efe 0x32d437485d291eb 0x23de31f89c88ba7) (w 0xb9a05ac5730169 0x1cc451481710042 0x236e37e88da8043 0x44c0a180e90175)))) (q (q (q (w 0x187434b88190e5e 0x2ee5b185010972 0x2ec2c2857f0075 0x62201dc5010972) (w 0x23aa015c0a50056 0x10c381403b8076 0x2ee10180e28087 0x33120c4c5930431)) (q (w 0x9543c742198aaa 0x1b8c1ba82f9119a 0x5dc22c86710c92 0x3a427083ed05d2) (w 0x2a3440281131c0a 0x205428584ff0eee 0x1f42ae8819102e 0x29042528d3f139a))) (q (w 0x234446e86990c3a 0xec46c84b9098e 0x1a2c471855702d6 0x1092466c8e711ae) (w 0x21ec30e807d072e 0x12e446888dd05a6 0x239c46b88cd11ca 0x169c03b11b2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9224241334397867106356),(1,207993875794555023565875363844),(3,76472860080309007312625748),(4,8707908162163903733966),(5,117112150016204),(7,163),(8,436899197472710678),(10,14631420108),(11,549710363957796167558068674705),(12,2576165633193640807843323886100520),(13,139102516093015),(15,99143871166979902219583558),(16,126032730542820661523546117),(17,1376361),(20,515044718053547161499015979150),(21,547232369144430752099806093445),(23,14363033720),(24,66497856797758229383905413),(27,139102583947384),(28,14228062261),(29,1013427025422000168),(32,103915459944500),(33,15089756444153048276996),(34,10551960982613777399815),(42,77379554463065167384551569),(44,36890498918795727779632172291293675664),(46,896320791733747847),(47,138553901129830),(50,1072087508490764745174706987016),(52,10920940892388331929607),(55,168797668231353643618377823241895214628868),(62,7342560812601233383464),(63,11275468937),(64,153935184896008),(66,1139534963693428788),(69,71334740884036637108084869),(73,56825896815999337094086789),(75,515044717463179285298995593348),(85,106691540967676951059152905),(87,113260906021007),(88,1139508573870653492),(90,846835615589746799793427546143),(93,846774598091571252),(94,4686031507602916499503),(95,7933059331675972075653),(97,34088551628817),(104,1697926885889548343),(106,9408979012007084335266),(108,95119098552372),(109,982960662546272113642889879581),(110,93702598165046503502168070),(111,436899746758705172),(112,116561118437440),(113,846774597487591476),(114,138552693170260),(115,9408979012007554154658),(119,77078245444445487419154622),(122,1013431426489106552),(124,9335065932723857768513),(125,292766964349476886),(127,86321663090740),(128,86321663205428),(130,117107988783156),(131,12684795956),(133,117108525670452),(134,117107988668468),(135,1441221704109449264),(147,68009715098090362155139208),(148,126458401448087),(149,212945636025492529259076435972),(150,712789),(157,1017926228882333748),(158,1148557007093506231),(160,3837283093786159906824),(168,11074183220),(169,436896997979791391),(172,968376734893375635),(174,14228693133),(175,139103321989303),(176,5172564143276018035603335202086964),(178,1139534415615606868),(180,1148541613930717359),(187,2515281262251981731506388558430236),(188,67102393467518591308046478),(189,477898356109135971996419629198),(190,9445872500154771898583),(192,193520556695583),(193,1013428127953821748),(194,563003285842878534),(196,8228216242955806302248),(198,1013428127954034847),(201,4462669912998103529001676059066508),(207,1657393387718156329),(208,1044962122310475815),(210,972894631258988692),(211,77380661434348274533212244),(212,8301967182756440096913),(213,67405731857672160349945996),(214,62870636590030026458628232),(216,1148541614736023735),(218,2576128490155799620174094440783916),(219,8302016734450324480084),(237,9334921798841399500947),(239,61146719133637255188899671666298519568),(240,170982581846078),(241,1044959372592316565),(242,1139534965237276850),(243,70126036425325599721046068),(244,9408807852129016660127),(245,1148544363515281623),(247,6287861445940965755745994382032933),(249,262462935697557289666426953732),(250,1315079681179164676),(251,1315079681447600132),(252,12282306612),(253,980554901272097694701622673437),(255,11342749748),(257,11611185204),(258,11074052148),(259,774711505958502453),(263,13958232730964579545593444893926244356),(267,6912663559),(268,64382863906313925882445969),(269,88859811125189552046923799),(270,16979255381),(271,175926223011857),(277,1013430327178879111),(278,4564054720894298257203219592708231),(279,66196547783641049131622548),(280,1035923583082487942),(282,9335020892328060756020),(287,139103723774005),(292,123323420585954960468361245),(293,4686017987456105111593),(295,631424986385772040807891001506),(296,77076954032733892203765910),(298,990910129816895621),(300,102266259734690),(302,12282388532),(304,15436669071),(306,1148538315798208669),(308,126034501461787381667758092),(309,4575283464424686731308),(310,7859051652060552429701),(311,4685909895568496910398),(313,68312426258419626032734356),(314,1379412126816684920191877722829534954559757008896210903092),(315,1135034664614461636),(316,1477237308465381417),(317,196821105041495),(323,18858582120),(324,12013690932),(326,12550823988),(327,5132006766819084058445738792181815),(328,9445602263833211363488),(329,842263300809064500),(330,77380661294707545067479190),(332,14906410421716555104311),(335,549700692145365843257385468049),(340,1441221704109383721),(343,53332153065494),(354,869296994543542434),(356,12215189557),(358,1333122118241820708),(359,463918595743858696),(360,15034097808),(361,933471171673336228312370389032),(362,12886392885),(363,139100905775156),(364,14094969866802938118191),(365,9408884439714182652111),(368,113945944440100115360260144),(369,76472860093849492941586485),(370,1153061707239350462),(372,1477237858758156356),(373,139100905906228),(374,851275997957562420),(375,100067571884085),(376,1139514621251829812),(382,2287643989510520619030),(383,130302598029444),(384,1396185707164606511),(385,57179168227345),(386,99143871189497900087951409),(388,12953510009),(389,9335025395928627650612),(391,76472454251958073708675127),(392,968361341596360756),(393,5192923314532387319774023940972596),(395,562985690300915734),(400,421988520639291050457201501006548221460502),(401,7932987261437885997188),(402,963856087936049173),(403,693272719235784888018847113224),(404,18790662149),(405,59487456041162079727955041471888687207),(406,13578280981662708080657),(407,468430991934283783),(408,124258908332187),(414,14905446626656480772125),(418,8681133780854952417782217212092445),(421,435582533303392589543607963695422059651101),(422,1711436584051908637),(424,869298643609600052),(425,436899745752399932),(427,8117535783463230349364),(428,1135033558257049705),(429,117659959279639),(430,14906410421716555063325),(431,54504352009753514187822073206347735048),(432,139101174472756),(433,6490633543660572011995914073202717),(434,53171655395067583412431608611286155295),(436,1148557007965921332),(437,77380587498735596114968628),(438,77380587498732847335899188),(440,262463238002884740210099412996),(441,140200551833772),(445,77077323035185856701276317),(450,1139534415213011094),(452,144295676237479092629783422816950273032236),(454,558512881428783188),(457,8523409190181766955072),(458,1333122667058069521),(459,14966268001),(461,1148524020670759074),(462,153934379589637),(463,99143871166979901547937796),(465,1139542110049198132),(466,8032148671856153267978860698812478),(468,77380661294731186580938902),(469,1148522920622260386),(470,1148522919883980959),(475,864796144030818462),(476,9445872497405925638332),(477,3210026235789341614088),(479,153935184994309),(486,153935184896017),(495,8301994215351803682964),(496,8560329698274729558068),(497,62870636581019528467644549),(498,887298196832829572),(499,4685936918815528378399),(500,950348591616016516),(501,9798992004),(503,9371990951566763475142),(504,314468810313172542133776080949),(506,1459212463857246212),(509,69521425950599287018021011),(511,116561924366468),(513,3837359668178327298056),(516,1062973771168653364),(518,153935319040007),(519,571992890830938134),(520,562985691509088278),(522,959348643239198748),(525,126458200178887),(526,117661570228358),(527,126457663250566),(528,123624508162562818603925510),(530,8191322758108935544991),(532,66527366406199),(540,12839492374438441811996),(542,15053020595190753755202),(544,42373807869553725035636831503388803192),(546,932334193106534532),(548,8302007728900404772999),(549,58488181990142461536291120857374621727),(551,76472859846120726573711412),(555,13577299091389214728261),(557,127558517137613),(559,633902378470208083279465431197),(560,1153060606586691772),(562,1787965338030366724),(564,103372566488501108851007558),(568,77077101530108795473338518),(569,1657381843852976176),(570,1148557008100139170),(572,9445872513899069415476),(574,1724939137671037008),(581,117661972242518),(584,9408852906269715611783),(589,25233924199),(590,1585320401457242129),(602,123314344747336099095494722),(603,1823994134915096582),(609,14352044306644888551455),(610,572017630178148407),(612,9445881522747390787746),(613,1139537163924217958),(614,468418346275225608),(616,8744716073670656098356),(620,1860180168674123855),(621,11807303351597028188189),(627,103374595103359883664613416),(628,68010194789996373361197108),(633,9445872513898734166068),(634,32038969451239472898392073),(637,65289927304954773403992105),(641,1153060607123234868),(647,122610379243724),(648,7859209280796557885492),(649,8117526774614707970100),(650,59243416400315122732539956),(651,1139537164662710374),(652,864795044049289269),(666,2150173130585465956269840052797468),(667,66525151658025),(669,9261301474976778084557),(673,121510330744989),(674,139103053660317),(679,572008834085126175),(697,188022595969055),(699,122407650373614628820762655),(701,67707963033333395198836788),(702,105785658223679725256687646),(704,1153061707440677054),(705,623971955755936409499168309278),(714,544757999522158235036050137222),(718,8302025744948517314766),(719,76473782525628771802038429),(723,53332488298518),(725,4685936918816468205648),(727,1008912425845964852),(730,127006747729972),(731,77078356093389130666623135),(733,77075441242078467832651828),(735,4685936913316963606550),(736,1441221704109449233),(737,34088551628808),(740,13577375654783446548521),(742,77380661434348270708318260),(743,1139538264241578036),(745,631417430082827563817789292664),(746,5192923324204827137584353693016148),(751,9408979015306290102356),(762,4464607518978239553577),(763,42540427859498684541034905750920675381),(765,4219246335433220278669468278857780),(766,8276203673190378826876190141726749),(767,1002768005664421400346334748678),(768,8117535783460009033862),(769,314473343895708103675260362781),(776,633901772789732092961577214100),(788,1477288986652958799),(789,1950128466028929083),(791,14905541226988472623148),(792,4612122911576070422557),(793,231451358846998),(794,1139540463197888669),(798,1441221704109490231),(802,77380587498725151291490356),(803,138554371571884),(810,1720444883556900943),(812,13503584176538181550126),(817,139654017630414),(818,633901772974222062693268439093),(819,131407076245678),(820,16118593334722614691671552696508391430),(822,1477247203600285737),(827,1914090322020401200),(836,1148542163887808564),(849,1017933926738911415),(850,631419546256495279721288138914),(852,544758907139085351665345282100),(855,23624147041),(856,876598),(860,130870057188814055807459336),(861,71334445664062866655125668),(871,3006815),(874,106395802780203537243062303),(875,193520556818511),(876,12953395252),(877,1148540514956050552),(878,1441187617906696221),(879,314473343895676561434767335453),(887,702644564997996597),(890,131402243891334),(891,9408807857625299656851),(892,252565762797351157964002607108),(893,1787965337157812228),(894,15503646772),(895,138551350992960),(896,1823994134176776196),(897,1842008532686258180),(898,69823436044574058253271172),(899,572010485298946103),(900,3837386685926659776550),(901,180325276221481),(902,3547445),(903,1860056469454905382),(904,122113314174702019078897693),(905,3318029),(906,3318031),(907,3350799),(909,3481873),(910,3547409),(911,14228103288),(912,1585336894333083677),(913,37480722203628425615786028),(916,3449113),(918,3514649),(919,3547417),(920,3416349),(921,3514653),(922,3547421),(923,3383583),(924,3547423),(925,1261038134985220113),(926,3252517),(928,544758907139085347815174963252),(929,990910679572701236),(930,3252519),(932,1153061707776221399),(934,3449129),(935,3481897),(937,3547433),(938,14352044320389790793794),(939,1783483730447679532),(940,959370085729984564),(941,1819512527466643500),(942,4058752123908024418321),(943,7822090597270244720668),(944,1013431976379195590),(947,270245117116448776),(949,2150190453584585897409895756611588),(950,117108525670534),(951,468418346409426952),(952,69825498374175),(955,3547447),(957,307041168527758110209454997532),(958,292763115588919316),(959,12953509940),(960,1139528367697281054),(966,3547457),(967,118209782145156),(968,77078245372369198797570159),(969,3252549),(970,3318085),(972,42373604926609097886983108837594243124),(973,3252551),(974,3318087),(977,1535784652907249672),(978,3023177),(979,3481929),(980,4058747620308732420134),(982,14942340130748496445506),(983,1736829),(984,14610298737421724516418),(985,3318109),(986,15089999660526313381934),(987,116558702518300),(988,126458065264742),(989,1139531116677685405),(990,227055460081686),(991,3449175),(992,435606627913749041256376095984300446588936),(993,1139532216055480440),(994,4685936901222000156713),(997,436900846270488598),(998,123159530381408),(1000,188023401275414),(1002,138553498476640),(1003,9371914350785645805694),(1008,479138177808791629520348145696749822427164),(1009,1139533865389334624),(1011,3383655),(1012,3449191),(1013,8302025743299115630788),(1016,170428463505427),(1017,572008834085142588),(1018,67102725648525156399825031),(1019,6490685541978626338274668043575349),(1020,76166901860644766840438814),(1021,8523368657784919023751),(1023,311994441502579288907440308268),(1026,3481969),(1027,51682885214227),(1030,7933045821429597331606),(1032,8523364151436311257238),(1033,9335065929974743187604),(1037,111225861345971597763682345),(1038,59378191638545),(1040,990909030103818292),(1041,13577272069241694445609),(1045,9335034403677772824780),(1046,4401810305995681375456423547379846),(1050,563003284097843229),(1051,1441187619047710765),(1052,4422080338314117699579800034803847),(1054,9445881510652964102334),(1057,77380661335267432793235622),(1058,119860593524856),(1062,986407079945412756),(1067,16912416853),(1069,436896996973273119),(1072,446468079780826202061856875920495798173762),(1073,53174799168548895386719700154031685638),(1078,100613367529524),(1079,153935319130120),(1083,9445881522747994726607),(1084,125732196242429276030476310),(1086,46525129951317775109687619792006209554),(1089,1261060126694170644),(1090,139103053717710),(1094,77078356093382532657586338),(1095,1441187619047702573),(1099,572010484359159839),(1101,16913375373),(1102,572017632325591071),(1103,968389374981496855),(1104,8117549295912521187534),(1105,210021687222375),(1106,436899744141443089),(1107,1022438075987951637),(1108,9445881521098660233415),(1110,1585335794821365789),(1111,1720444884026351671),(1112,193520556802065),(1114,21104030004188964360348868416266231852),(1115,14228062295),(1116,9335047914476721348704),(1117,53174799168548895386719700154031726598),(1118,4685936918815998222391),(1119,140204712665261),(1121,3837138962656104988680),(1122,106115556941876),(1123,71939646448099337735315495),(1124,193522435891277),(1125,1144001174824476727),(1126,9408798836682015055912),(1129,14228455464),(1130,91812912087060),(1133,824251097631064104),(1135,99143871594832862204526668),(1139,92367097618472),(1140,69520577224711166858862737),(1142,66524816048169),(1143,990910129816969349),(1144,106110925586484),(1145,1130522268021588116),(1146,122105418765569890686672925),(1147,130305886191669),(1148,28790497372),(1153,1491011),(1154,544992733879058492),(1160,66498188942734347585355909),(1164,7637744768020833730696),(1175,572013781887352863),(1179,1477237858892283912),(1181,154488296628246),(1182,13577272056596035665965),(1183,436895897662758920),(1185,80273342496888),(1187,3837359667078345818120),(1189,436899744946921501),(1194,193528878342224),(1201,1860056472005386327),(1211,1860056470931382327),(1212,1657385142991847469),(1217,1148557008301646014),(1219,986407080079646870),(1225,1441187618913443871),(1226,188023401332823),(1227,626473226449950868908974514229),(1229,1720444882482815007),(1230,77380587498732848208527522),(1231,423386198426435592),(1232,108313439240333),(1235,3383639),(1236,69827109330975),(1237,3383607),(1238,279253416017051668),(1239,154485544902678),(1240,34088551628820),(1242,3416445),(1244,495449289687285801),(1245,68010158000121807321170079),(1246,153937466810388),(1247,210015244574782),(1248,3657725124163509827740766249787777183035572232),(1249,1153061709319749822),(1250,463918594066292758),(1252,16912416821),(1254,8120967260),(1255,1540300897656692758),(1256,1153061709319864540),(1257,3383679),(1259,1153060608063275196),(1262,869299742987010207),(1264,725145517147291678),(1266,2555846082063747991168796903096350),(1269,14832050273),(1271,572013784035213392),(1272,1463717712080592900),(1273,13577348634285194215472),(1274,1157494381789249600),(1275,3416405),(1278,626464157218677831915835392145),(1279,3514721),(1280,2892097),(1281,436900845264011305),(1283,1153061709319864508),(1284,1720444882952658999),(1285,4685968442362645954608),(1286,1148557008301686972),(1288,2629943),(1290,193520556744781),(1292,1153060608666992819),(1293,262470492037476332793191841836),(1295,463924093771833366),(1297,869296994543485073),(1298,175934678769712),(1299,9335025395928627650708),(1300,3416373),(1301,1787965339640979460),(1303,1657385142521823273),(1304,9335052421375286984858),(1305,1148557008301629628),(1306,77379554463061318557016224),(1307,572013781887467568),(1309,980554901272097694702830632989),(1310,972895731307413637),(1312,8120967262),(1313,1148555357825917087),(1315,1017933926738911410),(1317,129757943185445),(1319,69825901346903),(1320,1441221704109391903),(1321,3449161),(1322,2892105),(1323,3837359667078345834504),(1324,3837359668177857462280),(1326,1130524467044843668),(1327,1585336894333091927),(1329,262470492258846274375257702404),(1331,13614165527149926465544),(1333,262463238002875734110222065670),(1334,1139538264241840292),(1335,1139514621251829917),(1337,572010484359217183),(1338,5152281742740121736583994464714894),(1340,3514711),(1341,2810167),(1345,194068164886588),(1346,23623114844),(1347,12886278197),(1348,153935319212039),(1350,3514697),(1351,436875554885640197),(1352,3578983638010448625672),(1353,53332488298516),(1354,18791718920),(1355,153934379532305),(1357,238048428613670),(1359,1477234008789426184),(1362,218257487446025),(1363,1477237858892300356),(1364,13577299091390087168077),(1367,3023201),(1369,1148541614467752086),(1372,71333560125763489279221905),(1374,1139548159443697837),(1375,35738288832529),(1376,1013430326977396884),(1378,53331011903508),(1379,53332488126481),(1380,436899746758688776),(1381,1139538264241578148),(1382,1396185707164516383),(1384,113949449821436902342524969),(1385,18790801415),(1386,1148557008704381135),(1388,2629913),(1389,292766964349321236),(1390,292768063860949012),(1391,1396151622304055327),(1392,1153061709319880894),(1395,15237582609869884022815),(1396,14943123743886230568966),(1397,972894631594008597),(1399,113949191544443597551697961),(1400,1044959372659425413),(1402,572010484829003831),(1404,9408965508355497320607),(1405,113949449821436902342524936),(1406,66498779238544706425299091),(1408,468418346409443336),(1409,9335016377178527531072),(1410,71939609662750368669941926),(1413,959367336615452819),(1415,463924094242054166),(1416,67707446749699107198189704),(1417,1139529467276009619),(1418,69824827285535),(1420,8191075032088595030158),(1421,62870046294216368882516103),(1424,972895731307806868),(1425,1441220604597764125),(1427,19931496456),(1428,26391030841364),(1429,1333122667527872550),(1431,12101532525199028715525),(1432,1477237857079926792),(1433,9408771818932743168154),(1434,62870636662092569238446216),(1436,4685968447862754230310),(1437,66497856833787026402869393),(1438,631419243840446821342454792354),(1439,8523409190731657134287),(1440,1013430327178879174),(1442,1035947775090065607),(1443,9408965501208202059959),(1444,544992736026787920),(1445,1013430327178879126),(1447,1481743658012770352),(1448,8744252144078855471142),(1450,77379554463065167451660447),(1453,1130522268155822230),(1454,66527432966152),(1457,1013431976379195542),(1458,5131994375935777747448446611333268),(1459,16913170553),(1461,1044962122310688903),(1462,1477288986652835881),(1463,8120508436),(1464,12214509622),(1466,589327770314307554101868961831),(1467,58492522448082075042694697135748079645),(1468,207264854761527),(1470,4685936913316963295240),(1473,1148555358832672879),(1474,1139516821281816738),(1477,9445872513898734166177),(1480,138004548583588),(1482,227056064061495),(1484,1333132013376708644),(1485,7464798320405253933122178593194032),(1486,1585320401323122719),(1489,257520848090832961501909032968),(1490,4685936918814521786416),(1491,175926223011881),(1493,572014334193418278),(1496,869296994543140880),(1497,3088681),(1498,108313439338637),(1500,9445881522746383933602),(1501,14906410433264178700341),(1502,1585320401255964703),(1506,1139534415614607388),(1507,67103315944335515105501319),(1508,53174799168548895386719700154031718406),(1509,1148557007630377119),(1512,1004420928699408543),(1513,77380661434341676591579256),(1514,1004420928095117432),(1515,65289927305009753146703992),(1521,1927670940025290832),(1524,9445746396616225054880),(1525,5679337159514763458467752835358751),(1526,202317321011297),(1528,18790817814),(1529,9335115473969160388796),(1530,869283249304879120),(1531,170428463505439),(1533,9445602263833278414911),(1534,968361341193584760),(1535,210015244132399),(1537,1148557009039663292),(1538,13024392226168759689224),(1540,544992736429400119),(1543,153937332477957),(1544,13209454081026391023695),(1550,475422778704764485921533329460),(1551,9335025395928627650581),(1553,20605184100368234123130393486312914948),(1558,990910129817288852),(1560,194069977014277),(1562,207993875794555024665588318212),(1564,18790817812),(1565,1441220604597854239),(1567,1477237308465479748),(1569,990910129816895557),(1571,1441221704109490207),(1572,31433842382078812067364872),(1573,3837138962656104972296),(1575,990910129816248341),(1577,391847256132935688),(1579,544992733879042096),(1580,7932955736241568268447),(1583,1441187618108071967),(1584,626473225859519980254772060317),(1585,8560063959507563290756),(1587,68010121106633660036661453),(1589,3837359668177857445896),(1590,31434469665959508711882760),(1591,257511175245285881634546302984),(1594,999917329072046230),(1596,544758604907153010367893471240),(1597,292768064666255380),(1599,1139532215585316984),(1600,76473265944715673285705885),(1601,227053312335894),(1602,3210012722242485739549),(1603,1148557007093506210),(1604,119860592836685),(1605,1013428677710028948),(1606,1139534415213011092),(1607,14905446628856040898589),(1608,67103352950441142543171730),(1610,122408425186410819356295234),(1611,119688342092277903713206338),(1612,8228216247351033626654),(1613,3837138962656239206408),(1614,123159329734855),(1616,999917328870326343),(1619,436900846270316552),(1620,8523368657784918950023),(1622,1585336894332993567),(1623,56630687752233),(1625,77379554490089513927573649),(1626,1148541615004549240),(1628,1010196854899879905402200621122),(1629,9445872497402972487837),(1633,227057674805310),(1635,53198639737299335484866695),(1636,4685968444011913281567),(1639,12987985065750416711748),(1641,122106193731505510781788213),(1642,170428664832031),(1645,812187197062890234389511913540),(1646,421967083977700032731452289480930111832068),(1651,131407277514886),(1653,193520556818524),(1654,999917878962077875),(1657,1153060609606516909),(1658,9408979015304142626978),(1660,5679337152260212272467214726217734),(1661,436895895045439496),(1662,24025817167),(1663,99140108535664046445961257),(1664,4058752123909836505136),(1666,468411746118410248),(1667,66526292402217),(1668,1261055728110870545),(1669,436899745551015958),(1670,1585320400987488287),(1672,972895731307823254),(1674,1540287703718486038),(1675,1148557007496159389),(1676,1657421977034260584),(1678,180326886834193),(1679,227054990180374),(1681,9445872506202488479932),(1682,188031454339094),(1684,188022327394359),(1686,137454457340082),(1687,990910679573217413),(1689,1441187618577842207),(1690,53332488126472),(1691,1139528367697477686),(1694,1153061706366836926),(1695,3080313),(1697,77380587521267887567216724),(1698,4685909879623765975069),(1699,9664659465),(1700,9408911457463387553982),(1701,68009715161149554038136982),(1704,8120721449),(1705,9445872506201683009693),(1706,61146678563865985865969347980081709100),(1708,9335178530960543547549),(1709,463918593931976726),(1711,5152281742740121750094793346826382),(1713,1139548159443837116),(1715,972895731106570390),(1716,47833453608980),(1718,972894631594926228),(1719,292768064666525718),(1720,170432825581599),(1722,56628540153887),(1723,999917878962176135),(1724,8191327264457945768071),(1725,8523395679382683246727),(1730,18790662161),(1732,8191322758109539254407),(1734,1153060607593439420),(1741,1148557009174143198),(1743,1139534415481462938),(1746,1720501510016532542),(1747,1657385142991724561),(1748,138554371571901),(1750,2695489),(1751,13577299091389214629929),(1752,1697914241036107814),(1753,1720444884026400823),(1754,4685968444013859700798),(1755,170434436251703),(1758,1585320401323089951),(1759,69521425955105635693084806),(1762,1441187619047645213),(1765,1477237858623922246),(1766,1148557009039925468),(1767,1148557009039925461),(1770,262474118335261271873208705030),(1773,981901280825409620),(1775,1842030526073356337),(1776,572010483352567839),(1777,1148557009174143191),(1783,77380661434355418943291554),(1784,170430141284407),(1788,16040902799),(1790,4685864838129934131229),(1791,468427693735067656),(1793,14906410433264178700348),(1794,66527432982548),(1795,188023401275411),(1796,57179302428689),(1797,153934379515921),(1801,1396149423549374502),(1802,13208337187765825708079),(1803,13208364209916567019527),(1805,1148557008368713906),(1807,194069641347094),(1808,1148538315932745878),(1809,13503584176538181550119),(1810,193522435891229),(1812,9408965504507206557855),(1814,126457864577158),(1817,1139534415213011140),(1819,7464233776522854857858349510787138),(1820,9445872513898264404125),(1821,999917878961578119),(1822,8523409190731656716435),(1823,4058752123908024418352),(1825,2576128491667288936085707345477676),(1829,1022438075987951764),(1831,193520556818509),(1833,633893310308972276954982228088),(1834,1008926177124515936),(1836,999917878961954963),(1837,116558701961237),(1838,8744747577974843482260),(1840,9445800424966601416864),(1843,8560329705974398238855),(1845,119687567288493311217205314),(1847,292766964819157014),(1850,1000345016090395721732169203716),(1852,13577290084189959888913),(1854,1842020080779714564),(1855,117661570228361),(1858,1071984270166999175),(1859,1720444882952609847),(1860,262474118076966323544475885574),(1861,1396172513494884393),(1864,37782953658532082238308398),(1865,89464975227449398050234376),(1870,10920940892388331790341),(1871,1333157305902301225),(1877,1139534415213011077),(1879,59847953106111429574983815),(1880,15089914069593136472110),(1881,20771337592410081520240230993746149422),(1883,864788446912544809),(1887,1333122667527872548),(1888,14610298723676822274079),(1889,126457663250599),(1890,33551491928950896100589612),(1893,69825901371479),(1901,68010194889106355112902815),(1902,12987985065750416695304),(1904,1720444884026400827),(1907,1477237857751433257),(1908,1148557008100139191),(1909,1157564200911634496),(1916,47193029724323313617874886896212115460),(1918,9408979015306290380975),(1920,11806335077677747380245),(1925,14905446628856175190060),(1926,9298172442926566744188),(1934,14905446628856040955950),(1938,53199193144132843315757192),(1940,1040455772629491847),(1942,860288145685758111),(1943,1135013217291386932),(1947,119861063303365),(1951,9408965499558397722799),(1953,1148540514217484408),(1962,210015244238895),(1963,77380587557299986947023036),(1968,9371990951566763212966),(1969,85769960726549),(1970,4058752123909970722864),(1973,8265145769249046364316),(1974,1013429776952729720),(1975,202865734369302),(1977,1013432525396369528),(1978,77379997225459182223335584),(1980,572014333119815688),(1983,56630687752212),(1992,463924093772226582),(1994,202866875203601),(1996,9408965504507206820030),(1999,631415918482700567427897598072),(2000,391848905736118303),(2002,631424986385772032009985843350),(2003,153941627289608),(2004,194070715285591),(2005,9297983259302731743356),(2008,35738154598417),(2011,1481744757793030224),(2014,11807303351597028188180),(2015,175926223011885),(2016,1139534415615606904),(2017,633901773896568274677445279828),(2019,9445881522747994783951),(2021,67102725648525156399890567),(2028,4685909891720205729800),(2029,193520556679197),(2030,4058770142156972343376),(2033,1148557006153965730),(2034,9445881522748531531966),(2035,1153061709319626942),(2036,1914090321752105008),(2038,53332622516244),(2040,1153060609606656157),(2042,6862963503626974257287),(2043,6308945927),(2046,13577871048541890682921),(2047,68010120926460533521105029),(2052,1008876143573262423),(2054,14906410421716555120693),(2056,9408979015305954599074),(2057,1153061709319610556),(2058,7674566190327676338225),(2060,1148545463831945391),(2061,5192923322692747408753945948192913),(2064,170437120548886),(2065,227061969379350),(2066,1261055728110870548),(2068,13577299091387939422253),(2069,18790645777),(2070,1130507972356915350),(2074,25233924137),(2076,9445872500154369015981),(2080,846818997066093715233740349462),(2081,67103020796430335752716433),(2084,512564606734553706001419346056),(2085,1139534964834541732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c24d868f11b5 0x2f1a169c3bd062a 0x20ec1fb882d0312 0x18744d48d1d10f6) (w 0x8d41f683db07a2 0x12e444c830b0a06 0x239c46b803b11b2 0x1a2c47188cf06ce)) (q (w 0xb4c69f8817151a 0x62634788cd11ca 0x3a4611862909c1 0x44c03680670286) (w 0x1cbc5468c7515f6 0x146c29685210aba 0x290403e8819102e 0x18742528d3f139a))) (q (q (w 0x235c25c88d111ba 0x62442c868b11ce 0x36d201dc03b11b2 0xec470407d894a) (w 0x3fc0ca403b91a6 0x55c5184189810e 0x12643384157897e 0xdae102836a85a7)) (q (w 0x201440789d305b1 0x20dc48242d9902a 0x172c29d8b44897f 0x38a27bc67f09ee) (w 0x4c427f453b840a 0x2abc54241318982 0x274c32a46298ce2 0x634e80008cab)))) (q (q (q (w 0x1a207cc53f01f1 0x87424540698c46 0x1a3c4634837898e 0x82415282bf0076) (w 0x1c941ba89ab05f6 0xafe12c81431362 0x3d5c320869d001e 0xd6c1ea8d230d82)) (q (w 0x1614247848d090e 0x15245f481d105e6 0x1a7415f42fb8dd6 0x348c3608f570c82) (w 0xafe00785490dd6 0xf5c5c288d50549 0xbcc1ad82bf0796 0x13f215fc00f03a2))) (q (q (w 0x11fc15f8eab0dde 0xbec2e584850906 0x1bac2a48be903ae 0x6c43842bf81d2) (w 0x2e2a17dc0f3064a 0x2fa415f84dd0cfe 0x28ca15fc6eb0a92 0xe444c78169170a)) (q (w 0x26c434788c113c2 0x75c0e8835b05f6 0x140417983bd0b46 0x34f42e84169857e) (w 0x32144c783750b16 0x351c0a043259bfa 0x174424a8f6d0c26 0x101c19288911ee6))))) (q (q (q (q (w 0x21c4092823f12f6 0x1524223843f12ca 0x5a415f85010dd6 0xc962c68cb28283) (w 0xb3a0a0c68f0281 0x394c24a8f6d1a8e 0x8fc58a897b1122 0x1a3c4b2898f024a)) (q (w 0x111c21f81411a2e 0xafc28086eb0a92 0x1a3c68a89648283 0xdd417c877514f2) (w 0x18141ad901b0a2e 0x16342468487001e 0x12b42e885dd0aba 0x397433e81951342))) (q (q (w 0x18446a98e3906ce 0x5a40a080e905f6 0x152417982bf0a02 0x50634780390dd6) (w 0xf5451a84f10ba1 0x404436285e507de 0x1bac2a6845b0c7e 0x7920b4c5d7001e)) (q (w 0x19920f2cd9f05de 0x211215fc50102fa 0x25ec2eb81e502d2 0x1a3c30782f30c26) (w 0x8fc4bd41698282 0x1a3c0b489650c26 0x1bac31f8d2282d3 0x5147b68d4683cb)))) (q (q (q (w 0x347c2ae87250ba2 0xbec4bd8407149e 0x4941ea823f0a92 0xd9c221868f0dd6) (w 0x18fc6e741e583ca 0x1a3c4b281e5131e 0x19247b7867083cb 0x32d42e886e1092a)) (q (w 0x28c25985d085f7 0x37f452788910aba 0xbec331898f054a 0x82409283d50792) (w 0xb144bd84070e12 0x21c44bd8caf0076 0x1a3c4b2823f02d2 0xd5435e86371c72))) (q (q (w 0x5434d86c1170a 0x1bac2a4814103ca 0x50437582bf001e 0x3dd436241418072) (w 0x1a3c0a041698a9a 0x87441b89648283 0xafe36c803a83cb 0x5044a6830f195e)) (q (w 0xbee31182be858b 0xa1c36c8bf10075 0xa1e0a0895705f6 0x211a187c2fb0d2d) (w 0xe640b34355865a 0x6a413a8b19037a 0xd5400381b7014a 0x20543a98a8d100a)))))) (q (q (q (q (q (w 0x376c1878819102e 0x350c36c81690076 0x47444381d10b12 0x255c17d82870226) (w 0xd8437588ab058a 0xd8481c40078282 0x520b4c6eb0282 0x1642c681a98c7e)) (q (w 0x5a44ee83dd2036 0xd846918503001e 0x1bac2a484f30d36 0x1660a081d10db2) (w 0x170a0b4c1410db1 0x222403b835b0722 0xd8451982f312d2 0x232a0dbc0590282))) (q (q (w 0x5a401d81b70036 0x1640a083611466 0x11241f24059800e 0x3aac28084610e86) (w 0x19fc00780591c66 0x1bac003854909e6 0x13da003c14106c2 0x16633f8585167e)) (q (w 0x5041b086eb0771 0x5f40a084f300b2 0x2c144bd40598dd6 0xae464d82090422) (w 0x1dc089868d109e 0x11fc01d802309fa 0x5045aa86d90906 0x5402a8585000e)))) (q (q (q (w 0x1bac02c854d02fa 0x213c1c880c2836f 0x2ee4061c891131e 0x1c3468891023a) (w 0x5f400a8055001e 0x6dc37580590a9a 0x120c23f8b7480ab 0xae414885d11652)) (q (w 0x18fc00a86450b0a 0x1b144eb869b0c82 0xec1b086eb09e6 0x1660a088c102d2) (w 0x44c1028bfd0185 0x19fc35984ff0bd6 0x192424941b78cfa 0xae405b86750132))) (q (q (w 0x6dc35f86370952 0x2cc204cc84f00ee 0x2ee41f680990802 0x16c42dc8fc1099e) (w 0x1e9c40280590a36 0x1c9c39589f70e36 0x1541b086eb0292 0x213c01d80771182)) (q (w 0x1660a0800702d2 0x11ac13e836b0129 0x3d8c22785510c6a 0x1c375805901d2) (w 0x47406140598282 0x7442de89e106d2 0x1541de85a300b2 0x29c12c40558282))))) (q (q (q (q (w 0x21202cc43f0052 0x288c02c82030d76 0xd8435f867d0d3a 0x4744d7814480b3) (w 0x23041ba89dd1122 0x44401581628133 0x312a015c44701ae 0xccc01580e303da)) (q (w 0xf741538a23051a 0x16435986410132 0x12b42e885511ec6 0x131c1b086eb0b0a) (w 0xec03b88c1000e 0x5a4011805503b2 0x1a6c0d440238282 0x8c7e084f30d8a))) (q (q (w 0x1a340a083610dd6 0x7940034023800e 0xa0453a40078046 0xae4bb895a8047) (w 0xa3c1e083350bbe 0x20643c6880f0036 0x1c10e8b030d2e 0x2b540b28fc280ab)) (q (w 0x20aa02cc699034e 0x5740168d43024e 0x16d41f0878114da 0x256c11f8ae703fe) (w 0x189415d884700b2 0x874581801b0bae 0x132a02cc2a7000e 0x1b94015409996f2)))) (q (q (q (w 0x203c00d805500b2 0x1c10e8b030d2e 0xec30e86970132 0x4942df402b9a0e) (w 0x18fc65a84c880ab 0x23042a486e51b9e 0x37bc1d58fe480b3 0x4741c889b08133)) (q (w 0x1ec03c8942816f 0xa9c15b80c10076 0x2fe08480be8187 0x10a06bc1f90075) (w 0x7621a842d003a 0x255a021c68d120d 0x2c9c166412781ca 0x28ac0fd414180ee))) (q (q (w 0x5240a18fdb00da 0xea0b1c72d13fe 0x57c484416583fe 0x12947b24169800e) (w 0x69e32582b70c2a 0x5242f88fe90e55 0x185403b8ac51652 0x11f436641b7856e)) (q (w 0x7462548e78837b 0x300a0f2c48b12c9 0x7e61b0836908ce 0x38a0fdcc671089) (w 0x1f44c741ff81fe 0x2f605e8f54843b 0x25ea13ac45304d5 0x5213ec6130c3a))))))) (q (q (q (q (q (q (w 0x6c3db42878826 0x4040c7428f90ce 0x1bf44b54101829a 0xb1674f83068523) (w 0xbee484801b1a6d 0xc3e2c885970029 0xe32199cb910d85 0xb7c0ed4355825a)) (q (w 0xb7e20a875e83b7 0xc921adc5991af1 0x13041fd4325839e 0xe36240884286d7) (w 0x208a1ccc62d0ffd 0x1b942e643ab8c2a 0x79e00781e68773 0x1652127c257049d))) (q (q (w 0x15942014257838e 0x29e053822c8783 0x5820bec17d0ba9 0x3f401040138026) (w 0x3f646285fa8043 0xc120b0c1c70f31 0xb1c01d422d8c72 0x36606c803a858f)) (q (w 0xea165c2cb0075 0xc3401d43058c4a 0xb06160803a861b 0xea121c2430075) (w 0x1e401d407b80f6 0x916122803a80f3 0xea120c2410075 0x88c01d42218442)))) (q (q (q (w 0x89e113803a8447 0xea112c2250075 0x80401d41fd83fa 0xee123803a8403) (w 0x81a118c2330461 0x8cc03f42078466 0x91e119831480ff 0x2a1a18ac2330c4d)) (q (w 0x8cc16443cb8466 0xb2628f8b9c8467 0x17a21eac59b18e9 0x83c11d43d782ca) (w 0x83e17989031d3a 0x1f8a1efc4bd07bd 0x35221f0c4e50056 0x24a1f2c3b50cba))) (q (q (w 0x6bc1d681b30082 0x12947fe409381fe 0xfbe1de897117e6 0xadc7458a111a65) (w 0x42427043fb86fe 0x31fc4ab84b907f2 0x11c04d4403887e 0x105625c87ea808f)) (q (w 0x188431f89c902c9 0x183c2eb85e50bd2 0x10b613e861d07ee 0x111e33e86bd1391) (w 0x2cc2227c6eb1391 0x111a229c84f1a8e 0x110c21f8009089e 0x111a22dc46b0a8e))))) (q (q (q (q (w 0x17aa223c46b0a8e 0x11ac1fb84470482 0x11b2120c44f08b6 0x151c1fb84af11ee) (w 0x113e1868912888f 0x12a44bd82cf024a 0xafa167cd47109e 0xfdc2a3846d0482)) (q (w 0x9047b682ce8483 0xfdc20a89650886 0x41427042418a8e 0x1ec03c83eb097a) (w 0x76416584470196 0x117431f889b059e 0xfdc20a89650482 0x27411842418a8e))) (q (q (w 0x25ec65788f0859f 0x244c47b877e888f 0x25944bd8241195e 0x116e2a383f7082a) (w 0x17b43a981ed0729 0x213c22983150f56 0x904203842d072b 0xfdc20a896512f6)) (q (w 0x17b2230c45b0a8e 0x81c2234467862a 0x22c236809108ce 0x90422d8461095e) (w 0x151c1fb841512ca 0x244538c4a8117 0x110c21f8315056e 0x10b40f6807707ee)))) (q (q (q (w 0x119c2a3808b124e 0xc9c13c420787ee 0x2c8c3c38a530e52 0x381c4e0424180ee) (w 0x1dc20387bf0e9a 0x42452e432784f2 0x263c2c78af90882 0x25ec33985c90c92)) (q (w 0x294c193444183aa 0xd1c2bb875a864f 0x47c1dd8c3b133e 0x19cc220864f1122) (w 0x21c419387871006 0x18fc4c682b70482 0x131c22682070c6e 0x101c4a08981085a))) (q (q (w 0x244c03b808b124e 0x10544b2897b195e 0x742103c54707ee 0x25ec20383950c6e) (w 0x200c427892712ca 0x81c42782b5064e 0x25ec4a0842d098e 0x151c1fb841512ca)) (q (w 0x33e2103c08b124e 0x48c15982ad063e 0x50c0b883c70786 0x1ccc3c288711c0e) (w 0x28a404789a70e5a 0xb9c42787650ed2 0x101c4a089811c12 0x36b410f41718106)))))) (q (q (q (q (q (w 0x23c120c84f08a6 0xd0c0b880f310e2 0x5c620381ed02ca 0x49415ac0d71225) (w 0x1a4c07484071ad2 0x10b40b885eb1c96 0x81c493896512f6 0x22c2a383f7082a)) (q (w 0x1f044484171931a 0x44c08f878d0e3a 0x114c15d8b010f56 0x16cc7b6884f1a8e) (w 0x5ca1a1c4950b8e 0x52c0a487270e62 0x21c479680f1037e 0x213c0478091039e))) (q (q (w 0x46473e8aa516fa 0x157404188c10226 0x15d42b8843d0f62 0x224422689411302) (w 0x35a048ca4f0af2 0x24468f87831776 0x1eb43aa87c70a66 0x293c2ba85711226)) (q (w 0x1a9c6e6898f00aa 0x168c226846d02e2 0x81c4a08981098e 0x101c04589270686) (w 0xfdc20a896512f6 0x246221842d0a8e 0x52e489869301ad 0x5c64c6881f172a)))) (q (q (q (w 0x263449383770295 0x19c43d2801e8297 0x1d6c76284990f2a 0xacc156814b1436) (w 0x25044c08b230786 0x263449388710692 0x5ce32682d28297 0x2a940a480f1073d)) (q (w 0x381c0b987b10f26 0x269c5298729100a 0x52c3c187870f12 0x21c420389411302) (w 0xd240b886ad0a46 0x52e4c6892710e2 0x2a44cf80c51a8d 0xdfc1f4850b1122))) (q (q (w 0x145435681251ade 0x91412183351226 0xf5c34380e301ae 0x392c27083df04b2) (w 0x1a4c0b2810b0526 0x5c620a89651182 0x244c2ae8113053d 0x26543e884531122)) (q (w 0x269c52985731a52 0x23040b8881f104a 0x5c620a8965080e 0x2a940a48b2f073d) (w 0x381c0b987b10f26 0x1cbc4d38a53100a 0x20a440f8825104e 0x126400f4243880e))))) (q (q (q (q (w 0x2a9438187b10f2e 0x652122c06d00ce 0x1ab434983350216 0x10cc24c853505a7) (w 0x168c22981d5048a 0x5ac4a08981098e 0x14d40ea82d2848b 0x168c0e88173109e)) (q (w 0x5ac4a08981098e 0x294c703824483ab 0x7544008803134e 0x131c0a581710486) (w 0x259420389411302 0x190c4c68927082a 0x24431b863f1136 0x10b4221844d0686))) (q (q (w 0x249c4b2897b080e 0x151c1fb8415040e 0x23dc1eb408b8116 0x10fc048c3050012) (w 0xfdc04584430bae 0x5c611f89c88297 0x5c40eac6fd048d 0x10544b283bd0296)) (q (w 0x52e045854707ee 0x390a103c99b1121 0x1832121c98f115e 0x31c73f82a30536) (w 0x9161a883d30196 0x31c4c780a3040d 0x230412982c3167a 0x32c02680c6840f)))) (q (q (q (w 0xf6469285d0809b 0x38c08683eb009a 0x269c4608259051a 0x76409281470e4a) (w 0xa6c10342538eb2 0xb0c063804d083a 0x17ac44d824504a6 0x175c09d88c1087e)) (q (w 0x76439289d3000e 0x213c257814b124e 0x10b43a78805065a 0x4940a3872b0f4e) (w 0x259404586fd1226 0x1dc2a383f7082a 0x19243748242818f 0x10042ae860d0ba2))) (q (q (w 0xaac10484ed09d6 0x7b446182390562 0x213c0ec84af018e 0x2604216844d065a) (w 0x52c49385d71282 0x1d3c39289d3134e 0x51c39588050f4e 0x22c37e8913024a)) (q (w 0x151c1fb841512ca 0x5c44b240c780ee 0x151c1fb84150277 0x10fc04880c70116) (w 0x22c2eb844307ee 0x24629e80148117 0x3202063c33f111d 0x52e31f8a6d03fa)))))))) (q (q (q (q (q (q (q (w 0x32ea103c3931241 0x3f9c1ee8545052e 0x2bc211cc36715c2 0x90e18285d70402) (w 0xbe2122cd2f0ddd 0x7861c8811d03c2 0x94e27e82610385 0x5340a78ff507d5)) (q (w 0x1c8a0dfc1bf0386 0x186c2e486790942 0x1e466342a38c96 0xfac163808d0587) (w 0xa7e0e38b0b053e 0x3952169ce071549 0xcfe45981f9190e 0x107c63a850709f9))) (q (q (w 0xd46029803a8687 0x22142c881a913a1 0x22320d4cc8708ea 0x14fc00a439390ee) (w 0x57c48343958a9a 0x13221ddc91b000e 0x12446df4395872a 0xf3c37043d38b0e)) (q (w 0x13746b68090879f 0x160400a40918a22 0x28c16743d9907a 0x234163827e859f) (w 0x7f42f343dd83fa 0x7cc6e241fd8c82 0xecc7d241f39f7a 0x1c0480643df8b36)))) (q (q (q (w 0x372a20ac37107d3 0x1a3c06b441d8802 0xea2219c043085b 0x11062cd83b3026e) (w 0xd94223cddf0879 0x116e12f893c86cb 0x19c44bc845904d5 0xddc1be86e30c92)) (q (w 0x2792230c55d06ea 0x18dc20081731b96 0xcd408986c309fa 0x1394230890505f2) (w 0x2a3417989030d8e 0x129440a8805102e 0x2904285855d0a36 0x1a5c40c877719aa))) (q (q (w 0x139c4a644678d32 0x20643bb895908ce 0x119e34b880f134e 0x8b435587950531) (w 0x2794239847702e6 0x3354233852b16f2 0x25444e68a410a16 0x2a344028bed0d1a)) (q (w 0x205c40a878d0eee 0x187436386971032 0x141c21982f31206 0x52070c7cd01c2) (w 0xf0a116c25108e2 0x38a219c98306ea 0x28400a44678d0e 0x13602680c9011e))))) (q (q (q (q (w 0x13425784ad0029 0x1e342198b66809b 0x246c30e86971032 0x1c42050c0e10d1a) (w 0x385c3398ae9055a 0x2f1431b89070fe2 0x1afc06b83750c92 0x1a644c18de3141a)) (q (w 0x24b44a989590dca 0x1cbc3f388050d16 0x203c40a878d0eee 0x28419a86971032) (w 0x246c30e80e10d1e 0x241a050c68d12a2 0x2d9c4a6802b01ae 0x38434680a10d1e))) (q (q (w 0x7e464380148057 0x14ac3558d548143 0x2845b340e18a3e 0xac347850703d6) (w 0x2d9a050c68d1156 0x1a3405081eb8776 0x241a015c02b077a 0x253430b80d71812)) (q (w 0x1a3c015868d12a2 0x28632083dc8057 0x34346de84510169 0x203c4d388190e5e) (w 0x11e205ac81713fe 0x404c00a43dd8d32 0x3c3738c870e92 0x11ae34782be8867)))) (q (q (q (w 0x246413f845d0961 0xb1c065c08d0196 0x16442a2855a84ff 0x33d423a90112026) (w 0x11763738877001e 0x3a12236cb830ce1 0x2b541ca44718cba 0x3aba1cac5870dca)) (q (w 0x10641138079026a 0x1a3c37e802a88eb 0x15b4295844688f3 0x2d2462b83790a16) (w 0x129430e89051482 0x11fe1fa8cda88fb 0x11ec32c86cf0af9 0xab431b867108f7))) (q (q (w 0xf941788b9b17e6 0x27fc4028cd5110e 0x205428d855d0eee 0x27345208819102e) (w 0x1b1c252861d1a7e 0x139401585ef001e 0x253c1de8479120e 0x2d9c34786990d1a)) (q (w 0x120415f891a8903 0x139a240c68d0d1e 0x20644078777134e 0x35c483894d1a7e) (w 0x120634684810d1e 0xed405182c10549 0x2f22152c65d0446 0x392242c7571456)))))) (q (q (q (q (q (w 0x1204015800f072a 0x3e8444340e58d1a 0x3e42ef85b7066a 0x1204015800f15aa) (w 0x3944a68479120e 0x118c6d4402b8d1a 0x7ac0158b6681cb 0x1a2015c68d0902)) (q (w 0x1e4433840698426 0x7ae34c86370c82 0x70c81682cf015d 0xecc09b83df04a2) (w 0xc1c14e8230815f 0x3ffa02ec05d0dc6 0x8c2109c1d91446 0x18fc6e642518536))) (q (q (w 0x6045de8bea8537 0x1d2419f42cf942a 0xcfe363891f1dd6 0xc607f803101c5) (w 0xf7e1f585071aed 0x291a020c0410175 0x1b941ee40bb851a 0x80c3208ab887bb)) (q (w 0x12945cd447985ae 0x2014240c8ed066a 0x1a5c40b881513fe 0xac15b894f0c3e) (w 0x121e34689590d32 0x4e43c782df0a75 0x1a2c243448d84ba 0x396c0e982388933)))) (q (q (q (w 0x33fa0e9c6e7001e 0x246a11cc94f0a0e 0x1a3448384990612 0x260c15b8a248613) (w 0xef41e544998776 0x123416243cb8056 0x2e9c1e2833506ea 0xadc59183cb04ba)) (q (w 0x1e3424c89590ea6 0xc2430f86971032 0xb16346802b120e 0x1bd454b8213108d) (w 0x1a8408981390f1e 0xe8422083a90dc2 0x246c3748b470362 0x1a5c40c872f058a))) (q (q (w 0x1a34483861f001e 0x6c618485870056 0x36bc13384a304d5 0xdf437186490ce6) (w 0xf1464c837506ee 0x20543c688051a66 0x1a6462b86971032 0x6c430f86c712b2)) (q (w 0xac34682b7129e 0xdd40e942138d16 0x117421941d397ee 0x211c0e98361058b) (w 0x20643bb872f0e76 0x221c08e86971c0a 0xac0d8861f1796 0x2d9c34682131236))))) (q (q (q (q (w 0x8445a88a0683a7 0x1924150895105e2 0x378c4c18395056e 0x3c4ac86e50776) (w 0xac0d8868d0c3e 0x6c6345868f03a6 0x4f40fc850f06d1 0x1a3c243891b1dd2)) (q (w 0x156a09ec68d12b2 0xe9c1898f6b05ca 0xda428d8dbd110e 0x121c48d86e703f2) (w 0x4f44838d09108e 0x253c4a6800f12b2 0x27fc40c872f0d1e 0x187c0d88697102e))) (q (q (w 0x4f6345802b0d1a 0xdd45068fe701f1 0x1e345d383c5066a 0x1b9430f86971032) (w 0x4f44ac83bb056e 0x942015c02b0d1a 0x1a2c015405780ae 0x3e630c82908057)) (q (w 0x4f61b983ad10fd 0x95c0d8c1351b11 0x1a6425c8a4314de 0x192455441d38aae) (w 0xdd444186e31846 0x157428586990d4e 0x13fc20e87b083f3 0x31d2109c11308ca)))) (q (q (q (w 0x17640f3803b00b6 0x17742f180cd0802 0x308c61680031b96 0x84c0a180e91e02) (w 0xf1419a82a717e6 0x21fc0c081f9120a 0x1ac43538903098e 0x1cbc3c6850b0a36)) (q (w 0x205c4ff8a8d1032 0x19c0318815100a 0x29042ae8afb00da 0x240469f802b0972) (w 0x2792109c90b094a 0x1924338845919fa 0x142c252861d1206 0x4f41758abc84a3))) (q (q (w 0x84c0cb82510dc6 0x146c2ae87e7100a 0x2734520880f102a 0x242c358890d1a7e) (w 0x187400784e50d8e 0x384a09ec68f0d32 0x5dc3bd8dcb0be2 0x18dc0b9867116ee)) (q (w 0xf1419a82ad17e6 0x142c2308905097e 0x131c5208b490a36 0x1e3401586990d4e) (w 0x27fc54688190eee 0x1a5c40a8805102e 0x74c79b4173894a 0x372148c23504ca))))))) (q (q (q (q (q (q (w 0x25e43ab87451456 0xddc1be86e30c92 0x33743ad40dd86ea 0xf1425f8701055a) (w 0x1b406e87f1120a 0x12940b98afb00ce 0x1e3434c802b0972 0x205440288190eee)) (q (w 0x198400a40dd8d2e 0x5841328d5908c6 0x3c11a810b05ae 0x31d20b9c5570d32) (w 0xa862008427152a 0x4f4347890301b9 0x20544028bed0de6 0x27fc357861d0d2e))) (q (q (w 0xc2630e8697102e 0x5cc4bc848510d1 0xddc1be86e30c92 0x166c4b6869906ea) (w 0xa46148886886ef 0xf1438082ad0e22 0x1b442583770fe2 0x12e457d807300ce)) (q (w 0x1cbc3bb878d001e 0x25b440a88051032 0xbd45e443778b36 0x5cc70b85f910d2) (w 0xdd41be86e30c92 0x5ce2cd896d0d32 0xab409088630521 0x5cc3f883c505f2)))) (q (q (q (w 0xddc25482a11096 0x1f9c397800f0056 0x3354445859b101e 0x20643c6877712da) (w 0xc244b581738d2e 0x4f4347861d1206 0x3f6c00142918de6 0x50c0fc8c230fe2)) (q (w 0x1294353811d0302 0xaf20fcca850a16 0x2a945cd87631c2a 0xeb43f882f104b6) (w 0x9443718375076a 0x19c03681f91102 0x2a142ae8afb00e6 0x139426386c71482))) (q (q (w 0x1a64481800f0972 0x1bcc09e868f0056 0x247c25289211246 0x1f9c40c872f0eee) (w 0x201440b89ff101e 0x18741488697102a 0x333c1f6835684a3 0x1e403d83ea8523)) (q (w 0x30ec22d80e08543 0xfb466789e508fa 0x14bc42e868f06ae 0x243409e89151192) (w 0x1e3448184e50d8e 0x205c4ff8a8d1032 0x146c40a880517da 0xac52089cd0a16))))) (q (q (q (q (w 0x4f630e8697094a 0x14bc4f2829110a9 0x2a3427288931192 0xa46285851b13fe) (w 0x27943ca8405003d 0x19c44bc84591e16 0x1b1c1ba86e10c92 0x14e215ec55d0a16)) (q (w 0x1c442be833b086e 0xab43e487d30eae 0xf1425f8aa50e02 0x131c36387f1120a) (w 0x19c520850b0056 0x1ddc3c68cd500da 0x17a17ac6971032 0x1a3c06e82f5057a))) (q (q (w 0x157457d813d19aa 0x131c4e684a51482 0x240c01584b909ca 0x2a3440c877704a2) (w 0x20544028bed102e 0x1f5202fc61d0d2e 0x25ac481868f02e6 0x17e02f861d1216)) (q (w 0xeb417680d904fd 0x1bfa09ec00f076a 0x2a142ae851b0992 0x247c128800f1482) (w 0x17c34b881713fe 0x32846e5405f8c3a 0x5ac08481770f1e 0xbcc35884b9098e)))) (q (q (q (w 0x17e216805e82e7 0x1e3c31b8d1907c5 0x4c427f859f0542 0x3c25c84890cc2) (w 0x312128c6490d32 0x199c150808f052e 0x37e4128836b002a 0x9fe61d836484a3)) (q (w 0xb0a15ec1150829 0x2fc00a83eb011e 0x3b0c02d84fe817f 0xbd60e380be80b7) (w 0x2f22184c12f07d5 0x26144398db1042a 0x240c494891512fa 0x1a2c40c872f0f1a))) (q (q (w 0x60c089843100ce 0x2a342808b2107da 0x187406b8697102e 0x12246cd868f0a22) (w 0xf4c24887610802 0x12e402f8ab30a02 0xfaa02fc00f0056 0x1fd420f433b91de)) (q (w 0x804136436584c2 0x17e235805e8403 0x10042888c43154d 0x18fc004426d801e) (w 0xbbc5188009802a 0x175c34c88851a5a 0x3c373839285df 0xfb40818c2c86ef)))))) (q (q (q (q (q (w 0x100420c8aa707d6 0x40e25c878f09fe 0xc1c20c82dd07d5 0xe4e112878f09fe) (w 0x2a145f680dd0425 0x205c4ff89030d1e 0x37634b8815100a 0x1ddc4858cd51115)) (q (w 0x1a5c40c80dd0427 0x19c4156847a81bb 0x2a1452084a50cf6 0x1d6406c8258872b) (w 0x366007810502b2 0x3640acc24307d5 0x3741f28d7b05e2 0xac347805f0972))) (q (q (w 0x19c0fc43a1801e 0x47419481471482 0x1cbc3bb802b098e 0x201440b89ff1032) (w 0x21020fcc697102a 0x361415384b1035a 0x144c1fc8033005a 0x18dc1f581130cf6)) (q (w 0x9b45f980d909fe 0x22041f28d7b05e2 0x248c48f84a503f2 0x12e444283a11202) (w 0x1cbc481868f00be 0x201440b8a8d1032 0x3c0158697102a 0x2454464827e8067)))) (q (q (q (w 0x142c1488cd50302 0xac3638a851482 0x20643bb878d1206 0x2fb434b881713fe) (w 0x205440288190426 0x144c1f540d98d2e 0x13fc174812f07da 0x142c22c826d13ca)) (q (w 0x2a1452083950a36 0x1a3c2f786c709ca 0x65c40b89ff151a 0x20145f684b91af6) (w 0xac02f8697102a 0x84e45d8bc8835b 0x36448181ad0fa9 0xce01986ff0d1e))) (q (q (w 0x1ec04482c70181 0x4bc24983eb05a2 0x6c40d781b9075a 0x3c20984ff0cb6) (w 0x1a3c06e80d880f7 0xcc32d8d4900f6 0x22601584b900be 0x247c34581f91251)) (q (w 0x22444089011246 0xcc32d8d4900f6 0x240c347805f0972 0x242019c46b0056) (w 0x14042488761167e 0x399a03dc00f0972 0x34b414483eb044e 0xb6c2f48f370d3e))))) (q (q (q (q (w 0x183c12181650bae 0x1a3c06b807b0066 0xce01584b900be 0x107c0e2800d02cd) (w 0x2ba202fc2610252 0x1294568407b8bfe 0x71c47484248113 0x22481a4091802e)) (q (w 0xcc311802b0972 0xef41bb833e8113 0x1a3c019802b048e 0x30604487d50112) (w 0x1dac5698dd50255 0x3a74067831b04c6 0x51c5958b99078a 0x247c15b8b6f174e))) (q (q (w 0xbcc49a896d1dd2 0x20643a9872f0f1a 0x1f5403b80f90d2e 0x1394019868f0182) (w 0xfb429b40898112 0xcc34785111642 0x100428084b90922 0x3c01580890ec2)) (q (w 0x22600780d48067 0x161c2ae8a411215 0x3cdc61640c18066 0x50c06cc0e901ab) (w 0x154c08e837f135e 0xcc2cb8591002a 0x290444540dd8056 0x166c2c3855d01ba)))) (q (q (q (w 0x29042bd40dd8066 0x1b1c2a980c101ba 0x164400a85870aba 0x30601580330b2e) (w 0x15740608a4112e5 0x35c34780330b0e 0x352060c68b0d1e 0x2dbc2d480e90a36)) (q (w 0x16442cb855d0056 0x1a5c40b89ff0066 0x3a2206ec0c10c46 0xc6c131828b0ed6) (w 0x2cac5cc83c51d3a 0x2dbc31182b7174e 0x242c3bf891f01f3 0x51c067811d0236))) (q (q (w 0x222c49a896d16de 0x1cbc3c680770b36 0x188c34b88190ea6 0xcc2c380dd0182) (w 0x36cc35840338d1e 0x1e7466d40c18c5a 0x4a6252881a81bb 0x1e2c39489ff0da9)) (q (w 0x194403e41ad8f0e 0x15ac13741af8ad6 0x1e343868fbc8373 0x20cc1418a9a83f3) (w 0x15ac32b86d11416 0x1fbc608426d8702 0x52c422426f8fca 0x1a642cd87bb1c52))))))))) (q (q (q (q (q (q (q (q (w 0x9fe00785d705b6 0x52c12c86a30029 0x175c16d81fd2032 0x55c00a4283801e) (w 0x96437886db05b6 0x175c0fe8cbb0296 0x3ac4541414b801e 0x125c13687cf0b5a)) (q (w 0xe040bb85390ad6 0x351c2538c7882af 0x19543ec426d909e 0xa2e24b856b0b5a) (w 0x4741bf84212019 0xbd2148c7b30f9e 0x1d7471f884f054e 0xdd40bc80d485a3))) (q (q (w 0xd0c130800d05a2 0x542018bfd18ea 0xa44448859b04ca 0x168c4bd864d042e) (w 0x11bc4ab89411302 0x604500900c801b 0x18fc2cf417986fe 0x166c13283e5002a)) (q (w 0xef400681791122 0x255c34c89810b46 0x3600787b308de 0xe0c2618eb11f7d) (w 0x6043f2878d201a 0x114c3d28da682f3 0x1924200829f109e 0x244c57c8137084a)))) (q (q (q (w 0x166c34c84b9001a 0x224413280150806 0x1f1c3e787b302f2 0x3c23789571302) (w 0x183c13f827c801b 0x1ecc0bc8891001a 0x5dc29c87c70f9e 0x26040b586a70a36)) (q (w 0xfa2006c6951282 0x26c44d580ed0f06 0x5e61bf811d17ee 0x9fe2eb82db05dd) (w 0x1334033806d02f1 0x5e64a08981023a 0x74c4278f9503a1 0x5e44488265002a))) (q (q (w 0x9f20bcc00f0db6 0xbcc0bc860f04fe 0x31d20bcc6db0972 0x100461682550646) (w 0x10dc28d8dcb02e6 0x7ac4cb4173801e 0x2a343c688090786 0x250435381730f56)) (q (w 0x3c22686db0d32 0xdd4404846c83a3 0x1a9c0b981d1151a 0x1b6c22c86991282) (w 0x11640bc8913089a 0x1294006844d08aa 0x5ce34a8957131e 0x5cc307828304f9))))) (q (q (q (q (w 0x115422c81791226 0x129428d800d089a 0x3634a8957131e 0x2c420b9c3bd05a9) (w 0x61c160809f00f2 0x3545f9859f0eda 0x168c1de843f0c7e 0x27e00789570d32)) (q (w 0x26a0bcc48304a1 0x1140d18715055a 0x1b8c1ba900d078a 0x540e9889102f2) (w 0x26040b9809f0db6 0x1f9439c878d0d32 0x12942d687df100a 0x3c4ab826d0166))) (q (q (w 0xe6431b8fdc808b 0x31c19b8997055a 0x263c34c83c3078a 0x26e2d687e50f1a) (w 0xa946bd876d13f9 0x27e00784b90b36 0xb7430684f10e09 0x1e3c36983070d0a)) (q (w 0x3522059c2250726 0x100c36d80150cb6 0xdfc489845f0166 0x26c1ba809f1122) (w 0xef413680450bde 0x263c25284b90b46 0x22022c00f12ae 0x183c13e85d705b6)))) (q (q (q (w 0x1424285850d008a 0x146c4c7800d0876 0x2242004c69512ae 0x15bc153884f0122) (w 0x1f471f875d0aba 0x36007897b0c96 0x1ecc022c78d1775 0x1f60bb853904de)) (q (w 0x200c2008a531b95 0x11645ea8671084a 0xe1c448807d089a 0xfc43258913001a) (w 0x25044c0816b12f6 0x3625289570972 0x104c27f824317f9 0x22445ea87bb002a))) (q (q (w 0xe040ab8a73089a 0x25044c0816b0d4e 0x1a544ab80090972 0x37478e407d894a) (w 0x1f743298de114a6 0x2f54727821d1122 0x1b1c4c084e50aba 0x336a048c44d094a)) (q (w 0x334c3ee879d14a6 0x12942b78de1195a 0x27e14384248137 0x24404d88910f76) (w 0x6bc0bb844d08aa 0x25044c0816b09ca 0x255c00685ef0972 0x11d413640918d4e)))))) (q (q (q (q (q (w 0x100c0bb83eb0ad6 0x5ac353851b089a 0x26e4ab89411302 0x2c2c04d8bd5013d) (w 0x2441c388910f76 0x1a9c006807d1226 0x2434a89570972 0x18424785a0801b)) (q (w 0x106423a80790206 0x30b43b681090272 0x244c66d822507da 0x294c5dd8a090f3a) (w 0x1f744bd878d13a6 0x9b44f787e50fb2 0x10ec28485610b5a 0x146c27284a5001a))) (q (q (w 0x1a544ab89810b46 0x28c2004c0090d8e 0x137406a815509e2 0x104c20c876d07d6) (w 0x175c0a582230c12 0x24307827d0486 0xef428d89570972 0x1e2a004c6950b46)) (q (w 0x50a006c63d02c6 0x1cbc0fc8dc506e2 0x22443f2806d0f1a 0x15742cd85ad194e) (w 0x1e607989411302 0xd0403ec11d1cdd 0x1c340f982e68123 0x329c3f2806d0f1a)))) (q (q (q (w 0x26e07983410b5a 0x31ec56d8379088d 0xf0c0108784813f 0x27c0cd84650332) (w 0x260404d856d0f62 0x3cc25283411282 0xbfc64e80c48043 0xa840028bf30886)) (q (w 0xd0c28c82c100be 0x984333824f06d6 0x2be424483b3026e 0x90c059405f8d32) (w 0x5cc21283b300be 0x1e426480211122 0xef40798fb1109e 0x12e443883410b46))) (q (q (w 0x86007898f094a 0x1374377807909f1 0x263c25280211a5e 0x3be2010c4b910e2) (w 0x50c574871301a6 0x1cbc39a81f91776 0x1f94033806d0f1a 0x3cc7d885ad194e)) (q (w 0x7a02fc4a50682 0x1e4c3c3840114a6 0x157464b87f7084a 0x34252891300be) (w 0xd044a0898101e6 0x351444889570972 0x864ab88710042 0x1e416d86a505dd))))) (q (q (q (q (w 0x3c2eb84a50972 0x3cb411285f680bf 0x34448891317fa 0x17c4c786f11a8a) (w 0x9f412185d703fa 0x26042d183bd01e6 0x183c43883411282 0x14844ab8021001e)) (q (w 0x146c43885290a5a 0xd0426240098012 0x2600489c88043 0x180202fc3050bcd) (w 0x3a4076812b007a 0x1ca41df8bf10292 0x1e603b894109ca 0x3fb42d680650fc9))) (q (q (w 0x188415b84a500ee 0x27e004855d0137 0x115422c8b4f1dcd 0x15b431082b702ee) (w 0x2404d85a50ac6 0x131c34989411302 0x3b9c35c87aa8167 0xadc2528c2d07da)) (q (w 0x35ec31080770eda 0x25ec04f80b31122 0x21c425c80090a36 0x30b43d58b6c813f) (w 0xadc0db80e900ca 0x1dc28d809b0b4a 0x19604f80090c36 0x2403280f30ef9)))) (q (q (q (w 0x20141f740098072 0x280c2d683350fbe 0x19625286210b46 0x28204dc3811985) (w 0xd4065409f86de 0xb0c0a682a107d6 0x9340e389fd0322 0x3c04682c706de)) (q (w 0x2862cd80ae806b 0x15741c08cd31add 0x32a46bb89130226 0x10e41f587050f66) (w 0x26043538eab1626 0x255c28084b902d6 0xe12057c00912e2 0x4032059ceab0f1e))) (q (q (w 0x244c04d83810f06 0x1ecc057897b0166 0x1a9c0448439131e 0x25c44ab816b1302) (w 0x30e2044c9c90012 0x22204dc3c515b2 0x153c44840898d2a 0x15742c38589131e)) (q (w 0xe2057c8710682 0xb8c01c40c78a02 0x224404889131cb2 0x32e00780e68123) (w 0x8206ec24509b9 0x38f4489897b0c96 0xe443882e3031a 0x22405788710122))))))) (q (q (q (q (q (q (w 0x31c4e4800912e2 0x2aca010c00912e2 0x255c25c850101ba 0x263c065898d0a62) (w 0x25c428d80af0042 0x2604488710012 0x3c92010c56f1fd9 0x192c0de40898582)) (q (w 0x2be4ff82ce8123 0x1f740bb87a71db9 0x1e42b0856b0e56 0x260428d8fed0292) (w 0x188403b84c71282 0x844488b0b0042 0x1e6179816b0d4e 0x354063c1b107d5))) (q (q (w 0x22443dd8b0b17a2 0x24dc3d387df195a 0x3a4616825507da 0x1dc25c851b00f2) (w 0x25c411984a50c42 0x1e4c3d388de80f3 0x157464b872b084a 0x847f681491122)) (q (w 0x260403b8621094a 0x8625c84c71282 0x312c3b38c9511e9 0x32e07980771fda) (w 0x8643880f30041 0x1e6c10887a708fd 0x7c40f7872b0f26 0x5243ba856b192e)))) (q (q (q (w 0x12940b18fed0196 0x25044c080770c42 0x8448980f3098e 0x139403c88710a5a) (w 0x225c448402192e2 0x6c4644817680f3 0x26042ae85610ad6 0x32e25c84c71282)) (q (w 0x27bc6a3847512f5 0x2fa06ec4a5194e 0xa84073c9dd2092 0x1eec0e4809f0596) (w 0x2f446bd4103801e 0x9b4074827d185a 0x12e428d80cb194e 0x4d40818d47094a))) (q (q (w 0x7243dd8afd0676 0xd9c0b586a70a36 0x249c186891300f2 0x1e64b88009094a) (w 0xb2c150803501cd 0x7241b38afd0f76 0x244461640cb801e 0xfd2073c76d07d6)) (q (w 0x86c17c4103804e 0x1d1c32586c905ee 0x4262b58c951c6e 0x15ac08486531c6d) (w 0xe3c32881de8213 0x50c51583a50f62 0x1f9403680730e5e 0x4242d68ca71d0e))))) (q (q (q (q (w 0x40c2174073894a 0x1cac19e87a705ce 0x2a9412c81490502 0xfac20080cd03b6) (w 0x325c6bd84ff0f26 0x12e4263855d192a 0x962084c00f01e6 0x2c441f580a303b6)) (q (w 0x73416584752092 0x42465380631a8e 0x175c5fe81fd13ba 0x1cc307827d0486) (w 0x1dd440488310ed2 0x25044c0892702c6 0x25c425280f30d4e 0x14b41868913001e))) (q (q (w 0x25c403c88710a42 0x113a039c009124e 0x249c0398891016e 0x1e443880f30012) (w 0x27d40d440218042 0x249c0108073931e 0xe400786a70012 0x35ec0ac40219392)) (q (w 0x3f2c63a40798972 0x1bdc0e48bfd07d6 0x244a084c59b074e 0x167209cc00702be) (w 0xd7a0a5c57f0b0a 0x27220aac74f0f4e 0x8400489270272 0x8633f87fa8013)))) (q (q (q (w 0x1f943978d470101 0x22440e6884f1162 0x21c40798009016e 0x3c808898e8103) (w 0x9640518b1082af 0xfac4ee81db2092 0xc142eb824303fa 0x44c23a800f0596)) (q (w 0x5240a1884f00c6 0x22443f2872f079a 0x244ab80b7150a 0x21c40ab808101e6) (w 0x113c4e4869512e2 0x22bc1e681de8103 0x20c43f68e150e5e 0x58c68087e51012))) (q (q (w 0x2432584a5150a 0x1cc07989411302 0x25ec1de895704fa 0x113c34a800f0d4e) (w 0x204039c97110e2 0x44c40640819392 0x129405b80df1122 0x104c25c80f30012)) (q (w 0xddc442898f089e 0x21c44b880730072 0x251a039c9c90102 0x213c6a388b1180a) (w 0x2bf407381350196 0x227444881c9094a 0x244bd827d0c96 0x345c4c7855706ce)))))) (q (q (q (q (q (w 0x36406e408192e2 0x39c6bd855d0b32 0x22440e487bb15fa 0x2a143f287771ae2) (w 0x155c25c83670012 0x25c40408d17131e 0x4744d84081889e 0x1cc0408038816f)) (q (w 0x1b449f40739392 0x129c564408187e6 0x5ca065c84f1a8e 0x366039892705e6) (w 0xa1418f80d309e9 0x5d41e380df0292 0xd0407983c309b6 0xb04537899c81a7))) (q (q (w 0xd400b8599017e 0x3c0e385570f76 0x33408a88911392 0x1b1c5dd86f10e02) (w 0x1f943c689411302 0x244938971150a 0xa7c20186f2802f 0x166c0e38441045a)) (q (w 0x2fe00784c70766 0x263c05f82bd1121 0x44c01f806d002e 0x32c06f81f90292) (w 0x1c3439a80d310e2 0x2a143f2878d0e5e 0x25044b88927094a 0x9f200bc0091302)))) (q (q (q (w 0x22446ff8b0b02b2 0x19c0a3811b0096 0x3614427403d807a 0x65c09b812b017e) (w 0xfe489894109ca 0xe0c7608f1d1f7d 0x40344c7803f1122 0xf438086fb1776)) (q (w 0x244c00b80f701da 0x1c3439a80d310e2 0x2a143f2878d0e5e 0x25044b88927094a) (w 0x36401c80091302 0x252c438401780e6 0xf600b89710012 0x1dc5498c4f128d))) (q (q (w 0x242ab8621094a 0xf44e4801712e2 0x15c18340098072 0x5e13084250d0e) (w 0x96201ec00f0735 0x3c4ee403f801e 0x15e00782ec8097 0xbc2039c00f1059)) (q (w 0x3c18940bf801e 0x34e0078a228197 0x144206cc00f0889 0x3c79640dd801e) (w 0x3b600785ba81cf 0x318207bc00f0771 0x3c5b24115801e 0x55e0078fe28257))))) (q (q (q (q (w 0x1aa20acc00f13f9 0x3c1d64173801e 0x5e6007817a82eb 0x3f20b0c00f02c1) (w 0x3c04c40fd801e 0x5ee00781be8133 0x24a0c3c00f0351 0x1bbc1c2400f801e)) (q (w 0x2401c8c8d1d56 0x35dc3b640399392 0x12e42808c8d0296 0x1a54004855112ae) (w 0x28ba004c9c90072 0x1884325821114ce 0x261c44288a08073 0x70a049c4b91ace))) (q (q (w 0x39bc4484017802e 0x1d415c8038831b 0x55632481548323 0x65e4588d010fbe) (w 0xadc31084a500ea 0x66e457875a8333 0xeac155820d14cd 0x5e09b80168347)) (q (w 0x5d20d4c7a3099d 0xe044d841af8c82 0x3661ad80d8837b 0x52c0dfc5470029) (w 0x228c19541d18b0a 0x74e32587e713a6 0x25ea0b8c17112f5 0x259411f81392012)))) (q (q (q (w 0x3edc6e541db8012 0x21120f5c45908a2 0x249a0f7c1fb0116 0x76e4c7898d03b6) (w 0x260413d80450fdd 0x1eb40ed800912ca 0x8fc4bd8a4f0aea 0x263c0048965131a)) (q (w 0x30fa022c9411302 0x1f9c546880108ae 0x1142f984a10fda 0x25ec13e84070c96) (w 0x25944c7898d047e 0x15c452740458012 0x263411f897b008a 0x1160048965131e))) (q (q (w 0x4941c7820b05f9 0x40c21a41db8556 0x200c3a98a53047a 0x112081c6791016) (w 0x22c64540458d26 0x240b8896483e3 0x4ee004813a82e3 0x269c2348c1f0285)) (q (w 0x1eac3d086490e5e 0x4940bb8dcb03d6 0x387c54241f3825a 0x155c01a817503e6) (w 0x157c44888711a8e 0x287c2038d5b1602 0x14142528b0f138a 0x168c02289811282)))))))) (q (q (q (q (q (w 0x244c092897b1f22 0x263401b827d12ca 0xd6349813b0012 0x92201bc5d700bd) (w 0x2a9473e8e6b1f52 0x14b408c876f00da 0x101c25280f31ab6 0x5dc32481ea80bf)) (q (w 0x15742af806d95f2 0xabc50f8b0f1122 0x9f426389811282 0x263434c84070bde) (w 0x157c2b2806c81e7 0x3ea42d6406d8aba 0x47c448806d0277 0x26044a0805f01e6))) (q (q (w 0x12942f7827d098e 0x1a640048965080e 0x2ac52b405f931a 0xbcc4a0805f150a) (w 0x101c25285ef04fa 0x22dc349800912ca 0x244b2803502e2 0x1644b84035808a)) (q (w 0x22dc4e48045006a 0x352a004c00912ca 0xae40cb4035875e 0x11631084a500ea) (w 0xf601e83c91675 0x166203861b14b1 0x221202fc55702b1 0x1bec2fe406d9fce)))) (q (q (q (w 0x3f6c09181191cfa 0x3ce160803a8157 0x16a208cc4a50275 0x127c52b41238fc2) (w 0x240c0b1413b8a56 0x1a3c004415985e6 0x5c612f90288013 0x5de328856b0d95)) (q (w 0x40d43118aef1481 0x15746bd4197894a 0x336c00e879e83d7 0x7ce265897c803b) (w 0x7e6439801b10cd 0x224c76d89bb037d 0x57c0be883e837f 0x57e28084c70dd6))) (q (q (w 0x5f671e858900f1 0x38cc0af83ed1a39 0x36cc003892282bf 0x18b43588989130a) (w 0x82e0b4891c83f7 0x14dc08984011a21 0x38cc07483ed028a 0x83603b8501191a)) (q (w 0x3c3433684011681 0x274c05e421b892a 0xeec4ac40bd901e 0x8b6205839e844b) (w 0xe7a105c20b12cd 0x125480a423393e2 0x8ca11ec6710ce6 0x35ec1f5413f827e))))) (q (q (q (q (w 0x242401989168467 0x5f6280817c847f 0x9164c8803312cd 0x92644480331129) (w 0x93649580331239 0x93e4ae803312e9 0x1e543808aa50459 0x2a3430b875b0eae)) (q (w 0x2622116c49b102e 0x2452128c9610066 0x162400b425985f6 0x325436b87ac802f) (w 0xfaa12fcfdb0e42 0x82c4ae426d8892 0x896112894e8417 0x410a137c0e718b1))) (q (q (w 0x12ac05c427b8b32 0x31a038c0710572 0x12e479b825517a2 0x31e1aa89608173) (w 0x25b213fc2c11669 0xcc43341fb83f6 0xac4ad428390ea 0xa1e2958cb8850b)) (q (w 0x520e8cb4b03a1 0x17d2117c22f0432 0xb5c6ac42918c96 0x196c005429f8012) (w 0x5d401f8d490d12 0x2fc5f98abd0c7e 0x168c032855d07ca 0x19600485d70d32)))) (q (w 0x2ee01f80090175 0x661c089bf0031 0xadc00c80d71229 0x290440782e113a6) (w 0x91430e8697094a 0x152c009130a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9334921798840124416052),(1,207993875794555023565875363844),(3,139103321989175),(4,53),(5,117112150016204),(6,2576128492270977033099031494238228),(7,77076068372827429485453364),(8,436899197472710678),(9,631416521322206814367086944308),(10,14631420108),(11,569520428081583985585034616873),(12,7748194941938833810051525251620904),(13,139102516093015),(14,54500457450346093433949840544593256466),(15,99143871166979902219583558),(16,9261305975277803004039),(17,5152281742740121673533049321668655),(20,515044718053547161499015979150),(21,17114497145),(23,14363033720),(24,66497856856305024539598900),(25,17114521721),(26,68009715129624356646543510),(27,129757875568680),(28,38387195238923064110817288),(29,8560081975006121230376),(30,631415918076926232755344408721),(31,12483674284),(32,801735851965055028),(33,116560447348790),(34,8523413628902086877201),(35,9961593105865477586959),(37,106115691282591),(38,557138910629564697202163515527),(42,572013783363887159),(43,103915527053364),(44,31133418946813199999377416),(45,69521425950599287017889927),(46,42374213537564627163338301114913308713),(47,76472417187314452443332753),(50,347130055780505307140328278073081583902761),(52,10921017483819036778503),(54,9445881522747323621566),(55,168797668231353643618377823241895214628868),(56,1225032427710324748),(57,537330359618613447502993694854),(60,69823657405504590424719400),(61,1002816061093111523197053018118),(62,35738154885151),(63,9664798761),(64,53332018438149),(66,1139534963693428788),(68,52896408282395678191190056),(69,1013429227465842808),(72,4685959440663499636798),(73,9335025397028340621462),(75,515044717463179285298995593348),(76,9445881522746383851692),(77,292768063861104660),(79,1139505824017817640),(80,77077507471081052218581033),(83,557135586046667267725002342535),(85,871541827770187700955177476100),(87,1062237182425375939429631598623),(88,1139508573870653492),(89,1139534415213011127),(90,13909322469768862294047),(91,34088551702548),(92,544759511675795644973940113554),(93,1017933926738804908),(94,13909417056907519852591),(95,139100905914420),(96,210015244607553),(97,396184943713932991429320646705),(99,117656066662507),(101,633901771793504309846450774068),(104,1697926885889548343),(105,106115355779217),(106,8117549295362765340820),(107,12281348136),(108,7969961827572535935108),(109,982960662546272113642889879581),(110,959376132037197876),(111,436899746758705172),(112,500916415404681201276350636928748671680556),(113,846774597487591476),(114,138554371514557),(115,105015642783903),(118,9408623198495705374772),(119,77078245444445487419154622),(121,70124154645761998304903208),(122,1013431426489106552),(123,1148557008301187124),(124,53175123724252844287142566391317676038),(125,292766964349476886),(126,62871669760841433184608308),(127,86321663090740),(128,66497856775239681491230772),(129,6571773089826954724333883824087048),(130,117107988783156),(131,12684795956),(132,631414407657530484066756886648),(133,117108525670452),(134,117107988668468),(135,1441221704109449264),(138,76473782453554685089669277),(140,56631359160407),(145,58488547095799759462919609156178034716),(147,16913170516),(148,111225861345971598904533033),(149,626464157218722868461999202452),(150,712789),(152,999917328065290387),(156,139103321989240),(157,4612154446120116338696),(158,42373686098336869329555424714032578600),(159,6652887867823155203062704537509892),(160,463901000940683284),(165,1013432526470570197),(168,11074183220),(169,436896997979791391),(170,8620596078158514229693842016509960),(171,140204712665279),(172,129661980104098591719792660),(174,14228693133),(175,812165138631303309829249761334),(176,631415917375805841116434145332),(177,1062190941012775669417600327700),(178,11073388584),(180,1139534415145738326),(184,1657385142991691821),(185,66498890031626629841731636),(186,140200551743647),(187,210015244525647),(188,58337201659966613343051918),(189,549702807765541161659186462852),(190,8523409190181766684712),(192,193520556695583),(193,1013428127953821748),(194,563003285842878534),(195,9445881522746920968385),(196,66497856775238581174181940),(198,5829711594985657655318),(200,4685936918813850542097),(201,4462669912998103529001676059066508),(203,968389376726540329),(204,69823804447965897308839953),(205,1000371008844328908163721314348),(207,1657393387718156329),(208,1044962122310475815),(209,3837386682076825460744),(210,972894631258988692),(211,4685936918816467984425),(212,31435465893739874455027720),(213,67405731857672160349945996),(214,11843287130214052151327),(215,1148557009106755743),(216,8191322758109539328135),(218,2576128490155799620174094440783916),(219,463924092295520276),(220,572010484359356478),(222,571992890495123476),(223,41875245944240756215653712988130476062),(232,8302039254647887798422),(233,8377170021391884560649450479747175),(234,127006478336041),(237,572004985123233833),(239,61146719133637255188899671666298519568),(240,69826370789407),(241,1044959372592316565),(242,14363033686),(243,8560307180824805031988),(244,9408807852129016660127),(245,8523364151433089835103),(247,8302016735000147902584),(248,1013427027905249400),(249,1035945570361876582),(250,1315079681179164676),(251,1315079681447600132),(252,7896165816038547464220),(253,1720514703954632800),(254,1139538264241578024),(255,6936777502618954014772),(256,7859020120265487065128),(257,11611185204),(258,11074052148),(259,8302003224200056979520),(261,963838496421363776),(262,84634142438953467216076841),(263,402911604102194940475851719217039901081608),(265,6491064351629503831386682147708934),(267,6912663559),(268,64382863906313925882445969),(269,54503459551539978615724521599001370665),(270,9371486481879386538046),(271,175926223011857),(272,96218475716648),(273,127005338427432),(274,954831297166606400),(275,127004801294376),(277,1013430327178879111),(278,20106723626705877624966715837033627652),(279,527424723351978585586406686865),(280,1035923583015108649),(281,69823657405502941157277828),(282,9335020892328060756020),(284,812156373808430638772834172969),(286,911172231297019834789773803624),(287,819724409534857270),(288,5313202782362938122300),(289,127007888285736),(290,1134976383652405334),(291,12886392873),(292,711638018477965342),(293,4686017987456105111593),(294,864760405808562240),(295,1008875593884500054),(296,69277353599062),(297,569519521424225356599547650198),(298,990910129816895621),(299,66498779238544156535169158),(300,963870384137904182),(302,12282388532),(303,122416726315824528765763613),(304,15436669071),(306,1148538315798208669),(308,126034501461787381667758092),(309,4575283464424686731308),(310,68010047315152115900498052),(311,7932924208294994952351),(313,68312426258419626032734356),(314,4575283467173465800748),(315,1135034664614461636),(316,1477237308465381417),(317,64987400612104734696980625),(318,1884265),(319,62870599701049876713373736),(321,702630819223224348),(322,116556689252436),(323,123315045764145496264917058),(324,12013690932),(325,69825901371471),(326,12550823988),(327,1139528363938881564),(328,4686017987458655248425),(329,842263300809064500),(330,77380661294707545067479190),(332,14906410421716555104311),(333,1148557008301686989),(335,1139548160517644445),(336,80274080735272),(337,61147063979166056819113601275800158249),(338,9297717526030371700801),(340,1441221704109383721),(343,53332153065494),(346,65974321971240),(351,12952436776),(352,97318524297256),(354,77078356061858435180273852),(356,1585335794821455903),(358,1333122118241820708),(361,14648255082228632535049),(363,139100905775156),(364,1697926885487018031),(365,9408884439714182652111),(367,671110017394835484),(368,113945944440100115360260144),(370,1153061707239350462),(373,139100905906228),(382,2287643989510520619030),(383,130302598029444),(384,1396185707164606511),(385,57179168227345),(386,15638257704),(388,968361341193601156),(389,9335025395928627650612),(391,140202699579596),(392,968361341596360756),(394,15638249513),(395,562985690300915734),(400,421988520639291050457201501006548221460502),(402,9445746396615620681873),(403,1042376948950021310359271768105),(404,18790662149),(406,13578280981662708080657),(407,468430991934283783),(408,124258908332187),(409,9335115471768526487716),(413,8117535783460613013638),(417,69521499769103528026620038),(418,8681133780854952417782217212092445),(421,435582533303392589543607963695422059651101),(422,1711436584051908637),(424,70125040134514633423773736),(425,436899745752399932),(427,8117535783463230349364),(428,1135033558257049705),(429,972895730904850567),(430,14906410421716555063325),(432,139101174472756),(433,6490633543660572011995914073202717),(434,69521425910060841983803551),(436,1148557007965921332),(438,77380587498732847335899188),(441,140200551833772),(445,77077323035185856701276317),(452,144295676237479092629783422816950273032236),(454,9445881510651890360486),(459,14966268001),(462,153934379589637),(465,1139542110049198132),(475,864796144030818462),(480,468427693399597064),(487,9445881514501053358241),(489,77077507516135194125549774),(490,9408807868623033196694),(491,1044959371517657128),(492,9445881510652964077758),(494,1148557008301170740),(495,67708037221178443035721860),(496,1139477232621379639),(498,77077544405123038908375199),(499,4685936918815528378399),(501,9798992004),(509,463906499438387231),(511,116561924366468),(516,1062973771168653364),(518,153935319040007),(519,571992890830938134),(520,562985691509088278),(525,126458200178887),(532,66527366406199),(542,15053020595190753755202),(544,1153061706769293471),(547,262470492037476332793661702193),(548,8302007728900404772999),(549,58488181990142461536291120857374621727),(557,1657381842846195757),(563,950362886475251764),(568,9408884439714182324359),(569,1657381843852976176),(572,9334845229949743407156),(576,61151627840759837748273181157358960681),(581,117661972242518),(584,9408852906269715611783),(589,25233924199),(590,1585320401457242129),(602,123314344747336099095494722),(603,1823994134915096582),(607,11806461199907992092717),(610,572017630178148407),(614,468418346275225608),(616,8744716073670656098356),(620,1860180168674123855),(628,68010194789996373361197108),(637,65289927304954773403992105),(641,1153060607123234868),(667,66525151658025),(669,846774596413726772),(673,121510330744989),(705,623971955755936409499168309278),(723,53332488298518),(725,4685936918816468205648),(727,1008912425845964852),(736,1441221704109449233),(740,13577375654783446548521),(743,1139538264241578036),(745,631417430082827563817789292664),(769,314473343895708103675260362781),(788,4058770142156972326992),(789,1950128466028929083),(791,14905541226988472623148),(792,4612122911576070422557),(793,231451358846998),(803,138554371571884),(812,13503584176538181550126),(819,131407076245678),(820,16118593334722614691671552696508391430),(827,1914090322020401200),(836,1148542163887808564),(856,876598),(878,1441187617906696221),(879,314473343895676561434767335453),(892,252565762797351157964002607108),(893,1787965337157812228),(894,15503646772),(896,1823994134176776196),(899,572010485298946103),(900,3837386685926659776550),(901,180325276221481),(903,1860056469454905382),(904,122113314174702019078897693),(907,3350799),(909,3481873),(911,14228103288),(912,1585336894333083677),(916,3449113),(918,3514649),(919,3547417),(923,3383583),(926,3252517),(928,544758907139085347815174963252),(932,1153061707776221399),(935,3481897),(937,3547433),(939,1783483730447679532),(940,959370085729984564),(941,1819512527466643500),(944,1013431976379195590),(951,468418346409426952),(952,69825498374175),(955,3547447),(957,307041168527758110209454997532),(959,12953509940),(966,3547457),(967,118209782145156),(969,3252549),(970,3318085),(979,3481929),(980,4058747620308732420134),(982,14942340130748496445506),(983,1736829),(984,14610298737421724516418),(986,15089999660526313381934),(988,126458065264742),(989,1139531116677685405),(990,227055460081686),(993,1139532216055480440),(994,4685936901222000156713),(997,436900846270488598),(998,123159530381408),(1003,9371914350785645805694),(1012,3449191),(1016,170428463505427),(1017,572008834085142588),(1020,76166901860644766840438814),(1021,8523368657784919023751),(1026,3481969),(1027,51682885214227),(1032,8523364151436311257238),(1033,9335065929974743187604),(1038,59378191638545),(1040,990909030103818292),(1050,563003284097843229),(1052,4422080338314117699579800034803847),(1058,119860593524856),(1062,986407079945412756),(1067,16912416853),(1069,436896996973273119),(1072,446468079780826202061856875920495798173762),(1078,100613367529524),(1079,153935319130120),(1084,125732196242429276030476310),(1086,46525129951317775109687619792006209554),(1090,139103053717710),(1099,572010484359159839),(1101,16913375373),(1103,968389374981496855),(1106,436899744141443089),(1108,9445881521098660233415),(1110,1585335794821365789),(1111,1720444884026351671),(1114,21104030004188964360348868416266231852),(1116,9335047914476721348704),(1118,4685936918815998222391),(1119,140204712665261),(1121,3837138962656104988680),(1122,106115556941876),(1124,193522435891277),(1142,66524816048169),(1145,1130522268021588116),(1148,28790497372),(1153,1491011),(1154,544992733879058492),(1175,572013781887352863),(1179,1477237858892283912),(1181,154488296628246),(1185,80273342496888),(1187,3837359667078345818120),(1194,193528878342224),(1201,1860056472005386327),(1212,1657385142991847469),(1217,1148557008301646014),(1225,1441187618913443871),(1235,3383639),(1237,3383607),(1238,279253416017051668),(1242,3416445),(1244,495449289687285801),(1246,153937466810388),(1247,210015244574782),(1249,1153061709319749822),(1254,8120967260),(1255,1540300897656692758),(1257,3383679),(1264,725145517147291678),(1269,14832050273),(1271,572013784035213392),(1273,13577348634285194215472),(1274,1157494381789249600),(1275,3416405),(1279,3514721),(1281,436900845264011305),(1283,1153061709319864508),(1292,1153060608666992819),(1299,9335025395928627650708),(1301,1787965339640979460),(1303,1657385142521823273),(1304,9335052421375286984858),(1305,1148557008301629628),(1307,572013781887467568),(1309,980554901272097694702830632989),(1310,972895731307413637),(1312,8120967262),(1313,1148555357825917087),(1317,129757943185445),(1319,69825901346903),(1320,1441221704109391903),(1322,2892105),(1327,1585336894333091927),(1329,262470492258846274375257702404),(1333,262463238002875734110222065670),(1334,1139538264241840292),(1337,572010484359217183),(1341,2810167),(1346,23623114844),(1348,153935319212039),(1350,3514697),(1351,436875554885640197),(1352,3578983638010448625672),(1355,153934379532305),(1359,1477234008789426184),(1369,1148541614467752086),(1374,1139548159443697837),(1375,35738288832529),(1376,1013430326977396884),(1379,53332488126481),(1380,436899746758688776),(1381,1139538264241578148),(1382,1396185707164516383),(1390,292768063860949012),(1391,1396151622304055327),(1396,14943123743886230568966),(1397,972894631594008597),(1400,1044959372659425413),(1402,572010484829003831),(1404,9408965508355497320607),(1406,66498779238544706425299091),(1408,468418346409443336),(1409,9335016377178527531072),(1413,959367336615452819),(1415,463924094242054166),(1416,67707446749699107198189704),(1418,69824827285535),(1421,62870046294216368882516103),(1425,1441220604597764125),(1428,26391030841364),(1433,9408771818932743168154),(1436,4685968447862754230310),(1439,8523409190731657134287),(1440,1013430327178879174),(1453,1130522268155822230),(1454,66527432966152),(1457,1013431976379195542),(1459,16913170553),(1461,1044962122310688903),(1463,8120508436),(1464,12214509622),(1484,1333132013376708644),(1489,257520848090832961501909032968),(1490,4685936918814521786416),(1491,175926223011881),(1493,572014334193418278),(1496,869296994543140880),(1497,3088681),(1498,108313439338637),(1508,53174799168548895386719700154031718406),(1512,1004420928699408543),(1513,77380661434341676591579256),(1514,1004420928095117432),(1515,65289927305009753146703992),(1521,1927670940025290832),(1526,202317321011297),(1529,9335115473969160388796),(1530,869283249304879120),(1533,9445602263833278414911),(1534,968361341193584760),(1535,210015244132399),(1543,153937332477957),(1550,475422778704764485921533329460),(1553,20605184100368234123130393486312914948),(1558,990910129817288852),(1560,194069977014277),(1562,207993875794555024665588318212),(1567,1477237308465479748),(1571,1441221704109490207),(1572,31433842382078812067364872),(1577,391847256132935688),(1580,7932955736241568268447),(1583,1441187618108071967),(1585,8560063959507563290756),(1589,3837359668177857445896),(1590,31434469665959508711882760),(1591,257511175245285881634546302984),(1599,1139532215585316984),(1601,227053312335894),(1606,1139534415213011092),(1607,14905446628856040898589),(1608,67103352950441142543171730),(1611,119688342092277903713206338),(1613,3837138962656239206408),(1614,123159329734855),(1616,999917328870326343),(1619,436900846270316552),(1623,56630687752233),(1626,1148541615004549240),(1636,4685968444011913281567),(1642,170428664832031),(1651,131407277514886),(1653,193520556818524),(1654,999917878962077875),(1657,1153060609606516909),(1661,436895895045439496),(1664,4058752123909836505136),(1666,468411746118410248),(1667,66526292402217),(1669,436899745551015958),(1678,180326886834193),(1679,227054990180374),(1686,137454457340082),(1689,1441187618577842207),(1690,53332488126472),(1695,3080313),(1697,77380587521267887567216724),(1699,9664659465),(1701,68009715161149554038136982),(1704,8120721449),(1711,5152281742740121750094793346826382),(1713,1139548159443837116),(1719,292768064666525718),(1722,56628540153887),(1723,999917878962176135),(1725,8523395679382683246727),(1734,1153060607593439420),(1746,1720501510016532542),(1748,138554371571901),(1751,13577299091389214629929),(1755,170434436251703),(1784,170430141284407),(1788,16040902799),(1791,468427693735067656),(1793,14906410433264178700348),(1794,66527432982548),(1797,153934379515921),(1803,13208364209916567019527),(1805,1148557008368713906),(1808,1148538315932745878),(1809,13503584176538181550119),(1810,193522435891229),(1814,126457864577158),(1817,1139534415213011140),(1819,7464233776522854857858349510787138),(1821,999917878961578119),(1840,9445800424966601416864),(1850,1000345016090395721732169203716),(1854,1842020080779714564),(1858,1071984270166999175),(1864,37782953658532082238308398),(1865,89464975227449398050234376),(1870,10920940892388331790341),(1877,1139534415213011077),(1881,20771337592410081520240230993746149422),(1883,864788446912544809),(1887,1333122667527872548),(1888,14610298723676822274079),(1893,69825901371479),(1901,68010194889106355112902815),(1904,1720444884026400827),(1907,1477237857751433257),(1918,9408979015306290380975),(1920,11806335077677747380245),(1925,14905446628856175190060),(1940,1040455772629491847),(1943,1135013217291386932),(1947,119861063303365),(1951,9408965499558397722799),(1953,1148540514217484408),(1968,9371990951566763212966),(1969,85769960726549),(1974,1013429776952729720),(1977,1013432525396369528),(1980,572014333119815688),(1983,56630687752212),(1996,9408965504507206820030),(1999,631415918482700567427897598072),(2002,631424986385772032009985843350),(2003,153941627289608),(2005,9297983259302731743356),(2019,9445881522747994783951),(2028,4685909891720205729800),(2029,193520556679197),(2038,53332622516244),(2040,1153060609606656157),(2043,6308945927),(2057,1153061709319610556),(2064,170437120548886),(2065,227061969379350),(2066,1261055728110870548),(2069,18790645777),(2080,846818997066093715233740349462),(2085,1139534964834541732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611507 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc24d8963101d 0x2bd412c86fd09ca 0xaae00482a509ca 0x2baa15ec4290549) (w 0x36a44e68e0509a2 0xf5c23185050c3a 0x7cc2eb8305006e 0x13942d18165057a)) (q (w 0x91c00482a5024a 0x160a15ec3bd05e6 0x81411b8fab0412 0xb0e004889303da) (w 0x2d740fc806b0155 0x38c074810b1c0a 0x23b415b83350586 0x2d43a989ff01ae))) (q (q (w 0xd6434b8819102e 0x96437e825d03e6 0xa9427282ab057a 0x2ae0048985128a) (w 0xc0417c87f110f9 0x1e343bb872f021e 0xe0434b89051032 0x2dbc075822c816b)) (q (w 0x35c5ff8339073a 0x294462384bf12fa 0x1cbc4e986fd070e 0x203c48a87f90f1a) (w 0x187434b80b51032 0x259c122818310e6 0x25cc4c28945098e 0x1a5a055c0090156)))) (q (q (q (w 0xea0fcc64b01a2 0x79c152c22716d6 0x191c6d482710eb2 0xc1401b83d708c6) (w 0x59421481f30bae 0x91c00480ab09ca 0x962155c3bd05e6 0x139415582bd81ae)) (q (w 0x4fa161c0090156 0x2dbc2038147004a 0x2064397807704f2 0xb0c34b8817151a) (w 0x96437e81f306b2 0x131c05584e50556 0xafa055c009128a 0xafc494413f8012))) (q (q (w 0xa4213cc0090156 0x12e40cb42918c3e 0x76443781be832f 0x25cc2808b3f0436) (w 0x1dc1968851032e 0x2a34402829112fa 0x205c40a872f0ea6 0x24a430f86971032)) (q (w 0x259c25c82450156 0x2ac4948f2f04f2 0xf41ec41bf8012 0x245201ec54b0432) (w 0x6fc15f877f1a0e 0x2ae00480ab1252 0x1d6a0dfc64b01a1 0xb64457897904be))))) (q (q (q (q (w 0x27fc40789d30c96 0x129440a8805102e 0x1d6435a8d2c8433 0x2f4403c821b8512) (w 0x6203cc0370bd2 0x1a5c40789d30182 0x1bc428188688033 0x6fc43542458012)) (q (w 0x140416f88550ff6 0x641228c8d0306 0x274c06080b519aa 0x1a5c40c880f0eee) (w 0x240c01984b9098e 0x6600483bd05e6 0x1c42060c0090435 0x11dc156801f0f2a))) (q (q (w 0x7e7ed836308e6 0x1bc428585030506 0x168c4e684a51482 0x1e341798903098e) (w 0x205c4ff8a8d1032 0xef434b8815100a 0x6fe004801b04a2 0x98438881cf0045)) (q (w 0x40ac27e807b10a6 0x3a43eb8283081a 0x60c280817d0b12 0x6fc4ba8c8d1d56) (w 0x641288cd50492 0x240c019801b077a 0x1cbc3bb878d05e6 0x2ac30e86971032)))) (q (q (q (w 0x298c00e40198012 0x290407880eb0ad6 0x3f6c0ac82190e42 0x1bc4252850310be) (w 0xbcc481801b098e 0x1a5c40b89ff151a 0x2fb415f80090b46 0x1a5c40a88050066)) (q (w 0x247a00ec0090c3a 0x3b6a011c009057e 0x22040e781df092a 0x7844578841017a) (w 0x81c1f6864b1a3a 0x8c2a480071c66 0x274c019801d03f6 0x201440b8a8d101e))) (q (q (w 0x2ac30e8697102a 0xafc126401d8032 0x2ac00d8019003a 0x2406b40198012) (w 0x97c6478e02803b 0x140c170885d055a 0x168c25286f10b5a 0x27fc40c878d1206)) (q (w 0x8e00483bd102e 0x38cc08283f704d9 0x242c6468eab0a02 0x8fc01984b90046) (w 0x8e0048d3f0036 0x187401182bf1201 0x2ac00c86b1003a 0xafc58140198012)))))) (q (q (q (q (q (w 0xb5c233830a80f7 0x219a05ec0090216 0x16b428580bd003e 0x168c25289cd0a0a) (w 0x187400d8931098e 0x27fc54688190f1a 0x34fc40a8805102e 0xb0405480c8803f)) (q (w 0x95c05e82a10b8a 0x140c02f81cb15fa 0xa3c424810b05ae 0x187449880b50b82) (w 0x6c69f88190f1a 0xc94424405f8012 0xcd46a1821f002a 0x25a451986e50536))) (q (q (w 0x7c4ae88b900be 0x5942638cd51112 0x34fc40c87770f1a 0x131c03d80090036) (w 0x2400c80c70156 0x660048019057a 0xbcc00fc3bd048d 0x42c05c823480bf)) (q (w 0x243ac87bb0aae 0xff45e8823280f7 0x4d413d40b58972 0x42c188833b045e) (w 0xc22064c0090aae 0x5f62cc827b1af6 0x35da062c0c503b9 0xfac25c84d717a2)))) (q (q (q (w 0x6fe0048105021a 0xfac44284d506b5 0x77e0048105021a 0x1724251817104d5) (w 0x3b846d782a911da 0x274c40c878d056e 0x1a5c40a8805101e 0xcc40b342198c96)) (q (w 0x91a0ddc1bb0b26 0xc84071421b85e6 0x5f413d82050226 0x2425c8c2d110a) (w 0x6ee04e81ba82fb 0x83a0cbc1970031 0x7840a287f10cd6 0x324445811d0722))) (q (q (w 0xfb4196870b1096 0x8d412283db07a2 0x5ac0c182d70a06 0x1ddc03b8033098e) (w 0x2a3440c87530e5e 0x1a5c40a8805102e 0x8f2064c0090c46 0x73c04e8ee70cde)) (q (w 0xfb43258e931102 0x21040a587411c76 0x1404719820710de 0x12e448f832d0a92) (w 0x20643a9872f00ee 0x20544028817151a 0x52e00486230d2e 0x2d429b812f1941))))) (q (q (q (q (w 0x4be25c83ed17a2 0xfac08981bb1af5 0x3a4082810d028a 0x22120a2c0090972) (w 0x5140be8c2d0826 0x175c09780850096 0x222c0e6829112d6 0xd84196886f1096)) (q (w 0x17c064814b000e 0x1cbc3bb80770156 0x205c54688190ea6 0x188c34b8815100a) (w 0x32600481970032 0x4be12280b3048d 0x33c1168339174d 0x51c154839d12d6))) (q (q (w 0x1b7437e80b316de 0x354403b84c70046 0x1a5c40c872f0f1a 0x247a011c0090c46) (w 0x4bc01189010166 0x242d740238066 0x2a34064802302be 0x274c0cb81fb102e)) (q (w 0x643118697101e 0x93a011c0ab0066 0x1cbc0cb8023041a 0x6c31186971032) (w 0x2c0a011c0190156 0x7cc10c80338efe 0x6430f84c70dfa 0x2ce00480ab0046)))) (q (q (q (w 0x219c2ab810b09c5 0x1dc49b86df07da 0x31c05982590a0a 0x205c54685a31262) (w 0x8c00c861f0d2e 0x2ce00480ab0036 0x1b9c1b4815700d9 0x2cc4b480190436)) (q (w 0x2401180ab0036 0x27fc15b848080db 0x1a5c40a8805102e 0x6c4b486990c3e) (w 0x2cc03682590066 0x8c0558019098e 0x5a410d40338012 0x2ac00d803312ba))) (q (q (w 0x2e62036c0190046 0x38c0f686971766 0x2430f810b05ae 0x1d4c03480f88167) (w 0x2dbc40c80eb0f1a 0x187c15b89310d2e 0x9740f980b310ce 0xadc03682590dfa)) (q (w 0x8c06380330416 0x24055801b0032 0x308a00dc98d0033 0x103c078852d0242) (w 0x3619a800d06a6 0x2ff4011c10d1479 0x18a2019c0090126 0xdb450c851b0c6e))))))) (q (q (q (q (q (q (w 0x1a600484a501c6 0x77c0b18be30665 0x129403480e9037e 0x192c10e8561001a) (w 0x6e44c0897b04fa 0x12941c08a731122 0x1b1c378850310e2 0x240c48989270b46)) (q (w 0x6400d8165003a 0xc1403c400d8012 0x29cc448800d0bae 0x244c0b284b90702) (w 0x6c2528927003a 0x3ca006c0090032 0x884266884f00c6 0x224401f811d0606))) (q (q (w 0xcec55e83ed0bba 0x8d403d8293053e 0x7448985570216 0x1a600481650eb2) (w 0x1e0c0a18f011509 0x1dd44d5872d13fe 0x1b608e837f19aa 0x1e64e181af140d)) (q (w 0x16c14b835107a9 0x1b8c2ee8bfd1286 0x5d461682551486 0x12e432086b7007e) (w 0x16e004869902ca 0x16c2f584d317e5 0x1b4448803300f2 0x1a14146904b061e)))) (q (q (q (w 0x7448985a301c6 0x1a443881650eb2 0x249c252869904fa 0xa5c062405b8012) (w 0x14c64e83650cce 0xbfc0ba80ef04c2 0xccc55e83d50c7e 0x6fc0ef8bfd0362)) (q (w 0x1b4448859b0066 0x21c402d810d1286 0x59425c875900d2 0x249c2d1801d1226) (w 0x344c78699094a 0x2400c801b04fa 0xd0c02980c48067 0x2ff425883d51f4a))) (q (q (w 0x30b412a8443176a 0x1b8c6fc801901aa 0xa5c083859b02ea 0x5d452186e30f86) (w 0x21c403688910b36 0xcc16b82eb017e 0x249c2d1801d1226 0x64006898f0d32)) (q (w 0x250a019c0090036 0x2b2c060803f08e2 0xc1401b82430d12 0x344c780330bae) (w 0x59400d84b90032 0x3600482bf0012 0x4144a183f70891 0x323475585011c66))))) (q (q (q (q (w 0x64006803392e2 0x36004801b0972 0x14b40b7878d0695 0x15ac2b08d011016) (w 0x6dc0d3864b0252 0x16e2528621056e 0x43c4dc81550f11 0x175c37e89130702)) (q (w 0x140c438805b12f6 0x25044c086c70de2 0x249c15b85a300ee 0x16e00484a50c42) (w 0x2e8c548889f1935 0x188415b80770422 0x146c47c4069894a 0x176c75f84e10ea2))) (q (q (w 0x1b631082b703da 0x1574089805d09fd 0x38c19a8a0301f6 0x386c058837300da) (w 0x3a4034891304ba 0xadc25c897b036e 0x263c0ea80090d32 0x64493801b00b6)) (q (w 0x640198009001a 0xce004801b0972 0x2244089827b045d 0x6441f384cd109e) (w 0x244c1ed83d107da 0x1dfc0858503046a 0x1294310807706c2 0x16e004813912e2)))) (q (q (q (w 0x1d2c25b89d30335 0x13fa034c2cd0282 0x79c825813517aa 0x1b600484b90d0a) (w 0x158429688091c6d 0x3a47f68d3502b2 0x7b43ac806d01c6 0x1004202840b00d2)) (q (w 0xf9c15887a91122 0x26041b080390422 0x68c32583151282 0x21c403b8621094a) (w 0x4e44b8897b00b6 0x6400d800d0066 0x243bf405b8012 0x1a402d891280d3))) (q (q (w 0x2d202dc0190066 0x31ac2b788910622 0x1b6004823507da 0x2b442781cd0381) (w 0x12c01f804502ce 0x21428d8541110a 0x2d45ea828d09c2 0x12e43ac904b01c6)) (q (w 0x175c09c897106c2 0x1f0c06a40458012 0x28c40ad80b480f3 0x1f0c03c8c2d0b26) (w 0x1141028bfd1022 0x250a022c0090972 0x4140868fed03d6 0x12e4036804501d2)))))) (q (q (q (q (q (w 0x225c448862100ee 0x25c425280691226 0x3402d80090272 0x3600c801b0066) (w 0x344fa8187131d 0xcc1de801b0032 0x2445e82b4801b 0x1bf438389128037)) (q (w 0x242b3801b12f6 0x25ec02a82b48037 0xa8405340338012 0x1cc0c7822f0256) (w 0x152416b80bd15fa 0x2c6a022c009039e 0xa844a188130b8a 0x5943ac836d09a2))) (q (q (w 0x16e00481cf0a92 0x318c02d8335081d 0x90c0b28037008a 0x173c1eb86fd1226) (w 0x11600485d7060a 0x318c4a1809d0185 0x3a4085810515ba 0x173c1218165008a)) (q (w 0x213c0e785d7060a 0x1bf44898381157e 0x49458a88910012 0x25c401986fd1226) (w 0x263400689650036 0x30fa00dc0090032 0x146c1f68a8514aa 0xce25284dd09be)))) (q (q (q (w 0x412c4228a43017d 0x1a1c34184bb01c6 0xce00486990066 0x37c396852d0689) (w 0xad4022c125137a 0x15a4448803301d2 0x260408c85650abe 0x59405e88711282)) (q (w 0x38a019c009094a 0xf9405f803f051a 0x22440228f4301d2 0x49442d82af0022) (w 0xc1482589130b9e 0xcc4bd85d70dfa 0x141405e8871094a 0x25944a089810b46))) (q (q (w 0x263c0b2898d001a 0x2400c89270036 0x1e0c3928bc88023 0x9f4203832f1a3e) (w 0x244c77e812512f6 0x35c4388cb50502 0x28cc1ee829b017e 0x263c00889710a92)) (q (w 0x25944a089810036 0x64493898d001a 0x18bc3f940118012 0xaa40a48ae914d6) (w 0x1f943c6872f0dba 0x3fdc06d88071476 0x1dc4a089810ace 0x3fdc33487ca8037))))) (q (q (q (q (w 0x25042b3801b1fb2 0x2425282b700ee 0xa7c26884e28037 0x155c08582d7144e) (w 0x12403740338012 0x37fc580855f01e2 0x101c02c81b71522 0x1dc31083c1094a)) (q (w 0x146c09285a6808b 0x25ec37e80651226 0x1a640198871008a 0x54c448801b131e) (w 0x131c2d18505094a 0x344b289411302 0x4400c8927131a 0x99c5d3401b8012))) (q (q (w 0x1e1c40186730546 0x293c193864b0ae2 0xadc4a086fd12f6 0x2431080771ef2) (w 0x344b284c7048e 0xce00c89270022 0x3bf43c3832712f5 0xcd405f8cb5174e)) (q (w 0xcc4c78a330536 0x25c42a482b70c42 0x131c49380110036 0x263400689651282) (w 0x244a008c0090032 0x1f2c4bd81250dfa 0x2425285671d96 0x244c657897a8037)))) (q (q (q (w 0x22fc7a180991f8e 0x27d44c7901317a6 0x12940a988910036 0xd8409c8971027e) (w 0x26344b28011077a 0x36004800d0032 0x32008c3490f89 0x231411740198d16)) (q (w 0x3942f440338012 0x343538305006e 0xa1a022c00902ca 0x31bc32c40498f6a) (w 0x1e4c3fe81031c46 0x14ac28f87b10f5a 0x240c03a81990782 0x129415b862105e6))) (q (q (w 0x584150827e80b3 0x163c085854b0026 0xf2009c009039e 0x1ba40ec810b118a) (w 0x24011403d8012 0x16e15f89268047 0xb240c082151d65 0xbcc4818adf1326)) (q (w 0x18ac22340659192 0x26fc31c85611066 0x25ec0488a3713de 0x12940dc898104fa) (w 0xc1405a83d680db 0x21c4188806d0bae 0x225c1c08891106a 0x129400682f31206)))))))) (q (q (q (q (q (q (q (w 0x1b6004801912e2 0xcd414a81c70481 0x22a434080e30082 0x22442cd83d50802) (w 0x1bcc0b28113023a 0x263c00686a7077a 0x6413e810b00da 0x384542406f8012)) (q (w 0x1dd41a3880513fe 0x240c66a807d0ee6 0x70a039c4a505e6 0x71c5fe809d027a) (w 0x250c03988910b36 0x351c0018201019a 0x50c194806300ce 0xbcc48184c7028e))) (q (q (w 0x104413e806d131e 0x344b8887100de 0xe004801912f6 0x22441ab83110171) (w 0x1f9454280650a36 0x1cb439789ab0f16 0x1bc20880030e4a 0x25c44c0897b0e92)) (q (w 0x3435383bd0de6 0x21c4085806d131e 0xb92001c0090032 0xc3c32380b5076e) (w 0xf5c23187591e6e 0xc1401b82db008a 0x59400686a70bae 0x85c10940658012)))) (q (q (q (w 0xdf43f2878d0e5e 0x25ec0018835115a 0x1bcc036898f00ca 0xbcc48186a7077a) (w 0x25c4252800d1302 0x2400c805b0032 0x181407a81728007 0x175c1828b3f1d0a)) (q (w 0x1314324864b12f6 0x341a485010972 0x196004818310e2 0x2acc0898bfd0319) (w 0x341a48065131e 0x60c43885010046 0x2400c89650006 0x16245fe82528007))) (q (q (w 0xdd41c8889113c2 0xc02d40658b46 0x2182001c0090032 0x347c3d087d91192) (w 0x9f44bd8407161e 0x12944c082f31206 0x9c4152894280db 0xf5c23186470eb2)) (q (w 0xc1401b8243008a 0x1a9c263806d0bae 0xc0928165001a 0x1b6004801912e2) (w 0x1d5c6f88a7b05a5 0x35bc3928347028e 0x104417989031906 0x351c682406f824a))))) (q (q (q (q (w 0x17ac0b083ed109e 0x38c44d86851f3e 0x42c00686a7032a 0x3db400940738012) (w 0x72c03983350482 0x1bc1bf889104ca 0x21c4085854b03e2 0x4944c08165001a)) (q (w 0x85402a898f00da 0x9f400184070e12 0x4e004801912f6 0xd3431d816d04d1) (w 0x1cfc3ad81f50566 0x26d47bf80f1096e 0x854009834910f2 0x25ec19784070e12))) (q (q (w 0x2604179890304fa 0x49400680190822 0x19da009c0090006 0x1cac25482bb0c92) (w 0x14c0a3884f0c16 0x89c01d80630542 0x191c3ac827103ce 0x1141eb863708c6)) (q (w 0x4c2eb8305006e 0x4940b2800d0d4e 0x16c00480190006 0x2d8a001c0090032) (w 0xfa009c50103a2 0x105c04684930cbe 0x163425680a5029e 0xcc2748257032a)))) (q (q (q (w 0x76408588c50a96 0x17c00140338012 0x2fd45fd8b38806f 0x64432586ed054e) (w 0x1a9c3638039112e 0x2314252862100ee 0x38a01cc0090422 0x4241028af10d0a)) (q (w 0xe44c78d751122 0xc00685ef062a 0x23140c189710216 0x644388037124e) (w 0x6cc73040398012 0x102444d86470316 0x150c2aa881117fa 0x72418880b506ae))) (q (q (w 0x1b1c44b86ed1122 0x3408584b90d4e 0x23140c18971094a 0x175c4388037124e) (w 0x2400c803912f6 0x1f944aa8356808b 0x51c266872f07da 0x3e62029c009023a)) (q (w 0x95407185430d02 0xe9c084859b040a 0x1144c780531122 0x249c462803912f6) (w 0x25c431084a5006e 0x1dc438810b0306 0xde00480030032 0x9425b87531ce9)))))) (q (q (q (q (q (w 0x2b244a387e50816 0x186c2528a851bfe 0x1dc17989030422 0xdc006852f0006) (w 0x5dc37c40258012 0x3c439789d31512 0x34d43f287d901d6 0x240c3108a851bfe)) (q (w 0x14bc001807705e6 0x25940128037001a 0xf5444840258032 0x1cbc0a3886f0226) (w 0x2a146ff87e50802 0x14bc012898f0c42 0xdc0018077001a 0x2eaa012c01912ca))) (q (q (w 0x17bc280801100ca 0x174a008c61b0422 0xfec49386e9079e 0x38b421f84891122) (w 0x12441e9876117fa 0x444c785871566 0x12e4001800d0bde 0x25c42808023006e)) (q (w 0x4600c8965004a 0x137411580dd1681 0x25ec59f80f503de 0x944b885010022) (w 0x2400c89650972 0x64001801b0023 0x146c0b0884e804b 0xef42d3805907ca)))) (q (q (q (w 0x22442d181251302 0x25ec4c784a502a6 0x79a01bc009195e 0x17847948b33029a) (w 0x23cc02080e301da 0x7241d386e30d02 0x3d0c01b8927118a 0x2244012898f0cb6)) (q (w 0x213400a84a502a6 0x131c2d18505034a 0x25ec2eb84e5001a 0x640018011195e) (w 0x6d2012c0090216 0x1ddc4d382f9139e 0x20743d587a10c72 0x96c13983ed1dce))) (q (q (w 0xcc42780950952 0x240c58a8f791122 0x49403b898105e6 0x65444d84090c42) (w 0x249c0eb854b118a 0x25c408581f100be 0x175c00686a7004a 0xc0088caf12f6)) (q (w 0xbf2019c0090032 0xe341ba82b90412 0xdec1ec884f0966 0x263c65a86e9007a) (w 0x7c402f89270066 0x42c01289710a96 0x44657897b024a 0x9600480190006))))) (q (q (q (q (w 0xbe2019c39118a5 0xde17989030712 0xac43238a4b1185 0x1ef44e7803704b6) (w 0x1c9425089ab134e 0x76c0928147099a 0xfb431080771ef2 0x260435385d704ee)) (q (w 0x25c40f88caf12f6 0xc008800d0036 0x96c01440398032 0xbe4069809d036a) (w 0x38c3ac828d1286 0xbcc48183fd0bc2 0xe44f08f791302 0x1c944d389cf1356))) (q (q (w 0x224424a80fd0942 0xc5c49380770066 0x2014196884f024a 0x1cac3a787a70c42) (w 0x3400d897103e2 0xc008802510e2 0xa201cc0090032 0x7b410188c3054e)) (q (w 0x54052832101c6 0x100407e80391582 0x25ec2668431092a 0x27844488927195e) (w 0x25c40f883170066 0x26ac01288710036 0x2014196884f0e4a 0x1d3c3d38621001a)))) (q (q (q (w 0xc03b81470e56 0x2400c8011024a 0x1b3445a86708053 0x67c20084930c92) (w 0x188417989031602 0x1cac402872513a6 0x312201cc077028e 0x3c401380370562)) (q (w 0x12842118a6309de 0x3db400a80a50072 0x213c01483ed1582 0x1e9c40289cf065a) (w 0x1cac4d589a70e9e 0x240c26381470e4a 0x76c092898105e6 0x7c47b986211ef2))) (q (q (w 0x25c403b80331122 0x94438800d0036 0x9e00c80030022 0x22c2a384af2081) (w 0x19c436484ea8053 0x240c17c838b1d22 0x1dc7bc81db05e6 0xde09289cf0c42)) (q (w 0x25c02790210385 0xa47b98037092a 0x2014196884f013a 0x26ac4d3874f0f4e) (w 0x40944a187250e56 0x9c0748105021a 0x224400d897113c2 0xc5c31080770066))))))) (q (q (q (q (q (q (w 0x944388003001a 0x2400c8011024a 0x408c01483d88037 0x38944b886e903b2) (w 0x20143f2832d109e 0x1cbc4d3874f0f4e 0x1dc0a387250e56 0x249c3108caf12f6)) (q (w 0x21c4001800d062e 0x263c0088125004a 0x2c8a001c0190036 0x8c3c74011856e) (w 0x182009c5010026 0x2a420d822f00fe 0x53c01f80350452 0x72c2a5810b031e))) (q (q (w 0xad200dc0090266 0x8e00480190006 0x2e9414580491a01 0x30d2012c4a50c96) (w 0x298a013c0090236 0x1334295851f080a 0x224401385a71602 0x68c012898f0882)) (q (w 0x12943798a8f0c62 0x131c1de82b7036e 0x25044c0800d0d4e 0x25ec011861b00ee) (w 0x259400989710dfa 0x2400c80031226 0xc00c891310da 0x39f458040138012)))) (q (q (q (w 0xadc0db84a5151e 0x6141e0813b087a 0x1dc4a08981001a 0x4c20380230c36) (w 0x6448986fd12f6 0x250a012c0090006 0x152c12e801b0062 0x6e00481cb1616)) (q (w 0x352c0bd800b1041 0x42c0f881cb0a96 0x24ec0a3400b8012 0x6c02b800b0226) (w 0x1040f880e71ee6 0x1bf44bd825d0216 0x4c272802300ee 0x944b880031226))) (q (q (w 0x230a005c0090032 0x38c44881ed023e 0xcd4438810b0016 0xc9c3c38ba70022) (w 0x250400684c7056e 0x8c30d807704ba 0xc48986fd12f6 0x21b400480190026)) (q (w 0x2400c80031226 0x1c7a005cb670007 0x2bd44ad400d8006 0x46021868d0056) (w 0x3fc00a859907bd 0x2fcc6c6836d0c7e 0xc18887bb05ae 0x187430140138012))))) (q (q (q (q (w 0xef4378801310ca 0x1a2c4ac89530b46 0xac4ad8771110e 0x27ac00481650006) (w 0x6430f824a8033 0xc015894d12b6 0xc00880430d1a 0x6636f88648023)) (q (w 0x28ac6118c970939 0x6e5448a971c16 0x382c54b8e9d1869 0x8e2011c0090572) (w 0x962d18135072e 0x159c26c89cf0245 0xfac012894d024a 0x2a2401188470312))) (q (q (w 0x20643a9872f12a6 0x27fc546880f134e 0x1a9c30f8697102e 0x221c0e4810102d6) (w 0xd84015895b0ee2 0x358c00a40238012 0x12c283827b16b6 0x4d420c817908f2)) (q (w 0xfac04e80030f76 0xd840e481010312 0x8c09f40258012 0x146c001891b0016) (w 0x4fc4ad89530032 0xc01580111236 0x2400040199206 0x3e9c29d83ea8003)))) (q (q (q (w 0x8e46768113026a 0x33ac54f855d0802 0x168c188850700ee 0x256a011c0090006) (w 0x8a013c02b14be 0x3812011c00906c2 0x325c51586fb01d6 0x3f6c1ce8a890b52)) (q (w 0x9c4a6802310ca 0x2a344ff800b0032 0x1a5c40c88170e5e 0x1dc4443813f0c3e) (w 0x240c4ad89531236 0x2e00880030056 0x149428e8c0f0035 0x10c346800a8023))) (q (q (w 0x4740de400b8006 0x4c1b6889101d2 0x146c293898d05ae 0x25942d186c70de2) (w 0xc4ab892715ea 0x7fc1ef40138012 0xc4400186850d06 0x3cfc00a40198012)) (q (w 0x1a643dd817501da 0x29b40fe801b8012 0x259416b859b0032 0xc4ab812d131a) (w 0x42011c00902ca 0x1c6438d87290fbe 0x146c0c9808300e2 0x9e39680ae8023)))))) (q (q (q (q (q (w 0x60402387170969 0x1cbc39b87e5033a 0x4740a189ad0e4a 0xa24648402986fe) (w 0xa407480e30d0e 0x146c5f9863f061e 0x2afc4c685a30a0e 0x34cc156837f023a)) (q (w 0x249c4c08903035a 0x244c4488897131e 0x255c0968965094a 0x342c004800b0006) (w 0xacc156877b063a 0x6b41bf89931a66 0x255c4818891023a 0x59448989810006))) (q (q (w 0x263416b816b124e 0x6a014c0090016 0x263c320863f0b36 0x168c28d801317e6) (w 0xc4ab812d12ca 0x4e004898d05ae 0x224588808701b1 0xc64153803f0146)) (q (w 0x116c785834f078a 0x27c0e387790532 0x10ac08b8a2b0e02 0x1034267884f00c6) (w 0x26045638ac90286 0x263425285a30a0e 0x4b44b2831102d6 0x1e3400189571862)))) (q (q (q (w 0x1f6c4fb87e50e5e 0x2454287df100a 0x3fc46db8bd68037 0x25944c786f10702) (w 0x249c0018957025a 0x3c3714033931a 0x33b41ef8d7719ce 0xcc2cd802309f2)) (q (w 0x3a407186810d0e 0x2a143f287770036 0xb5c01483110026 0x168c28389131206) (w 0x255c0968965131a 0x2c49381650006 0x1e341ae400f8012 0x19c08b87e50e02))) (q (q (w 0x20456480df150a 0x3c4388f630a52 0xc4ab8903124e 0x2c25289131302) (w 0x91c007c009057e 0x13f40188bfc8027 0x1dbc2ae840119da 0x1dc28d8009194e)) (q (w 0x225c44881c90c42 0x168c1b082c5131e 0x6e00484a50006 0x2ff42f586b70311) (w 0x6600481c30032 0x2f5431f85590665 0x23c0d540198032 0xd6c0bd8c7f002a))))) (q (q (q (q (w 0x8140a883eb17fa 0xfc06580a30032 0x2ec41f684790096 0x6c45281a9109e) (w 0x4310807712ae 0x22443dd81c90622 0xd84162898f112e 0x2425280030b46)) (q (w 0x12c5ea82528033 0x234047802517fa 0x440ca884f010e 0xc4400089810a36) (w 0x225c44887bb0392 0x12941b082c5131e 0x4b44b2801901d2 0xc283898d12ae))) (q (q (w 0x13ea000c0090b46 0xc28380e30d0e 0x4600483610b46 0x16ac361802112f5) (w 0x31fc00a855d0c7e 0xfac5fe835b02f6 0x4410182050096 0x1eec00c80e90002)) (q (w 0x188428383110392 0xb144c788971122 0x25942d1898d06c2 0x12940018957025a) (w 0x3d8c67d40018012 0x1dc009800110e2 0xc4ab8903001e 0x2c006800b1226)))) (q (q (q (w 0x2e00480e28003 0xa32006c00904b9 0x240fb400f8012 0x4e00482048023) (w 0x2fa00ac00905ad 0x2418840198012 0x8600483a28037 0x3da011c0091839)) (q (w 0x2405840258012 0xc600486fc8053 0x622019c00901fd 0x241eb40358012) (w 0xe60048164806f 0x1f32004c00907b9 0x18ca01ec0010006 0x2202020c381023a))) (q (q (w 0x892021c893000e 0x4022c0030d1a 0x401e8970808f 0x18740fc8046807b) (w 0x11e00187b90d16 0x1c49383811b49 0x126023803d131a 0xfac026809d1abd)) (q (w 0x6c01a8db70542 0x1c2a880150f76 0xd7200ac1cf0b12 0x224400a887115d2) (w 0x1fc470b884f0082 0x1ddc39787e90b82 0x124419882f0f1a 0x263400389270702))))))))) (q (q (q (q (q (w 0x192c4c086c71206 0xf4023827d12f6 0xc02389570d22 0xfc007800a802b) (w 0x7840d08acc8037 0x181c104870e806b 0x10640780d10c92 0x22401f800f0045)) (q (w 0x24a442081cf03fa 0x347401a80410086 0x206440b8777151a 0x4fc0f1861d1a7e) (w 0xffc016815d07da 0xc01c85e708c6 0x175c1828037007a 0x2ec422400f802a))) (q (q (w 0x181430384130446 0x84111801a8047 0x3d8414b803a8037 0x26340fe80230036) (w 0xffc01681e3001e 0xc01c85e708c6 0x175c18280370d8e 0x3e00187af002a)) (q (w 0x1e4c68007124d 0x114007c01f001d 0xf400780070002 0xc38f868b000f) (w 0xc2458007800e 0x3c1f08b66801f 0xc01780010006 0xc0f24007800e)))) (q (q (q (w 0x561428956801f 0x5200dc24f12e1 0x1a3400a401f8d22 0x7a010c0070006) (w 0x263c004898d0006 0x401080070036 0xdd405b88908013 0x215c37289c3004a)) (q (w 0x1c00a8f63131e 0x263c2c380090006 0x400d802112ca 0xc00a812d000e) (w 0xac4b84001800e 0x2dc4483400792ea 0x24ba000c0010006 0x740004009856e))) (q (q (w 0x17240b882748037 0x2e9c1548ee113e6 0x20543c689d3100a 0x185415b8819101e) (w 0x5434b864b0036 0xc4a8861512ae 0x5600d80010062 0x543538003024d)) (q (w 0x9ba00ec68d002b 0x26c10480e90052 0x186c03b800d18da 0x6c000803112f6) (w 0xdd40e98800803f 0x2244283801f145e 0xadc00189711992 0x192c00d8615131a))))) (q (q (q (q (w 0x4018801d12f6 0x72c7b18b288043 0xdd462c80170412 0x840048891003e) (w 0x3400e897b131a 0xadc00a80010062 0x1f9422540098036 0x21c439785290dba)) (q (w 0x2c07480330286 0x34089878f0026 0xadc1e2831b18be 0x9c3c58ba7066a) (w 0x5417986b11282 0x2e00d801d0002 0x98c008873d1d81 0x82411d823700d6))) (q (q (w 0x2e9c1ba800b060e 0x9c3c58751078a 0x5417986b1001a 0x25ec30a8941056e) (w 0x7400d80010062 0x40bf81148017 0xa475b88388023 0x120c008811103ba)) (q (w 0x199c0028051087e 0x388409881c50462 0x2be402e8df9053a 0xecc0f4859b0142) (w 0x1c0058891026e 0x6c018800d0006 0x263c34c8001077a 0x1600e898d0012)))) (q (q (w 0xec41b9801919e5 0x1a6400286e51306 0x2400e898d131e 0x3c00a86910002) (w 0x140968014800b 0xc034891a800b 0x249a001c0050002 0x14000868d00d2)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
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
  intro h12 h16 h28 h36 h44 h56 h58 h59 h64 h92 h100 h114 h120 h123 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2611507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z925 114),Z1765,Z2632⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3966,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1129,(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,(R u92 Z1372 92),Z2250,Z3325⟩,⟨⟨Z703,(R Z4156 u124 124),Z703,Z703⟩,Z1560,Z2411,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,Z968,(R Z1815 u100 100),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z333,Z3986,Z333,Z333⟩,(R u85 Z1170 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z3144 121)⟩,⟨⟨(R u12 Z520 12),Z4072,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1475 85),Z2333,Z3417⟩,⟨(R Z747 u16 16),Z1586,Z2432,Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3903,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1030 92),(R u101 Z1890 101),(R u114 Z2797 114)⟩,⟨⟨Z400,(R Z4012 u124 124),Z400,Z400⟩,Z1214,(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4097 u124 124),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1512,Z2361,Z3496⟩,⟨Z774,(R (R Z1628 u28 28) u64 64),Z2476,Z3721⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,(R u21 Z1080 21),(R u101 Z1936 101),Z2852⟩,⟨⟨(R u65 Z447 65),(R Z4031 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R Z2168 u122 122),(R Z3262 u123 123)⟩,⟨⟨(R Z665 u69 69),Z4127,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1539,Z2385,Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),(R u114 Z2583 114),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u36 Z1774 36),(R Z2644 u123 123)⟩,⟨⟨Z285,Z3971,Z285,Z285⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z503,Z4055,Z503,Z503⟩,(R u92 Z1421 92),Z2276,Z3335⟩,⟨⟨Z715,Z4160,Z715,Z715⟩,Z1565,Z2415,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u36 Z1831 36),Z2700⟩,⟨⟨Z343,Z3992,Z343,Z343⟩,Z1187,(R u56 (R u36 Z2030 36) 56),(R u58 Z3176 58)⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R u85 Z1484 85),Z2342,Z3434⟩,⟨Z752,Z1591,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2806⟩,⟨⟨Z404,Z4016,Z404,Z404⟩,Z1222,Z2135,Z3231⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4101,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1516,Z2367,Z3506⟩,⟨Z806,(R u92 Z1633 92),Z2480,Z3745⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3952,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1102,(R u101 Z1940 101),(R Z2856 u120 120)⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,Z1320,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3300⟩,⟨⟨(R Z670 u69 69),Z4132,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,Z2389,Z3569⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2591 114) u122 122),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1791,(R u56 Z2652 56)⟩,⟨⟨Z289,(R Z3978 u124 124),Z289,Z289⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z507 u76 76),Z4060,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R u101 Z2310 101),Z3372⟩,⟨⟨Z721,Z4167,Z721,Z721⟩,Z1572,Z2420,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,(R (R u36 Z1842 36) u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3999,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 Z1195 56),(R (R Z2058 u100 100) u120 120),Z3188⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,(R u85 Z1493 85),Z2348,Z3452⟩,⟨Z757,Z1597,Z2462,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u37 Z1907 37),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z411 1),Z4020,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1233 u120 120),Z2152,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,Z1527,Z2371,Z3514⟩,⟨Z813,(R u92 Z1639 92),Z2485,Z3752⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3958 u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u12 Z470 12),Z4040,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1339 u122 122),Z2201,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z692 u16 16),(R Z4138 u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1547,Z2394,Z3575⟩,⟨Z897,(R u36 Z1725 36),Z2613,Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,Z957,Z1811,Z2656⟩,⟨⟨Z300,Z3982,Z300,Z300⟩,(R u85 Z1166 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z516 12),Z4066,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1447,Z2325,Z3394⟩,⟨Z737,Z1582,Z2426,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),(R u37 Z1875 37),(R u56 Z2767 56)⟩,⟨⟨(R Z379 u16 16),Z4006,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 Z1201 56),(R u121 Z2093 121),Z3199⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,Z1503,Z2354,Z3467⟩,⟨Z767,Z1601,Z2472,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),Z2832⟩,⟨⟨(R u65 Z440 65),Z4025,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),Z2161,Z3257⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,Z1533,Z2375,Z3522⟩,⟨Z823,(R u92 Z1650 92),(R u114 Z2573 114),Z3758⟩⟩,⟨⟨⟨Z173,Z3962,Z173,Z173⟩,(R u85 Z1110 85),(R u37 Z1971 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u12 Z474 12),Z4045,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2219 u123 123),Z3319⟩,⟨⟨Z698,Z4149,Z698,Z698⟩,Z1556,Z2401,Z3601⟩,⟨Z920,Z1756,(R Z2619 u59 59),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z927 114),(R u36 Z1770 36),Z2639⟩,⟨⟨Z247,Z3967,Z247,Z247⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,(R u92 Z1373 92),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3327⟩,⟨⟨Z705,(R Z4157 u124 124),Z705,Z705⟩,Z1561,Z2412,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u36 Z1819 36),(R u36 Z2667 36)⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,(R u85 Z1171 85),(R u56 Z2025 56),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z521 12),Z4073,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1478 85),Z2339,Z3427⟩,⟨(R Z748 u16 16),Z1587,Z2435,Z3653⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3904,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1033 92),(R u101 Z1891 101),(R u114 Z2798 114)⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1216,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4098 u124 124),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1513,Z2362,Z3500⟩,⟨Z775,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2477,Z3722⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R Z2853 u120 120)⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R Z2169 u122 122),(R Z3263 u123 123)⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1540,Z2386,Z3547⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R u114 Z2586 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u36 Z1775 36),(R Z2645 u123 123)⟩,⟨⟨Z286,Z3972,Z286,Z286⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,(R u92 Z1422 92),(R u37 Z2278 37),Z3337⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,Z1566,Z2416,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u36 Z1834 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z345,Z3996,Z345,Z345⟩,(R u56 Z1189 56),(R u56 Z2031 56),Z3178⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,(R u85 Z1487 85),Z2343,Z3436⟩,⟨Z754,Z1592,(R (R Z2459 u16 16) u64 64),Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56)⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1225,(R u58 Z2136 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4102,Z618,Z618⟩,Z1517,Z2368,Z3508⟩,⟨Z807,Z1635,Z2482,Z3746⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3954,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u56 Z2869 56)⟩,⟨⟨(R u12 Z460 12),Z4036,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1325 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3306⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,Z1544,Z2390,Z3570⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2592 114) u122 122),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,Z1808,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z290,Z3979,Z290,Z290⟩,(R u85 Z1157 85),Z2009,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z512,(R Z4062 u124 124),Z512,Z512⟩,(R (R u92 (R Z1444 u76 76) 92) u124 124),(R u101 Z2316 101),Z3378⟩,⟨Z722,Z1573,Z2421,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R (R u36 Z1843 36) u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4000,Z353,Z353⟩,(R u56 Z1197 56),(R (R Z2060 u100 100) u120 120),Z3192⟩,⟨⟨Z555,Z4084,Z555,Z555⟩,Z1496,Z2350,Z3456⟩,⟨Z762,Z1598,Z2466,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z417 1),Z4021,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1234 u120 120),Z2154,Z3245⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,Z1529,Z2372,Z3515⟩,⟨Z817,(R u92 Z1643 92),Z2486,Z3753⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3959,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u12 Z471 12),Z4041,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1341,Z2205,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z693 u16 16),Z4139,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1550,Z2395,Z3577⟩,⟨(R Z906 u50 50),(R u36 Z1727 36),(R (R Z2615 u49 49) u59 59),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,Z959,(R Z1812 u100 100),(R u36 Z2657 36)⟩,⟨⟨(R Z323 u5 5),Z3983,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1167 85),(R u56 Z2019 56),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z517 12),Z4068,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u21 Z1449 21),Z2329,Z3395⟩,⟨Z743,Z1583,Z2427,Z3645⟩⟩,⟨⟨⟨Z87,Z3900,Z87,Z87⟩,(R Z1014 u28 28),(R u37 Z1879 37),(R u56 Z2768 56)⟩,⟨⟨Z384,Z4007,Z384,Z384⟩,(R u56 Z1202 56),(R u121 Z2096 121),Z3204⟩,⟨⟨(R Z559 u76 76),Z4090,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1504,Z2355,Z3488⟩,⟨Z771,Z1603,Z2473,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u101 Z1932 101),Z2849⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1274 121),(R Z2164 u122 122),(R Z3258 u123 123)⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,Z1536,Z2377,Z3524⟩,⟨(R Z826 u76 76),(R u92 Z1651 92),(R u114 Z2577 114),Z3759⟩⟩,⟨⟨⟨Z179,Z3963,Z179,Z179⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u12 Z475 12),(R Z4047 u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2220 u123 123),Z3321⟩,⟨⟨Z699,(R Z4151 u124 124),Z699,Z699⟩,Z1557,Z2406,Z3602⟩,⟨Z921,(R u114 Z1757 114),Z2626,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z929 114),(R u36 Z1771 36),(R Z2641 u123 123)⟩,⟨⟨(R Z270 u5 5),Z3968,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,(R u92 Z1375 92),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3328⟩,⟨⟨Z706,Z4158,Z706,Z706⟩,Z1562,Z2413,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u36 Z1822 36),(R u114 Z2677 114)⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,Z1180,(R u56 (R u36 Z2028 36) 56),Z3155⟩,⟨⟨(R u12 Z522 12),Z4074,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1481 85),Z2340,Z3432⟩,⟨(R Z749 u16 16),Z1588,Z2437,Z3654⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3905,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1035 92),(R u101 Z1894 101),Z2799⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,Z1219,Z2112,(R Z3210 u122 122)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4099,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1514,Z2365,Z3501⟩,⟨Z776,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2478,Z3724⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3950,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R Z2854 u120 120)⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,Z2170,Z3293⟩,⟨⟨(R Z668 u69 69),(R Z4130 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1541,Z2387,Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2588 114) u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,Z1782,(R Z2646 u123 123)⟩,⟨⟨Z287,Z3974,Z287,Z287⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z505,Z4058,Z505,Z505⟩,(R u92 Z1425 92),(R u37 Z2285 37),Z3339⟩,⟨⟨Z719,(R Z4165 u124 124),Z719,Z719⟩,Z1569,Z2417,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R (R u36 Z1839 36) u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z3997,Z346,Z346⟩,(R u56 Z1191 56),Z2046,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z550,Z4081,Z550,Z550⟩,(R u85 Z1488 85),Z2344,Z3437⟩,⟨Z755,Z1595,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z1905,(R u56 Z2812 56)⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,(R Z1230 u120 120),(R u58 Z2137 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z645,Z4114,Z645,Z645⟩,Z1520,Z2369,Z3510⟩,⟨Z811,(R u92 Z1637 92),Z2483,Z3747⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3955,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1104 85),Z1957,(R u56 Z2872 56)⟩,⟨⟨(R u12 Z462 12),Z4037,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1326 92),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z689,Z4135,Z689,Z689⟩,Z1545,Z2391,Z3572⟩,⟨Z883,Z1712,(R (R u114 Z2593 114) u122 122),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1809,(R u56 Z2654 56)⟩,⟨⟨(R Z296 u69 69),Z3980,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),Z2011,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u12 Z513 12),Z4063,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R u92 (R Z1445 u76 76) 92) u124 124),(R u101 Z2320 101),Z3388⟩,⟨Z723,Z1579,Z2424,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R (R u36 Z1844 36) u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z372,Z4003,Z372,Z372⟩,Z1199,(R (R Z2062 u100 100) u120 120),Z3193⟩,⟨⟨Z556,Z4085,Z556,Z556⟩,Z1500,Z2351,Z3458⟩,⟨Z763,Z1599,Z2467,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R u37 Z1910 37),Z2823⟩,⟨⟨(R u65 Z434 65),Z4023,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),Z2156,Z3251⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,Z1530,Z2373,Z3517⟩,⟨Z818,(R u92 Z1644 92),Z2487,Z3754⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3960,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u56 Z2882 56)⟩,⟨⟨(R u12 Z472 12),Z4043,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1358,Z2214,Z3317⟩,⟨⟨(R Z694 u16 16),Z4140,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1553,Z2399,Z3578⟩,⟨(R Z907 u50 50),(R Z1737 u50 50),(R (R Z2616 u49 49) u59 59),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R Z1813 u100 100),(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,(R u85 Z1168 85),Z2020,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z518 12),Z4069,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1455 21),Z2330,Z3399⟩,⟨(R Z745 u16 16),Z1584,Z2428,Z3649⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),(R Z2778 u50 50)⟩,⟨⟨Z395,Z4008,Z395,Z395⟩,Z1203,(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨⟨(R Z560 u76 76),Z4092,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1506,Z2356,Z3491⟩,⟨Z772,Z1606,Z2474,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2850⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),(R Z2166 u122 122),(R Z3259 u123 123)⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,Z1537,Z2382,Z3525⟩,⟨(R Z829 u76 76),Z1656,(R u114 Z2579 114),Z3760⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3964,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1112 85),Z1983,(R u121 Z2939 121)⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,(R (R Z1366 u28 28) u59 59),(R Z2221 u123 123),Z3322⟩,⟨⟨Z700,Z4152,Z700,Z700⟩,Z1558,Z2408,Z3610⟩,⟨(R u114 Z922 114),(R u114 Z1758 114),Z2627,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,(R u36 Z1773 36),(R Z2642 u123 123)⟩,⟨⟨Z284,Z3970,Z284,Z284⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z502,Z4054,Z502,Z502⟩,(R Z1393 u123 123),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3333⟩,⟨⟨Z709,Z4159,Z709,Z709⟩,Z1563,Z2414,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u36 Z1825 36),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨⟨Z336,Z3991,Z336,Z336⟩,Z1182,(R u36 Z2029 36),Z3158⟩,⟨⟨Z530,(R Z4076 u124 124),Z530,Z530⟩,(R u85 Z1482 85),Z2341,Z3433⟩,⟨Z751,Z1589,(R (R Z2456 u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u101 Z1895 101),(R Z2803 u120 120)⟩,⟨⟨Z403,Z4015,Z403,Z403⟩,Z1220,Z2117,Z3211⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4100,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1515,Z2366,Z3505⟩,⟨Z805,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2479,Z3742⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3951,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R Z2855 u120 120)⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,(R (R Z1309 u25 25) u28 28),Z2188,Z3294⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1542,Z2388,Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2589 114) u122 122),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,Z1785,Z2647⟩,⟨⟨Z288,Z3976,Z288,Z288⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z506 u76 76),Z4059,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1431 92),(R u101 Z2304 101),Z3341⟩,⟨⟨Z720,(R Z4166 u124 124),Z720,Z720⟩,Z1571,Z2418,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,Z982,(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3998,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,Z2052,Z3187⟩,⟨⟨Z551,Z4082,Z551,Z551⟩,(R u85 Z1490 85),Z2345,Z3439⟩,⟨Z756,Z1596,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3915 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z408 1),Z4019,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1231 u120 120),(R (R Z2139 u41 41) u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z647,Z4115,Z647,Z647⟩,Z1525,Z2370,Z3512⟩,⟨Z812,(R u92 Z1638 92),Z2484,Z3749⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3956,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1105 85),Z1958,(R u56 Z2875 56)⟩,⟨⟨(R u12 Z463 12),Z4039,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u92 Z1328 92),(R (R Z2195 u44 44) u59 59),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z690,Z4136,Z690,Z690⟩,Z1546,Z2392,Z3574⟩,⟨Z894,(R u36 Z1723 36),Z2594,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,Z1810,(R u36 Z2655 36)⟩,⟨⟨(R Z298 u69 69),Z3981,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u36 Z2016 36),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u12 Z515 12),Z4064,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R u92 (R Z1446 u76 76) 92) u124 124),(R u101 Z2322 101),Z3390⟩,⟨Z724,Z1580,Z2425,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),(R u37 Z1873 37),Z2753⟩,⟨⟨(R Z378 u16 16),Z4004,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u56 Z1200 56),(R (R Z2063 u100 100) u120 120),Z3198⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,Z1501,Z2352,Z3460⟩,⟨Z764,Z1600,Z2469,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u37 Z1911 37),Z2826⟩,⟨⟨(R u65 Z437 65),Z4024,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),Z2158,Z3252⟩,⟨⟨Z654,(R Z4121 u124 124),Z654,Z654⟩,Z1532,Z2374,Z3521⟩,⟨Z819,Z1646,(R u121 (R u114 Z2516 114) 121),Z3756⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3961,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u12 Z473 12),Z4044,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2217 u123 123),Z3318⟩,⟨⟨(R Z695 u16 16),Z4148,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1554,Z2400,Z3579⟩,⟨(R Z908 u50 50),(R u114 Z1755 114),(R (R Z2618 u49 49) u59 59),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R Z1814 u100 100),(R u56 Z2665 56)⟩,⟨⟨Z332,Z3985,Z332,Z332⟩,(R u85 Z1169 85),(R u36 Z2022 36),(R u121 Z3143 121)⟩,⟨⟨(R u12 Z519 12),Z4070,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1461 21),Z2332,Z3415⟩,⟨(R Z746 u16 16),Z1585,Z2430,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3902,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1029 92),(R u101 Z1889 101),(R u114 Z2796 114)⟩,⟨⟨Z396,(R Z4011 u124 124),Z396,Z396⟩,Z1213,(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z567 12),Z4093,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1511,Z2358,Z3495⟩,⟨Z773,(R (R Z1627 u16 16) u28 28),Z2475,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 Z1935 101),Z2851⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1280 121),(R Z2167 u122 122),(R Z3260 u123 123)⟩,⟨⟨Z663,Z4126,Z663,Z663⟩,Z1538,Z2383,Z3528⟩,⟨Z830,Z1659,(R u114 Z2580 114),Z3761⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3965,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1128,(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,(R u92 Z1370 92),(R Z2222 u123 123),Z3323⟩,⟨⟨Z701,Z4153,Z701,Z701⟩,Z1559,Z2409,Z3612⟩,⟨(R u114 Z924 114),(R Z1760 u100 100),Z2630,Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
