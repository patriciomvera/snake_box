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
private def s2614025 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738221977645) (lf 9445746396616225063072) (lf 98966650126366)) (node (lf 3556941843) (lf 5839118407) (lf 1657385143260282928) (lf 14362787926)) (node (lf 123708011454609) (lf 123709085556881) (lf 3416479) (lf 123708011454609)) (node (lf 3288719399) (lf 139103322218715) (lf 3359063) (lf 3288719399))) (node (node (lf 4630814725) (lf 9298023808194401632412) (lf 131407277777095) (lf 1491107)) (node (lf 810733704834072708) (lf 745549) (lf 17114833147) (lf 14227767363)) (node (lf 99517413499013) (lf 972894631594852500) (lf 3522841) (lf 99517413499013)) (node (lf 4362477615) (lf 8265136760400524181660) (lf 3359079) (lf 4362477615))) (node (node (lf 13356032135) (lf 105015642808479) (lf 15638257833) (lf 16912769148)) (node (lf 18790662164) (lf 14832738501) (lf 69826438225983) (lf 15772319828)) (node (lf 8486322021408760414342) (lf 999917878962176198) (lf 3162411) (lf 8486322021408760414342)) (node (lf 1482805) (lf 140202833862875) (lf 3359103) (lf 1482805))) (node (node (lf 10035389090457605750792) (lf 1597507) (lf 1135037413930401964) (lf 12215287860)) (node (lf 10551960982613777399822) (lf 14966972615) (lf 17249067201) (lf 138553901154406)) (node (lf 1925295) (lf 14967070875) (lf 3547567) (lf 1925295)) (node (lf 1581239) (lf 8265145767599913156766) (lf 10940022812) (lf 1581239)))) (node (node (node (lf 1597573) (lf 68723839311917) (lf 15637979301) (lf 116558836432926)) (node (lf 5704491029) (lf 127008023109831) (lf 2056403) (lf 1925302)) (node (lf 303139) (lf 123159329734800) (lf 3547567) (lf 303139)) (node (lf 11879702695) (lf 139103053766813) (lf 3539287) (lf 11879702695))) (node (node (lf 13221601413) (lf 69823350956063) (lf 1071984270166999238) (lf 1597603)) (node (lf 5838659591) (lf 1794253) (lf 17114816699) (lf 15033172035)) (node (lf 1368103) (lf 52232641372183) (lf 3522847) (lf 1368103)) (node (lf 35737416572945) (lf 53332690034775) (lf 3342701) (lf 35737416572945))) (node (node (lf 2751537157) (lf 7084410014100092207262) (lf 1941739) (lf 12215189544)) (node (lf 10404369013426366930962) (lf 15906480269) (lf 1720444884026638398) (lf 126458199326806)) (node (lf 10920940888539839889416) (lf 999917328870719638) (lf 3326251) (lf 10920940888539839889416)) (node (lf 12148170917) (lf 123710025162911) (lf 3506559) (lf 12148170917))) (node (node (lf 7674638256168252850312) (lf 1630403) (lf 8523735087) (lf 116560312827956)) (node (lf 7010483411371519295630) (lf 16040714383) (lf 17248821441) (lf 17046683755)) (node (lf 1417261) (lf 68725987057755) (lf 3375433) (lf 1417261)) (node (lf 1581225) (lf 1585320401457348688) (lf 105563585773596) (lf 1581225)))) (node (node (node (lf 1335443) (lf 139100906021021) (lf 127558517031076) (lf 15771877406)) (node (lf 83418980840616371454885892) (lf 963883583311200390) (lf 1728691) (lf 13087801408)) (node (lf 1466531) (lf 14698602707) (lf 3277077) (lf 1466531)) (node (lf 11745419407) (lf 139103322218701) (lf 3318163) (lf 11745419407))) (node (node (lf 1543577607) (lf 106115691372703) (lf 1071983720075411622) (lf 14362632278)) (node (lf 118209782145171) (lf 1053962173398220994) (lf 141304224768237) (lf 16912449603)) (node (lf 127005338443943) (lf 1540282755446259734) (lf 3211559) (lf 127005338443943)) (node (lf 106114751783057) (lf 53332690001951) (lf 3457393) (lf 106114751783057))) (node (node (lf 335881) (lf 175926223028284) (lf 1941613) (lf 116559507521576)) (node (lf 837756402579759250) (lf 6375989319) (lf 1153061709118554302) (lf 139652339056726)) (node (lf 385069) (lf 15101272277) (lf 3522869) (lf 385069)) (node (lf 12819292339) (lf 140202699612375) (lf 98965710602256) (lf 12819292339))) (node (node (lf 10134659219) (lf 5704884293) (lf 140203773452463) (lf 12080472116)) (node (lf 8191210140077751713934) (lf 6510223439) (lf 3195139) (lf 8191210140077751713934)) (node (lf 4094009381) (lf 53332555767837) (lf 3539273) (lf 4094009381)) (node (lf 12685107355) (lf 193520556802128) (lf 117658213859356) (lf 12685107355)))) (node (node (node (lf 1409359877) (lf 139100905971885) (lf 1612349146718330950) (lf 11275624488)) (node (lf 99516339626117) (lf 1477224662940811272) (lf 696373) (lf 126456722931776)) (node (lf 29139809902597) (lf 51132995510293) (lf 3408153) (lf 29139809902597)) (node (lf 8781505959783715618958) (lf 121510330736797) (lf 3473761) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 140200686117023) (lf 7047274537) (lf 15436374118)) (node (lf 118209782145159) (lf 6241755205) (lf 1153060609606910140) (lf 117661971955796)) (node (lf 127005338427527) (lf 122610110881991) (lf 3424553) (lf 127005338427527)) (node (lf 12550856883) (lf 69825364418639) (lf 3252619) (lf 12550856883))) (node (node (lf 87420906365063) (lf 12953575585) (lf 16980484301) (lf 11275165736)) (node (lf 88521223397525) (lf 14027448519) (lf 17249067261) (lf 138553498501216)) (node (lf 1532077) (lf 14832853203) (lf 3440961) (lf 1532077)) (node (lf 12819292311) (lf 122609976598687) (lf 123154966773776) (lf 12819292311))) (node (node (lf 12013723795) (lf 13758931077) (lf 1144045712696787118) (lf 12886392896)) (node (lf 123705863954577) (lf 794705) (lf 3260675) (lf 123705863954577)) (node (lf 12684992677) (lf 105181121531399715726983196) (lf 3293515) (lf 12684992677)) (node (lf 1548349) (lf 8302034753247350751392) (lf 139648446742556) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 1892579) (lf 12215107614)) (node (lf 5704425491) (lf 6912925767) (lf 1657385142991847472) (lf 15033876576)) (node (lf 1008911880453079196) (lf 123159329751244) (lf 3449251) (lf 1008911880453079196)) (node (lf 4228259887) (lf 123709890977949) (lf 3424599) (lf 4228259887))) (node (node (lf 11074084997) (lf 1564735) (lf 128108608413863) (lf 12885426211)) (node (lf 1237015) (lf 12175328519692063703106) (lf 16980599003) (lf 14228676692)) (node (lf 12148121765) (lf 990909030104334484) (lf 3326235) (lf 12148121765)) (node (lf 35737416605737) (lf 9298167940976811278492) (lf 3506535) (lf 35737416605737))) (node (node (lf 1122313) (lf 140200551833775) (lf 1908905) (lf 17046683683)) (node (lf 153933104447496) (lf 15906480325) (lf 210015244632158) (lf 138552693194836)) (node (lf 1384489) (lf 999917878962176150) (lf 3195179) (lf 1384489)) (node (lf 33538661720085) (lf 123710025195679) (lf 3383707) (lf 33538661720085))) (node (node (lf 114909770817679) (lf 565315) (lf 1957999) (lf 105565196386356)) (node (lf 10551960982613777367054) (lf 16040714439) (lf 17249050849) (lf 139653412798566)) (node (lf 1532067) (lf 9224371956933029675162) (lf 3178821) (lf 1532067)) (node (lf 1499305) (lf 9371954918371161129118) (lf 92369446043676) (lf 1499305)))) (node (node (node (lf 1204359) (lf 68723839311901) (lf 15906414757) (lf 117658348077086)) (node (lf 3556941829) (lf 118211393151111) (lf 2056371) (lf 16912924796)) (node (lf 319523) (lf 14430150867) (lf 3383707) (lf 319523)) (node (lf 11879702671) (lf 123709890928845) (lf 3277149) (lf 11879702671))) (node (node (lf 11074183301) (lf 69823216705567) (lf 1071984270166999206) (lf 14227767331)) (node (lf 10256777031044682629126) (lf 1695939) (lf 9372081034554964132026) (lf 15033983072)) (node (lf 56628003282983) (lf 188022797295686) (lf 3178789) (lf 56628003282983)) (node (lf 4362477609) (lf 69825498701915) (lf 3285391) (lf 4362477609))) (node (node (lf 73733) (lf 9371810785588751548590) (lf 1958123) (lf 105564391079976)) (node (lf 87421711769747) (lf 5436465223) (lf 141304358985967) (lf 14362173526)) (node (lf 10920940892388331929608) (lf 123709622509781) (lf 3391797) (lf 10920940892388331929608)) (node (lf 12685058213) (lf 140202833862863) (lf 3539327) (lf 12685058213))) (node (node (lf 7674638256168252833928) (lf 1728707) (lf 69826438291535) (lf 117659824472116)) (node (lf 8191075032088930599054) (lf 1712209) (lf 1157564759124213952) (lf 17047576702)) (node (lf 3288703013) (lf 53332555816989) (lf 3424585) (lf 3288703013)) (node (lf 105565331554472) (lf 193520556818524) (lf 10469531676) (lf 105565331554472)))) (node (node (node (lf 1597587) (lf 139101174472877) (lf 129757540286628) (lf 138549069316126)) (node (lf 99516339626131) (lf 1035941177349128326) (lf 137454121795762) (lf 116561118134336)) (node (lf 1859747) (lf 14430134419) (lf 3211543) (lf 1859747)) (node (lf 16040452263) (lf 123709890863261) (lf 3375457) (lf 16040452263))) (node (node (lf 2617434119) (lf 140200686117047) (lf 1908841) (lf 15033172003)) (node (lf 100615985488007) (lf 1679437) (lf 141304224768221) (lf 16913031292)) (node (lf 127005875314855) (lf 1540282755446259734) (lf 3309863) (lf 127005875314855)) (node (lf 864788446912544936) (lf 69825498701903) (lf 3482023) (lf 864788446912544936))) (node (node (lf 92368171745412) (lf 1441187619047702576) (lf 8389501005) (lf 117659019165736)) (node (lf 1286173) (lf 5302181903) (lf 1153061709118423230) (lf 126458870415456)) (node (lf 10994736881380318609442) (lf 123159866687700) (lf 3350935) (lf 10994736881380318609442)) (node (lf 12282388647) (lf 122610245099679) (lf 12214992912) (lf 12282388647))) (node (node (lf 10403094675) (lf 5704818693) (lf 131407143362735) (lf 15772057652)) (node (lf 88521357631633) (lf 6510223437) (lf 3219847) (lf 88521357631633)) (node (lf 7315234853) (lf 68725987057741) (lf 3195211) (lf 7315234853)) (node (lf 12819325107) (lf 123709890961617) (lf 123155772080156) (lf 12819325107)))) (node (node (node (lf 2483101701) (lf 139100905971869) (lf 1612349146718330918) (lf 12080021539)) (node (lf 117108525670533) (lf 1477237857080344584) (lf 2105577) (lf 15772155968)) (node (lf 10773132750418740527108) (lf 1531274456545656852) (lf 3424537) (lf 10773132750418740527108)) (node (lf 1450033) (lf 139103053717661) (lf 3490145) (lf 1450033))) (node (node (lf 13355835527) (lf 105015911309471) (lf 860201) (lf 1925155)) (node (lf 819742003734659206) (lf 14027432133) (lf 1153060609606779068) (lf 123159530176596)) (node (lf 127005875298439) (lf 119311441649815) (lf 3457321) (lf 127005875298439)) (node (lf 12282388627) (lf 69825364418591) (lf 3449251) (lf 12282388627))) (node (node (lf 96217938927759) (lf 12953559201) (lf 16980484269) (lf 15771959336)) (node (lf 103914654638235) (lf 14966989007) (lf 141304359002337) (lf 139653010145376)) (node (lf 1925293) (lf 16846135515) (lf 3473729) (lf 1925293)) (node (lf 12282290327) (lf 140202699579551) (lf 138548129792016) (lf 12282290327))) (node (node (lf 7748434236364146507923) (lf 14295801989) (lf 1657385143260479568) (lf 1491011)) (node (lf 106113677893777) (lf 663569) (lf 3293443) (lf 106113677893777)) (node (lf 11611185293) (lf 105181121517887267174711324) (lf 3342667) (lf 11611185293)) (node (lf 35738222026805) (lf 9445746397716005191840) (lf 10603487262) (lf 35738222026805))))) (node (node (node (node (lf 1204357) (lf 68723839311925) (lf 15906709701) (lf 105563719991326)) (node (lf 1946329093) (lf 5839052807) (lf 1657384043480219696) (lf 15436529766)) (node (lf 1008911880453062800) (lf 114912791199888) (lf 3482023) (lf 1008911880453062800)) (node (lf 3288719375) (lf 139103053766869) (lf 3473751) (lf 3288719375))) (node (node (lf 13221568645) (lf 69823350956091) (lf 127008828350631) (lf 12886237248)) (node (lf 5838659603) (lf 1695949) (lf 16980598971) (lf 14362001475)) (node (lf 11611185285) (lf 990910679573102740) (lf 3391773) (lf 11611185285)) (node (lf 3288703017) (lf 9298154428528259072156) (lf 3539303) (lf 3288703017))) (node (node (lf 2751537159) (lf 140200551833759) (lf 893035) (lf 17046986878)) (node (lf 18790662152) (lf 13758931085) (lf 210015244632126) (lf 139652204838996)) (node (lf 10920688686960707141640) (lf 972895731106496662) (lf 3244331) (lf 10920688686960707141640)) (node (lf 1387141674136010772) (lf 123710025162959) (lf 3441023) (lf 1387141674136010772))) (node (node (lf 7674638247921714299016) (lf 581699) (lf 8523735143) (lf 12080144436)) (node (lf 88521357615255) (lf 13893165199) (lf 17249050817) (lf 16912449643)) (node (lf 1925307) (lf 1810525) (lf 3227973) (lf 1925307)) (node (lf 1581237) (lf 1843297) (lf 98966515908636) (lf 1581237)))) (node (node (node (lf 1335431) (lf 139101174472891) (lf 129757943185604) (lf 123155906297886)) (node (lf 5704425477) (lf 127007486173319) (lf 1859795) (lf 17047142526)) (node (lf 1351843) (lf 14698586323) (lf 3178765) (lf 1351843)) (node (lf 16040468655) (lf 139103322218709) (lf 3342685) (lf 16040468655))) (node (node (lf 13221666949) (lf 69823216607263) (lf 1044962122311188646) (lf 14228414548)) (node (lf 100615985488019) (lf 1794255) (lf 2072701) (lf 15435874371)) (node (lf 56627600613383) (lf 188022797295638) (lf 3227941) (lf 56627600613383)) (node (lf 3288670225) (lf 53332690001999) (lf 3375473) (lf 3288670225))) (node (node (lf 2751602697) (lf 1581121) (lf 1925347) (lf 11274838056)) (node (lf 102815008792731) (lf 6376005711) (lf 141304358887647) (lf 15772336214)) (node (lf 10920940892388331913224) (lf 14564384981) (lf 3473717) (lf 10920940892388331913224)) (node (lf 12685058197) (lf 123710025097375) (lf 86871082516496) (lf 12685058197))) (node (node (lf 1543675923) (lf 1859779) (lf 69826438291503) (lf 123157382692916)) (node (lf 8191210140627843104918) (lf 6510223439) (lf 3162371) (lf 139654889193596)) (node (lf 4094042157) (lf 53332555767885) (lf 3457353) (lf 4094042157)) (node (lf 4228341787) (lf 1585320401457348688) (lf 13087506460) (lf 4228341787)))) (node (node (node (lf 873787397950718084) (lf 139101174472861) (lf 1892455) (lf 139648580960286)) (node (lf 117108525670547) (lf 5436399685) (lf 1024085) (lf 117660629778496)) (node (lf 1351717) (lf 8043744303020015894674) (lf 3277079) (lf 1351717)) (node (lf 16040583343) (lf 139103322218653) (lf 3408225) (lf 16040583343))) (node (node (lf 4765048839) (lf 106115691307167) (lf 860263) (lf 15033720928)) (node (lf 118208171532423) (lf 5436448837) (lf 141304224653533) (lf 17046683715)) (node (lf 127004935774343) (lf 122610110882003) (lf 3375401) (lf 127004935774343)) (node (lf 12550840499) (lf 69825498701855) (lf 3506545) (lf 12550840499))) (node (node (lf 9887797121270329483268) (lf 175926223028272) (lf 8389500973) (lf 123156577386536)) (node (lf 10478020865789331144716) (lf 7449862223) (lf 1153061708313116862) (lf 15033262176)) (node (lf 1433773) (lf 1794139) (lf 3375425) (lf 1433773)) (node (lf 12282388631) (lf 140202699612319) (lf 105562780467216) (lf 12282388631))) (node (node (lf 12013707411) (lf 11953868503918561476612) (lf 140203773255855) (lf 138550545711156)) (node (lf 106113677910173) (lf 663629) (lf 3227907) (lf 106113677910173)) (node (lf 11879686309) (lf 53332555702301) (lf 3244363) (lf 11879686309)) (node (lf 12819325083) (lf 141302345474257) (lf 126454307012636) (lf 12819325083)))) (node (node (node (lf 2483200005) (lf 139100905906333) (lf 1612345848116068390) (lf 12080930868)) (node (lf 117110136348821) (lf 1477237857751449608) (lf 2105561) (lf 138551351017536)) (node (lf 11611218085) (lf 990910679573217476) (lf 3473689) (lf 11611218085)) (node (lf 35737416622121) (lf 139103053652125) (lf 3514795) (lf 35737416622121))) (node (node (lf 11208417415) (lf 140200551866551) (lf 1908967) (lf 1925283)) (node (lf 1543675913) (lf 14832771277) (lf 1153060608667254972) (lf 126458065109076)) (node (lf 6715398561535624495238) (lf 122609976631495) (lf 3506473) (lf 6715398561535624495238)) (node (lf 12550824083) (lf 105784551419033653416149022) (lf 3219847) (lf 12550824083))) (node (node (lf 113810124955783) (lf 106115557105825) (lf 15906480301) (lf 138549740404776)) (node (lf 103914654638229) (lf 16040730831) (lf 141304359002305) (lf 15435915366)) (node (lf 1433763) (lf 14832853147) (lf 3506497) (lf 1433763)) (node (lf 855784546461073558) (lf 140202699514015) (lf 86871887822876) (lf 855784546461073558))) (node (node (lf 1220629) (lf 954875284410613892) (lf 1657385143260479536) (lf 1597622)) (node (lf 123705863938193) (lf 6510223377) (lf 3326211) (lf 123705863938193)) (node (lf 15906218149) (lf 105181121531399715324264476) (lf 3359055) (lf 15906218149)) (node (lf 35738222026781) (lf 9445746397716005126304) (lf 10940039198) (lf 35738222026781))))) (node (node (node (node (lf 1335429) (lf 35738221912093) (lf 15906709669) (lf 13087522846)) (node (lf 3557007381) (lf 6912794631) (lf 2056419) (lf 1491051)) (node (lf 1335331) (lf 123159329751184) (lf 3514795) (lf 1335331)) (node (lf 7449485359) (lf 121510733455517) (lf 3490135) (lf 7449485359))) (node (node (lf 11074117765) (lf 69823350956079) (lf 131407143297191) (lf 1335363)) (node (lf 5838725143) (lf 1679555) (lf 17114816731) (lf 14362894422)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3522845) (lf 6641602578041397330052)) (node (lf 4362477613) (lf 1826911) (lf 3309933) (lf 4362477613))) (node (node (lf 73735) (lf 140200551768223) (lf 909419) (lf 98967321215016)) (node (lf 18790645768) (lf 15906611405) (lf 210015244501054) (lf 123159664394326)) (node (lf 10920940892388331929636) (lf 999917878962077846) (lf 3309867) (lf 10920940892388331929636)) (node (lf 12685058227) (lf 140202833862871) (lf 3473791) (lf 12685058227))) (node (node (lf 7674638256168252850316) (lf 1614019) (lf 8523735119) (lf 13087703092)) (node (lf 122606352326799) (lf 16040845519) (lf 141304224555201) (lf 16913358972)) (node (lf 1053944579064430754) (lf 53332555817045) (lf 3342661) (lf 1053944579064430754)) (node (lf 1482921) (lf 53332690051153) (lf 12215091228) (lf 1482921)))) (node (node (node (lf 1597575) (lf 139100906021045) (lf 129757943185572) (lf 126454441230366)) (node (lf 5704687637) (lf 127008023044231) (lf 1859763) (lf 12885450816)) (node (lf 1368227) (lf 14295916691) (lf 3522833) (lf 1368227)) (node (lf 12819226791) (lf 123709890928797) (lf 3211615) (lf 12819226791))) (node (node (lf 13221798021) (lf 140200686117051) (lf 1071984270166769830) (lf 14362001443)) (node (lf 118208171532435) (lf 1794243) (lf 68726792364093) (lf 15436636262)) (node (lf 10847144907794593103878) (lf 188022327394326) (lf 3309861) (lf 10847144907794593103878)) (node (lf 4362477585) (lf 69825498701911) (lf 3441009) (lf 4362477585))) (node (node (lf 139273) (lf 1441187619047702576) (lf 2056427) (lf 13087604776)) (node (lf 120407194837147) (lf 7449747535) (lf 1153061709118554334) (lf 138552827412566)) (node (lf 11342766245) (lf 15101272279) (lf 3506485) (lf 11342766245)) (node (lf 846776247694688404) (lf 140202833862815) (lf 92368640737296) (lf 846776247694688404))) (node (node (lf 1812127763) (lf 1613893) (lf 140203773452495) (lf 126455917625396)) (node (lf 8191210140627843072142) (lf 663631) (lf 3187075) (lf 8191210140627843072142)) (node (lf 7315267629) (lf 68725987057749) (lf 3490121) (lf 7315267629)) (node (lf 12819341499) (lf 193520556818512) (lf 116558702215196) (lf 12819341499)))) (node (node (node (lf 1089541) (lf 103915996946589) (lf 61029808136231) (lf 11274616867)) (node (lf 117110136283283) (lf 1477237857751449668) (lf 1024053) (lf 123158187999296)) (node (lf 29140078370853) (lf 1744981) (lf 3375385) (lf 29140078370853)) (node (lf 16040452239) (lf 139103053717709) (lf 3440993) (lf 16040452239))) (node (node (lf 9597689991) (lf 140200686117039) (lf 7047274537) (lf 15435874339)) (node (lf 118209782210711) (lf 6241787981) (lf 1153060609606910172) (lf 17047249022)) (node (lf 127005875364007) (lf 119311441748167) (lf 3408169) (lf 127005875364007)) (node (lf 12148170899) (lf 69825364451415) (lf 3539313) (lf 12148170899))) (node (node (lf 1171471) (lf 175926223011888) (lf 13429788191944845393964) (lf 126455112319016)) (node (lf 10478164998020038606868) (lf 100949364644900102929432590) (lf 1148555359906676926) (lf 15772418144)) (node (lf 1417379) (lf 14967087323) (lf 3408193) (lf 1417379)) (node (lf 12819292327) (lf 140202699579599) (lf 116557896908816) (lf 12819292327))) (node (node (lf 10403111059) (lf 14295867589) (lf 1076488969238724782) (lf 139650057355316)) (node (lf 123705863954589) (lf 6510223437) (lf 3252619) (lf 123705863954589)) (node (lf 15906250925) (lf 68725987057693) (lf 3260747) (lf 15906250925)) (node (lf 16845856923) (lf 9445746397716005191888) (lf 138548935098396) (lf 16845856923)))) (node (node (node (lf 4630683653) (lf 7084401006900703232156) (lf 13208364209916567142438) (lf 1490979)) (node (lf 117110136283269) (lf 1477237857751433224) (lf 17181769944) (lf 139650862661696)) (node (lf 11342749829) (lf 990910679573217428) (lf 3490073) (lf 11342749829)) (node (lf 3288719401) (lf 9298167940976811344076) (lf 3539297) (lf 3288719401))) (node (node (lf 13355901063) (lf 140200551866527) (lf 15638257833) (lf 16912449571)) (node (lf 153933104447496) (lf 15906513101) (lf 2089087) (lf 14227955796)) (node (lf 8486285992611741450374) (lf 118211661586583) (lf 3522857) (lf 8486285992611741450374)) (node (lf 6863008549520194945170) (lf 123710025195735) (lf 3416479) (lf 6863008549520194945170))) (node (node (lf 927837191354310790) (lf 9445602264933595480224) (lf 139104127393965) (lf 139649252048936)) (node (lf 1302559) (lf 14027448463) (lf 17249067233) (lf 15772467302)) (node (lf 1532079) (lf 16846151899) (lf 3522881) (lf 1532079)) (node (lf 1499317) (lf 9371954918371161194702) (lf 10469269532) (lf 1499317))) (node (node (lf 1946329107) (lf 1630279) (lf 13577299093589848621104) (lf 14228570196)) (node (lf 123708011454621) (lf 123709085573265) (lf 3350935) (lf 123708011454621)) (node (lf 15906349229) (lf 123709890978005) (lf 3391829) (lf 15906349229)) (node (lf 68723839311931) (lf 9445746397715736690848) (lf 92369580261406) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a377c2830655 0xfac378c51b0b76 0x8bc11b81668de7 0x142c2c08330845f) (w 0xcc237ac0c50a2e 0xf5c1a046f78762 0x1bee2e185808df3 0x133a37ec4650989)) (q (w 0x1cc06846ff8912 0x1bec28b407381b2 0xf341e182b081b3 0xb404a80148e03) (w 0xc7a381c31d063e 0x12da382c4b70912 0x170c2e047078942 0x1bde05386f68e13))) (q (q (w 0x19dc385c4d90e0d 0x138c34b470d8cea 0x13a434e470f89ca 0x12ea387c70f0db2) (w 0x1a72388c4a109ba 0x1a7a389c4e109b2 0x1c4e38986ed09ca 0x12ea2b9c5bd0ae5)) (q (w 0x170c2c947158942 0xfbc38cc5c10e2f 0x1c7626c849e8e37 0x160238fc5bf0afd) (w 0x1c8619587178e2e 0x166a391c1330859 0x1c9e2ae87258b3a 0x1cae129872987de)))) (q (q (q (w 0x1cb62e4872507d9 0x12e2397c3c90685 0x170c2aa47318942 0x1cd62e185ac8e67) (w 0x16442bc47378b42 0x1ce60a982a30a8e 0xcaa39dc0970029 0x13fc2a442d385a6)) (q (w 0xc2c18f454982a6 0x1cfe10d84ba8e7b 0x9523a0c4a502cd 0xe6c18f47438446) (w 0xe1c1cc82b08e8b 0xfbc39382548e8f 0x1d2e2df854a8e93 0x170211ec23d02cd))) (q (q (w 0x1d3612a87338e66 0x16823a7c4910689 0x128c1b147518b86 0x1d561c482b08ea7) (w 0x17022a3c54702a5 0xe5439f45c18e6a 0xd5c16082b08e6b 0x1d6612280ee8eaf)) (q (w 0xcb23adc7330df9 0x1d762c9850b0b02 0x181c00a475f87de 0x57c0df46078bfa) (w 0x43c0f481e5027a 0x1d8e13d80148ec3 0x1cea3a3c7470e05 0x9ec190473b813e))))) (q (q (q (q (w 0xc843ab831e8ecb 0xaec15f840c8eaf 0x9dc18e47678606 0x1dae25982b10ed3) (w 0x14de2a585bf0a6d 0x95c29c85bb0ab1 0xb841b083de8edb 0xc7a074c0ef01d2)) (q (w 0x1d1a1b0c4930966 0x43c13482910616 0x16ec2c143df8082 0x171619585c50b07) (w 0x15aa3b7c22904a9 0x1dce2cb87718b76 0x1dde1f78775853a 0x11823bcc4a1099d))) (q (q (w 0x1dee206841102fa 0x14e210cc21902cd 0x83c10c477d8b76 0x86613d877a841f) (w 0xd8a3bfc3af0655 0x103a3c0c0cf0712 0x1294249478388b2 0x8740b341bd837a)) (q (w 0xe743aa47858422 0x1e1e38c84c68eab 0x1e2611483b507de 0x3bc07581f50495) (w 0x92e27f84fc81d7 0x13ac0df84a70925 0x1423081e902b2 0xac43bd831104fa)))) (q (q (q (w 0x6e424944fd83ce 0x161e2ce858689ff 0x1e2e0e481d303d5 0x124a3c6c1150821) (w 0x117c0b3478f8946 0x12ec25184a50562 0x1d563aa8785097a 0xfba3c8c26f0821)) (q (w 0x1c9c128479385f2 0xfc23cac3eb0e4f 0x1c5c1f5479785f2 0x1e6e19c849e8f33) (w 0x1e6c267479d89aa 0x1e7e1a6849e8f37 0x1e7c3d0c4970cd1 0x63c0eb813d03ce))) (q (q (w 0x1e8e020810f0f3a 0x4f40f384970cd5 0xb8426a818f03ae 0x43c13487a30522) (w 0x125c33047a38082 0x75c09e87a583ce 0xa4417084d5031e 0xc9c020810f04d2)) (q (w 0x1e8e21184270f46 0x1e8a3d3c1ab04a9 0x12a40b347a3892a 0x8143b6814a8f53) (w 0x19ac028843b0356 0x7840ef86530d2a 0x1db609486810266 0x1443d5c43b0eed)))))) (q (q (q (q (q (w 0xebc324827f05f2 0x1ebe28485708f5b 0x7843d8c7ad0d19 0xbe439083ee8f67) (w 0x1ed61d7827f0e43 0x16742b747b78eda 0xa743ddc53d0f73 0x6ac21d82f90296)) (q (w 0x1a7c3dfc0510f7b 0x1ecc3db865f0f83 0x1db63b6812904fe 0x1db63b681330f49) (w 0x14823d2c1330cfd 0x1ece06385218a12 0x144094827f0f79 0x1e943e1c6510f6f))) (q (q (w 0x1a4c0f287a08f4b 0x1db43cf87c58f4a 0x3123b6c7a30846 0x2242f247a38146) (w 0x13dc27a80008f8f 0x13de37980c689eb 0x312066c0cd01d9 0x12543b646f3809a)) (q (w 0x1f2605180c08edb 0xa623e5c5090a7d 0x59a3e6c3f10ee6 0x10ec14e47cf8262) (w 0x1f4e02887d185f2 0xfc2284c5090aa1 0xbe43e645518ee6 0x198a3e6c64b00a2)))) (q (q (q (w 0x1e423eac0510f7a 0xbe414b47d7822a 0x15162a281528fb3 0xa8a3edc0510535) (w 0x16cc2d845758aea 0x1f423eec5990b63 0xa5a2a8c2f90aa2 0x12843cd47df8ee6)) (q (w 0x59c22e840e8f37 0x129c254814f0562 0x63c0eb84cf027a 0x9a424f879d0672) (w 0x13f23f0c041021e 0x53c20784110586 0x1efc32e8133021e 0x1b9c37687e10e26))) (q (q (w 0x4a41f2827f04d2 0xa2421284270846 0x59c18981bc89fb 0x6f608f811d002a) (w 0x6d43f1c4990ced 0x59c15883110926 0x103c258845b08b2 0x1efc32f8131037a)) (q (w 0x9a438984d90dd6 0x104094810f04fe 0x13f414484250846 0x79c3f141bd862e) (w 0x152c2df85188fcb 0x1f040f287e28b7f 0x6f43cd87e50cbe 0x108c094827f09fa))))) (q (q (q (q (w 0x49a0dec317084e 0xb0425e81cb02f2 0x13f6206802f04fa 0x13f23c5c14f0f15) (w 0x13f60a78317021e 0x1e2c09380050ec1 0x128c24981d30392 0x11240be84590562)) (q (w 0x104087826909fa 0x108c24f8337029e 0x52227ec289084a 0x10ec3e885710f96) (w 0x1f523b0c64b00a2 0x1264323478b8932 0x4a40a781df0f16 0x1efc3b0478b84fe))) (q (q (w 0x192413f8761822a 0x13f4272814f0f16 0x8c02944fd8252 0xbe43c882988f17) (w 0x1e462d9856c8533 0x31c14c879b8a3a 0x1f0604787c68533 0x1f1e24984b1081d)) (q (w 0x198a3f1c79b018d 0x1e0c15847e58932 0x1fa624c86608fcf 0x19223f5c13303ce) (w 0xc6a3f6c6790f7e 0x165413785010afe 0xdc404483f10822 0x15fe17c87bf0bc6)))) (q (q (q (w 0x1f9a3f7c55904a9 0x1f1c32d82690622 0x9a409b875503a6 0x10942bf8289021e) (w 0x4a43df865b0846 0x4a413f87ed04fe 0x9fc09487ec8aff 0x14404782988eab)) (q (w 0x198a14cc27f0c96 0x15fc3aa829903be 0x1fac27e84250846 0x180407d80ee8533) (w 0xfbc06383b50f82 0x14f40a581ad0ba2 0x141428385970a3a 0x15ac2b6856f0a06))) (q (q (w 0x191c21d80510fa2 0x173a07dc2f90252 0x1f4227ec051009e 0x1924282c0510fc6) (w 0x6440c780fb011e 0xcec0f281e1027a 0xa64272849f0672 0x108c020810f04fe)) (q (w 0x3ee3f58495037a 0x14620dec45b081d 0x13b400042998e3e 0x126433a44ed89de) (w 0x15b60f0869c8a33 0x4cc2bfc65d0f7e 0x9fc24a80fb0d16 0x77c34540fb8252))))))) (q (q (q (q (q (q (w 0x14ee2d9853a8e3f 0x1c7c28c45b38a3a 0x1d5622787a88a33 0x19e23d4c4950a31) (w 0x1f923e3c7a909ca 0x1ea427287c703be 0x33e06782b08f8f 0x15643f1c5bb0a35)) (q (w 0x191a3f3c0c10fcb 0x9fc33081330f7e 0x1f406047eb8252 0x1e8a3f8c0a30fdb) (w 0x3cc03480e90086 0xfbc17582fd0ba6 0x160428585170b26 0x9fc1d7877f0c06))) (q (q (w 0x1e9a074c68d07ca 0x155434686490452 0x3a437b85810a16 0x4f40c8818f0312) (w 0x9fc0ef85e703ce 0x12643f58041021e 0x3ec3d484d90f8e 0xebc3cc877e81d3)) (q (w 0x1e8e0ef868c8f33 0x9fc07483710f32 0x13643e384990fd6 0x77c34040e98f52) (w 0x1f1c24c87eb01d2 0x128426840e981f6 0x3a41a9849e8f4f 0xf9418b80fb0846)))) (q (q (q (w 0x3ee1b2879881d3 0x180a3ccc1e10d01 0x1eb434a47c7814e 0x1fae349869f069a) (w 0x194a3f9c2690521 0x9fc14487f58f7e 0x1fe63df86508fef 0x9fc3fb87f30f3e)) (q (w 0x108c07480410252 0x1fee3df865e8fef 0x1fdc094827f0f5a 0x4c409b87a70fd6) (w 0x127c0748427031e 0x5fc10f47ad8846 0x1fde2c987928fd7 0x1ff6045804b018d))) (q (q (w 0x1fea390c3af0e41 0x1e9c094827f0f6a 0x43c3d6813d03ae 0x1eaa3dac4270082) (w 0x1eae02883af05f2 0x9fc3da864b0d3e 0x1eb409e81d70f4e 0x1eb62138041021e)) (q (w 0xb843bc87210d19 0xc9c13f82690522 0x109c02087ad0266 0x4cc074867e8e43) (w 0x1eb41a686808f5b 0x108c099849f0e42 0x9fc3fc86928f5b 0x1fd434a47b58252))))) (q (q (q (q (w 0x1ed43fcc34d0feb 0x4a413f87210f5a 0x1c86211849f01d2 0x127c1a687b10d01) (w 0x4f40c7867f0f4e 0x43c39081e903c2 0x3a421384230082 0x142c2c0877e8e43)) (q (w 0x1a4a285c3ef0b26 0x3a439084e50f4a 0x1e961d786808b03 0x1eb60df81650561) (w 0xc7c1608079070a 0x124a1b0c32106c2 0x12cc1cb83850f5a 0x1c400a802d063a))) (q (q (w 0xd34185834306c2 0x10408782690512 0xe9c3d28361884a 0x4a413f87f48967) (w 0x1eb618583428f4b 0x1e9609981db0f4a 0xebc25981330ff2 0x1394094827f074e)) (q (w 0x1ec617c850a8967 0x1ec23dac49d0e41 0x128c3b547f984fe 0xb8419e8493089e) (w 0x9a43fc87a50fea 0x1394212812904fe 0x4cc39085810966 0x35219ec7b503a6)))) (q (q (q (w 0x144c02a80ab00de 0x13bc27982b30a1a 0xf4c2a085430562 0x89c0d3860302a6) (w 0xc40278229044a 0x31c12882570036 0x146c2ae81c50182 0x140c28385250a96)) (q (w 0x16542cb859b0a02 0x80c04382f907de 0x1a24330828906c2 0x9a4340861f0d0e) (w 0x139433c84b30bce 0x1c0c18586808037 0x43c134801b0736 0x12cc13f87b10082))) (q (q (w 0x6e390833d0b02 0xd3413f87b10d01 0x1c84259833d0036 0x1364346401b8b02) (w 0x1fea018c7210036 0x6c38980310266 0x1364256812904fe 0x79c3fd401b8e42)) (q (w 0x12b4094827f0e26 0xe14158403189b2 0xc2c190831f0582 0x1561348291069a) (w 0x9fc0a180fb0fe9 0xc94187876281ab 0x10439d80d5063e 0x12740948269021e)))))) (q (q (q (q (q (w 0x1cec27280550512 0xc4134810f0082 0x35639085810036 0x58407dc1df0279) (w 0x104087814301aa 0xebc28540d58036 0x15417c82890fea 0x1cec094827f0cb6)) (q (w 0x79c134810f0082 0x160400d803101aa 0x192200dc72109ca 0x1560f3803183be) (w 0xd9413787bf0f99 0x135424e831f0642 0x4a413f84890956 0xb84156801b084e))) (q (q (w 0x35602082690522 0x540a9c27b0821 0x354249830f0567 0x108c0f281c70396) (w 0x79c087873b084a 0x9a40c7815f00aa 0xaca06ac04102c2 0x79411041c7836e)) (q (w 0xa241a6830b0e8e 0x104087826901aa 0x5840af81550036 0x73c017801481ab) (w 0xc7c1928491061e 0x7240e341cb8e76 0x71c3b081ce838f 0x1094211812904fe)))) (q (q (q (w 0x1540f3810f0e76 0x794020826901aa 0x3563f280c480ab 0x43c0f3805501f5) (w 0x79c3e140558082 0x1a4a07dc05501d2 0x3a402a80fb03ca 0x6c3e286c280ab)) (q (w 0x125c36140e981d2 0x71e04580c681f7 0x6c0e4c4970d15 0xcf602087f28567) (w 0xcf619e834d07bd 0xfba1b0c4970d39 0x312198c3310e2e 0x125c2b643df8f36))) (q (q (w 0xc92259c2b30036 0x1edc25944ef84f6 0x6c15981330cba 0xebc32f44f3892e) (w 0x6ec24945018ca6 0x32c03d4503861e 0x1f543234507812a 0x9fc094824d09e6)) (q (w 0x1eac33b450b80aa 0x19ac331864709c2 0x15413f850b0966 0x8fc26b44b38512) (w 0x4cc15986608a17 0x15fa099c0550966 0x4cc3b6868b03c6 0x4ce00d827f0252))))) (q (q (q (q (w 0x1f4159c7b30b3d 0x1441d3875707d6 0x78c0ed86470686 0x9a4148834d0616) (w 0xddc33086730082 0x19d4339833d0bca 0x4cc02a801b09e6 0xbe4198401b81d2)) (q (w 0x3a624c86c280ab 0x1a4a099c5c30a69 0xc3c3a243318932 0x12ce24c86c4867b) (w 0x1ae2279c4990cfd 0x1c5c1f4450d8932 0xa8c2b9858e8a37 0x12a6254850a8a4b))) (q (q (w 0x166c2ce855d04ad 0x1254334450b87e2 0x130c2e0847c8a83 0x152e17082908a87) (w 0x63c2b9c79d09aa 0x104134810f027a 0x15fe24b866c831f 0x15fc1a884950f41)) (q (w 0x15fe250868b093e 0x79c2bf854b099d 0x109c211801b031e 0x1a0a0c7c04104d2) (w 0x113c3f0454b878e 0x63c144854b099e 0x6c21384250846 0x63c0eb8572831f)))) (q (q (q (w 0x109c211804104d2 0x12ca0ebc68d031f 0x77c33b849f06a2 0x108c0c786db03ae) (w 0xa943bd418f8036 0xd3c14d829104de 0x33a0ebc26904fe 0x1c0407780ed05ca)) (q (w 0x125c37640cf84d2 0x6c36d84e30523 0x1eec14d454b831e 0x72c1c785f88ae7) (w 0x156412b81f90416 0x10ec0a585390b76 0x9a4087812900a2 0x6ac27186ed0082))) (q (q (w 0x152c33b81e70cbe 0x6c36d84e90d3e 0x125437641cb831e 0x63c27181cb0d8a) (w 0x75a0e5c01b0db6 0x10ec0a5853f0f5e 0x75e37581ab00a2 0x72c0eb81e70cbd)) (q (w 0x104094854b0cee 0x1a7c27184250846 0x63c00d86db09d2 0x75e3f382568397) (w 0x136429cc4970db1 0x6c0c781cb09be 0x14fc0ef866c8a7f 0x6c0c781cb09be)))))))) (q (q (q (q (q (q (q (w 0x1e2c16480648a97 0x17643bd8411081a 0xa7413782eb05f6 0x14f42ce856f0536) (w 0x9fc028843b0296 0x6ac36b84250846 0x152c09e81910312 0x4a426c84e10d2e)) (q (w 0x137c020810f0286 0x62600d818f0396 0x19b20c8c20b04ad 0x62432a853f03ce) (w 0x63c0e584df0036 0xeec11484c68313 0x52c2d980c6831f 0xd4a0e5c0510876))) (q (q (w 0x1440a542c98512 0x179a212c43b0847 0xbec14e40898112 0x152e23284c28a7f) (w 0x15fe26185c10905 0x160621e84030859 0xd022c7c3c50681 0x168a2cac311077e)) (q (w 0xf3c269459b8b3a 0x15be2cd856e8e03 0x11e22cdc3a507ed 0x11b439c470385c6) (w 0x1cdc20c471788d6 0x100c215472188fa 0x16ee2dd85ae8e6f 0xfea39dc5ad0905)))) (q (q (q (w 0x16823a2c3bf0706 0x102419041338266 0x15ae2dd856a8813 0x1b9a2d0c34b0f59) (w 0x119435e45bb8972 0x1d5e1d380ee8e8f 0x23b0c2bf0801 0xf1c1a3424b8496)) (q (w 0x16e02d80ee8ec7 0x132211ec2430479 0x1194129876b8e66 0x1db62b5829c84a7) (w 0x1e6e17d84650906 0x94a3cec3c70685 0x11f2129c3bb0452 0x15842af47a188ca))) (q (q (w 0x1e960ba81b28abf 0x59a3d5c38d063d 0x1752106c213041a 0x158429447ad835a) (w 0x1ebe20284b68a53 0x1ec6345820b0bcd 0x104a3d9c55f04a9 0x1ede25b87b5890e)) (q (w 0x1d540b3823f09a5 0x50608781408f7f 0x12aa0dfc111037d 0x112c23b44ab889e) (w 0xa4e134829288ef 0x9f218ac26b0629 0x43c09e427d84ce 0x4fe087813e827b))))) (q (q (q (q (w 0x118223cc44b08f1 0x43409344618892 0x1c0e2258702824f 0x4ba22bc44508ad) (w 0x98c13a412f8216 0x46e084811a84eb 0xb4a067c0f7019d 0x111c38b42d38772)) (q (w 0x1e6e21a879a8e2f 0x227dc4fb0001 0x13e400044f189e2 0x13e62bb82a28003) (w 0xa8a2bbc5790545 0x15f416b42a38af6 0x167428f42d78b86 0x149e2b085268a3f))) (q (q (w 0x13c2287c5610a1d 0x16e429644f18b7a 0x15862dc85648a5b 0x13e2000c5ab0001) (w 0x164427d44f98b56 0x15962c8857689f7 0x52291c5530a45 0x9ac00a42ab8556)) (q (w 0x99e133801484d7 0x52130c2610029 0x9b400a426984d2 0xa9e153801484db) (w 0x52157c2af0029 0x1a8c00a45538c9e 0x15e634880148aef 0x522bdc6b30029)))) (q (q (q (w 0x1a9c00a457d8d6e 0x167633e80148b23 0x522d5c6af0029 0x199c00a45b98d56) (w 0x562f680148b7b 0xac2009c0130561 0x2415845c38c52 0x3e00782b08013)) (q (w 0x982158c63d0b85 0x44c13642618c4e 0x154e30c855284db 0x15e22bbc62d0aed) (w 0x19042bd45798c4a 0x15f6322857c8af7 0x16722c8c6310b21 0x18e42d5459d8c42))) (q (q (w 0x16e631a85b88b57 0x522dec61d0b79 0x8142fb40158bc2 0xf2c00745c38406) (w 0x5fc25d45ed8782 0x18a6141866e8c4f 0x179231ec4650cdd 0xd12327c2050416)) (q (w 0xbe414f46678146 0x31c14c831a8cfb 0x12ec0bb87408533 0x12842694177897a) (w 0x1a46231847c8637 0xbdc15146a388a2 0x12241a246a785e2 0x1abe04280c68d57)))))) (q (q (q (q (q (w 0x130624184c107dd 0x11f2359c1ab04ad 0x51a35bc445088e 0x1e020a3c10b0212) (w 0x1d0625183d30622 0x1ea3c0c5210b6d 0x32c0db8313015e 0x16dc260407b8126)) (q (w 0x428a40938b3e 0x169c22b40cb8156 0x1c641f541b78aca 0x14561d583ea8983) (w 0x8e4301436786ce 0x8cc30a45a78d1a 0x3ba118c5a70462 0x4288405980b2))) (q (q (w 0x14461b585148003 0x12ea28ac09d063d 0x1fc27d45a7858e 0x1e063c0847e8c2b) (w 0x2400780130af1 0x1f1626e831a8f87 0xfc23e6c45108f5 0x8ac26347d585ee)) (q (w 0x1f8602880c48457 0x13123f3c36f07e1 0xc6a0c3c183030e 0x404847f5848a) (w 0x12404680c68003 0xb4416a84188123 0x1fe6028814885a3 0xdea3fdc2ed0ae9)))) (q (q (q (w 0x13d42c5808300fe 0x12ea03fc57509f2 0x130a1bdc1cf0916 0x7e41284447888e) (w 0x162e028829c89f3 0x99a000c06d0001 0x16cc0a6406d805e 0x27419147ff818e)) (q (w 0x43403648018616 0x200e05b81dc80db 0xe8a3e1c69b0f85 0x151a402c3210582) (w 0x1642403c19d0346 0x1b340098009001e 0xfbc3b9829e9013 0x202e2af82508ee7))) (q (q (w 0x9423bac77507e1 0x31a406c7e30ab2 0x1dac12a47e58fca 0x203e23184c28ed7) (w 0xa6a260c4c1098d 0xeac2b2481184de 0xd3418f43ab8766 0x9fc33348138616)) (q (w 0x205626c87308ccf 0x52c2d9c5b30189 0x206616c8302902f 0x112c22784cf0dd5) (w 0x207637883ee9037 0xdbc345481f818e 0x10a40c9813c9043 0x1f8c3f7413d885a))))) (q (q (q (q (w 0x208e0ca84768fdf 0x9522d3c5a71029 0xc4c135475b8eb6 0x1c6638c84c2904b) (w 0x124a413c2290ed5 0xb7423c482986b2 0x20b613f83409057 0x1062168c2d107dd)) (q (w 0xb3e16882cf0596 0xb461328263052d 0x10aa417c3d10681 0x20c625f84290312) (w 0x1084419c2e30525 0x150e2328542906b 0xc9241bc3a70655 0x16c423d4839871a))) (q (q (w 0x20f6141879a9077 0x4fa3aec75d07d5 0x4fe0208193084e 0x1bba213c4dd0f4d) (w 0xb84149483f8df6 0xc4c1a288418686 0x211623284c89087 0x211e24187dd07e1)) (q (w 0x12a2424c3650eb9 0x102c19144a988c6 0x10a400d842a8817 0x10f4201840c8037) (w 0x213618583449097 0x25e04f80970aa5 0x213e10a839b0e21 0x214621e84030035)))) (q (q (q (w 0x119c14082d305ad 0x170423d42d38df6 0xc7216bc4650a96 0x1384269485384de) (w 0x2156027883c89c3 0xcba39ec34b0e79 0x15a414e48578df6 0x216e1c684bc90b3)) (q (w 0x213229fc04f0a7d 0x100c249485d8172 0x218627483fa90bf 0xb618e802d063d) (w 0x49a431c46310a1 0x85425e486582fa 0x21a610a84ba90cf 0x84c25c486b89ba))) (q (q (w 0x2052109c45b0942 0x157c12b486d88b6 0x1284123870090df 0x138c39a487189c6) (w 0x21ce24d840e8e6b 0x30243ac2ff07fd 0xb841a240d981b2 0xd341a148778686)) (q (w 0xcce06c833290f3 0x204a397c34f0e5d 0x136418d487b8736 0x21fe1a887aa90fb) (w 0x220618f82c10641 0x134a402c805063d 0x127a0fac1f703ea 0x10f424f41f789be))))))) (q (q (q (q (q (q (w 0x22161c583249107 0xd0a443c0f907fd 0xd1a444c341007e 0x222205ac0b50516) (w 0x220a445c30b069a 0x3dc1fd488d89be 0x20e4202849e911f 0x208c26947058e0a)) (q (w 0x15c0774839899e 0x2246244888880af 0xc7a3b0c7610979 0xefc3a94893861e) (w 0xf0425383628ea7 0xb6c16e84d4912b 0x22664448268912f 0xc7444dc489096d))) (q (q (w 0xfe215fc2bb057e 0x120a44ec39301ee 0x222244fc1af05f6 0x1ee416848a18622) (w 0xb4621a84190b46 0xb422d1c1ab0905 0x1322168c26508ca 0xb8c26748a38e36)) (q (w 0x229e1d883ea914b 0xd0a454c2930681 0x219420648ab8622 0x942432c48d0822) (w 0x1d0c0ee48ad8406 0x22c61c6831c915f 0x1e9a459c4db0e0d 0xf1c26748b588c6)))) (q (q (q (w 0x22e60bd8126916f 0x15da45dc20504a1 0x1b0400780090026 0xd0c14788248d83) (w 0xd4424f4825868e 0x22fe0178126917b 0x1d4e1c083110ea5 0x59a460c23d0f4d)) (q (w 0x12ec25b817f03de 0x20be188882e82ff 0x51a461c3af0659 0xa0c0d5841d0266) (w 0x42c219843d0c6e 0x231624b861a883b 0x63a463c7bb053d 0x302464c5550e12))) (q (q (w 0x4cc20d480d901a 0x1dd2099c1ab084a 0xed426348cb85f2 0x233e232841a919b) (w 0x1fe6084810b0ff1 0x6f239bc1370e6d 0x218c31b41238246 0x233a468c4c30a96)) (q (w 0x77c30f410b8216 0x1fca462c8c5119f 0x18da469c42b05c6 0x186a085c6430216) (w 0x1f5246ac8cf0932 0xe5425d436d86da 0x235e27188bc8fab 0x231431f88d50c56))))) (q (q (q (q (w 0x12ec1cd85de91b3 0x1f4a46dc1f90406 0x1e1423886370506 0x9141cd84d10976) (w 0x29c04385fb0bbe 0x147c3dc80c5018e 0x233c30d863b020e 0x128402888d50c56)) (q (w 0x1fe2083c8c50c7e 0x41c29e85fb8876 0x17ee2fd8616820f 0x14f431bc7250f25) (w 0x41c32183af0bf6 0x18cc30f81e30c2e 0xebc468410791b2 0x18fc08384d90c86))) (q (q (w 0x1c2446c8633118a 0xebc17c83ef0b26 0x18fc08384d90c86 0x41e46c8633118a) (w 0x107408345fb8886 0x41c0f08622820f 0x41e30f85fb0c2e 0x107646788db0c35)) (q (w 0x9422fdc2db0801 0x1f4190463b8452 0x14446387f891a3 0x9bc1c7863305f2) (w 0x21c190831f0bbe 0xc2c467861b00fa 0x10cc083862f069a 0x231e0f0861e8bbf)))) (q (q (q (w 0x18cc17c809304a9 0x24e26c84e30c86 0x1074250843d0215 0x4243cf85df038a) (w 0x231431f81070c5e 0x186c0a385350ea2 0x156c04981ab119e 0x6ac0a3853b0f96)) (q (w 0x231c31188c50c7e 0x14ec3fc40938876 0x24e21d80930a9a 0x24c30b81e30c3d) (w 0x24c24c862a8127 0x1d82049c8cf0c36 0xd2c3d541078722 0xc2c43c41098616))) (q (q (w 0x51e26e82128217 0x210a109c2bd057d 0x12842d342bf8016 0x1376271849e883b) (w 0xb4a0dbc445036d 0xa9418342d38772 0x136420e43078612 0xb4e17782d28613)) (q (w 0xee604980850c29 0x12f41bd84890815 0x27410d839b0976 0x36606c832c8817) (w 0x107625183890e7d 0xcba2a6c2c30979 0x10622d3c283014a 0x29419645df8506)))))) (q (q (q (q (q (w 0xcbe141832e8c2b 0x124a217c471085d 0x11c426b46178996 0x17ee2fd83fa89af) (w 0x22c230dc4d90ef1 0x5bc0db461f8696 0x152a0b7c47b0906 0xedc26146238e36)) (q (w 0xc0417f80088c57 0x18ce26d87f48c5f 0xc8a31fc45b096d 0x29c0624643891a) (w 0xfbc15b83ea8e37 0x1c5e0498716856f 0x13c2276c09309d9 0x24c12544f18126))) (q (q (w 0x13d604984f48497 0x151a27dc09309f5 0x24c2a445478126 0x151604985448a93) (w 0x1ce2065c0930195 0x24c40347398126 0x1fe049807e8ec3 0x154a000c0930001)) (q (w 0xbe43954093812a 0x1fe611488cc8e57 0x8a43fc880b0b95 0x1a3430d868a8ff3) (w 0x202e17c8482900f 0x4c004800f0b71 0x92c15145b98dae 0xc4c05883429087)))) (q (q (q (w 0x1536160854c90f3 0x17ba462c48b096d 0x1f3a463c08f010e 0x29c06c47cf821e) (w 0x5540af821e919b 0x4d4147842c919f 0xeb41d48574826b 0x9c6138884291ab)) (q (w 0x12e6224844f0971 0x1fca421c1290861 0x148406140398072 0x222c18588a891b3) (w 0x115622a873891b7 0x22fe20788bf0819 0x1136226844902b6 0xb230fc30b0c3d))) (q (q (w 0x22da46ec38d0616 0x152245bc44b089e 0x151246fc1fb0402 0x914380452d8a5a) (w 0x238605386f48e03 0x16ea471c0510299 0x112422781f9040a 0x10602082928b77)) (q (w 0x11320e1c1c304ad 0x19ca226c1df03c6 0xf3c26748e5892e 0x177a473c44b089e) (w 0xbe431148e98ea2 0x1a22476c3af11d7 0x1bec197444d889a 0x23c60ef868891df))))) (q (q (q (q (w 0x188a373c6e711ca 0x110c2264623876a 0xbe41d783e891cb 0x1f963f2825687d3) (w 0x12da473c4df11cd 0x23ce224844f072a 0x162a2e2c5c50a95 0xa0c2e248f58ad6)) (q (w 0x1a260f086888b8b 0x196c0d582f90e91 0x88c40d83a711ca 0x113424d86eb09a2) (w 0x1a2434d844b089e 0x155447786de8e93 0x19cc2dd8251087a 0x184412480a703be))) (q (q (w 0x1b5c45b88e70d9a 0x88c0b281610e92 0x113424d86eb09a2 0x1a2434d844b089e) (w 0x112e159879682c3 0x16ee3cb87dd1015 0x1b5c47988f1043d 0x10f436f84650b76)) (q (w 0xd94472865b0356 0x113c0ad84b9096e 0x126c219844902ca 0x1a2434d8161089a) (w 0x1bf4399824e82b7 0x56e0ad86e682c3 0x130a01dc03b0525 0x20b2c3b308d6)))) (q (q (q (w 0x159c13a424f803e 0x2b428344498496 0xa7a187c30f0376 0x2a4125429f80a2) (w 0x1c242a5444d814a 0x11ae1b28796889f 0x12e611382250a8d 0x107a261c09b09dd)) (q (w 0xd941f8441f8252 0xb54166848289df 0xb561e78632859b 0x4ba283c4db0635) (w 0x5260a4814d0302 0x1a7a0c0c151025d 0x184633c86050fea 0x19d433682d50ced))) (q (q (w 0x21aa319c6610c02 0x4ec216465b8942 0x6400e814c8ce7 0x45c10081c48d13) (w 0x179c10a8678822f 0x6940cf85448d37 0x9e01388b8833f 0x49a0d2c2330f89)) (q (w 0x6ac24246cd88b6 0x8be0ad822e890b 0x8620b3c15b02cd 0x56c3c2421982b6) (w 0x1b7e0ad877a8daf 0x8f2067c15b019d 0x56c106423d82b6 0x83e0ad820e841b))))))))) (q (q (q (q (q (q (q (q (w 0x22373c15b0f7d 0x56c0bb400982b6 0x3e0ad800e82ef 0x17b2009c15b0025) (w 0x56c0bf45ed82b6 0x1bae0ad88c082ff 0x1f3a317c15b0c5d 0x5cc08d415b82b6)) (q (w 0x1cce00485bc82e7 0x1d2600480130b39 0x16aa3bdc0130af5 0x1e160048013001e) (w 0x1cce009800f0e65 0x154a3dfc5b108f9 0x59a3e2c0090026 0x116c39847cf848e))) (q (q (w 0x206e04786608e63 0x1dee004800f0ef5 0x21ae0fd82010a8d 0x135a45bc20b0bc5) (w 0x1b5c38a44d7848e 0x8ec0b348b989b6 0x3c00a423b8482 0x12f2460c0090026)) (q (w 0x29c31948e582f2 0xf541ee85b88c67 0x1f1600787c491cf 0xa8a3a4c00f0e91) (w 0xd9c15b844d0596 0x9941d7808d07de 0x23c603885bc8597 0x59a138c27304e1)))) (q (q (q (w 0x10b2066c23b019a 0x23ce22088d391a6 0x13ea47bc7dd0905 0xb2c19548f98152) (w 0xb2e2c38725065a 0x152a38ac4d90e29 0x1f522c3c5870b92 0x4740de47d589c6)) (q (w 0xb4c1408858823b 0x23f622d816691f7 0x23fe22084711061 0x16da480c2c308c1) (w 0x1e0c13e49038abe 0x236646c85888f07 0x1152482c4950d15 0xe4c009445588a6))) (q (q (w 0x240c12a49078706 0x8e611c84e09213 0x1386337863d0bbd 0x13c0d787ef0189) (w 0x242e3c8829c8bbf 0x1982486c395111d 0x24460f3890f83c6 0xe82477c8ef0a2d)) (q (w 0xe44399491386ae 0x20fc2c949158702 0x2b4059857a922f 0xa0c42b8858815b) (w 0xbe428d86ee90b3 0x13c0d787e48a37 0x223e1e7888e9233 0x1e9a48dc1a704ad))))) (q (q (q (q (w 0x22e248ec471048e 0x8a442248b9872a 0x23361dd88cc923f 0x1e52490c86f0b6d) (w 0xf743a4479583f2 0x9fc37b492387aa 0x249636b84ba8def 0x1f7623d87dd07dd)) (q (w 0x220a407c80f0035 0x10f4342492786a6 0x51e0a3822e9253 0x1344117c2e70635) (w 0x64c2c0492b8942 0x202a496c4790fe6 0x4a42c0492f8b62 0x2364197493184fe))) (q (q (w 0x23661318270865f 0x24ce0f281e10cc1 0x116425b49358932 0x198c0ef8678926f) (w 0x1b9a49ac9350932 0xc6c123820f0e62 0x114178807e8e63 0x1d741f7836d06ce)) (q (w 0x1624290808d018a 0xebc19686fb0b26 0xcb624c866e85e3 0xd9e20686cd0821) (w 0x109a01ec03d0859 0x8360a3820d08e2 0x7120c6c18d0e6d 0xe2425d436d8b7e)))) (q (q (q (w 0x22fc0ba840e884f 0x162611f87ce82eb 0x16fe37584710dad 0x1baa366c487101d) (w 0x8742df475d88e2 0x1f3e23b87a68b7f 0x23f2407c04d0ffd 0x239c3fa48fd894a)) (q (w 0x11641ce84b691cf 0x24ee1ea87c49273 0x118c23288510d09 0x24fe02280c4927b) (w 0x5140a68437025d 0x89c29984b902e2 0x2f412a825709f6 0xbc42ae853d0152))) (q (q (w 0x12b41658083011a 0x4be1d789350356 0x21b20a2c051103d 0x1db423f42cb843a) (w 0x1604231845104fe 0x55409b8737117e 0x1a2178c403087a 0x9f4432447f81fa)) (q (w 0x10f4088800710be 0x12ec47e84bc8a7b 0x24ac3e7476d8dae 0x21b60f7821e8f9f) (w 0x121247ec2f90289 0xfc067494188a2 0x1cdc2398581125a 0x18fc36b823b026e)))))) (q (q (q (q (q (w 0xe5449c84bb0a7a 0x2cc496403f887a 0x90439b81dd08e6 0xd9a059c43d026e) (w 0x906003810d0f06 0x1f9229ec27d06cd 0x4ec3f9463f80a2 0x1e0e23c842b0852)) (q (w 0xab418a80050a79 0x233c10f84ff0f06 0x12dc25d845b08b2 0x23940de43158806) (w 0x2cc0b3478388b6 0xc543c1848b094a 0x1ada18ac403087a 0x1cea252c4470b82))) (q (q (w 0xb4e17782d308ce 0x21aa233c26f06cd 0xc9c49345c18342 0x1c3235bc3e509b2) (w 0x16141b285b11282 0xbe421d832b0a36 0x1982195c66f0c52 0x21f428dc601048a)) (q (w 0x12b419583a70762 0xc5c35b432b8cee 0xcae33b89350656 0x19bc0288633065d) (w 0x17b43f94585895a 0x4a422c887d0b02 0x24540e5870d02fe 0x100c418846f08e2)))) (q (q (q (w 0xcac3368585087a 0x6ac30e84ad064e 0x13642508647126a 0x19822c2c4990cee) (w 0x22e40aa84710dd6 0x17b626c861d0f82 0x180405388ef0e35 0x1f0402888b910e2)) (q (w 0x19b42f6866f0c3a 0x191c33b85850656 0xebc0a2432b8932 0x1eec33e458585f2) (w 0x161200cc0190d12 0x16163328671025e 0xa622f6c3950ed9 0xc541b287ff0fae))) (q (q (w 0x6ac30e824d062e 0xc56201843d0c8e 0xfc2f6848b0165 0x23343008315007f) (w 0xc9c18b81eb00a2 0x10ec30e8935049a 0x161433684e3097e 0x11fa059c4990c8e)) (q (w 0x11cc0cb85d10072 0x63417582fb0b02 0x17b417881370e6e 0x10f40f587c100a2) (w 0x187412683270166 0x138c49a81ab0876 0x126432385850cda 0xa6c2b784e08073))))) (q (q (q (q (w 0xcbc05480a504e2 0x10ec332867100a2 0x168a059c6290cde 0xe541fe82eb11ea) (w 0x2cc2e887c101f2 0xeec1db860110aa 0x19bc31485c5074e 0x19b427180390c7a)) (q (w 0x6ac19582d30b0a 0x24d424c86470876 0x2ce23887368073 0x104a138c72904ad) (w 0xd2c46e42f184fa 0xcae1a688da862b 0x115223fc2d511cd 0xbbc47d4455888a))) (q (q (w 0x138602887fe85df 0x1d222b7c1df0071 0xc2425d81b51052 0x1284310820f02ce) (w 0x20c4237847109b2 0x1a3421e84030246 0x1412091c0390ade 0xf3c39841b58506)) (q (w 0x180c0da8683041f 0x1364028832f014e 0x192434686850c42 0x48e01c81230ade) (w 0x10a20dac4510f7d 0xf3423983fd05b2 0x3dc25e84590e92 0x86c20e83950bda)))) (q (q (q (w 0x10aa1fec4030c42 0x4a420785b10d46 0x31c0e581150a3a 0x14421e840309c2) (w 0x15a2270c1ab0876 0x2a446c829b11d2 0xcbc23283b7014a 0x138434282830b8a)) (q (w 0x77c343843b05de 0xbbe018893500a2 0x48a197c2ff0f89 0x1fa2091c03905de) (w 0x31a177c12303c6 0x79c177456f809e 0xeec48f41238246 0x161624581dc85df))) (q (q (w 0x16e11d805b0199 0x15c2066c129115d 0x4bc32446338f66 0x77c33d868d0d0e) (w 0x48c01c81df0d06 0x180c1d38730825f 0x157439288a707d6 0x6ac495822304aa)) (q (w 0x24e420e86210e92 0x1364250873f06ca 0x24d4091808903be 0x4bc01c81df0072) (w 0x4bc0188038825f 0x10f42378830825f 0x77c341441d8806 0x1a12097c12f0072))))))) (q (q (q (q (q (q (w 0x11f4301846507fa 0x1f2c38485b7031e 0x6ac21d814d0a6a 0x101c346864900a2) (w 0x12f408a81df08a2 0x138c1ca821b06f6 0xdec0ef808886f7 0x4bc091893500fa)) (q (w 0x1cd4044437b8072 0xe41bd81df0942 0x1daa01cc12f0246 0xe9c2e2412f88d2) (w 0xe40f1881a86f7 0xe601c81e70246 0x151a091c2bb04f9 0x362097c4b9025e))) (q (q (w 0x80409743fd814a 0x19520fdc5c103f6 0xc22203c65111ae 0x17cc48e847f0dae) (w 0x11a626c86350c1a 0x6ac28289310395 0x14d613f881088ff 0x18242f782d5007d)) (q (w 0x19fc35d824109c6 0x13fa01fc43d0806 0x1c641f74241861a 0xb56193865f0a02) (w 0x14061c283970f89 0x11640b382410f89 0x136428084b70f06 0xb5425080b3083a)))) (q (q (q (w 0x101c00d846305f2 0x18643288649087a 0x906201803909c2 0xb5633f81e10d25) (w 0xcf2203c8f707dd 0x8cc495433d812a 0x1a0c0f086968467 0x1c3c16a88bd09c3)) (q (w 0x7843314689895a 0x1ade37880c08d47 0x1bc61d880a707de 0x1c6632481e10c95) (w 0x207c1d383af0c21 0x10f434482f90de2 0xebc40f46118072 0x14417c86110e26))) (q (q (w 0x10f43448719095a 0x8c443e46118072 0x207c1d383af0d1a 0x78402882f90de2) (w 0x1c6421e86890c22 0x219a118c2410072 0x83438842418736 0x54c01583248c23)) (q (w 0x6c40bb468984f6 0x144159417784be 0x128431387068363 0x996132877e8567) (w 0x12e412885c104a9 0x189e0f182308b83 0x13ec2e081fb1235 0x207c2cf804b0abe))))) (q (q (q (q (w 0xebc383c2f907de 0xe141cb87488e23 0x201c18d846f02fe 0x1a342508621095a) (w 0x248c1cb89368e27 0x1a34250891d0e26 0x29405486030e22 0x1a1c330867b014e)) (q (w 0x1c4601c867f0cf2 0x1c4e38983a70f25 0x247421786f70c05 0x230c34687130262) (w 0x145c29086fb0b3e 0xe433f87110182 0x2a438341318882 0xebc1fe86870cf6))) (q (q (w 0x1a341d780d90d1a 0x1a0c33c813109b2 0x36611886270cc2 0x1472098c8c90c75) (w 0x13c17d842f9216 0x110446b404f8ade 0xe406c81e30cfe 0x36611881e90462)) (q (w 0x54a0d3c1a70971 0x17ba08fc403023e 0x1c8a118c38d072a 0x151a2b7c26d04d2) (w 0x95a2a3c1fd040e 0x21aa0d3c251034e 0x17062e081a702a2 0x5ac12b462789f6)))) (q (q (q (w 0x220a0b5c201038a 0xc23346f786a2 0xb8c3f9843b0536 0x10f42c0842b04fe) (w 0x230a233c1290806 0x1c4628b87078df6 0x249237bc4e30ded 0x4c13347138736)) (q (w 0x9ec13b82b1001e 0x22c02286268e33 0x23e406247238102 0x155428b87230b82) (w 0x189a391c0810116 0x189e040808b0152 0x1ca602382850de9 0x13b415c856304e9))) (q (q (w 0x1cd6054893e8e63 0x1a0a394c0a90e51 0x1cfe22088d703c6 0x15723bfc6fb1186) (w 0x189c1d786378c6e 0x19ec34386790d06 0x235c0f4877f03c6 0xebc3c9477f8882)) (q (w 0x3643bf85930e7e 0x1cfc0f1867e8e7f 0x70c0a6473f8072 0x147c29d855d0387) (w 0x10ec3bfc0c50a3a 0x10923c1c1ab00a2 0x1dc43be865508ce 0xc9c05e86270ab2)))))) (q (q (q (q (q (w 0x6ac36a86a901b2 0x1a5c32a87830caa 0x119e39f80d90dee 0x193432586370c4d) (w 0x157c3134637875e 0x1dcc1f782630b3e 0x10ec05e83af05f2 0xebc38484470c4f)) (q (w 0x52421e878c8f27 0x167c13787cb0c86 0x10ec29883ef0ee6 0x17a4278839b05f2) (w 0x105431b87930d1e 0x204045808700fa 0x2a41d78709088e 0x1cc20a4c707017a))) (q (q (w 0x1f4c33e83e9050a 0x164c2b480510876 0x5241d787f6850b 0x526233873f01b2) (w 0x1bdc1f4c1e10d05 0x12ec49486cc888f 0x7842f3869b0736 0xebc272824d082a)) (q (w 0x119e04384470e12 0x78433d82850c91 0x22c22384670072 0x1cfc06c81490102) (w 0xc9c053803e8293 0x10ec3bf8039010e 0xe432881ab00a2 0x1c8c3138706807f)))) (q (q (q (w 0x194435f86a1007e 0xe40a482d50072 0x1b0201fc73f01b2 0xbe43af4149884e) (w 0x10ec14f4285875e 0x4323801f084f 0x1dc414280a903c6 0x199417c83ef0b2e)) (q (w 0x19a437b866d075e 0x7f409742858072 0x1a8c0d381ab040e 0x2a40f183b90c8e) (w 0x167c2c9855f0e0e 0x199433882f907de 0x1bdc3368285075e 0x36433080390cd2))) (q (q (w 0x8943b0403f807e 0x1c4a097c25704a2 0x12841cd82b30eba 0x157c3e581c2834f) (w 0x1f4c19483ee8387 0x1e0c0e185710b3e 0x10ec02882f90356 0xa140f0869e850b)) (q (w 0x1bdc36d81e30cbe 0xfc346803f01b2 0xc2410685e88653 0x17842f188c1050a) (w 0xa1431243b9810e 0x111e42781a70c32 0x11a449583d50772 0x21c06f82450fea))))) (q (q (q (q (w 0xee626c81e30dee 0x69e2f98635034d 0xbe4233c81d0189 0x178c05383b100a2) (w 0x69c04384470bba 0x1bdc04381e30772 0xf7430d41a789b2 0x3447943b988de)) (q (w 0x11c40f5871302b6 0xacc427840310a2 0x13641cd84bb0422 0x69c2f386830942) (w 0x21c19386f70652 0xc240a4415b81b2 0x18b448e83b90dae 0x19420a4c4d90942))) (q (q (w 0x29c0f182d50f06 0x21c2f781490c12 0xe401f86c501b2 0xe40ad867f02b6) (w 0x5261cb873281b3 0x1b9c1ea84590e65 0x1874256870d0566 0xe140a4415b8cee)) (q (w 0xee448e815b0293 0x191a0adc67709b2 0x148433081e30fc2 0x29c17c83ef0b3e) (w 0xfc0ad86010762 0xe433486f70cda 0x14443fd403f81b2 0x6206cc2b707de)))) (q (q (q (w 0x9c200cc43b003e 0x173a00fc2f90356 0x1faa0adc1ab035e 0x77425d84b70372) (w 0x14dc0e241a78b0a 0xc3418e41b9829a 0x1e0437941c5870a 0x922108c2fd035a)) (q (w 0x6fa124c15502b2 0xc8a11fc23f048a 0x24007826b0142 0x116438c82b10026) (w 0xade21780c684e3 0x21a217ec36d018d 0xf7c14e43238736 0xdb6028871a8653))) (q (q (w 0x11cc09c828d0861 0xee603880a08273 0x1c121efc4891161 0x712217c351071a) (w 0xf7a0e2c4a30f5e 0xe3442d84bb080a 0x9c444d88b087bf 0x9aa223c38d0e32)) (q (w 0x122449c800f0562 0x111c458833d0986 0x235a223c38d0e32 0x195a234c35107be) (w 0x1a62237c43b086a 0xeec4704531886a 0xd9c152827c8a6f 0x4f40c9800308f2)))))))) (q (q (q (q (q (q (q (w 0x100c21e85810852 0xbcc1ba83f08bc3 0x6760ce825485e7 0x189e2fc87f50bcd) (w 0x1aba0cec2270339 0x1240e346378092 0x81c0d18256838f 0x158e27685628c87)) (q (w 0x116c23d84a902cd 0x12a625084d708a2 0x1a9a03fc37500fd 0x135e1f783eb06d6) (w 0x1322315c4650c55 0x694302422d845a 0x20412541a58c06 0xa0c3ed424b8116))) (q (q (w 0x1a3e23288e88cfb 0x31413a844d0acd 0x8422445678c6e 0x10940a682f5025a) (w 0xdc3c544498b16 0x1aca01bc06b00ce 0xa14282406783f2 0x18de1128738850b)) (q (w 0x14ec2ae80cd0849 0x3360d5851d0a3e 0x1a6e1e381d909a5 0xd02351c34f03ed) (w 0x10a2357c30b0696 0x3fc43046cd887a 0x1bce38c831c8dcf 0x10dc39046f78616)))) (q (q (q (w 0x36c06847058356 0x12ec072807703e2 0xfec25187531156 0xab418240db8702) (w 0x240c24047218552 0x3e439083f68e47 0x10aa390c38107f6 0x157c31d473183b6)) (q (w 0x10d4232847b0b6e 0x1a5441c86c90da2 0x114418281011106 0x182c25d84b703f2) (w 0x128c15482ad01b6 0xe041fb82eb07f6 0x1ca080c0390e42 0xc343d5836303e2))) (q (q (w 0x94a039c3810946 0x1af432886c50356 0x1a4c44184431072 0x7e41fd849f04b6) (w 0x1cc30486b90976 0x128c15680db0976 0x404390838107f6 0x444089849280e7)) (q (w 0x19a401c866a81b7 0x7c612d84ba8203 0x94e22c825b0979 0xf1435788791131) (w 0xc2c1a58315088e 0x103c0bd88be8553 0x202401c86c082f7 0xb640078292860b))))) (q (q (q (q (w 0xac4133861e86c7 0x18bc360800f0026 0xf1443a460b8602 0x18ee1df80728c5f) (w 0x99a390c4990b79 0x141a39fc0b90162 0x100c3664507878e 0x1d4e1c5831c8d9b)) (q (w 0xda4151475d8e32 0x1cf604e873c8547 0x1d7e134826b0681 0xddc2bb88010029) (w 0x19fa00ac36506de 0x115a3b0c6810072 0x1fe23b9c5490b52 0x10f420847838406))) (q (q (w 0x15614180548f17 0x3023c6c1ab02c1 0x10b23c9c08711de 0x1cca3d7c10f0226) (w 0x1eee1eb87b387a2 0x24023ebc4970b79 0x55c208840f0e3a 0x1f3a3edc113021a)) (q (w 0x6ac2a947e589b2 0x1fae18580da8fd3 0x44c087800d11a5 0x1fae25087ea8fef) (w 0xac21dec5250779 0x20b2158c3d107ae 0xb641494525874e 0xd601a80ca8ff7)))) (q (q (q (w 0x1672400c9091015 0x34003880783c6 0x18cc3e9480b8022 0x1fa440046338356) (w 0x1674408c1e31003 0x340038011086a 0x13643fa859c9037 0xebc1d886450bfa)) (q (w 0xe9c00680070022 0x1c0088810903b 0x186c231859d001a 0x16ac21a83a70c8a) (w 0x204600680070022 0x16ac40884651035 0x20460068011000e 0x110413f86330aa5))) (q (q (w 0x1c008842b0862 0x10c6089810f001a 0x4421984411001 0x36a400c00d000e) (w 0x36e250871d066e 0x118c40087af0e06 0x20742c888110862 0x57400680070022)) (q (w 0x1ebc06d8644866f 0x118c40084c90fee 0x114417840db8862 0x118c23b847b054a) (w 0x10d40ae8113021a 0x3400380110b56 0xac427c8308821b 0x16443f5810d0c36)))))) (q (q (q (q (q (w 0x16ac42286450dde 0x1bec38485b101b6 0x167c2c985990abe 0x1c008833707de) (w 0x95206dc2f9001a 0x1c00881e70fd2 0x157c45d861d001a 0x43606d86410b3e)) (q (w 0xa0c142880b0c31 0x42c3f888128563 0x15643f182b10b22 0xfbc1d383651176) (w 0x1e5c1b7857705f2 0x1c06d8641021a 0x1672158c00d0022 0xcde30e82f183be))) (q (q (w 0x3400880070562 0xc2c30b87028563 0x20043fb87af0f3e 0xac431c843108c6) (w 0x4343cb836f0aee 0x44400880db0c82 0x574089800d000e 0x6c30b879e81b7)) (q (w 0x1c0c18581130222 0x574089801b0f5e 0x17f2086c639087a 0x44114859d1006) (w 0x43c00680070222 0x23c23f42b18446 0x77c0f185bd0aa6 0x18e400680070022)))) (q (q (q (w 0x442ce810d0c5a 0x1fda086c00d000e 0x18e40868431887a 0x1c00882f0821b) (w 0x190424b861d001a 0x23b432287e508ff 0x43420a80db0446 0x1dfc0eb44f982ba)) (q (w 0x28c2a980510356 0x44400881dd03c6 0x1674087800d000e 0x1f943208435040a) (w 0x13e42c882b10c8a 0x88c0068011000e 0x574086841501b6 0x340038011066e))) (q (q (w 0x36c0f0862481b7 0x4400680070b3a 0x4362d8816e81b7 0x1672088c1ab0ffd) (w 0x34003816f83c2 0x7c41fd41d78022 0x10ac0fb870283e3 0x1002158c43d0b02)) (q (w 0xac219bc54d01ba 0x574089810f069e 0x43e21880db0c6a 0x18fa089c4a71071) (w 0x1154382415d810e 0x3742fd4431876e 0x7142178447043e 0x138c0ef88d707be))))) (q (q (q (q (w 0x11a222ac38d06a2 0x13e6271842f039a 0x1914318837b07f5 0x2843ed879f01ba) (w 0x16ac21784690886 0x340038011021e 0x13e41c6835109c6 0x43e06d863508fe)) (q (w 0x13e4087845503d5 0x11fc0eb816302ae 0x18b206dc0db0c6a 0x4400380db0e42) (w 0x1c00882f1001a 0xdfc1fd4007801a 0x461c7873c801b 0x15da06dc34f0681))) (q (q (w 0xf1c06d410f892a 0x1c135826902af 0x7cc0f381be82c7 0x11ec23184d103c6) (w 0xd943cb85990b62 0x136424984510976 0x1284135826d102a 0xaac0b185b905f2)) (q (w 0x7e400382af054e 0x9540d5855304a2 0xdee26c879e83af 0x79c39044558866) (w 0x154c0eb84550aee 0x21f20ebc2550356 0x154c1d388ff02fe 0x10ec1f785ab06ca)))) (q (q (q (w 0x9b417c84350f2e 0xa9c15581630b72 0x13642508007055e 0x12a42df80ba88ab) (w 0x231446083491072 0xd941b883a70976 0x9a417c879707de 0xa9c15581630b72)) (q (w 0x13642ad85b1055e 0x9b4003826b0926 0x157439284550942 0xf6c05d41d783ae) (w 0xd341a0834503aa 0x9b40eb85770926 0x1284003826b04d2 0x1b7c221855283af))) (q (q (w 0x167c2af82550356 0x54153826d0f2e 0x16e42bd800704ce 0xabc15581d702c6) (w 0x43a00ac007054e 0x23442bb410f869a 0x28c1f5836f101a 0x43c1a08345074e)) (q (w 0x814128855d0e4a 0x9a413380150b7a 0x15ec0b185b904d6 0xa9c15782ab03ae) (w 0x21f42bd4015800e 0x75e17887d6821f 0x5600a8223021e 0xf6c05d81d50925))))))) (q (q (q (q (q (q (w 0x1c135826d002a 0x560eb857b0942 0x51405dc1e30aa5 0xd342bb82f9011e) (w 0xd241a283a70b3a 0x16e41358269002a 0xabc15382ab02c6 0x5617885bd000e)) (q (w 0x43e2d584630d99 0x164c384891f0992 0x9a41da82f907de 0x15f43038229000e) (w 0x43c3b54163802a 0x1c13481ab0eb6 0x1106220856e821f 0x36c1d3810f0175))) (q (q (w 0x181c11481630b72 0xa9c1558269055e 0x542be800704d6 0x110422785aa8177) (w 0x20c01a410f800e 0x10ec3e98423018a 0x6ac048805111fa 0x1f2c3b8810f0aa6)) (q (w 0x167c2c985970a42 0x16e42bb82f907de 0xd1439783a7069a 0x2ec06f80b70692) (w 0xaac13482af04c2 0xc9c003826b054e 0x562ce80150afa 0xd6041808d09f5)))) (q (q (q (w 0x10b4214819308f1 0x37e1a683208177 0x1f0a087c43d0175 0xabc155801502de) (w 0x16aa0b1c007054e 0xe3c18e410f821e 0x64e178872082df 0xd4445884970af5)) (q (w 0x16f4003826b04ce 0x64e0c9857705e2 0x9b42be88ed021d 0x16e40b1880904d2) (w 0xabc15382ab0326 0xa142bc410f800e 0x1f940af81bf03c2 0x20e414183e1047e))) (q (q (w 0xd9c249843d0b56 0x75c2bd84a109b2 0x154c0c985b9021e 0x9b417885bd100e) (w 0x58c404826b04ce 0x1c15782a70556 0x58e1e28888821f 0x31a0c9c3bf1111)) (q (w 0x8820ebc0c5049e 0x7be0f78155046e 0x46a11bc4db00e5 0x13ec29585330302) (w 0xcc00e80a509da 0x108c0a680c7018a 0x760d5843b00a2 0x5320c0c4df111d))))) (q (q (q (q (w 0x144233414d8b66 0x93e3d18676847f 0x22aa130c1e10d19 0xc2c06f426787a6) (w 0xbc01580de84d7 0xe2c1b1402b8616 0xbe1fd83ff06fe 0xd141ab82e10e31)) (q (w 0xd0206fc30b104a 0xd1a136c42905ce 0x312153c2e305ce 0x4f2157c0470066) (w 0xa242c7403d807a 0x194073806a85e3 0x39e15a827480d7 0x3fc31d85fb088d))) (q (q (w 0xc541dc838d09ce 0x22aa13ac30b0f56 0x100c3c542b5877e 0xf861e9871886cf) (w 0xc7a220c0510eed 0xee415a444f870e 0xdfc1a5831f005a 0x10843b144558622)) (q (w 0xf1c26984cf03b2 0x20d40ec84d48843 0x1224448879d02ae 0xd3c26f842108cf) (w 0x137c2334421878e 0xa62233c3c7069e 0xa9c23b42998f82 0x134c267824303b2)))) (q (q (q (w 0xd3c26f842108ce 0xe8a121c6a3078e 0x54a210c2a5055a 0x10cc21a866f0806) (w 0xaf439941538056 0x221216dc35705b6 0x14b408d446784ee 0xc0417f873288ef)) (q (w 0x44e156811288ff 0xfb202fc19700bd 0xe5c18e44a98f0e 0x24ac1e887190e66) (w 0xd3433a84d910fa 0x9fc31944d18616 0x90c0ec866d068a 0x198c111864703d6))) (q (q (w 0x187422184d1028e 0x13643cf830b069a 0xec43ca44d18cea 0x198c22d8601102a) (w 0x8cc111823d048a 0xe340a4866d1256 0x52626c861d06ca 0x19b430080a700a9)) (q (w 0xe9c39983c107aa 0x116411e887d1256 0x19840a4870d0566 0x1344335803f0cde) (w 0x19d426c84bf0c3a 0x21f449587b28293 0x187422c845b047a 0x784467423389b2)))))) (q (q (q (q (q (w 0xe7442587cf0cc2 0x24ac1e887330582 0x8cc40a84d910fa 0xe9c39542338cc2) (w 0xb0442588390356 0x211a160c663054a 0x191c17c843b0356 0x1346331866103c6)) (q (w 0xe8423183d10c35 0x51c32382c109a2 0x198411981e30446 0x40426c84a10c3a) (w 0x20540fc836507ca 0x50c0f5423381a6 0x12fc119870c8583 0x186a119c6750292))) (q (q (w 0xe2439983d708ea 0x8cc2f289390dae 0x12fc30e870d102a 0x52408084d90942) (w 0x10d441d42338cea 0x10741f8866f0b32 0x1db41b283890e66 0x11d617c84d90c3a)) (q (w 0xab41ac885f1045 0x7cc23a817f0742 0x186c231819502ce 0x116422d87bb10fa) (w 0x1364250861d08a2 0x19d40a4810107ca 0x110c0f541f38466 0x1a8c12181470467)))) (q (q (q (w 0x18740f9866d0a0e 0x52633a81490202 0x4a413f874f03b9 0x19da0f9c41b0832) (w 0x19ba1acc14911da 0xd6633a8359007e 0xe8630080b70cc1 0x112a20cc3b51145)) (q (w 0x191c02887c106e2 0xca21b8c5e5121e 0x42c1a080a304fe 0x1dda20dc30b069a) (w 0x106c1d3823f0cce 0xc2c028843b05f2 0x191c23ac34d0897 0x13461ac866b121e))) (q (q (w 0x19a2276c0030141 0x168a1b8c37109a2 0x19bc21c863d05f2 0x10ec431884689a3) (w 0x6ac17c890f0c8e 0x75a27cc90f0c8e 0x31c2118319055e 0x10ec3328051053e)) (q (w 0x148432381ab05f2 0x16bc3b885b70f96 0xdc406985a30a0f 0x243c32382f90876) (w 0x1f3227cc4f910c6 0x5543dc88bf0b6a 0x178413f87030fa2 0x100c21e879f03c2))))) (q (q (q (w 0x10ec17c885108c6 0x13e433184e500a2 0x19ac48786470292 0x9021acc67506b2) (w 0x7aa120c79f080a 0x141c3cb44f9816e 0x19dc26885b50e4a 0x34c48786470292)) (q (w 0x24cc331835906e2 0xd941ca829886b3 0xdc60d788548533 0x11fc12d85d10cc6) (w 0xe9c03983f707f6 0xd441c684690b8a 0x52433b866b0202 0xd64336867509c6))) (q (q (w 0x21dc13a81ea89a3 0x18ec18582a9088e 0x81c139847684eb 0x1ffc31f829903fa) (w 0x19c41ca85e50f82 0x6d43db420780a2 0x1ffc06381150a3a 0x5c4490847c836b)) (q (w 0x1d6a08dc11b02e6 0x53405581738452 0x13c429785130236 0xc9c0da8083006a) (w 0x358356 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(3,163),(4,119860593524869),(6,77379554490088964776173728),(7,119860593524871),(8,1013428127954018461),(9,119860593524883),(10,968354193227153473),(12,436875554885640197),(13,1071984270166999137),(14,732945131827845787275086954537),(15,436900845264011305),(19,98967322140813),(21,118211795525765),(22,990910679573217413),(23,633894821650777292974023303328),(24,12148080680),(26,105324997871226585306814916835235191175792258179522676523033214980),(27,62870636630570120693031052),(28,16979255381),(29,126457663250575),(30,70126220951332925597876375),(31,139103724535895),(32,126457663250599),(39,57179302428689),(42,463924094242054166),(43,8191210140627843072015),(44,67102393472023290447011975),(45,4503148070054836992469201363058833),(47,1076473571243581574),(51,175934544551977),(53,67405289081771194986889352),(54,108312969494662),(57,9445872500154973249752),(61,968373436358566035),(63,168797668231353643618377823241895214628868),(68,100066027806741),(72,153937332477957),(73,64381498707634834069553192),(75,7859128219301800099880),(86,9297983259302731743356),(89,1148545463831945391),(90,8191327264457945768071),(93,9371990951566763475142),(101,25994340227052891329839108),(102,10367894426023178543145),(103,68009604521225754697244822),(106,21542125576),(108,980554901272097694702830632989),(109,1013431976379171014),(111,4685783853230827324530024399421572),(115,1459212464192790532),(116,138552693194805),(117,5152281742740121736583994464714894),(125,138552692867125),(128,1139528367697461300),(131,77380587521266241387331744),(132,1139534415213011092),(133,122060220833942),(134,8620331123931000072023342834090050),(135,9798992004),(136,3837215523849770270728),(137,1153061707776245979),(139,11363487112520941248532),(142,1139538264241578153),(143,1044962121438535813),(145,116562259910788),(147,810742502202318980),(151,122113314269300151913250857),(152,572004985794428959),(153,4058752127206559129638),(154,8560329705974398263431),(156,1040455772629491847),(158,70126220951332925597876358),(159,131404995559591),(160,1035927981128999046),(162,436900846270488596),(163,1148557006153965730),(164,140199813152820),(166,3837138962656104988680),(169,7933059317380709949492),(171,1148541614467727558),(173,92368640942129),(174,2398346974700163637277),(176,4685936901222134415408),(177,8302007728900404797575),(178,1720444883556900943),(179,102266259734690),(181,11807303351597028188180),(183,8302007727800893079709),(185,572013781887352863),(186,8707908162161353302184),(187,5192923322692747408753945948192913),(189,8707908162161353228429),(191,77380587633858430155210914),(192,9408852908468805558429),(195,210015244132399),(196,127006949040254),(198,1044962119425335471),(199,1720444882482896927),(200,1441220604597764125),(201,8302021240249378291847),(206,1441221704109383721),(207,1783483730447704105),(210,9408979010353990467614),(211,42540427859498684541034913448173207702),(216,23689764884),(218,42540427859499890515019619337100230664),(219,37480722203628425615786028),(220,257509664014224383754369138696),(222,1139538264241578148),(223,837769598330101906),(225,1072087508490764745174706987016),(226,77380587557297238369304789),(227,153935184994309),(228,16912924725),(229,26391030841364),(235,693271811987972809492684406790),(247,9408974489714014150812),(248,633901773896590794875142340801),(249,7261637493191042687327402715840615),(250,1153061707239088283),(251,140203303641304),(253,122106193731505510781788213),(259,344403144344229388040229972121281502756905),(262,9408979015304142626978),(263,77380661434348271983411359),(264,33249445004549913879691281),(265,9445872495206566863053),(268,9298203972522273767557),(277,1720444882952609823),(278,14093884489946221633567),(279,9445881522748531531966),(280,1139534415614607388),(281,128105991028916),(283,9408979012007554146520),(284,1148555358832697503),(285,860288145685758111),(286,1148522920622260386),(287,436900846270488598),(288,77380587476228595309355165),(289,140202833797303),(292,864796144030818462),(293,1842008535035191302),(295,17046683700),(297,9445872497405053116577),(304,17047232638),(306,1540300898059345987),(307,986407080079646870),(308,896305396087570564),(309,118211795779732),(310,574474002033400409435856822470),(312,626469296850763880140341936284),(314,5192923324204753346103358843584674),(318,116561924366468),(322,3579060201954503729193),(328,139654889193525),(329,126457663250566),(335,1477237857751433257),(337,1010196854899879905402200621122),(339,1076479072627450006),(341,932334193106534532),(343,18790801415),(344,8523413699279153643686),(345,1153061709319733421),(346,1013430327178879126),(347,468418346409426952),(351,1035946675980648595),(352,105565331554345),(356,8523404687681584226503),(357,140204712501405),(358,1657381843852976176),(359,13209454081026391023695),(360,69825901232195),(361,572014333119815728),(362,14227767360),(363,4685959440663499751504),(365,1004424226965717044),(375,14093884486097461321759),(376,8523409190731657134287),(377,193520556679197),(382,270245117116448776),(386,9335034403677772824780),(387,15034097808),(388,140204712763580),(391,959367336615452819),(394,1139534415213011077),(397,1153061709319749822),(401,9445872513898264404125),(404,468418346409443336),(405,1035949974516048078),(406,126455917625429),(407,68010121075103512023670824),(408,116561117970485),(409,423386198426435604),(411,42540427871886548373969314170944069781),(414,1139529467276009619),(428,98964368793652),(432,138551350526005),(433,1035947775090065607),(435,15503753380),(438,153937466695711),(440,572013783363887121),(445,1148557008771408085),(464,968372886065020958),(469,122408425186410819356295234),(476,810733704968315012),(478,2150173131189928875084353894891550),(495,77380587557299986947023036),(496,8228216247906159075487),(500,15033966688),(510,51682885140499),(515,4058752123909970722864),(516,8597155632980245651604),(517,1153060607123431581),(524,4685968444012920029215),(525,8191322759751893909512),(526,17114652879),(527,13208620918393929523270),(528,1135030266232430748),(529,1333122667527872550),(530,162730942472230),(531,180325276221481),(535,1153060607929000084),(536,11602063192630307259891086548206671148715201642537),(544,3837359668177857462313),(547,633901772974222062693268439220),(548,3657725124163509827740766249787777183035572232),(549,972895731306995753),(550,1842020080779714564),(551,8080646798916378140820),(554,8302021239699488014492),(555,1639378441399271468),(560,138554371571884),(563,1013428677710028948),(564,1153060607929000124),(565,23624130657),(567,15436415081),(570,118211794968617),(572,139654017433774),(575,8302016732799110881332),(578,13577290084189959888937),(594,572015983528230960),(596,4685909895569302224958),(597,1144052860663316666),(601,139652204838965),(604,14905541226988472623148),(608,572010485298987070),(609,990910679572783237),(616,963869284626128948),(619,123323420585954960468361245),(622,139103792013528),(624,15033172032),(630,810733704834072711),(631,193528878342224),(633,14228570165),(634,1787965337157812228),(635,436900847075622920),(636,7932964741790884421783),(637,1823994134176776196),(638,11275468809),(639,1126024165750956215),(640,9335047913926496157736),(641,1126024165952250003),(642,53331011903508),(643,913654156853036210250332930076),(644,3547445),(645,3579082725450198777904),(646,117661971955765),(647,3547409),(648,1585336894333083677),(650,8117540287063797440669),(652,16912449621),(653,1148522920419950622),(655,3514649),(656,3547417),(657,3350811),(658,972895731105652807),(659,3547421),(660,3547423),(664,126456722956352),(666,1477290092405784584),(667,572004986129735688),(668,138553498271797),(669,3481897),(670,626467785914823264191076696196),(671,180326886850577),(672,116560313163828),(673,4685959440663499751472),(674,1783483730447679532),(675,14905446628856040898589),(676,1842030525603495980),(677,210015244574814),(680,436899746087772168),(681,756685010740740136),(687,3547457),(688,3252549),(689,1463706163987136516),(690,14942340130748496445506),(691,5679290115979549802664140252356616),(693,3023177),(694,138550747037760),(697,1337626268631859208),(698,14610298737421724516418),(701,1134987379439861884),(703,4685968447862150398000),(704,15503769766),(705,3449175),(706,1130507972356915350),(707,188574767833182),(708,1148522919883980959),(709,1477237857751449641),(714,1013430327178879174),(717,42540407589477549259031706479166587036),(718,100065357119620),(720,1013431976379195542),(721,13577299091389214629929),(723,188023401275411),(728,3481969),(732,1008926177124515936),(733,495453140125712432),(734,810728206269186100),(736,14906410433264178700341),(737,1134992872366907445),(738,69825901346903),(751,35738288832529),(758,9445872500151751557277),(765,9445746396616225054880),(773,626465669999504546960073957460),(776,9408979015305954599074),(778,188022797295635),(779,9482775003198496850098),(781,140204713033950),(783,1139534415213011140),(785,572013784035098655),(787,77380587507724103134986268),(788,1035926876180766772),(789,1720444883556851799),(791,77379554463065167384281233),(795,21103644591356310488466182758950354988),(797,9445872500154771898583),(798,1035926878865449012),(799,292766964349476884),(801,1441187617906696221),(807,810733703222796349),(813,1148557007965921437),(825,8560329705973257527431),(830,12101532543345400250409),(836,8560307184677793996933),(839,1860056472072544343),(840,1657456061760471088),(845,77380661420837475383173271),(849,140203303641303),(851,15053020599039849799746),(853,1130522268155822230),(855,1013431976379195590),(857,175926223011881),(859,23689609236),(864,981901280825409620),(870,15973802182),(883,8302034753247350628509),(885,77380661434355418943291554),(888,436896997979709460),(889,8117549295912521187534),(890,423386198426435592),(891,8117549295912655429838),(892,9408812373322977894598),(893,3383639),(894,210015244574782),(895,1153061708313116883),(896,9445881521098324369567),(897,139654017376430),(899,1860056471602651158),(900,3383679),(901,140204713017564),(903,141295566454848),(904,1265581320789745686),(905,77380587633854580723564701),(906,140204712886460),(907,314470321470415540720478142508),(908,119861063303365),(909,153937466613768),(910,140204712984792),(911,16912916604),(913,1445715960773869616),(914,3514721),(915,194068164886588),(916,6308945927),(918,1724931989905834064),(920,8781695141208057634967),(921,981897982156111924),(922,153937466695687),(923,1071984270166646959),(924,262470492037476332793191841836),(925,1855543526596149296),(927,7932987261437885997188),(928,1139531116677685405),(929,175934678769712),(930,77379554476576516559077533),(931,1035944471051493460),(932,119860593524918),(933,3416373),(934,210560839303216),(936,3383655),(937,8302007727800893153476),(938,1148555905367113890),(939,7010483411371250794591),(940,77077212179048040338997390),(941,572013781887467568),(942,68010121106633660036661453),(943,67103352950414751847989380),(944,139102583947446),(946,972894631594459269),(947,1044959373397991630),(948,990910679573217485),(949,4685968442362645954608),(950,9445872497402972487837),(951,1441221704109391903),(952,3449161),(953,37480722275684918933962796),(954,3837359667078345834504),(955,3837359668177857462280),(956,1153061709319880926),(957,1135026966690889852),(958,3449129),(960,10367565624764386639920),(961,4685909879623765975069),(962,1035947774888738918),(964,572010484359241759),(966,4685936901222134415401),(967,1139534965237235890),(968,3481929),(969,463918593931976726),(971,23623114844),(972,14362878038),(973,4685936903969973608456),(974,9408852906269715611798),(975,140753059373269),(976,13577375654783514107952),(978,864788446912512165),(979,1153061709319880894),(980,2064469),(981,9335065929974743187604),(982,864770297587703849),(984,1135007172125007933),(986,138004548583588),(989,9408843898519966613556),(990,3578983638010448625672),(991,1914090322020597808),(992,98966516178965),(993,981897982156210240),(994,981897982156013608),(995,100066162040855),(996,18791718932),(997,3547433),(999,9445881522747927412910),(1001,180326417088553),(1002,1139548159779242141),(1004,1477237858892300356),(1006,4058770142156972343376),(1007,1589827848435712068),(1008,18790817814),(1009,3449113),(1010,1148557008636985518),(1011,1585335794821406800),(1014,18791702550),(1015,154485746286640),(1017,117661570228358),(1018,9445881522747390484639),(1020,572010483352567839),(1021,126457864577158),(1022,18790916101),(1023,3837138962656104972296),(1025,7932955736241568268447),(1026,623989487689483388551901184148),(1028,981902380337037398),(1031,3837138962656104972305),(1033,120960709206164),(1034,140204713017532),(1035,3837138962656239206408),(1036,123159329734855),(1040,1135007168165814357),(1041,131407076245695),(1042,69823657410009289765077124),(1043,4685968442362645839903),(1045,139654017458350),(1047,1148538315999994054),(1048,1148548762434330850),(1049,131407076188294),(1050,131407277514886),(1051,188031454339142),(1052,9445881521098660233422),(1054,4685936913315822444552),(1055,227056064118871),(1056,69521204589670402033369222),(1057,1071983720075411495),(1059,4058752123909836505136),(1060,995348850271772694),(1061,15839584452),(1062,972895731307823254),(1064,15973802081),(1065,990910679573217349),(1066,572013783363747857),(1067,227054990180374),(1068,3837386685927330594824),(1069,9445872506202488479932),(1070,7969961830873688367239),(1071,137454457340082),(1074,8560239617486827618436),(1077,14905446628856040955950),(1078,7084410015749225414812),(1079,238048629981232),(1081,141303083712676),(1083,972895731106570390),(1084,999917878961954963),(1085,1139528917520195732),(1086,140204712902846),(1087,1139534415078768788),(1088,972894631594926228),(1089,17181761752),(1091,77379554490087314971418769),(1092,999917878962176135),(1093,122060220833927),(1094,140203236532440),(1096,1130525566757953671),(1097,990910679572709523),(1098,9408852908469007302810),(1099,1153061706366836926),(1102,68010268680583500598075549),(1103,1657385142991724561),(1104,999919528296767623),(1105,4685968444013859700798),(1106,9445881521098123239623),(1108,69521425955105635693084806),(1109,999919528296767638),(1110,1441187619047645213),(1113,1148557009039925468),(1114,1153061709319487599),(1115,6198808639032118452264),(1119,8707908162161353261224),(1122,1153060608667254963),(1123,116558701961237),(1125,468427693735067656),(1127,864795044384989340),(1130,119687567288493311217205314),(1131,139103792013525),(1135,15089914069593136472110),(1137,1333122667527872548),(1141,69825901371486),(1142,69825901371479),(1144,6641507992001781465140),(1150,53332622516244),(1153,3023169),(1154,16912924757),(1155,1013431426018943123),(1158,77380587521269540660175005),(1159,12080980020),(1160,1384500),(1161,8265145769249046364316),(1163,194070715285591),(1164,35738154598417),(1167,14093884486097931083807),(1173,1153061709319626942),(1175,1914090321752105008),(1177,1581108),(1180,1153060609606656157),(1181,77077249176143169047486504),(1182,100064081862753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31411480830195 0x1c243f186fd018e 0x7e412b85550ab2 0xc9c01a8405097a) (w 0x33201ac1ab0866 0x6d4202873f118a 0xd400b8091011a 0x4cc096812b040e)) (q (w 0x24cc33181eb0356 0x19dc31e84330cca 0x19a43238051082a 0xd3c24f844304ea) (w 0xd6433684e309a2 0x5e30e86750292 0xfc335834f1105 0x19b427180170cde))) (q (q (w 0x11fa00bc67506b2 0xd61fd8401077e 0xe0c31783930e65 0x174201ac0fd006a) (w 0x227c1e482eb110e 0x8a42d886010b46 0x193c0c881610ab6 0x15a041c1ab0bca)) (q (w 0x180403084f901ee 0x88c11483a70a1e 0x227c3ad857f0b6e 0x20c01a85d105f6) (w 0x6ac12186770c7a 0x110c32381eb00a2 0x5c441849f0cde 0x220c33740358cc6)))) (q (q (q (w 0x1d7c092887280af 0x1ccc246828b0476 0x1861a18347019e 0x2dc44e83ff056a) (w 0x17943b7860101ee 0xbac43c855f0322 0x15fc33084510b96 0x5c30e85430a96)) (q (w 0x19bc21b863d069e 0x182041c6470356 0x2dc44e83ff06aa 0x114c17583bd10f2) (w 0x120c166866108a2 0x18742e385b108fa 0x5c1f286710cca 0x10dc31e834f064e))) (q (q (w 0x20c32381ab0cde 0x772030c60101ee 0x3bc24882e50082 0x198405b8343068e) (w 0x1bf2020c0f70446 0x19bc1a7804100c2 0x2dc0f940418c02 0x155433082230ea2)) (q (w 0x1794327819102c2 0xd3c00b86010082 0x6ac33784370c7a 0x19bc0d581730c8e) (w 0x20d40ab40418c8e 0xf1c1a784891122 0x20e05b85a080c3 0x5a046c0a70c01))))) (q (q (q (q (w 0x1f9c3344091892a 0x14841d3859f0836 0x10ec02887e1047e 0x6c43cb40ab802e) (w 0x3be1a68540819b 0xf8208dc541002d 0xbe4055413387b2 0x5263ae87328157)) (q (w 0x1d41a1835f0925 0x1e4249415780e2 0xc7c190835b01be 0x37e201830b02ae) (w 0x5220abc6b707e1 0xb447841b1877e 0xdfc15a8193063e 0xd2c18582f10292))) (q (q (w 0x20bc45082928293 0x17e174805e836b 0x11e025804709e9 0x15a0f9c6ff0df1) (w 0x11fc2e881af10aa 0x24cc33183f307ea 0x8ee1bf8540840f 0x5a103c017040e)) (q (w 0x10cc01a423b8476 0x19ac139c49f0487 0xfcc1fa8933040e 0x8ee11d866c840f) (w 0x88c2ef80a70a35 0x1ccc23f88970ba2 0x24cc33182bd0476 0x19b4103867707ea)))) (q (q (q (w 0xb7416c81f28477 0x20bc44687fa83e7 0x19ac0f987331142 0xfcc10386770476) (w 0xaf416d866d07ea 0x8ee4418838840f 0xe1c327872707e1 0x198c175854106ca)) (q (w 0x134c11180171266 0x9d616d820706b6 0x12a2145c0ef002d 0x22ac1d083b50452) (w 0xb6c1b282eb0516 0x198c10382750cee 0xebc424428b9266 0x4141c385408533))) (q (q (w 0x28c07680f100c6 0x1c2426382230532 0xfb43c485930c02 0xbac145866b075e) (w 0x81c1f282db06ca 0x19dc1ae89330cc6 0xd02031c01704ea 0xa7a076c34d0616)) (q (w 0x416028873503ae 0x19ba0ebc4430c8d 0x191c082843910a2 0x165c2908771121e) (w 0x3b433583f10b3e 0xb7416c831701a6 0x18c399839f0746 0xb6c1b282eb0cca)))))) (q (q (q (q (q (w 0x81c1f284ad057a 0x3cc3ac4063802e 0xc1c27582df0842 0x28c30082bd0606) (w 0xb6c02887e10e36 0x148403183e5095a 0xbac1b283f10b3e 0x18e4998017040e)) (q (w 0x18c082c1e30c8d 0x3b41cf40638cc2 0xaf41818819055a 0x5c256820707ca) (w 0x18e031866b05b6 0x81e1da82290991 0x18e1ff806307f5 0x1dda0d8c3c50361))) (q (q (w 0xd141a1827f074e 0xa2e1c784c284eb 0xd214cc30b0ec9 0xd63cf84331266) (w 0x28c3cf80ab03ad 0x2ae01a866d0216 0x2ac1d388eb00ad 0x13aa01ac0350cda)) (q (w 0x12b401a89330292 0x10202bc4bf002e 0x24cc2758663121e 0x12fc00b84ad006a) (w 0xc2c27581b100ae 0x5c2568933097e 0x1c41344035806a 0x106076888b0216)))) (q (q (q (w 0x13b202bc3b50981 0x39c14d400b8016 0xd3401a4071853a 0x1eec1a68768806b) (w 0xd433b830b06ca 0x5fc0ca87788157 0x204a073c4a109a6 0xc2c1a6802d0082)) (q (w 0x18741b280ab0293 0x1a8c26f82428157 0x13540ec823282ff 0x185a0d8c8350936) (w 0x16f4428840300f2 0xa5c21a81530cde 0x30403e826b04de 0x167c2cb85210ee2))) (q (q (w 0xc2c24f879705f2 0xd3405580350cee 0x5fc33681b10146 0x3b4445810b04fe) (w 0xd433b8933069a 0x54e0ca847880f3 0x5fe01482c504f9 0x168c0a584631085)) (q (w 0x107c40141b18356 0xd0c1a3849104fe 0xa841bc41d7816e 0x6540ee423386fa) (w 0x19ca121c1370e6e 0xc443c74269851e 0xa3e0d5863e84d7 0x15643be87e30039))))) (q (q (q (q (w 0xa6e3a684c4852f 0xa7611483bb0ed5 0x194a06ac0d50edd 0x1eb2150c6510072) (w 0x1c6420642a98356 0x1b3a166c45d058b 0x10ec32342d9892e 0xdfc1c587c485b7)) (q (w 0xe5426d80e685bf 0x47e21f811e85e3 0x8da041c3c90105 0x138c21742378782) (w 0xd162718468860f 0x5ba0c9c3110325 0xf5c0f9416f86a2 0x7161c281c483e7))) (q (q (w 0x1dca1aac2ff0c15 0xa241364359888a 0xd6e21c867c84db 0x1a3a02dc0f300b5) (w 0x100c15840f3886a 0xd7e21a88588563 0x7c20d4c1a9101d 0x98c2b341f189ce)) (q (w 0xde6004810e84c7 0x6021bec4970dc1 0x22220c0c38f06a2 0x254449437f878e) (w 0x10043a28354873f 0x15121aac0fd072a 0x7e409843a1808e 0x12ec371860f0d32)))) (q (q (q (w 0x128c11b83c30646 0xe542fd83fb0f0a 0xe435e84e306a2 0x3741a242378d92) (w 0x84c11b83070647 0xe435e835109c6 0xc8c20042378d92 0xd441ca84e3046e)) (q (w 0xc1c36480390d7a 0x8de36480390d7a 0xf143c28213066d 0x18e430f81491026) (w 0xd3c271863b072a 0xd8c06d4323846e 0xcde3c283c507ee 0x36a10dc21b0659))) (q (q (w 0x1af206dc8910526 0xcda10dc3230436 0x12f42448459069e 0xd3c31d821b0faa) (w 0x86e11b839509c6 0x122415288911151 0x361e1800c846f 0x36a191c1f307fd)) (q (w 0xd3c441823b0912 0x92206dc3c709be 0x3440b386e70d36 0x3940fa8077032a) (w 0x129c44a84cf09a6 0x19043bd88ab0622 0xd3c1e383f703e6 0xa9406d407789be))))))) (q (q (q (q (q (q (w 0x36e28c86c281a3 0xad41d240e5871e 0x13520cac34f0216 0x1a8c0ec84d300c2) (w 0x65434583c709be 0xfea030c3c701ca 0x137c1a7806100ee 0xaf41ff4061878e)) (q (w 0x344030407787f6 0x19740f1868a80c3 0x396163884a81a3 0x65638c87530ef5) (w 0x1a2c0fac1df002d 0x36e1a880da857b 0xe9c2ed80f900b1 0x16614185c50f36))) (q (q (w 0x49c23082770821 0x10f41588155117e 0x74c2bd80590dc2 0x50c24781bb03a2) (w 0x1c7c06881ab00a2 0x1a2c06d856d015a 0x17dc2e1815c80b3 0x90c09d82b082bb)) (q (w 0xbac39d41d1887a 0x17141d383f901e6 0x15ec0e886e108ca 0x5741c7830f01ee) (w 0x15b40d5843b00b2 0x1c7c33a80d101b6 0x72a02cc68b015a 0x161404381d18252)))) (q (q (q (w 0x60438082450bee 0x2b402c86ed09be 0x344345856d0356 0x57202cc71f0cea) (w 0x15b40d580590516 0x19d4068868b01b6 0x158c03840598e3e 0x1b8414185a7025a)) (q (w 0x35437684df1106 0x1bec29d87910846 0x53428b851d0232 0x16430980a70e36) (w 0x6ac21d80510d62 0x34434580db0ada 0x16638f8675062e 0x9dc1e283bf0ef5))) (q (q (w 0x19041c7816f0292 0x21dc0ca40ad8616 0x115404380bf0146 0x15643f180ad0bee) (w 0x20c37686130ede 0x16436780610616 0x6ac028871f0cea 0x34434580db0ada)) (q (w 0x1b0c24c81f480b3 0x1e8202cc68b00b2 0xf542694061886e 0x23b43704083894e) (w 0x2a40228816815b 0x99c4024045825a 0x1f402884f6817f 0xd341d387bb1102))))) (q (q (q (q (w 0xd405586770216 0x34605186690616 0x36e33481010f51 0x36a080c1af0321) (w 0x2ac33440db862e 0x24cc16040ab86de 0x9543ad8296825b 0x19940f186470356)) (q (w 0x53633089330cc6 0x8417a82630001 0x1cd42c580c5018e 0x1f8c1ad805111c6) (w 0x19bc31487710efa 0x6ac12a88830ab2 0x137c0f182db0c8e 0xc5c1a8814d0cee))) (q (q (w 0x198449986630cca 0x160429a83668043 0x52c4718129022a 0x53602887710efa) (w 0xda010c0210235 0x103c0ba817b01fa 0x120c22885d105d6 0x10ec0d5847d113e)) (q (w 0xd4408d40378c8e 0x1f04327863e8237 0x5764998663002e 0xa0c16984310b89) (w 0x191c21b81ab0cca 0x8941138017121e 0x18f401089330cc6 0xbec194416f8cde)))) (q (q (q (w 0x18042e880a702f7 0x1bd20cac0f701fa 0x2361d383cf011a 0x1dc4190826f06b5) (w 0x18fc334855900fa 0x1794327815d0322 0x134c0318489032a 0x137c3148051011a)) (q (w 0x19bc21b816f0cee 0x198c0d580210446 0x243c32380171266 0xa9406740638236) (w 0x10ac09d81db0fe6 0x179401b84630d9a 0x5342ac85af0322 0x198c0d580170876))) (q (q (w 0x191c21e84031266 0x7dc33b82290c02 0x4b408d89330cc6 0x18c21e83270446) (w 0x86010890f0c8e 0x19ac1a7893304e5 0xd42a040378042 0xdc26f80358cee)) (q (w 0x8600b80210cd6 0x5a01ac035002d 0xde010866d0156 0x150202bc22900ad) (w 0x1fb4440406380f2 0x24433480d10616 0x167c290890f0c8e 0x8433687bb07d6)))))) (q (q (q (q (q (w 0x18c01b8035074e 0x15443364035802e 0x7201bc0510042 0xfc42cf85210f96) (w 0x199401b8283052a 0xd449986630cd6 0x19b200ec0210cda 0x6c201bc0210a0a)) (q (w 0xdc13f8629052a 0x14ec18e848d0866 0x1f4063851d0b62 0x9bc00e8365064a) (w 0x19ac02880db0cd2 0x21944998663006a 0xc7419285e50136 0x9bc00e836506ee))) (q (q (w 0xd406d86690286 0x76010866d002e 0x7401ac90f0c8d 0x15c4257886e803b) (w 0x6ac21d829f090a 0xddc0f186470a0e 0x744998663002e 0xde010866d05f2)) (q (w 0x165c3b884270209 0xbe400e80370f2e 0x7633080210cda 0xde10583770a15) (w 0x118c2d1814d0b5d 0x10ec0d582f910a2 0x19b4487864700c7 0x1e601089330cc6)))) (q (q (q (w 0x23617682810eed 0xdc02280190001 0x1440d585050652 0x199401a843505f2) (w 0x198c010866d002e 0x18a41a983171266 0x19bc010801d064e 0x3bc335400180f2)) (q (w 0x600e80170002 0x5e0b3875509fd 0xea00ec2ed07dd 0x125c000402185ca) (w 0xf041e58808806b 0xee25384d2806f 0x11604d8095021d 0x16203cc4990d75))) (q (q (w 0xf444554091892e 0x2e4058810e812b 0x2c60e480008157 0x10f4201811d0391) (w 0x118205cc1e70002 0x100c1b3840f04ee 0x79c01a40cf887a 0xb1c13840d18d16)) (q (w 0x37c19e8749058a 0xfc3408135021e 0x160421582e301a2 0x188421e8403029e) (w 0x124a06dc11f03ce 0xc2c409810f00ea 0x12d401f8681026a 0x36c20780cf0962))))) (q (q (q (q (w 0x220c21e8403023e 0x427980b903ce 0x241433f407583ce 0xf3401e80ea8173) (w 0x1d24146813900ba 0xe7c18f859d061a 0x2741c784670986 0x64430185e701ee)) (q (w 0x137c2ac868d0ede 0x100c0318683029a 0x19e40d58883087a 0x1d4324843b03ca) (w 0xf6058868b0172 0x138c33c80630d05 0x1d4324803d09ca 0x18c324403d9106))) (q (q (w 0x1a0401f805d83ce 0x19e203ac03d069a 0x1a0401f807503ca 0x9aa03ac03d069a) (w 0x1c0c3a4815f037e 0x14001813d0592 0x163b084030a7a 0x116423c8155117d)) (q (w 0x162018005054a 0xc243a483891225 0x51c308820d0636 0x142728621083a) (w 0x6c1f281e903ca 0xf403a843d0806 0x33e24c8000800b 0x19e203ac0750cfe)))) (q (q (q (w 0x1603a800500ba 0x1d8202ec0630cf1 0x143418351069e 0x19fc4828005807a) (w 0xf601e868306a2 0x2c203ac72304ad 0x1406840b1800a 0x192402e803c800b)) (q (w 0x1605881e5000a 0xf60ce886b025d 0x194a02ec1df0069 0x9ec07240b180c6) (w 0x10f420186890432 0x3462018503021e 0x78c02e80630cb9 0xf5424e803a81b7))) (q (q (w 0x118445f403b848a 0xcd424e84d281bf 0x2cc00b8755047a 0x11e2072c43d0806) (w 0xba402f80090076 0xc21e84030036 0x17e16e83028077 0x6c02f803b00c9)) (q (w 0xee1f2843d0806 0x1d40fc84ef0975 0x17e24085b50e4a 0xee01d815b05f2) (w 0x114401380230f4a 0x6c231884b06ce 0x78c0ef853d049a 0x1d6201843d01b6)))))))) (q (q (q (q (q (q (q (w 0x6f422881b30075 0x1b40128029081e 0x1274244831300ea 0xa9c17383490a7a) (w 0x2ec09b81db054a 0x93400d8463085a 0x9a40ef81e301b6 0x69a012c43d0806)) (q (w 0xa6078874106ba 0x197c2ff82290831 0xa417c805f0356 0x128c126849d0672) (w 0x197c10385fe8053 0x1c242d884810356 0xbe41f785930b32 0xa44558267074e))) (q (q (w 0x14f4004826b03aa 0x65c45f845108b2 0x4fc381815302aa 0x6c23180250512) (w 0x78c06d843d0806 0x18c150402583be 0x116c0bc88148053 0x9438e80e5037a)) (q (w 0x10f420181e30052 0x33a012c0db000e 0x76c153402983be 0x9601280048077) (w 0x43a031c1e30161 0x12c425a85030d12 0x9b423c8155117e 0xd343cf82690616)))) (q (q (q (w 0x100c21e81df03c6 0x36c01f806280eb 0xdec03a406383be 0x100c00d802500c6) (w 0x9600280db087a 0x1b40dd831310bd 0x18e21e840304d2 0x1a72036c0290d25)) (q (w 0x1d60ef803f006a 0x1d5425382cd0f85 0x11ec2b587d28163 0x114413f82f90876) (w 0x11c423988bf0176 0x192c231840302aa 0x940368004819f 0x2c438e80d080db))) (q (q (w 0x78c13680cf08f2 0x9a4036834d0616 0x140ef80750d2a 0x9421e84030036) (w 0x784002401b800e 0xd3c29c401b8036 0x220c04884ea804b 0x77c00081e1004a)) (q (w 0x138c1a7863a804b 0x13e02785d880db 0x1d9c047843b00ca 0x65c03686550d76) (w 0x13fc0b3818d0e6e 0x116400484a30622 0x9c00080070806 0x5f409380230056))))) (q (q (q (q (w 0x10f41b381df1096 0x77203ac28904fe 0x8f40c48491067e 0x9425f80b3002e) (w 0x1c21e840300ea 0x5e425836702fa 0x220c26681db068d 0x10f4214842d01ca)) (q (w 0x10ec0d440258806 0x1a5c35d85d9011e 0x19401d834f0caa 0x9405d882b05d2) (w 0x10b421481370f4a 0x49c0158023002e 0xd9c08a802702fa 0x77c00084031096))) (q (q (w 0x5e21e800703c2 0x9ac381815501bd 0xa2419f80090c2e 0x220c0ea81db0b02) (w 0x2ac0ef843d0806 0x6ac04781d08047 0x195434b86bb085a 0x1cc2012c34f0676)) (q (w 0x9ec13c80250046 0x77c00084030156 0x8e00b843d03c2 0x9613582b509d5) (w 0x13a013c2790011 0xf8c047843b00d6 0x12ac27186550d76 0x124c0ba88bf02b2)))) (q (q (q (w 0x48c41283130586 0x9c087827d00a6 0x74c012871902fe 0x78413480071106) (w 0x8c00b81df0002 0xa2413f88310856 0x96201843d0852 0x14421d85730849)) (q (w 0xd3c32a86970356 0x10a4094827f004a 0x78421e84030856 0x1e2012c01704de) (w 0x1c0a013c34f069a 0x18c0aa86ab0996 0x10f4201840f117e 0x1832015c88303be))) (q (q (w 0x1b6c1d3803b904e 0x16e404a88ab04ce 0x13e32a86970356 0x37c05d81550e05) (w 0xb0c02784e303ee 0x9c44182a70056 0x5c011802508c6 0x77c000843d0806)) (q (w 0x5e002801b03c2 0x77c271803500b1 0xfc27540239106 0x78444180230d8e) (w 0x137c29c402383be 0x421e80230e3a 0x1b62011c88303be 0x6c02e802580b2)))))) (q (q (q (q (q (w 0xd442864027800a 0x8c013803f0d8e 0x6c0ef8001002e 0x125c0124017800a) (w 0x140f180168037 0x5e1d585c0800b 0x1002011c5210f91 0xe5425e40278602)) (q (w 0x1a3411c86028057 0xd61d383af0762 0x17c201fc2090a91 0xca2027c5ef0072) (w 0x9d4051823f0a4a 0x1b02029c2f900a2 0xc7202ec389073a 0xc12031c30b069a))) (q (q (w 0x240078013002a 0x7aa004c391071a 0xc3422740158382 0x1ae26c80e680cb) (w 0x1d632588b70cb9 0x73a007c00f06f1 0x133c37f848b0812 0x241c1c1800e812b)) (q (w 0x4c00740ab8726 0x4e07e8026801f 0x4c3a2862f001d 0xd5c007401381fa) (w 0x128426c83090976 0x39c22c8036804f 0x2c627186310e16 0x2ce1c28397001d)))) (q (q (q (w 0x166a05dc8a51071 0x20e426782a505ba 0x138c03940cf8226 0xc4c057834280e7) (w 0x346271890c815f 0x36e32a81f70cbd 0x3b206fc2df0de5 0xbe1a78005005e)) (q (w 0x39600283c10225 0x3ae059871900c5 0x3be00288ed0cad 0x1de2078c1e10c91) (w 0x4161eb86f905c6 0x30a089c3dd1275 0x24a061c04b0116 0x19419740938136))) (q (q (w 0x46008800080cb 0x81404dc09d0001 0x27632584ad00ea 0x197c23280050cad) (w 0xc601880008237 0x47e32e811d892e 0x2091c0b70c91 0xf440da412783be)) (q (w 0xbe43ef412d855a 0x4d6043816a825f 0x209bc2170001 0x73c00041218242) (w 0x2860e080a08273 0x204cc0990001 0x27c000413b839a 0x4f60e0821e813f))))) (q (q (q (q (w 0x203dc07b0001 0x102c0004097812e 0x51e0e088ce827f 0x21b20a6c20f0001) (w 0x704223414f8382 0x5660e083b882a7 0x2005c1c10015 0x14540004095812a)) (q (w 0x57600286bc8003 0x59e1c38399001d 0x1b2200bc55f002d 0x1bda0b5c15d0072) (w 0x9740cc416f8696 0x5d60af822103de 0x146201fc1ff007d 0xf1c19141798072))) (q (q (w 0x17c401586ce82fb 0xae0fc8203040a 0x116c00f81f91029 0x136430d86eb074e) (w 0x62623285a282ff 0x18da0bfc63102fd 0x636128819d0c86 0x1a020cac0a30ead)) (q (w 0x152426b41978f8e 0x88c45681268333 0x7f40cc41a790fa 0x9440b681a10e4a) (w 0xbbc114829d0b92 0x19640d3865f08ca 0x192c00286570c9a 0x17fc32483b101e2)))) (q (q (q (w 0xc2409e812682db 0x1f94089815502be 0x14078824510fa 0x4dc09081388333) (w 0x4de1da822a8243 0x1bca09cc3d70e31 0xc2c1e983d90a02 0x48c1a141a1869a)) (q (w 0x48e1a6830b0342 0x24c04b87830bc5 0x247a0d0c0f10c96 0x204c1b282f90e5a) (w 0x1432b83b50342 0x48c2ff80f10c96 0x154c0ac82be8343 0x21fc18a8093012e))) (q (q (w 0x24e1a6830b000a 0x4b404bc10501d5 0x19540d0865f09b2 0xd3418580050126) (w 0x8a417c88a28127 0xe9c002865708ca 0xc2c1a680931112 0x48c2ff80f10c96)) (q (w 0x1b40b180de820b 0xd3418581050caa 0xf5c07540df8126 0x222406f865f025a) (w 0xd3418580050126 0xa0c29f4093823e 0x195c08085590ee2 0x194c078864b000a))))))) (q (q (q (q (q (q (w 0xbfc2e784330126 0x186c32f40df87fe 0x173c3e2885505ba 0xfdc07c821302b6) (w 0x138c1c6807307f6 0x1432b811d00b2 0x24c32980f10c96 0x13f40bd407386a2)) (q (w 0x1e4c01841018b9e 0xa0c08080fd0bc6 0x29c002865708de 0x17fc018c0930ca6) (w 0xc0403240fd80e6 0x9440ad809d00ea 0x157c1148351053a 0x24c329818f0b96))) (q (q (w 0x197c078864b0cba 0xfec27184df0236 0x17fc1a880fd07f2 0x37c16f406580e6) (w 0x137c1a883e501b6 0x194c03a81310cbe 0x192c1c785e30126 0x1941c6865d01e2)) (q (w 0x17fc01880730bfe 0x1fd40b6403180e6 0x1e5c2cf86490abe 0x186426c80e706ca) (w 0x195408f80930ca6 0x3bc32940658062 0x195404980650cbe 0x3bc32f40658062)))) (q (q (q (w 0x1942f1839b00d6 0x24c3298619023e 0xc1a018c0310caa 0x154199865500fa) (w 0xc41d385ff014e 0x194c00286570506 0x24e408940658126 0x128426c80650332)) (q (w 0x1432b85c50cbe 0x24c3298031074e 0x1942018c11f0c92 0xa632480310052) (w 0xd3c2ca81930525 0xfdc11b83628063 0xc2032c4890682 0x592018c005055a))) (q (q (w 0xe0400440738e12 0x1d624c815c8013 0x24e1c884e704a5 0x12ea04ec1e90051) (w 0x36e25087cf028e 0x37e375823d045d 0xf60e384fb0079 0xf1c0ec86ff0685)) (q (w 0x208a073c4df069e 0xd3c07381d9054e 0x208433f40e7800a 0x1b1401c86d081df) (w 0x101c00b85b68073 0x16ea00bc1ab0b46 0x1a5401481ab086e 0x1436484650f32))))) (q (q (q (q (w 0x10dc17c840681e3 0x1b2401484650356 0x1dc421340fd800a 0x5c2d782b90203) (w 0x3c407e83e70b46 0xa421b86a50d96 0x1b2423287990d2a 0xd943854017800a)) (q (w 0x118c02f884708a2 0x1b2421b82f902fe 0x1a5401481ab000a 0x1b4426c84a10f32) (w 0x147200bc127002e 0x72c0638417125e 0x6ac21b80510a0a 0x18448186b280bf))) (q (q (w 0x2c41a286d103f2 0x1a540d580050d92 0x1b1c1c680290f32 0x2c624c86b9002e) (w 0x88c094815903b9 0x17ec262842301ba 0xb40a987090efa 0x128c2aa855908ca)) (q (w 0x231435986d10912 0xac42d870b096e 0xd441c680b108a2 0x10dc24c86b9060e) (w 0x1a540d580050d92 0x1b1c27180290f32 0x5e3408127002e 0x9c00789390279)))) (q (q (q (w 0x21f4041815502be 0x128400287e51256 0x78c340402789b2 0x6b441e4017802e) (w 0xae36d86d30bb2 0xa2041c9110051 0x68c2a440b18886 0x237c1288257044a)) (q (w 0xf5c00740f1833a 0xe6c02e40fd87a2 0xc741cd80a080bb 0xf1c01b40a18642) (w 0x39626f80e4806f 0xafa05ac3d90169 0x141954105800a 0x46e00288388227))) (q (q (w 0x23208ec4db0299 0x5540ba408d875a 0xa60f18028823f 0x52091c1430281) (w 0x26409040158286 0xf2430440998916 0x169c22441218d72 0x14414185830efa)) (q (w 0x1a0a094c77106b6 0xc2c04b4131824e 0xc2c420884c812f 0x120c17a81b6827b) (w 0x506232843900c2 0x50e02481190371 0x51e0d584b902c1 0x1d2c28f85570079)))))) (q (q (q (q (q (w 0x13ec0a381170a9e 0x45e0d584370286 0x50e1e3837f1151 0x117409282790f69) (w 0x13541718142824b 0xf1c185834b0d5e 0x341e6800e8287 0x51e1e5800e801b)) (q (w 0x122444888330681 0xda0a6c4d309aa 0x128426d82f11272 0x56e22c88b2806f) (w 0x1de03b817d001d 0x38c070806f0191 0x38617c81888193 0x38e38b822d0e71))) (q (q (w 0x1364250893901f9 0x14a4064415f80d6 0x38c3b585cb030a 0xb3a064c15108da) (w 0x57a071c59f0b4a 0x1cc2c94151800e 0x1ce17683b307de 0x1c2c035845901f9)) (q (w 0x586014867e82bf 0x4bc1f741638932 0x8c426412f85f2 0x4bc1f7827f0b3e) (w 0x9bc1d3834d05f2 0x524031881300fa 0x8e003836502c6 0x8c01484350d09)))) (q (q (q (w 0x117c0a74023800a 0x1c5426c80fd01b6 0x1c002870b00d6 0x564005813c81fb) (w 0xc2c1a68813005a 0xb624b80e88017 0x512074c1c30b3d 0x52440983a700fa)) (q (w 0x1d4003812f85f2 0x1b120a2c02306ca 0xabc01e414f82a2 0x14843e584250102) (w 0x53c07085b70abe 0x10dc0d586a10d7e 0x1b0c463807d1026 0x8c1b2807d1026))) (q (q (w 0x2a01ec145092e 0xf402f400b800a 0x8e24c81450046 0x217201ec21b0da5) (w 0x71400a80eb05c2 0xea075c34d0f3e 0x138c09981ab08ca 0x138c36d803b874e)) (q (w 0x204c022815101d6 0xf4126814900c6 0x3c2022c007000a 0xbec3a385a31206) (w 0xd5401b85d70d8a 0x1aec21b834f09c6 0xf419380450d7e 0x1a0a01bc007000a))))) (q (q (q (q (w 0x2c426e80458052 0x13720a2c34d01e3 0x1aec1a7814f8162 0x8cc2c68037028a) (w 0x34c0118365095a 0x7cc032811a806f 0x137c07283c707ee 0x8c01b801a828b)) (q (w 0x157c03340378932 0x168c03285b70976 0x512033c3f705d6 0x180a0a2c34f000a) (w 0x247a0acc78d0452 0x15541d381210e12 0xc9c3a386b300ce 0x93407e86c5000a))) (q (q (w 0x17bc101806d09c6 0xd3c26e84330016 0x2c0ae86bb02c2 0x75c3044163804a) (w 0x58e24b816282cb 0x58a0a7c14f0049 0xdc01183650932 0x1a5c1b7869c8047)) (q (w 0xbe431140378d26 0x1a5c34c81330c0a 0xd940318149000a 0x13941204133800e) (w 0xd94031800b0266 0x62c0ca41338046 0x97c2eb821105ae 0x12f411a817708a2)))) (q (q (q (w 0x10dc10a876d01ea 0x43428e40f5800e 0xdac47e80c70766 0x1a842f788c706ea) (w 0x1822086c05105f2 0xbe408680f50c46 0xd940ae8747086e 0x126427284ad000a)) (q (w 0x27401181330662 0x1e401181330662 0x8c1b040f58266 0x1c1b2812e821b) (w 0x27407a801b025f 0x3d401680f5021a 0x1a7c0a880fc805b 0x3f6003815e81eb))) (q (q (w 0x179a086c36504c2 0x3d2099c68d0cb6 0x3d60118365021a 0x52403183d10271) (w 0x1c1b2869f006e 0x4bc0f080ee806f 0x8c07a8037013a 0xb601184e1005a)) (q (w 0xde1df83c502dd 0xb41a783e5029d 0x1940f84063892e 0x104c08a82fc81df) (w 0x12dc15d81f9090e 0x14422c8401020e 0x3bc1e2800f0126 0x1b4002834f09d2))))))))) (q (q (q (q (q (q (q (w 0x41a049c00b118e 0x3c04980ff042a 0x1403680ef078a 0x18c04884e9069e) (w 0xcc2048c02d06ca 0x1e04063400b8016 0x1a4c25b808f08a2 0x11941a7814900ca)) (q (w 0x51434f80050d32 0xcc2032c00700da 0x10dc17d8065006e 0xaa402680050d32) (w 0x1c3c00580130baa 0x125c1a783e5004a 0xb401180630122 0x1bc1d0400b86ca))) (q (q (w 0x55c063818303da 0x94409a80d704ae 0x1d52009c203010e 0x1c1554023800e) (w 0x13600386ea805b 0x17b2031c0070239 0x1c02d4065800e 0x1b6003871280b7)) (q (w 0x1622020c0070081 0x1c035406f800e 0x1e00380de80d7 0x4a048c20106b1) (w 0x582009c5090a4e 0xb52049c499069a 0x35e00286bd00be 0x1f840cf81370195)))) (q (q (q (w 0xa1c290870909ea 0x211c465859f0b26 0x20417c80510f2e 0x1af421d80d70116) (w 0x143a386bf0d42 0x4ac0c3814a8103 0x32e0f084f28117 0x6ac07440d7869a)) (q (w 0x1af4349879700be 0x1421d849900a2 0x157c3a187a681bf 0xfc4423859f08c6) (w 0xd3406b80de81d3 0xd341a7809300f2 0xa434240938016 0x2c424f40d7800a))) (q (q (w 0x2cc42987d88163 0x1dc4426887704fe 0x1e5c0ab85970146 0x2c0b0830b05f2) (w 0x179c43d867e81df 0x3be21a80ee81eb 0x1f4043802901e9 0x126404980d701de)) (q (w 0x3bc01481c881df 0xb605a802c81df 0x1b1207ac30b00a5 0x23c06640818102) (w 0x206193844b0102 0x37a04bc4d9012d 0x20409680970196 0x23c07d4081800a))))) (q (q (q (q (w 0x3bc2258081019a 0x3c4005c0930016 0x206005801b0126 0x28c05b80d50c19) (w 0x3ac01d80a0811f 0x42c082813d0006 0x1a5c0d58683011e 0x1436986db07d2)) (q (w 0xdc02040038616 0x1eac01dc315071a 0x3a001c30b0006 0x3e1e280370716) (w 0x2c04980030035 0x482001c08100a2 0x8c403383a7104e 0x6ac2718005064e))) (q (q (w 0xf143a88164806f 0x242aa82230452 0x80c0b182570536 0x119424c803701a6) (w 0x32c00a83310356 0xc421d84b300ea 0x2c040800300f2 0xe005801b0126)) (q (w 0x14096809700f1 0x2c04980030036 0x5412c80768013 0xf1c26f814d01ce) (w 0xc0048005025a 0xdf2001c0930102 0xa433c4009800a 0x168c09485ae8017)))) (q (q (q (w 0x245c26b40378356 0x12c023844d11aa 0x1e4c1ba80a5056e 0x12e14182f9010e) (w 0x145a033c91707dd 0x245c06c4075907e 0xebc03a80c7008e 0x11e3c980a5010e)) (q (w 0x1d614184390eed 0x1de2fa88ed0bf1 0x1a1203cc8ed0d31 0x1a3433d8687008e) (w 0xc00b868300ee 0x7c0144047800a 0x4a040c3af0406 0x4e2cf855f0a42))) (q (q (w 0x23e101828f0051 0x125c05640938d2e 0xa4400182d9000a 0x2040f08698812f) (w 0x5c00288ed0d0a 0xc00b80770006 0x4c3cb4081800a 0x78434f80138096)) (q (w 0x1ba417c8435008e 0x1dc04086e30d6a 0x11e0018017000a 0x21c34181e10125) (w 0x11e023804b8be6 0x11e023801b012e 0x19a03bc0790d3d 0x12840028685006a)))))) (q (q (q (q (q (w 0x10d4009407985f2 0x1e434386850cf2 0x5c33d800505f2 0x24ac05940798006) (w 0x1bc4307824501b6 0x5c002816b010e 0x692040c4d90006 0x24e1d383b10fea)) (q (w 0x136404984410051 0x1a42e640938506 0x232c0cd81af0086 0xd9408182dd108e) (w 0x1fd408d846305d2 0xe9c1d8861b00d6 0x19c17c84a109b2 0x20414184350126))) (q (q (w 0xc00b82f903c2 0x36a021c04700f2 0x1aa033c3dd0166 0x215c1d3859308d6) (w 0x19a02ac28300aa 0x17740f08627048a 0x12fc02a80a70bce 0x142fa804f09b2)) (q (w 0x11c0218003002e 0x7e1d3801e8087 0x12a023c087011d 0xc16c40438086) (w 0x27402882b680cf 0xbe41418435010e 0x1ac4372801280d3 0xd8424b843505f2)))) (q (q (q (w 0x10c033800900d2 0x2424b85f68013 0xb62004c04b0086 0x302009c003002e) (w 0x46408840438e22 0x45c0fd84fb0092 0x10dc02183fd0152 0x1c3c0584043875e)) (q (w 0x4c0bc82d506a2 0x1a32024c00907ca 0xe9c0a985c501ca 0xd1412d83fb0bf6) (w 0x1402480150d0a 0xb541a8838d0e1e 0xf94012801302f2 0xfda00ac4970012))) (q (q (w 0x145c17586fb106e 0x14414180c7056e 0xd4429886990052 0x1c3c16a81e1071a) (w 0xf940028179004a 0x21c0098015092e 0x5c00d40138012 0x1a1200ac3e50006)) (q (w 0x84c006401b800a 0xd441c683fb0802 0x65c2e9876101f2 0x21c10187931232) (w 0x9400d84e30006 0x24009801507ca 0x360098047092e 0x179a009c1e10bcd))))) (q (q (q (q (w 0x156435940158052 0x13741ef81f90252 0x6ac1a884e30bd6 0x142fa84370bd2) (w 0x940bc804f002a 0x4c00185f107ca 0x2624b800d0012 0x2a006c0170d9d)) (q (w 0x784342400b813a 0x23b40994013800a 0x34c1cd81e10d06 0x540f0868a802b) (w 0x4c001800d0012 0x162c41f85688027 0xe6c03583a70506 0x1a6434e807705f2))) (q (q (w 0x1421d80130d2e 0x2c001800d0012 0x1a4c0f087608017 0x340bc800b0d86) (w 0x1ff427d400b8006 0x148437d85c10c2a 0xfbc2cf85930abe 0x4e17c83af0e52)) (q (w 0x5606b88ed0089 0x65c12388b50fb9 0x15403683a708a2 0x128426c806b0e16) (w 0x35c21a82f90d1a 0x3400480150736 0x1a2c02280290006 0x7e400f40158052)))) (q (q (q (w 0x4c371871500d6 0xe6c00286dd0d5a 0x5e14182848027 0x894359809100c1) (w 0x15542d682f7044e 0xebc38384070ed6 0x7e21b81ab08ca 0x70c35385cb0c55)) (q (w 0x2a402180bd0496 0x10dc1d78465080e 0x161c13240438356 0x6ac1d784a50086) (w 0x5c0094043886e 0x54001800d0012 0x5c37040138016 0xc00680050026))) (q (q (w 0x1c2009c00b002a 0x15a42ba80c30ac2 0x215c1db82f50a2e 0x10dc2e282d306be) (w 0x1a4200bc0510506 0x215c228804d0b5a 0x1b6c26c870b0566 0x1aa41418683002e)) (q (w 0x1436984370daa 0xc00681ab02f2 0x502022c0250736 0x16c0b480f30b5a) (w 0xb4c01583a7076e 0x1aa40d584bf0b8a 0xae02886d3086e 0xac36d8245004d))))))) (q (q (q (q (q (q (w 0x18340128005049a 0x11405180a70d06 0xc00680090026 0x1d82009c00b002a) (w 0x340bc86c30052 0x1efa00ac0130006 0x1acc026855b08c6 0x1c2c0fc821d08a2)) (q (w 0x9e26c81ab0e2a 0x9c02e82cb000d 0x7c01c84d90ec2 0x1aec00a84370012) (w 0x2c361800502d6 0xc00681790026 0x1364495805c800f 0x182401c8027048a))) (q (q (w 0x1c05380430ec2 0x2c0048015086e 0x1aec361800502d6 0xc00681790026) (w 0x3742fd8152800f 0x138c1ca8345038a 0x16418388d706a2 0x51a005c009000e)) (q (w 0xe4072806b02b6 0x5e400581608027 0x182200ac003001a 0x28c1d385d700b6) (w 0x5c2e283710a6e 0xa0c0d586a10d7e 0x1940aa801300a2 0xf9401e83950ec2)))) (q (q (q (w 0xb542718009000a 0x5e4005800700b2 0xe00a8003001a 0xfe417582d1006d) (w 0x1e23285c5074e 0x2e2001c4970005 0x742b240098ec2 0x2e17985110756)) (q (w 0x632009c3730545 0x115a005c00b0a8e 0xc041401585ea 0x10e407a8024802f) (w 0xd3400b80050dc2 0x7e04f8298803b 0x2a012c03b0211 0x38c045851105e6))) (q (q (w 0x1c2429d855d0b3e 0x145c28e851f0a42 0x94098400b8872 0xc00b801d08ea) (w 0x214019807e803b 0x1ef446583290752 0xbe4141807500be 0x96028843b011a)) (q (w 0xd12013c0030579 0xa600183070276 0x23b4015c1270d09 0x340988003000a) (w 0xc0138029003a 0xde001824e8067 0x9422080350cf1 0x19ec34385e705f2))))) (q (q (q (q (w 0x13642508127027e 0xa0c00b843b006e 0x7400680270066 0x9c01481310006) (w 0xc002802b0006 0x960018932803b 0x64200fc003003d 0x32401f40278356)) (q (w 0xda400981ff0a46 0x8a402b87f906e6 0xb40b34029876a 0xc185800100f6) (w 0x401486028003 0x6343867b01a6 0x31c051807d017d 0x1fe400586030fc2))) (q (q (w 0x14400087b10bce 0x1a1c342868300e6 0xc2c33d8005095a 0x741a6801f002e) (w 0x1a143d881588003 0x3c445810f015e 0x12b400080310022 0x7c00b8005003a)) (q (w 0x1a0a000c003069a 0x10ec1a6830b00a6 0x25408f80228017 0x127c01780bb0492) (w 0x441a684df0286 0x3b417180050042 0x2bc34680030226 0x222c0208123021e)))) (q (q (q (w 0x40058031001e 0x12b41a68017003e 0x1a041268005003a 0x2e49986788003) (w 0x4a000c0030002 0x1dd400c8329089a 0xa0c02f82f9011a 0x7421b81ab00a2)) (q (w 0x1a1c00b80010cf6 0x1a32007c0050d0a 0x180c0c080f7000e 0xd6c2b8852106da) (w 0x26c1c7832504de 0x4a42ac80270bce 0x10dc007868306a2 0xc5c00b86850356))) (q (q (w 0x433d8005003a 0x49c001800b0006 0xd9407440018006 0x46a003c4d901fa) (w 0x3e1ed80b51122 0x402006c1790019 0x38442385af0632 0xbe4000867f127a)) (q (w 0x5c02f81ab086a 0x32008c0050d0a 0x433f868b000e 0x14342843505f2) (w 0x4434680170356 0x2c000867f092a 0xc09340058006 0x2e0018062800f)))))) (q (q (q (w 0x5ca001c0030131 0x5c01286790356 0x1e7415386fe801b 0x31404480a30156) (w 0x88c3f783c7018e 0x51433c814d0356 0xf1c1a7802509be 0x14341800d0d1a)) (q (w 0x5c02880010cfe 0x54030400d882a 0x15242d885a90b46 0x4ac0b881fd0a3a) (w 0x72c14787ff018e 0x1a2c06885e70112 0x1194028843b0d0e 0x9433c84950356))) (q (q (w 0x433f8017069e 0x1a0c00686030792 0xc1d24011800a 0x5f2001c001024a) (w 0xc11d80cf01ee 0x534007806f021e 0xc426f8145015e 0x44346800b069e)) (w 0x105400686030792 0x6c00286830002 0x380010012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h27 h28 h36 h44 h56 h58 h59 h64 h92 h100 h114 h120 h123 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1511,Z2487,Z3964⟩,⟨(R u12 Z462 12),(R u36 Z1770 36),(R (R u56 Z2883 56) u64 64),(R Z4055 u27 27)⟩,⟨Z823,Z2052,Z3331,Z823⟩,⟨(R u21 Z1130 21),Z2358,Z3716,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1550,Z2626,(R Z3986 u27 27)⟩,⟨(R Z506 u76 76),(R u37 Z1875 37),(R u121 Z3132 121),Z4081⟩,⟨Z926,(R Z2167 u122 122),Z3439,Z926⟩,⟨(R u56 Z1191 56),Z2377,Z3784,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1596,(R u124 Z2682 124),Z4014⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1936 101),Z3231,Z4119⟩,⟨Z986,(R Z2217 u123 123),Z3517,Z986⟩,⟨Z1288,Z2411,Z3880,Z1288⟩⟩,⟨⟨(R Z378 u16 16),Z1659,(R Z2803 u120 120),(R Z4034 u27 27)⟩,⟨(R Z748 u16 16),(R u101 Z1995 101),(R u124 Z3297 124),Z4152⟩,⟨(R u85 Z1068 85),(R u101 Z2317 101),Z3620,(R u85 Z1068 85)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z2430,Z3942,(R u124 (R u92 Z1427 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1515,(R u114 Z2583 114),Z3970⟩,⟨(R u12 Z472 12),Z1808,(R u121 Z2940 121),(R Z4060 u27 27)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2063 u100 100) u120 120),Z3339,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1156 85),Z2365,Z3724,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1563,(R Z2641 u123 123),Z3992⟩,⟨(R u12 Z521 12),(R u101 Z1891 101),(R u121 Z3144 121),Z4085⟩,⟨Z936,Z2188,Z3467,Z936⟩,⟨Z1199,Z2383,Z3817,Z1199⟩⟩,⟨⟨(R u12 Z155 12),Z1600,(R u101 (R u85 Z2736 85) 101),(R Z4018 u27 27)⟩,⟨(R Z643 u5 5),(R u101 Z1941 101),(R (R Z3236 u59 59) u64 64),Z4126⟩,⟨(R Z1013 u28 28),(R Z2222 u123 123),Z3525,(R Z1013 u28 28)⟩,⟨(R u92 Z1316 92),Z2415,Z3885,(R u92 Z1316 92)⟩⟩,⟨⟨Z404,(R u101 (R u65 Z1698 65) 101),(R u56 Z2815 56),Z4039⟩,⟨Z771,(R u101 Z2000 101),(R u124 Z3309 124),Z4160⟩,⟨Z1076,Z2332,Z3652,Z1076⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R Z2456 u44 44) u64 64),Z3946,(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1536,(R (R u114 Z2591 114) u122 122),Z3976⟩,⟨Z484,(R Z1813 u100 100),(R u121 Z2944 121),Z4066⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2102 121),Z3417,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),Z2369,Z3756,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1585,(R Z2646 u123 123),Z3998⟩,⟨Z554,(R u101 (R Z1904 u69 69) 101),Z3186,Z4099⟩,⟨Z969,(R (R Z2195 u44 44) u59 59),Z3500,Z969⟩,⟨Z1216,Z2389,Z3829,Z1216⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2753,Z4023⟩,⟨(R Z665 u69 69),(R u37 Z1969 37),(R Z3259 u123 123),Z4132⟩,⟨(R u21 Z1044 21),(R u124 Z2261 124),Z3570,(R u21 Z1044 21)⟩,⟨(R u92 Z1368 92),Z2420,Z3901,(R u92 Z1368 92)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z1723 36),Z2850,Z4044⟩,⟨Z776,(R u56 Z2019 56),Z3319,Z776⟩,⟨(R u21 Z1081 21),Z2342,Z3660,(R u21 Z1081 21)⟩,⟨(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3951,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1544,(R (R Z2615 u49 49) u59 59),Z3982⟩,⟨Z502,(R (R u36 Z1840 36) u44 44),(R u58 (R u57 Z2956 57) 58),Z4072⟩,⟨Z897,Z2135,Z3433,Z897⟩,⟨Z1180,Z2373,Z3761,Z1180⟩⟩,⟨⟨(R u65 Z118 65),Z1589,(R u36 Z2657 36),Z4004⟩,⟨Z558,(R u37 Z1910 37),(R Z3206 u122 122),Z4114⟩,⟨Z981,Z2201,Z3510,Z981⟩,⟨(R u121 Z1274 121),Z2399,Z3854,(R u121 Z1274 121)⟩⟩,⟨⟨Z331,(R u92 Z1638 92),(R u114 Z2796 114),Z4028⟩,⟨Z698,(R u101 Z1985 101),(R u124 Z3291 124),Z4139⟩,⟨(R u85 Z1062 85),(R u101 Z2307 101),Z3616,(R u85 Z1062 85)⟩,⟨(R u92 Z1373 92),Z2426,Z3909,(R u92 Z1373 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u114 Z1757 114),(R Z2856 u120 120),(R Z4050 u27 27)⟩,⟨Z812,(R u56 (R u36 Z2028 36) 56),Z3323,Z812⟩,⟨(R u85 Z1107 85),Z2352,Z3668,(R u85 Z1107 85)⟩,⟨Z1500,Z2483,Z3960,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,(R u121 (R u114 Z2516 114) 121),(R Z3965 u27 27)⟩,⟨(R u12 Z463 12),(R u36 Z1773 36),(R (R u56 Z2884 56) u64 64),(R Z4056 u27 27)⟩,⟨(R Z826 u76 76),(R (R Z2058 u100 100) u120 120),Z3333,(R Z826 u76 76)⟩,⟨(R u21 Z1131 21),Z2359,Z3719,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1553,Z2630,Z3987⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z4082⟩,⟨(R u114 Z927 114),(R Z2168 u122 122),Z3449,(R u114 Z927 114)⟩,⟨Z1193,Z2379,Z3791,Z1193⟩⟩,⟨⟨Z141,Z1597,(R u124 (R u114 Z2688 114) 124),Z4015⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4122⟩,⟨Z989,(R Z2219 u123 123),Z3519,Z989⟩,⟨Z1305,Z2412,Z3881,Z1305⟩⟩,⟨⟨Z388,(R u37 (R u1 Z1666 1) 37),Z2806,Z4035⟩,⟨(R Z749 u16 16),(R u101 Z1996 101),(R u124 Z3302 124),Z4153⟩,⟨(R u85 Z1069 85),Z2325,Z3632,(R u85 Z1069 85)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z2432,Z3943,(R u124 (R u92 Z1429 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1516,(R u114 Z2586 114),Z3971⟩,⟨(R u12 Z473 12),Z1809,(R u121 Z2941 121),(R Z4063 u27 27)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2093 121),Z3341,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1158 85),Z2366,Z3746,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1569,(R Z2642 u123 123),Z3995⟩,⟨(R Z538 u27 27),(R u101 Z1894 101),Z3155,Z4086⟩,⟨Z943,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3488,Z943⟩,⟨(R u56 Z1200 56),Z2385,Z3823,(R u56 Z1200 56)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1601,(R u101 (R u85 Z2742 85) 101),Z4019⟩,⟨Z645,(R u37 Z1959 37),Z3239,Z4127⟩,⟨(R Z1014 u28 28),Z2250,Z3564,(R Z1014 u28 28)⟩,⟨(R u92 Z1325 92),Z2416,Z3886,(R u92 Z1325 92)⟩⟩,⟨⟨Z405,(R u101 (R u65 Z1703 65) 101),Z2823,Z4040⟩,⟨Z772,Z2011,(R Z3314 u120 120),Z4161⟩,⟨(R u21 Z1077 21),Z2333,Z3654,(R u21 Z1077 21)⟩,⟨(R u92 (R Z1441 u76 76) 92),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3947,(R u92 (R Z1441 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1541,(R (R u114 Z2592 114) u122 122),Z3979⟩,⟨Z491,(R Z1814 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4068⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2106 121),Z3424,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2370,Z3758,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1586,Z2647,Z3999⟩,⟨Z555,Z1905,Z3187,Z4100⟩,⟨Z971,(R (R Z2196 u41 41) u59 59),Z3505,Z971⟩,⟨(R Z1230 u120 120),Z2390,Z3830,(R Z1230 u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1630 u16 16) u64 64),(R u56 Z2767 56),Z4024⟩,⟨Z671,(R u37 Z1971 37),(R Z3260 u123 123),Z4134⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2271 u76 76) u100 100),Z3613,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1369 92),Z2421,(R Z3902 u27 27),(R u92 Z1369 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u36 Z1727 36),Z2851,Z4045⟩,⟨Z805,(R u36 Z2022 36),Z3320,Z805⟩,⟨(R u21 Z1083 21),Z2343,Z3663,(R u21 Z1083 21)⟩,⟨(R u85 Z1484 85),Z2472,Z3952,(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1545,(R (R Z2616 u49 49) u59 59),Z3983⟩,⟨Z503,(R (R u36 Z1842 36) u44 44),(R u124 (R u92 Z3096 92) 124),Z4074⟩,⟨(R Z908 u50 50),(R (R Z2139 u41 41) u44 44),Z3434,(R Z908 u50 50)⟩,⟨Z1182,Z2374,Z3762,Z1182⟩⟩,⟨⟨(R u65 Z127 65),Z1591,(R u56 (R u36 Z2666 36) 56),Z4006⟩,⟨(R Z559 u76 76),(R u101 Z1932 101),(R Z3207 u122 122),Z4115⟩,⟨Z982,Z2205,Z3512,Z982⟩,⟨(R u121 Z1277 121),Z2401,Z3861,(R u121 Z1277 121)⟩⟩,⟨⟨Z334,(R u92 Z1644 92),(R u114 Z2797 114),Z4029⟩,⟨Z700,(R u101 Z1986 101),Z3293,Z4140⟩,⟨(R u85 Z1064 85),(R u101 Z2310 101),Z3617,(R u85 Z1064 85)⟩,⟨(R u92 Z1375 92),Z2427,Z3916,(R u92 Z1375 92)⟩⟩,⟨⟨Z455,(R u114 Z1758 114),(R (R u56 Z2880 56) u64 64),(R Z4051 u27 27)⟩,⟨Z817,(R u56 (R u36 Z2030 36) 56),Z3325,Z817⟩,⟨(R u85 Z1108 85),Z2354,Z3670,(R u85 Z1108 85)⟩,⟨Z1501,Z2484,Z3961,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1513,(R u114 Z2579 114),Z3966⟩,⟨(R u12 Z470 12),(R u36 Z1774 36),(R (R u56 Z2885 56) u64 64),(R Z4058 u27 27)⟩,⟨(R Z829 u76 76),(R (R Z2060 u100 100) u120 120),Z3335,(R Z829 u76 76)⟩,⟨(R u21 Z1132 21),Z2361,Z3721,(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1557,Z2636,Z3988⟩,⟨(R u12 Z516 12),(R u101 Z1889 101),(R u121 Z3138 121),Z4083⟩,⟨(R u114 Z928 114),(R Z2169 u122 122),Z3452,(R u114 Z928 114)⟩,⟨(R u56 Z1195 56),Z2380,Z3792,(R u56 Z1195 56)⟩⟩,⟨⟨(R u12 Z149 12),Z1598,(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1938 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4123⟩,⟨(R Z1010 u28 28),(R Z2220 u123 123),Z3521,(R Z1010 u28 28)⟩,⟨(R (R Z1309 u25 25) u28 28),Z2413,Z3883,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z402,(R u37 (R u1 Z1672 1) 37),(R u56 Z2811 56),Z4036⟩,⟨Z751,(R u101 Z1997 101),(R u124 Z3303 124),Z4158⟩,⟨(R u85 Z1073 85),Z2329,Z3635,(R u85 Z1073 85)⟩,⟨(R u124 (R u92 Z1433 92) 124),Z2435,Z3944,(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1530,(R (R u114 Z2588 114) u122 122),Z3972⟩,⟨(R u12 Z474 12),Z1810,(R u121 Z2942 121),(R Z4064 u27 27)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2096 121),Z3372,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),Z2367,Z3749,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1573,(R Z2644 u123 123),Z3996⟩,⟨Z550,(R u101 Z1895 101),Z3158,Z4089⟩,⟨Z946,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3491,Z946⟩,⟨(R u56 Z1201 56),Z2387,Z3826,(R u56 Z1201 56)⟩⟩,⟨⟨(R u12 Z158 12),Z1606,(R u101 (R u85 Z2745 85) 101),Z4020⟩,⟨Z647,(R u37 Z1960 37),Z3245,Z4128⟩,⟨(R Z1015 u28 28),(R u124 Z2252 124),Z3568,(R Z1015 u28 28)⟩,⟨(R u92 Z1326 92),Z2417,Z3897,(R u92 Z1326 92)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 (R u65 Z1704 65) 101),Z2824,Z4041⟩,⟨Z773,(R u36 Z2016 36),Z3317,Z4167⟩,⟨(R u21 Z1078 21),Z2340,Z3656,(R u21 Z1078 21)⟩,⟨(R u21 Z1461 21),(R (R Z2459 u16 16) u64 64),Z3948,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1542,Z2594,Z3980⟩,⟨Z492,(R u36 Z1819 36),(R u58 (R u57 Z2952 57) 58),Z4069⟩,⟨Z883,Z2112,Z3427,Z883⟩,⟨(R u85 Z1170 85),Z2371,Z3759,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1587,(R u56 (R u36 Z2653 36) 56),Z4000⟩,⟨Z556,(R u37 Z1906 37),Z3198,Z4101⟩,⟨Z972,Z2197,Z3508,Z972⟩,⟨(R u121 Z1268 121),Z2392,Z3831,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u56 Z2768 56),Z4025⟩,⟨(R Z692 u16 16),(R u37 Z1972 37),(R Z3262 u123 123),Z4135⟩,⟨(R u85 Z1060 85),Z2276,Z3614,(R u85 Z1060 85)⟩,⟨(R u92 Z1370 92),Z2424,Z3903,(R u92 Z1370 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1737 u50 50),Z2852,Z4048⟩,⟨Z806,(R u56 (R u36 Z2023 36) 56),Z3321,Z806⟩,⟨(R u85 Z1103 85),Z2344,Z3665,(R u85 Z1103 85)⟩,⟨(R u85 Z1487 85),Z2475,Z3954,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1546,(R (R Z2618 u49 49) u59 59),Z3984⟩,⟨Z504,(R (R u36 Z1843 36) u44 44),(R u124 (R u92 Z3097 92) 124),Z4077⟩,⟨(R u114 Z922 114),(R Z2164 u122 122),Z3436,(R u114 Z922 114)⟩,⟨Z1187,Z2375,Z3763,Z1187⟩⟩,⟨⟨(R u65 Z128 65),Z1592,(R u124 (R u114 Z2675 114) 124),Z4008⟩,⟨(R u12 Z567 12),(R u101 Z1933 101),(R Z3210 u122 122),Z4117⟩,⟨Z983,Z2207,Z3514,Z983⟩,⟨(R u121 Z1280 121),Z2404,Z3868,(R u121 Z1280 121)⟩⟩,⟨⟨Z344,Z1646,(R u114 Z2798 114),Z4032⟩,⟨Z709,(R u101 Z1987 101),Z3294,Z4148⟩,⟨(R u85 Z1065 85),(R u101 Z2311 101),Z3618,(R u85 Z1065 85)⟩,⟨(R Z1393 u123 123),Z2428,Z3940,(R Z1393 u123 123)⟩⟩,⟨⟨Z459,(R Z1760 u100 100),(R (R u56 Z2881 56) u64 64),(R Z4052 u27 27)⟩,⟨Z818,(R u56 Z2031 56),Z3327,Z818⟩,⟨(R u85 Z1109 85),Z2355,Z3680,(R u85 Z1109 85)⟩,⟨Z1503,Z2485,Z3962,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1514,(R u114 Z2580 114),Z3968⟩,⟨(R u12 Z471 12),(R u36 Z1775 36),(R u121 Z2939 121),(R Z4059 u27 27)⟩,⟨Z830,(R (R Z2062 u100 100) u120 120),Z3337,Z830⟩,⟨(R u21 Z1133 21),Z2362,Z3722,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1562,Z2639,Z3991⟩,⟨(R u12 Z519 12),(R u101 Z1890 101),(R u121 Z3143 121),Z4084⟩,⟨Z930,Z2170,Z3458,Z930⟩,⟨(R u56 Z1197 56),Z2382,Z3816,(R u56 Z1197 56)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1599,(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1939 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4124⟩,⟨(R Z1011 u28 28),(R Z2221 u123 123),Z3524,(R Z1011 u28 28)⟩,⟨(R u92 Z1315 92),Z2414,Z3884,(R u92 Z1315 92)⟩⟩,⟨⟨Z403,(R u101 (R u65 Z1692 65) 101),(R u56 Z2814 56),Z4037⟩,⟨Z759,(R u101 Z1998 101),Z3306,Z4159⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2330,Z3641,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),Z2437,(R Z3945 u27 27),(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1533,(R (R u114 Z2589 114) u122 122),Z3974⟩,⟨(R u12 Z475 12),Z1811,(R u121 Z2943 121),Z4065⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2100 121),Z3399,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2368,Z3752,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1583,(R Z2645 u123 123),Z3997⟩,⟨Z551,(R u101 Z1898 101),Z3178,Z4090⟩,⟨(R Z962 u27 27),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3495,(R Z962 u27 27)⟩,⟨(R u56 Z1202 56),Z2388,Z3828,(R u56 Z1202 56)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z4021⟩,⟨Z648,(R u37 Z1961 37),(R Z3258 u123 123),Z4131⟩,⟨(R u92 Z1017 92),(R u124 Z2255 124),Z3569,(R u92 Z1017 92)⟩,⟨(R Z1339 u122 122),Z2418,Z3900,(R Z1339 u122 122)⟩⟩,⟨⟨(R u1 Z417 1),Z1712,Z2849,Z4043⟩,⟨Z775,(R u56 (R u36 Z2017 36) 56),Z3318,Z775⟩,⟨(R u21 Z1080 21),Z2341,Z3658,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3950,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨Z35,Z1543,Z2613,Z3981⟩,⟨Z495,(R (R u36 Z1839 36) u44 44),(R u58 (R u57 Z2953 57) 58),Z4070⟩,⟨Z894,Z2117,Z3432,Z894⟩,⟨(R u85 Z1171 85),Z2372,Z3760,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1588,(R u56 Z2654 56),Z4003⟩,⟨Z557,(R u37 Z1907 37),(R Z3205 u122 122),Z4102⟩,⟨Z980,Z2198,Z3509,Z980⟩,⟨(R u121 Z1271 121),Z2394,Z3832,(R u121 Z1271 121)⟩⟩,⟨⟨Z300,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2778 u50 50),Z4027⟩,⟨(R Z694 u16 16),Z1983,(R Z3263 u123 123),Z4136⟩,⟨(R u85 Z1061 85),(R u101 Z2304 101),Z3615,(R u85 Z1061 85)⟩,⟨(R u92 Z1372 92),Z2425,Z3907,(R u92 Z1372 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u114 Z1755 114),(R Z2855 u120 120),Z4049⟩,⟨Z807,(R u56 Z2025 56),Z3322,Z807⟩,⟨(R u85 Z1106 85),Z2345,Z3666,(R u85 Z1106 85)⟩,⟨(R u85 Z1493 85),Z2482,Z3959,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1547,(R Z2619 u59 59),(R Z3985 u27 27)⟩,⟨Z505,(R (R u36 Z1844 36) u44 44),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4078⟩,⟨(R u114 Z925 114),(R Z2166 u122 122),Z3437,(R u114 Z925 114)⟩,⟨(R u56 Z1189 56),Z2376,Z3764,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z129 65),Z1595,(R u114 Z2677 114),Z4013⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u101 Z1934 101),Z3211,Z4118⟩,⟨Z985,Z2211,Z3515,Z985⟩,⟨Z1282,Z2409,Z3875,Z1282⟩⟩,⟨⟨(R Z352 u69 69),Z1656,Z2799,Z4033⟩,⟨Z724,(R u101 Z1988 101),(R u124 Z3296 124),Z4149⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3619,(R u85 Z1066 85)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z2429,Z3941,(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨(R u12 Z460 12),Z1765,(R u56 Z2882 56),(R Z4054 u27 27)⟩,⟨Z819,Z2046,Z3328,Z819⟩,⟨(R u85 Z1111 85),Z2356,Z3708,(R u85 Z1111 85)⟩,⟨Z1504,Z2486,Z3963,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
