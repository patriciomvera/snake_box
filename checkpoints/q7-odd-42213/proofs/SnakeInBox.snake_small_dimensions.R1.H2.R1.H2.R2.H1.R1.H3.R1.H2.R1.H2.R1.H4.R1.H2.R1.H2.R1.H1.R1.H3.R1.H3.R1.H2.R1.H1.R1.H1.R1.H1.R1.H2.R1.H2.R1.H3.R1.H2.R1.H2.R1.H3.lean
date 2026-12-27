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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (lf 15906250925) (lf 14430150867) (lf 210015244632158)) (node (lf 918828891648401540) (lf 1414164371881811994) (lf 53332555702301) (lf 3326247)) (node (lf 117657878806662) (lf 140200551866527) (lf 1585320401457348688) (lf 3473761)) (node (lf 1351843) (lf 1477237857751433224) (lf 7315497005) (lf 13087522846))) (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 119311307415701) (lf 17249067261)) (node (lf 7674638256168252850316) (lf 35738221977629) (lf 139103322218701) (lf 3522869)) (node (lf 981886983818403986) (lf 12953575585) (lf 1892579) (lf 3506545)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 140203773452463) (lf 1335363))) (node (node (node (lf 4764803079) (lf 138553498501216) (lf 4764803079) (lf 4764803079)) (lf 4362477585) (lf 118211661586583) (lf 3293443)) (node (lf 3556941843) (lf 139101174472885) (lf 53332690001951) (lf 3547567)) (node (lf 8117414157133615939724) (lf 5704818693) (lf 1612349146718330918) (lf 98965710602256)) (node (lf 1384489) (lf 5436465223) (lf 1859795) (lf 17046986878))) (node (node (lf 2751537157) (lf 12685058213) (lf 16846135515) (lf 3375385)) (node (lf 810733704834072708) (lf 4362592303) (lf 123710025162911) (lf 3375445)) (node (lf 8191210140077751713934) (lf 127008023109831) (lf 7047274537) (lf 10469531676)) (node (lf 1417379) (lf 1712209) (lf 9372081034554964132026) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 14430134419) (lf 1720444884026638398)) (node (lf 87420906365063) (lf 12819325107) (lf 105181121531399715726917660) (lf 3506473)) (node (lf 153933104447496) (lf 1144019871287689374) (lf 141302345490653) (lf 3359079)) (node (lf 1351717) (lf 1679555) (lf 15906480301) (lf 126454441230366))) (node (node (node (lf 11074084997) (lf 15772319828) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 990909030104334484) (lf 17249067201)) (node (lf 1812111379) (lf 68723839311901) (lf 121510330736797) (lf 3506487)) (node (lf 10478164998020038557708) (lf 17248559281) (lf 15906709669) (lf 3219847)) (node (lf 6912548903) (lf 14027432133) (lf 1144045712696787118) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 106114751766673) (lf 972895731106496662) (lf 3449251)) (node (lf 5704491029) (lf 103915996946589) (lf 69825364451415) (lf 3375433)) (node (lf 10551960982613777399830) (lf 13758931077) (lf 128108608413863) (lf 116557896908816)) (node (lf 10920940892388331929608) (lf 5302181903) (lf 1024085) (lf 13087604776))) (node (node (lf 2751602697) (lf 4228177943) (lf 14967070875) (lf 3490073)) (node (lf 5838659603) (lf 69823350956063) (lf 140202699612375) (lf 3424599)) (node (lf 106113677910161) (lf 963883583311200390) (lf 15638257833) (lf 123155772080156)) (node (lf 1532079) (lf 6510223437) (lf 141304224768237) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 51132995510293) (lf 141304358887615)) (node (lf 113811198828687) (lf 16845856923) (lf 139103322218715) (lf 3244331)) (node (lf 10404368998033204142098) (lf 1441187619047702576) (lf 123709890896033) (lf 3539303)) (node (lf 10773132750418740527108) (lf 1794255) (lf 8523735143) (lf 11274616867))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 4362477615) (lf 188022797295686) (lf 17248821441)) (node (lf 12013707411) (lf 95509714830349899516968988) (lf 9298167940976811278492) (lf 3309885)) (node (lf 121506572230797) (lf 581699) (lf 129757943185572) (lf 3383707)) (node (lf 6912532487) (lf 14832738501) (lf 1657385143260479536) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 17046683755) (lf 11208351879) (lf 11208351879)) (lf 12550824083) (lf 14564384981) (lf 3383707)) (node (lf 83418980840616371454885892) (lf 7084401006900703232156) (lf 69825364418591) (lf 3490121)) (node (lf 122606352326811) (lf 5839118407) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 11342766217) (lf 14966989007) (lf 2105561) (lf 126455112319016))) (node (node (lf 92368171745412) (lf 20804059158) (lf 1810525) (lf 3522845)) (node (lf 5838659591) (lf 8523341871) (lf 122609976598687) (lf 3178845)) (node (lf 123705863938193) (lf 7047012361) (lf 909419) (lf 138548935098396)) (node (lf 1053944579064430754) (lf 794705) (lf 141304224653533) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 16912449603) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702671) (lf 119311307530389) (lf 1153061709118554302)) (node (lf 10035389090457605734408) (lf 35738222026781) (lf 139103053766813) (lf 3375413)) (node (lf 120407060603027) (lf 175926223028272) (lf 9445746397716005191840) (lf 3408241)) (node (lf 11342749829) (lf 1053962173398220994) (lf 8523735087) (lf 12885426211))) (node (node (node (lf 1105927) (lf 139652339056726) (lf 1105927) (lf 1105927)) (lf 4362477613) (lf 1540282755446259734) (lf 3195139)) (node (lf 14161240211) (lf 103916399665309) (lf 69825498701915) (lf 3440961)) (node (lf 121508719763613) (lf 1859779) (lf 1892455) (lf 3539327)) (node (lf 127005338427527) (lf 14832738445) (lf 1657384043480219696) (lf 1925283))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 1794139) (lf 3457297)) (node (lf 99516339626117) (lf 1564735) (lf 140202833862875) (lf 3293515)) (node (lf 8191075032088930599054) (lf 6912794631) (lf 1071983720075411622) (lf 10940022812)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 16980599003) (lf 139649252048936))) (node (node (lf 95117487743109) (lf 1581225) (lf 53332555767885) (lf 3227941)) (node (lf 5838659591) (lf 140200686117051) (lf 1843297) (lf 3318163)) (node (lf 1008911880453079196) (lf 1477224662940811272) (lf 2056427) (lf 92369580261406)) (node (lf 7315267629) (lf 123709085573265) (lf 1139548160517701820) (lf 123158187999296))))) (node (node (node (node (node (lf 548871) (lf 139650862661696) (lf 548871) (lf 548871)) (lf 12684992677) (lf 14698586323) (lf 210015244632126)) (node (lf 918828892453707908) (lf 12819341499) (lf 68725987057693) (lf 3375401)) (node (lf 1543675913) (lf 140200551768223) (lf 193520556818512) (lf 3490145)) (node (lf 1368227) (lf 745549) (lf 13429788191944845393964) (lf 116558836432926))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 990910679573217476) (lf 141304359002337)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 123709890863261) (lf 3359031)) (node (lf 981886983952621714) (lf 12953559217) (lf 15906660517) (lf 3539313)) (node (lf 1368103) (lf 7315497029) (lf 131407143362735) (lf 1597603))) (node (node (node (lf 2617368583) (lf 139653010145376) (lf 2617368583) (lf 2617368583)) (lf 97318524493969) (lf 122609976533143) (lf 3326211)) (node (lf 5704425491) (lf 106115557073053) (lf 69825498701903) (lf 3227973)) (node (lf 8117414155484147122316) (lf 11953868503918561476612) (lf 1612345848116068390) (lf 105562780467216)) (node (lf 57727112241161) (lf 6376005711) (lf 1859763) (lf 98967321215016))) (node (node (lf 73733) (lf 12685058197) (lf 14832853147) (lf 3408153)) (node (lf 954848892909928580) (lf 4362592287) (lf 140202833862863) (lf 3391829)) (node (lf 88521357631633) (lf 118211393151111) (lf 860201) (lf 13087506460)) (node (lf 1532077) (lf 6510223439) (lf 2072701) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 14698569875) (lf 141304358985967)) (node (lf 113809185431687) (lf 12819325083) (lf 105181121517887267174711324) (lf 3522857)) (node (lf 18790662152) (lf 1144019871287591070) (lf 123710025179345) (lf 3424615)) (node (lf 29140078370853) (lf 1794253) (lf 139104127393965) (lf 15771877406))) (node (node (node (lf 13221568645) (lf 138552693194836) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 990910679573102740) (lf 17249050849)) (node (lf 1812127763) (lf 33538661785629) (lf 139103053717661) (lf 3522871)) (node (lf 88521223397525) (lf 9445602264933595480224) (lf 15637979301) (lf 3391869)) (node (lf 56627600613383) (lf 14832771277) (lf 7449944113) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 864788446912544936) (lf 999917878962077846) (lf 3482023)) (node (lf 3556941829) (lf 139100905971885) (lf 52232909938719) (lf 3408201)) (node (lf 10551960982613777367054) (lf 14295801989) (lf 131407143526567) (lf 117657408552976)) (node (lf 10920940892388331913224) (lf 7449862223) (lf 1024053) (lf 116559507521576))) (node (node (lf 335881) (lf 170428463366166) (lf 14698569883) (lf 3522841)) (node (lf 253975) (lf 4228341791) (lf 122610245099679) (lf 3473751)) (node (lf 123705863954577) (lf 1035941177349128326) (lf 1908905) (lf 126454307012636)) (node (lf 1925295) (lf 663629) (lf 141304224768221) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 1531274456545656852) (lf 140204578824383)) (node (lf 927837191354310790) (lf 9224227824150620029082) (lf 123709890977949) (lf 3260715)) (node (lf 87421711769747) (lf 1441187619047702576) (lf 141302345474209) (lf 3309933)) (node (lf 95119098552453) (lf 1925327) (lf 7449927759) (lf 11275624488))) (node (node (node (lf 13221666949) (lf 14362173526) (lf 13221666949) (lf 13221666949)) (lf 35737416605737) (lf 188022797295638) (lf 1157564759124213952)) (node (lf 10403111059) (lf 106115557187765) (lf 9298154428528259072156) (lf 3350935)) (node (lf 121508719730843) (lf 1614019) (lf 127558517031076) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 13577299093589848621104) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 17047576702) (lf 13355835527) (lf 13355835527)) (lf 837768498751226002) (lf 15101272279) (lf 3244301)) (node (lf 99516339626131) (lf 9298023808194401697964) (lf 69825364353055) (lf 3539273)) (node (lf 88521357582479) (lf 6912860231) (lf 1071984270166999206) (lf 139647641436176)) (node (lf 11879653541) (lf 16040730831) (lf 1908953) (lf 11275165736))) (node (node (lf 9887652997286160605188) (lf 170428463366166) (lf 53332555817045) (lf 3490079)) (node (lf 712727) (lf 8523341855) (lf 140202699579551) (lf 3277149)) (node (lf 123708011454621) (lf 5436383241) (lf 1941739) (lf 139648446742556)) (node (lf 1417261) (lf 6510223377) (lf 1153060609606910172) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 121510330785989) (lf 1153061709118423230)) (node (lf 6493974569610265067656) (lf 68723839311931) (lf 123709890928845) (lf 3391797)) (node (lf 837756402579759250) (lf 175926223011888) (lf 9445746397716005126304) (lf 3441009)) (node (lf 12148121765) (lf 1679437) (lf 69826438291535) (lf 12886237248))) (node (node (node (lf 1006706695) (lf 126458870415456) (lf 1006706695) (lf 1006706695)) (lf 35737416572945) (lf 119311441748167) (lf 3227907)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 53332690034719) (lf 3473729)) (node (lf 6936696433977169445004) (lf 1613893) (lf 57731273252903) (lf 85771570872336)) (node (lf 783718705347707014) (lf 15906480269) (lf 2056419) (lf 16912449571))) (node (node (lf 1122313) (lf 12685058227) (lf 6376104027) (lf 3490065)) (node (lf 117108525670533) (lf 4362592315) (lf 123710025195679) (lf 3342667)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 1908841) (lf 92369446043676)) (node (lf 385069) (lf 13893165199) (lf 16980598971) (lf 105565196386356))) (node (node (lf 95118293082253) (lf 12886376616) (lf 68725987057749) (lf 3211559)) (node (lf 118208171532435) (lf 106115691307167) (lf 53332690051153) (lf 3375457)) (node (lf 1335331) (lf 12101532530699875680264) (lf 1941613) (lf 98966650126366)) (node (lf 7315365933) (lf 123709085556881) (lf 1153060608667254972) (lf 126456722931776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 14295916691) (lf 210015244501054)) (node (lf 1171471) (lf 12685107379) (lf 68725718556701) (lf 3424553)) (node (lf 153933104447496) (lf 864796144299262110) (lf 193520556802128) (lf 3514795)) (node (lf 1466531) (lf 12175328519692063703106) (lf 16980484301) (lf 117658348077086))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 16040452239) (lf 990910679573217428) (lf 141304359002305)) (node (lf 7674638256168252833928) (lf 35738221912093) (lf 139103322218653) (lf 3424567)) (node (lf 1286173) (lf 12953559201) (lf 15235326117) (lf 3252619)) (node (lf 3154452519) (lf 7315628109) (lf 140203773255855) (lf 14227767331))) (node (node (node (lf 2617434119) (lf 15435915366) (lf 2617434119) (lf 2617434119)) (lf 106114751783057) (lf 999917878962176198) (lf 3350935)) (node (lf 1946329093) (lf 139101174472877) (lf 53332689936415) (lf 3342661)) (node (lf 8117414157133615890572) (lf 14295867589) (lf 13208364209916567142438) (lf 9664225296)) (node (lf 10920940892388331929636) (lf 7449747535) (lf 1728691) (lf 105564391079976))) (node (node (lf 2751602697) (lf 12148056213) (lf 14967070931) (lf 3424537)) (node (lf 1237015) (lf 8523358271) (lf 123710025097375) (lf 3539285)) (node (lf 106113677910173) (lf 127007486173319) (lf 1908967) (lf 116558702215196)) (node (lf 1925293) (lf 663631) (lf 68726792364093) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 141304358985951)) (node (lf 96217938927759) (lf 16845889723) (lf 105181121531399715324264476) (lf 3162411)) (node (lf 18790645768) (lf 1581121) (lf 123709890961569) (lf 3457383)) (node (lf 29139809902597) (lf 1925325) (lf 1135037413930401964) (lf 138549069316126))) (node (node (node (lf 11074117765) (lf 139652204838996) (lf 11074117765) (lf 11074117765)) (lf 3288719401) (lf 1761367) (lf 17249050817)) (node (lf 10134659219) (lf 68723570810909) (lf 139103053652125) (lf 3391803)) (node (lf 103914654638235) (lf 1597507) (lf 15906414757) (lf 3416479)) (node (lf 3154436103) (lf 15906513101) (lf 7047094321) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 999917328870719638) (lf 3514795)) (node (lf 5704425477) (lf 139100905971869) (lf 69825364451359) (lf 3424585)) (node (lf 88521357615255) (lf 954875284410613892) (lf 127008828350631) (lf 123154966773776)) (node (lf 11342766245) (lf 100949364644900102929432590) (lf 696373) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 20804255782) (lf 16846119067) (lf 3244315)) (node (lf 5838725143) (lf 8523341883) (lf 140202699612319) (lf 3490135)) (node (lf 123708011454623) (lf 4765294601) (lf 1925227) (lf 10469859356)) (node (lf 1532067) (lf 6510223437) (lf 139105067180253) (lf 138550545711156)))) (node (node (node (node (lf 1335443) (lf 876611) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 121510599237843) (lf 140203773386943)) (node (lf 44533509398537) (lf 1548349) (lf 139103053766869) (lf 3309867)) (node (lf 102815008792731) (lf 175926223028284) (lf 9445746397716005191888) (lf 3285391)) (node (lf 11611218085) (lf 1794243) (lf 7449927727) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 3288703017) (lf 188022327394326) (lf 3162371)) (node (lf 12013723795) (lf 106115557187741) (lf 1826911) (lf 3375425)) (node (lf 103914654638229) (lf 1630403) (lf 129757540286628) (lf 3473791)) (node (lf 127005338443943) (lf 13758931085) (lf 1657385143260282928) (lf 1925155))) (node (node (node (lf 11208417415) (lf 139654889193596) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 15101272277) (lf 3293453)) (node (lf 117108525670547) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 105014166282391) (lf 6912925767) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 15637749925) (lf 14027448463) (lf 17181769944) (lf 15771959336))) (node (node (lf 9887797121271134789636) (lf 1581237) (lf 68725987057755) (lf 3522847)) (node (lf 5838659603) (lf 69823216607263) (lf 140202699514015) (lf 3293533)) (node (lf 123708011454609) (lf 7046995977) (lf 1958123) (lf 10603487262)) (node (lf 3288703013) (lf 663569) (lf 1153060609606910140) (lf 116561118134336)))) (node (node (node (node (lf 1409359877) (lf 17046683715) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 117112149942421) (lf 1153061708313116862)) (node (lf 7674566190327676371080) (lf 33539064504349) (lf 139103322218709) (lf 3473717)) (node (lf 981871590655615122) (lf 12953575613) (lf 9445746397715736690848) (lf 3457393)) (node (lf 11611185285) (lf 6241787981) (lf 69826438291503) (lf 548899))) (node (node (node (lf 1543577607) (lf 15033262176) (lf 1543577607) (lf 1543577607)) (lf 4362477609) (lf 122610110881991) (lf 3252619)) (node (lf 1220629) (lf 139100906021021) (lf 53332690001999) (lf 3506497)) (node (lf 8117288054694580748428) (lf 5704884293) (lf 61029808136231) (lf 10939924496)) (node (lf 1035920284480454790) (lf 8707854109071898083468) (lf 2056403) (lf 16912769148))) (node (node (lf 2751537159) (lf 12148170917) (lf 14967087323) (lf 3227925)) (node (lf 117110136348821) (lf 35738356244511) (lf 123710025162959) (lf 3457357)) (node (lf 8191210140627843104910) (lf 56630687883271) (lf 860263) (lf 98966515908636)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 17114816731) (lf 12080144436))) (node (node (lf 112710479126669) (lf 4228358203) (lf 53332555767837) (lf 3227943)) (node (lf 118208171532423) (lf 140200686117039) (lf 1585320401457348688) (lf 3408225)) (node (lf 303139) (lf 1477237857080344584) (lf 8389501005) (lf 105563719991326)) (node (lf 11879686309) (lf 123159329751244) (lf 2089087) (lf 12885778496))))) (node (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 14698602707) (lf 1720444884026638398)) (node (lf 9961593105864873598982) (lf 12685107355) (lf 105181121531399715726983196) (lf 3457321)) (node (lf 18790662164) (lf 1144019871287689390) (lf 123710025212121) (lf 3539297)) (node (lf 1859747) (lf 1695949) (lf 16980484269) (lf 123155906297886))) (node (node (node (lf 4630814725) (lf 14227955796) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 972894631594852500) (lf 17249067233)) (node (lf 1543675923) (lf 68723839311917) (lf 139103053717709) (lf 3473719)) (node (lf 10478164998020038606868) (lf 106115557105825) (lf 15906709701) (lf 3449251)) (node (lf 56628003282983) (lf 100344827939109294114897932) (lf 1076488969238724782) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 15772467302) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 999917878962176150) (lf 3416479)) (node (lf 3557007381) (lf 139101174472861) (lf 69825498701855) (lf 3342663)) (node (lf 1302559) (lf 117111747289221) (lf 131407277777095) (lf 13087408144)) (node (lf 10920940888539839889416) (lf 6375989319) (lf 137454121795762) (lf 11274838056))) (node (node (lf 139273) (lf 846776247694688404) (lf 16846151899) (lf 3473689)) (node (lf 188435) (lf 69823350956079) (lf 140202833862815) (lf 3359063)) (node (lf 123705863954589) (lf 127008023044231) (lf 15638257833) (lf 117658213859356)) (node (lf 1433763) (lf 6510223439) (lf 1711436585126035516) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1744981) (lf 141304358887647)) (node (lf 113810124972175) (lf 12550824091) (lf 123709890978005) (lf 3195179)) (node (lf 1269787) (lf 35738356260913) (lf 141302345474257) (lf 3506535)) (node (lf 10773096719422698307588) (lf 1695939) (lf 1957999) (lf 139648580960286))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 35737416622097) (lf 52232641372183) (lf 141304224555201)) (node (lf 10403094675) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3277117)) (node (lf 121506840682651) (lf 565315) (lf 129757943185604) (lf 3359103)) (node (lf 6912598055) (lf 14027432077) (lf 1657385143260479568) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 123709622509781) (lf 3547567)) (node (lf 5704687637) (lf 139100905906333) (lf 69825364418639) (lf 3457353)) (node (lf 105014166282395) (lf 1630279) (lf 131407143297191) (lf 126453501706256)) (node (lf 11879653543) (lf 14027448519) (lf 2105577) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 20804255766) (lf 9224371956933029675162) (lf 3391773)) (node (lf 188423) (lf 4228243487) (lf 140202699579599) (lf 3539287)) (node (lf 106113677893777) (lf 5436399625) (lf 893035) (lf 15771861020)) (node (lf 1925307) (lf 53331750395921) (lf 139105067049149) (lf 139650057355316)))) (node (node (node (node (lf 1597587) (lf 1925187) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 119311307530437) (lf 1153061709118554334)) (node (lf 10035389090457605750792) (lf 35738222026805) (lf 121510733455517) (lf 3326251)) (node (lf 120407194837147) (lf 1441187619047702576) (lf 8302034753247350751392) (lf 3375473)) (node (lf 12148088997) (lf 1925339) (lf 8523735119) (lf 12080930868))) (node (node (node (lf 7231862348606289805445) (lf 138552827412566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605713) (lf 1540282755446259734) (lf 3187075)) (node (lf 12013756563) (lf 139101174472891) (lf 53332690034775) (lf 3408193)) (node (lf 121506840682645) (lf 1728707) (lf 129757942939812) (lf 3506559)) (node (lf 127004935774343) (lf 15906611405) (lf 1657385142991847472) (lf 1335403))) (node (node (lf 13355901063) (lf 33538661720085) (lf 123159866687700) (lf 3244303)) (node (lf 117110136283283) (lf 9298010295745849426076) (lf 123710025195735) (lf 3260747)) (node (lf 122606218076311) (lf 5839052807) (lf 1071984270166769830) (lf 10469269532)) (node (lf 15637815465) (lf 14966972615) (lf 17114833147) (lf 138549740404776))) (node (node (lf 86321394720901) (lf 1482921) (lf 53332555816989) (lf 3178789)) (node (lf 5838725143) (lf 106115691405471) (lf 8265145767599913156766) (lf 3211615)) (node (lf 864779649745649808) (lf 1477237857751449668) (lf 1925347) (lf 10940039198)) (node (lf 4094042157) (lf 6510223377) (lf 1153060609606779068) (lf 117660629778496)))) (node (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 121510599237829) (lf 1148555359906676926)) (node (lf 7674638247921714299016) (lf 35738221977645) (lf 123709890928797) (lf 3506485)) (node (lf 981886983952629915) (lf 12953575601) (lf 9445746396616225063072) (lf 3482023)) (node (lf 12148056197) (lf 5436448781) (lf 140203773452495) (lf 1597475))) (node (node (node (lf 2617319431) (lf 15772418144) (lf 2617319431) (lf 2617319431)) (lf 3288670225) (lf 119311441649815) (lf 3260675)) (node (lf 1946329107) (lf 106115557138605) (lf 69825498701911) (lf 3522881)) (node (lf 8117414157133615939732) (lf 5167947781) (lf 1612349146718330950) (lf 92368640737296)) (node (lf 1035923583015338118) (lf 1695823) (lf 2056371) (lf 17046683683))) (node (node (lf 73735) (lf 12148170901) (lf 14832853203) (lf 3277077)) (node (lf 117110136283269) (lf 69823350956091) (lf 140202833862871) (lf 3359055)) (node (lf 8191210140627843072142) (lf 98531217821735768159698950) (lf 7047274537) (lf 105563585773596)) (node (lf 1433773) (lf 16040714383) (lf 17114816699) (lf 13087703092))) (node (node (lf 112711552966797) (lf 4228341787) (lf 68725987057741) (lf 3309863)) (node (lf 86871553228934) (lf 140200686117023) (lf 193520556818524) (lf 3440993)) (node (lf 319523) (lf 1477237857751449608) (lf 8389500973) (lf 10603749406)) (node (lf 12685025453) (lf 114912791199888) (lf 69826438225983) (lf 15772155968))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c242bc2e30629 0x1c9c37f485986aa 0x217627f885b8cca 0x217e067847b020e) (w 0x7c2430c2f30c09 0x10da431c2f905fa 0x42c33086510dce 0x219e1da808090cb)) (q (w 0x1112434c4c1086d 0x1cc4373486b89de 0x150a437c6c910db 0x21c6375864b0e1a) (w 0xd542b081a9086e 0x21d639886a290e7 0x21e613788778cc2 0x21f6067887b820e))) (q (q (w 0x1caa43fc4c710c1 0x69413648818e5a 0x63c0ee888385e2 0x18dc31e86770d22) (w 0x221600286350c76 0x180a443c0f3020d 0x22c04f48898b22 0x185a041c3990106)) (q (w 0x2bc08d488b8b7a 0x21b4330488d8256 0x19c0858433111f 0x192439986049123) (w 0x35400c48938dd2 0x225621184250066 0x225e2f985bd0849 0x17ca44cc0f704dd)))) (q (q (q (w 0x1cc4397489b8bae 0x227e07b8434913b 0x1344450c8930865 0x3b443448a381ee) (w 0x6fe10e81be90d3 0x1fbc452c6211135 0x18ac3fc48a78fda 0x18c440048a98c5a)) (q (w 0x1e32455c8a91082 0x22b6420880102da 0xbde17b82fb03e1 0x17da337c72d0cdd) (w 0x1ada457c5d70c4a 0x188440048b18e5a 0x18b440148b38c52 0x17da45ac8b310aa))) (q (q (w 0x1cc437d48b78bae 0x140c45dc72f1173 0x22fe31085d4917b 0x1fbc20084f3088d) (w 0x23063f1877b0fc2 0x230e386871f0dd5 0x1bf4462c72d0dc5 0x232645c86e6918f)) (q (w 0x1c1438148cb8862 0x140c467c6bd119b 0x1cdc466850091a3 0x234e27084468a03) (w 0x17d2043c1db010d 0xb9430248d58bae 0x236639886b491af 0x1ad246dc623116d))))) (q (q (q (q (w 0x237e13688dd90ea 0x1cc438b48e18632 0x1a5437c86d891c7 0x62472c1dd070a) (w 0xf2421848e781ae 0x77432286968793 0x23a620084248d2f 0x7c2475c2cd0bed)) (q (w 0xb6418c48ed8bb6 0x23c6255842491df 0x23ce24b84a90731 0x23d628188cf0631) (w 0x141247bc72d0d35 0x236439748f9918e 0x23ee2c381f091b3 0x11ba47ec7310e11))) (q (q (w 0x12641cc48ff8bb2 0x1a5634a81dc9203 0x23aa397c8e30e5d 0xec41cc48e3894a) (w 0x464237490388ba 0x236444441198816 0x194437384328817 0x62483c6fb120b)) (q (w 0x94a3c0c7770f02 0x9e413a81bb03d2 0x237418a49098306 0x24361a580189217) (w 0x239a44ac8f31129 0x18b43fb48e781be 0xab615682a1106e 0xb94479c23d11c1)))) (q (q (q (w 0x24463108839121f 0x12c2489c34b084d 0x109444a834708c2 0x240c2124915884e) (w 0x18342f04903884e 0x18360f581e908ce 0x14ba135c8dd04d5 0x245e1fe83a9075a)) (q (w 0x108a470c2e511c1 0xb941364919868a 0x247648184469237 0x247e172890b04d9) (w 0x1ae2395c8b10e55 0x1092458c6850e4e 0x1bba490c5c70bd6 0x248e35584390c9e))) (q (q (w 0x111c01980ad0031 0x11842338423084a 0x2c448e49258802 0x100413d8909016a) (w 0x18a40f485e0923b 0x249e0c1827b0376 0xcd41b484011129 0x10c2494c0590306)) (q (w 0x9b4354864d0dda 0x14c2495c2e5097e 0x1c9c374492d8312 0x10c4497c7330dd3) (w 0x24ce17483189263 0x1bfc49ac7270d99 0x140c49cc37f126f 0x24f62eb86169277)))))) (q (q (q (q (q (w 0x1ccc352c7270d49 0x2506302826d127f 0x1434887250c75 0x14cc103858c9287) (w 0xb2c0f849458a5e 0x25263938684928f 0xaec4a3494b8e36 0x22e645c86a2928f)) (q (w 0x253632886a304e1 0x10c24a7c34b1289 0x1cb43654951897e 0x126423749538dc6) (w 0x16142984955822e 0x9442ed85c692af 0x65400c81f112b3 0x161429785310692))) (q (q (w 0xaf416781f092b7 0x2406256890092bb 0x642c580330779 0x454057839903e2) (w 0x25740a28141022e 0x176408c43bd9202 0x1f403b83990032 0xef60b18901077a)) (q (w 0x140c4afc8bb0c09 0x564145830692c3 0x1914321496382be 0x94c2ee85c68c87) (w 0x163413c81e30c66 0x2514203834d0012 0x1bb2322c2770732 0x259e35489658e0a)))) (q (q (q (w 0x25024b4c25d04f5 0x17642e3496b85ca 0xe642c581f092db 0x17ec2fb85d90bb6) (w 0x14ca4b7c90112ba 0x16141cc49718676 0x131c179894092e7 0x25de1f8850292eb)) (q (w 0x13fc4bcc8cf0629 0x25f646584fe92f7 0x13fa4bfc3f10a09 0x260e43489819192) (w 0x18744c2c43d0ba9 0x26164c28616930f 0x1f824c4c4510ba9 0x9dc4c4898b8b96))) (q (q (w 0x60c4c3821d0376 0x172c3f1498d80b2 0x187410e81bb04ee 0xcd44c6836907ae) (w 0x27a4c6c0590306 0xaa43a0875d00f6 0x1ad4085831500ce 0x9cc35186510cc2)) (q (w 0x1f6a4c7c5cb01e6 0x73c0e8898f0b96 0xbfc0f881bb04ee 0x18742ef82d9043a) (w 0xf6c1e783d70c2e 0x60c19a83690726 0x263421680590346 0x19343768434931f))))) (q (q (q (q (w 0x28a4c8c2730d52 0x1aa4138499382c6 0x10dc4cac6ed0c9a 0x15242a7898e932f) (w 0x266611e8318931f 0x18641eb85dd09ed 0x119427b499b8c3a 0xa2430b85c707ae)) (q (w 0x6ec13c8305051a 0x10b44c7899b043a 0x1640c184f9131a 0x11962a6854f0a92) (w 0x6ea4c6c2890b8d 0x11924c7c217039e 0x177c0f844658b92 0x2676151891e9337))) (q (q (w 0x9dc13c87e30fee 0x267e0d181830376 0x1934344892d038d 0x158c1f8837f0da2) (w 0x6d43e6858d00d6 0xda41c3899f03be 0xd3c19a8839106a 0x178c2a680590346)) (q (w 0x158c49d492d8a92 0xd3c1f8806b133f 0x265e07989969343 0x26961a789a3897e) (w 0xdfc4d3c64f0da5 0xfc403585630d56 0x26943ec80f304e2 0x26a60d189a5869e)))) (q (q (q (w 0xd3c49589a10f89 0x140a4d0c4bf0346 0x1b42465c3f11196 0x26b634489ab8e0a) (w 0x158c1f881c906fe 0x26c603589af847a 0x26a449649b39006 0x1d4c4c987729353)) (q (w 0x42c0838067018e 0x1a8c3c786510cc2 0x9c426083db079e 0x1fbc079899706d2) (w 0x9dc0e781d11346 0xd3c19a892d1352 0x1fd2496c0590346 0x9dc13c87e1133a))) (q (q (w 0x193c33549a98346 0x26ba4dbc10d136b 0x1f2c03581a3069e 0x262a4d4c9a91373) (w 0x20b44d487f504ea 0x11942a4892d1312 0x24b6072810a88cb 0x124d4c0c90eb9)) (q (w 0xde231dc63d0c76 0xcaa31ec41312a6 0x4324ddc21d042e 0x4540ad49bd90ba) (w 0x26661728998937f 0x11924e0c0650215 0x39408344658b92 0x2716327868a9387))))))) (q (q (q (q (q (q (w 0xde2355c64f0d55 0x7c24e3c505126e 0x158c1bf49c9836a 0x273603589cb87e2) (w 0x772350c64f0d41 0x32408649439286 0x274649b8504939f 0x1f1403583f1138d)) (q (w 0x271e1f989c693a7 0x275603589af0fb5 0x7724ebc3f106ed 0x1ac1be46918d22) (w 0x1b5636a838493b3 0x7c2159c2b303e1 0x1c7215cc2c90572 0x1c7638082c98e3e))) (q (q (w 0xdda4edc5050b72 0x175c4c249dd926e 0x277e08b846e930b 0x14c24f0c5dd09da) (w 0xe640f889e38b12 0x6ec2ee85df039a 0x261c21e821d0c2e 0x1640c183350baa)) (q (w 0x14cc1d9864493cb 0x1f5c0c181cd0a62 0x21544f288b51362 0x13e41a78335109e) (w 0x15342a785490346 0x10244ac464586c2 0x6640ca801903e2 0x279e2e687ee92b3)))) (q (q (q (w 0xe6420385c7049a 0x17a42c3858503e2 0x1f640da89590a62 0x22d431088531362) (w 0x68c0c1834f066a 0xd842a6854900b2 0x279a4acc40f0c8a 0x1cb433149e984ee)) (q (w 0x9d44f349eb8d36 0x26144f487d91366 0x68c1a7864512b2 0x1916207854f0a92) (w 0x17ec13082030341 0x14bc01a834d0762 0x25a60e6896892b3 0x734207818312b1))) (q (q (w 0x684004890892b3 0x17642e3825d12d2 0x15cc10385850732 0x1640c1833512b2) (w 0x15242ea843b039a 0x71a484c3610a9a 0x158c4e586d3138a 0x1f0a4acc7c500d6)) (q (w 0x1c404f49b38b9a 0x14bc01a83a9076a 0x6244d8895893d3 0x1cfa4f7c34f13db) (w 0x27bc470824113d2 0xe640dd821f042e 0xcd42e385790bb2 0x15342a480590306))))) (q (q (q (q (w 0x25a42e4864506c2 0x242431681cd12b2 0x27a61a781a30312 0x102400c80350a5d) (w 0x1640c1833513d2 0x1c8a4f4c54d0a92 0x193e35f85b90c9e 0x17a42e3840712e5)) (q (w 0xcd44b489e90ae6 0x242431683610a9a 0x25a601480709213 0x25ce07582f310f9) (w 0x17dc4f4c5d1088d 0x14142818471096a 0x63a4f7c5c50b7e 0x1431a86370cee))) (q (q (w 0x1944351891a831f 0xfc44b8837893e3 0x27d638f86ce93e7 0x4344f989f78cce) (w 0x26a606789a893e7 0x7c24fcc0b704a5 0x161c23785c7051e 0x14c41cc85f10bd2)) (q (w 0x27dc08649fb92b6 0x14c42b989fa93fb 0x17343ed49fb866a 0x1fac4ab839893ff) (w 0x27ec20383350b9a 0x15342a480590306 0x1bea4fdc1b506c2 0x1df2500c50313e2)))) (q (q (q (w 0xfc450087db12e6 0x255c2b9839909d6 0x9dc4fd84b50a62 0xd842a681a3066a) (w 0x19142a482791212 0x23e420949fb8b92 0x17344b8875d08fa 0x247a47cc3f11352)) (q (w 0x15e43ff85f5052a 0x9dc47c896f0ae6 0xcd40da827913f6 0x15342a481a30306) (w 0x24242e4864506c2 0x57c0b1873e91f3 0x21f447080e50482 0x904470497185ca))) (q (q (w 0x27ee0af81630e7e 0x1cfc0b180770289 0x238400c824101b2 0x1f0c16689fb01f6) (w 0x2804263877912e2 0xfc41a783351362 0x3944f7826692e3 0x27be4f9810b017a)) (q (w 0x27ba4fdc0e504e1 0x22124f7c34f059a 0x9b407380ef05da 0x2754067818d0212) (w 0x1a240e4823513de 0x193435186ff0cce 0x1b4432886490c96 0x272c36486cd0d9e)))))) (q (q (q (q (q (w 0x1f144ac856300d6 0x25c43cc87f10ffa 0xcd448083f1069e 0x191c37184129203) (w 0x141429986fd0676 0x26c43ad847d0192 0x3244f946e387e2 0x1b8c3e2875f00d6)) (q (w 0x87c10e890092b3 0x1640c181bb03d6 0x25661a781a312b2 0x24024b8c6b90631) (w 0x87c10e8a01096a 0x26c437187d50376 0x1640d18183069e 0xfc41b0854d0a92))) (q (q (w 0x240625a85028dc7 0x192437f83f112b2 0x1f1403589cb0d9a 0x15342a486e3069e) (w 0x24242e4864506c2 0x5bc0af46e391f2 0x43426389a90ef6 0x72411f87410a06)) (q (w 0x193437f86670d12 0x1b3c36886490c96 0x158c03589cb0d9a 0x192e1f881a30f86) (w 0x1b3e03580670e7d 0x25660af816913e6 0x272a4b9c9730ef1 0x25cc4f7c06b13fa)))) (q (q (q (w 0x87432580cf12b2 0x10fc13a81bb043e 0x1b8c31685d5087a 0x152402c8183069e) (w 0x24242e486450a9a 0x216c282443f91f2 0x14c2371c10d0c97 0x3ac13948f98b0e)) (q (w 0x9b443b810c9213 0x6344424959819e 0x18f6064863c92e7 0x9cc4f9c8770215) (w 0x281646286629407 0x18d631b86350009 0x2422503c5cd0fd9 0x9d45034a0985e6))) (q (q (w 0xa5c11889429417 0x17c03180e7053e 0x256443e891f11c2 0xb943eb82770fda) (w 0xd3c50588011362 0x20643dd884d0346 0x10fe2e4843f0c8a 0x3cc322c9950869)) (q (w 0x25660d1834f1287 0x1a1a505c43f106e 0x283633386878e3e 0x283e443888f0869) (w 0x13044c14a1181e6 0x266e2bc899a9307 0x282a509c0ef0215 0x3cc1384a0b8b92))))) (q (q (q (q (w 0x12fc0d18996942b 0x10fc3fb85e3116a 0x285e1a78a0b0c5a 0x1ae450cc7270cc9) (w 0x1fba50ec1071437 0x68c1a787e31256 0x39405e8106943f 0x24b602d892c9443)) (q (w 0x2542511c2e304e5 0x28424c0c4bf1302 0x24443e64a258192 0x173450f895904ee) (w 0x282c0d18621142e 0x175c30c4911887e 0x263e0c1898e9417 0x244450bc4570ba9))) (q (q (w 0x13e4207843f0a92 0x244616c8272887f 0x285a50fc4711301 0x26843fb4a17881e) (w 0x289e3fa880308a2 0x1f32514c33506d1 0xd3c1b08a2b9362 0x28be4d887ca945b)) (q (w 0xd3c5168a291312 0x152421f80590346 0x28c64d887d8945b 0x28b40d1834f1342) (w 0x8740da8a0b144e 0x15242ea843f0a9e 0x289e37d89769343 0x32c516c0630219)))) (q (q (q (w 0x12fc1f8899e9467 0xa843b2499f80d6 0x26144b7882d123e 0x1fd422b87e106c2) (w 0x60c27c83351052 0x17544d0854f0346 0x25be2a48277087e 0x1d2c3b389930f09)) (q (w 0x280412082a1098e 0x24f441c88e1123e 0xf6c1e783d707e2 0x11443fb8a290fc6) (w 0x153c02c81a312de 0x73c13b85d512b2 0x1fd24b7c54903a2 0x26160d1834f145e))) (q (q (w 0x11444d0ca2b0fed 0xd3c4ac896f130a 0x15242ea843f0346 0xbb411a897292b3) (w 0x7240e380e701de 0x1a8c344827104da 0x1b2436886510c9a 0x25be03585631396)) (q (w 0x20cc3e687e31072 0x26944b9c8090f52 0x282c2ea834f08a2 0x1f844b7882c930b) (w 0x1e9440288270f96 0x6ec10e8a0b130a 0xd3c4ac827904ea 0x152402c81a30306)))))))) (q (q (q (q (q (q (q (w 0xff24acc43f0a9e 0x1e0c24583bd0736 0x12d425c84c70de2 0x1a3450085050c6e) (w 0x7743a483f10df6 0x90411886510eca 0x1a8c14f82a1052e 0x9b448f88e106c2)) (q (w 0x24ac17281b51042 0x13e41a7833504f6 0x178c02c81a30306 0x20b441488270f4a) (w 0x256431687f50c42 0x25421dec43f0fc2 0x140c37d86510dce 0xef413b8a2e8c6f))) (q (q (w 0x18b43fa81a3069e 0x28a1dec43f12b2 0x19840b18963125a 0x90432887670e96) (w 0x6d435182ad0452 0x25cc136891f11c2 0x1e141ed83cf05ca 0xcd43fb83690fc6)) (q (w 0x12d402c81a3069e 0x1092156c4c7097e 0x41c28280bd08e2 0xe62346c6610df6) (w 0x1254378c25303de 0x248421283b1016a 0x1bc42e3492d884e 0x108c2f584a7092a)))) (q (q (q (w 0x24b405680190066 0xd842288401088e 0x153402c8183066a 0x188431682ad0de3) (w 0x100422342ad896a 0x25ce1f88636925b 0x261603d81630289 0x68c15683f11401)) (q (w 0x13ac4ad8398934b 0x1a8c13880eb0efa 0x1bc428186fb0ca2 0x1fdc1f883610802) (w 0x60c19a89a50ffe 0x15342a480590346 0x25cc0da862d055a 0xef4156834f04f6))) (q (q (w 0x63a156c9590c5a 0x7c07380ef0472 0x964083810d0636 0x193434d86650d7a) (w 0x1bfc38186470c92 0xfc44d885030dfa 0x1dcc00fc0c70542 0x20e41b084511252)) (q (w 0x1efc0d1834f132e 0x20e20c7c853103a 0x12d437886479286 0xef40d1834f031e) (w 0xab445a86210fde 0x28c20c7c9590bc6 0x68c1a788b504ee 0xe62156c6210bc6))))) (q (q (q (q (w 0x109c21283b1092a 0xcd41b484510802 0x70450f89a08c93 0x10144864665869e) (w 0x239c33284250856 0x68c19a818300b2 0x18b432483610ba2 0xcd40c1805911ce)) (q (w 0x25641de818f055a 0x19940f581ba8ccb 0x199602c81830382 0xd844d084bf0c6d) (w 0xd3c3ea864907e2 0x60c02c88e70346 0xab43328277066a 0x256431683bd031e))) (q (q (w 0x1de44c9873e831f 0x1aa40858a2300ce 0x1bb4328864d0cc2 0x25a421a80f30dce) (w 0x16fc21282670962 0xf5c3ec861f0b7a 0x24ac1c38391079e 0xcd43e6836901e6)) (q (w 0x1f62156c4f9069e 0xe64230861f123e 0x109c3ad83b10552 0x100444a8903084a) (w 0x68c0c1833506c2 0xef63ea854f00b2 0x4cc4c1815d0ef1 0x16f421284710272)))) (q (q (q (w 0xf5c16a87d90c3e 0x1f341b482ad1256 0x7a410f821d077a 0x6ec4c787c503be) (w 0x1f5c23285d104ea 0x239c2a781a3069e 0x9dc19a818300b2 0x26c44e942ad831e)) (q (w 0x109421384710676 0x16f42f0861d0ba2 0x63c2a781a3069e 0xcd41b483d70722) (w 0xd2c29943bd80b2 0x1014326c0190c6f 0x96c13083bd0b8e 0x239c2a6854904ea))) (q (q (w 0x7a415682770306 0x1640f58335043a 0xef6127864c84b7 0xb52326c6e70869) (w 0x1144200889504ea 0x60c19a825b06c2 0x7a40ef818f00b2 0xd400c425b83d6)) (q (w 0x10ac2e2840504ce 0xef2332c8e7084a 0x27b413343bd84ba 0x15240d1834f077a) (w 0x9dc0c188e70a9a 0x16419a825b055a 0x286c085425b84ea 0x6ea1dec31b055b)))))) (q (q (q (q (q (w 0x1640c1827704b6 0x10fc13b89b884b7 0x9d43fa469b84b6 0x96e21f825b0d36) (w 0x10fc0c7882b1316 0x1bb62e5882a8d37 0x200413c896f0fad 0x172c42687bb1032)) (q (w 0x249a378c1a3069e 0x9e448e85c7124a 0x240e25a844691cf 0x213c15088950ee1) (w 0xcd4378899d123e 0x114402c81a30306 0x1a6c0c783610802 0x22564d188368de3))) (q (q (w 0x28a2486c113027d 0x172c44a491d80b2 0x63c0d1834f0de2 0x225603d80a08de3) (w 0x247648e84511251 0x1a3428180e51205 0x111a346c4010df6 0x194425a86a313f6)) (q (w 0xfc43b8868d003e 0xd842288401123a 0x213c34d81a3069e 0x7e0c788190f76) (w 0x7c328c943106d 0x63c0d1834f0b96 0x1a362e58800803f 0x22d200fc18f003e)))) (q (q (q (w 0x7c18689038b96 0x2324281401f8de2 0x249e25f86f1886e 0x10aa494c9f70215) (w 0x12fc3ec49598696 0x27543e1495b8f9a 0xd3c0d1830d003e 0x267c3f7496f84b6)) (q (w 0x1f8c3ed87c30c52 0x96c1a7896f003e 0xfc4493496f86c2 0x1f8c07986290fde) (w 0x25ce180861e924f 0x27403d899b03e2 0x120c3bd875d02c6 0xfc437885050982))) (q (q (w 0x1fbc02d80670e82 0x249c3ed892b0216 0x193439886610df6 0x7c3f187ed01e6) (w 0x60c0d1896f036a 0x96c0c7854f069e 0xf6c1e783d70726 0x68c4a1464d86c2)) (q (w 0xd843268465106e 0xda2232c18f069e 0x1c1a326c3351312 0x2f448a4927936e) (w 0x3ec30f81070032 0x1dec46084f301ca 0x19ac18a885705b2 0x1c1c38286c10d7a))))) (q (q (q (q (w 0x1fbc1f885050e06 0x60c0d182a9123e 0x1144200842d09f2 0x19ae3f684830fd6) (w 0x1d7433588e70fb5 0x114400f87eb123a 0xcd40c183690802 0x96c0c7854f0a9a)) (q (w 0x1a6c232864d087e 0x141200fc0590a92 0xfc4378418f919e 0x10fe39886c884b7) (w 0xff2232c5cd1055 0x1936051809b075e 0x1a8c335c7310d05 0x1a8e2e687f48d37))) (q (q (w 0x228a467c40511e1 0x173441648e785e6 0x24762e68820922b 0x24ae148828f0b8d) (w 0x25ca4b7c28705a5 0x1af418d49738bbe 0x1c0e28287030e0a 0xaca4c1c5c90fc1)) (q (w 0x1cbc2d842b3857e 0x264e1eb8368857f 0x6ec10e89870c3a 0x87602c83350306) (w 0x262a4cbc5cb0fc9 0x17544cb84550b92 0xd3c0d185d70ca2 0x9ae13583188ca3)))) (q (q (q (w 0x9dc32889930c2d 0x153c2a4801f043a 0x41a328c059066a 0x3ac067827310ee) (w 0x137c3c387e51046 0x15e44f2498b89e6 0x26240d1898b0c2e 0x17524c3c98705b2)) (q (w 0xd844c3498b88a6 0x152410e82770ca2 0x87600f854f0a9a 0xd3c2ea84530c8d) (w 0x7c10e81a31086 0xe1c4a2421d8a92 0x114c1be83690676 0x21521b4c335069e))) (q (q (w 0x191e315854f8b96 0x87400f86519086 0x264e1d98530930f 0x127c3b949978a66) (w 0xa541548665133b 0x1a1439386b90636 0x68c03585630392 0x215402c83350306)) (q (w 0x9dc3ec823d0c56 0x18c440189870fde 0x199610e801f1086 0x199441685c910a9) (w 0x7c421821d0c56 0x1a2c4d383688ccb 0x8f403585630392 0x9dc3ec436990a6))))))) (q (q (q (q (q (q (w 0x261c3f7866506d2 0x15342a480590346 0x210c31888030c56 0x7221b4c21d003e) (w 0x287418d46659296 0x18842e588408d0b 0x7c10e83690c4e 0x25a41dd809e8d17)) (q (w 0x25a64a285330a5e 0x1d324c3c401084d 0xcec1f083f512d2 0x1c14368837d06fe) (w 0x1ac2b181c90d12 0x20fc2a68549069e 0x6ec10f8217047a 0x68c31086290ff2))) (q (q (w 0x189c02c81830382 0x85e00f821d06d2 0x1f9210fc2a90635 0x85c3e7868b04ee) (w 0x8741b48627003e 0x13441748604842f 0x3ac4f98908843b 0x4322a4c2e506d3)) (q (w 0x1ac2b181c9141a 0x1a2e1b084568a9b 0x158c4b4c06b0391 0x26861fa837e933f) (w 0x18024d1c08d0145 0x1c9c39949a58b22 0x15942908554934f 0x254e4a983809363)))) (q (q (q (w 0x11124dcc4dd0889 0x11224e9c40709ae 0x19ac37349d58812 0xb0442782b28dcf) (w 0x2796382870e8567 0xad615a82c303e1 0x10d2161c4e70c35 0x1b42461c5451186)) (q (w 0x12cc28a46d193ca 0x27b61ec85a893cb 0x1c6a4f9c86f06f9 0x134443049f78e4e) (w 0x1c9c399860890c3 0x1c2a304c5410e16 0x1c7c38649a7934e 0x27ee270851c8e1b))) (q (q (w 0x280626b84930a31 0x109a335c66b0e11 0x27dc3664a1d8a56 0xfd41c085b90d9b) (w 0xd3c2aa49f780d2 0x4541494a1f8346 0x24be49784328527 0x2092496c44f1259)) (q (w 0x24bc4304a2b8b22 0x13c2aa492f89a2 0x28c625a815e945f 0xe0251ac5bb0c31) (w 0xeb428f4a3787ea 0x190e32180049473 0x264251dc4df0895 0x23643034a3d86aa))))) (q (q (q (q (w 0xc5e2c8831711b3 0x16442db86cd06fd 0x137c2234a3f87ea 0x1cdc4b284389483) (w 0x134417483169487 0x1afe36086be862f 0x1644461c3551185 0x291e11f8750948b)) (q (w 0xdf2524c23f0e91 0x1c2a21fc709087e 0x127421247098e4e 0xb1415b81f08e17) (w 0x292e29085508e4f 0x1d0a526c86f06fd 0x1b0433a4a4f847e 0x294629385f28ceb))) (q (q (w 0x294e42482a90ed5 0x14d252ac6bf0631 0x29662f98a578b76 0x266c0f883010c35) (w 0x219e017886694b7 0x94a0dec1830379 0x15e42f04253830a 0x169e2ba85a68bc3)) (q (w 0x10321b5c33506d5 0xccc1a6440d866e 0x6ee0c181ba869b 0x16322d4c5750b51) (w 0x6040d0458d8ae6 0x6fe0c181be8343 0x27b24fcc28f13f1 0x15bc2c149ed8aea)))) (q (q (q (w 0x6ce0bf81b28b07 0xd7a1a1c32f0685 0x5f40c8435f8662 0x297607b8a228323) (w 0x24921e4c4cf0791 0x8fc4fb4925872a 0x29162ae8a4493ef 0x20a51fc55d147d)) (q (w 0x5f444240838026 0x19063208004910b 0x1231cc6390009 0x1a3c0ee40058c7e) (w 0x77634981dc8c7f 0xe12140c6ad0501 0x1b641c2468f8dae 0xe1636d83848d27))) (q (q (w 0xf321d3c6dd074d 0xa021e6c7310dbe 0x1c7c32c42818e5a 0xe9e38f83a68cb3) (w 0x19a232dc7050cb5 0x1c1433946698e0a 0x19c636086708ce7 0x18fa31cc7290c71)) (q (w 0x1c9432e463f8e52 0x19e639286788cbb 0x1b0a33ec7250cf9 0x1c5400246ad8e4a) (w 0x77638a81dc800b 0x1952347c7150d1d 0x1be437a46558df2 0x190637c86408d83)))))) (q (q (q (q (q (w 0x1a02349c6f90d25 0xe3c00c46818d66 0xcde19b8018871f 0x62199c3330031) (w 0xcb400c46b38f3e 0xcd619a8018865b 0x6219cc3390031 0xe5400c43898712)) (q (w 0x1b0e3e48018872b 0x6236bc8070031 0x206c00c46d98fe6 0x1b7640f80188db7) (w 0x6236fc80b0031 0x203c00c46f59026 0x1c163ef80188df3 0x6238ac7470031))) (q (q (w 0x5c1cc40198ec6 0x1c7e3d18398802f 0xe62006c00d0731 0x1ee438f40138026) (w 0x1c7e0c289f88733 0xcb2359c17b0d65 0x61c19c432d8f42 0x1b0e3c986c28673)) (q (w 0x1b6236bc7a70dad 0x1ef436d46d98f36 0x1b763e086dc8db7 0x1bd236fc7ab0dbd) (w 0x1ebc37c46f58f66 0x1c163cb87048df3 0x6238ac73d0e29 0x158c4fb40198eb2)))) (q (q (q (w 0x20e00380828e4b 0x1ca615082a30ee1 0x9ba396c2e31131 0x1cf639c87318d56) (w 0x1d1e26c84e30025 0x22623b1c2090bed 0xd543f3479f85e6 0x186c11183048f47)) (q (w 0x1f9a3dcc5d7127a 0xaa43ae47c98b22 0x252c2dc47df8546 0x8fc03283f70396) (w 0x201e2c786028fe7 0xe02405c0e50891 0x2814209480f87e2 0x32440dc10d1027))) (q (q (w 0x27441c0481f88fa 0x274625a844c9297 0x17ec2fb820111d9 0x27de2eb861a91db) (w 0x27e6124824503e1 0x282502c0e70c75 0x12e43024a5f87c2 0xf9c1f6838494c3)) (q (w 0x298e2de844887cf 0x722149c24d0525 0x140a134c10b04d2 0xc6a2ffc5b70bfe) (w 0x15c42d84a65847a 0x5f40e24a678ade 0x101c4aa4a6982fe 0x1c8a4aac5d909d6))))) (q (q (q (q (w 0x3ec05d4a6b936a 0x34c089824f0812 0x27144da82688177 0x1c1c39185fe81a7) (w 0x1a4c389858284d3 0x17fe26183848b07 0x2984389c8bb09fd 0x9ba45dc4730972)) (q (w 0x12e427f4a6d81ce 0x27da538c47314df 0x6241334a7389e6 0x29de2ed85f694eb) (w 0x77615781dd0d5d 0x27da157c0890665 0x1abe31284f305fe 0x29ba002c0050cbd))) (q (q (w 0x58c3af465f88ee 0x6a42a14a6f8e86 0xbcc263860694f3 0x35c06f832c94f7) (w 0x29fe06e842494fb 0x1092540c3b70bed 0x2fc3204a8381be 0x16ce53585b2950b)) (q (w 0x3400980170db1 0x3400986dc950f 0x18944fb4a8990a6 0x2a362bd85ae9517) (w 0x1ec04d4a8f91aa 0x2a4e1f685049523 0x2a562b785710b5d 0x42a502c0ef1409)))) (q (q (q (w 0x3ac1374a9780d6 0x2a6e33a81489533 0x141254ec89d0c09 0x2f42124a9f88f6) (w 0x2a8e17b832a9543 0x2a960bf817d038d 0x200a002c00501a1 0x432553c77d09e6)) (q (w 0x14fa554c061019a 0x1e321e5c3c70796 0x2a8a555c85509e6 0x214c3a9878f02d2) (w 0x1ac0e34aa38f82 0x2abe1f186d4955b 0x1bcc06180bf0915 0x2ac636a868f0c76))) (q (q (w 0x2ace13385bf0bed 0xdfa55ac2950629 0x29c0024ab780d6 0xa6c16e8314814f) (w 0x17602e8a1285bb 0x72a509c023038d 0xaca55cc10d141a 0x10a2159c2c10f7a)) (q (w 0x112a55dc40101ba 0x1ffc5434abd896a 0x3941a78abc950f 0x2afe2618604957b) (w 0x12c2560c0eb04e1 0x42a561c4270762 0x8cc34a4ac590b6 0x4c36f42338456))))))))) (q (q (q (q (q (q (q (q (w 0x2b1e41a8017001a 0x22c618c88b10391 0x1412564c6bf0629 0x1ae418a49399272) (w 0x286c0864acb9432 0x236646c8318959b 0x42a567c87504dd 0x19ac0e44ad1936a)) (q (w 0x199c4fa838095a7 0x2b5e17f861c95ab 0x180256cc1a9038d 0x54c04f4adb8b1e) (w 0xd3c2254153814a 0x21dc5044add81ca 0x181243bc0eb0216 0xcec1be47138e26))) (q (q (w 0x130c25c86d49413 0x2b8639c860295bf 0x2a2642980171511 0x2b8e41684f30f05) (w 0x2b9620084510849 0xda2405c34f1015 0x13cc3bf4ae785c6 0x19a40824ae9903a)) (q (w 0x188446a41058d52 0x2bb6506810a95d7 0x34c18c4aef8392 0x140c3838af18d7e) (w 0xf3c1fe4af3847a 0x2bde23d84fe95eb 0x13fa1f7c3ef0a09 0x185c4294af98906)))) (q (q (q (w 0x140a57dc5750af2 0x2bfe0868afd90b6 0x2c0622685c10aa9 0x62581c3670891) (w 0x1ad2582c0dd01be 0x35c19a4b07959e 0x2c1606b8b049613 0xcd40c2896d0731)) (q (w 0xb945674b0b8672 0x154411081ba961b 0x28644b84b0f8aaa 0x111425a89609623) (w 0x2c3435a831892c3 0x6a41354b1385ca 0x2c5e0d488b0962b 0x169a58cc89d0c05))) (q (q (w 0x27dc49e8b1b8446 0x2a065408aea963b 0x178258fc40b0631 0x102419b4b2188c2) (w 0x2c9603e81449647 0x26a593c671024d 0x3ac3c24b298112 0x2cb634d81c69657)) (q (w 0x9ba597c3d30b51 0x1112598c0eb05c6 0x17c1af4b33869e 0x140a1afc38106ee) (w 0xb8c0a543cb8796 0x6fc0ec414b81d6 0xb840d7826c837f 0x28140d88270966b))))) (q (q (q (q (w 0x2cde34a86910c82 0xf2c1e283c10a7d 0xcc41978376878b 0x8de11b831a8797) (w 0x288a59cc4e90889 0x163c2a04a2381d6 0x154410b85529677 0xdaa59ec5fd042f)) (q (w 0x2d062a38b3f87b2 0x28a5a1c3f109f9 0x7a41854085810a 0x127421543098612) (w 0x2d1616485ae8617 0x28fa5a3cb410c2d 0x1345174a3f86aa 0x241e48384fe809b))) (q (q (w 0x2162517c6251415 0x151c2d34b4990da 0xf5c1b5454787b2 0x10242248b4b888e) (w 0x164c1a9853e969b 0x2d3e2c886068b27 0x2d462db871d0a09 0x10a24b9c58f12e5)) (q (w 0xc0c47d4b538a5a 0x292e2c78a4a91f7 0x2d562a8801f0aa5 0x14ba5abc4c10a05) (w 0x15ec5acc5650a42 0xd3c4d84b5b8676 0x2d7e200844896bb 0x2d8606f80d70d85)))) (q (q (q (w 0x1de25b1c9a70a81 0x12ac4574b6589e6 0x14845aa4b67858e 0x3cc2194b698aca) (w 0x3a4078864296d7 0xf325b6c3850866 0x21b42cb83510792 0xf361c384ae8793)) (q (w 0x2694397c72f0b5d 0xcec2114b6f8b22 0x2dce314861a96e3 0x23a251fc067147d) (w 0x21b421a48e9889e 0x2dde364837e96eb 0x180a5bcc49d0bf5 0x12d42194b7b934e))) (q (q (w 0x268603389a096fb 0x2dfe23a84b7120d 0x10d25c0c17f04d9 0x14842e34b8381e6) (w 0x11b41c8836b170b 0x11a422282550e3e 0x17244024b8788d6 0x20125c5c8191713)) (q (w 0x2e3e2288b8d8b9a 0x1ac40f4b87970e 0x114440688051723 0x2cc3b0844708a6) (w 0x11ac236832f0232 0x146208cc46308d2 0xcc2124b938c62 0x18ac28c4b958846)))))) (q (q (q (q (q (w 0x207c242880d1032 0x324197806b1036 0x45c3b08a83100a 0x11ac22380ff029a) (w 0x464196846308d2 0x2e1c3ee82770f8e 0x23ac2e488188233 0x2014035881f0ec2)) (q (w 0x114c22885d1101a 0x1f7413b87c70232 0x118c236832f170e 0x11a640981068233) (w 0x1ce433a82f30291 0x1f72409c87f098e 0x9dc3e3487f8b9a 0x1dfa5c3c7dd1507))) (q (q (w 0x31c3968761022e 0x2e6613b87dc972f 0x41c03587c7172e 0x26d435580f30216) (w 0x2e5e1988b830dde 0x1d845cdc0c7020d 0x17dc16082c70fba 0x11b45cb87f10c5a)) (q (w 0x1bbc4da80f308c6 0x1f1a231c3311706 0x11b613b810b00d6 0xcc45c186ef136a) (w 0x2e763ee8b9781e6 0x2e8640c8b9f8b96 0x1092231c80908c6 0x2e325d1c45514fa)))) (q (q (q (w 0xb8c18c4ba588aa 0x13444498438974f 0x2eae51288049753 0x2eb6064847d0825) (w 0x2ebe25f82e51125 0x18b431087f1103a 0x275a5d8c3311706 0x27d419783310ab6)) (q (w 0x2ed62e587dc9767 0x2da208cc11908c5 0x2ede30384638b1e 0x3dc10e84d11485) (w 0xcc45c14a438662 0x2eee39886ee9773 0x2ef630e822502bd 0x99a44fc331113d))) (q (q (w 0xa7c18d4bbf833e 0x2440af4bc18472 0x254425f88928123 0x1bba5e1c3311127) (w 0x130407b8a9b9536 0xcc45d4489f913e 0x2a6c21c4bc581ee 0x341964a9b8662)) (q (w 0xf540af4bc7802e 0x6825e5c51d1793 0xb1c2fd4bcd840e 0x2f461988a78979f) (w 0x18945e9c2c70bed 0x246272809097ab 0x161c2eb82c50be9 0x2bc06d832c858b))))) (q (q (q (q (w 0x2f662eb88e297af 0x2f6e2c88b7b0a7d 0x14fa5eec0f31775 0x16b640885030b5a) (w 0x163c2d084b50636 0x186c35f870d0df6 0x1bbc375886d1416 0x25745c181230606)) (q (w 0x17dc4048295050e 0xcc45eb84ab15ca 0x175c31088170f42 0x2a0427a800c97bf) (w 0x78c0f4828714b6 0x205c3d08121023a 0x20325f0c5d70c42 0x48c18182c317be))) (q (q (w 0x12ac2fb828712ba 0x1e8431085d717c2 0x21ea5efc32d102e 0x3941a58427017a) (w 0x47400684f1088e 0x10045ca84ab094e 0x205c5e1880908a2 0x2f7c40e82e5065a)) (q (w 0x2f5c1a5830a9787 0x16f42fb82870242 0x18ac22a849d172a 0x2f0c4064bdf865a) (w 0x16142fc4bc397be 0x9dc5c887c697c3 0x1d845c8c5cd0fba 0x3645df4be3865e)))) (q (q (q (w 0x2efe5f1887f059a 0xcb25f1c58715d5 0x1fc45e18805177e 0xc0c1614bbf8232) (w 0x325f2c62b0bae 0x2f9e28f84e5075a 0x4845f4c2cd10fd 0x2f9c28c4beb850e)) (q (w 0x3cc5dd8bb897cf 0x2f9c229880917db 0x176c172812302ce 0x236c2fd85f7103a) (w 0x2fac3158817094a 0x3cc064846897cf 0x11a619784531012 0x1f7413b87250f8d))) (q (q (w 0x14741fc87450b9a 0x11c423484e5065e 0x324033881a88d3 0x34234816b0e8a) (w 0x17d423884a10af6 0x48408e82910bee 0x18ac5f58be70ec2 0x2f0c4028bbf101a)) (q (w 0xcb408c832f102e 0x18ac471411d8fe2 0xcc403389c688d3 0x8a452f481b865e) (w 0x1afc38083190a0a 0x2a0a4e3c6d313ea 0x271c1f8837900d6 0xcc440d8745011e))))))) (q (q (q (q (q (q (w 0x27da40dc2e5065e 0x206c40e84f511f6 0x342fa88170f42 0x11c42568131025e) (w 0x2034166881711d6 0x173c298412f88d2 0x4bc2e185f104ba 0x206e3f885bf051e)) (q (w 0x13c40a2814d088d 0x1614299800d005e 0x202412e85d10b9e 0x3642e188171762) (w 0xa3c0978469101a 0x206c2fc87f10b8a 0x48c09085bf059a 0x46408e871f051e))) (q (q (w 0x12ac5c640d9865a 0x5140178428823b 0x48c0b28b8d17ae 0xcb42fb85bd0bb6) (w 0x1f7408e82c70c5a 0x47606c811904ea 0x25fa091c3f90a39 0x11c419889cd126e)) (q (w 0x18b413c87c70bee 0xa3e4478106825f 0x20145ef812f1019 0xa4413a87dd0b9a) (w 0x36408e8121050e 0xf5c22440d98232 0x1144223411d888e 0x31c1988a0e8243)))) (q (q (q (w 0x33c508412f81e6 0x4bc3b084ab100a 0x2e3c08e481b8662 0x9d43ee881b1012) (w 0x17dc2fa83b7002e 0x2cc05c88170c5a 0x207417187129037 0x13c4277880d0efe)) (q (w 0x2e3247dc4b509ba 0x2e3249bc8fb0242 0x24de49b847115ca 0x17d24e3c5230bf1) (w 0x23ec22385d10a46 0x1f7413389c708e2 0x2bc3f885c7126e 0x5c05b80b30172))) (q (q (w 0x231c5d640b7902e 0x2034402876109fe 0x11c425084a7095a 0x12d44f44523865e) (w 0x2f841db85230bea 0x2de05980b9016e 0x203457589811039 0xcc423884a1076e)) (q (w 0x13d430d452397c2 0xb8c40e877f0c42 0x1cc2463c2d905ca 0x231c5f648fb81e6) (w 0x202440b8523002e 0x2de40d87f1016e 0x148e19884551755 0x201240dc3311449))))) (q (q (q (q (w 0x206e291881b0e16 0x1d840898bc50efd 0xb9405780b91036 0x12842c285fa9037) (w 0x114c22384dd002e 0x205c315881b1012 0x52240dc0b30172 0x181439c867501d6)) (q (w 0x203440e877f098e 0x9dc11e87c6918f 0xc5418c82a10fba 0x12d430287390d7e) (w 0x4845c88804926f 0xb941978809126e 0x231c08987611126 0xcc4172881b101a))) (q (q (w 0x207405980b9021e 0x224e14784389037 0x9d43ee80f3018e 0x2e32463c4bf0662) (w 0x231c4068ba50e16 0x9d43ee85d7103a 0x234e22988d2918f 0x201449bc4a715c9)) (q (w 0x111c27880170b9a 0x231c4048b8f102e 0x2cc05c8761023e 0x206c3f882750fba) (w 0x231e05785db0bae 0x20144c0c4ab15c9 0x1aac44c49c78b9a 0x2ea244cc4390dde)))) (q (q (q (w 0xbcc4e3880901ee 0x1f7446381130efe 0x207440d87f104ea 0x2bc19880b70bae) (w 0x206e2b587c6816f 0x2eb2463c62113ed 0xc5435b89c7918a 0x234c574880d05ca)) (q (w 0xcbc3b0811f028e 0x5c49b880517d2 0x205c223844907ae 0xa5405980b9015e) (w 0x2c9c3724147850e 0x1d840648bad08fa 0x1144406880517d2 0x43c197814708a6))) (q (q (w 0x28943b04147852a 0xcc42e687dd059a 0x163c2d085ac91a7 0x20744638a0b096a) (w 0xc5418d82d905ca 0x1bac38683311762 0x1c2a2d6c86d0df6 0x251c3ee45238a46)) (q (w 0x26d408380c70b5a 0xa5440b87a10d7e 0x1bbc1988b8301e6 0x1d84291880d1706) (w 0x148e46988050662 0xb8c22a889f1019 0x44c099877f084a 0x202446988050a46)))))) (q (q (q (q (q (w 0x2e4057810f028e 0x51e22a870a8267 0x48449b84f1002d 0x4bc40485cd100a) (w 0xb043b0811f0fba 0xa1c09987f1058e 0x2bc05c80b3016e 0x2de08c881701b2)) (q (w 0x2b0a06cc3b1084d 0x47e2008ae508a2 0x109206cc0d90849 0x2e5c404412f9586) (w 0x1f7453e811f0267 0x244a08fc8190b96 0x2dc08f832d17ae 0x11b45da45238232))) (q (q (w 0x11b65c186ef136a 0x10042d6cb9f1011 0x148e05b88190a46 0x1fc449bc2751769) (w 0x283e4d8881093d3 0x114440480f308d9 0x2dc40c83310a46 0x2a6c17189e888db)) (q (w 0x114440480f30982 0x13bc0904523901a 0x227c40e880914bf 0x1fc407582e31026) (w 0x5c2e587dd04ea 0x44c3bf852301b2 0x2f5c23680b90166 0x4640878817023e)))) (q (q (q (w 0x46640680b71032 0xc5208fc56117a1 0x148e151846d960e 0x2dc40c81191711) (w 0xa44145861a8233 0x204e31385d48523 0x226617180f71131 0x2f6a44fc9a70a7d)) (q (w 0x227c4d24a7d8662 0x27a244fc3310b22 0x27a6386873511ae 0x2a6e3e382771769) (w 0x1754561c4551711 0x2f44035843e960f 0x2b0e5618818964f 0x20625c6c5650ba9))) (q (q (w 0xb9452a4937926e 0x1ae44a4899e971f 0x163c2a981a30632 0x14845c787390c06) (w 0x1f1c11e8b8d0b9e 0x29f43ee881104ee 0x24dc3f882e50b96 0x2dc40c81191586)) (q (w 0x10e607984389587 0x10e25c7c5630f8d 0xbcc54c44398662 0x2b0c13b8b8e9723) (w 0x2b0e05b8819176a 0x20625cbc5651021 0x2e963ee8b9f8b96 0x189c5834ba9816e))))) (q (q (q (q (w 0x2eae4b28b82960f 0x1f1c4088bd10e1e 0x2c1c2ad856b0aca 0x1ac5694b078662) (w 0x204411e8bd10352 0x156c2b287f10f8e 0x114c2ea827504ee 0x189c5d48b071012)) (q (w 0x206408c8ac3103a 0x5ac28e40b7816e 0x111402b84468233 0x23f45e88b969587) (w 0x1ac1be86c915a7 0x206c2ad832f0662 0x3f41b1844a960f 0x21fe13b887e9753))) (q (q (w 0x2ec620084511585 0x1ac2b0843f023d 0xcbc198887f0f8e 0x29f221fcbb1100a) (w 0x19cc3544bbf8abe 0x2f0e17181490ce7 0x47a5e2c0eb1446 0x6a45e28ae913d2)) (q (w 0x2f0c59849e9896a 0x27a454d4ae981d6 0x227a087c43f021e 0x1754314881d0abe) (w 0x2e2244fc2790f8e 0x1fc444f89e988a2 0x43e21f84b5021e 0x1fc440e82e514f9)))) (q (q (q (w 0x18b4310843f8aba 0x1f742e688051312 0x29f62b08a82913f 0x29f413b8b270f8d) (w 0x20641978331113e 0x43e58380b7021e 0x15440dc83dd0b51 0x6dc5c7489f8aaa)) (q (w 0x2c9e1b389b094fb 0x227c2254a7d94fa 0x155402a84531476 0xd342994b8f86ce) (w 0x17240c4881912ae 0x1b4c03589c5038e 0x2f0e22883cb100a 0x112c44f860f0ba9))) (q (q (w 0x2e3c40683f11786 0x68c02a81b70f8e 0x29f429085550aa2 0x2c1c087881106ce) (w 0x112205bc0b7000e 0x189c5c6410f80aa 0x2f0e2c481a094fb 0x188440c80b70b59)) (q (w 0x18b449b45ad971a 0x1fc41728bb6926f 0x12fc4b28737126e 0x2e0a49bc33112a2) (w 0x2f161be8bb790de 0x20345d0c62b1741 0x146249bc81d126e 0x24dc5c64bd782ce)))))))) (q (q (q (q (q (q (q (w 0x16b605b88090b5a 0x9d413782e50fe1 0x1bbc35585cd0fba 0x202440280f31772) (w 0x9e44e687c6926f 0x27d413782e50fe2 0x3cc37786eb0d56 0x24dc22a880d12a2)) (q (w 0x296a49bc8090662 0x1dfc31f84b503e6 0x1fc439682db0de2 0x1f1c0d982790cf6) (w 0x1e842d083f1139a 0xc40a879d102e 0x84c37589f50a72 0x2e0c37786ab04de))) (q (q (w 0x2cf2001c0f30662 0xc30c879d8b76 0x201422a880d1766 0x1aac13785cd05b2) (w 0x2e0c4a186ef0dd6 0x207409987dd01e6 0x17444048331126e 0x10fa099c5ad016e)) (q (w 0x2e1a21fc6270c62 0x1bac38685cd023e 0x203422a88051772 0x1c443558a148b5b) (w 0x15ac3e381a917a2 0x16b42ea88110aba 0x16b64068811087e 0xc2c40ac5270ba9)))) (q (q (q (w 0x19c085430b912e 0x16b62d68808926f 0x254630b8b1b0c35 0x2efa541cbbf1505) (w 0x2dc2d64b8785ca 0xcc44eb45ad8266 0x1bac4fa855d065e 0x204405b88091772)) (q (w 0x269205bc5ad0266 0x1aac5984133897e 0x2ece2de8ac28b5b 0x17ca51cca390bf5) (w 0x10142124bbf88e2 0x205c0098bc697b7 0x2f7e105858c978f 0x23fa5f0c5210a65))) (q (q (w 0x13745e34be789ae 0x17742374be989ae 0x136c5e34beb89b2 0x248c3cf4bed89ca) (w 0x16f42f9479f81ee 0xea41d684231247 0x2f1c20188fe97df 0x12845c54bf197de)) (q (w 0x18ac5cf4b8b8936 0x2fd62b585d497e7 0x2f7421c4bf797e6 0xc345fb827a8873) (w 0x1940824bdd84aa 0x3ac13c87c71532 0x207419288da97ef 0x1d840638bf705e6))))) (q (q (q (q (w 0x5b40b987450efe 0x147c5ee87f102ea 0x2e7e5cf8bf30942 0x3ac3e3823d1625) (w 0x2024270877f04ee 0x2f7625a82e50872 0x20243bf82e30871 0x2f7440e84df09ce)) (q (w 0x10e625a82750fe2 0x128c0b8807d0281 0xaa412087610e8a 0x2dc42b8319052a) (w 0x2074172862b1032 0x2f7631887f10c4e 0x2f7435a88751661 0x145a5eec6310fe2))) (q (q (w 0x247a5fbc4a302ce 0x14842b285530346 0x222430188110b1e 0xaa418a86b5113a) (w 0x2f743bf8bf70ec2 0x207440c87f105ca 0x10e4313862b0c62 0x14525eecb9f0fba)) (q (w 0x1f7421c8bdd1716 0x156c5694439973e 0xb941374ad39036 0x17525cfc0f31717) (w 0x139c08c4ad395a6 0x19451187450efe 0x8f438881c90d56 0x1f1c3f881a917a2)))) (q (q (q (w 0x1dfa08cc27704ea 0x2e9456085d70586 0x1c44355826d05b2 0x156c08c81a917a2) (w 0x206c56986830baa 0x202208cc5d5103a 0x1dfc079816d13f6 0x1fc4136827105e6)) (q (w 0x2fd43e38b870352 0x164429f87110d56 0xcc42ea855b0232 0x9041fa85b68233) (w 0x175408c8b969037 0x20743cf877e8233 0x1dfa3cfc4d909b6 0x2fa44048a4317da))) (q (q (w 0x290e5d081188eff 0x2f1c3d089251711 0x14845c78b0f06c2 0x2a0c408856504ee) (w 0x20245f987dd05ca 0x206431887f11486 0x464313881d0c56 0x123c5c449258872)) (q (w 0x2f1c203892508de 0x20245c78b0f06c2 0x159413b85211486 0xb943bf8a831022) (w 0x207440c87f10fba 0x189c315863117e6 0x46605b84390232 0x124c402863d0ec1)))))) (q (q (q (q (q (w 0xcbc1988471091e 0x100c5d18bb48873 0x1ac21c85c9100a 0x2b0a21cc11907c2) (w 0x21bc1bc463d880e 0x10e431e88091706 0xf84197833100d6 0x68c50744398232)) (q (w 0x271447e81c9023e 0x1a41bd86d30d92 0x1d142b1877f847e 0xcc45e383f9079e) (w 0x46421c83e1065e 0xf3c3bf87448873 0x12443bfcbc707f2 0x156c1f0832f0662))) (q (q (w 0x1dfa437c62b0baa 0x1dfe1f0832f0662 0x101c40288d31011 0x17642378bf10bee) (w 0x156c437877f0722 0x18ac08c80b70baa 0x2f1a05bc4391032 0x2fa41e888090f3e)) (q (w 0x46419880b7096a 0x2dc5fa87c6816f 0x10e45f98b988873 0xf2a05bc0b70f8e) (w 0x157429f870f1356 0x14fe5ac88108873 0xdec36488fd023e 0x24d435c406980d2)))) (q (q (q (w 0xcbc198806886f7 0xf845fa87c70ac6 0xfec3a283ad0752 0x14fa034c119016e) (w 0xea41d68069087e 0x2e72034c119016e 0x115440488050b9a 0x2ee2034c06908a6)) (q (w 0x12fc40e40b790da 0x250c07980030de2 0xf2c2ae881116d2 0xcc41f880b70d92) (w 0x16da001c069101a 0x1fc42c780b7847a 0x1f74408827516d2 0x23f439085cd023e))) (q (q (w 0x158c4e686c91356 0x1a440683f10662 0x46443f87c68233 0xc4048989100a) (w 0x118c4084003960e 0x259439b81330c02 0x203425f83310862 0x158c54d411980d2)) (q (w 0x2ee437589f506ee 0x2074310881907e2 0x203419783310232 0xcb208cc00300d2) (w 0x2b0c5728b95015a 0x25fc25a8471088e 0x2a6a08fc4010a06 0x47c37f8935139a))))) (q (q (q (q (w 0x27a419885c9100a 0x1a440681191012 0x47e034880d07e2 0x4ce19885910871) (w 0x118c196c2e50c05 0xf2c364889d0873 0x4cc408862d0fe2 0x2074034880d07e2)) (q (w 0xc08f88190c42 0x2f41b086488797 0x12d408384451586 0x1aac33487390c0e) (w 0x1144172826f0d52 0x22f4303443f8802 0x39422384b50a7f 0x20142288401087e))) (q (q (w 0x163c13b87dd0b9a 0xf2c2b187c716d2 0xb941f881331022 0x18b431087f1103a) (w 0x203440b811f1032 0x464404800300d2 0x22744038b688007 0x4661ec861680d3)) (q (w 0x111208fc4c109fd 0x101c223413386d6 0x14cc5e6852e8797 0x17c4258443f8b82) (w 0x1bae24e84228c93 0x282a387c6231135 0x137c30b47458b1e 0x1e7e15183148eff)))) (q (q (q (w 0x1b5a3f8c0cf110d 0x20a4009800d002e 0xa4e1808292900f 0x112c22383671645) (w 0x21be10d85a8901b 0x21fe1d2845b0709 0x234e17682f111c9 0x1f6a492c4550ba9)) (q (w 0x324067875f11d6 0x283e01a81a093d3 0x164a521c2cd0ebd 0x101c5f345938aba) (w 0x3cc1374a838922 0x7c2569c8751537 0x17dc2f982090506 0x2c412f8252960f))) (q (q (w 0x2ce62038b389647 0x2e1e11283df0b4d 0x1e525c4c4bf0865 0x26b41c04b978b96) (w 0x2e762b587909733 0x1aac5d0c7391111 0x2e962e587ba9747 0x2ed635a889d0439)) (q (w 0x1502565cacb020d 0x2bb4552466b8cd6 0x24e25dcc55b00d6 0x131c302493987e2) (w 0x5fc1aa8542978f 0x2f462c88540979b 0x2f760be817f1559 0x1ec25f3c4bf0c01))))))) (q (q (q (q (q (q (w 0x1a6c48d4be98a82 0x1a9c386854097db 0x9dc2b1879097e3 0x1d5c4e787a497e7) (w 0x1efc2eb8469124a 0x1a2443a86691236 0x5f40bf81c70d06 0x1e6413b879117e6)) (q (w 0x1e44035862b04ea 0x2f8c52d49cf84ee 0x1efc2738be5128e 0x5ec511891b0eea) (w 0x1a0c43a862b0f6a 0x5fc5f9806b038e 0x9d43cc4be382fa 0x273e4e78b9d17c6))) (q (q (w 0x1d124cac9950865 0x2e042a087bf05b2 0x1a0c43a88fd1236 0x1ec42b0806b038e) (w 0x9d43cc817d02fe 0x2a923a2c2770f22 0x1ac35386870ac6 0x2f8e0cd88f8973b)) (q (w 0x1efc27985a114b6 0x2b9c3ba8b9d1236 0x1ea42908b6900d6 0x1e643da817b02fe) (w 0x1eb413b879104ea 0x2a5a3a2c745139e 0x2e7613886a90cd2 0x1e440bf874501e6)))) (q (q (q (w 0x1a1c556474584ee 0x5fc07982710d4e 0x156c13b879102fa 0x2af45794bf38e8a) (w 0x1ac1f889af1772 0x174c13a87991773 0x1d142ad8bf30f52 0x1eb40bf82770f22)) (q (w 0xb645394745939e 0x5fc5608b810eea 0x2fce0cf8956939f 0x2d8a384c7090a81) (w 0x5fc5fac8890b22 0xc6446e8b8097f3 0x163c2d08be897f7 0x9dc3c84be982fe))) (q (q (w 0x1e4411e8bfa97fb 0x2ffe3df82e504ee 0x2ffa600c62d0e89 0x1d1460087990c42) (w 0x1a9c343899e8e8b 0x189c48787be97ff 0x1e440bf85650baa 0x114c13a879904ee)) (q (w 0xb942af8bf89803 0x9dc3c886270f7e 0x28ea5fcc2750f32 0x150c07287bf069e) (w 0x21d447e82711236 0x1a0c5564a3b82fe 0x2fe42ea855b1476 0x5fc2298c010f62))))) (q (q (q (q (w 0x1e6413b879102fa 0x174c5dc4a3b84ea 0x13cc56e4aad82fe 0x23f43ba82710a86) (w 0x2fec34182e310ea 0x5fc11e863314d2 0x2ab42ea87450f32 0x9d43cc8a3b0f5a)) (q (w 0x18722a1c2770f22 0xb643df858f096a 0x2e0448d854115ee 0x1a2443a88fd119a) (w 0x1e940358aa50d06 0x5fc2a185d108a2 0x1d143dd82770f22 0x9d43cc8a3b0f5a))) (q (q (w 0x150e13b87910ac2 0x16da3a2c93f0c05 0x158c5fd80d30e46 0x163c035823d07e2) (w 0x1eb42a187b116d2 0x9d43c887991476 0xecc1a6454384ee 0x187c2de844c8eeb)) (q (w 0x3941a789d0927f 0x16443358aa493a3 0x15943c887b100d6 0x28ee2ad817f0ad6) (w 0x1ec250ac17f1429 0x2a9630089a508c6 0x2ff2556c17f17a1 0x1aa4334810b00d6)))) (q (q (q (w 0x150c3d480f3142a 0x28a256ecb970a87 0x2e5e2a98b8187b2 0x2ab63df8aad0f61) (w 0x2ee62a185cd0f29 0x17da5fcc4791525 0x18ac4924bfb894a 0x1eec5dc87a517fb)) (q (w 0x12ac3ab4c0195ba 0x300e14a82a10bee 0xdc425a8be90c2d 0x17dc4ae89430866) (w 0x12ac5c487bf0bae 0x41c08580c70eae 0x1aa4386866912ca 0x5fc50a80f30d4e))) (q (q (w 0x150c3ca87b502f6 0x2b743dd8bb90f4a 0x2a920bdcc010f5a 0x5ec31087bf097e) (w 0x30043d68add0f76 0xfc428186fb113a 0x5ec31087bf097e 0x30043d68add0f76)) (q (w 0xdc65d78b8882f7 0x5fc4b547b581e6 0x1c443558a149287 0x156c2b287b1179a) (w 0x300c3ca417b82f6 0x90c4d147b18a86 0x268e1e8851e92d7 0x122a50ac2e90629)))))) (q (q (w 0x2b743dd4aa5873a 0x2f3605e84269773 0xfc40358b9917b9 0x1d5c19d849f0f5a) (w 0x2f40638427084a 0x114420085430f2a 0x2e662ad817b0f52 0x1a0c3df8875139d)) (q (w 0x172c3dd8bdd1476 0x5ec3d489890ab6 0x2e924e7c5430f2a 0x150c3ca89cf0c5a) (w 0xfc41348318939f 0x188431587bf0f5a 0x4d3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1703885830509216145507382959587332),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,127006949040225),(38,1044962122310688903),(46,18790817799),(52,1860113648220643390),(65,38884340957047103400135936313234882695),(66,7674638256168252801039),(67,9961593105315117785094),(72,68009715161149554038136982),(83,1703885830509216145508482672541700),(91,13577299091389214629929),(93,968373436358566035),(105,15975348776831556067336),(108,972894631594926228),(130,170975534678024),(135,7969961829224420794503),(140,9445881521098123239623),(142,972895731106570390),(143,1585320401323089951),(144,999917329072144534),(145,77379554490087314904318097),(151,623989487689483388551901184148),(153,69521425955105635693084806),(163,1139534415078768788),(165,1288081174836797454),(169,62870636590030026458628232),(189,712739),(199,176478126571600),(200,1315079681447600132),(208,810742502202318980),(217,10847144907794660253702),(221,95668787273862),(222,126455112851590),(223,574473698510493251341944684678),(238,2515281252579394438835855339831324),(267,1071984270166999166),(270,1720444882482896927),(271,1441220604597764125),(281,122105418783587037975224354),(283,1441187618913361937),(297,102266662445202),(301,436900846740488214),(308,1069676917490903649618221203491),(309,292768063861080086),(320,1878035133500973082),(327,23018520596),(328,1153061707239088283),(329,77078245219249011094184093),(342,21542125576),(343,59545574077252983581696132),(345,869298644079460476),(346,8633945525139679756445),(348,8633927506343123763357),(351,1724939137671036976),(353,9445881521098324426911),(354,1153061709319512237),(356,3481969),(366,1441220604597854239),(379,8633945526239057166495),(388,139650863194270),(389,77380587521268441148989588),(395,38387195193892566200614943),(406,210015244632129),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(417,1459212463857246212),(422,116561924366468),(431,812187197062890234389511913540),(436,34087410851848),(437,126457663250566),(440,572010484829003798),(445,2695489),(450,15053020595190753755202),(452,923326993851793540),(455,932334193106534532),(458,986377388634980484),(460,119860593524899),(467,128452353245149422426816524),(478,292766964349321224),(482,13209454081026391023695),(484,15237582613719651319887),(485,999919528296767638),(486,8265136760400524206236),(499,15053020599039849799746),(503,1585320401323008017),(517,176480139927614),(518,981902380739747986),(540,1720502059772158017),(543,8560239617486827618436),(561,15503056993),(562,138552693194805),(564,1139548159779184797),(566,35738289143830),(640,1724931989905834064),(657,562985691710398486),(671,4685968444013859700798),(673,1482787),(675,131407277514926),(676,571992889354346504),(678,26391030841364),(679,139654889193525),(705,307042076882473917298936135724),(710,138554371571884),(713,24025817167),(723,131407076245678),(724,139654017433774),(726,29058670623),(729,10367565624764386639920),(752,1144052860663316666),(767,1010197459362789713817104908354),(772,38387453524891684802379814),(774,1157563659545469103),(794,14351864145614343290884),(795,1044959372659425413),(796,14499438098204019703812),(797,14647012050793696116740),(798,999919528296767623),(799,14499618255385133416482),(800,14942159955973048942596),(801,15089733908562725355524),(802,47833453740054),(803,1157564757311471669),(804,77682228675858689999601820),(805,154487894016080),(806,67707446749699107198189704),(807,1445714860993806384),(808,1157564750667448373),(810,3318029),(812,3481873),(813,3514641),(814,3252501),(815,1585336894333083677),(818,13614165527149926465544),(820,3514649),(821,1337629569448730662),(823,3416349),(824,3547421),(825,2547999),(826,3547423),(828,3252517),(830,3252519),(832,3350823),(834,292766964349321236),(835,3481897),(837,8523404687681584226503),(838,138551350526005),(839,14794766178158820032578),(840,14610298719827390726178),(841,14942340130748496445506),(842,14905446625006743552034),(843,15089914065743839068194),(845,2548009),(848,3547445),(849,116561117970485),(850,3449143),(853,3547447),(854,3252549),(855,1148557007630377119),(857,80273342496803),(863,3547457),(864,3318109),(865,756685010740740136),(870,3023177),(871,11275468809),(872,2941257),(874,14610298737421724516418),(875,954843394345042004),(876,864771401797632064),(877,1134987379439861884),(878,1143994578694602878),(879,963850593599782998),(881,436899746758688776),(883,2810153),(884,3449175),(885,9335065929974743187652),(886,138552692867125),(888,3579091736498750930966),(890,1035908187637710950),(892,1008886589873487968),(897,3579082725450198777904),(898,810728206269186100),(900,1896075923242672166),(901,9335065929974743187604),(902,3481959),(903,1148557009039925468),(905,572010485298987070),(906,657604719426961424),(910,3023201),(911,12081062043),(914,59378191638545),(915,9335106449725394895010),(916,1134992872366907445),(917,3121473),(918,170430141308959),(919,1724939137671037008),(920,29058646038),(926,25703202838),(930,170982581846078),(931,9408893443614701092999),(945,9445872513899875238061),(954,130306356584580),(959,9445881521099197128919),(960,711649014467035166),(974,1148555909662572775),(975,1441220604597878837),(977,1035926876180766772),(984,77380587633854573407871011),(986,69825498636353),(988,77380661434346623454363806),(996,1035926878865449012),(1007,810733703222796349),(1016,153937467056181),(1017,3984965147611575386129),(1027,981901280825409620),(1029,972895731105456151),(1030,69823657410009289765077124),(1031,1477237858892283912),(1033,140203303641304),(1034,140753394925765),(1037,1657385142991724561),(1039,436895897662758920),(1067,175926223011871),(1068,188023401332823),(1069,2892057),(1070,154487894032476),(1071,4612122919273994035222),(1072,210015244443679),(1073,9408893426020367302818),(1074,423386198426435592),(1075,108313439240333),(1076,1540284404713701407),(1077,9408812373322977894598),(1078,3383639),(1079,139654017433777),(1080,1544791853705510950),(1081,463922444504473622),(1082,3383607),(1083,69821538754568),(1084,18858098710),(1085,4160929812),(1086,46733405364246),(1087,123314455468334038047637570),(1088,3416445),(1089,170432825516073),(1090,51510160965148391581711115822859075588),(1091,18791194644),(1092,210015244574782),(1093,1153061708313116883),(1094,837758051981418645),(1095,2810137),(1096,51682885156881),(1097,423386198426435604),(1098,62870636653085369849487502),(1099,77380587570808037050065044),(1100,423386198426787871),(1101,1153061709319864540),(1102,3383679),(1103,76775349875234927529214087),(1104,572008835561537558),(1105,69824827342879),(1106,140204713017564),(1107,8707854093673433104436),(1108,141304223498304),(1109,141295566454848),(1110,9297884160865784561694),(1111,1148557007965921468),(1112,31434469665959508711882760),(1113,141304357945408),(1114,141295700901952),(1115,1153061709319733436),(1116,2892087),(1117,572010485097603134),(1118,210562987049040),(1119,140204712984792),(1120,534844504167757660019835174942),(1121,4058752127208035500054),(1122,3416405),(1123,140204712902846),(1124,2892119),(1125,53332622893126),(1126,3514721),(1127,9335025395925070807187),(1128,176478126587984),(1129,2576128490155799620174094440693794),(1130,1153061709319864508),(1131,210015244501057),(1132,4685968442362645954608),(1133,1148557008301686972),(1134,2629943),(1135,21542453286),(1136,69823350833190),(1137,9445872513899069612189),(1138,2150158270771006118241827568320546),(1139,8523538463),(1140,1013430876867567764),(1141,9445872513898734067869),(1142,633901773306272447823716139170),(1143,175934678769712),(1144,9335025395928627650708),(1145,35738288988198),(1146,3579091732649453535280),(1147,3416373),(1148,1139538264241578148),(1149,29058850878),(1150,3383655),(1151,9335052421375286984858),(1152,193529012559952),(1153,141295700410421),(1154,227055460081686),(1155,436900847076171798),(1156,170428463366175),(1157,170978420703292),(1158,66497856775239681491239059),(1159,69823350775846),(1160,170437120409622),(1161,972894631594459269),(1162,139652204838965),(1163,1044959373397991630),(1164,990910679573217485),(1165,170432825663526),(1166,117661971955765),(1167,69823350931494),(1168,636377653089677302541762052244),(1169,1153060608667254995),(1170,140753059455189),(1171,23689592840),(1172,22078996488),(1173,124258908332187),(1174,1013431976379195542),(1175,69824827088918),(1176,210562785665094),(1177,1441221704109391903),(1178,3449161),(1179,18790662161),(1180,468427693735067656),(1181,3837359668177857462280),(1182,1153061709319880926),(1183,77077802650529023699435670),(1184,69825297104934),(1185,69825297129507),(1186,9298212983020935807172),(1187,9335106447525834768546),(1188,3449129),(1189,3837359667078345818120),(1190,27716272150),(1191,76170960756907506736398469),(1192,9445881521098660233422),(1193,1535784652907249672),(1194,1139531116677685405),(1195,1139538264241840292),(1196,990910679572709509),(1197,9371909852130196578344),(1198,9335106447525364908189),(1199,194072325898302),(1200,534855084482612858584291737662),(1201,628940642424295230179183345806),(1202,3514711),(1203,2810167),(1204,1333122667527872550),(1205,62870599741582824055120008),(1206,1139534965237235890),(1207,9298023808193998979227),(1208,230901804417072),(1209,1148539963320819823),(1210,69825498234911),(1211,23623114846),(1212,194068164886588),(1213,3579091739246523301948),(1214,436900847076171846),(1215,23623114844),(1216,1139528917520195732),(1217,116560313163828),(1218,66497856833786476647055505),(1219,972895731307806868),(1220,140753059373269),(1221,140753059455191),(1222,1126024165750988987),(1223,11879637126),(1224,391851654649266198),(1225,1044959372122824868),(1226,51682885287958),(1227,127558517104804),(1228,175930383802409),(1229,1148555905367113890),(1230,9371959420870940672028),(1231,162730942472230),(1232,180326886850577),(1233,77379554494593114159308960),(1234,210015244574814),(1235,3137895),(1236,98966516178965),(1237,3514697),(1238,2695465),(1239,3578983638010448625672),(1240,15503769766),(1241,98967321485352),(1242,3547417),(1243,29058301960),(1244,8302007728900404797638),(1245,9445602263833211363488),(1246,436900847075622920),(1247,67102393593621030745907350),(1248,153934379532305),(1249,18791718932),(1250,3547433),(1251,1878054376632254493),(1252,70730683680981960566825122),(1253,1477234008789426184),(1254,180326417088553),(1255,117110940704803),(1256,968389374981496855),(1257,1013430327178879174),(1258,972895730300797075),(1259,1477237858892300356),(1260,1477237857080344617),(1261,3984965147614998298672),(1262,1589827848435712068),(1263,75566055071195379098968221),(1264,9408830389920510238877),(1265,1044959372122628260),(1266,42540407589477549259031706479166587036),(1267,139650057355349),(1268,633901773896568260375270129685),(1269,2531609),(1270,139654017376430),(1271,53331011903508),(1272,227057674493990),(1273,1544791851490902024),(1274,3481929),(1275,1153061709319749822),(1276,8633945523490613641361),(1277,77379554463065167451390111),(1278,22078980104),(1279,105565196558400),(1280,77379554476576516559077533),(1281,34087410778120),(1282,1787965338231693316),(1283,138550545711189),(1284,1477288986652753928),(1285,1153061709319880894),(1286,2433305),(1287,887308094182588581),(1288,5839044628),(1289,89464347758918367367462917),(1290,1441221704109490207),(1291,1153049062989807701),(1292,3449113),(1293,2629913),(1294,8597155632980245651604),(1295,1044962122310148135),(1296,18791719061),(1297,170428664692767),(1298,47834460635165),(1299,27649646686),(1300,117661570228358),(1301,1035944471051493460),(1302,18790645765),(1303,1148557009173881022),(1304,7010483411371250794591),(1305,18790916101),(1306,1153061708313157822),(1307,1477237856945709064),(1308,633901772974231069891986161824),(1310,463918594536030230),(1311,572013783363747857),(1312,9408852906269715611798),(1313,9334917296341484306460),(1314,572013783363665942),(1315,1134986279256465449),(1316,954842291477291049),(1317,127558852591727),(1318,1544791852162007048),(1319,864770297587703849),(1320,9445872513899606802629),(1321,9298194926832661831741),(1322,238048629997616),(1323,138004548583588),(1324,9445872506202152796324),(1325,633902377769191254640641196191),(1326,1396163717603049503),(1327,9408807868623838896278),(1328,1720444883154198590),(1329,1130522268155822230),(1330,175926223011881),(1331,202317321011248),(1332,1333122667527872547),(1333,3023129),(1334,20804255763),(1335,7084274891259944075280),(1336,1585336894333083733),(1337,9445881522746920779935),(1338,846776247694557221),(1339,1153060607593251003),(1340,1612345848116068393),(1341,1720444884026662943),(1342,140203236532440),(1343,8117540287063797440669),(1344,9445881522749269713084),(1345,1139534415481462938),(1346,122406174359337265258348548),(1347,981897982156210240),(1348,1144034165945630846),(1349,1148557008100139198),(1350,1657454962383061072),(1351,911201249575474210252008521808),(1352,53199119357155448965939336),(1353,193520556802125),(1354,202317321011280),(1355,18790817814),(1356,20804255775),(1357,20804460606),(1358,227057674731582),(1359,1585335794821406800),(1360,990910679573217301),(1361,5192925790412392166615818428465168),(1362,105181121517887267174752284),(1363,8228216236355917185054),(1364,153937332477957),(1365,9298163434072474353694),(1366,1612428320011255843),(1367,119687567288490562035482690),(1368,168797668150216573936684183447023231483908),(1369,77380587498732848476881044),(1370,175934544551998),(1371,1477237857751449641),(1372,3837138962656104972296),(1373,8117535783463230546077),(1374,972895723387936791),(1375,1720444883154100286),(1376,20804059167),(1377,999917878962176135),(1378,23689609224),(1379,981902380337037398),(1380,238048629997628),(1381,292768064666255380),(1382,21542109192),(1383,27716468758),(1384,29058318344),(1385,27716673598),(1386,1265568675265019912),(1387,9445881514501053358239),(1388,10920940922624901677064),(1389,210022760964190),(1390,1024035),(1391,119688342092277903713206338),(1392,237503035326526),(1393,8228216247351033626654),(1394,120960709206164),(1395,35736678293512),(1396,51681408835610),(1397,140204713017532),(1398,19931512840),(1399,3837138962656239206408),(1400,15975348777931067695112),(1401,31435650401713007995723784),(1402,123159329734855),(1403,1585335794821480533),(1404,1585335794821480477),(1405,140753260757118),(1406,154487894032464),(1407,436900846270316552),(1408,70126220933327874010955926),(1409,8523368657784918950023),(1410,959366236432547868),(1411,633901773896631326170330546338),(1412,64382642513860942950875268),(1413,626461136084909589234153734276),(1414,227057674493974),(1415,8560329705973257404550),(1416,154485746286640),(1417,69823350833174),(1418,3800322047248028737558),(1419,31435871632027606571098120),(1420,227057674862654),(1421,131407076245695),(1422,9445881522747927675086),(1423,572013781887467568),(1424,1144052860663341242),(1425,12483715221),(1426,66498484090639526938181777),(1427,127008022773895),(1428,53198639737299335484866695),(1429,117658348077079),(1430,11474343210751126437896),(1431,139654017458350),(1432,20804280351),(1433,999917878962176071),(1434,170431215050799),(1435,51509735027119074660928942329806602244),(1436,1148538315999994054),(1437,1612420065218322470),(1438,1148548762434330850),(1439,131407076188294),(1440,131407277514886),(1441,193520556818524),(1442,1914090322020597840),(1443,77380661420841873899577478),(1444,227056064118871),(1445,69521204589670402033369222),(1446,8486475169633473290374),(1447,1720444883556876350),(1448,4058752123909836505136),(1449,8744747599968431546516),(1450,1071984270166999137),(1451,1585320400987488287),(1452,15839584452),(1453,15503040581),(1454,15503507527),(1455,972895731307823254),(1456,7859128219301800099880),(1457,1724939137402593318),(1458,9408843898517549547550),(1459,1148557007496159389),(1460,15973802081),(1461,22952001623),(1462,56826646987983072070380302455355490308),(1463,4685959440663499751504),(1464,990910679573217349),(1465,1148555358832697534),(1466,227054990180374),(1467,1855540226450571272),(1468,9445872506202488479932),(1469,197370860912702),(1470,188031454339094),(1471,563003285842878486),(1472,131406002446470),(1473,22951944262),(1474,137454457340082),(1475,16040902799),(1476,1540300898059345942),(1477,170432825663510),(1478,17181761752),(1479,8560329705975069728903),(1480,20804788255),(1481,8302034753247350628512),(1482,990910679573217413),(1483,70126220951341722831732870),(1484,1049455813917433877),(1485,153935184896022),(1486,2751774742),(1487,170432825843777),(1488,237503035269182),(1489,170982581788734),(1491,175926222913567),(1492,8191327264457945768071),(1493,28790415430),(1494,1531277205324726301),(1495,1544804497686716481),(1496,122060220833927),(1497,1130525566757953671),(1498,1445725305213296671),(1499,22079529030),(1500,2064419),(1501,23018848278),(1502,633902377326325282232486584470),(1503,1153060609606910045),(1504,175926222954541),(1505,8744680027829260558468),(1506,468422194700517384),(1507,1720444883153960991),(1508,67103094659984316997820566),(1509,5192853998655858964055549866664086),(1510,972894631594852373),(1511,9445872506202152771741),(1512,1612358492567167014),(1513,9445872513898734166173),(1514,9408979025751315062941),(1515,77379554490089514531545245),(1516,9445881522747591794845),(1517,990910679572709523),(1518,162734700568611),(1519,138554371571853),(1520,127558852575396),(1521,1139538264241643693),(1522,1148557008301318303),(1523,1720444884026662999),(1525,9408852908469007302810),(1526,163286000082982),(1527,77380587498748243787522253),(1528,1400679964231917606),(1529,9335097460669155811461),(1530,572014334193418278),(1531,68010268680583500598075549),(1532,193520556744781),(1533,9445872513899069669533),(1534,139103792013525),(1535,170977279680550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec42eb85651559 0x5f44c48b9904b2 0x2b743dd817b0f52 0x1e54534868311fa) (w 0x1aec134823d0a86 0x8f45348687138a 0x273c3cc8add0f76 0x1a1c5ee417d8ac6)) (q (w 0x5f62b1817d0d3a 0x250c35984b51761 0x12ac5728b9501aa 0x1eec48f82a10eae) (w 0x150c3ca817f15ba 0x9e43cc84510802 0x5f43c8817b0f52 0x1efc3108bb882ff))) (q (q (w 0x5ec3d4898902fe 0x5ee0be87910ad6 0x1e540bd85cd0f49 0xd41a6417b8a86) (w 0x5fe2508a3882fb 0x9a6200844f0e15 0x4822a1c3bb17bd 0x189416241218802)) (q (w 0x1ace2008a5e858b 0x21fa3abc3ab17dd 0x3c5a647918ade 0x1e662eb8a808f2b) (w 0x160a3d2c62b0ba9 0x133c1e445838ade 0x1e6631087988793 0x27521e4c3e50791)))) (q (q (q (w 0x11e41c247a9815a 0x31454247ad88e6 0x16f45a947b182f6 0x12ac2fb85fb1566) (w 0x24f23ddc0dd059a 0xa3c21947bf8c46 0x21fe252875e851f 0x250e2ec849911d5)) (q (w 0x2e0a4e7c3b30bf5 0x223e1aa8109111e 0x10d24eac0f300d6 0x28ee1aa8a3981d2) (w 0x42252fc27d04d9 0x3a42194a6981e6 0x2a161aa84349503 0x9c2556c0df1611))) (q (q (w 0x7d40c84add81ea 0x131c26088388323 0x1e1425f878e9613 0x182c2e34b099612) (w 0x2d4e2d0861e969b 0x2e6607b84d10865 0x24f24d1c9a30a31 0x113c3754ba58c42)) (q (w 0x16dc0fc85829773 0x22f44d24bdd8b5e 0x12c027844a917b 0x3b426584328097) (w 0x132e2e08428809f 0x13fa5efc0ed0215 0x18d25f4c503073a 0x5ec31c463582f6))))) (q (q (q (q (w 0x190e0bd86428c73 0x190231dc17b0c75 0x5ec34a464182f6 0x1a5e0bd86968d2b) (w 0x18fa348c17b0d21 0x5ec472463f82f6 0x8ce0bd823291cb 0x2ac20eec17b03b9)) (q (w 0x5ec0024ab182f6 0x29e0bd80a6800b 0x2cda502c17b1409 0x5ec5b64b3782f6) (w 0x5ee0bd88d296db 0x2f1a469c0d50d85 0x19fc0d94bc785d2 0x1a3c3794bef8c82))) (q (q (w 0x1a52552caa51803 0x2b2439c4c038c82 0x2f1e1748bc71593 0xa3a602c3f10b6d) (w 0x30260648c0781e6 0x5c00680130df1 0x190c1c24c0b907e 0xc6c16d8232981b)) (q (w 0x1d141364233862a 0xbc60d7859d05e2 0x5460a181510289 0x17ca3a2c3b1139d) (w 0x31c3b249cf8b7e 0x512608c0cf181f 0x2722609c20b0412 0xdac22549c98306)))) (q (q (q (w 0x3b41474c15901a 0x77c0f482d0982f 0x6dc1b385549833 0x12f425b86d49837) (w 0x9bc46e8856983b 0xcf46064c1f85c6 0x308e4a487329843 0x157c0d48603038a)) (q (w 0x15e42fa4c258b22 0x5f42984c278ae6 0x154c02c855082fb 0x30ae2bb85751853) (w 0x13da616c5c91051 0xe4c4298afb05fe 0x17344144c2f872e 0x30ce0d4826c9863))) (q (q (w 0x422484c1a91211 0x26d40844c35819e 0x2ec42008132986f 0x30ee2bf88e49873) (w 0xbb41e384b907da 0x151430085b70b62 0x23f444e87231866 0x267c34189c510ea)) (q (w 0x15b411481a905e2 0x16443ea855f102e 0x151455e860085e3 0x21d447e889d04e2) (w 0x114c0d4899f0d06 0x9c22b6c5910abe 0x20d407981a917fe 0x8a4178883f0ada)))))) (q (q (q (q (q (w 0x127461842f18faa 0x15b62bc85730be6 0xbc44278323184d 0x186442942f18652) (w 0x15e419482f10647 0x1862178c31f0aea 0x6a40e443298c52 0x2af63168c26902f)) (q (w 0x7ac42782b3184d 0x74e0e985308567 0xbc42bb857303ae 0x2ffe1aa837685e3) (w 0x30c61788565108d 0x30c42a98c2b131d 0xbc442385770aea 0x30c6079894c85e3))) (q (q (w 0x14ba61ec5cd0fd5 0x79461fc531141e 0x10da620c5770ae6 0x1ad25d7c4bf175e) (w 0x10045dc4a9d953a 0x12742008b949773 0x311617088e49887 0x1e2c42984f30c3d)) (q (w 0x15e416c82e305ca 0x15e43bf4c478aea 0x15cc0e9477f8aea 0xa7c34b41d38aee) (w 0x1ac4584c49852e 0xa6c15388e49163 0x15dc2b985309897 0x7940e9824a989b)))) (q (q (q (w 0xff20e9c2f103d6 0x92a627c393071a 0x74c0f281eb03ae 0x1ac0e541d385e2) (w 0x43e02c810e85e3 0x1ffa12bc2570635 0xb6418e883f12f6 0x18642ea84b50a0e)) (q (w 0x309c14a8575174a 0x15e42b985f308e2 0x154c61581ba8a0f 0x310613c8c409857) (w 0x262c41a42b38566 0x20a43b780c9110e 0x25fc41f849d094a 0x1ae435e8a19119a))) (q (q (w 0x11c46138295062a 0xb942bc85730be6 0x141c42982b30ffe 0x15d461542b3909e) (w 0x3102283c57703d6 0x242c54d498b84ea 0xb6417283229217 0x1faa191c5750af2)) (q (w 0xacc13b8c2b8b96 0x31060d488f28567 0xacc3ea8507108e 0xace4c587ff0646) (w 0x15d42bc84e70c2d 0x12fc1f888bc8647 0xb9439e860698a3 0x211a629c4bf01e6))))) (q (q (q (q (w 0x15dc2ba8b5518a2 0x18ac41f862110a6 0x22f44294c558566 0x12d41f888470c42) (w 0x174462a88351872 0xacc315883f16aa 0x31561c985770aea 0x211c13b8c410fa9)) (q (w 0x15d4315883f16aa 0x188442982e50aee 0x30f44c587ff0566 0x2a12159cc551052) (w 0x14f44a04c3d90da 0xb9462984bf175e 0x12d45b5494181e6 0x1a0c30f883510da))) (q (q (w 0x23cc4cf82d9188e 0x9dc3ea823d0352 0x211c4c587ff0af2 0x30ac2bb8575167a) (w 0x3092479c2b3109e 0x1f541728847047a 0x262c3ff82770a0e 0x31340c488f310a6)) (q (w 0xace159884f1856 0x141e0d480f31489 0x2f9c39986e910b1 0x131c45e48f3897e) (w 0x29162b582b29317 0x2dae1f884bf09f9 0x2ebe18c8a1b17bd 0xc8a5f3cacd0635)))) (q (q (q (w 0x1cf446b43238c4e 0x2692612c2e501e6 0x28a498c3551262 0x24c0408c4f00e2) (w 0x24007812f0276 0x171c38f82531646 0x30bc42f88290802 0x7bc0f581e5107e)) (q (w 0x15dc1cb8393071a 0x2bec25a85d303a6 0x9d43f5832104f2 0x213c17f878b01d6) (w 0x214c30c831d157a 0x15d42bc82b30b9e 0x159443988468103 0x3ac040877f106a))) (q (q (w 0x9e417f87d50f16 0x214c30c8afb096a 0x15d42bc82b30b9e 0x8f41f888f48103) (w 0x2bec25a8a450faa 0x173c429861905b2 0x1ffc2ba85790566 0xc8c18240938102)) (q (w 0x7bc0f58093107e 0xacc2e788530c32 0x20604085750af2 0x25fa049c2e5162d) (w 0x74e063813b924e 0x17cc16384710ede 0x173c2b98579184e 0x1f5403582750fd6))))))) (q (q (q (q (q (q (w 0x30ca0f2c2b304f2 0x2d43ca41eb9746 0x1004616432384a6 0x23cc41a83230b8e) (w 0x7bc2bc81e5109e 0x164413a85d30aee 0xacc2b288470102 0xacc2e7856c83cb)) (q (w 0x230a0f7c2750fd6 0x30e4616432381e6 0x1e2c191883509c2 0x7bc42781eb05e6) (w 0x16440d481e5107e 0x9e43ea8565108e 0xacc2e9855b0726 0x1ac04941e58102))) (q (q (w 0x1f5411e8565108e 0x204159855b148a 0x267a040c1e50ffe 0xb940d488891846) (w 0x14c1b541e5847a 0x7ae0318a0480a7 0x41a0f7ca050d21 0x30460642b381ce)) (q (w 0x130c2cd86008647 0xe4e01280a6871b 0xe5e32186c50685 0x180a2b6c0c30211) (w 0x1ac1c0457385be 0x140c23a83e68aeb 0x3c4321457789fe 0x8e4189457981d2)))) (q (q (q (w 0xf9c281459b854e 0x16dc0fc85ae8d8b 0x1dfe44e89a48edf 0x1e2e079803f04e1) (w 0x19ea3eac47112fd 0xf1c1bb47eb8c7e 0x1fac0d943c38786 0xb9c16f8694878f)) (q (w 0x18bc2528bce8fd7 0x20a606d89588fff 0x235a41ac1a304e5 0x11fc1f7483f913a) (w 0x211e07c863a87df 0x212a427c62313ed 0x20ec3b5884917b2 0x1a3c379848890a7))) (q (q (w 0x1a3e1608a428913 0x1e1a379c047038d 0x722461c16502e6 0x30320c8c1c70322) (w 0x2f52479c34106a2 0x7450948f58bae 0x7401181ca9427 0x22160c588848047)) (q (w 0x290e11a822d0d21 0x23ca43fc87f0ff1 0x1bca479c33d06ae 0xf40e346f38082) (w 0xf63798435008a 0xf9c1c283a30b71 0x62c15582588747 0x1bce0d485448557))))) (q (q (q (q (w 0x9ba522c5a10f7d 0x161c0d04abd81ea 0x2c5e11e85b895f7 0x7c2431c08110c5) (w 0x20404141f18102 0xbde04082f68107 0x25724a7c081129d 0x20415c495d8102)) (q (w 0x251604089448573 0x1c9a15ac0810569 0x2044a347278102 0x296e0408a5a928f) (w 0x23b2006c0810019 0x2044fc48ed8102 0x4e040801293f3 0x1d1a00bc081002d))) (q (q (w 0x20458347478102 0x20604089c8960f 0x1a524e4c00d0e09 0x5c36d4b2385c2) (w 0x5c00986f497ab 0x59439d4bd9801a 0x1d5239dca6f02d2 0x29be461876902da)) (q (w 0x308e00b80131391 0x309e00680170d85 0x2352615c30303e1 0x159c5f04c2d8b0e) (w 0x340098bd497c3 0xa5c14f869497ab 0x311e154875a985f 0x10d2626c0cf0fc9)))) (q (q (q (w 0x2e1c0af4c4f86ae 0xc0c5de4b878c3a 0x2d4e1818b52977b 0x22da627c0f9189d) (w 0x65c5f04c5392ba 0x315e046809a98ab 0x7c2629c62318a5 0x4fc03d8c59822a)) (q (w 0x1df262dc95d028a 0x13da62ec16702e6 0x317e4fb8a0b07ba 0x62630c499150d) (w 0x318e00680170026 0x309a632c2030bf5 0x11f43b94c278026 0x16562ca85b698cf))) (q (q (w 0x2af4634c2130365 0xf041c24add95ba 0x140c5388be90af2 0x29c619884bf019a) (w 0x57a635c0ad0e09 0xd046104c6d85b2 0x30c06686428683 0x2e5e5cb85549843)) (q (w 0x27b42a94c6f8ad2 0x31ce064877298e3 0x10c263ac0c90ed1 0x2594466843314e2) (w 0x29c606487548863 0x2fea45bc621116d 0x118c3f34bfb8c56 0x23e263bc9a50c02)))))) (q (q (q (q (q (w 0x266c1494c79832a 0x21c45c1429383e2 0x3dc260890690e3 0xf241a88b7698f7) (w 0x2dde2c381f08793 0x2a1263ec3551421 0x168459e48c99192 0xecc2c64c7f8ad2)) (q (w 0x320635f87228767 0x320e301858f0aa5 0x25fa61bcc370ddd 0xcc3ba48c99192) (w 0x22223bac5330a62 0x6c44c84c858e6a 0xe43204c8786ba 0x1e2c0854c898df2))) (q (q (w 0x15f62be8c3a9917 0x200261dc5c91081 0x1346374c8d8b92 0x124c2518016991f) (w 0xd043558a6c9923 0x3cc5428c870dde 0x324e6408318990f 0x1dec64ac2ff16e5)) (q (w 0x32662e487ec992f 0x2da45ac858f1519 0x259439b8c769937 0x1d7416387da993b) (w 0x3cc1b887da993f 0xd445db83c29943 0x2c46588810a8787 0x221a5dbc0670482)))) (q (q (q (w 0x3cc13786a90cd2 0x4241b68b829947 0x329e1188318994b 0x187a654cbbb0865) (w 0xd5c4f94cab8b4a 0xd445e249f3989e 0x27ce4f98c21070a 0x251256acad50215)) (q (w 0x292c3d14bc5869a 0xb241bb85af069e 0x3cc13786a713ea 0xe941ce8a4b8ad6) (w 0x172422d83c30912 0x104413b80c90006 0x1cb45f2877a8787 0x1fbc35588db12ba))) (q (q (w 0xf0c21988a10dde 0x1f9407987971352 0x1f6c2e487ed08e2 0xf0e651827704f2) (w 0x1dec244c5d70585 0xb6417282e30fde 0x17243f6862b0786 0x9dc3f282790fb6)) (q (w 0xea40cc834c8787 0x17cc2dd852f0a62 0x27d41bf4cad8ad6 0x2e0c02f8a4c995f) (w 0x15ec52588f30682 0x59c28d83e1195a 0xc4d480c3094a 0x228c3bd84c9099e))))) (q (q (q (q (w 0x103c07988a1096a 0x1f942e487ed0c56 0x23ec37248a384ee 0xd3c5d548f38826) (w 0x73413789b10d52 0x321c3f385210a66 0x133c2b580030676 0x9dc07988a10992)) (q (w 0x133e1e188a311e6 0x68c1a789b10f45 0x1aac43682731706 0x1b8607986e50dc2) (w 0x3cc0b88bb70e81 0x16c04287408dcb 0x2f7c448814b0452 0x1ad433086750632))) (q (q (w 0x10cc569877b0dde 0x3cc25a84e70a16 0x12941118c52810b 0x17243f689f70f7e) (w 0x1e5c4d486e5010a 0x204c31382790fb6 0x3292042c56b0fde 0x9bc354866912ca)) (q (w 0x133c37080850826 0xf0c13b87e501e6 0xf0e2528bd6810b 0x189c16185d71931) (w 0xb9417187ef0ef6 0x1f6c3f2808505b2 0x3262042c27704f2 0x1fbc2b585d50c42)))) (q (q (q (w 0x13e422b80f306e2 0x103c13c87db010a 0x1982042c277085a 0x9340f842c3987a) (w 0x1b8622e84ae899f 0x1b9625a84c1192d 0xb64448cbbb1509 0x128461148a3918e)) (q (w 0x17c08448f38922 0x292e2e6808491f7 0x9c2526c40d1709 0x2d2437d4bab8346) (w 0x305e2608c169777 0x2da25adcb5b0b5d 0xc044df4adb95b6 0x19c1208be6937f))) (q (q (w 0x2f5e2738bd697cf 0x307261ec2e310f9 0xd6c6064c538cfa 0x90418c435b86ba) (w 0x325e16485b8990f 0xd760d8835d0c89 0x282a591c2db1645 0x2d3a64cc5a10606)) (q (w 0x27b45b44ca585d2 0x32c60768106995b 0x140a659c95d0bed 0x318265ac5af0e3a) (w 0x6344424c61895a 0x3e607c835c910b 0x2e321aec2c717f5 0x26ec2a94cb788ae)))))))) (q (q (q (q (q (q (q (w 0xd3c3224cb98b46 0x19162a985510346 0x168c1ee83df12c5 0x32ee162886292c7) (w 0xf744fb4cbd8c36 0x186a65fc5d70c32 0x7c422e845f131a 0x1e642fb8587150e)) (q (w 0x26362eb879b11aa 0x30125c0cb81161d 0x103c65b4cc18592 0x330e27c862d085a) (w 0x9d43f380f310e5 0x9d43e14873897e 0x330c2e68873198b 0x30dc21948739496))) (q (q (w 0x330e0d189b0986f 0x12446134cc7869e 0x3b42688c369993 0xd0619783409997) (w 0xcaa666c2750fc9 0x26ec2a9821b0446 0x1ffc2ed858703e2 0x26a41638bfb02e6)) (q (w 0x159429082750f2e 0x31b413949bb8c5a 0x2c3c0d1805500a2 0x21b421a834f1362) (w 0x12d4330816d10ea 0x332c61b81090ef6 0x3cc03585650a42 0x1f9a028c9bb04ea)))) (q (q (q (w 0x333402882750a0e 0x21cc2e68cc50b9a 0x9d43f748739496 0x26a2636c5d71377) (w 0x308a662c2c70582 0x26a44318499197e 0x161c13a87ef0f2e 0x18b42fb85f5076e)) (q (w 0x308a662ccc518da 0x218c4fb8cbf08ba 0x1e5c3cc88af058a 0x332e31682750fde) (w 0x1fbc63686e5180d 0x21cc6628ccb0582 0x12d460442c18b9a 0xd74431875d13ee))) (q (q (w 0x175c31687e50f2e 0x26ec16282751813 0xb062e682c110e6 0x2632439c9a50ff5) (w 0x2da42cf85a112ba 0x2b6a4ddc79b0a42 0x10c439b8873097e 0x2e0a218c2c1097e)) (q (w 0x68c1a781c70dce 0x1fec2d185530aa2 0x1614543806b0a0e 0x62410381f10a52) (w 0x2acc2fd85bb0bb6 0x1f143fc887f11c6 0x1a3c05e879b1496 0x1f6c064875f1286))))) (q (q (q (q (w 0x10c621882c10b9a 0x269430084630ff5 0x12fc21989650e6e 0xd3c5d589b08c03) (w 0x10d643a886d086a 0x42444786610ff6 0x292c3e2843100d6 0x2e92218c0f30582)) (q (w 0x1a9c25a870d1676 0x1fec13781a91952 0x318465f82d91376 0x1f1406489e90ebe) (w 0x10c440185d71496 0x251c4c646e78582 0x30b452d48738b3e 0x21fe4fb8303128e))) (q (q (w 0x1df443f84b5051d 0x1f6c3cd86e7182e 0xb0421888030b9a 0x1efc52288728dcf) (w 0x30dc3fd84b50a42 0x1d7c064806b111e 0x1f1437387f911c6 0x17343ed879b1496)) (q (w 0xb0421888030bae 0xb04300443181e6 0x178c21888b51152 0x9d43f442c181e6) (w 0xb0616087fd0b9a 0x18b427c842d142d 0x1802218c2c10ab6 0x27fa300c43101e6)))) (q (q (q (w 0x167c2d0898d128e 0x1b9e3cd852116d2 0x1f12439c27713fd 0x1b9c3fd88730abe) (w 0x10c430088b51006 0x1f9a218c2c10bc6 0x17343f287c300a2 0x146218827904ea)) (q (w 0x9d402885611365 0x3022028c2c104f2 0x9d42e687ef058a 0x1f12028c0510862) (w 0x144160856310e6 0xb062e687e680a3 0x14ca162c2030341 0x104a218c52f15f6))) (q (q (w 0x1542aa46018042 0x1c9c2d08a2e8dcf 0x16842a948739976 0x238e39c89a4911f) (w 0x22824c6cc710aa9 0x12fc60349b3897e 0x26ce07989b29377 0x9624f4cbf104e1)) (q (w 0x13945e549eb93d6 0x285e072816093ff 0x223e0f88081111d 0x682522c4990bed) (w 0x7f42984a4b800e 0xc0461541fd987e 0x2bee25288da95b7 0x92a59dc5a71415)))))) (q (q (q (q (q (w 0x2f2e052809d0432 0x2dda5f8c641185d 0x12b42f94b778bb6 0x1ac57f4c098b0a) (w 0x30ae0038b80982f 0x17ea616c2d91865 0x2dde4ae85f716ee 0xb4259dccbf1675)) (q (w 0xfc460b4c6d8506 0x32a61a6843098e3 0x319447c4cc5800e 0x32041894c658b0e) (w 0x332e19d84308627 0x32da666c231185d 0x2b4c3304cb7885a 0x8c4d6880e999f))) (q (q (w 0x12945bb4023803a 0x3346186827a935b 0x234418d4cd380a2 0x33561a6853491a3) (w 0x2e605c846b0819 0x30e2235c44f1885 0xae41494c3988a2 0x258e2cf89628527)) (q (w 0xd6a2bec56f0af9 0x3ac61e43318662 0x60008adc86b7 0xe8a1e4c3e50791) (w 0x9ba197ca67065e 0x19844fb887505b2 0x1ac53443a3896a 0x68c11e899e87cb)))) (q (q (q (w 0x299e5c1834f1362 0x1984333886d0d0e 0x3322534c05107ca 0x115c4a388db0f32) (w 0x2e3459e859f0b42 0x1e4c31085650a42 0x10b42078a690fb2 0x25343304a6999a6)) (q (w 0x1f6261ec10715bb 0x24424eac84b13aa 0x12d433089f710ea 0x24460798c07020e) (w 0x1de2603c87f0f71 0x27ba621c4b510fe 0x139c43f4cc986aa 0xf941d18c3699af))) (q (q (w 0x2754310806b01e6 0x275663d8c428747 0xe8c61bcc7d0fa1 0x164430443a394d2) (w 0x3cc43c83e48c13 0xd02534c05105ca 0x27144368abd007a 0xf639187170d56)) (q (w 0x21b455e8c4f0681 0xdcc0e5868310ea 0x15ec0c4803d162e 0x158c19d852f0a66) (w 0x26ec3e7403d847a 0xfe4613437394d2 0x17ec28d8585162f 0x310e16684a51286))))) (q (q (q (q (w 0x19844d888751069 0x1d6c5128887069e 0x12d439f816b1886 0xb9407988a1176e) (w 0x239c3bc83730c56 0x29a461b8a6900a2 0x279a1b9ccd30746 0x24444f343a38c42)) (q (w 0x14841a785550346 0xe8c1b985691422 0x244429d8084906b 0x17343f787e90fce) (w 0xdcc41a83a31422 0x14ee033810c8747 0x88c4b5850b02bd 0x26c42a9804d00ae))) (q (q (w 0x14840da808d18de 0x3cc448450b82d6 0x1aac2c78ae0906b 0x1f9c290826f0c8a) (w 0x3cc2e682e5106a 0xdcc1d180510ad6 0xe9a1b9c37304ee 0x2954369407380e6)) (q (w 0xe9e2f885308747 0x280a322c1a9123d 0x1bec36248358346 0x10cc483886d08e6) (w 0x30844da805c8d8b 0x3cc21986c50dde 0x24460328b108d8b 0x26d4208870712fd)))) (q (q (q (w 0x1ac1f8810b15aa 0x3cc1b887d90ac6 0x1cc4369491f80a2 0xf44f983eb0aea) (w 0x20ec2b28521007b 0x158c28383c90992 0x1ac17280f31142 0x247c41e87cf1086)) (q (w 0x141e1b980510006 0x16c2398c0c90eb1 0xb24139810b0386 0x1ae435d88751432) (w 0xb642c783190d6a 0x241c25a88c7127a 0x1440798621047a 0x15ec2eb88eb08e2))) (q (q (w 0x70e31082cd11aa 0x12d4260887f14e1 0x1b1243fc7310c42 0x70c43f80c90eda) (w 0x141c66983730006 0x1b163108c068387 0x23ac23889d5120d 0xdcc06480f30eb6)) (q (w 0x141c3108cd30bae 0x321a0e1c1c30f26 0x32aa0c7c3f7031e 0x2cf243fc4f50606) (w 0x23ae29085650b3e 0x1b140e2824d14e9 0x265435384b50d0e 0x20ec0d4855f04e6))))))) (q (q (q (q (q (q (w 0x302c65f82d911d6 0x3cc16689431812 0x1ebc2eb80bd18ea 0x14411e830d0c42) (w 0x70c3e7837319a6 0x3243ad41c38a0e 0x2a242d18216838b 0x168c41a85528a0f)) (q (w 0x5c5858b0e906b 0xb9403588350026 0x20d607980510a0e 0x247e0d4835510e1) (w 0x275642989958ac6 0x146a4f3cb2d04e5 0x1e2425a816b07f2 0x2edc47388a10e9e))) (q (q (w 0x158c4f381a917b2 0x20d44ea82e500d6 0x14427c85e301e6 0x16ec4a184a5024a) (w 0x20d631584690b7a 0x1de425a816b1885 0x2edc47388a10e7e 0x3cc41a87d905ca)) (q (w 0x67c2c28529135a 0x2acc2fd81810312 0x14431584a5059a 0x27560d48a3c906b) (w 0x22841e484c90079 0x1dac29085650ac6 0x3cc3b6806b13aa 0x14417280030192)))) (q (q (q (w 0x2f441a8c73038a 0xf666981c306e6 0x12442e380170819 0x7c446d8799049a) (w 0x2cf45f185a1128e 0x175c290856511d6 0x132406488528993 0x29c417180f713aa)) (q (w 0x10b439881c519ae 0x14427c840f0bc6 0x18ac2eb84690bfa 0x70c1b98cd3007a) (w 0x70e2cc88d8807b 0x1ad2234c4b51261 0x166618c84c995a6 0x1cc643a8a191915))) (q (q (w 0x32823b6c6b50d72 0x22fc06787ef019e 0x103c216856b08ae 0x3134028830d007a) (w 0x5c4e4483586e6 0x161427184d90e8e 0x1fbc4538be50f72 0x1d1e0f4862b0bc6)) (q (w 0x2e343bd850b0e81 0x15743f388e7176e 0x3cc4d6874705ca 0x1fa43cb80850ab6) (w 0xc3401e842d019e 0x20d4252862b00a2 0xf413b83731352 0x146064876a807b))))) (q (q (q (q (w 0xdce4a38a7703e1 0x1a523a3c5bb0bed 0xa5c14f87eb0386 0x15ec44d41c3999a) (w 0x1f2c5fe87ce8f73 0x214e1a78a08906b 0x228624a84a7184d 0x41a467c0d5119d)) (q (w 0x12ac5e748db90b6 0x272643988ae928f 0xd2c31b80310855 0xcac12288ec93ab) (w 0x249e035892693cf 0x1d8e2eb87631135 0x226e18a8ccd0631 0x36c0a249f38fd6))) (q (q (w 0x23c0af407780ee 0x284625a89769413 0x199a512cbb51429 0x15a45fe4a3d995e) (w 0x12542538c6294ab 0x1fae11c87ea94d3 0x29d629081990c6d 0x29de24e84a50ec9)) (q (w 0xa6614c82a50d29 0xa9618a87eb0635 0x27cc15281db185d 0xa9606a890c83b7) (w 0x2e2c3f5ca550fe9 0xf4443866110ea 0x3cc482490d81e6 0x2e2c5c487f8920b)))) (q (q (q (w 0x221c330887510da 0x1222486c0f3121a 0x295441687830c56 0x21d454d872d05b2) (w 0x3cc3f581070cc2 0x2df44634489807a 0xe841bc49f39086 0xfa40d9850506ae)) (q (w 0x12f434888e50cfa 0x7d418d4a55896e 0x10ca559c29f04b2 0x19f40d9878b14aa) (w 0x295607980030d22 0x29544288a11118d 0x3cc13885391566 0x2a6c17082db05b2))) (q (q (w 0x2a6c16c80f313e6 0x21b44fa86bd0e0e 0x19a44da88f710ea 0x221c33186610cce) (w 0x27ce48684890382 0x2a6c16c8a110c35 0x19844da88750e0e 0x1fe440185d7020e)) (q (w 0x243424489f3116a 0x2e0a244c0f30bc6 0x12fc4824047808e 0x89c62c815c920b) (w 0x12221e8c3d307a2 0xb8c485448984f2 0xb6450889f6921b 0x1c1c3f786211946)))))) (q (q (q (q (q (w 0x41c33089b5120a 0x1f842b48bfd0fca 0x122601e80f30912 0x159441a49f384f6) (w 0x20d627c803d07ca 0x1982508c4551719 0x122441a80f3086a 0x20d642d897e886b)) (q (w 0x2724238885b820e 0x1e4c3e789bb0fb2 0x1c66549bb81e6 0xf64514856306fa) (w 0x15944d88553069e 0x9c4570c1a30a42 0x1984333887513ea 0x10b44dd83e500d6))) (q (q (w 0x10d44f9848901e6 0x122650887e0886b 0x1a44320867d0001 0x27ce3158a109377) (w 0x320a588c4ab1965 0x31743af4b2d8b76 0x4c00b83329713 0x2ed61a583450732)) (q (w 0xd5e02f835710c9 0x100c4ef40f181e2 0x72a432c4ab0bb2 0x1a1c35e825784ae) (w 0x158c08586670cd2 0x267a4efc23d00d6 0x3222570c7cf15c2 0xa546178077054a)))) (q (q (q (w 0x83c4858163107a 0x2edc3a6816318b6 0xc06080cb017a 0x31c3b484ab0f5e) (w 0x1aa44b28b990f0e 0x9e43fc82e51716 0x27d45704bcf81e6 0x2e2c11e86a70d0e)) (q (w 0x219a570c7cf00d6 0x51460982f713ce 0xb1c3d7878714de 0x16f4214892f0ed2) (w 0x22ac16389470bee 0x178c2168ae10ff2 0x1da425580f3017a 0x27cc21a8bcf018e))) (q (q (w 0x12fc4828a2685ef 0x316a17bc2f7125f 0x5c45cc87830a16 0x2edc354874912ca) (w 0x1fac2ea82e51716 0x3cc216856904f2 0x142e01e862b0f4e 0x26b42c28cb9100d)) (q (w 0x5cc3a385d90aca 0x9ec163835d0ffe 0x208c3158a770a16 0x31c3b287a7017a) (w 0x142e17b803d086a 0x1fd431684f9196d 0xbdc079850b06e2 0x291440342f7807a))))) (q (q (q (q (w 0x1fae2b185748a17 0x1f844f9892f0fc9 0x2c4217bc2f7007a 0x2d5a3ffc5d71932) (w 0x2ac245ccb311172 0x140c5f480410782 0x21a4027811f0216 0x2074584878f01da)) (q (w 0x95a08fc42d10a2 0x140a12bc6bf138a 0x1b4c38389cd085e 0xfc411e89df04ae) (w 0xff2497c56300d6 0x242c03e82d907a2 0x25ac0da8c2f0136 0x2340ef820f0486))) (q (q (w 0x19043a9816318b6 0x1f0402d805f00ce 0x29524b5c81d10a2 0x9c416d82e11782) (w 0x27d435e87071536 0x19a44da887510da 0x25ac08586610cce 0x70407988510a72)) (q (w 0x27cc13c88031086 0x141c5bb496b8956 0x5142ec83bb0aca 0x5944a385f70e8e) (w 0x178c45a8803058e 0x25ac66884ab0f82 0x1dcc05e80c10196 0x141e17b8435018e)))) (q (q (q (w 0x19a44b288cd023d 0x290c2b185b8823f 0xd5c3ec857b0c76 0x200c13c894707e2) (w 0x2a6c39682eb116a 0x1e3c08f86a90e42 0x1dcc07985071612 0x10b44218851103a)) (q (w 0x32c06382f70bc6 0x47e21a89f30182 0xfc4283cafd0215 0x1d6c07684c100d6) (w 0x1ebc3ff45b98eaa 0x2fbc4a647478ed2 0xd5c28182e10df6 0x296c14a84b51216))) (q (q (w 0x3cc2eb87630bee 0x167c27a8ba486af 0x1d7c497835692d7 0x1d641f88a691392) (w 0x30406580c70a72 0x1e4a1abcc990006 0x61c3cd8c6f125e 0x2d9c3ff80110306)) (q (w 0x18843a3842d06ae 0xd5e4b580c713e6 0x140c3af85ad0e0d 0x13042dc83f104f2) (w 0x1fe22d6c7690eaa 0x31ba2dcc787121a 0x9ec58880810022 0x2d9c2908b690b42))))))))) (q (q (q (q (q (q (q (q (w 0x12ac2fb82bd0ec6 0xa542dc85d70c42 0x16b42558b670bee 0x47c2eb862106ae) (w 0x10d4063842d13e6 0x25743cc850a823f 0x175c3d38c9912d6 0x24343fa43578c42)) (q (w 0xf457d835d052a 0x12644e4435d8bae 0x1cb416c87f518be 0x1e0c3d3842d1536) (w 0xdbc281450b807a 0x2594466810b10d2 0x130428586a90cd2 0x1e0c076835d1046))) (q (q (w 0x20b43b2862106ae 0x31c17b803d023e 0x129c611411f886a 0xd762c28c2286af) (w 0x229c3b18a5b09da 0xdbe3f787970bc6 0xdbc1abc49506ad 0x1fbc310896b1932)) (q (w 0x1f6c14a885686df 0x175c3cb89c90bee 0x308a21ac6bf0c42 0x10d424a84a711d6) (w 0x1fbc1f885030e0e 0xbdc1b7877b0982 0xf43f089f30fca 0x58c62d42f7823e)))) (q (q (q (w 0x140c32f8aae86df 0x94011443597d2 0x8f446840238ac6 0x90439f450b87e2) (w 0x8fc3a645ad847a 0x1d1e3158b8c8b73 0x1d5624a84030845 0xa3a3acccbb197d)) (q (w 0x27023ffc0f3018e 0x21d439648d1936a 0x8fc2d989c08e5b 0x100c2e3496b87ee) (w 0x27260548ae8935b 0xc124efc2790f85 0x94a4f9c1df03c6 0x3842144a278602))) (q (q (w 0x5c0068013066e 0x290e2c28bb50732 0x171c21480b104a5 0x28f651e810c948b) (w 0x2f4a4f5c9eb0219 0x24a41bf4a558956 0x29a65d585549253 0x29be24a84a71815)) (q (w 0x156253bc1a910e1 0x2abe2d181b906ca 0x1baa570c0ad01c1 0x12741854ae98b7a) (w 0x29443aa430b88aa 0x149c57447558bb2 0x294624e8b790bee 0x2ed452189230dd5))))) (q (q (q (q (w 0xe6419b4923893a 0x20a42de8c090026 0x2ed449186eb119e 0x29445fe4829893a) (w 0x333c658492388aa 0x15743e84a4385c6 0xe1c1a64ae98ac6 0x88400385a90862)) (q (w 0x15944d88551161e 0xa641194b098a42 0xfa424085048467 0xb8411583189623) (w 0x1a3c64f422b8466 0x1a3e616861c8467 0x2c8a5ccc1a913d1 0x2eae18d83150472))) (q (q (w 0x7c25e0cc010915 0x15ec2c385af12e6 0xf9a4b9c5d716a6 0x2d4e28184ff08ee) (w 0xa645e7c2e1194d 0x211a5e9c6931756 0xfc31d40f581ea 0x2f9614c8baa908f)) (q (w 0xdfc1bb80210685 0x843568c1c8043 0x29a2010c3770742 0x2eaa1a1c34f085e) (w 0x2f4a1d0c693185e 0x3cc5cd442f9622 0x29a61f88a948d5b 0xe5a4ecc35513b1)))) (q (q (q (w 0x72c1f581ab004e 0x2782013cab7133e 0x12d43bf41ab8806 0x41c3d88be4872f) (w 0x18e43d88a2c87d7 0x221a31cc67b0cfe 0x28b4320467f817a 0x14b413347b18f62)) (q (w 0x27860798a968a5b 0x27ba516c21b03b1 0xb943ec4a95925e 0x2f962e5884c9737) (w 0x1112600c4531025 0x1542603c401089e 0x5cc5c94c2d8aca 0x310e5da8422986f))) (q (q (w 0x172c3eb4c4d8802 0x13945e48516989f 0xffc05782ae89cb 0x145c0ad815f084a) (w 0x13945da84db0806 0x3012057c34b068a 0x13c41b5415b8ac6 0x2eba157c4470892)) (q (w 0x1640dd44e585c6 0x2c725d7c5530aa2 0x4b408d4bc98c46 0x17dc0a680b3050e) (w 0x14642ec8a830796 0xe441ff412d8922 0x32042da4a838716 0x5ac541851498b3)))))) (q (q (q (q (q (w 0x2852541c4910a32 0x16442d787230d7e 0x254441888390aba 0xffc0ba8b8d0fee) (w 0x17dc2f982950af6 0xe2c1c8812d0f0a 0x14541f085190bb2 0xffe01e8a830922)) (q (w 0x1c2c23782871119 0xa1e24885d90806 0x1f2c416823d062d 0x2e342b58951104a) (w 0x14642ea83250fea 0x1e0c41085f7052a 0xe4409685f7050e 0x2a0c24885190bb2))) (q (q (w 0x88c183412d87fe 0x6140c385c6850f 0x200c42b878e860f 0x1f8401e87e2862f) (w 0x11be11f854c87ff 0x17da446c0670e91 0x3843854a83864a 0x316e200844f08d6)) (q (w 0x5cc3a289a30731 0x2ee462d849d058e 0x543d587a7089e 0xc942fd4c5b8c5e) (w 0x16145634c5d8b0a 0x2b1c01e880698bf 0xf3c009836a98eb 0x48e26e81229903)))) (q (q (q (w 0x17ca641c4d70259 0x17343824a6394c6 0x322600380fe990f 0x432562c06b1589) (w 0x1c1c4da80cd0c02 0x6aa300c6fd118a 0x15745ff41ab892e 0x42c00e810697ff)) (q (w 0x322e172846c803b 0x2864536801d0c85 0x326635a86b910ea 0xfc0a5867314b9) (w 0x42c57b80050076 0x198437d89c9003a 0x3cc260872d1486 0x42c04a85028077))) (q (q (w 0x3cc56986610df6 0x74423810a812b 0x1aac4da8a6d04e6 0x12f41c283ef0e0e) (w 0x8bc3488697012a 0xc5418c82a70536 0x25626480f316fe 0x762117c4df109d)) (q (w 0xfbe0cc85330056 0x108a339c5211859 0x211e5da872d8936 0x23a2427c4750709) (w 0xcdc22248e981ba 0x2aec00c4a5d866a 0x11c423d84830dae 0x2bde1508bc69577))))) (q (q (q (q (w 0x96a616c5650a65 0xb0c083425b86aa 0x41a64fc0c70587 0x61c2aa4ca181d6) (w 0x21dc3bd4ca38306 0x13bc2748c229957 0x32c62e587bc995f 0x79c0c18cad1361)) (q (w 0x14c445f83b2995b 0x61c0c081e10a66 0x32ce3108b3a8767 0xc1a65bc23d0d85) (w 0xfec5fb4cb98802 0x332e2e487a697ef 0x61c0c18011172d 0x32e62eb8cb8972f))) (q (q (w 0x145a3dfc4df0f7d 0x161429a4ccd87f6 0x33462038398999f 0xe6627484ef0731) (w 0x57c1ed83df127d 0x6c41ac8544927f 0x33662b5879299a7 0xdaa599c4b51665)) (q (w 0x17243de4cdb879e 0x332e66587bc99bb 0x131454582ff0eed 0x1bcc66c44c5896a) (w 0x6044cb4a8b8ab6 0x2bc43914997830e 0x2bc6035823d016e 0x163c2ad83f119b2)))) (q (q (q (w 0x164c4d38abe99b3 0x32161728c848b27 0x116c1d082770f2d 0x23344bf8503074a) (w 0x222439c87370d7e 0x1e8464282c90b5e 0x2bc43c982e50f6e 0xe862ae83f10b22)) (q (w 0xe8222dcc931809 0x164422d82310b26 0x16321d0c55d05ca 0x2e942c9c531132e) (w 0x61c0c081e10ad6 0x8f41d189cc990b 0x7ae0f5810c8747 0x15641b08cd11615))) (q (q (w 0x164425f87b30dbe 0x542c78ba50f82 0x61c0c180110016 0x32dc22d4b0b896a) (w 0x2e5c45186f49927 0x1f045d28cd901e6 0x2c00a842d097e 0x14ca451c4b50022)) (q (w 0xd340c3818119b2 0x2e9465c8b1d070e 0x1b7c25a87c10c42 0x4400580151146) (w 0x5400586f50742 0xe8c36143a18022 0x154c2ac8569069e 0x60c008800b002a))))))) (q (q (q (q (q (q (w 0x15a464943a3830e 0x4400580150ab6 0x22fc21d83069927 0x328c4f68cd18bae) (w 0xe841d1858f1926 0x2c00a88a30dbe 0x1f021d0c1e70022 0x181c5cb8ca319a2)) (q (w 0x228e1d1858f1926 0x16bc1c3857b19a9 0x61c0c0858f0b4e 0x5437a855d03ce) (w 0x1e62668c0110016 0x33445d28399156a 0x1f0442c86df1972 0xb2445186f5169e))) (q (q (w 0x1c0435f886d113a 0xe8428187070df6 0xfc4008800b002a 0x9dc65b83188733) (w 0x1e5c008800b002a 0x1ef438386bf0f3e 0x13243cf43a18732 0x2b92264c3990f7a)) (q (w 0x132436f81211442 0x11c43cf86b91432 0x1b5c1f88503096a 0x1ef41d0897f08f6) (w 0x4400a800b0732 0x1e7e48f86c28993 0x2c1457282770f56 0x11c42ae84c90f2e)))) (q (q (q (w 0x25fc23d86d70906 0x2c1cc87bd0742 0x27b2264c011002a 0x328c4c48401169a) (w 0xe8c2c78c93172e 0x11ec36b84c90f66 0xe643de83a112fe 0x440058185002a)) (q (w 0x26221ccc1e7030e 0x61c0c28b55169a 0x2d5465189ed0802 0x164a1d0c1e7030e) (w 0x1ddc27988c70aca 0x78417287c105c6 0x1ecc16c81870302 0x15945cb43a38732))) (q (q (w 0xe8e3d983a30993 0x2c00a82770f3d 0x15742e587970022 0x31443e08cb30f7a) (w 0xe8c29c839905b2 0x32143c9485983ce 0xd3c1ec892900d6 0xabc61c844501ca)) (q (w 0x1004171877709e6 0xfc42e486d708a2 0x1f0465987bd0aba 0x2c42c86df05ca) (w 0xe6416c8011002a 0xe660f383a30a72 0x32b44d888eb1451 0x1e4a1d1c1830022))))) (q (q (q (q (w 0xd5453b885984f2 0x541d186f50aba 0xe643cd80110016 0x7842c948a3885a) (w 0xe8a2c9c1870302 0x9d43cb43a3885a 0x2b92510c3990f36 0x78416b80e10bde)) (q (w 0x7860f6800b002a 0xc1c0f082c71961 0x542e686d70802 0x78612a80110016) (w 0x8fc19581690e29 0x267c31487770452 0x6a43e082d91582 0x1bd436189a51866))) (q (q (w 0x542c985650ad6 0x32ca0b4c0110016 0x1dfc61987c105b2 0x27341a789b10dea) (w 0x60c008800b002a 0x7840b4885903ce 0x1aac4e2889d126a 0x13f438386fb0dfe)) (q (w 0x1b7c1cc879b07e2 0x4400a800b1146 0x2dbc37a41e19442 0x17ec3e08cad0af6) (w 0x2c00a862d115e 0x22740b442d78022 0x1b4c36486ab138a 0x1ac211833b101e)))) (q (q (q (w 0x1b5c36184510802 0x1ef42c9847b0ad6 0xe643cd83f105ae 0x5400588a30dbe) (w 0x28820b4c4710022 0x2b9436b42d79962 0xb1c00c80e108fa 0x1e6c238816905ae)) (q (w 0x2c45186df0732 0x288412a8011002a 0xe841a6416983c2 0x15744cb85330f66) (w 0x61c0c0800b0ab6 0x228c36f816903c3 0x5a600880150016 0xb5e31682c70e89))) (q (q (w 0xe863cb8b0504cd 0x111407f8b4115ad 0x54314812108a2 0x1b7c2f7c4010022) (w 0x1e6c008800b002a 0x164c0b484b50732 0x15ac3cf86f48e2b 0x2c00a87150aca)) (q (w 0x1c562c9855b0022 0x30e418383910bc1 0x32b43bfc40103da 0x1c543e084bf0dbe) (w 0x12d4008800b002a 0x1b444e6471582d2 0x15ac1a786c31516 0x11443168989088a)))))) (q (q (q (q (q (w 0x100465686f50b22 0x543e084bf0dbe 0xe643cd80110016 0x265e38a8169096a) (w 0xe8c3bb82ff1965 0x79c65c87ab0982 0x288617686028747 0x1e6c38a83a3132d)) (q (w 0x2f721d1c1690732 0x1ac42c47158592 0x130c26287c090b3 0x1f043578776898b) (w 0x1e6a25dc4b90976 0x4223bbc39910b2 0xe041a08c2101ce 0x26d447e893519a6))) (q (q (w 0x16bc39187170e36 0x14d42bd85851616 0x1edc3d081870302 0x1ddc1d187a707e2) (w 0x1b7c26284bb03c2 0x4400a800b1146 0x21661cc879b02d2 0xb5c36589c70031)) (q (w 0x1e9c19d834d101e 0xe643cd87770746 0x2c45186df03c2 0xe0200cc011002a) (w 0x1c6c1c28935067a 0x1edc3d085af10b2 0x1ddc1d187a707e2 0x1b7c26284bb03c2)))) (q (q (q (w 0x15ec1cc879b1146 0x5a429a85851616 0x6429985650dea 0x2c00a81870302) (w 0xe8c3d38cdd0022 0x5a611e8ab88033 0xb641728cb30f81 0x137c49641e183ce)) (q (w 0x1dfc26b85e085af 0x7b6200830703da 0x18c44c484df0bdd 0x7b46418c5a860f) (w 0x247c36f8275060e 0x1bd42ae82790d86 0x18c42078455171a 0x4400580190f5e))) (q (q (w 0x2a0c28c41ed802a 0xe060b689fa860f 0x440058275190d 0x7b60f687a7002a) (w 0x26c42a9881313d9 0xeac28c43998aca 0x1d1409a851e8747 0x60c22983988977)) (q (w 0x643d781e7030e 0x17744a841838992 0xa8c15483a0830f 0x6040088185052a) (w 0x6a44a4896883cf 0x60c37a831b0d72 0x15ac361823d0ab6 0x1ef466581e70b26))))) (q (q (q (q (w 0x2c00a81ed0db2 0x98c49141e78022 0x14621d0c62b0616 0x4d43e087ab08d2) (w 0x15ac07083b31312 0x60c37a830b1246 0x18ac008800b002a 0x79c1d0849d08aa)) (q (w 0xe8413d80190f5e 0x643d781e703da 0xe8464387a68743 0xece00880150016) (w 0x22242bd8591057d 0x129457d85fb0f82 0x17542ad86f5059a 0x1b7c229862b03c2))) (q (q (w 0x60c1d087a7007a 0xecc13b86c3047a 0x1b6400c87af03ce 0x44005801503da) (w 0xa5446f83108033 0x8f400c80e304ce 0x9dc36181e10352 0x1bd40f383a10766)) (q (w 0x540f686d90306 0x604008800b030a 0x5624785188017 0x42200cc49f11d1) (w 0x114c22240e3807e 0x68c2ac86f48303 0x6162e486d68307 0x7865d582a71645)))) (q (q (q (w 0xcd40f3c4df0301 0x94a0f6c00b066e 0x163c30c828904ee 0x25fc38082c90b5e) (w 0x171c2bd85f708e2 0xcdc19c8aeb0c42 0x7b460583f10bae 0x2c1ca8389071e)) (q (w 0x8f43618315052a 0x18844c442bf8632 0x321a1d0c55b0623 0xafc1d086d704ee) (w 0xafe18c823d0d86 0x12d463f8b07118d 0x140c37a84710d86 0xfc42ae897f0ac6))) (q (q (w 0xe3c0f68c0b0672 0x175c00583950712 0x25cc07f43a18c42 0x12d44e7844d12a2) (w 0xfc44bf850308e2 0xe3c0f68c0b066a 0x1aec16483950712 0x2c19b85c70c42)) (q (w 0x23341d085d70672 0x3fa15fc2bf0d7a 0x1b0a1d0c44909e6 0xc6411e89450ad6) (w 0xce44bf87070d7e 0x2c1998abb0712 0xafc0f68c0b0db6 0x2c1c48395071e)))))))) (q (q (q (q (q (q (q (w 0x61622881848767 0x11ec5658bcd0dad 0x112425a80e509fe 0x1af44668185088a) (w 0xecc38282a3062a 0x302c19b83350666 0xe3c15f86db03da 0x7b60058389072a)) (q (w 0x2c279818514b9 0x6160f682e30f02 0x13cc0c288c70db5 0x7b416c82e30f02) (w 0x7b62e686d6830b 0x27c45a7858f0305 0x2c19a833911b2 0xb9418c86b5113a))) (q (q (w 0x11340728a968307 0x1ae450c8183096a 0xcdc19a823d0632 0x61436e82e50016) (w 0xafe352826e8307 0x1b5c43e82770e09 0x113452e80e508a2 0x2c19b8335096a)) (q (w 0x1b0c0c286dd05ca 0x15a42a843b38306 0x181c5a7858f0dea 0x11a600583350672) (w 0x302a262c0e5057d 0x1314224845312ee 0x11a43998737119a 0xb940c186c30766)))) (q (q (q (w 0xe241c78335072a 0x61436e800b066e 0x30c06686408307 0x154411085a8830b) (w 0x114421343b38aaa 0x13162b283b288d3 0x2c1c783350672 0x9d454344c98bfa)) (q (w 0xe541c4838f0306 0xe5c37a45598016 0x9e436143978992 0x113407282710352) (w 0xcdc19a8875072e 0x132437a8183150e 0x2c1c48395071e 0x60c13c8a86872f))) (q (q (w 0x2c1c48395071e 0x17be35588e28b27 0x394224845103d9 0x1ac61a41ed84e2) (w 0x39422886d70c0f 0xcdc19a844d14ba 0x1d1425a85ee8e8b 0x164c36181a903da)) (q (w 0xcdc19a83970cc2 0x156438284c90dea 0x1cf430241ed8016 0x131626286f4872f) (w 0x1122264cc550d85 0x169c07f8b0f0ba6 0xbe430d832909e6 0x9d413c825303d2))))) (q (q (q (q (w 0xcd419c85c70c52 0xe3c0c18a87066e 0x1b740058389072a 0xe8452e42f983da) (w 0xca619b833508a2 0x13cc3c080eb10bd 0x174c4a243a1896a 0x9d438283a1088a)) (q (w 0xcdc19a83330672 0x60c54383290dae 0x2c1c48395071e 0x1b7417c85d70db6) (w 0xcd40f38c0b03da 0xe241ca838f066e 0x7b60f686dd0016 0x1bd217cc565161d))) (q (q (w 0xccc2ae85630992 0x15ac4a243298016 0x1e7c17c86f48743 0x9dc19483350672) (w 0xe241c781ed158e 0x321c17cc00b072a 0xce42f183a08653 0xe8600583890666)) (q (w 0x32cc2eb81e91489 0x2e7c25582d90dba 0x327c3558c631536 0x1b645c180f30dde) (w 0xcdc199833904f2 0xbdc37a83550e0a 0xca436b83a10db6 0xe3c0f68ac705f2)))) (q (q (q (w 0xe8600583950712 0x115437585cb0db5 0x1c1400583370666 0xca619486d705f2) (w 0xce436e8c510989 0x302c0f68ac7066a 0xe541c4838f0652 0x247c37a44c58016)) (q (w 0xce42f189450aca 0x7b456385630666 0xe3c1c483a10d86 0x94a1c4c00b072a) (w 0x13dc5138cb303d2 0x10c42e3856512a2 0xe2436d85d70c42 0xbe41d08329098a))) (q (q (w 0x7b419b83330672 0x7b60058395071e 0x2b0a17cc4dd1585 0xe4c086432989ae) (w 0x17744d643378216 0x77c17e82d48673 0x26d41f542fd8506 0x188c09643898d7e)) (q (w 0x1ae450c8a968727 0xe8611e83958636 0x2992218c62717ad 0x2a22262c5e70e56) (w 0x2a02264c3f907f6 0x10ca27bc00118a6 0x156631d80f3183a 0x225a2c9c47b10a9)))))) (q (q (q (q (q (w 0x1fba2d3c42b102a 0x265441c4197832e 0x2bc2302c7d908a2 0xfc413a880308c6) (w 0x1f6422a88430ac6 0x72a302c6051096 0x1b6e07986d795da 0xfa4375c47f0a09)) (q (w 0x1bd613a880287d3 0x8aa283c06b0a0d 0x17400e80050c82 0x290c35a86611392) (w 0x207442884c115a6 0x2484319422b81d6 0x109c29585250baa 0xb8c11588390802))) (q (q (w 0x97427c87d9105a 0x1fbc13a880304ca 0x13c45d886dc8457 0x11840978bb50176) (w 0x14942ea85c71242 0x10040cf84270a56 0x149627c883915ca 0xb242c7823d02b5)) (q (w 0x42c425866716d2 0x3cc3ec806b132a 0x200c115878f0a4a 0x181413a825d04ca) (w 0x8ae0cb882d0fde 0x3cc11e806b0dad 0x62450e84011072 0x200c3ec82650ab6)))) (q (q (q (w 0x132428b452584ea 0x45c0ab820510ce 0x4fc0a2842b015e 0x1e3c3b98167093e) (w 0x299416c82e30552 0x72c34386bb0632 0x2ff442a823d0ac6 0x200c292806b04ca)) (q (w 0x1814115884304ea 0x1fbc0cb87d904c2 0x2be41681890f82 0x20e44ca85651095) (w 0x11544928a1d0802 0x2de42a741178fb2 0xc40d085290406 0x9543238925022e))) (q (q (w 0x4fe17b854e822f 0x65e4ca81579096 0x12ac3b980c70dc5 0x1ac23885cb10aa) (w 0x45c42187d907e2 0x5a448185d48457 0x2b9421180bd0a56 0x158c03581890802)) (q (w 0x13240cb88388993 0x65e3ec822b04aa 0x212a0b4c92f02d1 0x6841038b591992) (w 0x95405e80310842 0x114441c81171086 0x158c0b444218fb2 0x20e408b884300d6))))) (q (q (q (q (w 0x1f640c4880308a2 0x2941ea809a82d3 0x74e03581d28993 0x14962b285211289) (w 0x1494294c9951095 0x149622888390fb2 0xfcc076856315a9 0x5bc0b287530f1e)) (q (w 0x283c1018205028a 0x20e442185250676 0x8163ec806b08a2 0x1dc05282450569) (w 0x15ec3f9875302de 0x14bc48b8029005a 0x210c0c487c1087e 0x132c2e987d90ac6))) (q (q (w 0x8141c383450852 0xb624181d28053 0x215401680290ee5 0x45c42187d904aa) (w 0xa611581690842 0x20e401482f70a51 0x1f6412a819708a2 0xb627583ca8053)) (q (w 0x45e11e856308b5 0x20e20b4c4c104b5 0x65e0ea898918fa 0x15a44c4813f1071) (w 0x65e12a81971096 0x307435d8581192d 0xfc412d8bab0472 0x12f41f186f083a7)))) (q (q (q (w 0x6c456e810a840b 0xb844c841b180be 0x2c8a115c0f3035e 0x30bc485855d03a6) (w 0x6c4320863b0456 0x3cc40e885106aa 0x9e441c880302ae 0x15ac49289891086)) (q (w 0x9540cb80c10196 0x65e13c880282af 0x74e014890302ad 0x11a20abc65102ad) (w 0x3f436e42458802 0xc4234442181f6 0x16d201ac401006a 0x156429e83ed0b02))) (q (q (w 0x21b416482711706 0x8e435a86bb10ea 0x3e43208b231756 0x32c42a82f71096) (w 0x214412c85cb0182 0x3e64858255103a 0x3043c586411755 0x1adc083810b003a)) (q (w 0x1a7c47b88750cd2 0x20e407cc0f90d32 0x207442880e50842 0x11742788a8887db) (w 0x1004572812101b2 0x3cc07c443f88a2 0x1e5207cc81d10a2 0x12a41db80e116b2))))))) (q (q (q (w 0x13ac5448bb50846 0x1004090843f09e2 0xfb407c883908a2 0x74c0ab82550312) (w 0x20b405780290332 0x108c2788bb481f3 0x1004210812112aa 0x2fc20abc4ab08a2)) (q (w 0xb0c11580c10196 0x6c607983550362 0x55c41c82f71096 0xa8c15088550ee6) (w 0x21440e9819901f2 0x2bc0148255103a 0x5a442540f9905a 0x210c12a80ed05ee))) (q (q (w 0x202c1bb41578c56 0x1bfc4da8935020e 0x15741f885030e0e 0x108c19d8ae5017a) (w 0x212a0b4c4510802 0x43c25a8169164e 0xd446786dd1762 0x55c41c84510802)) (q (w 0x55e255862b1086 0x242a0b4c1d51311 0xbdc42582e30362 0x21440ab81691072) (w 0xa40cb8255103a 0x1578f1e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440071300743187),(1,67),(2,207993875794555023565875363844),(5,163),(6,119860593524869),(9,119860593524871),(10,77379554490088964776173728),(11,119860593524883),(12,1013428127954018461),(14,18790662149),(15,127006949040225),(16,446468079780826202062078250362378486595650),(17,436875554885640197),(19,3657725124163509827740766249787777183035572232),(20,9371905348535132864565),(22,986407080079646870),(26,118211795525765),(29,309514329482501465620753932316),(30,16979255381),(35,188022327140359),(37,999917878961578119),(38,1044962122310688903),(39,188022595969055),(40,1035913683047981077),(41,126457663250575),(46,18790817799),(52,1860113648220643390),(57,578524555094182224912445523076310490021892),(59,66498779238544706290983045),(64,1040433780048076967),(65,4422080338314117699579800034803847),(66,6235476935654773530676),(67,9961593105315117785094),(72,68009715161149554038136982),(73,38387232159438306852282376),(74,309517049934625056153391317009),(83,207993875794555024665588318212),(87,1144005023517802548),(91,13577299091389214629929),(92,117661972979867),(93,968373436358566035),(105,15975348776831556067336),(108,972894631594926228),(113,1261029337617039367),(120,6308945927),(122,1787976885251268612),(124,1144005025732739156),(130,170975534678024),(135,972895731106242695),(139,495449289687285801),(140,9445881521098123239623),(142,972895731106570390),(143,1139537711398051893),(144,122060220833942),(145,77379554463065167384281233),(150,9445872500154973249752),(151,623989487689483388551901184148),(153,69521425955105635693084806),(157,53332488126472),(159,9371986419922877734965),(163,1139534415078768788),(165,1288081174836797454),(168,67405731857672160349945996),(169,62870636590030026458628232),(171,628950012374119961154796109877),(173,1657385142521823273),(189,314468809833471633322033012780),(190,8707908162163501007045),(191,77380587521266241387331744),(192,1013431976379171014),(193,968354193227153473),(194,1824004582758588422),(195,9445881510103007060174),(199,436899745752399889),(200,732948758678933967724783665156),(208,810742502202318980),(213,1148538315798208669),(217,10847144907794660253702),(221,95668787273862),(222,126455112851590),(223,574473698510493251341944684678),(225,122106193731505510781788213),(226,756690505009790997),(237,14906410433264178700341),(238,307041168527758110209454997532),(240,14906410432164667072575),(242,69825901109289),(243,1148541614467727558),(245,1788082988123349012),(246,9798992004),(247,32038969451239472898433028),(248,102266259734690),(254,8707908162161353302184),(258,436896997912920086),(267,1071984270166999166),(270,1720444882482896927),(271,1441220604597764125),(279,1148557008301646014),(281,1139514613868953628),(283,1441187618913361937),(290,118211795779732),(297,102266662445202),(299,1072087508490764745174706987016),(301,463924094242054166),(308,1139534415213011092),(309,292768063861080086),(320,1878035133500973082),(323,1144045709878091962),(327,51682885156884),(328,1153061707239088283),(329,77075699505508196780597405),(332,14905446628856040898589),(338,66498779238544706425299091),(341,11363433064927097757716),(342,21542125576),(343,69521204589670399349014662),(345,18790645779),(346,869298643609600157),(348,851279847053607069),(351,28253339670),(352,126455917625429),(353,56630687481876),(354,851279296895164548),(356,3481969),(363,1148541614467752086),(366,1441220604597854239),(376,1333122667527872548),(379,139103724535895),(380,8302007728900404797575),(382,9408974489714014150812),(387,633901773896590794875142340801),(388,139650863194270),(389,1153060607929000084),(392,1148557008771408085),(393,1661864000788856880),(395,11807060227043185639484),(401,2150158270771006118239077111218180),(404,8302021240249378291847),(406,210015244632129),(407,1010270297069634516180458315824),(408,262474421489161483201370275844),(409,887298196832829572),(410,896305396087570564),(411,693271811987972809492684406790),(412,1148542164492001458),(416,32039855016569794759639046),(417,93700311349839727384256583),(422,116561924366468),(427,9335047913926496256052),(429,46733606690847),(430,9335119974269313253428),(431,812187197062890234389511913540),(436,34087410851848),(437,126457663250566),(439,626464157218677831915835392145),(440,572010484829003798),(441,77380587498728999716487330),(445,2695489),(448,77379554463065167451660447),(450,15053020595190753755202),(452,1072088112990622082731924963334),(454,1720444883556900943),(455,932334193106534532),(457,9408979012007554146520),(458,292766964349476886),(459,69825297104918),(460,8523413699279153643686),(464,35738154770454),(465,77379554490087315038904480),(467,9482765992150951501988),(473,9371990951566763475142),(478,292766964349321224),(481,77380587521269540660175005),(482,13209454081026391023695),(483,262474118076930293647676858374),(484,572014333119815688),(485,999919528296767638),(486,8265136760400524206236),(488,284510456374389121731173684360022534103182),(498,153937466695700),(499,15053020599039849799746),(500,193522435891277),(501,6491064351629503831381733204475910),(503,8560307160485383684229),(511,1139528367697461300),(517,176480139927614),(518,981902380739747986),(535,7140200494150643926110192521453597),(536,9408852908468805558429),(538,980554901272097694702830632989),(540,1720502059772158017),(557,4058752123908024418352),(561,15503056993),(562,138552693194805),(565,1139534415213011077),(566,35738289143830),(567,22542538670097),(580,9445773420960351420468),(605,42540427871886548373969314170944069781),(610,4612172457769041362985),(612,7637744768020833730696),(615,815249950523097250),(626,391848904930615304),(635,56830784629256405100430172050558353427),(640,1724931989905834064),(643,436900846270488598),(645,436900845264011305),(657,562985691710398486),(662,8744644003431160627348),(669,18790645777),(671,4685968444013859700798),(673,16913375373),(675,131407277514926),(676,571992889354346504),(678,26391030841364),(679,139654889193525),(694,1261054626384470024),(697,1720444884026400827),(698,1477237857751433257),(699,123323420671528301392281666),(700,1842020080779714564),(702,37782953658532082238308398),(705,37480722203628425615786028),(710,138554371571884),(713,9372080965826292457557),(714,13577272069241694453807),(716,47833118392368),(717,1441220604597878829),(723,9445872497405791477908),(724,139654017433774),(726,92368640942129),(729,10367565624764386639920),(732,1008885487811043369),(752,1144052860663316666),(759,170982581788766),(767,1010197459362789713817104908354),(768,194069977014277),(771,1261054628465025046),(772,4685941425714630213670),(774,1157563659545469103),(794,1751936540138848260),(795,1044959372659425413),(796,10884840047670129213446),(797,1787965337157812228),(798,999919528296767623),(799,1769972931565568044),(800,1823994134176776196),(801,1842008532686258180),(802,572013781887451177),(804,77682228675858689999601820),(805,154487894016080),(806,67707446749699107198189704),(807,1445714860993806384),(810,3318029),(812,3481873),(813,3514641),(814,3252501),(815,1585336894333083677),(818,13614165527149926465544),(820,3514649),(821,1337629569448730662),(823,3416349),(824,3547421),(825,15973802182),(826,3547423),(828,3252517),(830,3252519),(831,18791702615),(832,3350823),(834,292766964349321236),(835,3481897),(837,8523404687681584226503),(838,138551350526005),(839,93701196901648262092349481),(840,1783483730447679532),(841,14942340130748496445506),(842,1819512527466643500),(843,1842030525603495980),(845,2548009),(848,3547445),(849,116561117970485),(850,3449143),(853,3547447),(854,153937466794013),(855,1148557007630377119),(857,1148536116775346326),(863,3547457),(864,3318109),(865,756685010740740136),(866,77078356052838589796884642),(870,3023177),(871,11275468809),(872,2941257),(874,14610298737421724516418),(875,3837138962656104988680),(876,864771401797632064),(877,3837314606890198794248),(878,1143994578694602878),(879,963850593599782998),(880,8265145769249046364316),(882,631424985020523768239476105268),(883,8560329705973257265287),(884,3449175),(885,1585335794821365837),(886,138552692867125),(888,3579091736498750930966),(889,13208364209916567142441),(890,139650124464192),(892,1008886589873487968),(897,3579082725450198777904),(898,810728206269186100),(900,1896075923242672166),(901,9335065929974743187604),(902,3481959),(903,1148557009039925468),(905,572010485298987070),(906,8620331123931000072023342834090050),(910,3023201),(911,12081062043),(914,59378191638545),(915,1139516821281816738),(916,1134992872366907445),(918,8302007727800893153476),(919,1724939137671037008),(920,1896242498112765959),(925,725166955476254736),(926,25703202838),(931,139103724904664),(938,77380587557297238369304789),(939,9445872495206566863053),(940,9445881522746383933602),(945,1153061709319733421),(950,176477454909447),(951,1657385142991847469),(954,1044959372592316565),(965,170430140850183),(968,15053034108739421585474),(970,1035946675980648595),(972,140204712763580),(974,1148555909662572775),(977,1035926876180766772),(978,139103792013528),(980,972895730300788883),(982,123314344747336099095494722),(984,14943123743886230568966),(986,69825498636353),(988,1153061709319733357),(989,1153060607123431581),(991,1148557009174143191),(996,1035926878865449012),(1002,23624130657),(1007,810733703222796349),(1013,180325276221481),(1016,153937467056181),(1017,3984965147611575386129),(1023,51682885410845),(1027,981901280825409620),(1029,972895731105456151),(1030,69823657410009289765077124),(1031,1477237858892283912),(1033,140203303641304),(1035,10920940922625371480072),(1037,1657385142991724561),(1039,436895897662758920),(1044,633901772974222062693268439220),(1050,18858385500),(1055,227057674731585),(1059,68010121106633660036661453),(1063,1010196854899879905402200621122),(1065,1477290092405784584),(1067,175926223011871),(1069,53332488142868),(1070,154487894032476),(1072,210015244443679),(1073,1148524020670759074),(1074,9335052420825128099997),(1076,1540284404713701407),(1077,9408812373322977894598),(1078,3383639),(1079,139654017433777),(1080,468430991934406694),(1081,9408979015304142626978),(1082,3383607),(1083,69821538754568),(1084,18858098710),(1085,4160929812),(1087,1148555357825917087),(1088,3416445),(1089,170432825516073),(1090,51510160965148391581751650419803832326),(1091,18791194644),(1092,210015244574782),(1093,1153061708313116883),(1094,116557896908809),(1095,631419546256495266526410383522),(1096,56630687809558),(1097,423386198426435604),(1098,62870636653085369849487502),(1100,423386198426787871),(1101,14906410421716555120693),(1102,3383679),(1103,76775349875234927529214087),(1104,9335047913926496157736),(1106,140204713017564),(1107,8707854093673433104436),(1108,141304223498304),(1109,141295566454848),(1110,9297884160865784561694),(1111,1148557007965921468),(1112,3837215535395447840806),(1113,141304357945408),(1114,141295700901952),(1115,140204712886460),(1116,436896997979987999),(1117,572010485097603134),(1118,572013784035213392),(1119,140204712984792),(1120,534844504167757660019835174942),(1121,869283249305419806),(1122,3416405),(1123,140204712902846),(1124,463924094107836438),(1125,53332622893126),(1126,3514721),(1127,1139529467276009619),(1128,238047019057169),(1129,64381498707634834069553192),(1130,1153061709319864508),(1131,210015244501057),(1132,4685968442362645954608),(1133,23689609236),(1134,2629943),(1136,69823350833190),(1138,262470492037476332793191841836),(1139,8523538463),(1141,17114652879),(1142,77380587498732848208527522),(1143,175934678769712),(1144,9335025395928627650708),(1145,9335065932723052249140),(1146,1148557007965921437),(1147,3416373),(1148,1139538264241578148),(1149,153933104447495),(1150,3383655),(1151,9335052421375286984858),(1152,193529012559952),(1154,227057674756183),(1155,436900847076171798),(1156,1396172513494769695),(1157,47833118392380),(1158,47833118375967),(1159,69823350775846),(1160,2398355979150169391121),(1161,972894631594459269),(1162,139652204838965),(1163,1044959373397991630),(1164,990910679573217485),(1165,170432825663526),(1166,117661971955765),(1169,1153060607929000124),(1170,140753059455189),(1171,23689764884),(1172,468418346409443336),(1173,124258908332187),(1174,1013431976379195542),(1176,69825901346903),(1177,1441221704109391903),(1178,3449161),(1179,18790662161),(1180,468427693735067656),(1181,3837359668177857462280),(1182,1153061709319880926),(1183,631416523351564853400065794198),(1184,572013784035156033),(1185,1153060607526084765),(1186,1135034664614461636),(1187,9445872506201683009693),(1188,3449129),(1189,3837359667078345818120),(1190,27716272150),(1191,9298203972522273767557),(1192,9445881521098660233422),(1193,1535784652907249672),(1194,1139531116677685405),(1195,1139538264241840292),(1196,990910679572709509),(1197,9371909852130196578344),(1198,1139514621251829917),(1199,194072325898302),(1200,534855084482612858584291737662),(1201,72241841050086833722220694),(1202,3514711),(1203,2810167),(1204,1333122667527872550),(1205,33249445004549913879691281),(1206,1139534965237235890),(1207,9298023808193998979227),(1208,230901804417072),(1210,69825498234911),(1211,23623114846),(1212,194068164886588),(1213,3579091739246523301948),(1214,436900847076171846),(1215,23623114844),(1216,1139528917520195732),(1217,116560313163828),(1218,66497856833786476647055505),(1219,972895731307806868),(1220,140753059373269),(1221,572013784035098655),(1222,9371990951566763212966),(1223,11879637126),(1224,391851654649266198),(1225,1044959372122824868),(1226,6912925737),(1228,175930383802409),(1229,1148555905367113890),(1230,9371959420870940672028),(1231,162730942472230),(1232,180326886850577),(1233,9445746396616225054880),(1234,210015244574814),(1235,3137895),(1236,98966516178965),(1237,3514697),(1239,3578983638010448625672),(1240,15503769766),(1241,69825498636350),(1242,3547417),(1243,29058301960),(1244,8302007728900404797638),(1245,4516322870451773115206901572792506304826490884),(1246,436900847075622920),(1247,77077212197062438848536726),(1248,153934379532305),(1249,18791718932),(1250,3547433),(1253,1477234008789426184),(1254,180326417088553),(1256,968389374981496855),(1257,1013430327178879174),(1258,8560307184677793996933),(1259,1477237858892300356),(1260,12101532543345400250409),(1261,3984965147614998298672),(1262,1589827848435712068),(1263,106114952101928),(1264,18791194665),(1265,1044959372122628260),(1266,42540407589477549259031706479166587036),(1267,5192923322692747408753945948192913),(1268,495453140527923222),(1269,270245117116448776),(1270,139654017376430),(1271,53331011903508),(1273,105565935476894),(1274,3481929),(1275,1153061709319749822),(1276,869296994543485073),(1277,77379554463065167451390111),(1278,22078980104),(1279,633893310161393813069164175510),(1280,77379554476576516559077533),(1281,34087410778120),(1282,218257487486980),(1283,138550545711189),(1284,67103020796430335752716433),(1285,1153061709319880894),(1286,2433305),(1288,140752992346325),(1289,10920940888539839766533),(1290,1441221704109490207),(1291,8191210140077751648279),(1292,3449113),(1293,2629913),(1294,8597155632980245651604),(1295,1044962122310148135),(1296,210015244632123),(1297,170428664692767),(1298,572004985794428959),(1300,117661570228358),(1301,1035944471051493460),(1302,72241877799447149084442760),(1303,1148557009173881022),(1304,7010483411371250794591),(1305,18790916101),(1306,1153061708313157822),(1307,1477237856945709064),(1308,188022327394323),(1309,188023401275411),(1310,468418346409426952),(1311,572013783363747857),(1312,9408852906269715611798),(1315,1134986279256465449),(1316,954842291477291049),(1317,810742502202318983),(1318,75566387103578757971460242),(1319,864770297587703849),(1320,77380587557299986947023036),(1321,9298194926832661831741),(1322,9445872513898264404125),(1323,138004548583588),(1324,9445872506202152796324),(1325,77380661294708645384437919),(1326,67103352950414751847989380),(1327,170428396429350),(1328,1720444883154198590),(1329,633901773380059439514267467926),(1330,175926223011881),(1331,12618906138906466983977),(1332,202317321011297),(1333,3023129),(1334,20804255763),(1335,9335061429123894853728),(1336,711654508736004117),(1337,9445881522746920779935),(1338,1044962121438535813),(1340,1612345848116068393),(1341,1720444884026662943),(1342,140203236532440),(1343,8117540287063797440669),(1344,188022797295635),(1346,188023401275414),(1347,981897982156210240),(1350,1657454962383061072),(1351,911201249575474210252008521808),(1352,53199119357155448965939336),(1353,193520556802125),(1354,3579060201954503729193),(1355,18790817814),(1356,20804255775),(1357,20804460606),(1358,176480139853886),(1359,1585335794821406800),(1360,990910679573217301),(1361,5192925790412392166615818428465168),(1362,20605184100368234344513846969725632540),(1363,8228216236355917185054),(1364,153937332477957),(1365,9298163434072474353694),(1366,7859209291242790887558),(1367,1040455772629491847),(1368,20605184100368234123130393486312914948),(1369,11807303351597028188180),(1371,1477237857751449641),(1374,170430141284371),(1375,1720444883154100286),(1376,20804059167),(1377,999917878962176135),(1378,23689764886),(1379,981902380337037398),(1380,210560839303228),(1382,21542109192),(1383,27716468758),(1384,29058318344),(1385,27716673598),(1388,10920940922624901677064),(1389,1148522919883980959),(1391,119688342092277903713206338),(1392,810733704968315012),(1393,8228216247351033626654),(1394,120960709206164),(1395,35736678293512),(1396,15436415081),(1397,140204713017532),(1398,19931512840),(1399,3837138962656239206408),(1401,31435650401713007995723784),(1402,123159329734855),(1403,4685909879623765975069),(1404,1585335794821480477),(1406,154487894032464),(1407,436900846270316552),(1408,70126220933327874010955926),(1409,8523368657784918950023),(1411,77380587633858430155210914),(1412,76776124638478325071118504),(1414,227057674493974),(1415,8560329705973257404550),(1416,193520556679197),(1417,69823350833174),(1418,3800322047248028737558),(1419,68010121075103512023670824),(1420,227057674862654),(1421,131407076245695),(1422,9445881522747927675086),(1423,572013781887467568),(1424,1144052860663341242),(1425,1819512527936544812),(1426,66498484090639526938181777),(1427,127008022773895),(1428,53198639737299335484866695),(1429,117658348077079),(1430,115461677083684206663426110),(1431,139654017458350),(1432,20804280351),(1433,972895731105652807),(1434,170431215050799),(1435,6287809451552621418570427530362884),(1436,1148538315999994054),(1437,9445881522747927412910),(1438,1148548762434330850),(1439,131407076188294),(1440,131407277514886),(1441,193520556818524),(1442,1914090322020597840),(1443,77380661420841873899577478),(1444,227056064118871),(1445,69521204589670402033369222),(1446,9482775003198496850098),(1448,4058752123909836505136),(1449,123323420585954960468361245),(1450,1071984270166999137),(1451,1585320400987488287),(1452,15839584452),(1453,13577844030244272078917),(1454,15503507527),(1455,972895731307823254),(1456,7859128219301800099880),(1457,1724939137402593318),(1458,9408843898517549547550),(1459,1148557007496159389),(1460,15973802081),(1461,1585336894333091927),(1462,6936846556150277352341345514569732),(1463,4685959440663499751504),(1464,990910679573217349),(1465,1148555358832697534),(1466,227054990180374),(1467,9445872497402972487837),(1469,197370860912702),(1470,188031454339094),(1471,563003285842878486),(1472,72241878051680067519840390),(1473,22951944262),(1474,137454457340082),(1475,633902377621617310846252474518),(1476,8301899612812734611484),(1477,170432825663510),(1478,17181761752),(1479,8560329705975069728903),(1480,20804788255),(1481,8302034753247350628512),(1482,990910679573217413),(1483,127558852722851),(1484,495453140527947798),(1485,1144006668691431464),(1486,2751774742),(1487,170432825843777),(1488,237503035269182),(1489,170982581788734),(1490,140204713033950),(1491,175926222913567),(1492,8191327264457945768071),(1493,1819630178432196668),(1494,1531277205324726301),(1495,8781695141208057561256),(1496,122060220833927),(1497,1130525566757953671),(1498,119861063303365),(1499,35738288832529),(1500,1139534415213011140),(1501,194070715285591),(1502,77380661294709194334920854),(1503,1153060609606910045),(1504,2515281262251981731506388558430236),(1505,8744680027829260558468),(1506,9298203972522206658692),(1507,572010483352567839),(1508,9408979014756534567118),(1509,515041091128496350622567727240),(1511,21475369007),(1512,1612358492567167014),(1513,792313664997628419433094979613),(1514,1135026966690889852),(1516,1035947774888738918),(1517,990910679572709523),(1518,7464233776522854857858349510787138),(1519,153937466613768),(1520,127006747730084),(1521,1139538264241643693),(1522,16912310325),(1523,35738154598417),(1524,193520556818509),(1525,9408852908469007302810),(1526,163286000082982),(1527,252559716987521837668862312452),(1529,9335097460669155811461),(1530,572014334193418278),(1531,68010268680581848243609745),(1532,193520556744781),(1533,1139548159779242141),(1534,139103792013525),(1535,1477237308465479748),(1536,140203303641303),(1537,262463237744553761983627837444),(1538,1657385142991986736),(1539,1013431976379195590),(1540,1153060609606656157),(1541,1008926177124515936),(1542,262470492037476332790507159556),(1543,954848888547090453),(1544,116558701961237),(1545,8744747577974843482260),(1546,549710667369995814319500083332),(1547,436900846270488596),(1548,864795044384989340),(1549,8560329705974398263431),(1550,119687567288493311217205314),(1551,35738154688534),(1552,1842018981268070406),(1553,981897982156111924),(1554,69825297309761),(1555,981897982156013608),(1556,1071984270166999175),(1557,72241878051680067519840389),(1558,127008761217188),(1559,14905446628856040955950),(1560,27716673574),(1561,170431215026217),(1563,8302034753247350628509),(1564,1035949974516048078),(1565,138553498271829),(1566,2550317076),(1567,8707908162161353261224),(1568,56629211414569),(1569,8117549295912521187534),(1570,2150158270771006118245676999983148),(1571,6198808639032118452264),(1572,15089914069593136472110),(1573,2535563670948496279326200072478766),(1574,8117549295912655429838),(1575,138549739823144),(1576,69825901371479),(1578,127006747828393),(1579,53199193144132843315757192),(1580,1445715960773869616),(1582,9445872497405053116577),(1583,9335119974269850337366),(1584,9335047910077265846336),(1586,9445872504003532390573),(1587,9371648620262064889941),(1588,10847144917140509089798),(1589,6641507992001781465140),(1590,7084410015749225414812),(1591,8523413693228685508742),(1592,53332622516244),(1593,1144000075715485717),(1594,9335034403677772824780),(1595,14094123190072522817588),(1596,1139538264241578153),(1597,53332488675359),(1599,1148544913740521641),(1600,1035947775090065607),(1601,9445872500154771898583),(1604,86871553228933),(1605,69823350931478),(1606,138551350698048),(1607,70126220951341720818466953),(1608,1013431426018943123),(1610,1148555358832697503),(1612,15090882344062843797510),(1613,13577844077523272212560),(1614,12655277152323177791540),(1615,463918593931976726),(1616,18790735892),(1618,14093884486097931083807),(1619,175926223028271),(1620,626467785914823264191076696196),(1621,6641539505099041456136),(1623,9408843898519966613556),(1625,1148557008636985518),(1626,4058770142156972343376),(1629,1148557006153965730),(1630,77380661434362018630475938),(1631,1153061709319626942),(1632,1914090321752105008),(1633,15503769639),(1634,626467785914823264191076696199),(1635,15502729255),(1638,68010268698602297154076817),(1639,1139534964297597092),(1641,1612349146718330887),(1643,77380661434348271983411359),(1645,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7454082ef17dd 0x153a0b4cad31862 0x1adc18b415782ae 0x200c150825911ee) (w 0x1dcc063818904f2 0x2bc01480f902ae 0x126c6404029905a 0x2be28c851d091e)) (q (w 0x112422e83d71769 0x111207cc401101a 0x112a0abc55107ba 0x2b620cbc3d907ba) (w 0x11408541b180d6 0x1b9c587404580be 0x12a424b800c83a7 0x8ae1b089b883ab))) (q (q (w 0x4f609e896f0289 0x5cc64189a31051 0x11ac570849d0c5e 0xf2a18bc4010e16) (w 0x148461643d789ae 0x10862758bb487db 0x109221fc4970849 0x85a06bc40501ae)) (q (w 0xe4425842178a42 0x3ec3bd4469870e 0x14fc25a84c70242 0xc4438287ef05ca) (w 0x163c3ed87e31836 0x148453a827905ee 0x15743e187e716d2 0x12c62ad83f10ac6)))) (q (q (q (w 0x15743f385210c6d 0x308a265c0350ab6 0xedc32445258756 0x2d6406a850908ba) (w 0x114420082450846 0x2e142338bb48a13 0x100405680b1023a 0x110c0ab452988a2)) (q (w 0x109422e80f91846 0x1c1428483450a52 0x100422889891836 0x110e53a85210f2e) (w 0x1bec1a78cc31861 0x142607985030de2 0x21b46188a1f086d 0xfc4284452981e6))) (q (q (w 0xfec1fc8c228a13 0x61e1c881868a57 0x15660e481a90fcd 0x96a042c0850fc1) (w 0x1f941f8897f0042 0x1b2437d856b124a 0x15744ca8b750f86 0x103c3f487dd0f46)) (q (w 0x188417b80f30fce 0x129c21140218fda 0x32fc2748bb51846 0x11443f68621118e) (w 0x32ec13d45818802 0x26243cb856b0b02 0x1f8a2c0c7ed0c42 0x9ea010c5810042))))) (q (q (q (q (w 0x1c0df45818382 0xec440f834d00b6 0x31e429b85210676 0x7fc2c087c30ad6) (w 0x229c09287e118da 0x1fb40108aeb0bfa 0xec45ac8b3a837f 0x231c65f84e91846)) (q (w 0xffc3108c19037e 0x2bac2fe88a70042 0x21720dfc1250fda 0x1dec4638ca1096a) (w 0x6fc3578cbb1352 0x11c41ff87e10f2e 0x842fe88a7024a 0x16945d241bf8fda))) (q (q (w 0x257424c8c2309de 0x2bac0df875d1812 0x175c2fe8797114e 0x1fb401083ff0c42) (w 0x1c042ae8b44837f 0x308c47585050fce 0x1e5c5bb84710932 0x2c6a0ffc3f10c42)) (q (w 0x12bc1c8845f170a 0x7c414481ff160e 0x231c5d2858f0446 0x15ec2c28587195e) (w 0x13e431085d70f2e 0x7fe3f6802107fe 0x2e94141822303e1 0x31b459d4283918e)))) (q (q (q (w 0x2d6425686210e4e 0x80c1418caf0762 0xffc3cb8aeb037e 0x17f445387ed0042) (w 0x283454b445f83fe 0x1f0c57480eb0362 0x1f9c22f8c1904f2 0x1dec1d884ad16b2)) (q (w 0x80c14184f3195e 0x229c57581bf0312 0xffc2fe879703fe 0x9ea0dfc7ed0042) (w 0x300465d81ff8ad6 0x1e5c0df87e5045e 0x863f6802107fe 0x14720dfc1550a39))) (q (q (w 0x2222101c32107a6 0xb945bd422f913a 0x6a42f782708507 0x8462887ee88bf) (w 0x14dc17b87e68a6f 0xe2438345378fda 0x25fc3ae823100be 0x11c42558b131252)) (q (w 0x3ec1a78335172a 0x484222877b01ca 0x14fc25a84c71586 0x1fb43f487dd0f2e) (w 0x100422880210fde 0x16961f885370fc6 0x14e401087ef0f92 0xb9413c87db0aba)))))) (q (q (q (q (q (w 0x843f782790fb6 0x181617287ee8bdf 0x7ac15f46478042 0x180c39c8733136a) (w 0x15741418cd31842 0x11e456f84c30f5a 0x1f741f885910a7e 0x843f786470fd2)) (q (w 0x1bea0f5c5ef0fc2 0xa0e1f88505045e 0x191c01087ef03d6 0x41c02f8ab083d7) (w 0x19841f1801d0216 0x2c3428184ff17d2 0x17be26380eb12be 0x14ee1f9864b0a75))) (q (q (w 0x7ae0f582790fb5 0x2d5437d858f1631 0x17d423885bb12fe 0x2efc28246478bf6) (w 0x1af444e88cd165a 0xaf418a80810d6a 0xfc43238295059e 0x1a435a42bd8ad2)) (q (w 0x1f6c1728295062a 0x1fbc0f587e704f2 0x168c1ae40698042 0xd744f689b086bb) (w 0x1d021aec0210fda 0x63c1a6802f013e 0xf7c2fb847117c2 0xecc59785db070e)))) (q (q (q (w 0x7440e781cd0102 0xd742a5801f036a 0x17bc3bd895516d2 0x1f743f487e11176) (w 0x15a44c482e5057a 0x9e43ed85370fc6 0x843f781eb0fce 0xaf42c380690fda)) (q (w 0x1fb413c87db05ca 0x843f781eb0fce 0x2afc077834080d3 0x22745368107175a) (w 0x1bec35589b5118a 0x11f44bf87070dfa 0x22ec034875d1352 0x1fa44c487e105ca))) (q (q (w 0x1f6c01087ef0ad2 0x1f8c0f587e704f2 0xdd464d40698a6e 0x4345d6818f8676) (w 0x1c044da88c50592 0x11f44bf87070dfa 0xfc40f587e71352 0x13c407f41b58eba)) (q (w 0x11142ab87a900aa 0x108c1ab8361023a 0x100422887ed048a 0x1c04530842e857b) (w 0x1b244fa86bf113a 0x25841a783770da6 0x163c2cb82bd0676 0x100425882e50b4a))))) (q (q (q (q (w 0x1f740da87e108a2 0x843f785690fd2 0x7ac3f382790fb6 0xfc429b87e30fda) (w 0x8c40ee41b58eba 0xc6418a8a5f0472 0x1a215ec6bf0d56 0x110c3f040698ba2)) (q (w 0x43407280cd101a 0x2fbc00d8063003a 0xc6453680450462 0x1afc35589b5057a) (w 0x7043f487dd0f2e 0x14dc3f181b5024a 0x1f6c03482e50ad2 0x1fbc0f587e704f2))) (q (q (w 0x3ec52e401b8042 0x10e2034c80d01fa 0x843f7801b0e72 0x7ac3f382790fb6) (w 0x26a423e813a8037 0x1d7400d87c300d6 0x3941a789288277 0x10042288121088a)) (q (w 0x141c405893a836b 0x158c1f881b5096a 0x11440f5c40100d6 0x1f8c00d87c3057b) (w 0x1c07043578a6e 0x4ec1ab87e081c3 0xd5e1f880b68277 0xd763f385610f92)))) (q (q (q (w 0x1f0c2b1846316a1 0x1f0c11e83f10036 0x11419b44398036 0x15d408689690822) (w 0xfc42b187dd00d6 0x27144da87c3047a 0xcde38d89350e46 0x158c09d8125016e)) (q (w 0x118c00d87c307e2 0x1c8454644398872 0x272c0ef89ab187e 0x2624584834f13da) (w 0x2da42c785210aca 0x18b4035856307e2 0x1f0c01084390fb6 0x1fb429b87e30036))) (q (q (w 0xcac11488168873 0x1ccc0d487088887 0x12c616c84638c06 0x8a44e2872302b5) (w 0x594258832b0886 0x1f241f8898b0ef6 0x1f9c2b080210fde 0x1ac09d82c70872)) (q (w 0x6c3e187ed0c5a 0x262429389468887 0x233419b897e8963 0x843f7835d0e42) (w 0x4ec092801b0f86 0x6e22187db0872 0x4ee13d816d1955 0x1d043ed8241147d))))))) (q (q (q (q (q (q (w 0x145428c852b064a 0x248c49884b5025a 0x1f8c1ff8455093a 0x1fb431580210fde) (w 0x9ea19bc01b0fca 0x1004414811d062e 0x138465543179906 0x6a409d88f31726)) (q (w 0x17542b587c300d6 0xcdc22987ed0c56 0x843f7801b0fca 0x1d044d4846e86bb) (w 0xd744d18123094a 0x1ac3f781a90276 0x15ac18b87e10f86 0x18ac19b84530baa))) (q (q (w 0x1fb4010801b0fca 0x114c2ea856b04f6 0x6c3f2862b066e 0x114c5c640218fda) (w 0x843f382f70fc6 0x1fb400d87e50c56 0x860ff85d48037 0x156209dcb8d0f91)) (q (w 0x16dc39189c5171a 0x6045c6836a862f 0x147429584070652 0x8fc3a081750246) (w 0x158c0358631062e 0x14740ba8740862f 0xc5a19bc3e107ea 0xcdc13c87c30276)))) (q (q (q (w 0xf3c292413b8c62 0x604190851d1726 0x187430b888b0bba 0x1f9a18bc63109be) (w 0x1dea19bc99514fa 0x12d4270860905e6 0x157c22981a90276 0x79a09dc7c30fce)) (q (w 0xd762de8bb31682 0x14721ffc4df08a6 0x80c30d44398642 0x18c440983ff12a2) (w 0xc5c5c684df08a6 0x4ea101c4530c62 0x26543e1413b84f2 0x9e409d87e30fce))) (q (q (w 0x115404287e28277 0x31da042c7e908a6 0x2dac18bc6fb113a 0x2734368854487ff) (w 0xfdc57e44438ac2 0x14243f345259382 0x142613c87c3132a 0x30143a088d10e45)) (q (w 0x296c19582290492 0x26543f385a1056a 0x59430e858f0ac6 0x12d4260877b05fe) (w 0x1f0c31487970a12 0x9263f180f304f2 0x6a293ca3516a9 0x124c0a245378b92))))) (q (q (q (q (w 0x16241038c230eea 0xea428d45458a86 0x2d640ce834d0946 0x218c30a85450a62) (w 0x23ac0b9801b0bc6 0x2e3422a85210aca 0x1e5c2d082b50c52 0x50405c892a8a37)) (q (w 0x8040f8858d0946 0x146c19581fd0a86 0x115410b85a1056a 0x1f9c5c685650a42) (w 0x6c2f18797132a 0x1f0c3f186290bfa 0x9243f2817304f2 0x3ac0d48b9c8173))) (q (q (w 0x926075852483fb 0x13cc4fc877b0e82 0x186430e85df096a 0x80c3f286290f2e) (w 0x146e13c87c30172 0x1f842b1847b16a1 0x11122a2c01b08a2 0x186c2de85d50a8e)) (q (w 0x13cc124877a8a8f 0xfdc2a28547096a 0x26d454b42498b1e 0x1dec075815b0e46) (w 0x27e42ef861b09e6 0x163c10d82490e82 0x1e5c13c87c30a36 0x2e410187e50c52)))) (q (q (q (w 0x1f8210dc31f0452 0x12d438381b5153e 0x1ac54b8507136a 0x1f94075801b0ac6) (w 0x1f941f880b90406 0x2e620dac0b90406 0x168407287e70abe 0xcac2c782b5177a)) (q (w 0xbfc27981650c3a 0x18a43cb81b50ef6 0x2e64ef821b0172 0x23020dac92712fd) (w 0x2d1a10dc0e501d6 0x32bc59c85dd0c7a 0x6c2f180d9025e 0x9264c4840108a2))) (q (q (w 0x86c12480bd10b5 0x17f429b87e108a2 0x6c241842d0c52 0x80c3f280b90eba) (w 0x86e22889828407 0x1f0a124c9830035 0x1c1c4da827913c2 0x120c10187e312fe)) (q (w 0x1d7422a87e50036 0x1f8a15ac2490172 0x1f0c15a8203066e 0x221a19bc7e504f2) (w 0x177409780bd106a 0x260c28486e50b7a 0xad419b84f90906 0x2e43ae82030fc6)))))) (q (q (q (q (q (w 0x327205cc01b0bc6 0x945b64203897e 0x11d42ba83e50406 0xf2433086c908fe) (w 0x24141ff83f10ac6 0x12fc00d87e90fba 0x1f0c03580b90fde 0x157c2a0402584f2)) (q (w 0x1fbc18b8b428407 0x13c421042b58172 0x6a44ba877b062f 0xcdc59387e6866f) (w 0x354382810f1762 0x10045728423172a 0x11ec24187e10eba 0xfb2087c01b08e2))) (q (q (w 0x1a44c180350696 0x1e5c263877b096a 0x943f1810f056a 0x2e43f782790f86) (w 0x2d8c30140358036 0x39409087e0866f 0x157c00d89e90b92 0xd43f381a90f92)) (q (w 0x1f8c08782b5096a 0x1fbc13c87c3004a 0x198454b40258172 0x1f8c01ac0f3120a) (w 0x9405c87ef08a2 0x6c4c182790f86 0x18c429b8488804b 0x1fbc01287e50276)))) (q (q (q (w 0x211c61140258172 0x111c23385c68173 0x171a058c0ad0162 0x109c23080f9016a) (w 0x148420080b1084a 0x3e646d85048163 0x31aa087c4d70171 0xf5c1948425172a)) (q (w 0x100411580b9091e 0x18f41b540b9889e 0x3204225413b9672 0x18c02f863a856b) (w 0xfde445886a8793 0xfda1ffc0250041 0x25421e7c3d3079e 0x100422243f7971a))) (q (q (w 0x135c61c442188a2 0x189465e44618722 0x1226312875888cf 0x13f2284c4df1791) (w 0x306a28dc4c307c6 0x14fa29bc5210ace 0x1374087454585e6 0xd3c25a893a821f)) (q (w 0x152e22484470a8f 0x18ca2abc4011225 0x178c1ff80250172 0xcb205cc5fd0036) (w 0x48407282e50e7a 0x2e43e480250fb6 0x17f42008633021e 0xffc00d85e3004a))))) (q (q (q (q (w 0x48405683348173 0x1c4a056c4211762 0x3c070410f898e 0xcd656f843481c3) (w 0x246205cc4510171 0x10042388caf08a2 0x24f221ac0b90fde 0x175c30d8b070446)) (q (w 0x2e540568ae48ab3 0x10d42cbc40108a2 0x145a21ac79708e2 0xf2436a45a582e2) (w 0x8631380208bdf 0x2da429080b51699 0x157426587e70e0a 0x2f4122833b06ee))) (q (q (w 0x1bfc4da8935020e 0x17544bf83f10e0e 0x10d405c87ef0802 0x1f940ff80e508a2) (w 0x2ec4090834f0042 0x1fbc01284510842 0x88c2d440218172 0x132e172831886ef)) (q (w 0x18f6290856718f1 0x191e01783b50699 0x1d9a324c6cf0211 0xe0c243464b818e) (w 0x8241334383891a 0xcca104c19b0a62 0x7b2243c5330c6e 0x25b2243c487033e)))) (q (q (q (w 0xd24667448d880e 0x2992299c19f001a 0x134446c4651855a 0xce400944d185d2) (w 0xab449943398b3e 0x1f2c01e87cc855b 0x1a7e11e8a4e8d33 0xd5e3eb83571081)) (q (w 0x1624297cbb50a5d 0x1b462e588368d6f 0x2ed42978bc307d9 0x2d62371c5650a42) (w 0x17821dac3bb076a 0x309a1ddc9ed03d2 0x48a372c48f0936 0x159410b417582ea))) (q (q (w 0x3440718272842f 0x34632e8a050c76 0x38e1378c6904e1 0x264232ec6230ab1) (w 0x4540ae46e781e6 0x1c1624e8a6e8de3 0xe4a384c56714e9 0x18ac185439389b2)) (q (w 0x1c4e31589228617 0xf3a194c4070651 0x12543aa43cf89de 0x1c9e27a893e8e43) (w 0x27620abc36102ad 0x14841cc472b8ac2 0x8161a882048733 0x24420d8c5610361)))))))) (q (q (q (q (q (q (q (w 0xe7455243518476 0xc1e3178306873b 0x4f21e8c3d507a1 0x8da1eac5431826) (w 0x340f64237854e 0x151626385448e7b 0x308232ec4df0cb9 0x1d16086810b01de)) (q (w 0x17c5028ab1020d 0x1b541c2874500c6 0x1d5623c847308f6 0x17c3218c210565) (w 0x2122159c74500c6 0x9f413747458b96 0x1d764ca883a84fb 0x37c12283ed105e))) (q (q (w 0x10c23bac19f0696 0x2b0a218c49f08aa 0x2b24196477789be 0x3545ed477f85ca) (w 0x13841d189fa8f03 0x1e6e1e486908747 0x1e7e1fc84dd0a2d 0x1e243fd82951449)) (q (w 0x136c52a85f71096 0x14645ec85d90726 0x18ac22a84a51346 0xe4e418803d104a) (w 0xc2c3d0c1350e25 0x115431587570726 0xe4e418803d104a 0x18ac1c987a10a3d)))) (q (q (q (w 0xf44128455094a 0xf4412830b1062 0x1d5c25d43939062 0x165c57284dd17b2) (w 0x320c25287b31772 0x12ee1c984530c56 0x137428a8c810301 0xb3416047a197b2)) (q (w 0x2ecc1b581808583 0x12ec16088248303 0x161422987a08583 0xb045fd85fb0b7a) (w 0x129431584531906 0x2ecc09942c18726 0x28521c9c5bd070e 0x25fa25dc2e9153a))) (q (q (w 0x7a412547a1958a 0x136c00a47a783c6 0x20dc270878c802b 0x2df226dcb9f1722) (w 0x136c07986a912ca 0x100424d891889b7 0xd6c41547a988a6 0x13743c68bd50f52)) (q (w 0x30023d4c4e109ae 0x7fe186825503fe 0x291c42481a9133d 0x14723d9c453171a) (w 0x5cc5ea87b7879e 0x114c61b84930946 0x10e23e4c4df0c4e 0x2f5430e8439879e))))) (q (q (q (q (w 0x249424d848f1682 0x20ac2cb84211762 0x1ef40ff88010b9a 0x202e26f862708a6) (w 0x99c0aa89f305a9 0xf3c2df85df0a3a 0x2f5430b861d143a 0x126c2478b41155a)) (q (w 0x10840908bb10032 0x114c3de84010b2e 0x6c13a84df0c4e 0x16f40c048159802) (w 0x189c2298b8d07ee 0x30dc4f9418189be 0x2cc111811b03e2 0x185c30d814d0522))) (q (q (w 0xf2c20385dd17d6 0x14541e787bd17aa 0x2ce313845309be 0x8aa08dc3870301) (w 0x6a413388490b8a 0x8ec36b8a030312 0x156c13b87d700ca 0x7fc171801b1802)) (q (w 0x1e342298bd501d6 0x59c09b81390ea2 0x20041e7851d02e2 0x114c24987c917aa) (w 0x205209bc4df0c4e 0x4de09b84b31016 0x4de09b83910301 0x114c09b80b30a31)))) (q (q (q (w 0x1472059c4df0c4e 0x2ca09bc5190756 0xb9444840b38236 0x127c394846c8237) (w 0x1ef4090859701ca 0xb9413b87ed0f52 0x9e440080b310aa 0x9dc3f684650fae)) (q (w 0x90426541398fae 0x100c5508106829b 0x145c1fd83f917aa 0x20ac24f817108aa) (w 0x200423687f10e52 0x3cc13b87ed04f2 0x1d443eb8139106e 0x19a443a86b5029a))) (q (q (w 0x20dc26d8b9f0d52 0x9e440082e50272 0x9dc50341818fae 0x19c3a841ff8fae) (w 0x19a428c8bdf02e2 0x2a6444c86a9096a 0x10c424f878d05c6 0x21241aa8c9f0ee2)) (q (w 0x20ac22a89250ad2 0x60442a862703fe 0x9dc3f682791002 0x1f5c09c883701e6) (w 0x6061db8b588273 0x21b44ca8a671091 0x42c33386870cc2 0x7fe09c80f300d6)))))) (q (q (q (q (q (w 0x11b211dc5a11335 0x74c4b14291852a 0xfb40cf827a87ef 0x6a45fa44db80d2) (w 0xdf419d84db1092 0x1e34270844b069e 0x7043de80e501d6 0xb94229806b061a)) (q (w 0x21544d581390ac6 0x1ca60ff88370166 0x1a6e4cf869b04e5 0x212426d88531361) (w 0x138434d81a30352 0x158c39482ad0f1a 0x7043de89ab047a 0xb94229806b061a))) (q (q (w 0x7fc41b80b310aa 0x1af44cc42ad8272 0x20dc0598855055a 0xad2059c13903fe) (w 0x22b427083810746 0x39407583d70f1a 0x2f520ffc80109f2 0x11842008bb50e5a)) (q (w 0x181c3d9882b02ea 0x1a9c35486870cd2 0x9d43f681ff04e2 0x20044ca883708a6) (w 0x14e427c80b31156 0x2e3209cc1390352 0x212427c80b31156 0x9d400d41398272)))) (q (q (q (w 0x4e422a882b0b9a 0xd0a059c0b31002 0x1f5a09cc5670a42 0x1c5e241ff8ac6) (w 0x14841d98b0f070e 0xad65148b0e855b 0x20041ab8ad10e45 0x163c079806b04ea)) (q (w 0x2cc420884916d2 0x7fe50381ff0fae 0xd0e07984bf08bd 0xd5e0ff89950fad) (w 0xe062ee84ed0c35 0x6a22fcc511091 0xd5e1ab85cd04ee 0x1b82230c24f1709))) (q (q (w 0x235a26dc8af0f32 0x1ac4de44ed896a 0x181e2e483568acf 0x12dc1c283e70dd5) (w 0x87a1f3c577097a 0x10d43f045778482 0x942c0443588f6 0x1bae14d846c8dc3)) (q (w 0x1c8e4668c9907cd 0xc6413586bd035a 0x1af20d6c0f30462 0x342391c0f30e46) (w 0x26d455e801d0b92 0xaa41f387070d56 0x166c18a86910d2e 0x1f6c0d680f30dd6))))) (q (q (q (q (w 0x1fa43ee801b004a 0x1ae4398872281a3 0x1f743f480d10d6a 0x1db2068c0f30036) (w 0x104373472981e6 0x21e4079810b007e 0x259c55e403f81e6 0x19f431d81b31476)) (q (w 0x1ad418c82310d22 0x7437587dd159e 0x1b843f4803f10f2 0x943ed82a701e6) (w 0x100c29540418036 0x115424f84250a2e 0x61454087e1096a 0x1a544b281710c76))) (q (q (w 0x8c435487410d22 0x10413582730482 0x1bac3ee87df054e 0x21e408380bd003a) (w 0x3443f287e9007e 0x943ed80f30036 0x3cc01287db08da 0x26c442983ec807f)) (q (w 0x72417881a30312 0x10603589351292 0x18120e4c34f0765 0x15ac01287db1026) (w 0xbc42ae808485e3 0x278a042c03f0fce 0x296c1c08c23032a 0x31fc273862711d6)))) (q (q (q (w 0xb94290877b0fde 0x1e5c042856905c6 0xfc16c80250fb6 0x2161fa8928807f) (w 0xfe01f86e10f85 0xfc3f1845307fd 0x1fbc05c8982832b 0xfc3f181950c4e)) (q (w 0x173c5a3403f8036 0x8601082488173 0xfc3f284350035 0x43e174810e832b) (w 0x11410a80a91805 0x5242cd8107003a 0x3ac51182dd0296 0x1fbc279877b05c6))) (q (q (w 0x26d433a889d11ae 0x1c1c37d86bf0d56 0x1fa401084b509fe 0x943ed801b0fba) (w 0x8601f87e5032a 0x179c1ba830f13b5 0x1bf44da88810216 0x2a61f8897f0e0e)) (q (w 0x2f411c82a70d09 0x11c423f842b11ca 0x15f42e487e10152 0x2dfc06882db05c2) (w 0x1f743f480f3040a 0x1f9401287db0036 0xcec01087e3007e 0x1a4c15380728293))))))) (q (q (q (q (q (q (w 0x22040f085e70caa 0x1bf438086bf0712 0x15f41f8897f0e0e 0x7449b82e105b6) (w 0x12039c10b00be 0x11fc241847b09ee 0x42c00e805f00e6 0x1ba450c86a5020e)) (q (w 0x2dfc10287dd0fd2 0xfc3f2801b01e6 0x1a4a039c0250fb6 0x1bfc0f0897f08fe) (w 0x2ffc039414b8d72 0x8145bf814b126a 0xfc437080d101e6 0x1f6c00d87dd0fd2))) (q (q (w 0x1f8c01f87e5004a 0x1c0a0a4c1490042 0xc520cac2a90906 0x28e4002421585ca) (w 0x2a41b6805f0906 0x1cc083801d0216 0x52c2be86e91432 0x8145bf82db05c2)) (q (w 0x1fa407986e101a2 0xfc3f2801b0fba 0x1c6a002c0250fb6 0x163c05b80738082) (w 0x158c11e83f116d2 0x1f8c29c80048153 0x52401f8457081e 0x12dc4be40058042)))) (q (q (q (w 0x52c3748b828043 0x232c25e84b701a2 0x1f9400d87dd0fd2 0x1e8c01287db007e) (w 0x86c3f14005800a 0x160a4801b000a 0x6e21b801d0661 0x3d43218a8509ed)) (q (w 0xfe07788fa804b 0x1a4205bc49f0b49 0x29b41e4810304fa 0x14e1ed805281a3) (w 0xb6417f89090f09 0x12442508ac681eb 0x86e2e580048293 0x92626c84e3158d))) (q (q (w 0x186a16ec2e508c5 0xbb414042f18bba 0xcc626085068503 0x25fa1b6c47d1055) (w 0xf4303437592f2 0x20dc1ab882a8713 0xffe13a800487b7 0x7b221ac4e9030d)) (q (w 0x325206ac0db01aa 0x172c1ff443789e6 0x13de4c487cc88c7 0x208a27fc5cd07fd) (w 0x172c059452b8b9a 0x18162e687ca8b4b 0xf6a303c5c91045 0x13a41e546558b92))))) (q (q (q (q (w 0x144d48c0e8ceb 0x11ec24187648d0b 0x14c41a2858c8d4b 0x1b862b2852107da) (w 0x1b82373c2770435 0x74c58147038342 0x1cc602472d86ce 0x16a40ef8c3e80e7)) (q (w 0x14c40cf8c3e8e63 0xe1c4a2858d069a 0x15440ef81b91452 0x1d062908baf0aa6) (w 0xc6a02bc05702bd 0x32c191476d98b2 0x158c5ad880e8647 0x14845aa858f07e2))) (q (q (w 0x2a43e6477b8aca 0x253c1a581808f2f 0x6062b2852113aa 0x24723d1c3d307f9) (w 0x86c40047a985ee 0x177435b8a868f67 0xb243bd45dd9336 0x1ccc39a89350d6f)) (q (w 0x1ade4fa86b68ef7 0x1ef631584531905 0x14aa3e1c3490019 0x1f2a3e4c45308a2) (w 0x17243fa47db8b92 0xbdc315882e8fbb 0x2e140f185e085ef 0x1f8605988408fbf)))) (q (q (q (w 0x20ba392c7250e99 0x172c3f047e3807a 0x1dc15281ec8fcb 0xa964da89c280ef) (w 0x1e8a3b6c2410ed9 0xfec28f43af875e 0x112c2e081d28f47 0x17061b084dd0456)) (q (w 0x309a3f3c2a70d2d 0xf43b347e987f6 0x2ccc49447ed8eca 0x1ac2a580e50a0e) (w 0xcc23f7c3f10a97 0x12b4403433181da 0x7545ca47f18932 0x201e1c4883883ab))) (q (q (w 0x16a458783871989 0x1d4a405c52113da 0x191c050481597ce 0x15ec3a9817116b2) (w 0x206c112877307c2 0x27b410f85b70b62 0x163c43786b90e36 0x85c02082ad0b82)) (q (w 0x8f420788550aca 0x114c13b87d90ac6 0x173400282751006 0x201c2298747100e) (w 0x201e05488428e8f 0x173400286f50e8e 0x1d1e13b80048deb 0x1bd637a87d90b9a)))))) (q (q (q (q (q (w 0x329a40bc8071005 0x19045d58c2f1646 0x41c55980e7103b 0x17c35f89b50d42) (w 0x140c57f870700c6 0xfc441c8597096a 0x143738855023e 0x2f440b87d904ee)) (q (w 0x20b442887c10006 0x1b9e42188030dea 0x1f6413b813f0009 0x20b43738ae51072) (w 0x4fe40188070dea 0x1ac07982950779 0x109441c85c504ce 0x1f6411e802915ca))) (q (q (w 0x1bd4416845504ee 0x27d45ae837c877b 0xf942a686670346 0x1f64035823d0ac6) (w 0x8ac1948bb487cb 0xcc36e83e51072 0x35c1de80bd083a 0x1154401833b04ee)) (q (w 0xce37a882d027e 0x2ff42a743bd8b02 0x20b41de87d90ad2 0xcc002813f0dea) (w 0x20b43188a108067 0x1b343f5413f8dea 0x14c42c7857b0b5e 0xa42908565042e)))) (q (q (q (w 0x210c1f885630dea 0x4fe019833b027e 0xcc09f82790fb1 0x18cc154899c8067) (w 0x131409fc8551006 0x3c12982751006 0x1bd441687d9161e 0x20521dec85508e2)) (q (w 0x744401813f013e 0xf7c5c283bd04f2 0x27b42d48b211362 0x77c0f18201165e) (w 0x15ec2f885430b1a 0x14842b282170a62 0x1bd4416841b0052 0x107c5c680330762))) (q (q (w 0x4fe37a882d0066 0x1431980c71339 0x2e141de827704f2 0x77c0f189ed1642) (w 0x14c42bd85f10b1a 0xa42908565042e 0xec437a882d0836 0x107c5c6813f0066)) (q (w 0xce37a882d0066 0x4fe20084510845 0x1bd4014803307d9 0xe8615483a08067) (w 0x5021dec79d0c3d 0x106408a85c7050a 0x12a410383d503e2 0x14bc1f68c55076a))))) (q (q (q (q (w 0x31fc2ee8bb5150e 0x15a4005852111d6 0x2fba08ac0330356 0x7410980451472) (w 0x14a454d82710272 0x1bec35589b510da 0x70400185390e0e 0x45209cc52101e6)) (q (w 0x1414241875f0e76 0x95408f88010272 0x13e421684570ad2 0x18e4071411587e2) (w 0x4e608580bf00be 0x5a208ac1150e8d 0x1c1c37d89b510da 0x3c44bb80f30006))) (q (q (w 0x14e408a877d0982 0x31fc2ee41158382 0xb6429088eb0c36 0x5a62b4800b1536) (w 0x68c01c852118dd 0x70429c827101c6 0xf9c34080f3085a 0x140c25a81691166)) (q (w 0x19844da88750e0e 0x115c08a893707e6 0x3cc21684f90006 0x1eca08ac7fd0066) (w 0x4542b488bf04ee 0xfc43b641158066 0x12a409e81630ea2 0x2f542bd85890a86)))) (q (q (q (w 0x85c475852f0b1e 0x24343c681ab0a42 0x10b41ed80bd0ad2 0xcc08a85cb0ee2) (w 0x5a612a811f018e 0x19641388043012d 0x1984333864110ea 0x19c5db89371646)) (q (w 0x1da021c3f10006 0x1e3432081630072 0x213400182e31646 0x81c0218750840f) (w 0x13d41de4043909a 0x12a402142078b3e 0x1e340d5820717aa 0x3cc2cc82d905c6))) (q (q (w 0x10b412a811f07b6 0x1d440b18b248087 0x81c5ea82410952 0x53c0a142078356) (w 0x516254807f028a 0x1d440b1808f1521 0x2b6c0a28bd50482 0x8a400581ab040e)) (q (w 0x13c1e0839c829f 0x31ec260889916ae 0x42c02d814f0f1a 0x1aa43348965119a) (w 0xa7c021830f1536 0x15a40018169052a 0x30406780bd01e6 0x10b41ed884d0196))))))))) (q (q (q (q (q (q (q (q (w 0xcc08a85cb0ee2 0x10e12a811f018e 0x18fc33d804701c5 0x47c0e08539109a) (w 0xb84138886d04aa 0x198443a8a9b05b6 0x2acc2e580f3020e 0x198c33488f70d7a)) (q (w 0x4540798043020e 0x1a5c17081ac8087 0xc6a023c00307ce 0x220435e85e703f2) (w 0x13e15386630cd2 0x30611b8a1b126d 0x1c8c46682db008d 0x38e00186bd0e52))) (q (q (w 0xc5208ac2db0dd5 0x38c00181ad01a2 0x1c1c35589b50216 0x3460798115008e) (w 0x34417089bb1645 0x26d4085801d0f16 0xc02387070d56 0xdd200ec0f3022a)) (q (w 0x1d1a071c4830552 0x7b2021c2790086 0x53e4c088cf01b6 0x39444e84ed0241) (w 0x6b6279806882d3 0x13a42468289118d 0x176c1288b84840f 0x7c451685528427)))) (q (q (q (w 0x68c58042378102 0x9465c5891b01ca 0x2eba14fc7e31045 0x1f82170c1df0b52) (w 0x208c01e830f8b92 0x60c63a439d905e 0x12740068013002e 0x167c630400d8942)) (q (w 0x1b8a1decba50ab2 0x10821e0c3390716 0x4721eac36109e2 0x168c40543e581ca) (w 0x1c0a1f9c56511d6 0x95413d441983be 0x10fe201843e8847 0x13062d084cf1699))) (q (q (w 0x2cf2262c99307d9 0xfc445c44cf9702 0x14a6310855889db 0x2822c0c4ab0ecd) (w 0x166643785a9044a 0x9aa2e3c0f31655 0x1dfa135c2e50b5a 0x311c3eb45dd8552)) (q (w 0x29943e98baa8bcf 0x7b406f89588c3f 0x54430d463981ae 0x743eb4151828a) (w 0x25232cc7d30f9a 0x4541028b7f188a 0x1f4c3e287d70e7e 0x18ca04ac0f30006))))) (q (q (q (q (w 0x2d345c285310bd2 0x1754212825f04ca 0x14b22f4c52104ea 0xfb2296c5c5083a) (w 0x17e233dc42b04ca 0x7c431982bb0a5a 0x10741a282090672 0x17a42de85c50cf6)) (q (w 0x148433989b10372 0x442b285d504ea 0x2ed433d40118c72 0x18e400883650806) (w 0x15942f485528373 0x4402c81b90a42 0x99437040118c72 0xe6420181df084a))) (q (q (w 0x121c1b28059176a 0x19ec00580d70a42 0x1b8202cc5650f4a 0x1094132825f0fbe) (w 0x1d9c2ee87f68373 0x158c11f86d684bf 0x9ac3e2874300d6 0x996041825f01e6)) (q (w 0x9ac3fb88e71711 0x4940b381710b8e 0x92c370818904ca 0x6e42e2841d0412) (w 0xf4c2c781a30a2e 0x26c444f8391155e 0xcc02c83b30ce6 0x1e9440982750fc2)))) (q (q (q (w 0x19ec1a28b8f009a 0x35c2908565090e 0x44005827709f2 0x1662f387c48023) (w 0x2c82008c0110009 0x93c5d78b8503d2 0x159429081ed1702 0x1b840c4826481af)) (q (w 0x30a42c7804d0496 0x1df20dcc5650a42 0x1aac135873910c2 0x27412f85c704e2) (w 0x6e40cd85310416 0xf7c0e981a312c6 0x1341b283990b1e 0x8ac06b8aaf1852))) (q (q (w 0x6044a2841b176a 0x144c01985210aca 0x123c13b86270a1e 0x12743f0849f0936) (w 0x4c39e404d89f2 0x9d40268b8c8027 0x93c5a68b3c809b 0x1cb438286f90c66)) (q (w 0x27613b840102ae 0x1b5c3f08189074d 0x27441780f30742 0x1dd40358563047a) (w 0x9d402687690ff2 0x2765c685650a42 0x14c420d825d1709 0x14842f585f116b2)))))) (q (q (q (q (q (w 0xedc29740d78aca 0x97426083390806 0x252a0dcc5210336 0xcec035856307e2) (w 0x11c45c081b907da 0x2da42b285210016 0x100423081ec8373 0x183c30581b91762)) (q (w 0x11a413b809d16d2 0x60402682750c66 0x1f3204ecb8d01ae 0x8e40d68659110e) (w 0x1c1c0ca8779136a 0x38c4bf83f105c6 0x1f3c3e287d70eb6 0x35c3198181013a))) (q (q (w 0x11c429c800b171a 0x4413b8275009a 0x23ac5da409d800a 0x15945c689450c66) (w 0x8f427240d78a42 0x1f3c3fc878700d6 0x16fc50e826681c7 0x35a0d6c6171116)) (q (w 0x27425584970952 0x14008804d04ea 0x324424980128023 0x5c009404d8946) (w 0x2760b887a2802f 0x2745008123002d 0x30ac5e2409d82e2 0x7fa06bc5210e82)))) (q (q (q (w 0x14e43e587cd0b92 0x4432a41b98d32 0x7fc054882283ff 0x1413b80110372) (w 0x7fc1c487f483ff 0x2a43fb41ff8022 0x6e40ff882f0413 0x7fe00282770022)) (q (w 0x82401e80a90fe9 0x440dc81ff053e 0x1d920ffc00504ee 0x12d43c1874917ee) (w 0x239c1a883a101ae 0x208417280f3184a 0xf6c13b81b90fea 0x204c01980110f4a))) (q (q (w 0x6e62b2800503fe 0x15940ff87a50ca9 0x112a0dcc1b90022 0x1f0c1f641ff83a6) (w 0x19d44068209833e 0xfc41bc420b91d6 0x8ae085866713ea 0x1b3c11587250f9d)) (q (w 0xcec01581530457 0x3fc2bd85430402 0x93c29883ed14ba 0x11042608b4d0336) (w 0x82c1a7836701ca 0x2cf448b860f03fe 0x9dc005862711d6 0x2eba0a9c5210baa))))) (q (q (q (q (w 0x10245c2860d0776 0x8240f68c15049e 0x17042ea800b07ae 0x8062908b8f04ee) (w 0xeec2f081e9175d 0x2f14127838b170a 0x82e156852103da 0x14c41c582e10b19)) (q (w 0x1104105819f0412 0xab42e08b8f0402 0x9dc29081530c66 0x142b280110baa) (w 0x2fe460641538372 0x25c202ecaa900ba 0xb942b1823d0082 0x15940a988bf0066))) (q (q (w 0x27c072822a8403 0xcec323802b0796 0x14cc43782250af6 0x27b429883ed15ea) (w 0x67c5f9834f06c2 0x12d43bc806903fe 0x2da42c7853f0a8a 0xb9410087cf07e2)) (q (w 0xcc29081b90016 0x17540a9862b117e 0x1413b80110aca 0x7fe203854a8023) (w 0x245c00983b50b31 0x74c0cb40138a42 0x151c034420186c2 0x7fc10085330766)))) (q (q (q (w 0xfc42c78a7b0efa 0x2da403585630ef6 0x148400887f90f8a 0x54c31588bf0066) (w 0x9dc2b285d50372 0x1413a800b000a 0x54e075810a8023 0x1ba41398cc71705)) (q (w 0xcb439c87330d56 0x13120dcc0f305ca 0xab20ffc5650a42 0x9745c2823b0776) (w 0xe2c20681ff0336 0x2e040078b9701ae 0x35e2b2852104ee 0x161425082610bf5))) (q (q (w 0x176463a419b92ae 0x8061b985f70b46 0x80424885ed1499 0xfb45ac825d04c2) (w 0x35c5f1819b069a 0x14845c0800f000e 0x35e13b8565172e 0x66e3fa803d0fed)) (q (w 0x68c34c890f042d 0x1d040cd85210aa6 0x4422b85d101ae 0x35e002856504ee) (w 0x1f8400884530c0d 0x22940e4837c8337 0x1a241c383b11356 0x6240cf81cb069a))))))) (q (q (q (q (q (q (w 0x145ac85310676 0x67e03585650a42 0x16c42c784cb042d 0x1ae438d819f0af6) (w 0x66c2b1823d0082 0x114c13b87f90f9e 0x35e008800501ae 0x66e3fc84530fed)) (q (w 0x67e2cf84ef1279 0x255c65f83811815 0x132c0c482d90066 0x10435c86d70632) (w 0x1ac2b1823d0a42 0x17442e987cf01c6 0x3cc3fc800504ee 0x35c22a8451105e))) (q (q (w 0xaa423640418022 0x1ac36d41c981e6 0x5420e5c23d0ac6 0x302c14984a900fe) (w 0x6e401981ab0b42 0x15542a983d90b1e 0x170c576899f0346 0x72c0c482670b7e)) (q (w 0x174c2e887af052a 0x37411e806b01c6 0x9dc3e783a10ed2 0x114441780f30ff2) (w 0x4422a80410fc2 0x1ac328800501ae 0x20bc07982770f9e 0x35c22a84510ff2)))) (q (q (q (w 0x1413a8011000a 0x12fc30d80328083 0x1042de8433096a 0x9460e407f81e6) (w 0x141428183e708fe 0x9643688750006 0x163c11c857f0b69 0xcc29383f10cb2)) (q (w 0x2a5c3e287d70f6a 0x14e43308717020e 0x3cc21683ff0082 0x7cc00e810681af) (w 0x1de43838293136a 0x1f4c3eb803b004a 0x1ac031805f0f8a 0x3cc09280050006))) (q (q (w 0xbc45da401d87e2 0x140c23884b50852 0x42c4da870712fe 0x3cc29c83f1003a) (w 0x167c00287bb01ba 0x241401985270b42 0x21b403f8b9707fe 0x115c3dd85d301ae)) (q (w 0x10427c8011085a 0x1adc333401d800a 0x1fe0358a97004b 0xc023814b0b35) (w 0x1c1c33486bd1432 0x158c3e94047936a 0x199c164804714d2 0x442e8801c808f))))) (q (q (q (q (w 0x35e2e887ba803b 0x77200ec7470039 0x8c411c85ab1442 0x1afc49a84cb06be) (w 0xe1438386ff067a 0xacc4bf83750d8e 0xfc445d80030eaa 0x6ca071c2e5157e)) (q (w 0x1a0413e8a5f01de 0x8c411c838511ca 0x1c1c265831517f2 0x38c33489b50d7a) (w 0xc43a889d157e 0x140a071c2e51176 0x1bec1598bf90bfe 0x22ec1f880e30cc2))) (q (q (w 0xb9400187d30f96 0x38e02085390152 0x2da42c7856300e5 0x1a2c1fb40738082) (w 0x8fc39d87430026 0x1df405d895500e6 0x2da43bd858f14f6 0x1f1403585210aca)) (q (w 0x178c06b845701c6 0x49427c8011000a 0x4e02083ff0bfa 0x20043fb84510fb9) (w 0x2a41ff80738022 0x11443ed40d78082 0x35c3e687d701c7 0x52e00e80110026)))) (q (q (q (w 0xb344a18799184d 0x17243eb8621033e 0x143e684510f96 0x10405481518022) (w 0x67e0a58033003a 0x761ff801d00e6 0x743108c6116ed 0x67c5b488eb0b42)) (q (w 0xcc00583ff0082 0x10200ec7470296 0x51400b407396d2 0x5160058adb0356) (w 0xce420a83b50285 0xc14126828b170a 0x114406e84cf028a 0xae43a383ff0022))) (q (q (w 0x148400580050446 0x1cc00e86130b3e 0xb6408b81508287 0x1cc00e858f0e8e) (w 0x440a18457085a 0x323208bc04109f2 0x50c08b87f5077a 0x2c1ff86110c2a)) (q (w 0x13da08bc073003a 0x4c06b82ad0c66 0x58c3678a0301e6 0xf740e981a302b2) (w 0x27b44c6828b07be 0xcc184828706ee 0x1cc1118521022e 0x7416c804109f2)))))) (q (q (q (q (q (w 0x4e2b283ff0e8e 0x7602080f300fd 0x1f4c3e28003085d 0x26d438386690d7a) (w 0x21d400083c90216 0x3cc02080030a72 0x19f4009875b07fe 0x42c05f83c88003)) (q (w 0x1b540008661110e 0x1d6c3e980f30006 0x11dc48340018026 0x4e44434073896e) (w 0x2c4438386ab136a 0x1d6c10280730002 0xc29c80f3003a 0x1fda000c0410026))) (q (q (w 0xffc02080010f2e 0x7605480408003 0x1fd406480250219 0x4c035801d0ebe) (w 0x4228804107fe 0x63c209401d8022 0x26d446282c9021a 0x25fc38386fd0e02)) (q (w 0x324020847d07e2 0x743e580130eb6 0x1d1c008800108a2 0x197c2618bd28003) (w 0x1ad437d8b110a06 0x3bc3d840118006 0x4e00182bf0532 0x7625a82d9118d)))) (q (q (q (w 0x1e642fb845d002d 0x94a012c5d70c42 0xb6450b40418012 0x2e4413682710f0a) (w 0x15642c2824880ff 0x2fe31587ab114a 0x35e00082550f51 0x1594290817d16b1)) (q (w 0x73452581ba822f 0x4e61ec85a31362 0x2d641f68ac70b0e 0x2da420f8495094e) (w 0x47c06b8455105e 0x4e20a1c00104aa 0xad209cc00104aa 0x51629080070e12))) (q (q (w 0x942c282850671 0x7c42d488a50ab2 0x52e2b2852118ca 0x54620185d91709) (w 0x94c0a88c5f0a5d 0x3c0a581e902b3 0x5140d081cd18de 0x47c3d58c650272)) (q (w 0x1594290800104aa 0x52e2028212828b 0x20bc5b485d10289 0x95408f80d708aa) (w 0x1f320a2c1430002 0x1a9c0db89f50fd6 0x24ac109807f0666 0xcc4d881f10346))))) (q (q (q (q (w 0xf741ec83df0b46 0xfc45b487ab11d6 0x95408f8455105e 0x159447c86370002) (w 0xfb420b833b0a42 0x17da03fc0d7028a 0x1fdc129862d056e 0x1f3415a80a9001e)) (q (w 0x14840008255023e 0x942d440a98aca 0x8da0bec1e9050a 0x2a40be8081191e) (w 0x17640a8871f11fe 0x23e420b807f158e 0x50c0a281ff07da 0x35c22a882f16d2))) (q (q (w 0x47c3d585210aca 0x26c203fc00104aa 0x32a421e85870102 0x11441c588ff022e) (w 0x17142b2852100fe 0x95412980090e3e 0x17442f940818002 0x16fc04080170b0a)) (q (w 0x173419687f48103 0xf1a054c661113a 0x7dc14b8045104e 0x132c18a891b0b9a) (w 0xcb439c86bf0d56 0x83c05486a305ca 0xcc2d481c104f2 0x5c2c288a50e62)))) (q (q (q (w 0x95429c8081091a 0x2da42c784510002 0x11603f85650a42 0x20624c84ad002d) (w 0x17343b282a106e9 0x223c01986a305ca 0x159429082790c7a 0x11404084710016)) (q (w 0x2a603f84510002 0x2e1206bc4230001 0x16142f68ca90082 0xecc0ef843b187e) (w 0x114400082550b52 0x1062b2852100fe 0x175c233887309b5 0x20405480d70082))) (q (q (w 0x1fc2288453008a 0x11442958b690016 0x106000807f08a6 0x16142d48207002d) (w 0x412a8c3f175e 0x7a40f185650a42 0x16a45b4852a808b 0x11442298001040e)) (q (w 0x1fc02081e90a42 0xccc20482128153 0x16140ff8b590332 0x11429b80a9002e) (w 0x106005807f0082 0x173447082410e91 0xac4c7809f0d46 0x7b40cc83ed0c8e)))))))) (q (q (q (q (q (w 0x68c47580330812 0x9e41ef83d31362 0x1a2c2a883f30a6e 0x11442b2852108a6) (w 0x1fc020800104aa 0x1a140b1888c8057 0x19a4083810b019e 0x3fc138815d0d52)) (q (w 0x2e14226828901ca 0x176c015892b0426 0xf741ef81f10a6e 0x161c0d1822107e6) (w 0x1a2c08b89b10aa2 0x15940058041070e 0x114c00082550a42 0x9ea015c07f08a2))) (q (q (w 0x412a85d50ad2 0x129c00b40418056 0x1aac5c84045892a 0x2c45da407f8e72) (w 0x1c2409f86f90153 0x55c13d80450a6e 0xbdc20085210aca 0x412a80410c56)) (q (w 0x2e32058c02b0016 0xac05880d78c5a 0x35e01580d68163 0x31c008816910f5) (w 0x461f882e50002 0x28a40f4800f02b1 0x45e29083b30b52 0x7c40db814b0dbd)))) (q (q (q (w 0x47c08b85a3131a 0x1484005800104aa 0x45e384863d0aca 0x1140f680a9027d) (w 0x45c20081570a6e 0x15945b4827b0e12 0x35c02086210a42 0x2c00082550162)) (q (w 0x1a43c140418056 0xfc429f8545096a 0xecc437801f07de 0x148408f88210016) (w 0xb94000825504f6 0xcc5c6862d0fea 0x208c5b4858f117e 0x10401585650f4a))) (q (q (w 0x27c446810a803f 0x1aa40f6802f0cd2 0x3941f681d1039e 0x4e44d882510812) (w 0x65c1ee83d307be 0x14dc00f836102ae 0x1fd413d8b690c7a 0x22fc31688230066)) (q (w 0x14842b28b8d0f4a 0x95408f80411042 0x200fc02b0002 0x7e00f802b8b9a) (w 0x2020c16d0745 0x7c23280698b96 0x7c3f2409f8002 0x1a441b40a98002))))) (q (q (q (q (w 0x2d40c140b1803e 0x183c4598bb10242 0x6045b48b8d169a 0x1004228801f0a42) (w 0xce0348033016b 0x9e43eb85630a95 0xfc401980111002 0x1a4426840108a2)) (q (w 0x27c05480b1003e 0x4741ea80fe8023 0x1144004800703aa 0x9e420c40338802) (w 0x55c05a86330b52 0x14842b28b69171a 0x95422884010066 0xce27c801f0002))) (q (q (w 0x1dc4019802b1055 0x4400085cb003e 0x400f86d10152 0xae17185228023) (w 0x26c44c683d90781 0x1c0c0f1825303be 0x412a801f000e 0x10b42b28b81001e)) (q (w 0x1a9a000c5210022 0x40d182710d6e 0xf6c07981c100d6 0x1f845b48011085a) (w 0x2002000c01f00d2 0x1f5c021837104f2 0x1f8400880f30002 0x2542000c01f00d2)))) (q (w 0xd7430e400f8232 0x137c22986270c36 0xf3c0df81968023 0x7e26f85090f7e) (w 0x185c1c383d313c9 0x19c18712a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,67),(2,1474612),(5,163),(6,9335065932723857768513),(7,9445881521098660233415),(8,1148546013185368254),(9,8539587721598285637209706761265170),(10,77379554476576516424859807),(11,14631420108),(12,1013428127954018461),(13,56830176156968597671105409694923145234),(14,140204711862335),(15,5192928284427907778798574420615327),(16,436899747497435206),(17,436875554885640197),(18,1148557008167354556),(19,3657725124163509827740766249787777183035572232),(20,139649050722388),(21,562985691106238486),(22,986407080079646870),(25,42540468503563585258953211233466744988),(26,69825498636329),(29,309514329482501465620753932316),(30,16979255381),(31,18790645767),(32,77379554463065167250333855),(34,139103053717710),(35,5699773084261830213580805533868090),(37,999917878961578119),(38,123709890871453),(39,1265580220942393389),(40,1035913683047981077),(41,15436669071),(43,67102725648525156399825031),(44,9298023796647515365416),(46,58491711151697928975909271040224993298),(57,436899197472710678),(59,544757999522158235036050137222),(63,25703735327),(64,139103053660317),(65,4422080338314117699579800034803847),(66,468412845630038024),(67,9961593105315117785094),(72,68009715161149554038136982),(73,38387232159438306852282376),(74,5111642639875504055864919987683368),(78,77379554481080116186423441),(83,207993875794555024665588318212),(86,8191322759755786788996),(87,633894821650777292974023303328),(89,16913277052),(91,68010268680586249578455185),(92,9408965505606718382214),(93,968373436358566035),(95,9408979012007419887702),(96,562985690569293841),(104,309517049934625055603434029077),(105,15975348776831556067336),(106,117108525670534),(108,972894631594926228),(112,98966516703367),(113,977399327914696744),(120,6308945927),(122,767599901274011966333388505129),(124,436899746758705172),(130,170975534678024),(135,572010485164548127),(138,68723839295510),(141,572013783363887126),(142,972895731106570390),(144,122060220833942),(145,77379554463065167384281233),(150,9445872500154973249752),(151,623989487689483388551901184148),(153,69521425955105635693084806),(155,9445746397715736666272),(157,77077507502626044578029774),(158,5111711971772587458231506138464396),(159,120960709206212),(163,1139534415078768788),(164,9335065932723589333078),(166,175930383802385),(167,9335025397028340605062),(169,18790735880),(173,1657385142521823273),(186,77379554463065167384551569),(189,314468809833471633322033012780),(191,77380587521266241387331744),(194,1824004582758588422),(195,1153061707776245979),(200,732948758678933967724783665156),(202,4612122911576070422557),(203,1076479072627450006),(205,977386678698819648),(213,1148538315798208669),(214,42540468468896125929040758836617978004),(216,162734633459748),(218,53332488298516),(222,126455112851590),(225,122106193731505510781788213),(226,756690505009790997),(228,562997786539704349),(237,14906410433264178700341),(240,14906410432164667072575),(242,69825901109289),(243,1148541614467727558),(245,972895731306995753),(246,9798992004),(247,32038969451239472898433028),(248,102266259734690),(254,6912548895),(257,1612349146650714150),(258,53332153065494),(266,175930383802428),(269,1474685),(270,1720444882482896927),(271,1441220604597764125),(279,227057674805310),(281,1139514613868953628),(290,118211795779732),(299,1072087508490764745174706987016),(301,463924094242054166),(308,1139534415213011092),(320,1878070867628875802),(321,572013784035196990),(327,51682885156884),(328,103908211408918),(329,77075699505508196780597405),(338,29059375124),(341,11363433064927097757716),(343,69521204589670399349014662),(350,118211794968617),(352,1139537164662710374),(353,56630687481876),(354,851279296895164548),(356,3481969),(363,1148541614467752086),(366,4685968447862754254889),(380,8302007728900404797575),(382,9408974489714014150812),(387,76473782476094126790738113),(389,139103322153108),(391,16912220245),(392,1148557008771408085),(393,1661864000788856880),(395,1004420928699408543),(401,262470492037476332792856092678),(404,1013430327178879111),(407,1010270297069634516180458315824),(408,436896997979791391),(410,980554901272097694701622673437),(411,4685968447862754230310),(416,32039855016569794759639046),(417,572013784035156009),(424,292768063391186961),(427,138546787311701),(429,46733606690847),(436,34087410851848),(437,126457663250566),(438,9298113844446847803421),(439,626464157218677831915835392145),(442,436899745752399932),(445,2695489),(448,1153061707037786271),(449,12839492374438441811996),(452,712789),(454,1720444883556900943),(455,932334193106534532),(457,9261301474976778084557),(458,292766964349476886),(459,69825297104918),(462,123159665344608),(464,562985690300915734),(471,131406673617037),(481,77380587521269540660175005),(482,13209454081026391023695),(484,218257487446025),(486,8265136760400524206236),(487,9445881502405955821775),(488,34730280319139297086324912641604313245),(491,1013430327178879126),(493,138552828133500),(498,972895731106570263),(500,193522435891277),(501,6491064351629503831381733204475910),(511,1581108),(517,176480139927614),(528,122060220833990),(529,12886278197),(536,1148541614333091997),(538,1153061707776221399),(539,1148555358362935455),(540,5192928275965131853058043905843391),(543,986407079945412756),(545,4058747620308732420134),(557,4058752123908024418352),(559,9298194910891219886167),(561,1581181),(562,138552693194805),(564,1135030266232430748),(565,1139534415213011077),(566,35738289143830),(567,22542538670097),(580,1148557007093506210),(600,77380587476228595309355165),(605,572008834085126175),(612,7637744768020833730696),(613,175930383802416),(616,4685968438514355142687),(626,391848904930615304),(630,53332152950815),(639,1581141),(640,1724931989905834064),(643,436900846270488598),(644,9408979014756534509774),(645,436900845264011305),(653,1585336894333091919),(657,562985691710398486),(658,436900843653087249),(660,1148557008100360354),(661,123159530176565),(669,53332488126481),(671,4685968444013859700798),(676,571992889354346504),(678,26391030841364),(679,139654889193525),(683,972895731307413637),(684,9445881522747390787746),(691,436900847075794964),(694,1261054626384470024),(697,1720444884026400827),(698,1477237857751433257),(699,1441220604597608465),(700,1842020080779714564),(702,37782953658532082238308398),(704,9335047914476721061916),(705,37480722203628425615786028),(713,9372080965826292457557),(714,13577272069241694453807),(715,999920077985456290),(722,16913276981),(723,9445872497405791477908),(726,92368640942129),(729,10367565624764386639920),(732,1008885487811043369),(739,14362591255),(759,32039854985043497655091209),(768,194069977014277),(770,116559507267624),(772,4685941425714630213670),(783,1819630182592946236),(794,1751936540138848260),(797,1787965337157812228),(799,1769972931565568044),(800,1823994134176776196),(801,1842008532686258180),(802,572013781887451177),(804,1261100264304328724),(805,963856087936049173),(806,67707446749699107198189704),(807,1445714860993806384),(813,3514641),(814,9408979012007419895970),(818,13614165527149926465544),(820,3514649),(821,1337629569448730662),(823,3416349),(824,3547421),(828,3252517),(831,18791702615),(835,3481897),(838,138551350526005),(839,93701196901648262092349481),(840,1783483730447679532),(841,14942340130748496445506),(842,1819512527466643500),(843,1842030525603495980),(844,1139528367697362984),(845,279249567927812118),(847,105562780344361),(848,3547445),(849,116561117970485),(850,954848891298914397),(853,3547447),(854,153937466794013),(855,1148557007630377119),(857,1148536116775346326),(863,3547457),(864,3318109),(865,756685010740740136),(866,77078356052838589796884642),(871,11275468809),(872,138552827101237),(874,14610298737421724516418),(876,864771401797632064),(882,8302030245798761267240),(884,3449175),(886,138552692867125),(888,67102393593621030745907342),(889,13208364209916567142441),(901,9335065929974743187604),(902,3481959),(903,1148557009039925468),(905,139103322153148),(906,8620331123931000072023342834090050),(910,3023201),(912,9445872504552818409685),(915,77076954032733892203765910),(917,1477237308465381417),(919,1724939137671037008),(930,138553900974133),(931,1384500),(939,9445872495206566863053),(940,9445881522746383933602),(942,1035951066040688681),(945,1153061709319733421),(951,1657385142991847469),(955,9408852906269715611783),(959,69826370871356),(960,990910679572783251),(968,15053034108739421585474),(970,1035946675980648595),(972,140204712763580),(973,32038969451239472898392073),(975,68010194893611054184792209),(976,53332488298518),(978,139103792013528),(979,105565667074216),(982,123314344747336099095494722),(987,633902377437149884406499500192),(988,1153061709319733357),(990,139103322202327),(991,1148557009174143191),(996,119311440805941),(1002,23624130657),(1005,116559507857448),(1008,16912449632),(1010,16912220213),(1011,123617277219031559224901678),(1012,68010121075104611535298600),(1014,1139528367697264668),(1015,7969961829218111987753),(1016,9335047913376740253780),(1017,3984965147611575386129),(1023,51682885410845),(1031,1477237858892283912),(1033,140203303641304),(1037,1657385142991724561),(1038,6490633536406537375367333364678660),(1044,633901772974222062693268439220),(1055,227057674731585),(1063,1010196854899879905402200621122),(1067,175926223011871),(1074,9335052420825128099997),(1076,1540284404713701407),(1077,9408812373322977894598),(1078,3383639),(1080,468430991934406694),(1082,3383607),(1083,69821538754568),(1084,18858098710),(1085,4160929812),(1087,1148555357825917087),(1089,170432825516073),(1090,51510160965148391581751650419803832326),(1091,18791194644),(1092,210015244574782),(1096,56630687809558),(1097,423386198426435604),(1098,62870636653085369849487502),(1101,14906410421716555120693),(1102,3383679),(1104,9335047913926496157736),(1106,140204713017564),(1108,141304223498304),(1109,141295566454848),(1111,1148557007965921468),(1112,3837215535395447840806),(1114,141295700901952),(1115,140204712886460),(1117,572010485097603134),(1118,572013784035213392),(1119,140204712984792),(1121,869283249305419806),(1123,140204712902846),(1124,463924094107836438),(1126,3514721),(1129,64381498707634834069553192),(1130,1153061709319864508),(1134,2629943),(1136,69823350833190),(1138,262470492037476332793191841836),(1142,77380587498732848208527522),(1143,175934678769712),(1144,9335025395928627650708),(1146,1148557007965921437),(1150,3383655),(1152,193529012559952),(1157,47833118392380),(1158,47833118375967),(1162,139652204838965),(1166,117661971955765),(1170,140753059455189),(1172,468418346409443336),(1174,1013431976379195542),(1176,69825901346903),(1178,3449161),(1180,468427693735067656),(1182,1153061709319880926),(1184,572013784035156033),(1188,3449129),(1190,27716272150),(1192,9445881521098660233422),(1193,1535784652907249672),(1197,9371909852130196578344),(1198,1139514621251829917),(1204,1333122667527872550),(1205,33249445004549913879691281),(1211,23623114846),(1213,3579091739246523301948),(1215,23623114844),(1216,1139528917520195732),(1218,66497856833786476647055505),(1219,972895731307806868),(1221,572013784035098655),(1226,6912925737),(1229,1148555905367113890),(1231,162730942472230),(1232,180326886850577),(1233,9445746396616225054880),(1234,210015244574814),(1235,3137895),(1237,3514697),(1239,3578983638010448625672),(1241,69825498636350),(1242,3547417),(1243,29058301960),(1247,77077212197062438848536726),(1250,3547433),(1254,180326417088553),(1256,968389374981496855),(1257,1013430327178879174),(1259,1477237858892300356),(1262,1589827848435712068),(1267,5192923322692747408753945948192913),(1268,495453140527923222),(1269,270245117116448776),(1271,53331011903508),(1273,105565935476894),(1275,1153061709319749822),(1276,869296994543485073),(1278,22078980104),(1279,633893310161393813069164175510),(1281,34087410778120),(1282,218257487486980),(1284,67103020796430335752716433),(1285,1153061709319880894),(1289,10920940888539839766533),(1290,1441221704109490207),(1292,3449113),(1293,2629913),(1296,210015244632123),(1297,170428664692767),(1298,572004985794428959),(1301,1035944471051493460),(1303,1148557009173881022),(1304,7010483411371250794591),(1305,18790916101),(1307,1477237856945709064),(1309,188023401275411),(1310,468418346409426952),(1311,572013783363747857),(1312,9408852906269715611798),(1316,954842291477291049),(1320,77380587557299986947023036),(1321,9298194926832661831741),(1323,138004548583588),(1324,9445872506202152796324),(1325,77380661294708645384437919),(1326,67103352950414751847989380),(1328,1720444883154198590),(1329,633901773380059439514267467926),(1330,175926223011881),(1332,202317321011297),(1333,3023129),(1334,20804255763),(1336,711654508736004117),(1337,9445881522746920779935),(1340,1612345848116068393),(1341,1720444884026662943),(1343,8117540287063797440669),(1344,188022797295635),(1351,911201249575474210252008521808),(1353,193520556802125),(1354,3579060201954503729193),(1355,18790817814),(1356,20804255775),(1361,5192925790412392166615818428465168),(1363,8228216236355917185054),(1364,153937332477957),(1365,9298163434072474353694),(1369,11807303351597028188180),(1371,1477237857751449641),(1375,1720444883154100286),(1376,20804059167),(1377,999917878962176135),(1379,981902380337037398),(1382,21542109192),(1389,1148522919883980959),(1391,119688342092277903713206338),(1392,810733704968315012),(1393,8228216247351033626654),(1394,120960709206164),(1395,35736678293512),(1396,15436415081),(1397,140204713017532),(1399,3837138962656239206408),(1401,31435650401713007995723784),(1403,4685909879623765975069),(1404,1585335794821480477),(1407,436900846270316552),(1411,77380587633858430155210914),(1416,193520556679197),(1418,3800322047248028737558),(1419,68010121075103512023670824),(1422,9445881522747927675086),(1423,572013781887467568),(1428,53198639737299335484866695),(1432,20804280351),(1434,170431215050799),(1435,6287809451552621418570427530362884),(1437,9445881522747927412910),(1439,131407076188294),(1440,131407277514886),(1444,227056064118871),(1445,69521204589670402033369222),(1448,4058752123909836505136),(1449,123323420585954960468361245),(1455,972895731307823254),(1456,7859128219301800099880),(1458,9408843898517549547550),(1459,1148557007496159389),(1463,4685959440663499751504),(1464,990910679573217349),(1465,1148555358832697534),(1466,227054990180374),(1467,9445872497402972487837),(1471,563003285842878486),(1475,633902377621617310846252474518),(1477,170432825663510),(1480,20804788255),(1482,990910679573217413),(1485,1144006668691431464),(1488,237503035269182),(1489,170982581788734),(1490,140204713033950),(1491,175926222913567),(1492,8191327264457945768071),(1496,122060220833927),(1497,1130525566757953671),(1498,119861063303365),(1501,194070715285591),(1504,2515281262251981731506388558430236),(1507,572010483352567839),(1509,515041091128496350622567727240),(1511,21475369007),(1512,1612358492567167014),(1518,7464233776522854857858349510787138),(1522,16912310325),(1526,163286000082982),(1532,193520556744781),(1534,139103792013525),(1536,140203303641303),(1538,1657385142991986736),(1539,1013431976379195590),(1540,1153060609606656157),(1541,1008926177124515936),(1544,116558701961237),(1547,436900846270488596),(1548,864795044384989340),(1550,119687567288493311217205314),(1551,35738154688534),(1554,69825297309761),(1555,981897982156013608),(1561,170431215026217),(1564,1035949974516048078),(1565,138553498271829),(1566,2550317076),(1568,56629211414569),(1569,8117549295912521187534),(1572,15089914069593136472110),(1573,2535563670948496279326200072478766),(1574,8117549295912655429838),(1575,138549739823144),(1576,69825901371479),(1579,53199193144132843315757192),(1582,9445872497405053116577),(1587,9371648620262064889941),(1590,7084410015749225414812),(1592,53332622516244),(1593,1144000075715485717),(1597,53332488675359),(1600,1035947775090065607),(1601,9445872500154771898583),(1604,86871553228933),(1605,69823350931478),(1610,1148555358832697503),(1615,463918593931976726),(1618,14093884486097931083807),(1625,1148557008636985518),(1626,4058770142156972343376),(1629,1148557006153965730),(1631,1153061709319626942),(1632,1914090321752105008),(1638,68010268698602297154076817),(1643,77380661434348271983411359),(1645,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b2021c5c91049 0x102c50a40698c56 0x3ec223409f85d2 0xbcc5d140a98812) (w 0x18ac1e140b19722 0x35e1728522816b 0x45e07d80fd0db1 0x4663e788130fb1)) (q (w 0x138408fc9310f99 0x24c43ec412d896a 0x6f209cc4b509ce 0x17243eb405580aa) (w 0x5163728c428287 0x52e28c849d189d 0x52c273812d0fb1 0x9d4002860508aa))) (q (q (w 0x5b431880010fa2 0x40578420825b 0x13fc3e540af88a6 0x54623187d68297) (w 0x55e00084d9030d 0x43e880b10fb1 0x20a2058c12d0ef2 0x9d40028c4f0eb2)) (q (w 0x1e4c22a80b102ae 0x5663ed812d8c62 0x142426f843913ed 0x5643eb869908a6) (w 0x2c409686310002 0x4b628089a48163 0x31443e684510295 0x43e880b10f9e)))) (q (q (q (w 0x1143dc8cb48297 0x186465f84b50b1e 0x1e4c2eb8cbb16e6 0x2ba40a587d90c52) (w 0x2c43e783f10002 0x52e27f87cb02a2 0x4fa03fc07f14f5 0x1f2c0a8c045176a)) (q (w 0x1e4c21a84ff0eb2 0x118c3eb862d0002 0x1d6c06380f882b3 0x3f42cb814f08e2) (w 0x54408e84f101ca 0x17543c984010e42 0x1fc3bc860507e2 0x1f6400087d10b22))) (q (q (w 0x1405887cf02b2 0x1f5c0a5862d04ea 0x12d43ff407f88c6 0x1e4c5b385590eb6) (w 0x1f343168275000a 0x118c3eb807f0d32 0x52c62887d88297 0x1f3c00087d1008a)) (q (w 0x1fc34c87cd0162 0x1f420a5c4630fae 0x1f3c0acc00118a2 0x2c603f87cd0162) (w 0xb6407980c710f5 0x1f645b38cbf0eb6 0x1f3434c814b0162 0x18b413a800500fe))))) (q (q (q (q (w 0x24f203fc4630fae 0x2c6277886b07b2 0x25fa0a5c4f51411 0x36c4694169919a) (w 0x3cc068810682fb 0x60621f8b1681a3 0x120c1c34b0d85 0x1fc3e240198032)) (q (w 0x37402c8856830f 0x41c33486bd04f6 0x1f1405e85e301d6 0x63e2e487cb00fe) (w 0xa8c0ccc0dd0009 0x67e3e285e300b2 0x16440d0c0010fa1 0x1f6c3eb41b38fb2))) (q (q (w 0x2e6c42b8b64836f 0x6e603f87c5062a 0x120c0dc81690d79 0x37c06e80ad0eb6) (w 0x3640cf85cb000a 0x1e4c0db84510802 0x221a06cc07f0fae 0x5a63e686b91432)) (q (w 0x239438384bd15f1 0x19fc03989b5009e 0xc6c10880f305b6 0x1d6c2418169062a) (w 0x1f1c05e819f01ba 0x1f3403f87c50fa6 0x2a0400d404f800a 0x1c1c37d89b510da)))) (q (q (q (w 0x3cc5bf87d312ee 0x1f3400087d10736 0x78415380d08037 0x12f4349861f008e) (w 0x6c5bf87d30f8e 0x3cc03f87c5022a 0x3643e687d70736 0x81451d85ee8037)) (q (w 0x28640798b7f0216 0x6c35a86b910da 0xe6c3eb87d30f8e 0x43e880d90f9a) (w 0x11e1c487cc8037 0x309c27584bb0ef1 0x1f14090811d096a 0x12039c40100fe))) (q (q (w 0x1de407e8b6101ae 0x1f1403980e5178e 0x86a039c07f033e 0x3462798bb116c2) (w 0x1f64068818f0ef1 0x50c3e5801b00e6 0x4ac0af40738fae 0xe7c02740d182c2)) (q (w 0x120c2e581290a0a 0x2f402387cb033e 0x1c1c331866f00fe 0x1406e875b136a) (w 0x221c02387cb0b96 0x1ca027c0bd0f9a 0x13e3eb804f01c6 0x1ce1c884e90275)))))) (q (q (q (q (q (w 0x25fc06bc3f113b9 0x21ac1a7800115d2 0x6c0008073184e 0x91419d840108a2) (w 0x13c0db8ae508e2 0x11742788c2681b3 0x2ec407d818281bb 0x43c3bc80dd0242)) (q (w 0x91400d807f0f8a 0x13c0db8ae508e2 0xea06cc0d90fb2 0x1f143e38c7b0906) (w 0xee3bc85cb00fe 0x1f143ec895b1849 0xf4206ec7cd00fe 0x26c051807b00aa))) (q (q (w 0xc6c16c82290296 0x28ec37786bf062a 0x1e4c3e3805b0792 0x1fc3e280010fa2) (w 0x2ba44944055811e 0x43e8835500aa 0x1cfc060809480ab 0x1f3403f87c50fae)) (q (w 0x58c02a409581b2 0x309c12d84fb012a 0x81436a80dd0356 0x1f443e987c701e6) (w 0x1f3401d801b0002 0x1d6c23f847501b2 0x1f5c23d87cb0906 0xa4c4c280948037)))) (q (q (q (w 0x37410288e5041e 0xa9c14d800501e6 0x1f1c00d82950546 0x1fc3e287930fa6) (w 0x13c06c87cd0076 0x1d6c23f847508e2 0x1f2a00dc7d70906 0x23243e8403b808e)) (q (w 0x1f3400d80f30002 0x31c559401b81b2 0x1561318004809f 0xb4204ac0df0009) (w 0x954169409b84aa 0x37e16680048183 0x12071c2cb0009 0x2d8400240bb8176))) (q (q (w 0x48612a8c18822b 0x12094ccd70009 0x954636412b8d8a 0x52e12a88288277) (w 0x4f20afc25515c1 0x954162413d84aa 0x38612a80e082c3 0x120b4c1ad0009)) (q (w 0x4412400594fe 0x2294022891c8307 0x12a400b41ad997e 0x27f440741b7892e) (w 0x9c444181ee8373 0x6fe27f88208377 0x6a40e5c55f17a1 0x441882790f9a))))) (q (q (q (q (w 0x186a0e6c6a70e1a 0x175c65d8cbf004a 0x73e31687ab1072 0x157c2c8866b038d) (w 0x20c40d4818d00c2 0x1f341ff81cf0002 0x7340dd406184f2 0x6a44048833053a)) (q (w 0x73c15580011062 0x18413c87cd07fe 0x6fe25581be80c3 0xb1c45781cd1071) (w 0x1d2c3f9882e838f 0x59444289e70122 0x1e1407280e701de 0x2b0413882d905da))) (q (q (w 0x20243d5883304da 0x17ec2bd88af1072 0x2b1c2af81c7058e 0x17dc2ec8b770b0a) (w 0xffc3d581bf0bf6 0x20c413c87cd0352 0x246163862d0002 0x1f3400081cb1061)) (q (w 0x6a40e786a70e1a 0x441882790f9a 0x16445178838837f 0x6fc18e85410b1e) (w 0x6a4353870d0abe 0x441882790f9a 0x1a7434381b0837f 0x2b1c2c281ac838f)))) (q (q (q (w 0x1e140d6ccbf0702 0x6a41ff8ac101ea 0x441882790f9a 0x80a07ac8390c5a) (w 0x1c3465d8a0b0b1e 0x1eac41c80f50d4e 0x20c413c87cd0352 0x18207ac62d0002)) (q (w 0x1d9c3258259052a 0x9b417688850122 0x202441980e701ea 0xffc0df827101de) (w 0x20c413c87cd0352 0x3bc44281c70002 0x9b413882ed01ce 0x202441980f5037e))) (q (q (w 0x9e43e681a907fe 0x1b44030c0011062 0x414138409187fe 0x9b417681ba81eb) (w 0x4160d8818d0316 0x23820c5c601166d 0x24920c6c1af0462 0x20bc48e84230ad6)) (q (w 0x172c41b882f0c56 0x18c19f81b88377 0x288459b88e50196 0x157443a889d14da) (w 0xfc429f84b90986 0x31243c840cb8b22 0x1c5c18a897f0b5e 0x130c06586b50df6))))))) (q (q (q (q (q (q (w 0x63422d853f0472 0xfc417285910aba 0x60c01e88308197 0x6e646e8a22831b) (w 0x29e20dfc44f1899 0xc9c11341c791fa 0x72e0f482d505fa 0xfaa0e6c29b0fcd)) (q (w 0x26d4085805f179e 0x42e4bf87070d7e 0xf41ab41cf81e6 0x74e26f87b683a3) (w 0x20da0eac2a108d9 0x77615182a10b02 0x24720f0c0910fed 0xb9414141e3893a))) (q (q (w 0x20443f895c83df 0x2062eb85f30bea 0x1fda0fbc0e51461 0x8b42ca41dd83ba) (w 0x8060b5851683ff 0x80e26e84d70289 0x80639f83e10401 0x310a103c4ef1769)) (q (w 0x100427584f11142 0x42c3ad420988a2 0x11c424e84ab0f9e 0x824223859701ca) (w 0x1f143e387930fa6 0x42e228840100fe 0x5f408a8af70eb5 0x3292104c07f0f8a)))) (q (q (q (w 0x2b9423883f10a02 0x43e884c70412 0x42c3bc807f0f8a 0x1b0c0af87948413) (w 0x51c235817d022a 0x45622884010002 0x1cc0a3c0b102a1 0x1f3c10487d90c42)) (q (w 0x11442008001022a 0x5f61f8853e822b 0x43e8859105d2 0x114408a8ac3096a) (w 0x1de403f87c50802 0xbe40a2410b8216 0x100408587cf0f7a 0x542085c11508a2))) (q (q (w 0x42c3ec807309de 0x100400081151586 0x63c0b4410b88a2 0x1de44f9842305aa) (w 0x2e424f8155051a 0x442cb80af1682 0x137c0f3862705ae 0x1e4c3ec81190eee)) (q (w 0x1f5c228840100fe 0x2e608580d90f9e 0x39405c8c8b0f89 0x1642288401088e) (w 0x1f3c3c98597093e 0x80c085807f01b2 0x3643e784510802 0x2e6c44840b98216))))) (q (q (q (q (w 0x43e885fd01e6 0x2e43e6807f0f8a 0x19c1bd837e81b3 0xf8439f857706aa) (w 0x1f4428c851502d6 0x1f3403f87c50002 0x4642ad86270172 0x10c43ad845509f2)) (q (w 0x2682085c0d90fb2 0x15dc35c893506aa 0x1fc3e280010fa2 0x1cfc2ad80b90f9a) (w 0x13e408c816b022b 0x1f64218875b08aa 0x14741fc8114828b 0x42c3728145022b))) (q (q (w 0x46431384310eb6 0x115427c80d90fb2 0xf4c5d287d88217 0x16b439f8c27147e) (w 0x146428a816b0eae 0x2cc315849d00d2 0x1f1400087d10216 0x115405c87cd00fe)) (q (w 0xd5436789288217 0x1d5c6138ae907f2 0x18ac034851507c2 0x3b422a80010fa2) (w 0x42c3bc80b90f9a 0x1cfc3678084828b 0x1d6c17181c8810b 0x2ba41aa808502e2)))) (q (q (q (w 0x1fc3e280010fa2 0x1f5c05c87cd01da 0x42c3bc8145010b 0xb8c07b81d4828b) (w 0x1641fd818081ef 0x134418a85ad033e 0x1ce435f82e908aa 0x1f5c05c87cd043a)) (q (w 0x6cc3ec807f0f8a 0x145c28c862b0c4e 0x42c3bc8455028a 0x46408a86e4828b) (w 0x1f64313845509f2 0x2e43e68059144a 0x1fc3e2849f0eb6 0x1de40a2849d0fae))) (q (q (w 0x51424e80850216 0x73a042c10b0ef2 0x1f4c310855908e2 0x1fc3e287c70f26) (w 0x1f3c00d80b90f9a 0x1f3c05c80dd010a 0x5643ec40dd810a 0x3743ad84ab0a52)) (q (w 0x2e43e687930036 0xc2a042c0850f9e 0x96c44987cf017a 0x21425a877901da) (w 0x1f3400087d106aa 0x96c3e740dd8172 0x1f4407980dd0272 0x12d405c87cd0002)))))) (q (q (q (q (q (w 0x3643ec40dd810a 0x2f4076889281b3 0x1b945da842b06aa 0x139c27184d90ef2) (w 0x1f3400087d101b2 0x115404284b50172 0x21606e801b0f9e 0x1f6a05cc453023d)) (q (w 0x16440be40d9810a 0x1d6c009831481bb 0x1f4c31580b9013a 0x1aac53689b50e66) (w 0x18240d7814d0e7e 0x1afc3e685fd1736 0x1fc3e289a50e72 0x2143e581d10fae))) (q (q (w 0x3743e7401381b2 0x1f142fe8b9b0026 0x14e4574401380fe 0x21401d40138026) (w 0x13a42c28c268077 0x14a434c88a509de 0x1f6404287930036 0x1a6206ec0130173)) (q (w 0x50c04287930cba 0x1f6404287cb01db 0x68406e87cf0026 0x37604286048027) (w 0x1f4c34b87ad03dd 0x1f1404287cb0f8e 0xc4c602410b80fe 0x1574085823903f6)))) (q (q (q (w 0x42e03f87c50b22 0x16bc08ac22f0e2d 0x1fc3e28b9b0216 0x1f442c8855d0bfa) (w 0x466261810b87e2 0x114c4e9832906d5 0x17f45cd822e823f 0x1cfc0b58ccc8273)) (q (w 0x309c09c87171036 0xefc2698779023e 0x1f442c8855d096a 0x4e603f87c508a6) (w 0x116428b879f0fd1 0x12d43bc84d502d6 0x14520a2c7cf085a 0xe6c31587bd162e))) (q (q (w 0x13342be88e50fae 0x7e431f86f7028a 0x206c2db85af0e7e 0x114c25a87c70fa6) (w 0x51603f87c50f9e 0x1f142fe8b9b0229 0x16404f414d80fe 0x5ac0b8862b0ef2)) (q (w 0x1cfc1f085170a2a 0x4e40a6881b028a 0x1f3c03f84530f8a 0x157400984b50232) (w 0x27e00087d10b22 0x5c431580590629 0x1fc3e285170a2a 0xfe408f8c2680b3))))) (q (q (q (q (w 0x206c39f805907f6 0xb2403f84530f8a 0x180c39c87350d7e 0x1663e885910aba) (w 0x16602c82df030d 0xb244668bf917b9 0x178c2b987350e6e 0x130c03f801b0f8a)) (q (w 0x1643e783f10972 0x12d404287cb0f8e 0x6e3e885910aba 0xb9c11881151809) (w 0x16442ae807f0f8a 0x16da08ac7d100b3 0x534118881b0402 0x1de403f84530f8a))) (q (q (w 0x1f442c8855d096a 0x6c04f81150f9e 0x2c7a08ac0130002 0x1f4403f87c50462) (w 0x27c08a82f50002 0x4e00980010036 0x111428a83931901 0x4c05c401b8b7a)) (q (w 0x27c07687ce813f 0x2143e580130fb2 0x4e04287cb008e 0x10d409b81d3184d) (w 0x27e22980010c4e 0x1cfc3248a6b1035 0x309c225812301ca 0x2ba403f87c51902)))) (q (q (q (w 0x1f4404f87d90b22 0x114c09b851d0002 0x41c8811e813f 0x27c31581428173) (w 0x11c04287cb0172 0x1f2c0e280850f96 0x340a1409f810a 0x1f2c22e803b09ba)) (q (w 0x1fc3e28013010a 0x206c535810c8077 0x5ac39f81c500ce 0x2a62076c0850f96) (w 0xba444487390d56 0x1f442c880ed0ef2 0x3b603f87c50002 0x27cc3d3804b0105))) (q (q (w 0x102418280ff02ee 0x2c400f81970446 0x3b43ec80110f7e 0x3643eb84a1001a) (w 0x1fc3e280b90baa 0x2ba428685110a26 0x2143e580470002 0x36009803b013e)) (q (w 0x1f2c00684a50285 0x25fa006c013010a 0x15ec2c785af0e3a 0x45758ba515d2) (w 0x37c61384ef07e2 0x4c2388499095a 0x1f343eb800d0f9e 0x2143e580d903a2)))))))) (q (q (q (q (q (q (q (w 0x13cc0bc8bca803f 0x43458e80e300b6 0xe1c1dc83ab0f32 0x10d438384af136a) (w 0x14ec39f800112fe 0x11c404287cb038a 0x4c03f87cf0c42 0x7443e687d7001a)) (q (w 0x7c04287cb01b2 0x164085401f81ba 0x1f443e285910ae6 0x1bec44e800100fe) (w 0x11e44e838c8077 0x11c44bf86fb0076 0x1f4400f87d90026 0x3600687cf0002))) (q (q (w 0x10d458e83cd0a51 0x3222009c0010c42 0xc9438940098012 0x1154317849d1346) (w 0x9e44ca800c803f 0x27fa025c0910077 0x1e0c16c80e502da 0x21d45c88c3304e2)) (q (w 0x2924416899f0d06 0x114c0ba85cd0352 0x9e4005800d0eb2 0x12e025801f0c5e) (w 0x7c02585cd0305 0x113c641814a803f 0x18bc22a814a8097 0xa3a02cc01f0716)))) (q (q (q (w 0xc9400a84b50b8e 0xc2c22a8069017a 0x16400b85d90bee 0x127400f862f0122) (w 0x5600f862f0096 0x12e250862f18b9 0x7c02580b9002d 0x241b58a6280b3)) (q (w 0xea452c8161000e 0x12840bf85850a3e 0x114c3de8279002e 0x16400f862f0002) (w 0x1ef40208016800f 0x1c00f862f08a6 0x2613c800c800f 0x1c410803b0305))) (q (q (w 0xf4048401f802a 0x1e1ff801f000e 0x7e07588790211 0x1ad2020c0f30235) (w 0x4842fb4059907e 0x18d2034c5d71676 0x60a03fc0e701de 0xdb43b840838b92)) (q (w 0xf441c40858d4a 0x794418403d905a 0x281419a409f8002 0x4340838b1100c6) (w 0x199a058c669119a 0x1534086853d1982 0x8f42af806b13de 0x27c05f883881b3))))) (q (q (q (q (w 0x2fe04887f7001a 0xb6411e85c70d35 0x27c41c8621197e 0x52400088310352) (w 0x3404887f7017e 0x127441085cd0252 0x20e431087ab017e 0x2443fb800d013e)) (q (w 0x22c400e8af2817f 0x7611e83f100d6 0x27c41c80bf105e 0x157c04887f70352) (w 0x2fe0008831001a 0x9400b8c090135 0x231c1c081df03d2 0x175c0008cb3197e))) (q (q (w 0x18840d6409b8c42 0x18417187f681bb 0x37e16c80dd0f0a 0x171c06f82910049) (w 0x138c4bb882e804b 0x1aa446684b5004a 0x9606f85c704de 0x11c44bf81e3105d)) (q (w 0x1aa446680250a52 0x37c3d585c704de 0xc0c0f18b06804b 0x9406e86210f56) (w 0x2cd40c540e38bae 0x774355882114da 0x25fc1ba8707052e 0x7cc23880e3105e)))) (q (q (q (w 0x3741818adb160e 0x2024419830d004a 0x175c00088310f56 0x1fda012c0df0c42) (w 0x2fc3a3802500c2 0x1863978602804b 0x32a05fc747017d 0x1fdc05f88331012)) (q (w 0x441888390122 0x2fc04881bb004a 0x2463a3800c804b 0x157c4d289a70de5) (w 0x15ac00640bf8b22 0x37e000883081bb 0x38e27484ef002d 0x2972076c4ab0fe1))) (q (q (w 0x189c0ab40ff89e6 0x4262788ba8820f 0x2542085c0011871 0x157c0ff41158002) (w 0x46e31181288233 0x20203bc16300ed 0x77c0e540818016 0x486123800c823f)) (q (w 0x32091c1930019 0x75c00641298486 0x1be037800c8273 0x32036c06d0019) (w 0x7040de400d83b2 0x1c60e080708287 0x720a2c1c10845 0x2654048401d8ac6)))))) (q (q (q (q (q (w 0x48403780a48293 0x4422414d80f2 0x30cc46e8ba682ab 0x9a0abc2e3047a) (w 0xd5437489491476 0x9e49a872b00d6 0x12605280490141 0x310a050c0010ff5)) (q (w 0x1acc0accc0b0952 0x586200800100e6 0x56620084ef02b1 0x16e206dc0db0159) (w 0x1c40d4869b0146 0x2416c8321063e 0xac3fc86290c3a 0x39441d87870696))) (q (q (w 0x336c08583d900a6 0x421084011586 0xd2c07f402b930e 0x36c4c3802b01f6) (w 0x1cc3d781591586 0xae0b084010002 0x1e1c1718c410121 0x20ec1a581ed01f6)) (q (w 0xd8c0cc898702c2 0x142548c0b10d6 0x100400080730056 0x36e1ff87f880e3) (w 0x51a015c02b00e2 0x2d2c5af40718802 0x11241a780be81ff 0x10045d880fd096a)))) (q (q (q (w 0x3f611e8b14817f 0x2ca207fc40101fd 0x48403d814780da 0xb9c2ce860282b3) (w 0x5ae00387f482c3 0x4ce26f87770265 0x16240ce834914ad 0x5c64ca884882db)) (q (w 0x301c30e83d90265 0x4ce26f8401089e 0x226a0bac4e3002d 0x5de0018a6d0c82) (w 0x16f45d98b3f0889 0x5a0bcc61b0c3a 0x124051807d0116 0xfec1fc80168093))) (q (q (w 0x2104357878680fb 0x10d460480168117 0x2c31285d70912 0x8341d683fc8147) (w 0x5f603d80a50992 0x58c03d81210149 0x112c1a781c6814b 0x1614387418181ca)) (q (w 0xbac1778690830f 0x74c00b418b84de 0x10442ba4137826e 0x63e1f8897f01b2) (w 0x1fc08186770321 0x8f45d3407f9426 0x2b6c09088948207 0x186c30b808f07a6))))) (q (q (q (q (w 0x7b20c9c00b12a2 0x7b2036c06d00de 0x15c1b5406f81f6 0x319c416405780a6) (w 0x175c60480e281f7 0x2aca0cbc5290c42 0xf120cec6bf0d42 0x65a0cfc7070e22)) (q (w 0x11c37d41978016 0x11e1f184c30a06 0x67c36086bf03b5 0x38a0cfcbc10916) (w 0x68645285290b0a 0x22f20d6c00b105a 0x67e1f8819f0972 0xe9417283f100c1))) (q (q (w 0x178c4028827033e 0x6b45158183024a 0x67e2e6800108e2 0x35e1f880d70a05) (w 0xd3c38382a516bd 0x35e1f880d70a06 0x2f419d84b508a2 0x67c2cb813f15ca)) (q (w 0x60a0cfc00b08e2 0x157442541af8aba 0x1afc35581768367 0x2114383806305ca) (w 0xfc42ae850315fe 0x2f401c81b3096a 0x11445728311029e 0x67c2ad81af0b2e)))) (q (q (q (w 0x2c23885cd0002 0x85405886bc8073 0x53e0758c1e8163 0x38c034858b0275) (w 0x229429488b70c42 0x1dfa034c00b0002 0x38e51587650542 0x11c403480fb0b9a)) (q (w 0x4ee0008039061a 0x3860af80e101fd 0x16615080590429 0x11445728b9501c1) (w 0x409d80e18802 0x35a01cc4710072 0x2f42e588490aba 0x114457284b50676))) (q (q (w 0x42388597027e 0xe42e584650016 0x35e2e584648073 0x305a07fc2570e0d) (w 0x165c57284b5017a 0x57e005813b87e2 0x20ea070c00101c1 0xc340a241778582)) (q (w 0x20f40e1814e833f 0xc5c3d287871086 0x65c25a845101ba 0x6be0058597027e) (w 0x114c0d9c0dd0f49 0x1b040cf81af1046 0xe423885e30706 0x6c08a419f824a))))))) (q (q (q (q (q (q (w 0x41c26f8515079e 0x67c3f241af8c4e 0xc40be419f8072 0x51c089806d03da) (w 0x77c0b1836f0282 0x2c03d8121059e 0x1b62e6819e8063 0x7c456d808d01a1)) (q (w 0x2c0b189bf027a 0x114c00081ae811b 0x384071882c81a3 0x418687e100d2) (w 0x6cc3f040e38b96 0x11c42e680e28227 0x200201cc06d0072 0x1b63fa87f908f6))) (q (q (w 0xc5c3be83f11315 0x165c00087f90ff6 0x38e0058471027e 0x384071862d0961) (w 0x38e01c8471027e 0x7da09ec12918ad 0x1d244b58b6f0432 0xbec4f3857b0656)) (q (w 0xb1c5bb81650bf6 0x199a0a0c00b0abe 0x31c408684c30e2a 0x1d94608848108ee) (w 0x5f603583f1100a 0x5f40a0898b0f05 0x60c515855f07e2 0x18b42f1800108e2)))) (q (q (q (w 0xe407186a30b9a 0xe407186a30012 0x1862c880608283 0x38e07181410a55) (w 0x4ea0a0c0390d19 0x1f9409dc00b08e2 0x38c0a0800901c6 0x212423d88248283)) (q (w 0x6a4534810482fb 0x38c0a080d6820b 0x200c0cb806881c7 0x4fc25880e080d3) (w 0x65e00581a08283 0x279c55182d906d1 0xb1c3a9816f13f2 0x5be035846f0016))) (q (q (w 0x7a40b781a91095 0x65c07d8b7703be 0x33c005800108e2 0x11c40348141035a) (w 0x3ee01c85e3116a 0x11c407d800900d1 0x13a410340698072 0x200c0368597027e)) (q (w 0x20b2036c00b08e2 0x12d457f40fb8b26 0xbfc0b28b86827f 0x39407587830283) (w 0x141a09fc13f01ea 0x5be25a8ae301d6 0x67e1a983590645 0x1b4c2c786ab0d1d))))) (q (q (q (q (w 0x5bc0cf89cd0886 0x11d403583f1027e 0x214415882708fe 0x4fe0be81a901f6) (w 0x3ac55581410f19 0x11ec03580f501ca 0x3ec042813f019e 0x18a4001817d0352)) (q (w 0x24000813b01f6 0x38c01c806900da 0x114401580e080d3 0x16f402b844c80db) (w 0x10dc27982ff0e4e 0x39407587871186 0x20ec0d4806b01ea 0x1da400480cf0002))) (q (q (w 0x1f840368823090a 0x1a43fc8843032e 0x15e01c847101c6 0x1a626b84dd037d) (w 0x15c22984f90225 0x6c183406d8b96 0x14d40c489ea810b 0x17cc1d482950b76)) (q (w 0x1ac2c2851f02fe 0x21426e80170096 0x1ef400084530c62 0x5fa025c0e11822) (w 0x5c0258173058e 0x43de808509ba 0x1b42d2863108a6 0x1a8a025c05708e2)))) (q (q (q (w 0x16cc086408581c2 0x1fd42f980cf0af6 0x164422985970036 0x34440180010ff6) (w 0x1a8a00dc00b0f7a 0x157c1fa801b00d2 0x1a7c03280010ff6 0x22ac042809d0e86)) (q (w 0x172c22984f90fc2 0x15c01c806d0096 0x18c40e401b88e2 0x674086803f01ce) (w 0x26d435f83f101f2 0x1e6a01cc97f0e0e 0x434108827f0156 0x13c093831b01f2))) (q (q (w 0xfe15080c7062a 0x1af456f88cd1525 0x11b418a897b140a 0x2c0f8404b85ca) (w 0x15e005899a809f 0x296a032c00b12b9 0x2c476406d8016 0x276005838e810b)) (q (w 0x4aa055c00b0235 0x2c65d40e18016 0x3ee005836e81c7 0x279a089c00b07a1) (w 0x2c056411b8016 0x49e0058ada815b 0x4a095c00b0a51 0x19940ad400b8016)))))) (q (q (q (q (q (w 0x4e2b185910352 0x47401680451885 0x24351402d8802 0x19c401f413b88a2) (w 0x209c065413f8d42 0x11440008825100a 0x4ec48a87c90b9a 0x114406b413b88a2)) (q (w 0x271416481048283 0x25fc38387010d56 0x440288250ac6 0x8b40d38664820b) (w 0x12e42c141198232 0x13f43b785af067a 0x1bf438c85750a36 0x4120adc3f10d96))) (q (q (w 0x104a0b7c4510b9a 0x5bc295417392a6 0x4ec48a845308a2 0x1fd209dc4510036) (w 0x209c40280090072 0x5f62c3812682df 0x17340b7417f8102 0x161c04041898036)) (q (w 0x29cc27981270016 0x62622881888103 0x2a3a051c0010145 0x24f418a858f052a) (w 0xb2465f84ef05b2 0x1c1c38080ed0d7e 0x28c3fa897f035a 0x20942ae85fd0c42)))) (q (q (q (w 0x33c37683f10002 0x114400d81891822 0x2043c340a38276 0x66c310882306b6) (w 0x114c228842d0012 0x114405188231876 0x1e0a040c13b08a6 0x42e6882503fa)) (q (w 0x62622880a38d5e 0x25fc06c823d01fd 0x173403588250fea 0x282a07fc0010ac6) (w 0x1c1c2c786bf11de 0x3fa0cdc50516a2 0x14ac0a084510312 0x1144229813b0102))) (q (q (w 0x2f401c40818036 0xfc3b5840111e2 0xfc44da88110d7e 0x25fc38386a10ce2) (w 0x175201fc001108a 0x506319813b81ba 0x1fec2e68825007e 0x275a01fc4f90002)) (q (w 0x4741a7804516e2 0x1bfc072893516be 0x10041f8897f01f2 0x1dca022c01b02de) (w 0x3e6001875f0196 0x260441680cb0fe9 0x182065c00301f2 0x15bc42887fd05ca))))) (q (q (q (q (w 0x1162ae804480c3 0x11405e80c70195 0xfc1f8855d00c2 0x1734004801b0102) (w 0x2427c80810282 0x204310813a807f 0xc01c4045807e 0x275c1a7886a8073)) (q (w 0x2f4213833b176a 0x1bfc49a8be50072 0x1574200868d12fe 0x35c00080090e8a) (w 0x20401f80730036 0x27201cc0450002 0x10043f7403f8212 0x186082882c808b))) (q (q (w 0x7ac03080cf0369 0x1c6310807080c3 0x1cc03880a301fd 0x1c2030c00100c2) (w 0x33c376409d80e6 0xe40f58061036a 0x1e1a00dc0810036 0x2e2c59880e5005a)) (q (w 0x210c1728ba10d56 0x4ec3d288a91076 0x404e800101ba 0x3743d2852a805b) (w 0x1f94040801b005a 0x26043b4402d8036 0x54201cc0bd018e 0x6a439080f507ca)))) (q (q (q (w 0x20ec200862d0baa 0x1fe201cc0390002 0x20ec421803903ca 0x1a405640398002) (w 0x1c2c030c46b093a 0x5a01cc4010072 0x1a626e80690936 0x6c04080390fc9)) (q (w 0x5aa01cc02d00d6 0x14ac0a2830d0b9a 0x1f9400d802d0072 0x1c429540398036) (w 0xe43f2800100e6 0x4da00dc01b0102 0x189c0bc81450642 0x6c000807309be))) (q (q (w 0x6e040802d0072 0x1fea016c0010e89 0x2d4a01cc0010012 0xf242bc8c1d1776) (w 0x12040748a3d00c6 0xd541f880c7193e 0x206327831a80e3 0xff2051c0e3197d)) (q (w 0x48c2648037068e 0xde090814d00f2 0x1e63b58c510ee5 0x1d3c3a98c510e99) (w 0x31443fd40cb8e96 0x33c25f8058819f 0x35e0798c9e80b3 0x16603c80591096))))))))) (q (q (q (q (q (q (q (w 0x210c3fc80411075 0x400d802500b2 0x1afc4da813e80b3 0x172c22f40e38e0e) (w 0x153c00d86d10002 0x1c1c4da86ac81d3 0x9425f83f10a06 0x6c01280790036)) (q (w 0xec02c40798002 0x9400080791096 0x38c4bf403b8036 0x35c41d405980e2) (w 0x6c01280718002 0x3a401dc03b0ed2 0x200a01dc03b0fca 0x24045b94079819e))) (q (q (w 0x21ec4da82d90e0e 0x175c07986ad018e 0x26c3c440cf87e2 0x3cc43d80f705b2) (w 0x33c00087fb018e 0xec00d802501ae 0x1bec3ea812a819f 0xd5412d8b75096a)) (q (w 0x1dac074c0f301c7 0x33c00d80250002 0x12d4285403b8076 0xec0388768819f) (w 0x1b4201dc01b004a 0x1ac51e40718036 0xd542ae80c70012 0x213402c40c787e2)))) (q (q (q (w 0x172c2ae83f11032 0x1c401680c70d1a 0x172c3b8402d8076 0xb601d802d00b3) (w 0xb6016803b0fc9 0xee00d80250da1 0x5ac22a88ab0275 0x13e43f0803b03a2)) (q (w 0x540a24071805a 0xec0e8816b00e2 0x172c01684f90fc2 0x6c01287e48077) (w 0x26c425407189f2 0x7543c482d905ca 0x418680f301ee 0x1c427c87e101ae))) (q (q (w 0xee2e5802d0076 0x6c02c80150fd9 0x37445f8772802b 0x43b587670082) (w 0x13e43f087ed08aa 0x9c35c8a6480b3 0x1d843d28a51052a 0x1d7c11e84550c56)) (q (w 0x164000876b0abe 0x13e43f081d10fda 0x543af801b0ece 0x562e5803b005a) (w 0x1fe2012c025106d 0x94000800900f2 0x1fe40748800804f 0x9401c80270012))))) (q (q (q (q (w 0x46c06540098036 0x3cc1cb852505b2 0x212c3c484bf02ca 0x12ac3168b670662) (w 0x20ec42483f1058e 0x6c01280150002 0x265401240278012 0x9e01380090036)) (q (w 0xd5455b8b490d91 0xfc4255812b096a 0x1fe43fd880100f2 0x540008563004e) (w 0x9e004801b004a 0xb600083430319 0xf447a80a301d9 0x208c3fa862d005a))) (q (q (w 0x5400480271056 0x2600d802503a2 0x76c5408a330c81 0x1bec35f89b510da) (w 0x12fc07885030e0e 0x24343c4402787e2 0x1afc18a82d90136 0xa5425a85030e0e)) (q (w 0x9c42588b70256 0x2114408830d07e2 0x20ec42484ab0002 0xe6020802d8002) (w 0x22416c81130c99 0x2f406a887b0092 0x58c09c85d30b4e 0x212018c4ab0062)))) (q (q (q (w 0x3201dc12900ca 0xc6255803b0062 0x4a407d80bd0585 0x3201dc0f30956) (w 0x32c018803b0b9e 0xa402d806710ca 0x24a43c781a3096a 0x13b4438825b01c6)) (q (w 0xe40e8800101e6 0x24016855d06aa 0xfc400a801b004a 0xa616c809a801b) (w 0x24343c381270135 0x188445b8763052a 0x12ac01c800d1086 0x9400a8009061a))) (q (q (w 0xebc024400d8036 0x1dc094813d0c3a 0x6ac060806d024e 0xea4214403182c6) (w 0x13240a3801701aa 0xc403d80a50242 0x6ac0c985bd0bbe 0xebc113401782c6)) (q (w 0x13c094813d0092 0x2240b181270de2 0x232018c16302b2 0x404215802f006e) (w 0x3540b1878103da 0x1d4400b80310ba2 0x12d402d80670356 0x96c494878d0346)))))) (q (q (q (q (q (w 0x407984ed10e2 0xfc42ae8355061a 0x240168c5110aa 0x1f8400a801b004a) (w 0x4c42644017801a 0x58c16c822902ba 0x226c19784f5011e 0x275c32086430f1a)) (q (w 0xb243a88a3b10d2 0x19c35f886d126a 0x1c0402d805f00c6 0xefc38386fb0dfe) (w 0x6dc4bf89390042 0x314442a801708e2 0x21343f083550aba 0x54016800d1032))) (q (q (w 0x36004801b004a 0x22dc0958295019d 0x211440880271096 0x2a5200bc4ab0002) (w 0x5400b802186aa 0x24006801b004a 0x5c0108848802f 0x3400d80250002)) (q (w 0x43ae40178012 0x3400b801b004a 0x242c0148782801b 0xc3445b8295029e) (w 0x32fc0bf8782802f 0x5c23880ed18f6 0x544a0803d0c42 0x7444158001031a)))) (q (q (q (w 0x208c004801b004a 0x6c01281d1001a 0x4d44d1814a8013 0x18ac25287130e42) (w 0x2cc1858bfd08aa 0x5d2006c0150012 0xf4083812b030e 0x5dc252816b0082)) (q (w 0x2cc00a800109f2 0x940e8800d0012 0x20aa004c5cb0036 0x5dc3b5400d82d6) (w 0x3441140159092 0x6e23f884e802f 0x242010c3d700d1 0x1143f040278012))) (q (q (w 0x9c00088490ac2 0x2542ab402988a2 0x27dc0be88d4805b 0xc6000809c805f) (w 0x2bba01bc06104d1 0x6a457989af13a2 0xfc42b1823d00d6 0x1ac11e80928073)) (q (w 0xdc42187f91076 0x11440188563057a 0xffc01380290002 0x40b840298012) (w 0xc60138029004a 0x2418580550e25 0x9c01a875c806f 0xdc01480250002))))) (q (q (q (q (w 0x240a440358062 0x10601480250077 0x231c64a830101c1 0xcc42838789096a) (w 0x175c1f880f3004e 0xd4020884b1076 0x40128031006e 0xffa014c0090052)) (q (w 0xaa432240318012 0xde03e80b6806b 0x312a016c0090059 0x584530831507d2) (w 0x26d444e86bd0e0e 0x10602386610cd2 0x24b2022c0c50095 0x1fa010c44f0042))) (q (q (w 0x104501810d17da 0x1ac00181a90ac2 0x87a020c00905ca 0x1bc1574047847a) (w 0xfc0db4049817e 0x2420080050176 0x1042b882dc807f 0x43c3c440418ac2)) (q (w 0x1004002803f08e2 0x120c02240058012 0x143b58a530162 0x162f1804102aa) (w 0x15243b4803f0f0d 0x1441d81a9006a 0x9c001800100d6 0x160148451005a)))) (q (q (q (w 0xb946458c4114a5 0x6401080e50bc6 0x9c0008029000a 0x100401c40058012) (w 0x4bc05e854c806b 0x210c015823d00e6 0x42f181a9006a 0x20ea015c4510802)) (q (w 0xac2b180358fde 0xae00084510802 0xb643c786270265 0xe600080fd02ae) (w 0x27cc0b4811f00ad 0x4cc2ea80af001e 0x14c00c84510c4e 0x42c21083d90002))) (q (q (w 0xe442540198012 0x50c0f680a90032 0x1a40728bb1015a 0x1401580b90042) (w 0x178c2288027005a 0x1618680010052 0x2bbc0118359014d 0xfc406c89af032a)) (q (w 0x8f4014840f00d6 0x2400088310abe 0x1e1421887668057 0x21d435d8a23008e) (w 0x20bc4b486830d0e 0x8f42af88390056 0xa401381a9013e 0x400288310006))))))) (q (q (q (q (q (q (w 0xae1ff87f6800b 0x114401f83ff0ef9 0x1243c340398012 0xaf42c8833705e6) (w 0x114401684010352 0x100401a80010ac6 0xd622880010ac6 0x16443be82f3066d)) (q (w 0x8405081170352 0x1144016803507fe 0xe201ac0090ac6 0x12d42b3403983fa) (w 0x42c22e812f017a 0x57c238803908d2 0xb420085e309f2 0x36a01cc02908a2))) (q (q (w 0x50c00c403f8012 0x200c5d880ad022e 0xffc05c80690042 0xb400080290bc6) (w 0x1fea00cc00908a2 0xfc01c802187fe 0x9c00080350032 0x140158009000a)) (q (w 0x10fc01b40058012 0x12d43b5874f0332 0x20ec61283a106a2 0x26cc0798001132a) (w 0x6600482e50052 0x26cc00c84550eb9 0x9c002800105ca 0xae01d80048033)))) (q (q (q (w 0x13ec00d81cd0101 0x2bbc57985e5034a 0x1e841f88395040a 0x3cc001856300d6) (w 0x9c11e8155000a 0x1e2200dc0290056 0xe84272876b0862 0x3cc00d883b00d6)) (q (w 0x8f400c884b000a 0xa4000802b004e 0x40158020800b 0x62a002c009000a) (w 0x6c40c881f50cf2 0x199c06688750d0e 0x2a5c61e8aef0cc2 0x15840d4806b01d6))) (q (q (w 0x11c40cd40198012 0x45200dc621032e 0xa627981091766 0x23345368abf00b9) (w 0x1af443a889d1432 0x132c45d86b50d72 0x92015c23d05ca 0x20942e4802583a2)) (q (w 0x3bc0ca80a6805b 0x740118aef1056 0x20b41f880d900d6 0x7940d4823d0ac6) (w 0x1c1c0c7401d8012 0x310403580d30da6 0x9c2b1801d047a 0x212a00ec0050006))))) (q (q (q (q (w 0x158c11e802b0036 0x17244248025004e 0x740aa882507e2 0x6e0008003000a) (w 0x2400283ff0fe9 0x8e01887fa803b 0x11cc23c817b066d 0xd0407389e8804b)) (q (w 0x444140402b82e6 0x1ac434a866d0562 0x33406181850c76 0x56c09684b90056) (w 0xd4c1ac8235004a 0x110c4c581190026 0x6a43fe83f100d6 0x4941ff80090b22))) (q (q (w 0x1724004801d0ac6 0x4e0008023003a 0x1d7c064847d0369 0x7400983ff0047) (w 0x8cc01740138012 0x2440188b51002 0x64553877d0b92 0x743fe89950fee)) (q (w 0x4e01881250026 0x7400980310045 0x400180270042 0x2aa009c0090036) (w 0x2407040198012 0x6e000883a8013 0x762e489951041 0x4c01381e50035)))) (q (q (q (w 0x132a00dc013007e 0x54064806b159a 0x1411e81e5104a 0x1c4200ac0270026) (w 0x1d7c0648541136e 0x6a422984e1016a 0x1df2010c00700d6 0x157c035802110ee)) (q (w 0x1c3fd81a90b22 0x1400a80170fc2 0x1e00d80270026 0x1a00ac0e70ad9) (w 0x79404140078002 0x5e0038027000a 0x1a010c0310fe9 0x1400b80210b92))) (q (q (w 0x37c0f281e0800f 0x340f2818c802f 0x5c00083db03a2 0x1400d8007004e) (w 0x344ca8042801b 0x140138001002e 0x6e40814007800e 0x40c50d8152801b)) (q (w 0x40ab883a802f 0x4c01f8013004e 0x195c04380748037 0x2641a9833d0ca6) (w 0x268404b8a370c76 0x157c3a68aa907ea 0x30ea010c06b047a 0x840b189bf0012)))))) (q (q (q (q (w 0x49400180e501de 0x1e1c27989ab0cb6 0x5400388430036 0x157c4b486890cd2) (w 0x8f4000883b0352 0x14411806b0ff2 0x1a0c4a680270026 0x20ec2af81a912d2)) (q (w 0x4c3fc823d0002 0x2c61d4003804e 0x13cc00288230006 0x1c421801b0f0e) (w 0x172404540038026 0x208c421801b0006 0xe0038013000a 0xc6407e81810d69))) (q (q (w 0x5b40f64009847a 0x2a409380330966 0x212a005c0190052 0xc3a00ac00102ae) (w 0x144168013016a 0x200c00a878f09c2 0x1c01384530062 0x31cc2a640158006)) (q (w 0x200c0d4823d002a 0x1c002882d1096 0x5601880270002 0x59c00480170f11) (w 0x4026806b03a6 0x137c068862708a6 0x6a4075869a8013 0x29c200dc1830f06)))) (q (q (q (w 0x1ac11e854d15ce 0x14400f87888043 0x6c03580210352 0xb64004823d0002) (w 0x54600855b0022 0x2c00280270006 0x401380050012 0x344083862708a6)) (q (w 0x4416c855b09be 0x2600a80031802 0x3a005c06b1405 0x394520844b0b7a) (w 0x243fd81a90016 0x300426f801105b2 0x114c01880150c4e 0xe00080270006))) (q (q (w 0xc00980050739 0xf4187882c8013 0xc0038013000a 0x344ca8784800f) (w 0x1ac00b400b8352 0x1f82005c00b0f12 0xc0058019003a 0x1c00280270002)) (q (w 0x1f8402180130012 0x4c002800b0032 0x9c00480070006 0x26540f040078002) (w 0x1c0008005005a 0x270006 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u121 Z2093 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z296 u69 69),(R (R Z1470 u25 25) u61 61),Z2344,Z3506⟩,⟨(R (R Z562 u76 76) u91 91),Z1595,(R (R Z2459 u16 16) u64 64),Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1844 36) u44 44),(R u56 Z2769 56),Z3968⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),Z2158,(R u124 Z3291 124)⟩,⟨Z403,Z1512,Z2369,Z3570⟩,⟨(R Z669 u69 69),(R u92 Z1638 92),(R u121 (R u114 Z2516 114) 121),Z3831⟩,⟨Z930,(R u37 Z1910 37),Z2850,Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4139,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1202 56),Z2211,Z3325⟩,⟨(R u12 Z462 12),Z1539,Z2389,Z3620⟩,⟨Z721,(R u36 Z1727 36),(R (R Z2616 u49 49) u59 59),Z3901⟩,⟨Z989,(R u37 Z1959 37),(R u121 Z2942 121),Z4016⟩⟩,⟨⟨(R u12 Z155 12),(R u92 Z1325 92),(R u101 Z2310 101),Z3432⟩,⟨(R Z506 u76 76),(R u27 Z1558 27),Z2415,Z3707⟩,⟨Z776,Z1808,(R u36 Z2657 36),Z3947⟩,⟨(R u85 Z1061 85),Z2011,Z3155,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u121 Z2106 121),(R (R Z3237 u59 59) u61 61)⟩,⟨Z331,(R u85 Z1484 85),Z2353,Z3514⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1602 u91 91),Z2464,Z3784⟩,⟨Z883,(R u101 Z1890 101),(R u114 Z2798 114),Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R Z2168 u122 122),(R u124 Z3297 124)⟩,⟨(R u1 Z411 1),Z1516,Z2373,Z3578⟩,⟨(R Z697 u16 16),(R u92 Z1650 92),(R u114 Z2580 114),Z3868⟩,⟨(R u27 Z945 27),(R u101 Z1932 101),(R Z2856 u120 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1222,(R Z2220 u123 123),Z3333⟩,⟨(R u12 Z472 12),Z1543,Z2394,Z3652⟩,⟨(R Z747 u16 16),(R u114 Z1757 114),Z2630,Z3907⟩,⟨(R Z1014 u28 28),(R u37 Z1971 37),(R u58 (R u57 Z2952 57) 58),Z4021⟩⟩,⟨⟨(R u36 Z160 36),(R u27 Z1358 27),(R u101 Z2317 101),Z3437⟩,⟨(R u12 Z516 12),Z1563,Z2420,Z3719⟩,⟨Z811,(R Z1813 u100 100),(R u124 Z2682 124),Z3952⟩,⟨(R u85 Z1066 85),(R u36 Z2022 36),Z3186,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),Z2135,Z3246⟩,⟨Z346,(R u85 Z1493 85),Z2358,Z3521⟩,⟨(R Z640 u5 5),(R (R Z1627 u16 16) u28 28),Z2476,Z3792⟩,⟨(R Z908 u50 50),(R u101 Z1895 101),(R u56 Z2811 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 Z1191 56),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u124 Z3309 124)⟩,⟨(R u65 Z440 65),Z1526,Z2379,Z3603⟩,⟨Z706,(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2589 114) u122 122),Z3881⟩,⟨(R u27 Z956 27),(R u101 Z1936 101),(R (R u56 Z2881 56) u64 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1280 121),(R u124 Z2252 124),Z3341⟩,⟨Z484,Z1547,Z2401,Z3658⟩,⟨Z754,(R u36 Z1770 36),(R Z2641 u123 123),Z3916⟩,⟨(R u92 Z1023 92),(R u101 Z1986 101),(R u124 (R u92 Z3097 92) 124),Z4027⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2329,Z3458⟩,⟨(R u12 Z521 12),(R u27 Z1571 27),Z2426,Z3742⟩,⟨Z818,(R u36 Z1828 36),(R u37 (R u21 Z2716 21) 37),Z3959⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2028 36) 56),Z3198,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4099,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1158 85),Z2147,(R Z3259 u123 123)⟩,⟨(R Z379 u16 16),Z1503,Z2365,Z3563⟩,⟨Z651,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2484,Z3827⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),(R u56 Z2815 56),Z3987⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R u56 Z1197 56),(R (R Z2196 u41 41) u59 59),Z3319⟩,⟨(R u65 Z450 65),Z1532,Z2385,Z3616⟩,⟨Z713,(R u101 (R u65 Z1704 65) 101),Z2594,Z3886⟩,⟨Z981,(R u101 Z1940 101),(R (R u56 Z2885 56) u64 64),Z4008⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1309 u25 25) u28 28),Z2276,Z3395⟩,⟨Z502,Z1553,Z2411,Z3668⟩,⟨Z772,(R u36 Z1775 36),(R Z2646 u123 123),Z3942⟩,⟨Z1038,(R u101 Z1996 101),(R u121 Z3137 121),Z4033⟩⟩,⟨⟨Z285,(R u124 (R u92 Z1438 92) 124),Z2340,Z3491⟩,⟨(R u27 Z532 27),Z1583,Z2435,Z3756⟩,⟨(R Z826 u76 76),(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2746 85) 101),Z3963⟩,⟨(R u21 Z1080 21),Z2046,(R Z3209 u122 122),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4078,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),(R u121 Z2096 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z298 u69 69),(R u85 Z1475 85),Z2345,Z3508⟩,⟨(R u12 Z567 12),Z1599,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),(R Z2778 u50 50),Z3970⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R Z2164 u122 122),Z3293⟩,⟨Z404,Z1513,Z2370,Z3572⟩,⟨(R Z670 u69 69),(R u92 Z1643 92),(R u114 Z2574 114),Z3832⟩,⟨Z936,(R u37 Z1911 37),Z2851,Z3992⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4140,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1214,Z2214,Z3327⟩,⟨(R u12 Z463 12),Z1540,Z2390,Z3635⟩,⟨Z722,(R Z1737 u50 50),(R (R Z2618 u49 49) u59 59),Z3903⟩,⟨Z999,(R u37 Z1960 37),(R u121 Z2943 121),Z4017⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u92 Z1326 92),(R u101 Z2311 101),Z3433⟩,⟨(R Z507 u76 76),(R u27 Z1559 27),Z2416,Z3708⟩,⟨Z805,Z1809,(R u56 (R u36 Z2666 36) 56),Z3948⟩,⟨(R u85 Z1062 85),(R u36 Z2016 36),Z3158,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3239⟩,⟨Z333,(R u85 Z1487 85),Z2354,Z3515⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1604 u91 91),Z2466,Z3787⟩,⟨Z894,(R u101 Z1891 101),Z2799,Z3976⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,(R Z2169 u122 122),(R u124 Z3302 124)⟩,⟨(R u1 Z417 1),Z1517,Z2374,Z3579⟩,⟨Z698,Z1656,(R u114 Z2583 114),Z3874⟩,⟨Z946,(R u101 Z1933 101),(R u56 Z2866 56),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1230 u120 120),(R Z2221 u123 123),Z3335⟩,⟨(R u12 Z473 12),Z1544,Z2395,Z3653⟩,⟨(R Z749 u16 16),(R u114 Z1758 114),Z2633,Z3908⟩,⟨(R Z1015 u28 28),(R u37 Z1972 37),(R u58 (R u57 Z2953 57) 58),Z4023⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R u101 Z2320 101),Z3439⟩,⟨(R u27 (R u12 Z518 12) 27),(R u27 Z1565 27),Z2421,Z3721⟩,⟨Z812,(R Z1814 u100 100),(R u124 (R u114 Z2688 114) 124),Z3954⟩,⟨(R u85 Z1068 85),(R u56 (R u36 Z2023 36) 56),Z3187,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R (R Z2139 u41 41) u44 44),Z3252⟩,⟨(R Z352 u69 69),Z1496,Z2359,Z3522⟩,⟨Z645,(R (R Z1628 u28 28) u64 64),Z2477,Z3816⟩,⟨Z921,(R u101 Z1896 101),(R u56 Z2812 56),Z3982⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4127,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1193,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3314 u120 120)⟩,⟨(R u65 Z443 65),Z1527,Z2380,Z3613⟩,⟨Z707,(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2591 114) u122 122),Z3883⟩,⟨Z959,(R u101 Z1937 101),(R u56 Z2882 56),Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u91 91),(R u124 Z2255 124),Z3375⟩,⟨Z491,Z1548,Z2402,Z3660⟩,⟨Z755,(R u36 Z1771 36),(R Z2642 u123 123),Z3917⟩,⟨(R u92 Z1026 92),(R u101 Z1987 101),(R u124 (R u92 Z3098 92) 124),Z4028⟩⟩,⟨⟨(R Z268 u5 5),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2330,Z3465⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1572 27),Z2427,Z3746⟩,⟨Z819,(R u36 Z1831 36),(R u101 (R u85 Z2736 85) 101),Z3960⟩,⟨Z1076,(R u36 Z2029 36),(R Z3205 u122 122),Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,Z4100,Z35,Z35⟩,(R u85 Z1159 85),Z2148,(R Z3260 u123 123)⟩,⟨Z400,Z1504,Z2366,Z3564⟩,⟨(R Z665 u69 69),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2485,Z3828⟩,⟨(R u114 Z927 114),Z1905,Z2823,Z3988⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1199,Z2198,Z3321⟩,⟨Z455,Z1533,Z2386,Z3617⟩,⟨Z718,Z1712,Z2604,Z3896⟩,⟨(R Z983 u91 91),(R u101 Z1941 101),(R u121 Z2939 121),Z4013⟩⟩,⟨⟨Z141,(R u92 Z1315 92),(R u37 Z2278 37),Z3397⟩,⟨Z503,(R u27 Z1554 27),Z2412,Z3670⟩,⟨Z773,Z1782,Z2647,Z3943⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),(R u121 Z3138 121),Z4035⟩⟩,⟨⟨Z287,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2341,Z3500⟩,⟨Z551,Z1587,Z2437,Z3758⟩,⟨Z830,(R u36 Z1841 36),Z2753,Z3964⟩,⟨(R u21 Z1085 21),Z2052,(R Z3210 u122 122),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u121 Z2100 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z300,(R u85 Z1478 85),Z2348,Z3510⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z1600 u91 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u114 Z2796 114),Z3971⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1171 85),(R Z2166 u122 122),Z3294⟩,⟨Z405,Z1514,Z2371,Z3575⟩,⟨Z671,(R u92 Z1644 92),(R u114 Z2577 114),Z3854⟩,⟨(R u27 Z941 27),(R u37 Z1913 37),Z2852,Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1216,(R Z2217 u123 123),Z3328⟩,⟨(R u12 Z470 12),Z1541,Z2391,Z3641⟩,⟨Z723,(R u114 Z1755 114),(R Z2619 u59 59),Z3904⟩,⟨(R Z1011 u28 28),(R u37 Z1961 37),(R u121 Z2944 121),Z4019⟩⟩,⟨⟨(R u12 Z158 12),(R u92 Z1328 92),(R u101 Z2313 101),Z3434⟩,⟨Z512,(R u27 Z1560 27),Z2417,Z3715⟩,⟨Z806,Z1810,(R u124 (R u114 Z2675 114) 124),Z3950⟩,⟨(R u85 Z1064 85),(R u56 (R u36 Z2017 36) 56),Z3178,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,Z2112,Z3240⟩,⟨Z334,(R u85 Z1488 85),Z2355,Z3517⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1606,Z2474,Z3789⟩,⟨Z897,(R u101 Z1892 101),(R Z2803 u120 120),Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1189 56),Z2170,(R u124 Z3303 124)⟩,⟨(R u65 Z434 65),Z1519,Z2375,Z3591⟩,⟨Z700,Z1659,(R u114 Z2586 114),Z3875⟩,⟨(R u27 Z953 27),(R u101 Z1934 101),(R u56 Z2878 56),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),(R Z2222 u123 123),Z3337⟩,⟨(R u12 Z474 12),Z1545,Z2398,Z3654⟩,⟨Z751,(R Z1760 u100 100),Z2636,Z3909⟩,⟨(R u92 Z1017 92),Z1983,(R u58 (R u57 Z2956 57) 58),Z4024⟩⟩,⟨⟨Z173,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u101 Z2322 101),Z3445⟩,⟨(R u12 Z519 12),(R u27 Z1566 27),Z2424,Z3722⟩,⟨Z813,(R u36 Z1822 36),Z2700,Z3955⟩,⟨(R u85 Z1069 85),(R u56 Z2025 56),Z3192,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),Z2144,Z3257⟩,⟨Z372,Z1500,Z2361,Z3524⟩,⟨Z647,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2482,Z3823⟩,⟨(R u114 Z922 114),(R u101 Z1898 101),(R u56 Z2813 56),Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1195 56),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3317⟩,⟨(R u65 Z446 65),Z1529,Z2382,Z3614⟩,⟨Z709,(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2592 114) u122 122),Z3884⟩,⟨Z969,(R u101 Z1938 101),(R (R u56 Z2883 56) u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u124 Z2261 124),Z3378⟩,⟨Z492,Z1550,Z2404,Z3665⟩,⟨Z756,(R u36 Z1773 36),(R Z2644 u123 123),Z3940⟩,⟨(R u92 Z1030 92),(R u101 Z1988 101),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4029⟩⟩,⟨⟨(R Z272 u5 5),(R u124 (R u92 Z1433 92) 124),Z2332,Z3467⟩,⟨(R u27 Z528 27),Z1573,Z2428,Z3747⟩,⟨Z823,(R u36 Z1834 36),(R u101 (R u85 Z2742 85) 101),Z3961⟩,⟨(R u21 Z1077 21),(R u56 (R u36 Z2030 36) 56),(R Z3206 u122 122),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4101,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),Z2152,(R Z3262 u123 123)⟩,⟨Z401,Z1506,Z2367,Z3568⟩,⟨(R Z666 u69 69),(R u92 Z1633 92),Z2486,Z3829⟩,⟨(R u114 Z928 114),(R u37 Z1907 37),Z2824,Z3989⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4135,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1200 56),Z2201,Z3322⟩,⟨Z459,Z1536,Z2387,Z3618⟩,⟨Z719,(R u36 Z1723 36),Z2613,Z3899⟩,⟨(R Z986 u91 91),Z1957,(R u121 Z2940 121),Z4014⟩⟩,⟨⟨(R u12 Z149 12),(R u92 Z1316 92),(R u101 Z2304 101),Z3415⟩,⟨Z504,Z1556,Z2413,Z3675⟩,⟨Z774,Z1785,(R u56 (R u36 Z2653 36) 56),Z3944⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u121 Z3143 121),Z4036⟩⟩,⟨⟨Z288,(R u21 Z1449 21),Z2342,Z3501⟩,⟨Z556,Z1588,(R (R Z2456 u44 44) u64 64),Z3759⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1842 36) u44 44),(R u56 Z2767 56),Z3966⟩,⟨(R u85 Z1103 85),(R (R Z2058 u100 100) u120 120),Z3211,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z326 u5 5),(R u85 Z1481 85),Z2352,Z3512⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z1601 u91 91),Z2462,Z3764⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u114 Z2797 114),Z3972⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,(R Z2167 u122 122),(R u124 Z3296 124)⟩,⟨(R u1 Z408 1),Z1515,Z2372,Z3577⟩,⟨(R Z694 u16 16),Z1646,(R u114 Z2579 114),Z3861⟩,⟨Z943,Z1931,(R Z2855 u120 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,(R Z2219 u123 123),Z3331⟩,⟨(R u12 Z471 12),Z1542,Z2392,Z3651⟩,⟨Z724,Z1756,Z2626,Z3905⟩,⟨(R Z1013 u28 28),(R u37 Z1969 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4020⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1339 u122 122),(R u101 Z2316 101),Z3436⟩,⟨(R u27 (R u12 Z515 12) 27),Z1562,Z2418,Z3716⟩,⟨Z807,Z1811,(R u114 Z2677 114),Z3951⟩,⟨(R u85 Z1065 85),(R u56 Z2019 56),(R (R Z3182 u61 61) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2117,Z3245⟩,⟨Z335,(R u85 Z1490 85),Z2356,Z3519⟩,⟨Z618,Z1608,Z2475,Z3791⟩,⟨(R Z906 u50 50),(R u101 Z1894 101),Z2806,Z3980⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1190,Z2188,Z3306⟩,⟨(R u65 Z437 65),Z1525,Z2377,Z3602⟩,⟨Z701,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2588 114) u122 122),Z3880⟩,⟨(R u27 Z954 27),(R u101 Z1935 101),(R (R u56 Z2880 56) u64 64),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),Z2250,Z3339⟩,⟨(R u12 Z475 12),Z1546,Z2399,Z3656⟩,⟨Z753,Z1765,Z2639,Z3911⟩,⟨(R u92 Z1020 92),(R u101 Z1985 101),(R u124 (R u92 Z3096 92) 124),Z4025⟩⟩,⟨⟨Z179,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2325,Z3452⟩,⟨(R u27 (R u12 Z520 12) 27),(R u27 Z1570 27),Z2425,Z3724⟩,⟨Z817,(R u36 Z1825 36),(R u37 (R u21 Z2710 21) 37),Z3956⟩,⟨(R u85 Z1073 85),Z2026,Z3194,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1156 85),Z2145,(R Z3258 u123 123)⟩,⟨(R Z378 u16 16),Z1501,Z2362,Z3525⟩,⟨Z648,(R (R Z1630 u16 16) u64 64),Z2483,Z3826⟩,⟨(R u114 Z924 114),(R u101 Z1901 101),(R u56 Z2814 56),Z3984⟩⟩,⟨⟨⟨Z87,Z4131,Z87,Z87⟩,Z1196,(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨(R u65 Z449 65),Z1530,Z2383,Z3615⟩,⟨Z710,(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2593 114) u122 122),Z3885⟩,⟨Z972,(R u101 Z1939 101),(R (R u56 Z2884 56) u64 64),Z4007⟩⟩,⟨⟨(R u65 Z129 65),Z1305,(R (R Z2271 u76 76) u100 100),Z3385⟩,⟨Z495,Z1551,Z2409,Z3666⟩,⟨Z763,(R u36 Z1774 36),(R Z2645 u123 123),Z3941⟩,⟨(R u92 Z1033 92),(R u101 Z1995 101),(R u121 Z3132 121),Z4032⟩⟩,⟨⟨Z284,(R u124 (R u92 Z1435 92) 124),Z2333,Z3488⟩,⟨(R u27 Z531 27),Z1582,Z2430,Z3752⟩,⟨(R Z824 u76 76),(R (R u36 Z1839 36) u44 44),(R u101 (R u85 Z2745 85) 101),Z3962⟩,⟨(R u21 Z1078 21),(R u56 Z2031 56),(R Z3207 u122 122),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),Z2154,(R Z3263 u123 123)⟩,⟨Z402,Z1511,Z2368,Z3569⟩,⟨(R Z668 u69 69),(R u92 Z1637 92),Z2487,Z3830⟩,⟨(R u114 Z929 114),(R u37 Z1909 37),Z2849,Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1201 56),Z2205,Z3323⟩,⟨(R u12 Z460 12),Z1537,Z2388,Z3619⟩,⟨Z720,(R u36 Z1725 36),(R (R Z2615 u49 49) u59 59),Z3900⟩,⟨(R Z988 u91 91),Z1958,(R u121 Z2941 121),Z4015⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u92 Z1317 92),(R u101 Z2307 101),Z3417⟩,⟨Z505,Z1557,Z2414,Z3680⟩,⟨Z775,Z1791,(R u56 Z2654 56),Z3946⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),(R u121 Z3144 121),Z4037⟩⟩,⟨⟨Z293,(R u21 Z1461 21),Z2343,Z3505⟩,⟨(R (R Z559 u76 76) u91 91),Z1589,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1843 36) u44 44),(R u56 Z2768 56),Z3967⟩,⟨(R u85 Z1104 85),(R (R Z2060 u100 100) u120 120),Z3231,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
