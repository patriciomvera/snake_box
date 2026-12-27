import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2514247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 128107668906121) (lf 1908841)) (node (node (lf 84122371432581) (lf 136349106503696) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 62128917192777) (lf 811091)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 8120606745) (lf 123709622493385) (lf 141304224751841)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 581699) (lf 123710025195735) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (lf 15503532199) (lf 1925327) (lf 128108608430249)) (node (node (lf 9887797121271134789636) (lf 10201464856) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226767) (lf 5839167571) (lf 2040053)) (node (node (lf 83417800140907063963435012) (lf 123157382692916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1548349) (lf 8255135771) (lf 3416479)) (node (node (lf 33537051025429) (lf 16644923512) (lf 33537051025429) (lf 33537051025429)) (lf 13490495621) (lf 1585320401323032608) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 13758931085) (lf 68727060930605)) (node (node (lf 9961593105863934074886) (lf 10469900316) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686289) (lf 1531270608053633044) (lf 140754200363224)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 12685058221) (lf 53332555767885) (lf 3227927)) (node (lf 34636831121435) (lf 113812943986823) (lf 1892579) (lf 3260747))) (node (node (node (lf 40134925950983) (lf 3539327) (lf 40134925950983) (lf 40134925950983)) (lf 1925307) (lf 14027448463) (lf 110620845065368920025317422)) (node (node (lf 82209907429036952849055752) (lf 11274616867) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094074917) (lf 119311441748167) (lf 141304224768237)) (node (node (lf 1677910037) (lf 13422690376) (lf 1677910037) (lf 1677910037)) (lf 1564847) (lf 139103053766813) (lf 3326241)) (node (lf 18144022470673) (lf 12101532530700077023300) (lf 61029942616135) (lf 3539287)))) (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (lf 12148088997) (lf 8560262138234951729288) (lf 66527500755017)) (node (node (lf 110511187370117) (lf 10200834072) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 101553901283135817486237712) (lf 2056437)) (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 4228358203) (lf 119311307448473) (lf 141304157634784)) (node (node (lf 10404369013426366930962) (lf 15772418144) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1630403) (lf 123710025097375) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 5436448837) (lf 136904835670185)) (node (node (lf 112710479126669) (lf 10469269532) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 5839151123) (lf 16980549845)) (node (node (lf 99516339626131) (lf 12080513076) (lf 99516339626131) (lf 99516339626131)) (lf 33538661785629) (lf 14832853147) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 16912449648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1630279) (lf 141302345490641) (lf 3211591))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 16980484301)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 3959857203) (lf 121510599237781) (lf 8389615675)) (node (node (lf 7822230220957683957892) (lf 917571) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16980091053) (lf 53332555702301) (lf 3408153)) (node (lf 34636696838159) (lf 127008023109831) (lf 15906709701) (lf 3457359))) (node (node (node (lf 40134925950981) (lf 92368640737296) (lf 40134925950981) (lf 40134925950981)) (lf 7315267629) (lf 16040845519) (lf 62129856946281)) (node (node (lf 936828446616682632) (lf 13422362659) (lf 936828446616682632) (lf 936828446616682632)) (lf 1098981675319574692) (lf 122060287959238) (lf 139104127525053)) (node (node (lf 2214797333) (lf 123159530176596) (lf 2214797333) (lf 2214797333)) (lf 12819341489) (lf 139103322218701) (lf 3375401)) (node (lf 53328528793617) (lf 12101532530700077023240) (lf 13208364209916567371814) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 12148056197) (lf 745551) (lf 66528037642281)) (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 123709085556937) (lf 2056419)) (node (node (lf 46731190542357) (lf 11275206696) (lf 46731190542357) (lf 46731190542357)) (lf 8254873627) (lf 136904298930329) (lf 3227907)) (node (node (lf 120407194837147) (lf 15435915366) (lf 120407194837147) (lf 120407194837147)) (lf 46734412161093) (lf 1008928926708973726) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (lf 2751782949) (lf 7315497029) (lf 876643)) (node (node (lf 774704907479523460) (lf 13087506460) (lf 774704907479523460) (lf 774704907479523460)) (lf 62125695672361) (lf 14698602707) (lf 16443416757)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (lf 11658617006051033448476) (lf 9224371956933029675162) (lf 3244301)) (node (lf 121506572230797) (lf 47833655336967) (lf 141302345441489) (lf 3408201))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 5436465167) (lf 1957999)) (node (node (lf 113811198828687) (lf 117658348077086) (lf 113811198828687) (lf 113811198828687)) (lf 12550840499) (lf 9002984002601856041108) (lf 16980598971)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 139100905971869) (lf 68725718556701) (lf 3277083)) (node (lf 10551816850933027094542) (lf 7896134315035445444742) (lf 15906414757) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 109960827043856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686285) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 936845489248239752) (lf 15435874339) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819259559) (lf 136903762043093) (lf 9445872513899808129212)) (node (node (lf 119307280490633) (lf 14227996756) (lf 119307280490633) (lf 119307280490633)) (lf 12752224432) (lf 121510330736797) (lf 3195179)) (node (lf 53328528744465) (lf 119311039013063) (lf 128108608413863) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 11745435815) (lf 1794253) (lf 15638257865)) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 1008921229322191048) (lf 1859763)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 9150593986187843240088) (lf 3318163)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 117111747322053) (lf 1843297) (lf 3244351))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 15906513101) (lf 1925347)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 51132995510293) (lf 1153058410180968664)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (lf 16980091067) (lf 53332555816989) (lf 3490065)) (node (lf 990895282651873428) (lf 98530627489893313900199942) (lf 1153045214564909264) (lf 3539273))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 12322920481182758518798) (lf 7584211023)) (node (node (lf 26939175854089) (lf 15771877406) (lf 26939175854089) (lf 26939175854089)) (lf 12550824083) (lf 188022327492678) (lf 1711436586065690716)) (node (node (lf 47830836371463) (lf 123158724870216) (lf 47830836371463) (lf 47830836371463)) (lf 4228243487) (lf 139103322218715) (lf 3522845)) (node (lf 999903581552459918) (lf 44535120453701) (lf 1099005867595432100) (lf 3408215))) (node (node (node (lf 110510650499207) (lf 126453501706256) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 53331750395977) (lf 13577312604388730732592)) (node (node (lf 5570224147) (lf 16643981347) (lf 5570224147) (lf 5570224147)) (lf 1556646) (lf 123709622509721) (lf 210014909087806)) (node (node (lf 118757524668552) (lf 126458199326806) (lf 118757524668552) (lf 118757524668552)) (lf 17181425840) (lf 8265136760400524181660) (lf 3326251)) (node (lf 417827) (lf 128106595131529) (lf 1071984270166999206) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 8560262142083443769540) (lf 66528037642343)) (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 53331750363153) (lf 811059)) (node (node (lf 945853788618653843) (lf 109962437656616) (lf 945853788618653843) (lf 945853788618653843)) (lf 8120508441) (lf 136904298930389) (lf 17249050873)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 123710025195679) (lf 3391797))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (lf 127004935774343) (lf 1794243) (lf 16712016073)) (node (node (lf 86321394720901) (lf 136349643374616) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 6107603027) (lf 16712114389)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 33539064504349) (lf 12765696388745191374874) (lf 3449251)) (node (node (lf 33537051025421) (lf 16912449643) (lf 33537051025421) (lf 33537051025421)) (lf 14295867589) (lf 193520556703776) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289417) (lf 15906611405) (lf 62129722466349)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 6641530511650192507012) (lf 1925187) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058205) (lf 68725987057749) (lf 3293463)) (node (lf 34636831121431) (lf 127008023060679) (lf 15638225061) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 83572547584016) (lf 13745036271621) (lf 13745036271621)) (lf 128655344124076) (lf 14966972615) (lf 131407143362735)) (node (node (lf 97316511015049) (lf 12080021539) (lf 97316511015049) (lf 97316511015049)) (lf 4094074901) (lf 999917878962176198) (lf 141304224768221)) (node (node (lf 18143619768329) (lf 136352864600136) (lf 18143619768329) (lf 18143619768329)) (lf 1564831) (lf 123709890928845) (lf 3227943)) (node (lf 53328528793629) (lf 12101424440460528091144) (lf 61029808365639) (lf 3359067)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (lf 11342749829) (lf 8560262142083443769480) (lf 66527500754985)) (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 123709085573321) (lf 2007267)) (node (node (lf 46731190509587) (lf 126455112319016) (lf 46731190509587) (lf 46731190509587)) (lf 4094124059) (lf 136903762026649) (lf 3162371)) (node (node (lf 10404369013426501148690) (lf 15033303136) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1728707) (lf 122610245099679) (lf 3211577))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (lf 15503515783) (lf 6241787981) (lf 1117020816129196200)) (node (node (lf 112711552868493) (lf 92369446043676) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 14430150867) (lf 16980549813)) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810925) (lf 16846151899) (lf 3227913)) (node (node (lf 85837127537679366701088780) (lf 138555109113976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 47834058006599) (lf 123709890961617) (lf 3227975))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 1044928033423917192) (lf 1695823) (lf 16980484269)) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (lf 3557187603) (lf 9003002018649834406084) (lf 1007707)) (node (node (lf 7822230220957885309060) (lf 1597552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16980091037) (lf 68725987057693) (lf 3424537)) (node (lf 10551681742394114621454) (lf 118211393151111) (lf 15906709669) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 98965710602256) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 14966972559) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 14227767331) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098981675319574676) (lf 122060220809414) (lf 9445872513900345131228)) (node (node (lf 1677893641) (lf 126458065109076) (lf 1677893641) (lf 1677893641)) (lf 17248542909) (lf 123709890863261) (lf 3408169)) (node (lf 18143888220177) (lf 12101532530700077006856) (lf 13208337187768711561254) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 810742502202318980) (lf 12175328519692063703106) (lf 62129453998121)) (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 91277957943850287122137102) (lf 114912724066449) (lf 2056403)) (node (node (lf 29138736029701) (lf 136350717116456) (lf 29138736029701) (lf 29138736029701)) (lf 94905178124558541550665754) (lf 136903761928345) (lf 3252619)) (node (node (lf 102814874558611) (lf 15772467302) (lf 102814874558611) (lf 102814874558611)) (lf 42336097181701) (lf 1008928926708908190) (lf 3178813))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 3288670247) (lf 7315496973) (lf 1007723)) (node (node (lf 918820095555379332) (lf 109961632350236) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695639569) (lf 14430134419) (lf 2039929)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 11658900734477227884572) (lf 1810525) (lf 3293455)) (node (lf 121506572181645) (lf 56629748359175) (lf 9445746397716005191888) (lf 3424585))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (lf 385059) (lf 7449731143) (lf 7584211047)) (node (node (lf 927837190414786694) (lf 123155906297886) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 9003002017000365523092) (lf 1135045110511911098)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 139100905906333) (lf 105180088500219139439820828) (lf 3326235)) (node (lf 104464276209806) (lf 8486430125394151096454) (lf 1099008067021586628) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 116557896908816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 53331750412361) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 876579) (lf 1204243) (lf 1204243)) (lf 12752142502) (lf 119311441764505) (lf 9335178535360133824700)) (node (node (lf 10268868744) (lf 136353669906516) (lf 10268868744) (lf 10268868744)) (lf 140750240579760) (lf 139103053717661) (lf 3244331)) (node (lf 10625473221738958618640) (lf 128106595147913) (lf 127008828350631) (lf 3408225)))) (node (node (node (node (lf 106662426886276) (lf 3285391) (lf 106662426886276) (lf 106662426886276)) (lf 96218610196615) (lf 1925325) (lf 15638257833)) (node (node (lf 15944059559941) (lf 126454038577176) (lf 15944059559941) (lf 15944059559941)) (lf 12819226791) (lf 941365585509941392) (lf 1728691)) (node (node (lf 46731190509573) (lf 109963242962996) (lf 46731190509573) (lf 46731190509573)) (lf 16845873339) (lf 9150593986187708924056) (lf 3326211)) (node (node (lf 981886983818403986) (lf 917611) (lf 981886983818403986) (lf 981886983818403986)) (lf 13758963909) (lf 193520556802128) (lf 3277119))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 14027432077) (lf 2056427)) (node (node (lf 17043571204103) (lf 126454307012636) (lf 17043571204103) (lf 17043571204103)) (lf 11879702673) (lf 1531274456545771588) (lf 140754200461544)) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 68725718605909) (lf 3522833)) (node (lf 990895282651873420) (lf 98531217785703672605851654) (lf 1153045214430691536) (lf 3162443))) (node (node (node (lf 891803995215036551) (lf 3441023) (lf 891803995215036551) (lf 891803995215036551)) (lf 1532077) (lf 14027448519) (lf 7584210991)) (node (node (lf 82208726765350394861289480) (lf 10604118046) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1482805) (lf 188022327492630) (lf 1711436586065690684)) (node (node (lf 10256524826167014998022) (lf 126457259802696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1432179320012783646) (lf 123709890977949) (lf 3440927)) (node (lf 122058542669966) (lf 40136939708425) (lf 1099008066618687652) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 9664552976) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 62127843418185) (lf 1007715)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 12752142502) (lf 136903762043081) (lf 25636585534)) (node (node (lf 14496768136) (lf 14362173526) (lf 14496768136) (lf 14496768136)) (lf 17181409456) (lf 9298167940976811344028) (lf 3440943)) (node (lf 811043) (lf 128107668971721) (lf 1044962122311188646) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (lf 11611218085) (lf 7969930299079227113608) (lf 62129454243913)) (node (node (lf 110510650499205) (lf 85772107743256) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 62127843385361) (lf 679987)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 171531867324440) (lf 123709622493337) (lf 17249050849)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 123710025162959) (lf 3424565))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (lf 11745419399) (lf 1925339) (lf 16712016041)) (node (node (lf 95117487743109) (lf 138548666662936) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 5704933395) (lf 16712114357)) (node (node (lf 99516071190675) (lf 12080472116) (lf 99516071190675) (lf 99516071190675)) (lf 68723570860085) (lf 14967087323) (lf 3514795)) (node (node (lf 51129505521685) (lf 16913358972) (lf 51129505521685) (lf 51129505521685)) (lf 14295801989) (lf 1585320401323032608) (lf 3260741))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 14832738445) (lf 13429734148749316948012)) (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 797232803100295312) (lf 1531274456545656852) (lf 1024123)) (node (node (lf 7822230220957885309074) (lf 1597547) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16980091061) (lf 53332555767837) (lf 3326231)) (node (lf 17044242358287) (lf 118210990497927) (lf 15906660517) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 85771570872336) (lf 40133315338245) (lf 40133315338245)) (lf 1417261) (lf 16040714439) (lf 131407344877774)) (node (node (lf 97316510998665) (lf 548899) (lf 97316510998665) (lf 97316510998665)) (lf 11363464594523139899412) (lf 122060287959250) (lf 141304224653533)) (node (node (lf 2214797335) (lf 138551887888456) (lf 2214797335) (lf 2214797335)) (lf 12819226783) (lf 139103322218709) (lf 3309863)) (node (lf 18144022437905) (lf 99135754491495030974873608) (lf 61029808136231) (lf 3391835)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148121765) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 92919001391241) (lf 98966247473176) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 114912858284177) (lf 2007251)) (node (node (lf 46732801122323) (lf 11275165736) (lf 46732801122323) (lf 46732801122323)) (lf 4228341811) (lf 136904298930377) (lf 3187075)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 1859779) (lf 122609976598687) (lf 3227961))) (node (node (node (lf 78582687194285503361908741) (lf 3359091) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1035923583082487942) (lf 7315529805) (lf 893035)) (node (node (lf 95118293049477) (lf 98966515908636) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688721) (lf 14698586323) (lf 2007253)) (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810909) (lf 14967070875) (lf 3293449)) (node (lf 85837127663781805736280084) (lf 56630151028807) (lf 141302345474265) (lf 3342663))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 1044931881915957384) (lf 5436465223) (lf 15906480301)) (node (node (lf 113811198713999) (lf 109961766567966) (lf 113811198713999) (lf 113811198713999)) (lf 11289668610479358230546) (lf 8117540287063797563540) (lf 1007675)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 103915996946589) (lf 68725718556749) (lf 3473689)) (node (lf 10551816850933027127318) (lf 127007486173319) (lf 16443580613) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 9664225296) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 16040714383) (lf 62129856913489)) (node (node (lf 936845489248256140) (lf 14362001443) (lf 936845489248256140) (lf 936845489248256140)) (lf 1098977826827436180) (lf 123709622509781) (lf 9445872513900345131196)) (node (node (lf 2214797321) (lf 14227955796) (lf 2214797321) (lf 2214797321)) (lf 17248542897) (lf 139103322218653) (lf 3522857)) (node (lf 53328528777241) (lf 119310502125765) (lf 13208364209916567142438) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1695949) (lf 66527500509225)) (node (node (lf 6198790635083801870468) (lf 116558433779736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 123709085556881) (lf 2056371)) (node (node (lf 46730922074117) (lf 138549740404776) (lf 46730922074117) (lf 46730922074117)) (lf 12819341499) (lf 9150593986187843240136) (lf 3260675)) (node (node (lf 120407060603027) (lf 15435956326) (lf 120407060603027) (lf 120407060603027)) (lf 46734143692805) (lf 1008928926440472734) (lf 3277117))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 3288670245) (lf 14027432133) (lf 1941739)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215841098488869093392) (lf 8043744303020015894674) (lf 25233924200)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 12685107381) (lf 53332555817045) (lf 3375377)) (node (lf 846763051944411276) (lf 56630687948871) (lf 1013431976714764496) (lf 3457353))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (lf 483363) (lf 5302181903) (lf 62129856897103)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532083) (lf 9003002018649834291348) (lf 2072701)) (node (node (lf 47830433718279) (lf 116561655005256) (lf 47830433718279) (lf 47830433718279)) (lf 1564735) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 122056462254222) (lf 8486466157489704943750) (lf 1099008067021586596) (lf 3539285))) (node (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 1543675923) (lf 1925155) (lf 1543675923) (lf 1543675923)) (lf 1556658) (lf 123709622509769) (lf 9445872510601273245884)) (node (node (lf 118757524668552) (lf 138552693194836) (lf 118757524668552) (lf 118757524668552)) (lf 17181425852) (lf 139103053652125) (lf 3260715)) (node (lf 303139) (lf 128107668906181) (lf 131407143297191) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1695939) (lf 136904835915977)) (node (node (lf 42333143965709) (lf 10201423896) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 1008921229322190992) (lf 1126034062429536434)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 16845889723) (lf 1794139) (lf 3350935)) (node (node (lf 981886983952621714) (lf 1925232) (lf 981886983952621714) (lf 981886983952621714)) (lf 14295834821) (lf 1585320401323032608) (lf 3309887))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 14832738501) (lf 1941613)) (node (node (lf 25840603766799) (lf 10469859356) (lf 25840603766799) (lf 25840603766799)) (lf 11879686313) (lf 12544200348022960848916) (lf 140754200461528)) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021045) (lf 51133398294557) (lf 3178773)) (node (lf 990895282651824268) (lf 118211393167559) (lf 1859683) (lf 3195211))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 14966989007) (lf 7449927759)) (node (node (lf 82209907429028706310520840) (lf 136350046027806) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3557187621) (lf 1540278906820018198) (lf 1711436586065559612)) (node (node (lf 1253401) (lf 13422649416) (lf 1253401) (lf 1253401)) (lf 1564859) (lf 139103053766869) (lf 3522847)) (node (lf 999903581552459918) (lf 57729796874311) (lf 1099008067021340836) (lf 3473751))) (node (node (node (lf 110511187370119) (lf 15771762704) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 62128917192781) (lf 1007699)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 3557105689) (lf 119311441666201) (lf 25636487230)) (node (node (lf 118757524668552) (lf 15772336214) (lf 118757524668552) (lf 118757524668552)) (lf 1597507) (lf 9298167940976811278492) (lf 3178801)) (node (lf 1351717) (lf 119311039013001) (lf 1071984270166769830) (lf 3539297))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (lf 99517145063557) (lf 8560226109437932765320) (lf 62129454243881)) (node (node (lf 92919001325701) (lf 86871619387416) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 62128917192721) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 1405189057927249944) (lf 136903762026697) (lf 17249018081)) (node (node (lf 50031738724379) (lf 15033262176) (lf 50031738724379) (lf 50031738724379)) (lf 1614019) (lf 123710025162911) (lf 3506485))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (lf 15503581351) (lf 1053962173398220994) (lf 15638012073)) (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 6107619411) (lf 2072821)) (node (node (lf 117108257235091) (lf 15772057652) (lf 117108257235091) (lf 117108257235091)) (lf 68723570860061) (lf 14832853203) (lf 3547567)) (node (node (lf 51131384602653) (lf 16643981424) (lf 51131384602653) (lf 51131384602653)) (lf 7822338331541218279556) (lf 141302345490649) (lf 3342661))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 1044931881915957412) (lf 15906480269) (lf 13429788191944845393964)) (node (node (lf 113809185431687) (lf 92369580261406) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 121510599237829) (lf 8389615707)) (node (node (lf 7822230218758660702340) (lf 1925315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12684992669) (lf 68725987057741) (lf 3375385)) (node (lf 34636696870935) (lf 127007083520135) (lf 15235326117) (lf 3359055))) (node (node (node (lf 40133852209157) (lf 86871082516496) (lf 40133852209157) (lf 40133852209157)) (lf 4094042157) (lf 13893165199) (lf 131407344681134)) (node (node (lf 792713258540826760) (lf 1597475) (lf 792713258540826760) (lf 792713258540826760)) (lf 846776247694688404) (lf 118761685926086) (lf 141304224653501)) (node (node (lf 1677910025) (lf 117661971955796) (lf 1677910025) (lf 1677910025)) (lf 12819226783) (lf 123709890928797) (lf 3326247)) (node (lf 53328528793625) (lf 12101532526851584983048) (lf 13208364209916567371846) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 11611185285) (lf 647245) (lf 66528037642313)) (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 4228243471) (lf 123709085573265) (lf 2007219)) (node (node (lf 29139004497941) (lf 15771959336) (lf 29139004497941) (lf 29139004497941)) (lf 8254906427) (lf 123709622395033) (lf 3195139)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 1613893) (lf 1008928926708973774) (lf 3326265))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 6241755205) (lf 909419)) (node (node (lf 112711552966797) (lf 10469531676) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 14295916691) (lf 2007221)) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (lf 68723570745373) (lf 14698569883) (lf 3178765)) (node (lf 85837127663781805736230924) (lf 56630687899719) (lf 141302345474257) (lf 3375433))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (lf 1044931881915941000) (lf 7449747535) (lf 1135037413930401964)) (node (node (lf 113810124955783) (lf 116558836432926) (lf 113810124955783) (lf 113810124955783)) (lf 1482931) (lf 9003002018649834406036) (lf 16980599003)) (node (node (lf 47830433718291) (lf 16644595832) (lf 47830433718291) (lf 47830433718291)) (lf 139100905971885) (lf 51132995575837) (lf 3522841)) (node (lf 10551816850933027127310) (lf 127008023044231) (lf 15637979301) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 13087408144) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 8781650092566125265038) (lf 62129722695761)) (node (node (lf 936845489248256136) (lf 15033172003) (lf 936845489248256136) (lf 936845489248256136)) (lf 1098981675319459988) (lf 119311441764553) (lf 9445872513900345000124)) (node (node (lf 10330320810210796666888) (lf 15772319828) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 17248526513) (lf 139103053717709) (lf 3162411)) (node (lf 53328528777233) (lf 110514274869385) (lf 13208364209366475784230) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 10846892702916925472774) (lf 1679555) (lf 16712016103)) (node (node (lf 7379454313395251101828) (lf 117657945423896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 123709085524113) (lf 1859795)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 12685107379) (lf 8265118743802991411352) (lf 3293443)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 11953832472922519257092) (lf 1004422578034032798) (lf 3211583))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 89464347790445215167578120) (lf 14832771277) (lf 1958123)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 1744981) (lf 141303956185305)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 12685107357) (lf 68725987057755) (lf 3440913)) (node (lf 990878240020267148) (lf 56630687883271) (lf 1153045214564942040) (lf 3490121))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 7449731087) (lf 62129856897071)) (node (node (lf 1187857) (lf 10604077086) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 1761367) (lf 68726792364093)) (node (node (lf 47830836371475) (lf 117661166649416) (lf 47830836371475) (lf 47830836371475)) (lf 4228341791) (lf 123709890978005) (lf 3440925)) (node (lf 122058542669978) (lf 1646665) (lf 1062977070576468132) (lf 3359063))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 62128917192783) (lf 13577312605488242360368)) (node (node (lf 1812127763) (lf 917539) (lf 1812127763) (lf 1812127763)) (lf 1458342) (lf 136904298930391) (lf 25636585582)) (node (node (lf 14496768148) (lf 123159664394326) (lf 14496768148) (lf 14496768148)) (lf 140750240579760) (lf 9298167940976811344076) (lf 3309867)) (node (lf 319523) (lf 119310502109321) (lf 1071984270166999238) (lf 3473761)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 11342766215) (lf 1794255) (lf 136904835915945)) (node (node (lf 9887797121271134814221) (lf 15771828248) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16040452263) (lf 1728595) (lf 16980582645)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 9224227824150620029082) (lf 6241869907) (lf 3391749)) (node (node (lf 1286173) (lf 16643981419) (lf 1286173) (lf 1286173)) (lf 117111478853765) (lf 193520556802080) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 15906480325) (lf 68727060930637)) (node (node (lf 43432789811215) (lf 15771861020) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 1531274456545771540) (lf 136905574121688)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021021) (lf 68725718605853) (lf 3211543)) (node (lf 1302559) (lf 127007486189767) (lf 13060772241828601151522) (lf 3244363))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 16040730831) (lf 7449927727)) (node (node (lf 82209907429036952849072136) (lf 138549069316126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 33538661834773) (lf 188022327394326) (lf 1711436585126035516)) (node (node (lf 18143619768341) (lf 15772221512) (lf 18143619768341) (lf 18143619768341)) (lf 12819325087) (lf 121510733455517) (lf 3244321)) (node (lf 18144022470681) (lf 57729796874309) (lf 1892455) (lf 3490135))) (node (node (node (lf 110512261111943) (lf 9664593936) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 62127843418129) (lf 1007667)) (node (node (lf 14161191059) (lf 11274838056) (lf 14161191059) (lf 14161191059)) (lf 8120606761) (lf 136903762043033) (lf 210014909087806)) (node (node (lf 1269787) (lf 14362214486) (lf 1269787) (lf 1269787)) (lf 565315) (lf 9298167940976408625308) (lf 3309875)) (node (lf 29139809902597) (lf 128107132035209) (lf 1071983720075411622) (lf 3228003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13624d6c3af09b1 0x20400d49af876a 0x20ec3fa49b180ea 0x1a3c177474b8e96) (w 0xb3c17a42e785ce 0x26d636286fa9367 0x6d24dbc4a109b5 0x1bea4dcc27504ee)) (q (w 0x22400d49bb8cfa 0x1a2437849bd80fa 0xd0c17546f18dea 0x26fe42b87d68deb) (w 0x212c42449c18f5e 0x1b644e2c7f31387 0xbea4e4c59f138f 0x1a2c2ee49cb853e))) (q (q (w 0x8f41b845d78bae 0x273634c85f88bbb 0x6724e7c6530df1 0x6de0db81bd0632) (w 0xc6626a868d0999 0x6a266c4a1097d 0x215226ac125026a 0x274e42389d190ae)) (q (w 0x275636286dd0df6 0x275e2c283bd09d1 0x1b64411c9c31045 0xb540cd49d98ce2) (w 0x54c26f419b85ae 0x1a9435589aa93b7 0x1c0c383898e93bb 0xd7c1b2826293bf)))) (q (q (q (w 0x246c283891c86cb 0x144c4aa49e19256 0x14244b949e38a16 0x22524f1c9e312c6) (w 0x278c45188930a0e 0x144c288895893cb 0x2634287896293cf 0x143444c49e793ce)) (q (w 0x27a64f388a31126 0x1d563f9884b0ea9 0x27ae48d85091239 0x27b642a88571069) (w 0x27be3eb88570f99 0x24224f8c8450f79 0x1fc24f9c9050a0a 0x27de42a89f590ae))) (q (q (w 0x27bc26049f98b46 0x1a1a4fdc4a109b2 0x25a2416c729105a 0x25524fec9590a12) (w 0x27f64fe850f0a0a 0x1f724ffc6030ced 0x1b02500c80b1052 0x212c3e74a038c52)) (q (w 0x228a503c7f3140b 0x282e4498a098c46 0x1f5a506c6270ba5 0x283e26c89f593ea) (w 0xf0c508c2210bf5 0x28563fd87f89427 0xc4629083110315 0x1af2290c3c309cd))))) (q (q (q (q (w 0x20ec3e84a178d3e 0x286e33e86f69433 0xe642654a1d89b2 0x12f625084bc8733) (w 0xc7a50fc3c509d1 0x1cfc0ad4a218da2 0x22b409c88b48e7f 0x289615e82629447)) (q (w 0x289e48d85131255 0x28a6459850f1171 0x1d560d587550b49 0x2014515c8571041) (w 0x1a9434f892c945b 0x28c631486be945f 0x25ca38cc7190e85 0x168a3a1c69f0d52))) (q (q (w 0x14844914a338fe2 0x1fbc3e14a35923e 0x95c2098a378eee 0x1aac34f892a9473) (w 0x28f610f82f69477 0x6a51fc2d305d5 0x115c50e4a41825a 0xd14377445788aa)) (q (w 0x1c743bc4a438d56 0x87c17c477984ae 0xbd2523c363148b 0x1b441314a4985ae) (w 0x1d0641987409497 0x288c09881331239 0x15cc35484ce9447 0x293e16782ea949b)))) (q (q (q (w 0x98a3a2c71d0e89 0x212c3c14a5184da 0x294e4a7801a8f07 0x295627e85131301) (w 0x29544b184ff12ad 0x295e50385a494ab 0xbe252cc35105d5 0x1fec3e94a5b8432)) (q (w 0x297e2a188a494bb 0x20e2530c69b09cd 0x281441b4a639076 0x299e42b880494cb) (w 0xbda534c6cb0df5 0x1b3c2984a6b8d36 0x29be3bb825694db 0x932515ca2b10a9))) (q (q (w 0x29ce3108a718446 0x136a53aca650d69 0x232c00d4a779376 0xb3c3558a589197) (w 0x29e61a5837a94b3 0x29ee1e483bf12ad 0x290253ec83b1099 0x152c36e4a418282)) (q (w 0x2a0635186be94ff 0x5d2541c39d09a1 0x17c435f4a85811e 0x2a26047817a950f) (w 0x1a72545c4390ba5 0x1a8435f4a8d8dc6 0xa6c14a8370951f 0x4bc091801a9523)))))) (q (q (q (q (q (w 0x2a56097817c9527 0x5ec0bb81231379 0x2a6634f86be952f 0x118c54dc52d0b1d) (w 0x176254ec1db03a6 0x141c35f4a9f873a 0x2a82551c6a31543 0x205a552c6a30be2)) (q (w 0x27c6330841313e2 0x1f6a553c0ef10c5 0x2aae42d8aa99076 0x1a8c5434aad89b2) (w 0x2abe41d87b2950f 0x2ace1f48ab18fea 0x1b45534ab58b46 0x2a9e3d783e900ba))) (q (q (w 0x2ade1ab835904ad 0xfa4160806d10c5 0x1c42553c7af154e 0x343b98ab99066) (w 0x3e40ac8ab71577 0x215426c84df0df6 0x99455387290fae 0x221c00d8263003a)) (q (w 0xbd40ed82d705aa 0x222444f83a90712 0x174a07cc88f113a 0xf843278abd871e) (w 0x120444f87af154e 0xd5407c4aa78c26 0x2a9c39488550df6 0x120402c83a90c26)))) (q (q (q (w 0x2af207cc8a50d8a 0x1ecc36c83e10c7a 0x2a9e39087231092 0x174c2ec82790c9d) (w 0x9cc13c824e957b 0x8844454abf8c9e 0x1054381822701f2 0x119c22d84630d76)) (q (w 0x2a94449838907a2 0x1a8c2f880590be6 0x3e654384f1112e 0x134a543c34f04c5) (w 0xcf45434aa58a66 0x3455c87be867b 0xc743694a878826 0x2ae616b869d05ea))) (q (q (w 0x166a07cc0f91141 0x271436e49c7938e 0x2af2561c5a51583 0xb3c1764ac5874a) (w 0x1f3c42587b0958f 0x2b2e041824e9593 0x2b360c885610a61 0x1a72567c6490ba5)) (q (w 0x98a568c2d90da2 0x1bea19fc33f06a6 0x1c7438d4ad393ee 0x4ec094801a8e37) (w 0x28542cd471d85d6 0x1fd256bc85f15ab 0x1b142cd87f3154e 0x120445285430752))))) (q (q (q (q (w 0x17c445086131142 0x222c07c88950be6 0x2a9e35087030442 0x1bda56cc9bf108d) (w 0x216c2cd86d90cd6 0x1ca439187f1108e 0x2b6e26c87d70fb6 0x1c0c45286c50a86)) (q (w 0x1fec3ef4add8942 0x1c343d1839695bf 0x2b8620987bb0f47 0x296251fc129147d) (w 0x1b0c37d4ae38252 0xb541314ae586aa 0x2ba609d8a5895cf 0xf0c44b8add1141))) (q (q (w 0x3e444a8aa71126 0x1b1436c40f98752 0x2b764d9888c954f 0x12fa575c2cf0d39) (w 0x1aea576c545023a 0x3e635080f90be2 0x1b72577c6a50d75 0x27142d24af18d8a)) (q (w 0x2bd61ae837495e7 0x1aea57bca0f0b3d 0x2bee2f88af98d42 0x1ae257eca070b3d) (w 0x213436c4aff8d42 0x2c0625f87d10e46 0x167a581c4810b49 0x27d42cf4b059582)))) (q (q (q (w 0x1a8c27886b8960f 0x88417e89048d73 0x1fec3db4b09923a 0x1d3e393874e9617) (w 0xdec1bc834706c9 0x2c3e24385a2961b 0x2132588c1111159 0x1b642628b139432)) (q (w 0x17542ec863d071e 0x1b7433e84be962b 0x1c9442687d3162f 0x1c963c287870e46) (w 0x1c4e38987110019 0xe3c3c2c6a10ba5 0x18f43c247d38c7a 0x12fc4f784d89633))) (q (q (w 0xa541b94b1b8942 0x63c0eb4b1d8536 0x2c8619086dc963f 0x1b62591c779103d) (w 0x203c3224b258862 0x203e20987bb0e1a 0x2c9e1138ae705e9 0xe9c20c841b1571)) (q (w 0x1e142ea80410036 0x2cae16782e89653 0x2c9c16a831d0d39 0x1db2596c22704c6) (w 0xb4c00d476d8e4e 0x2cc610e8262965f 0xf9a594c6a11651 0x23f4494806f0c26))))))) (q (q (q (q (q (q (w 0x1c8408b87b11236 0x1b6413c8849162a 0x2ca431a863d165a 0xea41c4849f0d42) (w 0x1b542f985f100b2 0x88425b83c30d8a 0x1afc2708b28962b 0x18f4594c3890d42)) (q (w 0x1f44391884d0db2 0x17c402c8b150976 0xf0c36286d50be6 0x184c1f44b15896e) (w 0x2cd60378b338902 0x18d413c84e11659 0x1a843c285d90d7e 0x17cc2f88b15071e))) (q (q (w 0x63c0dd4b158a86 0x1c9e3938788966f 0x3e23c4cabb04ad 0x8445974abb962a) (w 0x2caa58ac2e705d6 0x2cb41b58b2f841a 0x1645944b399366 0x6c2598b2c9653)) (q (w 0x1a842ec820d0422 0x13140828ac6965b 0x1f44596838f0ba2 0x18f436c884d0e46) (w 0x17c402c83890c6a 0x1b1435085430be6 0x17cc2f88b291576 0x1c8e36a83c3096e)))) (q (q (q (w 0xf8255dcab10b49 0x1dcc12b4b298902 0x2cb633e86d88ee7 0x104a59dc2211205) (w 0xcd41314b3d8f7e 0xd3419d8262967f 0x2d0633e86dc8677 0x1c843e788490976)) (q (w 0x209e41488269687 0x6442984b458fee 0x2b462598ad08a63 0x1aea5a3c27505d5) (w 0x2d2e34f8b498e06 0x1d343dac8290f69 0x2c4608b8b108e9b 0x21c25a6cac90981))) (q (q (w 0x2d462408b4f890e 0x2d225a9c64b0de5 0x17525aac69f0be2 0xe3c2604b578c96) (w 0x2d6e33f86fa96b3 0x1c36386870b0019 0x2d7617e82211229 0x1afc270c4e11671)) (q (w 0xbf44968a2f0d76 0x17cc2f88221122a 0xd8c1b84b39934a 0x1c8c5aa8b3896bf) (w 0x151425f472381f2 0x1c725b0c8c51673 0x1c2a19dc2cf0676 0x167a385c00d0f46))))) (q (q (q (q (w 0x7b42cf471d8a8a 0xcec46285450f47 0x2d7449689a5044e 0x1641d48389141e) (w 0x1c8c4c184a101f2 0xd544d94a0f8d42 0xcee113833a96bb 0x2d8e3c2838f0975)) (q (w 0x22da5b2c3631365 0x247c350833b0f46 0x1fcc110890705fa 0x283c2a180590712) (w 0x2d9e07c872312fa 0x145c36c83ed1631 0x166435086bf0d8a 0x1c8c25b85f30be2))) (q (q (w 0x1c844248a0f0a86 0x5a458343ed96ce 0xea42508b1b09b2 0x3e4507854307da) (w 0x1c8616a831e87db 0xfb2391c4a109b1 0x2d744dd43ed96aa 0x21263eb885509b2)) (q (w 0x133a507c01d0e25 0x25fa58cc1050a66 0x84400d4b678902 0x167a5b4c69d095e) (w 0xe942ec4b6b8fe2 0x2dbe27886be96db 0x2da258ac6a51629 0xf4421082630636)))) (q (q (q (w 0xbac13a84f10a0e 0x89c1678ac70d7e 0x17c402c83891482 0x2daa18dc6a50be6) (w 0x22d439481ed0a96 0xea41c4833b1092 0x25bc35280f900b2 0xfb45aa831b12ea)) (q (w 0x17cc27089668677 0x1a942f886bf12de 0xcec1f6831b15f6 0x3e41f68b090637) (w 0xfb634782f48677 0x3b2270c18d0371 0x2d9c53d4729814e 0xb0407648498792))) (q (q (w 0x29ee1b18a9c9483 0x2a7626f89f50b45 0xc6257dc1531199 0xe742654b09874a) (w 0x12bc16b869c96cf 0x4ac0c6810296d3 0x2af25b5c4af05ae 0x1ebc1f18b71871e)) (q (w 0x2a743eb816d10ae 0x120420a842109be 0x29ec46443e39252 0x247c48d83e302a6) (w 0x16642f985f10752 0x1a8c18d8b5501f2 0xefc1e484670676 0x88453d88c68637)))))) (q (q (q (q (q (w 0x54c1f1c3c908ce 0x79c1f14b558b32 0x88448884810b46 0x137c3eb88570fe2) (w 0x241c2cc83a916aa 0x8841df8b3b0792 0x3e607c831b05fa 0x1a8c1c48b6f07a1)) (q (w 0x1642f8833b01f2 0x17c419d86a31542 0xc6e2a28b1a81f3 0x184c3d78b7107c1) (w 0x1f5c4d488570902 0x260c4b289150e46 0x1a8435d870312ea 0xe241d483d1082a))) (q (q (w 0x13fc547433b80b2 0xf8a19dc33b07c7 0xcea1f1c0f90be2 0x3e411085f10be6) (w 0x2a8625a869c8677 0x2a0218dc11d0635 0x144c5474a818a16 0x1afa5aac5f101f2)) (q (w 0xf4434f8b7189fe 0x2d5419d8421134a 0x17c402c83891502 0x144c35f433b81f2) (w 0x2dce0c681d296ab 0x12842a28a5715d9 0x75607d81d494af 0x19125bac72505c9)))) (q (q (q (w 0x198440b88451022 0x9ac1ac844f0cd6 0x1bec37b862d085a 0x216c36c86dd0b36) (w 0x215c41d88470fe2 0x1b1426f87d70fb6 0xcb40f18b049023 0xf442338a7a96ef)) (q (w 0x13fc28988d114f7 0x17c402c83890d7e 0x2de635080f90b32 0x2c8a5bdcb5507a1) (w 0xa44343866103f6 0x19ac19282df089e 0x1bdc4da862d04d6 0x20c436c86dd0b36))) (q (q (w 0x1fec42387f110b6 0x1f6c3ef88571076 0x12843918b1b0fae 0x2de4418c5430d8a) (w 0x2c8e19d83a90bbe 0x233c27f851314f5 0x1641c48a810d7e 0x1a8407c85990be2)) (q (w 0x12ac2724a7b9646 0xe242108b7a9647 0x1ecc02e8b3296f3 0x1fd4549883b02e6) (w 0x1b145bb859b116a 0x2c9a5bdc4811062 0x26d41aa8ab704ca 0x2df63fc87fb10be))))) (q (q (q (q (w 0x2dfe320832b0db5 0x205c3bb82570cc2 0x21143f7835906ae 0x1ef43e186f7136a) (w 0x20ec209884710b6 0x1f6c2a3853710ae 0x1b1426f88110fae 0x20c4475893312da)) (q (w 0x168c24089709023 0x11e42cd4b818386 0x20cc3df84130a8e 0x6c00e800d0e22) (w 0x136424f84a71572 0x1bec42d883b0fb6 0x25b436286d51702 0x5640ab88eb1266))) (q (q (w 0x19842a38b7a8e23 0x1f0c1ac84a70826 0x1bdc4da84d9102e 0x217c3eb88450fde) (w 0x1fec42b87710eee 0x1c443fc87f116fa 0x23ac48289551022 0x177c418896d1266)) (q (w 0xcec36285f30752 0x2a041108b7914f6 0x144c1e8844b083e 0x3e435085f10d7e) (w 0xf82388c0590712 0x21443d986d90fa6 0x1fe43fa87fb1076 0x25fc42486130b36)))) (q (q (q (w 0x259c4ab89070a86 0x1afc28983d10e22 0xe241d482211502 0x3e42f985f100b2) (w 0x2dc419d86c50d42 0x17ce35080f90be2 0x34a388c9f50b35 0x24c0be4777853a)) (q (w 0x1afa3e9c5130f7f 0x1b1456d47f98d4a 0x24742a184a11252 0x17cc19d83a9123e) (w 0x17c407c8a8107c6 0x17ce1a08b3e8677 0x2c9a408c21105d9 0x2b1c13a8263062a))) (q (q (w 0x108458a82270d4a 0x13543fc851307a2 0x1641c483e30676 0x2c1207cc0f90be2) (w 0x28ac339433b83de 0x196c15583e38dee 0x205e58986dc8ff3 0xcb408e8551099a)) (q (w 0x29ee3518b6e9093 0x1b0255cc29d01a9 0x188c35f4adb8c46 0x2c56350850d1627) (w 0x232259fc2310bd5 0x2dbe0a982f906c6 0xaec160831704c5 0xc5e1bc837505e6)))))))) (q (q (q (q (q (q (q (w 0x1bfe2f3867b0dfd 0xc5c1aa8b798ca6 0x20341f4848510d6 0x20ec3fd87af10b6) (w 0x1f5c3ed87df10ae 0xebc4948b6f09ba 0x140c48f891d0942 0x183403786bd09ee)) (q (w 0x249c491891b0e0e 0x2cbc131431785fa 0xebc26f4b6f8be6 0x2df634085e696f7) (w 0xc5c5c0c2cf05ed 0xba25c1cb150d42 0x1af25c2c6ed0b96 0x13dc35e4b878d4a))) (q (q (w 0x1a5413682e89713 0xd925c5c2730dda 0x12141f44b8d841a 0x205e40b84be971f) (w 0xbca5c8c6c50aa2 0x194c37b4b9386c6 0x2e5e16782f2972b 0x28e25ccc551097d)) (q (w 0x19da0c2c183030a 0x8341314b9b9456 0x2e7e1ae8361173b 0x24ac3588b2b1342) (w 0x1bda5d0c30305fa 0x28dc55b4ba39736 0x2e044954a378826 0xc0c17e8b83156f)))) (q (q (q (w 0x2e9641d885a9707 0x2e9e35185030d79 0x51e0a38ba98e0e 0x185c5d5c5c10bf5) (w 0x2ebe05381bc975b 0xfaa5d8c68f05e5 0x1c1c5c44bb39592 0x2e0c5d68ab6976b)) (q (w 0x247a55bc30305fa 0xd745b74b83976a 0x25f45dbc9b30536 0x2e0c5dcc7071712) (w 0x2eee55b82fd0d42 0x138a5dec29b05e9 0x139a5dfc4b10b02 0x26845db4bc18966))) (q (q (w 0x2eec49586af1256 0x2ede55b830305fa 0x1f6c41d885b1369 0x25cc5e1c9b71777) (w 0x2e825e2c9dd0d62 0xbf4495829b0be6 0x26aa5d0c3031342 0xdec42d8705136a)) (q (w 0x25cc4db87db1076 0x2f14595826d1742 0x17cc46e826302a6 0xd5414d836306ba) (w 0xc0c17e892b1342 0x26dc4f784be9743 0x24ac5d089b293df 0x2edc55b830305fa))))) (q (q (q (q (w 0x2ef61678bbc9743 0x2f161a289a50be5 0x8bc5de86170459 0x2a825dec70715de) (w 0x170c131863b084a 0x2bbc1678b2b041a 0x1c1c35286bd0a06 0x109431c8aa08b87)) (q (w 0xd742e185f30c76 0x5400b82251366 0xb3c35e8503177a 0x170e38384d70d4a) (w 0x17b4550c7fb1019 0x2dec3298bbd8fbe 0xebc1b188c902a6 0x98c1378378978f))) (q (q (w 0x24a45e382f505aa 0x1af4300850d1236 0x249c38382150d76 0x2f2617e822b1246) (w 0x154442b87cd097d 0x22b45e5cb110fae 0x98c0a9834709b6 0xd8c1ae84a11192)) (q (w 0x1a8c51782f5123a 0xbf44938bc90d1e 0x12845e589b69793 0x2f2e45686a3123a) (w 0x98a5e6c6170d75 0x2f325e7c337068e 0x2f4e3838bd18d42 0x170c5e4822f045a)))) (q (q (q (w 0xa5414d83789793 0x176a5e4c7071792 0x1c1c1ba4bd5871e 0x246c5e3892897af) (w 0x1aec35e86010a1a 0x6725e3c70705fa 0x9c40da81bd0ab6 0x2f1c5178bcb06f6)) (q (w 0xd74464826302a6 0x3c0a38bd706c6 0x8bc491822d002a 0xbf4493821502ba) (w 0x24720a3c707163a 0x2f343518a2f1786 0xd541b188c902a6 0x2f240a383750e0e))) (q (q (w 0x51e17e87070b86 0x2bba550caa10f6d 0x51c5d04b1d8c2e 0x2e4255bcab7176e) (w 0x170c5dc4ba18222 0x5ba2e1c6a51702 0x2dba3a6c3e90e9a 0xb3c179835d06c2)) (q (w 0xba41ae8b9c96df 0x2dbc11385f31366 0x2ede2e189a1059e 0x2eda5dcc05905ed) (w 0xd844d94bb78d5e 0x1abc5b7822d1787 0x2edc1678bb91342 0x199a2e1c5c3045e)))))) (q (q (q (q (q (w 0xc0c2e14b6f88ca 0x2ede13b81bc8b87 0x2f1e32e865f1471 0x2ada5e4c6810bd5) (w 0x1a8435e45c38b86 0x24aa5e5c50d156f 0x2f5e17e83030d42 0x2f5c5c18147062d)) (q (w 0x170c49587071796 0x2f320a3c30305fa 0xbf42e1892b0e0e 0x24ac35081470606) (w 0x51e18182fd0b86 0x17e218bc9c107cd 0x187435f45c38b82 0x2f2e41d88249707))) (q (q (w 0xbd45ebc29b0459 0x2f6e34d8a6b17b3 0x5ea5eec32d05c9 0x2ee45eb4bdf80a2) (w 0x2f5e27382f705ea 0xbd414d8bdf0459 0x1c1c57c4be185ee 0xdec1b08bce97c7)) (q (w 0x2f0c2f94be586f2 0xbe25f4cb2b17cf 0x2ef426c4beb852a 0x194c2f64bbd8ca6) (w 0x2ef61d78bbc97db 0x2de25f7c67b0bcd 0x20ec3fd885b101a 0xd5426c87db0fbe)))) (q (q (q (w 0x2ef410a82f88fbf 0x2f8c30088a10fbe 0x166435989e9075e 0x22545c488970942) (w 0x1c1c35086bd0a06 0x2de62a886dc8fbf 0x2ef62b484910b75 0x2e8a5d2cba51011)) (q (w 0x20a44054ba38d8a 0x16042ad85b69017 0x2fc63838ab697c7 0x275254ac0891529) (w 0x2fd61968bf38aa2 0x60405d80bd0f11 0x7840e681d10306 0x6062888ab68177))) (q (q (w 0x1e2638381470fbe 0x226c3efc7070301 0x17fa3c4c1470f12 0xbda55bc6510752) (w 0x215c3b48237042a 0xc404b4bf790aa 0x5ec0bb82f700a2 0x5ec018817697f3)) (q (w 0x2ff630b8a8e97f7 0x2f2c3d94bff8a22 0xdec16083648f67 0x3241524bcb86ea) (w 0x300e11382f29803 0x20e23c4cbd30f11 0x29f635a86dd14fa 0x227c5f34bd38d8a))))) (q (q (q (q (w 0x301645182ff111a 0x2f4a603c9bf1069 0x27b435a4c098aa2 0xd8417f8adc9817) (w 0x1ad460384da95bb 0xd741314c078942 0x303e0c7831e981b 0x2cba608cc0b1369)) (q (w 0x227c1ae82630d5e 0x2b7617f888d15ba 0x6a609c4ed1645 0x139427480ff1772) (w 0x228c6028adc982b 0xc401982e695bb 0x223456e89b2980b 0x1e240a388a305fe))) (q (q (w 0x1ad453284be828f 0x29965ea83ea8f13 0x18ec31a86ed1349 0x2cac1bd826d04c6) (w 0x13e40bd4add978a 0x1a7426a84b500a2 0x18ec2128639128e 0x4e41368263182f)) (q (w 0x293c595837b024a 0x2fcc4b74c19859e 0x14426a4bf38a0a 0x22fc5f9817702f6) (w 0xc841a185f3128e 0x305a26acadd1832 0x25aa5f9c139024a 0x25e260bc9710ca6)))) (q (q (q (w 0x258260cc96b0942 0x2e7260dc97f075e 0xdac5278b2b17e6 0xa6c167835d09aa) (w 0xa6e5c089b306aa 0x17ea26ac29714a1 0xb4426a4a5180a6 0xbbe1bd82eb05de)) (q (w 0x2e763fd87b707d1 0x1edc3fd883f0d69 0x307653a8b9897e7 0x176260fc13909a1) (w 0x1a641744c21806a 0x30962ea8c238d16 0xbb2613c48507d5 0xde2614c68b0d32))) (q (q (w 0x111c05b4c2b8532 0x1c6e38d800c985b 0xa6a617c2730bb5 0x8ac17b429b8d5e) (w 0xde41b085f29863 0x1abc4084c3386f6 0x30d610882e69023 0x3ba61bc0c903b5)) (q (w 0x2f0c1314c398186 0x1ecc1f44c3b8da2 0x1ece24286530cee 0x307261ec05105ed) (w 0xf1c2054c1d8942 0x2d1e5a382ec987f 0x310610a835505f1 0xbca621c6530ce5))))))) (q (q (q (q (q (q (w 0x1b0c3794c4586aa 0xacc4504c478c7a 0xacc4d44c4990c6 0xacc4b84c4b9106) (w 0xa9c1b84c4d90e6 0x14402a80e6989f 0x4442508b9098a3 0xa6e14d814698a7)) (q (w 0x1afc56385cf0631 0x202641d8808958f 0x31561b08beb06f1 0x315e1a4833904c6) (w 0xa6c17f89270e0a 0x2f3c14b8bea98b3 0x30244568beb97ca 0x24a262dc321124e))) (q (q (w 0xa6c17f8c5d8c22 0x318616a82f498bf 0x31644968c5f18b5 0x246a62dc2ff0536) (w 0x2fec2f6850f075e 0x894491801b0ca6 0xbe416b8215164e 0xd1c42b880505ea)) (q (w 0x1ad44568835179e 0xdac49486111812 0xc84493891918b6 0xbfc14d8c59125a) (w 0x316e1aa8c10900b 0x49c00d805105f2 0x24640bb817b17f6 0x6a62fc91d0a0a)))) (q (q (q (w 0x317462f4c6380a2 0xa6c62c892d100a 0xce4131480585fe 0x14c00d4c598692) (w 0x317634d82d709ce 0x28d404b849501d9 0x98c116827b0bbe 0x3fc1b08051124e)) (q (w 0x1442138ab90036 0x16042c2835d06d2 0x305417a82f70b0e 0x5dc0bd8bfb18ba) (w 0x8bc402891f09f2 0xa6c17f89271232 0x28d635386ec900b 0x20ec42d86fb0d86))) (q (q (w 0x1ad46088839125a 0x24a4131861104e6 0xdd41aa835d06c2 0xa6c17f892706f6) (w 0x2fec6314839900a 0x12145324c5f82f6 0x317c287891b00da 0xb04136827310d6)) (q (w 0xb5416b829504c6 0xbd417c868f0d32 0x1fec3db8c5b06e2 0x249c48c86b5107e) (w 0x1844382892d100a 0xa6c17f88391252 0x20162e085da8f6f 0x25c05584951481))))) (q (q (q (q (w 0x8b42138ab90786 0x16042c282631782 0xd741b08c5f00a2 0xbd417b8c1506c6) (w 0x5dc0bd8bfb18ba 0x17fc4cb483989f2 0x299608e8b989483 0x14ec3208659146d)) (q (w 0x1b6c4da86f70a9a 0x20ec423885b15e2 0x267c3eb87db10ae 0x1b144d388f9129a) (w 0x17da3ebc7051356 0xd544ea4a378b82 0x52416b82f5182b 0x230c19084b70aa2))) (q (q (w 0x315462c89ab179e 0x31765fd81771342 0x2e8c32886531481 0x184c1598a41890a) (w 0x22044b18699134e 0x26c44de82f700a6 0x25cc0938c5f0036 0x5dc0bd8bfb18ba)) (q (w 0x315462c89ab129e 0x31763db829b1342 0x3174282884912e5 0x316446189ab0d8a) (w 0x24ac62a89a1179e 0x27ba62ec7b70536 0x26c05d49ef8942 0x7843ab875b035e)))) (q (q (q (w 0xe3c30c84028137 0x1f463e884c30177 0x2f4070847f0309 0x26c0e681d10346) (w 0x26e0f087370eb6 0x2740c2865b0525 0x7840d681af038a 0x8dc3008a36813b)) (q (w 0x130c3e7884b0ed6 0x26c04e82e10176 0x1f4441d87570ef6 0x122c10a85b908d2) (w 0x25c17b8be1077e 0x128400a82d70896 0x25cc0a488c3084e 0x15942b685690ab2))) (q (q (w 0x267c11786f10a66 0xa9c47c894d129e 0xd8c46e89a706aa 0xb04440827304ca) (w 0x31541ba835d04c6 0x2fec62e837b1342 0x5ec02e8177020a 0x26e3db829b1256)) (q (w 0x1a3c34c8bd50981 0x2fd44618a9717f2 0x13544a7822f0942 0xd7413182730582) (w 0x5dc082837b18aa 0x1bec42a88570f9a 0x26c4d586c51342 0x24ac62e837506aa)))))) (q (q (q (q (q (w 0x290204ec7b70536 0x14c4b186990c26 0x317c00d89bd05ee 0x26ac04e8973024e) (w 0x5dc0bd8bfb0136 0x22044d382a7129e 0xdd41ae82630582 0x31741bd89a118aa)) (q (w 0x1a9c402409b8f6e 0xfac1d7838f132e 0x1f3c42587b107d2 0x15b4461811d099a) (w 0x1a1a04ec6f10a66 0x20045fb85bf05ba 0x1c5c2ed87ef0d1e 0xe540ab800d0b82))) (q (q (w 0xfac26d83b1071e 0x1ebc41787db07d2 0x265c42b884b1076 0x194c42a885910b6) (w 0x26ac3628ba30df6 0x1b424284a1013a 0x14144f389730c26 0xb0413988810136)) (q (w 0x13544d388dd04c6 0xa9c1aa836306ba 0x166462e837b06ea 0x23e44a689a1133e) (w 0x1edc14d892b18aa 0xbe416b8c5e8137 0x19442ff409d85ea 0xebc33b89970177)))) (q (q (q (w 0x136434c82b3090a 0x1d430982f71102 0x2a4c4b1805100a6 0x12845fa88c3152e) (w 0x215c410817b02ee 0x216c41d87db10aa 0x2741aa86c50df6 0x26414040bd929e)) (q (w 0xb94070863d03fa 0xb1c15984850db6 0x22044b1832d03c2 0x26c44de88c305ee) (w 0x25cc093813318be 0x211c39a8781017a 0x98c37d885510ae 0xd841b5836d11ba))) (q (q (w 0x2741aa836306ba 0x5dc0bd810500ba 0x276362894f1342 0x89c26c83af132d) (w 0xdac5e787d705f2 0x2f625089a10642 0x2e8c1158653132d 0x22040de84851526)) (q (w 0x2a4413182c104e2 0xbd417c837105aa 0x184c4a789a1189e 0xbc05380968347) (w 0x7165498173037a 0x16c0ce81710371 0x17fc333846d083e 0x5411582f70d32))))) (q (q (q (q (w 0xea41d78997038a 0x216c41d87db09b2 0xd741b086fb04c6 0x6fc05e81a306aa) (w 0x269c4a789a1045e 0x143c38289ab0d8a 0x12842d6859913ce 0x98a05ec50512e6)) (q (w 0x63c02a8bcf038a 0x76c0eb82f9053a 0x230c05e88dd06c6 0x16b42d389731092) (w 0x1b1404e85050a1e 0x26c38289ab134e 0x24ac4a789a1045e 0x134204dc7b70536))) (q (q (w 0xd8c17c409d806a 0x68e3628848817b 0x253c04d88391301 0x26e3db822f1342) (w 0x5da0e2c7a10eb9 0x1f7c04d41e1820a 0xa4e3508b888137 0xa6e44683031255)) (q (w 0xb7617f82fd1145 0xea4273429b8536 0x26e04d814685c3 0x51e30a861112c1) (w 0x1bb223fc6910bb5 0xbac17786950c6a 0x2ae2177c34506ea 0x1543bb44c380aa)))) (q (q (q (w 0x1b4e31d86d28e6b 0xf52332c6370cc9 0xe241e943d58712 0xf461c483d087a7) (w 0xe9a25ac38b0969 0x13d44eb43a7870e 0x199e31b86668e6f 0x2caa327c6350c9d)) (q (w 0x18dc5b747578d4a 0x1bd609886f48eb7 0x1912323c62d0c8d 0x7dc10b46458c5a) (w 0xb360fc82cc842f 0xee21cbc37f072d 0xe041dd43b98702 0x198631786608777))) (q (q (w 0x29ca2dfc6310b7d 0x1ab454f475d80fe 0x1dde3538b568ed7 0x307a3bdc6ad16d9) (w 0x54c5bd47b78d62 0x1f461a78b8a8f9f 0x2b123ebc635157d 0x152c5bb47db8d5a)) (q (w 0x20e63178bc6900b 0x323d9c6050f65 0x1c3c00647178e2e 0x3638a800c8e1f) (w 0x95a016c71f0059 0x1dc412b47158ede 0x95e3ba82568e3f 0xc4a166c77f0599))))))))) (q (q (q (q (q (q (q (q (w 0x1eec20943138f22 0x1dc63de84128edf 0x104a3bac7c10825 0x1f14209477f8f86) (w 0x1e463e384588827 0x148a22cc7c908b1 0x1f9429147bb8fc6 0x148e3f385228f7b)) (q (w 0x16fa3e0c7ff0b7d 0x20042df47c39006 0x1a1e41786868b7f 0x1e42189c8570625) (w 0x215c3dd479190ae 0xb6425802c8f77 0x1a1a3dec84b0f79 0x20a422c46879096))) (q (q (w 0x1ce63fd873888b3 0x1cea3acc7a10eb1 0x210c38a473b8f42 0x1dbe421876e8e2b) (w 0x1c7a387c8450e1d 0x21143b8471f908a 0x1cae419872a8ee3 0x1e323b1c8330ec5)) (q (w 0x20cc3d5478d9066 0x1eae41987c08f43 0x323d2c81b0f49 0x206c12b400d9036) (w 0x1dd640d877484af 0x1cca396c7ef0e59 0x1fbc38b47338fde 0x1dfe3f7877e8e2f)))) (q (q (q (w 0x1d9a3a9c79f0ea5 0x1e7c3b047678f3e 0x1e3e3cf878e8ec3 0x6a3cfc9470035) (w 0xe2c00d441d883a 0xe1e1c3801a8717 0x6a3e0c8e70035 0xdf400d47c5928a)) (q (w 0xe261c4801a86fb 0x6a1c6c38d0035 0x108c00d4417882e 0x1f1e480801a8847) (w 0x6a3e4c9310035 0x254c00d47e3926a 0x1f9e4a5801a8fcb 0x6a3f7c9390035))) (q (q (w 0x224400d47fb9282 0x200649e801a8fff 0x6a401c9190035 0x22c400d481b90de) (w 0x6600c84268037 0x109a009c013084d 0x7ec3e14017802e 0x16fe0fd85be884f)) (q (w 0x1f423d5c1fb0f55 0x2c9c17c47c38d56 0x5c00c8a528fa3 0xbb2414c9a10026) (w 0x1f1a417c20905a6 0x248a419c127026e 0x1c4a41dc91b075e 0x136c26f84a90762))))) (q (q (q (q (w 0x24a432989229087 0x29ac10f838a908b 0x215611085f89097 0xdd415d82c11819) (w 0xd841bc485786f6 0x215c62c82bb10df 0x22c61c784d29123 0x239e14b82a101cd)) (q (w 0x2a1a480c03d05d1 0xfaa48cc4a50946 0x2aec1f549318902 0x1bbc1398a4a926b) (w 0x13c435e49398de2 0xaec131493d8d46 0xd541b849418582 0x11dc23e8412928b))) (q (q (w 0x162c2588acc928f 0x14d4209494b8d9e 0x26844a08880929f 0x1dfc409864692a7) (w 0x26c64a385a29027 0x13024dec36305e9 0x14d425d49d7820a 0x292e29a859e9483)) (q (w 0x28144e889bb097d 0x29ce2cf87f30fe2 0x26c2543c6d10ddd 0xb0405b49b19496) (w 0x15bc1cc4a938882 0x16342c58828952f 0x19c462386f6953f 0x1b342a08a389573)))) (q (q (q (w 0x1bf437d859b0cb2 0x2140784abb94d2 0x1e461c4abf8146 0x2b3605380e6958b) (w 0x1bea593c47d0b49 0x6740dd4b5786ae 0x2dbe2a185a496db 0x18b431986db1345)) (q (w 0xcc63c9833096ef 0x12fa3c9c70906f5 0x13bc2674b7b82be 0x2f1e36486dc9717) (w 0x2b145294327864e 0xa2437c4abf957e 0xdfc25d4ac5850e 0xa2437e4bf78706))) (q (q (w 0xf0c2714287850e 0x12ac27784e497f3 0x30061b38c00981b 0x231260fc04b0bd5) (w 0x293a61cc3450686 0x307a623c6ab068a 0xd1459540498092 0x12ac5c54c1f8d56)) (q (w 0x18cc31786f69717 0x317e1e185f698bb 0x1bda631c4ab09a5 0xe1a632c5a3089e) (w 0x13bc2904c678082 0x2c2c41f4c698956 0x31b61aa86fa98d7 0x20f2637c6cd0df1)))))) (q (q (q (q (q (w 0x641c44c719016 0x207e40f866098e7 0x6400980170fdd 0x2ac41f54c7592fa) (w 0x139a63bc5a31563 0x12ac2734c79878a 0x2ace55985a498f7 0x1bca63ec9d10df9)) (q (w 0x2e9437e4c7f8da2 0xd0c09f8a4e974b 0x20743304c818d62 0x13bc2558bf89907) (w 0x321625984ea97f3 0x29ca643c6c51609 0x2902644c5450222 0x31f43f84a418946))) (q (q (w 0x12ac27884ce98fb 0x32361c78c769917 0x139a647c5430b3d 0x2ac42cd4c91879e) (w 0x2aee32d8aba9563 0xf161de83c518e5 0x1312639c12d0711 0xd42014c93940e)) (q (w 0x4b42684c958816 0x167c50384be992f 0x240648082ea9933 0x167a64dc2790de5) (w 0x12cc1c54c9d942a 0x32864fb86f6993f 0x1b1437b4ca38b3e 0x329e22f8666994b)))) (q (q (q (w 0xee2654cbf71265 0x11342f343b9809a 0x24ba655c5a3089e 0x32b61c0837f07c2) (w 0x32be077802f01d9 0x29f2658c21905e5 0x298c35a4a7d8cfa 0x167c65ac7f51967)) (q (w 0x32e627f86bc996f 0x15ea65dc4810b35 0x20fa2bdc57f0832 0x4c452c457f942a) (w 0x7c424185a2997b 0x3bc01780b6997f 0x122c2dc4cc181da 0x194c36289d88b73))) (q (q (w 0x194c36283e293b3 0x285e3808a1687c7 0xdc22281b3016d 0x330e07480ef04e2) (w 0x1e22662c6a309a1 0x1f43e34cc78942 0x5dc0bd81251993 0x175430c8be09997)) (q (w 0x9b437686910d2a 0x3164131837b0c96 0x1c14353836106ba 0x33225f0c50f121e) (w 0x2a540bb817b0246 0x33261e18bc0952b 0x1f44198bf51209 0x2a54455817702f6))))) (q (q (q (q (w 0x4d40be4ccd86aa 0x23f46658ccf8112 0x143c5f08915199a 0xbbe35582ee97c3) (w 0x5ec03e8a490f8d 0x2f865f0850f17f6 0x2f5a665cc5706e9 0x1443e34ccd8a42)) (q (w 0x334e2998cc699a3 0x315442b87c30589 0x243c38283451866 0x33562888a169867) (w 0x25a66bc5650631 0x5dc0bd8149002a 0x9cc1624cd997f6 0xdd4378836119b7))) (q (q (w 0x224453c834b0ada 0x332a66ec90f0e0a 0x12dc66c4ccb86c6 0x139c029883299b3) (w 0x337e255817702f6 0x337c2cb84190935 0x15942dd85b708ba 0x1bc266cccd9120a)) (q (w 0x315462c837b19b6 0x334a66dc90f1122 0x4744888cdb0c1e 0x336427c89f3120e) (w 0x224466e88ab1996 0x23f466a89130e0a 0x240c2cc890f1866 0x209c3384c3397c2)))) (q (q (q (w 0x336642f86fc9997 0x275266dcbfd1215 0x1c1c3604cdd8a66 0x27cc0bd4ce18a22) (w 0x310437c4ce38b32 0xebc36286530bda 0x339e1aa89b499cb 0x242c1158ce985f2)) (q (w 0x299c4e887c719ca 0x22ac41a8123025e 0x13e44838c1d0d6a 0x30cc48a810502f6) (w 0x244c0b98be11206 0x338e4888ce30fbe 0x18043078ce11225 0x2f84481891119c6))) (q (q (w 0x30245f588aa99c7 0xdd25f5c90f0642 0x2fae5f58ceb86c6 0x76c02780e3012d) (w 0x2e341b840e386da 0x243c60282e701c6 0xbc02787c681c7 0x6f40dc818d03b6)) (q (w 0x23f442488ab06c6 0xa7417c40e381c6 0x30240ed88ab179e 0x169c071832106d6) (w 0x5c44898beb0b5a 0x1b14671890f0a22 0x38e5f08c33122a 0x48c3e380510179))))))) (q (q (q (q (q (q (w 0x30cc48a8c1d1156 0x5dc0828bfb19c6 0xaec5e7418d81c6 0xebc3d988ab10d2) (w 0x2ff4488890b1722 0xdd41bc8321054e 0xa7638384a1121e 0xc841a38b911155)) (q (w 0xebc3d945ad8942 0x24444348cdb0f67 0x16b41bd8bcb054e 0x174487829d06ca) (w 0x63448987071206 0x24545f08177020a 0x38e0718ce31866 0xb5c3b98a0f0f8d))) (q (q (w 0x242c3e882f504ca 0xbe426c8051075e 0xd541ac8357137e 0x304441a815902ae) (w 0x238448786b5180e 0x636250890d11fe 0x231c0c687df1225 0x30cc48a8ce301c6)) (q (w 0xf4a071cbe11206 0x139c2c2818d80a6 0x1c1c149429d89ca 0x16b607189070527) (w 0xbd417c82d719a1 0x30441aa8a0f97f6 0x241c2d6891309f2 0x30cc48a8ce301c6)))) (q (q (q (w 0x16b60288a5081c7 0x3384489860f1221 0x2f8448180e30c02 0x20cc0288ce881c7) (w 0x1ad441a89d102ee 0x16b4419817694a3 0x1804304890b0b82 0x24545f0890314a2)) (q (w 0x27cc4828ce31866 0x2ea4489859901c6 0x5ea071c0e3120a 0x294641989f3987a) (w 0x274448580bb0df9 0x168c55a87f1075e 0x21a41aa81ef0906 0x1d4029890305f2))) (q (q (w 0x1a6402e807d00a2 0x337c528890702f6 0x22ac41980e31212 0x294630080bb8266) (w 0x242c5c6c5c10b59 0x2a044894be18c12 0x1f448180bb17c2 0x5dc4198a5102f6)) (q (w 0xbdc02881788177 0x294633e84da9067 0x2fae2cf89f509b5 0x168a602c7030d79) (w 0xbd2619c6b50afe 0x1b144024c3d8d36 0x152c19689d4900b 0xcb433e8b0499a3))))) (q (q (q (q (w 0x167c3f98a0514ca 0x283c0bd4cdb8a86 0xa7c2fa822c941f 0x183c35a45f580b2) (w 0x183c2408c3299bf 0x301634f8c0499c7 0x150c58282e314e5 0x48c3e34ce98d8a)) (q (w 0x2fec676c86900ea 0x22ac0f4817b02ee 0x2ec482880519d2 0x24541b188c706aa) (w 0x283c0718909180a 0x7a467688aa99d3 0x338c4884ced83c6 0x15144558a951206))) (q (q (w 0x2fec0828ced14e6 0x33a4489817b02ee 0x283c1aa8363118e 0x2ec48280e31212) (w 0x283e3118a8e8177 0x12fa54aca6b09cd 0x1f3436e8ce985c6 0x1f41c54ced908e)) (q (w 0x33c6098817699df 0xf4a679c0bb11fa 0x33de2728cf588c6 0x33ee2598cf989ce) (w 0x179a67ec07502f5 0x1bf267fc655075a 0x4943e34d018ca6 0x33f4681c177026a)))) (q (q (q (w 0x19dc5a285a49a0b 0x32d665a871c9a0f 0x34160f78d0510d1 0x2f82684c12502ed) (w 0x1fd453186b50c02 0x21a448184830b4a 0x2f860bc807500fa 0x2f840828b5d14e5)) (q (w 0x2f862a28d051a06 0x2412681c05302f5 0x23f467988ab17c2 0x2f8607189090176) (w 0xcbc3b9865b1945 0x1fcc4e183270dba 0xc9e36285451362 0x244448688ff11c2))) (q (q (w 0x2e1a197c9051a0a 0x1e3419789150e06 0x2f8448983070f1e 0x24240ae8cf31156) (w 0xc1e05d88fd01c6 0xcbe3588139149d 0x23f4183813902ed 0x19f45f540bb8176)) (q (w 0x30a42ec4307960a 0x2f8616788109363 0x151448a8a591155 0x2ec28489050a86) (w 0x101a52cc0e31212 0x1f40b94cf388e2 0x2bce57986de9a0b 0x1bd4190833b1155)))))) (q (q (q (q (q (w 0x1abc6238915149e 0x245404786c510d2 0x1f1c1698c4702e6 0x2f8407189091a0a) (w 0x2a4c0744a5994b2 0x231c20380c301de 0x7bc0f1847110d2 0x13642cf859b0752)) (q (w 0x26fc3f98a939156 0x12fc30087cd140a 0x22ac3e38545198e 0x5c409a8131024a) (w 0x38c4848a59020a 0x241c28489050942 0x2ec289891309fa 0x78c4de88c694b3))) (q (q (w 0x1f1c09180fd1156 0x242c301891097c3 0xd8c17c8d0b8456 0x342e685805a9a1b) (w 0x2504687c0a701e1 0x31417c835d04c6 0x7a44348d0b00aa 0x2f845498d0d118e)) (q (w 0xea42388407007e 0x1fcc26c859f0b36 0x18043e68a05137e 0x4140b88cc7097e) (w 0x142448284a1121e 0x144c48984fd120e 0x1ea422983ba9527 0x47c4e8870f0dfa)))) (q (q (q (w 0x167c539804b0fe2 0x231c0f48af717d6 0x177c17a835506c6 0x2f8625088ff11c2) (w 0x2f663e382d717b1 0x298c37e85e10d69 0x2bdc3f887f513a2 0xd8c46381e90b3e)) (q (w 0x242c5ec82f906aa 0xb5c047886917c2 0xf5c3e3817301e6 0x2a4c68288fd0942) (w 0x144c48984fd120e 0x3522f0c509120a 0x2240b94bd988ce 0x17864848a930bc2))) (q (q (w 0xdc44878c611281 0x2f8613986f29527 0xbd45488695058a 0x2a4c353837105f2) (w 0x1b3451c4a938696 0x1bf437d84530cb6 0x34164df89d109b2 0x9dc1c789d70379)) (q (w 0x192c2e087770ba6 0x1ad430086031216 0x238468287cd106a 0x994250890d11fe) (w 0xd7413189110d4e 0xd2c549835506c2 0x151429a89151156 0x178429985430a82))))) (q (q (q (q (w 0x2414489890714b2 0x243c284851309fa 0x178605d80e31212 0x274450a8abb0df9) (w 0x275e35a8835107e 0x29c43481e919c5 0x275c4828133037a 0x243447f88e10c1e)) (q (w 0x9941aa834b0902 0xd84487835d04c6 0x2f9252cc363118e 0x244c381869f1272) (w 0xd2c487836114b2 0xb14072817294b3 0x2a4a072c1bd04e2 0x2966481890914b2))) (q (q (w 0x2a4e35a8ad5107d 0x342e4898abb8c1e 0x240c24083750e06 0x2964299834b1212) (w 0x120430789d69a1b 0x1c7c36686fa93af 0x196c4eb83050f16 0x166c3f889d10dfa)) (q (w 0xd841ae826304ca 0x15cc4828d0d06aa 0x23844878a590a66 0x12040ae890d11fe) (w 0x38c48485e11206 0x28ec3818adc8f17 0x275c576891311fa 0x1b5448688ff11c2)))) (q (q (q (w 0x243c1ae826304ca 0x26ec3f98a0506c2 0x78c2d187f113a2 0xd541b188c70902) (w 0x142c66f891293af 0x1fd453189d7120a 0xd8c46381e30b46 0x28b42f649d78902)) (q (w 0x242c1d786530cee 0x243c15382c10fa2 0x17b2516c2f9042a 0xebc329883514ce) (w 0xd243e8890b0d6a 0xbe410a860f121e 0x21a40f78ce294b3 0x120452c8371145a))) (q (q (w 0x13cc48989070c1e 0xdc2516c9d70a16 0x120455d4a598582 0x28b448285451577) (w 0x166a56ec9091206 0x34465028d0d8fe6 0x12844d988fd15da 0x2b7448984ff120e)) (q (w 0x275c51689050a8a 0x120405d878b1156 0x38c48485e11206 0x68c4d988fc8f17) (w 0x142c48284ff120e 0x231c0f1832693af 0x1e3c3c689d706c6 0x1acc2858305120a)))))))) (q (q (q (q (q (q (q (w 0x57448688ff11c2 0x24243c589150176 0x78c671430581c6 0x152c1828d0a864f) (w 0x24542f089030902 0xc1607189090f16 0x2a4a3c6c70906e9 0x183c07189090902)) (q (w 0x1e3e2f089031226 0x89c1a380e50f25 0xfa41d7890b0fa2 0x243c17c817300ba) (w 0x241c35a883f1616 0x150c48284f30266 0x120405d878f0a66 0xc1445580e31212))) (q (q (w 0x244c307878b122a 0x183c62d85e11206 0x24542f089031226 0x18f455340e58f16) (w 0x1a8430b85c10ba6 0x12ec4d6838f1216 0x1fc450289c3137e 0x12842a1859b0fe6)) (q (w 0x13fc2858907120a 0x12043c5891501ca 0x240c05d80e31212 0xd1c1b840bb8bc2) (w 0xc164e682f281cb 0x8542f0cbc91359 0x20d417c89bf14ce 0x182460886b506aa)))) (q (q (q (w 0xc845e9478b875e 0x2ee05d89108f1f 0x275e064847101dd 0x1a6c37985d109a5) (w 0x242a2e8c2eb0d2a 0x2f344854a2d8c2e 0x17dc07c85f895bb 0x194c56f8cd89793)) (q (w 0xf7c2f54cd9935a 0x1fc436e859b0cf6 0x26fc4e18b431016 0x12844d687d90fba) (w 0x5ca5a1c3af0a86 0x1e12685c12f0102 0x272a689c6170b82 0x50440849cb8546))) (q (q (w 0x345e1ce83189a2b 0x23f268cc22b1759 0x2ec44583011902 0xcdc4a08b0c9a37) (w 0x241468d88aa9a3b 0x167a68dc5430a96 0x2e7c4d94ad395a6 0x23f44878c1f173f)) (q (w 0x347e05d888b0602 0x231c42f81e71939 0x32761aa8363136a 0x346c64e85990f19) (w 0x222c4898d1f122a 0x7b4582478d8176 0x245445586c51a36 0x1e3419083450686))))) (q (q (q (q (w 0x222c489830111fa 0x17045e4478d8176 0x194c4858c9d8c2e 0x328c32889111a37) (w 0x244268fc78d0d8a 0x45c25f4d218ca6 0x24f4167890511fa 0x8541d7890705e6)) (q (w 0x188c2f485e71206 0x19ec33e86bb0c02 0x348437e86f706aa 0x1a7c38180bb1116) (w 0x245434f870315ba 0x281453389d11a3e 0x1e342cf87f30fe2 0x347e381893c95bb))) (q (q (w 0x1c6a691c6590ded 0x104c421814f02aa 0x115c3c84d25967a 0x26fc32c83ab08af) (w 0x1a8c28b479193a2 0x179a693c6bb0d82 0x18f46654a019402 0xd2c2d186f10fee)) (q (w 0x24544558d210902 0x150c2a2890b1222 0x1aec48286010c2e 0x332e3508533127a) (w 0x185c4e88b951215 0x24142d18a7b0fe2 0x244436285430902 0x332e6658703122a)))) (q (q (q (w 0x1bdc68dc6511a35 0x12042d187f113a2 0x245448886c51a43 0x34843c64d298e06) (w 0x26b45168d269a43 0x168c33e87f1137e 0x34a448884811a42 0x2ec1eb8ccb120e)) (q (w 0x332e56e878d0b32 0x1e3434f86230d75 0x2b6a690cccb1206 0x24542a189050a0e) (w 0x240c56e878d1a42 0x188c5514d219996 0x24542a189051a4f 0x332c4818d210e06))) (q (q (w 0x19c256ec78d15ba 0x28ae3298b951456 0x2d7a665c9d10ded 0x19d415386db0642) (w 0x1b1437b885d104e 0x181455189029a43 0xebc1f44d298c02 0x2a8c53d8903120e)) (q (w 0x34b625584ca9a57 0xfac1d7838f120e 0x188c35b890307d2 0x166c2998d291a56) (w 0x216c42f8aaf142a 0xb2694c6a1172a 0x1dbc692872f013e 0x136c2cd83ab0a3e)))))) (q (q (q (q (q (w 0x217c5548a1509be 0x7f437b885910b6 0x17544818907071e 0x17045518a7b0ba6) (w 0x18fc694890b0c2e 0x2384690863d0c82 0x7b40f8890d11fe 0x231c0b2816d02d2)) (q (w 0x2ec4458add03ce 0x1a8438189150d8a 0xb63c689111a36 0xb42408d271205) (w 0x1afa016c78d1222 0x5b6311809f89f6 0x32842cd84811206 0x1b142a189ef120e))) (q (q (w 0x211a28fcd1b0d42 0x147c482802d1996 0x245448886c51a36 0x5940b4878d0e06) (w 0xb605d888b15ba 0x22ac0168d1d1795 0x231c0f8886903da 0x2ec4458add03ce)) (q (w 0x13ec5c1402d921e 0x1cbe4a083708a3f 0x345a3b7c50116cd 0x243c5f3478d8a02) (w 0x2e0e1ae84d495bb 0x2caa5e5c153180d 0x1ebc1f44b839706 0x2b745cf8b2a97cf)))) (q (q (q (w 0xdea56ec90f0d5e 0x54c4f785331272 0x1a7c62c84f7120e 0x241408b890f142e) (w 0xb44848707174e 0x231c1b083011226 0x222c56e88fd06c6 0x2aac5ca4ca18176)) (q (w 0x54c488890b09b6 0x1aec48386170942 0x241436286a11712 0xb44848707174e) (w 0xd8c46383011226 0x2ec4458add11fa 0x231c6508914918f 0xb45f88908918f))) (q (q (w 0x2b7447e83011226 0x244a5f8c0bb1116 0x2b7447e83010d42 0x2fb2650c0bb1116) (w 0x299c5f6c2f9042a 0x21a40358b8e9997 0xdd41bc83371282 0x1ebc3e68a651156)) (q (w 0x185c48583af1996 0x244465086bb0c02 0x13dc48189070942 0x24144878bf10a1a) (w 0xb44848707174e 0x2b7447e83011226 0x22ae46380bb1116 0x28b41d78ccb17cd))))) (q (q (q (q (w 0x2244434806b090a 0x240c48389110c02 0x1a7c28684f70d76 0x231c4558915142e) (w 0x23f418089130e0e 0x2ec445890f15ba 0x2cba016c02d1212 0x129c5f540bb869a)) (q (w 0x271436f434d8a6e 0x21a62a3863f1606 0x22ae35085c10d39 0x231e265803f099d) (w 0x150c5fb4add8d46 0x2fc63288c9c971f 0x217c49f8bf78dfa 0x2c3a650cadf19b2))) (q (q (w 0xe7c18c4ccb83d2 0x183c5944d1b827a 0xb9a68ec37f0702 0x31ac1f34d218412) (w 0x34a635386ea98d7 0x84a695c6af105d 0xd2c3784d2f84f2 0x32a62a28ca89a63)) (q (w 0xa02699c34b0ddd 0x1bca69ac0af0c9a 0x5d269bc6a90ae6 0x34e609781bd005e) (w 0x139a69dc6250d81 0x5da69ec4e508c6 0x13c42724d3f8a22 0x350e2858c049a83)))) (q (q (q (w 0x32e26a2c08d02e5 0x79c2cf4d478d42 0x352e04d88fe9a93 0x2ca61bf83811651) (w 0x179a6a0c4ab1a81 0x187457f4d4d974a 0xe0c08b84c095ff 0x18945404d4f86fe)) (q (w 0x354e3148aa29aa3 0x932518c5131461 0x1ab45414d5580f6 0x355e3548a969507) (w 0x2c3a6acc4ab09de 0x183c5f94d5b83e2 0xd941b84bf39a3a 0x357e38285b69abb))) (q (q (w 0x24ca6b0c4910b69 0x14cc6944d638982 0x345e09c8d169a53 0x193a6b2c4af099d) (w 0x12bc5414d6784fe 0x35ae2e085d89ad3 0xdfc1c08c6b0d69 0x35be1ce84029adb)) (q (w 0x10e426586930dd5 0x193a21ac6a9086a 0x12c42724d7184fa 0x35d613687769ae7) (w 0x144c26c8ca1125d 0x32b2650c3830702 0x12044d686051382 0x179a6bbc383125e))))))) (q (q (q (q (q (w 0x194c3028cad1542 0x35e649783850702 0x1afa6bdc9f90df9 0x4cc6454d7d8c4a) (w 0x11742024d7f8d46 0x360e2798b229b03 0x361603d808706f9 0x345a6c3c1310371)) (q (w 0x32a44994d178a12 0x34b61ce8d2c9953 0xdf416b84b31999 0x33360bd809300fa) (w 0x3336666808902f5 0x13526b1c1391ac5 0x93417b82f905aa 0x24fc47f82210496))) (q (q (w 0x36264a186090c2a 0x174a6c5c6ad0995 0x361447f4d8d8d2e 0x183c6b64d8f85fe) (w 0x20ba6c8c94900ba 0xbda417c6af024a 0x8846c28d9385ae 0x182430a893f11fe)) (q (w 0x24bc6c8817a9b2b 0x3336547894d199a 0x1a5c2ec8d2f0ba5 0x110c2be4d2f8d1a) (w 0x12b462383190ba6 0x1bd43db81390d2e 0x281465486af059e 0x1bd445784d90fb2)))) (q (q (q (w 0xe0c1c082cf0d5e 0x32a649d8ccd126e 0xe041bf81e113f5 0x363a666cccd126e) (w 0x32a448b8177024e 0x32a60bd8ccd1266 0xdfc1c181051ac5 0x49c6c28d4a999b)) (q (w 0x5dc08284c11266 0xdfc1c18837140a 0x24ba6a5c17b1952 0x26c07180931b2a) (w 0x5ec6548d4b0d6a 0x32a6110824a81c7 0x5ea6a5c1271ad1 0x2a3c4a64d6380fa))) (q (q (w 0x35dc49d40e381c6 0x20cc5ed4d8f99aa 0xb926cbccc50d36 0x1ebc3938a67167e) (w 0x21b424283e50f72 0xe040bd805d00ea 0xf96497838506fe 0xf923dccd0318f5)) (q (w 0x24dc6c78951065a 0x22bc4f982c70f72 0x4e4099837d122e 0x365c0828127026e) (w 0xf9649f88ff0c02 0x1f3453389d119c9 0x21b60f084c08f73 0x25441bf83830f72))))) (q (q (q (q (w 0xf4a3dcc92f1b1e 0x139c27284631a06 0xd543298d4c915f 0x24dc457869b05ea) (w 0x24fc1f289330f72 0x18945fe86231292 0x38c30083850702 0x5e403e8bda87cb)) (q (w 0xbfc48b81390f6e 0x38c30c862711fe 0x21b24f9c3e5129a 0x24cc35a8837140a) (w 0x18041bf838313e6 0x21b61f2894d01c6 0x27ce6b6805d02f5 0x38c497894d0c02))) (q (q (w 0x3282071c3e510da 0x9e43e8894906aa 0x344c2ec893b126e 0x1a8428884ff0c2e) (w 0xf962e080e31286 0x2524110861111fd 0x1bf432885f90d6a 0x26fc56f883510be)) (q (w 0x17041c1838109b2 0x24bc5f9894890db 0x38c436893709fa 0x5ca436c3e5129a) (w 0x28142608b3f820a 0x35b441b805d1943 0xdfc1c18d038d6a 0x363e6ca8d889a9b)))) (q (q (q (w 0x24cc681c92f1a06 0x21b449d85050a1e 0xe0c4a187d106aa 0xf944a680e306fe) (w 0x17042e985d904f2 0x36446c48a7490db 0x13f449d892f171e 0x1ab449980e309f2)) (q (w 0x253443686a712a2 0x143c6814b8f87ca 0x2e3c49b88311276 0x1abc4a88933122e) (w 0xe0443686a70d5a 0x177c071837f0706 0x3472436c3e5129a 0x24ec49b84d91382))) (q (q (w 0xe0c1c0850509e6 0x27066a6893292a3 0x18644a4892f12a2 0xf944a6886d0c02) (w 0x1cb43b243e581c6 0x18246a6407180e2 0x1d9641a86b48e5b 0xe0c1c084d9137e)) (q (w 0x13cc49b860910db 0x1362396c72d1266 0x1f624a8c3830702 0x23fc04989511942) (w 0x24dc499886d0c16 0x1cb449784fd0a12 0x24fc071837f0706 0x86d87ca)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14794586003383372529668),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,1376296),(36,13208337187768711176199),(56,89159755044199986152652804),(77,1843241),(78,73752444949314401467441285),(79,1121530463204860105),(93,134152566710429),(94,1360031),(113,118760410390595),(114,104465417216157),(124,1121523314164293729),(163,109959283810345),(182,136905573982409),(192,140754200305817),(194,17613853160286055090968586459025743899),(198,1035941177416278153),(205,119858781192347),(209,562997787881807901),(219,66498963570875804693971084),(226,3547423),(234,999886538451083406),(240,14496768021),(267,1324083581899038726),(299,14794766160564486242338),(323,25635987503),(329,16711950551),(333,136351522684969),(334,69521536635570077950345353),(358,1819486138784964626),(366,136349642825769),(368,118761685925959),(371,103366241058964),(375,140754468380820),(386,1071984270166704294),(387,37782510945686459863269398),(392,1270082716897075218),(393,124826092160020613624643610),(395,12654934849062871531528),(396,990910679573102740),(397,3579060210201176481821),(403,4464621025926817505309),(407,117110606307481),(408,14314948152665208881180),(413,37783433305410892256747537),(414,1139539361270243502),(415,1139539361270186141),(422,4612122917624860639254),(434,128655679651999),(446,80273342496835),(451,108311694327940),(452,109411205955716),(453,116008275722372),(454,124804368744580),(459,1459208065542299652),(460,73752592536779443454714057),(467,954875284611965060),(476,12027664488512367419431),(477,12027736546106405347334),(482,70730204196258027646017668),(488,963883583378350214),(489,1035941177416278150),(490,1035945575865442438),(497,4612194984565888835632),(498,127006747598915),(502,2007230),(521,15053020595190753755202),(523,112709740839044),(526,113809252466820),(529,120406322233476),(531,224307217981506),(538,77380587498748243787522253),(555,1022653937483565694363330273350),(556,15680227902597896912910),(575,1130537662727880868),(602,981902380739747986),(606,12544200349122673803284),(609,113260906135695),(614,1531274456680013844),(618,1053947328648847525),(624,8117414156583860076691),(655,1121530463137751241),(656,1040450275608510665),(657,15495814511654205014042),(664,75566055071195379098968221),(701,1135030266232471708),(703,3088737),(726,1044962122310688903),(732,9445746397715736682697),(735,222108194725954),(737,130857454854310),(744,626471412470925673997687627924),(747,129757942939812),(750,855787294636171401),(752,886468435123296013549071548454),(761,128655545508014),(762,131404995559591),(802,1639371844329504812),(803,1639378441399271468),(807,138554371571884),(816,13503521126143398363182),(818,16040902862),(819,16040706222),(835,1878068121400131634),(860,1153058409375523029),(873,138555311210682),(888,1153060608667254972),(890,1098977826827378841),(895,115465624137407002751582270),(901,188188649182078803550041849860),(902,14351864145614343290884),(903,14499438098204019703812),(904,188572754477136),(905,14647012050793696116740),(906,14352044302795457003554),(907,14942159955973048942596),(908,3318039),(909,15089733908562725355524),(910,1585320400852877341),(911,14499618255385133416482),(912,1126004373065261210),(913,188022327517254),(914,11400650838089163833364),(915,3547445),(916,7674638263315883761806),(917,3252489),(918,8006576045260299378755),(919,1053946779027325073),(921,3318031),(922,113260906021007),(923,123709488226505),(924,3514641),(925,3547409),(927,14462382474972792766470),(928,3252503),(929,139104663568468),(930,3350807),(933,2892057),(934,2109568691251538281200733216997384),(935,3547417),(937,3350811),(938,240188175866838092727716053004),(939,136901815607460),(940,3547421),(941,16040648878),(942,1040442026653720711),(944,3350817),(945,3252519),(946,27649843304),(947,3350823),(949,1044959372659728548),(950,3547433),(951,9003024538846994514121),(952,14499618272979467206722),(953,14610298719827390726178),(954,14794766178158820032578),(955,1139538264241578148),(956,15089914065743839068194),(957,1044959372659425413),(959,14942340130748496445506),(961,3416373),(962,1121526065158439108),(964,4464580490782197825556),(965,563016480787718217),(966,1013430876733251732),(967,851249057170784348),(968,15237519559476107665481),(969,1135043460573135024),(975,129202415255684),(976,3252551),(977,1585320401322614809),(978,3285317),(981,218259904028738),(985,34155954825245761330094088),(986,3481929),(987,7969952822025031950489),(988,41376602864502156601127528533378900035),(989,15237560094622271291418),(990,15385134047211947704346),(991,972888031773270164),(992,80273342496803),(993,1153060604975915181),(994,80273342496875),(995,756685010740740136),(996,900800198816596040),(999,12618036865012607475737),(1000,128658364154028),(1001,1121506819476496532),(1003,9298226493818341236872),(1005,76170960756907506736398469),(1007,16711950489),(1009,954843394345042004),(1010,1134987379439861884),(1011,80273342496880),(1015,963850593599782998),(1020,4501514520123631067177),(1021,1035908187637710950),(1023,684627416702812184),(1024,1008886589873487968),(1025,810728206269186100),(1026,563003283292282909),(1028,3449191),(1029,3481959),(1031,277331515939624790701357154348),(1032,99517748904069),(1033,307042076882473917298936135724),(1035,37783433282889047305846804),(1037,657604719426961424),(1039,15053047628335000698926),(1041,3121521),(1043,3481969),(1044,1117012568181407864),(1046,1860053722890649650),(1047,99517144965267),(1048,37782695435645196773670965),(1049,972875386315767943),(1052,274853821881965740856030101538),(1053,8486403092793753395252),(1057,983027757560231256948767637508),(1058,126455917699124),(1060,4612235505416387600413),(1061,116009819324548),(1066,1071984270166999209),(1067,140753193369745),(1076,37783101264009320020279328),(1078,107762408169539),(1079,17181311151),(1096,140754468814993),(1109,1126036811544150194),(1111,8486475169637500256409),(1112,9003002017000365129797),(1123,9003002018649834406021),(1125,711649014467035166),(1139,860283745827127432),(1152,1098981675319574661),(1164,2150145892881844370974053398265860),(1176,99136086640987943144554504),(1178,257520848017045989605989679112),(1180,633901773675270397285614624942),(1182,140754200223957),(1184,128655344148625),(1186,12617908287),(1187,123314603042287727034376258),(1189,1139531116677685405),(1191,1010191112170177323790292844610),(1192,22951944259),(1193,1116994974048518160),(1238,1540287703248683081),(1239,1540287703248683087),(1240,9003056050848098713748),(1241,1556661),(1242,25636610110),(1243,188022327517206),(1244,779213455781740692),(1245,25636266046),(1246,1458335),(1247,3383639),(1248,7822108604523270971459),(1249,3416445),(1250,3121505),(1251,4612235516962065317968),(1252,4612235516962065317920),(1253,16040476847),(1254,1071984270166614182),(1255,1720442135448969278),(1256,3383679),(1257,3137917),(1258,68725651259452),(1259,6494042131301458313297),(1260,37783101313563761341857872),(1261,1540278906014392345),(1262,134702322122872),(1263,141303955292256),(1264,8006697641899207491636),(1265,977365239832674376),(1266,977347095474798616),(1267,977365239832772680),(1268,977347096280104984),(1269,8006697660041149349940),(1270,3137913),(1271,414379000178327572),(1272,2271904730338006202848682145497134),(1273,7969682557112947384387),(1274,2892119),(1275,3137889),(1276,210562986934304),(1277,391859901523591188),(1278,977365238222061640),(1279,111225640025578959729721392),(1280,12654961887705280823366),(1281,1153058408301666473),(1282,3416405),(1283,2892117),(1284,1049449224297447448),(1285,1049422284114690072),(1286,9003074081740625051817),(1287,16711876809),(1288,1044962122311188649),(1289,8560329705974398525609),(1290,3514721),(1291,139104932864216),(1292,3449173),(1293,25636487251),(1294,1720563081526566982),(1295,999917878962102407),(1296,9334908288592877338778),(1297,689132662241525788),(1298,1053944579265773737),(1299,8006697660043565269044),(1300,8006589573650897764380),(1301,4501514520123631525968),(1302,1121524411595014184),(1303,136905640345652),(1304,1121530461124108441),(1305,226505905537056),(1306,1153060609606910140),(1307,130857454854342),(1308,2150158270771006118241827568320546),(1309,139104663568436),(1310,11946762375),(1311,1098981675319402643),(1312,1531277205727518788),(1313,1153060609606779061),(1314,12752068743),(1315,11342700679),(1316,1556627),(1317,1585320401255964704),(1318,9335025395928627650708),(1319,134153036538004),(1320,188024743452694),(1321,1116972980930379896),(1322,977365239832690760),(1323,29319661241973535297241117),(1324,104466222522513),(1325,12752117929),(1326,3514709),(1327,9297843613625530097688),(1328,118761685827763),(1329,3449209),(1330,12544348966810663952413),(1331,3383655),(1332,25636331582),(1333,1728678),(1334,9335052421375286984858),(1335,14905446625006743552034),(1336,8560329678483520290951),(1337,3579082728198776291348),(1338,22885113960),(1339,1720563079982858262),(1340,140754468339869),(1341,136904768676053),(1342,4612231011163079073852),(1343,14020088513049399885853),(1344,136904768659609),(1345,972894631594893460),(1346,972888030699487377),(1347,9445872510600199241915),(1348,118760745934993),(1349,9003056067342652514500),(1350,77682819061743790233108658),(1351,16712007896),(1352,12617900199),(1353,544992736026787920),(1354,118761685827750),(1355,76473561074627897156280521),(1356,139104932921560),(1357,1008928926440472731),(1358,3579060207452397240342),(1359,9150589481488032718968),(1360,2941257),(1361,136904768659657),(1362,9002970490152766570589),(1363,208915598770268),(1364,3449175),(1365,3137879),(1366,210562315862086),(1367,3449161),(1368,31435650392705809278074888),(1369,257520848017045989606123896840),(1370,31435650338658765257310216),(1371,1040455769877504071),(1372,63478101351935289216685842487411802192),(1373,544997683829112905),(1374,76171329700799479589470404),(1375,5030552625516973389041000359534712),(1376,1589839396126556220),(1377,37783433305410893599178784),(1378,210014908588079),(1379,75264635273029315959627924),(1380,2793801),(1381,8560081976655388745861),(1382,6494033123002691993736),(1383,9335151507164628623556),(1384,9335151503865355395219),(1385,549492487027671072),(1386,235851754471504),(1387,210562987032656),(1388,3121495),(1389,140754200232137),(1390,9187469459386929922181),(1391,3514711),(1392,262470492037476336092465086468),(1393,139100368904339),(1394,25637642431),(1395,128654874362028),(1396,139100368904325),(1397,1126034062429536437),(1398,12544222866021097578525),(1399,140754200363189),(1400,208915598639164),(1401,37782916796576829731733536),(1402,17181409467),(1403,3579082729299630407712),(1404,17181909224),(1405,7379409246058533036055),(1406,187473242849312),(1407,1153058409308422345),(1408,37783433354950489835978772),(1409,12987016787981905764384),(1410,4612235510914415558688),(1411,188572754477088),(1412,990910679572709509),(1413,3514697),(1414,1153050159279759517),(1415,1585329197751205905),(1416,810733700538114069),(1417,136905573990601),(1418,16711950537),(1419,114860497212360430753120276),(1420,9002984002601855197205),(1421,414379000178720788),(1422,140754200354997),(1423,999903583431549085),(1424,1711471770639220828),(1425,122060287959253),(1426,14020088513049064480837),(1427,12987016787981905797152),(1428,12101573076292473528387),(1429,134153036538020),(1430,1711436585126035539),(1431,134153036538029),(1432,8634116660276118233255),(1433,99136086609449551411879944),(1434,99136086609449551411879961),(1435,8117414171977157157004),(1436,12544222866021097381908),(1437,1040441476293132328),(1438,14610298737421724516418),(1439,10268770325),(1440,1711436584052219964),(1441,309516143240260355627407605798),(1442,3023201),(1443,1098977826827509908),(1444,139104933019880),(1445,16980582632),(1446,1481731012152557588),(1447,7379346209959079190600),(1448,900799097895395409),(1449,9335178535359059820717),(1450,1121530463204745369),(1451,210014908669983),(1452,1531332180906229780),(1453,25636094003),(1454,1482815),(1455,12617908383),(1456,841875394796636959252603879444),(1457,841874491054237759752976900178),(1458,1482911),(1459,9003002018649834406089),(1460,1126034062429560979),(1461,117108659953811),(1462,544759510679549846363074347148),(1463,12987070831176964505632),(1464,1121530463204860057),(1465,855771350912098446),(1466,309512818251412942844479176724),(1467,208924121587772),(1468,14020088513048594579485),(1469,102762089251004092925550615),(1470,13208364209916567248966),(1471,14020088513050473570349),(1472,1482918),(1473,9003065055299044286641),(1474,633901773896676369313228562610),(1475,140754200232117),(1476,1153058410180911319),(1477,9003002018100078518420),(1478,127558852092039),(1480,4612068869479717904404),(1481,11946737823),(1482,210014909112423),(1483,12752167078),(1484,12544348966810663755796),(1485,14130714927699528908848),(1486,15827774833589406449672),(1487,15704957093),(1488,4612068869479717904409),(1489,4612194985665400274992),(1490,24092983358),(1491,140754200305877),(1492,16711950549),(1493,127558852591782),(1494,136904701427878),(1495,8117414164280441471121),(1496,16443228326),(1497,12581147876616525348872),(1498,136905574064343),(1499,8117414164280978415764),(1500,13356122247),(1501,23019364414),(1502,9445872500154570481865),(1503,1013430327178879174),(1504,118761685827731),(1505,1482927),(1506,103915996954748),(1507,1711436584052031547),(1508,9187550532977523703905),(1509,4464580488033418338329),(1510,140754200461543),(1511,128655545450653),(1512,17181909223),(1513,563016480854868028),(1514,1099008066618425413),(1515,8486475169637500076200),(1516,896311993962717318),(1517,126457998540934),(1518,93091900035063144297766932),(1519,118758464233607),(1520,76473782561661418051346605),(1521,9445746396066469306525),(1522,140753193271453),(1523,15200585535083281694728),(1524,134156123545764),(1525,3579082729299630096406),(1526,13208724502834626486342),(1527,13208422760010325221446),(1528,136904700715105),(1529,544997683828957251),(1530,562996686826676253),(1531,1720511962356129854),(1532,1040453574143418569),(1533,14496768133),(1534,16711999704),(1535,136904701649049),(1536,8781442908838572581009),(1537,127006345150639),(1538,16980582616),(1539,544992735355641878),(1540,4612231011162609123357),(1541,25703686248),(1542,122060220833993),(1543,75564874335441879278280861),(1544,68727597760574),(1545,123709958054101),(1546,105011749814332),(1547,126458065182804),(1548,1035945576267300947),(1549,963880278937100359),(1550,37783396443445195127889940),(1551,16980025508),(1552,9003056067339632058501),(1553,124807187701924),(1554,9003074085038287397028),(1555,99136086640974748669059080),(1556,124806717800596),(1557,140753528930479),(1558,1067447680156934276),(1559,9003029029250066129060),(1560,15503605895),(1561,544992736026689568),(1562,103366240927877),(1563,999903582626242705),(1564,103915996545052),(1565,1139548710138978476),(1566,1728702),(1567,70126220906302428157116551),(1568,516135),(1569,13577312604388730921008),(1570,11946737727),(1571,16980025492),(1572,684626311486185496),(1573,1134986279256465449),(1574,954842291477291049),(1575,12752224305),(1576,792725353370058887),(1577,4612077878328240087065),(1578,2097327),(1579,140754468815037),(1580,139103925936302),(1581,105011750051944),(1582,3129451),(1583,8781695141208057897161),(1584,1556667),(1585,9003002018100078477460),(1586,14094897806459651350560),(1587,108312969494662),(1588,127008023158985),(1589,13909313446075121041416),(1590,25637150842),(1591,210014103388219),(1592,3088743),(1593,7859209291241918349444),(1594,981902380337037398),(1595,31435650338658765123092488),(1596,972895731106521223),(1597,118761685950662),(1598,23690330174),(1599,9335151509363249086651),(1600,14295670941),(1601,14905473675745324285998),(1602,122060220711059),(1603,563003285909766176),(1604,3579051190354987687961),(1605,9187577547977144311956),(1606,59543433975680967660273672),(1607,1585335794821406752),(1608,1040450275608510599),(1609,1589821251701473300),(1610,8560262142083443769477),(1611,73752444949314404689027219),(1612,3579082728200118468628),(1613,76473782561661418051313829),(1614,136905171460193),(1615,118211661054084),(1617,549499634189041696),(1618,25636610158),(1619,16040730798),(1620,1044962118485704840),(1621,886471457437845056170932953120),(1622,1477290635920277571),(1623,936845489248256133),(1624,104465551450281),(1625,28253823080),(1626,4464580493530976485405),(1627,544992736026787872),(1628,1153058410180829337),(1629,1585329197751697481),(1630,139100368904345),(1631,1585320400047513617),(1632,62871669684270893469147278),(1633,8154397711225463095432),(1634,9187451443338951557268),(1635,4464580490782332067860),(1636,1040450275608436883),(1637,1585329197751197713),(1638,1531323389377159235),(1639,972888032578576517),(1640,563003283896442909),(1641,8154005873314977456148),(1642,139104932864153),(1643,9335065929974743072916),(1644,4169428079254237159486),(1645,4612122914324044054557),(1646,121504423985212),(1647,206716307120201),(1648,136904768757913),(1649,544997683828957216),(1650,945894393487081021700865450057),(1651,25637150845),(1652,12544200348022960791605),(1653,17181409439),(1654,124523971655814970161643573),(1655,7785431306752970793092),(1656,118759403790489),(1657,8560194582591139020881),(1658,1035950523265114246),(1659,69521204589670402100879494),(1660,8486475169637500256390),(1661,8486475169636828733574),(1662,118757524643975),(1663,108203030288100962167545929),(1664,210014305050686),(1666,562165247648989077069510236096030665179170),(1667,279807698175895011507852148768),(1668,118759403757715),(1669,86321931624581),(1670,228704928890960),(1671,7674638263315883761800),(1672,187473242849360),(1673,136905037242564),(1674,117110136520837),(1675,990909029500231833),(1676,136904701427847),(1677,8117540287063193264261),(1679,139104932782293),(1680,103366241099924),(1681,210014909112399),(1682,465523892044420257625556149116824413478916),(1683,16711852233),(1684,1153060609606910045),(1685,99517144924307),(1686,9003002018649968648393),(1687,8560239617486827618436),(1688,1153060608667254941),(1689,9445872513900345000093),(1690,7564011843719496237213),(1691,9335178530960543547549),(1692,8117540273316345094277),(1693,140754200232105),(1694,118761685926095),(1695,136904298406036),(1696,136904097587413),(1697,139104932765849),(1698,92919001415825),(1699,140754200223897),(1700,1585320401322631193),(1701,972894630990520467),(1703,1531270607046877209),(1704,136903493230745),(1705,136903493492905),(1706,8560081976655523029127),(1707,9335025395928628043977),(1708,1139528917520589001),(1709,1585329197751148561),(1710,1053945678710276255),(1711,1139534415682830552),(1712,8302034753247350726857),(1713,118760745934983),(1714,9003002018649833898131),(1715,138554371571853),(1716,972894630990479507),(1717,1099005867930976420),(1718,544992734415970312),(1719,8560262144832692625606),(1720,138554371571901),(1721,122060489294039),(1722,1139538264241610925),(1723,7379206592873072615491),(1724,900782054793936963),(1725,495449290693918752),(1726,136905573990569),(1727,9187469458837173674137),(1728,67405584369311056089612424),(1729,122060220833945),(1730,761192459464155203),(1731,8117414168678488031385),(1733,990910679573217476),(1734,1099008067021463748),(1735,8559978367471720144963),(1737,1360019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25225c7c6051291 0x144c49d89371aee 0x21b44a6851109fe 0x38e07183e5127e) (w 0xf96351850b0d79 0x35e2436cc710d69 0x88417b4ca18902 0x4e435882ec9a07)) (q (w 0x319c1f78bc09a3b 0x2a521f7c83302f2 0x164a419c05100a6 0x2a044a64d4d8832) (w 0x24bc4f986010c1e 0x24ea4f9c0e3073a 0xf9449f87071942 0x38c1ce892f17fa))) (q (q (w 0x32844f9894c9943 0x25345f9893a93e7 0x24bc4f9850b0a0a 0x363a4f9c0e3073a) (w 0x27cc4a44bf38c02 0xb3c1048d1c93e7 0x347609c8c469943 0x25226c4c83302f5)) (q (w 0x24cc5fe893f0f72 0x2ca44a447b993e6 0x24ec28887b89b1f 0x25443ee87b51b1e) (w 0x2f7c5ed47b9925e 0x2a3c31288af14d6 0x1ee449b84ff17fa 0x22be2898a0e8f73)))) (q (q (q (w 0x180454747b98f72 0x32a447f4bdb8f72 0xd402089490c26 0xa8c1314ca98c02) (w 0x81417b82f905aa 0x25226c7c9430442 0x17546c788ff0c26 0x170465483a7087e)) (q (w 0x2e3c49f86a1193a 0x1444289893b125e 0x38c3dc860117b6 0x27cc4e047b993e6) (w 0x1ee44a6892f17e6 0x148434d83ee9383 0x1364082893709fa 0x20d450289bf0982))) (q (q (w 0xdfc1c18381106e 0xfbe4f9893301c6 0xfbc35a86111291 0xfbe3dc894d1382) (w 0xbfc48b86af17d1 0x1ee44a6894307de 0xb5c6c2824a87df 0x8842fc82f71b1e)) (q (w 0xfbe2e083ef11fe 0x250e16786af05d9 0x5cc39683f7125d 0x1ee44a680e302ee) (w 0x2814260872d820a 0xe0c30586b5106e 0x25344f9893306fe 0x1cb44fd4b8f8f72))))) (q (q (q (q (w 0x27cc499837f0702 0x5ea396c3ef127e 0x1cb449b893389fa 0x2e3c47f89c10126) (w 0x5ea1f7c3ef127e 0x24de287872d8126 0x195c10b848500e1 0x2c2c2f385eb195a)) (q (w 0x35b441a883f14ce 0x2524497893f0d6a 0xe0411786270c36 0x5741c2800b000e) (w 0xfbc30087b9129a 0xb3c66682ec800f 0xbfc3d88917140a 0x252404d893b1652))) (q (q (w 0x2e3c49f8619125e 0x17342e7800711fe 0x253407183ef0c02 0x9dc10940078f72) (w 0x1c60ca81028017 0x250a071c197063d 0x21420241978412 0x4c00c87e287df)) (q (w 0x1f8a2e6c96f002e 0x327a2e7c125026a 0x1ec627484e5079e 0x1ee6091812f0fc5) (w 0xba247fc2990ccd 0x1c8a497c20905a2 0xadc5124943876a 0x27ce2898a989383)))) (q (q (q (w 0x151457681e315f9 0x2a6636289c8944b 0x1041094b298a86 0x17ac1468216971f) (w 0x17045084bdb8bce 0xfa40b185a297d3 0x2fce3628ca282c7 0x181467f4c9f8a86)) (q (w 0x98c19f8c7e9953 0x43408f871a98ff 0x5c00c87fe995b 0x5a666c89f0026) (w 0x265267fc48b0922 0x34b26b6c6090c1e 0x1c0c1774d2d8d5a 0x1b141968a7e9b0b))) (q (q (w 0x363e19586dc94ff 0x3646049850902f9 0x365624181e90b45 0x34c1e4846b09d5) (w 0x5dc04785149b2f 0x19342ed4d9982e6 0x367630d8be89b37 0x1a2c348834b0dd9)) (q (w 0xe662b183989b3f 0x1f026d0c44d0775 0x368e0bb8bfb0246 0x23c26d2c62511c1) (w 0x188c4744da78ca6 0x36ae30b88f09b53 0x17ca658c3611961 0x2e7a6d6cbc311ea)))))) (q (q (q (q (q (w 0x2e7e6d682e911ea 0x7ec0fb83af0bd5 0x2e7a6d7cdab1b5b 0x17a25cfc6af059e) (w 0x82460f4db18ca6 0x1ad463885e89b67 0xd8452d4c718ca6 0x36de14b82469b6b)) (q (w 0x20626dcc2270b85 0x78c53948198f42 0x286c26d4dbb8a8a 0x36f64368dac9437) (w 0x1aea6dfc69b05d9 0x8343bb4dc18c4a 0x12ac2778a829b87 0x8243138c249b8b))) (q (q (w 0x317e2e08c5e984b 0x1c0c47b8c7111f1 0xf82638c1fb03ee 0x2e942f444318862) (w 0x371e27f8bfc974b 0x13aa6e4c43f074d 0x2fc44784dcb8d26 0x36c26e6c6f7172a)) (q (w 0x13326e7c1fb03ee 0x1ec3e04dd18a86 0xcd44974dd3810e 0x152c2cd43358d5e) (w 0x375e1ec859a9bab 0x4cc172832d1151 0x238c0fa81f9020a 0x14245414dd9973e)))) (q (q (q (w 0x23ac3c18dd911d2 0x17e423283d09bb7 0x377e03d81729bbb 0xbdc04382d70f81) (w 0x37861108ddf02e6 0x23c26dec6091b79 0x37966de8de39bc2 0x2e7c47182ff11c2)) (q (w 0x5da6f3c7831bb2 0x379c47c8de98a16 0x376c47587831bb2 0x7e40fd8687093e) (w 0x166c4fb8dcc9bb7 0x209c32886709bcf 0x3734478885d193a 0x37ae6f386d71456))) (q (q (w 0x5a40b58c8d09a5 0x379c1728533020a 0x127c3c181f51bd6 0x7ec5cf88e30d0e) (w 0x5ae24086a303f2 0xf4447f85ad0499 0x17041108d9d08ca 0x5ac30288f1193a)) (q (w 0x189447b83d709ae 0x2e7c47182fd11c2 0x5ac28188ee82d7 0xbf447086250d7e) (w 0x5ae3518b9f11c6 0x5ae0b58d2711d1 0xe743c1c6ad09a5 0x37ae6ee8a10991b))))) (q (q (q (q (w 0x5ac6f6c30111f1 0x22245cf88e311d6 0xc04444416b9bb6 0x5ae362816a9bb7) (w 0x10325b3c50716cd 0x24c55e85d30872 0x1424356839d0b82 0x183c30188e911e2)) (q (w 0x1ad447b88f50c02 0xbfc18088e11112 0x23ac5cf88e30daa 0x23a26f7c16b106e) (w 0x2a043118daf9b5e 0x37bc47c816b100e 0x1e6c1ad4df191d6 0x14dc2a381e70eea))) (q (q (w 0x379c4da85a30cb2 0x95412986c5194a 0x21643f988f311ca 0x23bc2408df11112) (w 0x23a435186bf0a06 0x37bc47c816b1546 0x2382129c8f711d6 0x36b4478861f05fa)) (q (w 0x36a43cdcb9f11c6 0x201c6f8888904a6 0x94e6f788f902d6 0x23965cf82fd11c5) (w 0x23ce64e86511949 0x216435f850311de 0x37bc47c86a302d6 0x5ae129860111d6)))) (q (q (q (w 0x5ac478860511ed 0x23e44758aa311d2 0x5ae12986011bde 0x23bc42c86c51b99) (w 0xb54179425399c2 0x23c430188f69b53 0x1ad467382f90442 0x1b14343883710b2)) (q (w 0x5ac25081fb03f2 0x2e7c47182ff11c2 0x4742a88b749b5b 0x238c0fa81f9065a) (w 0x7e45ba4dcd973e 0x2dd65cf88e303ea 0x34fc4788b4311dd 0x4143e988e91bc2))) (q (q (w 0x36b447c81f716ea 0x18946704b4382d6 0x2d0c5bac54311de 0x2d0e0b58dad11f2) (w 0x23dc1298a0519d1 0x238c5a18b750c4a 0x23e40b584a1173e 0x20b467642539b5a)) (q (w 0x238c0fd81f90d8a 0x5ac2508543173e 0x2d0c04d88ee9687 0x3672129c25311c2) (w 0x1aea5a1c8f10752 0x238447786250e0e 0x1f3425f82fd0a86 0x2e7c47181170942))))))) (q (q (q (q (q (q (w 0x2dd4362882c96eb 0x12840fd81f90d42 0x37b40b582531112 0x2e7c47182531112) (w 0x2e7c18088e282d7 0x2bd657a89c084a7 0xdea5bac8f514f2 0x33a647a832115ea)) (q (w 0x15b425f811d1151 0x33b65cf88e30a66 0x23d43538c570ddd 0x1c140b586c311f6) (w 0x33b40fd81f9105a 0x315e0b588fb0942 0xbfc470834b16e9 0x1efa5bacb9f11c6))) (q (q (w 0x24c0b94ced8a1e 0x14526d6cde511d2 0x37860bb81730126 0x23826d6cdad11f1) (w 0x238c6d68de585fe 0x2c9a6d6c8f9173e 0x36b44444b278a82 0x369a6d6c8f904a6)) (q (w 0xdb428a86fd0eba 0x1ec17c817b06aa 0xbfc5ba88e1043e 0x4bc09187c111ee) (w 0x23bc57688a91b5a 0x2744129888918ae 0x12dc0b588fb09ae 0x23e45cf88e30942)))) (q (q (q (w 0xe5c3d2879484a7 0x23dc576860f0666 0x10bc674870511de 0x7e425f84c105ca) (w 0x95412881f5000a 0x238c17f88e111f6 0x180c6f14005973e 0x2224002810511ee)) (q (w 0x1ad417f830111c2 0x2e7c47184a102d6 0x23e41298781106a 0x1c8c3018b42800b) (w 0x1ad417f88e111ee 0x1f3450289bf106e 0x2e7c47188f9000a 0x22243cd88e8800b))) (q (q (w 0x2bb44778cd50a1a 0x1e043c38a6714ba 0xd2c454811d05ca 0x12840fa81f90642) (w 0x18046028b9f11c6 0x94e17e8da484a3 0x23a212acb9f11c6 0x335428988ef1976)) (q (w 0x1bbc29982551112 0x1aec12888f7180a 0x373c6d542518d3e 0x7e43618687100e) (w 0x36ba3aec60103f6 0x22243f8851314ce 0x23dc3ae825504a2 0x128435d8c050c02))))) (q (q (q (q (w 0x5ac47d80050d3e 0x5ac47d80050e06 0x23ac35486ba800b 0x1c0c0b588fb000a) (w 0x23aa128c16b11f6 0x5ac47d80051a86 0x1d7412988888ebb 0x9461288b9f11c6)) (q (w 0x1f02129c45d0b75 0x303a3aec137024e 0x1574265479b85aa 0xf5400780171096) (w 0x189c204840d08b6 0x1424049839d1a96 0x23d42ef8dbd11d2 0x1447586a909ae))) (q (q (w 0xbfc470816b11f6 0x94447c83011112 0x1f023d2cb9f11c6 0x352c1e3876b0416) (w 0x201e30d85c10a12 0x2ee46aa82d51381 0x17e4232880707a2 0x36742e082210c36)) (q (w 0x363454b480791ea 0x192447485090c4e 0x23c43d28dbd0746 0x23ac35484d7100e) (w 0x23840b588fb000a 0x23e4180888905fe 0x165cf88e304a2 0x344a0b5c22105f1)))) (q (q (q (w 0x23b2128c4c1071e 0x2384312800514f6 0x347c47647a591ca 0x36c44784807800a) (w 0x7dc3c08a670c2e 0x7de30088f703f6 0x23ec0fb8dd902ed 0x1447684f1100e)) (q (w 0x222454087a51112 0x12046f341f78f4a 0x1b142a1862311d2 0x1c0c38388fb11de) (w 0x7ee0fb88eb11ee 0x7ec0028d4711d9 0x7ec12a888883f7 0x9561b082f883f7))) (q (q (w 0x1b146f347818eb6 0x23dc0fb88eb0a86 0x23bc47488fb0902 0x1aec27b84fb0e06) (w 0x23dc00288ed0d7e 0x284a0fbc6a103f6 0x1cb447041fb8b82 0x23e45cf88e305fe)) (q (w 0xd8433347a583ee 0xbe41e489cd100f 0x23961108a9505ee 0x23c4436c86d1b9d) (w 0x183c17f88e111ca 0x23b447b87a511d2 0x238c0fb88f9000a 0x1041d34a13973e)))))) (q (q (q (q (q (w 0x17e462a875a952b 0x23c42e082211b3a 0x299c17f88e11b9e 0x23dc30786b5106a) (w 0x13f44748b9f11c6 0x7dc47c800511da 0x7dc6f64a139426 0x376a54bcb9f11c6)) (q (w 0x238c0fb88f91426 0x374c1224a13973e 0x98c4e086ed04f2 0x1a5434782d718b2) (w 0xbe417b836106ba 0x222417f88e10442 0x2e7c47188f5152e 0x14825a1c1f711f2))) (q (q (w 0x1804436452189fa 0x23dc0fb88f91426 0x212a436cb4311e2 0x21b447d4a138966) (w 0x31e43ae817890db 0x12ac17f88e10126 0x222400288ed09e6 0x238c0fb88f90602)) (q (w 0x28546ea475d973e 0x376409987871152 0x23a4240817710da 0x222447b84f30eba) (w 0x238c0fb88f90602 0x1d7600288ed173e 0x31545f28bcf15e9 0x23ac6e688a90f0f)))) (q (q (q (w 0x23d417f88e10eba 0x23e44368b9f11c6 0x23d43c3475d83ee 0x22a40828bdc8f0f) (w 0xbfc470878702ee 0x7e435a88410e4e 0x21b45cf88e303ea 0x23e43d288e90c1e)) (q (w 0x238c6ed88f703ee 0x7d60fb88f9173e 0x23bc0fa84f91bb5 0x23e400288ed0eba) (w 0x7d65cf88e303ee 0x91c16b80330f81 0x8841e782f7049a 0x23fc00288ed1b3a))) (q (q (w 0x88430d83c90bf2 0x31c447885c11b3a 0x23840fa88f70c1e 0x222427e88e905fe) (w 0x238c0fb88f90602 0x1c2400288ed173e 0x238c180888909f2 0x23e400288ed173e)) (q (w 0x23aa0fcc1f503ee 0x1f0445481271b9a 0x2fec0bd88331b46 0x1447681f902ee) (w 0x23c43018c708ebb 0x1d7447d88f711ca 0x7e40fa800511da 0x23e46ed81f711f2))))) (q (q (q (q (w 0x165cf88e303ee 0x7d4638861b11e1 0x1d7444441f58c02 0x140fa88fb152e) (w 0x238c0fb88f91bca 0x1c4474005973e 0x7d61c285be800f 0x109a0fbc3850f55)) (q (w 0x111c6b341f9870a 0x109e3518c8a870b 0x173a2dfcd4f000d 0x13bc69645cf8272) (w 0x1e1e2848d4a8ebb 0x1a3d2c4fd1991 0x1abc05d47ab8602 0x1dbe356876e8177))) (q (q (w 0x361a21ac4370869 0x18744f947c18686 0x2226357892e90db 0x33ea0fdc61b03f5) (w 0x1abc612488f802a 0x204e31688129153 0x3222448c7051121 0x440a548e183da)) (q (w 0x107c2ca4145828a 0x11d43c8414b8b22 0x244c04888808b23 0x244c03f8a528b2b) (w 0x2f0442584e68f23 0x238e1008c1e9097 0x2464656894f0975 0xf9c23c847300c2)))) (q (q (q (w 0x2396002811f07c2 0x23a629a85410825 0x1c2a475cbb30975 0xebc2f3470b800a) (w 0xf8424f88b091db 0x2c2c41a89bf09b2 0x1a043c448b1907e 0x23be0a784da8f13)) (q (w 0x23c603d821f0495 0x15fe35a857f0b49 0x299c3c48dd70bd5 0x131441f8a15106a) (w 0x17ae35a8837140a 0x12ea3c4c14118e5 0x1c6c38584130a76 0x2c9425d48f5800a))) (q (q (w 0x23de4e18a050a9a 0x14386873d0241 0x1cf6282817c8243 0x176c47cc3850085) (w 0xb9c6148345074a 0x4e43588087040e 0xe1c2be84d291f7 0x1a6c6ef84170846)) (q (w 0x1ac4417820905da 0xd0c1a288fb0272 0x229a176c1391a42 0x2192417c86703de) (w 0x20be41781e303d2 0x121c4af894110e1 0x120c4b048fb8902 0x6440d492f890e)))))))) (q (q (q (q (q (q (q (w 0x253e43e80170026 0x26da129c2530b6d 0x27ce2a1859b13ea 0x27d6142828d0ced) (w 0x204a54bc67d1a45 0x204e338867704d2 0x13a257ac9f91729 0x2e6c37e4b4380a6)) (q (w 0x2e6e1e18bbe96eb 0x1bda1f7c39f07dd 0x54c50d4b9f8d96 0x2efe3d683ba9767) (w 0x26c5eec72d0059 0x1a5c2694c0f8a1e 0x10ac2cf468b8d16 0x140c24c258b46))) (q (q (w 0x20e60028838830b 0x32386c0050e19 0x14387400d800a 0x246600289188e1f) (w 0x1c4a38dc0050e35 0x1438b4713800a 0x29be0028a6e8e2f 0x1dca3bcc0050ef1)) (q (w 0x1438a4773800a 0x1c7e002871e8e2b 0x210a12bc00504ad 0x1451c4843800a) (w 0x30a60028d049473 0x32b262bc0051a49 0x13cc4c04005800a 0x142c44b4c719146)))) (q (q (q (w 0x294a638cc7109e2 0x87c1264c738246 0x2252645c07b1913 0xb2656c96709fe) (w 0x4bc5294cc98c4a 0x186462f4ce98246 0x33ee38b8a6e98bf 0x32b63598c711959)) (q (w 0x1704110861b0bf1 0x259424188829a0b 0x31fc34a8cb09a47 0x8641314c7f8de6) (w 0x349634a86d105ee 0x1dcc696c763042d 0x27e314809e9a8f 0x2dd250bc4f7142d))) (q (q (w 0x120433b4d4b8902 0x355629a8c989a9f 0x20026b3c07b02f5 0x262400c8013002e) (w 0x363638d84129b0f 0x368e2ba85611999 0x22926d2c4b309c9 0x369e29985430de6)) (q (w 0x1bb437886cf0af1 0x36b614d802c9b57 0x36be08b810f1169 0x36c634c86210bf1) (w 0x36f613f827d0379 0x1362107c20f0bad 0x140fc4dcd8756 0x1cfa0fcc3af0762))))) (q (q (q (q (w 0xf3c2fd473f8e1e 0x13f454242238446 0x373e07a8120950b 0xbe417a821915cd) (w 0x374e1c88d8c95cf 0x4dc6eac5090631 0xc42024dd7873e 0xc7a6ecc39f0632)) (q (w 0x2c726edc6910d32 0x54c26d4b1d86da 0x26fc1b188d91bc7 0x333408b82510f9a) (w 0x1094210841b0a22 0x3272128c4a10c6a 0x9444be4de58c6e 0x9466f2898909ee))) (q (q (w 0x9444b786a31799 0x2ff458e892706da 0x2c7611085fe84a3 0x28d26f2c2ff121d) (w 0x175251ac6350c76 0x18d420d85d3152a 0x28d44d24a958c72 0xbfc682890e9bcf)) (q (w 0x94612889a10c6e 0x21526f6c05307a1 0x17da42ac6390c6e 0x18e431b85f900b2) (w 0x8ac5dc85fe9bdf 0x1e7a6f8c6390c6e 0xbac34e8df381fe 0x1abc31c863b1202)))) (q (q (q (w 0x94449383691be2 0x2cf43d083ba9be3 0x4c460e88be9beb 0x7dc59e4c1d820a) (w 0x249c1678df083ef 0x4d461a425184a2 0x82431585d2986b 0x18e431a86af0bb6)) (q (w 0x1aac376462b84a2 0x18aa6f8c6350c76 0x13fc27984fd074e 0x18ae1b48c350836) (w 0x17543058209121d 0x180435d89a11bef 0x25ba6fcc6390c6a 0x293c60ec139183a))) (q (q (w 0x25f412889931bf2 0xdb46f889a50c56 0x1c8a6fcc9a106d2 0x25bc4af83af1776) (w 0xd546fc850b0a26 0xdb41b48df1134a 0x9444c9862b12fa 0x18046fb462b8d5e)) (q (w 0x18d43578177183a 0xdb46f889a50c72 0x9444c983690c56 0x18ac1b68b869777) (w 0x34246c4879e983b 0x30744d08bbb18ea 0x108420d8c350c56 0x243a315c369084a)))))) (q (q (q (q (q (w 0x18ac49382ff1ace 0x30763d9897c9777 0x24c4af83d31096 0x253c4ce817b00ba) (w 0x108420d82a70586 0x2eec1288993084a 0x18ae31589271bca 0xbdc02882430459)) (q (w 0x1b0435e868f02f6 0xdb412f862b1342 0x1bb2315cbfb04a2 0x128466c4bbb8d3e) (w 0x13fc4b7895f12fa 0x30d61aa850b0a26 0xda41b68c5b1bcd 0x264c61a899c98b7))) (q (q (w 0x2672315c62b04a2 0x316e62d8c358c06 0x9444c9862b1342 0x273e36289ce8c57) (w 0x18d41ce86ad0ba5 0x316c4c94d678c72 0x18ec5dd4c5b84a2 0xdb46e04bbb8c6a)) (q (w 0x379e62d89a10d42 0x353c63a8b891311 0x217455488270f9e 0x188c37c895f10b6) (w 0x236435d86c50ca6 0x108420d860706c6 0x2eec4d28355084a 0x379c487899d0d42)))) (q (q (q (w 0x18ac6668c5b1342 0xdb41b482511326 0x1094210841b054e 0x7bc2a2857e84a3) (w 0x175c1c784c486d3 0x5b6350816c8c57 0x1f3e3508a7b1529 0x98415388fb1745)) (q (w 0x194c38189a50c0e 0x128450284ba952b 0xe3c4b788590a86 0x25f43c28d67194a) (w 0x194c54a816d0c46 0x18e431a8703134a 0xbfc4d98926952b 0x2a546f3c9a118b7))) (q (q (w 0x108420d809b1b0e 0x26744878251084a 0x37de04d8988952b 0x379e48782511bcd) (w 0x23ec6fcc6231acd 0x98613082a71746 0x21644e18b2106e9 0x25bc2a186c5194a)) (q (w 0x986128826111f7 0x982590c6411471 0x379c54a890f0c0e 0x243c6fb899d0ca6) (w 0x120456a882a84c3 0x37e44af4dfb9a9e 0x106c6c385791bf6 0x26c29984250842))))) (q (q (q (q (w 0x18d437586530c0e 0x28d41a586a10c76 0x243c1538261134a 0x9866f38a95133a) (w 0x2eea51ac1270f3d 0x2f145dd4a958e06 0x1cf26f3c25f134a 0x24c499473d826e)) (q (w 0x37e609981729267 0x2f146fec301124d 0x18d412f863b0dda 0x32cc4124dff934a) (w 0x1c146c3848713fe 0x1084161894f054e 0x30d4329841b084a 0x37fa659c261133a))) (q (q (w 0x32ce4d28cb30d4e 0x257a0bec13702f9 0x12144c48dff926e 0x20f441389ff090e) (w 0xb0c4a782a70d6a 0x194c20d84250842 0x227c130899d186a 0x37ec4af4cb39966)) (q (w 0x142c2b28a031b0e 0x14cc21284210836 0x1a7c31d86350dd6 0x1444121817a9bf7) (w 0x109420d857919c2 0xd2c31d86350dd6 0x268434f8703152a 0x37ec13089a51966)))) (q (q (q (w 0x1c0c4ce8653054e 0x9844d28cb31342 0x1b04289895e99c3 0x267467086010c0a) (w 0x269465989a10e06 0x14346b3857899c3 0x180430286c112be 0x15e26fdc4250836)) (q (w 0x109420d850d0a0e 0x133456483e89c03 0x15e45c4897d075e 0x14cc212841b12de) (w 0x2e2449e8c1c9713 0x38044af848500d6 0x34ec6fd88bf021e 0xd2c4938ce1199a))) (q (q (w 0x1c0c54a86eb1bce 0x269465989a10d3e 0x253c31a863b054e 0x106c21284210586) (w 0xf8249ec261133a 0x1f3c1c7897d075e 0x18e431a86250f0a 0x19dc4128aaf07ae)) (q (w 0x1e163298605090a 0x143428388fb1b0d 0x106c69d878512be 0x209632984250842) (w 0x20d447dc9d11729 0x268454ac6c50d6a 0x12ac34e4b89904a 0x1ac416786390c76))))))) (q (q (q (q (q (q (w 0x268461a8b88983b 0xb0c4a7899d104a 0x98420d84250842 0x209649e82a704a2) (w 0x5ea3e7c16d0f9d 0x257c5c4c0930a26 0x10844a787851967 0x1e164ce841b084a)) (q (w 0x209c4ff84851bfd 0x268438486b5107a 0x1094210894f0f0a 0x267436a86530836) (w 0x181465989a08f0b 0xb0c15387850c06 0x209449e8261133a 0x150c0f88ca28f0b))) (q (q (w 0x359c383896f1b0e 0x180c30289a112be 0x1094210841b0c02 0x2e8a659c6c50ca6) (w 0x106c3838d87090e 0x32cc32984250842 0x257c4548dfc99c3 0x20f441389ff090a)) (q (w 0x32cc67089a10d6a 0x33344ce86530c6a 0x24f4412836f0f0a 0xa9c13082c3129e) (w 0x98621284210836 0x1e161308aff1325 0x209613086171325 0x262438384f70d81)))) (q (q (q (w 0x17dc6f78bc907a2 0x18e42108637104a 0x1e12360c2611326 0x2f244c487070a1a) (w 0x18e431b86c10c3a 0x2efa360c2611326 0xfc1d347858e36 0x22a662d890e904b)) (q (w 0x379249ec2d70f3d 0x26cc49382f90442 0x268412882611326 0x2f146f842518d82) (w 0x174a130c9a504be 0x5ca360c5d5171e 0x29243cf494f825e 0x49409a879e95ff))) (q (q (w 0x2efe04d802c971f 0x1bca62dc12702ed 0x98438286ab0af2 0x109420d863b134a) (w 0x1aa43754cb38c6a 0x3a2670c6350c76 0x18dc58e4d3b816e 0x4dc51a4d678c72)) (q (w 0x13f4047840a946b 0x17861d785e09bdf 0x37c6363853b0db1 0x13aa6fdc0750f3d) (w 0x8f41164dff94d6 0x1642734e0180a2 0x26fc53385e09c07 0x381602c83d28bc3))))) (q (q (q (q (w 0x143c4be83af12bd 0x195c51c4e0789f2 0x382636286da8caf 0x329442c8a0516c5) (w 0x264c32986350942 0x267431c86371792 0x269438389890a86 0x25ba5b1caf90e06)) (q (w 0x2dc44be8b631502 0x137a5b1c6a1113e 0x12041d7860502c6 0x58c551895e82c7) (w 0x2aa4557885f142a 0x26943298ca510b6 0x2f244c98b630e06 0x26244ce86390c6e))) (q (q (w 0x26da0b1caf90e0e 0x150c2508c9f16f6 0x2814554816312de 0x2694652885910b6) (w 0x2f244c986530e06 0x18e431b87071312 0x58e5b18af9133a 0x58e0b187cf12f9)) (q (w 0x120456a47cf8c2e 0xdec1a188be95ab 0x23b257cc25103da 0x2aa440489ad0d02) (w 0x2bd25b1cca510b6 0x18940b14b7b83ce 0xbf41f2889e9c17 0x1bac1a589270af2)))) (q (q (q (w 0x26946f3869f1776 0x18d4212841b0c76 0x106e7058bbf121e 0x32e44af8b6312f9) (w 0x180432986a10c46 0x26743e7899302c6 0x320445f45798836 0x328c64f854b12de)) (q (w 0x249c57c86530d8a 0x106c2bc889f05fa 0x382c4878bbf1312 0x106e4ce87cf1326) (w 0x5ec4478dfb10f9 0x1adc5d182b317f6 0x25f42408e0b121e 0x2624311895f16c6))) (q (q (w 0x264c4ce86530e0e 0x106c38189a50f9e 0x2dea2bcc1630c02 0x2364311895f0902) (w 0xbf449389b306c6 0x382c4878579113e 0x1c0c4c489a50d8a 0x264c4ce841b0e0e)) (q (w 0x5da0b1c1630f9e 0x2ab45ca441b8266 0x1f3e5fd87b08af3 0x23b2556c47b0cf1) (w 0x15e442d86811012 0x2be61d78653172a 0x84a5ddc05707a5 0xc0c4d04de7807a)))))) (q (q (q (q (q (w 0x1bda6fdc90f02c6 0x1aa45c54e0b8cba 0x113454b84d89717 0x22fc1a586f29c1b) (w 0x384635386f29c1f 0x384e603815f198d 0x38560a781550e35 0x385e36483250db5)) (q (w 0x386629b84771471 0x359a6fdcdfb113d 0x264a70dc9930752 0x18043018e1d90aa) (w 0x33862b28ce09c3f 0x268438282611bf9 0x26944c4889f02c6 0x37f6682899284c3))) (q (q (w 0x26740b18e1f1341 0x196c3b94e1f9bf6 0x388e3628b949c43 0x20d44e88b951bf9) (w 0x26746fd86370d6a 0x1b140b189a11c3e 0x9a4338426184c2 0x36cc49346378cee)) (q (w 0x2a5e54b8a389bfb 0x37ec4d283011bf9 0x37ee44f81631342 0x37f62a18e13191d) (w 0x22fc3d1c54b0f45 0x28546fe896f1902 0x58c4d086b5107e 0x32de2a18cb69bfb)))) (q (q (q (w 0x307446c896f03ce 0x249c6fe897d16ca 0x9846fd8e1f0602 0x98644f81631342) (w 0x65a44fcd671325 0xd8c1bc4c1d820a 0x87c5c781969acf 0x128447b419784c2)) (q (w 0x20cc6f9829c971f 0x13e40bd8bfb02ee 0xd418c4df384c2 0x1c142b68d309bf7) (w 0xb3c0cb82f69bfb 0x34a42664197977e 0x18ec26c87d9140a 0x227a694c4a10c6a))) (q (q (w 0x227e13083a91c0e 0x37f445f811d1a51 0x14144b786350e0a 0x2672694c89f04c2) (w 0x339c0b5899317da 0x1ad441a8a6713a2 0x249c44f8d29134a 0x357a44fc1631342)) (q (w 0x25bc2cb811d19a6 0x37f46708d67117e 0x18d421284210e0a 0x249c44f84d704a2) (w 0x2efc0cb81631342 0x2fb61968c088b2f 0x48c09388bf12de 0x2fec0bd807b0f3e))))) (q (q (q (q (w 0x227c2cb89a502ee 0x26840cb8927177e 0x340a0cbc26102c6 0x5ec6f98833127a) (w 0x25f427c8c0f17f6 0x26241308bbf032e 0x58c61a89a0832f 0x37dc4878e1d032e)) (q (w 0x32ca0cbc1970c02 0x1aac1a28d1d0dea 0x165e16782610daa 0x17a244fc1311bc1) (w 0x194c5ca893d8cf6 0x5ac10a89931313 0x32ce4e88a6705f2 0x26ec6808e1b09b1))) (q (q (w 0x27444df8cb306aa 0xbfc35a890f106a 0x2692659c1631342 0x2d742cbcc110b2e) (w 0x249c669c1631342 0x253a659c99d1966 0xa442f44ce1810e 0x2dcc45f4ce78516)) (q (w 0x34c3cf88bf91b2 0x1f404481e903de 0x13f4542817510fa 0x65c130842104be) (w 0x58c45489a0950b 0x365445f48a986aa 0x21f4069879f023a 0x21c046807b12de)))) (q (q (q (w 0x5dc0b9895f09e6 0x984210825f150a 0x1efa069c105032e 0x351443e425f89fa) (w 0x97c4af84830f3f 0x9840cb80d30b46 0x383c4d240d3820a 0x17ac29985430a8a)) (q (w 0x381427384f312de 0x7f4127862712be 0x1c9c50a80d305ca 0x18ec35a8841107e) (w 0x65c12886350842 0x1a3c1638215187a 0x87c57f808705ea 0x25f417c82211326))) (q (q (w 0x249c13083551966 0x58c4d088a916ba 0x58c2cb89a08bd7 0x379449345978bd6) (w 0x58c4d085970f7f 0x23646ca879e9153 0x97c1b1895f0f3f 0x9840cb810501a6)) (q (w 0x2bfc01f85da81a7 0xbe417a821f0d1e 0x98231cc6390c6a 0xdc50948bf9266) (w 0x130c70280e709d6 0x21f404682450442 0x236445f895f1b2a 0x108431c83630b26))))))))) (q (q (q (q (q (q (q (q (w 0x65c2cc8251084a 0x130e41f8a1504c2 0x87c57f808702e5 0x1e7a31cc26105f2) (w 0x97c4af863906c6 0x34c17281fd0986 0x21043938261032e 0x27445ad883f142a)) (q (w 0x17ac659897d106a 0x130e4548597124e 0x165e0b186b51341 0x14cc70844c38986) (w 0x18e613586788bd7 0x2c8c17c83630b25 0x65c2cc84250842 0x9820cbc26109e6))) (q (q (w 0x334c3df4425946a 0x12fa3cfc1631342 0x30444dd89a50bd6 0x2854069837106aa) (w 0x20d441f8a0513a2 0x18d431d8597106e 0xc84659897d04a2 0x1e7c66989270986)) (q (w 0xf4a069c1631342 0x87c110842504be 0x12ac210819709ce 0x34c4b7826109e6) (w 0x34e3cf8cb312fa 0x1c4a0cbc69b09d5 0x18444ce4251823e 0x9860b189a101a6)))) (q (q (q (w 0x180442a8c351325 0x2684130890f01a6 0x12c6e740d382c6 0x9862298ca482c7) (w 0x1fac2aa442189b2 0x30c1ea44258eea 0x130e20380ef08ce 0xb32208c4110aa9)) (q (w 0x1b0c37b42cd861a 0x1c1446945558de6 0x165e1a28b5f06f6 0x266a2f5c0bd11bd) (w 0xf6c38546358ce2 0x63c0e943db8042 0x1dd6181802c8c77 0x95e19982570f29))) (q (q (w 0xe0429d82610825 0xa441ad4333924a 0x2f4c6528c110612 0x8ac09288008f2b) (w 0xb3c52782f71202 0xe541d58d8c8f3f 0xd14382837a8f7f 0x1d14001815a8fd7)) (q (w 0x10bc00388e915c2 0xb3c37a48558a6a 0x26246208d0090fb 0x274445fc98b1153) (w 0x1ad446cc83514ce 0x263c1a2879f130a 0x1abc37a88b90aa2 0x248444c8cc7059e))))) (q (q (q (q (w 0x34c61d479f8eea 0x11c46248678921f 0x2284204840300f2 0x257e11585fa924f) (w 0x249c44989ad1136 0x369c31e85c50b96 0x2ba460f87ff121e 0x221435780bb15c6)) (q (w 0x135c25b8519114a 0x150c2a28c390942 0x114c3298df48177 0x1f420384710ce2) (w 0x22ea493c3a91166 0x230449389ad12be 0x1bcc31e85c50b96 0x494106801b121e))) (q (q (w 0x32f46238c1f1202 0x171635583a9059e 0x1714357887d1189 0xe3c1d4804b0176) (w 0x209c26084d918ba 0x20f450289bf13a2 0x1ad46038837106a 0x1dd400384a10d66)) (q (w 0x30e42a085350a66 0x26c3cf85430a8a 0x1bbc57283748177 0x1b0c63682f48b8b) (w 0xd741b0826290fb 0x192c480c0d305ea 0x249e353887d0de6 0x192c1318a9104a9)))) (q (q (q (w 0x249c34a82d50de6 0xd2c35a883513a2 0x2ec49688ad0d4e 0x1e7c29985430a8a) (w 0x2ee66380d30136 0x46c29e854f1b19 0x30e43578a4e8a9f 0x113422986708f3f)) (q (w 0x25be1c88412924f 0x268a154c2a90ee5 0x30424bec62d154e 0x311c4c7899396ba) (w 0xb6c05d81050136 0x26863668b56933b 0x1bec22986cb0825 0x1b2c41649a58dfa))) (q (q (w 0x12841c887bf03f2 0x1a5448041f9821a 0x1bc4353864b0dde 0x23041a5856d0e0a) (w 0x284e32585da8adb 0x26c51ac2ff1241 0x78c39f499d933a 0x3d4003871d0236)) (q (w 0x2b96623888c950b 0x1bdc16684530efd 0xb3662e867f16b6 0x269422681c30b45) (w 0x1b3418486fa95d3 0x150457488e895ff 0x1d144744ae998ba 0x268437b815b08a6)))))) (q (q (q (q (q (w 0x12c62e80070d9a 0x7cc14380dc9647 0x1d043ce875f06b6 0x11540ad85a30e32) (w 0x23a457489a5089a 0x15040258c5d000e 0x311c43540dd9646 0x24b222acae51b32)) (q (w 0xa3411b47198f3e 0x179411b428d850e 0x11546ca82af0776 0x166437e828d14de) (w 0xabc06d428d98ba 0xd640e181c914de 0x1dfc3b887a9051a 0x36e0258c5d000e))) (q (q (w 0x36c0f4844d0b45 0x1d140ad871908aa 0x15042a18b2301ba 0x8c01484bb1482) (w 0x3d4090801f0056 0xbfc05d8a85020a 0x274450a84d90096 0x1db439d8a05137e)) (q (w 0x210441b8835107e 0x26742cc86b5180e 0x128426b84b70d66 0x7da00fc775000e) (w 0x1dca011c3ab075e 0x2cf2014c2b10556 0xaa205dc54d0a76 0x103c20840db855e)))) (q (q (q (w 0x1304217870a81bb 0x25bc25d4121897e 0x1364015816282b7 0x20d450289bf0976) (w 0x128435a8c07106e 0x12c5424163800e 0x20fc4df8a1509b2 0x128435a8c07106a)) (q (w 0xec43df416382c6 0xe400541c98722 0x263c60f89208017 0xa3634885d283ef) (w 0x84a154c10b0a9d 0x34c13142af8c96 0xd96069836484c7 0x1f42207c0d30fb5))) (q (q (w 0x34c586441181a6 0xcfe069833e88ab 0x17ca2a7c0d31579 0x34c5e745e581a6) (w 0x1c660698be48be7 0x316226ac0d309a9 0x34c19e474181a6 0x4e0698012867b)) (q (w 0x24e23a2c0d310ad 0x34c4a0475f81a6 0x5e06980168edb 0xf1200cc0d30031) (w 0x34c39743c581a6 0x1dd606988908e5f 0x27023cfc0d31705 0x34c67f47bf81a6))))) (q (q (q (q (w 0x1f6e0698d5c8fa3 0x31fa42bc0d315cd 0x34c598489181a6 0x34e0698d2491d3) (w 0x240249cc1ef0b49 0x3d439f4941968e 0x1db43ed40f5800e 0x63c01c8277016a)) (q (w 0x30e43e081bd05ce 0x7e117801e8f83 0x331a4b7c343149d 0x4c401499d8a86) (w 0xcc638a83309383 0x1792520c2b70be5 0x5c4e04a858432 0x7c01649c18032))) (q (q (w 0x2b9e3df8370957b 0xce43df4b0d86ca 0x37840828cc69647 0x2cc635984d7096e) (w 0x1f6c5a3c205049d 0x1fac19a87be96af 0xdd41ae87be8fd7 0x1efc4374b5d86f6)) (q (w 0x21be5ae83390e82 0x21c2024c04917b5 0x189c4d84b73811a 0x2e0e30d8d6a9363) (w 0x2f3e44c81171241 0x92a1d8c3b109b9 0x45c494421b8436 0x47444644dd9142)))) (q (q (q (w 0x2caa588cb11110a 0x8245c14bdb8412 0x3240734be58d5e 0x30ee1808898986b) (w 0x3126091812f1001 0x226a62ccd9d1309 0x5641d84c6d9b3a 0x2f6e3578bda8763)) (q (w 0x8044804c7f8686 0x334e1a58b5c9967 0x2b9a591cb231acd 0x384c0b14cff831e) (w 0x3920b1c99d196e 0x47c07a40e5857a 0x34963138408996f 0x2cc2694c1051bc1))) (q (q (w 0x5c00d4d5d8b32 0x26c26afc0130032 0x10e420349b18412 0x35ae36387bc9acf) (w 0x340a6d3cd9d1331 0x24dc4b24de585ae 0x2db60918b6c9be7 0x10226fbc35d04c5)) (q (w 0x8fe1b885dd047e 0x58a5f4c62117d1 0x8c41641638a86 0x2b9445240238a76) (w 0x3854226841295cb 0x4542d18a4b184a 0x2b920afc38102be 0x301c082815f02c6))))))) (q (q (q (q (q (q (w 0x26fc26c883f142a 0x58e25086b5106a 0x15144ce8c3917b5 0x28142508163097e) (w 0x37f655e86b5106e 0xd8c05e823f1235 0x53c1a588c90392 0x223449688ad02a6)) (q (w 0x166428c8abd1bfa 0x301c25b86b309ae 0x26fc26c83a90702 0x13041c7899d106a) (w 0x58c25f85450a6a 0x1ad441b8a050942 0x1fec3108a1082c7 0x267611082f2847f))) (q (q (w 0xbca586c18f1619 0x2c340dc4dfd8d32 0x111416180b49c0f 0xd9470381b506e2) (w 0xb3c4804445961a 0xd8410c8b969c0f 0x98a707cd21178a 0xd9405e831f0432)) (q (w 0x1efc07d8a209c23 0x165c1a282071002 0x7dc5238363059e 0x17aa103c8d3131e) (w 0x1fac5ed8bc50432 0x2d72103ce0f040e 0x383a2cbc7051646 0x17ae55e8993020a)))) (q (q (q (w 0xc3441685e303e9 0x7d636289d10dee 0x72441685e31be9 0x12c1ad8157059a) (w 0xdfc3bf879d0522 0x13644e886f708a6 0x1dfc0fa84a1137e 0x136437b837f08a6)) (q (w 0x28144df89d10982 0x20dc41a854d0a76 0x304435a8cc7180e 0x81a0fac4a10d8a) (w 0x17ac0fa8abd02c6 0x2f2c6d988a4840f 0x17ac0fa8abd040e 0x1e641998794840f))) (q (q (w 0x26fc4e8871309b2 0x5540a98e15171e 0x1ad46038837106a 0xb3648b84a10d8a) (w 0x24b4186c70519a5 0x2c440848115059a 0x2f2c4644109911a 0x4240fa892d0b2e)) (q (w 0x58c1038921111a 0x1c6c0ad4109957a 0x1efc12741158552 0x56e10483350c4e) (w 0x42c08a41638a2a 0x884700410b8236 0x4561b881730432 0x37da08dc36305f2))))) (q (q (q (q (w 0x58c0bd420786c2 0x4d400d807b02c7 0x151444f8de1024a 0x135c25b85991aba) (w 0x9041b842a98d66 0x309c64142cd85ce 0x12e41d783338efe 0x2f4c51488650a76)) (q (w 0xb3419083431812 0x17404684530522 0x5cc0bb84d9194a 0x2e3c4df89d11616) (w 0xd5441b8835107e 0x1b1460881f50d6a 0xaa40ae80070942 0x2af47078abd0212))) (q (q (w 0x135c25b8162859b 0xaa4400807b0d66 0x25941d78da682c7 0x1f9403d817b0a1e) (w 0x20d44df84d90752 0x58c3f584a10d6a 0x414092813503ea 0x58e0848abd059a)) (q (w 0x3782154c5451ab9 0xb3635984d7096e 0xdc42ee82430bf9 0x304465283550ca2) (w 0x24b43828b5c8487 0x12e419942438486 0x2f4c5c782910a76 0x1b1460881f5194a)))) (q (q (q (w 0x20dc084815d000e 0x373441f8b0b13a2 0x20d44df84d9075e 0x21ba199c4a10d6a) (w 0xccc49684b98e0a 0x20ec43582430642 0x136402e808d0752 0x20d44df89d102e6)) (q (w 0x33b448d84a10d6a 0x58c55e8109059a 0xd5468089228487 0x14545228be91252) (w 0x136403d83a902f6 0x48c4df89d11006 0x1ad44568835025e 0x135c25b89210552))) (q (q (w 0x2af408486b30942 0x24b425c81630486 0x58c121810503ea 0x143c6b14109957a) (w 0x7d61ca8dd282c7 0x8fe1c6823f0f91 0x8a121c37f15c1 0x8e1c084a10d8a)) (q (w 0xed45ca86cb0849 0x36743ad8d048553 0xd9458f8262859b 0x10962f98cfe8667) (w 0x8a2cbc3551489 0x8e1bf81c90596 0xdd2165c3010ffd 0x1c4c05d45dd8e82)))))) (q (q (q (q (q (w 0x130425d810d023e 0x1a1c16382f48bd7 0x8c3d083bb0bc6 0x2e3c1aa853b0176) (w 0x329422985eb0d8a 0x26fc26c804b13a2 0x8e25087ab140a 0x2bfc086811f19f5)) (q (w 0x8c5e984bf1b1e 0x1364652804b0522 0x28144e189bf13a2 0x1eac6038837106a) (w 0x12843628c110d6a 0xc344cc40238212 0x98a2f1c2211176 0x1dcc13285eb98c2))) (q (q (w 0x1e561aa835914b6 0xeec6f986530ad9 0x1bf44d2842b07d6 0x3740b9805d0f2a) (w 0x1c6c4d087a90fd2 0x3d4387870d0e26 0x43408e811f0096 0x2c2c26084d9020a)) (q (w 0x20fc50289bf13a2 0x1ad46038837106a 0x1c01181090942 0x136206ec59902ba) (w 0x37ca07ac3af062e 0x34a4260431790de 0x12dc35a8837140a 0x37435984a109ae)))) (q (q (q (w 0x2c4418688a481bb 0x281426083bb822e 0xb6c25086b5106e 0x15b606e80230212) (w 0x2ba21ddc2db0775 0x47c025873f0e36 0x130426c8117021a 0x28144df89d1142a)) (q (w 0x301c41b8835107e 0x42425086b50f56 0x1c342b68c3a8e1b 0x369a06ec10901ba) (w 0x15b61d483af0972 0x15b46f98705062d 0x1ad441a89bf09b2 0x230218bc0230942))) (q (q (w 0x15b426c430d861a 0xc344d4456d8942 0x1b341328778861b 0x1bec4d282630cb6) (w 0xd541ae83610dfa 0xc3415485e305f2 0x27442cc842f06fe 0x1ad441a89bf09b2)) (q (w 0xc0445042a98942 0xd6c0a9889a861b 0x1c7c17c87970442 0xa1c13486cd06aa) (w 0x249c33b86f70dfa 0x22a46fa844d08a6 0x15b4154853d061a 0x274441384d90096))))) (q (q (q (q (w 0x20d441e89bf14ce 0x42425086b5180e 0x374217837f0046 0x36743fd42a9862e) (w 0x3cc5fd817b00f6 0x7240ab815d0e7e 0xebc28a8c590a6a 0x135c25b83d7072a)) (q (w 0xaa406e837f0d66 0x26fc26c804b0752 0x301c25086b5106a 0x25845f4899481e7) (w 0x98c13288388393 0xd741b089a10dfa 0x291c52288db06aa 0x378409781230fce))) (q (q (w 0x14d44c5453d9182 0x135c25b81c90a7a 0xea4217837f0d66 0x724576898a8393) (w 0x1ec3e441c98942 0x340c69c817b05ae 0x2594459895b0696 0x165c3fd453d8a2a)) (q (w 0x114c09781230dfa 0x22ec29a8df51bc2 0x12dc29e8be9130a 0x261229ec3a90a66) (w 0x14f4576895917d2 0x12c07981c91152 0x299c4e884d90752 0x20dc41a8a05137e)))) (q (q (q (w 0x128426b86b5180e 0xdfc01181090d66 0x3ce15480dd085e 0x316429a8c5718d9) (w 0x13646e683a9075e 0x10bc1bf83950942 0x2fa445f89848393 0x11c42d1453d92b2)) (q (w 0x424079830c8adb 0xdc43a08708861b 0xd541538a5b06f2 0x113422986fd0cee) (w 0x14d418688a91bea 0x10bc1bf86b30a7a 0x20f441389d114ce 0x128426c804b0752))) (q (q (w 0x20d44df81c9136e 0x37415480f30d6a 0x19fc0e387ba81bb 0x37340fc81f5134a) (w 0x274408684bb0722 0x26fc26c804b000a 0x2cc2079c4a1097e 0x12220e4c0dd062e)) (q (w 0x11342148da11152 0x22642cf859b03d2 0x1eb43e580f30776 0x13640258005196e) (w 0x299c4e88a150976 0x20d441f8a05137e 0x1ad46038cc7106e 0x37418080070046)))))))) (q (q (q (q (q (q (q (w 0xb40e484a10212 0x10ac1f04023803e 0x8842f4899081bb 0x3ce318862f042a) (w 0x1a1c07982c705ed 0x18c42508633106e 0x243435a883514ce 0x227200fc023003e)) (q (w 0x290438c40238602 0x37742fd40f396ba 0x143435f41098c3e 0x1d6c2fc41c98c52) (w 0xc3647c85d68553 0x36c218bcb450ced 0x8845f48d030f02 0x26dc0af84d88777))) (q (q (w 0x57e2508adf142a 0x24a21f0c2cf1281 0xbd4491835519b2 0x21c40182d71a06) (w 0x377c3e9891b02e6 0x1c1c07944298942 0xcc613583308857 0x1b64184844d8522)) (q (w 0x150c4da8ca50dba 0x28bc35d44538d8a 0x1c0c60285170c52 0x214442f8453125a) (w 0x2234215892102be 0x135c25b819f0852 0xc8419d415f820a 0xcee6a2811b10d6)))) (q (q (q (w 0xeac5028d6b0215 0x2fac3f981a10096 0x78c2cf8b0515ee 0x414362833b1192) (w 0x42e2508545122e 0x24b40d0c70310dd 0x28c448d810b0677 0x2c4469f89210d42)) (q (w 0x3074495815f115a 0x1302085c01f020a 0x81c52d415f83ea 0x12261a085e50853) (w 0xd543e689d11369 0x12844ee89b31732 0x14f46598b2a8a7b 0xb3c00f88c30912))) (q (q (w 0x240410087568a7b 0xb3c63f853d0912 0x37b412642018216 0x2844151875a8a7b) (w 0x1a6417c861f139a 0x99451c459785ee 0x274442884528bc7 0x150c25f87cd14ba)) (q (w 0x24b438180f288a7 0x67c215892108a6 0x2114652442b8942 0x12845cc87cd13a2) (w 0x24b43818dc088a7 0x114e00f892b08a6 0x114c2cbc2210b2d 0x114e00f892b0d42))))) (q (q (q (q (w 0x22b2343c6a11b81 0x804495842b08a6 0x2f6a085c01f0216 0x2fc449142018912) (w 0x1dda215cb950dee 0x156c4144453840a 0x123c24a88288ab7 0x1c3e16188808e1b)) (q (w 0x294a3abc5891051 0xeac5f3478180f6 0x194c5f747958b22 0x1eb632582628f57) (w 0x2224611877704c5 0x92c1278295067a 0xa5610480930c4e 0xe1c13187910435))) (q (q (w 0x17643bb82d3007e 0x22241738c2305d2 0x86e3138209045e 0x1752169c6b7049d) (w 0x32ea3ddc5d91b92 0xae412347cb940e 0xfc6e442b9843a 0x2a723f4c5d90baa)) (q (w 0x2faa416c477076a 0x1a940e4483b83ce 0x227e31f8b209113 0x22fe4d88d2b070d) (w 0x220247cc34b1159 0xe9c2a74927890e 0x156e2b5855a9283 0x27024c9c6290a2d)))) (q (q (q (w 0xf522b4c5590ad2 0x2696204840d08b6 0x189c10583a10bad 0x273624888289363) (w 0x215a4eec6970a9d 0x18945474a0786ca 0x2bc456c89b69443 0x29065dc83889453)) (q (w 0xe1c21f80870fad 0x1a6416b85d90baa 0x95416648f191e2 0x2af64cb82558442) (w 0x1b1449b896315f2 0x2b6600f898d134e 0x2562574c2210609 0x261457c8af1915e))) (q (q (w 0x1c1c2cb898b0d8a 0x196451c4ad995b2 0x26d437b89a106b2 0x270c42f8b1f96fe) (w 0x1f6456f854d0a76 0x1b1408b89b713de 0xb0c2c487349643 0x10941b881d703a6)) (q (w 0xcb45d04b238be6 0x2f452d8b229663 0x54c5904b2386c6 0x2c8459188dc9643) (w 0x228c4d38b311186 0x42c00f84a1129a 0x3945034b238e0e 0x22e446980e586c6)))))) (q (q (q (q (q (w 0x22644c58b311642 0x128456c8b231276 0x277c4d54a078216 0x2512503c01f140e) (w 0x166438449458642 0x70c4ea4ad9940e 0x1c444d649d5990e 0x21fa590c4810e23)) (q (w 0x1f4c0b9892f011a 0x150c4f789f3020a 0x39442488c09647 0x197c5b14b318d8a) (w 0x1f4c38989610ee6 0x197e0858105023e 0x197c58d8b891835 0x5644ea83250656))) (q (q (w 0x2c8c59888db02ae 0x135c4508597132a 0x197e2a180070216 0x2c8e0b987d316e5) (w 0x165c3628b951135 0x1204243885f1646 0x26dc4f9810515be 0x23c24f9c54313de)) (q (w 0xaf41b882750c4a 0xd8c1f6885705ea 0x275416f81f890af 0x133425d84d90762) (w 0x165c50289bf11aa 0x2c842cd87f30fe2 0x7e62a184a10902 0x2bd416fc6590f09)))) (q (q (q (w 0x7a40ac8af7193e 0x1f4c59188cd125e 0x47c36285430942 0x2c021d8c105021a) (w 0x12843628ca50cd6 0x27443f9859b0a86 0x133625f87cd140a 0x128442b81f90762)) (q (w 0x281c2a18ad90216 0x43408f88f483f3 0x12c5028b8f097e 0x2be42bc83b510b2) (w 0x165c362889b172a 0x128432f89f303f2 0x150c0038ad90216 0x128426641f9940e))) (q (q (w 0x19ec50043b18a86 0x194c57c83af135a 0x13345c48964899b 0x22944d485971332) (w 0x7e656c84a103f2 0x236c53f80e51181 0x150c25f8a5d10a2 0x35241d884a1022e)) (q (w 0x150c25f8a050fe6 0x2b8232fc1170942 0x217c454478588ee 0x1f4e3ee8adf1016) (w 0x2bb42a281ed15f9 0x1f4c0a989b690af 0x165c072899911be 0x128442b88c51352))))) (q (q (q (q (w 0x281c56c81f90cbe 0x11946f641f98216 0xb341b382fa8cbf 0x4745c843678442) (w 0x3cc5ae88c30642 0x344425f48f19356 0x23c625088f093ab 0x42a4f9c1ef14ad)) (q (w 0x23c600f81f911e2 0x7e647881f90d0d 0x3632478c1fd05c9 0x17fa500c3b7076a) (w 0x2d344984a078d32 0x133455e4a57820a 0x34044cb4abd934e 0x258c2508abc95b3))) (q (q (w 0x121c33b4abd803e 0x2244348845295c3 0x322a448c6a70de6 0x31ca57eca4506da) (w 0x22a2590cde119c2 0x1f34591ca6713a2 0x2bf459088c315da 0x135c25b83bb132e)) (q (w 0x7c4d3898d0942 0x2af40858627126e 0x19e249bc01f1146 0x3241314abd904e) (w 0x7e4382898c9663 0x34c3904b4d803e 0x296c15e87bf084a 0x2d7a069c36306e2)))) (q (q (q (w 0x220446e84258586 0x1e125aec1f103ce 0x5bc2d180210902 0x28143f884c116ba) (w 0x1f843ec89bf0e9e 0x269c4db85410a6a 0x45c4a6834b13de 0x8625088571186)) (q (w 0x54c46e834b01a5 0x2d3442b88c30042 0x7e408584a1126e 0x12dc69440d3803e) (w 0x24de43781f88f0b 0x289446140d381a6 0x166c23e8c28969b 0xa343754a6994d2))) (q (q (w 0xa3635386490736 0xdca5afc5331931 0x2441274b63840e 0x16442df815e96e7) (w 0x168c3f987f1140a 0x57e2508d550902 0x7e6069870303f1 0x24da2dfccd51309)) (q (w 0x7e4343493783f2 0x19c45a285a283f3 0x1aec4c986bc968b 0x135c34f815d0b32) (w 0x144c56d4993896e 0x2e2614b875e95b7 0x22ea5c7cbcd1309 0x21b445d4b91979a))))))) (q (w 0x282428b486d9166 0x301435984b70b32 0x282626b869f0d76 0x28245ccc09b1131) (w 0xa099116 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,548888),(5,98967322140813),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,66527433515093),(16,344406964819883418083669193650752542941206),(17,83571004760117),(20,14610330271413866733609),(22,1376296),(36,886453928013460644046087454743),(56,8080619758073603588243),(77,1843241),(78,73752444949314401467441285),(79,1121530462063894697),(93,119688268305299409180672066),(94,1360031),(105,9150346227178059522133),(109,14610298719827592028177),(110,99135754550044025355288644),(113,75564874335441879278280851),(114,11342700701),(121,17181253789),(122,31435871731117795167469576),(124,1121523314164293729),(132,616563963369094323334083297414),(133,6235476935654773530676),(138,7010609517659516248212),(141,846769649349763220),(144,6896229739833882389283882276012036),(162,954862087519273109),(163,109959283810345),(165,123160269340830),(173,110513066680456),(175,153825244086817494434176115447429104549894),(177,123708548259975),(181,15503704233),(182,16711868617),(190,972894627769155717),(192,140754200305817),(194,2150128559605231334346751075393563),(198,1035941177416278153),(203,122060220711091),(205,119858781192347),(208,16980582569),(209,562997787881807901),(219,66498963570875804693971084),(226,3547423),(228,1121530462734983337),(234,999886538451083406),(240,14496768021),(250,2150158272886700121074969509773318),(251,1008896484806754356),(252,9187239715325478625365),(253,127008023060649),(256,1482921),(259,1564844),(263,1062977068563013765),(267,1324083581899038726),(269,626472622282134960969392398456),(273,8560329705974398263431),(287,59848063728020279710761032),(289,32039854985043498058162180),(296,119989023840511190087385094),(297,1153045214430691535),(298,1892521),(299,37480611392548597035008028),(303,968384432145899668),(304,210015110160455),(305,12483674284),(323,25635987503),(326,9445872504003129614537),(329,16711950551),(330,1139521218791415961),(333,136351522684969),(334,69521536635570077950345353),(340,8560329705973324562598),(343,9335119953376042066052),(348,8560329677933764706449),(357,5608467797629438206005),(358,15503573161),(361,77682671366166519336960136),(366,136349642825769),(367,2292187138731625163438583766368260),(368,118761685925959),(371,103366241058964),(374,1008923426667438233),(375,140754468380820),(386,1071984270166704294),(387,37782510945686459863269398),(390,76170886807767536089759877),(392,1270082716897075218),(393,124826092160020613624643610),(395,13023910283276955811888),(396,990910679573102740),(397,3579060210201176481821),(403,4464621025926817505309),(407,117110606307481),(408,32947139568993738032529436),(409,999894786331893917),(410,12550840489),(413,1121495274604167220),(414,139100905971886),(415,139100905914525),(422,4612122917624860639254),(434,12819202207),(435,127005539770527),(436,36573843403005762589663249),(446,80273342496835),(450,16913375373),(451,108311694327940),(452,109411205955716),(453,116008275722372),(454,124804368744580),(459,1459208065542299652),(460,73752777004220180550230217),(467,954875284611965060),(472,4612194978517433884692),(476,12027664488512367419431),(477,15503794345),(482,8043748802220925706372),(488,963883583378350214),(489,1035941177416278150),(490,1035945575865442438),(493,22972210321121080456060934),(496,16376045716),(497,4612194984565888835632),(498,140754200207513),(502,2007230),(503,65289853509024612403519621),(519,9298203972522273767557),(520,15503704236),(521,15053020595190753755202),(523,112709740839044),(525,118761551274137),(526,113809252466820),(528,14094852772111974023247),(529,120406322233476),(530,103365435711633),(531,1121517267924459668),(532,11745460393),(533,115461603062460804261224500),(536,99135939067026007887781958),(538,9445872495206566863053),(546,56825859963044686034272388),(550,274855635860932423614562992156),(553,1139538264241578153),(554,140749300818077),(555,1022653937483565694363330273350),(556,15680227902597896912910),(575,1130537662727880868),(580,12685058217),(602,981902380739747986),(604,16980385961),(606,12544200349122673803284),(609,38552277361872608571644550915734773896),(614,4169432591650293170249),(618,105015844151461),(622,810731503327289365),(624,8117414156583860076691),(655,1121530463137751241),(656,1040449725517078681),(657,15495814511654205014042),(664,75566055071195379098968221),(670,574468863360725217921069293734),(679,9298258019017209512132),(682,115461750924706449433526382),(685,9150598491985956544632),(692,9335065932723052249140),(694,193528073035808),(700,4501514517373711433798),(701,1135030266232471708),(703,4464580493531446640672),(712,1860048774350102601),(714,9150490359409638965264),(715,16711999657),(726,1044962122310688903),(732,9445746397715736682697),(735,9335174024058354057312),(737,130857454854310),(738,14094465532923301560508),(742,981901280825409620),(743,815235655193903188),(744,626471412470925673997687627924),(747,129757942939812),(750,140754468454574),(752,15237479035876024066086),(753,428359293447726618612752400430),(754,12685058222),(757,12752109740),(761,12685000861),(762,131404995559591),(789,102767402575371550436532244),(794,13577299093590050144336),(795,13577312605488242360365),(796,111225344837124888237309997),(797,855786744209186958),(802,1639371844329504812),(803,1639378441399271468),(807,138554371571884),(811,18777597050402363529304283675741339692),(815,1076477972109123721),(816,13503521126143398363182),(818,16040902862),(819,16040706222),(835,17181909161),(837,1022438075987951764),(860,1153058409375523029),(864,73753182904654541010337960),(873,138555311210682),(888,1153060608667254972),(890,1098977826827378841),(895,115465624137407002751582270),(901,22972247214609227875139588),(902,9150598490336890331256),(903,1116990025709322256),(904,31133418937806000879173705),(905,1787965337157812228),(906,1751958533056086060),(907,1823994134176776196),(908,17181311133),(909,1842008532686258180),(910,1585320400852877341),(911,1769972931565568044),(912,1126004373065261210),(913,188022327517254),(914,11400650838089163833364),(915,3547445),(916,7674638263315883761806),(917,3252489),(918,118760746066073),(919,104466222629009),(921,3318031),(922,113260906021007),(923,123709488226505),(924,3514641),(925,3547409),(926,1013427024415490181),(927,19948382936384840604368900),(928,16980091054),(929,139104663568468),(930,17181409425),(933,2892057),(934,2109568691251538281200733216997384),(935,3547417),(937,3350811),(938,240188175866838092727716053004),(939,74961702855362755492569208),(940,3547421),(941,16040648878),(942,120960709206217),(943,77380587606836832189685934),(944,3350817),(945,3252519),(946,27649843304),(947,3350823),(949,1044959372659728548),(950,12483698833),(951,1013430876733325513),(952,14499618272979467206722),(953,1783483730447679532),(954,16980385937),(955,1139538264241578148),(956,1842030525603495980),(957,1044959372659425413),(959,14942340130748496445506),(960,74959636504734939191738488),(961,990909030104334484),(962,74961665921315269969092629),(963,117111478493331),(964,959376134184804486),(965,563016480787718217),(966,1013430876733251732),(967,851249057170784348),(968,74960817064825511073480744),(969,1135043460573135024),(970,34155991718737759120728072),(973,9224227824150619873437),(975,1098983325056802993),(976,3252551),(977,1585335794820947993),(978,1040449724912705683),(981,13208422761659592663110),(982,139104127238318),(984,1040453574210543748),(985,34155954825245761330094088),(986,3481929),(987,7969952822025031950489),(988,7822126636516986896468),(989,73753035303672658330419332),(990,15385134047211947704346),(991,12483698857),(992,4462635247049156037747227988295708),(993,1153060604975915181),(994,80273342496875),(995,756685010740740136),(996,900800198816596040),(997,1535789601850622025),(999,1040453574210543769),(1000,1013429776953188487),(1001,188573828317287),(1003,9298226493818341236872),(1005,103365905580191),(1007,16711950489),(1009,954843394345042004),(1010,1134987379439861884),(1011,80273342496880),(1012,73753035303672658330419349),(1013,139103321890985),(1015,963850593599782998),(1020,4501514520123631067177),(1021,1035908187637710950),(1023,684627416702812184),(1024,1008886589873487968),(1025,810728206269186100),(1026,563003283292282909),(1027,16040706239),(1028,3449191),(1029,3481959),(1031,277331515939624790701357154348),(1032,99517748904069),(1033,61147003104704681136571173945312116802),(1035,37783433282889047305846804),(1036,3006791),(1037,657604719426961424),(1039,15053047628335000698926),(1041,3121521),(1042,954875284611965077),(1043,3481969),(1044,1117012568181407864),(1046,34155954870289456265691158),(1047,711654512695975969),(1048,37782695435645196773670965),(1049,118761685328007),(1052,33551491928950896100589612),(1053,29319845718422569682673686),(1057,119998505561551667107905540),(1058,126455917699124),(1060,4612235505416387600413),(1061,972895730300952708),(1066,144295842350401367136423780682254497538054),(1067,3579051201351513251865),(1076,37783101264009320020279328),(1078,76473745271819664011886620),(1079,17181941929),(1086,25637642418),(1092,1121520015763742889),(1095,1035946675981058195),(1096,76473265998784158655389853),(1103,2535581007852476998544656895000622),(1108,1720571877821055079),(1109,1126036811544150194),(1111,16711753881),(1112,62644818754065449564341818817591713862),(1119,73751891402854462116642948),(1123,9003002018649834406021),(1125,711649014467035166),(1132,1697980211801153632),(1136,436895897260105753),(1137,139100369035433),(1138,31060567259791251540050830394205915729809016954901),(1139,860283745827127432),(1140,1040433780048076967),(1141,257519336601526065335468851208),(1142,108202919607636519910301769),(1143,1540278906819649555),(1144,11363937476332505939988),(1145,1720511962356359265),(1146,3791296842547661555304992802129661419673665540),(1147,15385147574503101579341),(1148,1139514621653581852),(1149,227057339342951),(1151,16040706225),(1152,1458348),(1159,139105066721452),(1164,262468981064678267941168398340),(1171,9150233644884560715857),(1175,109957673000977),(1176,99136086640987943144554504),(1177,118210990252185),(1178,257520848017045989605989679112),(1179,761166618121920597),(1180,12986944727638283100177),(1182,13208422760010325221414),(1184,623995532835135331207757758596),(1185,1540287703248707663),(1186,11811676221),(1187,123314603042287727034376258),(1189,1139531116677685405),(1191,86321931550853),(1192,22951944259),(1193,1116994974048518160),(1199,1044962122311188615),(1207,134152566579348),(1214,208924121587804),(1220,14094924823110083207206),(1225,633901773859445036420187201561),(1230,127006345150633),(1232,25636069407),(1234,574473699433001609407595872390),(1238,1540287703248683081),(1239,1540287703248683087),(1240,129755862343813),(1241,1556661),(1242,25636610110),(1243,188022327517206),(1244,779213455781740692),(1245,25636266046),(1246,1458335),(1247,3383639),(1248,981897982156111924),(1249,3416445),(1250,3121505),(1251,4612235516962065317968),(1252,4612235516962065317920),(1253,16040476847),(1254,74961702832839809687953528),(1255,1720443784716410942),(1256,3383679),(1257,3137917),(1258,3579082728200118861844),(1259,6494042131301458313297),(1260,37783101313563761341857872),(1261,1540278906014392345),(1262,9298258019016202879172),(1263,141303955292256),(1264,8006697641899207491636),(1265,977365239832674376),(1266,977347095474798616),(1267,977365239832772680),(1268,977347096280104984),(1269,8006697660041149349940),(1270,3137913),(1271,414379000178327572),(1272,2271904730338006202848682145497134),(1273,29319661241973535297216529),(1274,13577312602188096593959),(1275,3137889),(1276,210562986934304),(1277,391859901523591188),(1278,977365238222061640),(1279,111225640025578959729721392),(1280,2150190460839210870385628521054212),(1281,1153058408301666473),(1282,3416405),(1283,1071983718196207782),(1284,633901773859440563057129594904),(1285,1049422284114690072),(1286,9003074081740625051817),(1287,16711876809),(1288,1044962122311188649),(1289,9335151503864080212132),(1290,3514721),(1291,139104932864215),(1292,3449173),(1293,1720563081526566934),(1294,1720563081526566982),(1295,999917878962102407),(1296,16711876777),(1297,689132662241525788),(1298,3579051201351513268253),(1299,8006697660043565269044),(1300,4612100397427566542870),(1301,4501514520123631525968),(1302,1121524411595014184),(1303,136905640345652),(1304,1121530461124108441),(1305,226505905537056),(1306,1008905280698449961),(1307,130857454854342),(1308,262470492037476332793191841836),(1309,139104663568436),(1310,11946762375),(1311,1098981675319402643),(1312,109413353537668),(1313,1153060609606779061),(1314,12752068743),(1315,11342700679),(1316,1556627),(1317,1585320401255964704),(1318,9335025395928627650708),(1319,134153036538004),(1320,188024743452694),(1321,1116972980930379896),(1322,977365239832690760),(1323,3022358836828627750291979041800200),(1324,104466222522513),(1325,12752117929),(1326,3514709),(1327,9297843613625530097688),(1328,118761685827763),(1329,3449209),(1330,12544348966810663952413),(1331,3383655),(1332,4605623893441552861993417080446499935188664364),(1333,1728678),(1334,9335052421375286984858),(1335,1819512527466643500),(1336,8560329678483520290951),(1337,3579082728198776291348),(1338,22885113960),(1339,1720563079982858262),(1340,140754468339869),(1341,136904768676053),(1342,4612231011163079073852),(1343,1711436584387518493),(1344,136904768659609),(1345,972894631594893460),(1346,103915996913831),(1347,9445872510600199241915),(1348,118760745934993),(1349,9003056067342652514500),(1350,77682819061743790233108658),(1351,16712007896),(1352,12617900199),(1353,544992736026787920),(1354,563016481458946151),(1355,63472928973485437791858466698069131308),(1356,563009333559525408),(1357,1008928926440472731),(1358,3579060207452397240342),(1359,9150589481488032718968),(1360,2941257),(1361,136904768659657),(1362,9002970490152766570589),(1363,208915598770268),(1364,3449175),(1365,3137879),(1366,111225344855152481960271920),(1367,3449161),(1368,31435650392705809278074888),(1369,257520848017045989606123896840),(1370,31435650338658765257310216),(1371,1040455769877504071),(1372,63478101351935289216685842487411802192),(1373,544997683829112905),(1374,15680241428791619616816),(1375,5030552625516973389041000359534712),(1376,1589839396126556220),(1377,37783433305410893599178784),(1378,210014908588079),(1379,75264635273029315959627924),(1380,2793801),(1381,8560081976655388745861),(1382,6494033123002691993736),(1383,9335151507164628623556),(1384,9335151503865355395219),(1385,549492487027671072),(1386,1932106369059225673),(1387,210562987032656),(1388,14094429491473576501310),(1389,140754200109209),(1390,9187469459386929922181),(1391,3514711),(1392,111225344864159682556985361),(1393,139100368904339),(1394,684628515542695960),(1395,104466222629033),(1396,1071984270166704297),(1397,1126034062429536437),(1398,12544222866021097578525),(1399,140754200363189),(1400,1121519462786007112),(1401,37782916796576829731733536),(1402,4501514517374382506016),(1403,3579082729299630407712),(1404,4501514517924541030473),(1405,7379409246058533036055),(1406,1157552658925691015),(1407,25636085819),(1408,37783433354950489835978772),(1409,12987016787981905764384),(1410,4612235510914415558688),(1411,188572754477088),(1412,990910679572709509),(1413,3514697),(1414,6936750483770103275675),(1415,1585329197751205905),(1416,810733705034899477),(1417,136905573990601),(1418,16711950537),(1419,114860497212360430753120276),(1420,9002984002601855197205),(1421,414379000178720788),(1422,1071983720075411625),(1423,520014597520597047658109285994239885746207),(1424,5030592243528567645566645780398200),(1425,227056735289447),(1426,14020088513049064480837),(1427,12987016787981436035104),(1428,563009333559468064),(1429,134153036538020),(1430,1711436585126035539),(1431,134153036538029),(1432,837764099362398351),(1433,99136086609449551411879944),(1434,99136086609449551411879961),(1435,8117414171977157157004),(1436,12544222866021097381908),(1437,1040441476293132328),(1438,14610298737421724516418),(1439,10268770325),(1440,1711436584052219964),(1441,999917878961578119),(1442,34156213174255431157678112),(1443,1044931882184417416),(1444,139104933019880),(1445,16980582632),(1446,614065412020169060476674023455),(1447,7379346209959079190600),(1448,900799097895395409),(1449,9335178535359059820717),(1450,1121530463204745369),(1451,8560136023699543548040),(1452,1531332180906229780),(1453,25636094003),(1454,74960337553053037856301081),(1455,8153897776478224121876),(1456,841875394796636959252603879444),(1457,140750106263724),(1458,1482911),(1459,9187577547977010069705),(1460,1126034062429560979),(1461,117108659953811),(1462,4462669911486872341406305521672332),(1463,12987070831176964505632),(1464,1121530463204860057),(1465,8560194570494699405457),(1466,4169459613797343281200),(1467,208924121587772),(1468,14020088513048594579485),(1469,36876406926330941489274905),(1470,13208364209916567248966),(1471,14020088513050473570349),(1472,1482918),(1473,1099005315826131108),(1474,633901773896676369313228562610),(1475,140754200232117),(1476,77380587606836832391102641),(1477,9335043411426850447508),(1478,127558852092039),(1479,9445854496201957490784),(1480,9445854496197394087964),(1481,11946737823),(1482,210014909112423),(1483,12752167078),(1484,83569326497816),(1485,8523409192380991725769),(1486,15827774833589406449672),(1487,25636487259),(1488,4612068869479717904409),(1489,4612194985665400274992),(1490,4058752127208773894182),(1491,140754200305877),(1492,16711950549),(1493,127558852591782),(1494,136904701427878),(1495,8117414164280441471121),(1496,16443228326),(1497,14094852763865636397081),(1498,136905574064343),(1499,8117414164280978415764),(1501,1035941177416278159),(1502,9445872500154570481865),(1503,1843368),(1504,118761685827731),(1505,1482927),(1507,1711436584052031547),(1508,9187550532977523703905),(1510,140754200461543),(1511,8264952076524132671509),(1512,17181909223),(1513,563016480854868028),(1514,1099008066618425413),(1515,8486475169637500076200),(1516,896311993962717318),(1517,12617949353),(1518,118760745934888),(1519,118758464233607),(1520,76473782561661418051346605),(1521,9445746396066469306525),(1522,127006747828393),(1525,3579082729299630096406),(1526,4612231011162609066013),(1528,136904700715105),(1529,563010433071153184),(1530,562996686826676253),(1531,1720511962356129854),(1532,1040453574143418569),(1533,14496768133),(1534,16711999704),(1535,136904701649049),(1536,8781442908838572581009),(1537,127006345150639),(1538,16980582616),(1541,25703686248),(1542,122060220833993),(1543,15101141145),(1544,68727597760574),(1545,123709958054101),(1546,105011749814332),(1547,126458065182804),(1548,1035945576267300947),(1549,963880278937100359),(1551,16980025508),(1552,9003056067339632058501),(1554,193520556679200),(1555,99136086640974748669059080),(1556,68623687457151986946961698742191243308),(1557,140753528930479),(1558,1067447680156934276),(1559,9003029029250066129060),(1560,15503605895),(1561,544992736026689568),(1562,6494042131301458346120),(1563,999903582626242705),(1564,103915996545052),(1566,1728702),(1567,70126220906302428157116551),(1568,516135),(1569,13577312604388730921008),(1570,11946737727),(1571,16980025492),(1572,8264848494286016135264),(1573,1134986279256465449),(1574,954842291477291049),(1575,12752224305),(1576,792725353370058887),(1577,4612077878328240087065),(1578,2097327),(1579,56826646978078644729682147108987281412),(1581,118761551241363),(1582,3129451),(1583,130857387614409),(1584,1556667),(1585,9003002018100078477460),(1586,14094897806459651350560),(1587,108312969494662),(1588,127008023158985),(1589,13909313446075121041416),(1591,210014103388219),(1592,977398225181523992),(1594,981902380337037398),(1595,31435650338658765123092488),(1596,972895731106521223),(1597,118761685950662),(1598,23690330174),(1600,14295670941),(1602,122060220711059),(1603,563003285909766176),(1604,1044931881915711623),(1606,990909030104375444),(1607,1585335794821406752),(1608,1040450275608510599),(1609,1589821251701473300),(1610,8560262142083443769477),(1611,73752444949314404689027219),(1612,3579082728200118468628),(1613,76473782561661418051313829),(1614,136905171460193),(1615,563010433071095840),(1616,117110136447129),(1617,549499634189041696),(1618,25636610158),(1619,16040730798),(1620,13208377720165357969481),(1621,886471457437845056170932953120),(1622,1121515609998917656),(1623,936845489248256133),(1624,11946811561),(1626,4464580493530976485405),(1627,25691629156803867679301638),(1628,1153058410180829337),(1629,1585329197751697481),(1630,139100368904345),(1631,1585320400047513617),(1632,62871669684270893469147278),(1633,8154397711225463095432),(1634,9187451443338951557268),(1636,16712015912),(1637,1585329197751197713),(1638,981897982155882520),(1639,972888032578576517),(1640,563003283896442909),(1642,139104932864153),(1643,9335065929974743072916),(1645,4612122914324044054557),(1646,121504423985212),(1647,206716307120201),(1648,92919269892229),(1649,544997683828957216),(1650,945894393487081021700865450057),(1651,13208337187768711503919),(1652,9150292209824074612856),(1653,17181409439),(1655,7785431306752970793092),(1656,118759403790489),(1657,8560194582591139020881),(1658,1035950523265114246),(1659,69521204589670402100879494),(1660,8486475169637500256390),(1661,262463237744553761983627837444),(1662,118757524643975),(1664,210014305050686),(1665,15503605929),(1666,15973802153),(1667,279807698175895011507852148768),(1668,118759403757715),(1669,86321931624581),(1670,228704928890960),(1671,7674638263315883761800),(1673,136905037242564),(1674,117110136520837),(1675,990909029500231833),(1676,136904701427847),(1677,8117540287063193264261),(1678,139102516584601),(1679,139104932782293),(1680,103366241099924),(1681,9298059812248247607377),(1682,7969898772232433639560),(1683,16711852233),(1686,1787954343518199814),(1687,8560239617486827618436),(1688,1153060608667254941),(1689,9445872513900345000093),(1690,7564011843719496237213),(1691,9335178530960543547549),(1693,515044717905901143068024832132),(1694,118761685926095),(1696,136904097587413),(1697,139104932765849),(1698,92919001415825),(1699,32038674249289998237229062),(1700,1585320401322631193),(1701,34156213156237182746738736),(1702,1008928925903593630),(1703,111225344864159682557190192),(1704,136903493230745),(1705,136903493492905),(1707,9335025395928628043977),(1708,1139528917520589001),(1709,1585329197751148561),(1711,981897982155915292),(1712,8302034753247350726857),(1713,118760745934983),(1714,9003002018649833898131),(1715,71637415024765417651994760),(1716,972894630990479507),(1717,15385147558010829815834),(1718,126451958227017),(1719,8560262144832692625606),(1720,138554371571901),(1721,122060489294039),(1722,1139538264241610925),(1723,7379206592873072615491),(1724,900782054793936963),(1725,495449290693918752),(1726,136905573990569),(1727,9187469458837173674137),(1728,67405584369311056089612424),(1729,122060220833945),(1730,139104932503700),(1731,1008926177124515936),(1732,118761685459079),(1733,990910679573217476),(1735,14020088513049064284205),(1736,959377232891158676),(1737,1360019),(1738,1585320400047562769),(1739,69823399128548118870745222),(1740,74961665921338909469606033),(1741,9003029034199143522468),(1742,15503769769),(1743,1153060608667312285),(1744,12027736547755672788998),(1745,9335047910074916995096),(1746,122060287959187),(1748,12752216230),(1749,5192923329947888899567644306800796),(1750,136351522816152),(1751,954848886466486293),(1753,16980025513),(1754,1433769),(1755,8560149533948669903012),(1756,130857454854319),(1757,3579051190354920579092),(1758,1067474069576982676),(1759,1098994319703179412),(1761,1139538264241643693),(1762,118211795820692),(1763,136904701567129),(1765,138003609215174),(1767,163423802254450953630540414980),(1768,12544348973408069525524),(1770,8117526769666905809044),(1771,990909029500002437),(1772,66498890031625530464845957),(1773,1022421581635739802),(1775,92919001415815),(1776,74961665921338910543388820),(1777,1540278906819698713),(1778,15503532179),(1779,810742502202318997),(1780,136903493099668),(1781,574474002033391393987513073798),(1782,963883583378350217),(1783,70125630574459423940616337),(1784,1711436585126027349),(1786,2150187984958800258232302042628102),(1788,117108525703304),(1789,8117540287059636330629),(1790,15235268774),(1791,122060220711078),(1792,1035925232752582793),(1793,972895731106242695),(1794,1035941177416278183),(1795,1482924),(1796,208915598770236),(1797,210014909030479),(1798,14094852765514904248399),(1800,75564800503421341225181338),(1802,15089828501747556081668),(1803,1711436585125765173),(1804,170159960956085300133604519592278347857964),(1808,14610330274165867102252),(1809,210015110439015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fac5ba804b05bd 0x258449781e915ee 0x1d7c3a2853310e2 0xd8c6028513119a) (w 0xa9c1ba8355052e 0x1a7c436834b14f2 0x176c1c788ea85bf 0x192c299806d1b3e)) (q (w 0x81c3af848110f2 0x135430b89950e8a 0x29e41ba829706ba 0x1a7c35d8b910696) (w 0x47408f810d05be 0x128400381f91412 0x1a7c0fc86bb145a 0x7e45048cd5171e))) (q (q (w 0x7a45af42df8d3e 0xd8c438875f119a 0x29e41ba8745052e 0x31542ee486d8696) (w 0x289446683630bbb 0x3014289886d1166 0x309a436c69f0942 0x185c4ca48eb80da)) (q (w 0x12843e584be945b 0x217431e8abc8f97 0x1f2c29985c50de2 0x29e41538a2d0902) (w 0x1a7c35d8b910696 0x15143e58a2c8b8b 0x1a7c35d886d0b8a 0x171430b85be8b8b)))) (q (q (q (w 0x282434f86bb05be 0x2d3c33b42df83f2 0x2c8c15387451042 0x22cc329834b14f2) (w 0x1a7c35d862312c2 0x192c6cf85da8b7f 0xdd41ae820709aa 0xe3c460834b14f2)) (q (w 0x1f7450287b511ca 0x13344d689110fb2 0x1a7c25085bf075e 0x47416f81f9000e) (w 0x367c5ea80f48b8b 0x21dc26a864b00da 0xdd43a2835d040e 0x242445c834b14f2))) (q (q (w 0x17146028cd513ce 0x1a7c35984a1023a 0x3d616f81f91412 0x30142898b2312c1) (w 0x12842df8aed0f9a 0x1d7c1b083748b7f 0x23041a585c594f2 0x133418d8b1b0a66)) (q (w 0x1a7c25085bf075e 0x3d416f81f91412 0x1acc4f48c0481eb 0x17b462086fe8b7f) (w 0x1f7456f880b10be 0x262c32984a109b2 0x3d42df83af19aa 0x3d60fc8a0905be))))) (q (q (q (q (w 0x1aea16fcc550e81 0x16fe34f86b31416 0xd141ba879f06f5 0x1a7c3598c05144e) (w 0x24a22dfc0f50b7e 0x185c37fc923099a 0xb445c2479f868a 0x1bfc3e182630da2)) (q (w 0xdd41bd82970c2e 0x1e7c34f86bb0942 0x16fc34f84a10d76 0x15143e540f581ea) (w 0x1c0c07a45bf823a 0x1bfe17e802c81eb 0x1aec3cfc6230a2d 0xce43b647b58d7a))) (q (q (w 0x1f761b1874506f2 0x1ed20fac37f03e9 0x12dc5df87030d3e 0x3d40ae81f909ae) (w 0x2bbc3cf8b8681eb 0x19445e4479f8e06 0x202e34a887c8f6b 0x185c4c884cd1335)) (q (w 0x1bfa43ec4a110db 0x2572472c7031326 0x239444e851310da 0x1a7c35d8c050942) (w 0x2572436c0f50e06 0x1aec602851310fa 0x1e7c07a87030d3e 0x12dc2cc886d124a)))) (q (q (q (w 0x2efa3cfc0f509ae 0x1c0c3cf89870d0e 0x18045a540f581ea 0x31145ad40f581ea) (w 0x9d4109479f858e 0xe437281bc90db 0x104243ec5d90ba6 0x264e1a488e5840e)) (q (w 0xdd44f3cd75040d 0x237451288c314f2 0x1704250899319d6 0x7c4cb89630c32) (w 0x4c41774a0981ea 0x174c1cd8daa85df 0x192c7034a278d4e 0x24ac1a282ef144e))) (q (q (w 0x12dc4b186191412 0x3d44cb85c11146 0x1f2a177c599003e 0x1d7c29981e183c2) (w 0xd2c53c8375052e 0x1a9c4d385bf1186 0x166425b83d70a2a 0x834480475f89ae)) (q (w 0x24ac3e5c2cf183e 0x228c177875f1413 0xdea177c0f5003e 0x36e23afc37513ce) (w 0xd243a082071856 0x26323afc5c10ebe 0x34c48982ef0136 0x253a177c0f5003e)))))) (q (q (q (q (q (w 0x8ac16b8a530112 0x32624f3c2f905ea 0x4742a28a2783de 0x279c12d88c312a6) (w 0x28b61b183710822 0x2af61b583490821 0x1a9c1d0812f10f9 0x27443f98a6890fb)) (q (w 0x128425d87cd140a 0x1b3c091819c94d3 0x14cc37981bd0376 0x174c13b838f14d2) (w 0xd74132864b0eee 0x230c4f38355040e 0x1a9c2e08619144a 0x128455e8a2d11ba))) (q (q (w 0x269c4cb88a3000e 0x258c1778705131a 0x381a516c01f01ea 0x170430c8abd9b86) (w 0xf1c11485fa95df 0x2bbc495422984c6 0x3d44cb8963145a 0x10444cb4a2d803e)) (q (w 0x295a577c0f5003e 0x176c0de806d071e 0x192c136827112a6 0x2bbc353834b04b6) (w 0x230c069891306da 0x14cc4cb85c10b7e 0xf5c28a84a103c2 0x263451684d7096e)))) (q (q (q (w 0x228c17789a70e0a 0x6f252bc0f5003e 0x365444080a716da 0x30a437987f10d9e) (w 0xd74132864b11ba 0xdc41aa820706c6 0x14cc2a0853514ae 0x230c1a586a703c2)) (q (w 0x228c00384a10b7e 0x145400f898d134e 0x1c1425b8a2d07ae 0x295e07a84d705de) (w 0x7842a28cf11185 0x145452b892b003e 0x269c4c68a2d07ae 0x7c45182ef0e0a))) (q (q (w 0x78607a84d7096e 0x38343368b9f1be9 0x1762177c59b08fa 0x1d7a157c5d3055e) (w 0x265c3afc1e10c02 0x1fcc1774a2d81ea 0x281402589bf13a2 0x2bb418d89ef0f9a)) (q (w 0xaba177c4a1023a 0xfdc0b942af8d4e 0x1514177431b82ee 0x14d461487cc85df) (w 0x41453484c10a82 0x81c1c7831b04ca 0xeec4f382af06aa 0xbbc461834b10fa))))) (q (q (q (q (w 0x128451689a70b82 0x228c0f08601000e 0x3d44b182db132e 0x21bc5df898c8637) (w 0x3d418d898d0e0a 0x21f643789128637 0x279e07a89a70c26 0x230c0bd807b1641)) (q (w 0x145430985bf1226 0x279c38289a7131a 0x3d445184d7096e 0xc6e0f0831b07ae) (w 0x17624f3c5c11579 0x265a516c3a10422 0x24ac0f0860113ce 0xdca18dc0f50636))) (q (q (w 0x295e1668207056e 0x240a534c2ff0059 0x1efc1264903828e 0xc6c4378a68957b) (w 0x222c30888a095df 0x24a430888fc9117 0x2d6e0828c46969f 0x114c52b4b5f9932)) (q (w 0x78c5af4a578b82 0x128446d88c10a8a 0x2db6308899496bf 0x248c5b682951215) (w 0x7843af889b12b6 0x295a3afcaef0636 0x183c4888d6d0c02 0x264c6b64a578c2a)))) (q (q (q (w 0xc6c0f0875f14ae 0xb4411487e68ebf 0x26ca114c6f5147e 0x262c1148b5f06ca) (w 0x240c5168dc30e0a 0x184430086a70b82 0x8a65348b4f005a 0x1b02168cb6d1215)) (q (w 0x8a41a483450dce 0x222c35382d10b82 0x1d7c18d81e10c02 0xe841058b828453) (w 0x242e0918de09207 0x264e2e0845311c9 0x23a455e4a3f8c02 0x78451f822894af))) (q (q (w 0x242c67087fa947f 0x248c17788bb15fa 0x26544c2809302b6 0x135c25b889b12b6) (w 0x8a451f8601000e 0x1d7c38281e101ea 0x35b44c9891082b7 0xc6c0ad86150c1e)) (q (w 0x266a0adc1e10c02 0xeec48641e18c22 0x267c00f899103c2 0x8a60ad895d01ea) (w 0x266a0f0c1e11219 0x267c00f82290c1e 0x22020adc0f502b6 0x1d1441082a715c2))))))) (q (q (q (q (q (q (w 0x8a63298b2306f6 0x8b4376869505ed 0xdd410383610c96 0x1a9c114898d02c6) (w 0x267c06989630bbe 0xdd20b1c8a3134e 0x181c4d34229840e 0x3d40ad816310fa)) (q (w 0xea4679867682c7 0x2a4426c82a71c02 0xd8c17c87d306e2 0x2c8c41086530bbe) (w 0x12fc42a84c085df 0x136426d83b7196e 0x1f344cf87d31286 0x2d6218dc4a11646))) (q (q (w 0x11c40b98407020a 0xa9c54886771c02 0xaba3afc37105f2 0x14cc1c786f30d22) (w 0x41409784bf0982 0x3664103864b0d4e 0x1f4c26c83a90ebe 0x1c142ef84d7096e)) (q (w 0x1f344cf80d30ca6 0x12844d38b231042 0x21563e989b68ebf 0xbe41538215046d) (w 0x343c103423786e2 0x7fc11b894386da 0x1304090854107b6 0x136408283fb097e)))) (q (q (q (w 0x55c3e98d9902f6 0x23c3af885502b2 0x230c18d8ccb1102 0x1da43e687f115da) (w 0x135c25b82db1646 0x258c45180070942 0x34c4898705131a 0x2622090c9a7133e)) (q (w 0x1bca0ffca6713a2 0x30c48785cb1986 0x2374440820d05de 0xe3c0f181ef08e2) (w 0x12f42cf859b00fa 0x1f343f88a530a8a 0x41409a81251186 0x311c60f8cbd1646))) (q (q (w 0x12840908a3b1256 0x26344d389631146 0x1c3c5ab41218e0a 0x289464c88dd03de) (w 0x1e1459088c30a8a 0x24c14a892b15fa 0x48430086071226 0x58c38289a7131a)) (q (w 0x135c25b88a312c6 0x4860ad80f50942 0x1efa0b1c86f1221 0x24c1b18b5718c2) (w 0xc6e67087e685df 0x236c51288c11216 0xa544948afd05de 0x258448888a11316))))) (q (q (q (q (w 0x182c30181630e0a 0x12dc090801f0c02 0x56c07a84a109ae 0x2af20b1c2df0243) (w 0x23c4eb42958432 0x7bc3f988810b36 0x2bb446e8c99140a 0xdbc4c68a250a8a)) (q (w 0x1d0408e81630e0a 0x228c4b188c31256 0xd141a580f50942 0xa543a041638242) (w 0x24444508093052b 0x1804305860312c2 0x48419c8163003e 0x1814266412182b6))) (q (q (w 0x3d425089a702c7 0x7a16fc12102b6 0x56c09082df0c12 0x56e14c8db88243) (w 0xb72154c2a90bf5 0x21f407a812102ba 0xb7e07a8a0901ea 0x238c177c20705e5)) (q (w 0xa6a1b7c2cf0442 0xf6e090829b82ba 0x186420544bd81ea 0x294c02e8471078e) (w 0x1fc4571816f0b46 0x1f844df88c30e9e 0x20ec0f384db0a8a 0xf45b288dd02a6)))) (q (q (q (w 0x12f45ad8c47183e 0x26344cb89630942 0x57425b87050a32 0xb7c26b80f50242) (w 0x3d41dd89128817 0x3d44b189970816 0x133630388548817 0x54c46e8363046d)) (q (w 0x7f43b484cd02ce 0x181c25e8c1f1646 0x59e07a89a70242 0x2c3413182d51c21) (w 0xd8c370864b14b6 0x54c29988dd1122 0x2d740108c991186 0x86c495811710ae))) (q (q (w 0x244c06986010d4e 0xb7c382898d02ce 0x258c4cf81210942 0xf6a0b3c40b01ea) (w 0x86e07a8167068a 0xd2410d84291225 0x59e07a81670e82 0x1f2210dc3011251)) (q (w 0x8de00c8013002e 0xc0c10d8bdb1221 0x246c1dd892285bf 0x7c301802d0602) (w 0x18044f382d087b7 0x7c30183db17b6 0x4840b3830305be 0x1d04214802c85a3)))))) (q (q (q (q (q (w 0x59c16883030692 0x12f443e41678242 0x183c10d42d181ea 0x59c09082d1003e) (w 0x53c5ae815e8437 0xa6c489802102aa 0x45c2df88c30696 0x267c49589a7131a)) (q (w 0x1c140b3812101ea 0x198c29e40218436 0xb34682822102b6 0x244407ac5c11422) (w 0x18543078d6d0c02 0xf5c26b8021003e 0x2b3a010c7cb02ce 0x1e6c13141218736))) (q (q (w 0x1b0413685d482bf 0x1b3c2b086f282cf 0xa6e13f81b48437 0x1eb2168c3650821) (w 0xd940af42df8da2 0x19d20afc6f30c96 0xb7c37843db8c7a 0xf4216fc33f0dde)) (q (w 0x199c2fc85f70456 0x10a613a85da8817 0x17aa030c0611665 0x195432b44bd86ca) (w 0x1466296819c899b 0x406080852f0969 0x2e6a297c1330f71 0x1abc516453d89ea)))) (q (q (q (w 0xe0e1c189188b7f 0x1c2a2f5c6031885 0x1c39f437f86fe 0x195e0038dce8cab) (w 0x23aa370c117196d 0x1a9c16f46ef8c26 0x1c2e2c387ce85bf 0x22fa387c3811be9)) (q (w 0x18b444f473f8d5e 0xe061c08a008ebf 0x2be2266c62f0999 0x11d43ca47698c0a) (w 0x57e353815e8f0b 0x17423cac38311e9 0x4fc17386ab0ae6 0x1c045d342e786a2))) (q (q (w 0x174627c870a86a3 0x57a380c1531075 0x4c43e0415f867e 0x1e6e2508c988e17) (w 0x26523d6cbf11a95 0x98a3dcc6130c1a 0x160c3ab47c188a6 0xf441518a448b07)) (q (w 0x34146ce82cd0cc6 0x176c1fc817a8eaf 0x192c37686910eee 0xdd41ae820709aa) (w 0x23c21fcc6a706f6 0x47448d47778f3e 0x1a6417a479f9166 0x1f4e1e383888f9f))))) (q (q (q (q (w 0xbec41dc3550df9 0x17ec2fe86990ca2 0x26fc4e884d90752 0xcf454382628bfb) (w 0xa8c166433d8d56 0x24a4301892290ab 0x8646db82f290af 0x175c37386e9067a)) (q (w 0x2f6c1a782cf0412 0x2584301895a867b 0xabc01e8cd6869f 0x18641ce876b0a02) (w 0x123c2da46e78b82 0xc5e18b85a290fb 0x1d0c448c6171691 0x7bc442489f8042))) (q (q (w 0x1f741ba88630696 0xd2c3a247dd86c6 0x78c0f4888510c6 0x34c23eec7dd110e) (w 0xf418c48bf8ae6 0x23ae1d2877b11c7 0x23745de85830b6d 0x2202478c98d0e0a)) (q (w 0x23c42dd81e5092e 0x263438285650a02 0x227e44f8dac892f 0x6f2478c76d01d9) (w 0x1daa47ac0a3027a 0x3ba485c5c10c32 0x246606581db08ba 0x26261ba8b8906f5)))) (q (q (q (w 0x227e44f86b31b59 0x275e2ae856f1051 0x37aa4f3c29704c5 0x82c3bd4a018442) (w 0x19441824a098b82 0x19f44dd86f706aa 0x2842182c9d10bfa 0x34122fec38d0712)) (q (w 0x1b2c291485590aa 0xca45374523894e 0x186c4c943298646 0x37f42ff489f913e) (w 0x26ec1d4865106aa 0x274426d84df1436 0x34cc0a14993937e 0x1dbc18c8693095e))) (q (q (w 0xe7438285010aca 0x138609584e09423 0x302516c12b14a5 0x187455140c18e66) (w 0xea43288a1c8e67 0xe1a50ecd9d1a0a 0xe941d180170032 0xc1611083049477)) (q (w 0x14c22b6c7f10ad9 0x14c62b986cf095a 0x48251fc56f1381 0x157451f4a878d2e) (w 0x2b3e25384da947f 0x19e433b86431c41 0x190e59e802908f6 0x2b8638981591085)))))))) (q (q (q (q (q (q (q (w 0x16a55bcab709b1 0x16e1e685ff08da 0xd544dd8ab70df9 0xf3617b82f90d32) (w 0x200609381371001 0xf3255bc255177d 0x1ad441a89bf13a2 0x262c1dd89590c1e)) (q (w 0x2adc4c68a690442 0x2b8c55b892095c7 0x2b8e06180e8956f 0x26223c0c0870f01) (w 0x1de440f4aef8e0a 0x1bbe1c786ee903f 0x2ade44f8d43156d 0x1aa42ae84ad0995))) (q (q (w 0x2bf609387e695f3 0x76a590c2db1b59 0x32448c81d31536 0x220403589629233) (w 0x176c6f384d29537 0x2d2668e88989667 0x355a5acc3031131 0x14141294b5b8a12)) (q (w 0xd3e6b6834e84a7 0x290c104869505d1 0x122c2d94a43868a 0x2584303895a8b67) (w 0x15c0ed47b98f72 0x22ec0f6889a96bb 0x5d42578cee96bf 0x5d62848dd7099e)))) (q (q (q (w 0x2db6076827b1981 0x2e0e3b680cd1981 0x1d0232ac1c30ca9 0x2e0e1a483391706) (w 0x2e1644281ef10c5 0x232a47cc34511f1 0x14243c38dd71ac6 0xd6a5c4c8cd110e)) (q (w 0x2e3e6808b95061e 0xbe25c8c2bb06f1 0xacc18b8845044e 0x1d045c8886b090e) (w 0x29a44948b4f040e 0x2e6e1a28349005a 0x7bc3a08b9110d5 0x2e6c53488f9040e))) (q (q (w 0x58a5c8c349068a 0x22820b1c7690cfa 0xfe23b4c9291a3a 0x84671891b13d6) (w 0xfe668e83030ed2 0x36b25cdc22b05e5 0x29a401683f90f96 0x20ba1fccb910d66)) (q (w 0x26243a28ceb0ae6 0xfe65c883f90d52 0x29a41818b491241 0x2b821fcc3f91212) (w 0xaba3e5c84302ae 0x2b861ce8d171bae 0x198637b82910cc1 0xd8c52cca590821))))) (q (q (q (q (w 0x5d609981749693 0x137a5c8c6970bb5 0x26b41d786810092 0x2ee64dd89ac974f) (w 0x248a5dec39d1ba9 0x338c4944bc59a3a 0xd245a44bcb94d2 0x78c43588c905a2)) (q (w 0x1a546184bd583de 0x192c0538d37012e 0x6f40b9802f11ca 0x23e44568a230ae6) (w 0x58c5e28bcb17aa 0x84534892907ae 0x5f6044817c978b 0x27ac3c38d631006))) (q (q (w 0x29a40108bc51236 0x15b420349eb9a3a 0x85402c805103fe 0x1fc22b6c5cb05f2) (w 0x1bcc299859f1646 0x123469d456d8ada 0xc7c296858f082a 0x221c3b680c303b6)) (q (w 0x2e140f1837100f2 0x224c1ce890f0ada 0x81c5cd889b02c6 0x307c44287ff041a) (w 0xd140a0812d059e 0x36b457288a105ce 0x1aa426b86d513d6 0x29a401683030d66)))) (q (q (q (w 0x18443b442e78b32 0x29a4016830305ce 0x167c29c894685cf 0x1d041b8431f8b46) (w 0x14e61ac86fc8a5b 0x14b22b6c13715f9 0x14b6161808d1232 0x236c43f85cb86c6)) (q (w 0x166446081e303de 0x1d8c7058b3c8ed3 0x26b45d3867d094e 0x274462e8a67137e) (w 0x23340ba88a68ec7 0x1cb6284872c82eb 0x3644487cd4510e1 0x93410e874093d7))) (q (q (w 0x138418d421d96ae 0x15cc099834b1bbe 0x11e4458431b91b6 0x265441a83af0ec6) (w 0x2b962b98133143a 0x2bf60b18a1d1175 0xb0c053820706e1 0x2d5e0f48d9d10f2)) (q (w 0x46e6ce811b11a9 0x142404986270819 0x1cb44594b85873a 0x2c3405687c88e5b) (w 0x377c0de81b909c2 0x1cb4099834b177a 0x2e120bac6a902ea 0x15cc2cd88b308e2)))))) (q (q (q (q (q (w 0x12346af472d8a66 0x14245c2849315f2 0x2c364598865073a 0x29141228205040d) (w 0x4dc09387c9043e 0x21c404682c302e6 0x2e9e2388b85125e 0x4dc093852d1035)) (q (w 0x2e244f58363148e 0x21c240dc15d09ae 0x11c45c288cd0b96 0x7bc40d85330b36) (w 0x172e2cc84d703c6 0x2c340998bbd121d 0x172c396817503d2 0xbb6176892882eb))) (q (q (w 0x235411087770489 0x219c04682c302c6 0x14b42f088788b97 0xd8c17c82150442) (w 0x2652296c59909ae 0x28546128a1d0ec6 0x20d441f89bf13a2 0x574003822f0d6a)) (q (w 0x2ee2396c2e719c6 0x178462089bf13a2 0x34846a2886a8bc3 0x78c0f48a2311f2) (w 0x234161821c8ec7 0x1114456421d8c36 0x21ac0f78a2311f2 0x186c5048453043a)))) (q (q (q (w 0x23240b189230b82 0x1664010876305da 0x135c5728768843b 0x574003822f0d52) (w 0x1ad441a89d1137e 0x6f2176c2e70e5a 0xea41d7834b16ae 0x2bf42b981331162)) (q (w 0x26fc4e882ed0902 0x1aa40f186b5106a 0x1da2176c72d05ce 0x14b42e5431b8636) (w 0x27440f781a7034a 0x46a0d2c4810b36 0xd2c45883a9075e 0x14cc0d28afd0266))) (q (q (w 0x285418d84810b36 0x20fc39389bf13a2 0x135c35a8841106a 0xbb439682e70d52) (w 0x46c650821c8237 0x168a08dc72d05ce 0x1ad441f8a15174e 0x5d20d2c11b05ce)) (q (w 0x69435a883f142a 0x18d208dc2e70236 0x1c6a0bac62d0c5e 0x22820d2c113020e) (w 0x36cc44641a79646 0x226a10ec11b05ce 0x1ad444f8835034e 0x69e08d821d05b6))))) (q (q (q (q (w 0x876313839d080d 0x1d92176c301034d 0xbb4494831b9646 0x1116180892285db) (w 0x46c44f81a705da 0x46c6d982e68237 0x69e313876a8237 0x1022176cb231069)) (q (w 0x24c3c3839d0fa6 0x215a296ca090a12 0x180c45045cb8602 0x2a1c5ad46359136) (w 0x102422d83d5002e 0x14240498b8515f2 0x18d438dc39d0d52 0xe2a396c601069e))) (q (q (w 0x182448d47638026 0xcf42e547659246 0x135c1a7872d073a 0xcf608d860105ce) (w 0x2af42e5c35d1b51 0x14b4104889e8e5b 0x2154522452d9216 0x3674232852d07a2)) (q (w 0x46c300833d1a0a 0x2cca08dc4d705ce 0x28d448442e78852 0xcbc5ac433d8236) (w 0x46c484833d068a 0x10d43ba849a865f 0x159412985050b76 0x10a65df832e867b)))) (q (q (q (w 0x100a3b4c67b1729 0x137a3bac40d00a6 0x23ba3bbc155076e 0x189c38d47d38952) (w 0x25640b1898a8e37 0x135c44c871b0236 0x10a240dc4290236 0x290a25cc81b0972)) (q (w 0x1a5c0d3481b8e0a 0x8240fb48678ede 0x46c36a83011242 0x2844105886683ef) (w 0x206c0b1892890cf 0xc040fb85650d52 0x206c433891a9163 0x57435483011162))) (q (q (w 0x10a425c81f70aca 0x1c1438d833c83ef 0x46c4c2842909ae 0x111219ec1f71136) (w 0xcf42b286a91036 0x10a408d81f7130a 0xcf61ae872083ef 0x2e5a222c2c306e1)) (q (w 0xdbc55b44b98442 0x46e197811b03ee 0x126c19c808d14ad 0x94c2dd8aef086a) (w 0x14142b286a90e0a 0x186c229811b113e 0x94e21481f70b82 0x94c35485651035))))))) (q (q (q (q (q (q (w 0xfe2129c11b0852 0x227c3738ae10dca 0x1704354839d0ba6 0x94c0fb86190a5a) (w 0x1f441e38402865f 0x1dbc57c812d0716 0x46c2b285010f1a 0xe7430c832f0422)) (q (w 0x46e0fb82531216 0x5da0fbc7150ef9 0xcbe67e82538ada 0x78430781fb12b9) (w 0x18842fd41e19336 0x12040ba436f8786 0xc0449241759336 0x25b46bf88bc87f3))) (q (q (w 0x10a629985430a96 0x10d642389d118b9 0x25b445e84f30835 0x10d44be85430a96) (w 0x20cc3e2449b9346 0x5dc5fd817b0246 0x14b627c832d117a 0x24942b6cbdb177d)) (q (w 0x268c5bb83210a5a 0x139224dc49b130e 0x10d424d46e7987a 0x180452d87c0886b) (w 0x216c53186b514d2 0x1f3c49282d518ba 0x126e21a89b305ea 0x24c425803f0811)))) (q (q (q (w 0x24344ae84fd04be 0xea4300860b0c12 0x18c431785ef0bd2 0x1804229820684bf) (w 0xb3c49286b514d2 0x97c10a82f70d32 0x26440f086b484bf 0x216c531880904be)) (q (w 0x18cc24d83550df2 0xbe20f0c4350c5e 0x13fc602425f9076 0x17c445783d2886b) (w 0x13942738e0308c6 0xbd4347869b0d7e 0x2ff44c8449b89fe 0x18bc3188601174a))) (q (q (w 0xd5410a84ff151e 0x10a44c3449b8936 0x270c5bb86d90a5a 0xb3c492825f10b2) (w 0x10d44d1849b05ee 0x97e31786330c5a 0x267a214c4b30539 0xdca0f0c25f03c2)) (q (w 0x1fac49242398472 0x2efc50b899f0602 0x126e51d84ca84bf 0x14b65df87070d0d) (w 0x1b6c190856d07f1 0x267c65288591386 0x18b412f89a30a5a 0x78444e862f0c66))))) (q (q (q (q (w 0x804486425f92f6 0x215425c43f98606 0x18143098991121a 0x1afc27d895d1336) (w 0x25b225cc6a50c02 0x5d44ae456d8a8a 0x12e42f489910a3e 0x216c42e8809104e)) (q (w 0xbdc1aa82150df2 0x18c431786331366 0xfe44cf86a5059e 0x5d644e898712f6) (w 0x97c0ba80231249 0x2492011c97b03c2 0x15b465143f98dfe 0x1a6c0f684e709e2))) (q (q (w 0x18cc07289bd117a 0x120457a44b98c5e 0x18cc30f899b1322 0x2ca45a589a28a3f) (w 0x79c28f8a7b12da 0x18b41fc84b911ae 0x9544c843f9933e 0x18cc4cd848115ea)) (q (w 0x12e64ae89250dfe 0x1db4233845b195d 0x3e402c8e050f8a 0x26f417c82d705aa) (w 0x7c446b887b06c6 0x25741fc84b903ce 0x8c4cf816d133e 0x227412f898702ea)))) (q (q (q (w 0x2c12011c97b03c2 0x162443e40f9865a 0x7863098d4e82eb 0x1394273858d07a5) (w 0xfe62ac85b684bf 0x247a25cc3011129 0x260228fc91d0042 0x147a2acc8970602)) (q (w 0x12e6010811b0972 0x15b608d80210fc5 0x16de382886f177d 0x16ca2f7c3bd09c5) (w 0x192c14045b38b0a 0x182e1a58b828be3 0x17be2c284f50bdd 0x287c6d28c950715))) (q (q (w 0x13d424583bd0bde 0x16142dc45ef8b0a 0x842e645b989ea 0x16041fc45cd98ea) (w 0x187e3138bbe87f3 0x1efa318c6590df9 0x922319c2f705aa 0x1be610585d9006a)) (q (w 0xc6426885270af9 0x23c48d471b8d62 0xce4071408f90d6 0x97416240e38da2) (w 0x158c26542c584b6 0xb5c08147219476 0xe2c27147c18966 0x205432347eb8712)))))) (q (q (q (q (q (w 0x2f7c2e746478ef2 0xf84167881b85ee 0x20ee352815d195a 0x206c425c6a507c1) (w 0x58c4b8481b859e 0x57435989e512d6 0x173a40dc81b1076 0xb3c40d884b1862)) (q (w 0x1fc44e88bf68b9f 0x78c4b884810b46 0x1acc4f282f506aa 0x1446288896902ba) (w 0x2ff428889bd119d 0xbdc115852f116a 0x206e30b85d88a23 0xfc01e86990d1e))) (q (q (w 0xb5c2e7819f0292 0xa8c205403d8a22 0x34642e184ff08ca 0xbe430b88af17fa) (w 0xf445a852f0456 0x6f201ec5110d32 0x2e3404b440b8be6 0x5cc0de80ad014e)) (q (w 0x1afc28988e50be6 0x165c30b803d0d42 0x104415185c2807b 0x23ca288c259044e) (w 0x279465d87f113a2 0xf435085330d7e 0x185c288815d0d66 0x1f3c3da8ca4807b)))) (q (q (q (w 0x3344423835513a2 0x247401e88b514fe 0x25d201ec6170b9e 0x185c01e87b59696) (w 0xf45ff8968807b 0x2efc4b4403d92e2 0x14bc45a483b9a9e 0x5ec0bb8a7f00ea)) (q (w 0x20ec626870712d2 0x1a8445786bd12aa 0x216442e89c3104e 0x181c2e7891d1c46) (w 0x305c4b58971120a 0x25d22e7c03d1442 0x32b22e7c5cf180a 0x173c35ec9e502c6))) (q (q (w 0xf44b5815d0d66 0x17cc1ba403d92e2 0x20ee25389ac8b9f 0xb32425c0350fad) (w 0x46c4b448678a22 0x46c28f486f8042 0x120454e487b923e 0x10bc06e487d875e)) (q (w 0x360c67a84e681bb 0x3582458c4f30956 0x434128456b8ad6 0x22f625284be84a3) (w 0x13aa00dc32d0035 0x116c1e948d787a6 0x23ce53e84be91df 0xad2482cc0b1949))))) (q (q (q (q (w 0x324c2cd41f783ee 0x17a41dc85e69213 0x243618187c68773 0x1ffa487c5670631) (w 0x18042a7496d8606 0x1fec3288b1c92fb 0xe241c68d010dfa 0xe2c1c484e6935b)) (q (w 0x9a46548a3893d7 0x19c4145867b061e 0x194c0ff89ff172a 0xc3e4e88a670c1e) (w 0x1f1c38582ff1005 0x108c20b8d5f14a6 0x74c0c78ae7083a 0x1d840f980d70e6a))) (q (q (w 0x194432c85ff0826 0xc3c3fd8c4f0cee 0x15143f28d5f0696 0x14cc2a185410a6a) (w 0x20f450a88270b36 0x1ad46718835107e 0x1f240df860f0902 0x361c2c98a530fc6)) (q (w 0x13e427f84f309fa 0xe241be87c5071a 0xd5420b8423083a 0xe2427589eb02ba) (w 0x243452940d78716 0x35c3ff86170c36 0x17dc14f866683e7 0x13c4662430f8bf6)))) (q (q (q (w 0xe340f9830e86fb 0xdc20f9c41d0712 0x8243df85db1ae2 0xd541c3838d066a) (w 0x1abc20b8bbf0e0a 0xbcc11c8b2a8e17 0x1c2c35782cf0912 0x1ad211cc355177e)) (q (w 0x8dc27d8a530c06 0x2dec42d848114c6 0x1a743f586c3172a 0x2d9416788cb0b26) (w 0x35c3ff838b071a 0x8e46c381f30ff6 0x1abc2118417083a 0x2cf43d083b883e7))) (q (q (w 0x12261808a528473 0x200c06b87ff0d42 0x35c165470b83e6 0x153a165c1f31006) (w 0x1f1c34386250e06 0x35c17e87fe8e6b 0xe3439a81f31006 0x1c2c1658829070e)) (q (w 0x35e2118417083a 0x1bfa0f9c0c90be5 0x200c4708d5f01ca 0x164c3ff87e316ca) (w 0x139c27584ff09e2 0x35c1c583890b32 0xb2e20b8423083a 0x107416582931b0d))))))))) (q (q (q (q (q (q (q (q (w 0xc3a149c4170846 0x1abc4be42cb8c2e 0xe1c20b8c110e17 0x1f941498a53071a) (w 0x1b0c575473581ae 0x1aac1c5838d0df6 0x1fea355c0d70e6a 0x18043018735861e)) (q (w 0x1d8620e8389071a 0x298c1498a530d6a 0x294a355c6ab10b6 0x338a3b0c2930ec2) (w 0x27b44d647a183ce 0x1aac4018a690d6a 0x35c1498a530ec2 0xa4e2a1859a81af))) (q (q (w 0x1aae31186a10a9d 0x173435547619052 0x1b5435547c98a0e 0x1fae1c38417071a) (w 0x1fac3f28623055d 0x8bc16d8387071a 0xabc17f8a52855f 0x105c20e8423046e)) (q (w 0x141c2b68a52855f 0x1ab431384cb0a9e 0x31d41c58387071a 0x1074211823701ae) (w 0x1fae15787c7082e 0x100c20480910939 0xe241c386271197 0x105c20e8423046e)))) (q (q (q (w 0x3492470c2af0f8e 0x23842b381430126 0xe2c1c4838709a2 0xabc3e382db046e) (w 0x105c20e86ad0fd6 0x189c2a747eb8846 0x1fac2838a530ada 0x31d41c3838d0d5a)) (q (w 0x1074211823701ae 0x1fae15787c7082e 0x294c0698603047d 0xe1c3e2838d0d56) (w 0xabc3e382370712 0x1fac2e68c750fc6 0x107420b842301ae 0xe1c44488ca81a7))) (q (q (w 0x108c11b86290712 0x34c4018417083a 0x35c1c3838d0f92 0x105c20e8423046e) (w 0x1f8c358854e847f 0x200c38587c50216 0x15b41c6838701a6 0x8fc52980d718ea)) (q (w 0x189c20b841d0846 0x108c20b841d046e 0xe1c3db896c8217 0x7c3f187c70716) (w 0x8dc284896c847f 0x1f1c20b841d0846 0x34c401823f0216 0x31d400f87e30216))))) (q (q (q (q (w 0x108c20b841d01ae 0x8dc1c3838d0ec2 0x1b5420b841d0846 0xabe28384ca847f) (w 0xabc1678a8d170d 0x15b42e688290a0e 0xe1c1c6823f0fca 0x8dc06b8c750716)) (q (w 0x200c20b841d0846 0x7c3f1423781a6 0x8dc35286b114a6 0x105c20e80d718ea) (w 0x34e06988030846 0x34c30086070e69 0xe241c6810b0f8e 0x9d45db40d3883a))) (q (q (w 0x30ba085cdbd0bb6 0xb2c3fd423784da 0x31d41c4838d02c6 0x108c20b841d01ae) (w 0x1ffc244823f81a6 0x299c3078ce484db 0x34c66f883513a2 0x8fc529856d0fca)) (q (w 0x105c20e80d718ea 0x2f943fd42758846 0x9b4401838704ea 0x8fc52983030f8e) (w 0x2aec529426d8ffe 0x1e0a13ac0d3047e 0x14cc2a58d5f0a5e 0x1f8c1c5838704ea)))) (q (q (q (w 0x15b43f2860f003e 0x105c20e80d718ea 0x34c11f8a530846 0x14146c5427584da) (w 0x9b41c582751b0e 0x34c307801f0fc6 0x35c63a823f14a6 0xe1c2118417083a)) (q (w 0x159c00d86dc8597 0x1edc40182cb0a66 0xe1c13a8d870a0a 0x183c00f87e30716) (w 0x1f9466f88371386 0x107406b8c750ada 0x8fc5298423082e 0x243a00dc26d01a6))) (q (q (w 0x1b1400d426d8a0a 0x8fc529856d0fca 0x107420b80d718ea 0x2a2c2a7401b8846) (w 0x84c019840681af 0x153c2e982790872 0xb2e09b84d084eb 0xe2e04080750fdd)) (q (w 0xe3603d80870fdd 0x205a20bc07915c5 0x1c94172867f0d0a 0x122603b8a708847) (w 0x14be23c85470b49 0x39a020c04111c5 0x17ca230c0f108c2 0x1c1c1f2456d8576)))))) (q (q (q (q (q (w 0x17362c58d7287cb 0xdf2355c4731539 0xb54131437d8956 0x3604274470b9202) (w 0x14942318a3a8e4b 0x1cd625587b109ce 0x15c42af84610025 0x158c2ab80128ec3)) (q (w 0x1ac464b40418082 0x1e0e294819c8d63 0x16d2358c4af0d61 0x16046b947b18a02) (w 0x1a842e0881a8f6f 0xb2e1cf82ca8f8b 0x1ec2136c13304d9 0x26e4109439f8ace))) (q (q (w 0x105420f857c8f63 0x1f263118d6e8f8f 0xf161e283bd0025 0xdbc4018ad111d1) (w 0x1704481822308a6 0x18045a788570d4e 0x117421b89c086df 0x185c54047e38a4a)) (q (w 0x12dc0b6851e8fd7 0x2e523fdc92d1236 0x205e3d487710d96 0x8541d48a6105f5) (w 0x8e217dc5e90bce 0x2c4a11ccb271956 0x246c35989e1145e 0x5b448f47fb8ff6)))) (q (q (q (w 0x248c3f5889e9037 0x147c3fd892902c6 0x170a444c92d09ae 0x1ef22e1c5110eb6) (w 0xaac32386cb030e 0x19c41c188130562 0x248c42283ad03c2 0x5bc0258703179a)) (q (w 0xe541c8874f104e 0x2acc3fe87f30fee 0x184c2408b03126a 0x245c58885451252) (w 0x574517892d124a 0xcec47e87fb00de 0x247a0c3c8ad03da 0xcee49688891a3e))) (q (q (w 0x24721c1c00f0285 0x22320c3c1870676 0x247c4968187086a 0x28bc44841879112) (w 0x192c114433b925a 0x24b40c3834b0e06 0x2dec67588c88453 0x120411486ed0d86)) (q (w 0xd2c19d89231252 0x1c0c65c888d030e 0x222448f8a2f125a 0x172445f41878ff6) (w 0xd4428f42298d72 0x285c0c38921125a 0x61e0c38921125a 0x273a19dc16d1235))))) (q (q (q (q (w 0x274471143519816 0x24b454a89228a3f 0x215c49484d710f6 0x27022e4c52d1256) (w 0xb0c56545b38b66 0x176421f884a8d73 0x223221fc20b0baa 0x2bd448f81f109fe)) (q (w 0x21ac35f892302c6 0x82c21f86b90b82 0x61c36286d50c4a 0x248449486a10902) (w 0x150c48e46b98a5a 0x285453d87bd8b36 0x2e540b1885f123e 0x1fee24081870d8a))) (q (q (w 0x212e3f889d10855 0x61c36285430b36 0x212c65d48898902 0x212a448c1870d8a) (w 0x422425c1870d8a 0x17cc47482b90b8e 0x13842698347066e 0x122411f84af0256)) (q (w 0x79c43588c90586 0x22b442585a3197e 0x223444885330a96 0x222448e8a7b1502) (w 0x61c1eb87fb1246 0x1a8435c86250902 0x24ac29689211252 0x2cd455085ec8213)))) (q (q (q (w 0x89c600423f8c1a 0x18f417342b98be6 0x19c41b8849f071e 0x209c15384db1262) (w 0x21745d18aa9155e 0x10ac2e0865110b6 0x5944648363193a 0x1bc42585a303ce)) (q (w 0x23f430986c5111a 0x14cc0b189230902 0x22442a1891d0d46 0x61c29689211252) (w 0x248c2a1891d0fd6 0x24840c381631122 0x31ea173c9290a5a 0x17b41d487bd09fe))) (q (q (w 0x217c1198809142a 0x21145ca8ba310b6 0x61c3628dc71246 0x10ae49484810c26) (w 0x2e8c11982e1047d 0x12043098923108a 0x13c42558bfd1252 0x10ac4468889123a)) (q (w 0x61c47e82e7123e 0x42429689211252 0x128451341099256 0x48c48e88ad0a86) (w 0x1f408280d3024e 0x5ec5fd8177011e 0x24a419d891f1236 0x1f60c3891b0a26))))))) (q (q (q (q (q (q (w 0x212c2cd84710f91 0x23c2998b66811f 0x137c26d83a9093e 0x24a45ca885b1552) (w 0x278435187331246 0x24840c386c5123a 0x24ac084891b162a 0x27bc0b48bea811f)) (q (w 0x61c04785430942 0x2c54490807d111a 0x23e49581091236 0x2472069c5430f35) (w 0x5940b080d31a4e 0x1f44468187011e 0x42448d8b151242 0x42448d881b1256))) (q (q (w 0x2b042cd407d9256 0x1b9a084c543011f 0xac433c416986c6 0x15b43a242338c26) (w 0xb64081423f8e32 0x1ab439089c08207 0x1394295869c85b3 0x1cd426840fd81fa)) (q (w 0x1ab425580fd099e 0x183c49440fd8b82 0x1f8c20142e19236 0x1d7442b8bf90786) (w 0xb9e30082e1073a 0xb9e17384ef05c1 0x3f216cc58105b1 0x26c49040fd8022)))) (q (q (q (w 0x223427e84e88677 0x14cc2bf442b83e2 0x24841b7886b0856 0x1f8c238848b091a) (w 0x1d92244c45b10f6 0x2a4a295c601146e 0x1224295853308e2 0x13a2244c45f08b6)) (q (w 0x1f8c24489210b56 0x126222dc87b08b6 0x1f8c6b984eb07e2 0x10dc4e0852710f6) (w 0x139222dc45b0ad2 0x7b42bf448989fa 0x13ac1f8851a89d3 0x128448f83f19ae6))) (q (q (w 0x149c35987e3097e 0x1fcc50284370aee 0x247423885330b4a 0xfc2295c45b1242) (w 0x10dc2bb85270fc6 0x247a1f8c6b308b6 0x14ac0b083f1136e 0x11c42d287f1137e)) (q (w 0x223448e89210a66 0xdc40f981d882c3 0x1acc6d682c306c6 0x7c443581e71192) (w 0x15dc2948161111a 0x116c3f1857b086e 0x12c32b41619242 0x12ec26c89b70056))))) (q (q (q (q (w 0x1fc450289bf097e 0x7ce250859b0fe6 0x23f46708de50bf9 0x246c3b283cf0c2a) (w 0x7cc48f848909d6 0x18043f1853308e2 0x5840ae819f1242 0x10dc2bb857b0a4e)) (q (w 0xde20b0c91d08b6 0x2d3c42a8d0511fe 0x215c2d782e10916 0x27020b0c16103e7) (w 0x1fc2170c48b0a7a 0x185447e859b060a 0x14cc238891b0eca 0x247c0f989210c02))) (q (q (w 0x153a0f9c16105ce 0x18041ce86ad0b82 0x5840f9845b086e 0x2a4c490416190ae) (w 0x11c44e0848b03e7 0xc160b084370a66 0x11c4182855703e5 0xc3a0f9c1610a66)) (q (w 0x7ec6d643058b82 0x149c27184fd0d66 0x247c17083c30aee 0x1f8c0f9891d003e) (w 0x7ce0b0845b086e 0xb8622f8d05177d 0x247400f84e5123d 0x1f8c4e085570a4e)))) (q (q (q (w 0xb842d58161086e 0x246c2998cba85c3 0x1ad441f8a151242 0x24a40b081f305c2) (w 0x27445ca892883e7 0x248c36286b5106a 0x116c496816103e6 0x29d4479416180fa)) (q (w 0x24ac1b7887a83e7 0x2702170c6d5030e 0x90a1b7c58b0b1a 0xdbc61b402b8056) (w 0x15142bf81e31192 0x23e43828921093a 0x1bcc375874106d6 0x21ec20f84190d9e))) (q (q (w 0x11c436a81871256 0x2114409424382c2 0x150429a883d104e 0x2484215857f0d6a) (w 0x12342458c5f10d6 0xf14225845d08be 0x24a417089171382 0x5843ae891d08e2)) (q (w 0x1b540c3892b10f6 0x1bcc1b488f887e3 0x124c348892110d6 0x90c1f881210922) (w 0x247423886a705c2 0x24ac43d81610eba 0x2112121c6d5030e 0x2ae422dc65118be)))))) (q (q (q (q (q (w 0x20d441e89d1104e 0x1a9c17088f90d6a 0x61c495892910f6 0x148442244898daa) (w 0x7b4413888d0ce2 0x21ec35a857f107a 0x61c495892905c2 0x247424485450daa)) (q (w 0x24ac43d84b10eba 0xfe2271c6d5030e 0x138c49084f50e0a 0x90c31e843907e2) (w 0x24ac43d847102c2 0x16ca0b0c6d5030e 0x13d438283f9051a 0x1b540c3892b10f6))) (q (q (w 0x2c9c52588128487 0x332c464836f0856 0x24a41708917090e 0x61c495887b08b6) (w 0x372c379428d8daa 0xd9462743f18d4e 0xfc431e864b0ce6 0x209c43d836f0c16)) (q (w 0x61c49586b5107a 0xac447e43f98daa 0x18f4491867303f6 0x23e437982391472) (w 0x1c74361867b06b2 0x23244d086f70dfa 0x245c5938a4b07f2 0x299c1eb84d7124a)))) (q (q (q (w 0x21ac22d883513a2 0x20f4413844b051a 0x24a435a883f142a 0x90c49086a705c2) (w 0x24ac43d875d123a 0xfe60b086d5030e 0xfc4325836503b5 0x182c464836f0196)) (q (w 0x37bc44683f903ce 0xf14225828d10d6 0x20fc50a81611382 0x248435a883d104e) (w 0x1d74170891d0486 0x1b540c3892b10f6 0x8540488abc851b 0xce432985e90162))) (q (q (w 0x248c43682050696 0x17042eb80390de6 0xe6c22486910b7a 0x20d453386490242) (w 0x24ac17089290d6a 0x2c635386d5030e 0x48615d80c916d9 0x48446481e30e39)) (q (w 0x28541a5874111f2 0xb8448e86b5107e 0x61c495887b0eba 0x7ec47e41218daa) (w 0x28e41dc82b11246 0x1bdc4d082870cf6 0x1dc43d483d709ae 0x2cc2158c917124a))))) (q (q (q (q (w 0x252c5368cc10332 0xa9c15888c906de 0x138c339847d08ee 0x1bcc31e864b08b6) (w 0x20d44e88a670242 0x24a435a883d104e 0x12c428e86a705c2 0x1b540c3892b10f6)) (q (w 0xda424441218d9e 0xa34090886b090e 0x247412189210162 0x61c495887b0eba) (w 0x58449482e10daa 0x21ac27e8a888163 0x15fc27481ef111a 0x22b443d853305c2))) (q (q (w 0x61c49580b10ac2 0xac25d41218daa 0xf0c18241999672 0x135c22d83b91246) (w 0x1b540c3892b10f6 0x1ea420f82e107ae 0x245c492851d0ee2 0x281453381990d02)) (q (w 0x20dc41a847d08ee 0x22b448e86b50242 0x249428e85610aba 0x2c429982e107ae) (w 0x1b540c3892b1252 0xe741e284028243 0x12fa0ccc4ef1ab2 0x19f436584bb0056)))) (q (q (q (w 0x166c37b847d08ee 0x20fc50289d1142a 0x116c35a8837106a 0x14cc17083d7124a) (w 0x21ec0cc891d1252 0x48436a81871256 0x2482015c0b102c2 0x187c015c02b0b6e)) (q (w 0x19ec1aa82fa8163 0x299c4e88b950dfa 0xb8443d86b5106a 0x248c36a81871256) (w 0x116c494802b0c32 0x1b540c3892b10f6 0x176c34c8b928243 0x324061800b045a))) (q (q (w 0x168a0b0c0ef01e2 0x584464819983ce 0xa9c159863d10d6 0x58647e86770ce2) (w 0x205c1dc867b0ded 0x209c0b0847d08ee 0x20f453389d1142a 0x223435a8835107e)) (q (w 0x13f41fd83f50802 0x2c4490845b0242 0xac30c86271246 0x21ec26b8925122e) (w 0xf5c36a81871256 0xae49486a705c2 0x170430c829f0bf5 0x2c633286670786)))))))) (q (q (q (q (q (q (w 0x8e2090c08919dd 0x10546a641619496 0x90e33086fa8473 0x3292146c4730b35) (w 0x270c4e886d9089a 0x2f4c41b88350612 0xa7e36286b51822 0x26d4328835515d1)) (q (w 0xac63f889d1194a 0x88a170c1ff0fe1 0x912111c5c10c36 0x120449442fb840a) (w 0x12bc0958c8c860b 0x150c250870086d3 0x246c2778c7886df 0x4dc04e43b98956))) (q (q (w 0xfc609b8dfa813b 0x12ac6c1858505b1 0x316c40142d989e6 0x2742c68b4307f3) (w 0x232425586a9147e 0x19ac49443fb89e6 0x28545538ca50b36 0x20d441f89c313a2)) (q (w 0x14cc17386b5106e 0x2f5a1fdc3fb125a 0x224290880305ae 0x12ac48d83b90126) (w 0x13cc1fc408989e6 0x13cc0298c7a8773 0x139c1d48ab487f3 0x204435848303d2)))) (q (q (q (w 0x12ac04483f90772 0xee6173805d09e6 0xee61dc82d91241 0x139c35a83a918d5) (w 0xfe62558319071e 0x49c401805309cd 0x2241fd83f107f2 0xb9c1dc82d91242)) (q (w 0x22602e84f30956 0x109c1be85251475 0x34f40298803024e 0x1a8c6a0809d09ce) (w 0x13cc25580891256 0x31ea044c4f302f6 0x1acc03e409d8752 0x167c0f6829e85b3))) (q (q (w 0xa7e35a883f142a 0x32941488aff06b5 0x1dfc3ce86c50df6 0xdf600a838285cf) (w 0xdc21c1c6ad18c5 0x17cc0dc43b98be6 0x1db42f98b3687e3 0xe9463142bb8576)) (q (w 0x1a8c15743f98d5a 0x1b142a580f8855f 0xfee63884ce81f3 0xee01d8441074d) (w 0x9be18a826f13cd 0x34f427383f30319 0x105e2498416831b 0x10ae3b6835f0c75))))) (q (q (q (q (w 0x137c26c86810091 0x1c4a024ca67137e 0x257a0a6c14d02a2 0x9f41744449878e) (w 0x1704174c20d0baa 0x1eec30c86af059e 0x112e35785c1041a 0x3fc4d98315149d)) (q (w 0xc744d943158d5e 0xb3c2e083150d3a 0xba413143158d5e 0x1abc16785c1044e) (w 0x2042174cb81062a 0x1abc10885bf0fd2 0x1f941038b9a862b 0xb3c18a82e90896))) (q (q (w 0x1dec1c342e98b82 0x6c3f343158bb2 0x1abc18a8211063b 0xe1e1e7895e862b) (w 0x199a181c3031141 0x366a1e7c6d3083e 0x269a225c6af041a 0x179459743038606)) (q (w 0x11365e186af040e 0x4ec18e445b9366 0x8444b41298252 0x834509413b912a) (w 0x7c48f420d8d5e 0x2602244c91d1256 0xbe2249c9730042 0x97436944b18456)))) (q (q (q (w 0x14ec6b544cf8eb6 0xb5426a44e38946 0x5f6284817c89ab 0x163a184c3090661) (w 0x139a198c4150832 0xf4e51e8d0307a6 0x374553842d0861 0x20fc58588371386)) (q (w 0xa4465240dd8d6a 0x158c4144419936a 0x63c0ec44318aae 0x13a630d8a0883b3) (w 0x38a1ccc5010731 0x18b432340e386be 0xc26316830886bf 0x12e2293c62f103d))) (q (q (w 0xeac35544b989ae 0x14ae4a888428a53 0x190a29ec9510f95 0x317417345618c26) (w 0x15a61008bbe85cf 0x15a42e483010c69 0xb5c4ce4569803e 0x2efc12a85688adb)) (q (w 0x180407a834e8ad3 0x135c2b48c0f177e 0x18444d440f5803e 0x180c4cc4569922a) (w 0x163e32c8ca48b17 0x16ae45281171259 0x26722c5c58b1351 0x4c18e45af840e)))))) (q (q (q (q (q (w 0x16ce22d891a8027 0x16cc30a845b11f9 0x16fe00a88d68b67 0xa44335844f0a4d) (w 0x3044652859b1072 0x18641d085d88a4f 0x105e05484168b8f 0x25aa2e4c12b1ac9)) (q (w 0x32922fec0210236 0x1a2c2ec444f889e 0x1ab410583a50bb3 0xcfe19f8d368c17) (w 0x30ca308c2c316e5 0x237a30ac48703d2 0x181449b462f937a 0x26a4281896512ea))) (q (q (w 0x165c35f81c91332 0x260c35089151346 0x35f20e4c9150c4a 0x1a8448a81c909ee) (w 0x10f42218d128393 0x72604d81c88c77 0x18ba321c3d1061d 0x159c68d464782a6)) (q (w 0x12b42ab876e8caf 0xcd43df82468cc3 0x7c444142098412 0x220c1aa8444866b) (w 0x23146ad8d010be6 0x2b7c2a287f110be 0x191c4db89ef137e 0x19960e4898f1962)))) (q (q (q (w 0x1f9410f807f1579 0x1a6416b82d5087e 0x22942d589830cca 0x5b4350820112ea) (w 0x18144b28d53115e 0x26622d5c6011352 0x16ae30085ab10ce 0x19960e480f51355)) (q (w 0x7c2c582550ad1 0x181c4d445699356 0x184c4d4458b922a 0xba630082e88ce7) (w 0x266417482fd1259 0x22bc45284b70b16 0x15a448a867312ca 0x198c2bb83f085d3))) (q (q (w 0x2d521f8c415083e 0x4c45b0458b8c3a 0x1e44a1461d820a 0x8fc52781291366) (w 0x12044628c3912ca 0x2fac2d1854508e2 0x26fc3f889a90942 0x4a6332898f136e)) (q (w 0x220c09481e70c5d 0x26dc4df87f11ab6 0x61c51782cf0c8e 0x19944c789a90ad2) (w 0x1f92094c91505fa 0x20611289190102 0x162c3f98cbb12c9 0x1514576822d140a))))) (q (w 0x17cc13d88c518a2 0xbe43978081097a 0x263c25084d706c6 0xb5c34785690cca) (w 0x40c2d50eda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089819494550180372486),(3,548888),(5,98967322140813),(6,1805979735667294212),(9,981897982155833478),(11,119860593524871),(12,119860593524883),(13,80273342496881),(15,66527433515093),(16,16979255381),(17,876630),(20,14610330271413866733609),(21,139101711269940),(22,1376296),(29,116561655931021),(30,136903425990740),(32,8302007727800624390277),(36,124832438029156795439169576),(45,8523413689380193239175),(48,99136086609449551411879943),(56,8080619758073603588243),(62,12080578612),(64,343034370740550183256473923674176009969717),(68,968391029953863732),(71,4612235510914415722556),(77,1843241),(78,118761685950535),(79,1121530462063894697),(88,131406069612745),(93,119688268305299409180672066),(94,1360031),(96,14942214005765513011206),(105,4612122915425703165972),(107,9298258019017209553092),(109,14610298719827592028177),(110,4612231011162072358982),(113,1139513522008613011),(114,11342700701),(121,17181253789),(122,123703179010133),(124,563003283292291101),(126,8523382169133892935827),(128,117661972979867),(129,945858736420978835),(132,4612235510913945960508),(133,73752813915713378146558100),(138,7010609517659516248212),(141,139102516093015),(144,950370032562618505),(148,9297915686062572347417),(157,1139528367697231896),(162,954862087519273109),(163,109959283810345),(165,123160269340830),(166,14647012049144898576388),(173,127558852419759),(175,9335178522161833042077),(176,267919558412368306732069086378760981953324353545846816),(177,62129319895113),(179,73753182904654541010378920),(180,122060287959199),(181,15503704233),(182,16711868617),(186,8302025743848468373649),(190,117111478493317),(192,140754200305817),(194,2150128559605231334346751075393563),(195,136901278269492),(198,8597218685024632193161),(203,122060220711091),(204,1585320400517324825),(205,119858781192347),(208,16980582569),(209,562997787881807901),(210,15089733919008555704326),(211,1017930627264356516),(219,66498963570875804693971084),(226,3547423),(228,138555177050236),(234,999886538451083406),(236,8191210155471250104462),(240,111225344864155832655675433),(249,37783396443447943907213332),(250,262470492295739760873408970758),(251,32038674262801896899411984),(252,9187239715325478625365),(253,127008023060649),(255,1860048775491149862),(256,1482921),(259,1564844),(260,127555496911014),(262,1139534963693494445),(263,1062977068563013765),(267,1324083581899038726),(269,9335151509363181977757),(270,7859249834636969582728),(273,127008022798471),(276,77380587629352083225354397),(281,111225344855139287552073769),(283,1099002567047127213),(284,123160269267102),(287,17181155473),(289,14094960856855441358926),(296,14647097636781151133702),(297,972894627769139312),(298,1892521),(299,37480611392548597035008028),(303,69521204589670402100551814),(304,210015110160455),(305,12483674284),(310,1013427027301343385),(311,12819341489),(314,41875631349640630957760977751388782757),(323,25635987503),(326,1585320401323024457),(329,1585335794821406800),(330,9335097440326915530888),(333,8744603462786566275220),(334,69521536635570077950345353),(335,309521583738566582577475780633),(340,1044962122310992038),(343,9187469457737461080260),(344,1589898227314139261),(348,71939609514109586975727761),(349,8117364616987958976652),(354,102816216842384),(357,73752444949314405024342149),(358,15503573161),(360,15503556767),(361,77682671366166519336960136),(364,16711581748),(366,136349642825769),(367,1153060607593136285),(368,1589832797848920102),(371,945823972266658743009166204958),(372,9297915686063780323413),(374,207265525989479),(375,11946786982),(381,792728653515767944),(385,136349643309097),(386,810701264677052468),(387,37782510945686459863269398),(388,4021673968383801278492),(390,76170886807767536089759877),(391,1044962122311254214),(392,1270082716897075218),(393,124826092160020613624643610),(394,8560307180827153940614),(395,34156213156237183216386080),(396,990910679573102740),(397,66528037634151),(398,9798992004),(399,1010265461698437987234662842397),(403,4464621025926817505309),(404,14905446626656480772125),(407,972894627769229424),(408,123160269340877),(409,999894786331893917),(410,9297807599672186118169),(413,98962489376809),(414,137451571470490),(415,9335178530960543432861),(422,4612122917624860639254),(423,126457259958377),(424,4612231016111686869054),(431,4575283464424686731308),(434,12819202207),(435,127005539770527),(436,990909029500035219),(439,4612122915425703157785),(446,810733705035423879),(447,2804229396311381688324),(448,262474421489161483201370275844),(449,990910129817288852),(450,16913375373),(451,1044962122311327879),(452,109411205955716),(453,7895895594564756512854),(454,7895967656007152246870),(459,1459208065542299652),(460,9003024534998502449353),(463,8302034749398523125917),(467,954875284611965060),(472,4612194978517433884692),(476,104465417224349),(477,15503794345),(482,981902929958609095),(486,1720563089647386711),(487,1135045110847193262),(488,963883583378350214),(489,65289927305010855410024617),(490,1035945575865442438),(493,13577871053491706396720),(496,16376045716),(497,4612194984565888835632),(498,136904298897561),(502,2007230),(503,65289853509024612403519621),(504,5111759025282730537572896817234068),(508,990910129816895621),(509,604181237950603191449312477208),(517,990887586070429836),(519,9298203972522273767557),(520,15503704236),(521,15053020595190753755202),(523,7564070381167729320071),(524,25636610095),(525,118761551274137),(526,113809252466820),(528,14094852772111974023247),(529,37782326446705681499455508),(530,103365435711633),(531,1121517267924459668),(532,69521536635570077278822537),(533,797224555756265614),(536,9150598491986426708088),(538,139104932782233),(543,9298258019017209225349),(546,104466222489745),(548,1044962122311213191),(549,1017926228882399405),(550,1564853),(551,210015110176847),(553,1139538264241578153),(554,140749300818077),(555,1022653937483565694363330273350),(556,15680227902597896912910),(557,181),(560,932341889620869256),(575,1130537662727880868),(580,9150548947440507879476),(585,1139547059529613432),(587,626472621138436791010299486233),(589,73752592545788292178264270),(600,15503704199),(602,981902380739747986),(604,1139509671972773975),(606,11678351519),(609,38552277361872608571644550915734773896),(614,279808000370424893023302664236),(615,1135045110847455431),(618,105015374389413),(622,810731503327289365),(624,8117526762517597233299),(625,1878069770197835802),(628,127007888580741),(648,15571148975),(652,1004404982089474194),(655,227057540669543),(656,1040449725517078681),(657,1891562427138105370),(659,34897276692591538806731531897831384241083074953260),(660,3579060206902842753046),(661,14648255073431599628292),(662,2040033),(663,12987070831176427577376),(664,9335052420825128099997),(668,210014103265311),(670,14648255073431599702020),(679,9298258019017209512132),(682,115461750924706449433526382),(684,1117010365533306933),(685,9150598491985956544632),(688,65804249997893968256935446047940362281),(692,1135043453861421141),(693,8302034751047589240989),(694,127006345076883),(700,4501514517373711433798),(701,1135030266232471708),(703,4464580493531446640672),(705,9150598493085333971064),(711,210015110438991),(712,1860048774350102601),(714,9150490359409638965264),(715,16711999657),(725,1135044006637437033),(726,1044962122310688903),(727,127005539795113),(729,900812292571865140),(731,2072801),(732,1153045214095073481),(735,69521425950599287018160275),(737,127558852599974),(738,9445872510600199241885),(739,9003051563742487937157),(740,9003002018649833971859),(741,1532070),(742,120411020517535),(743,140750240465053),(744,1040455223410417817),(747,129757942939812),(748,73753035276651610053574804),(750,17181941950),(752,1860043827621584969),(753,428359293447726618612752400430),(754,12685058222),(757,13577348635934797389872),(759,1044958823038181577),(760,9334899274795613192332),(761,12685000861),(762,131404995559591),(766,1139537157682937943),(773,8560280159228584427653),(776,1044945625811288209),(778,4464621029776718815249),(782,6896643241730906488153660583485522),(783,15638208713),(789,102767402575371550436532244),(792,210014304854078),(793,11879653542),(794,1035911485299957784),(795,13577312605488242360365),(796,111225344837124888237309997),(797,136904701616333),(801,70126220951341723301773446),(802,1639371844329504812),(807,138554371571884),(810,19041799252138310980648964),(811,8302007727800288780421),(815,1076477972109123721),(816,123709756711113),(818,1135030809477701717),(819,16040706222),(835,17181909161),(837,1022438075987951764),(856,972894630655205523),(862,75263638698432740675190808),(864,73753182904654541010337960),(880,3136185199805092503558),(887,12101951383607364100113),(888,1153060608667254972),(890,1098977826827378841),(892,73753035303652865040760965),(895,11274723353),(896,3579082729299630088217),(901,1425580),(902,9150598490336890331256),(903,262474119257666047147497807878),(904,31133418937806000879173705),(905,1787965337157812228),(906,1751958533056086060),(907,1823994134176776196),(908,17181311133),(909,5111721882547674288205326105936020),(910,1585320400852877341),(911,1769972931565568044),(913,188022327517254),(914,65289927291497307614773384),(915,3547445),(916,7674638263315883761806),(917,3252489),(918,127554691580040),(919,104466222629009),(921,136904701550793),(923,123709488226505),(924,3514641),(925,3547409),(926,1013427024415490181),(927,7416406362082459566212),(928,16980091054),(929,139104663568468),(933,2892057),(934,2109568691251538281200733216997384),(935,3547417),(937,3350811),(938,240188175866838092727716053004),(939,127007955943593),(940,3547421),(941,16040648878),(942,120960709206217),(943,309519165997544756919495245870),(944,547233879157993619320214716549),(945,8043730788922128744582),(947,3350823),(948,210014305050723),(949,1044959372659728548),(950,12483698833),(951,1013430876733325513),(953,1783483730447679532),(954,8560262142083443753095),(955,1540287703248216071),(956,1842030525603495980),(957,1044959372659425413),(959,14942340130748496445506),(960,9150346253019401756792),(961,995397782834733202),(962,4169432582853663203336),(963,117111478493331),(964,959376134184804486),(965,563016480787718217),(966,1013430876733251732),(967,851249057170784348),(968,74960817064825511073480744),(969,1135043460573135024),(970,462804790350056340991316879557594156417028),(975,7379508363184359145493),(976,4464621025926817505305),(977,1585335794820947993),(978,1040449724912705683),(981,13208422761659592663110),(982,616563959199634710085421744176),(984,54407860731847339786010756),(985,34155954825245761330094088),(986,1121523864792170580),(987,123709756735703),(988,126457259827241),(991,12483698857),(992,118207835963539),(993,1153060604975915181),(994,136904701411492),(995,1135030266232430748),(999,1859774),(1000,1013429776953188487),(1001,188022327025683),(1003,9298226493818341236872),(1005,103365905580191),(1006,9445872460014408704024),(1007,16711950489),(1010,1134987379439861884),(1015,963850593599782998),(1020,4501514520123631067177),(1023,684627416702812184),(1024,8265100695865148883040),(1025,810728206269186100),(1026,563003283292282909),(1027,16040706239),(1028,3449191),(1029,3129595),(1031,277331515939624790701357154348),(1036,3006791),(1041,3121521),(1042,954875284611965077),(1043,3481969),(1044,1117012568181407864),(1046,34155954870289456265691158),(1047,711654512695975969),(1048,37782695435645196773670965),(1049,118761685328007),(1052,33551491928950896100589612),(1053,1540287703517159497),(1060,4612235505416387600413),(1066,15503712425),(1067,1035926878462746676),(1076,37783101264009320020279328),(1078,851279296895164548),(1079,1139533859148005463),(1085,1139528365549494324),(1086,34155954870289455863037974),(1093,756688308402987032),(1095,1035946675981058195),(1103,1139537711398584407),(1108,1720571877821055079),(1109,1126036811544150194),(1111,16711753881),(1112,8486470664937689784454),(1118,1531274456545263635),(1119,1153060608667197597),(1123,9003002018649834406021),(1132,1697980211801153632),(1138,1892524),(1139,860283745827127432),(1141,8560307184677793996933),(1142,108202919607636519910301769),(1143,1035942826683719814),(1144,936850986806395020),(1146,8117526762517462917253),(1147,15385147574503101579341),(1148,139100904914972),(1149,227057339342951),(1151,16040706225),(1152,1458348),(1154,68727597809768),(1156,3579082728199984545812),(1157,127007888842916),(1171,9150233644884560715857),(1175,109957673000977),(1176,99136086640987943144554504),(1177,118210990252185),(1180,12986944727638283100177),(1182,13208422760010325221414),(1184,623995532835135331207757758596),(1186,11811676221),(1187,123314603042287727034376258),(1189,1139531116677685405),(1191,86321931550853),(1193,1116994974048518160),(1207,134152566579348),(1220,1153060609204125884),(1225,1860113650837807126),(1230,127006345150633),(1232,25636069407),(1234,574473699433001609407595872390),(1239,1540287703248683087),(1240,129755862343813),(1241,1556661),(1242,25636610110),(1243,188022327517206),(1244,779213455781740692),(1245,25636266046),(1246,1458335),(1247,3383639),(1249,3416445),(1250,3121505),(1251,4612235516962065317968),(1252,4612235516962065317920),(1253,16040476847),(1254,74961702832839809687953528),(1255,1720443784716410942),(1256,3383679),(1257,3137917),(1258,3579082728200118861844),(1259,9335169515514951745656),(1260,37783101313563761341857872),(1261,1540278906014392345),(1262,9298258019016202879172),(1263,141303955292256),(1265,977365239832674376),(1266,977347095474798616),(1268,977347096280104984),(1271,414379000178327572),(1272,2271904730338006202848682145497134),(1273,29319661241973535297216529),(1274,13577312602188096593959),(1275,3137889),(1276,210562986934304),(1277,391859901523591188),(1278,977365238222061640),(1280,70126220951341722898866310),(1281,1153058408301666473),(1282,3416405),(1283,1071983718196207782),(1285,1049422284114690072),(1286,9003074081740625051817),(1287,16711876809),(1290,3514721),(1292,3449173),(1293,1720563081526566934),(1295,999917878962102407),(1296,16711876777),(1297,689132662241525788),(1298,3579051201351513268253),(1300,4612100397427566542870),(1301,4501514520123631525968),(1302,74961259836229473207877752),(1303,136905640345652),(1304,1121530461124108441),(1305,226505905537056),(1308,262470492037476332793191841836),(1312,109413353537668),(1314,12752068743),(1315,11342700679),(1316,1556627),(1317,1585320401255964704),(1318,9335025395928627650708),(1319,134153036538004),(1320,188024743452694),(1321,1116972980930379896),(1322,977365239832690760),(1324,127006345232529),(1326,3514709),(1327,9297843613625530097688),(1329,3449209),(1330,12544348966810663952413),(1331,3383655),(1332,11275280437),(1333,1728678),(1335,1819512527466643500),(1337,3579082728198776291348),(1339,1720563079982858262),(1340,140754468339869),(1341,136904768676053),(1343,1711436584387518493),(1344,136904768659609),(1345,972894631594893460),(1346,103915996913831),(1352,12617900199),(1355,63472928973485437791858466698069131308),(1356,563009333559525408),(1357,9150485859658302169097),(1358,3579060207452397240342),(1359,9150589481488032718968),(1361,136904768659657),(1362,9002970490152766570589),(1363,208915598770268),(1364,3449175),(1365,3137879),(1366,111225344855152481960271920),(1367,3449161),(1368,31435650392705809278074888),(1370,31435650338658765257310216),(1374,1044937379474096264),(1375,5030552625516973389041000359534712),(1377,37783433305410893599178784),(1378,210014908588079),(1379,75264635273029315959627924),(1380,2793801),(1382,6494033123002691993736),(1383,188022595969046),(1385,549492487027671072),(1386,1932106369059225673),(1387,210562987032656),(1388,14094429491473576501310),(1389,140754200109209),(1390,9187469459386929922181),(1391,3514711),(1398,12544222866021097578525),(1400,1121519462786007112),(1401,37782916796576829731733536),(1402,4501514517374382506016),(1403,3579082729299630407712),(1405,7379409246058533036055),(1407,25636085819),(1408,37783433354950489835978772),(1409,12987016787981905764384),(1410,4612235510914415558688),(1411,188572754477088),(1412,990910679572709509),(1413,3514697),(1415,1585329197751205905),(1416,810733705034899477),(1418,16711950537),(1419,114860497212360430753120276),(1420,9002984002601855197205),(1421,414379000178720788),(1423,520014597520597047658109285994239885746207),(1424,136350717378613),(1425,227056735289447),(1426,14020088513049064480837),(1428,563009333559468064),(1430,1711436585126035539),(1437,1040441476293132328),(1438,14610298737421724516418),(1439,10268770325),(1440,1711436584052219964),(1441,999917878961578119),(1442,34156213174255431157678112),(1443,1044931882184417416),(1444,127006210777233),(1446,614065412020169060476674023455),(1447,810740300024455220),(1448,900799097895395409),(1449,9335178535359059820717),(1454,999908531435200647),(1455,8486204919017993150497),(1457,140750106263724),(1458,1482911),(1460,1126034062429560979),(1461,117108659953811),(1463,12987070831176964505632),(1464,1121530463204860057),(1466,4169459613797343281200),(1468,14020088513048594579485),(1469,36876406926330941489274905),(1470,13208364209916567248966),(1471,14020088513050473570349),(1477,9335043411426850447508),(1479,14094744679124920811550),(1480,1099008065612054692),(1482,210014909112423),(1484,83569326497816),(1485,127006345150599),(1486,15827774833589406449672),(1487,25636487259),(1488,4612068869479717904409),(1489,4612194985665400274992),(1490,4058752127208773894182),(1492,16711950549),(1493,127558852591782),(1494,136904701427878),(1495,8117414164280441471121),(1496,16443228326),(1497,14094852763865636397081),(1498,136905574064343),(1501,1035941177416278159),(1503,1843368),(1504,118761685827731),(1507,1711436584052031547),(1508,9187550532977523703905),(1511,8264952076524132671509),(1512,17181909223),(1513,563016480854868028),(1515,8486475169637500076200),(1516,896311993962717318),(1517,12617949353),(1518,118760745934888),(1519,118758464233607),(1520,76473782561661418051346605),(1521,9445746396066469306525),(1525,3579082729299630096406),(1526,4612231011162609066013),(1529,563010433071153184),(1530,562996686826676253),(1533,14496768133),(1534,16711999704),(1537,127006345150639),(1538,16980582616),(1542,122060220833993),(1544,68727597760574),(1545,123709958054101),(1546,105011749814332),(1547,126458065182804),(1548,1035945576267300947),(1549,963880278937100359),(1552,9003056067339632058501),(1554,193520556679200),(1555,99136086640974748669059080),(1558,1067447680156934276),(1561,544992736026689568),(1562,6494042131301458346120),(1566,1728702),(1567,70126220906302428157116551),(1572,8264848494286016135264),(1573,1134986279256465449),(1576,792725353370058887),(1577,4612077878328240087065),(1578,2097327),(1579,56826646978078644729682147108987281412),(1581,118761551241363),(1582,3129451),(1583,130857387614409),(1586,14094897806459651350560),(1587,108312969494662),(1588,127008023158985),(1591,210014103388219),(1592,977398225181523992),(1595,31435650338658765123092488),(1596,972895731106521223),(1597,118761685950662),(1598,23690330174),(1600,14295670941),(1602,122060220711059),(1603,563003285909766176),(1604,1044931881915711623),(1606,990909030104375444),(1607,1585335794821406752),(1608,1040450275608510599),(1610,8560262142083443769477),(1612,3579082728200118468628),(1613,76473782561661418051313829),(1615,563010433071095840),(1617,549499634189041696),(1618,25636610158),(1619,16040730798),(1620,13208377720165357969481),(1622,1121515609998917656),(1623,936845489248256133),(1626,4464580493530976485405),(1629,1585329197751697481),(1633,8154397711225463095432),(1636,16712015912),(1637,1585329197751197713),(1638,981897982155882520),(1639,972888032578576517),(1640,563003283896442909),(1645,4612122914324044054557),(1646,121504423985212),(1648,92919269892229),(1649,544997683828957216),(1651,13208337187768711503919),(1652,9150292209824074612856),(1653,17181409439),(1659,69521204589670402100879494),(1660,8486475169637500256390),(1661,262463237744553761983627837444),(1662,118757524643975),(1664,210014305050686),(1665,15503605929),(1666,15973802153),(1667,279807698175895011507852148768),(1668,118759403757715),(1669,86321931624581),(1670,228704928890960),(1671,7674638263315883761800),(1673,136905037242564),(1674,117110136520837),(1676,136904701427847),(1677,8117540287063193264261),(1681,9298059812248247607377),(1683,16711852233),(1686,1787954343518199814),(1687,8560239617486827618436),(1690,7564011843719496237213),(1694,118761685926095),(1697,139104932765849),(1699,32038674249289998237229062),(1700,1585320401322631193),(1701,34156213156237182746738736),(1703,111225344864159682557190192),(1704,136903493230745),(1709,1585329197751148561),(1713,118760745934983),(1715,71637415024765417651994760),(1716,972894630990479507),(1721,122060489294039),(1723,7379206592873072615491),(1724,900782054793936963),(1725,495449290693918752),(1730,139104932503700),(1732,118761685459079),(1735,14020088513049064284205),(1737,1360019),(1738,1585320400047562769),(1739,69823399128548118870745222),(1742,15503769769),(1743,1153060608667312285),(1744,12027736547755672788998),(1745,9335047910074916995096),(1746,122060287959187),(1750,136351522816152),(1751,954848886466486293),(1754,1433769),(1756,130857454854319),(1757,3579051190354920579092),(1759,1098994319703179412),(1762,118211795820692),(1768,12544348973408069525524),(1772,66498890031625530464845957),(1773,1022421581635739802),(1775,92919001415815),(1776,74961665921338910543388820),(1777,1540278906819698713),(1780,136903493099668),(1782,963883583378350217),(1784,1711436585126027349),(1788,117108525703304),(1791,122060220711078),(1793,972895731106242695),(1794,1035941177416278183),(1796,208915598770236),(1797,210014909030479),(1802,15089828501747556081668),(1803,1711436585125765173),(1804,170159960956085300133604519592278347857964),(1809,210015110439015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514247 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac02d86671791 0x25940b189990a22 0x1d40bd85130d6e 0x231411f8d0b0fca) (w 0xb5c04088df144a 0x26a42b484a10d32 0x15da02dc665131e 0x6d40de81950c76)) (q (w 0x31443f2822d0246 0x231468580a7068e 0x237c1b082c1144a 0x26f417a890105ee) (w 0x15a425084b700b6 0x25a02dc665131e 0x48c0bb81730a26 0x1f144cc40818022))) (q (q (w 0xd4019896502c6 0x4bc5fd81730a26 0x2043f241958ad2 0xbe41aa87ac8103) (w 0x25940b189990456 0x19944c7856905d2 0x9ec2898d6284f7 0x654040427b8ad2)) (q (w 0x27cc46240818ad2 0x312c243827b0102 0x26a448a805b1106 0x187202dc665131e) (w 0x167c3f983e1140a 0x15144de88df03c6 0x28bc16786f5118a 0x263c2b484a1030e)))) (q (q (q (w 0x4a4452805b0cca 0x26640b1896480b7 0x16c2d585688103 0x16c2b489a303f2) (w 0x4a602882f880b7 0x1704485839d04e9 0x359c2e941878d5a 0x1a346df41958736)) (q (w 0x128c25281f483f3 0x358a0fac4c5097e 0x884396427b89fa 0x121c0f485a485d3) (w 0x15a642b86b487c3 0x36b22c5cd5b10d5 0x2854359858b0586 0x1f6446807d107e))) (q (q (w 0x162e20a841f0aed 0xeae23983ab1569 0x37c2253c4a715ed 0x16ae40a84130c8a) (w 0x382230ec43f1005 0x329417382430cd6 0xb9e2a385370d8a 0x1a64500808b1005)) (q (w 0x18044ce8a4505d2 0x24ac26b86b51b5a 0x213417342e985b2 0x168c632877f103a) (w 0x20fc53189d1142a 0x23245b582e9106a 0x1b142ef8917124a 0x152c45685470a6e))))) (q (q (q (q (w 0x227c4968543123a 0xd540b58dac85cf 0x1c3a0b5c15d05b2 0x276c228804707ba) (w 0xb9a023c15303a2 0x168c02388c906c6 0x217c0e28aa9142a 0x1bec608886110b6)) (q (w 0x177c29b854702d6 0x57444f892d0d8a 0x11e49282d91256 0x167c30082b11b59) (w 0x24b44928047053e 0xb64495815d113e 0xba42b68dac808f 0x1b720b5c36305b2))) (q (q (w 0xa7e3628aa70612 0x1f438482b906ed 0x19441b1859905b2 0x24b441a89d1194a) (w 0x59426f407d913e 0x151c03e89f104c2 0x10644da829f0a6e 0x270c4df89d1194a)) (q (w 0x23240b58837106a 0x7b40f3886b115a 0x245c492804703e2 0x57444f892d0bbe) (w 0xf5c26b8756808f 0x1f60238921177e 0x10541cc80411a5d 0x242c1ce86190a9e)))) (q (q (q (w 0x10628086ad0b82 0x11242678b691005 0x34142748d9d0cc2 0x10431086ad0b82) (w 0x3d448e807d1236 0x24ac44f80471242 0x247a020c15d05b2 0x364c30e404783f6)) (q (w 0x215411185b71762 0x1e8449085c10c36 0x11c48d89290442 0xb644958041123e) (w 0xb5c37c8802808f 0x88c1b382990d1e 0x170468282cd0c36 0x247c02388c90442))) (q (q (w 0x57416c8dad0082 0x14841aa8c3c8083 0xb6449584891822 0xac4968041111a) (w 0xb64495822f169e 0x1f63538b52808f 0x150c2a2892d11f2 0xc14405859b0a66)) (q (w 0x20fc4e88a1511ca 0x246c2d986b5106a 0xcec117891d008e 0x24a2023c2d91256) (w 0x246c26985331976 0x200c0be8137074a 0xbd417c869b0456 0x26d4405835516d2)))))) (q (q (q (q (q (w 0x22443d892d0676 0xb644958041111a 0x10602386ad0b82 0x11e16c8b4f1255) (w 0x20fc4e88a150081 0x8bc02386b5106a 0x23f2020c2d91256 0x153a020c04104aa)) (q (w 0x1bca023c5d30886 0x10b436c40898d1e 0xbb20b2c5470b36 0x248c16c892b0c12) (w 0x248a0b5c9290082 0x20d44e880411c46 0x5ac48d802b125a 0x15a4495402b9252))) (q (q (w 0xae020802b05b2 0x8ca020c7790b55 0x18640c3416b8c82 0x61e134835e82fb) (w 0xfaa0fdc27f1859 0x9a40fb406780ce 0x2eea0fbc6710cee 0x444450422388ce)) (q (w 0x10ec05b41119182 0x9bc15088e701de 0x29ca119c5e50682 0x4e44b38545020a) (w 0x4c445b88d103c6 0x4e64bb8b6506aa 0x1c1c1bd82c3177d 0x4d409882330272)))) (q (q (q (w 0x4964d981250716 0x4c61a2870306e9 0x2c9209ac3450055 0x194c18b4139885e) (w 0x9862a289748467 0x9a62f982bb1869 0x2c04502866b1a19 0x762137c543097e)) (q (w 0x7663b682c106ca 0x2e5214cc45b0055 0x19f4561429f8f56 0x1fcc502832d15da) (w 0x2582150c5430b4a 0x188c4b042b1915e 0x44215cc6a50d7e 0x150c4f7810512de))) (q (q (w 0x25fc4b8802100b6 0x26f446d41119316 0x22844bf811102a6 0x1a9428684fb0a0e) (w 0xac415c8961059e 0x260c02d89748223 0x446088802a8573 0x228215dcb1512c1)) (q (w 0xb9e50182d98dfe 0x3cc174ca7f1181 0x12fc52e88510dfe 0x8402d84a10a86) (w 0x141c4bf8971022e 0x262c45082e709f6 0xbb62a184be85cf 0xc1609e812b0639))))) (q (q (q (q (w 0xb6608882b105b1 0x2652072c0e511b5 0x1a3c09c85af1072 0x27c64f84c5057a) (w 0x128c50289c306e2 0xc84192835512fe 0x34c64c826b0fe6 0x2ca46478b0514e6)) (q (w 0x150c08b86c51292 0x27e3148aa312e2 0x26a404f81e701c9 0x7b407c409f8e06) (w 0xb6404f88c101cb 0x262c17387031352 0xac44b088a10576 0xc84211409f8222))) (q (q (w 0xa440258cfa8223 0x47c569832b064a 0x321c64f8beb021a 0x12840698af70d8a) (w 0x128c41c40d38a86 0x46c01089708577 0x342413d831c85b3 0x2442173c4fd199e)) (q (w 0x2a1410443038606 0xc0c5ed86270413 0xcee16b831c8613 0xd0604f8301134d) (w 0xb5c3d284b317ad 0x9ec4998bfb063a 0x3cc534427b89fa 0x262c38488051182)))) (q (q (q (w 0x9ec4bf82d91352 0x358c18e4345934e 0xd041a288a086bf 0xdd21a0c961013e) (w 0x1c2462a85e5089a 0x269c173897f05b2 0xd04015830905cf 0x94a184c961013e)) (q (w 0xba2129c5091ac6 0xfb421f42e98246 0x297442882e9063a 0x378452381051ba2) (w 0x26a44c583630f9e 0x1804173802b05b2 0x25fc1298971003e 0xbd216cc9a704f6))) (q (q (w 0xb6453442e98676 0xb664d382e70056 0x17945ed42e78606 0x36d44d383010056) (w 0x236c16c88a105ce 0x214051826885b3 0x75c23581d285cf 0x27c18482d883af)) (q (w 0x14420242d992c2 0x94c4b8405980b2 0x94e13d897f01ea 0x2efc18082010055) (w 0x258416c82531142 0x225a04fc09f134e 0x22d2100c89501ea 0x25aa129c8b701ea))))))) (q (q (q (q (q (q (w 0x7ca16cc97901ea 0x70427141f3865a 0x2bfc2cf81650a4e 0x20d44e886c51822) (w 0x2a9c135883f142a 0x150c35a88371386 0x9ae640802a8383 0x31611280c50549)) (q (w 0x2f6a038c2d700e1 0x25145e942098412 0x152c45a42a59822 0xc420e43038a86) (w 0xd062fe89788613 0xd6a1a2c86f12ed 0x193a1b3c71f0f2e 0x1a843e285d50746))) (q (q (w 0xe2e10986170b82 0x26e42ea827d0535 0xa6e56484c484fb 0x1afc54084ff0571) (w 0xe8e01e88948733 0x2da21ccc3991149 0x9642e086a1079e 0xe2e22d838b04b6)) (q (w 0x170a1f6c64f0d81 0x12cc455442d8bea 0x17041c38c6705ae 0x45c6e8442f8c2e) (w 0x116c37f802a8877 0x103c1c5841c887f 0x199c3ad84151a32 0x2f4438186170b82)))) (q (q (q (w 0x103e25883d08717 0x89c33182a3175a 0x2ff427887330716 0xe2e4e88ca48547) (w 0x1b14240863d138d 0x228444985d50a86 0x2dc40b6842f195a 0x153c1cc8bfd09ae)) (q (w 0x10541f6825b079e 0x1a8422d85970cce 0x185c2e08bc91396 0x34a20ecbd10e06) (w 0x279444e8897105e 0x22bc1fb83f101de 0x26f44a0836d07ae 0x40400880ff05ea))) (q (q (w 0xf3c34e841d096a 0x11b41f6854f04b6 0x199c6538415083e 0x116c01586b31396) (w 0x165c1518bfd0b32 0xe6400385c11792 0x1a8430b8bd10e06 0x171c1d4827481ff)) (q (w 0x225c3ff88310742 0x17042ef88af0892 0x185c1cc845b0056 0x3c32141018d42) (w 0x153c13c8213082a 0x17043508d130f8a 0xd40b942138c2e 0x1444333403f807e))))) (q (q (q (q (w 0x84c01f8941082a 0x166422d81010a2e 0x2f242cb82a317fa 0x185c5e887030b82) (w 0xfe07f82d70d42 0x10b41878469032d 0x10fc07f83a3007e 0x17045e485970546)) (q (w 0x15dc205403f8c2e 0x105420f8663104a 0x103c18740ff8076 0x185c2e080ff100e) (w 0x3fe5e887070e06 0x31241e8858b0379 0x17e42fb85f30456 0x212445c80ff1b72))) (q (q (w 0xf410989770076 0x22641eb8a8109fe 0x185c2e086b313d2 0x1c0c5fe845b0056) (w 0x2f444ef87070d8a 0x3fe22d802b0dfe 0x3fa080c1c9131d 0x137a01fc597007e)) (q (w 0x138400d40ff960e 0x1fe451c41c991ea 0x346c2e4801a8427 0xa8e0998de884eb) (w 0xe2a187c1ef01f1 0x10ec08b87cd04de 0x6d2137c6c50942 0x12c370438b8f06)))) (q (q (q (w 0x846e8805a8733 0x12ac27884ca879f 0x1b1c04743d18d46 0x49c00d408f8a6e) (w 0x12ac6488bfb02ee 0x59e139816687db 0x1d8a1f8c5ad187d 0xfde248848b0fa2)) (q (w 0x102421b80790939 0x9c405b440b8806 0x4a05bc0ef01d2 0x21fa009c019002e) (w 0x5c3b1440f925e 0xae427d8964802f 0x10b632c875e883b 0x10be28384f112ad))) (q (q (w 0x10bc4aa84fb12cd 0x10ee63e859e885f 0x107620e850712c9 0x11462ae856f0025) (w 0x172222dc4910025 0x12bc1fb44678ace 0xe74330876f081a 0x12842a184ba88db)) (q (w 0x83e139820e8913 0x388a1a1c3430055 0x127c4ea44b195ae 0x1a0465481f4893f) (w 0x12ee33e8ca2896b 0x2f4a267c13d07f1 0x281a0e0c5430382 0x134e1e38b9b0456)))))) (q (q (q (q (q (w 0x1ca4073805311dd 0xaa270c223014e 0x60c189413f827e 0xc4e29b84a68307) (w 0x29fa253c6a3158d 0x11fa271ce2313a6 0x11ec1f5447f8d12 0x214c58b43eb8272)) (q (w 0xbac015447b8faa 0x50e16d814285d7 0xaa0a4c2db0291 0x504015412d825a) (w 0x13a6352802a8283 0xaa167c2cf0055 0x1f0c01542118422 0x1436527802a89f7))) (q (q (w 0xaa290cd850055 0xb6c0a245278f12 0x15a616d8bce828b 0x13722b6c2db1621) (w 0x2f6c01544dd85b6 0x162e39f802a8aef 0x227a2cbc2db0f3d 0xb6c25c45ab85b6)) (q (w 0x16b638d802a8973 0xaa2d7c2db10d9 0xb6c00545b38d62 0x170e16d87b08017) (w 0xaa226c44d0055 0x112c0154315862a 0xdf616d837c8897 0xaa2e3cd150055)))) (q (q (q (w 0xb6c0be420d841a 0x7e60fc802a82fb 0xaa104c2090055 0x4c40154125824a) (w 0x59e16d81668263 0x25aa015c4a70055 0x1e3a16dc973007e 0x82610485770c02)) (q (w 0x154412983430aed 0x16dc15c89670412 0xeec4ab4209977e 0x25fc301860f12f2) (w 0x48c08a43bb977e 0x1a0453282530be6 0xbe43f782150bd2 0x194c4e78355148a))) (q (q (w 0xae46da825512f2 0x1acc2ac8bbf0b6e 0x27445338837140a 0x8241dd86b5106a) (w 0x15440f9411592ce 0x33840b98253020a 0x156408a8bbf010e 0xeec2db82b90d66)) (q (w 0x4564bf89670412 0x4a0f9cc550b9d 0x1fba104c55f0ae2 0x5dc17c812717be) (w 0x49c1c68bbe84a7 0x454282817702f6 0x1f7c4c0425592ee 0x9564bb82550777))))) (q (q (q (q (w 0xb6e16d802112f1 0xfbe03c83ef14a5 0x16ea22dc48b08b5 0x13d42ad8be3139a) (w 0x1ab424d448b8b72 0x2a0a253c4ed0956 0x14c29383150d2e 0xc562d98403081a)) (q (w 0x13441c2c3851721 0x294c10881410086 0x10dc41440438b66 0x28b2108c5250283) (w 0x4dc58444379a36 0xdf4018838889a3 0x1e3425783f70806 0x19843b7839d08da))) (q (q (w 0x155c39b80188713 0xc2200cc75d0ac6 0xe7454184051686 0x116c1e285850956) (w 0x158c2ab84f50026 0x16a00cc0190eba 0xcb45bc405b8042 0xf7c1ee89fa8613)) (q (w 0x150c00f84a113aa 0x5dc45043df80b6 0x16c1b783df020a 0x12dc26b80f50a2a) (w 0x262c00f860f07ae 0x3d600f860f01ea 0x228a1b7c2e30211 0x41414c811702ee)))) (q (q (q (w 0x12844d3848113aa 0x166428a805b0a86 0xf7e1eb84b709ae 0x58c4cb8757177d) (w 0x263426b83d7134e 0x167a07ac0f507be 0x2ac47843df83c6 0xf4c4148097092a)) (q (w 0x1edc0bd8d3d01aa 0x96c12c84b309f2 0xf4e52982d71202 0x4146748dbb1185) (w 0x263417a835502ee 0x294c16b81bf07a6 0x11b608e8dba87ef 0x96406a81410e51))) (q (q (w 0x1174235872881ab 0x6f406a83c909d6 0x5c404b8071014e 0x5ca038ca530966) (w 0x230c1a3807119d2 0x263417a835508da 0x8b41fb81bf07a6 0xb5c48082591b26)) (q (w 0x26ec5a6407194a6 0x1fc40b989d119d2 0x254c1608d95012e 0xd54480825b00e2) (w 0x6fc1e9898d05ea 0x1c652982d707ae 0x7a46bd8653134d 0x5cc04688810906)))))))) (q (q (q (q (q (q (q (w 0x265c23688c319d2 0xbd41aa80711a06 0xf5c0df83d3131a 0x60a038ca5305ae) (w 0x37c06d83570646 0x12941ca80bf0e26 0x13140fa86850cfa 0x1fc439d8a0515da)) (q (w 0x120c2ce87fd0fe6 0x22040368545023a 0x377c0b9891300ea 0x12dc0cf81e30292) (w 0x1d60228015129a 0x6d41d3827f0bb5 0x13ac28c82390b86 0xf5c25b817100a6))) (q (q (w 0x25e27c8015037e 0x14cc2a18b531355 0x6ea05fc1e914e6 0x15c27585190422) (w 0x29c07380f108c2 0x41405f888112a6 0x1a641a3809702e6 0xd5410386950d1e)) (q (w 0x172c53582f905ee 0x13e44c68015037e 0x2b3202bc0711b12 0x25e12d888112a6) (w 0x36543f881ff134d 0x265c385860d012e 0x1541158051044a 0x1d44618057042a)))) (q (q (q (w 0x1c46c484f9131a 0x18cc17d40519226 0x36d410f87810e16 0x146038801500a2) (w 0x96c1a3838b0379 0x26ac2a18c8680ab 0xbe454883210696 0x7a402a82070e16)) (q (w 0x342c0b98881005e 0x3c00881bf19d2 0x12040ff8a32805f 0x854489860d134e) (w 0x1c2c17c89971b6a 0x230c0f1820711ca 0xe444e88a9680af 0x1fc4251835706b2))) (q (q (w 0x168c64c8a731212 0x15c13289a70902 0x230c08e81e30a8a 0x2fec27c898d005e) (w 0x3d44c08051129a 0xe405a402f933e 0xb5c1c681728073 0x80c169405185ee)) (q (w 0xe343f7837302f2 0x87c15e82d705e2 0x189410285d480af 0xbd41aa8ba50b7a) (w 0x2084338863d00ae 0x194c028821503fe 0x25dc2408db50e16 0x255c4bf86050776))))) (q (q (q (q (w 0x260401f89791462 0xbd416b838c80a3 0x2604343836b02e6 0x1464c086a100a2) (w 0x36d438582bd168d 0x14434381710d6e 0x1464c08a211302 0x194c24382b316e9)) (q (w 0x32b401540578c0e 0x152c2a18a2312ce 0xeec4bb815d0a66 0xb14131402b9302) (w 0x4941bd84fb052e 0x14843818131026a 0x341a038c98100a2 0x194c30382b3090e))) (q (q (w 0x49443a81ef12fe 0xeec4bb803f12f2 0xac4c08051120e 0x143203ac0711306) (w 0x1d64c0807509d2 0x2d636e851f108d 0x1c44c186c50056 0x25fc4c0803f12f2)) (q (w 0x94a015c0750642 0x273c1aa8177026e 0x574656803f12f2 0x27444bf898112ce) (w 0xeec4bb8a7f108e 0x30144c140718056 0x26040ae8cad00e2 0x78c329843a80e3)))) (q (q (q (w 0x25e41aa836311a2 0x1c0c2ee4075807e 0x8d421140bf9302 0x209c457895703c2) (w 0x260c1968a7f109e 0xfc4bc8653017e 0x1d408e8051120e 0x25dc01580710a8a)) (q (w 0xae4bf89810776 0x5744b38cad0835 0x1c601588b71302 0x255c03ac4810961) (w 0x260401f8979115e 0xeec4bb854312fe 0xd546a5407180e2 0x30141ba82a714aa))) (q (q (w 0x260c381834b14f2 0xeec4bb865300e2 0x25fc303802b116e 0xfc4bc8051120e) (w 0x14240bd402b9302 0x193a028c7870242 0x1e1c1af40718872 0x14435685090596)) (q (w 0x2fe19a88a480a3 0x5e25784ad002d 0x8bc52987911911 0x2c8206dc36901ab) (w 0x1dd206fc29900a2 0x195c2338a530c3e 0x116c280839d0d5a 0xbba073c98d0cc2)))))) (q (q (q (q (q (w 0x50c529844b00b2 0x198422d8051073a 0x18641ea40598a02 0x16400788eb1bb2) (w 0x1a6c34b84af0b06 0x132c18c85b502ea 0x64280839d0d5a 0x23744c6866108b6)) (q (w 0x230c0f5888103be 0x16602888a301ce 0xb0c541800b0709 0x32bc0218cc301d2) (w 0xe74356800f010a 0x198422d8501092e 0x263402c84310196 0x77c46e81eb1102))) (q (q (w 0x14445180e71186 0xc740ea8d688087 0x32c02180b700f2 0x1642b184310b06) (w 0x77c0f588dd1102 0x198422d80e71186 0x144451898d0a02 0x1660958d688087)) (q (w 0x76423183ef0809 0x21624680cb157e 0x132c13a8417002d 0x1ab402c80850412) (w 0x7c444089a7073a 0x7b446181e711ba 0x21602888a30086 0x2de4df89d11435)))) (q (q (q (w 0x25c0c8836503a5 0x30c20b80790026 0x79c46e81f11102 0x228c02181ed1186) (w 0xb9c0e4407980a2 0x10ac55f4097863a 0x25c0618079091a 0x23740f88881134e)) (q (w 0x10c0f688c303ce 0x9aa03cc0511146 0x376c2ed81b50016 0xd943278337031e) (w 0x2afc160876d0586 0x13242b88573091a 0xe7435680790412 0x79c46e81f11102))) (q (q (w 0x228c02181ed1186 0x230c5b5808500a2 0x10c0f388dd03da 0x9aa005c0511146) (w 0x14404880439642 0x162c171830680f3 0x54c3fe874f02de 0x2546e2898107c2)) (q (w 0x228c00880150256 0x220402e800b00a2 0x269c2b989ab0a66 0xbaa042c567131a) (w 0x1a64183832105c6 0x189c021409782a6 0x1d3c0b780970a9e 0x26040a98d490ffa))))) (q (q (q (q (w 0x228c1ce86ad1b8a 0x26ac299800b00a2 0x10e2b3898d0ae6 0x25e09e82dd0f21) (w 0x21402180c3827e 0x10e20a805d00a2 0x1e402183690185 0xe43b5408580a2)) (q (w 0x1a2c0db84010216 0x10c1b480850632 0x105403c839d0d5a 0x25a01cc8dd083e) (w 0x10e028813f0256 0x19441aa84871af5 0xe7c23781db131a 0x181c1194085934e))) (q (q (w 0xd8c2698097932e 0x1624234898d090e 0xf043c882b3010a 0x269c00a800f019e) (w 0x242c1598096801f 0x2c04580331226 0x294a042c9a7090e 0x2634042c08516d6)) (q (w 0x220204bc8810b12 0x25c1cf898d010a 0x1e4440800b001e 0x15cc4ee400f8072) (w 0xff41ff83191506 0x1ab420a8043001e 0x16bc1a1400f873a 0x111c52981bd00fe)))) (q (q (q (w 0x5c3b585d30066 0xc64646868b0802 0x8241b4839d0d5a 0x8241b480c3001e) (w 0x1f3a007c051001e 0x26ac2a7832d182a 0xe2429985630aca 0x116c5df8627062a)) (q (w 0x1441ce86ad0cc2 0x100a00bc00f1186 0x303404883d5093a 0xe600a85b31642) (w 0xe452980530815 0x113409440398062 0x2c840968a530087 0x1f1c29280390c4e))) (q (q (w 0x2a0c26580310afa 0xe7435686970b82 0xe600b800f00a2 0x1134029c1290129) (w 0x16cc2d683ef0062 0xffc31383f31642 0xe7435680390a9e 0x5e00b800f00a2)) (q (w 0xfbc10385c700a5 0x2c842d9820d059e 0xe741ff862707e6 0xb74021403980a2) (w 0x10e028879114a6 0x1ba4372824116c5 0x12bc2d984cb1642 0x174c01982790086))))))) (q (q (q (q (q (q (w 0xe7435680390ed6 0x8f42f8403980a2 0xbdc48087410476 0x2c8404880b31b6a) (w 0x2a0c01880430b66 0x5c01c86990d2e 0x5e0078051073a 0xe66da82050e15)) (q (w 0x2c8422186270bae 0x1ab425785b30996 0x2a0a029c051073a 0xcc0188b2103f2) (w 0x5c02980430116 0x1f3c0d3401780a2 0x10e05e83630476 0x54c0b7874b1ab5))) (q (q (w 0xbf42ca804311ba 0x144451810f1642 0x3c461805d0016 0x14044c684ef1302) (w 0x3e14c89a7002e 0x265c2e08619008d 0x10e3298bf2802f 0x1034023c6271641)) (q (w 0x2634280866108b6 0xa640078051073a 0x1e61df817c80a7 0x1e4042c043132d) (w 0x14c14c800b134e 0x1e610485331356 0x1ab42a785c10109 0x14c00589a7073a)))) (q (q (q (w 0x2162b885331356 0x1e6042862700f1 0x211c4e88e23002d 0x1ab403c88c314fe) (w 0x14c14c89a7073a 0x2a644d540179356 0x4f43058b2080f3 0x152c4618369063a)) (q (w 0x65431e83c700f2 0x170430c854f0ba6 0x3c005839d0d5a 0x14c00b82991356) (w 0xf5410e407980a2 0x189c3eb84150872 0x2143e78a0c810b 0xe743568363148e))) (q (q (w 0x1e400b875d001e 0x2cb4380409581be 0x1ca04bc5470c7e 0x2cf40b78ccb0e56) (w 0x26fc2a3874f0fe2 0x41c3e98beb0fc2 0xd3400180090952 0x271404b400382a6)) (q (w 0x147c3f84009984a 0x1e44cb89a71356 0x230c16180da80e7 0x1cc66587a31102) (w 0x23744d389ab003a 0x189c00b8053012a 0x14445182991642 0x25e1b4831c80e7))))) (q (q (q (q (w 0x152c04288c31362 0xe0438980ff008a 0xbf40018b21001e 0xa640048b3d07ae) (w 0x265c416899f129a 0x25446e8153069a 0x228c02989a71356 0x1d744c0807900a2)) (q (w 0xe039800b002e 0x121c44082c301a9 0x2bd200bc01d153a 0x1fc44df84db0cfa) (w 0xea410e84710b46 0x14c007800b002e 0xa642d58997134e 0xc2b9836900a2))) (q (q (w 0x291c46e40178c4e 0x144451801702a6 0xc2b9836914a6 0x14414c8b21003a) (w 0x1ce1908424802f 0x98a03cc3390529 0x2af41278219040a 0x19fc17240858f7e)) (q (w 0x27440d48b95004a 0x1ff43f887270eb2 0x3ac10f8bd8804b 0x11144404095849a) (w 0xd7408980251ab6 0x214368833d02fe 0x230c590862700f2 0x14c2d58997002e)))) (q (q (q (w 0x3c00189a70016 0x9602888a30532 0xb0c10e81fb0129 0x220423886f300e6) (w 0x167c6ad85a30a66 0x144451800b0d5a 0x97403c89a700a6 0x3c31380850da2)) (q (w 0x38c18e40738006 0x25616a835d148a 0xa3c03180c10651 0x72c0e6882d02de) (w 0x71404a88dd02a6 0x9403987fd0e9e 0x214368833d02fe 0x230c590862700f2))) (q (q (w 0x3c005899f002e 0x14c0898001003a 0xa642d58997134e 0x602888a30006) (w 0x13bc4eb83bd0e49 0xe7400089810eba 0x1022000c003001e 0x13bc4eb83bd008e)) (q (w 0x3c028839d0eba 0x184200bc0030532 0x220459086270072 0x14445182991ab6) (w 0x963f889a700a6 0x76c00980d102bd 0x1b0c1aa86490a62 0x2e5437e855511ba)))))) (q (q (q (q (q (w 0x15cc1a586531766 0x27444df89a70d5a 0x152421981aa8073 0x1d644138b3d0cea) (w 0x1ff43fb8287135e 0x2e3c4a3867d0622 0x194c5cf8b95063e 0x34389879d0ea2)) (q (w 0x53c0a98e150e2e 0x364cf894d02aa 0x43c0068653016d 0x400580391186) (w 0x16ac4cb89a700a6 0x14445180030532 0x27444df80171302 0x111424e400d804a))) (q (q (w 0x181c203891308ba 0xa0c67387410c02 0xd5426c835b0752 0x1bf433d867d0d9a) (w 0xcc43298bb3172a 0x26fc4d389810b32 0x1c4c3cc89d114ce 0xe744df87770fa6)) (q (w 0x14c000800f129a 0xc14c85ab132e 0x5c4c080511146 0xb0c2614001801a) (w 0x3c1ce8b210c4e 0x220400182990b56 0x1fc42d184711ab6 0x260402888a30002)))) (q (q (q (w 0x340a5800b134e 0x60298599002e 0xa4a005c04d1a8d 0x27d449e400d8902) (w 0x2b14142893c801f 0x299c50a8160802f 0x963298835107e 0x225201cc5811051)) (q (w 0x115a023cdaf0ada 0x27444df844f0cba 0x225c6e2889280a7 0x226a031c11b064e) (w 0x228c01f8c050d7a 0x12dc2db889900c6 0x6740dc40639142 0x18c44285730436))) (q (q (w 0x1d041b1888706ba 0x81c32586a706c2 0x17541fa84e680e7 0xec13b8441078a) (w 0x1a44349810b037a 0x192c353821b0de6 0x8142e0822c8077 0x12cc6c982810d3a)) (q (w 0x6740d8801505ae 0x1944682863480f3 0x121c21d857f14d2 0x6d4053886303d2) (w 0xdb445188a100f2 0x22641aa86e30e06 0x86c22688870b6e 0xec299864b0d4e))))) (q (q (q (q (w 0x81c1b087410276 0x34f203cc36306ba 0x9f423f83a707ea 0x1543498277015a) (w 0xec6d185750f82 0x1bb46cf83630276 0x1a9c103864b00f2 0xe9a02ac3610e82)) (q (w 0xdec0b3823707ea 0x67469e801101e6 0x367c376869300aa 0xec2ba8da300f2) (w 0xd843a0835d0436 0x81c32586a706c6 0x36ea01dc13b089a 0x225401d88850ada))) (q (q (w 0x221c2db889906aa 0x218a01dc44d06c6 0x6f40538ce303d2 0x1c0c44988a11146) (w 0x12bc2b988bf191a 0xec0318073110a 0x16dc44c83610e82 0x81c3258363110e)) (q (w 0x1804229888a8077 0x1bec42d8a630d6a 0x2c8202ac6910d86 0x1bcc0d98281040a) (w 0x1c0c1b688a300aa 0x11341b0874106aa 0xec103864b0d4e 0x22643ee8ad280ab)))) (q (q (q (w 0x1bb429986c30b6e 0x1d041aa805505be 0x81c32586a706c2 0x12e469e889680ab) (w 0x13246668c051146 0x1bc434986cf0ade 0x51432586a70dda 0x1d7469e845080c7)) (q (w 0x225c44984ab09de 0x228c450811b064e 0x22140a280630e06 0x81c226803b00aa) (w 0xd843a08363110e 0x228201dc5b71132 0x1acc44d89e502c6 0xb345904055807e))) (q (q (w 0x18d41a84063807e 0x226c5d488a31142 0xec452844d00c6 0x3042039c35506c2) (w 0x32b203cc8a50c6a 0x1e44518a2100aa 0x11f470c4055896e 0x28ac36c8e170ff2)) (q (w 0x283a03cc6070d8a 0x1acc449808593ca 0x225c6388c7a812b 0x2541eb816309c2) (w 0x226c25b87930d66 0x15c431876d1142 0x22144508055005a 0x226c452889919a2))))))))) (q (q (q (q (q (q (q (q (w 0x226466888850be6 0xd54226806300e6 0x2294103835d06c2 0x215431a40558076) (w 0x225400381c114d2 0xec4528055089a 0x224a02bc363110e 0xdfa031c895001a)) (q (w 0x1224086811f076e 0x5b444b83cf0e46 0x1b6431f806307ae 0x28144e18aa9142a) (w 0x340442c885b10be 0x15c451803f1136 0x1b141aa85431142 0xec4528055112a))) (q (q (w 0x1edc6664057889a 0x17bc2eb844100c7 0x1efc10286270502 0x1934031407389ea) (w 0x2efc31380730bde 0x13d45fa88850be6 0x2c544518201114a 0x183c6084063912a)) (q (w 0x18c44988a51142 0x15422680571132 0xd841ae82070076 0x58c44b407386aa) (w 0x1a845da889b1142 0x224c03988a3007e 0x113402b889900c6 0x81c1ae836106aa)))) (q (q (q (w 0xb201dc0550076 0x98446240559a0a 0x121c49c40578606 0x21cc010887480c7) (w 0xac21f88968043 0x12ec64c40738d66 0x1ce0d08072812b 0x103a056c24f0059)) (q (w 0x70446640b396a2 0x151445940b792aa 0x305c6a740c192aa 0x1ce441540c392e2) (w 0x346510802c819f 0x7a06ac00112e5 0x1ec01640db8c06 0x256403687b280f7))) (q (q (w 0xb443b82a715b6 0x3cc11f87191316 0xfc0c089851172 0x1b141b783b081bf) (w 0x1c42071c4810532 0x38c11f89950166 0x37c2a184a1007e 0x8fc05984b081c7)) (q (w 0xfc07182b112b6 0x230206fc0df0a86 0x38e45d88b302c6 0x37e56d80df007e) (w 0x1222073c51302ed 0x1450287a7072e 0x12c41db885908fa 0x12840b18579172a))))) (q (q (q (q (w 0xec408f86c50a86 0x1204073895a800b 0x12c32a40e7807e 0x26fc4e884db0df6) (w 0x34c073859b0fe2 0x47c00289911062 0x1b141d88105021a 0x128401f815d000e)) (q (w 0x102002c2990a86 0x363c146841915fe 0x23dc3f8885f0dba 0x1f644df8adf1386) (w 0x266c1d786c509b2 0x150c00282b1132a 0xa6401f815d000e 0x58c4c240058942))) (q (q (w 0x1c1c4c58041807e 0x37c383800515e2 0xaa002c2990346 0x37e359800502da) (w 0x6a073c6c50611 0x6e6c4888f17f6 0x37e27f803f01be 0xac435980050056)) (q (w 0x13fc01f801a81d3 0x2fec67e831c8037 0x3ae27f803f111e 0x63408280b3093d) (w 0x150c0bd817701d6 0x1a845da86bf1316 0x1401584ff007e 0x3a607483d70d66)))) (q (q (q (w 0x3a200dc3d70035 0x1acc002802b01be 0x16c00d802a800b 0x259200dc6b3000a) (w 0x1acc02d802b02da 0x16c01584350036 0x10d44d480050d66 0x1acc002805b0056)) (q (w 0xfc0c6817a800b 0x5ec255818c8037 0x144ba80df94f6 0x3a601f84ff086a) (w 0x26a40b1805112c9 0xac15c803f1332 0x3a66a186b301d2 0x3a4002c0050079))) (q (q (w 0x1b7458c82e4807b 0x3ae6a8800481d3 0x5dc0bd81291001 0x273c1aa8ba90a16) (w 0x3a2079c005007a 0x29ac45c832d0462 0x17b434182150836 0x1444ac83af11da)) (q (w 0x142c3518299007a 0x181c3298bbf000a 0x216c40488610e4e 0x21644e180eb005a) (w 0x3ae01e86c501e6 0xfc07580df0055 0x37e002850b0d66 0x29ec255850b0035)))))) (q (q (q (q (q (w 0xa8c459401b800a 0x21644e18a7f115e 0x6c0158ca502c6 0x1acc14c865301be) (w 0x1200dc005007a 0x2b5442840df8546 0x22ec075ca7f0a96 0x261401e829901be)) (q (w 0xfc4ad80051752 0x6e00280510036 0x2302079cd891161 0xcbc06f887f061e) (w 0x14285803d0532 0xf944c5403d8036 0x1600d8005007a 0x6e196854b0dbd))) (q (q (w 0xb201eca4118f5 0x7b456140df8496 0x183c4cb40f58a96 0x11fc37941078c0a) (w 0x44e1a082da8217 0x16a090c83100b5 0x323c02d412598a6 0x4b625985be8257)) (q (w 0x203a098c26f00b5 0x28c3b041358c5a 0x4fe27983ec8277 0x10b200bc289002d) (w 0x34c02d41418cb6 0x260f3800881a7 0xc6a029c3b500a5 0x14041c441438c06)))) (q (q (q (w 0x53e15e802c8297 0xb20aac2bf0059 0xb0c0164161856e 0x5c6314802c82cf) (w 0xb20bac61b0059 0x188401641798c4e 0x236046802c82fb 0xb2048c0910059)) (q (w 0x21c01640938126 0x20e041802c810f 0xb203bc0770059 0x864016407f80fe) (w 0x60e110802c8303 0xb20c6c2050059 0x22c016418f8416 0x64611d802c8117))) (q (q (w 0xb20cac21f0059 0x914016419d848e 0x68e126802c8343 0xa62016c2490059) (w 0x60c2fd41a785fe 0x6c610383b88353 0x17ca0d9c18305f1 0xbe41b881b58302)) (q (w 0x1220dcc363036f 0x364c18e4049875e 0x24c0d141bf810e 0x55404180f08393) (w 0x1444d40a5814a 0x203414f41cb807e 0xe8418641cd90be 0x161401c41d3831e))))) (q (q (q (q (w 0x293463c84368073 0x756255857309de 0x17620ecc16701e1 0xc635680330062) (w 0xce078804f01d9 0x17a42f3828b0015 0x27445338653139e 0x13e31683250656)) (q (w 0x154c15a863f1559 0x1de438a87ed0efa 0x7ae043873c81db 0x4a60bd81290639) (w 0xd4136853d1165 0x1dcc094801d0e7a 0x316c4da89a106aa 0x29c0d840358a0a))) (q (q (w 0x59c0d080f10302 0x6c605382068253 0x68a0fccafb1125 0x2eac0ad8db90cbe) (w 0x51e1138601028e 0x22520fdc1b31135 0x7ea101c8a50236 0xc04449803b02c6)) (q (w 0xf320fdc6b305ba 0x8164e889bf0306 0xfac196806501d9 0x28e470486d902ca) (w 0x2dfc30782ff0ebe 0x81441a40ed8d8a 0xbfc307820b8d6a 0x51c2e082a8841b)))) (q (q (q (w 0x1ec18e41478c02 0x2cec0a3820a8423 0x51e17f84d7041a 0x141462d821102f5) (w 0xd44c2420d83d6 0x70c2918ce30a7e 0x14f40768acf038e 0xd641ab8b7f0ee6)) (q (w 0x16445858a15104e 0x30444e189bf13a2 0x20f4531896b0d8a 0x266441b8835107e) (w 0x256c4c886b5003e 0x51c1a7834111aa 0x7ec0ae800709ae 0x259408d8954806b))) (q (q (w 0x180c329890502c6 0x67201ac03501b6 0x48c18e40db831e 0x5dc5fd8d8901db) (w 0x30f47018cf8828f 0xec0d9419d85f2 0x71e03d817a8367 0xaa20fdc19505f1)) (q (w 0x49c18e42118a22 0xfc464a831c8433 0x18642e080b108be 0x40a058c3c318be) (w 0x33dc63d41038326 0x17040c7877a8327 0x9c0d7421b82ea 0x2c63d280b0843b))))))) (q (q (q (q (q (q (w 0x64a10fc4631c09 0x60c0df41938956 0x8961aa8a488443 0xbe417b84d50345) (w 0x8be66486ba845b 0x37420987670091 0x261c49d83af1076 0x1ad441a8053137e)) (q (w 0x263426b8345131e 0x27f45ee4049800a 0x263400f804912b2 0x263414c82ff000a) (w 0x180c4c54049800a 0x126002898d0092 0x53c0d186010415 0x1244c2818311ca))) (q (q (w 0x6fa029c005131a 0x26140c1805300f6 0x144c681a70092 0x14e04681728093) (w 0x3760c181751755 0x37a0d3c1711545 0x65403f820b845a 0x16f466485d4845b)) (q (w 0x2f0410f8da48463 0x29c0aa8280843f 0x21c18e4155831a 0x234687407b80f6) (w 0x8ce0248976810f 0x4a11cc2670c71 0xcc07780a9018e 0x12542478012818f)))) (q (q (q (w 0x2bc140423b818e 0xc7403d894e815f 0x1960328c26847b 0x1c2a120c60912b1) (w 0x168a122c14f02c2 0xb8c1e7424788ee 0x55632581548493 0xbb20e9c17903a5)) (q (w 0x150c50289c31682 0x237c0f388a48497 0x93e0bc85d2849b 0x68a129c16706e1) (w 0x59c0488253036a 0x59c04880ac836b 0xde40b085ce84bb 0x99e0bc825c84c3))) (q (q (w 0x118414084390931 0x2262135c0a701e2 0x884105426d8466 0x5d42e083870306) (w 0x121c59f89d48417 0x183c449426f8942 0xecc03042759142 0x9e608688bc80c3)) (q (w 0xc7213ec325178d 0xc7203bc0770106 0x88c0ed427f899e 0x5e40c780ac850b) (w 0x4dc18e42878116 0x3c413b8206826f 0x2340b3812904a6 0x252c46d8d9510fe))))) (q (q (q (q (w 0x285467189a90696 0x4d213bc6b5107e 0x1b141468aa71b1e 0x14bc67189710a86) (w 0x20fc4e18a1504ee 0x9de28e86b5106e 0x1a3c03d8c9b0341 0x73c07b81888343)) (q (w 0x2e61aa80b903a2 0x28544b8871d1181 0x9dc67186b5107e 0x3dc67188a081ef) (w 0x1c2cc841f0932 0xf2c0ca8dfe81ef 0x13ac23485fe8313 0x60c17b8a6b0d32))) (q (q (w 0x48c08141cf8792 0x98c051831d0966 0x3bc07880cd014e 0x2cc0468167018e) (w 0x20fc50a85a308e2 0x31e67188a10d6a 0x234065816701dd 0xf7c23880b311b6)) (q (w 0x228446085450afe 0x20fc50a8ce312e2 0x3dc00980c70d6a 0x94c05c80ee818f) (w 0x23344d0834b02ce 0x167c2a189651296 0x2cc4a3808d0ea6 0x166400984991866)))) (q (q (q (w 0x274442081c512ba 0x28545258961106a 0x2e60cf86b5107e 0x20d44e887690049) (w 0x940e7895a804b 0x25844ae84d70172 0xc2c0c540258d6a 0x3c404c81ab035e)) (q (w 0x251c046875302ce 0x9e41ef887108e2 0x3042cb80630afe 0x285452580251166) (w 0x20dc41f8759140a 0x258444986b51082 0x1c063895512ba 0xd8c0fd40258602))) (q (q (w 0x23405481d88133 0x28542d184710166 0x228405cc6b5107e 0x306180802519c6) (w 0x30418080b91125 0x1d043ed40b9804a 0x3c407780ab0192 0x2cc46d808d02ce)) (q (w 0x15fc1ef89a908e2 0x2284460854517da 0x20fc50a8ce312e2 0xc0405c80250d6a) (w 0x255465a88b2804b 0xa02012c0b9004a 0x3b40b940ab831a 0x8f205cc08d1a16)))))) (q (q (q (q (q (w 0x3060fd82f505ae 0x60c0ca80b910f1 0x7d4022831c8173 0x1160828123025e) (w 0x2e417b8d930341 0x53c1a388390f26 0x1acc0f4820704ca 0x150429a85330b32)) (q (w 0x1bec36686fd1016 0x20d44e880c106aa 0x196c2f182068173 0x1b3405c88db0c62) (w 0x3041aa86fb0dfa 0x9462e85410a6a 0x2e635a883513a2 0x1c05c83630181))) (q (q (w 0x166c02980b28173 0x281426b8023008a 0x20fc50a828d106e 0xdc2011c0b90d6a) (w 0xd2c022c03b048a 0x2292029c543114a 0x114190834b17a6 0x21c2011c02300a6)) (q (w 0xd1c4b281e902aa 0xd8c10380b7119a 0x9444980070182 0x59c0dc40238046) (w 0x8e1808022808b 0x25d4103834b00f9 0xd5429989b51016 0x21cc238808680a7)))) (q (q (q (w 0x233c0a781e90b36 0x3040298363040e 0x21e0c680ac80a7 0x274401280531129) (w 0x1ad441f8a15106a 0x1d02011c3010046 0x14e17c83710302 0x2304454820b1175)) (q (w 0x27445338545110a 0x26ea056c6b5106a 0xdc25f8149044a 0x2340b980f1020a) (w 0x20bc0b388a1006f 0x20d44e88837140a 0x20fc50a859b08e2 0x1d0469140b78d6a))) (q (q (w 0x53c05282a506e2 0xb540c0831d04c6 0x26f404c82f905ae 0x120405b847106c6) (w 0x20fc50a80ad0b36 0x29601280230d6a 0x7bc4388167006d 0x11c405288b31126)) (q (w 0x20dc50280ad0b36 0x20fc50a883513a2 0xde01280230d6a 0xbe434d818304bd) (w 0x229c1b189bd0132 0x5740f381ed0a36 0x942cc86b3006e 0xd8c02940378046))))) (q (q (q (q (w 0x270c53f897500a7 0x233c439883702ce 0x22d40f181ef0d6a 0x8e0128023006e) (w 0x8c13a820b069d 0x1a3c5f040238602 0x23944de83710d2a 0xa441b3402586c6)) (q (w 0x196c15581e0806f 0x26842c78a38814b 0x2de6bc893e815b 0x258a044c6950111) (w 0x30608380b98002 0x31e1be875d0325 0x32609986ad07f5 0x8ba065c30507f1))) (q (q (w 0x31c21340cd8d42 0x552076c03f09e2 0x11d43af40ef86a6 0x3de32983e31746) (w 0xb2081c4f701a1 0xc740ad818f1842 0x5d42e083870552 0xc72016c1830d4e)) (q (w 0x1dc230823b0146 0x3c40548012825f 0x4e03b870d025e 0x8a20aac4f9028d) (w 0x14cc1e880ed0e06 0x18145ce81cc8317 0x1b341ac81868327 0x2dec6bd8b45062e)))) (q (q (q (w 0x8ba0c3c65303ce 0x686381869f05fa 0x1c0c1a5869f0b89 0x22542a288850357) (w 0x62e0c585330342 0x8bc0d0c2fd1131 0x62e34f87030316 0x1b5c01e82c701d1)) (q (w 0x2dfc0f08079046a 0x1c9c4e188271126 0x218442c885d0eba 0x228432986c51c46) (w 0x1c44d889d114a 0x2b740c5803f05fa 0x1a8c07685c90956 0xf9a01ec53309e2))) (q (q (w 0x2abc4ac806f013a 0x181c711885b0eba 0x22644c281011316 0x13c40c5803f007a) (w 0x34429983d1071e 0x150c4b8403d89e2 0xd8c0f9406f9352 0x26642a1896a80f3)) (q (w 0x3a652f8894813b 0xa9c0b380bf062d 0x18140c388df0372 0x194c068841d0902) (w 0x2fc022824c81db 0x2fe00581cc808b 0x15c4ba854101d9 0x3b6074803f013a)))))))) (q (q (q (q (q (q (w 0x2dec15381b9119d 0x10bc24086050186 0x209c068803f09ae 0x1b142a18e2310ba) (w 0xfc04e805701da 0xcca02bc0e900de 0xbf402b40c3829e 0x3641f4405781d2)) (q (w 0x11d41d68459056a 0x3dc38a8a390efa 0x216c557885d0ca6 0x6f206cc6051c46) (w 0x29c03b81bb01f6 0x94c103818d04d6 0xab45d140e982ce 0x17cc0748877090a))) (q (q (w 0x3b64ac898b0506 0x17a405d83b31a59 0x7f41188ca90bce 0xc9470b82e50c7a) (w 0x181407680d90592 0x14cc350816d12b2 0x14ec329893b130e 0x1c9c2a888b90a9a)) (q (w 0x2dfc42d880910c2 0x261471188591386 0x3664c586c5007e 0x362076c285032d) (w 0x25a4080856905fa 0x62c01e80571132 0x2e2c63480c6807b 0xf416e405789de)))) (q (q (q (w 0x26406582e8818f 0x60c6c940cb86c6 0xd5456c40d9805a 0x269c00a81fb005a) (w 0x60c0608c76802b 0x9fc1c18d93071e 0x1fc44e88015060a 0x2a6c46e81f10332)) (q (w 0x120407480cb1102 0xd2c299800112c6 0x1f200ac98d134e 0xb540c082630e82) (w 0xd8c4de82f90d2a 0x61a065c533005b 0x237406c89970182 0x258c4d384810196))) (q (q (w 0x26342a486d50002 0x228c06380151186 0x209c1ed4015807a 0x63c3fb82a70216) (w 0x121c66582870742 0x6d40fd888105d2 0xb446e86a70696 0x269c06c89970ca6)) (q (w 0x3bc49340c782f2 0x31c1aa82071af6 0x41c0c340c792c6 0x79c32980c70902) (w 0xb406c88dd132e 0x150445186d50a66 0x544b985451186 0xb7401e898d134e))))) (q (q (q (q (w 0xe1c13f4015807a 0x60c6c981750b82 0x79c2438af5132e 0x1e411f88dd1102) (w 0x230c2a189730a66 0x26ac4d386c50a96 0x228c00a870905ba 0x382a00ac03d131a)) (q (w 0x9a201ec47313f2 0x28e47a80a30106 0x25ca063cb5d09d5 0x26ac46185511826) (w 0x129a065c0150b6e 0x14cc077c5810b0a 0x16dc4d5855112e6 0x32e00a88c30196))) (q (q (w 0x20e0c780830251 0xba464284e1040d 0x59c20f8189025e 0x7ec0d8803281ef) (w 0x53c038403382ce 0x63c1d082870bae 0x287c2da8da5063a 0x1c64b184f502f2)) (q (w 0x6e41b1814f0821 0xc7447f80da81f7 0xe1c6c985f90792 0x36e2e081830352) (w 0xdac1b681911a69 0x1e441748d93040e 0xe6c3ba840d0116 0xd8c07d80ec8217)))) (q (q (q (w 0x147c3a340ed937a 0x45c05d814d02de 0x2ec1d681928177 0x267c4408a9b03ca) (w 0x2ee4cb83d7129a 0x20c00985b10f6d 0x121405d40118022 0x4411f40bb9102)) (q (w 0x26ac00e80bb02ce 0x1eba008c9a70b6e 0x2ec1ca80650a3e 0x19608389971102) (w 0xc72033c39500cd 0xce01980f7025a 0x8fc2d88d730e19 0x26ac00880650066))) (q (q (w 0x304c4b989a70b6e 0x461eb80ed11ba 0x1c2019c17501b5 0x16dc29980330022) (w 0x12cc14e80f08023 0x4c38680a90b4e 0xf5c0328167047e 0x16044d385b71356)) (q (w 0x25cc2c388dd0072 0x42a009c53301de 0x13d424581790922 0xe4019801312c6) (w 0x5445180cb0022 0x53c103401185ba 0x40c00840138e32 0x4600a809b002a)))))) (q (q (q (w 0xfec46381c70431 0x25cc3a184ab18e2 0xc7200ac15d09ae 0xfec46381271b12) (w 0x25cc3a184ab18e2 0x440ae853309ae 0x2a440af40659356 0xd8c4de82f90d2a)) (q (w 0x1942a288c30696 0x1c64c685331356 0x4426b802f14a9 0x51c032807111ba) (w 0x263403285451186 0x5dc00840658022 0x230c25580c880e3 0x1942a1854b12e6))) (q (w 0x57429984d7131a 0x7ac10c40658022 0x33a2054c4f9038e 0x25cc2a888c3038e) (w 0x26ac27c80710152 0x26c00880650b6e 0x46008800500ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136353737678968),(1,1135043459835043960),(2,2039961),(3,548888),(4,37783101264014817846616089),(5,32039153918680209994088487),(6,12987070839973862875209),(7,7464813136390581461053062255345711),(8,118205553811509),(9,140750307434536),(10,626472621396754276580569284648),(11,14094924818162213330991),(12,123709488275657),(13,14020088505352818434077),(15,66527433515093),(16,1139528367697166352),(17,64987585124560023427915816),(18,1139537714083233951),(20,14610330271413866733609),(21,117658012811350),(22,139102986166312),(23,74959046060272253382598687),(24,8560280159230396276869),(25,15503908904),(26,7379409264752982679605),(27,4095654600562530680862),(28,9150598493086072537208),(29,12819038232),(30,4501469478078365900832),(31,2040039),(32,9187487417152737828937),(33,4612194981816639914016),(34,76168119597976102396821537),(35,954848893110493205),(36,123155570753623),(39,68623930863404134341929165638966091816),(40,14295834777),(41,139100033376296),(42,15973802024),(43,626464158731540552630691627061),(44,972894630990553235),(45,8322211925),(48,99136086636484343516962823),(49,12987016787981905403921),(51,99135754514016877603397637),(55,1135023661846896733),(57,139104932773974),(58,4612194981816639914057),(59,80274080735272),(60,17181171869),(61,84122438541352),(62,1139548159443697837),(63,110510113611816),(64,9298194951023394431063),(65,936835043887718440),(66,9187383838208793575448),(67,1044931882184146984),(68,1139540462862303411),(69,110510113595432),(70,84122371432488),(71,563003285842821180),(72,110510650499112),(73,110511187370024),(74,4058720595963195686932),(75,8117526769664288407684),(76,10671415336),(77,1843241),(78,9298194957618987671645),(79,917576),(81,66498779107938667024392232),(82,13577312598339336134697),(85,8707709976289488240680),(86,63473172379736678123431753461499527199),(87,71334187369106840803901597),(88,1040450275608436889),(89,109960827248721),(90,4612235519711247040572),(91,1035937873041948739),(92,136353737015368),(94,1360031),(95,71115989949252936039212695655826128935),(96,9150621005580275163241),(97,8191151601529268707368),(98,8781505959783715446919),(99,8191322758108398477447),(102,17181909032),(103,3023121),(104,16711876648),(105,32040113279997874037760032),(106,136352931709012),(107,9298258019017209553092),(108,139103724822568),(109,127558852730920),(110,15503769640),(111,1044926384022028328),(113,1035937875927687196),(114,563003283292266521),(115,1711436583582212125),(116,67707963366634956090646568),(117,4612194978516494098461),(119,1013432526470570197),(121,8486475169637701583001),(122,37783433305404295186980889),(124,563003283292291101),(126,8523382169133892935827),(127,3579082729298824790038),(128,138555176222816),(131,1117019159009239113),(132,4612235510913945960508),(136,57126357077187554412101652),(137,1139537163924963430),(138,1013427578130604118),(141,139102516093015),(144,3763572688035064102965),(146,391859900852183065),(149,1585320400987529248),(152,4169401057656674099225),(154,33853944744784538091667500),(155,959350843269857414),(156,1711436586065436741),(157,66801010639403517983391877),(159,1040449725718012017),(160,37783101327077308130410554),(161,8121098343),(162,954848893111279669),(163,118761685491865),(164,7822122130718134927413),(165,574472188423296540108492308533),(166,14647012049144898576388),(167,11879686184),(170,123709487816857),(173,127558852419759),(176,11879702568),(177,62129319895113),(178,14021110831815758454861),(179,11879456808),(180,122060287959199),(181,111225787599515054718165033),(182,16711868617),(184,136904835670056),(186,15638257704),(188,15638011944),(190,128108608430120),(192,11745419304),(193,15503515688),(194,2150128559605231334346751075393563),(199,11074052136),(200,91820295004200),(202,11208286248),(204,1585320400517324825),(205,119858781192347),(206,1035946675981058238),(208,1008889885857587241),(209,1044931881714384936),(210,15089733919008555704326),(211,136903493492776),(213,139104932823197),(217,127003793883160),(218,8560194578190475337768),(219,104465417084968),(220,96767694839848),(223,747681659978039336),(224,37783396443450692686331935),(227,118757524561960),(228,8560194570494497988648),(229,16710942744),(230,1927602769901707334),(233,9298064318047703834664),(234,76473708644076886600949880),(235,113812205461658),(249,17181425821),(250,841831266642862133021270769670),(251,61146779990770191806619566153929130000),(252,7379409281793667956759),(253,12751790120),(255,1860048775491149862),(256,8301998720047989596184),(257,5608368711287790272536),(258,227064653996072),(259,1564844),(260,121510330744989),(261,127008022667304),(262,123709353566248),(263,1044942877569163397),(264,127558852821158),(265,1360499282686944411852247501555254627112681513),(267,1324083581899038726),(269,127007888285736),(270,703177750153868048357413519365),(271,8486475169636828897427),(272,1040415635757121576),(273,126457260597391),(278,127556838809640),(281,123159664861280),(283,1099002567047127213),(284,13577312602188096708653),(287,17181155473),(288,8265042131474853978208),(289,14094960856855441358926),(290,1450024),(291,1585329197751590944),(292,12544222867120810598453),(293,15385147560759206051860),(295,9003074081740625051688),(296,14647097636781151133702),(297,104466222293032),(298,117658012614742),(299,37480611392548597035008028),(302,1044945625475588136),(304,140750240325672),(307,110511925633064),(310,123159664394264),(311,378850759668594321916659671057),(314,900803496478842904),(317,14430052505),(318,1711436584052023349),(323,110512730841128),(326,1585320401323024457),(332,52),(333,1481734860644581396),(335,14094924823110083207238),(336,37782510914157413711216669),(340,1044962122310992038),(343,9187469457737461080260),(348,138552828133500),(349,274853821697529830814421303340),(360,15503556767),(364,8486515701484524347494),(366,136349642825769),(368,1589832797848920102),(372,12751782020),(385,954848891298914397),(390,76170886807767536089759877),(393,4612122917624860950560),(398,9798992004),(403,4464621025926817505309),(413,12013584516),(415,9335178530960543432861),(416,1139537163924217958),(422,4612122917624860639254),(423,126457259958377),(434,12819202207),(435,3910993502291873857566),(460,3136266277243238670357),(465,136903425425432),(469,31435650370187261385113608),(472,4612194978517433884692),(487,1531277205459083284),(490,1035945575865442438),(521,15053020595190753755202),(524,25636610095),(525,118761551274137),(528,14094852772111974023247),(529,37782326446705681499455508),(532,69521536635570077278822537),(548,1044962122311213191),(552,139103053717710),(554,140749300818077),(557,123709689569481),(573,15938549880221713530900),(581,77380403053824954267312248),(585,1139547059529613432),(589,73752592545788292178264270),(600,4612194981816639914064),(602,487340843912779498238352547004538767441926),(606,11678351519),(614,279808000370424893023302664236),(616,990910679572750469),(622,684608721716158485),(625,4612194981816639594525),(655,227057540669543),(660,3579060206902842753046),(661,14648255073431599628292),(662,2040033),(668,210014103265311),(670,14648255073431599702020),(679,9298258019017209512132),(688,65804249997893968256935446047940362281),(692,8264825944947502260245),(693,8302034751047589240989),(694,702645110458195989),(700,4501514517373711433798),(701,1135030266232471708),(712,1860048774350102601),(725,1139537709519003701),(731,2072801),(742,120411020517535),(744,1040455223410417817),(747,129757942939812),(752,1860043827621584969),(757,13577348635934797389872),(761,12685000861),(778,4464621029776718815249),(789,102767402575371550436532244),(794,1035911485299957784),(795,13577312605488242360365),(807,138554371571884),(816,123709756711113),(887,12101951383607364100113),(907,1823994134176776196),(908,17181311133),(913,188022327517254),(919,104466222629009),(928,16980091054),(929,139104663568468),(934,2109568691251538281200733216997384),(935,3547417),(938,240188175866838092727716053004),(940,3547421),(942,120960709206217),(947,3350823),(953,1783483730447679532),(954,8560262142083443753095),(955,1540287703248216071),(962,4169432582853663203336),(965,563016480787718217),(968,74960817064825511073480744),(969,1135043460573135024),(970,462804790350056340991316879557594156417028),(986,1121523864792170580),(988,126457259827241),(992,118207835963539),(999,1859774),(1006,9445872460014408704024),(1015,963850593599782998),(1028,3449191),(1029,3129595),(1036,3006791),(1041,3121521),(1043,3481969),(1049,118761685328007),(1076,37783101264009320020279328),(1086,34155954870289455863037974),(1111,16711753881),(1112,8486470664937689784454),(1132,1697980211801153632),(1138,1892524),(1149,227057339342951),(1151,16040706225),(1176,99136086640987943144554504),(1182,13208422760010325221414),(1187,123314603042287727034376258),(1193,1116994974048518160),(1220,1153060609204125884),(1225,1860113650837807126),(1232,25636069407),(1234,574473699433001609407595872390),(1242,25636610110),(1243,188022327517206),(1246,1458335),(1247,3383639),(1249,3416445),(1252,4612235516962065317920),(1255,1720443784716410942),(1256,3383679),(1259,9335169515514951745656),(1260,37783101313563761341857872),(1265,977365239832674376),(1274,13577312602188096593959),(1275,3137889),(1282,3416405),(1285,1049422284114690072),(1290,3514721),(1292,3449173),(1295,999917878962102407),(1300,4612100397427566542870),(1308,262470492037476332793191841836),(1320,188024743452694),(1324,127006345232529),(1331,3383655),(1335,1819512527466643500),(1339,1720563079982858262),(1343,1711436584387518493),(1357,9150485859658302169097),(1358,3579060207452397240342),(1359,9150589481488032718968),(1361,136904768659657),(1362,9002970490152766570589),(1364,3449175),(1365,3137879),(1367,3449161),(1368,31435650392705809278074888),(1377,37783433305410893599178784),(1383,188022595969046),(1385,549492487027671072),(1391,3514711),(1401,37782916796576829731733536),(1407,25636085819),(1409,12987016787981905764384),(1410,4612235510914415558688),(1413,3514697),(1415,1585329197751205905),(1421,414379000178720788),(1423,520014597520597047658109285994239885746207),(1425,227056735289447),(1444,127006210777233),(1455,8486204919017993150497),(1461,117108659953811),(1463,12987070831176964505632),(1469,36876406926330941489274905),(1470,13208364209916567248966),(1471,14020088513050473570349),(1482,210014909112423),(1484,83569326497816),(1488,4612068869479717904409),(1489,4612194985665400274992),(1495,8117414164280441471121),(1518,118760745934888),(1526,4612231011162609066013),(1533,14496768133),(1537,127006345150639),(1538,16980582616),(1544,68727597760574),(1545,123709958054101),(1548,1035945576267300947),(1549,963880278937100359),(1566,1728702),(1579,56826646978078644729682147108987281412),(1591,210014103388219),(1592,977398225181523992),(1595,31435650338658765123092488),(1603,563003285909766176),(1608,1040450275608510599),(1612,3579082728200118468628),(1617,549499634189041696),(1618,25636610158),(1620,13208377720165357969481),(1629,1585329197751697481),(1636,16712015912),(1637,1585329197751197713),(1645,4612122914324044054557),(1646,121504423985212),(1653,17181409439),(1667,279807698175895011507852148768),(1683,16711852233),(1694,118761685926095),(1699,32038674249289998237229062),(1700,1585320401322631193),(1709,1585329197751148561),(1723,7379206592873072615491),(1732,118761685459079),(1737,1360019),(1738,1585320400047562769),(1739,69823399128548118870745222),(1744,12027736547755672788998),(1746,122060287959187),(1751,954848886466486293),(1777,1540278906819698713),(1782,963883583378350217),(1788,117108525703304),(1797,210014909030479),(1802,15089828501747556081668),(1809,210015110439015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514247 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x268449e800b053d 0x18dc01688dd16f6 0x299c4e88827002e 0x194c68387f10fee) (w 0x3044b184811606 0x269c4cf801100ae 0x228c461899703da 0x15e32980948017)) (q (w 0x43c0f689a70022 0x1964b988a3131a 0x265c461898d0016 0x3c51c400b8066) (w 0x299c4138ca9099a 0x19ec36386c90c82 0x2b0c57987f10fee 0x258c2408b0310d2))) (q (q (w 0x1d74007c94d133e 0x7b400889730182 0x336c4d3832d132e 0x7b4019800b1356) (w 0x2e45188c3131a 0x2dec4d080bf1279 0x88c0ee40718ca6 0x26f42c684eb0336)) (q (w 0x18dc03888dd06c6 0x299c4e88827002e 0x341c3f887f7142a 0x267c4b184811606) (w 0x265c32988c303da 0x5c2778d3c802f 0x12ac060855d08a2 0x265c03289a70022)))) (q (q (q (w 0x2c461898d1146 0x4007401781b2 0x7b400889970182 0x15ec4d58033065a) (w 0x228c461800b002e 0x351a005c9a7131a 0x268431b83b313ea 0x30432981cd03fe)) (q (w 0x2744240899f132e 0x1fdc50a882701b2 0xb446e8d490fe2 0x442b981d512c6) (w 0x12f2007c9a7131a 0x5e0dc814f02c2 0x2744016cb95132d 0x32643f880330cfa))) (q (q (w 0x45c4d380111a92 0x25cc00b88dd03ce 0x2c4c688a3001e 0x269c0088042801f) (w 0x265c00b88dd03ce 0x2c00789ab0066 0x1dca005c98d1146 0x1e52007c3250656)) (q (w 0xe4409a4065940a 0x12fc26286d90946 0x2a038ca051386 0xcc016400b85ba) (w 0x1b1436e884713a2 0x26ac19689a70022 0xb6461800b0b6e 0x179c65483b303e9))))) (q (q (q (q (w 0x304a054ca671432 0xb4005856701de 0xe5414d80668177 0x1b64340804e80cf) (w 0x1d1c50289c3097e 0x1d3c23d86c50e92 0x2fe47d8846809f 0xab433b80cf01c1)) (q (w 0x534398800f0142 0x794242816f00ce 0x25344cf88811536 0x2aa007c11712c6) (w 0x59c1298207014e 0x18f431f800f00cf 0x2dfc36e86d90642 0x41c329804f017e))) (q (q (w 0x5c01988dd132e 0x16dc4d580110d8a 0xb40cf89a70016 0x2ec4b9811712c6) (w 0x31c6cb400f9146 0x12d425f402d83b6 0x216442d8a051012 0xb74007404f9c46)) (q (w 0x2862c38168801f 0xa1c2eb820f0c9d 0xc741d0818f02f2 0x13d42b58a1f1b4a) (w 0x18f40c880ae8157 0x63c18640af840e 0x2fe04581d28177 0x5e405f822d0639)))) (q (q (q (w 0x1d640d6817f0f82 0xcb407381df10a6 0x26ac00888c3028a 0x644b981170b6e) (w 0x13d405088dd1146 0xdac05740198016 0xba436c8d9306da 0x216404589c30f22)) (q (w 0x2e541cd840d0eea 0x2ac4cb80390b52 0x6424581790066 0x16dc4d580110d8a) (w 0x2c00784f5134e 0x12ac69e400b85ba 0x114426b815d18e2 0x3e0058973002a))) (q (q (w 0xbc46e824500a5 0x3e4b1800f0016 0x34f42e684510935 0x3f418e40158956) (w 0x1394228859309a2 0x31c42558c911a7a 0x5445884d702ba 0x25cc63887431b12)) (q (w 0x5626b800b02ba 0xb411b843d153d 0xd2403e8a5906e2 0x1f3c35388e5044e) (w 0x664de869506c6 0x265c019c2e10b35 0x30f417c82150032 0x4401788dd06c6)))))) (q (q (q (q (q (w 0x258c30984810016 0x3c4d3898d002a 0x5dc093807a801f 0x31c4079401582f6) (w 0x4fc00cc4d702ba 0x344b940398016 0x29fc4288a150072 0x258c4c689ab1186)) (q (w 0x2f72006c9a7001e 0x9ec005400f89fa 0x2c27e80b08073 0x3601c800c80a7) (w 0x672043c179010d 0x211c4e889cf06aa 0x444cb86c50dba 0x2c2db89ab09f2))) (q (q (w 0xbc10689728143 0x269c05085d111ba 0x16dc4d5832d12c6 0x230c006809b0016) (w 0xd941ba400d8072 0x2ae1a5872e8143 0xd8c17c82150065 0x258c24086050022)) (q (w 0xce4d3898d132e 0x2374017801912e5 0x664b1800b0066 0x1ea019c07b02e5) (w 0x2be0bd81770246 0x2c670589f70519 0x2c0aa80390031 0x15d454f4019801a)))) (q (q (q (w 0xd1c01280ab005a 0x30f438482d504b2 0x1e41b189bd05a2 0xbc46e800d0032) (w 0x258c00584f312e6 0x96006800b028e 0x9400681550015 0x332005c01900a6)) (q (w 0x53c050400d8e06 0x79c04a401988aa 0x36006800a804b 0x22d2016c32d01e9) (w 0x2dec467802d002e 0x25544ba84810d8a 0xb644a896b12e2 0x2d7c45d82a11331))) (q (q (w 0x7b425888c4805f 0xfc240802f00ae 0x7f450c862a8073 0x108c31e884d1992) (w 0x229419689d914fe 0xbc3028039110a 0x2c01f80110902 0x1b140f68ca2805f)) (q (w 0x256c4b288b30ca6 0xfc008802f1126 0x3944d4402f8016 0x11c01788a11182) (w 0x2c01f84f1005a 0x128c0a08024805f 0x5c25f86d911aa 0x1fcc1928a051386))))) (q (q (q (q (w 0x45c2408b031586 0x5c46a40398d8a 0xfc4cc803903ce 0x15c25880448073) (w 0xe624081170072 0xe444d84b11149 0x13c40168481016e 0x5c4664039807e)) (q (w 0x256c08b8653004a 0x13c401680391126 0xcac0384039807e 0x1165b78ac30fe6) (w 0x11e0f3801711b5 0x3264192832b0575 0x5c46d8c87004a 0x2c4023804508f2))) (q (q (w 0x27c26e89a90d8a 0xe445089951292 0xfc008802d005e 0xb6006800b09e2) (w 0x211c42686810151 0x45c19680e71742 0x1d32017c6050ca6 0x13c1d9815100be)) (q (w 0xbc45c801711a6 0xe63028117130e 0x21da022c6c50169 0x5c46981e500ce) (w 0x18144ec863d0072 0xc844c3802f1172 0xf645be4017808a 0x281440484c5097e)))) (q (q (q (w 0xd544e7885910b6 0x5c242887704a6 0x194c30280450642 0x26144c5898f022e) (w 0xb444c895912d2 0x13dc278803f0022 0x2252006c00d0016 0x1c0c3ee401785fa)) (q (w 0x226c3298017012a 0x31bc014402d807e 0x1841bb825106aa 0x1fd415389d1155e) (w 0x12042d28d070fe2 0xd2c3ee8653113a 0x1ee4016856d0e06 0x120405b84f1002e))) (q (q (w 0x5e01f82fd1136 0xa645280751135 0x5e01f82fd002e 0x5e00b82fd1125) (w 0x68400b82fd1141 0x2c008800d09ee 0x34068800a801b 0x22846028028802f)) (q (w 0xfc008801705fa 0x5a006c00d0016 0x34449801185fa 0x4e0098260801b) (w 0x5c00680111731 0x2c0b6800b000a 0x5d40c182108017 0x58c4cb400d8b82))))))) (q (q (q (q (q (q (w 0x258c4c0800d0023 0x4200bc9a70016 0x4600589810b56 0x84a014c2dd002d) (w 0xb636285370a8e 0x2c4d580010925 0x17cc0618370805f 0xed42bc403986c6)) (q (w 0x169c2d48402808b 0xd8c17c81810072 0x13046f1838f11ba 0x216c1d48a051552) (w 0x4c711857910b2 0x12842a8898d1186 0x5e44b981170262 0x1b5400589810006))) (q (q (w 0xcea01cc8a30d8a 0xd840b08c03050e 0x5f42e084490552 0xe44cb80478306) (w 0xa64d38029005e 0x12846f18aab1c45 0xa616e80288073 0x2e2027c6d50005)) (q (w 0x2c4d584930022 0xb740064011934e 0x58c4b14053932e 0x1f3202bc00b1302) (w 0x128402fc4bf0a3e 0x228c0018973022e 0x4402980570daa 0x269c00589810052)))) (q (q (q (w 0x46027802e8007 0x265c2d182050fe1 0x26044d3848102c6 0x8da014c9630016) (w 0x1f3c1b888810dde 0x258c4d38b4911ca 0x14ac00e82e8809f 0x13c46e89a10ac2)) (q (w 0x89c11583550e82 0x25344c98acf14ee 0x16c4d58743133e 0x27444df8963134e) (w 0x1fd43fb8aaf104e 0x21f42d189970fe2 0x2c4c085290052 0xa64d389630902))) (q (q (w 0x254c19f81ef1185 0xd2434a837104e6 0x239411382f504b6 0xd8c17c8163132e) (w 0x2c4d584931302 0x13e0148963134e 0x58c05388e5132d 0x4cc1a58573037a)) (q (w 0x78c0f488c31102 0x258c014804f11ba 0x26ac24989810006 0x124c00089a70016) (w 0x17ca014c00b1356 0x6622a801902c2 0x1c2407580131185 0x269c4b185990daa))))) (q (q (q (q (w 0x294436e404f8052 0x1fcc3f889c3137e 0x99c44040539976 0x108c3f981fd00c6) (w 0x25cc2a1811d0496 0x8fc44040578002 0x269c2cc870904de 0x15c461898112e6)) (q (w 0x24c00089730a86 0x1b5400589a7009e 0x5aa027c0030052 0x2b202bcb7f1046) (w 0x332c32d87f113a2 0x237415388811746 0x151c03c8719047e 0x14c04780571186))) (q (q (w 0x253438486c501d6 0x2c4c086d5133e 0x258c30984810b32 0x13e0278029134e) (w 0x260406a85431451 0x106c46140538016 0x150c2a5897313c6 0xa4029804e80af)) (q (w 0x13e66e81bc8053 0x25cc0b981050761 0x24c00589810002 0x5c4d3802f0006) (w 0x230c0998bae80a7 0x36542d1888103c6 0x217c1b18a1511ba 0x1f4044880b05ea)))) (q (q (q (w 0x124c24083490c96 0x58c4cb88e50006 0x258c4d3800b1302 0xbd40cd81d680c3) (w 0x874558406786c6 0x29bc38b80690232 0x55c0ac81e31342 0x209c052806711ba)) (q (w 0x1fc43fb875913a2 0x15cc65d88c30ffa 0x18429989d70aba 0x58c4cb88e504ca) (w 0x12044c0899f129a 0x124c4b189a70c26 0x14c01489ab0016 0xd54138804e80a7))) (q (q (w 0x4cc0f983470e32 0x265c461897311ca 0x1b140b180eb0212 0x26042cc80030e12) (w 0x258c4d384810016 0xe62027c0530daa 0x34c1e787230386 0x28644da801112e6)) (q (w 0x211c42689bf13a2 0xbc36280570dba 0x2c4c0899f129a 0x13c1eb80290006) (w 0xa636b802c8023 0xb64d5853300c1 0xe4c01381850ea9 0x14f403481191562)))))) (q (q (q (q (q (w 0x157403388dd03c6 0x95c0cf806113ae 0x2bfc05282390ee6 0x26fc4e88591104e) (w 0xb465d87f10fee 0x267c4a689ab0926 0x5c30984810022 0x258c0058981134e)) (q (w 0x1e140148ad2804f 0xdd403681e906aa 0x8fc675888111ba 0xc9419587091186) (w 0x9c36a86c5065a 0x267c4a689a70c26 0x16644b180110642 0x400b800b1302))) (q (q (w 0x600589ab0926 0x1664013c70900f1 0x419688c30daa 0x4cc0de40298022) (w 0x4ac2d089730a66 0x26d4138885f142a 0xd54103848703d2 0x1e4c11f83751102)) (q (w 0x269c19085990e12 0xa446e800b1302 0x419688c30daa 0x4da000c0030022) (w 0x2dac0194011824e 0x143c0bd40298266 0x5c0498001131a 0x44c6809b0006)))) (q (q (q (w 0xcb42a58ac28003 0x21e40b188708007 0x224a00bc87510fe 0xbe450802d82c6) (w 0x25fc45b80eb12ad 0x13e17e80cc8067 0xfc027802f1135 0xcc07c80e2809f)) (q (w 0xce000803f0016 0x22dc4ab84810005 0xe4c186c512fe 0xfc01980811351) (w 0xce00580030002 0x2c0398703009d 0x7b4001404f8002 0xca001c8b7112e))) (q (q (w 0xbc5af4033809e 0xc071803303da 0x13c000803f0016 0x256402089768007) (w 0x400580031316 0x25fa001c001000a 0x260c01f897909c6 0xbe000800b00e6)) (q (w 0x1ed2019c0051139 0xbf4020c171034e 0x212027c00100b6 0x402d804f07ae) (w 0x3e4017c02f0006 0x27c27181ca809f 0x4017804f03da 0x3012017c00307ae))))) (q (q (q (q (w 0x231445a804f8a0e 0xc0c021405380b6 0x14c01f88bb034e 0x221202bc8c105fa) (w 0xc0008057115e 0x15e017800b116e 0x36bc1b881fd0221 0x59c12e8303116a)) (q (w 0x144428171034e 0x2194029836305fa 0x22140f381f1114e 0xbc45b8057000a) (w 0xbe00180010016 0x16c080804f12d1 0x69c0928968809f 0x22e4027832d05fa))) (q (q (w 0xc017826d12ee 0x2001c0010016 0x16dc080402f8a5a 0x140c068404f8b32) (w 0xbc00140538002 0xae01588968007 0x260a017c0051141 0x1c0c4c4405780e6)) (q (w 0x2664030c34b0ae6 0x15a033c6a3007e 0x1844b2406982c6 0xc03386a300d2) (w 0x16c020800b0002 0x186005800100ae 0x79c43e804112a9 0x1c0c00c88cf02a6)))) (q (q (q (w 0x25d408989690746 0x16c001803f00c2 0x66005800100ae 0x400c82fd0395) (w 0xb417e80188083 0x402b80050082 0xb60008d270016 0x8fc3f88d5b0041)) (q (w 0x44c30387031646 0x25d44b483a3007e 0x16c0018019005a 0x66005800100ae) (w 0x26a44b885730355 0x15c02d80030032 0x35a00cc00b0002 0xe7420682af0d2e))) (q (q (w 0x62016c5070d46 0x153a00cc001009e 0x15c426380418f9e 0xc4186404f8daa) (w 0xc609e818f074a 0x13c01881fb0fdd 0x344664836316d6 0xc3628b7b11a2)) (q (w 0x25e435180190daa 0x12040058001007e 0x25dc0d3800b12ae 0xc72027c0010016) (w 0x2c7a02bcb6b0132 0x1fcc3f889c313a2 0x79c0048199069a 0x9f2004c6c502a6)))))))) (q (q (q (q (q (q (w 0x26d41b38c570a6e 0x27445bf81390832 0x1fcc3f889c3137e 0x1ac58783ab18ee) (w 0x120400486c503e2 0x28c03b813a80c3 0x19a44e4406782ce 0x27440188ca50a66)) (q (w 0x2c3c03087f10c02 0x74033801703e2 0x2446a8b6b00ae 0x26444c2895b0902) (w 0x401f800b127e 0x1b1402786d50006 0x1740d140098032 0x69410a816f1992))) (q (q (w 0x91c34084130bd2 0x233426d8acf03ce 0x20246bb815d03f2 0x21644e181650eee) (w 0x2aa442f8a150d8a 0x3294430874f10b6 0x5e0b1895d0ca6 0xc65b5806700ad)) (q (w 0x19bc36d832101d1 0x79c02181990a66 0x59c01888cd002e 0x270c50a8d5b10e2) (w 0x58c652885910be 0x256200bc6530d8a 0x4004801702c6 0x69c00c804f0006)))) (q (q (q (w 0x1fc18e40098002 0xf0410440178116 0x5c0168409134a 0x5c401f839d00b2) (w 0xcec17940178a0e 0x20c2f98181018a 0x26d4328835504a6 0x2b7c0b3885f194a)) (q (w 0x2a7426f84710166 0x236c00e8056805b 0x104c01681531c2a 0x258418986c5007a) (w 0xb62a389491336 0x54c192832b006d 0x3fc5828ad31946 0x26544cd86c5005a))) (q (q (w 0xc443f402d807e 0xb40f381f111b6 0x265400c80031836 0x2c4bf8001007e) (w 0x2c00b80091316 0x6436a80030002 0x58c44d400985fa 0x144494017807e)) (q (w 0xc60688000805b 0x2401580171125 0x400280010016 0xf5c5058aa2802f) (w 0x5c0048001000a 0x160048001005e 0x26c002400980a6 0x145c01840058012))))) (q (q (q (q (w 0x26002800b02ba 0xac01681630395 0x40058009002f 0x4005801705fa) (w 0x21d40f880948013 0x944688363036a 0xc0b885430ca6 0x45c01f89790032)) (q (w 0x4005800512ce 0x24005897705fa 0xfc098896a802f 0x6d40438206804b) (w 0x356c43981670122 0x1b145ca885f142a 0x4098802502e2 0x6400480050006))) (q (q (w 0xcea012c2fd002e 0x385400e89bd045a 0xed4554841309b6 0x14ec711857910b6) (w 0x12844c3893b0a9a 0xe446986c502e2 0x261402f803f130a 0x12840ae8569007e)) (q (w 0x5c012896905fa 0x2400280190002 0x11f41db8064802f 0x47c258857910b2) (w 0xec40228ca5021a 0x150c25086c50ca6 0x141d180330396 0xf5c003800b0056)))) (q (q (q (w 0x5c13680010032 0x2c6a004c0090016 0x27c01783af022e 0x25fc000803f132a) (w 0x262c03789710016 0x2400280190daa 0x1c1c0098002800b 0x12000c0050002)) (q (w 0xf52000c0010136 0x2001c4030eea 0x226c0d980058602 0x1ad441a8b23000a) (w 0xf5c00282751142 0x2600082ff0002 0x260a005c3411331 0x8c4bc40138b6e))) (q (q (w 0x25da00bc001130a 0x86c04b40138026 0x76004809e8033 0x2082012c17d01b5) (w 0x18f410a85eb03fe 0xa1c2eb80df054e 0x18d40bc83a1031e 0xba404580251136)) (q (w 0x225c00e803b03f6 0x2400288930002 0x1dd400c814a803b 0x1ab42a7845b0ac6) (w 0x14042e0839d0cc2 0x7426b82010236 0x14449817d0002 0x4f405d40198012)))))) (q (q (q (q (q (w 0x185444380570116 0x80a012c1b510c6 0x1054020402b80b6 0x1984356845b0006) (w 0x140400c8179073a 0x2444988990402 0xac01d86d509ae 0xe0008005003a)) (q (w 0x2444980470c69 0x93a00cc001000a 0x221400d863d0f9e 0xe7441b89c30076) (w 0xac35680091126 0x7c44a80030d6a 0x1400e80010032 0xec36a80248037))) (q (q (w 0xc015839d02f2 0x6400f88951142 0x14449801d0002 0x417f801b0012) (w 0x5ea002c2550007 0xa004cd890442 0x13e40044019815e 0x522004c0050006)) (q (w 0x9ec0bd8bfb0852 0x13e400c820d02ee 0x1600280090006 0x14119820b1309) (w 0x56c0d140058006 0x37415484651bda 0x17040ba818300aa 0x5600a80028013)))) (q (q (q (w 0x119400488ff0391 0xc06e818300aa 0x2600284d702ea 0x124004820d05b1) (w 0xc000800509ae 0xe3c5528062800b 0x23449884af10ea 0x183c001805d00f6)) (q (w 0x92436e40098002 0x662a18a051386 0x265200ac5090029 0x29fc45d8029006a) (w 0xc35a88371386 0x341a7800d0002 0x50c04f401b8002 0x400d801d8f16))) (q (q (w 0xc1068233002a 0x2c0a189a88037 0x4006811b0036 0xd540b381b68037) (w 0x23446ca8c1110ea 0x285453f88b70052 0x1ad441b883f1386 0x25e400089570c12)) (q (w 0x6c0018255001a 0x5ca00ac003002a 0x6544bf80110012 0x1aa401480bd116e) (w 0x2c2c00980031306 0x5435a883f142a 0x6c4bc89570c12 0x22da004c001001a))))) (q (q (q (q (w 0x2346fc897f064e 0x244688d9510ea 0x4c35a883f142a 0x344bc89570c12) (w 0xc00080150036 0x1782004c00300a2 0x206412140118c12 0x12c1ee8da10cda)) (q (w 0x26dc2cd8ca50842 0x643ec87f310b2 0x306404e8121003e 0x4006800512d6) (w 0x1636286d50012 0x16002801d0001 0x182435a80111069 0x140058143013e))) (q (q (w 0x22da002c001001a 0x7045f688d1004e 0x1b540ae80070d66 0x2e00080030466) (w 0x454005860312fd 0x25e400489670002 0x82005c00d000a 0xa9c0b38677090e)) (q (w 0x25fc3a0865306e2 0x25e405e83630302 0x209c00582b90026 0x1400686b5107a) (w 0x251a004c0010012 0x1b2c02682170ece 0xa7c0ff853903ee 0x25fc3298ccb172a)))) (q (q (q (w 0x209c00488d11342 0x20f453389d1142a 0x1c35a8835107e 0x25e44bd800302ba) (w 0x2c0028013001a 0x180c04f40078002 0x144bc80070c12 0xa002c00d0002)) (q (w 0x1ea003c005001e 0x14001800d0852 0x2e0e388b08013 0x6fa007c17b0005) (w 0x3c419807b043e 0x14001800d17ba 0x5ec0498008801f 0x8c46c40098006))) (q (q (w 0x13cc27e86b5002e 0x3426b800f09f2 0x3e00280030002 0x902005c4f30015) (w 0x1c00580170046 0x135c00680030002 0x22003c00f000a 0xc002800709f2)) (q (w 0x14c800105fe 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h47 h58 h59 h63 h64 h75 h80 h81 h91 h96 h114 h120 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,Z1864,Z2647⟩,⟨⟨Z178,Z3915,Z178,Z178⟩,Z1128,Z2028,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z450 65),Z4021,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1410 28),Z2260,Z3302⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,(R u37 (R u1 Z1672 1) 37),Z2409,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z971 91),(R u101 Z1896 101),Z2683⟩,⟨⟨(R Z272 u5 5),(R Z3936 u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z480,Z4041,Z480,Z480⟩,Z1500,(R u37 Z2296 37),Z3331⟩,⟨⟨Z677,Z4157,Z677,Z677⟩,(R u114 Z1754 114),(R (R Z2459 u47 47) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,(R u101 Z1938 101),Z2768⟩,⟨⟨(R Z323 u5 5),(R Z3957 u120 120),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1222 96),(R (R Z2141 u44 44) u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z505,Z4090,Z505,Z505⟩,(R u96 Z1537 96),Z2340,Z3425⟩,⟨Z727,Z1798,(R u121 (R u114 Z2516 114) 121),Z3666⟩⟩,⟨⟨⟨Z151,Z3886,Z151,Z151⟩,(R u85 Z1073 85),(R u101 Z1988 101),Z2829⟩,⟨⟨Z379,Z3981,Z379,Z379⟩,(R u28 Z1299 28),Z2198,Z3186⟩,⟨⟨(R u28 Z568 28),(R Z4110 u120 120),(R u28 Z568 28),(R u28 Z568 28)⟩,(R u96 (R u91 Z1584 91) 96),Z2365,Z3475⟩,⟨Z779,(R Z1839 u44 44),Z2600,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z924 114),Z1868,Z2655⟩,⟨⟨Z182,Z3920,Z182,Z182⟩,(R u21 Z1133 21),Z2034,(R u121 Z2931 121)⟩,⟨⟨Z463,Z4025,Z463,Z463⟩,(R u21 Z1449 21),Z2264,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R Z643 u5 5),Z4136,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2417,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R u37 Z1906 37),Z2693⟩,⟨⟨Z288,Z3941,Z288,Z288⟩,Z1188,(R u57 Z2080 57),(R u121 Z2978 121)⟩,⟨⟨Z491,(R Z4046 u120 120),Z491,Z491⟩,Z1517,(R u101 Z2311 101),Z3341⟩,⟨⟨Z692,(R Z4163 u120 120),Z692,Z692⟩,Z1765,Z2469,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,Z1957,(R u114 Z2796 114)⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R u57 Z1242 57),Z2156,(R u57 Z3112 57)⟩,⟨⟨Z510,(R Z4095 u120 120),Z510,Z510⟩,(R u96 Z1541 96),Z2344,Z3433⟩,⟨Z741,Z1808,(R u114 Z2579 114),Z3684⟩⟩,⟨⟨⟨Z157,Z3900,Z157,Z157⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2860⟩,⟨⟨(R Z401 u80 80),Z3993,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1336 u92 92),(R (R Z2221 u75 75) u123 123),Z3204⟩,⟨⟨(R u28 Z577 28),Z4115,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u96 Z1634 96),Z2369,Z3508⟩,⟨Z786,(R Z1843 u44 44),(R Z2616 u59 59),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z929 114),(R u37 Z1879 37),Z2665⟩,⟨⟨Z186,Z3927,Z186,Z186⟩,(R u21 Z1144 21),Z2048,(R u121 Z2939 121)⟩,⟨⟨Z472,(R Z4030 u120 120),Z472,Z472⟩,(R u21 Z1467 21),Z2268,Z3321⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,Z1723,(R Z2431 u127 127),Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z991 28),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z294 u69 69),Z3948,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1195,(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,(R Z1521 u32 32),Z2325,Z3375⟩,⟨Z706,Z1774,Z2478,Z3653⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),(R u37 Z1962 37),Z2806⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,(R u121 Z1268 121),Z2167,(R u121 Z3138 121)⟩,⟨⟨Z517,Z4099,Z517,Z517⟩,Z1545,Z2348,Z3446⟩,⟨(R Z749 u47 47),Z1813,(R u114 Z2586 114),Z3710⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R u85 Z1105 85),Z2011,(R Z2880 u64 64)⟩,⟨⟨(R Z405 u80 80),Z4003,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u91 Z1378 91),Z2252,Z3208⟩,⟨⟨Z606,(R Z4120 u120 120),Z606,Z606⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2373,Z3519⟩,⟨Z795,Z1849,Z2630,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z967 91),(R u101 Z1891 101),(R u114 Z2676 114)⟩,⟨⟨Z247,Z3931,Z247,Z247⟩,(R u85 Z1159 85),(R Z2058 u120 120),(R u121 Z2943 121)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R u85 Z1481 85),Z2272,Z3326⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,Z1749,Z2435,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,Z1214,Z2135,(R Z3099 u123 123)⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,(R u96 Z1530 96),Z2333,Z3397⟩,⟨(R Z720 u80 80),Z1787,(R Z2486 u80 80),Z3660⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R Z1983 u47 47),(R u63 Z2814 63)⟩,⟨⟨Z359,Z3976,Z359,Z359⟩,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z530,Z4105,Z530,Z530⟩,(R u63 Z1573 63),Z2358,Z3458⟩,⟨(R Z774 u80 80),Z1819,(R u114 Z2591 114),Z3718⟩⟩,⟨⟨⟨Z174,Z3911,Z174,Z174⟩,(R u85 Z1109 85),Z2022,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z421 1),Z4011,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2256,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4126,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2377,Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),Z1860,(R Z2642 u123 123),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,Z1865,Z2652⟩,⟨⟨Z179,Z3916,Z179,Z179⟩,Z1129,Z2029,(R u57 Z2927 57)⟩,⟨⟨(R Z455 u75 75),Z4022,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u28 Z1414 28),Z2261,(R u96 Z3303 96)⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,(R u37 (R u1 Z1677 1) 37),Z2412,Z3564⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,Z972,(R u101 Z1898 101),(R u114 Z2687 114)⟩,⟨⟨Z284,Z3937,Z284,Z284⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u121 Z2975 121)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,Z1506,(R Z2299 u47 47),Z3333⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,(R u114 Z1755 114),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3632⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z1034,(R u101 Z1939 101),Z2769⟩,⟨⟨Z331,Z3958,Z331,Z331⟩,(R u96 Z1225 96),(R Z2142 u58 58),Z3105⟩,⟨⟨Z506,Z4092,Z506,Z506⟩,(R u96 Z1538 96),Z2341,Z3428⟩,⟨Z730,Z1799,(R u114 Z2571 114),Z3668⟩⟩,⟨⟨⟨Z152,Z3895,Z152,Z152⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1995 101),Z2851⟩,⟨⟨Z385,Z3983,Z385,Z385⟩,(R u28 Z1300 28),(R Z2217 u123 123),Z3187⟩,⟨⟨Z570,Z4111,Z570,Z570⟩,(R u96 (R u91 Z1585 91) 96),Z2366,Z3501⟩,⟨Z781,(R Z1840 u44 44),Z2606,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u114 Z925 114),Z1869,Z2656⟩,⟨⟨Z183,Z3922,Z183,Z183⟩,(R u21 Z1140 21),Z2042,(R u121 Z2932 121)⟩,⟨⟨Z466,Z4027,Z466,Z466⟩,(R u21 Z1455 21),Z2265,Z3317⟩,⟨⟨(R Z644 u5 5),(R Z4137 u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),Z2421,Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z982 91),(R u37 Z1907 37),(R Z2698 u120 120)⟩,⟨⟨Z289,Z3943,Z289,Z289⟩,Z1189,(R u121 Z2093 121),(R u121 Z2979 121)⟩,⟨⟨Z492,Z4047,Z492,Z492⟩,Z1518,(R u101 Z2316 101),Z3353⟩,⟨⟨Z693,Z4165,Z693,Z693⟩,Z1770,Z2472,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1039 u92 92),Z1958,(R u114 Z2797 114)⟩,⟨⟨Z335,Z3968,Z335,Z335⟩,(R u57 Z1245 57),Z2164,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z511,(R Z4096 u120 120),Z511,Z511⟩,(R u96 Z1542 96),Z2345,Z3434⟩,⟨(R Z746 u47 47),Z1809,(R u114 Z2580 114),Z3696⟩⟩,⟨⟨⟨Z159,Z3901,Z159,Z159⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z2862⟩,⟨⟨Z402,Z3995,Z402,Z402⟩,(R Z1337 u92 92),(R (R Z2222 u75 75) u123 123),Z3205⟩,⟨⟨(R u28 Z579 28),Z4117,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u96 Z1636 96),Z2370,Z3509⟩,⟨Z788,(R Z1844 u44 44),(R Z2618 u59 59),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z930 u81 81),(R u37 (R Z1888 u5 5) 37),Z2666⟩,⟨⟨Z187,Z3928,Z187,Z187⟩,Z1154,Z2050,(R u121 Z2940 121)⟩,⟨⟨Z473,Z4031,Z473,Z473⟩,Z1470,Z2269,Z3322⟩,⟨⟨Z650,Z4149,Z650,Z650⟩,Z1725,(R Z2432 u127 127),Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z994 28),(R u37 Z1915 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z295 u69 69),Z3949,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1201,(R u121 Z2106 121),Z3052⟩,⟨⟨Z498,Z4081,Z498,Z498⟩,(R Z1524 u32 32),Z2329,Z3388⟩,⟨Z715,Z1775,Z2482,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1049 21),(R u37 Z1970 37),(R u63 Z2811 63)⟩,⟨⟨(R Z349 u69 69),Z3972,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),Z2168,(R Z3155 u127 127)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,Z1546,Z2351,Z3449⟩,⟨(R (R Z771 u75 75) u80 80),Z1814,(R u114 Z2588 114),Z3713⟩⟩,⟨⟨⟨Z164,Z3907,Z164,Z164⟩,(R u85 Z1106 85),Z2016,(R Z2881 u64 64)⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2253,Z3209⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z4121,(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,(R u96 (R Z1654 u92 92) 96),Z2374,Z3521⟩,⟨(R Z798 u32 32),Z1854,Z2636,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z968,(R u101 Z1892 101),(R u114 Z2677 114)⟩,⟨⟨Z258,Z3933,Z258,Z258⟩,(R u85 Z1166 85),(R Z2060 u120 120),(R u121 Z2944 121)⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,(R u85 Z1482 85),Z2275,Z3327⟩,⟨⟨(R Z669 u69 69),(R Z4154 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u114 Z1750 114),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u101 Z1935 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z305,Z3954,Z305,Z305⟩,(R u96 Z1216 96),(R (R Z2138 u44 44) u58 58),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z502,Z4085,Z502,Z502⟩,Z1532,Z2335,Z3399⟩,⟨(R Z721 u80 80),Z1788,(R Z2487 u80 80),Z3661⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3883,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u63 Z2815 63)⟩,⟨⟨Z374,(R Z3977 u120 120),Z374,Z374⟩,Z1288,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z533 u27 27),Z4107,(R Z533 u27 27),(R Z533 u27 27)⟩,(R (R Z1574 u27 27) u32 32),Z2359,Z3463⟩,⟨(R (R Z775 u75 75) u80 80),Z1822,(R u114 Z2592 114),Z3719⟩⟩,⟨⟨⟨Z175,Z3912,Z175,Z175⟩,(R u85 Z1110 85),Z2023,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z4013,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2257,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z4127,(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2378,Z3539⟩,⟨(R u21 (R u1 Z849 1) 21),Z1861,(R Z2644 u123 123),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u114 Z922 114),Z1866,Z2653⟩,⟨⟨Z180,Z3918,Z180,Z180⟩,(R u21 Z1130 21),Z2030,(R u57 Z2928 57)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R (R u28 (R Z1419 u27 27) 28) u32 32),Z2262,(R u96 Z3306 96)⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,(R u37 (R u1 Z1678 1) 37),Z2413,Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z979 91),(R u101 Z1901 101),(R u114 Z2688 114)⟩,⟨⟨Z285,Z3938,Z285,Z285⟩,Z1180,(R u57 Z2074 57),(R u121 Z2976 121)⟩,⟨⟨Z488,Z4044,Z488,Z488⟩,Z1507,(R u101 Z2304 101),Z3337⟩,⟨⟨Z684,Z4159,Z684,Z684⟩,(R u114 Z1758 114),(R (R Z2461 u44 44) u64 64),Z3637⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R Z1036 u92 92),(R u101 Z1940 101),(R Z2776 u50 50)⟩,⟨⟨Z332,Z3959,Z332,Z332⟩,(R Z1231 u120 120),(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z508,Z4093,Z508,Z508⟩,(R u96 Z1539 96),Z2342,Z3430⟩,⟨Z735,Z1800,(R u114 Z2574 114),Z3670⟩⟩,⟨⟨⟨Z154,Z3896,Z154,Z154⟩,Z1076,(R u101 Z1996 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z391,Z3989,Z391,Z391⟩,(R Z1313 u58 58),(R (R Z2219 u75 75) u123 123),Z3198⟩,⟨⟨(R u28 Z571 28),Z4112,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u96 Z1587 96),Z2367,Z3505⟩,⟨Z782,Z1841,Z2613,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z927 114),Z1870,Z2657⟩,⟨⟨Z184,Z3923,Z184,Z184⟩,(R u21 Z1142 21),Z2044,(R u121 Z2933 121)⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,(R u21 Z1458 21),Z2266,Z3318⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,(R u101 (R u65 Z1704 65) 101),Z2426,Z3583⟩⟩,⟨⟨⟨Z61,Z3833,Z61,Z61⟩,(R Z985 u81 81),(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z290,Z3944,Z290,Z290⟩,Z1192,(R u121 Z2096 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,Z1519,(R u101 Z2317 101),Z3357⟩,⟨Z694,Z1771,Z2473,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R u114 Z2798 114)⟩,⟨⟨Z336,Z3969,Z336,Z336⟩,(R Z1256 u27 27),Z2165,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,Z1543,Z2346,Z3436⟩,⟨(R Z747 u47 47),Z1810,(R u114 Z2581 114),Z3707⟩⟩,⟨⟨⟨Z160,Z3904,Z160,Z160⟩,(R u85 Z1103 85),(R u101 Z2000 101),Z2865⟩,⟨⟨(R Z403 u80 80),Z3997,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1338 u92 92),Z2250,Z3206⟩,⟨⟨(R u28 Z582 28),Z4118,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u96 Z1641 96),Z2371,Z3515⟩,⟨Z790,Z1846,(R Z2619 u59 59),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u101 Z1889 101),Z2667⟩,⟨⟨Z188,Z3929,Z188,Z188⟩,(R u85 Z1156 85),Z2052,(R u121 Z2941 121)⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,(R u85 Z1475 85),Z2270,Z3323⟩,⟨⟨Z651,(R Z4150 u120 120),Z651,Z651⟩,Z1727,(R Z2433 u127 127),Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1000 28),(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u32 32),Z2112,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,(R u96 Z1527 96),Z2330,Z3392⟩,⟨(R Z718 u80 80),Z1782,(R Z2483 u80 80),Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1053 21),(R u37 Z1971 37),Z2812⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),Z2169,Z3158⟩,⟨⟨Z521,Z4103,Z521,Z521⟩,Z1553,Z2353,Z3452⟩,⟨(R (R Z772 u75 75) u80 80),Z1817,(R u114 Z2589 114),Z3715⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,(R u85 Z1107 85),Z2017,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2254,Z3210⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z4122,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2375,Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),Z1858,Z2639,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z969,(R u101 Z1894 101),Z2681⟩,⟨⟨Z262,Z3934,Z262,Z262⟩,(R u85 Z1167 85),(R Z2061 u120 120),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,(R u85 Z1488 85),Z2276,Z3328⟩,⟨⟨(R Z670 u69 69),(R Z4155 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u114 Z1752 114),(R (R Z2457 u44 44) u47 47),Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R u101 Z1936 101),Z2753⟩,⟨⟨Z308,Z3955,Z308,Z308⟩,(R u96 Z1219 96),(R Z2139 u44 44),(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1533,Z2336,Z3412⟩,⟨(R Z723 u80 80),Z1796,Z2488,Z3663⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R u63 Z2823 63)⟩,⟨⟨Z376,Z3978,Z376,Z376⟩,(R u28 Z1290 28),(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,(R u96 (R u91 Z1580 91) 96),Z2361,Z3467⟩,⟨(R Z776 u75 75),Z1824,(R u114 Z2593 114),Z3721⟩⟩,⟨⟨⟨Z176,Z3913,Z176,Z176⟩,(R u85 Z1111 85),Z2025,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z440 65),Z4017,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u28 Z1408 28),Z2258,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4128,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1659,Z2379,Z3545⟩,⟨Z883,Z1862,(R Z2645 u123 123),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,Z923,Z1867,Z2654⟩,⟨⟨Z181,Z3919,Z181,Z181⟩,(R u21 Z1131 21),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z462,Z4024,Z462,Z462⟩,(R (R u28 Z1420 28) u32 32),Z2263,(R u96 Z3309 96)⟩,⟨⟨Z628,Z4135,Z628,Z628⟩,(R u101 (R u65 Z1692 65) 101),Z2415,Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z980 91),(R u101 (R Z1904 u69 69) 101),(R u114 Z2689 114)⟩,⟨⟨Z287,Z3940,Z287,Z287⟩,Z1182,(R u57 Z2076 57),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z489,Z4045,Z489,Z489⟩,Z1510,(R u101 Z2307 101),Z3339⟩,⟨⟨Z687,(R Z4162 u120 120),Z687,Z687⟩,Z1760,Z2467,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1037 u92 92),(R u101 Z1941 101),(R Z2778 u50 50)⟩,⟨⟨Z333,Z3963,Z333,Z333⟩,Z1235,Z2154,(R u57 Z3111 57)⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,(R u96 Z1540 96),Z2343,Z3432⟩,⟨Z736,Z1801,(R u114 Z2577 114),Z3680⟩⟩,⟨⟨⟨Z156,Z3897,Z156,Z156⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R Z400 u80 80),Z3990,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1335 u92 92),(R (R Z2220 u75 75) u123 123),Z3199⟩,⟨⟨(R u28 Z573 28),Z4114,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u91 Z1596 91),Z2368,Z3506⟩,⟨Z784,(R Z1842 u44 44),(R Z2615 u59 59),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z928 114),(R u37 Z1873 37),Z2664⟩,⟨⟨Z185,Z3926,Z185,Z185⟩,(R u21 Z1143 21),Z2046,(R u121 Z2934 121)⟩,⟨⟨Z471,Z4029,Z471,Z471⟩,(R u21 Z1462 21),Z2267,Z3319⟩,⟨⟨Z647,Z4139,Z647,Z647⟩,Z1712,(R Z2429 u127 127),Z3587⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z293,Z3947,Z293,Z293⟩,Z1194,(R u121 Z2100 121),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,Z1520,(R u101 Z2320 101),Z3372⟩,⟨Z697,Z1773,Z2475,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1041 u92 92),(R u37 Z1961 37),(R Z2803 u120 120)⟩,⟨⟨Z344,Z3970,Z344,Z344⟩,(R u121 (R u91 Z1265 91) 121),Z2166,(R u121 Z3137 121)⟩,⟨⟨Z516,Z4098,Z516,Z516⟩,Z1544,Z2347,Z3439⟩,⟨(R Z748 u47 47),Z1811,(R u114 Z2583 114),Z3708⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R u85 Z1104 85),Z2009,Z2871⟩,⟨⟨(R Z404 u80 80),Z3999,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1340 u92 92),Z2251,Z3207⟩,⟨⟨(R Z587 u44 44),Z4119,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u96 Z1647 96),Z2372,Z3517⟩,⟨Z792,Z1848,(R Z2620 u59 59),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z957 u27 27),(R u101 Z1890 101),(R u114 Z2675 114)⟩,⟨⟨Z190,Z3930,Z190,Z190⟩,(R u85 Z1157 85),Z2055,(R u121 Z2942 121)⟩,⟨⟨Z475,Z4036,Z475,Z475⟩,(R u85 Z1478 85),Z2271,Z3325⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,(R Z1735 u50 50),(R Z2434 u127 127),Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1012,(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1213 96),Z2117,Z3095⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,(R u96 Z1529 96),Z2332,Z3394⟩,⟨(R Z719 u80 80),Z1785,(R Z2484 u80 80),Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),Z2813⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,(R u121 (R u91 Z1277 91) 121),Z2170,Z3178⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R u63 Z1569 63),Z2356,Z3454⟩,⟨(R (R Z773 u75 75) u80 80),Z1818,(R u114 Z2590 114),Z3716⟩⟩,⟨⟨⟨Z173,Z3909,Z173,Z173⟩,(R u85 Z1108 85),Z2019,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4009 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2255,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z4124,(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,(R u96 (R Z1656 u80 80) 96),Z2376,Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),Z1859,(R Z2641 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z970 91),(R u101 Z1895 101),Z2682⟩,⟨⟨(R Z271 u5 5),Z3935,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1168 85),Z2064,(R u121 Z2973 121)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,Z1496,(R u37 Z2281 37),Z3330⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,Z1753,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u101 Z1937 101),Z2767⟩,⟨⟨Z309,Z3956,Z309,Z309⟩,Z1220,(R (R Z2140 u44 44) u58 58),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,Z1536,Z2339,Z3424⟩,⟨Z724,Z1797,(R Z2511 u50 50),Z3665⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,(R u85 Z1068 85),(R u101 Z1987 101),(R u63 Z2824 63)⟩,⟨⟨Z378,Z3979,Z378,Z378⟩,Z1294,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z566,Z4109,Z566,Z566⟩,(R u96 Z1582 96),Z2362,Z3471⟩,⟨Z778,Z1830,Z2594,Z3722⟩⟩,⟨⟨⟨Z177,(R Z3914 u120 120),Z177,Z177⟩,(R u85 Z1112 85),Z2027,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1409 28),Z2259,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z618,(R Z4129 u120 120),Z618,Z618⟩,(R u37 (R u1 Z1666 1) 37),Z2381,Z3560⟩,⟨Z897,Z1863,(R Z2646 u123 123),Z3769⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
