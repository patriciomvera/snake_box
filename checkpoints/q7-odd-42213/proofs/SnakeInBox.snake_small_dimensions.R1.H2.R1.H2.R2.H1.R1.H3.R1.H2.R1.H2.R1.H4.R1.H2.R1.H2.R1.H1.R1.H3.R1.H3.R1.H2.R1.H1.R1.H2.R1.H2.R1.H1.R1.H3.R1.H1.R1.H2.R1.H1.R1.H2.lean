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
private def s2514247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 12819243183) (lf 136903762043081) (lf 3375389)) (node (lf 110512261111941) (lf 16980091067) (lf 794655) (lf 3457383)) (node (lf 7822230220957885309060) (lf 118210990497927) (lf 136904835915945) (lf 126454038577176)) (node (lf 11342749829) (lf 16040730831) (lf 2039929) (lf 109963242962996))) (node (node (lf 2483134469) (lf 797232803100295312) (lf 9150593986187708924056) (lf 3522869)) (node (lf 918820095555379332) (lf 12819325087) (lf 141302345441489) (lf 3424633)) (node (lf 118757524668552) (lf 110514274869385) (lf 1941613) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 123709085573265) (lf 68726792364093) (lf 15033172035))) (node (node (lf 2617319431) (lf 1098977826827436180) (lf 68725987057693) (lf 3408201)) (node (lf 3422724115) (lf 565315) (lf 1099005867595432100) (lf 3408255)) (node (lf 121506572230797) (lf 876623) (lf 62129856946257) (lf 10604118046)) (node (lf 1044931881915941000) (lf 14698602707) (lf 210014909087806) (lf 123158724870216))) (node (node (lf 40133852209157) (lf 12819341499) (lf 139103322218701) (lf 3359063)) (node (lf 99516071190675) (lf 117111478853765) (lf 1071983720075411622) (lf 9664552976)) (node (lf 18144022437905) (lf 6241755205) (lf 2056403) (lf 16912449571)) (node (lf 15906250925) (lf 1761367) (lf 3514795) (lf 126458199326806)))) (node (node (node (node (lf 548871) (lf 16644923512) (lf 548871) (lf 548871)) (lf 16040452263) (lf 136904298930389) (lf 3326245)) (node (lf 110512261243017) (lf 12685058205) (lf 5839118367) (lf 3285391)) (node (lf 47830433718279) (lf 127008023044231) (lf 15638012073) (lf 136349643374616)) (node (lf 810742502202318980) (lf 1071971074416623758) (lf 140754200461544) (lf 126455917625396))) (node (node (lf 9463472261) (lf 1482931) (lf 14832853203) (lf 3277117)) (node (lf 96217938927759) (lf 12819226783) (lf 140752589652176) (lf 3539321)) (node (lf 10404369013426501148690) (lf 128107668906181) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 3288670217) (lf 1008921229322191048) (lf 1711436585126035516) (lf 876611))) (node (node (lf 4765048839) (lf 1458342) (lf 105180088500219139439820828) (lf 3539273)) (node (lf 945853788618653843) (lf 1614019) (lf 13208364209916567371846) (lf 83572547584016)) (node (lf 990895282651873420) (lf 1679555) (lf 1007715) (lf 12080021539)) (node (lf 10994736881380318609442) (lf 51132995625029) (lf 17249018081) (lf 13422690376))) (node (node (lf 79790579942186610048679940) (lf 16845889723) (lf 121510330736797) (lf 3211615)) (node (lf 86321931657349) (lf 7822338331541218279556) (lf 62129454243881) (lf 138548129792016)) (node (lf 53328528744465) (lf 15906513101) (lf 1728691) (lf 109962437656616)) (node (lf 12684992653) (lf 118761685926086) (lf 3178765) (lf 136353804124246)))) (node (node (node (node (lf 1597573) (lf 16912449648) (lf 1597573) (lf 1597573)) (lf 62125695688721) (lf 136903762026649) (lf 3375401)) (node (lf 9887797121270329483268) (lf 16980091037) (lf 1843297) (lf 3457393)) (node (lf 2214797333) (lf 1646665) (lf 893035) (lf 92369446043676)) (node (lf 11745435815) (lf 62127843418185) (lf 2056315) (lf 136351522422836))) (node (node (lf 11074117765) (lf 12550824083) (lf 1810525) (lf 3350935)) (node (lf 927837190414786694) (lf 17248526513) (lf 1892579) (lf 3391869)) (node (lf 120409073901723) (lf 128107132035209) (lf 1957999) (lf 98966650126366)) (node (lf 128104447402121) (lf 1008921229187940496) (lf 139104127525053) (lf 917571))) (node (node (lf 11208351879) (lf 8120606761) (lf 139103322218715) (lf 3260747)) (node (lf 29139004497941) (lf 1613893) (lf 13208364209916567142438) (lf 98965710602256)) (node (lf 104464276209806) (lf 1794255) (lf 811059) (lf 14227767331)) (node (lf 1925295) (lf 1531270608053633044) (lf 3227907) (lf 123159530176596))) (node (node (lf 92919001325703) (lf 68723570860061) (lf 8265136760400524181660) (lf 3440993)) (node (lf 117108257235077) (lf 56630687899719) (lf 66528037642313) (lf 92369177608216)) (node (lf 811043) (lf 15906611405) (lf 16712114389) (lf 126455112319016)) (node (lf 1433647) (lf 14430126278) (lf 3227925) (lf 15772418144)))) (node (node (node (lf 106662426886276) (lf 11879686313) (lf 136903761928345) (lf 3375413)) (node (lf 112710479126669) (lf 4228341791) (lf 1585320401323032608) (lf 3391859)) (node (lf 119307280490633) (lf 99135754491495030974873608) (lf 1941739) (lf 109961632350236)) (node (lf 127004935774343) (lf 62127843385361) (lf 16980599003) (lf 14227767363))) (node (node (lf 13221798021) (lf 11363464594523139899412) (lf 68725987057749) (lf 3260741)) (node (lf 936828446616682632) (lf 140750240579760) (lf 15906414757) (lf 3506557)) (node (lf 85837127537679366701088780) (lf 8560262138234951729288) (lf 7584210991) (lf 123155906297886)) (node (lf 1044931881915957412) (lf 5704933395) (lf 9445872513899808129212) (lf 16912449603))) (node (node (lf 40133315338247) (lf 171531867324440) (lf 139103053766813) (lf 3391829)) (node (lf 46732801187861) (lf 11953868503918561476612) (lf 131407143297191) (lf 116557896908816)) (node (lf 12751986830) (lf 1053962173398220994) (lf 2007267) (lf 876579)) (node (lf 3020201997) (lf 9003002018649834406036) (lf 3326211) (lf 14227996756))) (node (node (lf 92918464454789) (lf 11658617006051033448476) (lf 794715) (lf 3309923)) (node (lf 117110136283269) (lf 98530627489893313900199942) (lf 16712016103) (lf 109961363914776)) (node (lf 95119098552453) (lf 663631) (lf 16980549813) (lf 136350717116456)) (node (lf 4228243495) (lf 119311441764505) (lf 3473689) (lf 15435915366))))) (node (node (node (node (node (lf 155653) (lf 917611) (lf 155653) (lf 155653)) (lf 16040468655) (lf 119311441666201) (lf 3522845)) (node (lf 92919001391241) (lf 139100906021045) (lf 745559) (lf 3506535)) (node (lf 17044108140563) (lf 127007083520135) (lf 128108608430249) (lf 10201423896)) (node (lf 12148121765) (lf 14027448463) (lf 25233924200) (lf 116560312827956))) (node (node (lf 4630618117) (lf 1466419) (lf 1794139) (lf 3211577)) (node (lf 918828892453707908) (lf 1564847) (lf 1153045214430691536) (lf 3449251)) (node (lf 14496768136) (lf 119311039013063) (lf 68727060930637) (lf 10469859356)) (node (lf 1384489) (lf 123709085556937) (lf 1711436586065690716) (lf 15033983072))) (node (node (lf 4764803079) (lf 1098981675319459988) (lf 68725718556749) (lf 3424585)) (node (lf 10403094675) (lf 581699) (lf 1099008066618687652) (lf 3441023)) (node (lf 121508719730843) (lf 876635) (lf 13577312605488510992464) (lf 136350046027806)) (node (lf 368675) (lf 14430134419) (lf 141304224751841) (lf 126457259802696))) (node (node (lf 40133852274697) (lf 12685107379) (lf 123709890863261) (lf 3490135)) (node (lf 117108257235091) (lf 13490495621) (lf 1908841) (lf 15771762704)) (node (lf 53328528793625) (lf 7315497029) (lf 2056371) (lf 98967321215016)) (node (lf 12684992677) (lf 5839052823) (lf 3547567) (lf 14362173526)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 123709622493337) (lf 3211559)) (node (lf 6198790635083801870468) (lf 16980091061) (lf 712735) (lf 3375473)) (node (lf 10256524826167014998022) (lf 7896134315035445444742) (lf 136904835670185) (lf 138548666662936)) (node (lf 1368103) (lf 1712209) (lf 140754200461528) (lf 12080472116))) (node (node (lf 10000343173) (lf 12550840499) (lf 14832853147) (lf 3309885)) (node (lf 113810124972175) (lf 12819341489) (lf 140752589619408) (lf 3187075)) (node (lf 87421711769747) (lf 119310502109321) (lf 16980484301) (lf 138548935098396)) (node (lf 89464347790445215167578120) (lf 941365585509941392) (lf 141304224768221) (lf 1925187))) (node (node (lf 9597689991) (lf 1556646) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 1220629) (lf 1630403) (lf 13208364209916567371814) (lf 85771570872336)) (node (lf 990895282651824268) (lf 1794253) (lf 1007699) (lf 548899)) (node (lf 1433773) (lf 51132995510293) (lf 141304157634784) (lf 136352864600136))) (node (node (lf 84122371432583) (lf 9224227824150620029082) (lf 139103053717661) (lf 3318163)) (node (lf 99516339658901) (lf 1630279) (lf 66527500755017) (lf 85772107743256)) (node (lf 303139) (lf 14027432077) (lf 1126034062429536434) (lf 116559507521576)) (node (lf 15906349229) (lf 14497276114) (lf 3244301) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 62125695639569) (lf 136904298930377) (lf 3195179)) (node (lf 9887797121271134789636) (lf 139100905971885) (lf 6510321745) (lf 3482023)) (node (lf 1677893641) (lf 44535120453701) (lf 909419) (lf 98966515908636)) (node (lf 127005338443943) (lf 62128917192781) (lf 1024123) (lf 138550545711156))) (node (node (lf 13221601413) (lf 1482805) (lf 53332555817045) (lf 3547567)) (node (lf 82209907429036952849055752) (lf 12752224432) (lf 15638225061) (lf 3416479)) (node (lf 981886983818403986) (lf 128107668906121) (lf 7584211047) (lf 109961766567966)) (node (lf 97318121808009) (lf 1728595) (lf 9445872513900345131228) (lf 1597552))) (node (node (lf 13355835527) (lf 8120606745) (lf 123709890977949) (lf 3293515)) (node (lf 46731190542357) (lf 46734412161093) (lf 13208364209366475784230) (lf 9664225296)) (node (lf 10671571086) (lf 1925327) (lf 679987) (lf 14362001443)) (node (lf 128655344124076) (lf 1531274456545656852) (lf 3252619) (lf 126458065109076))) (node (node (lf 110511187370119) (lf 68723570810925) (lf 9298167940976811344028) (lf 3473761)) (node (lf 117110136316053) (lf 47833655336967) (lf 66528037642281) (lf 98966247473176)) (node (lf 1351717) (lf 15906480269) (lf 16712114357) (lf 11275165736)) (node (lf 3288719399) (lf 123709622509781) (lf 3277079) (lf 15033303136)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 9150593986187843240136) (lf 3391797)) (node (lf 112711552868493) (lf 4228243487) (lf 123709890961617) (lf 3252619)) (node (lf 10268868744) (lf 12101532526851584983048) (lf 1958123) (lf 116558702215196)) (node (lf 11745419399) (lf 62128917192721) (lf 16980598971) (lf 14228676692))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 53332555767837) (lf 3211591)) (node (lf 936845489248256140) (lf 17181425840) (lf 1099008067021586628) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 8560262142083443769480) (lf 131407143362735) (lf 126454441230366)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 9335178535360133824700) (lf 16913031292))) (node (node (lf 40133852209159) (lf 4228358203) (lf 123709890928845) (lf 3424597)) (node (lf 46732801122309) (lf 117111747322053) (lf 1071984270166999238) (lf 117657408552976)) (node (lf 104464276209806) (lf 1679437) (lf 2007251) (lf 1925155)) (node (lf 7315365933) (lf 9002984002601856041108) (lf 3350935) (lf 136353669906516))) (node (node (lf 110510650499205) (lf 11658900734477227884572) (lf 794711) (lf 3359079)) (node (lf 6641530511650192507012) (lf 98531217821735768159698950) (lf 15638257865) (lf 116558433779736)) (node (lf 11611218085) (lf 647239) (lf 2007253) (lf 138549740404776)) (node (lf 7449468967) (lf 123709622509769) (lf 3522841) (lf 15772467302))))) (node (node (node (node (node (lf 286725) (lf 1925232) (lf 286725) (lf 286725)) (lf 12819226791) (lf 136903762043033) (lf 3227941)) (node (lf 110511187435657) (lf 139100906021021) (lf 745503) (lf 3178861)) (node (lf 17044108140551) (lf 127008023109831) (lf 16712016073) (lf 15771828248)) (node (lf 11611185285) (lf 16040714439) (lf 141303956185305) (lf 117659824472116))) (node (node (lf 4630683653) (lf 3959857203) (lf 761947) (lf 3309881)) (node (lf 87420906365063) (lf 1564831) (lf 123709823844560) (lf 3473785)) (node (lf 118757524668552) (lf 128107668906183) (lf 68727060930605) (lf 15771861020)) (node (lf 2751782949) (lf 114912724066449) (lf 1711436586065690684) (lf 15435874371))) (node (node (lf 2617434119) (lf 12752142502) (lf 68725718556701) (lf 3457353)) (node (lf 14161191059) (lf 680003) (lf 1099008067021340836) (lf 3473791)) (node (lf 990878240020267148) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 138549069316126)) (node (lf 385059) (lf 8043744303020015894674) (lf 17249050873) (lf 13422649416))) (node (node (lf 40134926016521) (lf 16845873339) (lf 139103322218653) (lf 3178845)) (node (lf 117108525670547) (lf 14295867589) (lf 66528037642343) (lf 9664593936)) (node (lf 53328528777241) (lf 7315628109) (lf 1859795) (lf 11274838056)) (node (lf 11611185293) (lf 1540278906820018198) (lf 3383707) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 136903762026697) (lf 3227943)) (node (lf 7379454313395251101828) (lf 12684992669) (lf 647199) (lf 3408241)) (node (lf 1253401) (lf 8486430125394151096454) (lf 1117020816129196200) (lf 86871887822876)) (node (lf 56628003282983) (lf 62128917192783) (lf 136905574121688) (lf 15772057652))) (node (node (lf 11074084997) (lf 1532083) (lf 14698569883) (lf 3211583)) (node (lf 113811198713999) (lf 17248542909) (lf 1859683) (lf 3219847)) (node (lf 102815008792731) (lf 128107668971721) (lf 16980484269) (lf 10603487262)) (node (lf 92919941079177) (lf 1008921229322190992) (lf 141304224653533) (lf 1597547))) (node (node (lf 11208302727) (lf 12752142502) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 46730922074131) (lf 1728707) (lf 108202919607636519910162470) (lf 86871082516496)) (node (lf 4228128799) (lf 1925325) (lf 1007667) (lf 1597475)) (node (lf 1532077) (lf 1531274456545771588) (lf 3162371) (lf 138551887888456))) (node (node (lf 92918464454791) (lf 1548349) (lf 139103053652125) (lf 3375457)) (node (lf 117108525703317) (lf 47834058006599) (lf 66527500754985) (lf 86871619387416)) (node (lf 319523) (lf 15906480325) (lf 16980582645) (lf 117659019165736)) (node (lf 15906218125) (lf 118761685926086) (lf 3326221) (lf 126458870415456)))) (node (node (node (lf 1597575) (lf 11879702697) (lf 123709622395033) (lf 3244331)) (node (lf 86321394720901) (lf 139100905906333) (lf 6510321697) (lf 3506545)) (node (lf 2214797321) (lf 40136939708425) (lf 876643) (lf 10469531676)) (node (lf 11342766215) (lf 62128917192777) (lf 8389615707) (lf 13422362691))) (node (node (lf 11074183301) (lf 4094074901) (lf 68725718605909) (lf 3178821)) (node (lf 97316511015049) (lf 140750240579760) (lf 16443580613) (lf 3441021)) (node (lf 1286173) (lf 8560262142083443769540) (lf 62129856897103) (lf 116558836432926)) (node (lf 128104984289417) (lf 5839167571) (lf 9445872513900345131196) (lf 16643981379))) (node (node (lf 13356032135) (lf 8120508441) (lf 139103053766869) (lf 3342667)) (node (lf 46730922074117) (lf 46734143692805) (lf 128108608413863) (lf 13087408144)) (node (lf 12751986842) (lf 1794243) (lf 1666398938913718322) (lf 15033172003)) (node (lf 1417261) (lf 9003002018649834406084) (lf 3260675) (lf 14227955796))) (node (node (lf 110512261111943) (lf 68723570810909) (lf 9298167940976811278492) (lf 3490145)) (node (lf 117108525670533) (lf 56629748359175) (lf 62129453998121) (lf 10201096216)) (node (lf 10773096719422698307588) (lf 8707854109071898083468) (lf 2072821) (lf 15771959336)) (node (lf 4228259887) (lf 119311441764553) (lf 3375385) (lf 136354475212896)))) (node (node (node (lf 2483101701) (lf 11879686289) (lf 8265118743802991411352) (lf 3424565)) (node (lf 112710479093893) (lf 1432179320012783646) (lf 141302345474265) (lf 3375481)) (node (lf 118757524668552) (lf 12101532530700077023240) (lf 1925347) (lf 117658213859356)) (node (lf 15503581351) (lf 123709085573321) (lf 1135045110511911098) (lf 14362001475))) (node (node (lf 1105927) (lf 1098981675319574692) (lf 68725987057741) (lf 3227975)) (node (lf 936845489248256136) (lf 17181409456) (lf 1099008067021586596) (lf 3359103)) (node (lf 85837127663781805736230924) (lf 8560262142083443753096) (lf 131407344877742) (lf 10604077086)) (node (lf 1044928033423917192) (lf 14698586323) (lf 9445872510601273245884) (lf 116561655005256))) (node (node (lf 40134925950983) (lf 4094124059) (lf 139103322218709) (lf 3490133)) (node (lf 83417800140907063963435012) (lf 13758963909) (lf 1071984270166999206) (lf 123154966773776)) (node (lf 18144022470681) (lf 5436448837) (lf 2007219) (lf 917539)) (node (lf 11879686309) (lf 9003002017000365523092) (lf 3416479) (lf 138552693194836))) (node (node (lf 92919001325701) (lf 12685107381) (lf 6510272543) (lf 3408231)) (node (lf 7822230220957885309074) (lf 118211393167559) (lf 15638257833) (lf 117657945423896)) (node (lf 99517145063557) (lf 909391) (lf 2007221) (lf 12080144436)) (node (lf 7449600047) (lf 136904298930391) (lf 3277083) (lf 15435956326))))) (node (node (node (node (node (lf 548869) (lf 16643981419) (lf 548869) (lf 548869)) (lf 11745419407) (lf 123709622493385) (lf 3309861)) (node (lf 110512261177481) (lf 12685058221) (lf 712783) (lf 3309933)) (node (lf 47830836387863) (lf 118211393151111) (lf 16712016041) (lf 10201464856)) (node (lf 12148056197) (lf 13893165199) (lf 1153058410180968664) (lf 123157382692916))) (node (node (lf 4630814725) (lf 3557187603) (lf 745499) (lf 3326265)) (node (lf 113809185431687) (lf 12819226783) (lf 140752589652184) (lf 3506553)) (node (lf 1269787) (lf 128106595147913) (lf 13429734148749316948012) (lf 10469900316)) (node (lf 2751766537) (lf 123709085556881) (lf 1711436586065559612) (lf 15436636262))) (node (node (lf 4764917767) (lf 1556658) (lf 68725718491165) (lf 3490121)) (node (lf 14161240211) (lf 811075) (lf 1892455) (lf 3539327)) (node (lf 990895282651873428) (lf 1695949) (lf 13577312605488242360368) (lf 11274616867)) (node (lf 483363) (lf 1744981) (lf 17249050849) (lf 15772221512))) (node (node (lf 40134926082057) (lf 12819325083) (lf 139103053717709) (lf 3277149)) (node (lf 117110136283283) (lf 14295801989) (lf 62129454243913) (lf 136349106503696)) (node (lf 53328528777233) (lf 14832771277) (lf 1859763) (lf 13087604776)) (node (lf 15906218149) (lf 119311441748167) (lf 3293449) (lf 14362214486)))) (node (node (node (node (lf 1204357) (lf 16643981424) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 119311307448473) (lf 3309863)) (node (lf 1155085) (lf 16980091053) (lf 12913153246644708950046) (lf 3441009)) (node (lf 2214797335) (lf 8486466157489704943750) (lf 1925227) (lf 10469269532)) (node (lf 10846892702916925472774) (lf 53331750395977) (lf 140754200363224) (lf 12080513076))) (node (node (lf 13221568645) (lf 1466515) (lf 1126020867820241050) (lf 3309887)) (node (lf 113810124955783) (lf 17248542897) (lf 13060772241828601151522) (lf 3375485)) (node (lf 120407194837147) (lf 119311039013001) (lf 1135037413930401964) (lf 92369580261406)) (node (lf 97318121824393) (lf 1008921229322158224) (lf 141304224522429) (lf 1925315))) (node (node (lf 13355786375) (lf 3557105689) (lf 123709890978005) (lf 3244363)) (node (lf 46732801122323) (lf 1859779) (lf 13208337187768711561254) (lf 92368640737296)) (node (lf 4228112407) (lf 1695939) (lf 811091) (lf 13422362659)) (node (lf 1532079) (lf 1531274456545771540) (lf 3187075) (lf 117661971955796))) (node (node (lf 110510650499207) (lf 68723570860085) (lf 9298167940976811344076) (lf 3408225)) (node (lf 99516071190661) (lf 56630151028807) (lf 57731273269289) (lf 10200834072)) (node (lf 417827) (lf 13758931085) (lf 2040053) (lf 123156577386536)) (node (lf 8707709976289488437388) (lf 14497276102) (lf 3490065) (lf 15033262176)))) (node (node (node (lf 1597587) (lf 11879702673) (lf 136904298930329) (lf 3309867)) (node (lf 95118293082253) (lf 1564735) (lf 6510223393) (lf 3359091)) (node (lf 10330320810210796666888) (lf 12101532530700077023300) (lf 1007723) (lf 13087506460)) (node (lf 15503532199) (lf 53331750363153) (lf 8389615675) (lf 13423370312))) (node (node (lf 13221666949) (lf 3557072917) (lf 53332555767885) (lf 3227973)) (node (lf 792713258540826760) (lf 17181425852) (lf 15637979301) (lf 3473789)) (node (lf 85835946946058649289785356) (lf 7969930299079227113608) (lf 62129856897071) (lf 117658348077086)) (node (lf 792726454291169416) (lf 6107603027) (lf 9445872513900345000124) (lf 16644595832))) (node (node (lf 1122313) (lf 171531867422760) (lf 121510733455517) (lf 3375445)) (node (lf 46732801155093) (lf 11953832472922519257092) (lf 127008828350631) (lf 109960827043856)) (node (lf 104464276209806) (lf 1925339) (lf 2056437) (lf 15435874339)) (node (lf 7315267629) (lf 8117540287063797563540) (lf 3293443) (lf 15772319828))) (node (node (lf 84122371432581) (lf 68723570745373) (lf 9298167940976408625308) (lf 3514795)) (node (lf 117110136348821) (lf 56630687883271) (lf 66527500509225) (lf 13087473688)) (node (lf 99517413531813) (lf 1695823) (lf 16980549845) (lf 11275206696)) (node (lf 7449485359) (lf 136903762043093) (lf 3408153) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 11879653521) (lf 9150562459341049888920) (lf 3506485)) (node (lf 774704907479523460) (lf 1564859) (lf 141302345474257) (lf 3408249)) (node (lf 14496768148) (lf 12101532530700077006856) (lf 2056427) (lf 123155772080156)) (node (lf 15503515783) (lf 114912858284177) (lf 2072701) (lf 14362894422))) (node (node (lf 1543577607) (lf 1098981675319574676) (lf 53332555702301) (lf 3375433)) (node (lf 936845489248239752) (lf 1597507) (lf 1062977070576468132) (lf 3383707)) (node (lf 86322065875085) (lf 876621) (lf 131407344681134) (lf 15771877406)) (node (lf 1044931881915957384) (lf 14295916691) (lf 1007727) (lf 117661166649416))) (node (node (lf 40133315338245) (lf 4228341787) (lf 123709890928797) (lf 3539285)) (node (lf 86321931657363) (lf 14295834821) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 53328528793629) (lf 6241787981) (lf 2056419) (lf 16643981347)) (node (lf 12685025453) (lf 9003002018649834291348) (lf 3449251) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 12685107357) (lf 794703) (lf 3424615)) (node (lf 7822230220957683957892) (lf 127008023060679) (lf 136904835915977) (lf 123155503644696)) (node (lf 12148088997) (lf 14027448519) (lf 16443416757) (lf 13087703092)) (node (lf 11879702695) (lf 123709622509721) (lf 3326235) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee11d855d0485 0xf32121c229048d 0x16e240ac5a30a96 0x8fa2abc5bd0aae) (w 0x1afc33045b98512 0x205e35986b08b7b 0x82412648198cde 0x12fc2ac84c49037)) (q (w 0x13162b384dc897f 0xf5a40ec5330b81 0xf3a1ebc3df0ab6 0x3bc00c43df876a) (w 0x1afc35e481f81c2 0x208e17e83ee9043 0x150c2d188170d19 0x8bc1168132904b))) (q (q (w 0x17142e487f6904f 0xa8415381d29053 0x1e042068782854f 0x105c3e0482b8f22) (w 0x10543e5482d8832 0x1bfa416c82d0fea 0x20b438486f90826 0x1af435f869c905b)) (q (w 0x20c6356864c905f 0x20ce3b5840b0edd 0x1a5e2f286970aa9 0x20d63e0840f0fa1) (w 0x20d420a840b0f79 0x20de2728546906b 0x19bc41cc6b30cb1 0x20f628287089077)))) (q (q (q (w 0x137a2f2c5e50c31 0x210617f883f832e 0xfb233ac6770ce9 0x15b42c5484385fe) (w 0x211e351865a908b 0xfba16dc2db07a9 0x166c13548498602 0x213635f86ae9097)) (q (w 0x1c7a427c21903a5 0x1a2a428c719082a 0x15b43c948538d7e 0x15dc3ed48558ae6) (w 0x19ac32948578ada 0x185e0e483450c2e 0x6242cc1950491 0xa5c123485b81ce))) (q (q (w 0x15e414585b690bb 0x21862ad83ec90bf 0x65412548638b1a 0x74a433c2a510cb) (w 0x157412448698b36 0x21b6114823e90d7 0x186a437c1dd03a5 0x1edc00c461b8d66)) (q (w 0x20ee41d849890e3 0xf4a439c1910495 0x19dc32e483b9076 0x21de21c870a90eb) (w 0x1a7a43cc6a30d41 0x1afc33d487b9072 0x21fe2b4824890fb 0x1af2440c599085d))))) (q (q (q (q (w 0x21ec2c1485390a6 0x2216220813c9107 0x1ad2443c2910579 0x3e442d48898d46) (w 0x222e22085a690b7 0xf6a446c5710b19 0x21408e488f85be 0x224629084bc823b)) (q (w 0x48a449c4d50b19 0xda425d4895810a 0x16ae2d5856a912f 0xaca44cc56f0b19) (w 0x6244dc20503fe 0x2da44ec0e901be 0xb7c260413f827e 0x2286206858c913f))) (q (q (w 0x15c444948a38ae2 0x229635186429127 0x22a618e88a78ce2 0x14ba455c69b0ba1) (w 0x22b625d84c103ce 0x14bc0f081e70381 0x22c623d86fc915f 0x74a449c89307ee)) (q (w 0x10c41ee48b38526 0xa0e14188b2916b 0xd1400588ab0c9d 0x91c134859c9157) (w 0x169a459c22f0ad6 0x22b245bc4991032 0x8a412048b985ce 0x196435986409177)))) (q (q (q (w 0x4bc22c842e8cb3 0x22f629584ba885f 0x15aa45fc52b0979 0x8f2118c2310b36) (w 0x74a460c1d30306 0x1762142c285052a 0x61444842958bb6 0xb440c284c08bb3)) (q (w 0x1ac42ee8641062e 0x640e985d90b46 0xbac165822f045a 0x120437645d98e0a) (w 0x91c448c2a50bb7 0x10e42c985d91187 0x67438383950e16 0x135402a870709ea))) (q (q (w 0x1bc444986fb09ae 0x17662b785c5032e 0xb5a331c6770cc5 0x192c449c5cf0c6a) (w 0x8b40e948c5868a 0x1be417f88b0918f 0x164c2d145d98bb2 0x232e12186f29193)) (q (w 0xf3a466c54f07a1 0x1622467c43b01b2 0x17662b785d909aa 0x1302468c5730b11) (w 0x164c2d348d385a2 0x235e40c849891ab 0x162246cc29f056d 0x237626a88db8ade)))))) (q (q (q (q (q (w 0x12622c3c56f0b0d 0x93c3b548df872a 0x191a470c783032e 0x178c2fd48e38cee) (w 0xaec14682a68bf7 0x34c38948e5857a 0x23a642386b491cf 0x148416885a307a6)) (q (w 0xf3a475c4bd0982 0x1974476c5a70a96 0x187c2ef85e10d6a 0x174400545e18c3a) (w 0x15bc25d45d18ba6 0x187609681548ba7 0x192c2e786850a4d 0x231c1234527868a))) (q (q (w 0xd3445945cf833a 0xe400c82e90696 0x8f230fc5d3097a 0x9a42b5465d8452) (w 0x6740e985cf045a 0x64e0c981d284d3 0xc6a30fc56f0c3d 0x1d8c3c7806709ea)) (q (w 0x177406b86410f02 0x168c0f386b111d6 0x187c28c852104d2 0xbac16583b30ade) (w 0x167c26b84d500aa 0x65c1e382ff0b26 0x16341f3861e8bbb 0x148430fc2cb0ade)))) (q (q (q (w 0x196c2ef86b50b46 0x135402a85dd079a 0xbfc2c9859f09ae 0x13d418e45dd878e) (w 0x9a2342c067072a 0x163428c81e707ce 0xb442b785d30982 0x10e426b84d50bba)) (q (w 0x178e2f186208bbb 0x19722eec5dd0bb1 0x9a415686218306 0x15430f46b18486) (w 0x641e182688c3f 0x15bc2608183030e 0xf4c06588ba84d3 0x196c13482d10972))) (q (q (w 0x14842d186b50bbe 0x135402a82cb0a32 0x164c2b7843909ae 0x135c26a861f0bba) (w 0x9a62cf82ff078e 0xc5a25cc8a70931 0x18540e445dd872a 0xf3c2a585a28bbf)) (q (w 0xd1230ac6570d5e 0x9f40e9461f8c9e 0x196e34986908c9f 0xf0c11846918ce6) (w 0x229e2e285888463 0x1a4c32248b38ada 0x35c47346458bf2 0xe541cd86d691cf))))) (q (q (q (q (w 0x23c629685ba91df 0x229a479c3a9017d 0x12f247ac56d09aa 0x20e42fb48f78a5a) (w 0xf9e1f386b091f3 0x1e4c42a85890b1a 0x13540cb877b049e 0xaca358c80d09ae)) (q (w 0x23d435848fb854a 0xf3a134c5d904d2 0x224c2e646b18876 0xa9412145cd8016) (w 0x1e1424087371127 0x9a40cb876d049e 0xf62134c47b0bb2 0x6247ac0cb0862))) (q (q (w 0x23f62b583bf030e 0x163247fc2e70981 0x99447e490187ee 0x1034185835303a6) (w 0x163411f81e307ee 0x216c0ce82291176 0x135c26a80550596 0xf9c3e742658ae6)) (q (w 0x13542c687d709ae 0x9a413288dd0ae6 0x9a4470826588f6 0x157412342698bb2) (w 0x135e04b80ba87cf 0xf5242dc2a502b1 0x11ec3b648bb85be 0xefc117856a91bb)))) (q (q (q (w 0x39409580c891c3 0x1e1247ec3bf045e 0xc14132890388f6 0x65c18288dc84cb) (w 0x9962ec8265049e 0x15c416589010615 0x15426a826904ca 0x135413485711142)) (q (w 0x9a6202889884cb 0x22322ecc3c50ad5 0x10142c6488d8822 0x2dc1b583a89143) (w 0x30c0a9436b817a 0x241e2f08238920b 0x1cdc185838710b5 0xb2c2c684050832))) (q (q (w 0x15bc13284d500aa 0xeec1f5426588f6 0x242e21885a29213 0x243629282730b49) (w 0x46a132c48104c9 0x20c4334490f80ae 0x81c0584669868a 0x244604481249063)) (q (w 0x902327c2870c9d 0x23a42d34913830e 0x36422283df11d3 0x15c4480491584ea) (w 0x245e282858e9203 0x104c48cc5050b19 0x694267491b8ade 0x92c1528730923b))))))) (q (q (q (q (q (q (w 0x98c0e9491f820e 0xadc1228217043a 0x122c39842638576 0x98c491c2a51243) (w 0x18fc18e83990da2 0x247c1f286610d7e 0x1e0c1da82f10f1e 0x162c1fe84090f0a)) (q (w 0x1e042e484ef00ce 0x98e127878d0f12 0x1986327862103a5 0xf9448fc54f0991) (w 0x249e1148248924b 0x24a648d856f04c6 0x24ae069844507bd 0x162a496c5730b15))) (q (q (w 0x77411e492f87fa 0x24c60f085b50ac6 0xc72499c183054d 0x23a41e749358732) (w 0x24de2c9844511d3 0x91249cc2a50489 0x11141e7493b8452 0x24fe0c181d2927b)) (q (w 0x20244a0c29f0546 0x23e408b49438cba 0x2516493879091f3 0x24a612a824f1252) (w 0x162a4a3c6a30d85 0x17244a4c5710812 0x253625884de9297 0x1574122494f89f2)))) (q (q (q (w 0x254e2e4892e92a3 0x93c494894f1289 0x254c3c2492984aa 0x81414f8660928b) (w 0x24bc3f289558486 0x15bc4a289578b92 0x91a4acc929049e 0xf041f4495b840a)) (q (w 0x257e1e183ec92bb 0x15f43c8880912a9 0x95412789590f22 0x122c3a149559252) (w 0x9544b0c2a512b3 0x95412787910486 0x8a44ad496392aa 0xa2c406864e92b7))) (q (q (w 0x256c27c81a092cb 0x256e2e488d10346 0x74c28f83570bb1 0x8a432e81830966) (w 0x15cc2c5840911a2 0x14742ec44b38b92 0x12cc327851f06ae 0x540cd8243053e)) (q (w 0x162c204895b0026 0x17241f085730452 0x176633b86828967 0x8b40e981df0575) (w 0x1e342e48923048e 0x13e42c441df849e 0x9fc14681d291a3 0x259e2b788d092b7))))) (q (q (q (q (w 0x12cc0ef49698b92 0x7fc10282ba83bf 0x130a0efc5c903be 0x172415b496b85a2) (w 0x25b4127892292db 0x19ea0efc4b303be 0x1764323484d909a 0x25540ef89628bb3)) (q (w 0x34c49b49299252 0x249c259895692ab 0x191408b44b38ae6 0xa8c3304645863a) (w 0x19861148245053e 0x90c11e829f127d 0x8a4330819d0c9e 0x9224abc4b31012))) (q (q (w 0x15f44ab496380aa 0x25b6151824292af 0x20242be86610342 0x68c4ab822912c6) (w 0xe1429f44b38966 0x24a412a84b28cc3 0x24a62b7858a8967 0x15bc3c849578826)) (q (w 0x98a4b7c24f04aa 0x255c4b7894503be 0x93c25987910b92 0x172446841df84aa) (w 0x95412784b30f22 0x12cc3c8856f03be 0x13720efc255049e 0x13fc2c642638962)))) (q (q (q (w 0x2516351868e8967 0x91c4abc2050341 0x48a4b7c56910fe 0x258c4ab4971809a) (w 0x255e1f68249048e 0x256a4b9c5c911b5 0x25d615d82bd0546 0x19744bbc96d0c9d)) (q (w 0x92a4bdc70512f3 0x122c376497d83fe 0x10c4254497f854a 0x195c18e83cf0716) (w 0xed433d86bf0c7e 0x260e29984d09303 0x25ec37982371302 0xbc40b981a5034e))) (q (q (w 0x1bf42488581105a 0x162c20486fb125e 0x8740e941a78b92 0x19436482bb03fe) (w 0x92c308822d0356 0x134433d86bf048e 0xbc4382897f0a66 0x8de0c5824a8357)) (q (w 0x25fc11b81a70355 0x20b44b984e30e0e 0x24bc37e84910b02 0x69e2e4856f0b16) (w 0x1af20d5c4450b4d 0x251c33f42378bca 0x184634986808bcb 0x24a2340c5c91251)))))) (q (q (q (q (q (w 0x77c0d38693882e 0x172434941a78b92 0x77c0d387010d7b 0x48c015811e834f) (w 0x24a627c88988d93 0x25143214947882e 0xaf410e82a68c87 0x6741224945856e)) (q (w 0x69e4b481a692e7 0x160c2d388890d41 0x25da444c5930d43 0x1c2412886f30e0a) (w 0x25ee222888892d3 0x232a417c82f0b05 0x74a465c2a304a2 0x4b41354981853e))) (q (q (w 0x74c2be862084d7 0x1bcc4658705053e 0xfcc48448cb84a2 0x3144b18018930b) (w 0x232a4c3c3eb07de 0x8ea465c70912d2 0x90a4b4c02b005a 0x1c2412886f31196)) (q (w 0xf3a465c1a703be 0xc7a43dc58310f6 0xffc091496b92d6 0x15ac40f83c5009a) (w 0x147c1ab851d0f5e 0x3cc0ee81d31313 0x21b432e82bd01c2 0x122c3f2498b8452)))) (q (q (q (w 0x13440f498d87fe 0x1cfc4c6811f0246 0x207e4c5864f0f5e 0x262607980e11311) (w 0x262e3ec85330fa5 0x21b432e8989127d 0xa9414f881f055a 0x249c12182050452)) (q (w 0x21be100886e903f 0x191c33b86a70b05 0x24fe441893c924f 0x13024c4c0f307b5) (w 0x159c11e498d805e 0x264625e898f8ab2 0xaea4c9c399063d 0xa5400549958406))) (q (q (w 0x207e2be881e852b 0xaf415d82a30c9d 0x244e2be8912932f 0x5624ccc2f109a1) (w 0x190c18e499b8152 0x190e1cc85330a8e 0x24fa4cec04d0491 0xa5c125493f876a)) (q (w 0x244a4d0c18b133f 0x81c0ac49a381de 0x269e154824b134b 0x25b414f864f1181) (w 0x15f411487050486 0x162a460c81f04aa 0xaca4d4c5730b92 0xed449b49ab841e))))) (q (q (q (q (w 0x20244bb49ad81a6 0x15f44a189aa935f 0x41c47c4943935e 0x1cfc495815d01a6) (w 0x1c1439287e50fae 0xaf4144864f12ca 0x90c4b68409054a 0x15cc2e489a9125e)) (q (w 0x232c0d4820f1286 0x19fa083c8c1103e 0x25f415d41a98d46 0xa040e9867f8546) (w 0x1e342e386a3851e 0x25f240fc10704a2 0x8064ba895b0402 0x9b43c6897b0e26))) (q (q (w 0x232e279878e9183 0x91a47cc10704a2 0x23e44604943845a 0x944083881f0f26) (w 0x105417887809183 0x6429986c909a2 0x62c2e7819b0f12 0x19ec123824b045e)) (q (w 0x1a744ad828d0d7e 0x13cc4bd85830e26 0x1dfc46082ad0f1e 0x207c3c9826d0f1a) (w 0x129a0cdc251020e 0x1e0c20588890862 0x1afe02680188cf7 0x48c364824b01c6)))) (q (q (q (w 0x9b433d48c1823e 0x19ec15688c08cf7 0x66c3c1840b1196 0x41c40f87930efe) (w 0xa040e9419b84a2 0x13c00c467b851e 0x261c2b4822f07da 0xffc08f81230d92)) (q (w 0x66c460c785103f 0x66e08382510efe 0x1afa465c5750b69 0x25aa35fc1230d92) (w 0x10543c080650732 0x7740f086d10d7e 0x8bc0ff81d3043a 0x92c2ae8567045a))) (q (q (w 0x191c49182b3048e 0x1dfc2c186a70cee 0x1e3c279819b0f1a 0x1dfc460810704a2) (w 0x24f20cdc10704a2 0x12c426d464781b2 0x8bc4b082469183 0x19fc4ad83c701fe)) (q (w 0x23e6364811f1012 0x38c35f89610495 0x1edc08f88f90fb6 0x1f6a47cc19b020e) (w 0x164c47c840b122a 0x256c33d87291026 0x41c3c8867f1012 0x258415b48f98336)))))))) (q (q (q (q (q (q (q (w 0x23e60cd88f91247 0x91c125822f0d7d 0x23235fc7b712c2 0x46c0a58029012e) (w 0x1444ad81d3113a 0x5541258207025a 0x122c3a182a502b2 0x12743ed89150e52)) (q (w 0x164c35f840b082a 0x68c47c85c71026 0x41c3c887b71012 0xa9412546bf8336) (w 0x245247cc18b113b 0x207c3f4493d8b26 0x66e0cd87b70d7e 0x66a35fc0cb023d))) (q (q (w 0x164c2e0419b8d7a 0x207e2b7892e8f6f 0x25ae37982550f21 0x25f6128824f0e11) (w 0x77c379496b92d6 0xaea0efc1070336 0x17240d3820f12fe 0x66c127810712d6)) (q (w 0x207c37e41a783be 0x77c12785c9034e 0x41e083819b12d6 0x16720cdc0511061) (w 0xb2c18741a78a3e 0xc3e28d853c83bf 0xc2a186c2cb0619 0xb341e2430b8596)))) (q (q (q (w 0xba616482e8878b 0x14fa29ec3fb1045 0x1464297453f8a36 0x16762b9865c8a5f) (w 0x16e2330c51b0cc1 0x144429445b981d6 0x63e0b6818e8a53 0xb5a16cc2c105b1)) (q (w 0xb0c17c42d78582 0xbee16182fa85f3 0x5d2257c515095d 0x15d445f417582d6) (w 0x227e2bd889e9063 0x23fa45fc57511ed 0x15fc4c448f78af6 0xa4e149893091ff))) (q (q (w 0x22e2457c519115d 0x139c32148b98af6 0x175e2eb800a8c87 0x722005c5d50015) (w 0x192c1a241c98c26 0x184e32683448bab 0xd12325c6510689 0x19541a2464d8ca6)) (q (w 0x12be33c84ae868b 0x155635986990aa9 0x180a2f7c6770bdd 0x1aac2ea46038c66) (w 0x72635681c88bab 0x17c2309c6ad0c25 0x1a6c30245f18d36 0x183634d860c8c0b))))) (q (q (q (q (w 0x18f2319c69b0c6d 0x1a2431c46378d36 0x2e344800a8c73 0x179a31ec6890c95) (w 0x19ac2eb45e78cd6 0x192e335864c8baf 0x17fa304c6310c11 0x18c42f645ff8c62)) (q (w 0x189e31886268bdb 0x62318c7af0031 0xb3400c434f869e 0xb261648018859b) (w 0x62326c74d0031 0xafc00c46518f5a 0xb2e1658018857f 0x62167c2cf0031))) (q (q (w 0xd5400c43498692 0x194e3b3801886ab 0x6232ac7970031 0x1eec00c466b8f36) (w 0x19e63d980188cef 0x62344c79f0031 0x1bdc00c46998f4e 0x1aae3d180188d37)) (q (w 0x62356c77f0031 0x1c5c00c46b38daa 0x5e00b83588033 0xd62008c01106b1) (w 0x5c42574015802a 0xa4e2bc829286b3 0x21c2257c5cf0495 0x20240088015002e)))) (q (q (q (w 0x38c07886528b9f 0x1e0417887888dab 0x1e3c29987888def 0x1d360be82408e2f) (w 0x1d9e43f81950599 0x26023bfc19709b9 0xaf415b8217043a 0x1e6e15182ba8f2f)) (q (w 0x1e7e3cb867b042e 0x22aa3d1c0350479 0xc7a3d3c3b9076e 0x12e418f47ad872a) (w 0x16dc0f088688973 0xfdc2c547af8aae 0x85c0e947b38ae2 0xa5c15947bb843a))) (q (q (w 0xe341c9834490d3 0x144428985449157 0x16641e0842e9263 0x192c3438528885f) (w 0x10dc23f83448a53 0x91a343c8ab0932 0x11e4343497f854a 0x260605282c88d0f)) (q (w 0x12624c3c46705b5 0x10e424c49898726 0x145c2d2880a9353 0x145c2d149af8a22) (w 0x26ce2cb85a69363 0x7dc2e0427184e2 0xfd41f541f583ea 0x26c24dbc3bb136b)))))) (q (q (q (q (q (w 0x11c26749b18a22 0xdec1be84c8808f 0x15e4145886c86fb 0x11e02280469373) (w 0x15e62bc828b0cb9 0x136a4ddc29d0b81 0xe416449bd85fe 0xeec1fa8842937f)) (q (w 0x270e47186a69383 0xfaa13cc25b04f1 0x184435249c58ad2 0x272600b82ca938f) (w 0x5c00880150d11 0xeec1f649cb8fca 0x273e1dd83f0939b 0xfba454c8a90931))) (q (q (w 0x12043a249d185d6 0x27561e183f093a7 0x275e23f84790c95 0x276623f84790c3d) (w 0x27224edc37f0751 0xb2a180c2fd0602 0x39c1ed49c981ce 0x1e8e3d1823e93bb)) (q (w 0xb324efc5330e75 0x12417c49e18786 0xb0418b879485f3 0xa405d49e38586) (w 0x152c35049e5817a 0x279e43c85828d43 0x10142c549e98ce2 0x11dc1a5847293d7)))) (q (q (q (w 0x11de33a86a688e7 0x2ec05e80290145 0x14cc2c988248147 0x21162e18844904b) (w 0x21ea4f6c57107b5 0xbfc4af49ef876a 0x122c3b6895713e3 0x1cc329822f018a)) (q (w 0x27ce364811f0246 0x27d603f80ef0249 0x27ce397841513e5 0x194c06182a502a9) (w 0x1b2408f812300e6 0x255a4f9c41513e6 0x13ac2c149f79086 0x27ee026865293f3))) (q (q (w 0x8824fec43113dd 0x265c33f87970526 0xa4e3ba85c70516 0x2324cbc4171089) (w 0x47c09180ff0026 0x78411049ff8d92 0xadc2ab82a30443 0x1e7c443829108ca)) (q (w 0x27fa500c7750b8e 0x13c36a49ff878e 0xeec08f812307da 0x1dac22e84a69407) (w 0x8842ab49ff93fe 0x1e7c33f867b057a 0x13c44fe42218eea 0x1db406c87770442))))) (q (q (q (q (w 0x1c444ff83ff1066 0x1de42e3879f1402 0x1dd41498763132e 0x8864f987690922) (w 0x163a149c9290ee1 0x48a4ffc4170b92 0x1702500c4911066 0x164c29984d11342)) (q (w 0x1cba502c2f11343 0x92c1528a078916 0x28143b8819f1413 0x3a443e88210ca6) (w 0x160c388869d01be 0x48c1ff876d127e 0x1da4110877b0196 0x1af43bc811b13e6))) (q (q (w 0x1de2500c7771402 0x280427184f113fe 0x28064f987690eee 0x9b44bd82010e21) (w 0xa9415b42018eea 0x232100c2011417 0xabc0ac804b016a 0x2d449982b2816b)) (q (w 0x2d63ba89690476 0x564014804b0ca5 0xa940a581470256 0x2d43b189150e22) (w 0x256c103824a8053 0xab44bd81590e22 0x80424e802904da 0x1dd420b81190ef2)))) (q (q (q (w 0x8843bd85931402 0x13444e402993e6 0x24fc38880df0ca6 0x1b2450082210ef6) (w 0x2d6014811f0196 0x1c44367821712b5 0x1dc449b82f10c86 0x9b410789290eee)) (q (w 0xed43ba82b70576 0x24dc38842018b92 0xa361da826d051a 0xa4c321c2f10c85) (w 0x251410787770d9e 0x804153828d057a 0x17243b480570eea 0x47c06580b50ef2))) (q (q (w 0x2804110877b13e6 0x207a014ca070052 0x2d6014876d0b92 0x91c125822f13f5) (w 0xa5c1ff82018d92 0x274418e428d9402 0x1da41ff8a0100ae 0x242c252429393e6)) (q (w 0x1ddc149838b0a82 0x2084471828d0b82 0x1a7c34e86a7102e 0xffc05a87790b06) (w 0x1dec2c980290eda 0x13c43bb40298442 0xa427189ff0ef2 0x2822014c9f30ed2))))))) (q (q (q (q (q (q (w 0x1db408f86d5009a 0xa4419876b1402 0x20cc3b58a030922 0x48a014c4910052) (w 0x13409040b5933a 0x17142c542218492 0xa4e2b48246851b 0x682100c2010245)) (q (w 0x136602a820909b2 0xa3236ac4f10b05 0x1204397428d8ada 0x1dbc485c2a51067) (w 0x22aa100c2010052 0x141444c49338bda 0x267643f83ec92d3 0x195c2d38235079d))) (q (q (w 0x1cc16642358d5e 0x27ee1e183ea93e7 0x1322500c06b0245 0x1262501c53505de) (w 0x47a348c5470d22 0x13c0914a0781c2 0x275a506c3ef1413 0x19bc40b85a30a46)) (q (w 0x1a1e2c9843b0d0e 0x237246bc8d70b51 0xa43b782010806 0x28461fc88dc941f) (w 0x2c4509c21d0565 0x81c1c3867b03a6 0x154240872f02b2 0x15a4116877507e2)))) (q (q (q (w 0x160420d824b048e 0x28463b78a111216 0x1de450ac40511b9 0x1dbc50782011422) (w 0x90c3b14a118052 0x1dac202876d127a 0x57c3434a178822 0x189c50b82a50e5e)) (q (w 0x104412c876b0c4a 0x4343b987650b02 0x1dbc508877b0402 0x1dc47942598052) (w 0xacc329834b03d2 0x91c10e822f104e 0x81c05581a1095e 0x5640aa824b00a2))) (q (q (w 0x59c0af86cf0e5e 0x13c448589e90932 0x4d422082590ef2 0x283c3b483950eea) (w 0xa43b78a110ef6 0x256c2e582b680ef 0x92c3ba8159040e 0x1c44014876f1066)) (q (w 0x1dbc4858a1100ee 0xa43b78a150052 0x9b444440778402 0x1de03b87768403) (w 0x137210ec4f90ee1 0x174a12cc4db04ca 0x206a312c4f90962 0x3e44894627841a))))) (q (q (q (q (w 0x206e16f83d68d0f 0x2392419c19f129d 0x90a479c27f0f76 0x12c412c49139282) (w 0x188c12b494189f2 0x188e2e287b284af 0x23ea429c8530a85 0xeec1ea49e984da)) (q (w 0x1414200858c941f 0x23ce47989449423 0xaca259c4010965 0x184c12b4a158f76) (w 0x1541f888dc84af 0x285e123824b0ad2 0xfc413289a50341 0x1cbc123824b0ad2))) (q (q (w 0x242c50b88dd0902 0x1d8c485824291bb 0x1bc446e877904a6 0x101c45d48dd80ee) (w 0x242e03186429177 0x25da40dc4071035 0x21f449249778eea 0x18fc18e49258b7a)) (q (w 0x25dc489865c934b 0x17024bbc7750afa 0x207c3b645e58bca 0x23743b785c90916) (w 0xa9439782530ef2 0x1dc37889770ec6 0x2374340876e8e5f 0x25dc3b182530ef2)))) (q (q (q (w 0x1de2340c0770de2 0x25dc3b182530ade 0x260a40fc0770de2 0x21f44c1c24b0316) (w 0x1b3c0318934942f 0xadc15d827f0f76 0x18fc32b86470e22 0x13e43b882f1142e)) (q (w 0x1ddc40f858909c6 0xff43b4876d076a 0x1dac3ba86810826 0x23743b785c91292) (w 0x25dc3b182530ef2 0x9fe39780770de2 0x8741788a171349 0x1e7c36780630732))) (q (q (w 0x1da43b6877709c6 0x15b420983fd0b12 0x1cbc13f877b108a 0x1d8c12987790b92) (w 0x1dc378877512ee 0x16a203bc8dd0ede 0x10f429188df1032 0xf5401b83d8843b)) (q (w 0x1a060b2849884ff 0x1b3e069843b07a5 0xb0416184f10bb9 0x17a62f480908e23) (w 0x129211dc17f0475 0x270c18d472f873a 0x1dae1c181588ed3 0x155a3b6c1e70311)))))) (q (q (q (q (q (w 0x141c2c745578522 0x20661fb83ea8f3f 0x27aa40fc4110519 0x41c3b248dd8ade) (w 0xb0416185dc92ef 0x20661dd88188bbb 0x22322c3c4ff0b0d 0x1c40df49a58a0e)) (q (w 0x223e2bd888e9387 0xfd450bc577130d 0x13c44934a198776 0xa9c15947118e22) (w 0x286e2e384a6924f 0x1e6250ec3a30949 0x7b42974a1f87a2 0x28861df888e83db))) (q (q (w 0x160a511c4b10981 0x1da616082c30ed2 0x22fa512c3c107d5 0x176426441dd83ba) (w 0xb0c29984e713c6 0x1632513c795058e 0xfe44844a298a0e 0x1c403e82be9457)) (q (w 0x28be44183cc945b 0x27da507c2df141d 0x1cc15f822f0786 0x48a4fbc1230112) (w 0x287a4fbc9f700fe 0x8b44374a1f81e6 0x6f40df82490496 0x13dc3d28765032e)))) (q (q (q (w 0xf52518c7ab09d6 0x159425d4a338af6 0x15c2788768946b 0x8bc1244a378f62) (w 0x1d940cb8a2d1473 0x28ee27584f70f4a 0x27dc3ca8a370245 0x12ea4fbc8990f6a)) (q (w 0x156c2b284c10eda 0x28de23d879c8edb 0x287a4fbc7a113ee 0x287e16082c50196) (w 0x1e640718a2d12ed 0x20e408f80cb07a2 0x27dc16082c50d3e 0x28ec3ca49778246))) (q (q (w 0x160c08380290112 0xa609189f712ee 0x28824bbc1970379 0x1cc09149f781c6) (w 0xa444c87b49443 0x265c23d87a08053 0x15a4110896e947b 0x247411c49ed93da)) (q (w 0x192431f85e310fa 0x1ac36983990632 0xb04161812300ae 0x2732035c795058e) (w 0x9d403543199412 0xc643ce8a3d0f72 0x1df438a80b50446 0x3c407980ed057e))))) (q (q (q (q (w 0x138c4f680cb01c6 0x2812035c7a50eca 0x195c05ac87d1042 0xc6635f83d0857f) (w 0x1ee416082c5057e 0xfba15fc795147a 0xfac4b7856912c6 0x1e6415f879d0d7f)) (q (w 0x14143d887a500d6 0xa427185071252 0x484039896e80d7 0x9443be80f311fe) (w 0xa427d85090eca 0xc62039c06b0f6a 0x1e642c1869f1072 0x138c16082c500e6))) (q (q (w 0x1ce03587b50052 0xc663b480570245 0xa43ca87b509c6 0x1e82014c06b00e6) (w 0x28dc3d0406b820e 0x1b4e20b840500e7 0x1c443d847158052 0x11ec3ce84030f2a)) (q (w 0x1ee638a87b50052 0xf4448ec0cb0235 0x1a7c02b89ed9072 0xb14504c5830ed2) (w 0x28ec5184a378582 0x1e643ca8a091463 0x1ee43d0840b082a 0x1ed401482c1058a)))) (q (q (q (w 0x27b434f47b98e2a 0xfe403949ed8b06 0x28dc3cc4a098816 0x13ec3ca8a091477) (w 0x1c543da87b909c6 0x179c30747158052 0x13ac51b406980d2 0x179c50487988bcf)) (q (w 0x105420180728bcf 0x1e9401485e70f2a 0x139c3d840738e2a 0x1cc36987b48c1f) (w 0x10442c540298052 0x271c2c140738ae2 0x1c561ca8a268da7 0x1ee622e857707a9))) (q (q (w 0x257a504c1970491 0x88409089bf0642 0x134027899c8243 0x13c444687b48443) (w 0xb7c3ca831909c6 0x1c543d043198052 0x24a403987a50b92 0xc8601482df0f2a)) (q (w 0xc6619083190f69 0x102c3da87110f41 0xb7c3ca83190822 0x138c51843198052) (w 0xc6618c87b08643 0x1ec2079c0f31371 0x1e6449487a5057e 0x11ec3d084170632))))))))) (q (q (q (q (q (q (q (q (w 0x21fc4b8896e857f 0x24a444c850707d6 0xafc3ce8711880a 0x1c5620c8968857f) (w 0x138c44c42bf857e 0x25dc3b24969857e 0xbc01c87b109ea 0x8340e9496f89c6)) (q (w 0x5ec124824b045a 0x1ec24b8c7ab032e 0x12f44b8876509ea 0x12c44b782e906da) (w 0x183c3d2856f1282 0x105c20c87a10f2a 0xa415f84e312d2 0xc6451d42bf8632))) (q (q (w 0xafc3da87950642 0x210c2b481208c1f 0x11ec065879d0806 0xb1434f883907a2) (w 0xc643cc80290582 0x160c27987b08243 0xafc3da860f0242 0x15f44bc406b80d6)) (q (w 0x1eac03582510efa 0x6f2035c2bf0f6a 0x9244b8822f145a 0x1ac3b2819709ba) (w 0x15f4120406b8962 0xcac3ca41218452 0xa408f811b0bce 0x32c2f3c2bf0f6a)))) (q (q (q (w 0x160c34f883907a2 0x1e6416082c509da 0x25a615f87b50632 0x1e744b7c4030245) (w 0x1d94307808908f6 0x183e03587a512d2 0x10544b8c0890245 0x160c190879512ef)) (q (w 0x20e434f82bf0f6a 0xb0416280cb07a2 0x183c3d083190f32 0x1ac3d289690eca) (w 0x1ae03587a50bce 0x14dc0c7839900d1 0x238c26484cf13c6 0x1da434e86a710fa))) (q (q (w 0x1ec43ca87a50b06 0xb0c0d1850909fa 0x4341638009000e 0x1ac27182bf0f6a) (w 0x8a450f8240800f 0x944320877d1072 0x1ec408387a10bba 0x25a43d284fb0f2a)) (q (w 0x12d425b80070eca 0x1ed4014806b09c6 0x7940c44007857e 0xa60bf81208013) (w 0x19aa034c07b066d 0x1f5c00a8011002e 0xfac18489e080d7 0x80c29f412187de))))) (q (q (q (q (w 0x5fc115823c83cb 0xafe10a884e8457 0xc661b284250689 0x20fa190c0390311) (w 0x139c50144b58962 0x33c06d8294896f 0x5400b869a8bbb 0x522f3c7050022)) (q (w 0x1ff2307c39d0746 0x74a320c4eb09e2 0x66c125426184c2 0x1d962bd8a0e8337) (w 0x1da62c982751115 0xfc23cac2730b4d 0x12d2058c0b1060a 0x116c16d479989fa))) (q (q (w 0x1b2406f864c85b7 0x141c3a3484f823e 0x25a6282874e9117 0x193a4bcc4f90ead) (w 0x244a4dfc96d0eb6 0x244e4df823d0eb6 0x5c40b682f1099d 0x17024bcc979137f)) (q (w 0x132c30886c510ba 0x21760b8816d0a66 0x244e2be82291225 0x1d324f0c5330995) (w 0x132a3a6c57f01f2 0x271e2998583138e 0x98a4f1c2a310e5 0x1b4c4df4a03833a)))) (q (q (q (w 0x9062b48240941f 0x22fa50fc5070b11 0xfd44474a2d8306 0x14244c84a318776) (w 0x12c44de499182fe 0x1d744e3875e937b 0x271e0b8816d0b8a 0xfc251bc5071201)) (q (w 0x5b44f04a3b8ac2 0x10e41ef4a3d82e2 0x1f4038864c947f 0x15f413e822a9483) (w 0x8e413a870e84fb 0x5ac0b780cb01da 0x223a521c9130e92 0x186c521874f081e))) (q (q (w 0x1c408d4a458ea2 0x1f4117864c948f 0x65c523811b0492 0x283e2758a0e9493) (w 0x283c524ca490ead 0x244c3a482510e8e 0x47a525c61b1486 0x290c525875f0822)) (q (w 0xecc52287510c36 0x186e0b781710aaa 0x163423d84090ea9 0x93c3a38507148b) (w 0x292e2b889130e92 0x293616f857b07b9 0x292c527c2530ebd 0x1bbc48987490ea2)))))) (q (q (q (q (q (w 0x94c377461b8c36 0x186e2c9861a9497 0x1cb6152848b0e59 0x22b425d83690679) (w 0x15ec16f84b10112 0x13943a78757081e 0x1d743ad84e309e2 0x94c3a386ef0b06)) (q (w 0x244c3a4859f04a2 0x294630d869f0ea2 0x223428289790e9d 0x29443af861b0cfa) (w 0x11ec3aa49798ea2 0x1d7c2b88a4494a7 0x1d1a522c75114a2 0x26fc3ab8501049e))) (q (q (w 0x29144b489130e92 0x186c33e89790dde 0x1d2230dca510ebe 0x291233ec913049e) (w 0x294a30dc61b09c6 0x13943ae496993fe 0x1cb412581970eae 0x164c2aa869f0b06)) (q (w 0x186c1da817102de 0x244c3a482510e8e 0x36422289068e5b 0x1d240b5816f04ea) (w 0x141c4b449079226 0x8d2396c72d0ebe 0x5c40b785930d2e 0xed421c89130e92)))) (q (q (q (w 0x41c3aa42358c36 0x8d63968747046a 0x1cb628385c90b11 0x93c21c87470eaa) (w 0x35c1da8657079e 0x1a5a4b4c9130e92 0x5bc2b789690b26 0x8d437783b502e2)) (q (w 0x8d43778a4f0c36 0xafa11ac9130e92 0x1d6c443861b91b2 0x25a630d82bc91b3) (w 0x1c3a4bcc75b04da 0x10c423283cf01b2 0x16da4dfc9130e92 0x1d843ad85750d46))) (q (q (w 0x1a5c2e382350b22 0xed44df817102de 0x23622c8c2350ec2 0x1d2412887470522) (w 0x105448845b79226 0x46c044841a8d47 0x9443a348d9823e 0x262621b8988937f)) (q (w 0x18a22c8c59114a5 0x13c413d82d70c72 0x171c3aa875d119e 0xf4411c836112f2) (w 0x5ac002816f079e 0x1d1c3b081c70386 0x16489874904a2 0x32c3ae84e51491))))) (q (q (q (q (w 0x94c3a386ef000a 0xed411a858304a2 0x186434e89130e92 0x25a2002c75f0b22) (w 0x1d2412887470eb6 0x171c52941c39226 0x9b406c823884f7 0x9ec2db81c30e1e)) (q (w 0x1d7c002865f0bc6 0x8d43b0816b02de 0x222a002c9130e92 0x244c3a4816b849e) (w 0x70e4cb8a5282df 0x15b42c4816f0dde 0x171411a8761000a 0x1611a8761000a))) (q (q (w 0x143a885770b11 0x1d842e282350ec2 0x70c3b0427b846a 0x5ac37741c3846a) (w 0x9ec48987490386 0x70e116826a82d7 0x543b3845507a9 0xcf41bf81df001a)) (q (w 0xb7c4fb85090672 0x283c3a7840f0112 0x15dc1f0875b098e 0x8d43b080050ea2) (w 0x94c37782510e8e 0x244c3a4816b0ebe 0x227c0c0864c84d7 0x12c420789f70606)))) (q (q (q (w 0x8b415f427b89fa 0x9ec18589631386 0x65c27e84dd070a 0x9ee3ad87990962) (w 0x103c2848a35130d 0x283c172852b0e9e 0xf8413d875704d6 0x1d8400287510aee)) (q (w 0x1bbc1288747046a 0x1d240b5875f04a6 0x65c12540059226 0x14480875282d7) (w 0x8d633e87470a0e 0x9ae00286230ea5 0x21f427c89e10ead 0x1d740b8816d0c32))) (q (q (w 0x290c08f427b89c6 0xfdc135876104f6 0x8d437780050ea6 0x8d611a86ef111a) (w 0x2172134c2690ddd 0x164c27c8757138a 0x143a985c50ec2 0x9ae2c284e30eba)) (q (w 0x9ac00288dd0ea5 0x9ac0b786ee84d7 0x9ae151824a82df 0x20fc12c827b8cc2) (w 0x26ea2c8c4b1032e 0x12044eb86c50c5e 0x209426585230c22 0x71c0e2817102da))))))) (q (q (q (q (q (q (w 0x10e42c987590e96 0x1d7429982350ea2 0xe542c8875709ce 0x17143aa874f0ec2) (w 0x16342c483fd0802 0x5bc3ae80050ea6 0x9a42b7867d0e8e 0x5b60b780050ea6)) (q (w 0x1d1a0b7c4b11081 0x244c3a4825112e2 0x14fa0b8c16d0ebe 0xc1426281c58546) (w 0x65c4ce82490496 0x8d63698a3c838f 0x9443a381c70eae 0x1d740b8874f09e2))) (q (q (w 0x5b43af80050ea6 0xba20b8c9130e92 0x19fc33042698072 0x12c40cb879909ba) (w 0x9443a38a3d0eae 0x13c42c1869d10fa 0x1d3c48987490eba 0x1d7c00287530806)) (q (w 0x293a0b8c17102da 0x1646489874902da 0x5b43af81711495 0x6da0b8c9130e92) (w 0xafc2da81e71482 0x1574117867b03a6 0x924151829f0ac6 0x9443a381970496)))) (q (q (q (w 0x1d243ad85910dde 0x16de0b6875f1226 0x8d2308c4031085 0x5b43af817109c6) (w 0x1d842db87570eba 0x94c51586ee82e3 0x244c3a4816d0ebe 0x186a11ac0050ea6)) (q (w 0x1c3c33f897512b6 0x1d1c11a8751120e 0x244c3a4875b04a2 0x5c60b6875f02e2) (w 0x6e4117802d0c99 0x65c1848249037e 0x79400287530f32 0x65c27e830509ba))) (q (q (w 0x271c3ab84b10f32 0x1d1c0b8875d09e2 0x1bbc201874f04a2 0x1d240b6875f04a6) (w 0x172c00287531226 0x1d2412986ef07fe 0x1d7c00287531226 0x1d4211ac17102da)) (q (w 0x193438780e3120e 0x1b240918221109e 0x143a98235023e 0x1d5c27289c68b6f) (w 0x16dc3b0875d038e 0x8d40b880050ea6 0x1d7c525816d0ebe 0x16489874902da))))) (q (q (q (q (w 0x5c44e384fd0ead 0x16dc377417189c6 0x140b887610b22 0x1d240b6875f137e) (w 0x1c37a40059226 0x5b61638358800f 0x1d920b8c37303d9 0x103c4fb41c787ea)) (q (w 0x8d620189f083db 0x22ea163c253000d 0xfec39743598af6 0xc6628883188b23) (w 0x5ba115c57d0455 0x15f44c8416f89fa 0x14a628885288b6f 0xebe1d88347075d))) (q (q (w 0x3f607e800f0201 0x4063bc807510e1 0xec64af876707d9 0x17321f6c1770af1) (w 0xbc426445cd800a 0xf9402284d08c37 0xa540b682f30a66 0x153c24383450c96)) (q (w 0x18a6002887d0b7a 0x1262317c54f10f5 0x3fa23bc58308ee 0xf9231cc013001a) (w 0x3e44e4464d85e2 0x496205812481f3 0x1cda01dc1710075 0x1f220b8c48108f6)))) (q (q (q (w 0x1aca33ec39b072e 0x1b8c00a8011002e 0xf4c16a87a68d67 0x142d08523079e) (w 0x7cc0fd85468b43 0x151c0eb852883f7 0x7a413046d38a86 0x54c0a281470416)) (q (w 0xbfc4ae414582aa 0x1a617080688417 0x41c130c97100ed 0x121c30b46e3882a) (w 0xf72377c0050906 0x2a1eec5590aca 0x143d3400b800a 0xa5600282948ab3))) (q (q (w 0x175a2e8c0050ba1 0x142ef45d7800a 0x72600281c88bbf 0x177230bc0050c2d) (w 0xfe43f44005800a 0x104437e45dd8e12 0x21c22eec5dd07ee 0x20c36f46f581be)) (q (w 0x101437d470f8e02 0x141c03b472f8f9e 0x37c07488708e8f 0x1d2e31e86668e93) (w 0x1cba3a7c4fb1379 0x1372397c5810bba 0x1d46258819709fa 0x1d4e2ef860d031d)))))) (q (q (q (q (q (w 0x151a3aac3fd1089 0x543554757872a 0x1d663f880170022 0x1da3adc2950689) (w 0x34438d475d92d6 0x140c26e475f81ae 0x10b409947618ace 0x199422440c7818e)) (q (w 0x61425f41338baa 0x66418484de885b 0x91c0c888c68333 0xb4c3ad44498496) (w 0xa94245873e8ecb 0x1e9e28d89408ecf 0x1fc41fe87670fc9 0x13823d3c9290f4e))) (q (q (w 0x9443ba4841832e 0x146428f88ca9087 0x12ec13484bc908b 0x9a628e8519069a) (w 0x146c12887510ee9 0xc2a3d3c7a71012 0x146c3bf484f809e 0xabc422477f8a3a)) (q (w 0x15426d48458556 0x217628e851b09ba 0x146c0cf896309c1 0x314318487b8a3a) (w 0x1e8c11f856b018b 0x8fe2be851d0a3e 0x1e9c3c682ab10f6 0x1e8e3d3878d0452)))) (q (q (q (w 0x1f923d3c47b0eb1 0x15b42da487b8c86 0x22ee23d87e49117 0xa9439f48c78eb2) (w 0x237627288049197 0x201440ec5931039 0x20bc3d187fb052e 0x12ea422c845101a)) (q (w 0x147428c82df0af6 0x1fec46e8844920f 0x147c44548458f46 0xabc50f488b8a32) (w 0x244e42288090ade 0x1d5c4e5892f0fe1 0x1f1c362865b0916 0x164c29985050b82))) (q (q (w 0x13a4152873f0b12 0xa5c1ab8353069a 0x20142b7888b101a 0x211440489130eea) (w 0xabc15587a30ff6 0x10ec23b42ab841e 0x9443c642af82ce 0x12fc16883d28f47)) (q (w 0x244e2b78a10908b 0x9a62b7890104d1 0x185c0c689d109a1 0x168c0ed825b0a46) (w 0x20643eb84390b4e 0x272c40e82690b0a 0x11fc40b887d1042 0x1a34345847b08f2))))) (q (q (q (q (w 0xd3410787c70eae 0x1eac287835706a6 0x1714406859309d2 0x244c45d418d8a66) (w 0x90c3c6418d831a 0x634287c80904a2 0xd4c1a681070eb2 0x20143ba82ab06ae)) (q (w 0x9b421888d4831b 0x1fc2345c80d056e 0xaac287468d820e 0x224c39f450f8eea) (w 0x179c12784810f1a 0xd5c1a9834d13d6 0x185a3d5c56f1176 0x1eac3ba48938a4a))) (q (q (w 0x1dd4346850f031a 0xd4c1a687a6831b 0x1714445450f86ae 0x20344b2888a9177) (w 0x3c4092488b83a2 0x2356044896e824b 0x25944a0c2530f19 0x14640e8851f0b6a)) (q (w 0x279c347495d901a 0x171c3ac839b106e 0xd4c10f86b3041e 0x2374299834d06ae) (w 0x25724afc18d100a 0x2576406895f0aea 0x1fc44afc9770f8d 0x196c41b839b0732)))) (q (q (q (w 0x1acc10785830d4a 0xd341ab8353043e 0x63440288dd0a66 0x1e9a4aec95d0e0a) (w 0xd5c1a9834d08ba 0x1f9428f85190b66 0x48a3d3c56d13d6 0x11c44ff8417036a)) (q (w 0x14642d98357069a 0x171445d82910a3e 0x20344ae88090ada 0x20242e287a7031a) (w 0x11c20dac80d12ba 0x163c3e38413120e 0xd5c1a684e309ce 0x104c20684708f4f))) (q (q (w 0xc72483c357069a 0x1f9417883df0cb2 0xd343eb8471125e 0x21ea497c43106ae) (w 0xe64031892f0f66 0x1c9406889070f8e 0x6d42f3879f0f4e 0x16cc44582910f1a)) (q (w 0x20242b685c51176 0x147c107880d12ba 0xd4c10f86b30a32 0x634402834d06ae) (w 0x1f941788316836b 0x141c2e9826905a2 0x2294188851d0a32 0x139c1cc85470d1e)))))))) (q (q (q (q (q (q (q (w 0x100446347a78a66 0x1e7c3d387c70826 0x1e7e1ab8353069a 0xe6c3f8868b0951) (w 0x205c32d88370716 0x14cc2c1869f0d4a 0x1a2e3cf88090b3e 0x147428f83bb0ad5)) (q (w 0x1a2a3d9c57f0452 0x20143cf880911ba 0xd5c1a9821f0d66 0x83c155818d069a) (w 0x21e436a468b836a 0x244c134468f8d1e 0x22420c812284d3 0x1acc3d3879f8f8e))) (q (q (w 0x20141a6835706a6 0x20dc1cc895e90f7 0x172c2c186a50cb6 0xd4c359887b1012) (w 0x167c299834d06ae 0x1e7c404487b900a 0x83c43d84e509ce 0x6d40c68805043e)) (q (w 0x1724463479f8d16 0x139c40487c71226 0xd5c1a9834d09ca 0x126421c87d690f7) (w 0x1a544e586751202 0x5a4285854708f6 0x1e9c3ac87c70736 0xd5c1a9834d0b92)))) (q (q (q (w 0x25023d3c87b0a66 0x20dc1cc87c70b6e 0x20242c186a50cb6 0x14cc28c887b0f4e) (w 0xac43cf85e7100a 0x87c35981b50d16 0xd4c1a6820f031a 0x161c3fd418d86ae)) (q (w 0x13e43fd41b5831a 0xff42c742b1831a 0x96418587f10b92 0x146c15884db10ba) (w 0x6343fd851d06a6 0x172420981b48563 0xac427f82590fe2 0x6343fd851d0a36))) (q (q (w 0xac601b82e8836b 0x1e3412581971085 0xaac0c687fb0486 0x12ea0c6c1b51012) (w 0x46a0dac4bd0642 0x3bc31842ab81d2 0x41c03b432181c2 0xd5e071811e869b)) (q (w 0x9b44b285930355 0x147c2bb85b28b0f 0x21fc1f5451f8a32 0x147428d88408b1f) (w 0x100c042833a8a37 0x16de06f86308a3b 0x179e2ca84350b45 0x682345c87f07e1))))) (q (q (q (q (w 0xc32359c04d035e 0xbc43e3479f80aa 0x10561ff84150fca 0x143a29bc5370c2d) (w 0x1f92287c8db0b92 0x13e4134c50f04d2 0x1e9e28382688a1f 0xa943e3c4810e7d)) (q (w 0x1eac3f848378486 0x1eae3d38775069a 0x161423d86bf0fc9 0x1e9c2e487f104d2) (w 0x47a134c50f0f56 0x1b24090450f81da 0x1eae1d983ce8f4f 0x2022420c0530619))) (q (q (w 0x210e3ba826904aa 0x21762cb826f0b49 0x1fea421c8430e09 0x138c272887b8efe) (w 0x147e22e851e9117 0x2014134888b1011 0x2824186488b9086 0x151c0eb85429177)) (q (w 0x231e21b849883af 0xa228dc51b0ff5 0xd7c2a148db8196 0x1a7c40b85230b46) (w 0x1c92480c6a50cb6 0x7460e882890b0e 0x1ecc42c87d7047e 0xaea11fc8430452)))) (q (q (q (w 0x39c3184587854a 0x7443eb874d0052 0x1a7c43388170566 0x63424585830e7e) (w 0x1e34114888b1086 0x9a4404870504a6 0x1a7c40b823e831b 0x222c129878d0b06)) (q (w 0x74613488090e0a 0x1f9424588cb0319 0xc84014418d83a2 0xfaa0e8c18d032a) (w 0x1b2408f8221018a 0x3160c683ff0246 0x8fe2e384650aad 0x922190c5331331))) (q (q (w 0x7461a6822903a2 0x63417584150a35 0x146e0c584d0882b 0x5ac3fd89831009) (w 0x160c34e887d0ece 0x5ae1348809082a 0x1f5c06c89fd1435 0x171c11f851f0e4a)) (q (w 0x20243c6816b0a32 0x8fe1a681d104d2 0x1f5c20ac27512f5 0x18c406f80e30e4a) (w 0x47c364812300e2 0xd340b5823f101a 0x9a440481d10f1a 0x3143f2416b831a)))))) (q (q (q (q (q (w 0x2022062c7f102d6 0x21ec062826911ba 0x314271868d0eea 0x5ae2a484ca818b) (w 0xaaa0e8c47b0189 0x7f4265423f80fa 0x100c48841fd83f2 0x9a42c188088a33)) (q (w 0x155e2b483f08a3f 0x16de0c680e90b6d 0x1e8c346c8370189 0x1dd4382c2691012) (w 0x31443387c68e9b 0xfc22dbc5b70ecf 0x18c41e1822f1176 0x16dc08d807d00e2))) (q (q (w 0x7443f2835311aa 0xc322dbc74d031a 0x92c1f8819711aa 0x233c39f83b3054a) (w 0x147c34f88390902 0x3140e887e506a6 0x16dc392874d031a 0x1d343b3868d0f1a)) (q (w 0x31451587d6818b 0x3160e887e5031a 0x138c3bf88dd0ff5 0x20243828775018a) (w 0x199c22540c584d2 0x171c39c418d8c7a 0x74614588fb057a 0x1b4a134c89d0e89)))) (q (q (q (w 0x150c40143538a66 0x147e10782b88897 0x7e00f83150b99 0x1da0a8c12d02a1) (w 0xbb43ad45b784aa 0x171c15e42ed85aa 0x67c26f45cd8516 0xa7c15181d28c63)) (q (w 0x202a333c0c5048e 0x130a346c5111192 0x5b434b47058a5a 0x110c21a861e8e4b) (w 0x1f0423287188e7f 0x1d6e02881a08e9b 0x1d9e3f784650e45 0xbb616982f305d9))) (q (q (w 0xf92004c0310011 0x17cc1bd84890216 0xed4002800b068a 0x2e06780db000e) (w 0x36e3fb85790f0d 0x66a085c88307a1 0xa940ac80a5015e 0x384355848b0e72)) (q (w 0x1bfc3fb87871372 0x41c12885b708f6 0x16dc37f87871346 0x1c920cdc10704a2) (w 0x1e1a1bdc5bf0a66 0x944083819b0452 0x157c25d419b88f6 0x16fe29681888913))))) (q (q (q (q (w 0xa9a0e9c0c503a5 0x31445c42a7818a 0x12be06284ae8be7 0xa12392c0c511c9) (w 0x3144564285818a 0x193e062864e8eeb 0x25d23bfc0c512b5 0x314437478d818a)) (q (w 0x1ece06289448f47 0xa0a33dc0c50cf5 0x3140084283818a 0x1e5e06287968023) (w 0x1eea3d7c0c50f5d 0x31400a47bb818a 0x5e0628016802b 0x2852180c0c50601))) (q (q (w 0x31447947c7818a 0xafe06282be8faf 0x512307c0c50c1d 0x3144934145818a) (w 0x112606284488fcb 0x1262062c0c50325 0x25ec38f419382ce 0x8a443685b904da)) (q (w 0x41c37f87870afa 0x32c0d182510b6e 0x1fc60d1819b08f6 0x1c7a3fdc43913dd) (w 0x15f4114893f0b72 0x9442db86ff0f0e 0xd343f887fb0346 0x4435645b78346)))) (q (q (q (w 0x68c2db819a8b73 0x16de10a877e8337 0xaf23f8c1910c9d 0x542dc47fb841e) (w 0x66c03b45b9802e 0xacc30e82be900b 0x203615f82b29013 0xa0415f4837854e)) (q (w 0x236406589ee9087 0x21b60bd81c090b3 0x17362e6827d057d 0xaf415b829f057d) (w 0x19ec15f879a90df 0x1cc23cdc86f0502 0x201243dc6ed01ae 0x288a445c0cb0052))) (q (q (w 0x35c3c348ad89fa 0x1a8c38c48b98dfe 0x1bac06c86f29177 0x5fc32e48cb91ce) (w 0x15f40bf88ac8cbb 0x37c07486aa91bb 0x1d14433867691cb 0x15f432e48e78ef6)) (q (w 0x161a479c2890cbb 0x4b440645879086 0x210e2848338901b 0x1ab2483c12b0289) (w 0x51403e80710256 0x1e6439d41458236 0x249e1178a089223 0x74a497c9770f99))))))) (q (q (q (q (q (q (w 0x140c25a429f853e 0x25064338654896b 0x251634c8503107d 0x2272479c8f31009) (w 0x1974327895b8322 0x122c40288f30e1a 0x20da445c88b127e 0xacc10c8147025a)) (q (w 0x20244ad877e825b 0x24ac3898147854a 0x201444586f30e62 0x160c34f88390916) (w 0x222e1148666906f 0x259415181911275 0x30c425423b8476 0xa2c0be86ab057e))) (q (q (w 0x219c152822903a2 0x5f639c87f701b6 0x19744b2819104d1 0x20dc11d817d0b9a) (w 0x746402847b0916 0x21ba134c0c302a9 0x1cc42c3c5c70b0e 0x20140e887870f26)) (q (w 0x74641b848b08f6 0x3bc00c88670e19 0x24fc01480eb01c2 0x8ec014c8db0916) (w 0x5f42e688e681d7 0xa407580e101de 0x11ec0cd81d1100a 0x65c35940298916)))) (q (q (q (w 0x386159811b0322 0x512075c2a50496 0x25ec44487130862 0x122c39880eb04da) (w 0x3be01481d1100a 0x3a406f88670d59 0x3bc065893f0e26 0x1e1c39885870f26)) (q (w 0x201423d848b0052 0xa8c14f402983a2 0x5162e3879a81df 0x1d920bec465120d) (w 0x35414a41d185aa 0x251432a423b819a 0xb044624295859e 0x119629c85c0853f))) (q (q (w 0xc6a2e6c9070ca9 0x16f417983e5007e 0xfe35388e30d3a 0x25c2179c92f0fed) (w 0x1d42359c71910a2 0xc7a3b2c7990cc2 0x32c005835f121e 0x20e42de88e307a2)) (q (w 0x1a7c34e86a7007e 0x120c01483b50b06 0x161c4004805821a 0x129c2e3870a906f) (w 0x35c45c800b0886 0xfc41c85bd07a2 0xed42c1869f0d3a 0x120c23d80290466))))) (q (q (q (q (w 0x16041f0841f0862 0x2e40283c70622 0xbc441b81971139 0xed40058a2e807f) (w 0x46c03e85cc8017 0x291c35188bb0e66 0x201606580d90b9b 0x122c01483b50216)) (q (w 0x27b2085c00b0862 0xed408587c10112 0xed4517800b08f6 0x4b4439877e8017) (w 0x32c465887b054a 0x160c34f883907a2 0x122c0148233076a 0x1c2a005c4310016))) (q (q (w 0x2c517410b8b0e 0x2e0cd8077076a 0x4b6153861d03a5 0x1876152877f1011) (w 0x2032404c9a70e4e 0xc84390480d8efe 0x5540c58197101a 0x20244d382a5113a)) (q (w 0x11142c1869d10fa 0x20262c388108643 0x1140c781f90b81 0x14cc30d84d10a92) (w 0xfc1f28765106e 0x1a742de887d1042 0xed419088090b06 0xd84309860b0336)))) (q (q (q (w 0x2c16084870906 0x37c4a0403f934e 0x111435985cd01d2 0xbca022c9770862) (w 0x11ec01f80450b0e 0xbac488403f8916 0x2822022c3e50c9a 0x5b439d85550446)) (q (w 0x1141f187411342 0x1a7c2c9848b076a 0x1a74410887d0b7a 0x25dc39940458b06) (w 0xd84325848b008a 0x11616084870906 0x122c02281450e89 0x3aa01fc00b007e))) (q (q (w 0x22244f7826d0196 0x20440be8678808b 0x5f603e8727148e 0xe6402387650e1d) (w 0xf9418e817d0c52 0x21f447182ed00ae 0x36448e80050b7a 0x1a7435380cb019e)) (q (w 0xa41da858313de 0xb544d3810d0582 0xb04169834505a6 0x121c005803f008a) (w 0x1d3440240058906 0x1417989ef01b2 0x11ec0148977008a 0x1d02002c03f0916)))))) (q (q (q (q (w 0x20c18e86cd0732 0x247447182ed00ae 0x160c4f786a7019e 0x1a8c39982c10052) (w 0xfc00289ef0196 0x1600584830916 0x1c7c46c886711c9 0x160c34f88390c8e)) (q (w 0x16041da83e1078e 0x122c00287390052 0x9a407f403f88f6 0x48c08f82a500fa) (w 0xf841e383110836 0x1ce401482330b02 0x11609a847b0916 0x30c355801b05ad))) (q (q (w 0x175431a82a502aa 0x1ce446c86390582 0xf1c09a83e10b02 0x63402280290466) (w 0xb04243848306c2 0xfc42c847b0916 0x16041f083c7000a 0x187437540058016)) (q (w 0x20e43238253134e 0x142c1869f076a 0x94c376400b8052 0xa4002848b0016) (w 0xa612980288017 0xa437f810b0dd9 0x2c002848b08f6 0x2e33d82b6800b)))) (q (q (q (w 0x160cd800500ed 0xc5a014c94303a5 0x132c3fc403f86be 0x1454289818b032e) (w 0x1141118248808b 0xed428b869f0aaa 0x160c34e887d0a2a 0x16002819b0ee6)) (q (w 0x1e32022c2530e05 0xc6a023c86f0b6e 0x104c2c6410b91a6 0x198426e417d8a16) (w 0xee01d84be8337 0x12d4504827b0ec1 0x17143cd4269832e 0x63216bc79304f7))) (q (w 0x3bc439418d86c2 0xa1e143864f05db 0xbce00289610485 0xa1c33381770b39) (w 0x6fa0bbc22905e6 0x83433042f3909e 0x92c28084c5107e 0x190c2490ace))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(3,548888),(4,98967322140813),(5,140754468454574),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(15,22972210321121080456060934),(20,12752109740),(29,76170886807767536089759877),(31,99135754550044025355288644),(34,83571004760117),(35,17181253789),(52,65289853509024612403519621),(53,981901280825409620),(57,140754200207513),(59,1376296),(81,62871669684270893469147278),(88,69823399128548118870745222),(90,124826203070192829086752841),(98,1040433780048076967),(99,116010960257179),(109,1008896484806754356),(112,7010609517659516248212),(117,846769649349763220),(119,1564844),(121,139102516584601),(124,959376134184804486),(126,954862087519273109),(128,74960817064825511073480744),(131,1843241),(133,6653234534862955369246176437649416),(142,972888030699487377),(144,127008090284164),(146,1013427024415490181),(150,95669055643805),(153,2150173130585465956269840052797468),(159,53198529038822694076924040),(162,16980385961),(163,11342700701),(168,855786744209186958),(181,13208422760010325221414),(182,27112816739),(183,127008023060649),(184,14362591329),(186,1315075283132653572),(187,815244448266641493),(190,1121530462734983337),(198,2515281263158786803703399991230492),(199,1324083581899038726),(201,12986944727638283100177),(204,8560329705974398263431),(205,8560329705973324562598),(211,138555311210682),(212,3449191),(213,14020088513048594579485),(218,73753182904654541010337960),(225,9224227824150619873437),(226,16040706239),(227,120960709206217),(228,1769972931565568044),(232,2150158272886700121074969509773318),(233,12483674284),(235,13577312605488242360365),(238,1139538264241610925),(239,1035945575865442438),(242,16040706225),(246,117111478493331),(250,210014908588079),(253,13577312602188096593959),(254,13208337187768711503919),(256,851249057170784348),(261,1040451924943102153),(270,37783101264009320020279328),(272,118761685328007),(277,103366643851433),(280,9335151503865355395219),(282,1040449724912705683),(283,3137845),(285,15089819494548301324294),(287,92919269892229),(288,1098994319703179412),(289,1556661),(299,297137649283476309473445183528),(300,9187550532977523703905),(304,118760745934888),(305,130857454854310),(306,1121523314164293729),(308,15503794345),(309,1433766),(312,1711436584052023325),(316,11658626014899555631132),(317,16980582569),(318,12550840489),(319,9003002018649834406021),(321,139100905971886),(322,139100905914525),(323,12685058217),(326,16980582616),(329,1728702),(330,59848063728020279710761032),(335,32039854985043498058162180),(339,12819202207),(341,86321931550853),(343,36573843403005762589663249),(344,954875284611965077),(351,12483698857),(355,8120721461),(356,108311694327940),(357,109411205955716),(358,116008275722372),(359,124804368744580),(363,1121495274604167220),(364,1459212463857246212),(365,73752777004220180550230217),(372,954875284611965060),(374,11745460393),(377,574468863360725217921069293734),(380,12027664488512367419431),(381,12027736550504854511622),(384,8043748802220925706372),(389,963883583378350214),(390,1035941177416278150),(391,16040902830),(396,1837528577592639554),(400,136904701190310),(418,15053020595190753755202),(420,112709740839044),(422,1843368),(423,113809252466820),(425,61147003104702867710948263854130954306),(426,120406322233476),(427,118761551241363),(428,1013430876733325513),(437,67707446857794294348103816),(445,15238830121263404040242),(446,1612345848116297807),(471,123159329702032),(472,972895730300952708),(482,981902380739747986),(491,990910679573102740),(494,1022438075987951764),(495,1531274456680013844),(499,2007230),(502,139100369035433),(522,4612231011162609066013),(534,1062977068563013765),(535,1139531116677685405),(548,12752093353),(549,13577299093590050144336),(562,1720442135448633391),(569,1135030266232471708),(571,4464580493531446640672),(580,1130537662728175812),(599,15503704236),(601,1121530463137751241),(603,13208377720165357969481),(604,257520848017045989605989679112),(607,129757942939812),(619,7674638263315883761806),(620,131404995559591),(647,118761551274137),(652,968384432145899668),(653,13208620918393929523270),(654,70125630574459423940616337),(655,140750240579633),(659,277331515939624790701357154348),(660,37480722203628425615786028),(663,138554371571884),(667,18777597050402363529304283675741339692),(670,123709488226505),(671,16040706222),(683,14430027955),(684,262468981064678267941168398340),(700,16980025508),(707,139103321792671),(711,14497276070),(712,1013430876867518665),(720,3791296843711222888870519410684726025014902790),(725,77682819061743790233108658),(732,981897982156111924),(735,9335119953376042066052),(743,1117012568181407864),(744,1787965337157812228),(745,1121526065158439108),(746,14352044320389790793794),(747,1823994134176776196),(748,2941257),(749,86871619936280),(750,977398225181523992),(751,1783483730447679532),(752,11400650838089163833364),(753,3547445),(754,197370525368382),(755,1711436585126027349),(756,14315015698960621871108),(758,3350797),(759,3514641),(760,3252501),(761,9298203972522273767557),(765,3547417),(767,3350811),(769,3547421),(770,3252517),(772,3350821),(774,3252519),(775,1013429776953188487),(776,1040449725517078681),(777,14499618272979467206722),(778,15200680126069894455316),(779,262470492037476332793191841836),(781,108202919607636519910301769),(783,14610298737421724516418),(784,134153036538029),(785,139104932782293),(786,136905037242564),(787,16040476847),(791,4464580494630958309396),(792,1044962122311188615),(793,3252549),(795,3252551),(796,954862087519248519),(798,14794766178158820032578),(800,126451958227017),(801,34155954825245761330094088),(802,2109568691251538281200733216997384),(803,12544348966810663952413),(805,14942340130748496445506),(807,12685058222),(808,80273342496875),(809,756685010740740136),(810,900800198816596040),(812,2793801),(813,3481969),(814,12617949353),(816,16040648878),(817,3514711),(819,1458348),(820,12950091770787864870978),(821,954843394345042004),(826,3514721),(827,1134987379439861884),(828,80273342496880),(829,16980091054),(830,109957673000977),(831,2097327),(832,12986944727638283100185),(834,99136086609449551411879961),(835,117110136520837),(836,963850593599782998),(837,14430027942),(838,208924121587804),(839,202868016422985),(840,279807698175895011507852148768),(841,140754200305817),(843,1860053722890649650),(844,1035908187637710950),(845,684627416702812184),(848,4612231011163079073852),(853,1008886589873487968),(854,810728206269186100),(856,12544222866021097381908),(862,16711950489),(863,126458334470312),(868,14496768133),(871,12544222866020157857817),(873,61147003104704681136571173945312116802),(874,206716307120201),(881,15101141145),(887,32039744295566358048260140),(890,74959193782878819228614776),(891,8486403092793753395252),(898,9335151503864080212132),(904,16711868569),(906,16711753881),(907,126455917699124),(914,140749300818077),(918,136905574064297),(919,1121515609998917656),(927,119688268305299409180672066),(931,16712015912),(932,9150292209824074612856),(933,12876304794493026664514),(935,130857387614409),(936,15973802153),(937,32038674249289998237229062),(938,139104932864215),(939,111225344864159682557190192),(940,1008926177124515936),(941,1035923583082487951),(942,136351522816152),(943,954848886466486293),(946,15503573161),(947,1139532208941039644),(948,1711436584387518493),(949,114912858194079),(950,8560239617486827618436),(954,9298258019017209512132),(959,12685000861),(966,17181311133),(970,14020088513049064284205),(971,17181409425),(972,15503769769),(973,17181941929),(975,1035941177416278183),(977,105015844151461),(979,127008090284185),(981,1531339877957410836),(982,99136086640987943144554504),(983,77380587606836832189685934),(985,140750106124433),(987,210015110414398),(988,9335065929974743187652),(989,12483698833),(995,104466222629009),(1003,140748159950993),(1010,103365905580191),(1016,103915996913831),(1021,17181409329),(1034,114860497212369227316109380),(1035,3416445),(1036,16711868629),(1037,1013430876733251732),(1038,1720443784716410942),(1039,139104932765849),(1040,3383679),(1041,118761685901513),(1042,37783101313563761341857872),(1043,119858781192347),(1044,141303955292256),(1045,8006697641899207491636),(1046,977347096280104984),(1047,25703686248),(1048,1139538264241840292),(1049,136904701427847),(1050,977365238222061640),(1052,3416405),(1053,29319845709414273399390228),(1054,1049449224297447448),(1055,1044962122311188649),(1056,1035941177416278159),(1057,7969898772232433639560),(1058,102767402575371550436532244),(1059,3449173),(1060,118761685852295),(1062,3121511),(1063,963883583378350217),(1065,14130714927699797540944),(1066,136905640345652),(1067,139104663568468),(1069,1302670),(1070,1711436585125765173),(1071,1153060609606779061),(1072,134704671678662),(1073,1121523865061351622),(1074,12752068743),(1075,11342700679),(1076,12617908287),(1077,2007206),(1078,1044931882184417416),(1079,17181409449),(1080,1116972980930379896),(1081,12752117929),(1082,3514709),(1083,9297843613625530097688),(1084,3449209),(1086,3383655),(1087,1728678),(1088,1139531666702352538),(1089,22885113960),(1090,703187724824897537175839735820),(1091,140754468339869),(1092,563016480854868028),(1093,1482924),(1094,136904768659609),(1095,972894631594893460),(1096,105013561794584),(1097,20771479616327491572077834781940203566),(1098,118760745934993),(1099,9003056067342652514500),(1100,16712007896),(1101,12617900199),(1102,1360031),(1103,1044959372659728548),(1104,1121530463204860057),(1105,136904768659657),(1106,3449161),(1107,139104933019880),(1108,257520848017045989606123896840),(1109,123314603042287727034376258),(1110,1099005315826131108),(1111,9298226493818341236872),(1112,117657945514008),(1113,16980582632),(1114,9002970490152766570589),(1115,37783433305410893599178784),(1116,8264952076524132671509),(1118,9335151507164628623556),(1119,1139538264241578148),(1120,130857454854342),(1121,97866736214040),(1123,12986944723789992796192),(1124,208915598770268),(1125,810733705034899477),(1126,1531278304836354068),(1127,12544222866021097578525),(1128,140754200461543),(1130,118210990252185),(1131,37782916796576829731733536),(1132,74961665921338910543388820),(1134,127006747828393),(1135,12987016787981905764384),(1136,1126034062429560979),(1137,3514697),(1138,8264848494286016135264),(1140,37783433282889047305846804),(1141,4949482415779595903190437416574996),(1142,114860497212360430753120276),(1143,900799097895395409),(1144,9335178535359059820717),(1146,9002984002601855197205),(1147,1044959372659425413),(1148,1302567),(1149,12617908383),(1150,117108659953811),(1151,7969952822025031950489),(1152,113945870734198511432958029),(1153,117659824562228),(1154,87421174833294),(1155,990879339733221523),(1156,14497276117),(1157,34155954825245761330159633),(1158,14020088513050473570349),(1161,16711868617),(1162,4612235505416387600413),(1163,140754200232137),(1164,136905573990601),(1165,16711950537),(1167,13208364209916567248966),(1168,98966650413108),(1169,1153057856666140759),(1170,124825649627337670324174870),(1171,15503532179),(1172,16711999704),(1173,12544348967910376710169),(1174,140754200232117),(1176,1657386792460812336),(1177,81304430810679363213336642),(1178,99136086640974748803276808),(1179,4612068869479717904404),(1180,11946737823),(1181,12752167078),(1182,562997787881807901),(1187,136904701649049),(1188,140754200305877),(1189,16711950549),(1190,127558852591782),(1191,136904701427878),(1192,16443228326),(1193,136905574064343),(1194,4612068869479717904409),(1195,8486475169637500076200),(1196,136350046027863),(1197,11745435807),(1200,136352260620375),(1203,17181909223),(1205,136351522684969),(1206,1482927),(1209,127006345150639),(1214,136349642825769),(1215,1458335),(1216,7268733317656396030084),(1218,15101255893),(1220,12987016787981436035104),(1221,126458065182804),(1222,9003056067339632058501),(1223,124807187701924),(1225,99136086640974748669059080),(1226,140753528930479),(1227,139104932864153),(1228,108202919607636519171989542),(1229,104465349992593),(1231,1359935),(1234,136903493230745),(1235,1433759),(1236,12987070831176964505632),(1237,12752224305),(1238,4612077878328240087065),(1239,208924121587772),(1240,208915598762076),(1241,1711436584052031547),(1242,118211795894473),(1243,14430150857),(1248,127008023158985),(1253,981902380337037398),(1254,118761685950662),(1255,14430150854),(1257,138549069316193),(1258,14430027923),(1259,1824016129711505474),(1260,1783483733065171010),(1261,1008921229187940551),(1262,73752444949314404689027219),(1263,1035914783298019358),(1265,1433769),(1266,936845489248256133),(1268,11812462653),(1273,7785431306752970793092),(1274,972888032578576517),(1276,206716307038281),(1277,14497276051),(1280,118757524643975),(1281,130857454854319),(1282,945894393487081021700865450057),(1283,118759403757715),(1285,17181409439),(1286,118761685459079),(1289,104466222522513),(1291,9335025395928628043977),(1292,1139528917520589001),(1294,1013430876934611145),(1295,140754200461481),(1296,118760745934983),(1298,14698610903),(1299,900782054793936963),(1300,136905573990569),(1301,14430150809),(1302,1139538264241643693),(1304,118211795820692),(1305,990910679573217476),(1307,136903627808937),(1308,1360019),(1309,16846086342),(1311,12544348973408069525524),(1315,92919001415815),(1318,990909030104375444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb41afc47b0f0d 0xc821f1c0050f22 0x15bc1f14321832e 0x287a1f1c0050f22) (w 0x5dc1f1441b8ade 0xa1e143865c82ef 0x173a1f1c17b117d 0x21c225ac3a1074e)) (q (w 0x1316523811b00fa 0x74a102c20503a5 0xa0c115898f117e 0x14240de81c103fe) (w 0x5f20ffc17f0112 0x148c449422b8ae6 0x140614887128507 0x16e22aac2e90ee9))) (q (q (w 0x12fa230c45108c2 0x1676284818105c6 0x47c262849d120d 0x13162b28774893b) (w 0x2262224c2a70891 0x1bd424e45b78a0e 0x1d9224ec23f10ce 0x2562135c19704d6)) (q (w 0x164c48a8729093a 0x127600281770fea 0xacc3bf89150e3d 0xa9422488730432) (w 0x1c543e044498b26 0x173624587388b7b 0x5dc24e85c90892 0x127610785468893)))) (q (q (q (w 0x1d0a305c27512a9 0x182c394848b028e 0x5dc00283b50e12 0x51c39c461d8b92) (w 0x1bfc305848b0e3e 0x5dc1da84490c3a 0x51c4148812828f 0x12620a3c47b000a)) (q (w 0x932224c1690736 0xaa60cb87650552 0x1ca413680d9126d 0xed4409804710de) (w 0xed6002814702ee 0x51e1da81470835 0xed62e3847b0fe9 0x7418d460b800a))) (q (q (w 0x182e3058146803b 0xf3a30ec0a903a5 0x23ea0c6c3d1031a 0x1e6c0a34629843e) (w 0x16ca305c60b0c9b 0x15d429582dd0912 0x1a8e07782b48913 0x51e30585c5028d)) (q (w 0x51c20d464d8c9a 0x106620c89168d67 0xf1c248883d0839 0x15b42c4828d0b02) (w 0x41c37f46f587c2 0x1bc637886f50e1f 0xada2e6c2a50b99 0x1bd644387af0546))))) (q (q (q (q (w 0x1ce415289a70015 0x1bc423d89970916 0x19fc33d400b8d66 0x2e2e2800a8de3) (w 0x1072396c24f00ed 0x1d362c585890a0a 0x1d320e8c2c103a1 0xf1c1a685c50ada)) (q (w 0x2c08686b307c2 0x2c27188b28017 0x78e0f181888017 0xa3c160c0ef095d) (w 0x7760ee80ee8e9b 0x8a42bc81830ccd 0xadc0ee82bc8af3 0x3bc4ca8a0283bb))) (q (q (w 0x12c40ee828f0cf6 0x11ec08387f483bb 0x2c002860b0ef2 0x1ebe516888a8ec3) (w 0x16fe25d85bf0981 0x7763b084e303b9 0x1fd22dfc5750b7d 0x1fd42e3879b069a)) (q (w 0x2026005880588f6 0x1eba3bcc79b0ef1 0x85415a47af8962 0x1da15ac76501de) (w 0xafc0df480d84a2 0x20243cd880c906f 0x1e3c2798762907b 0x12c41f182b49097)))) (q (q (q (w 0x1ff627987fc856b 0x1e243fe81ff0ee1 0x1d840ee87010f86 0xad20eec83d1012) (w 0x13c43bb864109c6 0x1d3432041ff89ee 0x20243b081dd03fe 0x171c23d87f283bb)) (q (w 0xad603b84f303ff 0x1d823a6c7fd0ee1 0xad60ee8809056a 0x1dc617181811159) (w 0x1ff625883e30581 0xad63b082b509c6 0x171c15a847b0fd9 0x13cc40141dd83ba))) (q (q (w 0x2c49142b58ee6 0x1dda279c00b076a 0x13b427281ff0f36 0x7fe0ee84f3000a) (w 0x64441b44f38de2 0x2c1da84f28de3 0x224378867a89e7 0x13943e487770e0e)) (q (w 0x13cc00284e309da 0x7fe0ee81ff0502 0x7fc27984eb0009 0x80c50141dd83ba) (w 0x66e0cd84de83ff 0x65c1f680ef0489 0x4344b542458452 0xed21f6c00b03ba)))))) (q (q (q (q (q (w 0x94c3c743b58016 0x4400a865489e7 0x19743bb4655802e 0x1e22378c25509e6) (w 0x1dc129878104d2 0x1d323b0c00509ca 0x1d8432e84e30f5e 0x954378800509ca)) (q (w 0x1da378c1dd1012 0x954147867b05da 0xbb60ee88090de2 0x2e00583ed0ef1) (w 0x2c00284f109e5 0x2e1da82ed03ba 0x65c0ff853b05e5 0x12c441f87650ea2))) (q (q (w 0x1904271877703bb 0x2c00284f709e2 0x15e4176831107c2 0xbb616e88bc8017) (w 0x12ba0e1c1c303a5 0xa9c0e142f3854e 0xa20e1c5bb0a5a 0xd343c34029854e)) (q (w 0xfb629a8536876b 0x1562105c3fb0415 0xb0c00f42c5858a 0xa0e2888282803f) (w 0x70a161c51307d9 0x170c4a441c38aea 0x7e021801e87db 0x241a279c3ff0f4d)))) (q (q (q (w 0xa140e1453581be 0xa1628885a08387 0x157c2cd83e303a5 0x83443245378386) (w 0x1e643b2853b0616 0x266c09645598ea2 0x4bc0aa4579854e 0x1c6406c87808b37)) (q (w 0x170e2b382468b43 0x1e22378c20d0ec9 0x1f0a3a6c78f09ca 0x229a3b0c7c909ca) (w 0x1de6005885709f2 0x1d723d3c03507ad 0x2ac0ac47798ef2 0x12c427d889e8f5f))) (q (q (w 0x20262c0875c8f87 0xe8c19e47798ef2 0x12c40c088f6907b 0xb3c165883e90a3) (w 0x1bc63788750907f 0x1de63bc84fd0ff9 0x150a27fc4ff1145 0x5c16447fd89e2)) (q (w 0x216617382e5002a 0xbb2233c4670b71 0x1154233486f8aca 0x17362e6824a88cf) (w 0x1aae07180f10d55 0x1732439c26b0699 0x21cc3fa880d032e 0x21ec439878690f7))))) (q (q (q (q (w 0xf52439c779103e 0x21ee2bb8455077a 0x1d72443c0e30cf1 0x18c3e5488b8466) (w 0x3cc37f40638dce 0x224e2078a1681e7 0x1d8244cc40b094d 0x158c11e46418c82)) (q (w 0x8f6145885f02fe 0x562251c39d0945 0x594380405380a6 0x10fc24c47618e42) (w 0x2ec0f480a290bf 0x1eec05680a283d3 0x2b614782810cf6 0xcf2145c28b0a01))) (q (q (w 0x3cc3c34085810a 0x11ec3b7880d04aa 0x14061c9885e81e7 0x12ba3a5c74b0899) (w 0x217e152876f9426 0xcf2443c0f1110d 0xb7c20780890a12 0x1444289844a914f)) (q (w 0x22ce12987888897 0x227a45dc2eb09a1 0x139438348bd8a12 0x21bc44948bf8e02) (w 0xce41bf81df002a 0x103c04488a710f6 0x22fc437c2df0aee 0xb3243dc4e30c82)))) (q (q (q (w 0x13ac3c048938022 0x117444c48c58f12 0x234e1a680f29133 0x236e19e804f0669) (w 0x42608482f71249 0x1ce217bc50910dd 0x1344245818b113a 0x1f0417887f30a66)) (q (w 0x160c34e887d08f6 0x11ec1f086ff05ee 0x51446942f791a6 0x234c43d82f7028b) (w 0x171c11e42f787c2 0x1e1c0bf80da847b 0x36e23d859f04a6 0x15dc11e85871241))) (q (q (w 0xbdc12980db08ba 0x171c44c40db91a6 0x36c380847b0fda 0x15dc11e88b285ef) (w 0x36c3f682f708ba 0xaca06dc8d308f6 0x65c49d423d843e 0x36c122887285ef)) (q (w 0x36e0a280f308f6 0x1f12079c887023d 0x200c15a84f102de 0xbfc28184de828b) (w 0x200c1ca844a848b 0x161e2028862856b 0x10e4269884d0d19 0x163c3ea82eb0316))))))) (q (q (q (q (q (q (w 0x14542898a2b07de 0x100c3e2484d9016 0x21e42c184eb109a 0xfe4287484d8d6a) (w 0x10e422087d50e46 0x202c42688638d1a 0x1e2c0cb880c909b 0xa5c437c2430496)) (q (w 0x145c35788210b82 0x21343fc88630a26 0x884328484d9016 0x47c364812301be) (w 0x218e1ff82750e46 0x218c3c5865d0699 0x1fbc40589af04da 0xa4c1f54863909a))) (q (q (w 0x170443dc29710e7 0xffc43186af1042 0x144c28b884d0fde 0x218e1c38158909b) (w 0x120439e886f0f3e 0xfc41ff84030fde 0x91c2b4824b07d6 0xec401b833890df)) (q (w 0x1f1420185190112 0x138c27684eb0ee6 0x144c26984cb05d6 0xf8c07743b18a2a) (w 0x1e2c2c1880d09c6 0x62c12485670452 0x5142c143b18762 0x21e40d483b10ff2)))) (q (q (q (w 0x21bc14b85c10d86 0xec642685130a2e 0x21ca276c4050519 0x17942664519880a) (w 0x163427184d50ff2 0xfbc1f582eb0ab6 0x101428a85130a2e 0x163c28c82970316)) (q (w 0xec440344cd880a 0x1e641a643b1899a 0xc4c26487f9060a 0x21f432d83d30ffa) (w 0x1a7c34e86a51072 0x144c28884f10b06 0x201a266c0d30a2a 0x11743ea84cd0eaa))) (q (q (w 0x133624884310ece 0xe2c403868f0ff9 0x133425384a907fa 0x13362e385130a22) (w 0xfec1ce85c70955 0x1c0c40184cd0f8a 0x26aa266c7e30762 0x1704498826d052e)) (q (w 0x205c410865b0b4a 0x1b5434f869d0d4a 0x202c28985170a22 0x1a3421885908a33) (w 0x1f142c1869f102e 0x5143fc45198a32 0x516401851909ca 0x12ae1fe85c90955))))) (q (q (q (q (w 0x12ac2c5837f10c1 0x51440383fd0b92 0x1e7a0a2c7e3099a 0xfbc48d858f1252) (w 0xa1c3c544ab87fa 0x12ac4038253069a 0x5143f183b10e06 0xd342e4841a828b)) (q (w 0x95414387728957 0x1dcc37882f6899b 0x200c27384f50ff2 0x138c2c684010f8a) (w 0xad43e242f78ae6 0x132c3fc84b30a33 0x1b140d4865b05ee 0xa5c0c585c10d86))) (q (q (w 0x144c28b82430492 0x201c2b982290a2a 0x1c0c3f787e3099a 0xbdc022878a85ef) (w 0x1163f183b1028a 0x1cf2259c55712fd 0x1fe2266c4b30902 0x92c0c5826509a6)) (q (w 0x10e430a887d054a 0xbac28a85130a22 0x1d943fc44d381ae 0x1b4c3b984e712b6) (w 0x19cc452865b0d0a 0xcfc1a088df0ce2 0xe543d485130686 0x141c29b433f9006)))) (q (q (q (w 0x10ec391872d12b6 0x134c405833f0862 0x120439e88190faa 0xcfe17587c50f16) (w 0x1eec1c3837f13c9 0x99402a879f0ca2 0x25fc125822f045a 0x5a439e86e1054a)) (q (w 0x201c266833f02c6 0xbdc02288071226 0xec438181450fde 0x1dac25240458fc6) (w 0xeac061898080ab 0x12940aa815907b2 0xb7c02a8859077a 0x129a02ac2e705ca))) (q (q (w 0x2c3c2414588a2 0x94c3f442f78f06 0x2c335433f8dfa 0x1e6c1a6434181b6) (w 0x14b40f743438b8e 0x2b614880ac8763 0x1ae4e5800b00d5 0x15d4260856507d1)) (q (w 0x129e284834c88a3 0x604260802f0375 0xf6c2148474899b 0x322269c57f07ae) (w 0x1702289c3c3045e 0x13e42604237846e 0x145e3bf814a8a2b 0x674257820d04c5)))))) (q (q (q (q (q (w 0x99443545378396 0x1f3c39785870b1a 0x161e27c810d08f6 0x161e2c389470fa1) (w 0x16dc24586bf0f9d 0x13433545878b0e 0x48c11786c90496 0x161c39a897f054a)) (q (w 0x1cbc23d87d08b0f 0x105e0868587082e 0x22ba2c3c77f056d 0xe6436e458b805e) (w 0x1e1406d82f68b1f 0x179620285b68b23 0x123a01fc361007d 0x118c50e43618cd2))) (q (q (w 0x123e1dc83ce88c7 0xfc200cc2750031 0xdfc1864615861a 0x19a64cf881c8ca3) (w 0x1a841e746719042 0xdec32d86d28d1b 0x13c42c1869d0d4a 0xb4c291881486f7)) (q (w 0x132c17c84c88d1f 0x1a8612a869a85f3 0x1a3a35fc4e30ee9 0xb2c1f8468f8886) (w 0x3542eb46e1859a 0x82429f45d7819a 0xbe2104c4df09b6 0x21c2397c61f0c6e)))) (q (q (q (w 0x2a43bf473d84a6 0x1afe2be86be8ecf 0x12623b5c2090d31 0x15bc3ba4115822a) (w 0x1e6e2e787738a0a 0x1ea6206806b0ee5 0xd24167859f0ee5 0x14142df47d58592)) (q (w 0xb2416787d50cee 0x21c23eac1a30466 0xd5432a87d504a2 0x21c23eac349069e) (w 0xf543ba840d0682 0xb24167857b0a12 0x195437089cb059a 0x194c1a4834f06aa))) (q (q (w 0x21c1d647f98faa 0x1424405c3350672 0xd5432a82cb0592 0x1f543298349069e) (w 0x3ec0448842902b 0xb241ed881508be 0x8cc32a82cd0596 0x15ec3fc87d50ca6)) (q (w 0x1fe61aa8349069e 0x21c41a085090ee9 0xb3c2bd87f9081a 0x195437089cb0592) (w 0x194c1a4834f06aa 0x139414a47f98faa 0xb3c3b988710c16 0x194c32a82cb0592))))) (q (q (q (q (w 0x1ac4e5866b0faa 0xd241aa86e10ff2 0x8ac4054295869e 0x195428582cb0592) (w 0x1ab41a4834f06aa 0xb2416787a9052a 0xd3c1aa86550dc2 0x15fc3ba422b8692)) (q (w 0x1ab435f81770cd6 0xd0416782c9052a 0x8ac43886e11396 0x14241a4834f06aa) (w 0xd541a4834f0caa 0xb2447f86a082ef 0x143358653059a 0x195420786a08457))) (q (q (w 0x194c1a4834f06aa 0xa54356822b02ee 0x272c002866b02ee 0xd541a4834f0dc2) (w 0x195416482cf0f36 0x167c1a4834f06aa 0x182e20683d48457 0x182c11485ab1259)) (q (w 0xd0403585cf081a 0xb24167822b0cee 0x195437089cb059a 0x1ab41a4834f06aa) (w 0x14335406b852a 0x1ac2b9857f10e2 0xd241a786e11396 0x1ae14a86ad06aa)))) (q (q (q (w 0x1ac27184e90ed5 0xb2c16781770ca6 0x141c3ba406b869e 0x11ec4e54177859e) (w 0xd241a7822b8dc2 0x1acc4e5429586aa 0xd541a4834f0dc2 0x1d641a6806b09ce)) (q (w 0xa541aa8349069e 0x15bc27c87748b57 0xb2416785ab0d32 0xd3c37089cb0016) (w 0x1ee2167c3550692 0x5da2d5c7590812 0x19ac2b883490592 0xa542d54177859e))) (q (q (w 0xd3c164835502ee 0xb3c33582cd0692 0x8ac3ac4177869a 0xd541a4834f02ee) (w 0x8ae299861a82ef 0xb3e34d81770e79 0x208443e84f11409 0x19dc03586d50d3a)) (q (w 0x272c0bb88710682 0xd541a4834f0dc2 0x16ac46e86988b57 0x194c16786ad0592) (w 0x1a6c0bb887104aa 0x1d642058a32859f 0x19ac16782cd052a 0x21c403584f1000a)))))))) (q (q (q (q (q (q (q (w 0xd3c37089cb02ee 0x16ae16483550692 0x10c422f80190b4d 0x102c47f86ad0b56) (w 0xb3416482950eb2 0x205c27880050cd6 0xd0433b86d50d3e 0xd241a786e11396)) (q (w 0x1ac0bb887106aa 0xd0433b8593059e 0x1b844e5817710e2 0x661aa834f0692) (w 0x1ae19a88970ee9 0x1a220bbc0f107b5 0x23a214ac07100fa 0x178411c854d0aa6))) (q (q (w 0xe3c21e8498859b 0xe601c87a6859f 0xd0605f8383016d 0x1ca1aac2170efd) (w 0x8b40e940738b92 0x113c008454d8cce 0x277201cc03908b6 0x16a22bfc3bf0afe)) (q (w 0x129213bc2770a4a 0xd7416c45ab880e 0x15bc258851486bb 0x5de17081768a2b) (w 0x22ba170c45f0b55 0xb8c2ce833d0746 0xd1c1a884748b3b 0xc0417e801088eb)))) (q (q (q (w 0x1ab411880c485fb 0x1dc40cc83e3048a 0x212c3a685750962 0xe842dc40c589c6) (w 0x244c17b4231874e 0x9163c98781078e 0x1cba180c63713b1 0x24621bec98906fa)) (q (w 0x1e042c0882b10aa 0x244c3c24245848a 0x14dc330826287c7 0x16ae23c86d284c7) (w 0x23443c4871705de 0x19cc169865b0b8a 0xe5446f84b91152 0x1df421d878f09ea))) (q (q (w 0x91403388550f26 0x1c4c0b282d70ec6 0x11ec311878480cf 0x3407d42458f26) (w 0x19c122878281f7 0x19c27686f280cf 0x19e23d87850f26 0xa442408a0b0e61)) (q (w 0x19e3c985c500ce 0x1e1c3c983ed05ed 0x1e1c3c9875500ce 0x20bc40e406780ce) (w 0xe644538780848b 0x87c2a386d10716 0x15425d42d7841e 0x10c4290857b0b86))))) (q (q (q (q (w 0xacc13688890b4a 0x1e3c2c9840b05ae 0xb7c0354055852e 0x132c17586f7095a) (w 0x151c0fa818f09a2 0x1c5c2c984a50716 0x15ec3c787930f12 0x13440c5867080d7)) (q (w 0x1ac20386f705af 0x143c188890862 0x1834352865b10fa 0x120c3c584870c3e) (w 0x24043be869d1042 0x1c5c3c787890b06 0x16443c985930e9a 0x12b425d406b87c2))) (q (q (w 0x1e040fe82df0af6 0x151448585210506 0xacc11e820f0da2 0x424035826d04b6) (w 0x121c39880550de6 0x120c2e082970916 0x205c43e88210cb6 0x160c34f869d0d4a)) (q (w 0x164c3c4877d0346 0x1e3c1f085910f26 0x1d3400287830e2e 0x1561a684ab0f22) (w 0xf2c11d82f50635 0x42625185b880d7 0x12f4260836d0b15 0xbac25941fd8302)))) (q (q (q (w 0x11ec3c284810e62 0xba41ad82568477 0xc443c5877d0ba6 0x11e423f85070346) (w 0x8f63c884ab0f0e 0x1c4c47581e70af1 0x11240b281110da2 0x168c35c86750932)) (q (w 0x1014379823d0a42 0x164c283856f0b1a 0x120439887830872 0x1e3c1ca847b0f0a) (w 0x1e4403384ab0f0e 0x19d408a831c8223 0x139c264868311c6 0x12b425887890e2e))) (q (q (w 0x44208ac78f072a 0x1bcc11d811503fa 0x10e4283858d080a 0x15bc033859f0f06) (w 0x12ac3c3847b0f0a 0x11ec3c28a370f22 0x4463c884ab0f0e 0x13bc34285d909a1)) (q (w 0x8ee18489cc822b 0x9943c487170229 0x15a40c583f105d6 0x1bcc15282470496) (w 0x1204398878f0ec6 0x12ac3c3847b0f0a 0x44423d87850e22 0x4463c884ab0f0e)))))) (q (q (q (q (q (w 0x246c3c3847b07c5 0x4463c881110f02 0x1cc408ac2a510e5 0xc0417c423d8902) (w 0x1e341aa879684af 0x1e04278878e84b7 0x9944e0874c84cb 0xc06007812085ef)) (q (w 0x1bcc45682550ec5 0xb9c1ed80f1006a 0xeec180823b0d5a 0xfe4404423b8af6) (w 0x1e1a11dc26b0476 0x16c2e842e7820e 0x143c1430180c2 0xd561ff840b0f0a))) (q (q (w 0x3743c780c106f5 0xb544ec89d70be2 0x4d41e683cf05a6 0x100c06387830f02) (w 0xfbc13383b30776 0x4340a9815907e2 0x10c41c5878b0efa 0x11e41c1837f06ee)) (q (w 0x1eca060c4810e62 0x59436887310516 0x1e1c379816902c6 0x14b410284e0818f) (w 0x1a9432d85430e2e 0x1e043c784f10b06 0x156c2b285b50a42 0xfc40a182670ac2)))) (q (q (q (w 0xe041c5815302b2 0x1cc206ec38306fe 0x11c406e81438902 0x3761a8878706ce) (w 0x8161dd83f907d1 0x374133c40307dd 0x31e1bf80c7040a 0x3760b482670de5)) (q (w 0x1b4406e843108ed 0xe741cf8787018a 0x99e1bf85910716 0xdb627188c11189) (w 0x3043ae8629075d 0x1a7c41c80c70b5e 0x10c41c5858308ee 0x99c1b6859f0b02))) (q (q (w 0x16441c0849106fe 0x31e24d83ee8183 0x16441bf80c10f0e 0x16441bf80c68183) (w 0x99e2408786818f 0x30439840c7818e 0xc8c1d440c1818e 0x10a42c88a2507e2)) (q (w 0x30423083670b72 0x31e20183ea8183 0x10821b6c16508ed 0x10a451283f10646) (w 0x1604060836708de 0x55a191c7871206 0x20fa1bdc2b30ece 0x13dc3b1823f124e))))) (q (q (q (q (w 0xfc43c088c50612 0x138c23d8785018e 0x11cc21483230f0e 0x31e060836708de) (w 0x1bc43a881e50575 0x127c132839d1096 0x31e06382658e9a 0x82e1ce820b0b71)) (q (w 0xbdc3c2826506bd 0xe741af40c7818e 0x27043c283670b72 0x994227835e84cb) (w 0x822132c9c10f0a 0x5bc3ae42f78962 0x10a41f484030b02 0x1e1410582ff08de))) (q (q (w 0xd9c1328783000a 0x11ba0b7c0c70182 0xea41a8820b8476 0x8ee0b780c106ce) (w 0xdfc26d84fd0eb9 0x15941e085b90702 0xd9c11d849b07d6 0xe0c42d423b8b02)) (q (w 0x1e0c1b3844f0b72 0x31c11d8785000a 0x8ee11d878506be 0x11f41a8820b0f09) (w 0x3041b387870752 0x82e11d873102de 0x8ee1c087510699 0x80415e42658416)))) (q (q (q (w 0xeac12a8763043e 0x1bcc105849f04ca 0x1e4c06383670862 0x1e12105c16f0182) (w 0x10a43c1800507d6 0x31c1b385b9089e 0x1e1211dc23b0936 0x8ec1af4205840a)) (q (w 0x276c1a8846f040a 0x3041b3823b0752 0x28920b7c20b02de 0xfbc1b382fd0806) (w 0xa5c0aa42058806 0xe7c2dc842b103a 0x11240b186d10e62 0xd9c218838b08ee))) (q (q (w 0x1a7441082050de6 0x1e3c2c186a70cea 0x1e240608793018e 0x1fec2a3415582de) (w 0x9b42d185230586 0x9dc1e7868d0a96 0x1e0c38988cb04e2 0x16e4211844f08a6)) (q (w 0x5543c3849f073a 0x1a9441c88170cb6 0x1df43c785830d3e 0x1e4c1b384310716) (w 0x5bc3c480c70182 0xa5c28f4155840a 0x1c5c40e826d0a8e 0x10c41c5849f1112))))))) (q (q (q (q (q (q (w 0x196c34e8821018e 0x1e043c786d50d4a 0x1e4c0b7878902aa 0x273423742058182) (w 0x8141d489db06a2 0x816060815506ce 0x276c1a889cf08dd 0x554102849b0752)) (q (w 0x1bba0aac0c106ce 0x1b4429185470422 0x8c43c7871704e2 0x1e1c22f844f0e26) (w 0x196c46481db08f6 0x160c34f86a5102e 0x1e1400287831112 0x1e4c063816f02aa))) (q (q (w 0xe2c3c5877d0182 0x1a32060c1110862 0x3142c840c79106 0x3162cf80670f22) (w 0x1cc2012c025053d 0x10ec23b815f1336 0xa2c2e38787075a 0x16ec2d9867b055a)) (q (w 0x1e441a8834b0b32 0x3041c5859f00ce 0x196c38b86d282ab 0x160c21b84330d4a) (w 0x1b443c380dd08ee 0xe041cf839d0e9e 0x1df42dc82fd06ee 0x1e0c1c5878f018a)))) (q (q (q (w 0x1e442c880c1038e 0xa2a0b7c59f00ce 0x1e1c36885bb055e 0xbb41d183a50abe) (w 0x15d4062815502de 0x3040e387830716 0x167c03387910b22 0x14c43a7871682ab)) (q (w 0x1c4c217814283b7 0x167c03387910b22 0x150c3088716840b 0x1a940b2865b0de6) (w 0x3142c8858308ee 0x167c03387910f1e 0x71c3c182050876 0x19c3c885910782))) (q (q (w 0x171c0a2420b8b3e 0x5bc105878707f6 0x3040aa852106d2 0x19c3c885910716) (w 0x122408440c18b3e 0x16441fd85c7028a 0x4262cf80670f22 0xe6c06e89890b55)) (q (w 0x76c3c780c50efa 0x167c03387910b22 0x15d451d85ba81bb 0x151415389aa828b) (w 0x2b40a285210a5a 0x160c352865b0b22 0x50c2cf80670f22 0xddc06e86d103b6))))) (q (q (q (q (w 0x1a9c33a86a50cb6 0x1e1c062878f0b06 0x16440e387830212 0x3042cf80670f22) (w 0x1e442c885b905fa 0x20da056c59f00ce 0x132c04f818b010e 0x5ec14882810a66)) (q (w 0xc42dd878903c6 0x157c25684b1097e 0x14ac17682dd06ea 0x1e3c2c1869d10fa) (w 0x167c0338791018a 0x2a40f440318aea 0xa4433d8143042e 0x28c098861c813f))) (q (q (w 0x1204398842f1102 0x14b40ed8545041e 0x196c04f85bb0a42 0x3143c785830d4a) (w 0x1e442c883c10aea 0x27e2cc859f00ce 0x1b441cd82af0409 0x1e1c01880ad013e)) (q (w 0x16440e387830212 0x3142cf80670f22 0x2252018c0c10f1e 0x59c37986d10806) (w 0x10c4062847706da 0xc422c87130b22 0x27e2cf80670f22 0x28e35880250799)))) (q (q (q (w 0xbe43c482ff05ed 0x1e442c883e103b6 0x314188859f00ce 0x108c309863b06a2) (w 0x28c2a7877d0f16 0xe4c1c6883910fa 0x160c04f869f0d3a 0x116422a87130f06)) (q (w 0x314188878b0846 0x1e443c780310862 0x1e2204fc59f00ce 0x12b4258887d04ae) (w 0x11c42c182ed0d3a 0xf843c5877d078e 0x12442ba80c50622 0x19c3c8859103b6))) (q (q (w 0x1e3c1c683930b3e 0xb7c17e83348147 0x212056c3f51432 0x59c37986d10806) (w 0x28c16e847706da 0x10c4062813508e2 0x164405687830922 0x2162cf80670f22)) (q (w 0x147419d80870eb9 0x167c03387910b22 0x24142b380c88147 0x643b685bf0256) (w 0xcac03d808700de 0x25c153815680f7 0x2ac03d80b90282 0x37436880a30286)))))) (q (q (q (q (q (w 0x11b42dc82fd06ee 0x1a9c33a80850e26 0x1e0c2c186a50cb6 0x1e3c2c880ad018a) (w 0x1ee2cf80670f22 0x2161e68025079d 0xc4060809f00f5 0xc41a187868063)) (q (w 0x164203dc4a70063 0x167c03387911046 0x164423381c6813f 0x28e2cf80670f22) (w 0x1b4c2a784930109 0x232a042c98906fa 0xf4c21780cb023a 0xd6c1b186d10b72))) (q (q (w 0x151c2a186d30426 0x196c0428497092a 0x1a9441c887d0cea 0x1cc434f869d0d4e) (w 0x11e423f84810b06 0x1df404f80a30f06 0x31418883e10f16 0x13ec3c485090ec6)) (q (w 0x1e3c03d87870062 0x19c3c8859103b6 0x159c49c409f8b3e 0x29400481a10986) (w 0x50c05e80bf0152 0x83c10985210da2 0x263b185470a86 0xe3423c84970109)))) (q (q (q (w 0x21f433a865b0012 0x1a7435386a51072 0xccc3c185830d3e 0x27c1fa832d0652) (w 0x1e2403d878703b6 0x1df401884fb0a12 0x1e442c883e10f16 0x314188859f00ce)) (q (w 0x27ca004c78f0aea 0x11e41be403180fe 0xc7c02182fa80cf 0x13f40cc4043862e) (w 0xb141e6407b8962 0xbac1f8407f81aa 0xefc0728a4c810b 0x28e2c08110813f))) (q (q (w 0x99a052c01301f5 0x2b6398890907e6 0x219c0cb88630619 0xfc405cc89d054a) (w 0x28ac1dd875d015a 0x2b648483f707ea 0x30618e835d0635 0xf62062c77f0565)) (q (w 0xdbc17440c98bba 0xa840a840338066 0x34438e40dd8f76 0x146c12640fb8dfa) (w 0xfac1f7856905d6 0x40c08285d08213 0x44618186308207 0x47626088f70591))))) (q (q (q (q (w 0x61c095c0190cf1 0x18c208ec57d023a 0x95438341318612 0x69c1a8853e8283) (w 0x5060a0880e8287 0x15f4077864f0c41 0x546121814592da 0x5562be81830e09)) (q (w 0x1e120abc3550f21 0x5be3c18791000a 0x60e3ed800b0fd1 0x69a0c3c19f0495) (w 0x1e8a0ccc661039e 0x1ac2d141a7845a 0xa641a281170506 0x1234242814d0536))) (q (q (w 0x205c2c9881d1202 0x238c34e88210d3e 0x1fc1e9406b8d4e 0x1e4c2e384a880ff) (w 0x33406a85d10e7e 0x10c4379877d0f16 0xf441d983f081ab 0x16041e3816f01aa)) (q (w 0x1e2c379807f0f0e 0x13c436a869f1072 0xe2c17782f505d6 0x1fe1ca83130722) (w 0xf441e984430589 0x20e418f80610226 0x35635388e30d3e 0x20741b0814f00d5)))) (q (q (q (w 0x1e2c1e784350a66 0x20e435485fb0efa 0x1ae34e88210d3e 0x2074444852504f1) (w 0x175c0e8862b0bce 0x1ac06980cd0796 0xc5416982d5058a 0xbd4177807f01aa)) (q (w 0x13c4002877d0f16 0x1a74410869f102e 0x1bcc1a187930daa 0xf0c356406b8f0e) (w 0x13f4428407f87d6 0x34e20382da819b 0x8aa06ac6bd02ad 0x2042ce411389ce))) (q (q (w 0x73e143834c82af 0x73c02a8253117d 0xd34135800509c6 0x138c0ee8640839f) (w 0xf840e786e3069a 0x26c401241cf800a 0x4aa012c3cd079e 0x5443c040118022)) (q (w 0x13dc0a8876283b7 0xe3c46341db83b6 0x7a6009861483bb 0x5641c4820d061d) (w 0x139c3264205860e 0x204420487cd0fba 0xc842c6817d1002 0x141c3f5856f0ef6))))))))) (q (q (q (q (q (q (q (q (w 0xff4514417d8ef6 0x41c2b7877b02fa 0x82e185820882fb 0x84e1de844f06b1) (w 0x5fc13e82bf0371 0x85e0b486e882ff 0x204a115c47b0fed 0x8ae115817d039e)) (q (w 0x902026c04d0495 0xee40e842318ab6 0x8ee1e983cf076e 0x160a120c4031441) (w 0xd4423742438e9a 0x7f43564255868e 0xc441f0855884af 0x99623d8787069a))) (q (q (w 0xd1c06980390ed9 0x1f0c16f84fb0eea 0xe6203857b0962 0x4440cc88e10d59) (w 0x1d4406687990426 0xe4281857b0962 0x73c3c182650f02 0x1e443bc847b0f0e)) (q (w 0x95a01cc10d0146 0x1ec1a189511472 0x1e1c25884fd0de2 0xe43c281970902) (w 0x8bc26686ac819b 0x1ec15482030aba 0x12c43a8876509fa 0x1e140668731032e)))) (q (q (q (w 0x434051875d0072 0x100c17f83ee8073 0xe4379884b02de 0x1ee05187910346) (w 0x12f2066c57511e1 0x135442f818503d6 0xfc40cf80b10dc2 0x92c0ac855d045e)) (q (w 0x1cc4152897f0526 0xb040e584b10902 0x68c03d81db02de 0x1ee051879105ce) (w 0x1bcc515890305cd 0x1d8a01cc07b0072 0x1a0201cc03904d6 0xa5c084407b8882))) (q (q (w 0x14405c81a081a7 0xa4c12589a707e2 0xe405cc2a502b2 0x240c18884810e62) (w 0x942a780668213 0x26241bc84790a66 0x2b43c184391352 0x20e43be878b0f0a)) (q (w 0x1a7443e869f102e 0x243c986a70cea 0x1e4427281090f02 0x1e3c01c87890146) (w 0x125c24e402588f6 0x12442e585330572 0x196c2408731054a 0x4243c080090d4a))))) (q (q (q (q (w 0x28c3c8878f09ca 0x2a43bf80390f12 0x59438981690da2 0x5642408731004a) (w 0x262408731054a 0x11ec3c284030479 0x4243c080090de6 0x28c12187908013)) (q (w 0x1342004c0390012 0x122c37b873111f2 0x21f405687170f0a 0x1e243a685830d3a) (w 0x9605187910072 0x35450686c900fd 0x940b780090f0e 0x28c3c880390e9a))) (q (q (w 0x1fe01c871680cf 0x12ec26181810a19 0x13440c5866881ab 0x243c383430f26) (w 0x208443e874d0f1e 0x1e243c089f90d3a 0x1fc05187910072 0x1e3c004878900d6)) (q (w 0x1e0405187910072 0x9603380250f06 0x1e2438b80d31039 0x1d343c783430f26) (w 0xfec05187910072 0x21f401280090f0e 0x5bc2c1869d1042 0x1e4401c874d078e)))) (q (q (q (w 0x2b43c140678146 0x142402a406780ce 0x19c3c280250072 0xed2012c0090f0e) (w 0x2752004c0250012 0x18418f402585d6 0x1561c388408073 0x22030c43b0fb9)) (q (w 0x152c45b406782a2 0x19bc41c8275119e 0x1f22035c4390932 0x14143e4407f8e2a) (w 0x1f9a051c5730b1a 0x104c20087f308f6 0x1f72051c0a30f92 0x22056c7eb0456))) (q (q (w 0x246c3e440a38146 0x426396870681a7 0x4220b7c7690e4d 0x25fa051c0a300fe) (w 0x1f9c200858d0aba 0x142c240847b0e82 0x1f2406987f30146 0x36c00587d88147)) (q (w 0x281c120812a81a7 0x1dda084c40313ea 0x1fc40bf41418282 0x616117812a82ff) (w 0x8bc11a83c312ad 0x90446a86c90256 0x12043f941998806 0x7ae510812a83b7)))))) (q (q (q (q (q (w 0x19fc3278145056d 0x4243f380d30b96 0x28840794109901e 0x37c0b740f3881e) (w 0x4ac1f381fc82df 0x28fc43a86b902de 0x170c46c88670196 0x34c40887f3054a)) (q (w 0x1427181090012 0x6643f380f30fb2 0x61412340d3901e 0x24069880c82df) (w 0x504069c80f0212 0x24327865c8213 0x4244f1880f04a6 0x76c3a080d30e0e))) (q (q (w 0x55a069c7c90146 0x3cc3ec41098a12 0x3ce0cc87e7039e 0xd3412982870011) (w 0x1f2406980f30e0e 0x1bf2051c0a3101e 0x1c6a069c6fb039e 0x1f4a079c71d039e)) (q (w 0x31a0a0c7e1039e 0x217430b40c784ea 0x76e3d583ea82af 0x185a0bfc17f0cb9) (w 0x1c6a0fec2990536 0xd3a101c4390882 0x18b414e42358056 0xb9429741c98392)))) (q (q (q (w 0x12c42b78515097a 0xf4a11ec18909f2 0x50c47042418cb2 0x7340e584b10ade) (w 0x6d211ec151047a 0x136413141b58a5e 0x54439680088487 0x17cc11e834e84af)) (q (w 0x14fc33083471066 0x259c2e284f90962 0x61e0c3830a847b 0x67429d820d129e) (w 0x24a41fb84ff047a 0x15bc45088c2841b 0x1c54458423d89f2 0xf14007855504c7))) (q (q (w 0x7340a1856b047a 0x14fc1a38351036a 0xc8410681510c4e 0x259c2e284b104b2) (w 0x82a0a1c56f09f2 0x79c0c48347001a 0x15bc31285150eea 0x46a006c4f90962)) (q (w 0x14fa017c037005e 0xbc2aa83470a6e 0x544131841d001a 0xc8410689290922) (w 0x259c2e284b104b2 0x155a017c56f09f2 0x95c0a1802f0486 0x13e425882590642))))) (q (q (q (q (w 0xac42378516805f 0xcc1a383510a76 0x7140c382088287 0x171427c84b10286) (w 0x52a0a1c9670b92 0x67c472830b04aa 0x280c26e84db0efe 0xcc48a871f0286)) (q (w 0x101420b800d0fbe 0x20b437f8311111a 0x2427c84b10b02 0x164c2e2892902a2) (w 0x1cb44b388290b92 0x1fda006c1510012 0xbc006403382fa 0x24340ab400d8642))) (q (q (w 0xe743078892805f 0x1bc1d641438746 0x54619a833906ce 0x4600b80150021) (w 0x224a0abc67d0dc9 0xe8c0084015802a 0xcf41df814282fb 0x61e16f821306b2)) (q (w 0x220c4c1e10859 0x13c328419f8512 0x15404b84d7016e 0x3de07b8008816f) (w 0x6d629c81f50a8d 0x71632f86bb11d9 0x11140e286030279 0x3fe11980fe839b)))) (q (q (q (w 0x22073c0e70011 0x3e400441e18452 0x826119863881f3 0x22e207ec23301f9) (w 0x8cc465420b8466 0x8a632e8008841b 0x2211ec2330b41 0x8cc0f1424389a6)) (q (w 0x9562bf800883c7 0x220a2c1450011 0x8cc052411d823a 0x8ce3438008814b) (w 0x220aac1550011 0x5fc00442318462 0x8a427182008013 0x67c11440098012))) (q (q (w 0x1f3c004844501e6 0x261a68343015a 0x13c43f082690f7d 0x5fe1a687e709ca) (w 0x3cc3bf80df01c1 0x62c265854f0c8e 0xa5c432824b0d12 0x9ac3f08533103a)) (q (w 0xd341a180ad13c6 0x1a7c41c8581067e 0x160c34e882110fa 0x3863e7800902fe) (w 0x3cc0658445018d 0xd3403e823f0236 0x123424281fc818f 0xcfc06380e081e7))))))) (q (q (q (q (q (q (w 0x5fc1a180ad0b02 0x263f387cf0012 0x42063c67f0b0d 0xd32070c45708d2) (w 0x47c09180e3052a 0x5fe3ef80090816 0x5fc0fec6bd0fd1 0x1a4438417f8fbe)) (q (w 0xe740be406980de 0x4742b2888e80df 0xcd419e804f01f2 0xac16540f984aa) (w 0xefc0a18335014a 0xd6416f81871036 0x14f400b40a58426 0x5e0e3845b089e))) (q (q (w 0x223c19b82210469 0x1bc17e83bb05be 0x116c22783fb0022 0x8aa00bc017038e) (w 0x9d40d5411d8016 0xf0c1ff83ea8287 0x12043fa417d90e2 0x61a0bec17d030f)) (q (w 0x5f4506818787fe 0x5f40c386c882fb 0xd220bec48b0fd2 0x5c20c3c0e901be) (w 0x3ae0fe87df01d6 0x46c123822f0529 0x3ac3f4841b055a 0x153410c886c81d7)))) (q (q (q (w 0x106c08c858513c6 0x1fa42db87e901d6 0x269c3ad815881d7 0x5c408cc2a50496) (w 0x1f7c3f480eb001a 0x103c09140eb83fa 0x14ba018c1ed0062 0x7b40f541ab86d2)) (q (w 0xc42bd840f02ee 0x5de10b870a8063 0x561df83bd0029 0x7ae07a897d0201) (w 0x3940f541ed81ee 0x1fa2072c03101ee 0x1fd451880f788f6 0x13120f5c0e505c2))) (q (q (w 0xcc41eb888f08d6 0xd1c07281eb065e 0x67a072c2df0af6 0x21c40a5807503c6) (w 0x227c25d802d06e6 0x29341ee8333002a 0x27c16f857b07ae 0x27c0f680e501c2)) (q (w 0x5601880e501c2 0x11743ba89610b85 0x142407c80a508b6 0x5c037834d0fd2) (w 0xc416f857b0426 0xeb419a40e1802a 0x222c4db808703be 0x542009c01304aa))))) (q (q (q (q (w 0xac0098871009e 0x13e0a2804c8027 0x142444580e710e2 0xf5401584750026) (w 0x15ec2b284b1111e 0x38400a803105be 0x22e026808a8027 0x90c034802b028a)) (q (w 0x1424193888b04aa 0x15ec00987750662 0x38400a803105be 0x3bc119808a8027) (w 0x9540aa81e100d2 0xcc428483271116 0x13a034c03105be 0xc4080887112fa))) (q (q (w 0x16b40d986a2809f 0x9541ea888b0b62 0xb40f3804f077e 0x15ec034889f0976) (w 0xec2034c03105be 0x199c33d81ad035e 0x21c05089e30492 0xac02782551116)) (q (w 0x1a42b38565111e 0x5401882df0026 0x278c0bd854c8027 0x222c1b88509097e) (w 0x15ec1df825507aa 0x223a00ac03105be 0xb4015888b0462 0x4c00a804f0102)))) (q (q (q (w 0x170c45e40138062 0x5644e82a5035a 0x222c00a847d0e85 0x1fd41fa87e90062) (w 0x4e0338013080e 0x1bc19e85091115 0xb7c3fa84070426 0x4e03380130062)) (q (w 0x1fa200ac4810e85 0x4e009847b136e 0x1d4a015c09f0255 0xe543fe402d8092) (w 0x13e0fd816a8093 0x1a60fa81f302d5 0x21e3af820d0df5 0xd0c045c4810dfd))) (q (q (w 0x222a04fc2a50dda 0x912050c00d0eca 0x252c3848707117e 0x1c2c0a280a10e02) (w 0x22c14b82a3013e 0xd32050c2a50dda 0x27ec424869b0212 0x246c38480d307f6)) (q (w 0x1a5c1e485a681c3 0x18dc112826f0086 0x187c30b854102da 0x11942e0802f0c96) (w 0x2084471868f103a 0x12342428839102e 0x1b5434f869d0d4e 0x1c0e7870709e2)))))) (q (q (q (q (q (w 0x75415286ed0e06 0x1be438586fb0b26 0x51444886ff01c2 0xa5c077809f0142) (w 0x254c24586fc805f 0x1bfc01787090ade 0xbe15286ed1122 0x1caa04fc75100ed)) (q (w 0x64a030c20300c2 0x2c36d40a18736 0x95c37e400b8db2 0x1702070c58101d6) (w 0x9ec07040e590a6 0x39e0e0807681c3 0x1cca07cc8ef02ad 0x10ec38c41018902))) (q (q (w 0x262c3ab41098f7a 0x17bc34a41458fb2 0x5562db807682a3 0xbc434e887d05ad) (w 0x120abc5330b06 0x1c403b416d89ca 0x1f04032864280e3 0x1dc36e820f0832)) (q (w 0x11c12d878d0fe6 0x3434987ed0e3e 0x46439c404788f6 0x1fb427381470916) (w 0x16f42e487f3001a 0x24f402385c908f6 0x164c0a1404780ce 0x27ec364801880cb)))) (q (q (q (w 0x660758405141a 0x1fe03f8581008e 0x27ec3648a010255 0x8840464119880a) (w 0x179409181190d92 0x160402380eb080a 0x62023c07f0622 0x20442c08047023a)) (q (w 0x11c08e80eb09da 0x24243ee40198b02 0x11e20284ed0032 0x11c03fc47b01d5) (w 0x11e40f80330b02 0x11c00cc019082d 0x169c47a8238808f 0x4664d28018811b))) (q (q (w 0x47c091804d0d55 0x207414b894b0822 0x232026c019008e 0x21fc38f8275034a) (w 0x13442a8818b0a1e 0xc43e082f10c36 0x10442b88067008e 0x13a4299834d0032)) (q (w 0x1b0c0d486c70bc6 0x1b0440b811900ee 0x11e0238593009a 0x1604023890901d5) (w 0x1fa023c0190822 0x1604023804d8e22 0x1362c0804c808f 0x3400c894b0fda))))) (q (q (q (q (w 0x1cc3f94047808e 0x660238019009a 0x11e13a84410b51 0x22da026c1bd00ed) (w 0x2092039c44102ca 0x1ffa03fc523087a 0x472046c4e709e2 0x245408e41199256)) (q (w 0x51e4d6811c8287 0x149a0c9c3c303d1 0x7dc034419f8a22 0x696057820480d3) (w 0x1da052c4070149 0x86c03b41af8432 0x5e60bc80768367 0x1da0dec21500ed))) (q (q (w 0x142c03b41c1843e 0x78e27e807683c3 0x1da0f3c50900ed 0x20c03b41e98a06) (w 0x22604480768107 0x1da03ec07d00ed 0x1b403b407980f2 0x1d603a807680db)) (q (w 0x1da0d8c1b100ed 0x65c03b41918322 0x5ee0bd8076832f 0x1da0c0c18100ed) (w 0x6b403b40818102 0x6560ca8076835b 0x1da0dcc1b900ed 0x6fc03b41b7836e)))) (q (q (q (w 0x1de0dd8076837f 0x19a0d0c1a30341 0x65c26f41a384a2 0x31607780c48377) (w 0x1dfa0f5c1970495 0xa9412582b30322 0x1f451c812a83db 0x22604481be83e7)) (q (w 0x7d60c082e30075 0x24d20fbc1c1017d 0x7ee3e586e700c6 0x12e05f804b0175) (w 0x132c26481f90059 0x208443e8533103a 0xb6288826f04e6 0x31205dc07d0249))) (q (q (w 0x6dc05f8191012e 0x25c07740c58382 0x1c2c06d86fa824b 0x48c038812a836f) (w 0x7e605d840b06ae 0x4aa0dcc1810371 0x47c3648a0d01be 0x80601781ea83fb)) (q (w 0x92a102c0710245 0x14dc0cd4215832a 0x866071812a842f 0x78c258818111ed) (w 0x7ce0cb81f28437 0x92c12481a7037d 0x87e3a38588834f 0x15c0d881ad0215)))))))) (q (q (q (q (q (q (w 0x654355811b0af6 0x1ce415285c30496 0x143e882f10916 0x1fd42c186a711c6) (w 0x20d4130410b8032 0x1fd4002810b0f82 0x1fd403382510032 0x13943f9410b8032)) (q (w 0x42e00c87f50216 0x42c3f681970b99 0x42e00c87f50346 0x68e0cb81e31299) (w 0x1320d6c1e11145 0x65403a804d834e 0x1c403e812a834f 0x1f608587de80e3))) (q (q (w 0x420d8c8cd0995 0x12c05e8099014e 0xe9c1d08010814f 0x2662053c0a703c3) (w 0x1c415542218316 0xd0c38542298256 0x17e02f89928457 0x1532118c4eb0f81)) (q (w 0x7d2119c1af037a 0x15c07341f583ce 0x1d140b1870a846b 0x90e0f384ba847f) (w 0x161a122c1c10565 0xea212ac2bb037a 0x2fc1a081ef06d2 0x1f437f4257812e)))) (q (q (q (w 0x65c0f9804c84b3 0x1360f184b10262 0x7ce38384f10df1 0x6ce04b81b3017d) (w 0x682067c0cf091d 0x742028c051040e 0x9bc4d9405d80ba 0x1b403c812a8343)) (q (w 0x74602a815880db 0x2040f3818101cd 0x3c6078812a840f 0x1e7c12580cd01dd) (w 0x10c41e0835107e2 0x1a9c33a83950932 0x166a131c2910b32 0x160c13189d3054a))) (q (q (w 0x996240874084c7 0x98e1318811085e 0x120410787250e69 0xe5424c8439028a) (w 0x1a9432d86a70cea 0x16042cf85cb0b06 0x1e540cf41458922 0x10e42c9847f1192)) (q (w 0x98c16781450fb2 0x1a7c35388170cea 0x67e02684230b06 0x77421d83530e41) (w 0x1a9432d86a70cea 0x10fc29441dd872a 0x262c38d804903ae 0xe5423b847f03ba))))) (q (q (q (q (w 0x7762c186a50cb6 0x11fc11d803d0c29 0x1f64393843b01b2 0x1a7c41c83c106a2) (w 0x160c352865b056a 0x774101847684c7 0x98e2118263072a 0x98a133c1971139)) (q (w 0x1baa0cfc19f009a 0x10ec376870b085e 0xe5423b84810872 0x1c0cf86fb0e0e) (w 0xc1c0ca868a833f 0x1c4012831c84c7 0xd4c39d402580ae 0x1204352865b084a))) (q (q (w 0xe5423b84370872 0x4fc0a942698b06 0x69405783af01ba 0x1c408d80e90256) (w 0x124413480af8a6a 0xe5423b843106ee 0xd940a2874a81bb 0xad406e898b0092)) (q (w 0x11dc35284250cb6 0x4d41bb80070b06 0x65c3454049872a 0x12602480dd860a) (w 0xe5400383530e01 0x4fe2c186a50cb6 0xb440f1818108a1 0x131c18281210086)))) (q (q (q (w 0x1c2c4ec8637027e 0x238c2128439086e 0x10842c186a708ee 0xe5402486fb0e06) (w 0x1c24883e10b02 0x10c4057404386ee 0x12043a0849108ee 0x20c0d985788093)) (q (w 0x1d04024838b01f2 0x10c38380dd0902 0x80c06e81dc8087 0x1c1ca8477084a) (w 0x2ac0e080bc8093 0xe2c07c87410106 0x1c9c21d84770902 0x10c02487d90e0e))) (q (q (w 0x1cca021c19f0022 0x10e424087cd085e 0x172c3eb404988ee 0x16042408733085e) (w 0x4402480f90922 0x3a4131812a8093 0x1ccc29a80710236 0x2ae23b84310902)) (q (w 0x1ccc0d982a70f5d 0xe2c07c80830902 0x4a2024c0490156 0x23c09c813d04ba) (w 0x20c2ff81c1017e 0x120436b838b1156 0x8f40508477019e 0x11e402487190212)))))) (q (q (q (q (q (w 0x1a9c30188390cea 0x1be42c186a90d3e 0x10c3de87c50f92 0x9a2021c253000e) (w 0x852024c47f009a 0x46c0c3808f854a 0x2be29a80710157 0xe5423b84310092)) (q (w 0x12c44184049800e 0x2740a5803503c6 0x1c2c09f82910242 0x160421c80490842) (w 0x10c423c847f0922 0x10c1ad839508ee 0x11341338144806b 0x175433280350e6a))) (q (q (w 0x11e4240865b0a32 0x160c23b86a508fe 0x4d4021835b072a 0x2ac3834035800e) (w 0x10c429a80710e82 0x12043a0870708ee 0x20c04c81f68093 0x12404ec38b01f2)) (q (w 0x94c02180350e0e 0x11dc21880ae806b 0x1be404e84810e66 0xd6021803504a6) (w 0x11dc21d82670e19 0x1cd2024c3950902 0x80c0ee804904ce 0xe5423b84790902)))) (q (q (q (w 0x19ec3f24049800e 0x2f404dc09b0152 0x1d0404181c1017e 0x1204408838b01f2) (w 0x1c9c21d841508ee 0x10c02487d90e0e 0x2fa024c253006a 0x20c0e0836b0136)) (q (w 0x12041c580f90e66 0x1be420a84770f9a 0x1ef412987190212 0x10c1a380350092) (w 0x5ec0f740358922 0x91c11782288087 0xf40954049842a 0x32c06f80e90476))) (q (q (w 0x26e24a8034807b 0x125c04ec0250235 0x20e41f08045007a 0x1a9c23f88e30d3e) (w 0xf601a809b0b06 0x26e01782330565 0x2a621c870b0522 0x9b414888890e15)) (q (w 0xf601e80a90136 0x1be402482a50201 0x7040f6403d807a 0xf6129803c8137) (w 0x12415284810e69 0x2ae0bd80e68153 0x94c01e80a90df5 0xacc0c8867a807b))))) (q (q (q (q (w 0x1344ef40a98496 0xf4c3a082d30da6 0x1c3437680d9082a 0x196c34f8839058e) (w 0xc32057c5830d4a 0x99c15286df0f5e 0xc7402c8041099e 0x8ec1d983f105d6)) (q (w 0x32c104862f079e 0x21f434f8839013a 0x160c35388e30d3a 0x108410681da8083) (w 0x12442c080af0082 0x11fc2c1869f1072 0x125424b848108f2 0xf41f08045006a))) (q (q (w 0xecc3d786148083 0x99c152808f0dae 0x1c643998167119e 0x1a7c41c84810082) (w 0x10601a803d0b06 0x59421081150e19 0x1604020810d02c6 0x10601e80350922)) (q (w 0x1f7402cc2a50151 0x1a7c0e088170ed2 0x59c2c187350db2 0xf4020871b02be) (w 0x1343204035806a 0xd6129803503e6 0xf618b805d0639 0x1f2a020ca270f49)))) (q (q (w 0x32202ec08d0026 0x87a04ec0ed0af6 0xff40aa40a98ade 0x6044c68076815f) (w 0x4c40cd812b03fe 0x65c2ba81e30962 0x29c04a812a80ef 0x4204ac06d0682)) (w 0x12d404a80bf0132 0x1180da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,548888),(4,1013427578130604118),(5,1139528367697166352),(6,2040039),(8,5030594720616243816319274286252072),(9,136353737678968),(10,136350046027873),(11,123709488275657),(12,2039961),(14,99135754459968184181366789),(15,342312608973602825),(18,812153651179334483536012451880),(20,11678351519),(21,8117526769664288407684),(22,68623930863404134341929165638966091816),(23,12819038232),(24,14295834777),(25,138555176222816),(26,64987585124560023427915816),(28,99135754491495030840303621),(29,76170886807767536089759877),(30,446468079780808867878734050117595882135570),(31,12101532537847171063878),(32,1035937873041948739),(33,8707709976289488240680),(34,876630),(35,14020088505352818434077),(36,104464141983784),(37,936845489248239751),(38,127008022667304),(39,7464813136390581461053062255345711),(40,126455045546025),(41,109414158950535),(42,126457260597391),(44,139100033376296),(46,9150621005580275163241),(47,99136086640974748669059077),(48,1135023664799686749),(49,9150485859658302169097),(50,1711436583582212125),(51,52),(52,14094924818162213330991),(53,37782510914157413711216669),(54,80274080735272),(55,123709689569481),(56,84122438541352),(57,37783433305404295186980889),(58,110510113611816),(59,1139537713747345448),(60,79723788017704),(61,12987070831176628543513),(62,123159664861280),(63,37783101295548812673810509),(64,110510113595432),(65,84122371432488),(66,14430126151),(67,954848893110493205),(68,8560194570494497988648),(69,123155503112216),(70,1117019159009239113),(71,10671415336),(74,557138911773334887366260826152),(77,87421711687720),(78,544758000333801460179369902104),(79,15973802024),(80,12987016787981905403921),(81,917576),(82,574472188423296540108492308533),(84,17181909032),(85,1044931882184146984),(86,138552828133500),(87,136904298913832),(88,69823399128548118870745222),(90,124826203070192829086752841),(91,69520614221783755847344273),(92,126458267238559),(93,1013427024415465512),(96,812186592599899355134134648836),(98,7674584211323456913448),(99,17181425821),(100,604181237950603191449312477208),(102,1139548159443697837),(105,8301998720047989596184),(106,614092012668444263693063585925),(109,139102516093015),(112,139104932773974),(114,36876406957862187805835326),(115,1044931881580167208),(117,117658012811350),(119,1564844),(120,959350843269857414),(121,3911052053486217035807),(123,136353804124257),(125,7895909108658213396501),(126,954848893111279669),(127,7822122130718134927413),(129,14647012049144898576388),(131,1843241),(133,123155570753623),(136,1044962122311213191),(137,13208377720165358035017),(138,14497276063),(140,1531271707766267929),(142,8322211925),(146,105013897732237),(149,9798992004),(150,95669055643805),(152,1044962122311327879),(153,2150173130585465956269840052797468),(160,8486515701484524347494),(161,549486988999696413),(163,391859900852183065),(168,3023121),(170,16711876648),(171,37783396483986938831495241),(181,13208422760010325221414),(182,544997684231725141),(183,12751782020),(184,14362591329),(186,1315075283132653572),(187,9297843639466133823521),(188,95118829854760),(189,11611185192),(190,136349710483487),(191,117658012614742),(192,11074052136),(193,1139547059529613432),(194,12013584516),(196,1044942877569163397),(198,462804624196584106184806590227570263031828),(199,1324083581899038726),(200,11745419304),(201,1035946125621264531),(202,11208286248),(203,15503515688),(204,14430052505),(205,1044962122310992038),(208,1711436584052023349),(209,15503769640),(211,127556838809640),(212,3449191),(213,138554371612844),(214,136903493492776),(215,11879686184),(216,7261944470583309496447176683077652),(218,115465993126336620340576303),(219,5608368711287790272536),(220,1044931881714360360),(221,1044962122311188520),(222,11879702568),(223,1044931881714384936),(224,11879456808),(225,9335178522161833042077),(226,15938549880221713530900),(227,120960709206217),(228,3910993502291873857566),(230,37782068079683264107937804),(231,123703179010133),(232,1035937878814212255),(233,12483674284),(235,13577312605488242360365),(239,1035945575865442438),(240,123709689569425),(241,15638257704),(242,16040706225),(243,15638011944),(244,128108608430120),(245,15503704104),(246,96767694839848),(249,900803496478842904),(250,9298064318047703834664),(252,123709353566248),(253,6653244428708837631189820144926745),(254,118761685491865),(255,127558852419759),(256,127003793883160),(258,118757524561960),(259,110512730841128),(260,954848892909838389),(261,8264825944947502260245),(265,123709756711113),(266,12751790120),(267,127558852821158),(268,959350843269759108),(269,127007888285736),(270,37783101264009320020279328),(271,140754200461352),(272,108205022563483070654767177),(277,123705259687960),(280,8265042131474853978208),(281,1450024),(282,1044931881579380745),(283,169882734673982),(285,841831266642862133021270769670),(287,9297870665461944557601),(288,1481734860644581396),(289,9003074081740625051688),(290,104466222293032),(298,140750240325672),(299,4543754984059695882088566936969352),(300,123159664394264),(301,17181155473),(304,118760745934888),(305,118211392626728),(306,10604118113),(319,9003002018649834406021),(321,309519165997544756919495245870),(322,462804790492092631454458246583918480490502),(326,16980582616),(329,1728702),(335,32039854985043498058162180),(352,1892524),(353,279808000370424893023302664236),(358,37782326446705681499455508),(364,1459212463857246212),(377,15503556767),(384,14647043593583743614985),(396,1837528577592639554),(417,2072801),(432,262472305868972655100534734878),(445,7010555468965758582929),(495,1531274456680013844),(522,4612231011162609066013),(549,202317321011280),(561,1013428677173125277),(569,1135030266232471708),(597,2040033),(599,15503704236),(602,9150598490336890331256),(603,13208377720165357969481),(607,129757942939812),(633,127008694263961),(640,12987016787980898795549),(649,118207835963539),(663,138554371571884),(678,1425580),(683,14430027955),(711,8264789925497070559305),(737,1859774),(746,14352044320389790793794),(749,86871619936280),(750,977398225181523992),(751,1783483730447679532),(753,3547445),(756,14315015698960621871108),(758,3350797),(765,3547417),(767,3350811),(769,3547421),(770,3252517),(772,3350821),(774,3252519),(779,262470492037476332793191841836),(783,14610298737421724516418),(793,3252549),(798,14794766178158820032578),(802,2109568691251538281200733216997384),(813,3481969),(817,3514711),(824,1860077913958654055),(826,3514721),(829,16980091054),(839,114860497212371975625351241),(840,279807698175895011507852148768),(868,14496768133),(871,12544222866020157857817),(873,61147003104704681136571173945312116802),(890,9445872510600199241885),(903,83569326497816),(927,119688268305299409180672066),(931,16712015912),(932,9150292209824074612856),(944,8486204919017993150497),(948,1711436584387518493),(951,127006345232529),(954,9298258019017209512132),(959,12685000861),(966,17181311133),(982,99136086640987943144554504),(987,210015110414398),(995,104466222629009),(1026,139104864895063),(1035,3416445),(1036,16711868629),(1038,1720443784716410942),(1040,3383679),(1042,37783101313563761341857872),(1043,119858781192347),(1050,977365238222061640),(1052,3416405),(1053,29319845709414273399390228),(1054,70125999545371894375547016),(1058,102767402575371550436532244),(1059,3449173),(1060,118761685852295),(1063,963883583378350217),(1067,139104663568468),(1076,12617908287),(1083,9297843613625530097688),(1085,14497275967),(1086,3383655),(1090,703187724824897537175839735820),(1101,12617900199),(1102,1360031),(1106,3449161),(1109,123314603042287727034376258),(1114,9002970490152766570589),(1115,37783433305410893599178784),(1117,13208765033582005379110),(1119,1035911485299957784),(1131,37782916796576829731733536),(1133,8560262142083443753095),(1135,12987016787981905764384),(1137,3514697),(1150,117108659953811),(1152,113945870734198511432958029),(1158,14020088513050473570349),(1161,16711868617),(1167,13208364209916567248966),(1177,81304430810679363213336642),(1179,4612068869479717904404),(1194,4612068869479717904409),(1209,127006345150639),(1214,136349642825769),(1215,1458335),(1218,15101255893),(1235,1433759),(1242,118211795894473),(1257,138549069316193),(1258,14430027923),(1259,1824016129711505474),(1268,11812462653),(1277,14497276051),(1286,118761685459079),(1298,14698610903),(1301,14430150809),(1308,1360019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x87a04cc3ff03f9 0x29e2e2856d049e 0x1bd205ec53301c9 0x1bac2e282910ada) (w 0x10c405386fb0876 0x93c37f40a79032 0x1714053821f017f 0xa9406340a78ada)) (q (w 0x274c21c8734818f 0x21dc37d40cf8902 0x5dc04d823e81bb 0x3960d7812c8137) (w 0x33c074c1ed134e 0x18606e824f00c2 0x1b40a480c30295 0x3bc0bd8257012e))) (q (q (w 0x6c2036c1c1048a 0xb5441c81a9031e 0x5d436086c30002 0x9bc14c82390b82) (w 0x185c302860d044a 0x10d42c9873f06c2 0x7442ab40018886 0x123405c87388187)) (q (w 0xa6411b40b9801a 0xd842c986170002 0x45a000c443086a 0x40c0a6820f046a) (w 0x6c0c087b70a8a 0x5bc2fd88210cb6 0x1aec35786b7042a 0x754292890d01de)))) (q (q (q (w 0x8442a340cf8b26 0x1b1436e865b0732 0xa6c3bf85c100da 0xd84067800103e2) (w 0x1f0427380b90e7e 0x10c41f087471226 0x1fb429987a10fde 0x10d42c987f3001a)) (q (w 0x93c222871f0886 0x1bfc3e880330416 0x186053881900c2 0x65c51c406d92fa) (w 0x9c16c407780ee 0x74c33d80cc804f 0x92c2b1822d0322 0x10c4053c2a512fe))) (q (q (w 0x18403687f5002a 0x29e053801480db 0x110439480c70029 0x1fd403685cb1026) (w 0x14c1f8406180c2 0x11144c287da80a7 0x1841a188130e52 0x60403c80c480db)) (q (w 0x275405b80ee80f3 0xd44131809502de 0x49402540958382 0x6aa025c1c1042a) (w 0xb8c10384bf035e 0x12944fd812b0302 0x1f2c1fd81e71092 0xa940d784ae816f))))) (q (q (q (q (w 0x7940dc40b983da 0x28e426e83050256 0x12c40cb81bb0262 0xa9405c80c2818b) (w 0x6d400040b992fe 0x205c410865b121a 0x45c2fb85f50bf2 0x35c2c9873f0206)) (q (w 0x18c0b0848d0a66 0xc443da88070dce 0x2892000c08d0ffe 0x3c03c80110942) (w 0x1b9c1cc8000801f 0x704007825a8003 0x12441f0801b0002 0x3e40783431026))) (q (q (w 0x208408b814f1039 0x17c324863f0bf6 0x18c000816105aa 0x1ffc18880d70dce) (w 0xb5401c4001811a 0x2540c9812a8023 0x289425a401b8096 0x400d825b0942)) (q (w 0x204c24883e1001e 0x26143ed880f0686 0x618880b90e86 0x2da007c1e30189) (w 0xd0c218800f0002 0x25f4030870900da 0x1e340d780ee8003 0x18405780008037)))) (q (q (q (w 0x1d0a000c061020e 0x2834095403982fa 0x1774064827f01c6 0xf843ed88570776) (w 0x204c000810d0862 0x158c44d81c28097 0xa44152897f0496 0x204c025843b0e52)) (q (w 0x2025c7f50862 0x12e025874302fa 0x27202fc11f0001 0x11043ed87290776) (w 0xf843fa804b0872 0x12e000810d0862 0xffc10280bb0431 0x1ca4102874880c3))) (q (q (w 0x17c03087db088a 0x12c1a1881307fe 0x6402581070002 0x20407340018002) (w 0x10840d78179064a 0x6442ab83eb03a6 0x92c0b78569045a 0x1d0c04782a512fe)) (q (w 0x1fd2025c7f50902 0x13c30b405f814e 0x21f432d84b70586 0x15242ca85970a4a) (w 0x22dc46b866d0ce6 0x1f2c1ca88df043a 0x71c027c7b5100e 0x59400087db00ba)))))) (q (q (q (q (q (w 0x18640782750ffe 0x4ec04884271265 0xe4c1cd81d90042 0x1ac0e682cd0c06) (w 0x204c13a8061038a 0x201c000800f00be 0x1fd40b2880f0f6a 0x17e384872901a2)) (q (w 0xfc4413805502b5 0x12043a182a512fe 0x12c1dd8455136a 0x12e03b805f0fea) (w 0x1ffc02e8013009d 0x3c13a81650002 0x17c02584731026 0x203c3fa87090e52))) (q (q (w 0x1fd407480148097 0x17a409e40158096 0x180c1c783970baa 0x1aec45b847908fe) (w 0x12e13a87690b26 0x13e13782730bbd 0x261400ac97d0029 0x12dc17a823a80bb)) (q (w 0x17e43e88470992 0x153c35786b50a66 0x24dc03287ff011a 0x203c4038001001e) (w 0x1ca4068806184ea 0x1f6c00a83431026 0x1b63e5870900ba 0x4616a82410021)))) (q (q (q (w 0xf3c2d1854f0059 0x17dc2fa8839102e 0xb62fd81c50b26 0xb4c08b801f0991) (w 0x53c0a6854f0772 0x211c2e083cf07a6 0x1abc35a887d1042 0x544059401f8a66)) (q (w 0x13c04982110a8e 0x45c00881030bd6 0x1b9c03181610732 0x35c3e587b5100e) (w 0x3bc04b8042809f 0x13c021c1c1048a 0x168c13685210a46 0xb400f890d0b4e))) (q (q (w 0x1d0c3ff808d0a66 0x42c980e9001e 0x203c00a83431026 0x35c3e5806d026a) (w 0x3e384805d0fb6 0xfc42b480510499 0x14c058404f80aa 0x25f4007405182b2)) (q (w 0x12fc0c4852e801f 0x604029c1e7040e 0x21244fd812b05c6 0xea02ac3fb08c6) (w 0x2040fa403b8302 0x1740d3812a80bb 0x4ec093851303ce 0x1940ae86bb0c06))))) (q (q (q (q (w 0x439480fd04ea 0x1f6c06b83431026 0x4543a18709002e 0xd0c02a801507f6) (w 0x3e4be8015001e 0x5f43a1823300b1 0x1dbc0284015801e 0xa94160819d051e)) (q (w 0x13e0278158802f 0xa94149824b002e 0x54007817d0e86 0x47c0718070802b) (w 0xf842ee80178246 0x18202ac00f021a 0x1543ed881301b2 0x15600a87290f96))) (q (q (w 0xf202cca2b001d 0x11e41d983b9010a 0x1f6c06c893708fe 0x1da435a88a500b2) (w 0x1ca413a8395100e 0x1f2c27a87f51026 0x56407801500aa 0x3a01ec40304c1)) (q (w 0x5600a80558332 0x207202cc1e70155 0x169c357882110f6 0xffc00087ff0b26) (w 0x17600783431026 0x172030c1f90fb5 0x204c13a880f09e6 0x1ca400a800f0686)))) (q (q (q (w 0x764010804a802b 0xe2025c1cd059a 0x17600a800f01d2 0x13a031c2910f8d) (w 0x3c01c805d054a 0x176038811a8073 0x48c08f80df00e1 0xe602a803880db)) (q (w 0x205c0d0868f0c2d 0x18c02840559072 0xa4c2e5822d0396 0x31c152897f05e6) (w 0x5f43a180150072 0x2640074039801e 0x2a2007c039002a 0x1ca00ac00f0b8a))) (q (q (w 0x3a438d403984ea 0x164c24087350072 0x1f643de87dd072a 0x1ac40040518df6) (w 0x1b4a031c7610e42 0x1a422581d700aa 0xb4c43e88210cb6 0x19b4339847f08f2)) (q (w 0x237c41d86910cde 0x1562738533072a 0x181c0ba89e90599 0x20940e089d70a4a) (w 0x1cac38686cb00fe 0x1540b281690e46 0x18c27384810022 0x2112034c00d072a))))))) (q (q (q (q (q (q (w 0x1ad43a38173108e 0x20943b482cd0a42 0x1a4375870b04ea 0xe54020806309ce) (w 0x18e007800d0002 0x211c010829f0d9d 0x7341bc84790726 0x9d401c86b5059a)) (q (w 0x1c642c9876902ca 0x18c37c87c50f9a 0x9d402540218002 0x28c393881102ca) (w 0x8438387b11006 0x3c1fb8051010e 0x120439d40218002 0x1b3201cc00d01d2))) (q (q (w 0xb3413680e90086 0x14944eb860702ea 0x1fc41285110a42 0x120400881690136) (w 0x35c01c84e700aa 0x3a43764011872a 0xe5402080110902 0x4600683f700a2)) (q (w 0x4424080e90e65 0x4407482648023 0x5400780010042 0x1ad42a7805e8023) (w 0x9d403289550d5e 0x86273853301ae 0xa0c410829b1039 0xe614284850cae)))) (q (q (q (w 0xbd4082805b0c89 0x10424680388083 0x1ce400f81a10b4e 0x1e84016859301d2) (w 0x35c3f780210e3e 0x1ce201cc4e7104a 0x169c00f804181d2 0x139c06b802d0b26)) (q (w 0x7e3f780210e3e 0x1ce40b080430db9 0x2094290803901d2 0x1fbc010871f09ce) (w 0x247a010c01f04da 0x6a41e983cf0626 0x207436086c31072 0xe6436e8245052e))) (q (q (w 0x139c00f826d0042 0x1fcc3fb80d70a66 0x1bfc3e087d10fda 0xfdc00680010022) (w 0x600a800f07fa 0x1204376802f009d 0x2fc0068011849e 0x6007800107fa)) (q (w 0x60008155001d 0x46007800d0022 0x95200ac24f0001 0x54387401b8036) (w 0x3c00c80010022 0x3dc000c00f1226 0x21f41108670801f 0x5d4013801c8023))))) (q (q (q (q (w 0xf940878136802b 0xc6c06086630046 0x44c18081290d06 0x15442a98225044e) (w 0x18cc2fe80150472 0x18f406882750c0a 0x243401f81330c3e 0x1abc30086190c7e)) (q (w 0xbc405a8425090e 0xa940f587ff011a 0x1fa440387b50e86 0x204c2c980010f96) (w 0x761e387f50686 0x12c40f18197042d 0x784097837a803f 0x70408c84a50e52))) (q (q (w 0x7ec15287db083e 0x18fc32b8743003a 0x23417880b50916 0x10c43f4801f0ffe) (w 0x204c38480010f96 0x203c00787f50686 0x440287e8803b 0x764be801c8043)) (q (w 0x440980130305 0x1dfc07282b28047 0x3a43a14027854a 0x1114394802d8916) (w 0x43f480130fb6 0x25cc10381848073 0x4440cd82a3037a 0xfe0cb81e90962)))) (q (q (q (w 0x25f400e80390045 0x860108812803b 0x8e3ff897d003d 0x164c2d380110d5d) (w 0x1f2c263808d0a66 0x2f2008c0010fd2 0x185c0e482830722 0x25f401340398b26)) (q (w 0x43f4848b0e86 0x9cc394803903e2 0x122c008827504de 0x1f2c0468483090e) (w 0x43f488070f6a 0x35c1ef4011898e 0x1ad442380130fb6 0xb2009c0010fd2))) (q (q (w 0x169c13a872912fa 0x442c987090026 0x1fa400e80210046 0x19ea008c80f0002) (w 0x4e15b82bb037a 0x3c200ec5cb018d 0x23f402e402181c6 0x1843fa402381da)) (q (w 0x1ca2016c011001e 0x6442c98143004e 0x5f43a182a50496 0x1fa4016811d0022) (w 0x20f402940118002 0x9e0f382e30302 0x3c3fa81070021 0x9d422088b6801f)))))) (q (q (q (q (q (w 0x1f9c38e87bf072a 0x4a008c7eb0b26 0x382009c2a5049e 0xb6007800108f6) (w 0x1ce400785c50025 0x407082590916 0x42009c02d001e 0x11ec38e86fd02ca)) (q (w 0x25fa008c0130002 0x18d400a82390446 0xc642ea8609049e 0x169c2d2890d088e) (w 0x2d435786190c7e 0x164c17884e701a2 0x9d40a384870906 0x122c39c87ef0f42))) (q (q (w 0x1c7c019800d0fda 0x9643f987c10fbe 0x3c00080130022 0x8e2008c00f0032) (w 0xc113809103b2 0x22ac2ff85ed0252 0x59403d80a10a02 0x109c240844104ea)) (q (w 0x221409d881d04be 0x178c30188210cea 0x1da435d86af0d72 0x1f843f1879d0fce) (w 0x3ac37e8165001a 0x3843f5844104ea 0x3ac07d800f0002 0xa32001c47b0002)))) (q (q (q (w 0x11ec38e400d881a 0x1f42001c0030002 0x3608e8033001a 0x93c0d681470fa1) (w 0x1f7c38f800d04ea 0x4008800304b2 0x12ac0074003801e 0x3ac37e40038006)) (q (w 0x462e18774801b 0x4e47e808f0255 0x5604080750255 0x1cda006c47b0019) (w 0x4001848101d2 0x6600087df049e 0x122c020402d88f6 0xc00c802d049e))) (q (q (w 0x964000800c8033 0xa000c0010032 0x400785c90036 0xc08380008007) (w 0xcd446d81de8003 0x62c45d85568007 0x21f4152897f0496 0x94c000400d8a66)) (q (w 0x3c3808201001f 0x1bf400685da8033 0x160c34e801908f6 0x3c0f987070dfe) (w 0x412880010622 0xb61a187dc8037 0x632019c3430fd5 0x243407940398a96))))) (q (q (q (q (w 0x164c40e89010dda 0x1bf4299822b001a 0x1c0c38380070036 0x1a74410869f102e) (w 0x3c0f980190b06 0x55a00dc0010622 0x5b40db831103e6 0x400780190e0e)) (q (w 0x6600082510036 0x43f680350fc1 0x1f4401a87ce8037 0xcc3ef40418002) (w 0xb601687d08067 0x162015c21b0055 0x540c88029035e 0x25fc017822f0496))) (q (q (w 0x5600780190df2 0x2041fd8343004d 0x1bf4017821502de 0x22c00c800f0df2) (w 0x5600780150dda 0x116c46d802b0149 0x84c2bd877500de 0x36c20384b105be)) (q (w 0x400a83e101a6 0x6400786f903d2 0x20407a803a804f 0x4e23e86ed0026) (w 0x42014c11d036d 0x15ec0378003068e 0x9c0f382df0426 0x1be437f80d3080e)))) (q (q (q (w 0xbc2cf83e10032 0x400780150052 0x1be401f88be8007 0x46000800f0032) (w 0x11c29085c30485 0x1a7c40b802f0dd6 0x15ec00c86f905be 0x1bec00185830052)) (q (w 0x540008011000a 0x167c0094027801e 0xc01482df03ce 0x400880050df6) (w 0x6400786f9002a 0xe0008251004e 0x1b4001400582fe 0x1b244fd80fe801f))) (q (q (w 0xffc00781f9023e 0x160028003001f 0x1403e804d0fd9 0x7fc0df40058006) (w 0x68c0cd8385109e 0x12c40f18197013e 0x4e00b80028023 0xe1400881e50111)) (q (w 0xc0d18197013e 0x4600283e103c6 0x42c00881f90281 0xc000800507c2) (w 0xb4445a80a0800b 0x20c3d683bf0db6 0x13c4001805700e2 0x103c00940118002)))))))) (q (q (q (q (q (w 0x7e423d807c8027 0x8c0b840158006 0x1a7c40b87690e3a 0x43df84eb0b06) (w 0xc0bf801f0fc2 0x4e0018013002a 0x1f9c01080110235 0x8c44e871d032a)) (q (w 0xcc00187eb0aee 0x160c353867511c6 0x1f843df84eb0026 0x5c4000801f002a) (w 0xc400980150066 0x11ec00240118006 0x1a7405a87d8800b 0x73c00284eb0b06))) (q (q (w 0x4001847b00fa 0x9843de40058022 0x73c0088005106a 0x4001847b00fa) (w 0x47423d802c800b 0x1c72002c011000a 0x120420a8737003a 0xc03e859f0b02)) (q (w 0x13943f340138002 0x1f3c00080090026 0x7c00287e10022 0x151c1cd800a8013) (w 0x14cc159820f0382 0xa940c887e70cf6 0x2b401987e1113a 0x160c352865b0012)))) (q (q (q (w 0x40088005003e 0x24002803302e2 0x13ac27280a28013 0x400287e10012) (w 0xf40014005803e 0x27ec0384009800a 0x2c09180028017 0x1702005c0050006)) (q (w 0xa5c06587b70072 0x1c09a80490236 0x20e40208045021a 0x123429988210d3e) (w 0x1fcc0068739090a 0x160c34e83e10036 0xfe42018035003e 0x1400583ff0002))) (q (q (w 0xdc06a40078006 0x159c077812b0a5a 0x9241258a390aba 0x10543fb801f0b02) (w 0xffc1f080410e3e 0x8240008403006a 0xc002800b07f2 0x6bc434400d800e)) (q (w 0x5ac2a6867b0b82 0x46c006818b0322 0x160c34e882110fa 0x7c00d87f30a66) (w 0x1c38f84150fee 0xd41ff83e10082 0x1400583f90806 0x92003c0010006))))) (q (q (w 0x1fcc00380830b1e 0xd43e086a711c6 0xffc1fc84030b06 0x1400180010016) (w 0x6c01a8230800f 0xc00080091456 0x1c00283e1003e 0x9440018005001e)) (w 0x670002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),Z2257,Z3451⟩,⟨Z183,(R u96 Z1530 96),(R u63 (R u47 Z2392 47) 63),Z3789⟩,⟨Z511,Z1800,Z2682,Z3933⟩,⟨(R u114 Z925 114),(R u101 Z1987 101),Z3052,Z4038⟩⟩,⟨⟨(R u1 Z41 1),(R Z1231 u120 120),Z2275,Z3570⟩,⟨(R Z295 u69 69),(R u96 Z1582 96),Z2478,Z3860⟩,⟨(R (R Z615 u75 75) u92 92),Z1848,Z2753,Z3954⟩,⟨(R Z985 u81 81),Z2046,Z3178,Z4085⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u92 92),Z2345,Z3653⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1666 1) 37),(R u114 Z2591 114),Z3882⟩,⟨Z706,(R u37 Z1880 37),Z2862,(R Z3977 u120 120)⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4105⟩⟩,⟨⟨Z156,(R u85 Z1475 85),Z2369,Z3716⟩,⟨Z488,Z1753,(R Z2646 u123 123),Z3912⟩,⟨Z782,(R u37 Z1910 37),(R u121 Z2940 121),Z4013⟩,⟨(R u85 Z1106 85),Z2170,Z3337,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4157,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1168 85),Z2261,Z3496⟩,⟨Z187,(R u96 Z1538 96),(R u47 Z2400 47),Z3823⟩,⟨Z521,Z1811,(R u114 Z2689 114),Z3937⟩,⟨(R Z930 u81 81),(R Z2009 u111 111),(R (R Z3100 u92 92) u123 123),Z4043⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1265 91) 121),(R u101 Z2307 101),Z3602⟩,⟨Z334,(R u91 Z1596 91),(R (R Z2485 u80 80) u111 111),Z3864⟩,⟨(R Z644 u5 5),Z1858,(R Z2778 u50 50),Z3958⟩,⟨(R u28 Z1006 28),(R Z2058 u120 120),(R (R Z3184 u58 58) u64 64),Z4091⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2351,Z3660⟩,⟨(R Z455 u75 75),(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3895⟩,⟨(R Z721 u80 80),(R u101 Z1890 101),(R u57 Z2923 57),Z3983⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2122,(R u96 Z3309 96),(R Z4110 u120 120)⟩⟩,⟨⟨Z162,(R u85 Z1488 85),Z2373,Z3752⟩,⟨Z496,Z1760,Z2654,Z3916⟩,⟨Z795,(R u101 Z1934 101),(R u121 Z2944 121),Z4022⟩,⟨(R u85 Z1110 85),(R (R Z2217 u111 111) u123 123),Z3372,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4163 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1192,Z2265,Z3508⟩,⟨(R Z270 u5 5),(R u96 Z1542 96),Z2435,Z3829⟩,⟨(R u28 Z577 28),Z1818,(R u37 (R u21 Z2710 21) 37),Z3943⟩,⟨(R u91 Z967 91),Z2023,Z3105,Z4047⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1280 121),Z2329,Z3613⟩,⟨(R Z349 u69 69),(R u96 Z1647 96),(R u121 (R u114 Z2516 114) 121),Z3874⟩,⟨Z660,Z1863,Z2806,Z3964⟩,⟨Z1025,(R Z2063 u120 120),Z3204,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u28 Z1409 28),Z2358,Z3666⟩,⟨Z471,Z1712,(R Z2619 u59 59),Z3901⟩,⟨(R (R Z771 u75 75) u80 80),(R u101 Z1895 101),(R u57 Z2927 57),Z3995⟩,⟨(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),Z3321,Z4115⟩⟩,⟨⟨Z175,Z1510,Z2377,Z3760⟩,⟨Z500,Z1773,Z2664,Z3922⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),(R u121 Z2975 121),Z4027⟩,⟨Z1129,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3415,Z4136⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 Z1219 96),Z2269,Z3563⟩,⟨Z288,(R u63 Z1569 63),(R (R Z2461 u44 44) u64 64),Z3835⟩,⟨Z606,Z1841,(R u101 (R u85 Z2736 85) 101),Z3949⟩,⟨Z972,Z2030,(R u121 Z3137 121),Z4081⟩⟩,⟨⟨(R u65 Z71 65),(R Z1313 u58 58),Z2341,Z3637⟩,⟨(R Z401 u80 80),(R u96 (R Z1656 u80 80) 96),(R u114 Z2586 114),Z3878⟩,⟨Z693,Z1868,(R u63 Z2815 63),Z3972⟩,⟨(R Z1037 u92 92),(R u57 Z2074 57),Z3208,Z4099⟩⟩,⟨⟨Z148,(R (R u28 (R Z1419 u27 27) 28) u32 32),Z2365,Z3708⟩,⟨Z478,(R Z1737 u50 50),Z2639,Z3907⟩,⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),Z4005⟩,⟨(R u21 Z1082 21),Z2166,Z3327,(R Z4120 u120 120)⟩⟩,⟨⟨Z179,(R Z1521 u32 32),(R u63 (R u47 Z2385 47) 63),Z3773⟩,⟨Z505,Z1787,(R u114 Z2675 114),Z3928⟩,⟨Z921,(R u47 (R u37 Z1960 37) 47),(R u121 Z2979 121),Z4031⟩,⟨(R u21 Z1140 21),Z2253,Z3436,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4154 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),Z2258,Z3458⟩,⟨Z184,Z1533,(R u63 (R u47 Z2394 47) 63),Z3791⟩,⟨Z513,Z1801,Z2683,Z3934⟩,⟨(R u114 Z927 114),(R u101 Z1988 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u1 Z42 1),Z1235,Z2276,Z3582⟩,⟨(R Z298 u69 69),(R u96 (R u91 Z1584 91) 96),(R Z2482 u111 111),Z3861⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1849,Z2767,Z3955⟩,⟨Z989,Z2048,(R (R Z3179 u58 58) u64 64),Z4086⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u92 92),Z2346,Z3654⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),(R u114 Z2592 114),Z3883⟩,⟨Z707,(R u37 Z1885 37),(R Z2880 u64 64),Z3978⟩,⟨(R u21 Z1045 21),(R u121 Z2106 121),Z3302,Z4107⟩⟩,⟨⟨Z159,(R u85 Z1478 85),Z2370,Z3722⟩,⟨Z489,(R u114 Z1754 114),Z2647,Z3913⟩,⟨Z784,(R u37 Z1911 37),(R u121 Z2941 121),Z4017⟩,⟨(R u85 Z1107 85),(R u47 Z2188 47),Z3339,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),Z2262,Z3500⟩,⟨Z188,(R u96 Z1539 96),(R u63 (R u47 Z2401 47) 63),Z3826⟩,⟨(R Z533 u27 27),Z1813,Z2693,Z3938⟩,⟨Z936,Z2011,(R (R Z3101 u92 92) u123 123),Z4044⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R u101 Z2311 101),Z3603⟩,⟨Z335,(R u96 Z1634 96),(R (R Z2486 u80 80) u111 111),Z3866⟩,⟨Z645,Z1859,(R u114 Z2796 114),Z3959⟩,⟨Z1012,(R Z2060 u120 120),Z3187,Z4092⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2353,Z3661⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3896⟩,⟨(R Z723 u80 80),(R u101 Z1891 101),(R u57 Z2924 57),Z3989⟩,⟨(R u85 Z1060 85),Z2135,(R (R Z3311 u120 120) u127 127),Z4111⟩⟩,⟨⟨Z172,Z1496,Z2374,Z3756⟩,⟨Z497,Z1765,Z2655,Z3918⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),(R (R u121 Z2945 121) u123 123),Z4023⟩,⟨(R u85 Z1111 85),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3375,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1201,Z2266,Z3519⟩,⟨(R Z272 u5 5),Z1544,(R u47 Z2437 47),Z3830⟩,⟨(R u28 Z579 28),Z1819,(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨Z969,Z2025,(R u63 (R u57 Z3106 57) 63),Z4048⟩⟩,⟨⟨(R u65 Z68 65),Z1288,Z2330,Z3620⟩,⟨Z379,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u114 Z2571 114),Z3875⟩,⟨(R Z669 u69 69),Z1864,(R u63 Z2811 63),Z3969⟩,⟨Z1027,Z2064,Z3205,(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u28 Z1410 28),Z2359,Z3668⟩,⟨Z472,Z1723,(R Z2620 u59 59),Z3904⟩,⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R u101 Z1896 101),(R u57 Z2928 57),Z3997⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2143 u44 44) u58 58),Z3322,Z4117⟩⟩,⟨⟨Z176,Z1518,Z2378,Z3761⟩,⟨Z501,Z1774,Z2665,Z3923⟩,⟨Z883,(R u101 Z1941 101),(R u121 Z2976 121),Z4028⟩,⟨(R u21 Z1130 21),Z2250,Z3427,(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z1220,Z2270,Z3564⟩,⟨Z289,(R u63 Z1573 63),Z2472,Z3854⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R Z1842 u44 44),(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨(R u91 Z979 91),Z2031,(R u121 Z3138 121),Z4082⟩⟩,⟨⟨Z87,(R Z1335 u92 92),Z2342,Z3644⟩,⟨(R Z403 u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u114 Z2588 114),Z3879⟩,⟨Z694,Z1869,Z2851,Z3974⟩,⟨Z1038,(R u121 Z2093 121),Z3209,Z4100⟩⟩,⟨⟨Z150,(R u21 Z1449 21),Z2366,Z3710⟩,⟨Z479,Z1749,(R Z2641 u123 123),Z3908⟩,⟨(R (R Z776 u75 75) u111 111),Z1905,(R u121 Z2933 121),Z4006⟩,⟨(R u21 Z1085 21),Z2167,Z3328,Z4121⟩⟩,⟨⟨Z180,(R Z1524 u32 32),(R u63 (R u47 Z2388 47) 63),Z3784⟩,⟨Z506,Z1791,(R u114 Z2676 114),Z3929⟩,⟨(R u114 Z922 114),(R u47 (R u37 Z1969 37) 47),(R u121 (R u114 Z2980 114) 121),Z4032⟩,⟨(R u21 Z1142 21),Z2254,Z3439,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4155 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1166 85),Z2259,Z3491⟩,⟨Z185,Z1536,(R u63 (R u47 Z2398 47) 63),Z3810⟩,⟨Z517,Z1808,(R u114 Z2687 114),Z3935⟩,⟨(R u114 Z928 114),(R u101 Z1996 101),Z3095,Z4040⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1242 57),(R u47 (R u37 Z2278 37) 47),Z3586⟩,⟨Z331,(R u96 (R u91 Z1585 91) 96),(R (R Z2483 u80 80) u111 111),Z3862⟩,⟨(R (R Z617 u80 80) u92 92),Z1852,Z2768,Z3956⟩,⟨(R u28 Z991 28),Z2050,(R (R Z3180 u58 58) u64 64),Z4089⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2348,Z3656⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1677 1) 37),(R u114 Z2593 114),Z3884⟩,⟨(R Z719 u80 80),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3979⟩,⟨(R u21 Z1049 21),Z2112,(R u96 Z3303 96),Z4108⟩⟩,⟨⟨Z160,(R u85 Z1482 85),Z2371,Z3742⟩,⟨Z492,(R u114 Z1755 114),Z2652,(R Z3914 u120 120)⟩,⟨Z790,(R u37 Z1913 37),(R u121 Z2942 121),Z4020⟩,⟨(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3341,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2263,Z3501⟩,⟨Z190,(R u96 Z1540 96),(R u63 (R u47 Z2402 47) 63),Z3827⟩,⟨Z565,Z1814,(R Z2698 u120 120),Z3940⟩,⟨Z943,Z2019,(R (R Z3102 u92 92) u123 123),Z4045⟩⟩,⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1274 91) 121),(R u101 Z2320 101),Z3608⟩,⟨Z336,(R u96 Z1636 96),Z2488,Z3868⟩,⟨Z647,Z1861,(R u114 Z2797 114),Z3961⟩,⟨Z1018,(R Z2061 u120 120),Z3198,Z4093⟩⟩,⟨⟨(R u65 Z117 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2354,Z3663⟩,⟨Z463,(R u101 (R u65 Z1703 65) 101),Z2617,Z3897⟩,⟨(R u47 Z734 47),(R u101 Z1892 101),(R u57 Z2925 57),Z3990⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),Z3317,Z4112⟩⟩,⟨⟨Z173,Z1500,Z2375,Z3758⟩,⟨Z498,Z1770,Z2656,Z3919⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u121 Z2973 121),Z4024⟩,⟨(R u85 Z1112 85),(R (R Z2220 u75 75) u123 123),Z3380,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1213 96),Z2267,Z3521⟩,⟨Z284,Z1546,(R u47 Z2439 47),Z3831⟩,⟨(R u28 Z582 28),Z1822,(R u37 (R u21 Z2719 21) 37),Z3947⟩,⟨(R u91 Z970 91),Z2028,(R u57 Z3111 57),Z4079⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1300 28),Z2335,Z3632⟩,⟨Z385,(R u96 (R Z1654 u92 92) 96),(R u114 Z2581 114),Z3876⟩,⟨Z671,Z1865,Z2812,Z3970⟩,⟨Z1034,(R u57 Z2067 57),Z3206,Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1414 28),Z2361,Z3670⟩,⟨Z474,Z1727,Z2630,Z3905⟩,⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨Z1076,Z2164,Z3323,Z4118⟩⟩,⟨⟨Z177,Z1519,Z2379,Z3762⟩,⟨Z503,Z1775,Z2666,Z3926⟩,⟨(R Z906 u50 50),Z1957,(R u121 (R u114 Z2977 114) 121),Z4029⟩,⟨(R u21 Z1131 21),Z2251,Z3432,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1222 96),Z2271,Z3566⟩,⟨Z291,(R (R Z1574 u27 27) u32 32),Z2473,Z3858⟩,⟨(R (R Z613 u75 75) u80 80),(R Z1843 u44 44),(R u101 (R u85 Z2745 85) 101),Z3951⟩,⟨(R u91 Z980 91),Z2042,(R Z3155 u127 127),Z4083⟩⟩,⟨⟨Z88,(R Z1336 u92 92),Z2343,Z3645⟩,⟨(R Z404 u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u114 Z2589 114),Z3880⟩,⟨Z697,Z1870,(R (R Z2854 u120 120) u127 127),Z3975⟩,⟨(R Z1039 u92 92),(R u121 Z2096 121),Z3210,Z4103⟩⟩,⟨⟨Z151,(R u21 Z1455 21),Z2367,Z3713⟩,⟨Z480,(R u114 Z1750 114),(R Z2642 u123 123),Z3909⟩,⟨Z778,(R u37 Z1906 37),(R u121 Z2934 121),(R Z4009 u120 120)⟩,⟨(R u85 Z1103 85),Z2168,Z3331,Z4122⟩⟩,⟨⟨Z181,(R u96 Z1527 96),(R u47 Z2389 47),Z3786⟩,⟨Z508,Z1796,(R u114 Z2677 114),Z3930⟩,⟨Z923,(R u47 (R u37 Z1972 37) 47),(R u121 (R u114 Z2981 114) 121),Z4036⟩,⟨(R u21 Z1144 21),Z2255,Z3446,(R Z4150 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4156,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1167 85),Z2260,Z3495⟩,⟨Z186,(R u96 Z1537 96),(R u63 (R u47 Z2399 47) 63),Z3816⟩,⟨Z519,Z1809,(R u114 Z2688 114),(R Z3936 u120 120)⟩,⟨(R u114 Z929 114),(R u101 Z1997 101),(R Z3099 u123 123),Z4041⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1245 57),(R u47 (R u37 Z2291 37) 47),Z3587⟩,⟨Z333,(R u96 Z1587 96),(R (R Z2484 u80 80) u111 111),Z3863⟩,⟨Z618,Z1854,(R Z2776 u50 50),(R Z3957 u120 120)⟩,⟨(R u28 Z1003 28),Z2052,(R (R Z3181 u58 58) u64 64),Z4090⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2349,Z3658⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1678 1) 37),Z2594,Z3886⟩,⟨(R Z720 u80 80),(R u101 Z1889 101),(R Z2884 u64 64),Z3981⟩,⟨(R u21 Z1053 21),Z2117,(R u96 Z3306 96),Z4109⟩⟩,⟨⟨Z161,(R u85 Z1487 85),Z2372,Z3746⟩,⟨Z495,(R u114 Z1758 114),Z2653,Z3915⟩,⟨Z792,(R u101 Z1933 101),(R u121 Z2943 121),Z4021⟩,⟨(R u85 Z1109 85),Z2198,Z3357,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2264,Z3505⟩,⟨Z247,(R u96 Z1541 96),(R u47 Z2404 47),Z3828⟩,⟨(R u28 Z571 28),Z1817,Z2700,Z3941⟩,⟨(R Z957 u27 27),Z2022,(R (R Z3103 u92 92) u123 123),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1277 91) 121),(R Z2325 u111 111),Z3611⟩,⟨Z344,(R u96 Z1641 96),(R Z2511 u50 50),Z3873⟩,⟨Z648,Z1862,(R Z2803 u120 120),Z3963⟩,⟨Z1021,(R Z2062 u120 120),Z3200,Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1408 28),Z2356,Z3665⟩,⟨Z469,(R u101 (R u65 Z1704 65) 101),(R Z2618 u59 59),Z3900⟩,⟨(R u47 Z743 47),(R u101 Z1894 101),(R u57 Z2926 57),Z3993⟩,⟨(R u85 Z1066 85),(R (R Z2140 u44 44) u58 58),Z3318,Z4114⟩⟩,⟨⟨Z174,Z1507,Z2376,Z3759⟩,⟨Z499,Z1771,Z2657,Z3920⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R u121 (R u114 Z2974 114) 121),Z4025⟩,⟨Z1128,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3397,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1216 96),Z2268,Z3524⟩,⟨Z287,Z1553,(R u47 Z2444 47),Z3833⟩,⟨(R Z587 u44 44),(R Z1839 u44 44),(R u37 (R u21 Z2720 21) 37),Z3948⟩,⟨(R u91 Z971 91),Z2029,(R u57 Z3112 57),Z4080⟩⟩,⟨⟨(R u65 Z70 65),(R u28 Z1302 28),Z2340,Z3635⟩,⟨(R Z400 u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u114 Z2583 114),Z3877⟩,⟨Z692,Z1866,Z2813,Z3971⟩,⟨(R Z1036 u92 92),(R u57 Z2070 57),Z3207,Z4098⟩⟩,⟨⟨Z141,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2362,Z3707⟩,⟨Z475,(R Z1735 u50 50),Z2636,Z3906⟩,⟨(R (R Z774 u80 80) u111 111),(R u101 Z1901 101),(R u121 Z2931 121),Z4003⟩,⟨(R u21 Z1080 21),Z2165,Z3325,Z4119⟩⟩,⟨⟨Z178,Z1520,Z2381,Z3763⟩,⟨Z504,Z1785,Z2667,Z3927⟩,⟨Z920,Z1958,(R u121 Z2978 121),(R Z4030 u120 120)⟩,⟨(R u21 Z1133 21),Z2252,Z3433,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1225 96),Z2273,Z3569⟩,⟨(R Z294 u69 69),(R u96 (R u91 Z1580 91) 96),Z2475,Z3859⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R Z1844 u44 44),(R u101 (R u85 Z2746 85) 101),Z3952⟩,⟨(R u91 Z982 91),Z2044,Z3158,Z4084⟩⟩,⟨⟨(R u1 Z90 1),(R Z1337 u92 92),Z2344,Z3652⟩,⟨(R Z405 u80 80),Z1659,(R u114 Z2590 114),Z3881⟩,⟨Z702,(R u37 Z1876 37),(R (R Z2856 u120 120) u127 127),Z3976⟩,⟨(R Z1040 u92 92),(R u121 Z2100 121),(R u63 (R u47 Z3225 47) 63),Z4104⟩⟩,⟨⟨Z154,(R u21 Z1461 21),Z2368,Z3715⟩,⟨Z486,(R u114 Z1752 114),(R Z2644 u123 123),Z3911⟩,⟨Z781,(R u37 Z1907 37),(R u121 Z2939 121),Z4011⟩,⟨(R u85 Z1104 85),Z2169,Z3333,Z4124⟩⟩,⟨⟨Z182,(R u96 Z1529 96),(R u63 (R u47 Z2390 47) 63),Z3787⟩,⟨Z510,Z1799,Z2681,Z3931⟩,⟨(R u114 Z924 114),(R u101 Z1985 101),(R u121 Z2982 121),Z4037⟩,⟨(R u85 Z1156 85),Z2256,Z3449,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
