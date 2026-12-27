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
private def s2514247 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 17248542909) (lf 1859795) (lf 9518817198302440767492)) (node (lf 945853788618653843) (lf 1053962173398220994) (lf 3318163) (lf 945853788618653843)) (node (lf 99517413531813) (lf 136904298930391) (lf 117658348077086) (lf 99517413531813)) (node (lf 11879702697) (lf 1892579) (lf 15772418144) (lf 11879702697))) (node (node (lf 13221666949) (lf 117111747322053) (lf 140754200363224) (lf 13221666949)) (node (lf 117110136283269) (lf 13893165199) (lf 3441009) (lf 117110136283269)) (node (lf 11745419399) (lf 1558297154291458074) (lf 123156577386536) (lf 11745419399)) (node (lf 103366241173652) (lf 1071984270166999238) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 92919001325703) (lf 118210990497927) (lf 210014103650366) (lf 92919001325703)) (node (lf 32437673631771) (lf 1008921229322191048) (lf 13087408144) (lf 32437673631771)) (node (lf 1433773) (lf 139103322218709) (lf 136351522422836) (lf 1433773)) (node (lf 16845873339) (lf 136904835915977) (lf 16845873339) (lf 16845873339))) (node (node (lf 112710479126669) (lf 128107132035209) (lf 3244331) (lf 112710479126669)) (node (lf 990895282651824268) (lf 1761367) (lf 15771828248) (lf 990895282651824268)) (node (lf 15906218149) (lf 123710025195679) (lf 136352864600136) (lf 15906218149)) (node (lf 12684992669) (lf 16980484269) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 1204359) (lf 140750240579760) (lf 1024121) (lf 1204359)) (node (lf 117108257235091) (lf 14027432077) (lf 3473761) (lf 117108257235091)) (node (lf 12148088997) (lf 136903762043033) (lf 138549069316126) (lf 12148088997)) (node (lf 97318390276241) (lf 15906709669) (lf 15772467302) (lf 97318390276241))) (node (node (lf 13355786375) (lf 13490495621) (lf 68726792364093) (lf 13355786375)) (node (lf 47830836371463) (lf 1712209) (lf 3449251) (lf 47830836371463)) (node (lf 1384489) (lf 14967070875) (lf 136350717116456) (lf 1384489)) (node (lf 12752142502) (lf 1908841) (lf 12752142502) (lf 12752142502))) (node (node (lf 92918464454789) (lf 7896134315035445444742) (lf 17249018081) (lf 92918464454789)) (node (lf 102815008792731) (lf 14698586323) (lf 138548129792016) (lf 102815008792731)) (node (lf 1925307) (lf 121510330736797) (lf 14362894422) (lf 1925307)) (node (lf 68723570860085) (lf 16712016041) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 87420906365063) (lf 8560226109437932765320) (lf 3277117) (lf 87420906365063)) (node (lf 999903581552459918) (lf 1540282755446259734) (lf 86871887822876) (lf 999903581552459918)) (node (lf 11879702695) (lf 122609976598687) (lf 126458065109076) (lf 11879702695)) (node (lf 139100905971885) (lf 7584211047) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 4630618117) (lf 581699) (lf 1024053) (lf 4630618117)) (node (lf 99516339658901) (lf 14832738445) (lf 3359079) (lf 99516339658901)) (node (lf 12148056197) (lf 136903762026697) (lf 1925155) (lf 12148056197)) (node (lf 1482931) (lf 127558517031076) (lf 16643981419) (lf 1482931))) (node (node (lf 1122313) (lf 1630279) (lf 1153060609606910172) (lf 1122313)) (node (lf 2214797321) (lf 62127843385361) (lf 3441023) (lf 2214797321)) (node (lf 97318121808009) (lf 53332555767837) (lf 109963242962996) (lf 97318121808009)) (node (lf 12752142502) (lf 66527500755017) (lf 12752142502) (lf 12752142502))) (node (node (lf 110512261111941) (lf 12101532530700077023300) (lf 3293443) (lf 110512261111941)) (node (lf 1286173) (lf 8043744303020015894674) (lf 92369177608216) (lf 1286173)) (node (lf 7315267629) (lf 1826911) (lf 1597552) (lf 7315267629)) (node (lf 12685107381) (lf 893035) (lf 12685107381) (lf 12685107381))) (node (node (lf 792713258540826760) (lf 1695949) (lf 3490121) (lf 792713258540826760)) (node (lf 53328528793629) (lf 118761685926086) (lf 116558702215196) (lf 53328528793629)) (node (lf 11745419407) (lf 1585320401457348688) (lf 138552693194836) (lf 11745419407)) (node (lf 4228341791) (lf 13577312605488510992464) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 13221568645) (lf 1859779) (lf 140754200363224) (lf 13221568645)) (node (lf 117110136316053) (lf 14027448519) (lf 3309933) (lf 117110136316053)) (node (lf 127005338443943) (lf 123709622395033) (lf 13087604776) (lf 127005338443943)) (node (lf 1466515) (lf 1612349146718330918) (lf 16912449648) (lf 1466515))) (node (node (lf 40134926082057) (lf 118211393167559) (lf 1153060608667254972) (lf 40134926082057)) (node (lf 14496768148) (lf 123709085573265) (lf 85771570872336) (lf 14496768148)) (node (lf 8560081976655523119240) (lf 139103322218715) (lf 126455917625396) (lf 8560081976655523119240)) (node (lf 8120508441) (lf 62129453998121) (lf 8120508441) (lf 8120508441))) (node (node (lf 6198790635083801870468) (lf 119311039013063) (lf 3424537) (lf 6198790635083801870468)) (node (lf 846763051944411276) (lf 990910679573217428) (lf 116558433779736) (lf 846763051944411276)) (node (lf 11879686285) (lf 6510338079) (lf 116561655005256) (lf 11879686285)) (node (lf 139100906021021) (lf 2056427) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 936845489248239752) (lf 1794255) (lf 3424599) (lf 936845489248239752)) (node (lf 18143888220177) (lf 119311441764553) (lf 138548935098396) (lf 18143888220177)) (node (lf 1450033) (lf 1585320401323032608) (lf 14362214486) (lf 1450033)) (node (lf 1564831) (lf 13577312604388730732592) (lf 1564831) (lf 1564831))))) (node (node (node (node (lf 1106053) (lf 17248542897) (lf 1859763) (lf 1106053)) (node (lf 29139004497941) (lf 14027432133) (lf 3375457) (lf 29139004497941)) (node (lf 95119098552453) (lf 123709622509721) (lf 123155906297886) (lf 95119098552453)) (node (lf 97318524493969) (lf 15638225061) (lf 15033303136) (lf 97318524493969))) (node (node (lf 13221798021) (lf 13758963909) (lf 16980599003) (lf 13221798021)) (node (lf 6641530511650192507012) (lf 16040845519) (lf 3457393) (lf 6641530511650192507012)) (node (lf 15503581351) (lf 14967087323) (lf 126455112319016) (lf 15503581351)) (node (lf 99517749035156) (lf 1071984270166999206) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 110511187370119) (lf 127007083520135) (lf 141304224751841) (lf 110511187370119)) (node (lf 50029859676187) (lf 941365585509941392) (lf 109960827043856) (lf 50029859676187)) (node (lf 1532077) (lf 123709890928797) (lf 138550545711156) (lf 1532077)) (node (lf 16845889723) (lf 136904835915945) (lf 16845889723) (lf 16845889723))) (node (node (lf 918820095555379332) (lf 128107668906121) (lf 3260715) (lf 918820095555379332)) (node (lf 104464276209806) (lf 188022797295686) (lf 10201464856) (lf 104464276209806)) (node (lf 15906349229) (lf 123710025162959) (lf 138551887888456) (lf 15906349229)) (node (lf 16980091053) (lf 15906480301) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 1597575) (lf 17181425852) (lf 991317) (lf 1597575)) (node (lf 99516339626131) (lf 14832738501) (lf 3490145) (lf 99516339626131)) (node (lf 11342749829) (lf 123709622493385) (lf 11274616867) (lf 11342749829)) (node (lf 11879686289) (lf 15906414757) (lf 136354877866086) (lf 11879686289))) (node (node (lf 11208351879) (lf 14295867589) (lf 141304224768221) (lf 11208351879)) (node (lf 1253401) (lf 62127843434569) (lf 3416479) (lf 1253401)) (node (lf 3288670247) (lf 1810525) (lf 138549740404776) (lf 3288670247)) (node (lf 1556658) (lf 66528037642343) (lf 1556658) (lf 1556658))) (node (node (lf 110510650499205) (lf 8486430125394151096454) (lf 141304157634784) (lf 110510650499205)) (node (lf 120407194837147) (lf 14295916691) (lf 85772107743256) (lf 120407194837147)) (node (lf 128655344124076) (lf 139103053717661) (lf 15033983072) (lf 128655344124076)) (node (lf 68723570810925) (lf 15638012073) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 96217938927759) (lf 8560262138234951729288) (lf 3547567) (lf 96217938927759)) (node (lf 122058542669966) (lf 119311441748167) (lf 92369446043676) (lf 122058542669966)) (node (lf 12819243183) (lf 1008928926708973774) (lf 15772319828) (lf 12819243183)) (node (lf 139100905971869) (lf 7584211023) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 9463472261) (lf 1614019) (lf 696373) (lf 9463472261)) (node (lf 117108525703317) (lf 15906480269) (lf 3424615) (lf 117108525703317)) (node (lf 810742502202318980) (lf 119311307448473) (lf 16643981347) (lf 810742502202318980)) (node (lf 12550840499) (lf 129757540286628) (lf 16644923512) (lf 12550840499))) (node (node (lf 40134925950981) (lf 47834058006599) (lf 1153060609606910140) (lf 40134925950981)) (node (lf 10330320810210796666888) (lf 62128917192721) (lf 3473791) (lf 10330320810210796666888)) (node (lf 128104984289417) (lf 68725987057741) (lf 116560312827956) (lf 128104984289417)) (node (lf 3557105689) (lf 57731273269289) (lf 3557105689) (lf 3557105689))) (node (node (lf 92919001391241) (lf 12101424440460528091144) (lf 3350935) (lf 92919001391241)) (node (lf 85837127537679366701088780) (lf 1744981) (lf 98966247473176) (lf 85837127537679366701088780)) (node (lf 7315365933) (lf 6510338139) (lf 16643981379) (lf 7315365933)) (node (lf 12685107357) (lf 1941739) (lf 12685107357) (lf 12685107357))) (node (node (lf 936828446616682632) (lf 1679555) (lf 3293515) (lf 936828446616682632)) (node (lf 18144022437905) (lf 122060287959238) (lf 117658213859356) (lf 18144022437905)) (node (lf 16040452263) (lf 1585320401457348640) (lf 123159664394326) (lf 16040452263)) (node (lf 1564859) (lf 13577312605488510992432) (lf 1564859) (lf 1564859)))) (node (node (node (lf 10000375941) (lf 1613893) (lf 17181909224) (lf 10000375941)) (node (lf 99516339626117) (lf 14966989007) (lf 3342701) (lf 99516339626117)) (node (lf 11342766215) (lf 136904298930329) (lf 109962437656616) (lf 11342766215)) (node (lf 1482805) (lf 13208364209916567142438) (lf 138555109113976) (lf 1482805))) (node (node (lf 84122371432583) (lf 127007486189767) (lf 25636487262) (lf 84122371432583)) (node (lf 118757524668552) (lf 123709085556937) (lf 86871082516496) (lf 118757524668552)) (node (lf 1044931881915957384) (lf 139103053766869) (lf 12080472116) (lf 1044931881915957384)) (node (lf 4228358203) (lf 16712016103) (lf 4228358203) (lf 4228358203))) (node (node (lf 7379454313395251101828) (lf 128106595147913) (lf 3522841) (lf 7379454313395251101828)) (node (lf 990878240020267148) (lf 972894631594852500) (lf 117657945423896) (lf 990878240020267148)) (node (lf 15906250925) (lf 6376054863) (lf 117661166649416) (lf 15906250925)) (node (lf 12685058221) (lf 1941613) (lf 12685058221) (lf 12685058221))) (node (node (lf 10403094675) (lf 1925327) (lf 3473751) (lf 10403094675)) (node (lf 53328528777241) (lf 136903762043093) (lf 92369580261406) (lf 53328528777241)) (node (lf 62125695688745) (lf 1013431976714764496) (lf 136353804124246) (lf 62125695688745)) (node (lf 12819226783) (lf 2056419) (lf 12819226783) (lf 12819226783))))) (node (node (node (node (lf 1204357) (lf 17248526513) (lf 1728691) (lf 1204357)) (node (lf 29139004465157) (lf 14832771277) (lf 3408225) (lf 29139004465157)) (node (lf 11611218085) (lf 136903762043081) (lf 15771877406) (lf 11611218085)) (node (lf 11879702673) (lf 15235326117) (lf 136354475212896) (lf 11879702673))) (node (node (lf 7231862348606289805445) (lf 14295834821) (lf 16980598971) (lf 7231862348606289805445)) (node (lf 47830836387863) (lf 14966972559) (lf 3482023) (lf 47830836387863)) (node (lf 15503515783) (lf 14832853203) (lf 15771959336) (lf 15503515783)) (node (lf 103366241058964) (lf 1044962122311188646) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 110512261111943) (lf 127008023109831) (lf 17249050873) (lf 110512261111943)) (node (lf 50031738724379) (lf 1008921229322190992) (lf 15771762704) (lf 50031738724379)) (node (lf 1532079) (lf 139103322218701) (lf 13423370312) (lf 1532079)) (node (lf 9224227824150620029082) (lf 128108608430249) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 918828891648401540) (lf 8560262142083443769540) (lf 3309867) (lf 918828891648401540)) (node (lf 122056462254222) (lf 188022797295638) (lf 136349643374616) (lf 122056462254222)) (node (lf 15906218125) (lf 123710025097375) (lf 117661971955796) (lf 15906218125)) (node (lf 16980091037) (lf 1135037413930401964) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 1597587) (lf 17181425840) (lf 991285) (lf 1597587)) (node (lf 117108525670547) (lf 15906480325) (lf 3514795) (lf 117108525670547)) (node (lf 12148121765) (lf 136904298930389) (lf 12080021539) (lf 12148121765)) (node (lf 11879653521) (lf 129757943185604) (lf 138553901154406) (lf 11879653521))) (node (node (lf 13355835527) (lf 14295801989) (lf 141304224653533) (lf 13355835527)) (node (lf 18143619768329) (lf 62128917192777) (lf 3359103) (lf 18143619768329)) (node (lf 92919941079177) (lf 68725987057755) (lf 12080144436) (lf 92919941079177)) (node (lf 1458342) (lf 62129454243913) (lf 1458342) (lf 1458342))) (node (node (lf 92919001325701) (lf 8486466157489704943750) (lf 3227907) (lf 92919001325701)) (node (lf 981886983818403986) (lf 14698602707) (lf 86871619387416) (lf 981886983818403986)) (node (lf 1417261) (lf 8265136760400524181660) (lf 15436636262) (lf 1417261)) (node (lf 68723570810909) (lf 136904835670185) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 113810124972175) (lf 8560262142083443753096) (lf 3375433) (lf 113810124972175)) (node (lf 999903581552459918) (lf 999917878962176198) (lf 98966515908636) (lf 999903581552459918)) (node (lf 16040468655) (lf 1008928926708908190) (lf 14227996756) (lf 16040468655)) (node (lf 139100905906333) (lf 7584210991) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 10000343173) (lf 1630403) (lf 2039929) (lf 10000343173)) (node (lf 99516071190661) (lf 5302181903) (lf 3457383) (lf 99516071190661)) (node (lf 1368103) (lf 136903762026649) (lf 16912449571) (lf 1368103)) (node (lf 12148170899) (lf 129757942939812) (lf 16913358972) (lf 12148170899))) (node (node (lf 40133852274697) (lf 56630151028807) (lf 1153060609606779068) (lf 40133852274697)) (node (lf 119307280490633) (lf 123709085573321) (lf 3506559) (lf 119307280490633)) (node (lf 792726454291169416) (lf 68725987057693) (lf 117659824472116) (lf 792726454291169416)) (node (lf 8120606761) (lf 66528037642313) (lf 8120606761) (lf 8120606761))) (node (node (lf 110512261177481) (lf 12101532530700077023240) (lf 3547567) (lf 110512261177481)) (node (lf 85837127663781805736230924) (lf 121510599237781) (lf 13087473688) (lf 85837127663781805736230924)) (node (lf 11879686309) (lf 6510338135) (lf 16644595832) (lf 11879686309)) (node (lf 16980091067) (lf 1958123) (lf 16980091067) (lf 16980091067))) (node (node (lf 936845489248256140) (lf 1925325) (lf 3359055) (lf 936845489248256140)) (node (lf 53328528793625) (lf 122060220809414) (lf 15771861020) (lf 53328528793625)) (node (lf 12819226767) (lf 12986944728738600452128) (lf 126458199326806) (lf 12819226767)) (node (lf 12819325087) (lf 13577312605488510795824) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 11074117765) (lf 46734412161093) (lf 17181909208) (lf 11074117765)) (node (lf 117108525670533) (lf 14966972615) (lf 3285391) (lf 117108525670533)) (node (lf 15503532199) (lf 136903761928345) (lf 116559507521576) (lf 15503532199)) (node (lf 434197) (lf 128108608413863) (lf 434197) (lf 434197))) (node (node (lf 92918464454791) (lf 113812943986823) (lf 25636487230) (lf 92918464454791)) (node (lf 14496768136) (lf 114912724066449) (lf 92368640737296) (lf 14496768136)) (node (lf 1044931881915941000) (lf 121510733455517) (lf 15772057652) (lf 1044931881915941000)) (node (lf 12819341499) (lf 15638257865) (lf 12819341499) (lf 12819341499))) (node (node (lf 86321394720901) (lf 128106595131529) (lf 3391773) (lf 86321394720901)) (node (lf 990895282651873428) (lf 990909030104334484) (lf 123155503644696) (lf 990895282651873428)) (node (lf 12684992677) (lf 6376054815) (lf 123158724870216) (lf 12684992677)) (node (lf 12685058205) (lf 13429788191944845393964) (lf 12685058205) (lf 12685058205))) (node (node (lf 12013707411) (lf 1794243) (lf 3490135) (lf 12013707411)) (node (lf 53328528777233) (lf 119311441764505) (lf 98966650126366) (lf 53328528777233)) (node (lf 62125695672361) (lf 1153045214564942040) (lf 138552827412566) (lf 62125695672361)) (node (lf 12819226783) (lf 2056403) (lf 12819226783) (lf 12819226783))))) (node (node (node (node (lf 1597573) (lf 12752224432) (lf 137454121795762) (lf 1597573)) (node (lf 99516071190675) (lf 15906513101) (lf 3440993) (lf 99516071190675)) (node (lf 99517145063557) (lf 119311441666201) (lf 136350046027806) (lf 99517145063557)) (node (lf 11879686313) (lf 15906709701) (lf 138553498501216) (lf 11879686313))) (node (node (lf 11208302727) (lf 117111478853765) (lf 2072701) (lf 11208302727)) (node (lf 47830836371475) (lf 8781650092566125265038) (lf 3506545) (lf 47830836371475)) (node (lf 1035923583082487942) (lf 16846151899) (lf 11275206696) (lf 1035923583082487942)) (node (lf 12819259559) (lf 1071983720075411622) (lf 12819259559) (lf 12819259559))) (node (node (lf 84122371432581) (lf 127008023044231) (lf 17249050849) (lf 84122371432581)) (node (lf 87421711769747) (lf 14430150867) (lf 136349106503696) (lf 87421711769747)) (node (lf 1925295) (lf 139103053717709) (lf 14228676692) (lf 1925295)) (node (lf 1548349) (lf 16712016073) (lf 1548349) (lf 1548349))) (node (node (lf 918828892453707908) (lf 7969930299079227113608) (lf 3326251) (lf 918828892453707908)) (node (lf 122058542669978) (lf 188022327394326) (lf 138548666662936) (lf 122058542669978)) (node (lf 8707709976289488437388) (lf 122610245099679) (lf 123159530176596) (lf 8707709976289488437388)) (node (lf 103915996946589) (lf 1957999) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 106662426886276) (lf 17181409456) (lf 1024085) (lf 106662426886276)) (node (lf 117110136283283) (lf 15906611405) (lf 3539297) (lf 117110136283283)) (node (lf 11611185285) (lf 123709622493337) (lf 14227767331) (lf 11611185285)) (node (lf 797232803100295312) (lf 129757943185572) (lf 1925232) (lf 797232803100295312))) (node (node (lf 13356032135) (lf 7822338331541218279556) (lf 139104127525053) (lf 13356032135)) (node (lf 2214797335) (lf 53331750363153) (lf 3383707) (lf 2214797335)) (node (lf 97318121824393) (lf 68725987057749) (lf 13087703092) (lf 97318121824393)) (node (lf 1556646) (lf 62129454243881) (lf 1556646) (lf 1556646))) (node (node (lf 110511187370117) (lf 1646665) (lf 3252619) (lf 110511187370117)) (node (lf 981886983952621714) (lf 14430134419) (lf 10200834072) (lf 981886983952621714)) (node (lf 4094042157) (lf 9298167940976811278492) (lf 1925315) (lf 4094042157)) (node (lf 11658900734477227884572) (lf 1117020816129196200) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 113810124955783) (lf 12175328519692063703106) (lf 3424585) (lf 113810124955783)) (node (lf 18144022470681) (lf 122060287959250) (lf 13087506460) (lf 18144022470681)) (node (lf 12819226791) (lf 1843297) (lf 136353669906516) (lf 12819226791)) (node (lf 1564735) (lf 131407344681134) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074084997) (lf 1728707) (lf 141303956185305) (lf 11074084997)) (node (lf 117108257235077) (lf 100949364644900102929432590) (lf 3506535) (lf 117108257235077)) (node (lf 11745435815) (lf 136904298930377) (lf 98967321215016) (lf 11745435815)) (node (lf 1532083) (lf 1612349146718330950) (lf 16643981424) (lf 1532083))) (node (node (lf 40134926016521) (lf 56630687899719) (lf 1139548160517701820) (lf 40134926016521)) (node (lf 10268868744) (lf 114912858284177) (lf 83572547584016) (lf 10268868744)) (node (lf 1044931881915957412) (lf 123709890978005) (lf 123157382692916) (lf 1044931881915957412)) (node (lf 8120606745) (lf 66528037642281) (lf 8120606745) (lf 8120606745))) (node (node (lf 110512261243017) (lf 12101532530700077006856) (lf 3383707) (lf 110512261243017)) (node (lf 121506572181645) (lf 990910679573217476) (lf 109961363914776) (lf 121506572181645)) (node (lf 12685025453) (lf 53332690001951) (lf 16913031292) (lf 12685025453)) (node (lf 103916399665309) (lf 1925347) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 936845489248256136) (lf 1695939) (lf 3359063) (lf 936845489248256136)) (node (lf 53328528793617) (lf 123709622509781) (lf 136349911810076) (lf 53328528793617)) (node (lf 16040583343) (lf 1585320401457250336) (lf 15772336214) (lf 16040583343)) (node (lf 1564847) (lf 13577312605488242360368) (lf 1564847) (lf 1564847)))) (node (node (node (lf 11074183301) (lf 42336097181701) (lf 16712007896) (lf 11074183301)) (node (lf 117110136348821) (lf 16040714439) (lf 3375473) (lf 117110136348821)) (node (lf 127004935774343) (lf 8265118743802991411352) (lf 117659019165736) (lf 127004935774343)) (node (lf 103366241173668) (lf 127008828350631) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 110510650499207) (lf 127008023060679) (lf 25636356158) (lf 110510650499207)) (node (lf 118757524668552) (lf 123709085524113) (lf 98965710602256) (lf 118757524668552)) (node (lf 10994736881380318609442) (lf 123709890928845) (lf 12080513076) (lf 10994736881380318609442)) (node (lf 12685107355) (lf 15638257833) (lf 12685107355) (lf 12685107355))) (node (node (lf 95118293082253) (lf 119311039013001) (lf 3522845) (lf 95118293082253)) (node (lf 990895282651873420) (lf 990910679573102740) (lf 126454038577176) (lf 990895282651873420)) (node (lf 11611185293) (lf 123710025195735) (lf 15772221512) (lf 11611185293)) (node (lf 16980091061) (lf 16980484301) (lf 16980091061) (lf 16980091061))) (node (node (lf 14161191059) (lf 1925339) (lf 3391835) (lf 14161191059)) (node (lf 53328528744465) (lf 123709622509769) (lf 116558836432926) (lf 53328528744465)) (node (lf 62125695639569) (lf 1153045214430691536) (lf 126458870415456) (lf 62125695639569)) (node (lf 12819341489) (lf 2056371) (lf 12819341489) (lf 12819341489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a2cec23705c5 0x6aa22cc4590952 0x13c007459f8322 0x7740d045a18086) (w 0x169625784768b47 0x33a2d3c4030745 0x33e06d80e1037e 0x36e0438095001d)) (q (w 0xbca0dfc4af0959 0x3322d4c3630472 0x52a066c199032e 0x14ca0fdc1f503f6) (w 0x16ae2a085310622 0x16b618a831d0ab1 0x16b42b083130add 0x135c18884d88b5b))) (q (q (w 0x15722d6c5ad09ca 0x15822d7c31d0636 0xc662d785850632 0x139426b831709b9) (w 0x12ac22e43198632 0xc4c299445d890a 0x12bc24145af8a62 0xddc2d9c4ad0b63)) (q (w 0x16de1d583f68b6b 0x13922dcc3cd0841 0x11da2ddc4d7078e 0x4741d245b18b62) (w 0x122e246848a8b7b 0xb5a2dfc23f05e1 0x26427842218442 0x61c0a545c189da)))) (q (q (q (w 0x14c418e85408b87 0x34c22e83788b8b 0x1176257849e81a7 0xf3420f44918922) (w 0x11942408472893f 0x6b22e3c13f04de 0x23c00745c98236 0xa5614a82e28b97)) (q (w 0x119a2e6c1df0869 0x6ba229c13f08a6 0x173e0fc84678236 0x14ca2e8c4250295) (w 0x17062e080910126 0x52a2e9c1910341 0x155400745d582aa 0xc1c18e857a8aab))) (q (q (w 0x1584184855a8baf 0x45c0d745d78bae 0x176e19784e68bb3 0x4fa2eec4050359) (w 0x1174256446588ca 0x47e08f813a88bb 0x172a2efc1e5041d 0x89416d45cb8142)) (q (w 0x178e1ce841e8bc3 0xb5a215c42b080d 0x5a410345e58456 0xca41b545e782de) (w 0x17a607580e3053a 0x107a2f5c2250721 0x17be1ce85ed8622 0x11e22f8c077096d))))) (q (q (q (q (w 0xb8c25885f38952 0x17de254846e8beb 0x17e612a8487890e 0xdc2f845fb86ee) (w 0x17c623682550062 0x9540c58037096d 0xb8a2f8c46d0be2 0x17c42fec45708ee)) (q (w 0x8c40d581970296 0xe322ffc35509c2 0x17c412883e50436 0xee415684e108da) (w 0x10fc0f785fe8be3 0xee42f88457095a 0x12b615683550462 0xe341c8816107c9))) (q (q (w 0x56c0b0813c8be3 0x47426845ff87ca 0x9c42228123095a 0x92415082990836) (w 0xe7c2f784d7042a 0xbec26d839d005e 0x68a256c4e30bc6 0xd5417145e38322)) (q (w 0x126024813c8bdf 0x52a1efc3df0719 0x10fa0ecc1d903da 0x22c00746018b66) (w 0xdc2301c1a10136 0x181e25a86058916 0x12b426c840f09cd 0x123423e44ad888a)))) (q (q (q (w 0x182e0cb814a8c13 0x106a306c59f09a5 0x12b6256860f873a 0x1062308c2ad06f1) (w 0x6cc28e461385f6 0x116a30ac533023a 0x7840fd445588aa 0xdda22dc20f041a)) (q (w 0x113400046178566 0x324073444d889e 0x48c30581aa889f 0x18660c8819e8c17) (w 0x182c0cb81c3080d 0x3a0e1c1230296 0x4640a5461b832a 0xab41dc82548c3b))) (q (q (w 0x32406f461f8072 0x684088861a81bf 0x43430c461b834a 0x167c0e182010c43) (w 0x188e24383788387 0x146a230c461027d 0x7440a54625823a 0x79c0eb814a8c4f)) (q (w 0x79e25284a283af 0x5740d044a38912 0x18ae222841a8c53 0x18aa316c3e1086d) (w 0xf841c7462f873a 0x6cc08e852a8c63 0x70e17581c28c67 0x6cc2a1841b083e)))))) (q (q (q (q (q (w 0xe7c1ce811d0a56 0x7e410342eb8b2a 0x103c31782ea8c6b 0x75c30142eb895a) (w 0x3ec1b941d78322 0x48c0eb84f90662 0x18cc2a1859506aa 0x18ce23b85ee8c07)) (q (w 0x854301848308ae 0x15f4256802f0462 0x7bc2cf42eb85d6 0x75e09181d68c07) (w 0xbaa31bc1f90b3d 0x3a175c62f081e 0x18e620382cb0222 0xe4231dc48306e5))) (q (q (w 0xbec20f463d845a 0x52c0e086388c7f 0xbec188824904f6 0x178c20f81a102ba) (w 0x8542e581230322 0x7061cf839d005e 0x115c07d83350c75 0x8540eb863309e2)) (q (w 0x15ac256802f0462 0x18bc0e0857106aa 0x70c2b241d785d6 0xe7420f856b073e) (w 0x75c17581c10c1e 0x12b417586150383 0x75e06380dc8387 0xdda175c1f90bd1)))) (q (q (q (w 0x115e1aa82e90b62 0xb5a2e5c22d05bd 0xd5428f45e9844a 0xb2c0cc84068c1f) (w 0x23406380808c2b 0x17c2040c2cb0332 0x11b412980c78436 0x115c23b80b1095e)) (q (w 0xd54138827b05d2 0x13f2129c53f055a 0x14c412980a505d6 0xe7c1ce82310a6a) (w 0x70431784ad06de 0x70611d82450542 0xa8408e82eb09f5 0xdbc0528253848a))) (q (q (w 0xddc07a825285d7 0x120c08e8527055a 0xbac1748477095e 0x183c28f836f0462) (w 0x47411d8625048a 0x70625681c10366 0x70410a863f0491 0x17b4017839d0386)) (q (w 0x9420e0c39d0386 0xab41dc846d018e 0x17bc23b8599095e 0x11142be85630a56) (w 0x8c412482710836 0x107a063c02f042a 0x31e06381c38612 0x8ee0e0839d0385))))) (q (q (q (q (w 0x4741ce839f018d 0xb4420340c78382 0x94e18a841e848b 0xe740e0831d083d) (w 0x9ec0e1824885d7 0xbc10a82eb018e 0x392063c1c1073a 0x1044063407b80f6)) (q (w 0x70e16382ee81cb 0x31c175c40f0a65 0xe740e0825301ca 0x3960ed8626818f) (w 0x182a1cfc1110345 0x178c0ae814b037a 0x92413d861b0246 0x31c06d841f063a))) (q (q (w 0xe7401782150476 0x11741f940c78382 0x7061f6817b0876 0x107a11dc31b083d) (w 0xfce18b839d878e 0x2940d781f909f9 0x125c1f4839688af 0xb9c23bc47d091a)) (q (w 0x14d411b853f08ae 0x11241d9841d0602 0xb9e0d985390a62 0x39422bc6210295) (w 0x8dc1ae82e8895b 0x18960c881ac8c37 0x67a1f9c3f305ce 0x1072313c4330712)))) (q (q (q (w 0x5540cf462f8602 0x18ce0ad843307fe 0x171a31cc3e90875 0xfda060c0c10186) (w 0x4340a540c388ba 0x18ee0f981f708bb 0x1502320c0c30875 0x6cc1f986438c4a)) (q (w 0x12a425843f38372 0x191e186841c8c8b 0xe041d246498892 0x17c070464b8776) (w 0x193e224862e8c9b 0x6cc1f9864b0c85 0x193c29a43f38372 0x192e0f984ac8c87))) (q (q (w 0x15dc328c59f02de 0x190c329c4490c5e 0x6aa32ac3f30366 0xb3c178465782de) (w 0x15042c986508cb3 0xfcc0dc81b30caa 0x12a4258843e8ca3 0xd74172847988f2)) (q (w 0x7bc0fc8507014a 0x6cc2a0859f0372 0x195a32ac6510372 0x165407246578322) (w 0xeec093465b83be 0x112420d81290cae 0xf6413f82448caf 0x186408683830296))))))) (q (q (q (q (q (q (w 0x1074186841b0322 0xf5c12243838892 0xe0c07283d904fe 0x2c090859f03e6) (w 0x107418686570012 0x48622482e10322 0xe6c122c48d092d 0x29430d83e908fa)) (q (w 0xe0e11b81f909fa 0x65c0a581570419 0x14c429f83830356 0x106c20e83a9062e) (w 0x14e429e8449022a 0x106a23ec1b3024a 0x7840a5448d8776 0x1124246449783a6))) (q (q (w 0x11f409481270caf 0x5bc106447d8242 0x11f6224847d02d2 0x14fa32ec4490415) (w 0xea418b85310706 0x11240d9841b083a 0x6cc08a85390cba 0xe0e090847d0cae)) (q (w 0x1952122c24508e1 0xfce1f986510706 0x48631281210ca5 0x6a40f981f70959) (w 0x7cc22e44718322 0x48c072859f033e 0x4842c9819108e2 0x12b601781ac88fb)))) (q (q (q (w 0x49c328c1f70b3d 0x644256859308e2 0x486090812908fa 0x482238c29f07dd) (w 0x57c07041218372 0x48609083f288fb 0xb9a1f9c3170839 0x11241f986430706)) (q (w 0x6e40d981210a82 0x48432b854085cf 0x48617381b90366 0x1282173c3810745) (w 0x5bc09343838952 0x10142ee81ab07e7 0x194e01380bc8c87 0x6b40d584ad07e5))) (q (q (w 0x112420d43f385e2 0x83c0fb84968cab 0x1944072465d841a 0x5a60b481ae8cbf) (w 0x13341ae847705c5 0x104c306447783f2 0x19541d484e308ee 0xdbc20a8319046e)) (q (w 0xc3426c862f09b6 0xdfa18cc449083a 0x124a23bc3450576 0x129424a46458c8a) (w 0x129618d841c892b 0xc6622481210632 0x137c252c4490949 0x16a18cc1210632))))) (q (q (q (q (w 0x2e40d68027002a 0x5405c4655817a 0xeec20f4661817a 0xe0e1c1846e8cc7) (w 0x82c107818b03f5 0xc6632b831888df 0x6d426984e10cbd 0x6d4306465789ca)) (q (w 0x7cc0a5460d83ee 0x13840f984568ccb 0x115e0da84d30c1a 0x115a306c2f70385) (w 0x134c2cf84e50cae 0xc6409084e5036a 0x5bc2c9864a8243 0xf4c219859488af))) (q (q (w 0x83c0aa814b07b2 0x2f2325c65b0c32 0x36c16880270606 0x9fc1eb854f080e) (w 0x102432540db87b2 0x26404380da85a3 0x15b41f4856881b7 0x186406d845c8607)) (q (w 0x7cc16882010ba6 0x167c0b784570322 0x5ac2ea40db8c4a 0xb4601483a482df) (w 0x6840d2819302dd 0x26416d4457841e 0x175600c839088bb 0x1172312c4030345)))) (q (q (q (w 0xc6406d464b858e 0xc6609281ac81b7 0x39232bc41d0b25 0x199e107820d03ee) (w 0x15aa334c4090b29 0x4440d2466b8816 0x19be03480768cdb 0x19c621286510295)) (q (w 0xfa41fb838304a9 0x9c0d643838562 0x18a631481a28ce7 0x6bc33ac17101d5) (w 0x103c2b541fd83fa 0x36e06d81208cef 0x832249c4a90925 0x52c0b4c1f702d2))) (q (q (w 0x14f422381e303aa 0x6aa254c0db036a 0x10242a14679832e 0x6d406d84a90cf7) (w 0x78c0ea814a8953 0xffc219867a8cfb 0x2f404485a10caa 0x102c299830f0172)) (q (w 0x7dc0a5818b02b6 0x4a4107820b03e6 0x36c0da853d0a5e 0xd7427e44a98952) (w 0x12a4223867a8b43 0x166a254c0db036a 0x5a433e86558822 0x12a406d85410b26)))))) (q (q (q (q (q (w 0x1a06209856e8cff 0x52c0ad84390682 0x164c0b4820b03e6 0x36c2a0867f041e) (w 0x36c2a086550952 0xf9c1d3467f8952 0x19fc22386548d07 0x36e25480db0a82)) (q (w 0x6ba254c01905b5 0x1a1608a867f83f2 0x150206dc4a501b5 0x1392343c4d30372) (w 0x1a1c344c1b50366 0x1a2e11882f08d0f 0x482346c41109cd 0xfec1c940db81b6))) (q (q (w 0xffc1e984328243 0x77c10581a108ae 0x93610a824c88af 0x922125c2150495) (w 0x84c1174249842a 0x16a617f85a8845f 0xf921f7c3d507dd 0xbf432543e587a6)) (q (w 0x11c61ea84708c97 0xf722d1c0910b45 0x29430d43dd87a2 0x18ce0f486328c37) (w 0xa522ffc3d30bfd 0xeb41c1429586b6 0x622880008707 0x9ba09fc463027d)))) (q (q (q (w 0x11d414b426f88e6 0xc8623f8320852f 0xc8214bc4af052d 0x11ac22f43218956) (w 0x4fe24e813e88a3 0x9ba000c4810001 0x153c007426f8902 0x9de13b800e88bf)) (q (w 0x3a10bc217001d 0x85400742138426 0x86610c800e842b 0x3a139c273001d) (w 0x1464007427d84fa 0x11ae2a2800e88c7 0x3a239c547001d 0x154400744758aae))) (q (q (w 0x12062a4800e88ff 0x3a24ec54d001d 0x152c00744ab89aa 0x1356297800e895f) (w 0x3a260c4c1001d 0x34140400f89de 0x1e0038280801b 0x6ba005c00b0501)) (q (w 0x342aa42818c16 0x13be2c980070016 0x65608481950345 0x1466044809708c5) (w 0x14be29882370a71 0x151629f83e90a71 0x85a2a3c1070345 0x19922a4c5dd0236))))) (q (q (q (q (w 0x83c10581850316 0x15360fb820c8a97 0x153e2a5867d030a 0x15460b5817500e1) (w 0x95a2abc01f033d 0x56c2e8460b8c46 0x10722e8c439086a 0x6140a5462385f6)) (q (w 0x164c26386658316 0x9bc24c83dc8d1f 0x12660fc81aa84df 0x1e2110c3470441) (w 0x19ba348c05d0096 0x17c038466f807e 0x7c60f8843e8d27 0xb6234ac44b041d))) (q (q (w 0x19bc2aa469785f2 0x8fc176466f8d22 0xb1c17c82ee85db 0x77c0ee84f88d23) (w 0x1a6e0ef85d28d33 0x1a5a34ec1df0c31 0xb1c16e4697858e 0xb1c17c85be8d3f)) (q (w 0x1a8e0f7843e8d43 0x1202352c00d0429 0x15dc00680070016 0x121e24382568d4f) (w 0xbc2354c24105e1 0xb1c17a46ab858e 0x17e62fc83788d5b 0x1102357c1bf0881)))) (q (q (q (w 0x27c2e946458c8a 0xb1c17646b183ba 0xd6428442ed85f2 0x1abe35784828d67) (w 0x1ad616382fb05b1 0xbc235bc32f06e5 0x121c1b846b9848e 0x27c050800e890f)) (q (w 0x8e412086a4801f 0x1a9604782148483 0xb6a007c08f001d 0x155c0d046bb811e) (w 0x1af624583728aaf 0x10ea35fc2cf042d 0xfa42d9c3730b66 0x1dc00980748d83))) (q (q (w 0x1b0e184841c80eb 0xdda362c2ad06e1 0x1072363c0ff055e 0x35c03346c98886) (w 0x1dc0ac801b0522 0x8fc32c401b80e6 0x152c319818e81af 0x111c0ef866702d2)) (q (w 0xc6c36446678a4a 0x1b361a082de8d97 0x2f417880290a31 0x14a2367c2c70172) (w 0x199c28b86cb081a 0x1b4625a84408ccf 0x1b4e333840f0a55 0xe0a36ac1f90415)))))))) (q (q (q (q (q (q (q (w 0xa41254383846e 0xb4601382d08daf 0x199c36cc4090a55 0x1b4c28e86490a52) (w 0x146433980bc8c93 0x148c34184408ccf 0x17ec2418237037e 0x3f4157835506ee)) (q (w 0x146c0d784bd03de 0x10c013803b0052 0x147c05e84030062 0x192429086cf0cce) (w 0x199e04984eb0a32 0xe0416846738752 0x14a2168c3b10a46 0x146c33382d104a6))) (q (q (w 0x146433980bd0086 0x16c417242d18172 0x107228cc3730763 0xf8421945b1888a) (w 0x19ce209851c8ccf 0x177417842d185a2 0x1b3e02182168d07 0xbbc369c29d0495)) (q (w 0x1b7616782f10db7 0x147236fc40b0a39 0x16c429546e1881e 0x1b8e36f85290dc2) (w 0x2e2372c0990ba5 0xb4428b86e30132 0x1b8e312839085a3 0xc7429483130dbd)))) (q (q (q (w 0x17c03c46df85a2 0x1b9e205852880f3 0x81c29286790cc9 0x63c0ad84368dd3) (w 0x6bc0d585e707fe 0x1ba60f286e9040e 0x174c375c40d0a2d 0x794205851d0126)) (q (w 0x11142e8865c8ddb 0x14940fb86ed0a52 0x1b9a374c6e903ca 0x14740f2820b088a) (w 0xdc2373c6e90696 0x7e427d83590c02 0x1ba419586e703de 0x148436f851b055a))) (q (q (w 0x18041bb46e78c92 0x7e427d835901e2 0xe6a374c2ad03de 0x8dc1f483f70922) (w 0x5e40c582810a46 0x12460d781150a4a 0x1baa376c1df0dd5 0x12440c781550d3a)) (q (w 0x6bc37682070bce 0x14a428f83b5055a 0x556374831505fa 0x145a248c18b040d) (w 0x55428e859f0826 0xb4437384eb0dd2 0x192429086df0a36 0x179e225820a82ab))))) (q (q (q (q (w 0x1b62324c35909f5 0x1b8236fc52902aa 0x55429586df062a 0xb720aac52705a2) (w 0xffc20284370716 0x31c1d142d18342 0x1824368438b8742 0xe7a304c59d07d2)) (q (w 0x89416f439f8142 0x6dc35885168da3 0x116a36fc15509a2 0x13aa22dc1d30cca) (w 0xcbc19a851d0dbe 0x180630083728dbf 0x1a7431dc63b0b3d 0x13440db85170a4a))) (q (q (w 0x3d435e46e182aa 0x7e421f84fb096a 0xdbc2f346bd83de 0x1b8429586df0d7a) (w 0x179e0aa84d10a52 0x145c2f381df0db1 0x5542688529036e 0xeec1c0838a8bcf)) (q (w 0x1b661f485230d7b 0x179c2d983e70a4e 0x1b8622286228dbf 0xfac1198295052d) (w 0xf9c36c42958b4a 0x120c0df843b052f 0x149c2f382ad06ee 0x179c1e3841a87d7)))) (q (q (q (w 0x17b236cc3eb0a36 0xcbc28e86e7878e 0x146c36c84450a56 0xfae2f386df07d6) (w 0x1b6625885f305c9 0x1b7e31f851f0876 0xea41d685ed0a35 0x147c11b82548dd3)) (q (w 0x1bae2f6863f0a36 0x147c376c2c705ad 0x95412b82370436 0x1bac1e384170a36) (w 0x122c1b8832b0dd2 0x18e425884b50bee 0x148c1dd86de84af 0xfac05780b104ae))) (q (q (w 0x149c14b815509a2 0x1b9c28d40b18bce 0x179c29380b1055a 0xf1c182841e8163) (w 0x103c058851c84af 0x2c62f384450a56 0x13ac058845b08dd 0x13ec07f84bd01f6)) (q (w 0x55426883eb01ea 0xbd430740b18a4a 0x6ac0d78405005e 0x7e4324429786a2) (w 0x31c33a812687d7 0x6ac0d7840505ea 0xa5c307835909f6 0xa5e058835107d6)))))) (q (q (q (q (q (w 0x6dc28b83eb0b3d 0x134405882970a52 0xc2c2f440b182aa 0xfae18586d0852f) (w 0x5ba22dc5250cbd 0x952237c61903e6 0x18ec30c446d88da 0x19ca22dc52508b6)) (q (w 0x2c429084490c8e 0x116c28b81b70a52 0xb62058c15509a2 0x1af2010c2d70042) (w 0x3dc30b415587ce 0x27411382de88b7 0x134608481a4897b 0x10d221cc1e50871))) (q (q (w 0xd2c21b443583ca 0x13ee1e4842089d7 0x146e177829d05e1 0x16c2291c2fb05dd) (w 0x14c05b4527862a 0xb6414582da8bcf 0x148e16385228517 0x17b220cc3c10831)) (q (w 0xc7424f45e9879a 0xb1c17c8220893f 0x192607f86168c1f 0xdf232fc1fb040d) (w 0x2643684673888e 0x1af616582d88ceb 0x1782368c16507c9 0xe041c846df8596)))) (q (q (q (w 0xb5c1fe84308dd3 0xbba141c283050e 0x16d42204287859a 0x1bae1e4841e859b) (w 0x70a377c29b04cd 0xc4c33a46f185fa 0x1bb611286ec8ceb 0x6b2379c0870329)) (q (w 0x22436f46f58332 0x1be602180bc8def 0x11e62f7835508f1 0xb5a2f7c3150839) (w 0x4740d646fb8682 0x1bfe04c81a28dfb 0x1a0e01380290d05 0x1bfe0c881090dfd))) (q (q (w 0x2f2380c0990d35 0xcac21b47038d06 0x1c1e18380bc8e0b 0x44a384c0570179) (w 0x4242f1415f82be 0x1c2e02582668bc7 0x2c003800d08e5 0x254239470d8ad6)) (q (w 0x91c35f470f810e 0x67a35fc2f305de 0x170a388c1090326 0xe042de45c38302) (w 0x95405683768e27 0x95619785b2815b 0x1c005800d0955 0xaec005471589c2))))) (q (q (q (q (w 0x111422b4717856a 0xabc07b837688af 0xf8e1f183928e33 0x142a389c3bf0e25) (w 0x1444072450b8792 0x144431d471b8ca2 0x14460c8871b033e 0x1a722a3c0a10a8d)) (q (w 0x7dc2ec463b8212 0x1c7609182e68e37 0x106a38fc4050345 0xbe42f047218792) (w 0x19141cc4723858e 0x1c961e4863e8c8b 0x10ea393c3090cc5 0x744388472986aa))) (q (q (w 0x1444208850c83a3 0xe8c14f82488e23 0x1cae02080b6853f 0x1432396c22505b9) (w 0x142a397c5110826 0xd541b8450b8366 0x18ac28a4731855a 0x149c28747338e22)) (q (w 0x143e38885150e5e 0x1434287850b099d 0xdfa267c7330a22 0x1034289450b8536) (w 0x133e288850d099e 0x8ba286c1f7035d 0xc1c2df40238046 0x144614986d08a1f)))) (q (q (q (w 0x1bb2289c0990e1d 0xc4c37b451585f2 0x35e18380d68b7f 0x1b72141c2850505) (w 0xf4413746d18012 0xf46223854e84df 0x182214ac35b0529 0xaac14a435b86aa)) (q (w 0x14a402a84c6852b 0x14a402285548a9f 0x19642a482f08c13 0x406080869c8a93) (w 0x9232cc0a10d49 0x77c11683930a22 0x13408381a50c4a 0xd3c16e41078132))) (q (q (w 0x1896139827d0426 0x1a961ac83550a01 0x68c202872b0c49 0x41c04c86f30212) (w 0x26426881dd03be 0x12ec07e84e8820f 0x3c407b84b88347 0x199426141a38346)) (q (w 0x12e615682b30abe 0x2c003800d0981 0x142c1be44bb898a 0xfdc0a8826e8983) (w 0x16d431c415187e2 0x130e01482f284df 0x1c2a061c0c30881 0x100416e4441844e))))))) (q (q (q (q (q (q (w 0x30626780c08a17 0x2226c4cf0899 0x133c2324001899e 0x114e267845288cb) (w 0x4fa230c4cf08c1 0x133c2e3413f899e 0x139417e857a899f 0xbec18a84da8b6b)) (q (w 0xc2426c45b58b6a 0xf2405845c78aca 0x10542da85c68c4b 0x4741df83a28b8f) (w 0xc0436446dd8702 0x30e15680c28d93 0x2f2376c2ad07ed 0x2c25746f38082))) (q (q (w 0x12be2c0800d000e 0x382343c6870161 0xb7a0b1c16502c6 0x59611380970626) (w 0x89c16f801504cd 0xfec20181c48def 0x1c3e101848c8e17 0x10ca388c1b50a49)) (q (w 0xe3a395c3d307b2 0xf4c13a838d0046 0x1b74292402387ae 0x1c3c2c983d5036a) (w 0x7fc101872a8e1f 0xe8c01783a08e5f 0xe9a399c3d707aa 0xf5c1ea8125095a)))) (q (q (q (w 0x101c03f845e895b 0xf5c1ec85570342 0x1c3c29e81ff095a 0x1fe387853d0322) (w 0xe320d0c0950cd9 0xf4c1c98109079e 0xc1c117807f07ae 0x68413a830905fa)) (q (w 0x26433541a183fe 0x7fe2c981ff0ba6 0x157c257823708f1 0x9d40ff831d0636) (w 0x15dc0f7827f04f6 0x68603f85890342 0x7fc0d082030839 0x6d437985248343))) (q (q (w 0x15da0ffc1a10a7a 0x92c2a4822f8706 0x2f401880570abe 0x5e40c684bb0b1e) (w 0x162413f827b04ea 0x14f438881ff00fe 0x198410186570342 0x12bc1ad857683ff)) (q (w 0xc7418d83090abe 0x7bc13f827b04ea 0x684206853c86b7 0x16241ad858e8343) (w 0x164a0ffc1ff00fe 0x19a20d0c1ff0342 0x8941c641ff8e5e 0x1c821adc3d707a6))))) (q (q (q (q (w 0xe0e0ff85930406 0x1bb4353862f0b01 0x12cc2f981e70c36 0xf1c21e855f0962) (w 0x7e4282841b07d2 0x9fc13d8275075e 0xe0c292858f03de 0x68438a81ff0b26)) (q (w 0x5e4101807f0b12 0x1fe13f827b04ea 0x19da011c63f0045 0xd441aa86a70a46) (w 0x5240bc84b90c82 0xebc13f827b04ea 0x6861f484450b2a 0x6841e3835b0ced))) (q (q (w 0x14f20d0c4450b2a 0x7fe2c981b50b3e 0x9d406d84af0342 0x149403f827f04f6) (w 0x36c2c041a18b1e 0x149403f81fe8707 0xf3e1e3835a83ff 0x15dc1aa86410972)) (q (w 0x19dc0a481790c46 0x7fc0d08525075e 0x14941c1858f07d2 0xab430284a68293) (w 0xf3c2af43838dda 0x12bc1a683550706 0xcac13f827b04ea 0x10c41f483af01b6)))) (q (q (q (w 0xd321e7c3d907a6 0xf3c353862f0c46 0x165439581e50862 0x9d41ec81790292) (w 0x14941e9827f04f6 0x5260ff81a10b1e 0x1caa0d0c4450e55 0x7fe0a385950cb6)) (q (w 0x14f21e7c0570e0d 0xf64219865b036e 0x51e2ca83d3028e 0x129c245870506f1) (w 0x12bc15980ff0b6e 0xf640bc8205088e 0x9ec0c684bb07a6 0x163c1f4827504fe))) (q (q (w 0x51e2ca81470292 0x14f205fc097017d 0x102c206856b0e02 0x51e2ca814709c2) (w 0x12bc2af83550705 0x9d418a83410b72 0x10c4195827f04f6 0x1b0c2bb83d907a6)) (q (w 0xc6c09980bc840b 0x9fc13a834d0476 0x7941ec83d30862 0x51c2c984450342) (w 0x5e410281490b2a 0x164c222858f07d2 0x4ce0a48595028e 0xeb4210831d0abd)))))) (q (q (q (q (q (w 0x11142c781330752 0x4ce2ca81470b26 0x9d418b83110699 0x104c2b5420584fe) (w 0xc54311822e862b 0x13ec102855f006a 0x79429e81330e2a 0x11140d0843103fe)) (q (w 0x5e42ca81470b26 0x63425d83d307b2 0x163c13a827f04f6 0x8dc12840358292) (w 0xe34011821b0aee 0x93c1eb83d30792 0xac41fb84a10bee 0x19da099c3e9075a))) (q (q (w 0x13ec099855f0622 0x6862048592828f 0x63425d8179028e 0xd413a827f04f6) (w 0x8a0a3c1490b1e 0x1124083402384ae 0x103c2c9853d0ad6 0xd40a484090822)) (q (w 0x3fc2d94205828e 0x15dc257832f06aa 0xd6c12b84490ad6 0xeac1d685930abe) (w 0x9fc13d82750752 0xcbc2b5421b87d2 0x1a9c245863f06f2 0x19041fb8355094e)))) (q (q (q (w 0x157c15980ff079a 0x9d42248133095e 0x86c1f4827f04f6 0x81438a858f0342) (w 0x63425d8035028e 0x9ec13a81790292 0x10642c4403584fe 0xeec2c44133806a)) (q (w 0xc042104147806a 0xe2c12485810892 0xf540a383a10e66 0xd42c483d704f6) (w 0x112418b8132828f 0x51c1e0838b0b02 0xd42c483d707aa 0x6bc08e87108267))) (q (q (w 0xd42c4859f0a7a 0xd6099859300fe 0x2e203fc0db0161 0xd3421b41338112) (w 0xf642ca81ff088e 0x51e1e9827f04ea 0x1ca0a4c5dd05dd 0xec22f41a180ce)) (q (w 0x9c0978126840b 0x8be017824a8437 0x106c222840f0b29 0x924129856a8493) (w 0x2b4174424989c2 0x2b61568237075a 0x122c05685ed0abd 0x12c42f985f7096a))))) (q (q (q (q (w 0x9241aa83e90e52 0xf5c1ea838b0b12 0x106c22485810b1e 0x106c22285950cee) (w 0x2b40118576815b 0xd54156826e8047 0x9261dd8022815b 0x3ec10781dd09e9)) (q (w 0x17cc2ce4035806a 0x9461aa87290962 0x9ee1ac80f504dd 0x1382158c3c90045) (w 0x14f41a681b30bde 0x7fc395843103ca 0x9fc13a83d90b2a 0xac403f852507a6))) (q (q (w 0x157c128857683ff 0x8c1f483c70d86 0x16042c782490b12 0x13d213ac2b100fe) (w 0x95419a856b0d62 0x14141f483590b66 0x14f401a859f03f2 0x7fc13a84e10366)) (q (w 0xac4292807f0b02 0xd62c782490b12 0x2f436882050989 0xd44320817f0cc2) (w 0xab41588525082e 0xf1c2af82510aee 0x163c1f484490b02 0xea401a82490b12)))) (q (q (q (w 0xbc32141ff8046 0x7fc0a482ef05e6 0xf1c2af82510aee 0x11242c08023082e) (w 0xd4158858907d2 0x9ea0a4c2490b1e 0xf1c2af81ff855a 0x14f42cf81f90a0a)) (q (w 0x14940a484e10366 0xd422485810562 0x8c12485890b1e 0xd62fa86388047) (w 0xb41254149846e 0x8c0dc8592805b 0x14f2102c4e10a4a 0x8142ca81b70c76))) (q (q (w 0x102427080230b26 0x832102c0230b26 0x6416f424983f2 0x1c042d1814684a3) (w 0x644102842703be 0x8c2068592828f 0x10240a38594840b 0x81429e80230b26)) (q (w 0x51e0a983f88047 0x11a20a9c0c901c5 0x83a09fc1cf027e 0x19c20e7c1df088e) (w 0x4941d242058046 0x9d635181aa84ab 0x6ac0f981f70295 0xf841c9427f8046))))))))) (q (q (q (q (q (q (q (q (w 0xba60da85368563 0x10fa18ac69b09a5 0x740af41bb8376 0x161c34e853682bf) (w 0xd361f08112863b 0x7ea0a5c0230295 0x8c14041fb8046 0x76601181d88503)) (q (w 0x3921adc0230be1 0x8c24b40e58046 0xe2e011865c8707 0x19f20b7c02302dd) (w 0x8c00343c18046 0xf4e011854a800f 0x19921eac0230ba1 0x8c00543d78046))) (q (q (w 0x36011800c8017 0xf42120c0230481 0x8c23743d18046 0xfe601185c287b3) (w 0x197a20cc0230e2d 0x8c30e44218046 0x10c6314827e8047 0x34005800709a9)) (q (w 0x7ec1fc8206887b 0x11a60ea83f888bf 0x1084237c1050279 0x73c0e883f88843) (w 0x82c0f983f883a3 0xfe42a64479841e 0x125e23c81d50782 0x1ba2250c3cb0dc5)))) (q (q (q (w 0x42430c44a7877e 0x1ae0358070895b 0x1c611887130a5d 0x9aa124c4690491) (w 0x178c29b44698796 0x128608484a08973 0x52a25dc1910b91 0xc5427344c583e6)) (q (w 0x12741e285bc862b 0x117e064845e878b 0x63403240dd81ba 0x37406c82070522) (w 0x11e206ec45f03f6 0x86a124c4470492 0x81c05b8117023a 0x131210dc1f9035e))) (q (q (w 0xf14235429183ee 0x11c436e43c58432 0x113c0a5445f8e26 0xf04105444f83f6) (w 0x131633c814a88f3 0xe92270c2a906ed 0x107a14fc3c3053e 0xe8a18bc3cd062e)) (q (w 0x128c1fb43a388e2 0x10c60c8843087ef 0x150c251c445092d 0x39414885d889eb) (w 0x5dc23844fb83b6 0x6bc1e185a70b7a 0x11c608e81ad0806 0x14e227dc4fb0959))))) (q (q (q (q (w 0x55631c843b02aa 0x100c282c1050c61 0x13f40d681af03f6 0x134c1cc80a5022a) (w 0x1c4c24f85390a8a 0xb8c172823100e2 0x55425885f30926 0x106c221853706aa)) (q (w 0x15042a183c90a7e 0x1496205840f09f6 0x11b2297c36509dd 0x4f2119c2950466) (w 0x60c09b446d882e 0x3d428c41378232 0x12840ca82128307 0x60e1ab8182832b))) (q (q (w 0x131a250c1e509d9 0xd1421e453d8566 0x10041ad43398672 0x474286845e868b) (w 0x149620985248a1b 0xe9a2a4c3550291 0x6fc31c43a78806 0x15360c686348a97)) (q (w 0xf522abc2910411 0x36c26e455f82d6 0x11e60b484788ad7 0x177c1ea81f70415) (w 0x11ec24a839683ef 0x16ec20d439785c6 0xf6410743d5882a 0x16c42e281df0416)))) (q (q (q (w 0xf5620983d5082a 0x14e429b85490a7d 0x14fc2a4853887b3 0x11ee0ef85370776) (w 0x73c105863303f5 0xe5a0e7c1df099a 0xfa411b81cf06ba 0xc7c1dd84e309be)) (q (w 0x93c17085b10836 0x64c31341cf89a6 0xf64319814b084a 0x82c107816b0776) (w 0x106c365847b0836 0x104c16983d5039e 0x6cc0584193888a 0x106c1e3831e839f))) (q (q (w 0xb4c03f8445083a 0x64c055852505c2 0x8de1ff82748327 0x64e0c983a90c55) (w 0xa02089c15d0225 0x43413f42758522 0x150418fc1910d3a 0x64e0c9840b0826)) (q (w 0x120c0df8603087d 0xe341a68390872f 0xf560da80b0869b 0x145a1ecc3f90275) (w 0x9d21dbc53f076e 0xf62212c3810a0a 0x1e4148447b8046 0x45c1ec40798406)))))) (q (q (q (q (q (w 0x15242c242038782 0x5b60b6871c892b 0x6a21d1c3a30749 0x47408085778522) (w 0x2c23541018322 0xf7a235c00d000e 0x7ec14042238446 0xf6e1ed83f487bf)) (q (w 0x151a1fac1fb0989 0xd6422d44c58322 0x8ce155823288b7 0x27c0d2834b05a1) (w 0x110c32341a583d6 0x60e052818283d7 0x2f2155c3610a5d 0xfec318839304ba))) (q (q (w 0xa440b783e10866 0x5be107820b03e6 0x85212ec4030355 0xeac29c42d18486) (w 0x7c36643618a7e 0x8942f5830b069a 0xdea1fdc381077a 0xfdc1bb42b98572)) (q (w 0x10ce1dd862a87ef 0xb7a21cc34b0871 0x110e116863d003e 0x141c23b82ab06f9) (w 0x131a1bec585088e 0xdf41bf80f3057e 0x161422383410616 0xafe219868681e7)))) (q (q (q (w 0x3821bec355046d 0x17aa23bc05d013a 0xb62297c381077a 0xb2430a80210146) (w 0x157c10744238846 0x105434345478416 0xcec1a384ee8abf 0x16260b5814a8b03)) (q (w 0x163e1c0810b0c79 0x164e10c82150b79 0xafe15f83bf0849 0xff416584350145) (w 0xc2c1a0829705be 0x13521fec225088e 0x2340eb4425811a 0x2c006821283af))) (q (q (w 0x1382115c22d0456 0xd1c21e44358906 0x88e200822289c3 0xb92270c33b09c1) (w 0x19ca226c44d0152 0x143403f459586a2 0x167420685848b3b 0x169c2ce85368b4f)) (q (w 0x169e03480728b3b 0x16722dbc4470a8d 0xb5a2cec2bf0a4e 0x1a1a2dcc33b0592) (w 0x1c0426e45bb8336 0x170e0dc84dc8b7b 0x1302110c3130441 0xffc0cf44c1861e))))) (q (q (q (q (w 0x67e0ef85cd0212 0x12de26580fd096d 0x1282108c21105c5 0x61410642e383be) (w 0x151409181ae8943 0x12fc159817f07ee 0xedc14883c10942 0x2c41aa83d50a7e)) (q (w 0x12fa1dbc1df03c6 0xa4407e83c10942 0x77c1db83d505c6 0x26421843b783c6) (w 0x14fc38084e28943 0xdf433382808b8b 0x120c0df843f03de 0xab405683770a72))) (q (q (w 0x16bc0b745c986aa 0x17140c985c90a62 0x6a20b7c7010372 0xc7c34341a9824a) (w 0x10541ea80b102de 0xd2c0d1416f876e 0x5bc2a383d30daa 0x16f429b416f876e)) (q (w 0x5bc29083d50372 0xb94053844c82df 0x19d40b2834c8347 0x12441404165844a) (w 0x10041c9431f83f2 0x11363808538876f 0x1354116810f0725 0x6bc30a83e1024a)))) (q (q (q (w 0x10fc0f7837d0502 0xd541bb8483037e 0xe041ea853f055a 0xf7c0f1831e821f) (w 0x3f407884bf09fa 0x16c1ff8318863f 0x9d41f0805f09d6 0xd2c07080b70026)) (q (w 0xc7c17184ed0b82 0x93c0a4844d021e 0x64c1ea853f06aa 0x135402780be8027) (w 0x14c42d785bf0df2 0x1c041ea81930026 0x152c21a82688027 0xe240d7802f004e))) (q (q (w 0x2fe2a5848280b7 0x16c21b832b0d81 0x9c415b81a080b7 0x3ac0e2832906d6) (w 0xfc26683d700d2 0x16c25b80f1040e 0x52426b8225040a 0x43414881a909be)) (q (w 0x64434e84cb0956 0x6940ef80a1011e 0x4c343831509c6 0xd5420a82e1084e) (w 0xdbc1ea80b10372 0x16e18987088027 0x108409d81190781 0x15c1e5826c821f))))))) (q (q (q (q (q (q (w 0xa4208cc2250626 0x4d62338135020a 0x14fa0d0c1070a7d 0x1c42fe41c5881a) (w 0xab420683770906 0x4c1b78107038a 0x179c25f4071849e 0x3dc2e082e309a2)) (q (w 0x63408741c581e2 0x13b2087c3bf00a6 0x3f42e082e301ba 0x163c282810f097e) (w 0x52429c8381077e 0x64c0e281a109fa 0x4c20686ff06de 0x41c298407180e2))) (q (q (w 0xdbc038805b081a 0x134a02dc3550026 0x103402d80130c76 0xf2c112826880e3) (w 0x6dc03840dd8462 0x15406e8034820f 0xddc30b82a9097e 0x2b4298854b0906)) (q (w 0xd600981070a7e 0xd4056c1b70a71 0xd5402d82bf00e2 0xd431d8012806b) (w 0x16e1e585ea806b 0xb8a06ec1fb08cd 0x153425f4107836e 0x4c08381b709fa)))) (q (q (q (w 0xd407f80f501f6 0x173c007410780e2 0x77c0d285d309d2 0xd407d80f5020e) (w 0x9aa007c01300e2 0x15c2df822505a2 0x882009c58f0626 0xa64126800b0446)) (q (w 0x15c08c85b904d6 0x85a01ac2250626 0x42415f4071800e 0x1482009c52f0026) (w 0x170a083c00f05d2 0x148408381df0dca 0xf441614107801e 0x1304187837f0506))) (q (q (w 0x1fc083410f8682 0x9b401482648233 0xd61e580348343 0x137429b80990971) (w 0x6960078119081a 0x14c20e2c1d10a7d 0x16540a441d183a2 0xd0420681c503a2)) (q (w 0x46401a81a5061e 0x111c0cf41c585c2 0xa5c200805a833f 0xd7406e84cc83a3) (w 0x23c0f484ab0292 0x135c2f184c5095a 0x138c269810903a2 0x10340d28341038a))))) (q (q (q (q (w 0x42418e40dd8232 0x3c21381b70a6e 0xff408581d08213 0x52412485a0834b) (w 0x4241a0819f0a7e 0x69429841c5836e 0x2ac0db81c5033e 0x46406e81090682)) (q (w 0x111c01a810e81bb 0x3c2bf811905c2 0x2b201ac0dd09be 0x15fc01a8341033e) (w 0xd608c800f01ba 0x1672056c18d040d 0x41c00780350202 0x754029847a801f))) (q (q (w 0xdfc2db82830586 0xc3c1a084470982 0xefc282800f057e 0x14e08c80350702) (w 0x4640298341033d 0x10b40b74053801e 0xe3415f83fb02ca 0xef40098381044a)) (q (w 0x992009c053006a 0x23c10b84190486 0xc2c1f582970b72 0x4c088800f0682) (w 0x14c2978225077a 0xa84075400f806a 0xd618485b08027 0x1c82029c22b05ad)))) (q (q (q (w 0xae206ec07f0892 0xee4376410186ca 0x14cc0c98534820f 0x3c0c984728213) (w 0x111c24b807e821f 0x5961f081668233 0x5be35381930e19 0x67e205840d0a65)) (q (w 0xfe20d2c3cb00fd 0xd3a0dbc1ad032e 0x71616f82db064a 0x5160a18145031d) (w 0x63e115833f05ad 0x746229849b07b9 0x8ec06d83c90a39 0x6b4329851283d3))) (q (q (w 0x171c102c4310322 0x15242b642218156 0x2ac20a85ad0ad2 0x81411081e90ace) (w 0x10c418c851283d3 0xb9a0f4c19103d2 0x504091828102ee 0x7a420885328283)) (q (w 0x7a6315857082ef 0x15c2102c3bb02ee 0x159a0bbc1770b62 0xc6c2d685c70a92) (w 0x15a4055841502ee 0x82a0bbc56d040a 0x642ff42058706 0x8860a0845e8033)))))) (q (q (q (q (q (w 0x88e0c9800f0acd 0x3e29a800f0211 0xb1c37886d305e1 0x6e4255423b85fa) (w 0x9a625684628493 0xfba140c3c30b25 0x5ce1d283a102e6 0x1352141c2fb05b5)) (q (w 0xdb423986370826 0xdbc17882f505f6 0x9f413b8217042a 0xae432784ae8573) (w 0xae6139827d04ee 0x15520b9c3bb02e5 0x77c23a82b90812 0x12ac0dc82688587))) (q (q (w 0xb0c20584730c96 0x9a610982b90aaa 0x1554134840d09a9 0xf1c1ad42698572) (w 0xae2161c4ef0573 0xae2168c31102de 0x84c1398219084e 0x11d41e3834c85c7)) (q (w 0x66c109821905c6 0x6d42aa42e38252 0x9dc13e846b05c6 0x43c2aa41b584e6) (w 0xf2c16b835b0622 0x1a9c10b82130432 0x9dc13e846b04d2 0xb8e0da846304e6)))) (q (q (q (w 0x99413580550589 0x85410983cb05cf 0x9cc13b827d08d6 0x11a2174c1b508c6) (w 0xba41a180a300ae 0x85c10a821305b6 0x6d4231819b08d6 0x9f4139827705c6)) (q (w 0x43c1e5835a85c7 0x86417183110aaa 0x11ac13486a70426 0x118c139827704fa) (w 0xeac1e242e3836a 0x86415c85550a4a 0x118c23582150426 0x5bc3538473036a))) (q (q (w 0x9cc13e826905c6 0xc5c17341b584ee 0x11ac1e682150426 0xb44139827704fa) (w 0x11ac13482130432 0xae6139827704fa 0x43c10c821306b5 0xae42aa82690d4e)) (q (w 0xf2c139827704fa 0x9f4139827708d6 0x84c22e82488573 0x102c2398463042e) (w 0x11ac189824885a3 0x118c139827704fa 0x6d426a82d10572 0xb0c20584730572))))) (q (q (q (q (w 0x9f423582130432 0x926213827304ee 0x107215cc31105ad 0xc4415c81910856) (w 0x11d4087816f09de 0x85c10982190492 0x9f423582690d4e 0x6d426a827304ee)) (q (w 0x8641e4835a82df 0xa042a4849c836b 0x9dc13486a702de 0x1a9a124c27d04e6) (w 0x9cc13b82690a4a 0xa060b783ad04fa 0x58c1c9815d08f9 0x12bc140807e82bb))) (q (q (w 0x58e13e827304ee 0x9a4353854902dd 0x58c13e827304ee 0x12741dd835a82c7) (w 0x64c109821902c6 0x9cc13b82690d4e 0xc3437d416384fa 0x84c0da4281895e)) (q (w 0x92414041b584e6 0x9dc109827d036a 0x58c239821704e6 0x5cc24e416380fe) (w 0x1a9c10a82190a92 0x9dc0b184af04d2 0x58e0b7827d04e6 0x1554087840908e9)))) (q (q (q (w 0x9dc13486a702c6 0xb6a087c27d04e6 0xec240416f812e 0x134240403b808e) (w 0xfc2d3404d8082 0xf601e811e82e7 0xa1a08fc1850705 0xb1c14141b586ce)) (q (w 0x9fc0cb814a8433 0x9a637782f28493 0xbc4191829d0455 0x1aea139c2c70d7e) (w 0xc2c1bd427d8596 0x5be113816e8503 0x1352113c3430501 0x5434380890086))) (q (q (w 0x9c413c834e8087 0x90411c80068503 0xa6c142843c8483 0xeec12942838646) (w 0xb4c12b81088537 0xe7215cc5430a62 0xae429884150b56 0x14e414d82be8573)) (q (w 0x42415c853f0a92 0xc82161c54305c2 0x5ec0e88353018a 0x41c1f8815102fa) (w 0x123429c8545046a 0x122410e81e7088a 0x184430585f9090a 0xcc429f83b9055a)))))))) (q (q (q (q (q (q (q (w 0xe42a1853b0a5a 0x3ec27a85170572 0x1b8429a403989da 0x28a062c5430586) (w 0x31429941518006 0xd426940398072 0xb0c29a85430072 0x31621985428073)) (q (w 0xab413d86d509f9 0x79406285390a7e 0x111436184d30072 0xae416185350a86) (w 0x184c1c384388073 0x150c0f58108818b 0x150c36480390a6e 0x19ea01cc0390a6e))) (q (q (w 0x4262a082e1001e 0x1220bec1b909a5 0xa3400c4049831a 0x66085838f0722) (w 0x1c942a082eb0071 0x37429b83550a6a 0xc2426941d18a82 0x1524137853501fe)) (q (w 0xe0425f841f0a72 0xf2408580190092 0x14fc1568039084e 0x14ca00cc0dd0a6e) (w 0x18fc024c371065e 0x152425a85350916 0x7ae15680390c72 0x87624181bf02a9)))) (q (q (q (w 0xab401c832f06e2 0xa3610e8730846b 0x8c09b8385053d 0xb740f081d30706) (w 0x58c165808d03ae 0x12fc27e818d007a 0x8741bb86c701ea 0xa34195833509da)) (q (w 0x18fc129853509a6 0x7ac29c82350a66 0xf241568039049e 0x14dc29f81d10032) (w 0xe6a00cc54101ba 0x8e1d9861f048a 0xddc05786d902a9 0x14fc15684d3043a))) (q (q (w 0x14cc14d80dd0a6e 0x15241468539065e 0x14fc06e85370072 0x12418486aa807b) (w 0x124c245839b0462 0x190425884b50256 0x1c9c29c85450c72 0x14fc15683b90072)) (q (w 0x4ac34580228093 0xee429c85450c82 0x1aaa057c53f055a 0x198c057412b848e) (w 0x8d429982fb058e 0xf429a804909a6 0x37429b853f0a2e 0x14e42a28022807b))))) (q (q (q (q (w 0x45417a8231018e 0x7e40d581af080a 0xd4429f851709a6 0xd5429a835909fa) (w 0x8e06e8537007a 0x1b4433084c3042d 0xc2405e82ef0cc6 0xd441aa85350046)) (q (w 0x37429b8019007a 0x14ca00cc541049e 0x14c401c840f0dce 0xf4a00cc5410032) (w 0x10f2011c38b023e 0xc9c203403d831e 0xb6a024c07d05de 0xb1c02482d904e6))) (q (q (w 0xed429f40498702 0xa0c132407d8a62 0x14541b082ed047e 0x2be1d4807d044a) (w 0x1f605782f900f9 0x12201ec35f0079 0x6e428b4049800a 0x25c00f84d3094e)) (q (w 0x4ac26a822d05b6 0x1352057c2c70092 0x2240be40c78d72 0xefc00f8517018e) (w 0xb5c147838d0726 0x2bc21e822b0516 0xb1c28d8381058e 0x7c17e855e803f)))) (q (q (q (w 0x10ec2a2801f8a1a 0xa64356819e815f 0xb02063c00f0506 0xa0c14382f504b2) (w 0xa1421e8325001e 0x6433d80c70672 0xd9c1b4843c818f 0x4ae28a819e823f)) (q (w 0xe42a0800f018e 0x4ac00740c7884e 0x4ae21380390a82 0x1504095833b033d) (w 0x992095c4270072 0xbe430782250482 0xe42a0800f033e 0x4ae063812b084e))) (q (q (w 0x1c8c112804304cd 0x102c2a040438a66 0xf2c02184270072 0x150400782390256) (w 0x10e06384270072 0x150400784e10a29 0x10c0cf84270072 0x10e21380390a82)) (q (w 0x31e1ac80f506ed 0x3c02182f9033d 0x10e21380390a82 0x8ba095c04f0d9d) (w 0x6dc09a41378dfa 0x62020c0410236 0x9ec27e41358812 0x134c00f85390b9e)))))) (q (q (q (q (q (w 0x14c415680190082 0x14fc00c800f0086 0x106156853e801f 0x556165808d0e59) (w 0xb1c29882f90d51 0x5f604b84a882c7 0xf20c7c09704a1 0xbf416386f106c6)) (q (w 0x4ce09984d4807b 0x13840be83690986 0x19ec17e84fd058e 0x13540cc83f2836f) (w 0x58c02b804f0a1e 0x13e17e82c70a62 0x1aaa02bc2fd0265 0x17ea099c2fd0052))) (q (q (w 0xbc4177823106a2 0x11c25f82af01ee 0xb1c027813300ae 0x11e03e803105fa) (w 0xf6023803d0a6d 0xbc2023c2c705b1 0x11c04484d50052 0xb1c01e81b7031e)) (q (w 0xc8c115403d85fa 0x135404486b50432 0x5f4178851b0052 0xb1c01e85410a46) (w 0xf617e80bd05fa 0x109200cc4150031 0x7c2a04047813a 0x15142d9404f8032)))) (q (q (q (w 0xa2c08f84fd01ea 0xd4401e84d3058e 0x10f2027c04f0656 0x13c29b8363067e) (w 0x70c16382d90646 0x15041a3867a809f 0xb1c2f240578032 0x4dc0d6405780ae)) (q (w 0x10f427084230806 0x150c021851b05e2 0x15c16380d10812 0xf400c85410d0e) (w 0x4d400785428087 0x1a1c02184ed008e 0x3e00c803d009e 0x10f2021c00902a1))) (q (q (w 0x14dc306835f06c6 0x2ba007c057001e 0x1040638483037e 0x14dc1ac82f90a62) (w 0x3c17d854105ee 0x10627e803d09a6 0x173c08e80130495 0x10417a867f03f2)) (q (w 0xbe401e82c70d0e 0x10ea009c00f05f6 0x1a1427e40418a8a 0x1514156827b0732) (w 0x10425884930a7e 0xd4403e801f0a72 0x14c417b85370026 0x3c17d854105f2))))) (q (q (q (q (w 0x37a007c03d09a6 0x4e0c283d70706 0xb6200fc22d0d3d 0x55c2c4403d8b6a) (w 0x96c36b4041837a 0x5ca023c51b05e2 0x7d40a9404f857a 0x18f4109405787ae)) (q (w 0x43c23f407d8722 0x1f603e8111015f 0xf8a063c24704a9 0x39431040df821a) (w 0x167c08fc6510522 0x22c04d80ae8267 0x26e08682b08117 0x4362b781930af5))) (q (q (w 0x4d619b833f09dd 0x68a074c0c901d1 0x1c05741378422 0x13e030804e800f) (w 0x13aa030c08d0d79 0x1264284415183b2 0x15c41d6852482a7 0x16342cc830d0ac6)) (q (w 0x14ac238841f062e 0x55e29583c90afa 0x14ac0ab83010dd5 0x2940a9415781b6) (w 0x5ce1a184bc82c7 0x5f61648337052d 0x150a0c2c0ff0991 0x17a427d85710826)))) (q (q (q (w 0x63e2cc83ad0ac6 0xea40c782210b19 0x68e205859a831f 0xf542a141b782ae) (w 0x25404384748373 0x1e20e1c4bb037b 0x174c045859f007e 0x13e434c85630046)) (q (w 0xddc19882a9055a 0x169424185990a32 0x1e60db858705ca 0x132403c80f502a5) (w 0xb942d284830c92 0x68c01c819102c6 0x6dc2c3859906aa 0xdca03cc52b0366))) (q (q (w 0x126428480f1072e 0x6442d184f90662 0x161c1aa81a30072 0x1e42738413036e) (w 0x16342a485628073 0xe40c781a280f3 0x6ba01cc0390a4a 0x4cc0dc408b804e)) (q (w 0x54c0e185e282a7 0x58e18386f882a7 0x2e405e86830379 0x15f40a9859b0612) (w 0x54e25085710072 0x63e15980f706f1 0x3e29a800f033d 0x150400780190211))))))) (q (q (q (q (q (q (w 0xa84016400f8032 0x1dc14480668033 0x76c02081750aa2 0x103c0a9402d81ca) (w 0xf4c04c8565088a 0x254043803b005a 0x82a016c59f0122 0x3a01dc1df088a)) (q (w 0xfa41fb404183be 0x2461988570810f 0x4e1c1801300d5 0xf5c0c581fb01d1) (w 0x256099800e80d7 0x3962be80390ae1 0xfca074c199015d 0x2bc0cc80d7059e))) (q (q (w 0xc1c0b183cf0cc2 0x42637c80ae81af 0x4a074c0e90355 0x38a009c04b00ba) (w 0x99a02ec0e7054a 0x3a013c02f004e 0xcd4278402f8d62 0x5413b40e7865e)) (q (w 0x58e111857282a7 0x107c129830901c9 0x73c007417589ce 0x10440ba419f8266) (w 0x11141dd8133001e 0x10440074175891a 0x67c0ba41338266 0x55c2c3417588e2)))) (q (q (q (w 0x11dc0eb810e82af 0x6de0e084ce8347 0x6e625e8061021d 0x6f616382fb05ad) (w 0xaec15a841900e1 0xa1401f82c48383 0x19a0e1c26504d6 0x19e03b807302b2)) (q (w 0x1e006800b000d 0x158a005c00b00e1 0x156a038c0e5060a 0x159203bc31105f6) (w 0x1de03b8559060a 0x158a0e7c6af06e5 0x1a038c0710622 0x1a0e8c33b068e))) (q (q (w 0xd0c03041d78576 0x9b416581c080c3 0x766112817d052e 0x18e20edc1dd001d) (w 0x27400f41dd8c0e 0x6a409283a6803f 0x27c00741258486 0x26604c800e813f)) (q (w 0x3a051c19b0145 0x284007408f811e 0x6460c8800e8143 0x3a088c111001d) (w 0x174c00741a98c66 0x78622b800e83bf 0x3a0f5c659001d 0x66c15f4195832a))))) (q (q (q (q (w 0x44e0cd811283eb 0x57a108c27d001d 0x47c007415f8336 0x1f603e800e823f) (w 0x10a06fc0df001d 0xe7c00740438336 0x26e04d800e8337 0x3a109c71f001d)) (q (w 0xec007402d805a 0xee0b48204801f 0x5a619e8349000d 0x1552102c4a50af5) (w 0x75a10bc03f0882 0xb1c02941d7856a 0x10042f0421985ee 0x9b401481eb00fa))) (q (q (w 0xeda03ec21104ca 0x9416d81eb8a22 0x8442aa81110142 0x25e04b85ca804b) (w 0x99402180150429 0x7641f582cb0382 0x2860be8297044a 0xcfc19b85a90019)) (q (w 0x130c0a9400d8a2a 0xb1c11285e104ce 0x1c0eb824106c6 0x145419f833705fe) (w 0x64c01c400d801a 0x131c34786928073 0x7403241118286 0x19604c81de803b)))) (q (q (q (w 0x26405585b50171 0x194020857d0812 0x66402680b680cb 0x40c2364099835a) (w 0x13424082090176 0x46c0c38199034e 0x6ac0f786448173 0xfa404c81150172)) (q (w 0x86c38d82490d4a 0x15e41d682050ae6 0x5d42ba849f0ab6 0x66402640998af6) (w 0x1c8410080b70356 0x11ba026c0990af6 0x105c38d8249030e 0x15ec0268721016a))) (q (q (w 0x52a026c57b0dd6 0x83c0d4816b028a 0x11140078041005a 0x3e2bd804d03c2) (w 0x15f420780650ac9 0xb6208800f801e 0x171c01685b10af9 0x73a020c57b0156)) (q (w 0x140435280f107d2 0x5d42ba81ef03f2 0x15ec222847880cb 0x2d6208857c8133) (w 0x10419880650132 0x15ec1028573001e 0x7bc061400f8af2 0x82c0bc85d70d4a)))))) (q (q (q (q (w 0x7942ef85b10daa 0xfa4016857d088a 0x3c27982050ae6 0x13428f8579075e) (w 0x3e2bd81750aea 0x16fc09583130179 0x5bc2df8108805b 0x139a016c02d0626)) (q (w 0xb240054041830a 0x6940d0400b8596 0x8940b980610aaa 0x16140be81d70616) (w 0x37c0138576809b 0xb411280a30aaa 0x9e185817d03ae 0x110c37b83bd0499))) (q (q (w 0xb2c15580270006 0xdec08084050802 0xc2c11282d705be 0x16140be81d7001a) (w 0x3e426380ef0a0e 0xb4272804d09ee 0x17840af81ea801b 0x9400d8073031a)) (q (w 0x894001804b00ea 0x5f40eb830b01e6 0x1614006813500da 0x3bc28380f9098e) (w 0xb4272804d09ee 0x2bc03d86de8037 0x1b400d8067007e 0x3419f81350556)))) (q (q (q (w 0x3bc07c8507098e 0x5f40eb804d09ee 0xb427285850616 0x6e04686de801b) (w 0x1ac14e821704cd 0x9615b806d0cde 0xb5c0dc804f0015 0x89400d802502d2)) (q (w 0x141c07f84c70b2e 0x3407d84f701ea 0x38a00dc02d09ca 0x1c08880cb03f6) (w 0x131c034804f007e 0x13dc07a850701fe 0xb4272800d01f6 0x2bc00981a2800f))) (q (q (w 0xadc02b866e8027 0x165c0098069000e 0x3d428380ff098e 0x139400680fb09ee) (w 0x57c0174007805a 0x324385839301b2 0x6340fd83e503a6 0xadc337818b07ae)) (q (w 0x5a416a83490696 0x3fc2638225000e 0x3ec27b80f50a0e 0x6c01684e5001a) (w 0x141c07d84f70102 0xb4272800d01ea 0x1542dd802e800f 0xd805a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(3,1117009819066105889),(5,117112150016204),(6,9150544437792023388297),(7,117658012811350),(12,126457260597391),(14,918828893057712269),(15,990910129816969349),(16,990910679573217413),(17,17181155473),(22,14295834777),(26,139104932782233),(28,8322211925),(29,17181425821),(30,66498779337617298539855896),(32,9297843639466133823521),(33,702645114753835061),(35,8597218685024632193161),(36,8523382169133892935827),(41,8117549295912521187534),(45,1017930627264356516),(46,113812205461658),(56,1135044009858662472),(59,1121515609998917704),(60,76170813038783647179350103),(62,70125667490469417988948020),(63,1843368),(64,117108659953811),(67,279805884750272102516182614048),(69,12751806599),(71,117107988783156),(72,9298113844446847803421),(74,52),(75,990910679572750469),(77,1139534963693428788),(79,117108525670452),(80,4706076167563755991101146058129461),(86,104466222489745),(87,9798992004),(88,1376296),(90,138552827101237),(95,194071386447966),(96,2150128559605231334346751075393563),(98,77380587629352083225354397),(99,1044962122311327879),(102,119858781192347),(103,66498963570875804693971084),(105,240188175866838092727716053004),(107,14430052505),(109,1843241),(110,2040033),(114,138552828133500),(115,954848891298914397),(116,12751782020),(131,111225344864155832655675433),(134,1139547059529613432),(135,80273342496881),(137,851272699623800885),(140,2072801),(143,1564724),(144,138004548583588),(146,1071983718397624455),(153,125),(155,14648255077280829923332),(159,37480611392548597035008028),(160,15571148975),(163,111225344837124888237309997),(164,508963389050642505),(165,12483674284),(168,9335178530960543432861),(170,990909029500035219),(171,138555176222816),(174,8338919220998489481364),(177,1139533865389334624),(178,9334899274795613192332),(180,121510330744989),(182,127558852419759),(186,2040039),(187,136903425990740),(190,123709756711113),(193,436899747228540953),(199,12987016787981905420305),(200,1466420),(202,7416352307341119488052),(205,117109934825524),(207,1376281),(218,120411020517535),(219,1260139123313870600421830444561783207416397865),(221,210013029638203),(222,1121517267924459716),(223,3383679),(225,4706073691985908843719058980896903),(226,623989487615682896509439017108),(232,139103053717710),(235,123709689569481),(237,12684861492),(238,4169428084752600760400),(243,3481969),(244,1121523864792170580),(248,210013029621791),(250,139103724306485),(251,1153060607593250973),(254,14899601567),(255,4169428084751190974489),(257,9335097440326915530888),(264,972894630654926900),(265,116009483796532),(267,41210449397232109115504459930619945080),(268,8302025744948517314766),(275,8302034749398523125917),(281,4169432582853663203336),(283,25637642334),(285,8486470664937689784454),(292,1425580),(294,1035945575865442438),(299,16711868617),(302,1859774),(308,65289927291497307614773384),(311,4169428084752600662048),(314,1892524),(317,4169428084751660736537),(319,1458348),(320,1135030266232430748),(328,1564844),(330,1860048774350102601),(358,4058720597062372016160),(385,126458065182804),(418,1135034663607828676),(429,1135034664614461636),(449,12685000861),(462,16711876809),(465,1044962122310992038),(472,194070111248406),(480,16980091054),(492,1044937379474096264),(493,13577871053491706396720),(506,11678351519),(507,279807698175895012607363776544),(508,12483698857),(551,999894786331893917),(552,3547421),(554,3547417),(556,2892057),(557,1585329197751197713),(560,1783483730447679532),(562,1819512527466643500),(579,257520848090887012944982867976),(581,3514721),(586,74961665497946115315261513),(588,1458335),(593,16980582569),(645,1022438075987951764),(650,120960709206217),(653,118761685926095),(659,139104932765849),(663,127007888842916),(670,9150233644884560715857),(676,508963389251969097),(679,9150490359409638965264),(682,1116972980930379896),(683,140750106263724),(693,83569326497816),(704,9335169515514951745656),(722,3383639),(726,977347095474798616),(728,16980582616),(730,977398225181523992),(733,136350717378613),(739,1121515609998917656),(746,1044959369370869893),(749,9297843613625530097688),(752,972894631594893460),(757,1044959372659728548),(758,136904768659657),(768,436900847075967008),(772,74960817064825511073480744),(774,123709958054101),(786,16712015912),(790,1139548159443697837),(796,210014305050718),(799,136904768676053),(804,12987016787982039588881),(806,8117414164280441471121),(810,138555109081141),(816,14496768133),(831,1360031),(832,136353669906485),(836,136349642825769),(838,138548666081304),(839,1116994974048518160),(840,122060220833993),(842,1135043460573135024),(843,990910129817329812),(848,127008023158985),(853,118761685950662),(857,1134993975838253151),(858,1121517267924459668),(859,12987070831177568526368),(860,1040450275608510599),(864,4169428084752600760352),(866,12987016787982040137801),(872,1035946675981058195),(874,17181409439),(877,69521204589670402100879494),(885,16711876777),(886,111225344864159682557190192),(888,122060220833945),(890,1360019),(897,118761685459079),(908,12986944728737324982289),(909,1433769),(913,118211795820692),(918,990909030104375444),(920,12987016787981905879113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1154059819d0329 0x15ec0c780a5091e 0x2404680590e46 0x1c01684e5000a) (w 0x165c19584c70062 0x15ea002c3430b0a 0xb427287230306 0x4e1a185850656)) (q (w 0x6e04e86890c11 0x140098025813e 0x5540124005805a 0x4e016800d000a) (w 0x98c0ae801d0bd5 0x4c16f850b019e 0x34112800502aa 0x16283827904e2))) (q (q (w 0xb404f808d0035 0xacc1aa82cc8027 0x3ac2c283e703de 0x6e2cb8227054e) (w 0x762c583af010d 0x161415981f9024a 0x6c1a883650546 0x1bc11e860902fe)) (q (w 0xe2cb80090006 0x14a4297817f0039 0xacc0038051002e 0x2042aa401b8b2e) (w 0xd942c2801b8036 0x6a00ec4c706a2 0x1c8c2bd84c706aa 0xc00e82270b0a)))) (q (q (q (w 0x1400684c7000e 0xe00987230af6 0xb7c2f0834b0689 0x4c001825f04c2) (w 0x76a001c22504e2 0x155407080450226 0x17ac1c680170526 0x1cb428582630016)) (q (w 0x5a40aa822505be 0x5a40aa80250006 0x1952001c02d0006 0xf2c03e80a10682) (w 0x8940be81d700fe 0x992002c003005a 0x1a4402a824d058a 0x2600482110b76))) (q (q (w 0x242aa80290385 0x47c0454009802a 0x16ec04785550017 0xa0419180090796) (w 0x178416b8015069e 0xb411284010702 0x162004c0050006 0x5408f800d8116)) (q (w 0x16ec10881c5042e 0xd6c13083cb04b6 0xc01682250012 0x66c0064005800a) (w 0x26c0c882170522 0xf2c12d85bb0422 0x26016822504c2 0x18242aa86890015))))) (q (q (q (q (w 0x4c42ab400b805a 0xb5c2dd842f085a 0x58400582cb0422 0x242f5838d002e) (w 0x592004c02d044a 0x9fc1e0812d025e 0x154031871b035a 0x5400582110b76)) (q (w 0x2420184010bc2 0xc0168225000a 0x1c6c0828248800b 0x16ec14783cb072a) (w 0x894165821105ae 0x84c2f04009805a 0x14400b80150b76 0xb400280090016))) (q (q (w 0x4b412e805a800b 0x1922004c67f03f2 0x2941ab80b308b2 0x6cc2a780090a0e) (w 0xb427280830b76 0xc27b8031000e 0xc2c2c282f90af6 0xe04a8597000a)) (q (w 0x75c13683cb0b75 0x8942c2830b02fa 0x1604a8003005a 0xdda003c1330b35) (w 0x75410140098762 0x45c082814a8017 0x361fc83d9027a 0x2fc32480ad098d)))) (q (q (q (w 0xf2c005800d03e6 0x140fa858b0b76 0x25400180070b2e 0x141aa802d09ca) (w 0x160411c8268800b 0x142bd851505f2 0xe0038003044a 0x137c2e381490b59)) (q (w 0x103427281750b62 0xb4c08c84dd06b2 0x47c0fc84cd09c6 0x47c20984d8800b) (w 0x104408f4005800a 0xe72002c00509ce 0x24427c40078b5a 0x67c26d400b81ce))) (q (q (w 0x362518415001e 0x1bb2009c13d0161 0x2c200ac56d0606 0x198408740178dd6) (w 0xc240ba87030da2 0x103c01c800f049e 0x95c2b1401b882a 0x6c20a8039001e)) (q (w 0x105401c800f006a 0x3c01a8599081e 0x6e20a840f0072 0x18fc05e82c7008d) (w 0xc2401a801b0ae2 0xb42b1401d82ea 0x5d42c685990a92 0x105400e800f01ca)))))) (q (q (q (q (q (w 0x5da00ec52702ae 0x3a00dc01d0036 0x4cc00d400f8de2 0xd441aa800e8037) (w 0x760908436801f 0x2c2012c6b70071 0x6240584027830e 0xb60c080b08053)) (q (w 0x2c2017c18d0161 0xefc0584031879a 0xfe1e580b0806b 0x2c2022c0550161) (w 0x4740584047822e 0x13608280b08097 0x2c2027c10b0161 0x46c058405180a2))) (q (q (w 0x15e09d80b080ab 0x49a02cc1390161 0x11c1c1405b8252 0x7e40d7820700c3) (w 0x15602a81ae80c7 0x1aaa032c1410745 0x4406a40678db6 0x19e163806680d3)) (q (w 0x161a035c6250835 0x161417081630812 0xc42f6406d8036 0x17c014816680df) (w 0x1b42b94029809a 0x1b60a78146809b 0x81a014c3e10051 0x18402b4073805e)))) (q (q (q (w 0x116017804500e6 0x16a026c04d09b9 0x2ba015c02b02e2 0x13c009401f803e) (w 0x41a009c051007e 0x10da028c3ed02f6 0xc2b0405787fe 0x10c28a806680b7)) (q (w 0x5d417d86b50087 0xa60f6802880c3 0x162033c301002d 0x2bc0b6804f0baa) (w 0xd41c080c70746 0x111406240598096 0x18619581bd00c2 0x1114039c1b300d5))) (q (q (w 0x11140f281f680eb 0x1d426c83310996 0x1372030c0610656 0x18403580758366) (w 0x6cc3464061888a 0x1ee17d801700c2 0x1f62cc832f0ad9 0x13fa01dc1f90075)) (q (w 0x1fe1ac86b3065e 0x2062c6832f0ad1 0xfda041c5db09b1 0x18c0bc802f0082) (w 0xab41d6827b0a12 0x2c1f4801700e2 0xbe04181750102 0x9ec0bc806309fd))))) (q (q (q (q (w 0x1dc15683ad002a 0x79c00b817505c2 0xbc19786390966 0x1f40ba80810016) (w 0x9c22740158106 0xd4403f806303fa 0x20c0d9800b002a 0x2c20985668017)) (q (w 0x10a005c06100f6 0x5617c86970d42 0x1bd2017c00b0d11 0x18b2020c0590096) (w 0x65c023814b0782 0x7e424c81af07fe 0x162a023c32b0087 0x11c283804104f6))) (q (q (w 0xc2b08597055a 0x2c272802f0b0a 0x740f383da805f 0x8a4027848902f2) (w 0x3a4159845b0026 0x7940228055098e 0x162c1f480430a0e 0x4e01f85970082)) (q (w 0xa4416680290a79 0x7fc2b0801303de 0x162c1ac80f507d2 0xcac02180410a0e) (w 0x15bc19884f709ca 0x2c2c28597005e 0x7a009c00b0d12 0x1bd401a8381018e)))) (q (q (q (w 0xacc137858b0096 0x141c263835901ea 0x15bc195803b0046 0x165c19a84f7065e) (w 0x4c22586890b36 0x2e005858509ca 0x4e1af83630431 0x1a0200ec60d0d01)) (q (w 0x2c00e832b0026 0x2c06d800b00ce 0x22438180ae8017 0xb1c2da803d0042) (w 0x2ac19582e10ade 0x2c00d84130016 0x10c13d85068017 0x165c00a8561055a))) (q (q (w 0x161434084e50b16 0x3b2009c6550082 0xda417a80cd0032 0x9ec28381f90932) (w 0x562c58561055a 0x74400a82f90a35 0x1a042cb82c70676 0x104009858509ca)) (q (w 0xb41fa40138caa 0x1b0200ac063004e 0x3d42cb800b06b2 0x1042c580150a0e) (w 0x1a242c284e50026 0x5608c86548027 0xac0d840138026 0x6600c82f5080a))))))) (q (q (q (q (q (q (w 0x146c0da81d100a5 0x124057401d858e 0xbbc0e8836d012e 0x16d416386b90a36) (w 0x7411d82e10156 0x2ac2b785b50e06 0x3aa00ec2e10026 0x104c00e40198032)) (q (w 0x35c009401d8caa 0x1aa009c015003a 0x15c200ec013088a 0x4c17d84130822) (w 0x1400c401d803a 0x7741ac84cd06a2 0x6cc002c4df055a 0x6cc26b401982ea))) (q (q (w 0x6cc27140198032 0x7418080750032 0x4a00cc0130016 0x138a00bc019002e) (w 0x2c00b81b3000a 0x5a002c01302ea 0x1426b800b8366 0x14005856a800b)) (q (w 0x95c009801b002e 0x542c240058026 0xd402580648017 0x12542c540138702) (w 0x142bd81f50232 0xcb419981b6802b 0xc086401786aa 0x6620880050b36)))) (q (q (q (w 0x166c086801500b5 0x562088597000a 0x43400a800f0011 0xab4002857b0b36) (w 0x13da004c5970ac2 0x56c347815101fa 0x50c0f183ff040e 0x162c13a81230356)) (q (w 0x15ec0fc81af0a92 0x165c002859b021a 0x162a00ec0090ac2 0x3842a4805f04ea) (w 0x131c04981e50696 0x141c07880f709ee 0x542b08009003a 0x142cd810d0af6))) (q (q (w 0x166c08680030b2e 0x15ea004c411000a 0xf0200ec00506aa 0x7e105820d005a) (w 0x8600285490af5 0x165c01080130b15 0x8600c80138ac2 0x3c427b80930c99)) (q (w 0x141c38c8377098e 0x6ac25a81f90916 0xf843168057046e 0x43415681e3001e) (w 0x15242c58275002a 0x15842cb80050af6 0x6ac066805c804f 0x1a4243402983f2))))) (q (q (q (q (w 0x11940008033010a 0x29c05480f103e2 0x79c02880290a0e 0x120c2448451037e) (w 0xd2c36284f7091e 0x9c19585810676 0x15242c58275029a 0xab42bd85910aa6)) (q (w 0x3c2b085970772 0x166c00a8005021a 0x6420880210012 0x2621480168003) (w 0x3e2cd832b004d 0x87c00880c101a5 0x4dc0198085090e 0xcec014850701e2))) (q (q (w 0x4fc06880270b02 0x6ec028806d08c2 0x16940df829503ce 0x3c39884830912) (w 0x16442a9859b021a 0xee415683550002 0x142bd85970026 0x24300400f8ac2)) (q (w 0xdc07b81ef0466 0x1b5426385070416 0x72c22584f70046 0x3c21381cd0392) (w 0x16442a985970772 0xdbc2b08001038e 0x4c002857b06aa 0x142cd810d0006)))) (q (q (q (w 0xdbc225803a8007 0xc0e684f7084e 0x24c07040098002 0x941ba856f0656) (w 0x10fc0ac84b50916 0x7bc14882b301ee 0x1a54011820b098e 0x165c0e3836f0896)) (q (w 0x141c00e80050af6 0x73427b84270012 0x2c00a80010006 0x138c2a484d68003) (w 0xe0ba807309be 0x5d420880790b31 0x2600280b50002 0x2e0fc81b3003d))) (q (q (w 0x1400684450005 0x111400540038002 0x5241ae85030002 0x15fc2ae804d0b06) (w 0x4002800d02ea 0x2600480038006 0xc004841102ad 0xe000801b0002)) (q (w 0x4002800d0169 0xc403781e8800b 0x2600080390366 0xe4004824f000d) (w 0x104400280030002 0xc06e80008007 0x95081a 0x0)))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h75 h80 h81 h91 h96 h114 h120 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1636 96),(R u121 Z2942 121),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z455 u75 75),(R u101 (R Z1904 u69 69) 101),Z3756,(R Z455 u75 75)⟩,⟨Z920,Z2255,Z3971,Z920⟩,⟨(R u96 Z1213 96),(R u121 (R u114 Z2516 114) 121),Z4136,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z70 65),Z1749,(R (R Z3103 u92 92) u123 123),(R u65 Z70 65)⟩,⟨Z505,(R u101 Z1997 101),Z3828,Z505⟩,⟨(R u91 Z979 91),(R (R Z2299 u41 41) u61 61),Z4025,(R u91 Z979 91)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2641 u123 123),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z175,Z1800,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z175⟩,⟨Z621,(R Z2058 u120 120),Z3905,Z621⟩,⟨(R u85 Z1060 85),Z2367,Z4047,(R u85 Z1060 85)⟩,⟨(R u85 Z1482 85),Z2681,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z288,Z1863,Z3521,Z288⟩,⟨(R Z723 u80 80),Z2170,Z3935,(R Z723 u80 80)⟩,⟨(R u85 Z1109 85),Z2412,Z4111,(R u85 Z1109 85)⟩,⟨(R u96 Z1540 96),(R u114 Z2797 114),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R Z1654 u92 92) 96),(R u58 (R u57 Z2947 57) 58),(R u65 Z25 65)⟩,⟨Z489,(R u101 Z1935 101),Z3761,Z489⟩,⟨(R u114 Z924 114),Z2259,Z3979,(R u114 Z924 114)⟩,⟨Z1220,(R u114 Z2580 114),Z4149,Z1220⟩⟩,⟨⟨(R u65 Z118 65),(R u114 Z1754 114),Z3178,(R u65 Z118 65)⟩,⟨Z530,Z2011,Z3861,Z530⟩,⟨Z989,(R u101 Z2317 101),Z4031,Z989⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2647,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z179,Z1813,(R u96 Z3309 96),Z179⟩,⟨Z647,(R u121 Z2096 121),Z3916,Z647⟩,⟨(R u85 Z1073 85),Z2373,Z4084,(R u85 Z1073 85)⟩,⟨Z1507,(R u114 Z2688 114),Z1507,Z1507⟩⟩,⟨⟨Z331,Z1867,Z3602,Z331⟩,⟨(R Z774 u80 80),(R (R Z2195 u44 44) u59 59),Z3940,(R Z774 u80 80)⟩,⟨(R u85 Z1156 85),Z2426,Z4117,(R u85 Z1156 85)⟩,⟨Z1544,(R u63 Z2811 63),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2953 57) 58),(R u1 Z42 1)⟩,⟨Z497,(R u101 Z1940 101),Z3784,Z497⟩,⟨(R u114 Z929 114),Z2263,Z4006,(R u114 Z929 114)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R u114 Z2591 114) u122 122),Z4156,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z141,Z1765,(R Z3205 u122 122),Z141⟩,⟨(R u28 Z582 28),Z2030,Z3883,(R u28 Z582 28)⟩,⟨Z1027,Z2342,Z4038,Z1027⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2655,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨Z183,(R Z1839 u44 44),Z3325,Z183⟩,⟨Z671,Z2112,Z3922,Z671⟩,⟨(R u21 Z1080 21),Z2382,(R Z4096 u120 120),(R u21 Z1080 21)⟩,⟨(R u96 Z1527 96),(R u37 (R u21 Z2710 21) 37),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1889 101),Z3658,(R Z400 u80 80)⟩,⟨Z781,(R (R Z2220 u75 75) u123 123),Z3950,Z781⟩,⟨(R u85 Z1167 85),(R (R Z2456 u44 44) u64 64),Z4122,(R u85 Z1167 85)⟩,⟨(R u63 Z1569 63),(R Z2880 u64 64),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1704 65) 101),(R (R Z3099 u122 122) u123 123),(R u65 Z65 65)⟩,⟨Z501,(R u101 Z1985 101),Z3816,Z501⟩,⟨Z969,Z2267,Z4021,Z969⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2616 u49 49) u59 59),(R Z4163 u120 120),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z161,Z1796,(R Z3210 u122 122),Z161⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z2046,Z3896,(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨Z1038,Z2358,Z4043,Z1038⟩,⟨(R u28 Z1414 28),Z2666,(R u28 Z1414 28),(R u28 Z1414 28)⟩⟩,⟨⟨Z188,Z1849,Z3434,Z188⟩,⟨(R Z718 u80 80),(R Z2166 u122 122),Z3929,(R Z718 u80 80)⟩,⟨(R u85 Z1105 85),(R u63 Z2392 63),Z4103,(R u85 Z1105 85)⟩,⟨Z1536,(R u101 (R u85 Z2746 85) 101),Z1536,Z1536⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1895 101),Z3719,(R Z405 u80 80)⟩,⟨Z788,Z2251,Z3959,Z788⟩,⟨Z1182,(R (R Z2461 u44 44) u64 64),(R Z4129 u120 120),Z1182⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z2885 u64 64),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1641 96),(R u121 Z2943 121),(R u65 Z19 65)⟩,⟨Z471,(R u101 Z1932 101),Z3758,Z471⟩,⟨Z921,Z2256,Z3972,Z921⟩,⟨Z1214,(R u114 Z2571 114),(R Z4137 u120 120),Z1214⟩⟩,⟨⟨(R u65 Z71 65),(R u114 Z1750 114),(R u121 Z3137 121),(R u65 Z71 65)⟩,⟨Z506,(R u101 Z1998 101),Z3829,Z506⟩,⟨(R u91 Z980 91),(R u101 Z2304 101),Z4027,(R u91 Z980 91)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2642 u123 123),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z176,Z1801,Z3302,Z176⟩,⟨Z622,(R Z2060 u120 120),Z3906,Z622⟩,⟨(R u85 Z1062 85),Z2368,Z4048,(R u85 Z1062 85)⟩,⟨(R u85 Z1488 85),Z2682,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R Z295 u69 69),Z1864,Z3522,(R Z295 u69 69)⟩,⟨(R (R Z771 u75 75) u80 80),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3936 u120 120),(R (R Z771 u75 75) u80 80)⟩,⟨(R u85 Z1111 85),Z2413,Z4112,(R u85 Z1111 85)⟩,⟨(R u96 Z1541 96),(R u114 Z2798 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u58 (R u57 Z2949 57) 58),(R u65 Z27 65)⟩,⟨Z491,(R u101 Z1936 101),Z3762,Z491⟩,⟨(R u114 Z925 114),Z2260,Z3981,(R u114 Z925 114)⟩,⟨(R u96 Z1222 96),(R u114 Z2586 114),Z4151,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u114 Z1755 114),Z3187,(R u65 Z126 65)⟩,⟨Z565,Z2017,Z3875,Z565⟩,⟨(R u28 Z994 28),Z2329,Z4032,(R u28 Z994 28)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2652,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z180,Z1814,(R (R Z3311 u120 120) u127 127),Z180⟩,⟨Z648,(R u121 Z2100 121),Z3918,Z648⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2374,Z4086,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1518,(R u114 Z2689 114),Z1518,Z1518⟩⟩,⟨⟨Z334,Z1868,Z3620,Z334⟩,⟨(R (R Z775 u75 75) u80 80),Z2198,Z3943,(R (R Z775 u75 75) u80 80)⟩,⟨(R u85 Z1157 85),(R Z2429 u127 127),Z4119,(R u85 Z1157 85)⟩,⟨Z1545,(R u63 Z2814 63),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2956 57) 58),(R u65 Z62 65)⟩,⟨Z498,(R u101 Z1941 101),Z3787,Z498⟩,⟨(R Z930 u81 81),Z2264,Z4011,(R Z930 u81 81)⟩,⟨(R u121 Z1268 121),(R (R u114 Z2592 114) u122 122),Z4157,(R u121 Z1268 121)⟩⟩,⟨⟨Z157,Z1770,(R Z3206 u122 122),Z157⟩,⟨(R Z587 u44 44),Z2031,Z3884,(R Z587 u44 44)⟩,⟨Z1034,Z2343,Z4039,Z1034⟩,⟨(R u28 Z1408 28),Z2657,(R u28 Z1408 28),(R u28 Z1408 28)⟩⟩,⟨⟨Z184,(R Z1840 u44 44),Z3328,Z184⟩,⟨Z693,Z2117,Z3923,Z693⟩,⟨(R u21 Z1085 21),(R u63 Z2385 63),Z4097,(R u21 Z1085 21)⟩,⟨(R u96 Z1529 96),(R u101 (R u85 Z2736 85) 101),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1890 101),Z3668,(R Z401 u80 80)⟩,⟨Z782,(R (R Z2221 u75 75) u123 123),Z3951,Z782⟩,⟨(R u85 Z1168 85),(R (R Z2458 u44 44) u64 64),Z4124,(R u85 Z1168 85)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z2881 u64 64),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1712,(R (R (R Z3100 u92 92) u122 122) u123 123),(R u65 Z66 65)⟩,⟨Z502,(R u101 Z1986 101),Z3817,Z502⟩,⟨(R u91 Z970 91),Z2268,Z4022,(R u91 Z970 91)⟩,⟨Z1288,(R Z2619 u59 59),Z4165,Z1288⟩⟩,⟨⟨Z172,Z1797,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z172⟩,⟨(R (R Z615 u75 75) u92 92),Z2048,Z3897,(R (R Z615 u75 75) u92 92)⟩,⟨(R Z1040 u92 92),Z2361,Z4044,(R Z1040 u92 92)⟩,⟨(R u21 Z1449 21),(R u114 Z2675 114),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z190,Z1854,Z3439,Z190⟩,⟨(R Z719 u80 80),(R Z2167 u122 122),Z3930,(R Z719 u80 80)⟩,⟨(R u85 Z1106 85),(R u63 Z2399 63),Z4104,(R u85 Z1106 85)⟩,⟨(R u96 Z1537 96),Z2753,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1896 101),Z3721,(R u65 Z437 65)⟩,⟨Z790,Z2252,Z3963,Z790⟩,⟨Z1189,(R Z2483 u80 80),Z4130,Z1189⟩,⟨(R u96 Z1587 96),(R u121 Z2939 121),(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1647 96),(R u121 Z2944 121),(R u65 Z21 65)⟩,⟨Z476,(R u101 Z1933 101),Z3759,Z476⟩,⟨(R u114 Z922 114),Z2257,Z3976,(R u114 Z922 114)⟩,⟨(R u96 Z1216 96),(R u114 Z2577 114),Z4138,(R u96 Z1216 96)⟩⟩,⟨⟨Z87,(R u114 Z1752 114),(R u121 Z3138 121),Z87⟩,⟨Z519,(R u101 Z1999 101),Z3830,Z519⟩,⟨(R u91 Z982 91),(R u101 Z2307 101),Z4029,(R u91 Z982 91)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2644 u123 123),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z177,Z1808,(R u96 Z3303 96),Z177⟩,⟨Z628,(R Z2061 u120 120),Z3913,Z628⟩,⟨(R u85 Z1066 85),Z2369,Z4080,(R u85 Z1066 85)⟩,⟨Z1496,Z2683,Z1496,Z1496⟩⟩,⟨⟨(R Z296 u69 69),Z1865,Z3524,(R Z296 u69 69)⟩,⟨(R (R Z772 u75 75) u80 80),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3937,(R (R Z772 u75 75) u80 80)⟩,⟨(R u85 Z1112 85),Z2417,Z4114,(R u85 Z1112 85)⟩,⟨(R u96 Z1542 96),(R Z2803 u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u58 (R u57 Z2950 57) 58),(R u65 Z32 65)⟩,⟨Z492,(R u101 Z1937 101),Z3763,Z492⟩,⟨(R u114 Z927 114),Z2261,Z3983,(R u114 Z927 114)⟩,⟨(R u96 Z1225 96),(R (R u114 Z2588 114) u122 122),Z4152,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u114 Z1758 114),Z3198,(R u65 Z127 65)⟩,⟨Z570,Z2028,Z3880,Z570⟩,⟨Z1018,Z2332,Z4036,Z1018⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2653,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z181,Z1817,Z3321,Z181⟩,⟨(R Z669 u69 69),(R u121 Z2102 121),Z3919,(R Z669 u69 69)⟩,⟨Z1076,Z2377,Z4090,Z1076⟩,⟨Z1519,Z2693,Z1519,Z1519⟩⟩,⟨⟨Z335,Z1870,Z3652,Z335⟩,⟨(R Z776 u75 75),(R Z2217 u123 123),Z3944,(R Z776 u75 75)⟩,⟨(R u85 Z1159 85),(R Z2432 u127 127),(R Z4120 u120 120),(R u85 Z1159 85)⟩,⟨Z1546,(R u63 Z2815 63),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1698 65) 101),Z3052,(R u65 Z63 65)⟩,⟨Z499,(R u37 Z1971 37),Z3789,Z499⟩,⟨Z936,Z2265,Z4013,Z936⟩,⟨(R u121 Z1271 121),(R (R u114 Z2593 114) u122 122),Z4159,(R u121 Z1271 121)⟩⟩,⟨⟨Z159,Z1771,(R Z3207 u122 122),Z159⟩,⟨Z606,Z2042,Z3885,Z606⟩,⟨(R Z1036 u92 92),Z2345,Z4040,(R Z1036 u92 92)⟩,⟨(R u28 Z1409 28),Z2664,(R u28 Z1409 28),(R u28 Z1409 28)⟩⟩,⟨⟨Z186,(R Z1843 u44 44),Z3339,Z186⟩,⟨Z697,Z2156,Z3927,Z697⟩,⟨(R u85 Z1103 85),(R u63 Z2388 63),Z4098,(R u85 Z1103 85)⟩,⟨(R u96 Z1530 96),(R u101 (R u85 Z2742 85) 101),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1892 101),Z3680,(R Z403 u80 80)⟩,⟨Z784,(R (R Z2222 u75 75) u123 123),Z3956,Z784⟩,⟨(R u85 Z1169 85),(R Z2459 u64 64),Z4126,(R u85 Z1169 85)⟩,⟨(R u96 Z1582 96),(R Z2883 u64 64),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1723,(R (R (R Z3101 u92 92) u122 122) u123 123),(R u65 Z67 65)⟩,⟨Z503,(R u101 Z1995 101),Z3823,Z503⟩,⟨(R u91 Z971 91),Z2269,Z4023,(R u91 Z971 91)⟩,⟨(R u58 (R u28 Z1304 28) 58),Z2630,(R u58 (R u28 Z1304 28) 58),(R u58 (R u28 Z1304 28) 58)⟩⟩,⟨⟨Z173,Z1798,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z173⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z2050,Z3900,(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R Z1041 u92 92),Z2362,Z4045,(R Z1041 u92 92)⟩,⟨(R u85 Z1475 85),(R u114 Z2676 114),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z284,Z1860,Z3452,Z284⟩,⟨(R Z720 u80 80),(R Z2168 u122 122),Z3931,(R Z720 u80 80)⟩,⟨(R u85 Z1107 85),(R u63 Z2401 63),Z4105,(R u85 Z1107 85)⟩,⟨(R u96 Z1538 96),(R Z2778 u50 50),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1898 101),Z3722,(R u65 Z440 65)⟩,⟨Z792,Z2253,Z3964,Z792⟩,⟨Z1195,(R Z2484 u80 80),Z4131,Z1195⟩,⟨(R u91 Z1596 91),(R u121 Z2940 121),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z23 65)⟩,⟨Z488,(R u101 Z1934 101),Z3760,Z488⟩,⟨Z923,Z2258,Z3978,Z923⟩,⟨(R u96 Z1219 96),(R u114 Z2579 114),Z4139,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1753,Z3158,(R u65 Z117 65)⟩,⟨Z525,Z2009,Z3831,Z525⟩,⟨(R Z985 u81 81),(R u101 Z2316 101),(R Z4030 u120 120),(R Z985 u81 81)⟩,⟨(R u91 Z1378 91),(R Z2646 u123 123),(R u91 Z1378 91),(R u91 Z1378 91)⟩⟩,⟨⟨Z178,Z1811,(R u96 Z3306 96),Z178⟩,⟨Z645,(R u121 Z2093 121),Z3915,Z645⟩,⟨(R u85 Z1068 85),Z2372,Z4082,(R u85 Z1068 85)⟩,⟨Z1500,(R u114 Z2687 114),Z1500,Z1500⟩⟩,⟨⟨(R Z298 u69 69),Z1866,Z3525,(R Z298 u69 69)⟩,⟨(R (R Z773 u75 75) u80 80),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3938,(R (R Z773 u75 75) u80 80)⟩,⟨Z1128,Z2421,Z4115,Z1128⟩,⟨Z1543,Z2806,Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u58 (R u57 Z2952 57) 58),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z495,(R u101 Z1939 101),Z3764,Z495⟩,⟨(R u114 Z928 114),Z2262,Z3995,(R u114 Z928 114)⟩,⟨(R Z1231 u120 120),(R (R u114 Z2589 114) u122 122),(R Z4155 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1760,Z3204,(R u65 Z130 65)⟩,⟨(R u28 Z571 28),Z2029,Z3881,(R u28 Z571 28)⟩,⟨Z1021,Z2341,Z4037,Z1021⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2654,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z182,Z1818,Z3322,Z182⟩,⟨(R Z670 u69 69),(R u121 Z2106 121),Z3920,(R Z670 u69 69)⟩,⟨(R u21 Z1078 21),Z2379,Z4094,(R u21 Z1078 21)⟩,⟨(R Z1524 u32 32),(R Z2698 u120 120),(R Z1524 u32 32),(R Z1524 u32 32)⟩⟩,⟨⟨Z344,(R u37 (R Z1888 u5 5) 37),Z3654,Z344⟩,⟨Z778,(R (R Z2219 u75 75) u123 123),Z3948,Z778⟩,⟨(R u85 Z1166 85),Z2435,Z4121,(R u85 Z1166 85)⟩,⟨Z1553,(R (R Z2856 u120 120) u127 127),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1703 65) 101),Z3095,(R u65 Z64 65)⟩,⟨Z500,Z1983,Z3791,Z500⟩,⟨(R u91 Z967 91),Z2266,Z4017,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2615 u49 49) u59 59),(R Z4162 u120 120),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z160,Z1773,(R Z3209 u122 122),Z160⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z2044,Z3895,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R Z1037 u92 92),Z2356,Z4041,(R Z1037 u92 92)⟩,⟨(R u28 Z1410 28),Z2665,(R u28 Z1410 28),(R u28 Z1410 28)⟩⟩,⟨⟨Z187,(R Z1844 u44 44),Z3341,Z187⟩,⟨Z715,(R Z2164 u122 122),Z3928,Z715⟩,⟨(R u85 Z1104 85),Z2389,Z4100,(R u85 Z1104 85)⟩,⟨Z1532,(R u101 (R u85 Z2745 85) 101),Z1532,Z1532⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1894 101),Z3716,(R Z404 u80 80)⟩,⟨Z786,Z2250,Z3958,Z786⟩,⟨(R u85 Z1170 85),(R (R Z2460 u44 44) u64 64),Z4128,(R u85 Z1170 85)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z2884 u64 64),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1725,(R (R (R Z3102 u92 92) u122 122) u123 123),(R u65 Z69 65)⟩,⟨Z504,(R u101 Z1996 101),Z3826,Z504⟩,⟨Z972,Z2271,Z4024,Z972⟩,⟨(R (R Z1336 u92 92) u122 122),Z2636,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z174,Z1799,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z174⟩,⟨(R (R Z617 u80 80) u92 92),Z2055,Z3901,(R (R Z617 u80 80) u92 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2366,(R Z4046 u120 120),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1481 85),(R u114 Z2677 114),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z287,Z1862,Z3458,Z287⟩,⟨(R Z721 u80 80),(R Z2169 u122 122),Z3933,(R Z721 u80 80)⟩,⟨(R u85 Z1108 85),Z2409,Z4109,(R u85 Z1108 85)⟩,⟨(R u96 Z1539 96),(R u114 Z2796 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1901 101),Z3735,(R u65 Z441 65)⟩,⟨Z795,Z2254,Z3970,Z795⟩,⟨Z1201,(R Z2487 u80 80),Z4134,Z1201⟩,⟨(R u96 Z1634 96),(R u121 Z2941 121),(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
