import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 11953832472922519257092) (lf 1013430876934635680)) (node (node (lf 42333143965709) (lf 92369446043676) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488437388) (lf 745551) (lf 16040960209)) (node (node (lf 5838725143) (lf 12080472116) (lf 5838725143) (lf 5838725143)) (lf 12685058213) (lf 15101206729) (lf 1949886)) (node (node (lf 52229017165847) (lf 15772418144) (lf 52229017165847) (lf 52229017165847)) (lf 106115557073053) (lf 8255152219) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 43435608825863) (lf 57731273482311)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 5167947789) (lf 2007267)) (node (node (lf 963870385950048390) (lf 109964048269376) (lf 963870385950048390) (lf 963870385950048390)) (lf 12282405033) (lf 14698569875) (lf 3416479)) (node (lf 855771900802154638) (lf 34638576148511) (lf 53332555767885) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (lf 11879653541) (lf 127008023044231) (lf 66527500755017)) (node (node (lf 82209907429036952849055752) (lf 12885426211) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702673) (lf 7449747535) (lf 2007253)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 9003002017000365523092) (lf 3473689)) (node (lf 87046201075363972919820304) (lf 12819292335) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (lf 3288703013) (lf 12101532530700077006856) (lf 16980484269)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 53331750363153) (lf 8389615709)) (node (node (lf 103914654638235) (lf 138551887888456) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 119311441764553) (lf 3326241)) (node (lf 811043) (lf 12953559217) (lf 52232909938719) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 112713432342661) (lf 1013430876934635680)) (node (node (lf 112709673787525) (lf 10469531676) (lf 112709673787525) (lf 112709673787525)) (lf 7449485359) (lf 1679555) (lf 15973843120)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 8265082710607389065360) (lf 8389402689)) (node (node (lf 52231030431767) (lf 136354877866086) (lf 52231030431767) (lf 52231030431767)) (lf 139100905971885) (lf 6107586587) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 113810124955783) (lf 13087522846) (lf 113810124955783) (lf 113810124955783)) (lf 26941189333009) (lf 14832771277) (lf 2056403)) (node (node (lf 18790662152) (lf 126456722931776) (lf 18790662152) (lf 18790662152)) (lf 16711606441) (lf 1531274456545771588) (lf 3383707)) (node (lf 2214846481) (lf 106115691405471) (lf 68725718556749) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 8486466157489704943750) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 14362001443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460909) (lf 6375989263) (lf 25233924200)) (node (node (lf 981871590655615122) (lf 1925187) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 1540282755446358086) (lf 3244315)) (node (lf 106113677910161) (lf 1581121) (lf 139103053717709) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 9664225296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020201997) (lf 114912455614601) (lf 15906480301)) (node (node (lf 99516339626117) (lf 11275165736) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 12396644407632502259728) (lf 14020088513050138345532)) (node (node (lf 121508719730843) (lf 14227955796) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810925) (lf 136903762043081) (lf 3162407)) (node (lf 10773096719422698307588) (lf 1597507) (lf 6510338141) (lf 3539277)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (lf 88859811120682653817520134) (lf 14295867589) (lf 15906660549)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1794243) (lf 15839396016)) (node (node (lf 118208171532435) (lf 117659958689846) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 5704933395) (lf 3187075)) (node (node (lf 88521357615255) (lf 16912449643) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401697964) (lf 14698569883) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929636) (lf 118211393167559) (lf 13208364209916567142438)) (node (node (lf 927837191354310790) (lf 123155906297886) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416572945) (lf 13758931085) (lf 1126034062429536434)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 16711688361) (lf 186923151433796) (lf 3244301)) (node (lf 53330676293663) (lf 12953575607) (lf 123709890978005) (lf 3326269))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (lf 876603) (lf 44535120453641) (lf 1958123)) (node (node (lf 10109185075051814371347) (lf 16643981347) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11879653521) (lf 16040714439) (lf 8389615675)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 12617996332616565440534) (lf 3391773)) (node (lf 123705863938193) (lf 35738221944865) (lf 8265136760400524181660) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 117657408552976) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 119311039013001) (lf 16040911055)) (node (node (lf 810733704834072708) (lf 105565196386356) (lf 810733704834072708) (lf 810733704834072708)) (lf 837769598330101906) (lf 123709085573265) (lf 1139548161054703804)) (node (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187741) (lf 136904298930377) (lf 3408169)) (node (lf 11342749829) (lf 811075) (lf 6510321745) (lf 3293521)))) (node (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (lf 127005875314855) (lf 7822338331541218279556) (lf 134155586797732)) (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 7315529805) (lf 811059)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (lf 12819292311) (lf 14698586323) (lf 3260675)) (node (lf 7010483411371519295630) (lf 1564735) (lf 53332555817045) (lf 3424565))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 118210990497927) (lf 130857387704486)) (node (node (lf 44531361882121) (lf 138549069316126) (lf 44531361882121) (lf 44531361882121)) (lf 106114751783081) (lf 8707854109071898083468) (lf 16712114357)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 136352328237224) (lf 9003002018649834406084) (lf 3391763)) (node (lf 53330676293661) (lf 105015911309471) (lf 121510733455517) (lf 3408193))) (node (node (node (lf 2751537159) (lf 3383707) (lf 2751537159) (lf 2751537159)) (lf 1925293) (lf 12101532530700077023300) (lf 2072813)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 1712209) (lf 2056411)) (node (node (lf 10478020867438799962124) (lf 123158724870216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 33539064504349) (lf 972895731106496662) (lf 3359007)) (node (lf 1008911880453079196) (lf 11806208975238779502624) (lf 9298167940976408625308) (lf 3539273))) (node (node (node (lf 756683911430455428) (lf 136349106503696) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 972888033719779464) (lf 16040714415)) (node (node (lf 3691175955) (lf 116560312827956) (lf 3691175955) (lf 3691175955)) (lf 169328817643570) (lf 114912724066449) (lf 2048238)) (node (node (lf 8117414157133615890572) (lf 136353804124246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 1117015867454570696) (lf 3162411)) (node (lf 12148056197) (lf 1859779) (lf 123709890961617) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (lf 30239321546759) (lf 11953868503918561476612) (lf 123709823844512)) (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 876635) (lf 16040960177)) (node (node (lf 3691175943) (lf 136351522422836) (lf 3691175943) (lf 3691175943)) (lf 12148056213) (lf 123709085524113) (lf 16779165886)) (node (node (lf 52231030448159) (lf 136354475212896) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472877) (lf 6241869851) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (lf 819750800968704134) (lf 56630687899719) (lf 57731273252903)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 7315496973) (lf 2007251)) (node (node (lf 153933775552520) (lf 116561118134336) (lf 153933775552520) (lf 153933775552520)) (lf 16711606453) (lf 8043744303020015894674) (lf 3482023)) (node (lf 855771350710796430) (lf 34638307647519) (lf 68725987057749) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3408249) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 7896134315035445444742) (lf 66527500754985)) (node (node (lf 97317584773257) (lf 1597475) (lf 97317584773257) (lf 97317584773257)) (lf 106114751766697) (lf 6375989319) (lf 2007221)) (node (node (lf 120407194820755) (lf 15435874371) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 9003002018649834291348) (lf 3490073)) (node (lf 88521357631633) (lf 12819292319) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 4899086345) (lf 98965710602256) (lf 4899086345) (lf 4899086345)) (lf 4094042157) (lf 114912455614661) (lf 15906480301)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 12396644407632502292552) (lf 8389615677)) (node (node (lf 121506840682651) (lf 117661971955796) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311917) (lf 136903762043093) (lf 3178789)) (node (lf 1351717) (lf 12953559201) (lf 52232641437727) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 14295834821) (lf 1859683)) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 1794253) (lf 130857723101360)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711974) (lf 1728595) (lf 8120967233)) (node (node (lf 52231030431759) (lf 138553901154406) (lf 52231030431759) (lf 52231030431759)) (lf 139100905971869) (lf 14832853203) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 56630687883271) (lf 13208364209916567371846)) (node (node (lf 113811198828687) (lf 109961766567966) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622097) (lf 15906513101) (lf 2056371)) (node (node (lf 153933775552520) (lf 12885778496) (lf 153933775552520) (lf 153933775552520)) (lf 12953493673) (lf 186923151433810) (lf 3178761)) (node (lf 4362346527) (lf 12953575611) (lf 51132995575837) (lf 3178813))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 1646665) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 15033172003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 14027448519) (lf 16712114393)) (node (node (lf 981886983952629915) (lf 1597547) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845889723) (lf 1540282755446358038) (lf 3277083)) (node (lf 123705863954577) (lf 35738356260897) (lf 121510330736797) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (lf 7315234829) (lf 119310502125705) (lf 1957999)) (node (node (lf 117108525670533) (lf 136350717116456) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 123709085573321) (lf 139105067049149)) (node (node (lf 103914654638229) (lf 15772319828) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810909) (lf 123709622493385) (lf 3211559)) (node (lf 10773132750418740527108) (lf 565315) (lf 53332690051105) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (lf 88859811120685952352403462) (lf 117111747289221) (lf 134156258132164)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 6107619411) (lf 3195139)) (node (node (lf 105014166282395) (lf 138555109113976) (lf 105014166282395) (lf 105014166282395)) (lf 9298023808194401697948) (lf 16846119067) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 10920940888539839889416) (lf 127007486189767) (lf 13208364209366475784230)) (node (node (lf 1187857) (lf 126454441230366) (lf 1187857) (lf 1187857)) (lf 11215908654132681343016) (lf 15906611405) (lf 16980582645)) (node (node (lf 10404369013426501156891) (lf 13422362691) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105565331554472) (lf 119311307530389) (lf 3457297)) (node (lf 2214830097) (lf 106115691307167) (lf 139103322218715) (lf 3277119))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 57729259986953) (lf 2056427)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 12953460881) (lf 13893165199) (lf 2072827)) (node (node (lf 51129505521691) (lf 16913031292) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 119311441649815) (lf 3440925)) (node (lf 123708011454621) (lf 4362575921) (lf 9298167940976811344028) (lf 3408201))) (node (node (node (lf 110510650499205) (lf 123154966773776) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 972891882211819716) (lf 16040911023)) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (lf 1482805) (lf 14027448465) (lf 1139548161054572732)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 1008925627905638600) (lf 3457321)) (node (lf 99517413499013) (lf 1614019) (lf 6510321697) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 1630279) (lf 1099008066618687652)) (node (node (lf 25840603766799) (lf 138548935098396) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 5436448781) (lf 679987)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (lf 12282290327) (lf 14295916691) (lf 3293443)) (node (lf 720663361889681550) (lf 35738356244535) (lf 68725718605909) (lf 3473717))) (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (lf 11342766245) (lf 127007083520135) (lf 127008761233574)) (node (node (lf 82208726765350394861289480) (lf 11274616867) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702697) (lf 1695823) (lf 2072821)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 136352328220840) (lf 8117540287063797563540) (lf 3490067)) (node (lf 4362346513) (lf 12819325111) (lf 139103053766813) (lf 3440961))) (node (node (node (lf 4899020807) (lf 3211649) (lf 4899020807) (lf 4899020807)) (lf 1532079) (lf 12101424440460528091144) (lf 1941709)) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 53331750412361) (lf 2056379)) (node (node (lf 10478164998020239958042) (lf 126457259802696) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 68723570860085) (lf 118761685827734) (lf 3490079)) (node (lf 303139) (lf 12953575613) (lf 53332690034775) (lf 3162443))) (node (node (node (lf 900812293645844612) (lf 138548129792016) (lf 900812293645844612) (lf 900812293645844612)) (lf 12684992653) (lf 972891882211819656) (lf 16040911055)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (lf 169328347856932) (lf 15101206733) (lf 16779165886)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 1117015867454554312) (lf 3195179)) (node (lf 810742502202318980) (lf 1613893) (lf 123709890961569) (lf 3490133))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (lf 56628540153895) (lf 117111747322053) (lf 123709823778976)) (node (node (lf 9887797121271134789636) (lf 100066027552796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719399) (lf 12175328519692063703106) (lf 16040730801)) (node (node (lf 5838659591) (lf 138550545711156) (lf 5838659591) (lf 5838659591)) (lf 103915996881045) (lf 14027399313) (lf 8389599329)) (node (node (lf 52228882915351) (lf 138553498501216) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472861) (lf 6376087635) (lf 3522863))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487942) (lf 47833655336967) (lf 61029808365607)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 100344827939109294114897932) (lf 2007219)) (node (node (lf 153933775552520) (lf 117660629778496) (lf 153933775552520) (lf 153933775552520)) (lf 12953510057) (lf 1744981) (lf 3514795)) (node (lf 1318945) (lf 11732417495893935505438) (lf 53332555767837) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 11342749833) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 6493974569610265067656) (lf 13422362659) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 7449731143) (lf 16443416757)) (node (node (lf 120409073901723) (lf 15436636262) (lf 120409073901723) (lf 120409073901723)) (lf 16845873339) (lf 1761367) (lf 3522841)) (node (lf 106113677910173) (lf 12819226783) (lf 123709890863261) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 100065222246416) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 119310502125765) (lf 16980484301)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 12396576851988690042896) (lf 8389500989)) (node (node (lf 86322065875085) (lf 123159530176596) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311901) (lf 123709622509769) (lf 3227941)) (node (lf 29140078370853) (lf 12953460897) (lf 12913153249393756454942) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 117111478853765) (lf 13060772241828601151522)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 1695939) (lf 130857723101360)) (node (node (lf 47832446984199) (lf 109963377180726) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711958) (lf 5839167571) (lf 211114286383168)) (node (node (lf 86440483642843358226989070) (lf 16643981419) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100905906333) (lf 16846135515) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (lf 57727112241161) (lf 98530627489893313900199942) (lf 13208364209916567371814)) (node (node (lf 783713206245908614) (lf 116558836432926) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416605737) (lf 14832738501) (lf 1859795)) (node (node (lf 18790744072) (lf 15772155968) (lf 18790744072) (lf 18790744072)) (lf 16711688373) (lf 186922681647172) (lf 3227913)) (node (lf 6509830175) (lf 106115691372719) (lf 68725718556701) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 385059) (lf 44535120453701) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 15435874339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 16040730831) (lf 16712106200)) (node (node (lf 981886983818403986) (lf 16643981379) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 1540278906820018198) (lf 3293467)) (node (lf 123708011454623) (lf 4362592317) (lf 139103053717661) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 119311039013061) (lf 1648378493627121710)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 14027448521) (lf 139104127525053)) (node (node (lf 103914386137229) (lf 136353669906516) (lf 103914386137229) (lf 103914386137229)) (lf 95509714830349899919622172) (lf 136904298930389) (lf 3309863)) (node (lf 11611218085) (lf 581699) (lf 6510338129) (lf 3211601)))) (node (node (node (node (lf 106662426886276) (lf 3277151) (lf 106662426886276) (lf 106662426886276)) (lf 100617059377319) (lf 13758931077) (lf 134156258132132)) (node (node (lf 774704907479523460) (lf 126454307012636) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040468655) (lf 1679437) (lf 1007667)) (node (node (lf 100615985488007) (lf 126456051843126) (lf 100615985488007) (lf 100615985488007)) (lf 12282388647) (lf 5839151123) (lf 3227907)) (node (lf 105014166282391) (lf 9298010295745849426076) (lf 1126020867820241050) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929608) (lf 113812943986823) (lf 131407143297191)) (node (node (lf 9346855575561) (lf 10604077086) (lf 9346855575561) (lf 9346855575561)) (lf 11215841098488869093392) (lf 14832738445) (lf 2040053)) (node (node (lf 10404369013426501148690) (lf 13423370312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1116998272919437480) (lf 121510599237829) (lf 3522833)) (node (lf 4362346525) (lf 12953575599) (lf 123709890977949) (lf 3326271))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 44535120437257) (lf 1941613)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 16040714383) (lf 16980599003)) (node (node (lf 51131384569883) (lf 116561655005256) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026805) (lf 118761685926086) (lf 3490077)) (node (lf 123708011454609) (lf 4362575905) (lf 9298167940976811278492) (lf 3457353))) (node (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 7969930299079227113608) (lf 1958095)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 123709085556937) (lf 1139548160517701820)) (node (node (lf 8117414157133615939724) (lf 14362173526) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 1117015867454570708) (lf 3506473)) (node (lf 12148121765) (lf 1630403) (lf 6510223393) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 47834058006599) (lf 134156257886372)) (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 6241755205) (lf 1666398938913718322)) (node (node (lf 819742003734659206) (lf 12885450816) (lf 819742003734659206) (lf 819742003734659206)) (lf 855784546461073558) (lf 14698602707) (lf 3326211)) (node (lf 855771900802187414) (lf 35738356211759) (lf 51133398294557) (lf 3506485))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 82209907429028706310520840) (lf 12080021539) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106114751783057) (lf 5436465223) (lf 16980549845)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 9003002018649834406036) (lf 3375385)) (node (lf 6509830161) (lf 12819325087) (lf 123709890928845) (lf 3506497))) (node (node (node (lf 2751537157) (lf 85771570872336) (lf 2751537157) (lf 2751537157)) (lf 128655344124076) (lf 12101532526851584983048) (lf 1941677)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 53331750412305) (lf 16846119099)) (node (node (lf 10478164998020038606860) (lf 13422649416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35738221977645) (lf 118211594469526) (lf 3522847)) (node (lf 319523) (lf 12953575585) (lf 53332690001999) (lf 3195211))) (node (node (node (lf 1155085) (lf 86871887822876) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 972891882211803272) (lf 16040911023)) (node (node (lf 2080563207) (lf 123157382692916) (lf 2080563207) (lf 2080563207)) (lf 1387141674136125476) (lf 123709085556881) (lf 2048190)) (node (node (lf 18144022454295) (lf 126458870415456) (lf 18144022454295) (lf 18144022454295)) (lf 106115557138589) (lf 1794139) (lf 3244331)) (node (lf 1368103) (lf 46734412161093) (lf 123709890896033) (lf 3539285))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 13758963909) (lf 123709555343520)) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1695949) (lf 15973843152)) (node (node (lf 5838921751) (lf 105565330604086) (lf 5838921751) (lf 5838921751)) (lf 9002857884217955877012) (lf 15101206673) (lf 8389599297)) (node (node (lf 52231030431771) (lf 15435915366) (lf 52231030431771) (lf 52231030431771)) (lf 103915996946589) (lf 6376087579) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652230) (lf 56629748359175) (lf 56631493189671)) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622121) (lf 14027432133) (lf 2056419)) (node (node (lf 18790744086) (lf 123158187999296) (lf 18790744086) (lf 18790744086)) (lf 16711688375) (lf 1531274456545771588) (lf 3547567)) (node (lf 2214846493) (lf 106115691405495) (lf 68725987057693) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 8486466154191170060422) (lf 66527500509225)) (node (node (lf 7674566190327676371080) (lf 14227767331) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 7449862223) (lf 2039929)) (node (node (lf 837756402579759250) (lf 876611) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325107) (lf 52232641372183) (lf 3195163)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 139103322218653) (lf 3342661))) (node (node (node (lf 4899282953) (lf 105562780467216) (lf 4899282953) (lf 4899282953)) (lf 4094009381) (lf 119311039013063) (lf 16980484269)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 12396644407632502292496) (lf 8389369917)) (node (node (lf 121506572230797) (lf 126458065109076) (lf 121506572230797) (lf 121506572230797)) (lf 33538661785629) (lf 136904298930391) (lf 3309861)) (node (lf 29139809902597) (lf 869299194305052832) (lf 1843297) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 13490495621) (lf 1892579)) (node (node (lf 112711552868493) (lf 116558702215196) (lf 112711552868493) (lf 112711552868493)) (lf 91277957943850287122137102) (lf 1794255) (lf 15973613744)) (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 6107603027) (lf 3162371)) (node (node (lf 86441664369572614550798358) (lf 16644923512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 14832853147) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 57727112224777) (lf 98531217785703672605851654) (lf 13208337187768711561254)) (node (node (lf 927837190414786694) (lf 117658348077086) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 15906480325) (lf 1859763)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 16711590057) (lf 1531274456545771588) (lf 3178765)) (node (lf 53328528793617) (lf 106115691372703) (lf 105181121531399715726917660) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 876591) (lf 40136939708425) (lf 1007723)) (node (node (lf 5570224147) (lf 1925155) (lf 5570224147) (lf 5570224147)) (lf 12953460905) (lf 14027448463) (lf 2056315)) (node (node (lf 981886983952621714) (lf 16644595832) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 1540282755446259734) (lf 3326235)) (node (lf 106113677893777) (lf 4362592289) (lf 139103053652125) (lf 3342663))) (node (node (node (lf 110512261111943) (lf 116557896908816) (lf 110512261111943) (lf 110512261111943)) (lf 12685025453) (lf 114912455598217) (lf 1958119)) (node (node (lf 117110136283269) (lf 100067638165556) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 15101206735) (lf 1139548161054703836)) (node (node (lf 6936696433977169445004) (lf 138552693194836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 136903762026697) (lf 3375401)) (node (lf 12148088997) (lf 680003) (lf 6510338081) (lf 3260753)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 14295801989) (lf 129757540286628)) (node (node (lf 918828891648401540) (lf 10469859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 5436448837) (lf 811091)) (node (node (lf 118208171532423) (lf 12214689846) (lf 118208171532423) (lf 118208171532423)) (lf 12819292327) (lf 14430150867) (lf 3252619)) (node (lf 105014032031895) (lf 9298023808193998979228) (lf 1810525) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331913224) (lf 127008023060679) (lf 130857387704518)) (node (node (lf 26939175837705) (lf 136350046027806) (lf 26939175837705) (lf 26939175837705)) (lf 11215908654132681342992) (lf 15906480269) (lf 16712114389)) (node (node (lf 87421711769747) (lf 14227767363) (lf 87421711769747) (lf 87421711769747)) (lf 136351657132200) (lf 121510599237781) (lf 3358995)) (node (lf 6509830173) (lf 12953575583) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 57729259970569) (lf 1639370194860736556)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 1071971074416623758) (lf 16980598971)) (node (node (lf 51131384602653) (lf 117661166649416) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311931) (lf 118761685926038) (lf 3522845)) (node (lf 864779649745649808) (lf 4362477601) (lf 9298154428528259072156) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 9664552976) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 936859236700815496) (lf 1958063)) (node (node (lf 2080563219) (lf 109963242962996) (lf 2080563219) (lf 2080563219)) (lf 1387141674136125476) (lf 14027432137) (lf 1139544861982818492)) (node (node (lf 8117414155484147122316) (lf 15772336214) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021045) (lf 1117012018962530504) (lf 3522857)) (node (lf 11611185285) (lf 1728707) (lf 12986944728738600452128) (lf 3424597)))) (node (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 56630151028807) (lf 1892455)) (node (node (lf 87420906365063) (lf 92369580261406) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 7315497029) (lf 2056437)) (node (node (lf 963857191810515078) (lf 13087801408) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953510069) (lf 14430134419) (lf 3350935)) (node (lf 855771900802187406) (lf 35738356211743) (lf 68725718605853) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 11342766217) (lf 118211393151111) (lf 1071983720075411622)) (node (node (lf 82209907429036952849072136) (lf 12214255651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953460911) (lf 6376005711) (lf 16980549813)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 4228341787) (lf 9002984002601856041108) (lf 3408153)) (node (lf 6510092321) (lf 105015642808479) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 4899020805) (lf 86871082516496) (lf 4899020805) (lf 4899020805)) (lf 1417261) (lf 12101532530700077023240) (lf 16980484301)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 53331750395977) (lf 2072701)) (node (node (lf 10478164998020239958028) (lf 136352864600136) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 35738221977629) (lf 123709622509781) (lf 3211553)) (node (lf 417827) (lf 106115691323553) (lf 53332690001951) (lf 3244363))) (node (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 647245) (lf 16040714415)) (node (node (lf 3691241495) (lf 126455917625396) (lf 3691241495) (lf 3691241495)) (lf 169328817643556) (lf 14027432081) (lf 16779165886)) (node (node (lf 34636831121435) (lf 15033262176) (lf 34636831121435) (lf 34636831121435)) (lf 139101174472885) (lf 6376104027) (lf 3260715)) (node (lf 30239724216359) (lf 46734143692805) (lf 123709823844560) (lf 3359063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15224cac4230a91 0x152a4cbc4290bba 0xed412e49998a1a 0x1ffc2a7499b8756) (w 0x4ac4cec73d0e52 0x1bd24d0c5df133f 0x153a37ac6f70d3e 0xb6417c46f78bbe)) (q (w 0x269642c87fe9347 0x1a6418749a78fa2 0x1c9441487a70c5e 0x153c40188050e46) (w 0x1c8e2118645040a 0x1cf44d4c8590f41 0x49c4d6c30d1357 0x214c42849af85b2))) (q (q (w 0x1bec14d831c90a3 0xde41c6825d0782 0x1a8430e49b18dea 0xa8405746178c2e) (w 0x26ce08381268c3b 0x1bba4dac6a90df1 0x1af436a89b78cb2 0x26ee4d2873c9373)) (q (w 0x1a6c2a549bd8a96 0x150c351853a937f 0x150e16c830c8a77 0x1b4c37749c18216) (w 0x14aa4e2c6bd1387 0x42c2a649c78a1a 0x272e218855a9393 0x2736077840d0a7d)))) (q (q (q (w 0x1a6c4e7c35f05f1 0x1bde08086f693a3 0x274e14b8317044d 0x24144e1c6b31385) (w 0x196448249d59206 0x276632c896e93af 0x276e35c86bf1325 0x261449881cd1171)) (q (w 0xea41d9825c93bb 0x23dc2b788f88753 0x15bc49143b39206 0x1d424efc92f1242) (w 0x1b4c379475190a6 0x1ffc42c87f293c3 0x278e2a485290fff 0x260c45b81cd125d))) (q (q (w 0x278e28689e293cb 0x279e3cc88450ea5 0x27124f4c8530f71 0x14042ff49eb8cb2) (w 0x27be35f89e093db 0x1ffc29649f186fe 0x1ca441d869c93e7 0x27d635986cc9077)) (q (w 0x1e624fbc6b70d99 0x145c2ab4799908a 0x27ee47d88f913f3 0x200a4fec3b70df9) (w 0x1e524ffc8291072 0x280e1858a019352 0x1fd2502c66f0df5 0x282640d8a0790a6))))) (q (q (q (q (w 0x14a628685f70a52 0xbf2505c6590c25 0x1e5a17ec15f13ce 0xbea4f4c3d913d2) (w 0x1fda506c7210f2e 0x21163a987f7908a 0x17da507c15f0a5e 0x101429c4a099412)) (q (w 0x284e36986f09423 0x1d1a50ac4390ab5 0x1e6417f4747909e 0x17da3ddc3d90f76) (w 0x14ea50bc5870b06 0x14043044a19880a 0x287616c82fa9437 0x287e35c86b31209))) (q (q (w 0x1d52510c6590de9 0x1af44b647258e4a 0x205c3f147558d66 0x288e12984850f02) (w 0x1944512c67704b9 0x1a241b98383144f 0x1ae447b4a298de2 0x10e400a4a2b92be)) (q (w 0x28be33b8688945b 0x28c635f837f0de5 0x28ce2cb83530de5 0x1e0e129871f0f05) (w 0x1562501ca031439 0x214c4214a358d46 0x145c29e4a378f2e 0x280e16c8a029473)))) (q (q (q (w 0x1bca51dc3b70341 0x14f251ec38b0d7e 0x9b412e4a3f8d7a 0x290e42987969483) (w 0x1bd24a7c94f0029 0x291e2e78a458cbe 0x1fec524c81d0f39 0x293629682fb1497)) (q (w 0x1fea1ddc3bb04b9 0x199c12e47fb903a 0x28b61fa8a2c949f 0x2092528ca071085) (w 0x170c2ff4a5390b2 0x295e34d852c94ab 0x27823c0c78104a5 0x180a52cc6bd0b7e))) (q (q (w 0x171c51e4a5b8b1e 0x26c435286ee94bb 0x148409e85949363 0x1ca4412862a94bf) (w 0x1984162869094c3 0x28ee0e68a3a94c7 0x2152454c8a90029 0x172c50c4a658f32)) (q (w 0x299e205853e9433 0x29a625384ab0c25 0x1862535c7091245 0x1b743584a6d8816) (w 0x29c634d82f894df 0x1be2539c56f0d99 0x20fc38a4a758da6 0x29e6003877d14ef)))))) (q (q (q (q (q (w 0x29ee1bb838904b9 0x12140038a770fbd 0x1fd442987d294ef 0x4ec2dd85948fa7) (w 0x29fe332861494fb 0x972540c2d90615 0x1c72541c379071a 0xba4070471d8e3e)) (q (w 0x1cbc42687da8e3f 0x9d412e4a85890a 0x2a2617586b0950f 0x1e9c545c81d1009) (w 0x1c443e18400951b 0x2a3e24287db0803 0x241a548c5a50a55 0x1ad43664a938e12))) (q (q (w 0x2a5e32d8612952b 0x124a54cc35307cd 0x1a3c34484cb0cc6 0x97411e8a9b87ea) (w 0x1b6436d82970446 0x15437c87010ca6 0xc5c3804a9d8c6a 0x1a3c1398686953f)) (q (w 0x18d454f8a9c9543 0x2a7e34f86cc953b 0x2a8e35b85630d99 0xc3a552c6db04b9) (w 0x132c3474aa7951a 0x268608089a09553 0x2aae43481c31111 0x1d123ebc81d0fad)))) (q (q (q (w 0x2ab609687458e4e 0x1a3fbc7f710a9 0x184a38ac7170e2a 0x1cfc09647178d6a) (w 0x2abe34d852a90ab 0x13643474ab185f6 0x2ad609c819c9567 0x29ba55bc0610255)) (q (w 0x20bc32b4a6f8a3a 0x2ae624287db0e22 0x1ea23bbc7270eed 0x85c12e47a98e4e) (w 0x2af609c81749577 0x94a393c7270f3d 0xbbc358479f94f2 0x1df412942ef8db6))) (q (q (w 0x29e634c830a8efb 0x4b255fc06708b9 0x1f7c2424ac1834a 0xdbe1b7825c8fbf) (w 0xdd61c3837504b9 0x2b0e36c813b0b29 0x1cfa562c6590c29 0x1ea3cbc79710a6)) (q (w 0x20e43ea4ac7804e 0xbc2564c7410fab 0x22c1404acb81ba 0x2b3e3e9852c959b) (w 0x2b46033806310c1 0x221a569c6670c29 0x1cfa56ac1bf036e 0x2b662968ad7940e))))) (q (q (q (q (w 0x1c3c0034adb825a 0xc9c49847118e22 0x1c843fa852a95bb 0x1fd64d287948e43) (w 0x1d043b9c8390ee5 0x1c200870e95bf 0x1c3e4dd854c8803 0x14340838ae19366)) (q (w 0x2a9e553854c95c7 0x49a552c6531549 0x2b9e2958ae595ae 0xbea574cad70a55) (w 0x21c2575c1db03be 0xfec2934aed80c2 0x2bc6081812a95df 0xd424d0c1ad1341))) (q (q (w 0xe7c1884af385d6 0x2bde36986fa95eb 0x244257cc3990621 0x228a57dc925064e) (w 0x1e5c17d4afd8202 0x2c0616c830e95ff 0x1862581c3fb08b5 0xf0c3814b05882e)) (q (w 0x1ca43d0830e960f 0x3223d0c0ff0e53 0x292417c4b098116 0x1d4439f4a498e86) (w 0x2b240954b0b82b6 0x2c3608088aa9593 0x1502587c2cb0191 0x105c29d4b11882e)))) (q (q (q (w 0x2c56205847c9627 0x38258bc40b0a71 0x1c0a070c0e5026e 0x21643e84b19877a) (w 0xd3c1a686b09637 0xe461a18390963b 0x2ba58fc6db1631 0xdac4434b218532)) (q (w 0x2a36546854c9647 0xdec1b743138626 0xe4c12b839686df 0xe5e50082f88727) (w 0x2b8a592c69f0df1 0x145c29f4b27836a 0x1a3c25586889653 0x2cae56f812c8957))) (q (q (w 0x18aa596c0670469 0x2cc62a68b2f8d2e 0x32a599c5ad138d 0x16b42954b358146) (w 0x2ce6307863a966f 0x15523e9c7d308c1 0x44c4a74b3b8a3a 0x2cfe1d886fc967b)) (q (w 0x2d064cc87ff0a55 0x2d0e033806110d9 0xdc61b8838104b9 0x17fa5a2cae90249) (w 0x269c22e4b478b2e 0x2d263078638934f 0x15325a5c58f0299 0x108c5a6c9c70ffe))))))) (q (q (q (q (q (q (w 0x20ac3174b4f8a1a 0xc4c4028699103a 0x1fdc37443138a9a 0x201641c88288fef) (w 0x1822414c4ef0c0d 0x180a5a8c4fb0b8a 0x292c2974b538b6a 0x2d5605182a28a5f)) (q (w 0x1a3a5abc9a51081 0x4e41a84b598a02 0x2d762af89f896b7 0x14aa5afc13902e5) (w 0x190c4ad4a5194a2 0x19643784b618c8e 0x259c286897296c7 0x29061498a4096cb))) (q (q (w 0x1a37fc6a70dfd 0x108c318471d8e3a 0x2da605181a096cf 0x1a425b5c09f0195) (w 0xf041dd4b6d8a02 0xe6433587028777 0x2dc61a286b096df 0x3323dfc7c10f7d)) (q (w 0x2a9437d4b738a0e 0x12402680c496eb 0x209458d845c96ef 0x2c6e2df853c904b) (w 0x2de632d84070c25 0x2dee1c1837304b9 0xe5612a825b0729 0x2d025bec60f0c6d)))) (q (q (q (w 0xafc5bd4b418a1a 0x1d763e0875c96ff 0x1c0437e86771549 0x2e0e1cc86fc9703) (w 0x1a543678b85861a 0x22e4085891a970f 0x2e2e353861a9713 0xef437e4b8d8dde)) (q (w 0x18725c7caa504ba 0x134590461d89aa 0x11261fa84489643 0x110a222c3f50889) (w 0xfdc291444387ea 0x10661f984188a47 0x111a4e5c5651395 0xd34565444787ea))) (q (q (w 0x195e32486569597 0x832108c1dd0421 0x774109420d83ba 0x83e0ee820e8427) (w 0x100a171c1df05c5 0xfb4216440387d6 0x10be1f6842e885b 0x1832336c64b0cd9)) (q (w 0x76c0f4460d8c9a 0x7ae0ed81ea83d3 0x29fa50ac1171429 0x1b045364a7f8d76) (w 0x2b4e35d8ad294db 0x2bd2582c6c11609 0x1aec5c64b918216 0x96612c8a9a971b))))) (q (q (q (q (w 0x1a4d8c6d31361 0x1c4c003471b8e36 0x1e38c80068e27 0x34238cc73701a1) (w 0x1cec06847378e72 0x1ce63bc825281a3 0x94a39dc77b04a5 0x1e1414742538efe)) (q (w 0x1de63c882e2851f 0x1212171c79305c5 0x1f74242477b8fb6 0x1e163f084848eff) (w 0x12123c8c7e30909 0x1f9c25244858fca 0x12963f484a48f27 0x18323edc8230c19))) (q (q (w 0x20f434e460d9042 0x1d6642c87588d3b 0x1cda38cc8590e31 0x214c34e473790a6) (w 0x1cce41c87328d3b 0x1d0a3c9c8390f25 0x20743ad4743903a 0x34640e80d08eb7)) (q (w 0x1cd23abc7c10ead 0x1f0414747358f82 0x1da64268768851f 0x1dea39cc84d0e71) (w 0x213c418477b909a 0x1c4e42787128f83 0x1dfa39dc84f0e75 0x20fc396477f909e)))) (q (q (q (w 0x1d9641f87648e5b 0x1f2a3e2c83f0f89 0x20dc3f747cb907e 0x1e41b80068fbb) (w 0x1e12129c83704a5 0x205c3a64785906e 0x1f3640b87cc8e9b 0x203a3f0c8170fe1)) (q (w 0x205c38d47e3902e 0x1e4640b87908e37 0x1d3a3dac7b70f69 0x1edc3d8474f8f6e) (w 0x1d863db87608f63 0x523c7c7b70f1d 0xfdc00a448d891a 0xfce1f9801487ef))) (q (q (w 0x523dbc8c30029 0xfa400a47e59296 0xfd61fa801487d3 0x521fcc3f90029) (w 0x124400a44898912 0x1f9e46e80148923 0x523f4c9350029 0x247c00a47ef9272)) (q (w 0x203e4a980148fe3 0x5240bc93d0029 0x251400a481d9216 0x208e4a080149043) (w 0x52418c8f50029 0x222c00a483790d6 0x4e0098492802b 0x124a006c00d0925)))))) (q (q (q (q (q (w 0x7843ed40118022 0x18360f0860c8927 0x1f6e1af83611135 0x20e616e82db0f3d) (w 0x20f617f82f903ce 0x253a41fc5011629 0x263c00680110026 0x1404207847c909b)) (q (w 0xe7c085830c909f 0x216610c863a90a7 0xe3a435c7a90619 0x1bbc34886d7058a) (w 0x222e35d86590dea 0x230e32d84fb0d0d 0x23fa46eca3705f1 0x1a2247ac8f70846))) (q (q (w 0xa7c1e3490b8cde 0x247e3698a750dfa 0x153c28a84250e29 0x17843c849358a96) (w 0x13bc2ff49398bc6 0x22ac1cf890c927b 0xb641cb89c09283 0x85c5524945873e)) (q (w 0x242c37d86390cba 0x18e24a5c60f0cde 0x254e307866f0432 0x29da4c7c5cd0de9) (w 0x14c254dc5110a1e 0x2e4e0968b1595ae 0x295c17c4b958b4a 0x1e7a52bca43140e)))) (q (q (q (w 0x1bf25cbc201040e 0xaf412e4b998da6 0x3e438a4b9b858e 0x15663548558973b) (w 0x17425cfc2e716b5 0x19ac37c4ba18966 0x1e7e16f879e9747 0x2e960ee81db0461)) (q (w 0x29f636a851d14f9 0x3e45d3c2e10619 0x2eae18f89189753 0x2eb61d883b71145) (w 0xc325d7c0f7024d 0x26a42958bb18d36 0x49c39f873d140e 0xedc5cc4bb381fe))) (q (q (w 0x2ede2588098976b 0xfa25dcc2050c5d 0x1bca5ddc0e701de 0x10c42aa44b38966) (w 0x2efe2e48a10977b 0x3400880130fe1 0x2f0e101830e9783 0x2f1604380730199)) (q (w 0xf9a5b5c06d16d5 0x3f40954bc7876e 0x40c5ce4bc980b2 0x2f2e033812a973b) (w 0x63a5e6c0ff0619 0x94c3d9475d8eba 0xf9a3d9c33d074a 0x2dac4a74bcf8732))))) (q (q (q (q (w 0x1b144e64b6b978a 0x44408b894e939b 0x2cf608d8b3c97a3 0x2f4e1f783eb0a4d) (w 0x2f1a5eac6611425 0x1ce43c34bd7838a 0x1dec3f54bd9856e 0x145c2b085568fd7)) (q (w 0x2d561df8b5497b7 0x29d25eec3c31731 0xa6c53d4bdf8cde 0x76c1194be18ca2) (w 0x7245e34be383ba 0x2f9e021862e97cb 0x226a5f4c05d0259 0x2f9a5f5c37f06fa))) (q (q (w 0x1d144254be78082 0x1b245f7c12b17db 0x2fce1e186fc97e3 0x8ca5fac66f0d1d) (w 0x19bc3804bf780ce 0x19bc21b863697f3 0x2ff61e188b897f7 0x117a5ffc5170a81)) (q (w 0x136c22f4c0180ce 0x301601a83f29807 0x1182603c0670259 0x1645784c0989c2) (w 0x33e067852a95e3 0x203a605c22b061d 0x2b7c11b4c0d81de 0x1f5c4244c0f825a)))) (q (q (q (w 0x2f064968bc09823 0x304e38587051261 0x219260ac9fd1171 0x3fc1874c1785a6) (w 0x306e33a8a749833 0xe2635f838917a9 0x13cc0cd81670191 0x59e08b809f0022)) (q (w 0x307605284f30191 0xf9a60fc01307e9 0xedc0e28b810592 0x308e26c847a9843) (w 0xa9e15382ad0f01 0xab6339821f0c71 0x4c0068011102d 0x70c5b5497792ee))) (q (q (w 0x309628b855496d7 0xeec37e4c278872 0x1572614c6d30712 0x81c3174c2b8a2e) (w 0x173c2dd884c985b 0x30c64cd8b80985f 0xb2415f899b16e9 0x30ce102823296eb)) (q (w 0x30d616981c907cd 0x18ec31b829b04b9 0x1bcc33086a70dae 0x2ecc45b4c378dea) (w 0x30ee21b847a9873 0x30f627684f71099 0x2e3a61fc6d70de1 0xe245cc8a75053e)))))))) (q (q (q (q (q (q (q (w 0x29ec33086f09883 0x147c2ae4c4384ba 0x2ebc5f48714988b 0x446024bc99792) (w 0x311e3538638980b 0x2df2624c66f1691 0x312e624866f153a 0x2e02626c7a91059)) (q (w 0xe1c1ba8c4f878a 0x4ac4d5831098a3 0x31562cb8b9298a7 0x314a62bca070a59) (w 0x158c29e4c5981fe 0xe7c62c4c5b8a2e 0x31761c58a4698b3 0x4aa091c7430245))) (q (q (w 0x97256fc23515be 0x1be262fc2c9057e 0x1cf2328c6510ca6 0x19f438046538f42) (w 0x318620d855c8f43 0x168c48d4c6381ea 0x10c421c8c1e98cb 0x319e07383f4983f)) (q (w 0x88a634c2e7060d 0x31ae31d86370536 0x31b623d802908e5 0x284a637c0e70a7d) (w 0x46c2ad44b38966 0x147c1fb44398872 0x31ce3a2882c98e3 0xb045528b1904b9)))) (q (q (q (w 0x19dc37d4b198596 0x197c2e489c498eb 0x31e63ab815a98ef 0x31ee16080a30191) (w 0x31f633b83c50df5 0x1a3a63fc09f0189 0x3fc4574b199632 0x30260318c089903)) (q (w 0xc32641cbd3126d 0x91a642c0ff073e 0x8241854c8793a6 0x82c1874c89873a) (w 0x1e043be871b173a 0x130425e862a9917 0x19b641a866c991b 0x20d606580230191))) (q (q (w 0x2bd2647c66f0d15 0x19ac3164af581fe 0x18dc54e86389923 0x324e2688444953b) (w 0x174a64ac0d9029d 0x2622e9c5d90916 0x8e06480cb0046 0x2ba2ecc4eb0c0d)) (q (w 0x325e0ce819b053a 0x1b5464cc6bb136d 0x327634986e89937 0x1a4264fc66f16e9) (w 0x343f34ca18cb6 0x3296360853e9947 0x892653c6670de9 0x18d602a829b0c6a))))) (q (q (q (q (w 0x284a542ca850105 0x1afc1bf8ca98cb2 0x237c32088e69957 0x32be38288ea995b) (w 0x1502658c08b0199 0x7d430a4cb38a32 0xf145274cb58cba 0x32de3078614949f)) (q (w 0x23b265cc60f0e2d 0x38c3f34cbb8e12 0xe142e689e081c7 0x32fe3078a9c997b) (w 0x24d407d81050e39 0x18aa660c7df090a 0x27fc3174cc393fe 0x331628b853893ff))) (q (q (w 0x28e258bc56b162d 0x294c5984a398abe 0xa543804b31934a 0x38e07480e2998f) (w 0xc345d482090f3d 0x13ac2ff479f8622 0x332e28086069993 0x16142954ccd8aca)) (q (w 0x77c18545858afe 0x41c2a64ccf83ba 0x334e031886899a3 0xfb426c850708b6) (w 0x334c095445b87d6 0x33564d4884099a7 0x1ad466bc60f0d61 0x47266dc44519b3)))) (q (q (q (w 0x2e644a84cdd82f6 0x1e74392815b0b4e 0x22241af81b51346 0x3374453813b032e) (w 0x16442ab80d9025e 0x24fa66ec9090ad2 0x163c66e8cdf8c06 0x123c08e819119b6)) (q (w 0x15541798acb0b26 0x254266dc5910aae 0x268c1a983610de6 0x24dc29687fd0e4e) (w 0xfac1f785630d96 0x155c06c8cda99bb 0x16442c9890919ba 0x19c5ca4cdb8b1e))) (q (q (w 0x158c499893f126e 0x155c0d385690ace 0x50c06c8889114e 0x16442c983eb14be) (w 0x183c4a141438b1e 0x1fe43ea845d0c8a 0x24dc35880670a5a 0x15a42b186cb1266)) (q (w 0x1b2e1f583ef07da 0x1d1409381b719bd 0xfac1f7852d0ffa 0x14e4019853c99bb) (w 0x24dc670c6b719bf 0x64409d888919ba 0x1b2c2ab80f5023a 0xcc446d814307d2)))))) (q (q (q (q (q (w 0xbcc5658cdb123a 0x50e2c785910b26 0x23cc365c6b90d99 0x2b5c5e94cdb8286) (w 0x254407f85a30256 0x222409d8a3d114e 0x24dc03381bf172a 0x159c2b18933127e)) (q (w 0x247446d8cdb0ad2 0x50c479832d065e 0x163c2c9890907d6 0x2e560db8b948287) (w 0x169458acb15024d 0x1c244a84cdb836e 0x338e3a2812699bb 0x23ca672c5a317a5))) (q (q (w 0x229a673c3531346 0x49a674c8890276 0xb645c24ceb837e 0x201c3d481070b26) (w 0x33b61f683ef19a2 0x33a60d681b719d1 0xcbc095806711b5 0x41c67688f319d2)) (q (w 0x24cc66888070e8a 0x33a649d83ed07de 0x180c2b6852d126d 0x33a449f8127034a) (w 0x201c4008745140e 0xfac1f783ed19a2 0x33a649d81070b1e 0x33b62c7857113d9)))) (q (q (q (w 0x14c2677c56f19c1 0x3541f44cf18b4a 0x1adc2b78cef0a7a 0x339a677c58f0b22) (w 0x222435986f3147a 0x24dc6728cf112a2 0x20043938a0719de 0x33b449f8cd1100e)) (q (w 0xfac1f783ed19d2 0x339e49d858f0b26 0x339a674c7091239 0x33420a1c9090286) (w 0x23ca673c3ef07da 0x292c17c4ced865a 0x1c02679ca9119df 0x33de1da8cf58cee))) (q (q (w 0x33e638082a10341 0x30c267dc6611861 0xfa407481790122 0x252409e837d03a6) (w 0x69c5d940918b1e 0x1bf41cc83b7114e 0x28c44a8413d8b5a 0x164c0488889027a)) (q (w 0xcac46d40918b1e 0x210436486471463 0x24cc49d8cd1134a 0x1b1429e856b0abe) (w 0xfb404889371776 0x2462c7859107de 0x20043d48b870d39 0x41c67eccd1100e))))) (q (q (q (q (w 0xb641f883ef07da 0x73406c811c99ff 0x16442af86030aae 0x21043644d018b1e) (w 0x33fc49d4d03934a 0x2444798d0119ff 0x34060a1894d1212 0x1c9c41d86e31345)) (q (w 0x24dc29687fd0fe6 0xfc41f583ef1a02 0x242404888f305b2 0x17fa680c143129a) (w 0x1bca682c5010aca 0x1c9c4d183530d76 0xfac1f7852d0ffa 0x35401980f09a0f))) (q (q (w 0x163c2c8853d0a72 0x157c668893a9a13 0xbe43ca89a51a12 0x1af43798353070a) (w 0x34044a88d07126e 0x163c2c983ef07da 0x242404888f305b2 0x14ea048c143129a)) (q (w 0x1bd2206c0eb081a 0x33dc4a88b7b19f6 0x2524048893f0e0a 0x2460a1894d0b1e) (w 0xb6417c835f1111 0x2eec1f488f301d6 0x164c4db4cf781aa 0x34264a88d018b1e)))) (q (q (q (w 0x24ca685c5070c09 0x1aec6844d0d8a02 0xfb44e44d0992a2 0x1c1c68449c987de) (w 0x50c4a68091123a 0x50e0fc83068123 0x1b4c4a48cf51885 0x19ec21986369a13)) (q (w 0x344633786f89a1f 0x201a689c70b1239 0x1c2c49f475d8eba 0xfb43ae85509a2b) (w 0x13bc006455187de 0x1d764a4860509f6 0x326268bc6bb0ddd 0x8e431c4d198da6))) (q (q (w 0x183c337890b0c2a 0x236c4a182398d76 0x196436486470c82 0x346e5e98a071086) (w 0xd2468ec6750e01 0x170c0a4814b0026 0x1ffc5e94d1f8b8e 0x3642ab47ff9392)) (q (w 0x341f449c981be 0x34862778bd38026 0x682691c9490952 0x2d8a267c607099e) (w 0xdf40a64d258d76 0x1c144a84d278686 0x191c22e4d29927e 0x31aa695c3eb07da))))))) (q (q (q (q (q (q (w 0x24cc4a184370c1e 0x31ae46d86470c86 0x1bd2696c27903f5 0x2222697c659070a) (w 0xfb45dc4d31826e 0x1b4c4db4d3387e2 0x348627d8d209a6b 0x27c638289f112a1)) (q (w 0x2c7412e899b0f41 0x294c69989430c1e 0x252463586c91082 0x2fd23d0c8db1212) (w 0x250c69bc501193e 0x1b2432386431266 0x24ec66889a51082 0x37c382893f0f42))) (q (q (w 0x7d40f783e911b6 0x25241f686c303f2 0x32ac4a8890907de 0xf6c67a836e8f43) (w 0x2f5a69cc949060e 0x5340a78c5f1a4e 0x1b0c69c82e705d2 0x1e8604889490f42)) (q (w 0x1b2449d832b18d5 0x281c4d2884319a2 0x2eec49b852d0fe6 0xfac1f783ed0f42) (w 0xb3c19b47a19212 0x1c1449f81cd178e 0x31f40a54bbb8d8e 0x32a41a1838516f6)))) (q (q (q (w 0x1c144a886bb0da6 0xe0c3784c6b9292 0x111269cc6bb0da6 0x74c06f855d199a) (w 0x19bc0a5814f192a 0x1bf437c83b70cea 0x3fc1cc830c9a77 0x2f5c0e988a707ce)) (q (w 0x34f45dd814a9a7b 0x2eee48488f305b2 0x1e545dd835305f1 0x1b3c34e883b0f46) (w 0x197469c89511a76 0x252461882570592 0x242416c83f107de 0x31ac49f87a111e6))) (q (q (w 0x199c69c4bbb8122 0x34e637182f898d7 0x1aec4d183531951 0x1c9c34e8d3912a2) (w 0x24ec66888071002 0xfc41f783ed1776 0x1e84479890905b2 0x35407583e88f43)) (q (w 0x34e6383891c9777 0x116c6864d3b8f42 0x343669d895088b7 0xce269dc6d314b9) (w 0x1b1c1c5830703de 0x37635f80dd01aa 0x52c68f834313c1 0x310c1e28d088297))))) (q (q (q (q (w 0x24fc369814b0282 0x50635f89490e16 0x250a0a5c86b100d 0x3740a0486b8c82) (w 0x34343d0891d0122 0x50669888a681bb 0x6ac684c0ff135d 0x4dc4538d1f873e)) (q (w 0x24dc2af8a3e9a63 0x56c296893b0b2e 0x269439287fb19a2 0xd7c17c87950f3a) (w 0xfb46988889036a 0x35409783eb07de 0x1c2c49f82d901be 0x247448480dd11e6))) (q (q (w 0x2c4206ecd0d0f42 0x3344403872719ee 0xfb466f855f1276 0x1af44db4a3f87de) (w 0x28fc35489b78b7e 0x28fe1f486bd0b7e 0x53c0a681c70eb9 0x2e6468d83490b2e)) (q (w 0x33423aec5651266 0xfb43ae893b13e6 0x2e623aec3eb07de 0x33de0a68b118692) (w 0x13ec52381610c11 0x33dc2e3893d001a 0x252451f89370eba 0x1e8448e89090122)))) (q (q (q (w 0x345406e83e91a1a 0x2e3a06ec7a1123a 0x5243aec25704b6 0x53a3d0c949029a) (w 0x1bcc1a18a8318fa 0x252436987a10b9a 0x177c2a84a3f8d66 0x3a40a145518216)) (q (w 0x2f5412e4d0d8716 0x268c09c8c7d06a6 0x1ff407f8727114e 0xfbc4a48527162a) (w 0x2f5636986b307d6 0x6fc5ea8d0d11e5 0x34363d0891d0d66 0x1c9c4d1835313c1))) (q (q (w 0xfac1f7852d0ffa 0x1acc4f04d158d66 0x31f2698c0dd129a 0x2a0c0a78d3d8da6) (w 0x34342cb8d310686 0x24dc1f489490f42 0x24406e894d147e 0x1fec29647a19212)) (q (w 0xfac1f789a30f3a 0xd0c0a6838b11e6 0x171c4f04d0d86a6 0x2c52698cd0d0d66) (w 0x159c49d8107036a 0x348c3034d3f87d6 0x2e4a691c5971a7e 0x24ec4e5893300c6)))))) (q (q (q (q (q (w 0x72c0c8886915c6 0x170c0068d23034a 0x5241a786f30b2e 0x34346988889029a) (w 0x28fc49b87a1127e 0x24241f5894907da 0x3744a686b30122 0x2e620c8c91d07d2)) (q (w 0x1acc3788949149e 0x534355834d0716 0x644565834d029e 0x64606e894d0122) (w 0x64435983851951 0x2d8a0c8c0dd129a 0x26ec093434d8d66 0xd0c1a7834c8f43))) (q (q (w 0x25340488191029a 0x158c2ab419181ba 0x1e863d0854c947f 0x5060d881b90281) (w 0x6c617c89e702b5 0xfb42b68b27126d 0x29162e18a4493cf 0x2f32527c5670aad)) (q (w 0x1ea44e04b6385b2 0xd36369834c9953 0xfac1f7852f05f1 0x5a468a88f28a5f) (w 0x31e43fe4d0d8716 0x34344448cf10b4a 0x158c49f89370282 0x4bc1f589c90ace)))) (q (q (q (w 0x2c9c444414186a6 0x1c9c4d188f30716 0xd4c1f68ce7100e 0x1acc4f38b1a9393) (w 0x41c3a28cea93cf 0x279c49f8cd1100e 0x24dc1f783ed1112 0x154449f49e79392)) (q (w 0x14f41cf81ab0ada 0x279c09b8169114e 0x50449d89c9126e 0x37c06a86b3025e) (w 0xfb40db8ae08283 0x2c6a4e4c10707de 0x20024f3c6b30ada 0x279c49b8ce714ae))) (q (q (w 0x27261f589c9127e 0x24da297c5a50a5d 0x293c49f852f147e 0x23cc16c89c91276) (w 0x24741c2837f1112 0x3641a683530282 0x24240c880d501be 0x6c206ac0dd129a)) (q (w 0x14fa0a0c2d906d6 0x24720c8c53d095a 0x5044798709065a 0x222449f85a7036e) (w 0x33720a0c12f12a2 0x2e120d8c93f01aa 0x334416c88070f52 0x24ec196810711e6))))) (q (q (q (q (w 0xfb429f86a90a2e 0x15524e4c6b707de 0x105c4e449e7887a 0xfa45dd81b1123a) (w 0x3744a680d50282 0x33fc67641b19212 0x25440d8856319d2 0x3744a680d5127e)) (q (w 0x33f449d41b19212 0xfbc1f680ff147e 0x24ea4e4c2d907e2 0x15461cf8551147e) (w 0x272606f80d91391 0xcb448e81ad0aa1 0x4dc45389c911e6 0x5040d880df01b2))) (q (q (w 0x3744a6812f1212 0x34ca0a0c93f01aa 0xb6441d41b18c8a 0xcbc37c88f30d9e) (w 0x1fcc52981b111b6 0x10f467289331286 0x155c2ae856909a2 0x34722a8c3f107de)) (q (w 0x154406c811d032e 0x24fc48480dd129a 0x50449b80d512a2 0x4740cb86fc8aa3) (w 0x27261a486fc832f 0x24ec2a886751369 0x15a462584448aa3 0x293e06f85570aba)))) (q (q (q (w 0x1a9c0fb8c7d04b9 0x105432d87170c2e 0xe046104ae19292 0x24746188257029a) (w 0x24fc4a48a4f0e12 0x1d745704b2792a2 0x2c9c06c83e9001a 0x27223aec93b1292)) (q (w 0x3254527434f869e 0x24ec3ae834f029e 0x3744a680910aa2 0x312c4a1409181aa) (w 0x1fcc4d28ce68aa3 0x24fc4e4cce50ebb 0x50449b80d512a2 0x3482048c9090122))) (q (q (w 0x74c30240d59292 0x155c06c81968283 0x293e4f98ce6832f 0x1adc49b81971276) (w 0xfbc366869f0d46 0x3744a6890907d6 0x24ec5278936832f 0xfac1f785670ada)) (q (w 0x2444848197149f 0x1b32048c0dd129a 0x72c30340dd8ace 0x1bf41db814e832f) (w 0x2b861a786a90a3a 0x2c9e2aa80530aad 0x4408b843f0ab5 0x3c2e385c30292))))))))) (q (q (q (q (q (q (q (q (w 0x163c5ea814c887f 0x24740df8d150b2e 0x159c19888f3127e 0x3c1a786cd065e) (w 0x158c5934b858d66 0x20940d84bbb8a2e 0x15a449980670c8a 0x1acc5c288db0d9a)) (q (w 0x2eec49b83eb07da 0x2e161b089a2904b 0xcbc19888f3123a 0x6c446d87fd0e4e) (w 0x24cc67287f314a6 0x2f562b38569127e 0x2f5459386a30d99 0x2eec49b882512a2))) (q (q (w 0x2f562b486cc904b 0x209604888251211 0x18da63cca470831 0x33763078c958cde) (w 0x24441289430882 0x33960e38602904b 0x33a61f583ef0a59 0x33b637d86a71539)) (q (w 0x33f64008a0719d1 0x343649b8cff99ce 0x1852690c93f0ada 0x1d746414d238602) (w 0x18c095475d8a4a 0x6940e58cd29a63 0x334440387451052 0x52408383ef07da)))) (q (q (q (w 0x24dc2de85c10022 0x25242cb858f0eba 0x1d7649f8d21001e 0x334e3ea845b0bfd) (w 0xfb43ae8cd11006 0x24ec690893f07de 0x34844f6893e8ebb 0x34ce49d875d1266)) (q (w 0x17140b185d90021 0x2524699858f0292 0x24cc690893f001e 0x332a0b1c93b0eba) (w 0x1b3434f86fd0326 0x34843ae893302c6 0x209449d8091127e 0x33f466841639212))) (q (q (w 0xfb454a856f126e 0x2424412893b07de 0x20ac5458ce68327 0x33ac48e475d8362) (w 0x201c3a281070662 0x1d7446d8cfd99ce 0x209449d81931266 0x58c62589431212)) (q (w 0x64e3608a6682c7 0x145c2b086bd177d 0x20962c9814c8ebb 0x13b423e4a678dae) (w 0x348634183e6977f 0x2782699c6470d91 0x51c0a483430b1e 0x1c144a886bd197a))))) (q (q (q (q (w 0x32f45da8950997b 0x284a65ec00f0e0a 0x25441c2894919f6 0x163c5d04cfb8e0a) (w 0x56c1a986f30de2 0x6dc2d287fd0eae 0x33ec4448a6719e2 0x179c007812f07d6)) (q (w 0x1aec49b870512a2 0x344c65e870512a2 0x2e860b1894d0122 0x1bcc1a18d010299) (w 0x3c35e85bf14ce 0x34345d0893f0122 0x171c68c4cbd9212 0x2e8449f8cbd19f7))) (q (q (w 0x1af46838936997b 0x23ca680c6f311e6 0x2a40d04d139a0e 0x53400881170692) (w 0x10fc2fd85c30292 0x33da054c00f0b1e 0x16442ab443f801e 0x2c440a38117087e)) (q (w 0x3104479443f801e 0x10fc2af89371a0e 0x299c0548b11028e 0x344a054c00f1292) (w 0x24dc2e386d314ba 0x32f449d80a90abe 0x2e8449f89090122 0x299e3548b26887f)))) (q (q (q (w 0x180c52e81611a01 0x2a421f8a670b8e 0x2e8449f8cbd1276 0x2542054c9090122) (w 0x253405481618e0e 0x3044695443f82c6 0x27b2588c6470d92 0x16f43014c118b1e)) (q (w 0x176449b8011197b 0x24ea67bc94919fe 0x5240e68cf7142a 0x10fc48e800f1822) (w 0x24240488ba1127e 0x17645a8801099ef 0x33dc0e98c111292 0x2e8449f843f123a))) (q (q (w 0x5a45eb4b518122 0x7344a4860318be 0x1a141f341698272 0x1c041a186070d0b) (w 0x5a452d814d076e 0x1d020b4c00f039a 0x21a4031812b19a6 0x69c2c78a5b03aa)) (q (w 0x229c49988890292 0x165c2e08c828293 0x296c1a7814e8687 0x229c07f814903a6) (w 0x24740078b5102d2 0x2445d0893f087e 0x190453041499212 0x19bc22d89430fa2)))))) (q (q (q (q (q (w 0x163c37c86050cd6 0xfb41a7814f0b26 0x74c4a6893307e2 0x165c280860482d3) (w 0x15ac49d89370ffe 0x229c0e981690aca 0x15ac686893a82d3 0x4f449b47ff8aca)) (q (w 0x21ae43586c8827b 0x5a40a382571861 0x19bc43541479292 0x26941db87011082) (w 0xfb42af893b19a2 0xd3c412416987de 0x1ffc4998169027a 0x157209ec94d1112))) (q (q (w 0x45c51d8ae1009e 0x51c49981690aee 0x18120b4c00f129a 0x200450385010686) (w 0x5a42b2893b19a2 0x5240a381cd027a 0x2a44a8843f123a 0x3c0b18ba1127e)) (q (w 0x24241f783ed0122 0x2a63ff89088123 0x254409ec6d3136d 0x165c68b41478e0e) (w 0x1b4c68d81498cb2 0x51c49b870712a2 0x24da0a3c0a91266 0xb3c348416399d2)))) (q (q (q (w 0xd0e1678bf482d3 0x191c32088db1286 0x21041a7c45b0d92 0x334440189a50faa) (w 0xfbc1f6855f1276 0x210c1a7443f9266 0x58c3fc8a070faa 0x2a44998909087e)) (q (w 0x2c42054c147123a 0x19c588414780ca 0x146c02583f6869f 0x2c5c536802708e6) (w 0x24cc280883f0816 0x2b64093434f869e 0x2b6a21fc3eb07de 0xfbc0e5886900c2))) (q (q (w 0x10fa22dc1a507d6 0x24dc22d88a701fe 0x34e21a7c1a5069e 0xcac48e443f839a) (w 0x185432c89510e0e 0x2a41a788db03de 0x3521a7c6c31212 0xd3c30140d58022)) (q (w 0x315c421434f8152 0xfac1f786410d92 0x116c4f6893288b7 0x2a41a7860f1286) (w 0x212c07f8ce288b7 0x254421f86c9114e 0x24cc30886410dde 0x116c49b8b170a72))))) (q (q (q (q (w 0x183c4a18603034a 0x24241a786a70d5a 0x14f21a7c6c30152 0x29ec509443f8a36) (w 0x19643488687052a 0xd3c2fe86c31292 0x1974618429582c2 0x24741f289490d22)) (q (w 0xa561a785fd052a 0x28c222dc01117a5 0x141c4998869028e 0xa5405486070a02) (w 0x184632c8c3e828f 0x356277894901a9 0x3520b0c5b302c1 0x2a430340d58952))) (q (q (w 0x24740b080d5052a 0x1a1a0a3c34f028e 0x252422d41618cde 0xd3e149868c852b) (w 0x186222dc51b0325 0x1b4c69247ff8c1e 0x21ae677852c904b 0xd4c4dbc3eb07de)) (q (w 0x23cc48482d9104a 0x20ea4f6c937028e 0x14b44db87f30dc6 0xfac1f789ed12a2) (w 0x23cc48482d907e2 0x49a371c937028e 0x27b63d389b78e86 0x24744538c8501fe)))) (q (q (q (w 0x180c0d281d3038e 0x242416c80a90b82 0x28c6371814711e6 0x146452dc6d90b29) (w 0x17fa048c6e30122 0x24f414a8ad989f6 0x2d8a048c0a90122 0x7341cc88a7072e)) (q (w 0x247433a86070e02 0x254414a870706d6 0x16fc2d885bd01aa 0x242416c80a90122) (w 0x2224371814711e6 0x133438040919462 0x35621984728153 0x250a0a3c40b08e5))) (q (q (w 0x2a544a646e38362 0x147459349438122 0x250c52789089463 0x24da048c091129a) (w 0x15a454a49439392 0x24242b789429393 0x272449d8091127e 0x15bc0b14943952a)) (q (w 0x339c4008a0713ea 0x58e48489c91276 0x58e0b1894312a1 0x1fcc6258a530dc5) (w 0x250e2cb8d188dc7 0x293e27f808d0199 0x24240488cfd127d 0x236c0d8855095b7))))))) (q (q (q (q (q (q (w 0x339c401880515b6 0x6c60b189331212 0x34922a8c38b1441 0x33a256dc6d30716) (w 0x24ec55189370dc6 0x24240b189330362 0x6c4551893a8dc7 0x6fc198891c95c3)) (q (w 0x33a43fe8745025a 0x24449f8ae1126e 0x89a588c6e311b6 0x12cc53e8d3d02ce) (w 0x312c55586b31a2a 0x229c44489510da6 0x247457a835f06c2 0xd4c123833103fa))) (q (q (w 0x23cc50e89a303c6 0x18c43482d1065e 0x1ea43938b1100ae 0x2b8449b8ce90ffa) (w 0x6c449d86e311b6 0x24244a481631266 0x59e1a98d2482c7 0x1a220d8c4ed0d1d)) (q (w 0x51a259c691099a 0x1a220a3c43109da 0x19d434746e38cf2 0x2aae222855490d3) (w 0xafc1da80a90d19 0x19d44a486ed16f6 0x16dc2e48295104a 0x1c2c382891d12a2)))) (q (q (q (w 0x58c4a68091127e 0x1c144128950852b 0x58c4a68091127e 0x23cc16c852e9293) (w 0xd4c1c2837f1112 0x1c1448e89511292 0x24449f89090e16 0xa5449b8163129a)) (q (w 0x25340488d28852b 0x27ac49b452f82c6 0xd4c1c2888919e6 0x27c447982d91292) (w 0x24fc1f7870b123a 0x24240b1894d0122 0x3312048c52f052a 0x14742ab41638816))) (q (q (w 0x14be3568612852b 0x184a444c6d3167d 0x1a8c35686191a5a 0x1b245ab854c9213) (w 0x282a4a4c3ef07da 0x1af429c49f18d76 0xb145b64a0b8b7e 0x19ac57b4ae18cba)) (q (w 0x2d4613b81fa9623 0x2fea5abc3c30639 0x41c4834ba18c1e 0x34945bf868897a7) (w 0x26fc1874b7f8cb2 0x3400987ee9823 0x2e7a4b5c96b0022 0x2a941ba8b9f877a))))) (q (q (q (q (w 0x30fe16582c104ba 0x156c2ab844118e1 0x1344025844898e3 0x27da641c47308fa) (w 0x1b5c5434cc58ada 0x106425686ef1442 0x184c30a829b006a 0x183c59c86590c6e)) (q (w 0x1acc3668571198a 0x334e01a81fa950f 0x1a9c30a871704ea 0x338e32c8a210dde) (w 0x2f1a42cc60f10b1 0x13d40084ce7839a 0xeec57b4cf389d6 0x41c4df830c99ef))) (q (q (w 0x97267ec9a51352 0x1bcc377827d0682 0x34060d3812699ff 0x58a41cc83905f1) (w 0x19a430d41638d82 0x28462de8a109a0f 0x1d940868bc303d1 0x1d963c0877d0e36)) (q (w 0x269418780450a99 0x43442588410f52 0x1e9c54589989a1b 0x345633788cc9a27) (w 0x49c68bcbed0d91 0x34a638488ca9a37 0x34ae03384231341 0x2fde0ed81dd17ed)))) (q (q (q (w 0x4b2696c70711a1 0x87c5a44bed97da 0x34e638288ca9693 0x232a69fc66f16b1) (w 0x1840964d379a6e 0x1c1c61488d29a83 0x350e19188d1119e 0x350e6a1831f1181)) (q (w 0x32da6a2c65f1425 0x23340f78d478cb2 0x2e626a4c6bf0c82 0x35366678d4b8732) (w 0x20163d288050c59 0x353e3648cd5061d 0x1b226a8c1df03ba 0x1eda6a9c773108e))) (q (q (w 0x1ede00680110026 0x22726aac5070c0d 0x6d409380ff1882 0x233c3698a5d10fe) (w 0x22fc6a687a70e86 0x16fc2ff4d579a86 0x22ea6acc56b0a02 0x23326a4cd490c8e)) (q (w 0x156c20d84370c5e 0x41c52988c90aca 0x1b246a8884101ea 0x350c45f81e103ba) (w 0x357619588ba9ab7 0x1b24425877717ee 0x355c4608d5b118a 0x97415f8b6c9ab7)))))) (q (q (q (q (q (w 0x1a9c36b861503ea 0x1afc46786590de2 0x355e6ab88c106fe 0x35266ad8d49118a) (w 0x356e6a4832d11a1 0x184c2e181f90831 0x288432c8cc50c2a 0x231432288cd0c1e)) (q (w 0x234435f832f1176 0x15c43664d5f9a92 0x234435f8d5f1ac3 0x351c4664d5f9a92) (w 0xc046ab88c50c8a 0x1afc19788bb1abe 0x4b26a3cd4911a2 0x1b4c52e887f036a))) (q (q (w 0x77411987750e86 0xcbc45d8d4703b6 0x35244688d5b1182 0x19c6b088c49a8f) (w 0x1afc19788bb1a8e 0xc3a6a3cd4911a2 0xcb44604d49820e 0x41c4f6830e9aaf)) (q (w 0x6fc0ef81dd13db 0x232c19688c11ab7 0x357e6a188bf1a8e 0x1afc6af8bd51191) (w 0x18b41cc8b109abf 0x1dbc4d48a53199e 0x231432280670466 0x76c0ee88cd1abe)))) (q (q (q (w 0x22fc19788bb03c2 0x7d4569476f9a86 0x227433e8b8f1623 0x32fc462806718b2) (w 0x77446485690c1e 0xcb446081bf119e 0x351c465832f1176 0x1dbc3668d43117e)) (q (w 0x23040df89ed0d7e 0x22fc0ef81dd065a 0x1dbe6a388cb1a86 0x227628b85610325) (w 0x1c2c460837f1a49 0x1dbc4688d471196 0x41c6a8476f8da6 0x1b2e2b386ca93db))) (q (q (w 0x34a265fc66b0e01 0x234c19688c10d96 0x12bc20c46cb8ede 0x1c0c354855c999f) (w 0x77c286869c9a53 0x345437c4d4783c2 0x351c66886cf0846 0x15c446388c50a1a)) (q (w 0x1e8c35c86cd198a 0x41c18787a71516 0x350c45f86cb1192 0x3522365c1df03ba) (w 0x234a68ac1df03ba 0x1b2c465876f0e12 0x168c4e346cb9aae 0x1aa463086329a8f))))) (q (q (q (q (w 0x32443804d518cd6 0x1c046a886fc9aaf 0x34b26a8c1e103ba 0x357e3b788d30d96) (w 0x1b2c46886471ab9 0x23026aecd5f1182 0x22ec6b1cd5f0656 0x1b24425877717ee)) (q (w 0x359636588d11aba 0x183c6b28bfb1189 0x350c4f688be9acb 0x35744f6c6cb11a2) (w 0x34da6a1cd651192 0x1b2c46888cf0e0a 0x357c460876f11a6 0x4b23b7cd43118a))) (q (q (w 0x190c3644d438366 0x23346b188bb1abb 0x359636588d10ede 0x10b43e7878f056d) (w 0x18b43178061098a 0x1ddc5298ba517c6 0x7746b2884b1082 0x93412481e1000a)) (q (w 0x22ec3218d5f13da 0x23443b788cd1ac6 0x354c5fb40058d96 0x358c45d8643000a) (w 0x1dbc46686cb11a2 0x18e42688442800b 0x102c36085408493 0x1417d88bc849b)))) (q (q (q (w 0x290c365c1db03be 0x17040e986088edf 0x6c23c7c5010ad6 0x1adc53941b18cea) (w 0x191462588cc8f9f 0x231469b88cc93db 0x1b2432386430e0a 0xc9419388bb11a2)) (q (w 0x33144654a73919e 0x230438388d10e12 0x1dbc42188c714e6 0x29cc6a488be94e7) (w 0x1dbc3d181df03ba 0x29ce3378a9c8edf 0x20ec3fd86e10a55 0x143457587950f3a))) (q (q (w 0x22f40f081df0ede 0x326446946e1800a 0x1b8429585970d9e 0x14340f081df1076) (w 0x59e0b382f68edf 0xbdc5d2c3531049 0x76c0ef876f0f2a 0x1445e86e111a6)) (q (w 0x76c0ef81668edf 0x20ec3678005117a 0x1dbc3fe87f30e4e 0x1b8446981e103be) (w 0x331446341678a1a 0x19c094476f82ce 0x1b342b788c517c7 0x345408387a70e86)))))))) (q (q (q (q (q (q (q (w 0xc9c19888bf1176 0x234c0b388c70d7a 0x1d0c0964d378dc2 0x27b45fb4d4980ce) (w 0x22ec6a4877513db 0x23146ad88bf0652 0x1af4366856f037e 0x1b844698167118e)) (q (w 0x34dc460876f1196 0x1dd635485408edf 0x34945fbc67716f5 0x230446786d316fe) (w 0xeec5cc4b7f8e16 0x233c4f089c504fa 0x6824e2c5bf0d7a 0x15ac3044d37877e))) (q (q (w 0x22fa6adc5011a93 0x1e544d48d15138a 0x16fc4f0835305ee 0x231c35e81db03be) (w 0x22f437088d302ce 0x2dfc4694167800a 0x232c3b788d10dc2 0x292c295416782ce)) (q (w 0x1dbe35386f88dc3 0x233454083991aa1 0x1d0c09380f51896 0x1e543ce89a914a6) (w 0xca457581bf117e 0x22f40ee80dd1196 0x1ad40b388c9000a 0x23140df8c06918f)))) (q (q (q (w 0x23242b385691196 0x1e743a186cd02ce 0x2bac46388bb0d6a 0x2302463c005117a) (w 0x23124e2c8c70662 0x59c464856913da 0x1e6c3b989c51176 0x76c19388bf143a)) (q (w 0x1445e88c71182 0x233c3db4167952a 0x22ee01a84188f6f 0x1bd430a86130b9e) (w 0x2a0c65348c78d76 0x171c5cc83c10776 0x2dfc46548c9919e 0x59c46888c91197))) (q (q (w 0x353450086ca9193 0x1a42365c8c9117e 0x2312464c65f09f6 0x2db4319862d08a6) (w 0xa943378661119a 0xd7c0da812d0f76 0x22fc59f83bb1182 0x1be41cc866b1406)) (q (w 0x78446781dd1732 0x1e743a1879514a6 0x77c365887f05f6 0x1b4c0ed8005117a) (w 0x77e0b388d11196 0x145c35e855f1635 0x77e0ef88d283c3 0x114e0ef81671a59))))) (q (q (q (q (w 0x22fa319c2750c29 0x7741cc83b11406 0x1600288bd03b6 0x76e27d86630d21) (w 0x30c438086750f6e 0x1bf436d8c5f0db2 0x114c46088cf000a 0x77c0b388d11a72)) (q (w 0x59e1f8860c800b 0x284a0eec3f10925 0x1adc62d41df8d66 0x124e28b8a3e88a7) (w 0x20fa0b1c56102c5 0xb4c5f2460d8ad6 0x1ede3608b168d97 0x51a308c6bb0c21))) (q (q (w 0x16dc4dc41478ac2 0x20fe2b28cc88f77 0x338a43fc561184d 0x1afc62148bd8d6a) (w 0x23062b689f4917f 0x2316071806d10c1 0x232e475806f129d 0x23362cc85a10909)) (q (w 0x32b2467c0131809 0x295c42148d196c2 0x237436448d38d92 0x1006002840091bb) (w 0x19844dcc2cb0d21 0x14ac52582fe938b 0x1bbc378859706a6 0x177c62088a493db)))) (q (q (q (w 0x41c5a04a03925a 0x219a525c907147f 0x19e40de868f0582 0x1984276825d024e) (w 0x1b5436b86f51782 0x221c51e8c5d0716 0x24b452585970b4a 0x280c4cc88070e8a)) (q (w 0x241c0838571124e 0x277c2b489250646 0x221a525c6c70896 0x19c454e4aeb8b8e) (w 0x16ec4948bc1153b 0x1abc1878a3d040a 0x2c5e62e82d70d56 0x28f636a85bb1479))) (q (q (w 0x196469286a70c29 0xe2c35983031637 0x1a9c2b488c696ff 0x249432c8d250d9a) (w 0x15442e6838b0d66 0x19e4236868697cb 0x9743668717118e 0x184469281f50d4e)) (q (w 0xc1c1c586b30cb2 0x266440387a9162e 0x2dfc5f28a03020e 0x23641c586b3125a) (w 0x248c1918907065e 0x15442e389270b9a 0x154651e8c5d1782 0x1bd23f0c7e11065)))))) (q (q (q (q (q (w 0x136422f4833895e 0x17242db8bc0918f 0x19cc3388a7b186e 0x269460881fd0c7a) (w 0x24a420d873d1352 0x19c391899f0256 0x154456a86b3125a 0x41c46089271406)) (q (w 0xc8c4838aa3124a 0x26a44d28c108e47 0x1c8c4ef86cc9183 0x149435986c711b2) (w 0x26ec6684723865e 0x41c03384230252 0x165c2818608947b 0x2b542958867124e))) (q (q (w 0x281c09381a50366 0x221c40388010e8a 0x2e4a58bc1070a1a 0x165c02b83fb034a) (w 0x17fc23d84730c0e 0x106c50189270a02 0x292c58b8cd11332 0x23642a88a3d1242)) (q (w 0x241c083850d065e 0x11ee39189230646 0x2694668841b150d 0x248403381290e7a) (w 0x24a43668a4b0ae6 0x1514286810708f6 0x248c48386b3125a 0xc8c19788d90e46)))) (q (q (q (w 0x1a9c1808d2488f7 0x2e541fd87170c2e 0x292c490865900ce 0x249406e86cd124e) (w 0x248c19788d908f6 0x154444386b30e46 0x154625688ba88f7 0x108c28a80fb0a99)) (q (w 0x181428085768e47 0x26ec4cc492d8c06 0x41c5a74a03824e 0x292e53c862c947b) (w 0x18aa53cc289050e 0x41c0944a878846 0x14042b585fe962f 0x83601e820c96ff))) (q (q (w 0x29da5f2c69905f5 0x26642a480fb0852 0x204c2f24a77800a 0x1532608c77f180b) (w 0x3bc6334c278846 0x310e28e855c986f 0x316e08482e1061d 0x266262ec26103d5)) (q (w 0x19f43814c679a06 0x13ec2e28604994f 0x282e2af8a0a995b 0x152a664c4371675) (w 0xbe2671c1010bc2 0x1ab42a04d1585b6 0x6ac09546a18d42 0x20f269cc1011a5b))))) (q (q (q (q (w 0x145cb483d800a 0x1c460028710972f 0x1c4a003c005000d 0x1454d4713800a) (w 0x1c76002871c9537 0x1c6a38ac0050e29 0x143c0471b800a 0x1e0e00287828f03)) (q (w 0x1ce23bec0050ef9 0x1439d4739800a 0x94e00282528e77 0x288a49ac0051269) (w 0x141534a23800a 0x2f660028bd8854f 0x1eca5e4c0051791 0x145ce47b3800a))) (q (q (w 0x322e0028c8a973b 0x33023cfc0050f3d 0x1441c4cc1800a 0x1600287649073) (w 0xc4016814f02ed 0x9b434547658016 0x1c44395468b84f2 0x1c6c3b3472b80d2)) (q (w 0x246a6a8c1e91a9b 0x41c5014d5f94ea 0x3400888229ac7 0x12124c0c9810026) (w 0x73c1f34d658e3a 0x35a634c862c9acf 0x21043d48a53061e 0x33543644d6b9096)))) (q (q (q (w 0x147c08985569adb 0x35c632c86909adf 0x1742419c4ad1065 0x35ce37886f50daa) (w 0x156a5fbcbf715ed 0xf9a6bacc71088a 0x185a6bbc27d04e6 0x4045014d7983ee)) (q (w 0xe3a6bec1ab1af7 0x18ea6bfc25504b6 0x1f7a6c0c21b0882 0x1c0a6c1c5dd0bb6) (w 0xff46b24d858776 0x1a9c35783509b0f 0xb64083830c9b13 0x1c9c5038ab09b17))) (q (q (w 0x2602558c84b1086 0x1f2c2174d8d8e0a 0x165c5a747cb8fbe 0x364650082fa9b1f) (w 0x185a6c9c2051501 0x6a40964d958832 0x81407f83109b2f 0x366e0d4812a9b33)) (q (w 0x2aaa6cec3fb0a61 0x8d26cfcbbb0a2e 0x1d0c6804da1840a 0x36962bf8a229b47) (w 0x33426d3c0330831 0x184a6d4c30f0d36 0x1812669c61519a6 0x2ec46684dab8b82))))))) (q (q (q (q (q (q (w 0x212c3d481071763 0x282a6d6c841134a 0x2640634a0b8a2e 0x5d401581729b5f) (w 0xb6c16e8b9682eb 0x36ce1cc87009b63 0x11126dac067046d 0x78c17b4db780aa)) (q (w 0x36ee4d28c269b73 0xbfa6dec71b0ed9 0x13c2224dbf83c6 0x370e16d82f69b83) (w 0x18ba6e2c7c70805 0x1fac2734dc7972e 0xbb408780e089cf 0x1c4c3c440e18a36))) (q (q (w 0xbb615a805f00b6 0x1c523c4c06708c1 0x1c723f5c77d0406 0x337a6e4c0fb020a) (w 0x16845114dcb8d82 0xfc01e8da89b9b 0x140c2bb403d820e 0x4ca6d4c6050c06)) (q (w 0x3ac589433f867e 0x42c4df88529627 0xffc2984dcf8bbe 0x374e1428a229ba3) (w 0x37564e7869b1521 0x375e02c81050251 0x4dc36e83b906a1 0x1f9c1ba825d0026)))) (q (q (q (w 0xb9404f80a3014a 0x40468d4dd98ca2 0x10ac2a64ddb8356 0x8926eecdc90e3a) (w 0xf0c0d0804d0532 0x21f26efc1c716ae 0x20ea6f0c88516ae 0x94632782510ef2)) (q (w 0x16ba034c1bb00d1 0x11223bcc785101a 0x11dc06584d3013e 0x161440885ae8f0b) (w 0x26942a685491b92 0x14b424e83eb1082 0x210c503850d0a56 0x120624085ae901b))) (q (q (w 0x19bc6f1c3c30e01 0x94632682509bcb 0x379e442831f110d 0x37a64838bdd1149) (w 0x4ec2818cf30c39 0x28ec0ce86050e02 0x84a30ec651039a 0x84e1198237050a)) (q (w 0x28ee2da85c51781 0x244c6f5c5030c09 0x244a6f6c90d10ca 0x1dea69dc8851a76) (w 0x16bc40688090986 0x14ac296849d0b0a 0x20364218a070a1a 0x177468d8dc91199))))) (q (q (q (q (w 0x281c286852b0bd6 0xb8a6f7c6c91086 0x84c41d81eb0496 0x33043b587670b02) (w 0x1c6c0ee8067083a 0x41c6e484010e26 0x15241f6810501f6 0x18ea0eec49d134a)) (q (w 0x74010823303fa 0x106c494860f03ba 0x24ac4d2850d0a92 0x8cc0fe8b5683d7) (w 0x108c200801d0042 0x241c45282e503d6 0x3d4425877705e6 0x40408280fb020e))) (q (q (w 0x26942a483ed18ce 0x14ac296849d1082 0x1b244218a070a1a 0x2fa41eb823683d7) (w 0x1004125c01d0042 0x772171c3ed0846 0x3ec083800704a2 0x26942a483ed020a)) (q (w 0x37c61728b5683bb 0x772171c49d05c5 0x14b40f582e30496 0x1ddc3a282f30a56) (w 0x15244218a071096 0x1b2442089a50a1a 0x7ae633810501f6 0xdfc125c5971441)))) (q (q (q (w 0x210c503850d0a56 0x108c20042e38d92 0xfb408280fb03ba 0x77624e89a50a92) (w 0x379c5d6837d07cd 0xc7c48d4de78792 0x37cc5998de69be7 0x2fa411b81a5054a)) (q (w 0xb8c0ee801d0042 0x1d14179852b0a5a 0x210c503884b0eee 0x14346338101020e) (w 0x7ae0f586c91082 0x94460084bf0909 0xfac6e480070802 0x1e2a380fb020e))) (q (q (w 0xf5c4838df11149 0x2fa4080810701ea 0x8411b823303fa 0x1274003801d0eee) (w 0x212c3a28dd70a56 0x21243eb81eb0b0a 0x143429682f31082 0x9463648843140e)) (q (w 0x8dc15281a51bcd 0xb8e364884b0eee 0xb8c0d9831f1bd9 0x2fa40d285eb04a2) (w 0x1c1ff801d0042 0x210417981070202 0x7ac2c288490fae 0x165c42587451bae)))))) (q (q (q (q (q (w 0x1434295852d093a 0x9463648843140e 0x25744bf8deb10ed 0x1840d285eb151e) (w 0x346c261806700ba 0x1274128854d0252 0x14b42c2859707d6 0x212c3a2850d0a56)) (q (w 0x21044d28843140e 0x22c20f5c1eb0d92 0x30a2128c1c503a6 0x18044bf42e38ca2) (w 0x8cc62e82348c03 0x66c0b280c690ef 0x218407188c5013e 0x9746ec8d368337))) (q (q (w 0x5e40fa8139011a 0x1f9a462c30702e6 0x4dc07183750286 0x377c0ce8221043e) (w 0x22040e383c316ae 0x3d46ed889f0d86 0x319c08388d705ca 0x38e32881eb11ca)) (q (w 0x50e00e844f0801 0x4b40df81b501c5 0x152407d81050286 0x212c3a288db18ce) (w 0x14b424e8841134a 0x210c503850d0a56 0x328a071c1eb0d92 0x88427e813b026e)))) (q (q (q (w 0x2d5c6ef8861033a 0x117c30380630786 0x112c25d84bf0aee 0x1b1c6e48401090a) (w 0x23a446d85450a4a 0x14b424e88490fae 0x281c2c2850d0a56 0x227c0e386c91086)) (q (w 0x41407d80f51bb6 0x235c17280e30a8e 0x317632881eb020e 0x194417286c31189) (w 0xdd41df8b68918b 0x2184281819b118a 0x7446f812d0376 0x235c62e801707fe))) (q (q (w 0x212c3a280f5020e 0x143429585970a5a 0x71c3648843140e 0x19440f58ddb113e) (w 0x742278a8e802f 0x66e2a681290986 0x37bc2f5801d0259 0x14b4295884b0e8a)) (q (w 0x1b244218a070a1a 0x2cdc5ee88ec889f 0x113c47280171102 0x16140cd810711ae) (w 0x236c6ed889f01c6 0x2694425874511d2 0x14ac296849d1082 0x1b244218a070a1a))))) (q (q (q (q (w 0xc7c46b401783d6 0x16140cd40e3820e 0x14ac296849d1332 0x236407188c58a1a) (w 0x1d1447488db002e 0x26944218a071096 0x5e0f586c91082 0x38e26187131809)) (q (w 0x24120f5c2d307cd 0x301647788a117ba 0x1eb61b682530f59 0x301262ec6e705fd) (w 0x5c19d4c058e0e 0x4c4184ca38d8e 0x8d414680bc9a6f 0x20ec16d87810552))) (q (q (w 0x2140e084830b02 0x2f744c8428d8b5e 0x167466088b5122e 0x59c10981e5051a) (w 0x4b4211844d083a 0x1d140ee81430802 0x41c42587350eee 0x204438d83c90202)) (q (w 0x1c4c3b5875f1b92 0xfb407d87110e5e 0x41442089a50a92 0x14ac296849d18ce) (w 0x1b244218a070a1a 0x15dc301897e82cf 0x112c20e8cc1034a 0x166c0a18401025a)))) (q (w 0x14b42cb849d02ce 0x151429286c70a56 0x210c503884b0e8a 0xfb4633810501f6) (w 0x21044d2850d0a92 0x1678d92 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759799952514301659015063176339587286056964),(3,309073252166776763560103640762858303289454459520860164),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(11,6678478025947689443413),(17,515044718053547161499015979150),(30,12618969110134265028615),(52,653654103805690740181764718596),(72,1491011),(84,14027448510),(103,1531274456545288211),(104,15827675737901775372307),(106,8523368653936427344068),(110,136905574064343),(112,959367336615452819),(113,1947346557761475259192859433156612),(145,235847391821832),(158,16980386005),(160,1013430876397641885),(161,22972210321121080456060934),(163,118211795869897),(164,16980590685),(165,1544768760739938326),(176,15839584464),(177,120960709206217),(179,3914804666429892962077055295758340),(180,129756332302505),(186,8117414157133615939717),(200,9002984002601856114836),(201,972894631594893460),(203,1013428677374107793),(205,465552803077866943872030427539345605410838),(216,13893181616),(237,123708816883885),(239,139104932954300),(240,1139534415213011092),(244,1315075283132653572),(245,869299194304921745),(262,10846928735012546469897),(263,10847144907794660253702),(264,10847144912192706764806),(265,6004321182859828938078344638955526),(284,139104060498089),(292,69823804974946436332699782),(293,16980082781),(294,990909030104375444),(296,869283249305419806),(297,1806001728584532012),(300,1071976571437711533),(327,130870278536229392593764366),(330,120411020517526),(339,14905446628855839596585),(342,127008761110703),(369,16980041909),(374,1480779323962796200058799742124041),(375,1099002567986733203),(382,227799103071384261606997467148),(393,2109625640725028670359478737354774),(415,10404369016175280226331),(417,127007553233065),(422,16980582588),(423,1071986467646464175),(439,1053948428361834670),(440,1053948428361777309),(442,1053946228801650845),(452,16980025517),(456,9298023808193998979227),(457,1135012671898681500),(458,1135011022027219100),(459,170978085085234),(468,1053948428495978655),(473,8006697641899207491636),(477,128655679742124),(500,80273342496835),(505,108311694327940),(506,109411205955716),(507,116008275722372),(508,124804368744580),(512,22972247214609227875139588),(513,1459212463857246212),(518,8117540287063193264261),(524,954875284611965060),(534,12027664488512367419398),(535,12027736546106405347334),(540,972895730502393991),(543,9003002018649833898131),(545,963883583378350214),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(551,299613529878641482926800937026),(553,1121517267924459668),(557,972894630990479507),(573,1139547607808778304),(576,105181121531399714988720156),(578,15053020595190753755202),(580,112709740839044),(582,113809252466820),(584,120406322233476),(585,136903627808918),(594,130567973429475023482552332),(597,15973589168),(601,15839387824),(615,68010047279112320812572822),(627,262472305868950137102397882384),(657,981902380739747986),(660,240188780772717486580787871776),(663,134156258009284),(669,990910679573102740),(673,1396149973036736534),(680,995412079304810661),(684,1130522268155822230),(706,186923352809557),(745,1135030266232471708),(748,1013428677307343008),(768,8117540284311662321760),(774,123709353959560),(776,16980082875),(779,15839297700),(782,557139516014960345132813230230),(793,1099008066618630317),(794,131404995559591),(808,235),(809,1265541735216627743),(811,200118431744044),(822,215511728767022),(834,8818485025670910410912),(837,130855843766437),(846,1878068121400131634),(848,1022438075987951764),(869,106115489849489),(880,169880721203282),(881,129756265054383),(890,139104060407996),(891,1540284404713701407),(895,15973769406),(903,1265559329550417942),(904,1751936540138848260),(905,1769950938648330244),(906,1787965337157812228),(907,136905037201604),(908,15237379927543069720595),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(912,229254349103186),(913,1540287703248609299),(914,3514653),(915,3547445),(916,1860016886029533206),(917,178283314408939000453610389508),(918,3252489),(921,3481873),(922,3547409),(923,15384953880132746133523),(924,1751958533056086060),(925,1769972931565568044),(929,3514649),(930,3547417),(931,3219739),(934,3318043),(935,3350811),(936,3416349),(938,139104663568468),(939,3547421),(940,3383583),(941,3514655),(942,1139528917520589001),(944,3350817),(946,544759510679549850211432243333),(948,3186983),(951,1949923),(953,3481897),(954,9261364524271848161428),(955,3547433),(956,2515281263158786803703400460992540),(957,14352044320389790793794),(958,1783483730447679532),(959,14499618272979467206722),(960,1819512527466643500),(961,1842030525603495980),(962,38219645829515324900525405569062936712),(964,12101532530700077006889),(967,1013427027637182621),(968,14942340130748496445506),(969,128452353245149422426816524),(971,2531609),(972,3449141),(975,51509735027119074808543427315323944964),(976,391858252255854614),(980,3547447),(982,307041168638452088749129302044),(984,3350845),(985,32038895686789422668677150),(986,3350847),(987,1013430876733325513),(989,16980336853),(991,3547457),(992,3219821),(994,3252549),(997,2150187984958800258232302042628102),(998,3318087),(999,16711852233),(1001,12581147876616525348872),(1002,3481929),(1003,3514697),(1005,1134992872366907445),(1006,3285329),(1007,14610298737421724516418),(1008,2990417),(1009,3318109),(1010,80273342496875),(1011,756685010740740136),(1012,900800198816596040),(1013,17613609726801645310645872814238875652),(1015,954843394345042004),(1016,864771401797632064),(1018,2810165),(1019,12581242475300793319484),(1021,3514709),(1023,134155922342052),(1026,11474370266987869519910),(1030,62642384582627319371169080459747622916),(1031,1134987379439861884),(1035,963850593599782998),(1038,819735405523927094),(1040,1035908187637710950),(1041,1008886589873487968),(1042,2072764),(1044,123709555335328),(1048,810728206269186100),(1049,139101979844796),(1050,7674638256168252850309),(1051,657604719426961424),(1052,6247244621162532862840330510188548),(1053,1860053722890649650),(1054,6247244621162532862840330510475270),(1055,1013430876867518665),(1058,2793757),(1062,1117012568181407864),(1063,1013428676904157317),(1064,3416445),(1065,11437373174605322534943),(1066,27917549576),(1068,127006882062505),(1076,13960339632),(1077,3136315825087490465842),(1083,732948758678933967724783665156),(1087,118211795820679),(1092,16980123831),(1093,76472675594872015193186460),(1102,118211795820692),(1108,711649014467035166),(1117,954875284611965093),(1118,1139547609687818408),(1119,9335178529859219923118),(1120,15237433991081509568534),(1121,15973753037),(1122,846853755896521462183161774102),(1123,12102005421855090458632),(1124,139103322087600),(1125,74960817064825511073480744),(1126,123314344747336099095494722),(1127,8634058124478226407589),(1128,1035937876733272169),(1129,4464580486932766097461),(1134,544992733543440434),(1146,8486403092793753395252),(1156,950367285595668612),(1157,15839584432),(1167,1139516271324741790),(1174,9150598491436738052256),(1178,983027757818548728225922727940),(1180,122407650373614628820762655),(1182,123709823844559),(1184,7379517371482253041727),(1185,2072669),(1186,3210026235790281318431),(1188,544992735355494422),(1189,127006345134249),(1191,1116972980930379896),(1193,15503646889),(1205,981901280825409620),(1211,981902380337037398),(1216,1008926177124515936),(1223,1139540462392541341),(1226,12618036868861838114889),(1227,12618036870511105556559),(1228,1540282755446382614),(1229,128655814025388),(1230,1265563178176659478),(1231,3468379737510031573000),(1232,436896997308620808),(1233,169328817659957),(1234,3383639),(1235,12654934849062871531528),(1236,3383607),(1237,2547993),(1238,1265545583842967574),(1239,279253417023766550),(1240,76473266007791357574488214),(1241,153937466810400),(1242,1949907),(1243,28789964822),(1244,129756332138641),(1245,2810137),(1246,1265563178176757782),(1247,1540282755446104086),(1248,11437373172956055117855),(1249,139104932954332),(1250,139102180974737),(1251,186923151450197),(1252,16711868617),(1253,1013428127551529110),(1254,7969952822025367494789),(1255,1387144422915194909),(1256,1387154319325175837),(1257,126456656355462),(1258,8707854093673298853940),(1259,130304208502836),(1260,130306355986516),(1261,134702322122872),(1262,9297884160865784561694),(1263,8006751685094735937600),(1264,139104597278908),(1265,3468402264857574424644),(1266,9150310206077084893214),(1267,1040450275608510671),(1268,11400380605617169367072),(1269,16980345045),(1270,626473226745202337639444160548),(1271,139102986404021),(1272,16980394180),(1273,188571949088836),(1274,16980582616),(1275,16711876821),(1276,118761685950614),(1277,7969804170244597121076),(1278,16778797215),(1279,12654934865557425012774),(1280,2548021),(1281,423386199433150486),(1282,16779108542),(1283,3416405),(1284,12581116359116990316576),(1285,1139534415213011140),(1286,229251731570724),(1287,227806659927749087301925576716),(1288,73752777004220180550230217),(1289,139104597409980),(1290,972895730502197383),(1291,12986944727088527310875),(1292,7969952819276588228756),(1293,1013430876934578336),(1294,169328482099236),(1295,136905640345652),(1296,16980345020),(1297,262470492037476332793191841836),(1298,131407344517292),(1299,16040542380),(1300,9335178535360133603504),(1301,1103491867922202676),(1302,968384434159108228),(1303,15839133871),(1304,120411020517511),(1305,1139548161053532221),(1306,1103500670391599254),(1307,3088693),(1308,9003024538847128756372),(1309,8302030241949530955840),(1310,3800443658184346378295),(1311,423388948346871863),(1312,1053947328648847525),(1313,3416373),(1314,139103322087612),(1315,139101979771037),(1316,154485410668594),(1317,886458763938104537795170590758),(1318,3136315825087020679204),(1319,7563957791726800871560),(1320,207264116547666),(1321,3383655),(1322,1139534415280079053),(1323,1878047778421571637),(1324,139103322153148),(1325,120960977617050),(1326,1139548159779184797),(1327,1126020867819806867),(1328,15237506058024618049606),(1329,139102180974761),(1330,3121461),(1331,138003206561927),(1332,134155586904269),(1333,954868682508214356),(1334,124259109773476),(1335,9003029041897000100018),(1336,169330361204789),(1337,1892578),(1338,2072814),(1339,3813571725788028250200155760373684982306095108),(1340,886458763716739078921877053478),(1341,1139539361270243502),(1342,1139531116677685405),(1343,139103389196452),(1344,1396149973036736550),(1345,1139539361270186141),(1346,2150158270771006118234128973406212),(1347,108202919607636519910301769),(1348,9224471039422762541239),(1349,3514711),(1350,1400667318371532822),(1351,262470492037476336092465086468),(1352,1531277205324840989),(1353,864791192402665526),(1354,2040024),(1355,134155586871492),(1356,869299193499615293),(1357,262468981064678267941168398340),(1358,15503999183),(1359,16846364888),(1360,15973613741),(1361,16711868629),(1362,16845750444),(1363,26297162157928486757777430),(1364,130855776870576),(1365,69521204589670402503540870),(1366,29058400264),(1367,186923151433779),(1368,1697907642758242340),(1369,15973351505),(1370,7010605009111549714582),(1371,1261030437799772177),(1372,32947139699609123953328172),(1373,8634116660276118233255),(1374,66497856896837421320347788),(1375,12101532526851584983081),(1376,18791800840),(1377,990912328638914717),(1378,139104597328036),(1379,900812295524917382),(1380,180871810433032),(1381,100067639189659),(1382,71333560125763489279221905),(1383,180875367694404),(1384,92368641007625),(1385,139103388934308),(1386,105563586043937),(1387,2793753),(1388,123709823844557),(1389,16980025501),(1390,1135044007576961088),(1391,31433842382079912250097672),(1392,123708548423849),(1393,391859901523484704),(1394,22884384790),(1395,414377900465455126),(1396,154487558414418),(1397,9335065932722111774748),(1398,963849490866184201),(1399,1531332181376016466),(1400,1261038134985228295),(1401,9224227824150620070042),(1402,1396151622304055327),(1403,16980492478),(1404,1396220891536605206),(1405,1121513960731312182),(1406,819741999438938135),(1407,154484940881956),(1408,1396146124611698710),(1409,12101951365465422479368),(1410,124259109470341),(1411,137454926880927),(1412,62870636653085369849487502),(1413,10367484533577982648346),(1414,900806792731754519),(1415,7674624745369370738828),(1416,139103388999853),(1417,990910679572783237),(1418,414377899525931030),(1419,153937466810376),(1420,1071985368134574225),(1421,139104597016740),(1422,1099002567986733211),(1423,15973441695),(1424,113260906021007),(1425,7084252354570109820981),(1426,2007278),(1427,118761685926023),(1428,9002984003701568995476),(1429,19931594760),(1430,10920940906132697063462),(1431,13208364209916567248966),(1432,124825649627337670324174870),(1433,1531292598621872157),(1434,62870636662092569238446216),(1435,1531292598487629853),(1436,15503769766),(1437,120411020517574),(1438,9150553435095270719608),(1439,16778797239),(1440,423388948346871830),(1441,109960826789897),(1442,3394583760613008392200),(1443,123709555343453),(1444,130857387352239),(1445,995397782700515474),(1446,3394592769464886411286),(1447,3800443658184346378262),(1448,810740302977540228),(1449,1013430327178428573),(1450,71937838568131166416920721),(1451,824256599485046934),(1452,130856984846512),(1453,75564874335441879278280861),(1454,123709488275606),(1455,66497856896837421320347796),(1456,1035937873579024425),(1457,1396149973036736543),(1458,1035945576267300947),(1459,108202919607636519171989542),(1460,7010550965916021211281),(1461,5030552625516973389041000359534712),(1462,129757473218736),(1463,16778125375),(1464,9003029036947452944562),(1465,8301827554674377588872),(1466,130857588760753),(1467,6494006103054195196039),(1468,134155586871497),(1469,1139539361538744494),(1470,15973802182),(1471,123709823819977),(1472,1556652),(1473,2048063),(1474,1387177409069375541),(1475,170432557146134),(1476,9297978755151536250903),(1477,1130537662727880868),(1478,1139540462862368932),(1479,128654538801311),(1480,11437373174605322436639),(1481,414377899525931016),(1482,436895897662758920),(1483,2150190453584585897409895756611588),(1484,2072766),(1485,1053948428160475281),(1486,1787965339640979460),(1487,9224218816401206665373),(1488,15503909065),(1489,2048111),(1490,2072637),(1491,1396149973036482579),(1492,170428463505427),(1493,1116998822607650870),(1494,106115690315806),(1495,153933775626259),(1496,103374594950228149008785430),(1497,3394583749619435700255),(1498,16980123807),(1499,887303695062114436),(1500,108202698242201285109932073),(1501,136903627808903),(1502,972895731106570441),(1503,972891332455989384),(1504,981897982156210240),(1505,11437229051169969717255),(1506,62871559003799854209179781),(1507,869298093987987615),(1508,14647975838707683164191),(1509,1261048030589878294),(1510,1396149973036711967),(1511,869298093987987519),(1512,9150553421901131186296),(1513,864791189852258327),(1514,136905573982409),(1515,869298093987979421),(1516,32038895664264827462058000),(1517,118211795820694),(1518,16980041887),(1519,2072807),(1520,1139542110049312935),(1521,153936527171606),(1522,169331434889252),(1523,13208337187768711176199),(1524,153934379614213),(1525,869298644079050780),(1526,25300303880),(1527,207260089499656),(1528,544992731664138248),(1529,16778715295),(1530,15503851696),(1531,1139539361538752701),(1532,1892542),(1533,127008761372873),(1534,1135012121739755550),(1535,9003002018100078477460),(1536,12101532530700077023273),(1537,99135754568059523376398344),(1538,6641372837828102619166),(1539,153936527171616),(1540,12101532540045925842961),(1541,93693780387184392930508809),(1542,76170185763930494244798588),(1543,3837138962656105070600),(1544,262472306053458110236139733022),(1545,138551350992993),(1546,1135044558003863582),(1547,869294795519344656),(1548,1396146124410372127),(1549,2072783),(1550,7637744768021773295756),(1551,70730204196258027646017668),(1552,106115489849501),(1553,972888033719287889),(1554,118761685950662),(1555,12618036865013211799574),(1556,139103925887157),(1557,118211795796118),(1558,108202698242201285109817351),(1559,9335169515514481582200),(1560,15705055404),(1561,89464348038150891455676424),(1562,869299194304913553),(1563,959376134184804486),(1564,614066016483056349791782363168),(1565,8523368657784785150088),(1566,1117012568382709880),(1567,8633891475346074869905),(1568,139103925870751),(1569,120410953269398),(1570,118210788769939),(1571,138004683088038),(1572,1892518),(1573,231),(1574,2941239),(1575,11745460383),(1576,1053946228801527965),(1577,2287643984012358369288),(1578,995342251456725000),(1579,229253879316548),(1580,2398324448454615752712),(1581,1396163716931960851),(1582,1387177410948407332),(1583,128655813984433),(1584,118211594076231),(1585,118211593429015),(1586,9297978721614351212598),(1587,4464580491881843695638),(1588,9002857887516692086932),(1589,16980123821),(1590,972891882211819653),(1591,73752444949314404689027219),(1592,1040450275608019076),(1593,2941209),(1594,16778772655),(1595,16980287693),(1596,76472380410940788137238660),(1597,7674633752569565028492),(1598,16778649759),(1599,53198639737299335484866695),(1600,963857187447693335),(1601,72241804197143180798927044),(1602,1396151622304153631),(1603,69520282076803788751044742),(1604,11437445232199360462895),(1605,421967749342159459622661963987299036446724),(1606,13208337187768711651407),(1607,129757875929264),(1608,13208945174268498165798),(1609,1076486768202145926),(1610,15503999174),(1611,62265583384414002768642182),(1612,16980590812),(1613,16980345051),(1614,14020088505352483135548),(1615,128658364178609),(1616,13960323248),(1617,7084306395569299578965),(1618,972894631594852500),(1619,137454457176239),(1620,15975272215088604815391),(1621,16980123829),(1622,123708816752797),(1623,1116985074954018856),(1624,62870636653085369849487496),(1625,9003002020299101733012),(1626,134155586674861),(1627,134156258173092),(1628,136905037242564),(1629,1134999471584190504),(1630,1013428677710028960),(1631,1556591),(1632,56826646987983072070380302455825514500),(1633,12654961887705280823366),(1634,16711950549),(1635,12752134319),(1636,1040451924943102153),(1637,123709555286176),(1638,123709488177312),(1639,1067469673342738564),(1640,1540278906820018231),(1641,9003074081739215569064),(1642,3088695),(1643,1126034062765080754),(1644,1126036811544150194),(1645,436895897662758934),(1646,1892550),(1647,9003002018649834406021),(1648,9187469459386929922181),(1649,1540281106178916383),(1650,1013430876934234269),(1651,1013416031648350367),(1652,22817710147),(1653,153938137980950),(1654,15973802174),(1655,187470759501874),(1656,1531277205324726301),(1657,8634089656273023344775),(1658,1556655),(1659,1139541563313414316),(1660,855780147206545558),(1661,16980385949),(1662,1860038328989499447),(1663,76473782561669116780339374),(1664,153933708501014),(1665,23019331688),(1666,123709823836361),(1667,9003029034199143522468),(1668,279253417023766559),(1669,123709823385745),(1670,13909236889828251287559),(1671,127008761307337),(1672,2048231),(1673,1400671166997897238),(1674,169328817692725),(1675,18858582120),(1676,2072796),(1677,66527433064470),(1678,1695934),(1679,35737819324447),(1680,8818611126460476784800),(1681,1099008066618630325),(1682,16980590780),(1683,8043649714781443809426),(1684,1071974922103275670),(1685,3800466176181677662239),(1686,1261043631872196616),(1687,139102986444957),(1688,1261048029985816593),(1689,206716306792489),(1690,16980541660),(1691,579421832443704357600170639412),(1692,1261055728781877256),(1693,9334872255941459755036),(1694,16979976351),(1695,127008694149296),(1696,153934379614225),(1697,153933574184968),(1698,139104597156028),(1699,1531292599292977237),(1700,8302025742199268384928),(1701,2072639),(1702,1319590975911280644),(1703,4464580470438883541014),(1704,19948899517284195091136516),(1705,19932323944),(1706,123709554950289),(1707,13208724497886757011494),(1708,139103322153161),(1709,1013430876733251744),(1710,206716307038249),(1711,130854098534454),(1712,136905574064329),(1713,423386199433338912),(1714,262470492037476332790507159556),(1715,7121298999746992775313),(1716,13208364209916566986790),(1717,113945317250806005604073494),(1718,20871848040),(1719,118761685704851),(1720,16980246704),(1721,626471413061271037147977580700),(1722,65289927286993155009855620),(1723,1067459227310989472),(1724,129755526832261),(1725,423386199433150495),(1726,423386199433420831),(1727,864795044384989340),(1728,1040455773166313607),(1729,119687567288493311217205314),(1730,1126030764431302828),(1731,17614096571487847391846150224063021060),(1732,1022421581635739802),(1733,1396163717401862197),(1734,8265123243004034785401),(1735,8153924799175701635094),(1736,170977615298596),(1737,11437445230550093045801),(1738,8707818078075520057476),(1739,153933708402696),(1740,11437445230550092947487),(1741,1261024939570503688),(1742,186930197921877),(1743,75264118746180303827091656),(1744,89464348038150891925479432),(1745,235847324770326),(1746,2150170654704944627616125928456236),(1747,954875284611965077),(1748,74961702841849758124081297),(1749,1013427028106674333),(1750,1697904892972613687),(1751,4219246329085289787507094672441476),(1752,2150190453584401461496005454520324),(1753,1949759),(1754,10920940906132697063460),(1755,1035941177416278183),(1756,1387199398966370354),(1757,15237474523479968129046),(1758,1328598175166021636),(1759,169335864131637),(1760,1035941177416278159),(1761,1387141674538803236),(1762,1837514832556367876),(1763,3991977687542609296293890848450006720660520964),(1764,1842020080779714564),(1765,990910679573217413),(1766,17614238568165740802326436309092384812),(1767,103374594995273491332653087),(1768,1531274456545697797),(1769,2150158270771006118241827769647143),(1770,102770058298488782395449373),(1771,153937466695687),(1773,544992735355478047),(1774,1012738319093439253098075930628),(1775,569520426900938313425690534038),(1776,53803323994527478711566364),(1777,15973408927),(1778,15503646879),(1780,1139516263136411678),(1781,1013430875927609489),(1785,1135013221117165622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c0d98deb10c5 0x24141d783e7070a 0x23bc45088fd11ee 0x120c2d741dd834a) (w 0x1eac3d787390fc6 0xb6c0ab826306da 0xf240ee82fb05fe 0x1872146c2a50b2e)) (q (w 0x23f447b8883075e 0x319c07a88ef1142 0xa345998c5d0b2e 0x841198237050a) (w 0x14ac296849d07fe 0x328c0b3805d17d2 0x143463381070202 0x212c39387770e8a))) (q (q (w 0x5c3648843140e 0x2404003819a82cf 0x1e1f58dd7134a 0x193c32682dd1075) (w 0x153409488c50286 0x69430084848337 0x15dc09684d9097e 0x100422580671802)) (q (w 0x151407d85471b92 0x1c0cd83eb1bae 0x16146eb89a50a4a 0x14b424e83eb0b2e) (w 0x212c3a2850d0a56 0x1f5c4208843140e 0x1b1c00b86c91092 0xe045c0400782ce)))) (q (q (q (w 0x34da146cc210337 0x23c22c0c00d0022 0x187444143d787ae 0xf5c0ee83af1666) (w 0x23f447788a111ee 0x59c5f48181162e 0x3d41ff852b0b2e 0x8dc15287450252)) (q (w 0x281c286852d0042 0x1b2442587771086 0x776003805d002e 0x131c3b5862b0425) (w 0x8dc1428a230e76 0xebc18e42138466 0xcec1098917116a 0xb5c34c82db04c6))) (q (q (w 0x7f40ee82fb05fe 0x3d42a38233046e 0x4a40c0849d0042 0x14ac2968585162e) (w 0xc000805d17d2 0x1d142868167000e 0x281c42587270eee 0x1b244208a531086)) (q (w 0x1212001c6c7002e 0x3ec6e48401083a 0x4b2003c3ed020a 0x16840b3c1430be6) (w 0x4141f6852b0a5a 0x1434633854901f6 0x210c503884b0e8a 0x6063648841134a))))) (q (q (q (q (w 0x24120eecbdd066d 0x77445a42138e0a 0x14ac22785a31322 0xc0c085df19d2) (w 0x1b244218a070a1a 0x1a2001c6c7002e 0x7344964017807e 0x328c4628101113e)) (q (w 0x1d142a2852511ca 0x236c42089a51096 0xc295859711d2 0x1b244218a070a1a) (w 0x4140b340698d8e 0x113c633854901f6 0x14ac296849d00d2 0x269400188db11d2))) (q (q (w 0x210c4208745140e 0x1a628686c91096 0x59e4868bdd1155 0x180a0c0c50108e5) (w 0xedc0e6861d0aee 0xa1668c890483bb 0xf5e1ff841d1ac9 0x165c68c87071321)) (q (w 0x1b244218a070a56 0x1abc18e444f8a1a 0x1d7e110863a8c03 0x21b23b5c1d11a15) (w 0x193441d47ab9a16 0xd7417f47af8c9e 0x99411b47e383ca 0x9963288cf6846f)))) (q (q (q (w 0x1f7a1ddc6510775 0xc72610c5a90b36 0x196430b4c5d8776 0x2bae57589269947) (w 0x120267bc35b1b85 0x1274200448188fe 0x186a69bc52b0a5a 0x24c26e1c6bb0dda)) (q (w 0x1341124dd99a32 0xd4c6df8b8c809b 0xf5a5c6c6591442 0x28921ebc3fd084a) (w 0x9d45c08a750682 0x19443698d251946 0x244c5ee88b0884b 0x36fe0e3892c944b))) (q (q (w 0xbfa5a8c02d16a1 0x3426f3c1e506ce 0x171c4be40d18212 0x18c26f5c6f3112a) (w 0x165c1424ded840a 0x170c60d85809bdf 0x194447e82850b66 0x19446148916850b)) (q (w 0x30a626886868b03 0x37c6477888911e1 0x22826fac6a70c25 0x19f453a4df797ba) (w 0x4260848ba69bf3 0x7f41028c491315 0x37ee3078612974f 0x9724cdc6511335)))))) (q (q (q (q (q (w 0x19444d8425d8ca2 0xea632883a89363 0xdd2541c6511505 0x19441b743758ca2) (w 0xdc6328837086df 0x2dea520c6511481 0x194453d4b7b8ca2 0x2e3e3288b8e94f7)) (q (w 0x2e6a006c6510019 0x19440084b9b8ca2 0x4e32880128023 0x2dd2620c6511881) (w 0x194445f4b758ca2 0x30c63288c30917f 0x317a628c65118a1 0x194458c4c5f8ca2))) (q (q (w 0x327e3288c9e9633 0x33fa60fc651183d 0x194461f4cff8ca2 0x33ce3288cf2987f) (w 0x3612467c651119d 0x194455d4d858ca2 0x19463288bf69577 0x20ea001c2290005)) (q (w 0x1c144c8483b85be 0x37f62618c1097ef 0x20ea6ffc3b717f1 0x3441846d18da2) (w 0x38061ce87809077 0x380e51183a11821 0x2072702cdf11209 0x203a703c00d0026)))) (q (q (q (w 0x33cc0068e098026 0x2082679c4f509d6 0x382e00680130022 0x1b226aac1d51aa9) (w 0x281c59b4a5194a2 0x343616c8d0c9c1b 0x94444981cd10f9 0x2f5c33b83709c1f)) (q (w 0x38461db82cf0e02 0x20ea709c65d1335 0x185241dc0130022 0x385e0f68e158cba) (w 0x7b470cc65d0c2d 0x29462868a509c37 0x1f9a70ec3bb1701 0x2e3a3f3c00d0026))) (q (q (w 0xf1467a4e1f98fa 0x972711ca7b1c43 0xc840344e25878a 0x340088e089c4f) (w 0x38a61b288809c13 0x33e242ec1bb10b9 0xf146534cf9878a 0x38ae2dd8980994f)) (q (w 0x29424f7ce2313dd 0xcac4834e238bd2 0x14346818cd09c5b 0x1c1c0348e2d1c5f) (w 0x2442bf8c110986 0x38b2718ca510b52 0x2312719c0691bb6 0x38d63a28a07134a))))) (q (q (q (q (w 0x1b2442588431082 0x2447198e378216 0x127462b4e319c62 0x130c36487791086) (w 0x1434718891b1c5e 0x38c60488a510afe 0x346c26181a71821 0x16ac48d8e2f020e)) (q (w 0x29442bf8e310b5a 0x250c5284e318122 0x38c67118e311c67 0x241a71cc707124d) (w 0x389c7184e3b8e0e 0x38f638388a49c63 0x304271fc7070fe1 0x15fc2d185a91c6e))) (q (q (w 0x38de71784c314a2 0x38c452888f31bde 0x390605180c49bdf 0x74c4508ddb11e1) (w 0x1514292892d038e 0x388c47e85970d8e 0x38c452885ad1106 0xf0435d8cfe9c87)) (q (w 0x390c48286d30dfa 0x165c7188def11de 0x4044624def94a2 0x16a42d1857f1822) (w 0x18ac10c897c9c63 0xbe416b869916ae 0x3d4192892706c2 0x131c2f1854d1162)))) (q (q (q (w 0x26945298e310986 0x244c3a28727140e 0x38dc42588431082 0x24fc6f7850d0d92) (w 0x29442d1800311ca 0x39161b48e029c87 0x972723c85912f9 0x91c724c2bb058a)) (q (w 0x42419f80d09c97 0xbec29680210e2a 0x21242868d0d05b2 0x281c42587270f52) (w 0x2312084c74f1086 0x404680433f820e 0x388c71989848e9f 0x12742964e239c86))) (q (q (w 0x390e2bf8c111c67 0x120440881091015 0x281c286857f1c86 0x77448341099086) (w 0x22920eec8a3110a 0x24b4405c1c703a6 0x1b1c2a285251c9b 0x393e5288e230b2e)) (q (w 0x7747278325110d 0x21044d2854d01ea 0x1b1c28685450a4a 0x304426180690b2e) (w 0x179c528857f0b52 0x77638386c91c46 0x7741f586e711a5 0xdb20eecdef14a2))))))) (q (q (q (q (q (q (w 0x70416d80bd04c6 0xbec17f87b10ec2 0x8400f8811025a 0x12fc2648481003a) (w 0x1cd45038e430a5a 0x212c42187450e4e 0x294428686c9101a 0x2f671185e71bde)) (q (w 0x1da439c8211051d 0x18ac1e883cb06ba 0x1324263880905b6 0xbec5f282ff0986) (w 0x43bc85af025a 0x203424e801d0042 0x294c674852d017a 0x21043a28727140e))) (q (q (w 0x774364884b1086 0x29442bf80030a1a 0x671185e71bde 0x210c42089491c69) (w 0x436481011096 0x2cfc0e688a28003 0x179c4ee86d31bd2 0x2f744c540bd925a)) (q (w 0x1c040eb866f122a 0x2cc1ec8399125a 0x9a441c80830556 0x1cc43a4813502b2) (w 0x1a64010862b0e2a 0x273c0da8d1505fe 0x3ec05e83c906be 0x130c263854d020a)))) (q (q (q (w 0x294c674852d1822 0x1c9c3ab8a07134a 0x212c42188410f7e 0x14342a285250d92) (w 0x179c2bf85970d8e 0x16b46f781511c46 0x20e52880010b56 0x56608081a71a35)) (q (w 0x38da000c0010106 0x20e00083090122 0x4242f18e330ef1 0x179c528857f0106) (w 0xc24048850d1c46 0x43648843140e 0x3446a840839bde 0x14b4010815506ce))) (q (q (w 0x281c0418a1d05f2 0x212c42188490e4e 0x1b2468682d90122 0x14346f780010612) (w 0x972000ca510006 0x38b2041c3bf0772 0xc9447840d19c4e 0x34603480d111de)) (q (w 0x246a084c1430259 0x50e19288851a5e 0x4b40aac1bd10cd 0x248423c805700ee) (w 0xfec1eb841b0286 0x2694674852d0a92 0x210407d8745140e 0x1b24633884b1086))))) (q (q (q (q (w 0x165c2cc85a30b4a 0x1a4000850d14a2 0x149436385450aea 0x319a0a1c70b0bce) (w 0x40a181c1820e 0x77626886f88287 0x16ec5e042118892 0x9a60108d3684c7)) (q (w 0x1a3a147ce490361 0x4400a436d8cee 0x1bd21e8c00d0026 0x704068448184ea) (w 0x36fc45140d18002 0x131e2a288850202 0x746fc8a771229 0x1bcc296812d14f6))) (q (q (w 0x1afc2d5859d036a 0x165c48d86d31a76 0x14342a4804307da 0x15fe0808c048993) (w 0x1c1c28684c90a55 0x212c3a28c671c4e 0x21044d28843140e 0x4633857f0d92)) (q (w 0x40e080d10286 0x1326142890481a3 0x15fe4728325124d 0x6ec439459d8006) (w 0x11e402b8077025a 0x391a2d7c52d07f6 0x16742d789590846 0x281c4d285490836)))) (q (q (q (w 0x210c42089130e8a 0x15d436481c11096 0x1b1c28685450a4a 0x50c00188e50002) (w 0x14b413482fa8287 0x228c5d6861c8b3b 0x221a2d7c907110a 0x14942d783251c9a)) (q (w 0xc9448645af8a8a 0x3ec1eb85af1242 0x1b1c59b859b0202 0x14b4295859707da) (w 0x3d43648843140e 0x1a4286800118ce 0x40405e45af8286 0x14ac2cb85af0a8a))) (q (q (w 0x14943648843140e 0x463386c70a1a 0x340c2a440bd8286 0x704000850d017a) (w 0x1b1c26340bd8002 0x4260da8108898f 0x212c3a28525098e 0x26942a4804319d2)) (q (w 0x14ac24e85971082 0x210c503850d0a5a 0x131e63380fb0d92 0x33cc5ab823f08ed) (w 0x33a42ce896105ae 0x262a2d7c52d07f6 0x4ec2d7842310b2 0x22e40e383c3033a)))))) (q (q (q (q (q (w 0x16be286841b1136 0x7f410c862d1165 0xeec132831d0cd6 0x1674333869905ae) (w 0x22ca132cce914a6 0x26c4132842310b2 0x1a42d78bdd10fa 0x106c425872701ea)) (q (w 0x26942a487070086 0x143429585971082 0x4043648843140e 0x2f42638c6701f6) (w 0x42400080d10286 0x14ac296849d01f6 0x281c674884b0e8a 0x26942a480431086))) (q (q (w 0x319c28686c91082 0x40e08001017a 0x19bc16286888003 0x2f613482fe80d3) (w 0x381a068c0110fcd 0xd746a841098022 0xe9c12e41438042 0x83e145820e84cb)) (q (w 0x2d62134c3ff08b9 0x9921d3c2cf1906 0x275c3444265875a 0x131e1ff8d86875b) (w 0x167608781151045 0x9722d7c4ef0c09 0x152230ec083156a 0x37d2398c423134e)))) (q (q (q (w 0x1cd664c86590d76 0xf9a3a4c26703d1 0x389c48b476198be 0x16062c089908ed3) (w 0x1da600087691201 0x376c01e801d01c5 0xb84385852d0252 0x1d14503869d134a)) (q (w 0x21040838e2f0f52 0x1b24495884b1086 0x120c327850d0656 0xc47489470c9a) (w 0x7043b480011202 0x1ebc420403d8ed2 0x2071c2d90d92 0xdac3fb41c1889e))) (q (q (w 0x24aa227cb370b5a 0x38c48b83250382 0xc00088e9007a 0x43c4a740018a1a) (w 0x92431d4003822a 0x38e6de820c807b 0x2b4a0e0c49d0ef1 0x19cc31c420d83da)) (q (w 0x120e2da884c8493 0x181c3018cad09de 0x9745528b9e8ed3 0x329c33e8c468ef3) (w 0x7443b447b1842e 0x1fde56b89b28fcf 0x2a92404c50d0a5a 0xb3443c480d9542))))) (q (q (q (q (w 0x21664ff8cd09023 0x6d44a4cae5166d 0x2cdc0da87f6934f 0x26c644c87f78a1a) (w 0x1a324ffc5070c11 0x6d45734a518cf2 0x2a2c4624a779132 0x1e9c503874315cb)) (q (w 0x199c12e4b9f8f46 0x4a400b8cd097cb 0x41c3a18a8b024e 0x18540198cce802f) (w 0x82c1894c058c32 0x1e9c5d443138856 0x2b9a00bc71d002e 0x27f4450471d8b46))) (q (q (w 0xaec5528d1098cf 0x14043378b591542 0x333e09d884c994f 0x1c042da86751099) (w 0x33fa681c92d195a 0x1f5422f4d0d853e 0x19ac6618c269a77 0x183c37c88ff11ea)) (q (w 0x330e22586a70c16 0x2e3a6c3c5c719c9 0xc8448c4c4f989e 0x1cf26dec32f0002) (w 0x183c6024ddb9b76 0x37be4af84231312 0x7f420d8b391311 0x26946298cd1184e)))) (q (q (q (w 0x4ac45b873d073e 0x1da40dd8063038e 0x257c2bb87e710f2 0x260c28685450a4a) (w 0x37d600089b1020e 0xa3a241c5c50905 0x24b46818483077a 0xabc3c0428f838e)) (q (w 0x82416f87330182 0x32143a0801d003e 0x2e7c4d9801715ea 0x1cb43f684e31012) (w 0x24e4610877f090a 0xc24048850d0bc6 0x16a41cf81ab020e 0x2d6200bcd7d0b36))) (q (q (w 0x2b9a00fc6770576 0x24b40e88879002e 0x260c28685450a4a 0x26c445b81ab020e) (w 0x101c30b4017925e 0x165c57340c18cb6 0x6ac1cf8313002e 0x329c4c4828f116e)) (q (w 0x14944d88df50896 0x260c114850d0a8a 0x4083832b125e 0xc1c173825c802f) (w 0x37e43078a7b15a6 0x108c0f789891bde 0x297444c81b515c6 0x260c292895f0da6)))))))) (q (q (q (q (q (q (q (w 0x3492271c99313b6 0x1b4c00f872d94f6 0x5c4c984e30eff 0x36f44c1832b125e) (w 0xcac49740178002 0x3922271c0010e12 0xfec66d47ed877a 0x7bc56d8ca31132)) (q (w 0x5c2718993020e 0x5e19780011b7a 0x319a271c1b315cd 0x269c44149b18bbe) (w 0x218c031845e93b7 0x165c3028d0b09b2 0x41c61388030faa 0xd8c3cf48038a1a))) (q (q (w 0x19541cc86e90626 0xffc70d87171702 0x281c479852707f6 0x2e1c661880110a2) (w 0x23dc61388070f52 0x23f435a86cd0ae2 0x143419888f10e12 0xca44778107120a)) (q (w 0xc4e00b80011206 0x744095806310c5 0x200c1894363834a 0x309c403874506c6) (w 0x41c4ed88ff11ea 0x1b342b888f70a1a 0x23f419488ef0d6a 0x241419888f10e12)))) (q (q (q (w 0x312c00b80011206 0x97455d82488627 0xa162f382848f3f 0x200e00b83130dbe) (w 0x2a0c72486770759 0x10921d6c6df06f2 0xeb44418cdb07f6 0x200c47e86d31a4a)) (q (w 0xc4c19488ef020e 0x5e00b80011206 0xc4e2d985c31075 0x11221d6c0570251) (w 0x200e23c847d0996 0x276e0838b9f1b15 0x11da52ec1bb10f1 0x13d44264abb880e))) (q (q (w 0x1d0c3fd88c495b7 0x23163ca879d134a 0x38c25c3c1071346 0x4544074c678986) (w 0xfec62b4ca7821e 0x16a42cd8a2298af 0x336e14587b29987 0x1a32681cd8b061e)) (q (w 0x37be33a8dbd8cba 0x26221dfc3bf0639 0x1cf44d28c2712a6 0x1f9c43c81bb024e) (w 0x15dc28689a71132 0x1f9e29285450896 0x1b6433a81db1099 0x2e0437e8701058a))))) (q (q (q (q (w 0x1f9c08088b70786 0x260c2258df51232 0x178c54741db8002 0xbfc17c8021137e) (w 0x166c5218a57134a 0x2b9c39f873d0b52 0xa3c45b81ab024e 0x151429289a71132)) (q (w 0x260c1b0894d0a1a 0x19545b647e792be 0x1b3c162844f12a7 0xa3c37e8b811132) (w 0x40448c88b70786 0x76c4af87e7020e 0x5c28685450a4a 0x24bc4c980011306))) (q (q (w 0x264c49787090002 0x13ec30441db8002 0x1f9e0d488788d9f 0x165c3378a3d1311) (w 0xedc48c892d0e02 0x151429281cd064a 0x16b40d38ae6934f 0x14343b48a8f9132)) (q (w 0x18c5a247698202 0x75444c88790b5a 0x4043b481a503a6 0x428689a7116e) (w 0x14942a2844b0aee 0x269e1a989a28ed3 0xb3c1928bc71232 0x494003845e9beb)))) (q (q (q (w 0x3024040807f142e 0x57c0ad806309c2 0x72444c887906d6 0x1d146fa81a5038a) (w 0x1f543fe87570e4e 0x14ac503881b0ff2 0x1da44c185a30a1a 0x17da003c001002e)) (q (w 0x6b437b8b4508a2 0x1c45b81010bbe 0x1fcc50389a51036 0x1da44c185a30a56) (w 0x2462003c0010a1a 0x1fec59b407f864a 0xa3c6fa88990f3a 0x14342a28525039a))) (q (q (w 0xa3e241892c8103 0x14342a28525151e 0x252444c44518202 0x40422881a503a6) (w 0x14340d88081116e 0x13dc3484081859e 0x6944d9807e88a3 0x1ff439387451bea)) (q (w 0x260c2d1850d0a56 0x308a03fc9930102 0x2d142fb841b00ae 0x4042ef81ad0dee) (w 0x269440d807f116e 0x168c29587f3140e 0x257c04089830aea 0x14342a28525000e)))))) (q (q (q (q (q (w 0x5c0ed80011326 0x1ff40c18ca8800f 0x14342958b4115ce 0xca4003407f8202) (w 0x76e2b88a1a8103 0x153448a841b19b9 0x342c4324575984e 0x49c29581bb0b2e)) (q (w 0x201c4008745140e 0x2a1a3b4c50d0aea 0x252652b860b104e 0xfec30a89150cd6) (w 0x7b432e80690d12 0x33e45c782c51c36 0xca435a876901ea 0x1c1948091170e))) (q (q (w 0x15c46654069802e 0x2664633852a8ed3 0x26943a187fb19a2 0x268c50dc7950f3a) (w 0xd84034890d020e 0x5c19480910a1a 0x340a034c0070ed2 0x41c5c38369173e)) (q (w 0x244034890705b2 0x1c00b817b0652 0x2a3e0d5812680d3 0x49c39e89a50ae9) (w 0x2e1c45181010356 0x24322bac0910a1a 0x1da44554c238ed2 0xd842ba8c23128a)))) (q (q (q (w 0x17c1ff87309847 0x1d8c49c892903d2 0x7f439c87811892 0x28746c5830f0746) (w 0xd6c1b488c5173e 0xb64114850d170e 0x5c03f85a9020e 0x7a40ed892083d3)) (q (w 0x241c452807f0b2e 0x1a404080911846 0x1ff2034c007002e 0x2cdc03181db955a) (w 0x14345c3888510ca 0xe641ec47318122 0x4b40af86fd016e 0x1efc3a287570d3e))) (q (q (w 0x16b42b887fd0d9a 0x2214432890d166e 0x1e5c4d147bf86c2 0x1efc633c9b31847) (w 0x1cc628683610e62 0x241c2d6810715cd 0x71c0e58731110e 0x1cc60d2850d0652)) (q (w 0x14043dfcb4715cd 0x228c48681010ae2 0x15d45a3cc670a1a 0x1c00b83610102) (w 0x178c7228b468aeb 0x7a42d4859b0746 0x241c57389af1ac6 0x247445281010652))))) (q (q (q (q (w 0x1a40d287310aea 0x179c00380170a1a 0x15c20d847680d3 0x15d62cb872083d3) (w 0x362c68587318f46 0x14340dd83cb10f6 0xff420e8da4968f 0x2b8c6b18ae7073a)) (q (w 0xd545a389af1012 0x1da44b08b8706ba 0xff608389510a1a 0x226c39f8a43139d) (w 0xff40d281c7024e 0xca448d82d9020e 0x214e16c885287fb 0x1cf44d483291236))) (q (q (w 0x22e408081ab024e 0x5c034893107fa 0x143450d4069800e 0xe7c4d743fd820e) (w 0x19743484a1b8356 0x244c1fe89a2968f 0x1a400b83610e12 0x336a1fec0810122)) (q (w 0x17bc5a04ca986d2 0x249c2d181070e3a 0x143404083fd120e 0x177c6be408180d2) (w 0xd541ce8dcc87fb 0x2b9c26185db06ba 0x2b8c6b18b87135e 0xca448d85ef820e)))) (q (q (q (w 0x26144a88931037e 0x5c28680690102 0x1e0038331000e 0x1a621584291ac9) (w 0x2662040c1c70ed1 0x333c0ce414b8296 0xbe40a182fa9997 0x16cc2e1884c8287)) (q (w 0x82c2158aa6999f 0x18fe221863e99f3 0x2782681c39b1c01 0x36962e38d659506) (w 0x1aec64c86a71589 0x37d637089ce9b9b 0x38062cb85c71132 0xde45418e490dc5))) (q (q (w 0x184472484b29c0f 0x24b2259c6591c0e 0x702496c1c70b8e 0x972711c5e10bc6) (w 0x1abc1758e278492 0x24b2716c083063a 0x260c00385450a4a 0x388c4df492d8002)) (q (w 0x26941a982f90a5a 0x1cf44f08a43140e 0x6ac0938ae70e7e 0x171c49688b70202) (w 0x253436f850d02a2 0x260c00386bb002e 0x13ec467492d8002 0x222c39a86d509de))))))) (q (q (q (q (q (q (w 0x295a445cc991b9a 0x2f65218a07017a 0x448c8bdd000d 0x38c667f86fc9c5f) (w 0x1b4c719c9e11afe 0x22dc0808a770b2e 0xbcc286892d1c5e 0x435d80170792)) (q (w 0x2f7445b492d800e 0x24b4717c3fd14ef 0x24b600380011232 0x15f471ac4c30381) (w 0x21344048ae315ce 0x21e427a84eb0376 0x361c6d486050aee 0x1b7c28685450a4a))) (q (q (w 0x71c0a88107129a 0x1c9c4d14d879306 0x26640a583cb100e 0xf2e08382d91ac6) (w 0x6d44e787971365 0x38046c34e3785b2 0x22dc16c850d1306 0x22641e581071436)) (q (w 0xd744d14a1b9c6e 0xe6c1ce8a430f06 0x26bc573873f119a 0xd760df8ceb0bba) (w 0x24b408383cb1436 0x44a680070a1a 0xc9449748cd802e 0x1652496c001119a)))) (q (q (q (w 0xe1409d86f30d46 0xd9c4d14d878daa 0x2b9c24e8dfc9c87 0x22640d9880915c6) (w 0x13ac426857d1b0e 0x18142bb887909ea 0x151429286031b52 0x5ec083894d0a1a)) (q (w 0x2a6227ac983039a 0x268c1668d878732 0x1ea439388791b16 0x14ac44c87fd0366) (w 0x13d42cb85c715ce 0x41c4c1850d039a 0x36a43f38808859b 0x14940a881d31c46))) (q (q (w 0x165c4c1894d0a8a 0x290c721878089eb 0x1cfc49c83a10746 0x69c68085ab135e) (w 0x22dc03f84f51132 0x41c4a686df059a 0x99e13387ac80ff 0x28741458157067a)) (q (w 0x1ea4393830f1346 0x26645a0814b100e 0xb64083807f1ac6 0x1c36f892d1232) (w 0x4466892f002e 0x55e2ef8a7680ff 0xb362d281b715cd 0xcf62ef8e11116d))))) (q (q (q (q (w 0x6f41cc881107cd 0xcf46b1814b034a 0x41c1668899070a 0x1fc192891905b2) (w 0x428688cd125e 0xbea03fc007002e 0x1c843d1414b83c6 0xcf603b8784859b)) (q (w 0x2e3227ac3291229 0x14b429583fb0b2e 0x14b40da81c08b57 0x1d14503812719d2) (w 0x309c5a788071002 0x2f7c27a41c18a1a 0x16cc2e1810889eb 0x19ec6fc8cff0f0b))) (q (q (w 0x357c48a86d31732 0xca435986df1226 0x17842f181c08f5b 0xfec4a441c18202) (w 0x221430b861506be 0x2e3c6d2866703da 0x357c451866b1a7a 0x1eb40e08a250652)) (q (w 0x1c03f86b30dbe 0x40454741c1802e 0x1b4c69e8e308fcf 0x14ac2cb83291146) (w 0x108c2a48801140e 0x14340e08d7d0f5a 0x706003807f0d66 0x179c3d6c5730d99)))) (q (q (q (w 0x149422581c11013 0x1c03f86b30a8a 0x244c6b0890c8383 0x1bca408c6b30652) (w 0x13d403f48cd9506 0x282429544f5800e 0x33fc531859709b2 0x1b4c63e8b991c3e)) (q (w 0x1fcc2a38a60925b 0x165c305852b15ce 0x19ac12e8cff041a 0x2e6453a83bd078a) (w 0x24b436986b30a1a 0x13d41fe83291146 0x14340e08811037e 0x1fe003807f0d66))) (q (q (w 0xd720e0ca3305f1 0xf2c18480910a1a 0x38d4668435d820e 0x2a2c296852b0b0a) (w 0x362c3d187a7140e 0x38dc1ae8b990732 0x1fc18480910796 0x1c36f80170a1a)) (q (w 0x1fe2e78262800f 0x201c3798727134d 0x14345a0854b0b2e 0x362c2f582cc84c7) (w 0x98c37e8399135e 0x98e359850d0da6 0xf4166c0090831 0x78c0fe87ff14fe)))))) (q (q (q (q (q (w 0x33fa01eca1d061e 0xa7c1e5cd8b0e62 0x1b4c37c86fd0732 0x5c1988329120e) (w 0x33e227ac6b30a1a 0x7045a74547821a 0x17ae3538d248383 0x2e62398c3530495)) (q (w 0x2526635892d9336 0x1bf44d3cc6b1335 0x28ce23d88f09413 0x280a530c1bd156d) (w 0x1a4253bc101035a 0x29844314a7f8592 0x2ade0de8d40951f 0x32e430a85c31175))) (q (q (w 0x342635c659117a 0xfac2634cf98b66 0x357e2ef8a76898f 0x28740ff81e50f65) (w 0x2314187830d170e 0xb640488d5f173e 0x20f26bec309020e 0x41c1314da99bce)) (q (w 0x37e619388d684c7 0xcb46fec32711dd 0xb645cf830e9c23 0x25246be88d89c47) (w 0xf045cc4d7d89ea 0x1b4c6928e359506 0x39166af8de89c87 0x3912723c1011bd1)))) (q (q (q (w 0x24826bec9491afa 0x13c403386070ae2 0x6cc3a288670252 0x2b9c5e087fd034a) (w 0x170c57585b30a56 0x29d468689270b2e 0x2364359850d1732 0x25243698d7d09ea)) (q (w 0x13d40838e4689eb 0x13d64a48a331292 0x2bae0838327122d 0x1e8c0948c0b1439) (w 0x1ebc34e873d0f2a 0xc9c474891705b2 0x1434326864f0662 0x24ac575832d1202))) (q (q (w 0x241a27ac4f50c9f 0xcbc19488f104c6 0x2b5411781da84c7 0xccc72189ed0a56) (w 0x11ec32c859711e2 0x1b4c13188d91bb2 0x1acc36f850d1292 0x15c4486426389ea)) (q (w 0x1e5c094469d9226 0x8a423d8c6a95d7 0xf223dc60f0d66 0x15142928b9f118a) (w 0xf616c860f0d66 0xca4478890717a6 0x149423d88d9065e 0x1b344938571123a))))) (q (q (q (q (w 0x11ee4a486b304c6 0x241c5c387311479 0x2364197832911e2 0x248423d89290c8a) (w 0x252448e89270ae2 0x13d435982630d9a 0x11ee0e6889e84c7 0x98a27ac27503f5)) (q (w 0x2d6c62f42638c9e 0xa4431e464f87ce 0x103c0fc86188e63 0x233c276869097a7) (w 0x184c36a8c5f080e 0x184462f4c0b8c2a 0x2b1635d8ac498d7 0x349430886a71815))) (q (q (w 0x1a42605c6590d76 0x19645108d730952 0x14046b84d0d8d76 0x33a416e8d369ae3) (w 0x34de1d4876099d3 0x1fa26b9c1a507cd 0x35f6009800d0022 0x268a5e7c1a5179d)) (q (w 0x1d8c3a4ca1d0e92 0x39163cb82fe8ec7 0x1ebc3a187fb067d 0x268c3ca879d134a) (w 0x2dea19fc50d05b2 0xcfa723c6890ce6 0x2f0219fc3090122 0x349434486d50ce2)))) (q (q (q (w 0x184c13a826d1066 0x1964307861519a6 0x8a432189290d76 0x381e703807e9c9b) (w 0x1ff43a2874f1bd1 0x381c295833f110e 0x1964692859706a6 0x23c436f850d1bb2)) (q (w 0x43698e4d11b2 0x37664a48263125e 0x2f0433984ed0d0d 0x349430886d504ba) (w 0x118c3984de98cb2 0x29ec33986870d12 0x2c4430984071bd2 0x190c49089290c1e))) (q (q (w 0x1cc632c86bf0c8e 0x1a445f0846f1c95 0x190415d89210d12 0x34944948a7b06ee) (w 0x328c30a86a70c1e 0x196439888d903de 0x98c4a4892f0002 0x1a3a131cdd90d7e)) (q (w 0xb0459a46bf8582 0x4fe09f85948e63 0x37aa588c6a30d3e 0x1bb44f64b358d66) (w 0x1a1a5f0c6ef0a1a 0x9b43484dd98cf2 0x334c30a846d1bd3 0x22ca6f5c60f1972))))))))) (q (q (q (q (q (q (q (q (w 0x15cc6f587e717ba 0x196413185450a4a 0x1ff43a286bb0d9a 0x22f42cb850d0a56) (w 0x35843f381669bd7 0x1aec18482631bd6 0x143429587fd0e8a 0x1a1a6f5c8bd0b2e)) (q (w 0x185c316846d0cd6 0x78c115822f0d32 0xd4c3758be105f2 0x19640df812d069a) (w 0x1ff4393874504c6 0x143429587f314a6 0x179c2b988bd0b2e 0x1aec36685450a4a))) (q (q (w 0x2f861dd8b98869b 0x1aec5128d6102cd 0x6d444941678612 0xd343f38166944b) (w 0x143429587fd0e8a 0x98c6f588bd0b2e 0x284c63e8a8282cf 0xd3632c86bb0da6)) (q (w 0x98c1e481670665 0x23f46af8df682cf 0x59c47b83331ac2 0x59e35d82630792) (w 0x15f416e849b00d1 0x21ac50789e30a52 0x185c06083fb0ba2 0x78c0f389890372)))) (q (q (q (w 0x165c1a98bdf1132 0x34645098e3513da 0x1aec28685250da6 0x98c4a6898d0cb2) (w 0x1852034c1570bce 0x30f424dccd31bd2 0x1bd437885bb0d4e 0x240a294c6590d76)) (q (w 0x306c667406980d2 0x9b430a46f19a32 0x1bc44c1486b99a6 0x1a60b3895f00d2) (w 0x16ec61e8dd91099 0x334c3538c990b9e 0x1aec294838d1506 0x38dc44c45298cb2))) (q (q (w 0x98c03489190a52 0x1a60b3890312be 0x227a0b3c6b31ac1 0x23946af833317ba) (w 0x1a447588df02ce 0x371a034c2630792 0x38920b3c2dd05b6 0xab412e4529877a)) (q (w 0x185441988ba8de3 0x1acc69286a70e2e 0x135406348338cb2 0x10640178029001a) (w 0x9bc16a81e30c2e 0x35fc343869113da 0x16cc2e385f90bf6 0x14342a287ad0b86))))) (q (q (q (q (w 0x1b3432c82630792 0x149441986eb0d66 0x1eb24f1c44b117a 0x1b7c2a28525050a) (w 0x1a44f186b30896 0xd463c8d0c850b 0x184c30a886b04ea 0x196435d860f19a6)) (q (w 0x2a4471a889893c7 0x55c4ca8801140e 0x20944c489830a1a 0xa14292844b13c6) (w 0x98c1e4833500d2 0xcd667d8157850a 0x262432284231b8d 0x7940f38a53196e))) (q (q (w 0xb6c4f687f303c6 0x1bac295869905ba 0x263428685971c02 0x196435d8263129a) (w 0x18cc1c742db904a 0xb6c64c86a70dae 0x196435d82630792 0x55c19a8903104a)) (q (w 0x1a6034828511d6 0x55e03081bb181d 0x2f92142c2831445 0x1cfc55b42db8dae) (w 0x19942e786ee866b 0x199602c812a8c67 0xe34375c66703bd 0x1bcc16d86f493c7)))) (q (q (q (w 0x81e103823485b7 0xefa1c7c341071d 0x120456943bf843e 0x9d430d44818cce) (w 0x2f9616c89ce95a7 0x2d222c3c5870265 0x23425c467d8cfa 0x31e60f282f6981f)) (q (w 0x38ca686c2010469 0x148a6e3c6d30d76 0xd4406fc0df0b22 0x18fa1a8c2eb1512) (w 0x164605580a70542 0x351231fc02f176d 0x15946644bb78d66 0x35160e58d0a9993))) (q (q (w 0x2f4a6b0c6b51ac1 0x1aec3194bd38d86 0x2a6e1f78a9a8c67 0x1002671c51319c5) (w 0x190c6d0440187d6 0x367e2b18d9e9bd7 0x36923bcc3750ef1 0xfb43e54df78d76)) (q (w 0xf5e1f683d68f97 0x29e214cc2990b21 0xedc14645918412 0x29e60338b16851b) (w 0x2be2700cd611225 0x33ac39e8b991352 0x1cb257cc10704c6 0x1cb63698a750cee)))))) (q (q (q (q (q (w 0x11b45314e0780d2 0x2e3c0f686670c2e 0x228c3668b99078a 0xca4486891307fa) (w 0x2042712c2630d66 0x20467038e250bce 0x38aa712c7af06b9 0x19ec5418cff176e)) (q (w 0x22c453a8b990f62 0x38dc68f86d31126 0x1ec613186b311fa 0x106c31d81fd15f1) (w 0x1ec40df8ae30c1e 0x1ec6703881104c6 0x389628682d91c49 0x23fc57c8623002d))) (q (q (w 0x2b8c39e8e251202 0x41c13181bf19d6 0xe641e283ca802f 0x347c36988b11732) (w 0x1acc286801711fa 0x381c3d8801784c6 0x34f46d243cb9022 0x347c44688ab0f63)) (q (w 0x1b342b888f71c6e 0x20441e582630d66 0x13b433c868e8797 0x381c19783ca9023) (w 0x306c3c28d188797 0x151429286cd0ae6 0x1e16194844b0d66 0x1acc2a285251011)))) (q (q (q (w 0x25fc01e80169013 0xc24048810711fa 0x70459a40179012 0x38dc01e88c506a6) (w 0x112c35982d9170e 0x98c1848091020e 0x202436986df0992 0x225a01ec7850896)) (q (w 0x347c71b88b50f62 0x1e1400b803d1202 0xf2c22582630d66 0x18c09640179c0e) (w 0xcbc00b403d8376 0x38bc48c40179c0e 0x5c131898d06ba 0x38720e0c0171306))) (q (q (w 0x286c48c850114c6 0x7042f3898d04c6 0x1a600b890300d2 0x286a0e0c6ab0639) (w 0x98c00b898d06ba 0x260c6d28dc686bb 0x309c4c483fd0cfa 0x1cf457389a50b2e)) (q (w 0x22dc08087e70356 0x98c1e4850d17ba 0xd7448c806912be 0x1a635d80171206) (w 0x19d40d887ed0e01 0xf2e7108d6486bb 0x20e0418b690c39 0x2d021fecc4d0c5d))))) (q (q (q (q (w 0x246408386d30292 0x52600b806905c6 0x2e443d387431365 0x81462088b70356) (w 0x1b4c1318d111312 0x5c03482e31232 0x1e1662080688c3b 0x22dc2ef877f1305)) (q (w 0x1a44af81490f0a 0x52600b861d11d6 0x187617181071231 0x34444c48d8f1a31) (w 0x1a400b81490c3a 0x6d409340178da6 0x526394873c80d3 0xbea30ec13b0339))) (q (q (w 0x12423b472983ce 0x216434c8aa68eff 0x2e3c4544785820e 0x19dc00680130022) (w 0x31223d8ca750cea 0xa4c38047ed852e 0x29ec33b86590d12 0x21663078a9c9013)) (q (w 0xf1a462c1c70c09 0x15cc4fa4a1b8682 0x2394321897c94c7 0xf24396833a953b) (w 0x2be600b86c704c6 0x2cd600b870b04c5 0x2da672482590f3d 0x8e657c86590471)))) (q (q (q (w 0x165c1a68df51125 0x2cd44898d1905b2 0xd36131850d17ba 0x1ff45c3c7450e9d) (w 0x38d42cb88930a56 0x2cd44588d191426 0xd3432c86bb0a1a 0x247c1a08b98966b)) (q (w 0xf241a68b351426 0xd3632c86bb04c6 0x98c1a6870b11f9 0xfe4562434d802e) (w 0x78c00680110026 0x27b42d985c31836 0x1aec28686d31a32 0xc4a4f6c34d0cb2))) (q (q (w 0xaec6fb888b0cea 0x23dc2808d710d0e 0xd344f688ff0c82 0xf2400086590472) (w 0x5e57c801704c6 0x392453d8659145d 0x2b143538d2506ee 0x5e57c801703de)) (q (w 0xfe211cc0131151 0x98e0088013001a 0xd363f381011379 0x49a1bbc06110f1) (w 0xc429d488b933a 0xc724cec417160a 0x2940d049bd85ae 0x16cc2e1896a93db))))))) (q (q (q (q (q (q (w 0x2be63078a6c945f 0x2cd62db85c91099 0x1d02626c29304b9 0x17241e84d3b9a76) (w 0x363e2e68d718b6e 0x369630781f11609 0x371e2df85c7111d 0x288a6fac0e5129d)) (q (w 0x17344664df7892a 0x202c44348cd8d7a 0x4400983f29017 0x1992703c4170822) (w 0x7940024665820a 0x38960dd8d30800b 0xc2404882d90009 0x38ae52f8012800b))) (q (q (w 0x1502717c2d91909 0x41c57e4405880a 0x16dc2e4883a95fb 0xbc01480c69c67) (w 0x392e04f80c69c6f 0x34da086c10d1785 0x1bcc37a86d70cc2 0x34de35d8cb69787)) (q (w 0x1964205852f0325 0x146429c452f8d7a 0x37b2726c6bd0b6e 0x290c4e84ded997e) (w 0xd363a7834d0e7e 0x353a3a7cc23024d 0x308e16c8643040a 0x353e1c1899b0ca1)))) (q (q (q (w 0x353c50986611259 0x393e60d8bc0925b 0xbe2728c2f3066d 0x1cf452189a5137e) (w 0x21e2729c1270e7e 0x7145e14335866a 0x1e9a5e1c6bd0b9a 0x42e0858d8b1b46)) (q (w 0x393a6d1c1071845 0x25243858c770f76 0x393e2e68d188f77 0x22dc497834d1132) (w 0x38c272ac8b70bbe 0x2cd2718c6d30d7a 0x39547108e311836 0x23c23ddc9490f76))) (q (q (w 0x1b4c69288099012 0x38c638587bb1292 0x29826b5cd6b0d91 0xef468e4e55820e) (w 0x26a44d28dce9caf 0x21e4031895e9b9f 0x396e39e87e69cb3 0xb8c48c839f19fa)) (q (w 0x240c45b85df125e 0x38c43dd89031956 0x2cd472b825c9957 0x240c1c489ef1c42) (w 0xe2665587bb1c62 0x1bae6a786eb1335 0x22a408085df1ca5 0x4c00680110372))))) (q (q (q (q (w 0x33fc2db8d711782 0xccc71a8d7f1732 0xd4c35e86d318ee 0x35fc50d8b988373) (w 0x6e60dc83291c9e 0xeec3d8810b1039 0x4c00680110732 0x17342db8d711732)) (q (w 0x6e40ef86f30cc2 0x42e63b86d30d7a 0x6e6330826f0d19 0x25241c48c1b0215) (w 0x16dc60d883a8217 0x1b4c35e8d7f19fe 0x198446681df18ee 0x1bce36983bb0782))) (q (q (w 0x1bcc4778dcf1cb5 0x42c45088f11732 0x2352085c3891292 0x95c1e346f38662) (w 0xf0c17843c784aa 0xfdc3588b99077a 0x1af4006801107f2 0x16dc60d80130da6)) (q (w 0x42e0858c771a32 0x4b21decd3b0259 0x1eee1af87b19c8a 0x33aa466cac908bd) (w 0x27be16c835f1492 0x326439a86d51c0d 0xc3c34b83fc9437 0x14d430b43fd954e)))) (q (q (q (w 0x196469286cd0602 0x2b2636986bd1a32 0xff63c2869b07f9 0x42e1c48ac90215) (w 0xdcc5bd8c5f14a1 0xe266b68a8086e7 0x21ca3c2c0671a71 0x306c4c04a5189e6)) (q (w 0x42c63b8d190b6e 0x2dec16d410b827a 0xb6e1db8d1c827b 0x2b262db85c91301) (w 0x83472486e304b9 0x1b5e32c86a70dae 0x394a371c3b50e01 0x1b5c50d4cab8202))) (q (q (w 0x41c1fe4a1b9932 0x1b8a1fec2050846 0xe6465f46e38cfe 0x21046d68b3119d7) (w 0x34c0784d3b820e 0xe5e1cb8d8a9ae3 0x33f667e873d1a71 0x348a57fcaff14f1)) (q (w 0x326451088bd0d4e 0x230439e48bd8cb2 0x35fe34d8c269a47 0x26a44d2841b1761) (w 0x4ac0fe873d0c7a 0x248a6d6c10718a6 0x5c085870b1292 0xff632283fc9c63)))))) (q (q (q (q (q (w 0x25b435d85450f59 0x5c08589651c62 0xb3c3698a288f5b 0x1b7c385892313b2) (w 0xcc44b64a298d76 0x5c08589651452 0x28bc3718b7a9453 0x196435d8d191426)) (q (w 0x42c00b87ad0dc7 0xa4c45f838e9c63 0x1c0434681b90682 0x171c51784ef0cea) (w 0x27643698d191426 0x5c08586df1c62 0x302a0dcc7ad0d76 0xa4e0dc89a70ca2))) (q (q (w 0xd32328c6770d7d 0x223c5ee88ad0bbe 0x349447c83331c6a 0xa4c49186d30e5a) (w 0xa4e085801712ca 0x1e546dc434d9452 0xa5c2388dcf048e 0x34f457b868f115a)) (q (w 0xde45418e490cee 0x27bc44782d906a6 0xca4487810713ea 0x25b40dc832f11f2) (w 0xa4c1a689230e16 0x3494085801712ca 0x2a841dd42938da6 0x1a1c33a8a2e869b)))) (q (q (q (w 0x1b7c4ec8d190a02 0xa4c0dc810b002e 0x6e62948d1c8217 0x8a149c3851785) (w 0x8a160c2550582 0x334a011c0c904f6 0x2884353838306fe 0x26ca13dc6591932)) (q (w 0xfbc2a44379836e 0xfe46e1437f87da 0x440068e070026 0x67a1f6c5c90b6e) (w 0x1746e443ef814a 0xb0605182c088e3 0x117c22c801d0805 0x1eb62118d3a8d7f))) (q (q (w 0x11da3b6c7cd0ed9 0x19ac54347cd8816 0x22d45ee8916917f 0x23fc32088f6934f) (w 0x1abc11d831c93b3 0x28a608a83f89427 0x236255fc423157d 0x37243e3447b88f6)) (q (w 0x6d45f4812b0806 0x334e28c8ac29787 0x36e623e804b08e5 0x34ea6e1c1150639) (w 0x13dc0064dc991ea 0x69c0954dcf89da 0x370a722c1011c63 0x15942aa4dc38442))))) (q (q (q (q (w 0x18dc12c825c9c9f 0x1a9c36c86db055a 0xec43378c9f0df6 0x396e62589869caf) (w 0x2f8272ec69f01b9 0x281c6ea889713c6 0x19c096873f1486 0x225e3848991037e)) (q (w 0x25744f1c56913e9 0x225e3848991112e 0x24ac44b8aa312d1 0xc8c19388e91202) (w 0x2fdc4c648978652 0x2f8648b8975112e 0x1b4c3858a091255 0x25d444b898d17c2))) (q (q (w 0x3d45f14897922e 0x106c727855d12ba 0x21043a28a530c56 0x1aa432186c91096) (w 0xc9459f898d11d2 0x2826326864b064e 0x1b1c38385810675 0x343f245819256)) (q (w 0x1a8c06e4be18022 0x1bf25fbc5670aae 0x2fde5fb83191cba 0x245c1148581131a) (w 0x33fc2e18be08b03 0x35bc2ab82950d46 0x38a5f0cb990da6 0x294c096862d00be)))) (q (q (q (w 0x210407e80f70e8a 0x19043648d1b1096 0xc645f0856512ba 0x2e6460d81ab0cee) (w 0x1c1c4c889a714ea 0x16044748329131a 0x251c326864b049e 0x38e48b8a091256)) (q (w 0x160628b855f0aa9 0x25d444b80e312fd 0xc9c49540e39cb6 0x19365f686c88c97) (w 0x155244bc67116f9 0x62409349478d46 0x19c46641838306 0x269e538852a8313))) (q (q (w 0x25823f5c1ff0fd5 0x28264c2896f0c1a 0x152224fc49f0cad 0x152664684bf0d2e) (w 0x18e431b80550445 0xbe453286e896fb 0x2b92532c36b0b5a 0x2cda572c7430ff6)) (q (w 0x16cc64d4be199de 0x326e07f8d1a97db 0x117a677cb270889 0x1d143eb812b18c6) (w 0x2f267fc84b1092 0x193205ec69b05ba 0x217a6eac0610366 0x219a72ec1bb0356)))))))) (q (q (q (q (q (q (q (w 0x397e72e88a50352 0x1bd2730c0550639 0x23ea1c1c6610706 0x1a3237ac8f9002e) (w 0x15945de4e6389a2 0x35bc63683f69ccb 0x13ac2188e650872 0x2d0c46f4c6d8aca)) (q (w 0x15942ec4e6595a2 0x39a60308d9a9ccf 0x341f98c1f0301 0x39ae2b280110026) (w 0x39b626580110889 0x341fa83f70aa9 0x39c66b683109cdf 0x3332739c4fb1075))) (q (q (w 0x28d43774e75839a 0x16e466945598ab2 0x334e2058616946b 0x18da2a9c553088d) (w 0xfca73bc67b087a 0x268a73cc11b0226 0xb2c0664e7b86d6 0x7540654e7d8a0a)) (q (w 0x337402a8c489cff 0x381c2de85389d03 0x31e61b48c789d07 0x14ac01d801d1535) (w 0x2a6e093812d0a62 0x28e636280ed1471 0x3a164888017121d 0x47a5d1cba31661)))) (q (q (q (w 0xb641cb411f81a6 0x26944e88c26872f 0x1a439f873d1486 0x16b42868ae693a3) (w 0x3a2608588fa9d0f 0x34da745c6b501b9 0x107c22c4d378cb2 0x134c26a8d2888b3)) (q (w 0x14442954d298342 0x3a3e222855c9d1b 0x1bf438086a90cea 0x1112749c0f51d23) (w 0x1fd46684e958996 0x3a540e686068feb 0x3a5e2ab8555023a 0x180a74cc4a90c05))) (q (q (w 0x6ec6a04e9b8b62 0x28e62e08a389a83 0x3a5c26883b10e01 0x4640414e97888a) (w 0x32962af8ca49d3b 0x14e274fc55f0a71 0x6b40934ea18d8a 0x1b6c5b486369d47)) (q (w 0x344433786a70db2 0x3a96085899296d3 0x2982659c6c51965 0x17644b54ea781fe) (w 0x15c42e285c10b6a 0x392e0368e4a9d53 0x1fd628687f51345 0x225a5f0c36b17c1))))) (q (q (q (q (w 0x6d43dd4897887a 0x2c061028b008f77 0x242257fc2d915fd 0x4aa755c1930816) (w 0x3ab602d820b0292 0x181c2d885bd1cd9 0x13442ad4e6d8c06 0x30ce0338c329d5f)) (q (w 0x3ac62e585b90019 0x31ba759c0670c99 0x3640b74c6f8d8a 0xdac17f4eb581a6) (w 0x53e2c7814e9d6f 0x32ca637c51b18dd 0x1b423b4eb98b62 0x1f2a036c5050876))) (q (q (w 0xe440bc47cb8986 0x125c201417182e2 0x100e35a87fe8723 0x14f23ffc4370301) (w 0x17046a44ebb8b72 0x1a5434d844e9a93 0x2f843498a64889f 0x12842004a65889e)) (q (w 0x33c02c80670943 0x2fa4096815f0a62 0x1d0c39287fb024e 0xc406b83f480b3) (w 0x18fc25b8616819f 0x198c22840998132 0x12de27d8ca081af 0x18fe243848f0ba9)))) (q (q (q (w 0x307e60f84310019 0x20ea75ec0d31139 0xa840584ebf8b62 0x24145518e888163) (w 0x3a260338b948543 0x23e447b861707f6 0x278c477832911aa 0x8a41994ec18dea)) (q (w 0x15c0048c869d87 0xfec2568b950832 0x235410686170c1e 0x23e41c7826f1d86) (w 0x3b04184815113c6 0x1bd40ef86c713aa 0x24145cc89050542 0x83648281df1a9e))) (q (q (w 0x16ec41d867f14e9 0x83444186331506 0x1b4c36389d503be 0xa7c12e420d920a) (w 0x2e6453a83410c67 0x275c0ef820d04ea 0x37447e420d920a 0xa8437a8a1f041a)) (q (w 0x24078420d920a 0xa946d08e108543 0x1b3c41d46f587ce 0x1b3e5f688290626) (w 0x22824eac4ef1ce5 0x275e1cc83b71b32 0x1a44347827d0c65 0x18432646338682)))))) (q (q (q (q (q (w 0x6940ea8863143f 0x36861b883e6990f 0x23fa739c2df0fd5 0x1da447b83fd1896) (w 0x235470888fb03a6 0x348a3b4c9030662 0x218c36c8a611362 0x13b428284f71076)) (q (w 0x19dc6d04d23820e 0x275c43186fb05a6 0x201c39e87a914c2 0x41c4d889991182) (w 0x1f3c47c820511fa 0x312c47f83fd11ee 0x235470888fb0ed2 0x2a924ebc9030662))) (q (q (w 0x1a3c41d867701ae 0x1b6c36c8c5f0362 0x73c39e8a8e9d83 0x3b044d889d71182) (w 0xff410288f71a46 0x1da447e8c4b11fe 0xcc470888d5020e 0x23da3b4c90311f6)) (q (w 0x18b436686450ad2 0x23fc60c86990d6a 0x294c37d866b0cde 0x314c39e83991352) (w 0x218c07f806114c2 0x6940e281cf1142 0x240c3b48e8b11fa 0x23fc32286f49183)))) (q (q (q (w 0x1bec33b83710cde 0x314c3a083990ee6 0x23f40d680671796 0xa3445080ff1d16) (w 0x1bd646089030ed2 0x1da437a89c911ed 0x8438d46f59206 0x18bc3c08c09084e)) (q (w 0x1a64170826117b2 0x1f541878c33046a 0xe8c4d48a530ee6 0x314c39e87410742) (w 0x23dc0338bcb0c8a 0x81437a869f17aa 0xf2448088f301fe 0x22840d68c4b11fe))) (q (q (w 0x1da474588fd051a 0x1bcc4818e111206 0x80c0a446f59206 0x80e34d8af10206) (w 0x240a3b4c0f513f5 0x80c6a648c1952a 0x1dcc59b88770a22 0xffc39f8741140e)) (q (w 0x19c7448645025a 0x15a42b188f711f2 0x312c47f82051182 0xcc470888d5036e) (w 0x8344798e8b11fa 0x80e37a88831206 0x23ec4818a791bf9 0x1ff43a286f30406))))) (q (q (q (q (w 0x220c481820d1666 0x23e410188fb0dea 0x41c70846f391ee 0x15c447e81b71d0e) (w 0x240c10688f90de6 0x80c47d86f51106 0x36b41cc8cec8de7 0x19c1fe88ff0cde)) (q (w 0x23ec1988e1111aa 0x6dc29283b30406 0x1bd4441856d11fa 0x80e46089030de6) (w 0xece53c8ad7138d 0x1bea379c70511f9 0x13dc65046f58db2 0x8c40f180c090ef))) (q (q (w 0x23f2118c877054a 0x1c1410148c18426 0x24062568ad291e7 0x321c27d860507ce) (w 0x20ec33188f311fa 0x1a7c35386d90cea 0x387459f8e050e02 0x190c1e483090762)) (q (w 0x8a419b820311fe 0x30c2479c2030d8e 0x23ce47989b18592 0x19bc38083b1066d) (w 0x80c11486c711e6 0xafc5bd8c6a91e7 0x51c5088ebe93af 0x157c28b86c102c6)))) (q (q (q (w 0x1b04741883a93f7 0xa54069853c9423 0x36944188a110b62 0x279c36088d51b02) (w 0x23dc4ec86470c1e 0x27ee28b855f13f6 0x1ac2508c0d30aad 0x14f42c68c7101b6)) (q (w 0x183c36085171422 0x284632d8dfa81b7 0x225c41d8a799c0e 0x36046d2883101b6) (w 0x2764323860f11aa 0x84a06dc6c111ee 0x36c0b181471c66 0x385c177879e81b7))) (q (q (w 0x23546c08da51062 0x2764323860f0d82 0x145c06d856111ee 0x36c4fd88fc81b7) (w 0x2cec518844481b7 0xbbe08c855c8427 0x2762058c4d50161 0x29d4482479f8a02)) (q (w 0x7c453649fb8e0a 0x27ee26689fa951f 0x23f42fc85fd0d9d 0x2ecc45046cf93f6) (w 0x23c45cc8bb50732 0x220c0db870b1be2 0xc4c2dd88f911fa 0x165c367883b1c66))))))) (q (q (w 0x7140ce43138952 0x3a0422146cf8232 0x2b4e4ec89fb99ba 0x2412460c3131181) (w 0x67256bc3130e0e 0x41c45088ef075e 0x18c5a280f50202 0x16d42c788830366)) (w 0x17f42cb88f713aa 0x1434460850710c6 0x2b5c47888f911f6 0x2fec8c10a02)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9150409306713055330424),(2,421967749017621098016838501415330152333316),(3,6235476935654773530689),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16979255381),(15,123708548440233),(17,515044718533180521813973803150),(30,153936527368209),(38,1035923583082487951),(44,129660688737417497971785757),(52,153935990202390),(54,1040442027995701383),(63,9335047910077265846336),(64,1121520015763562653),(65,55314702647994002919571601),(72,1491011),(76,774709306331340932),(84,14027448510),(88,131402243891334),(94,1032467685094302377314320015366),(96,13758963876),(103,896314743211597958),(104,981897982156013608),(106,8523368653936427344068),(107,112713432170669),(109,7933059317379904643124),(110,136905574064343),(111,117661972979867),(112,959367336615452819),(113,7181353014),(132,981897982156128310),(133,2072663),(134,11437373169107428777991),(143,963857191810539654),(145,235847391821832),(158,1139544860908855470),(159,9224362949183414952093),(160,1013430876397641885),(161,6247153013599810212142923825430534),(163,118211795869897),(164,1265541735216627734),(165,169335864074290),(167,995397782834733202),(170,864770299802419233),(171,3837215527698396643345),(172,544992735355199517),(176,15839584464),(177,120960709206217),(179,3991977687542609296293890848427492571015880708),(180,129756332302505),(184,5111711971772587458231506138464396),(186,8117414157133615939717),(192,1013428676904665284),(193,153938003746847),(196,31435023117833410527363094),(200,9002984002601856114836),(201,972894631594893460),(203,1013428677374107793),(205,106115624312989),(216,13893181616),(220,13892944031),(224,1130507972356915350),(237,22884384776),(238,16778911943),(239,139104932954300),(240,1139534415213011092),(244,936859236565573641),(245,869299194304921745),(257,106114952658996),(259,89464348038147043164749831),(262,136901278269492),(263,10847144917140509089798),(264,1126026365042745478),(265,8486488680986473775304),(280,10921395840067563757606),(283,89464532510089730620424200),(284,65894058146376852752597022),(292,127008761045158),(293,16980082781),(294,990909030104375444),(296,869283249305419806),(297,1806001728584532012),(300,1071976571437711533),(302,12483674284),(305,124809201172684),(306,106115691372716),(307,307041168638452088749129244700),(308,99135754514013029111234565),(317,1139544860908855464),(322,433311053604868139712348897324),(326,12953313437),(327,614086269459063279170169839736),(329,1139527816666407069),(330,120411020517526),(332,69823804974946434722029711),(336,810733704834072711),(339,14905446628855839596585),(342,127008761110703),(352,62871669679760696973426833),(358,954875284611965063),(365,13893116063),(369,16980041909),(374,1480779323962796200058799742124041),(375,968389381894627487),(382,227799103071384261606997467148),(393,9335047911725727686708),(410,15348808041206825885737),(414,38219645829515324900525410516932485265),(415,391859900852396085),(417,127007553233065),(422,130855843913911),(423,1071986467646464175),(424,5071206583964293841118646878298295),(430,113812943741087),(433,693314430718719309226594172950),(438,13960085679),(439,106115557138606),(440,106115557081245),(441,9335115465172194959549),(442,103915996954781),(443,1116971880478482441),(444,1261061227816607773),(447,188022797295683),(449,139102986444973),(452,4464580474287509905446),(455,7084410015749225414812),(456,1459212464192790532),(457,1135012671898681500),(458,1135011022027219100),(459,391847256468676661),(467,4665511347147453021144332090482857),(468,106115691282591),(470,18791604246),(473,3394592769464282308649),(477,12819292332),(478,3837283095438648672264),(479,8523220018653901873302),(483,864796144030818462),(485,1139544860908576925),(488,981897982155915292),(491,262470492369558262365773406226),(500,80273342496835),(502,9335047913926496329892),(503,7637807818416556556433),(505,108311694327940),(506,109411205955716),(507,116008275722372),(508,124804368744580),(510,463918595274367017),(512,2804229396311381688324),(513,136904701411492),(514,73752592523266994969583764),(518,8117540287063193264261),(524,954875284611965060),(530,2072772),(534,12027664488512367419398),(535,12027736546106405347334),(540,972895730502393991),(543,9003002018649833898131),(545,963883583378350214),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(551,4612172453919945285661),(552,129756131041456),(553,1121517267924459668),(556,99135754595081671299113028),(557,972894630990479507),(568,15089828501748629823497),(573,8301791526421677801502),(576,139103389319341),(577,9150598491985956544632),(578,15053020595190753755202),(580,112709740839044),(582,113809252466820),(584,120406322233476),(585,136903627808918),(589,9003074081741094682792),(591,200118431686700),(592,2656641904884941111300),(594,130567973429475023482552332),(597,15973589168),(601,139102113833117),(603,15101173936),(611,262470492295739760873408970758),(612,98964368785460),(615,68010047279112320812572822),(625,3394583760612807065617),(627,262472305868950137102397882384),(634,851279296895164548),(657,981902380739747986),(660,12819202207),(663,1139529467276370068),(669,990910679573102740),(673,1396149973036736534),(675,3800421137435417001991),(676,886468435123296013549608493126),(680,995412079304810661),(681,8486479664990051819654),(684,76473265944738765915865238),(698,229263006146642),(703,1008906928287907880),(704,123709488275654),(706,186923352809557),(707,10404391531424638009371),(712,108210298305266000844955695),(718,8264965591174996852832),(725,12545173217901651050549),(727,123709823770784),(745,1135030266232471708),(748,1013428677307343008),(757,16980402364),(759,17614238553308949062892846536091672608),(766,66801047695049841638842420),(768,1022421581300023446),(774,123709353959560),(776,16980082875),(779,15839297700),(782,8080529676185585819798),(793,114362028630192),(794,131404995559591),(799,1135030266232430748),(805,136901479456832),(806,66527433064456),(807,619028357324096065914090545309),(808,13960077457),(809,1265541735216627743),(811,200118431744044),(818,1261055727171272711),(822,215511728767022),(830,15503646895),(834,8818485025670910410912),(837,130855843766437),(846,9187455929888497270838),(848,1022438075987951764),(863,812186592599899358982828531782),(869,106115489849489),(871,64986884103283315213312154),(872,15237573608719084118071),(875,139105066934441),(880,169880721203282),(881,1139534415011520596),(885,139104932602047),(888,1040455771220271276),(889,1008905280967090228),(890,15973703870),(891,1540284404713701407),(895,15973769406),(903,1265559329550417942),(904,1751936540138848260),(905,1769950938648330244),(906,1787965337157812228),(907,136905037201604),(908,15237379927543069720595),(909,1823994134176776196),(910,4612122914325990211606),(911,7748447747163028619411),(912,229254349103186),(913,1540287703248609299),(914,3514653),(915,3547445),(916,1387137825644027909),(917,178283314408939000453610389508),(918,2072757),(920,7674633752569565028488),(921,3481873),(922,16980345028),(923,15384953880132746133523),(924,1751958533056086060),(925,1769972931565568044),(929,3514649),(930,3547417),(931,3219739),(932,11364509430736402841604),(934,3318043),(935,270246217769025558),(936,3416349),(938,139104663568468),(939,3547421),(940,3383583),(941,3514655),(942,1139528917520589001),(943,1040455772025577607),(944,869299194305134752),(945,14316060540123969028100),(946,544759510679549850211432243333),(948,7969804135060090552343),(949,123709823361169),(950,2679079),(951,1949923),(953,3481897),(954,9261364524271848161428),(955,3547433),(956,815247201609703581),(957,14352044320389790793794),(958,1783483730447679532),(959,7674750867053080797319),(960,1819512527466643500),(961,1842030525603495980),(962,10330568534581466963999),(964,12101532530700077006889),(967,1013427027637182621),(968,14942340130748496445506),(969,128452353245149422426816524),(971,2531609),(972,3449141),(975,69521536604025633131798580),(976,391858252255854614),(980,3547447),(981,8302025735049220522000),(982,13909313462568936349751),(983,227056332455986),(984,270245117116547080),(985,32038895686789422668677150),(986,3350847),(987,1013430876733325513),(989,292763115253374984),(991,68010047283558190843953174),(992,3219821),(994,3252549),(997,262474119442187531080121769990),(998,959381083329708168),(999,16711852233),(1001,12581147876616525348872),(1002,3481929),(1003,3514697),(1005,1134992872366907445),(1006,3285329),(1007,14610298737421724516418),(1008,2990417),(1009,1387144422915153961),(1010,80273342496875),(1011,153937466892319),(1012,900800198816596040),(1013,2150098843603716459575852614696964),(1014,15503712431),(1015,954843394345042004),(1016,864771401797632064),(1018,3210116313280722427957),(1019,4612077878328575844381),(1021,3514709),(1023,8523409190731657060548),(1025,69521204585161854402232454),(1026,11474370266987869519910),(1028,1139516271525101620),(1029,8301899612812734611484),(1030,138004682899630),(1031,1134987379439861884),(1032,113812943798447),(1035,963850593599782998),(1038,819735405523927094),(1040,1035908187637710950),(1041,1008886589873487968),(1042,2072764),(1044,123709555335328),(1048,810728206269186100),(1049,1139547609151111356),(1050,7674638256168252850309),(1051,657604719426961424),(1052,6247244621162532862840330510188548),(1053,981897982156111924),(1054,6247244621162532862840330510475270),(1055,1013430876867518665),(1058,2793757),(1062,1117012568181407864),(1063,1013428676904157317),(1064,3416445),(1065,11437373174605322559519),(1066,27917549576),(1068,1892559),(1070,702640711069343772),(1076,13960339632),(1077,9003074081739215610024),(1083,13758963888),(1087,118211795820679),(1092,16980123831),(1093,423386198426517526),(1099,15503909071),(1102,118211795820692),(1108,711649014467035166),(1117,954875284611965093),(1118,1139547611298758824),(1119,108207678867607536974618697),(1120,8265136755450573692980),(1121,15973753037),(1122,1013430876397363357),(1123,12102005421855090458632),(1124,139103322087600),(1125,74960817064825511073480744),(1126,31435023117833409923301384),(1127,981897982156251301),(1128,1035937876733272169),(1129,4464580486932766097461),(1134,544992733543440434),(1145,106114952101929),(1146,8486403092793753395252),(1152,73753182877630196144906413),(1156,950367285595668612),(1157,15839584432),(1167,1139516271324741790),(1174,16980541633),(1178,983027757818548728225922727940),(1180,122407650373614628820762655),(1182,123709823844559),(1184,7379517371482253041727),(1185,2072669),(1186,3210026235790281318431),(1187,134704671678662),(1188,2072769),(1189,127006345134249),(1191,1116972980930379896),(1193,123708548448365),(1205,981901280825409620),(1211,981902380337037398),(1216,1008926177124515936),(1223,1139540462392541341),(1226,12618036868861838114889),(1227,12618036870511105556559),(1228,1540282755446382614),(1229,12953575596),(1230,1017934476562047109),(1231,3468379737510031573000),(1232,436896997308620808),(1233,169328817659957),(1234,3383639),(1235,12545173129390964834357),(1236,3383607),(1237,2547993),(1238,1265545583842967574),(1239,279253417023766550),(1240,1581233),(1241,153937466810400),(1242,1949907),(1243,28789964822),(1244,129756332138641),(1245,2810137),(1246,855784545655636019),(1247,1540282755446104086),(1248,11437373172956055117855),(1249,139104932954332),(1250,139102180974737),(1251,186923151450197),(1252,16711868617),(1253,1013428127551529110),(1254,7969952822025367494789),(1255,1387144422915194909),(1256,31133049917344037193621526),(1257,126456656355462),(1258,1013429776953016372),(1259,16980123825),(1260,8486403092796035375156),(1261,32039744336098754963103797),(1262,9297884160865784561694),(1263,8006751685094735937600),(1264,139104597278908),(1265,139104932782281),(1266,9150310206077084893214),(1267,1040450275608510671),(1268,11400380605617169367072),(1269,16980345045),(1270,7637807818416556523665),(1271,3578961114515558866966),(1272,16980394180),(1273,188571949088836),(1274,16980582616),(1275,16711876821),(1276,118761685950614),(1277,127007955992776),(1278,16778797215),(1279,1013430876934242449),(1280,2548021),(1281,423386199433150486),(1282,16779108542),(1283,3416405),(1284,9297771570875100463176),(1285,1139534415213011140),(1286,229251731570724),(1287,227806659927749087301925576716),(1288,134155922415812),(1289,8375677594009993519254),(1290,972895730502197383),(1291,12986944727088527310875),(1292,7969952819276588228756),(1293,139102986608809),(1294,169328482099236),(1295,544992732268199953),(1296,16980345020),(1297,262470492037476332793191841836),(1298,1008892084880941089),(1299,16040542380),(1300,8375646055617254277252),(1301,1103491867922202676),(1302,968384434159108228),(1303,9335065932723455115348),(1304,120411020517511),(1305,1139547607807819828),(1306,120410818732189),(1307,3088693),(1308,1013428127954018461),(1309,8302030241949530955840),(1310,3800443658184346378295),(1311,423388948346871863),(1312,105015844151461),(1313,3416373),(1314,139103322087612),(1315,139101979771037),(1316,154485410668594),(1317,886458763938104537795170590758),(1318,3136315825087020679204),(1319,7563957791726800871560),(1320,1008921229388414992),(1321,3383655),(1322,1139534415280079053),(1323,1878047778421571637),(1324,139103322153148),(1325,120960977617050),(1326,1116971880478679073),(1327,1126020867819806867),(1328,1261061224729329681),(1329,9335174020763913715912),(1330,563009332753899549),(1331,138003206561927),(1332,134155586904269),(1333,954868682508214356),(1334,124259109773476),(1335,9003029041897000100018),(1336,169330361204789),(1337,1892578),(1338,2072814),(1339,436900846740611103),(1340,9003051559345247076557),(1341,139100905971886),(1342,1139531116677685405),(1343,129756332302509),(1344,1396149973036736550),(1345,139100905914525),(1346,2150158270771006118234128973406212),(1347,108202919607636519910301769),(1348,9224471039422762541239),(1349,3514711),(1350,1400667318371532822),(1351,1017930627264356485),(1352,1531277205324840989),(1353,864791192402665526),(1354,2040024),(1355,134155586871492),(1356,869299193499615293),(1357,841883855432555732500256227360),(1358,8486511172590022500448),(1359,16846364888),(1360,15973613741),(1361,16711868629),(1362,16845750444),(1363,26297162157928486757777430),(1364,130855776870576),(1365,69521204589670402503540870),(1366,29058400264),(1367,186923151433779),(1368,1697907642758242340),(1369,15973351505),(1370,7010605009111549714582),(1371,153938137784337),(1372,32947139699609123953328172),(1373,936861435925414024),(1374,66497856896837421320347788),(1375,99135754595085519187116073),(1376,18791800840),(1377,990912328638914717),(1378,16980394148),(1379,900812295524917382),(1380,9335061429123894853728),(1381,100067639189659),(1382,71333560125763489279221905),(1383,180875367694404),(1384,92368641007625),(1385,64685132308759918823678004),(1386,105563586043937),(1388,123709823844557),(1389,74961702832839809687953528),(1390,1135044007576961088),(1391,31433842382079912250097672),(1392,123708548423849),(1393,391859901523484704),(1394,15827783844637757161494),(1395,414377900465455126),(1396,154487558414418),(1397,20736819208),(1398,963849490866184201),(1399,1531332181376016466),(1401,9224227824150620070042),(1402,1396151622304055327),(1403,16980492478),(1404,127007888842916),(1405,1121513960731312182),(1406,100066162040855),(1407,3210062261838386896932),(1408,11437445226701668032534),(1409,12101951365465422479368),(1410,124259109470341),(1411,137454926880927),(1412,62870636653085369849487502),(1413,10367484533577982648346),(1414,900806792731754519),(1415,7674624745369370738828),(1416,1103502869683200157),(1417,990910679572783237),(1418,414377899525931030),(1419,153937466810376),(1420,130855843651729),(1421,139104597016740),(1422,1099002567986733211),(1423,15973441695),(1424,113260906021007),(1425,7084252354570109820981),(1426,2007278),(1427,118761685926023),(1428,9002984003701568995476),(1429,19931594760),(1430,10920940906132697063462),(1431,13208364209916567248966),(1432,124825649627337670324174870),(1433,1531292598621872157),(1434,9335169515514951745656),(1435,1531292598487629853),(1436,15503769766),(1437,120411020517574),(1438,9150553435095270719608),(1439,16778797239),(1440,423388948346871830),(1441,109960826789897),(1443,13960085677),(1444,130857387352239),(1445,995397782700515474),(1446,3394592769464886411286),(1447,3800443658184346378262),(1448,98967322140813),(1449,1013430327178428573),(1450,71937838568131166416920721),(1451,824256599485046934),(1452,130856984846512),(1453,75564874335441879278280861),(1454,123709488275606),(1455,66497856896837421320347796),(1456,1035937873579024425),(1457,1396149973036736543),(1458,1035945576267300947),(1459,108202919607636519171989542),(1460,1892521),(1461,5030552625516973389041000359534712),(1462,129757473218736),(1463,16778125375),(1464,9003029036947452944562),(1465,8301827554674377588872),(1466,15973490865),(1467,6494006103054195196039),(1468,134155586871497),(1470,8781690634856698331304),(1471,123709823819977),(1472,1556652),(1473,2048063),(1474,1387177409069375541),(1475,238050106138653),(1476,9297978755151536250903),(1477,1130537662727880868),(1478,1387247788216582197),(1479,11678351519),(1480,11437373174605322436639),(1481,414377899525931016),(1482,436895897662758920),(1483,2150190453584585897409895756611588),(1484,2072766),(1485,106115355779217),(1486,1787965339640979460),(1487,11474352243242302980118),(1488,15503909065),(1489,124830814715678308998627350),(1490,2072637),(1491,1134975279509610535),(1492,170428463505427),(1493,1116998822607650870),(1494,106115690315806),(1495,153933775626259),(1496,103374594950228149008785430),(1497,3394583749619435700255),(1498,16980123807),(1499,139104932700348),(1500,108202698242201285109932073),(1501,136903627808903),(1502,972895731106570441),(1503,972891332455989384),(1504,981897982156210240),(1505,46524744630104471983424650142250409992),(1506,62871559003799854209179781),(1507,869298093987987615),(1508,14647975838707683164191),(1509,1261048030589878294),(1510,1396149973036711967),(1511,869298093987192865),(1512,9150553421901131186296),(1513,124258304303237),(1514,136905573982409),(1515,869298093987979421),(1516,32038895664264827462058000),(1517,118211795820694),(1518,16980041887),(1519,2072807),(1520,4612068869479248314397),(1521,153936527171606),(1522,1387144423049437213),(1523,13208337187768711176199),(1524,153934379614213),(1525,869298644079050780),(1526,16980386011),(1527,207260089499656),(1528,544992731664138248),(1529,16778715295),(1530,15503851696),(1531,136904298913975),(1532,1892542),(1533,127008761372873),(1534,1135012121739755550),(1535,9003002018100078477460),(1536,12101532530700077023273),(1537,99135754568059523376398344),(1538,9003029038047702581397),(1539,153936527171616),(1541,139101711376572),(1542,76170185763930494244798588),(1543,71334740861516989099909265),(1544,262472306053458110236139733022),(1545,138551350992993),(1546,1135044558003863582),(1547,869294795519344656),(1548,1396146124410372127),(1549,2072783),(1550,7637744768021773295756),(1551,981902929958609095),(1552,119688268305299409180672066),(1553,4464575966839457521686),(1554,118761685950662),(1555,12618036865013211799574),(1556,129756332417223),(1557,118211795796118),(1558,108202698242201285109817351),(1559,9335169515514481582200),(1560,1581228),(1561,89464348038160787999891492),(1562,869299194304913553),(1563,959376134184804486),(1564,614066016483056349791782363168),(1565,8523368657784785150088),(1566,1117012568382709880),(1567,815248850004713617),(1568,16980025503),(1569,120410953269398),(1570,118210788769939),(1571,138004683088038),(1572,1892518),(1573,231),(1574,105015844151468),(1575,1409183),(1576,103915996831901),(1577,2287643984012358369288),(1578,995342251456725000),(1579,229261395533906),(1580,2398324448454615752712),(1581,1396163716931960851),(1582,824256599887757462),(1583,12953534641),(1584,118211594076231),(1585,118211593429015),(1586,9297978721614351212598),(1587,391846156621488160),(1588,9002857887516692086932),(1590,1013428127551529143),(1591,972894630655205523),(1593,2941209),(1594,16778772655),(1595,16980287693),(1596,11363757328498919055401),(1597,7674633752569565028492),(1598,16778649759),(1599,53198639737299335484866695),(1600,963857187447693335),(1601,72241804197143180798927044),(1602,1396151622304153631),(1604,11437445232199360462895),(1605,421967749342159459622661963987299036446724),(1606,13208337187768711651407),(1607,129757875929264),(1608,13208945174268498165798),(1609,1076486768202145926),(1610,15503999174),(1611,62265583384414002768642182),(1612,16980590812),(1613,544992733207724063),(1614,14020088505352483135548),(1615,15503728817),(1616,13960323248),(1617,16980148388),(1618,8302003224201265709204),(1619,9297983259302731743356),(1620,309517048717031858147919454238),(1621,3468379732013882802207),(1622,123708816752797),(1623,1116985074954018856),(1624,62870636653085369849487496),(1625,8117553797861740028052),(1626,134155586674861),(1627,134156258173092),(1628,136905037242564),(1629,1134999471584190504),(1630,1013428677710028960),(1631,1556591),(1632,56826646987983072070380302455825514500),(1633,2535563671855448907461402672087084),(1634,16711950549),(1635,12752134319),(1636,1040455223679312073),(1637,5030547674664027125569636388749432),(1638,123709488177312),(1639,9335169517714511872120),(1640,1540278906820018231),(1641,129756667912356),(1642,3088695),(1643,1126034062765080754),(1644,1126036811544150194),(1645,32038895686789422534418462),(1646,1892550),(1647,9003002018649834406021),(1648,9187469459386929922181),(1649,188022595969055),(1650,1013430876934234269),(1651,1013416031648350367),(1652,841824919413315714203384856580),(1653,909375),(1655,69521204589670402503540935),(1656,1531277205324726301),(1657,9298172442926567202940),(1658,1556655),(1659,1387177408666705956),(1660,76472860120867245636517928),(1661,16980385949),(1662,28412966787180675398361096),(1663,933471777132081942896702652424),(1664,153933708501014),(1665,14905446628856175190060),(1666,123709823836361),(1667,9003029034199143522468),(1668,279253417023766559),(1669,123709823385745),(1670,89464348038147043567673352),(1671,127008761307337),(1672,2048231),(1673,1400671166997897238),(1674,169328817692725),(1675,18858582120),(1676,2072796),(1677,66527433064470),(1678,1695934),(1679,35737819324447),(1680,8818611126460476784800),(1682,16980590780),(1683,8043649714781443809426),(1684,7933032301282316247190),(1685,3800466176181677662239),(1686,1261043631872196616),(1687,139102986444957),(1688,1261048029985816593),(1689,206716306792489),(1690,16980541660),(1691,16980435108),(1692,1261055728781877256),(1693,13909313462568936325175),(1694,16979976351),(1695,127008694149296),(1696,153935990300689),(1697,153933574184968),(1698,123709823377553),(1699,1531292599292977237),(1700,8301994214252627624093),(1701,2072639),(1703,16980123837),(1704,19948899517284195091136516),(1705,19932323944),(1706,123709555220625),(1707,13208724497886757011494),(1708,139103322153161),(1709,1013430876733251744),(1710,206716307038249),(1711,53332153114655),(1712,16711950537),(1713,423386199433338912),(1714,1139544860908699805),(1715,7121298999746992775313),(1716,13208364209916566986790),(1717,36574064795469738422878230),(1718,20871848040),(1719,118761685704851),(1720,810733704968315012),(1721,869299194305052705),(1722,65289927286993155009855620),(1723,1067459227310989472),(1724,129755526832261),(1725,423386199433150495),(1726,981897982156275784),(1727,12618036865012607639574),(1729,119687567288493311217205314),(1730,137454926880940),(1731,869291495843684413),(1732,1022421581635739802),(1733,1396163717401862197),(1734,8265123243004034785401),(1735,1139532216055480348),(1736,170977615298596),(1737,11437445230550093045801),(1738,8707818078075520057476),(1739,153933708402696),(1740,11437445230550092947487),(1741,1261024939570503688),(1742,186930197921877),(1743,9187514494833447780552),(1744,7121298993149788815517),(1745,4464575984431777882153),(1747,954875284611965077),(1748,6247244621162532862840330309050374),(1749,1013427028106674333),(1750,71939609054679745840807944),(1751,4219246329085289787507094672441476),(1752,2150190453584401461496005454520324),(1753,1949759),(1754,10920940906132697063460),(1755,1035941177416278183),(1756,972891882211803271),(1757,15237474523479968129046),(1758,130855843791021),(1759,74961702841849758124073117),(1760,1035941177416278159),(1761,8523251546600273862791),(1762,1837514832556367876),(1763,1139534415614607388),(1764,7647037933447683301783553440145460),(1765,990910679573217413),(1766,16980344996),(1767,119860794826885),(1768,1531274456545697797),(1769,2150158270771006118241827769647143),(1770,544992732268175377),(1771,153937466695687),(1772,129756332417199),(1773,10367534088020646502422),(1774,1012738319093439253098075930628),(1775,569520426900938313425690534038),(1776,53803323994527478711566364),(1777,15973408927),(1778,15503646879),(1779,1387137825308483613),(1780,129756332138661),(1781,89464975227449398050234376),(1782,108205871086688311559249961),(1783,114363102265517),(1785,1135013221117165622),(1786,74961259836229473207877752),(1787,507587455961990950708201242668),(1788,1121502421362065448),(1789,134156258173124),(1791,15503728799),(1792,1121506820348444726),(1793,144295676237479092629783422816950273032236),(1795,119861063303365),(1796,1135026966690889852),(1797,1035947774888738918),(1798,1878069769795158045),(1799,869283245211238428),(1801,15906382015),(1802,134155586609316),(1804,13154754724),(1805,13154754729),(1806,1499308),(1807,16778625183),(1808,1433759),(1809,262469585601320996809321267222),(1810,1261048032200409105),(1811,1040455771220181158),(1812,6198808639032118452264),(1813,9224362942036186472595),(1814,8523220015354763010198),(1815,1396151622304178207),(1816,1261024940040306696),(1818,139100905988253),(1819,7674732831760427630725),(1820,1008911878036856928),(1821,864791192402862134),(1822,864777998263328798),(1823,7084207323526202368121),(1824,53199193144132843315757192),(1825,16980041885),(1826,1261055726500159496),(1827,9335115477815639122096),(1828,12483698857),(1829,62871558931741709610090631),(1830,1139531116745236676),(1831,1013428127752855750),(1832,136351657033781),(1833,3468379732013882802198),(1834,10330613578273650974737),(1835,15503728823),(1836,1117002668415320073),(1837,876646),(1838,86871082803233),(1839,105563720646689),(1840,7342659925882862485639),(1841,1062963875161890992),(1842,109962438246409),(1843,1013428127551529120),(1844,1261030437732663313),(1845,8302016736099391078601),(1846,69521536635568977767620768),(1847,65894427130824315821506694),(1848,4464580474287509782550),(1849,2150098842696874520912291057254404),(1850,1013428127148810399),(1851,127008761372879),(1852,968382234062151812),(1853,1387177408398270493),(1854,7416370328337436999816),(1855,68009752068149049088393352),(1856,1892487),(1857,604182749292372207810809282765),(1858,1139528367697477686),(1859,4612077878326361038870),(1860,3579051196404717658141),(1861,16711950551),(1862,186923151433747),(1863,69521167673662057521266822),(1864,8486470657790193090694),(1865,8486470657790192959511),(1866,1035942826683719814),(1867,38219868955832237454451746487007330438),(1868,1013428677441593504),(1869,1013430327178862752),(1870,64986515087324403345891473),(1871,73752777022235678772707524),(1872,8117540287063797563573),(1873,153938137702422),(1874,136347764326487),(1875,10330613560680525324305),(1876,75263934301249864729862228),(1877,65289853477487868126593156),(1878,31132533327436932286955527),(1879,1076479072627450006),(1880,995412629462950021),(1881,544992734415757344),(1882,6936696433976968110220),(1883,1387177408263913501),(1884,8302021238598835544212),(1885,73752555643291296035217556),(1886,968391031363133587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ae2758cc91075 0x191c56bcb6911a9 0x1e7c2fe84eb11ee 0x2752275c4a91182) (w 0x230427585fd8b62 0x1e7e2c68d1089d7 0xc4c48286f313aa 0x241428086f29183)) (q (w 0x107c2634af18626 0x2c9c74a4427884e 0x17e44ea8b3b0b16 0xc4c482870511fa) (w 0x15522c5caf11182 0x17f437948c1936a 0x447c8313120a 0xc4e275858b11f6))) (q (q (w 0x240c47e85f91529 0x132c46044eb8626 0x158c612458b899a 0x1bce32e8dfa8bfb) (w 0x834478870909d5 0xc4e18989030406 0xaf40e480a30045 0x13ae60f855a8047)) (q (w 0x359a578c503032d 0x70c74e4b4585a6 0x181c189860296f7 0x146c072824c9813) (w 0x1bc21a87cc984b 0x31ae38488fc8f9b 0x2eec24980d307e9 0x16f441d44938bfa)))) (q (q (q (w 0xa8600782a08bfb 0x34c25ddc08b1839 0xe4422e4c71837a 0x27c064445d88be) (w 0x2e6c1b88abc990f 0x105c5ff4abd857a 0x19c5f84b9b8d82 0x381c32d84b897ff)) (q (w 0x124c2294ced811a 0x124e28b856319c2 0x17f2513ca271b09 0x29c454845fd8b62) (w 0x206c503881f0e4e 0x306c5178d1894e3 0x1c1c385896f12ca 0xbc2588418945f))) (q (q (w 0x1be436d8e48805f 0x12f42a444b18d1e 0xd041378c4c897b 0x13e627c8e4a84df) (w 0x4e418e8b210331 0x3994094454985d6 0x8d4152868e9643 0x19bc22181fd0996)) (q (w 0x313666e8e811892 0x22620980890971 0x3de07b80fd0e29 0x14b4295849d0801) (w 0x127621d875e81fb 0xc7238fc31b0e3d 0x348e10f8b49053e 0x34c60098b790885))))) (q (q (q (q (w 0x1b0c307863b09a2 0x3536290851f001e 0x10646b3cd0f0025 0xc0430c8615095e) (w 0x2c361860f06a2 0x148428f851b0d52 0xc5c6a6863886a3 0x34c218bc60f06a2)) (q (w 0x18e418e84d10226 0xd2c36e800f0c76 0x183c17283170d62 0x12bc6b3434b8d86) (w 0xc0c60286190c2a 0x1b741a5871f01ce 0x183c18b86b1163a 0x97218bc6c305ca))) (q (q (w 0x1b0c307821f196a 0xc0c70a434b862e 0xb940698d2304ba 0xd4630783170d86) (w 0x7d430a827d060d 0xd44713827d8d86 0xb9430783170696 0x9742918b70862f)) (q (w 0x301432e848f060e 0x7e45e986150886 0x25c21a5c6c30012 0xd2c1fa43518e12) (w 0x18e431b8b490442 0x19bc18b82e50c1e 0x301424e83f28697 0x7d413e86190066)))) (q (q (q (w 0xc5c36182e50c1e 0x9f63618cb48067 0x127630c8b0507e5 0x18dc11083f503f2) (w 0xc5c361860f0c72 0x3252110c66f0696 0xc5c24e81f907ea 0x1d7a1a5c6c30c1e)) (q (w 0x29bc37844418882 0x7e430c8415001a 0x1b0c172803307ea 0x183c220834b062e) (w 0xce1108cdd087a 0x136422a8ac10c09 0x1b0c0fa8d068443 0x238400b88e2862f))) (q (q (w 0x1f6c59189308697 0x381c30942f785ee 0x11562868be08883 0x25e2220c6c10881) (w 0x12e224ec96d002e 0x16e415044af96a2 0x148628c853f0a72 0x148e2d885bd01a1)) (q (w 0x18de360840b0de5 0x83e217876d041d 0x19646fd85511a6d 0x15465b488d8885f) (w 0x335a31dc6230621 0x16f442646f18d82 0x2a3418846f38b62 0x2b2238fc50d020e)))))) (q (q (q (q (q (w 0x14c2a9475f8b7e 0x1db60e589ec8aa7 0x2a5a546c6d9167d 0x15943ff4a978d6a) (w 0x2b0628b8ca48fff 0x2afa45ec6b51179 0x9bc3194abf8c8a 0x1b3e1d786ce8c67)) (q (w 0x20a022c045041d 0x191461940838386 0x2af60e78abc841f 0x55a1bfc37f1269) (w 0x40c75641578562 0x50e1f58142926b 0x2f0a564ce97088d 0x19044c54b0587d6))) (q (q (w 0x190448a4b2392c2 0x130c0224b49921a 0x2c5c6688999045a 0x1434000873f1002) (w 0x1b9c2954045820e 0x1145218a071346 0xb645cf830f061a 0x1532022c1070a1a)) (q (w 0x1cfc286812903d2 0x9d40bc41e99002 0x2db20b8cb5102e2 0x12bc060422d8cba) (w 0xb245a344af8cb6 0xdbc1be82c0968f 0xb061698c3510ee 0x3372508c4071421)))) (q (q (q (w 0x440068b7187ea 0x196c0b04bc38026 0x183c2808d0f1786 0x30ce36c8d1082c3) (w 0x2312227c44f17c1 0x30cc0b04c958b6a 0x23b4321898a82c3 0x32d62da8140994b)) (q (w 0x1b9c1f381a515cd 0xcac441833f06a6 0xb3c348865d1336 0x41c280850d1102) (w 0x1b943c98c1099af 0x13a41d2815d049e 0x1f743da8019026a 0x205440c8ddd0e8e))) (q (q (w 0x316c36883fb1026 0x188423b85e50622 0x15c20d84c30c46 0x1d5c4d28b1719a2) (w 0x6cc0d387a90e8a 0x2b9c3fe87f30ff2 0x335c2d68b331682 0x428685e70c86)) (q (w 0x1c1c08385010896 0x22cc1db82c082bb 0x6940d981a710ea 0x16b447f824f95ce) (w 0x5744c38895008a 0x1404225850d196a 0x41c048857d02c2 0x197420780988583))))) (q (q (q (q (w 0x1a4423b80cd03de 0xb4403b88f10836 0x26944338e7b19a2 0x1fcc0d281b30e4e) (w 0x16b45998ae70ffa 0x266083850d110e 0x2b8c3118b830621 0x24ac0838b9f074b)) (q (w 0x18140d287070002 0x190c46c80990b6a 0x438382c11252 0x1b6404881610a02) (w 0x24c41e781268133 0xc3c16c89050656 0x269466886230622 0x1ff43f987a90e8a))) (q (q (w 0xb06083864311da 0x165c30281a50749 0x41c1608b9f0a56 0x5c04c89911316) (w 0x58428080010a1a 0x23ba04cc6d90122 0x1a441958655089e 0x241c65a82cf110a)) (q (w 0x246c280850d0e0e 0x245432188d7002e 0x26604c800102c2 0xb06494864311b1) (w 0xb1416087071949 0x1bf41dd865d16da 0x5c04c8a8d0db2 0x387204cc1610002)))) (q (q (q (w 0x19d470484071c36 0x23b404c85010962 0x40b0898b0c86 0x18ec57143a5802e) (w 0x1c041ae8e5f0732 0x6c433a82cf05a2 0xf346c5435d820e 0xb3c4828931067e)) (q (w 0x3824060887703de 0x246c0838b9f06ba 0x262c32188ed074a 0x400b899112a2) (w 0x23c21aec09902c2 0x201c3838727143a 0x106c71d850d19a2 0x101c167824308ee))) (q (q (w 0xe9606081ef03c6 0xcfc0f486e70e41 0x41c1f9832b1076 0x4c00680111782) (w 0x26428681b10212 0xd74383850110ee 0x2f0433a84b083d3 0xe9416780990e0e)) (q (w 0x7a60f4850106ba 0xcfe0d8867516e9 0x5740e98cad01a2 0x239c38388d90132) (w 0x2d320aec35d02c2 0x5742cd81070a1a 0x2aec06843a586ba 0x227c58b82db00ae))))))) (q (q (q (q (q (q (w 0x2d043fe85e10e8a 0x166c1d2841b0a56 0x41c38388d902ba 0x140428681e911ae) (w 0x576048835d0132 0x74c656833f1c15 0x22542d6824e83d3 0x41c38382c103d2)) (q (w 0x261c48a804511fe 0x2440ae82290c86 0x140422580010a1a 0x1161ae809902c2) (w 0x1c1c70e8b471251 0x1141ae81610a02 0x9b406080d082bb 0x2a845b68675058a))) (q (q (w 0x190c70e85010cba 0x40ae80450132 0x26664f8bf4808b 0x1a9c55282910c71) (w 0x13bc27d8bc282bb 0x5863378c331542 0x1b6412389d30df9 0x1064004800d0052)) (q (w 0x7b434884ef09f6 0x2344162865d1c36 0x1c1c490416182c2 0x1140b08e1c83d3) (w 0x2a92127c5250002 0x19bc68887010fda 0xb0627784d68523 0x165c2da86e105ed)))) (q (q (q (w 0xcfe16c850d002e 0x441aec6d90df1 0x28721d2c4ef09f6 0x38f45c443cd8dc2) (w 0x1e544d4830d1382 0xe9425842f785ee 0x1140b0829111a2 0x35f21d2c5250002)) (q (w 0x2b2274ce0b0c82 0x135c347829d05a2 0x5c17b40ad89de 0xcfc715429d85b2) (w 0x7c44ec8491053a 0x2d2446881e303de 0xa76000804509d2 0x230c056835d09d1))) (q (q (w 0x1c0429483a5088e 0x58414888d10a8a 0x2b600080450a4a 0xbde44686411129) (w 0x1f6c38389451171 0x2f8449843a5802e 0x5c00082f7074a 0x5da1d2c2d90a1a)) (q (w 0x1ab46028619005e 0xd242da8b1114b6 0x6944d944478682 0x369c30b86810c0e) (w 0x165c29587fd0e8a 0x30142bb86ad14b6 0xe944ec86c3060e 0x14343638545088e))))) (q (q (q (q (w 0x19d4274824f1692 0xd24294899b0522 0x19dc12e83470682 0x1142928161015a) (w 0x3cc0bb43478002 0xe9419f876b012e 0x7c414e89d9001e 0xd041a381e303de)) (q (w 0xe644cd85290692 0x9741278b4911a2 0x19d42748677154a 0x14940b08291015a) (w 0x17fa04bc001008a 0x25c5c040ad8aee 0x114000852502c2 0x151436380ac812f))) (q (q (w 0x114292809709f6 0x7bc1e689d8815b 0x165c256861703c6 0x2d2404b865b015a) (w 0x584127829111a2 0x114000850d0a4a 0x258432388ec808b 0x33242038e6a812f)) (q (w 0x12e2056c7ff112e 0x3a3a079c0930cc6 0x31a2127c00f0226 0x1b1475c814d1a4e) (w 0x248c02289248523 0xdac17c429d925e 0x19645c58d24867f 0x23427c43478d76)))) (q (q (q (w 0x17042b68ce48693 0x13c427e8d7c874b 0x16c42de8d7c879b 0x10fe072843e888f) (w 0x152c261828b1c05 0x26946688d8b061e 0xa2e08382d91352 0x16a42cd82050f95)) (q (w 0x4341878cd10a96 0x281c4d489a50a56 0x41c286873f0e7a 0x2ce44ad410d85b2) (w 0x33440fe82050836 0x14344d489a5061e 0x316a261c10705b2 0x287407e822b173e))) (q (q (w 0x17426187950fe6 0x25740868dd70252 0x2584083850d1266 0x17409440fd802e) (w 0x3f419688f68987 0x248446f804512be 0x1d0c2838b2089af 0xc446be87a7192a)) (q (w 0x256c1cc8675040a 0x237c68886fd0df2 0x2a82274c1c7195a 0x1b646be867509de) (w 0x71c5c78cad09d2 0x1c02274c1071c42 0x19d434786191482 0x149c24a83fb1afa)))))) (q (q (q (q (q (w 0x2f246718c210fbe 0x281c3a18a8b0a0e 0x1e8c3d384291686 0x8146cc871f18a6) (w 0x1b6c36c8a7312b6 0x1434499895d0d4e 0x28ac083801712c2 0x35f227cc04501fa)) (q (w 0x1dac37c85b50cea 0x2f2467187df092a 0x10a45a187431516 0x366438f8c530f4e) (w 0x41c499895d040a 0x10a4688895a8853 0x24844a081ab09f2 0x13a447b88ab065a))) (q (q (w 0x257c46f890d01fa 0x26c05d4429808a 0x2d0c0f382a7010a 0x3454397878310da) (w 0x12143b587e305fe 0x24e452187330ef6 0x165c2d4859b0bc6 0x2b9c729873f0e82)) (q (w 0x24841b081ab024e 0x404191832711ee 0x237c499895d1156 0x2584022895f0a1a) (w 0x35f2042c151002e 0x32b436c80bb9a3a 0x2140e38bf30786 0x78c30a40858852)))) (q (q (q (w 0x198c19188f71d6e 0x1a9c36c8d1d1afa 0x2fcc1e18e1d0d3e 0x4040d38e868853) (w 0x135a274c01712c2 0x10a4486810700d2 0x1d1439384e91156 0x2144468b370ffa)) (q (w 0x257c00b89610a1a 0x3a643034069808a 0x10a60858972810b 0x382226bc10b1135) (w 0x13a634f86d91422 0x2eca091c1230f39 0x27cc61344f98732 0x33bc4a345278a1a))) (q (q (w 0x149c22b81288bcb 0x143461388070e8a 0x21ea22bc96112de 0x15b4366462180c6) (w 0x262a311c6b512de 0x1c6b0845716d2 0x25ec08386230a4a 0xca4498891b1d16)) (q (w 0x1e4c888ed0662 0x115e1cf806719f9 0x27ea301c5c10c05 0x1c1fe898b10b2) (w 0x25ea311c44b0a8a 0x35844b0862301ba 0xc8c10646238d6a 0x2f8a31dc6231236))))) (q (q (q (q (w 0x1b862868c271376 0x30042c284bf098d 0x26943ea852d132a 0x1cfc39e8741140e) (w 0x161621186450a1a 0x1c7e2868acf157d 0x1c865f986ab1bbd 0xc9c49881b51136)) (q (w 0x40445c8585025a 0x1b8407a80fb020a 0x246c11489911316 0x25ec00380670c46) (w 0x16162b6896f0ace 0x3254704865b0935 0xbcc00382290a0e 0x18ec2c2860f0d6a))) (q (q (w 0xc6c041449b92c2 0x13c43388aa10c72 0x21ec44d88b90936 0x246c0dd81b50356) (w 0x25842c2860f0c46 0x1cbe56e891a8937 0x71c66c85930ec9 0x5dc0b880df163a)) (q (w 0xb5c44d83530062 0xbec3dd82ff03f6 0x32e40f18b5104f2 0x271c1fd85970806) (w 0x1cfc5218a070a5a 0x1cbc1e4849b025a 0x8a435a85850c1e 0x1c4b080670c46)))) (q (q (q (w 0xbcc2b3897b0a1a 0x2a542b6896f0c76 0x15c457840079ac2 0x5c620b8ac081bf) (w 0x5de09d85b50b29 0x27340fc86ad14d9 0x100e2058c6f101e 0x126e28c85b10f6d)) (q (w 0x264c022860d12dd 0x36cc2a14585800e 0x1cf44d48403120a 0x15c0258b171906) (w 0x102c24d8cf30b0a 0x25bc2b581070c3e 0x25ec0038993008a 0x126c67984728807))) (q (q (w 0x25bc2b584030816 0x25ec0038993008a 0x16160de887a8807 0x39f22c9c1b71a35) (w 0x1144c946238116 0x17a4573463b800e 0x23b22f4c50d1406 0x395c4c58643064a)) (q (w 0x304c2f481071236 0x264c000863b130a 0x1d1e71083708bd3 0x6f443d83b7186a) (w 0x6dc44d81bf1262 0x26142f481ad1172 0x384c4a545e98c76 0x22e23b2c2cf1216)))))))) (q (q (q (q (q (q (q (w 0x266428285df1632 0x1e9c0308a8b10f6 0x24c40df831118a6 0x41c31d8985065a) (w 0x17a4191891b040a 0x1a9c13e47839b66 0x2bd23c9cb8f0dfa 0x1ed608385df1a26)) (q (w 0x18423689b910f5 0x19740fa8c530c2e 0x22e43c98b8f0732 0x8143c186770f6a) (w 0x24c448d81bf020e 0x18ec4c2832d0646 0x1e0e2f486b50d9a 0x1e4e08382051c45))) (q (q (w 0x241447689511322 0x1ede625898a8f6b 0xff44b087830f6a 0x246a3c1c7b711da) (w 0x24c42f48783064e 0x1ede36c86fc8f6b 0x18d631a877f0449 0x196c20387170c02)) (q (w 0x19dc3db8e0909ee 0xf0c68e8bf91bc6 0x3d408088b90c03 0x18ec4c281bf1406) (w 0x17a43da87831236 0x10242cb84b88eff 0x3d4653827115ce 0x180427b80d70cc6)))) (q (q (q (w 0x1edc68e8e09037e 0x177c45c83c31c3a 0x18ec4c2850d0efe 0x1ed42f487831236) (w 0x18062b98a9484e3 0x17a431d85250a8a 0x315c39f427184e2 0x6fc28685ee8eff)) (q (w 0x17bc194891a8bdf 0x18ec4c289511322 0x24c22f7c2710bd2 0x9c42f485ef0662) (w 0x17a4197820c8bdf 0x322138c2710bde 0x11ac66e463b896a 0x203c0fd80e708b6))) (q (q (w 0x1b431b8af900e6 0x190c4c580970816 0xba4378445b91da 0x30dc659880f0b1a) (w 0x1464205860f17a6 0x22e42948a0488d7 0xc5437847838bbe 0x40448d88b91c5a)) (q (w 0x1e0c44580f5020e 0x16e42c6889b036e 0x11ac0fd8031049a 0x10cc4bd8e090a32) (w 0x282423b85610836 0x2844036845b08fa 0x1b0457c840b0c6e 0x190c4c586470a4a))))) (q (q (q (q (w 0x1b647680970a0a 0x17a418acbfb12f5 0x25c363806d12de 0x23b4321898b0c1e) (w 0x14fc2338cdc80db 0x14642058af90062 0x1b0450884ed1c12 0x1bea22dc27112de)) (q (w 0x246c6d6839909d2 0x6f422d81fb0066 0x14042768681130a 0x1b046fd863715f2) (w 0x1b443d80610816 0x190c4c5827112de 0xbc222dc09711da 0x22e40058b1f160e))) (q (q (w 0x14644d081fb0de2 0x13a4704841b08d6 0x343c7408cdd0cde 0x284431b8af90c1e) (w 0x1b443d80610d82 0x190c4c5827112de 0x1bc2005c09711da 0x382417586dd0a32)) (q (w 0x183c1568d0f04ba 0x1b63608a110c6e 0x126c2b580d51c11 0x284422d800b130a) (w 0x9c44b786c10816 0x23b4321898b012e 0x190c4c5860f062a 0x932005c8ed012e)))) (q (q (q (w 0x164c018889b0b72 0x14644c2846b03f6 0x246c70481070936 0x2be431b806d1422) (w 0x25ec138896f0d82 0x337421b84330876 0x3a044c5406d8016 0x143c28884c6812f)) (q (w 0xc5a06ac5310a56 0x155c704857b0822 0x1edc35386a91862 0xab645c8c1505b6) (w 0xbc609384710259 0x228218ac9491209 0x69460444378352 0x27541a686fa8877))) (q (q (w 0x29cc3378c330d4e 0x107620e8c0288b7 0x11ae4d489a51761 0x2afa209c4130a75) (w 0x358447a447187f6 0x2da447f44e98c3e 0x16d430244e989d2 0x1a3c65086751076)) (q (w 0x389443182d10a0e 0x834599888306c6 0x41c363820311e2 0x201c4008a070e8a) (w 0x23e428684e919a2 0x2b8a1b1c8ef198a 0xd8c47b85710876 0x331447c88ef09d2)))))) (q (q (q (q (q (w 0x1d146a043638652 0x141c60088630fb2 0x191422588f509b2 0x2ba4096443b91fe) (w 0x19c0e386050b2e 0x2cca274c8a10a1a 0x13a20edc88303b6 0x23c40dd81db0876)) (q (w 0x235403386c70406 0x34e2274c20d06c6 0x2eea2f4c1010e1e 0x20c656883b0596) (w 0x76a041c1cb192a 0x23c41068883036a 0x185a0edc6c70406 0xb040638683158e))) (q (q (w 0x29404388351c6e 0x454087883b1062 0x30240418cad0aa6 0x218c0e581db192a) (w 0x10ec2f488a109d2 0x23c466288f90a1a 0x235403386c70406 0x116c22588f506c6)) (q (w 0xd8c36382030666 0x20c6b088f68107 0x31e35185e48107 0x31ac0418e8b11f5) (w 0x1b1c10188f1041a 0x24240138a6c8107 0x197434441db8d5a 0x83632e89b88407)))) (q (q (q (w 0x356a160c6471801 0x22c5874363839a 0x116e0e087028877 0x13a612e8aa51511) (w 0x240c383870b0991 0xbc14044c98106 0x19ac0fe845a8bcb 0x1afa22dc62b0c5e)) (q (w 0x4042a745e98f8a 0xc9447988d48a9f 0x2fc235fc4c911e2 0x318c31746dd8202) (w 0x1a6c2858697061e 0x1c1418a88f08e07 0x23f404189030e16 0x132626488f0862b))) (q (q (w 0x20c48189d91b91 0x1e0e47f86bf11de 0x10da230c05f08c1 0x1b640318cff13fa) (w 0x141c4ea88630a3a 0x10de18a84c909b2 0x13243dacb471861 0x1da40d28d1a8f8b)) (q (w 0x151406d855f1812 0x14940418903062a 0x19d45ba868e81b7 0x132418985fd0ed3) (w 0x13bc3b445fd862a 0x2b5a3b4c3150992 0x2dfc47b878300ce 0x41c2fe8bf1062a))))) (q (q (q (q (w 0x23bc36480db11f6 0x1f2e04189030d7e 0x30cc4ea8343066d 0x1f2c0d28d5b0f06) (w 0x240c2fe83150d92 0x132406d88fb0106 0x2b4c48147838d7e 0x1da43c18b7f0106)) (q (w 0x36e06d83150bfa 0x582189c3130f89 0x240c2648c3115c2 0x22822fec3150106) (w 0x6940e68d1b01fe 0x341447b84370c0a 0x23542fe86c90626 0x23e402288f311f6))) (q (q (w 0x240c18a84c901b6 0x20e35f88ef0106 0x36e03181a917e1 0x3702189c1c71a91) (w 0x2f34457431589a6 0x1a3221bc399076e 0x19d4277870104de 0x34942d985c312ee)) (q (w 0x13263698c990cb2 0x1a6c34b84371aad 0x81430285970a56 0x1ea45038a530a02) (w 0x190c42588431082 0x140404c89731aba 0x29941b888908bfb 0x2db44cd865507ce)))) (q (q (q (w 0xb3c00f8ae10106 0x7e2fe88e30656 0x1ea421bc43707cd 0x1b2446e884b06a6) (w 0x25cc041864105b2 0x17f63b2832b059e 0xe641db8d99115d 0xcdc67a836e8d7f)) (q (w 0x37ac15286bf07ce 0x1ea43bb8c4d12e6 0x191c03386c91096 0x7c4ab85fd11c6) (w 0x25ca00fc3090d8e 0x183c5be45fd97f2 0x6a445746bf8cde 0x1b6c03089fd0c9a))) (q (q (w 0x1da61698c5f10e2 0x18bc1b884c50509 0x22442d4859b0c5a 0x79c59b852b1b62) (w 0x345434c869b03ca 0xf9c1a988dd05fe 0x1c9c5038a530ed2 0x190c42588431082)) (q (w 0x20c47189731aba 0xc7c1d883251cae 0x24ec4ba801f1222 0x79c6d88d56803f) (w 0x237417f869903ca 0x2a64321893b12ea 0x21043938a530ed2 0x25cc6ae86431096))))))) (q (q (q (q (q (q (w 0x238c18f8e570106 0x1da63638e50850b 0xa941698aed1bd5 0xdbe1b780828f07) (w 0x1ddc3c1876907ce 0xa146ae89111096 0xa165fc897311c6 0x126c4ab864111b9)) (q (w 0x244416c897706a6 0xc9404184b707ce 0x19d4142832b059e 0x25cc00f89630cee) (w 0x357200fc70117f2 0x1afc4b98d9919aa 0x21c2142c91111c6 0x255c283864101b6))) (q (q (w 0x1d9457089730d22 0x317c32e80ff050a 0xeac4cd8911115e 0xe641da83b1076e) (w 0x25ec3838925003e 0x25244bd401f8992 0x25c43858705124a 0x140404c401f803e)) (q (w 0xeae1ee801e850b 0x39ec195c32b0105 0x190c39f88e31486 0x22440d28d1b024e) (w 0x73445780ff03a6 0x25ec00f870512e2 0x14041d344b79292 0x184321864c874f)))) (q (q (q (w 0x21c40d2832511c6 0x12dc488801f03aa 0x25244bd870512e2 0xbe200fc3ab0bfa) (w 0xeae16c835f13d2 0x1c2c4bd84c912e1 0x7e00f89250e0e 0xab225bc0e71819)) (q (w 0x3fc2fec6c717b6 0x3b444d859301ea 0x41c5ff4769930a 0x6dc0838d1a8f07) (w 0x1845f847c5930a 0x73c45c887b01fe 0x25ea0e7c1a5038a 0x3d408380ff0bfa))) (q (q (w 0x26140de806117e2 0x73c5f581eb10f6 0x23b46f9800b1136 0x17f6307827c83d7) (w 0x15c4b0862310f5 0x345c0958bcb1d4e 0xedc45c80ff035a 0x7ac44d81cf1336)) (q (w 0x2c4768df3130a 0x22e4734887a839f 0x7ae4cd83b70116 0x7aa3e5c5fd0751) (w 0x3b42e081791a2e 0x28e44bd810703a6 0x1f7609c8c5e83d7 0x22e473482d310f5))))) (q (q (q (q (w 0x17040b983e70fba 0x41c0f58d1703a6 0x3b40e78a3912f6 0x2c4768beb1136) (w 0x8146b541739be6 0x7ae2af8e9a839f 0x1e0e3c1806d12c1 0x1f123eec00b11da)) (q (w 0x25ec1fe89610806 0x25843b4889c8807 0x1f1664d88b88ed3 0x25ec20187dd1315) (w 0x22e40d387c48fbb 0x1fb60b98df30016 0x37cc00587dd02e5 0x29e470447dd91da))) (q (q (w 0x1ffe201898b0d8a 0x7d40fc80471b5d 0x67c06c82910242 0x29427884870eda) (w 0x181c29b85350f96 0x54418484f10c0a 0x2c201898b0fda 0x6cc43d88ed1be6)) (q (w 0xf9a090c1730fba 0x342a0fcc37b058e 0x2c09087ff0b62 0x6cc43d88ed1be6) (w 0x1e0a090c1730fba 0x262c0908985036e 0x2c476897b0806 0x12da090c1731be6)))) (q (q (q (w 0xa4644e8561142a 0x6842ae8bf90629 0x25841db8bff01ea 0x145c4c281b70522) (w 0x203c25b8170858f 0xb1c5ae8111022e 0x2c47687ed0242 0x2c364412182e6)) (q (w 0x4840d2806117de 0x2ffc3b4417191da 0x6940b8887b03aa 0x37cc005812107ba) (w 0xa44156417191da 0x3d407f88b9039a 0x4841ee86c702e2 0x2fe44c541719be6))) (q (q (w 0x4841ee81710806 0x23b46f9800b02e6 0x48419689928243 0x5c62d2896e8243) (w 0x39020b9c66b1541 0x155a148c371157a 0x255a156c19d0bf6 0xcc04142c78216)) (q (w 0xb861708e728067 0x100e4bd827112dd 0x243a2fdc32d0105 0x336a3b4c8a314ee) (w 0xc3c2a587af0306 0x268c0838d8b06d2 0x1d143d4850d05b2 0x1fcc4d287fd0e4e)))))) (q (q (q (q (q (w 0x177c3b4454b9a8e 0xdc41f38bc7175a 0x195422788850cee 0x305c28286910d1e) (w 0x152c46b8ab710ca 0x14346a387fd0e8a 0x384c34847698792 0x1e0e169850507ce)) (q (w 0x1a9c4cd8d210df5 0xfec30b86190cba 0x21c40de80611726 0x1ad419888e30f06) (w 0x127e24f85308f07 0x28741a981e30f05 0x10da3c1c5a31346 0x1a4432a86e906a6))) (q (q (w 0x21c434982d30a0a 0x1fec42b8ab70a56 0x1e7439389a90e86 0x2bec16c87830f2a) (w 0xf242d1876911c6 0x77a21bc3270662 0x1bac6a78af71a42 0x10de21b840303bf)) (q (w 0x21bc18789ab1ca9 0xf9c4b382d3040a 0x26da375c10717f2 0x362c45687a7035a) (w 0x23843758399076e 0x1bae08382d90662 0x21bc1b8850506d9 0x1d0c19f8a61111e)))) (q (q (q (w 0xc3c3d187a71486 0xf6c5fc8967040a 0x77c20186eb07c2 0x238448782d9020e) (w 0xc9c198843712c6 0x193a1b6c5fb0f9e 0x3a9a1edc6a50d3e 0x27241b644378ca6)) (q (w 0x2554551895686db 0x194e341886a8c9f 0x1bec05486d91af9 0x1a3c255865d1336) (w 0x193a054cb750d12 0x1e743a1805906f2 0x22340db85a7067e 0x193e16c835306e2))) (q (q (w 0x1a0e19f87971a85 0x22345ad84371155 0x2d0c55286af0d06 0xb2462f865310da) (w 0xb6417983e705a6 0x26da21bc67711be 0x22ac3d381ad01fe 0x10dc1cc83b71b26)) (q (w 0x81405486770c9e 0xc9c4868c4b12b6 0x17ec1b688df0d6a 0x13346be40a98662) (w 0x16dc2e486890d22 0x255413d89d70cb2 0x16207ec8df01fa 0x268c446879d036e))))) (q (q (q (q (w 0x20cc2cb8353070a 0x2a8c4aa88df04f6 0xcc413dc0fd12ae 0xc9c48680a912c2) (w 0x2a62fd836d0d6a 0xdb64708aa311c5 0x6a402b862310e5 0x30c44d981291162)) (q (w 0x2f840868893051a 0x77c083850d130a 0x25fc4b288e512e2 0xcc454a85710ad2) (w 0xcc403441df85b2 0x256454a856712ae 0x2562034c1df12aa 0x2a403481df998a))) (q (q (w 0x2a403487cf0bf6 0xc9c48640698bf6 0x10dc1938e00886f 0x3062034c0a900d2) (w 0x26a4625895b040a 0x69407f81270e7a 0x2d0c34140a985b2 0x7140e4888d10da)) (q (w 0x243416c80a91156 0x1a419888df064e 0x37413d89588153 0xcc435980fd12ae) (w 0x2a621b80a912c2 0x238207ec3e31815 0x239447188d70a96 0x2adc0e4886484f7)))) (q (q (q (w 0x1ff4573874515fa 0x152c2d18d470a1a 0x25aa21bc1a50792 0xc9c21b81b10f6e) (w 0x1f3c1f2887707ba 0x244c08689b287cb 0x6941f2896512fe 0x4366b087cf064e)) (q (w 0x1fac0e28c19115d 0xd6c0f388910a22 0x287419f8c790a56 0x290c50389a91346) (w 0xb644ba873f0e7a 0x21c40e488ae87cb 0xf940938ab701fe 0x24444b189710b46))) (q (q (w 0x15a4201827b021a 0xf243e78d610d9a 0xc9c04886b5034a 0x1a603480a901fa) (w 0x1c7439f869b1419 0xcc403440a9824e 0x297c51640698bf6 0x74c30140fd8db2)) (q (w 0x9ee75788c0821b 0x20a1f2c43508e5 0x16042eb4435863e 0x17140064437907e) (w 0x74c5a988290c12 0x188e0308d428c07 0x121c2478431086d 0x10de16488768863))))))))) (q (q (q (q (q (q (q (q (w 0x10c45468e1d001a 0x140444485650c06 0x11dc14284488c07 0x2401384870a02) (w 0x102630180c10812 0xec45468d1d0019 0x11444744098812 0x1144b546039122)) (q (w 0xec45468d1d12ee 0x212c5c388a88c9f 0x208403c8d5d15e2 0xfd41d3847501a2) (w 0x4c1e8828507e6 0xec45468d1d0022 0x193c2b5878f0a02 0x11ca1d3c409003e))) (q (q (w 0x46c0898e7907ea 0x4c1f9847288eb 0x11d414a8c1f0022 0xe9c280856518da) (w 0x7ec06043a78812 0xc7e192831f086e 0x11d64b9804512cd 0x3282327c2d31cfd)) (q (w 0xc7c1d34653859e 0x2d0c5f8431f8812 0x40432988df11a2 0x181427d81a503aa) (w 0x22ac2de84fb12ae 0xe9c24389fa874f 0x10260e68604874f 0xc7c2de84fb074e)))) (q (q (q (w 0x2ee54680ba874f 0xe9e18f83a70762 0x111c6b78dcb0fd1 0x111e28b855f164e) (w 0x279c6b78ac90b01 0x145c2af8b27088e 0x2ea1d3c31f074e 0xc7c0e983b1195a)) (q (w 0x210c34d8e0c8177 0x5844ad8d5d11ba 0xdac1d88e1d17f2 0x237c4aa888912c2) (w 0x2ec4468325086a 0x2d7a05dc31f074e 0x71415f8c5f06e2 0x13943f08656863f))) (q (q (w 0x169c44743a78932 0x307c2ae44478b46 0x139608589708933 0x1a42329c0530341) (w 0xd5468a46a5894e 0x13a633e84e886ab 0x25c2003c0071309 0x27f4451467d802e)) (q (w 0x1c9c75b46eb8bbe 0x16b40da8b928ed3 0x22e40d68bca8f07 0x53c0b7479792c2) (w 0x71c656800c829f 0x16d4006416f82ee 0xdd40bc47af8b8a 0x16ec2e7896a8f97))))) (q (q (q (q (w 0xb1e16389608fbb 0x10f6338843d0c79 0x152a31ecaef08e5 0xcbc041454b8e12) (w 0x16a42cd828a865f 0x2bfc1d9873d03ca 0x1434184809117c6 0xa2e083801704e2)) (q (w 0x39e17480e7060d 0x9c44438ad51d0d 0x2b0c4524671802e 0xc3c65482f88fc3) (w 0x41c3d3879d1b16 0x3ac420947ed85b2 0x19f44b24413801a 0xc3417083108cfb))) (q (q (w 0x1c02170c3090122 0x146475d467b8cf6 0x28c1e2819e8fff 0xf162cb852a833f) (w 0x3202170c4c305c1 0x341fb44c3820e 0x236471488ec9027 0x206607f8d2c902b)) (q (w 0x24921d9c5ad0765 0x314a418c9270ace 0x3fc3cb483b8356 0x204e0088812907f) (w 0xb1e2b78563058d 0x2166201856912c1 0x218e2b7856312ad 0x258a435c39f1765)))) (q (q (q (w 0x218e43189550ad2 0x216642c856f12c1 0x220e3d387430251 0x228618789ab17c5) (w 0x2443be87eb173a 0x238a3f5c2d90612 0x248246ac8e10fea 0x7943f548ef80d2)) (q (w 0x2a41d083a30a22 0x3fc0d68bb315ce 0x61c2c347eb8b46 0x141bf85150e32) (w 0x1e043a68aff03ce 0x7fc6c589a50efa 0xb6408389a9061e 0x61e575833e800b))) (q (q (w 0x1d3a0ffc36b072d 0x31e4002437f834e 0x2382002c2d9067e 0x1d3a2c3c9230662) (w 0x41c1b08397079e 0x248238cc01704e2 0x774063474d9ac2 0x155a063c69f128e)) (q (w 0x2172088c51f0222 0x2ccc13841dd836a 0x2a7c5f9477d802e 0x2d3c080889f10bb) (w 0x179c00b80070b5a 0x227a478cc4b11ce 0x312c07a81010e42 0x2c840e889fe8e43)))))) (q (q (q (q (q (w 0x2d3c40385970e8a 0x23c444087210a9a 0x239c211844b0a1a 0x6ac46c48f19896) (w 0x165c6a28327113e 0x112c5a78b21024e 0x1c842a688070e8a 0x312c47384230a1a)) (q (w 0xc8e19180828e43 0x20a139c2731af1 0x1a9454b437d86fa 0x30c40688c5f0cba) (w 0xedc3db86a70db6 0x1e02352c9fd05b6 0xe84288871b06d2 0x1d3c58a80210746))) (q (q (w 0x2a44d7871d126a 0x1a9444f80ff035a 0x239c47488db0b46 0x20c16c80691896) (w 0xdb62a2836d065a 0x312c2b380c701b9 0x1c76359892c8d4b 0x1c74476836d1bf1)) (q (w 0x1a422586a511ca 0x1e7439c876286db 0x149c572820907fe 0x17bc1ad8369154e) (w 0x23841a588d50a1a 0x41c16c88e911b6 0x227a1a5c8e30846 0x30c22f7c6f7051a)))) (q (q (q (w 0xe645a286f78702 0x31c443085fb1b16 0x17bc40387a90e8a 0x1a462588e70846) (w 0x17be47288e3020e 0xe645cc87ed11d9 0x222c4d787430bbe 0x6dc19680831366)) (q (w 0x23a447285ef1102 0x312c47384230792 0xcb6471810700d2 0x312c4738cc50695) (w 0x37e42fd832d00d2 0x20a4068432d86da 0xf2423d8e9b197a 0x138e28684e286db))) (q (q (w 0x17be38d87670e91 0x32ba38ec4171651 0x25244764749865a 0x197461847498e92) (w 0x1d9e0758b9a8ec7 0x15e246ace5711a1 0x2f5a0c8c191080a 0x1aa429f440598be)) (q (w 0x40406d453f8d3e 0x181421188c691b7 0xb6c5fc852311ce 0x236c44f847b076e) (w 0xf2436488490fae 0x23ac472855f11c6 0x1d245688861065a 0x1afc14b8bf8918f))))) (q (q (q (q (w 0x235646888d51892 0x2623bac69f0ee9 0x235446f88c70a0e 0xcb4475874911ca) (w 0x347429186048133 0x108c69d88d70762 0x141c0ea809911ce 0x238c46a86c9118e)) (q (w 0x239419688eb0abe 0x239204cc8df0e92 0x36a291c7491aaa 0x235c46888c781fe) (w 0x21841b68a8d1866 0x1d2447280990a46 0x23a619688eb11be 0xdb447188d511b5))) (q (q (w 0x239404c852310c2 0xcb447588df0e92 0x2344337825891ab 0x30c407a82c901b6) (w 0x23545ae85170aaa 0xdb4291886111d2 0x239419688eb0132 0x193204cc8df0e92)) (q (w 0x58446f80630352 0x26419688eb1862 0x3421b6c74911ca 0x35dc34f86a71202) (w 0xec459f8d1d07ce 0x342c61882c9151a 0x148e3a488e503aa 0x2f320fcc1f9066d)))) (q (q (q (w 0x7e4468c399155e 0x212c42187a9140e 0x165c29188d70d92 0xdb443081d51a16) (w 0x23ac4708c3102c2 0x1d244728099065a 0x18140a682ac83f3 0xcdc27d8119049e)) (q (w 0x1edc354837b01a2 0xb6c673828d17f2 0x227c23d83b713fa 0xb2412b83c903f2) (w 0x238402288e31862 0x239419688eb0132 0x11447040998e92 0xab628087b483f3))) (q (q (w 0x2663a488e50132 0xcde065883500f5 0x2c24062804b1d29 0xcda1b6c3150116) (w 0x23aa19bc3151d2a 0x7e62b8856b03f2 0x20a23dca390105 0x6ac3df452381da)) (q (w 0x238c44f81010a1a 0x23841998bf717e6 0x1f3c280869f0d72 0x1d2619688d90d9a) (w 0x1ae447188f10665 0x237c19686cd0d4a 0x1c2447088e50e92 0x42c476832d11b2))))))) (q (q (q (q (q (q (w 0x1f9a352ccc511c6 0x108c66888070e8a 0x307406846b98a1a 0x30fc64a8cad0116) (w 0x1ae444f8e210ef2 0x2184440850703a2 0x1d145038e25166e 0x334404188071002)) (q (w 0xcb446c834b020e 0x143462588e70846 0x3321a5c8e311c2 0x1f416585070396) (w 0x38845c7886100ae 0x227c01e812d02be 0x1ff408087450eae 0x6d42d68b33169e))) (q (q (w 0x235c3908881102a 0x15b446f88e10696 0x42c47686a503f2 0x236462588e711c6) (w 0x29520e5ce8b065a 0x170c67c41f989f6 0x23621a5cc1b1a32 0x1a9638380998132)) (q (w 0x23ac352834b11d9 0x1c2c04c41cb8396 0x1bea04cc1cb11ca 0x18ca1a5c677069e) (w 0x197c4e18bb70952 0xd3e5cc809911d6 0x7642ae8009066d 0x14245ee83190832)))) (q (q (q (w 0x9d434883330c2e 0xd041378a7b04ba 0x278c6cf851d0dda 0x29d45cc829f1896) (w 0x3443598d350b76 0xcb408588e31836 0x20cc0e5809911d6 0x278c60d8c4b1b3e)) (q (w 0x42c471809911d6 0xcb446c8cbb069e 0x72c472809911d6 0x34624782128133) (w 0x1f2a0e5c2e90105 0x1a7c5c540ed81da 0xba63608a78853f 0x25aa18cc3c30f6d))) (q (q (w 0xe1c041432d995a 0x7ce0f98082866f 0x20a1a7c37b0105 0xbcc0784307860e) (w 0xdee361808281e3 0x20a074c0e90105 0xc0c04140ef81de 0xe1e36280828607)) (q (w 0x20a190c3210105 0xb9c04142e585ca 0x7be0f7808285cf 0xcea0fac1f50105) (w 0xbcc199433b85e6 0x7ee17981fa8667 0x20a1c9c2f30725 0xc1404143018602))))) (q (q (q (q (w 0xe2e1c58082860b 0x2b2a1bac3750105 0x29ec04146a585e6 0xe5617983948d73) (w 0x20a361cbab0105 0x310404142e385c6 0x1c864e680828d8b 0x24223a4cc510105)) (q (w 0x30fc04147b585e6 0x205661b80828f97 0x20a3bcc7790105 0x1cb4041483597a6) (w 0xe3e179838e8e5b 0x20a430c2f31ae1 0xbcc27a48819d42 0x227e637808289eb))) (q (q (w 0x20a257c2f3095d 0x9f40414317862e 0x1486179852084fb 0x76a150c2f30541) (w 0x39c04141db85e6 0x12de25b808281cf 0x20a179c2f31d55 0x17f404141218242)) (q (w 0x20e07680828bfb 0x6c296869b05f5 0x7c4bc40ed803a 0x33627f80cc91ab) (w 0xbfa46bcc4b12cd 0x18c6a148d983ca 0x237e107806891b7 0x349432c86a70e2d)))) (q (q (q (w 0x1e6c3b988de91cf 0x312c4b9833111c6 0x185a46fc3c915f6 0xa94253c691094e) (w 0x19c4bb82350cb6 0x1edc0348d1d0c8a 0x2a041cc88df03c6 0x1e543cd89a90ee6)) (q (w 0xf2457d82050bf6 0x312c4b9833111c6 0x129e32d84a68f37 0x1e6c19f828d1121) (w 0x17ec16c894912f6 0x1e6e1e48afb0986 0x1e6c10282d91141 0x312c4b983c915f6))) (q (q (w 0xcc447180690bf6 0x220e441830e8f37 0x18e631c84ab04c5 0x8e6008800d0471) (w 0x1822450c1d31131 0x15942418b5315b6 0x8c1b748df9cce 0x238e3f3892e8047)) (q (w 0x37d2474cc0712bd 0x16d43b548ed881a 0x23ce384899291e3 0x16c40098ebd1395) (w 0x393a47ac1630b7a 0x51c008800d07ea 0x58c2d885bd11ea 0xa5400648f58a2e)))))) (q (q (q (q (q (w 0x159442780270182 0x23de0e38cac909f 0x294c18586991771 0xc2e42588410f52) (w 0x2f2a196cc950659 0xb640d6830f1356 0x3a2c2fd896501fe 0x1a419888e1040a)) (q (w 0x22b2470cc4b12ce 0x369c18348f9851a 0x302c1a384ad0d56 0xdec6a78a211a4a) (w 0x9c600b827091f7 0x2f0247ec3251225 0xc2a47fc5bd0b62 0xe646f6430b840a))) (q (q (w 0xc2e420830b14a6 0x35ac480cb6f0621 0x156c72780f50d52 0x212c3d482050aca) (w 0x34122adc6430d92 0x106c5dc8697078a 0x21045038a530ab6 0x23d449186c91086)) (q (w 0x180c44c43c58c86 0x180e3fd85308ab7 0x49a0a7c14f02f1 0x281c4d341799492) (w 0x5fc18649039486 0x79411b417d82fa 0x215c64e852a82ff 0x8de3ce87270ff6)))) (q (q (q (w 0x25e242bcdcf08f9 0x9bc34449058f36 0x1e6c492426f95ee 0x249400f89048f37) (w 0x186c13f8036920b 0x42c00f403783ee 0x2426085897884ff 0x242e442836b1235)) (q (w 0x1102496c4a90ba9 0x25162ea82630cb2 0x334a4a3c6810df1 0x9403c8947048a) (w 0x251428c858d0326 0x12a4280850509da 0x252e205847908e6 0x16340c980cf0de1))) (q (q (w 0x28442ea86f18a32 0x25ae31f844915f2 0x252c36085450216 0x39344a249998bce) (w 0x1d760a3840b0eba 0x10dc01882cf03f5 0x35e24d0c0c110ee 0xa5461888610cba)) (q (w 0x1d7460989a10baa 0x7c2f3840b113a 0x16fc27249999332 0x252c360896a9343) (w 0xfd24b5c9991342 0x2be468780270026 0x140425849998c1e 0x181c061868e9343))))) (q (q (q (q (w 0x320c4d080790187 0x16f44cc840b0a02 0x252c4b5860d0936 0x940ed81928937) (w 0x126c03ac40b00ea 0x27e224dc96b0c1a 0x227403a896b90c2 0x34c4fc49998936)) (q (w 0x1a041ae49a1913a 0x124401889a78c2e 0x266423e892d1342 0x126c44e88f50eba) (w 0x269c23e449b8816 0x102c012803110ae 0x21842ab475d913a 0x1d7628b889d0eba))) (q (q (w 0x22762438a110891 0x1a2c0fd824316b1 0x11a403a863f09a2 0x252c20588030892) (w 0x1bc44a242438eba 0x227412184330de6 0x1d7424d86c11296 0x1d7424d89790216)) (q (w 0x30c25880788487 0x11a403a863f09a2 0x2be465188030892 0x1d744a5840b0486) (w 0x18342ea42438f9e 0xbcc356806f16f2 0xa8429081930a5e 0x102c36082430012)))) (q (q (q (w 0x146c4ce80f08487 0x90c29c853b0d5a 0x42121c40b0d82 0xfdc5bc806f177e) (w 0x10fc35685190f6a 0x102c36085391626 0x13b43e642f38486 0x146c40987b507ee)) (q (w 0x13b41f2443f8816 0x91403c43e58022 0x11e42398a6d0a0a 0x64c07283f507f2) (w 0x172c2dc83e5087e 0x11a6205824305e6 0x16e4234807510ad 0x1d6205824305e6))) (q (q (w 0x204c1f288350919 0x28640c987ff0d5a 0x1d444f86c10a46 0x14044a242438816) (w 0x12341fb84731102 0x1d444f83f50912 0x36e2121c2430816 0x1c82179c3e509ee)) (q (w 0x90a1f2c8350d5a 0x1d41f2840b05e6 0xbce382891a8487 0x1d40c983030c2d) (w 0x251c12185190816 0xf942488db90b1a 0x102c03a8881113e 0x244203ac2430a32)))))))) (q (q (q (q (q (q (w 0x1c020c9cafd0986 0x2a746ea42439336 0xc0e449887311ca 0x48638281211825) (w 0x1b746d18bad0f6d 0x21ec005898b00c2 0x1c1460981211c12 0x21ea005c01f0132)) (q (w 0x158400581bd0e0a 0x1d428284f709da 0x337403a856104fe 0x221a005c07508ce) (w 0x24c21f2cbc10fc2 0x7c385810b1862 0x1c14205800b1c36 0x204a005c0750ac2))) (q (q (w 0x249a234c51b0a32 0x102c70d87071862 0x2c2b084e5130a 0x22c2239c0750ad6) (w 0x193451a84798352 0x21cc47280610606 0x26042338cdd153a 0x13dc276800b0a0a)) (q (w 0x2e23980750ad6 0x249c1958c6711f9 0x21cc19e88b08607 0xc0c0d281b3034e) (w 0xd0c2b0897106d6 0x249c20582cf0656 0x4fa181c0750ad6 0x97418188930b72)))) (q (q (q (w 0x249c167868f0cee 0x261400587070db2 0x1d42b5856109ca 0x6c209fc40b1c36) (w 0x26143838927059e 0x1d42b5856109ca 0x6c45ba89268607 0x261419ec6750e0e)) (q (w 0x1d42b5856109ca 0x11ce16788768687 0x196c3838169124d 0x2c09f83031302) (w 0x15ac2b084e5130a 0x10fc0f7413f80ea 0x14645368b79151e 0x4fe360813f0d5a))) (q (q (w 0x25f46d18d851225 0xdc23b8d0f09a2 0x1ed40ed8b791026 0x1ab428d85190a66) (w 0x2c20586c10d52 0x4fc472856112e2 0x244a01bc0750ad6 0x10cc4be8da31c3a)) (q (w 0x19740fd802708ee 0x4fc472800b0816 0x1d42b5856112e2 0x9c614847682d3) (w 0x29fc0fd41db8816 0x249c005816903b6 0x13944c2813f0e0e 0x5a603a856b0ac2))))) (q (q (q (q (w 0x357444987691095 0x2844257897d0b96 0x2614005840b0d82 0x4fc472856109ca) (w 0x7ea0edc0750ad6 0x16e412680eb168e 0x212c3938eb71126 0x2394005897d1aba)) (q (w 0xdc09f8707124e 0x26042b084e5130a 0x1d42b581e303b6 0x1e7c126430382d2) (w 0xc0c31b81fb0062 0x78c0b481db1302 0xdc03a856b027e 0x19741dd87b6806f))) (q (q (w 0x368c489840b0c2e 0xdc57c897d12e2 0x15ac2b0813f11ca 0x11c18e416980ea) (w 0x3612024c4770092 0x244c0b489810cea 0x25f4353865d1b46 0x2be40608a6d0c2e)) (q (w 0x15844b8840b006e 0x1d42b5813f11ca 0x1b645bc8980806f 0x14c73041698d4e) (w 0x261421a8e3880a7 0x1d42b5856109ca 0x1ea448041db806e 0x3574102884b1ad6)))) (q (q (q (w 0x41c472897d153a 0xfd40e586b08607 0x3a0466e883508d2 0x5a4181860f1422) (w 0x1b040ed89130686 0x1d42b5856112e2 0x185a01bc037027e 0x262a09fc65d03ea)) (q (w 0x1c14090806d1b46 0x1b601b810b0132 0x7a090c40b0849 0x1b603a856100da) (w 0x72e03a8561003d 0x10fa0edc6750dfd 0x30c460943038a32 0x42c2058e1b006e))) (q (q (w 0x2bca036c06d0396 0x163c6188a270726 0x72e1dd86d90b72 0x304c03a856104fd) (w 0x1bec33a826284ff 0xbcc35383bb0396 0x328c53686170cba 0x1b401b840b0182)) (q (w 0x387432e8de884c7 0xbca131c2630016 0x158413189110216 0x98e03a806d006e) (w 0x98c01b84351825 0x4fc61842638242 0x48417943438816 0xdc036826305e7)))))) (q (q (q (q (w 0x1b4179803684c7 0xbce382803680db 0xbcc68e87b71c11 0xbce03683c30242) (w 0x289a219c2db0021 0x51636c8595028a 0x12bc50980d31451 0x1b041798b790182)) (q (w 0xf0c131800b0816 0x76c00642f380da 0xbcc01880c114da 0x1d42998263028a) (w 0x185a0a2c06d0786 0x2c205865d1bd2 0x1220a2c14505e7 0x13c23b404980a6))) (q (q (w 0xaec10a806f0546 0x29b412e81fb0cee 0x102c02486af05d6 0x1b417983bb0016) (w 0x11dc067831c842b 0x102c0fd82450476 0x1b417983bb0016 0x15840a28215023e)) (q (w 0x76c22440cf80ea 0x8fc63a822483b7 0x1abc18e81db08ee 0x47c0678a6d0d4e) (w 0x1d42b0840b042a 0xbcc1dd81450016 0x76c23b40cf80da 0x24018802514da)))) (q (q (w 0x1d42b0840b019e 0x1b417983bb0016 0xc430784e88063 0x14cc03686c105e6) (w 0x13446c2403180ea 0xc0c32e802708ee 0x184c5bc86a908d2 0xc4350824d14da)) (q (w 0x98c005840b0d82 0x10d413f400b80da 0x2e01b806d0016 0xd0c013c70913bd) (w 0x15ac4c185250896 0xc603a856f0016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150409306713055330424),(2,68627642574071256218776735126068305961),(3,138555176222816),(5,14295834745),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16979255381),(15,14362288214),(17,515044718680813020649050218548),(19,65591309826833867824857160),(23,116561655931021),(24,117111478263860),(25,15503646772),(30,153936527368209),(34,123703179010133),(36,62871559093888341176107143),(38,1035923583082487951),(41,896320791733747847),(44,129660688737417497971785757),(52,16711688264),(58,14497259721),(63,9335047910077265846336),(64,1121520015763562653),(65,66498779175494311507755060),(66,123709555318944),(68,71334740884036637108084869),(72,1491011),(75,138547525812326),(76,1376296),(84,37782510914142569163390998),(86,127008694264009),(88,131402243891334),(93,1013416031312355400),(94,1032467685094302377314320015366),(96,13758963876),(97,8781663607763120562313),(99,1103508367040241864),(102,7563957791725995524232),(104,1035948325315731656),(106,102762605791365006472323078),(107,112713432170669),(109,4464580480333212991505),(110,136905574064343),(111,1121520015763562641),(112,959367336615452819),(113,7181353014),(115,9002970478055991173172),(116,86321663090740),(118,12545173125540526235653),(119,117107988668468),(120,702643465285042229),(121,8117504253867792375965),(123,1787965338030366724),(126,66499000721093323551645828),(132,981897982156128310),(133,2072663),(134,1013428677709930653),(136,118761685508243),(144,16980287689),(145,169876694155272),(158,1139544860908855470),(159,13154754612),(160,1013430876397641885),(161,762591920568498049544091746310),(163,118211795869897),(164,1265541735216627734),(165,169335864074290),(167,465521675725584822268471689356),(170,864770299802419233),(171,468410098126192657),(172,544992735355199517),(174,1130534363857297580),(176,8301989706253074374761),(177,120960709206217),(179,3991977687542609296293890848427492571015880708),(180,9261364526470401695840),(183,75566165706616674834423941),(184,9298113844446847803421),(185,13960061039),(186,8117414157133615939717),(187,9224385467181551575197),(188,270245118056071190),(190,11437229051169432920091),(191,89464532510094128935411720),(192,1013428676904665284),(193,153938003746847),(195,4611924736697375571976),(196,31435023117833410527363094),(200,5030641764152748960412167417995412),(201,117659959279639),(203,1013428677374107793),(205,106115624312989),(207,788217906391629969),(216,13893181616),(220,13892944031),(224,1130507972356915350),(229,76170481083007646293131317),(231,36574064795469738422902806),(238,85771571175457),(239,1121513418626170952),(240,1139534415213011092),(244,900825486979965000),(245,1013430327111753888),(247,11342749748),(249,95118829854772),(250,11611185204),(252,139103322177741),(253,774711505958502453),(255,4612077865683521019933),(257,15973351597),(259,89464348038147043164749831),(262,13960061073),(263,10920936402533539455012),(264,1126026365042745478),(265,8486488680986473775304),(272,10331190112145222737989),(278,123708548448429),(280,10921395840067563757606),(283,11400650846885726822460),(284,981897982155931678),(289,15973490860),(292,127008761045158),(293,16980082781),(294,990909030104375444),(295,69521167673662057521537171),(296,869283249305419806),(297,1806001728584532012),(300,1071976571437711533),(302,12483674284),(306,106115691372716),(307,307041168638452088749129244700),(308,99135754514013029111234565),(311,139104194756797),(312,8322211925),(313,107764019208325),(317,972895730905170070),(318,15168020532),(322,127008694149313),(325,262472305758287684308461592617),(326,12953313437),(327,614086269459063279170169839736),(328,4462608014786180301107984052879496),(329,1139527816666407069),(330,120411020517526),(332,69823804974946434722029711),(334,9150598488138068787264),(335,138004548583588),(336,85771907293237),(339,14905446628855839596585),(342,15101141185),(352,12101609091893742321705),(355,1121515618522071112),(358,954875284611965063),(365,13893116063),(368,767607453075297791522531254294),(369,16980041780),(370,12282388532),(371,12550823988),(372,1040451374985887949),(374,1480779323962796200058799742124041),(375,968389381894627487),(376,15090697708023262289952),(379,8486403079601895841820),(382,227799103071384261606997467148),(384,12684927028),(385,7859263347085320159285),(386,103914923008052),(387,9002857882567748780084),(389,13909313462567795351593),(393,8301994214252627615901),(394,126457260597391),(395,1017926228882333748),(396,14698340511),(399,8117436684477735870612),(400,12282306612),(401,16711606324),(405,12953395252),(406,557137098421634063208878940244),(407,16711491636),(409,105565331456053),(410,15348808041206825885737),(411,103915459944500),(413,136352328122421),(414,8265073700654053007456),(415,1387177408264028189),(419,139101375791268),(420,61964864567030738534408327),(421,137454792868015),(422,130855843913911),(423,106115557072948),(424,1008923972664475713),(426,169329153237045),(430,1949915),(433,8302025742198798557343),(438,569512871704852527901645709457),(439,106115557081140),(440,106115557081245),(441,9335115465172194959549),(442,103915527053364),(443,1116971880478482441),(444,1261061227816607773),(445,2007092),(446,106115556941876),(447,2213857015963790319638),(449,139102986444973),(451,16443416628),(452,4464580474287509905446),(453,139100905775156),(455,7084410015748688412725),(456,1459212464192790532),(457,1135012671898484789),(458,1135011021691519029),(459,391847256468676661),(466,1121520016568869021),(467,4021755042524284944400),(468,106115691282591),(469,19647332212729983858376733),(470,18791604246),(473,37782141979272091363778589),(477,12819292332),(478,3837283095438648672264),(479,8523220018653901873302),(482,4564074535794125089257942715654185),(483,864796144030818462),(485,1139544860908576925),(486,8302016732800453058632),(488,981897982155915292),(491,262470492369558262365773406226),(493,74053827750395782869803165),(498,544757093492074487237017059356),(500,80273342496835),(502,9335047913926496329892),(503,7637807818416556556433),(505,108311694327940),(506,109411205955716),(507,116008275722372),(508,124804368744580),(510,463918595274367017),(512,2804229396311381688324),(513,138552828133500),(514,869298094659068061),(516,1013430876397641887),(518,8117540287063193264261),(521,65894427121817113412665477),(524,954875284611965060),(526,99135754568063921825587208),(530,2072772),(531,262474421489152474352848510994),(532,139103657705574),(534,12027664488512367419398),(535,9335151506614537322696),(536,9298172441277165543580),(537,981896881906114695),(538,12953509940),(539,112713432309933),(540,972895730502393991),(541,7674624745370176069774),(542,127008023109798),(544,1062973771504853198),(545,963883583378350214),(546,1035941177416278150),(547,954848891298914397),(548,1035945575865442438),(551,4612172453921891459101),(552,129756131041456),(553,1121517267924459668),(554,4612077878327770497053),(555,28412966823211121684848671),(556,99135754595081671299113028),(557,886422498856947899816890613830),(558,812186592599899355134134648836),(560,12101532530700077006853),(564,117112150016204),(565,15237402456538739040278),(568,12101951378110745747497),(569,112713432309929),(570,8486515701484524347494),(572,1008893184392306705),(573,1013428127953821748),(576,139103389319341),(577,9150598491985956544632),(578,15053020595190753755202),(580,112709740839044),(582,113809252466820),(584,120406322233476),(585,136903963369685),(588,8043748805519661932694),(590,1139547059529613432),(591,13430760969463417970732),(592,2656641904884941111300),(594,130567973429475023482552332),(595,13758759076),(597,15973589168),(601,139102113833117),(603,9298118361792853803060),(606,108211478896886720404004943),(609,117658347823127),(611,262470492295739760873408970758),(612,139103322161238),(615,68010047279112320812572822),(619,85770229178396),(625,3394592769461329248273),(626,139103255052384),(627,262472305868950137102397882384),(629,8043753311868068372630),(634,851272699623800885),(636,7047070614055702233119),(657,117108525670452),(659,3800421139085892550678),(660,12819202207),(669,990910679573102740),(671,1130522268021588116),(673,1396149973036736534),(675,3800421137435417001991),(676,4178646852091206847815849136537744),(677,4612122915425703354421),(679,1540282755446259743),(680,127006478434344),(681,1035947224730230935),(684,76473265944738765915865238),(685,9150598488138068492316),(698,229263006146642),(703,1008906928287907880),(704,123709488275654),(706,1134986279256858657),(707,1121512861085466664),(709,118761685917903),(712,108210298305266000844955695),(713,544992736026271766),(718,8264965591174996852832),(725,12545173217901651050549),(727,123709823770784),(745,1135030266232471708),(748,1013428677307343008),(754,584371778990724007074964283556),(756,983023526947101451548082380870),(757,16980402364),(759,762591013505198451598985052164),(765,16711688244),(766,15503564852),(768,1121519466880598216),(769,235851418869828),(776,16980082875),(779,15839297700),(782,8080529676185585819798),(784,1134986279256662025),(785,153934379589649),(793,13960208573),(794,591804859687790478531419766951),(795,127007888842925),(796,8781690630460262449318),(797,66800826302577616448790670),(798,841864516383068643952939409490),(805,136901479456832),(806,66527433064456),(807,8301971688004395319432),(808,13960077457),(809,7342659913237203632263),(811,200118431744044),(818,1261055727171272711),(822,215511728767022),(824,58034195162550196081524758),(829,15503843518),(830,1139533865390080096),(833,4611924736697375531016),(834,8818485025670910410912),(846,9187455929888497270838),(848,1022438075987951764),(850,100067571884085),(860,139100905914420),(863,127005808246952),(865,1116998818513469492),(866,16979845172),(869,106115489849489),(871,7932969247039175237786),(872,15237573608719084118071),(875,139105066934441),(880,3800421139085892329494),(881,1139534415011520596),(885,75564984988835240177492022),(889,9150598491986426708088),(890,15973703870),(891,12953559197),(897,886458767811920793275585716262),(903,1265559329550417942),(904,1751936540138848260),(905,1769950938648330244),(906,1787965337157812228),(907,136905037201604),(908,391859901187940405),(909,1823994134176776196),(910,9002984003701568602245),(911,3800421139085892550697),(913,1540287703248609299),(914,3514653),(915,3547445),(916,1387137825644027909),(917,178283314408939000453610389508),(918,2072628),(919,1135044003617046582),(920,7674633752569565028488),(921,3481873),(922,16980345028),(923,15384953880132746133523),(924,1751958533056086060),(925,1769972931565568044),(929,3514649),(930,3547417),(931,106115556958365),(932,103914520420404),(934,1121520015158870080),(935,270246217769025558),(936,3416349),(938,139104663568468),(939,3547421),(940,3383583),(941,3514655),(943,1139532216055480416),(944,869299194305134752),(945,1941697),(946,15503728809),(947,990910129816969349),(949,123709823361169),(950,8301967182756440096913),(951,1949923),(953,3481897),(954,1130524467044843668),(955,3547433),(956,783720903834050612),(957,14352044320389790793794),(958,186922815889437),(959,154494604845138),(960,1819512527466643500),(961,4612068861783472054280),(962,10330568534581466963999),(964,12101532530700077006889),(967,1013427027637182621),(968,14942340130748496445506),(969,262474421378472006061226631209),(971,693322591705857941982692057110),(972,3449141),(973,136903559659584),(976,391858252255854614),(980,3547447),(981,8302025735049220522000),(982,13909313462568936349751),(983,1013431426018943109),(984,270245117116547080),(985,32038895686789422668677150),(986,950367284790067253),(987,1794238),(989,292763115253374984),(991,68010047283558190843953174),(992,3219821),(994,76168156365361811451994144),(997,797224555756265524),(999,16711852233),(1001,12581147876616525348872),(1002,3481929),(1003,3514697),(1005,1134992872366907445),(1006,9335047913376740253780),(1007,14610298737421724516418),(1009,1387144422915153961),(1010,80273342496875),(1011,153937466892319),(1012,900800198816596040),(1013,20771337609743357579689869806819074052),(1014,1059714456471250064457429590046),(1015,954843394345042004),(1016,864771401797632064),(1018,3210116313280722427957),(1019,4612077878328575844381),(1021,3514709),(1026,11474370266987869519910),(1028,1139516271525101620),(1029,8301899612812734611484),(1030,138004682899630),(1031,1134987379439861884),(1032,113812943798447),(1034,959376132037197876),(1035,963850593599782998),(1036,1261043633482883080),(1038,819735405523927094),(1040,1035908187637710950),(1041,1008886589873487968),(1042,2072764),(1044,123709555335328),(1048,9187455935386055524416),(1049,1139547609151111356),(1051,657604719426961424),(1052,6247244621162532862840330510188548),(1053,19647332212721736380235784),(1054,6247244621162532862840330510475270),(1055,5679698671254388260722214271524895),(1058,2793757),(1062,1117012568181407864),(1063,8302003220352370655365),(1064,3416445),(1065,11437373174605322559519),(1066,27917549576),(1068,1135044009858662472),(1070,136903694672031),(1072,702644564997996597),(1073,1121515609998917704),(1076,13960339632),(1077,3394583751268703141919),(1083,13758963888),(1087,118211795820679),(1089,247725469846388744),(1092,16980123831),(1093,423386198426517526),(1099,15503909071),(1104,9150598476589773553692),(1108,711649014467035166),(1117,954875284611965093),(1118,139104932823208),(1119,108207678867607536974618697),(1120,130856380981446),(1121,15973753037),(1122,1013430876397363357),(1123,4464580480334823677969),(1124,139103322087600),(1125,74960817064825511073480744),(1126,31435023117833409923301384),(1127,981897982156251301),(1128,102770132508807291839373343),(1129,4464580486932766097461),(1130,16644751446),(1131,14227914836),(1132,1387141674136084521),(1133,153936527073297),(1134,544992733543440434),(1135,74961702819324609671962744),(1136,75263565325831590744875039),(1137,10331293679546106830879),(1139,139104932626620),(1140,10331293683944152965152),(1142,5030582340612753309935096401281144),(1143,136902620020800),(1144,123709756252305),(1145,1135043453593067585),(1146,123709488275657),(1147,123708816744605),(1148,954869234411405342),(1149,1139527266910634036),(1151,8302030245798761463872),(1153,1878051627853119541),(1154,14362001472),(1156,139104865665144),(1157,9297978754047796494389),(1167,1139516271324741790),(1178,3800358072196891148295),(1180,122407650373614628820762655),(1182,123709823844559),(1184,7379517371482253041727),(1185,2072669),(1188,2072769),(1191,1116972980930379896),(1193,123708548448365),(1205,65289927318494163078512693),(1211,981902380337037398),(1216,1008926177124515936),(1223,1139540462392541341),(1226,12618036868861838114889),(1227,12618036870511105556559),(1229,12953575596),(1231,3468379737510031573000),(1233,169328817659957),(1234,3383639),(1236,3383607),(1237,2547993),(1238,1265545583842967574),(1239,279253417023766550),(1240,1581233),(1241,153937466810400),(1242,1949907),(1246,855784545655636019),(1247,1540282755446104086),(1248,11437373172956055117855),(1250,139102180974737),(1252,16711868617),(1253,1013428127551529110),(1255,1387144422915194909),(1256,31133049917344037193621526),(1257,126456656355462),(1259,16980123825),(1261,32039744336098754963103797),(1262,9297884160865784561694),(1264,139104597278908),(1265,139104932782281),(1266,9150310206077084893214),(1267,1040450275608510671),(1269,16980345045),(1270,7637807818416556523665),(1271,3578961114515558866966),(1272,16980394180),(1274,16980582616),(1275,16711876821),(1277,127007955992776),(1278,16778797215),(1279,1013430876934242449),(1280,2548021),(1283,3416405),(1285,1139534415213011140),(1287,227806659927749087301925576716),(1290,972895730502197383),(1291,12986944727088527310875),(1292,7969952819276588228756),(1293,139102986608809),(1294,169328482099236),(1295,544992732268199953),(1296,16980345020),(1297,262470492037476332793191841836),(1298,1008892084880941089),(1302,968384434159108228),(1303,116556353404993),(1304,120411020517511),(1305,1139547607807819828),(1306,120410818732189),(1307,3088693),(1309,8302030241949530955840),(1310,3800443658184346378295),(1311,423388948346871863),(1313,3416373),(1314,139103322087612),(1315,139101979771037),(1317,886458763938104537795170590758),(1318,3136315825087020679204),(1319,7563957791726800871560),(1320,1008921229388414992),(1321,3383655),(1322,1139534415280079053),(1323,1878047778421571637),(1324,139103322153148),(1325,120960977617050),(1326,1116971880478679073),(1329,9335174020763913715912),(1331,138003206561927),(1332,134155586904269),(1333,954868682508214356),(1334,124259109773476),(1335,9003029041897000100018),(1336,13023838211936069525533),(1338,2072814),(1342,1139531116677685405),(1344,1396149973036736550),(1345,139100905914525),(1346,2150158270771006118234128973406212),(1347,108202919607636519910301769),(1349,3514711),(1350,14698422455),(1352,1531277205324840989),(1353,864791192402665526),(1354,2040024),(1355,136904365940932),(1357,841883855432555732500256227360),(1358,8486511172590022500448),(1360,15973613741),(1361,16711868629),(1362,16845750444),(1363,26297162157928486757777430),(1364,130855776870576),(1365,69521204589670402503540870),(1366,29058400264),(1368,1697907642758242340),(1369,15973351505),(1370,7010605009111549714582),(1371,153938137784337),(1372,32947139699609123953328172),(1374,66498041319241612252029068),(1375,12101528030948740333609),(1377,990912328638914717),(1378,16980394148),(1382,71333560125763489279221905),(1386,105563586043937),(1388,123709823844557),(1391,31433842382079912250097672),(1393,391859901523484704),(1394,15827783844637757161494),(1395,414377900465455126),(1402,1396151622304055327),(1403,16980492478),(1404,127007888842916),(1406,100066162040855),(1408,11437445226701668032534),(1409,12101951365465422479368),(1410,5679290115979549802663590496542728),(1413,10367484533577982648346),(1414,900806792731754519),(1415,7674624745369370738828),(1416,1103502869683200157),(1418,414377899525931030),(1420,130855843651729),(1421,139104597016740),(1425,9298194951023394496617),(1426,2007278),(1427,118761685926023),(1429,19931594760),(1430,10920940906132697063462),(1431,13208364209916567248966),(1432,124825649627337670324174870),(1434,9335169515514951745656),(1435,1531292598487629853),(1436,15503769766),(1437,120411020517574),(1438,9150553435095270719608),(1439,16778797239),(1441,109960826789897),(1442,869299194304897169),(1443,13960224941),(1444,8486403093895547002934),(1445,995397782700515474),(1450,71937838568131166416920721),(1451,824256599485046934),(1453,75564874335441879278280861),(1454,123709488275606),(1456,1035937873579024425),(1457,1396149973036736543),(1458,1035945576267300947),(1459,108202919607636519171989542),(1461,5030552625516973389041000359534712),(1462,129757473218736),(1464,127003392000132),(1465,8301827554674377588872),(1466,15973490865),(1467,6494006103054195196039),(1468,134155586871497),(1469,7932924204995587580049),(1471,123709823819977),(1472,1556652),(1474,1387177409069375541),(1478,1387247788216582197),(1479,11678351519),(1480,11437373174605322436639),(1481,414377899525931016),(1482,436895897662758920),(1483,2150190453584585897409895756611588),(1484,2072766),(1486,1787965339640979460),(1487,11474352243242302980118),(1488,15503909065),(1489,124830814715678308998627350),(1490,2072637),(1491,1134975279509610535),(1492,170428463505427),(1494,106115690315806),(1495,153933775626259),(1497,3394583749619435700255),(1498,16980123807),(1500,108202698242201285109932073),(1502,972895731106570441),(1504,981897982156210240),(1506,62871559003799854209179781),(1509,1261048030589878294),(1510,1396149973036711967),(1511,869298093987192865),(1512,9150553421901131186296),(1514,136905573982409),(1515,869298093987979421),(1516,32038895664264827462058000),(1517,118211795820694),(1518,16980041887),(1519,2072807),(1520,4612068869479248314397),(1522,1387144423049437213),(1523,13208337187768711176199),(1524,153934379614213),(1526,16980386011),(1528,544992731664138248),(1529,16778715295),(1530,15503851696),(1532,1892542),(1534,1135012121739755550),(1536,12101532530700077023273),(1541,139101711376572),(1543,71334740861516989099909265),(1545,138551350992993),(1546,1135044558003863582),(1548,1396146124410372127),(1549,2072783),(1551,981902929958609095),(1552,119688268305299409180672066),(1553,4464575966839457521686),(1554,990909029500035219),(1555,12618036865013211799574),(1557,118211795796118),(1558,108202698242201285109817351),(1559,9335169515514481582200),(1560,1581228),(1561,1892571),(1562,869299194304913553),(1564,614066016483056349791782363168),(1565,8523368657784785150088),(1566,1117012568382709880),(1569,120410953269398),(1570,118210788769939),(1571,138004683088038),(1572,1892518),(1573,231),(1575,1409183),(1577,2287643984012358369288),(1578,995342251456725000),(1580,2398324448454615752712),(1582,824256599887757462),(1583,12953534641),(1584,118211594076231),(1585,118211593429015),(1586,9297978721614351212598),(1587,391846156621488160),(1592,1261061226876813329),(1593,2941209),(1594,16778772655),(1595,16980287693),(1597,7674633752569565028492),(1598,16778649759),(1599,53198639737299335484866695),(1601,72241804197143180798927044),(1602,1396151622304153631),(1603,62870636594538024132509831),(1604,11437445232199360462895),(1605,421967749342159459622661963987299036446724),(1606,13208337187768711651407),(1607,129757875929264),(1608,13208945174268498165798),(1609,1076486768202145926),(1610,1013430326641549469),(1611,62265583384414002768642182),(1612,16980590812),(1613,544992733207724063),(1615,15503728817),(1616,13960323248),(1617,16980148388),(1621,3468379732013882802207),(1622,123708816752797),(1624,62870636653085369849487496),(1626,1013430326641827997),(1627,134156258173092),(1630,1013428677710028960),(1631,1556591),(1632,56826646987983072070380302455825514500),(1633,2535563671855448907461402672087084),(1634,16711950549),(1635,12752134319),(1637,5030547674664027125569636388749432),(1638,123709488177312),(1639,9335169517714511872120),(1646,1892550),(1647,9003002018649834406021),(1648,9187469459386929922181),(1649,188022595969055),(1651,1013416031648350367),(1652,841824919413315714203384856580),(1653,909375),(1654,544759511601986155631854461073),(1656,1531277205324726301),(1658,1556655),(1659,1387177408666705956),(1661,16980385949),(1663,933471777132081942896702652424),(1664,153933708501014),(1665,14905446628856175190060),(1666,123709823836361),(1668,279253417023766559),(1669,123709823385745),(1670,89464348038147043567673352),(1671,127008761307337),(1672,2048231),(1674,169328817692725),(1675,18858582120),(1676,2072796),(1677,66527433064470),(1678,1695934),(1679,35737819324447),(1682,16980590780),(1684,7933032301282316247190),(1685,3800466176181677662239),(1687,139102986444957),(1689,206716306792489),(1690,16980541660),(1692,1261055728781877256),(1693,13909313462568936325175),(1694,16979976351),(1695,127008694149296),(1698,123709823377553),(1699,1531292599292977237),(1701,2072639),(1703,16980123837),(1704,19948899517284195091136516),(1705,19932323944),(1708,139103322153161),(1710,206716307038249),(1711,53332153114655),(1712,16711950537),(1713,423386199433338912),(1714,1139544860908699805),(1716,13208364209916566986790),(1717,36574064795469738422878230),(1718,20871848040),(1719,118761685704851),(1721,869299194305052705),(1722,65289927286993155009855620),(1725,423386199433150495),(1727,12618036865012607639574),(1729,119687567288493311217205314),(1730,137454926880940),(1731,869291495843684413),(1732,1022421581635739802),(1733,1396163717401862197),(1734,8265123243004034785401),(1735,1139532216055480348),(1736,170977615298596),(1737,11437445230550093045801),(1738,8707818078075520057476),(1739,153933708402696),(1740,11437445230550092947487),(1741,1261024939570503688),(1742,186930197921877),(1744,7121298993149788815517),(1745,4464575984431777882153),(1747,954875284611965077),(1748,6247244621162532862840330309050374),(1749,1013427028106674333),(1752,2150190453584401461496005454520324),(1754,10920940906132697063460),(1755,1035941177416278183),(1757,15237474523479968129046),(1758,130855843791021),(1759,74961702841849758124073117),(1761,8523251546600273862791),(1762,1837514832556367876),(1763,1139534415614607388),(1766,16980344996),(1768,1531274456545697797),(1769,2150158270771006118241827769647143),(1771,153937466695687),(1772,129756332417199),(1773,10367534088020646502422),(1774,1012738319093439253098075930628),(1775,569520426900938313425690534038),(1776,53803323994527478711566364),(1778,15503646879),(1779,1387137825308483613),(1781,89464975227449398050234376),(1783,114363102265517),(1787,507587455961990950708201242668),(1789,134156258173124),(1791,15503728799),(1795,119861063303365),(1796,1135026966690889852),(1797,1035947774888738918),(1799,869283245211238428),(1804,13154754724),(1806,1499308),(1807,16778625183),(1808,1433759),(1809,262469585601320996809321267222),(1810,1261048032200409105),(1815,1396151622304178207),(1816,1261024940040306696),(1818,139100905988253),(1823,7084207323526202368121),(1825,16980041885),(1826,1261055726500159496),(1827,9335115477815639122096),(1832,136351657033781),(1833,3468379732013882802198),(1834,10330613578273650974737),(1835,15503728823),(1836,1117002668415320073),(1837,876646),(1838,86871082803233),(1841,1062963875161890992),(1844,1261030437732663313),(1846,69521536635568977767620768),(1847,65894427130824315821506694),(1848,4464580474287509782550),(1850,1013428127148810399),(1851,127008761372879),(1852,968382234062151812),(1853,1387177408398270493),(1854,7416370328337436999816),(1856,1892487),(1857,604182749292372207810809282765),(1858,1139528367697477686),(1860,3579051196404717658141),(1861,16711950551),(1862,186923151433747),(1864,8486470657790193090694),(1865,8486470657790192959511),(1866,1035942826683719814),(1869,1013430327178862752),(1871,73752777022235678772707524),(1873,153938137702422),(1874,136347764326487),(1876,75263934301249864729862228),(1880,995412629462950021),(1881,544992734415757344),(1882,6936696433976968110220),(1883,1387177408263913501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c292844b004d 0x1d42b5856f0016 0x1b63848982806f 0x2622067c435125d) (w 0x47e0fe82051892 0x3a920a2cdd90d71 0x15bc00589790062 0x24ba018c0750ac2)) (q (w 0x185c32e87091862 0x264c2b589830816 0x1d42b7800b0242 0xe640ff891883b7) (w 0x16e437e8b3f1132 0x184c34886a7187a 0x102c360865d04da 0xc4090899303b6))) (q (q (w 0x15bc005856112f2 0xdac63341ff80ea 0x226448c8215836e 0x72e4c985b90396) (w 0x23ac16983770f61 0x6dc1b5847310ee 0x264c4c188990baa 0x172c68e884c8477)) (q (w 0x7fc4cd81cb0476 0x15844bc856b1306 0x15bc00581210062 0x9c0ed81e300ea) (w 0x149422581211326 0x15bc005856b1306 0xdc752412180ea 0x15842b7800b12f2)))) (q (q (q (w 0x5b4148403780ea 0x15c1f38879116e 0x6f40d683991132 0xe5c1bc8129034a) (w 0xbfc3ce874318ce 0x2f3c09341cb820e 0x1e744d487431b16 0x72c17d83530f2a)) (q (w 0xc9448c810705b2 0x260c43b8303049a 0x78c2b089790ad6 0x1d42b7800b0242) (w 0xdc16781f10062 0x177c08089be8397 0xbec1f381c5116e 0x1cfc39e8a43134a))) (q (q (w 0x1242828879156e 0x76e4758e510762 0x246416c8d911b25 0x253a0f8c3990762) (w 0x9b427a8c2503b6 0x7ec32e86130d5e 0x1b0420581210396 0x25e401881e3006e)) (q (w 0x2c2b589830ac2 0x24620edc0750ade 0xdac1128c67063a 0x22641508861036e) (w 0x184c35781f103b6 0x95431b865d1312 0x260c3da81fb049a 0x78c2b089790ad6))))) (q (q (q (q (w 0x48401b87351326 0x23ac01886c10816 0x2c03a856f0396 0x72c0fb8c308397) (w 0x12472841cb806e 0x2daa024c6fb0d02 0x226428282d3184a 0x6b40db8879116e)) (q (w 0x15bc0058983037a 0x76e09080750ad6 0x1bec62e86770c69 0xdac63389191336) (w 0x34e07280d31132 0x3c4012821108ed 0x266c02440258542 0x34c01280eb129e))) (q (q (w 0x266c37d402592f2 0x15840ed80250d02 0x1a9c651899315f2 0x1a8430b865d0d5e) (w 0x48420581cb14da 0x2c03a856f0062 0x260c292844b004e 0x2c65189930ad6)) (q (w 0x102c0e580750ade 0x522013c325004b 0x232c123812703fa 0xdac44c8c2501d6) (w 0x246408382d918ce 0xc401b82cf004e 0x328c4c9856112f2 0x1a8403a856f0016)))) (q (q (q (w 0x48420581cb14da 0x24ba012c0250452 0x260c01281bf03b6 0x1d42b7856b0016) (w 0xaf4051863a8017 0x8e0e4836f0046 0xbea012c2011b51 0x148a013c22b1b62)) (q (w 0x1a7c35481910676 0x7cc18340318b96 0x1260fa8306806f 0x181203ac56313e9) (w 0x84a069c36f0d0a 0x1a6c2d540e58ace 0x123c0724121939e 0x1042a140e59896))) (q (q (w 0x125c54d40419502 0xd2c54141918a62 0x72e27b865f148e 0x76e60f86751181) (w 0x28720f8c7f704e1 0x39ba0f9c6c9146e 0x306c52a80130022 0x7fe2b28bed0a02)) (q (w 0x382a108c3fd12a9 0xcac04c42139896 0x8fe083888a8477 0x17a2122c3a11381) (w 0x262126c7df09ce 0x319448742638642 0x111c0b8889a84ff 0x243c022891082e3)))))) (q (q (q (q (q (w 0x1a6c57342919226 0x17602e87b0857b 0x33c418e83fb0c69 0x2a0c12e889105d6) (w 0x27143288af70666 0x49c28280f50c66 0x1fec438895710c6 0x1e7403080670e86)) (q (w 0x6fc62582ff0f62 0x8a436684c912e2 0x20945d286b30792 0x8ac648868685e7) (w 0x2e4c2368827045e 0x182c4b185731206 0x18542cb83fb0a6a 0x78c32c88bd0c2e))) (q (q (w 0x1acc3668ba505e6 0x25c40df8c4b12e6 0x8ae39682290992 0xbce0338b2b041d) (w 0x262180c3011065 0x286c04c41ef83de 0x306c4bb43038456 0xc0e18185c90b6e)) (q (w 0x1b5436b8b7912ed 0xd4c69288330d4e 0xc0c11580990d66 0x233c20385728657) (w 0x1b5c3668ac50e2e 0x196435986a70daa 0x328c1208ca08687 0x12821bbc4ad0952)))) (q (q (q (w 0x4b40af8cf10032 0x3e422587250ff6 0x15cc3ce873f0206 0x1b344d1890313de) (w 0x258c4b881bf065e 0x12cc2dd897686f3 0x165c1bb83791122 0x132435983431932)) (q (w 0x8ac04c83291222 0xf62115c32b0606 0x8ac3cd43039a06 0xfec301879c8457) (w 0x240c421432b9346 0xdde14d86fa8687 0x1cc43e58cb10ef1 0x102e005896c86f3))) (q (q (w 0x208a197c32f0131 0x3a0c109443f8e0a 0x27ec64f8aa8888f 0x2602239ccdd0cde) (w 0x19bc1ae88970956 0x1d9435f448f993e 0x5a224dc3b50762 0x1a7c24784731a1e)) (q (w 0x19bc24d86fb0d4e 0x123e164828082d3 0x89224dc99b07cd 0x2dec0d08255013e) (w 0xddc041409f8786 0x104a018c5cb0062 0x31433f80730af2 0x28c51a808716aa))))) (q (q (q (q (w 0x22c1658b768107 0x3162e0876a810f 0xcdc0458eb5029d 0x445b414f84ae) (w 0x28c0264377915a 0x37841e181a10642 0xb9418481dd10fa 0x1360da81ab034a)) (q (w 0x8941e0829b0e01 0xf064da855c8537 0x22bc21d84d509a6 0x8e445684f1008a) (w 0x1dac2da85c50b82 0xc7419183bb116e 0x377c72e81a50536 0x8e60d582e5009a))) (q (q (w 0x4427880a1161d 0x1dac04585b50b8a 0x2a9437e40a18776 0x28418e821d010e) (w 0xb946ef8e5d0472 0x136190804d034a 0x234000803112c9 0x260c4c08971153a)) (q (w 0xc8c4f68321013e 0x22c41e18b570c3a 0xb94026889310e6 0x6fc0dd81a50792) (w 0x20a018c1b50356 0xf0c19180e9198e 0x1de41ba8036809b 0x44b28387009a)))) (q (q (q (w 0xc6c1918983153a 0x25c42ce80e905ca 0x21cc45883210232 0xc8c5b540379126) (w 0xcb43e5807b008a 0x351428385c106f2 0xf0c41b88171a3a 0x1edc006404d8642)) (q (w 0x43c0268d1d11ee 0xc401b8119022a 0x6ec0df81ab036a 0xdda026c3c3034a) (w 0x1ee4578323018a 0x1ec3218323116d 0x1ee19088b30132 0xeec3b58d1d0f5d))) (q (q (w 0x46c45480e9029e 0x13472e807b0226 0x6ac0da8031006e 0x1360d281bb037e) (w 0x16c41e8814d07dd 0x95c191855b0b7a 0x96c5a5819e80f7 0x20c03d8b8e8107)) (q (w 0x4640878d450786 0xdc02681dd10fa 0x6fc0d581b50062 0x22c2018c1a50376) (w 0x289201bc1bf0356 0xcc018404d837e 0x21e4022886e8063 0x140c1e6407b90e2))))))) (q (q (q (q (q (q (w 0x21e0df88728107 0x226204fc1ab116d 0x35b45b140a1836a 0x43e198809881d3) (w 0x24545d681010dc2 0x15b4488890f1896 0x4562f385670d3a 0x21920a7c4731691)) (q (w 0x56406d8885018a 0x53c488890d0202 0x45448c82910ad6 0x17343ee40c58bce) (w 0xfcc1fc89f081b7 0x42c1154115901e 0x39e1c380e6833f 0xd22043c1bb010d))) (q (q (w 0x351c13841dd8386 0x8e60758412843b 0xba212dc5070c9d 0x1acc69a429b890e) (w 0xc6e1da8c7485d3 0x93a190c6bb085d 0x192455c424f8a3e 0x8e1be8022865b)) (q (w 0xf6a198c3b90a91 0xecc1384349838a 0x30e28380c286eb 0x111a0a2c6ed0289) (w 0xb0c04c43778d82 0xb1616280988587 0x26215cc2b90131 0xca404c42cf859e)))) (q (q (q (w 0xc9619280988653 0x262168c2d10131 0x8f404c42bb8576 0x1de03b8098847b) (w 0x262038c0710131 0x1bc04c406b80d6 0x85e10b809880df 0x26210dc21b0131)) (q (w 0x7b404c42198432 0x906120809883db 0x88a04cc2470131 0x8a411242238452) (w 0x7ee11481fa844b 0xce2123c22905a9 0x8a403c42d58452 0xce6114833a80f3))) (q (q (w 0xcca19dc2291ca1 0x1c1408a42298452 0xde621a87f08667 0x4521d9c11d0ab9) (w 0xb7c5ec43b98e0e 0x1ea44638af51832 0xe221e6c6c91096 0xdec5c289a30f66)) (q (w 0x78c13085910c32 0x1f94102820f1bd6 0x1ea403383f307f2 0x294c42587270eee) (w 0xf4608a86c91082 0xfd41e882ef1039 0x6021e8c8a907ee 0x1fa46c681818aca))))) (q (q (q (q (w 0x2dc441083d107b7 0x124424483f507e6 0x18621e8c115091a 0xd221f7c37b03de) (w 0x186430b865d0752 0xd840f180150fe2 0x23740f9835306d6 0xfbc177881d05b2)) (q (w 0x4541f983f907a2 0xd2645483f707ea 0x19041d4ccdd1041 0xfcc41181810fd2) (w 0x1c243f8418187ea 0xd24382818087a3 0x43c1e84181822a 0x3a2c4c081150693))) (q (q (w 0x253c244848d0922 0x17ec1e844138302 0x260413c841303f6 0x1ad474587170c32) (w 0xfcc1fc8181129e 0x12342488489022a 0x104e38481148303 0x253a1d9ce1d0765)) (q (w 0x104c41180dd0e0e 0x207206ec37b022a 0x2ce4410820f086a 0x78c1fa823303fa) (w 0xfcc1fc837b0c32 0x104e06e87f100ce 0x17ec4108d5d129d 0x104c3b9884719ba)))) (q (q (q (w 0x3761fa80dd0fe2 0x1864209c27903f5 0xeca217c6b50e2e 0x10ee0bd83f707ea) (w 0x16a42cd841f1ba5 0x33dc6da82331562 0x13640f187ef1802 0x197434886170882)) (q (w 0xfa43f2825f0592 0x1ddc033848d0922 0x21243eb884b0e4e 0xfcc217894f1aba) (w 0x60421d811507f2 0x104c309423381ba 0x8cc71f43e98c32 0x374217894f022a))) (q (q (w 0xfd41d483f907e6 0x1c141a4894e81bb 0x3862119c0dd022a 0xfcc1d983a983da) (w 0x6040bd83f707ea 0x60432380dc8303 0xfd408a83f307b6 0x37624684910912)) (q (w 0x45411986450691 0x124474589810426 0x27243f48489091a 0x88a06ec0dd129e) (w 0xf2419c4181852e 0x181c04188368447 0x23740d281b30c82 0x208440e82d918ce)))))) (q (q (q (q (q (w 0x16c44a78d11167e 0x14ec29f89f706d6 0x45408680f1002a 0x5606e881707e6) (w 0x45438389f7129d 0x207200ac0150fe2 0x205c1cc83af1b16 0xfa4167408381ba)) (q (w 0xbfc0f1861881e3 0x1b0407883e706a6 0xfcc3d487270106 0xee43f881cd07f2) (w 0x20e00a856d129e 0x19041db8bf91041 0x1fc4041884b0d92 0x1fa42b6894f0772))) (q (q (w 0x2082041c0150ad6 0x1fa4364864108e6 0x2c434740f181ba 0x20dc167850704b6) (w 0x4a40d4805700ce 0x3c44258745024e 0x1fc404188a90202 0x1fa406e88170772)) (q (w 0x542b6894f0ad6 0x541998822802b 0x253c217810e8107 0xfe41f987f10106) (w 0x5441181150e12 0x20dc06f87e8802b 0x1fd445481bb0846 0x312c4108d1f18ce)))) (q (q (q (w 0x208c1b080dd102e 0x45400a87ef0e12 0x20c194881c8107 0x10fa041c10f0fe2) (w 0x205c08a80b1808a 0x5600a87ef01ba 0x544a7842f0105 0x1e200ac3f907e6)) (q (w 0xcbc23e8c830186 0x541f985010ae2 0xc8c40e40799896 0x1fa400a808387fa) (w 0x312c410854500f2 0x541fc83f307de 0x20c00a832e80f3 0x20e6258821002a))) (q (q (w 0x208c041806907a1 0x1e64a7811500f2 0x1e603c80dd102d 0x20e1db8bf91d21) (w 0x5408a870706f1 0x2c403c40c380f2 0x1e608a80dd102e 0x2082058cceb0621)) (q (w 0x30c40e83fd16e2 0x1fbc00583ef0fd2 0x5406e881700f2 0x2dca03cc3f307f2) (w 0x2582061c2d103a2 0x7b404c40df8016 0x1a6c67440f1858a 0x8ce2cb876a822b))))) (q (q (q (q (w 0x212c39380ed04d1 0x21243eb8843140e 0x96e1c3830681db 0x1c6a066c2d10199) (w 0x11942ab42699d1a 0x103c5e886170aba 0x2e743c543078c2e 0x2dc6448019056a)) (q (w 0xeac16c8d93025a 0x97c4c487a30e7e 0x344448189190732 0x1b4c5ee8b991c3e) (w 0x16944a6892f0d8a 0x1a6c50740b7916e 0x6c00e801905fa 0x312c08789288033))) (q (q (w 0x762c481348037 0x4d64c680691255 0x24c449289e31241 0xaec12e42b580d2) (w 0x108c2a742bb858a 0x94a17ec95f12f2 0x74374874b04d6 0x56c0af86930a22)) (q (w 0x1b144c98365166e 0xe741cf839b116e 0x1d444c682bd061a 0x2f9439e89a910a2) (w 0x49c39f8a071486 0x24f200ec8990142 0x104430b426b8ace 0x145c74f430d8cb6)))) (q (q (q (w 0x1a4416781e88667 0x13ec14d865b16c2 0x122c4ab810b12c2 0x16f420886c10666) (w 0xb3c34841e98ad6 0x2c8c38389290673 0x13ec14d865b0852 0x104436083330916)) (q (w 0x191c320856b0b7a 0x122c14d41e983d2 0x21e416886908693 0x1e743a18379807a) (w 0x13ec497836105fe 0x1bbc4c98339070f 0x78c0f784410d4e 0x191427d830d0cb6))) (q (q (w 0x7a44af83491312 0x16f4360848b090e 0x90a0f4c56d0ad6 0x108c0808b310cd6) (w 0x13ec32d83388487 0x257c1fe86c28673 0xeae2b689890ad6 0x10d21d9cabd190d)) (q (w 0x1d821dcc02d03f6 0x74c0b681651b12 0x186c350802b012a 0xae36082650772) (w 0x182c46d8c730c55 0x1a3444c861b0cd6 0xac164809304ee 0x7a443c84fb0972)))))))) (q (q (q (q (q (q (q (w 0xce41fe89190846 0x25e44c4856b12be 0x16f420886c10666 0x892015c65b0ada) (w 0xf9c150831d072a 0x1a84169843510c2 0x2224360861b0d5e 0x7ec1d5409583aa)) (q (w 0x2340478265012a 0xac27e80890972 0xce41fe89190cb6 0x1044360833312f2) (w 0x26242b5895f0b7a 0x12f4126402b8ada 0xd940af845f0b3e 0x1d444d28a530faa))) (q (q (w 0x1cfc39e87411326 0x1254182812d148a 0x108c4a6898d0bce 0x12fc126409580ce) (w 0x57c4ca845f0b3e 0x1d043a889a50faa 0x108c096873f0e7a 0x142c4c9836502cb)) (q (w 0x2543ba85410dde 0x14942f3849503f6 0x24bc4a6898d03d2 0x15ac4af80670056) (w 0x1b0419989791312 0x2562b685bd0822 0x2a1c22f84c10499 0x59452987d50a26)))) (q (q (q (w 0x4b41b2873d0e82 0xa7c30586ef1326 0x28444c80950c36 0x12e403e808d011e) (w 0x14942f384950112 0x108c4a6898d03d2 0x1b0419989791312 0xac49785bd0822)) (q (w 0x15b42b5895f00ce 0x1f632d84fd0166 0x9dc0eb829f17e5 0x12e43028e1d0126) (w 0x246403e84fb0cb6 0xccc4bc898907fa 0x257c2de84110d82 0x1f62b6802b0ad6))) (q (q (w 0x7bc37783871325 0x110430b86a703c6 0x1b0424584870cb6 0x15ac4af85bd0822) (w 0xd2403e802b0ada 0x1f607580028057 0x12e413b802d03f5 0x22627d865b0c36)) (q (w 0xfe01f80430251 0x1032021c7070afd 0x16e407e408f9d62 0x23e0a3808f1676) (w 0x24e3838169124d 0x256312862908b5 0xa5460f827b1301 0x1e544d48e2e8167))))) (q (q (q (q (w 0x59654a898281fb 0x25620b6c66b1b09 0x337c43041e98016 0x9de15c825c84cb) (w 0xe4213dc35b1a29 0x1ac63f42b98f8e 0x10ac3878dd680d7 0x19040f44305820a)) (q (w 0x1d7c69a433392fa 0x24c5ef89848693 0x118c236855486cb 0x2e642128633070f) (w 0x209460d89810a3a 0xe4420384248723 0x185c1c386908723 0x147461881ed0cba))) (q (q (w 0x249c16788771302 0xe444c28707067a 0x25f432089590c86 0x7f4711433d86ca) (w 0x25fc49f80990476 0xb645264387820e 0x11bc1c381e303de 0x30c21c3c50d07f6)) (q (w 0x2cfc48983870752 0x6c443b89810db2 0x1d8c3484387859e 0x25c44b283870723) (w 0x26140498333059e 0x7a049c5450216 0x24e4938093067a 0x1c1c4c2833d09c9)))) (q (q (q (w 0xd944be40938126 0x24e04986430667 0x24c4ac86410665 0xcce07a89bc8127) (w 0x330a19ec4cb1cc5 0x18bc3168283098a 0xc940fe837103ca 0x1a642d6831d1126)) (q (w 0xbe448182ff05ae 0xd4c4bf893f1a2a 0xa2459642838762 0xfc005883d12b2) (w 0x7f40f2862f0c5a 0xb5c34c831d064a 0x25fc49f82f905fe 0xfe1d8816912fa))) (q (q (w 0x25920cdc19b1125 0x5a44be8283007e 0x34040cd428386a6 0xa0c07a81191162) (w 0x1d143bb872714a6 0x1b2442588431082 0x30c20cdc4350762 0x1bdc4494283869e)) (q (w 0x212c39382831cf6 0x26140cd89130d92 0x69464d82508337 0x308c1cc82cf07ce) (w 0xcfc44987a90a86 0xb64364884b0e4e 0x3fc14688b08507 0x25f419f88930506)))))) (q (q (q (q (q (w 0x212c39382d902d2 0x69409342898d92 0xe645ba83e706cb 0x1ea40e783110cd6) (w 0x814364884b0e8a 0xc2c3548c60870f 0x3fc45883b70dfa 0x1b2411d838701ea)) (q (w 0xa260b4897d0512 0x8960b48cf50449 0x1c9c68d8333067d 0x2cfa199c6c91096) (w 0xea61d883958382 0xea445880f51cd1 0x224c1468b4510e6 0x1b2442587450666))) (q (q (w 0xec421a8325044a 0x21cc6278478844b 0x6941f382d30592 0x15602a8c2a8667) (w 0xc941d88333143d 0xfc08a89648753 0x1ddc1b5833f1d66 0x294c4218a070e4e)) (q (w 0x212c3a28be91082 0xea443943ab8d92 0x46c1d58893168a 0xc9419982250072) (w 0xa2448983b1086a 0x10120cdc9850336 0x22c470782db0662 0x21cc0308bf10202)))) (q (q (q (w 0xec41d58893168a 0x224a112c325086a 0x6a40d988b116b6 0xb244398aa505d6) (w 0xf9c16982bf18be 0x346a144c3b1034a 0xa24332822501ea 0x1b24192884b0e8a)) (q (w 0x73c3d480b0844b 0x1b2411d884b040a 0x89448981070506 0x7a2058c16912fa) (w 0x25f43648d3b0846 0x7a6000896502d2 0x25c40f480431225 0x252404989850336))) (q (q (w 0x260443b89588087 0xb6c18c80f5184e 0xcfc458803f0d36 0xb241c0889302b2) (w 0x2c41a9800112ca 0x212c39387770e8a 0x35744208a53134a 0x25c4618816912fa)) (q (w 0x7a44898043086a 0x25244c2819b12e2 0xd0430840018126 0x10e5038120807f) (w 0x29f448f8b111a69 0x1af41a440b18b76 0x19dc54141699836 0x2094090826f1126))))) (q (q (q (q (w 0x210c3938a070cb2 0x259449386c91096 0x247a090c98502d2 0x1b145cc82e3007e) (w 0x249c38389850242 0x2022000c0930002 0xfec469403f9a9e 0xd0c6ae40938c2e)) (q (w 0xe3c13a80928243 0x19642db8b991246 0x306c68c807f06a6 0x5a6412803f1a9e) (w 0x48404982410d21 0x12a44918dfb1252 0x5a45e08c77095a 0xd4c2cb86bb0cb2))) (q (q (w 0xfc6a78c1b1a32 0x2cec5e0403f904a 0x18cc203846308da 0x19044908b99084a) (w 0xfc137866f1252 0x209432c8c1b1a9e 0xa542338c42807f 0x5a61a186c88127)) (q (w 0x1c2c085803f003d 0x190c1c3403f8002 0xec45a2419b9316 0x326c55b891b10f6) (w 0x7a614688b9035a 0x190c6ae884b0e8a 0x290c50e42259316 0xe841d182670e7e)))) (q (q (q (w 0x3fc5d98179024e 0xc9448d82d9035a 0x22e40a88991044a 0x7a41924225851a) (w 0x326c425891b0e8a 0x7a614688b90d92 0x304c38582250be6 0x231c48d42258e0a)) (q (w 0x22e45918225086a 0x1c144b08c13051a 0x13dc27f887b1d02 0x15ea112c7050d22) (w 0x1a34008858b09da 0x15ec518424186ba 0x1b1c12086750022 0xfc2928403044a))) (q (q (w 0x4fa133c0010e0a 0x11b42c280f5135e 0x246c13385050126 0x30c45188b3f0732) (w 0x1a4400886d90dfa 0x1b1c11282410cea 0xfc29284031826 0x304a049c0010e0a)) (q (w 0x401f80930ec6 0x190c0d781e88127 0x327c169898b10f6 0xa3445c8093059e) (w 0xfc00087051826 0x401f8c130dee 0xd9c1ff8d508127 0x281c48185311d1a))))))) (q (q (q (q (q (q (w 0x8ec36481f31086 0x5c401c89511646 0xc9448d89611136 0x10f431c41af8a4a) (w 0x6bc337821b06ba 0x6be2928403059e 0x7a632381b71d65 0x6be44d8961035e)) (q (w 0x1f24317847f0859 0x1c4c34b8b970802 0x79c54885311d1a 0x21045588a0714a6) (w 0x35741b383591086 0x10ca090c6430242 0x81462188b90462 0x246c6a980f501fe))) (q (q (w 0x48421a81b71a36 0x2544740898b0c86 0x112c13880391322 0x14942018009145a) (w 0x1440784039801e 0x21dc0088c431862 0xe4167806f0362 0x5c444d81af145a)) (q (w 0x1c1429284030126 0x3c000803f1826 0x14402a40398012 0x1be32081f280ab) (w 0x26402580471855 0x7c02a806f03c6 0xc94364891b0f5a 0x258432082cf0476)))) (q (q (q (w 0x1c14609896f0016 0x53402781a2808f 0x1edc08b86db1856 0x22e460a83b7051a) (w 0x11c04b404b801e 0x2fa46e240478e0a 0x300455f85f505e2 0x13e3a287d70846)) (q (w 0x444258849092a 0xb6c32183191a66 0x246c18586c880ab 0x2c4b0842300aa) (w 0x1c2c45c804b120a 0x1c144b789511826 0x3aca025c0470c86 0x2c4b08643035a))) (q (q (w 0x12c740898b12de 0xe40238e811316 0xe6000803f0e0a 0x2122023c44b08e5) (w 0x1254699884b009e 0x2eb416d87b71c12 0x262c1fe8d2b1172 0x24144a88647008e)) (q (w 0x1c1401f8c130e16 0xfc4b780df0002 0x25ba023c0010e0a 0x20c45c404b81be) (w 0x308c1e680f5009f 0x984102844b1322 0x1ddc6f58591041e 0x191c4208a5300ce))))) (q (q (q (q (w 0x20fa02ac84b0f52 0xd3c12d406f82f6 0x22e460a8c4f0d56 0x78c02a84b700de) (w 0x212c3a28777041e 0x1ba02ac98b0896 0x1be45c8c191356 0x1564c580551ab9)) (q (w 0x20e1d88e930f2d 0x20c0bd8119009d 0x246c699884b0e8a 0x2fc202ac44b00aa) (w 0x37fc45c4083835a 0x191c03380828127 0x246c049808381fe 0x25bc02580551cae))) (q (q (w 0xfc6098705008e 0x1262023c0390002 0x313c3db86a9086e 0x3fc45c8c15009e) (w 0x190c1028d6b01ea 0x1c04335866f1316 0x66a025c5250806 0x25844d7836f1742)) (q (w 0x22e404181ad01fe 0x12c1cc83b7076a 0xe42025c5250806 0x21ec02ac2d30a0a) (w 0x35744258745156e 0x22e2041ce571316 0x7a40d6889b051a 0x20c4b080670c9a)))) (q (q (q (w 0x190c72b898a8107 0x11c025891b0106 0x401f8c130e0a 0x15ec2c540478072) (w 0xd742558e090362 0x100c167866f17ea 0x19d42c5868e8097 0x1614031864c8107)) (q (w 0x196c34884ff10f6 0x15ec06880831c12 0x100c16789611646 0x12e36385250096) (w 0x3422049c2cf10ed 0x305448d8399035a 0x25e36c8b3f0dfa 0x6c404b80931c11))) (q (q (w 0x12e025823b059e 0x13a049c00b1645 0x41c07f801f17b6 0x13e609870501ea) (w 0x80c337822701e1 0x1e9c3a1812b00ae 0xe644cd83b50a86 0x25e192891b059e)) (q (w 0x2d1443d806301bd 0x164c5f8889b06e2 0x1c0433b866f0126 0x19dc2554097812e) (w 0x28d43658e0906e2 0x6b444d88b905b6 0x13c04b81b70b0a 0x25bc16783251236)))))) (q (q (q (q (q (w 0x304c01c80470096 0x8ec0008705007e 0x401f8c13008e 0x288460583208003) (w 0xe64eb86591c8e 0x292a01fc2170491 0x294c42587a9040a 0x4c06e40479082)) (q (w 0x170c2d9800d0022 0x460d8d190097 0x22ea027c10b003e 0xaec3098ac51192) (w 0x288464c83450d4e 0x2f9a04bc6bb0cb2 0x1b8c49140df8d2e 0x45e2f58ac48217))) (q (q (w 0x4a429580df01a9 0x21043a28a0714a6 0x19c6ae884b1086 0xd40fd40df8c82) (w 0x16fc49e8e06806b 0x4862af8bed1416 0x66e32e82c50d21 0x387462787c51235)) (q (w 0x18140d281af8336 0x7a602787070002 0x147403181bb19fd 0x13ec2838e0910f6) (w 0x3acc0f441f389b2 0x25840008605034a 0x7ca0f4c04f0e0e 0x1b240f481f389de)))) (q (q (q (w 0x438389611646 0x3fc45241e9809e 0x66c70e8c4f120e 0x18140d281271d66) (w 0x14741f242038002 0x4b40d484ef1782 0x141c433806311b6 0x212c3a2820309f6)) (q (w 0x24a432080010d92 0x50a0f4c1e91242 0xbd43268eb300b6 0x2ac42988e8d07aa) (w 0x281c425872702d2 0x26202dc6c91086 0x7f402b887b05a2 0x22e457a8819118e))) (q (q (w 0x66c70e8c4f1236 0x50e383804f03de 0x1ea410287030a55 0x294c4218a071096) (w 0x1932101c6c91082 0x19c101891b0062 0x1ea402787070286 0x7cc364884b0e8a)) (q (w 0x258459186c900b6 0x43838a2f1316 0x16e0f48597009e 0x22920a1cb271555) (w 0x313c5c0890711a2 0x37a0f9c19b1c3a 0x24ac2cb8a3b0976 0x107c60042038002))))) (q (q (q (q (w 0x2cdc06f8697191a 0x165c0f98203110e 0x1ea402789311256 0x294c4218a071096) (w 0x1b2442487d71082 0x28ec2eb40df8c82 0x17e427784fb01a2 0x248c490892901be)) (q (w 0x13c00081e900b6 0x17142da84ea80b7 0x5a468d87db01ea 0x165c66681a50aca) (w 0x37e000804f1a0a 0x246c0f4cd1f1171 0x190c0cd8e1d189e 0x262c000850101be))) (q (q (w 0x6ba06fc04f0e0e 0x466681a50a02 0x106c31e41af809e 0x1ea4102830b0e06) (w 0x294c4218a071096 0x103c03c42039082 0x387421c8d6f027e 0x6bc101891b042f)) (q (w 0x34142cb85010aca 0x6be3648001009e 0x2e0448d84f91171 0x190c0cd8e1d189e) (w 0x28bc4c580df035e 0x33340d285010e0e 0x13c02d8d050b2e 0x272c51d40df8002)))) (q (q (q (w 0x346c1b580f5110e 0x22920b4c59702d2 0x313c5c0890709f2 0x6be321819b1c3a) (w 0x33340d2850102d2 0x24c40008d050b2e 0x241a0b4c929009e 0x281c0f983c5042e)) (q (w 0x1b2442588430f52 0x34142cb85010aca 0x5a40d789230002 0x165c06f89231252) (w 0x14046668d05034a 0xa7202dc00100b6 0x1b1c02d84030e0e 0x346a02dc04f0002))) (q (q (w 0x2d740d280f51646 0x157c28b81431052 0x13c000805b11ea 0x24a43208d1a81bf) (w 0x69406f87071242 0x2d740a1882901ea 0x428b855f11ea 0x2fa415c40df80b6)) (q (w 0x6941608abf05e2 0x108c00086050336 0x141c310845e82d3 0x2c1426b41af89b2) (w 0xb0455f85c1092e 0x6bc0cd816900ce 0x1d143eb891b1c3a 0x1b2442588490f5a))))))))) (q (q (q (q (q (q (q (q (w 0x254402d85250002 0x262c06f801f0846 0x1b220d7c04f0e0e 0x347470341f38f5a) (w 0xc641e18bf3053e 0x258459181ae8407 0x219a0d7c04f0e0e 0x1364283845f00c6)) (q (w 0x1f5c4838e1d02d2 0x212c42487ad0e8a 0x16c29280010d92 0x37c00f8423123a) (w 0x6bc49089290c82 0x19040f9890682d3 0xf0c0ac88a483e7 0x23fc2e08d1d110e))) (q (q (w 0x190402d800102d2 0x7c490892903e6 0x16c00581af01be 0x225c4618e0880b7) (w 0x132c14b880c81bf 0x337462480df0886 0x1c046888c331d02 0x16c02780010cde)) (q (w 0x57437c40df8e0e 0x5a62808d3f1542 0x16c337800101be 0x30cc4618bc081bf) (w 0x16c00080df0cde 0x1b1c000829d112e 0x22920d7c0df00b6 0x41c08089071bca)))) (q (q (q (w 0x69400f806717e2 0x13ec2ff86050abe 0x6bc61988ff1782 0x402d85510c8e) (w 0x57206fc0df1242 0x5763378bf51542 0x468880df09de 0x16c337816900b6)) (q (w 0x326c4ee405b8002 0x23741a983e7034a 0x42f3891b05b2 0x37e02d83c9009e) (w 0x5a60e78c630615 0x6be4d186e701a9 0x7ce48d80e91171 0xa7a10bc0ff05c1))) (q (q (w 0x7de33481f7082a 0x246a10dcd3b0d91 0x50a112c98b07fa 0x157c2c0870109a2) (w 0xedc0f942318a2e 0x13c59180df0732 0x5206fc05b059e 0x7ce00680130022)) (q (w 0x7ca120c1d31959 0x16c37e86d90672 0x123a124c0011a3a 0xfec0178a5706a6) (w 0x197436486171086 0x322a133c90f03da 0x82413d841f01da 0x22d445688b3035e))))) (q (q (q (q (w 0x281c0208bcd1752 0x212c42187a90e4e 0x99c16c83890d92 0xedc1cc80df0122) (w 0x9244cd816104be 0x22aa020c00100b6 0x584020890d01d2 0x9241cc899b076e)) (q (w 0xcea020c05b0002 0x1b640f940df8d8e 0x102074cd1d0dfa 0x1aa40b4404181be) (w 0x37e380866b0dfa 0x3b64c58e7b1129 0x58602d80410475 0x382c08480df1ab9))) (q (q (w 0x5a668e86fd0db2 0x219426c81a919fd 0x6be4788cb50a3a 0x3aca124c4ef1bdd) (w 0x6bc4428267834e 0x2eb40338d5d0212 0xb24124890d122a 0x16c5b081691336)) (q (w 0xf020d7c00102c2 0xc4420d866b01ea 0x1ea4102830b008e 0x85c45940479096) (w 0x1ea43a28047130e 0xedc12f86c91096 0x5a40d783991336 0x5a60b08b6100b6)))) (q (q (q (w 0x6940d38bad07cd 0x30c475982c9069e 0x2d84020890d110a 0x16c0b4824102c2) (w 0x35cc75941af8002 0x1b6c4ad8c5f06de 0x1b2467a86fd01be 0x225206fcb6100b6)) (q (w 0x11c459895b04ce 0x1b2406f8399076e 0x2d840b48241035e 0x16c020800102c2) (w 0x108c320821a8083 0x11d4148804512aa 0x42f38041003e 0x19d41ef8dbc8083))) (q (q (w 0x50c736899b1d2a 0x157c2c08231164e 0x10402d80010a2e 0x28d419f8de0808b) (w 0x3d40c981010d32 0x2d9c5988a8703fa 0x296c38086a50cd6 0xce40f984690b62)) (q (w 0x246c48689150846 0x294c42587271a3a 0x10400f86c91082 0x114000804f00b6) (w 0x37e0e98da0808f 0x1eb44b08e7b111a 0x1c9c02d82cf009e 0x5860008cf51096)))))) (q (q (q (q (q (w 0x33d40b080df01d9 0x402d82cf009e 0x1b24023884b0e4e 0x1eaa023c045003e) (w 0x41c3a781a50366 0x21d20b0c36b0c82 0x1d3c03181a51a16 0x5844ad8107030e)) (q (w 0x33d406f82f706d6 0xce416c81f30b62 0x347402380931692 0x104022801f059e) (w 0x11e000804f00b6 0x3140ac810d1109 0x212c3d48d8b175a 0x7c02080010d92))) (q (q (w 0x31602d8399008a 0x63449c809b0f01 0x1b9c0d484a5031e 0x22ac436835b0dca) (w 0x26e32082f912ba 0x22cc43a80631b35 0x2d404d410d92b6 0x21b40d4812b031a)) (q (w 0x4bc08686411156 0x1d0c3ad85b114b6 0x7cc23483fb1486 0x185c3d187a70f52) (w 0x150c26c84ef0a0e 0xce40f6819b0cba 0x53c04982d9020e 0x266c1db825f018a)))) (q (q (q (w 0x10404880470732 0x7c000804f00b6 0x11e02d823b008a 0x32d412688db1109) (w 0x245c04885e70afa 0x1a9c57e8ba28127 0x7cc2de80890812 0x1b0426c84bd0126)) (q (w 0x2afc22f83fb092e 0x243448a80670846 0x269442587450a4a 0x21243eb884114a6) (w 0x7c02d80410d92 0x114000804716c2 0x28d41d088b28127 0x261c4ad80ed000a))) (q (q (w 0x13c6d18d8b1316 0x210442587270f52 0x1204dcb610d92 0x256c45980b5848a) (w 0x41c580898b130e 0x7cc2de84fb0812 0x1ea439380930136 0x3474364884b1082)) (q (w 0x7c020805b009e 0x11c5b08001008a 0x13e0238b61018a 0x932049c5b10441) (w 0x228c57e8e6919c6 0x24c08485bd0812 0xb0424b84d9097a 0x269452987d7157e))))) (q (q (q (q (w 0x212c42088490e8a 0x243448a8d5d0846 0x149404885e7122e 0x11c5b080010082) (w 0x24e022801f00b6 0x26e0838cbf039d 0x33d438081a501a5 0x382c03385b117e2)) (q (w 0x34745b0809b12b6 0x31602d81070002 0xb4c44a837d07cd 0x2fc443a81a5034e) (w 0x256c4598067118e 0x16f427d84090136 0x34740498107018a 0x11c5b080010082))) (q (q (w 0x11400f805b009e 0x26e1028e70809f 0x382a062c5b10c09 0x391406288950482) (w 0x43403381d50a0e 0x345c04d895b1166 0xb241248093020e 0x13c1cc899b076e)) (q (w 0x11400f804716c2 0x10602d80010082 0x4c008800d00f1 0x2fd425584ef001b) (w 0x463378c33059e 0x1572009cbf90081 0x198c346404580a2 0x13e006804789f6)))) (q (q (q (w 0xf7430388970aed 0x266c164804f09de 0x30cc02d86c70026 0x4e020866f0002) (w 0x30cc0f984ef1b79 0x2fe44cd82c90cde 0x13e02d80010082 0xf7430385370b5d)) (q (w 0x344413c86ab04b6 0x13c277834f0d1a 0x266c1648047001a 0x30cc337801317f2) (w 0x4e02d80010082 0xec468e83390019 0x16c0008013151a 0x46c029855c8083))) (q (q (w 0x1aac70e81f7002a 0x3459f824f0d52 0x11e54683b11a3a 0x18c407a81fd0729) (w 0x196c346866b1662 0x34cc211884114a6 0x2d84023801f08ea 0x3427d80bb0082)) (q (w 0x4c54683b11a3a 0x387200fc00100b6 0x16c009801f0592 0x16f42088088803f) (w 0x2cfc027c6a70d3e 0xec468e800d086a 0x10d400f8041151a 0x7e000805b0026))))))) (q (q (q (q (q (q (w 0x3400f866f1185 0x4c1d88a8d1a3a 0x32009c05b0002 0x20a4006401f997a) (w 0x157c0e680851d36 0x20a40f5801e8083 0x1ca4660401f8abe 0x1464ca869b0a26)) (q (w 0x1a9c356816f0029 0xa8c14c80ab014e 0x38406f8673043e 0xf740744015875e) (w 0x8b2042cc31086e 0xab400940898592 0x1852000c05b0002 0x4e35d866703da))) (q (q (w 0x1aa45338c930aa9 0x313a02dc6fd0e02 0x13ec0cd4093827e 0x29e3db800c8137) (w 0x29400640ab9a3a 0x342778868814b 0x5da05dc1ef094e 0x9da069c6d90a3a)) (q (w 0x1bf41f386db0586 0x3b632e8d9481d3 0x306c05881cb0019 0x76c00640b18da6) (w 0x34142b285c50b6a 0x53e07f8ea28213 0x1edc0acc0d70019 0x5860d883b7189e)))) (q (q (q (w 0x244a042c0851999 0x13ec00641698e12 0x3444353815d1cee 0x225c006416f9866) (w 0x5de255866f06ba 0x2ea0c7c2cf0cde 0x6be6198c49047a 0x320e5c511172d)) (q (w 0x73635486d913ce 0x1261bd83370091 0x320e7c2e714dd 0x2ff448d41d58182) (w 0x3124740818083b7 0x32b4124800c8303 0x7ae16581d111e2 0x19bc61988c30019))) (q (q (w 0x19c20e805083e7 0x11e023843480a3 0x3210bc06305d9 0x36dc022421b8b6e) (w 0xc543298444808b 0x68c007814c843f 0x3e18a8553088a 0x1be436d82bb0105)) (q (w 0x23d428b81430cea 0x1c72041c16f0abe 0xa34007414d8d82 0x1b64618825705de) (w 0x19d45fc805b167e 0x38c2007c3b10e02 0x29406541a381fe 0x32052c1c3149e))))) (q (q (q (q (w 0xb4452780a509e6 0x88602b80a58386 0x8c601e812d10ca 0xbfc1fd81e31945) (w 0x3211eca4314ae 0x1a9c33c824594d2 0x2132126c6910d12 0x165c174424f8536)) (q (w 0x99e4a188f284af 0x23c4768a191099 0x145c2b0887f177a 0x7b42f2861684eb) (w 0xd4c13bc2c50cba 0x85c38d830284f3 0x1ee4644812d00be 0x290c07c89a90e86))) (q (q (w 0x268c0bc87950f3a 0x22e4627825f04f2 0x9fc16c89351a3e 0x26444a881bf0652) (w 0x2a8c4b08c4b1316 0x2b0c162815881f3 0x2ef468f88b9189e 0x1b3419486a304fe)) (q (w 0x3e40b181710ad2 0x250c13387090b2e 0x56644b824e81f3 0x3a4435480450381) (w 0xf0c08c8d1d0dfa 0x390c05841199896 0x2b1401a87168163 0xd632c8c990d4e)))) (q (q (q (w 0x22540b1cd6504aa 0x1acc03a88d70b4a 0x1c2407c85971316 0x25ba03ac2671896) (w 0x1c241338aa305d2 0x33844b541c18b2e 0x85e28b856308a6 0x58e2cb86b302c5)) (q (w 0x1e4451182a71a19 0x1f8c2f8845f083e 0x290c3b987d506aa 0x19c096873f0e82) (w 0x6fc36688590c8a 0x58c4a889910d6a 0x5c20b1c5a10b32 0x704292816305d2))) (q (q (w 0x3e4384826700ea 0x341407240758b2e 0x2a8c745896481cb 0x19740b640f980ea) (w 0x186430b862d0d4e 0xbe41fd86991b62 0x1cf45218a5714a6 0x78c0f281e70e7e)) (q (w 0x46401b87b1025a 0x19c32286b50452 0xf2454a856912b2 0x24fc4bf800706c2) (w 0x31120b1cc4b12fa 0x1c409480dd01ea 0xdb40f6809900ae 0x2e143ce87431896)))))) (q (q (q (q (q (w 0x1c403b8e7c80e3 0x70c045806b044e 0x1ae48982c51896 0x3d42b480d70165) (w 0x21c01e874f12b2 0x1e743a1806b10e6 0xb141948913170a 0x1ae1b08c4f1c42)) (q (w 0x22c468f83291225 0x95c003816300d6 0x1ae745807501f2 0x9ac0728ad90019) (w 0x85c4b280718ace 0x1bbc353848080ef 0x2ce35980350cc2 0x224c2d682e9000d))) (q (q (w 0x165c03b80710b2e 0x7a035c06b00ea 0x1c60f08a5902d6 0x50c27d81cd1a21) (w 0x165c03bc93d0bfe 0x25b42af88f50a2e 0x35e03a806b1306 0x71c2d788f70019)) (q (w 0x260c069c0d301bb 0x3962cb807500d6 0x295c0f183fb1c31 0x38744c983610f62) (w 0x1cfc68f89191c86 0x257c43c8e59007a 0x22dc04f81090ed6 0x260c2cb80d701ca)))) (q (q (q (w 0x10a06bc06b00ea 0x23a44c9873f1486 0x157c2b2896d0b5a 0x226405080751306) (w 0x32021c06b01ae 0x3960fc8bed127a 0x25b428b88f500ed 0x10c07289930b5a)) (q (w 0x1d44c180d71132 0x25b2021c59700d6 0x3944c985ad0106 0x1d44c180d71132) (w 0x1de021859700d6 0x25b42d680971325 0x10c03b855f0aca 0x1d44c180d71132))) (q (q (w 0x14f2021c59700d6 0x30cc068406b84ca 0x24f428084fb001a 0x168c49840758bfe) (w 0xe0c01a4077924e 0x1de03b892281a3 0x35e64c86590499 0x3964c585a312cd)) (q (w 0x1da07cc36911b1 0x23e20b1c5970926 0x168c037416b91c2 0xb64102828d02d6) (w 0x1a4225832704fe 0x2a8c62580e502e2 0x10c12b8163021e 0x3962b1816480df))))) (q (q (q (q (w 0x34a4354821f0ab9 0x22c412889fd076e 0x19c44180f501fe 0xb6410289c912b2) (w 0x312c4be83271226 0x16b4449810f02c7 0xba400380e512ca 0x10c2cb806f124e)) (q (w 0x165c697892e80df 0xcf42ae40e58086 0x1b5420b8e071cf2 0x19644eb8c99171a) (w 0x1cfc52185170b2e 0x2c4af8067025a 0x22640db8043125e 0xcec037898301ca))) (q (q (w 0x1b5406b40e580de 0x165c09e82cf1932 0x39435e8043125e 0xe1412540d780de) (w 0x35c4b685a51132 0x10c037892f1306 0x13fc04683b281af 0x22c28440e5838a)) (q (w 0x1a24140830d099a 0xe0432e81ed0336 0x226413a8c31059e 0x264c2d1896d0b4e) (w 0x24bc2cb898301ae 0x3a4209ec06f0086 0x395c61586ab00a6 0xcec1d88b3d167e)))) (q (q (q (w 0x10c49782750ece 0x25b42d38899027a 0x260c06b89930b46 0x1182029c06f0b2e) (w 0xa846ba406f87fe 0x145c66f853d00d6 0x364192811c80d7 0x1a7c5ae8b270b2a)) (q (w 0x24f427d884d00d6 0x145c2af80410bfe 0x165c44c85ad12da 0x24bc02989491326) (w 0x6a468440418086 0x21e448c88b70732 0x1dac192828d01be 0x112c618804104aa))) (q (q (w 0x24bc16780530b2e 0x16b445040418086 0x1594280896d0c12 0x25244c9859711ea) (w 0x157c360806a81af 0x16b44b6855f127a 0x25244c985971132 0x14c021892f01ae)) (q (w 0x4ec367833a80d7 0xaa407b8ade81b3 0x107c6108a230402 0x3e413d806f08be) (w 0x1cfc3a08a430faa 0x36445b81a911d2 0x13642778879109a 0x165c12081410ed6)))))))) (q (q (q (q (q (w 0x166c033894d131a 0x74c00f896d0b52 0x19144a4899300d6 0x24bc06b895f0082) (w 0x5bc4c480530086 0x1060298e8b00a6 0x10e288850f084d 0x14e1ff805f1729)) (q (w 0x198c0e484511cb1 0x1edc097884d033a 0x56c1db82db189e 0x1d0c39288b7025a) (w 0x5e43ce80f501fe 0x25244c9836b067e 0x22640db82cf0082 0xc9448c405f85b2))) (q (q (w 0x17e4c1805f00d7 0x3fc0d68d4b135d 0x1ac4c18bb5116e 0x172c2dc800c80df) (w 0x366146805e81af 0x2fe05f818b0bed 0x6b44af8e5909c2 0x172c00640f790f2)) (q (w 0x158413a8147011e 0x2e4c0108268811f 0x264047805712da 0x7f410582b301ee) (w 0xbec60c878703c6 0x207c5a287810e72 0x290c50389a90e66 0x1d043a283990746)))) (q (q (q (w 0xd6c1b4873f0e7a 0x1d3c09389af06a6 0xf244a6898d0082 0x3fc0d682d9059e) (w 0x36445b818f1312 0x1bc4c9805f1306 0x21ac45b405f80d6 0x306c59a89ea80df)) (q (w 0x24bc3848993011f 0x1c9405b815e8133 0x264c07f80b78f3a 0x25b4384801d17ca) (w 0xd7c0df80410132 0x156200ec899125e 0x323c06584b5062a 0x213432f84ff019a))) (q (q (w 0x2f7460d829503b2 0x21e407a805705a2 0x1cfc46d8127025a 0x15ec38489031326) (w 0x7448c809912da 0x6fc020889906be 0x257c4c1805f125e 0x306c6178d18803b)) (q (w 0x24bc04cc7091326 0x7602f801d1306 0xd7c5f2814f016d 0x2de49781bf024e) (w 0xaac3a987991071 0x38741ec815b04be 0xec1af8183030a 0x21140af40cb825a))))) (q (q (q (w 0x17dc26e80b90322 0x22dc5d7872b0196 0x6405b891917ba 0x1cfc093812d0076) (w 0x25b453889030f72 0xd7c3848993011e 0x6fc4a6898d0082 0x264a00cc44b125e)) (q (w 0x226401dc7090162 0x24bc4c1801d0032 0xebc19d401980be 0x4c4542401d986a) (w 0x1ec40ad815f03ce 0x1cfc5218de70ea2 0x52c1a3405f825a 0x14ac1fd83530d36))) (w 0x23c4b68e891206 0x1cfc5038a430082 0x23e0db8067025a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,9150409306713055330424),(2,68627642574071256218776735126068305961),(3,138555176222816),(5,1745097),(6,14631420108),(7,7933045817580971286687),(8,127008694083624),(9,139103388934184),(10,314458295913291669090688847761753140076597),(11,16979255381),(12,9150593985082022076456),(13,136896043286568),(14,74960522106083611569987625),(15,123709488275616),(17,66800826248541567678816308),(18,51177428028172845766521490408034508806),(19,51177428028172845508226540979454287876),(21,1013429227465842808),(23,116561655931021),(24,100609676443681),(25,15503646772),(26,9335174018562070585385),(27,123155906043937),(28,139103724798145),(29,614083246664808797747517595713),(30,153936527368209),(31,127008761045032),(32,118205553811509),(33,32040334631918460255920197),(34,69521167673662057521406087),(35,1035946125218554039),(36,801735851965055028),(37,1139534415615680718),(38,123155771826209),(39,9261278952030099382313),(40,255944746921214765678304919773894848500792100573847593),(41,436895897998303237),(42,13490462865),(44,129660688737417497971785757),(45,1035946675981058238),(46,2213848002167801380869),(47,9683474287777091725844282626655761169253853691912),(52,16711688264),(53,1116998818513469480),(54,1117015861279785025),(55,614066016483056349791983689760),(56,1139534415213011101),(58,123709823844567),(59,9298167936027263213632),(60,9798992004),(61,9150598488138068394000),(62,614082641537667584993763958904),(63,9335047910077265846336),(64,1121520015763562653),(65,123709488275496),(66,1013428127148810293),(67,123154966519841),(68,123708548587693),(71,5132063712967548625628312560279581),(72,1491011),(73,13154639924),(74,886422498856947903665248460839),(75,9335065932173699252264),(76,1116979027304521793),(77,123708816859176),(79,1116979577060073505),(80,1116978477548445729),(82,8043496574799511093288),(83,13826097342),(84,37782510914142569163390998),(85,1671358),(86,127008694264009),(89,1139547609686777897),(90,562197983985518682105849991694856642437151),(93,1013429774737375272),(94,1032467685094302377314320015366),(95,479162768344159580398391616033691265015816),(96,13758963876),(97,8301741978034784763944),(98,1013430326977495200),(99,1103508367040241864),(103,1116993320955412532),(104,9335174018563479871529),(105,1013430876867125405),(106,102762605791365006472323078),(107,121510330744989),(109,1139532215585316948),(110,1013430877068451997),(111,8301904132362797957277),(112,959367336615452819),(113,7181353014),(114,66498484113156975319195783),(115,959370085729984564),(116,869299194304921640),(118,7822338331539607421060),(119,117107988668468),(120,95118896988200),(121,8117504253867792375965),(124,1387177408263987241),(126,1391648022676807711),(132,123709488177309),(133,1139534415010627648),(134,84633293776104745180381206),(135,16711688232),(136,118761685508243),(138,102761830938024324125212676),(139,16980082852),(140,118210923258015),(143,1116958681976872999),(144,139103322169557),(145,169876694155272),(154,65977878904896),(159,13154754612),(160,1013430876397641885),(161,8486475169637500305608),(162,9335047911177784369204),(164,1265541735216627734),(166,972895731307413637),(167,153938137899039),(170,864770299802419233),(171,468410098126192657),(172,9150625511935057764472),(174,16846217424),(176,110513872044191),(177,616561847342987028874842775593),(179,3991977687542609296293890848427492571015880708),(180,1008906380478259254),(185,13960061039),(186,8117414157133615939717),(187,130857387614384),(188,270245118056071190),(190,11437229051169432920091),(191,89464532510094128935411720),(192,127006412292137),(195,4611924736697375571976),(196,31435023117833410527363094),(201,117659959279639),(203,1013428677374107793),(205,13960060968),(207,16980582614),(209,1261038134314115080),(215,127008692928552),(216,13893181616),(220,13892944031),(229,17614360242814205762532211103879192580),(231,9003029041897000099892),(234,119860593500324),(237,1135012117779759134),(238,7564070381167729320071),(239,1121513418626170952),(244,9297870650064822001717),(245,123706669244561),(246,11611185192),(247,11073388584),(248,391859901187940381),(249,15503990990),(250,11611185204),(251,138002468020357),(253,774709854475821097),(255,139103322169545),(257,1062966622330060959),(259,89464348038147043164749831),(262,13960061073),(263,10920936402533539455012),(264,64080447601123426092638249),(265,119860593524838),(266,4612122915423690072093),(268,127005875298344),(269,1139532216055480524),(270,186923486994517),(272,8043496574799510306825),(273,136343804354601),(274,76170812957718852141654057),(276,105565330513961),(277,139104932773974),(278,123708548448429),(280,46527401868423886509600206838917562400),(281,123705595404381),(283,11400650846885726822460),(284,8043753310768690602117),(285,12952436776),(286,1878140138539155509),(287,423386198426705952),(288,123708817023133),(289,1022596809466668905272376369183),(290,1099002568523784398),(291,7084346957107567919145),(292,123708951101613),(297,1806001728584532012),(300,1071976571437711533),(301,7859159749997756579892),(302,12483674284),(305,12281348136),(308,122416283436329225825599492),(311,139104194756797),(312,8322211925),(313,107764019208325),(315,954873084783206440),(318,15168020532),(322,127008694149313),(325,262472305758287684308461592617),(326,12953313437),(327,614086269459063279170169839736),(329,1139527816666407069),(330,120411020517526),(334,9150598488138068787264),(335,138004548583588),(346,1121464482708127808),(350,414377898385080342),(354,11879686184),(355,1121515618522071112),(358,954875284611965063),(359,12953460776),(360,11879456808),(362,136352328237097),(365,13893116063),(370,12282388532),(372,16980582620),(376,15090697708023262289952),(377,3800358072196287201312),(382,846825948168123464490605592607),(384,9335174014165904039988),(386,463918595878232071),(387,614089594041951697600054026360),(390,14295867556),(393,8301994214252627615901),(395,1017926228882333748),(396,14698340511),(397,16778797231),(399,8117436684477735870612),(401,16711606324),(402,12953509928),(404,16711606312),(405,7268431542940552585269),(406,4021795574921199894572),(407,16710533160),(408,510087820219872651512143593616),(410,15348808041206825885737),(411,103915459944500),(413,136351656091689),(414,129756265242800),(415,1387177408264028189),(421,137454792868015),(422,130855843913911),(423,106115557072948),(424,1008923972664475713),(433,8302025742198798557343),(434,18791800854),(440,106115557081245),(441,9335115465172194959549),(442,3210116314929654210589),(443,68010121106633660036661350),(444,693321384108429078441339920424),(445,2007092),(446,106115556941876),(447,2213857015963790319638),(453,139100905775156),(455,7084410015748688412725),(456,13960224944),(457,1135012671898484789),(459,391847256468676661),(466,1121520016568869021),(467,4021755042524284944400),(470,18791604246),(477,12819292332),(478,3837283095438648672264),(479,8523220018653901873302),(483,864796144030818462),(485,1139544860908576925),(491,262470492369558262365773406226),(500,9003029029247045247017),(502,9335047913926496329892),(503,124257967702056),(510,463918595274367017),(513,138552828133500),(516,1013430876397641887),(517,136352931709012),(524,954875284611965060),(532,139103657705574),(536,9298172441277165543580),(538,12953509940),(540,972895730502393991),(544,1062973771504853198),(546,1035941177416278150),(548,1035945575865442438),(551,4612172453921891459101),(554,4612077878327770497053),(555,28412966823211121684848671),(556,99135754595081671299113028),(558,812186592599899355134134648836),(565,15237402456538739040278),(568,12101951378110745747497),(569,127007955943617),(573,1013428127953821748),(577,9150598491985956544632),(578,15053020595190753755202),(583,8707732500884695056524),(589,869298093988085920),(590,1139547059529613432),(591,13430760969463417970732),(595,13758759076),(609,117658347823127),(611,262470492295739760873408970758),(615,68010047279112320812572822),(625,3394592769461329248273),(657,117108525670452),(659,3800421139085892550678),(660,12819202207),(675,3800421137435417001991),(677,4612122915425703354421),(685,9150598488138068492316),(698,229263006146642),(704,123709488275654),(707,1121512861085466664),(727,123709823770784),(745,1135030266232471708),(748,1013428677307343008),(759,762591013505198451598985052164),(765,16711688244),(766,15503564852),(768,1121519466880598216),(779,15839297700),(785,153934379589649),(793,13960208573),(805,136901479456832),(811,200118431744044),(822,215511728767022),(824,58034195162550196081524758),(829,15503843518),(830,1139533865390080096),(833,4611924736697375531016),(846,9187455929888497270838),(848,1022438075987951764),(869,106115489849489),(872,15237573608719084118071),(880,3800421139085892329494),(885,75564984988835240177492022),(889,9150598491986426708088),(890,15973703870),(904,1751936540138848260),(906,1787965337157812228),(908,391859901187940405),(909,1823994134176776196),(911,3800421139085892550697),(913,1540287703248609299),(915,3547445),(918,2072628),(919,1135044003617046582),(921,3481873),(923,15384953880132746133523),(925,1769972931565568044),(929,3514649),(930,3547417),(931,106115556958365),(932,103914520420404),(934,1121520015158870080),(936,3416349),(938,139104663568468),(939,3547421),(940,3383583),(945,1941697),(949,123709823361169),(950,8301967182756440096913),(951,1949923),(953,3481897),(955,3547433),(956,783720903834050612),(957,14352044320389790793794),(958,186922815889437),(959,154494604845138),(960,1819512527466643500),(961,4612068861783472054280),(962,10330568534581466963999),(964,12101532530700077006889),(967,1013427027637182621),(969,262474421378472006061226631209),(973,136903559659584),(976,391858252255854614),(984,270245117116547080),(987,1794238),(989,292763115253374984),(991,68010047283558190843953174),(992,3219821),(997,797224555756265524),(999,16711852233),(1001,12581147876616525348872),(1002,3481929),(1003,3514697),(1009,1387144422915153961),(1011,153937466892319),(1013,20771337609743357579689869806819074052),(1014,1059714456471250064457429590046),(1018,3210116313280722427957),(1021,3514709),(1026,11474370266987869519910),(1029,8301899612812734611484),(1032,113812943798447),(1034,959376132037197876),(1036,1261043633482883080),(1044,123709555335328),(1048,9187455935386055524416),(1049,1139547609151111356),(1053,19647332212721736380235784),(1062,1117012568181407864),(1063,8302003220352370655365),(1064,3416445),(1065,11437373174605322559519),(1066,27917549576),(1070,136903694672031),(1083,13758963888),(1089,247725469846388744),(1093,423386198426517526),(1099,15503909071),(1119,108207678867607536974618697),(1122,1013430876397363357),(1126,31435023117833409923301384),(1130,16644751446),(1131,14227914836),(1133,153936527073297),(1135,74961702819324609671962744),(1136,75263565325831590744875039),(1137,10331293679546106830879),(1139,139104932626620),(1140,10331293683944152965152),(1143,136902620020800),(1144,123709756252305),(1145,1135043453593067585),(1147,123708816744605),(1149,1139527266910634036),(1153,1878051627853119541),(1154,14362001472),(1156,139104865665144),(1157,9297978754047796494389),(1178,3800358072196891148295),(1184,7379517371482253041727),(1188,2072769),(1191,1116972980930379896),(1193,123708548448365),(1223,1139540462392541341),(1226,12618036868861838114889),(1227,12618036870511105556559),(1229,12953575596),(1231,3468379737510031573000),(1233,169328817659957),(1234,3383639),(1236,3383607),(1238,1265545583842967574),(1239,279253417023766550),(1240,1581233),(1241,153937466810400),(1252,16711868617),(1253,1013428127551529110),(1255,1387144422915194909),(1256,31133049917344037193621526),(1257,126456656355462),(1259,16980123825),(1261,32039744336098754963103797),(1264,139104597278908),(1265,139104932782281),(1266,9150310206077084893214),(1267,1040450275608510671),(1277,127007955992776),(1278,16778797215),(1279,1013430876934242449),(1280,2548021),(1283,3416405),(1290,972895730502197383),(1291,12986944727088527310875),(1296,16980345020),(1297,262470492037476332793191841836),(1304,120411020517511),(1305,1139547607807819828),(1306,120410818732189),(1309,8302030241949530955840),(1310,3800443658184346378295),(1311,423388948346871863),(1313,3416373),(1320,1008921229388414992),(1321,3383655),(1323,1878047778421571637),(1326,1116971880478679073),(1329,9335174020763913715912),(1333,954868682508214356),(1338,2072814),(1345,139100905914525),(1349,3514711),(1350,14698422455),(1353,864791192402665526),(1354,2040024),(1355,136904365940932),(1361,16711868629),(1362,16845750444),(1363,26297162157928486757777430),(1366,29058400264),(1369,15973351505),(1370,7010605009111549714582),(1371,153938137784337),(1375,12101528030948740333609),(1382,71333560125763489279221905),(1386,105563586043937),(1391,31433842382079912250097672),(1393,391859901523484704),(1394,15827783844637757161494),(1395,414377900465455126),(1406,100066162040855),(1408,11437445226701668032534),(1409,12101951365465422479368),(1413,10367484533577982648346),(1414,900806792731754519),(1418,414377899525931030),(1420,130855843651729),(1421,139104597016740),(1426,2007278),(1427,118761685926023),(1430,10920940906132697063462),(1431,13208364209916567248966),(1432,124825649627337670324174870),(1434,9335169515514951745656),(1435,1531292598487629853),(1436,15503769766),(1437,120411020517574),(1438,9150553435095270719608),(1439,16778797239),(1441,109960826789897),(1442,869299194304897169),(1443,13960224941),(1454,123709488275606),(1458,1035945576267300947),(1461,5030552625516973389041000359534712),(1462,129757473218736),(1466,15973490865),(1468,134155586871497),(1471,123709823819977),(1472,1556652),(1474,1387177409069375541),(1478,1387247788216582197),(1479,11678351519),(1480,11437373174605322436639),(1481,414377899525931016),(1484,2072766),(1487,11474352243242302980118),(1489,124830814715678308998627350),(1491,1134975279509610535),(1492,170428463505427),(1494,106115690315806),(1497,3394583749619435700255),(1500,108202698242201285109932073),(1506,62871559003799854209179781),(1509,1261048030589878294),(1512,9150553421901131186296),(1514,136905573982409),(1515,869298093987979421),(1518,16980041887),(1520,4612068869479248314397),(1524,153934379614213),(1529,16778715295),(1532,1892542),(1536,12101532530700077023273),(1541,139101711376572),(1543,71334740861516989099909265),(1549,2072783),(1555,12618036865013211799574),(1558,108202698242201285109817351),(1559,9335169515514481582200),(1560,1581228),(1561,1892571),(1562,869299194304913553),(1564,614066016483056349791782363168),(1565,8523368657784785150088),(1566,1117012568382709880),(1569,120410953269398),(1571,138004683088038),(1573,231),(1575,1409183),(1577,2287643984012358369288),(1578,995342251456725000),(1580,2398324448454615752712),(1583,12953534641),(1587,391846156621488160),(1592,1261061226876813329),(1595,16980287693),(1597,7674633752569565028492),(1598,16778649759),(1602,1396151622304153631),(1610,1013430326641549469),(1611,62265583384414002768642182),(1615,15503728817),(1621,3468379732013882802207),(1622,123708816752797),(1627,134156258173092),(1630,1013428677710028960),(1633,2535563671855448907461402672087084),(1634,16711950549),(1637,5030547674664027125569636388749432),(1638,123709488177312),(1639,9335169517714511872120),(1646,1892550),(1651,1013416031648350367),(1654,544759511601986155631854461073),(1659,1387177408666705956),(1661,16980385949),(1668,279253417023766559),(1669,123709823385745),(1672,2048231),(1676,2072796),(1678,1695934),(1679,35737819324447),(1682,16980590780),(1685,3800466176181677662239),(1690,16980541660),(1692,1261055728781877256),(1694,16979976351),(1698,123709823377553),(1703,16980123837),(1708,139103322153161),(1711,53332153114655),(1712,16711950537),(1713,423386199433338912),(1714,1139544860908699805),(1716,13208364209916566986790),(1719,118761685704851),(1725,423386199433150495),(1727,12618036865012607639574),(1729,119687567288493311217205314),(1731,869291495843684413),(1733,1396163717401862197),(1735,1139532216055480348),(1737,11437445230550093045801),(1739,153933708402696),(1740,11437445230550092947487),(1742,186930197921877),(1747,954875284611965077),(1749,1013427028106674333),(1752,2150190453584401461496005454520324),(1757,15237474523479968129046),(1759,74961702841849758124073117),(1761,8523251546600273862791),(1763,1139534415614607388),(1766,16980344996),(1768,1531274456545697797),(1773,10367534088020646502422),(1774,1012738319093439253098075930628),(1778,15503646879),(1779,1387137825308483613),(1787,507587455961990950708201242668),(1795,119861063303365),(1806,1499308),(1807,16778625183),(1808,1433759),(1810,1261048032200409105),(1818,139100905988253),(1825,16980041885),(1833,3468379732013882802198),(1834,10330613578273650974737),(1835,15503728823),(1836,1117002668415320073),(1837,876646),(1844,1261030437732663313),(1850,1013428127148810399),(1853,1387177408398270493),(1858,1139528367697477686),(1861,16711950551),(1866,1035942826683719814),(1874,136347764326487),(1876,75263934301249864729862228),(1883,1387177408263913501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb431784210e21 0x4c43228db1105e 0x128c45b89890cae 0x1ba428b800f1cae) (w 0xb740f3896d1232 0x56c0af86950d32 0xcfc75b89031346 0x379c047899306d6)) (q (w 0x1d44521885114a6 0x19c096873f0e7a 0x25344c6804112be 0x141419a400f836e) (w 0x275c1a986911206 0x2c4b68c0b0cb2 0x2264497800f0082 0x21e2047c9830032))) (q (q (w 0x15639f8ab700aa 0xdac005896d1206 0x24bc007808f1326 0x22644c180190082) (w 0x1102007c0190446 0x1c0435386d90cea 0x197419d83b1167e 0x23e49780191862)) (q (w 0x30bc354833d0aa9 0x19644eb8a211a4a 0x395c02d40b1870a 0xffc3f589190762) (w 0xa3445b81ad1726 0x25b42bd80b11326 0x2634020892f011e 0x257c0338983001e)))) (q (q (q (w 0x3c4c180990032 0x78c3b18616811f 0x14c434d83fb05f6 0x1045218a070a56) (w 0x24bc005896d00aa 0x6604780191306 0x23c00c83c90075 0x268a007c983001e)) (q (w 0x365a00cc36b0246 0x26b201dc8791cb2 0x3a42f783990206 0x14c41a9851107fe) (w 0x290c50389030a56 0x50202ac2d90e7e 0xa54006408f8906 0x6204cc5651396))) (q (q (w 0x36c411a40b181fe 0x4a402b80c2816f 0x22dc01d80ff0116 0x25b424f82368077) (w 0x30c404187c104be 0x1e743fd870d10b6 0x179c020836b067e 0x3c49789491326)) (q (w 0xec61840b985b2 0x7c4b6828d00aa 0x10405c889903a6 0x257c007892f129a) (w 0x24bc042892f00d6 0x15619d803b801e 0x24bc02a8e57008d 0x39ec5008b00808f))))) (q (q (q (q (w 0x2d1c70e405581fe 0x2b44c480551232 0x140401d89491326 0x3c0238e75116e) (w 0x30ec4c4403b925e 0x69c058805500ae 0xee01d8898810b 0x11c01d81d311bd)) (q (w 0xde201dc00f125e 0x8f4667873f09de 0x1964090896d012e 0x11e4af803b001e) (w 0x22da041c083001d 0x387462789191a3e 0x11c1c9808304ee 0xec44c835f0792))) (q (q (w 0x171c0388096808f 0x157c2e0807480e3 0x19d42414083801e 0x141c3b582d10d1e) (w 0x1cfc01e80b190f2 0xd84041896d1206 0x3c02080711326 0x11e023895f0076)) (q (w 0x25b447489030e7d 0x2e6090800e80e3 0xeec0eb82cb0491 0x6405589190786) (w 0x7c07a85bd0de6 0x2e44c98b5d00ea 0x2841af80710abe 0xf2400780411132)))) (q (q (q (w 0x257c02380670076 0x6467d800e8033 0x2e3c0f58878803f 0x1c404f81bb1c42) (w 0x7c4c983610106 0x3c02080470032 0x3c0ff80198076 0x22dc07e8b84803f)) (q (w 0x66c70e8c4f1232 0x3c00f85011326 0x213a023c0190076 0x444580807901ea) (w 0x1e5445b89a9142a 0x159401d8b85010a 0x264c2808899008e 0x2b44c4801f0862))) (q (q (w 0x9ca00fc019001e 0x35bc1168079081e 0x7c48c8e1d0872 0x42400780190aca) (w 0x5da007c00f0032 0x116200cc66f193e 0x2fc1ec401f89b6 0xee15884e100ca)) (q (w 0x14c2023c6971859 0x2cbc29540658fa6 0x1cfc39e8a0714a6 0x1c65c9812d089a) (w 0x1f5429580431801 0x19439f8741140e 0x14442f7404380ce 0x3fc39f8ae71486)))))) (q (q (q (q (q (w 0x1c40214065829e 0x1d607f888280e3 0x6d4041c90310a9 0x1c4096408586be) (w 0xca4483407180ce 0x185c3fd8d9c815b 0x313c4d181ed0f3a 0x20cc32c88a506a6)) (q (w 0xb6449a805300ca 0x1fc483888715aa 0x248c60d82e90652 0x6c087891d1262) (w 0x6e5518545056a 0x2a458a802100c9 0x860d680ff126a 0x185a029c8e11159))) (q (q (w 0x19740f683530656 0xb64010406584ee 0x22940328c4e8043 0x248c48e89210042) (w 0x6c0878929015a 0x1b3200dcaa31896 0x6c0878831018e 0x3c62580410a8a)) (q (w 0x79c134878c8037 0x1fec0bf8287056e 0x364c55b820f046a 0x1cfc3b8879d046e) (w 0x24448189a30f46 0x220c08186450612 0x8610282d900ce 0x20ca03fcaa3001d)))) (q (q (q (w 0x91434840a99a9e 0xb2432e86a70db2 0x1ad462782db13fa 0x1fac1ff8b928173) (w 0x259c4c588b3035a 0x2fe0338987122a 0x22e45d382d900e9 0x2dd455940758e5e)) (q (w 0x1c4096866b0086 0x83a061c64500ce 0x123c3d281e30ee6 0xe64045865d1b26) (w 0x217c1698b450936 0x21f406181a5037a 0xd4c1b580ff116a 0x81402980211106))) (q (q (w 0x2e4034806705b2 0x228c0d680c28043 0x1d401080e3121e 0xc9c05480b9017e) (w 0x1a40338c4b0a8a 0x3c00d804100fe 0x1540b188928043 0x2e44be89131162)) (q (w 0x1c6258e8b064e 0x6c00780211292 0x14ac02380d48043 0x281c52984db089a) (w 0x4b439f873d0086 0x248c45281ad1726 0x8a42b188310232 0x19c4958545152a))))) (q (q (q (q (w 0x248462589290c8a 0x3c020801b0042 0x8639f82308037 0x19e401e8a510d0d) (w 0x16ec481800d0e7e 0x2cc1a98a830b9e 0x21444988330cb2 0x3a2c4b2895900ce)) (q (w 0x14e0b4891a808f 0x111202ac70912c1 0x106407a8c430012 0x129c30b89af0ba2) (w 0x2e6416281ed0732 0x1d632c8c1b189e 0x1d4456839f1a11 0x1144e94075921e))) (q (q (w 0x2e6400980f10d5a 0xe3a009cc1b189e 0x15c0098b99078e 0x1d4481873f025a) (w 0xd4c13786771506 0x312c17488330cb2 0x2a8c0df85e70792 0x1c244c540138652)) (q (w 0x15e384896e808b 0x1c240f4407580ca 0x4c0298075189e 0x4e55185e70652) (w 0x1e2400f84df00bd 0x207c30b803b07f6 0x78c39987d50f7a 0x1ec43a087430e8a)))) (q (q (q (w 0x223c0338645025a 0x25544b38937115a 0x8bc6b4401f837e 0xbfc3f189cf004e) (w 0x256c44680590f3a 0x2fa409680671266 0x7c481873f104e 0x390c1a9826f0cd6)) (q (w 0x6fc62588330cb2 0xc2407181191546 0x15141e480130452 0xf4c10380d4803f) (w 0x281c481877309b6 0x4b439f87410086 0x114033864500ae 0xc24071801f00aa))) (q (q (w 0xf2462585450452 0x6c0098aa3037e 0x22c2009c041001e 0x244c68f8065189e) (w 0x7e74589650652 0x1c01b83610105 0x8a403380470232 0x3a2c4b28959003e)) (q (w 0x1040098aa30792 0x3c4e4800f0036 0x39640d98124801f 0xac426401390f2) (w 0x3a944bc401b86ee 0xc92013c00f003f 0x7dc1f4402b8312 0x394a01dc69f154a))))))) (q (q (q (q (q (q (w 0x36ea020c1bf06be 0x5e4021c73d0d36 0x4041b083c911c6 0x2422023c00f12f2) (w 0x361c4d14053801e 0x1cfc39e8a4308d6 0x13bc46240598252 0x4c021818680bf)) (q (w 0x3c4af89791cb2 0x61c02181288027 0x257c4bc832500ce 0x1bcc6a24043801e) (w 0x319c0db898300cb 0x3c4bc836b0026 0x22643a38bd68027 0x25e41fe82cf0026))) (q (q (w 0x4e16d895f001e 0x191444585ed0055 0x25e421181b7064a 0x1022015c95f001e) (w 0x1d616d86f309f6 0x260c015828d1131 0x246418c884d00ea 0x14c4c982db0026)) (q (w 0x11ca009c92f1312 0x24bc009802b801e 0x17c03e83308027 0x17041698c5f063e) (w 0x361a00ac00f002a 0xa2c6c589a3059e 0x152c3d3879d13ca 0x26344a6891915ca)))) (q (q (q (w 0x3c4bc8271125e 0x1b846f2898880eb 0x4c4b68075064a 0x257c0bd892f12f2) (w 0x41c0354013801e 0x3c4bc892f0026 0xdcc59a8b8c80eb 0x21e455f8c3507f6)) (q (w 0x138452187d50cb2 0xef439f874109b2 0xa4c44c81b7025a 0x4c0838919075e) (w 0x3c4bc8423125e 0x262403a864500ce 0x360c028407d92be 0x1c5452189a50faa))) (q (q (w 0x137c39f873d0e82 0x1ec41de812d03ce 0x19c211836b036e 0x6f41de407f8c8a) (w 0x39443c808389c2 0x35c11c884d129e 0x226407082db0f6e 0xebc4c6894d00fe)) (q (w 0x25e421185e70af2 0x257c3228067001e 0x1d403e89931312 0x41c48c80fb020a) (w 0x3c49789790026 0xebc55a8c5e80eb 0xac03a407d838a 0x294c0b34075925e))))) (q (q (q (q (w 0x1cf434c81e703ca 0x6cc46d86830f62 0x1fe1b5864500ce 0x1fc43c876d00c9) (w 0x264c4c6894d1132 0x25e44c484231292 0x332a032c95f001e 0x170402f808b8482)) (q (w 0x2c2c46d405f80ca 0x21e409785970366 0x13bc3b6819d0c0a 0xefc05781a080cb) (w 0x21e434182d71b86 0xdac03286f31a8a 0x19c02f80151132 0x27944a48993064a))) (q (q (w 0x257c0bd80751306 0x41c48c83af01ea 0x24bc00789790026 0x131c55f8324802b) (w 0x1f544ca89970bb6 0x8743f987f9134a 0x3ec082892f131a 0x25e428681071232)) (q (w 0x94317405f801e 0x1ff434c88270e4e 0x16b43be8be11206 0x96138850d06d6) (w 0x1914012808b1131 0x260c4f284cf064a 0x25344c4842300be 0x3d44af817b131a)))) (q (q (q (w 0x41c48c83af020a 0x25b449789790026 0x11cc00780150aee 0x9c2009c92f001e) (w 0x4c20580158a96 0x17e00789791232 0xb3c06f8811051d 0x25b416c84551132)) (q (w 0x264c00789790016 0xe644ed40659292 0x2534005896d00ca 0x3c48c8979131a) (w 0x17c4c189e50676 0x17e009817b125e 0x2132032c00b0025 0xebc16d87b710ee))) (q (q (w 0x24bc02f8013059e 0x56c50b848480eb 0xbc40af83a70946 0x168c0db844f06d6) (w 0x2adc503881b0eae 0x1ff439380f90e8a 0x1fcc4d2899704e2 0x72045c50d043a)) (q (w 0x4dc0cc80a306e2 0x22645e28b6b0006 0x141416981c90116 0x1ff43a28ab710f2) (w 0x1d4032896d043a 0x112c4c6894d1312 0x24bc02f83af0026 0x24bc72b800f12f2)))))) (q (q (q (q (q (w 0x1764379401d80be 0x21e2032c3630ad6 0x1d145b682d30c46 0x1df422787fd0caa) (w 0x25e428689491326 0x20444264075801e 0x1cfa054c0df10ee 0xc09481750aea)) (q (w 0x4e4030807d01ea 0xb4c62f83e110f2 0x1d444c8c950152 0x14341d783250a02) (w 0x3c4bc806512da 0x17c00e898313ca 0xe497817b0026 0x22dc0d68101024d))) (q (q (w 0x1d1400789790006 0x177c4c482fd100e 0x3c4bc8003116e 0x76015892e8027) (w 0x26a405a40138026 0x2464192892e8057 0x6b46bd840a80bf 0x25e400188b70bbe)) (q (w 0xdfa009c013001e 0x396402c406586d6 0x257c21185c10ed6 0x404032889903a6) (w 0xc45b800f12f2 0x260c49789491326 0x2b8c4b640598026 0x25e44af842300b2)))) (q (q (q (w 0x15dc303407d801e 0x6a443c850700b2 0x19444c81d300fa 0x264c00188b70202) (w 0x24bc00989831292 0x2624035800f12f2 0x260c008892f059e 0xcec008c92f0026)) (q (w 0x2134027831a80b3 0xec454685af01be 0x257c370896d0b82 0x2624021889903a6) (w 0x444a4899300b2 0x25e400188b70202 0x4c4c1892f001e 0x90c39e8e688087))) (q (q (w 0x10c16982c910f2 0x40449789890c8a 0x3c4bc8003116e 0x4600e801112be) (w 0x140416781b1011d 0x1e4c0098983125e 0x19444c878f12da 0x22dc080898d129a)) (q (w 0x264c00789790006 0x24bc00989831292 0x262402f80038022 0x260c03a840a803b) (w 0x74008892f0026 0x2a344d880a8803b 0x246400e88990762 0x4c4c189890006))))) (q (q (q (q (w 0x441428011125e 0xe49780131306 0x46001805311e5 0x38d44f040139306) (w 0xf0c04d80aa803b 0x319c48c80131c3a 0xd8400780a112f2 0x311a021c003004e)) (q (w 0x26243378d110432 0x246402188b7008e 0x257c4bc80a118ce 0xc0138361001e) (w 0x25e463389188087 0xc0138361001e 0xf0c47b80aa809f 0x4c021804f00b3))) (q (q (w 0x26946bf82f880bf 0x4a439f873d1486 0x1ae6d5857680cb 0x1d628381c7032e) (w 0x3c02f81bb10f2 0x17e02180130006 0x7b430b84d91605 0x1f6211819b0cba)) (q (w 0x19bc61982591671 0xb1403e89890432 0x1f5442989191c3a 0x34e439e87411352) (w 0x3c4bc800312be 0x744035860680fb 0x22dc03e8e590a0e 0x4c007804300be)))) (q (q (q (w 0x17e238829e8087 0x2fcc3ea865d1312 0x24643a08e1d1bca 0x1eec633812d03c6) (w 0x3c4bc88990142 0x19c001802706c2 0x13a035c95f0086 0x1ac02c807514ba)) (q (w 0x4e0098003001e 0x183c32e8b250c29 0x11c0f189890cde 0x246470e80670f62) (w 0x1cf439f8a430056 0x26344af80430f0a 0xd84009809f116e 0x9c00789790006))) (q (q (w 0x10e6ac849c8027 0x1cfc503877d0815 0x4c0078979025a 0x3874280819a808f) (w 0x21e4165822c809f 0x3874023804f00c2 0x3c4bc8c671232 0x260c001835f0026)) (q (w 0x28402989930e12 0x22da023c0031132 0x17344c185df0796 0x9c424e87550086) (w 0x1c24021c9791326 0xc0078013008e 0x2624182811480a7 0x79c0058cdd12da)))))))) (q (q (q (q (q (q (q (w 0x1a6c2a6841b009e 0x269445b82f90202 0x1cf402c8a43140e 0x4b43d889190e7e) (w 0xd84225897918ce 0x3c00980470086 0x1ae02989830006 0x2b9a03ac5c116fd)) (q (w 0x18408088790466 0x246402c804f116e 0x10c1b08c6700d6 0x1d44b6850d0006) (w 0x4c02380531306 0xe5a027c00f12f2 0x27c02c8919079e 0x3c021836112f2))) (q (q (w 0x11c02989830006 0x28fa021c04f0026 0x16430289190b2e 0x25e40e3831312da) (w 0x27c655404f8a02 0x3c4bc804f116e 0xd8402380430026 0x444c18003004e)) (q (w 0x54c2c181328007 0x1d2c38d85150e6e 0x72008c2530f02 0x4e29287550b9a) (w 0x197411382cd0c2d 0x3b200ec0f103da 0x41c48a4027894e 0x3c0cf40439896)))) (q (q (q (w 0x8544c540478006 0x41c4e88930809f 0x79c02e4053842a 0x312c007842880bb) (w 0x1a035cc4b1316 0x179c0078075833e 0x8ac4bd407d8006 0x26e0cf8930811f)) (q (w 0x25541fe83271d09 0x9c44b78c4b0852 0x3c3cd40a9811e 0x1a8454b40af8006) (w 0xf0c68e800d1c0e 0x1c2405740b38632 0x2d60078003011e 0x258c05a8cc512e1))) (q (q (w 0x8da05ac00f0006 0x351434885970caa 0x2e3c43882c50a0e 0x22bc3a1803d1c42) (w 0xd845c28d1f0f3a 0x2d404780af06a2 0x244205cc003001e 0xc00780b90652)) (q (w 0x2fe6b089568173 0x23c05783510172 0xbe205cc00f0006 0x7945218773016e) (w 0x55c02e873f0e82 0x19140dd82b1007a 0x12b454b403d80ce 0x1646a286a70bae))))) (q (q (q (q (w 0x224205bcbf30632 0x240c2cb85ad0ed6 0x22bc0d5812d0e7e 0x8a401e8871016e) (w 0x8ac4ba893b00ce 0xf2405c8c4b12e6 0x1494057835106c2 0x3c001808f016a)) (q (w 0x23c0578351017e 0x246a057c003001e 0x2d6001800f033e 0x43c001800f0135) (w 0x41c4d7409b8006 0x2fe08780028173 0x31c4094822110cd 0x5ec51a87ed0e86))) (q (q (w 0x8fa061c1071256 0x30c45285df035a 0x241c2118053110e 0x161c05f89271252) (w 0xc0578c4b0652 0x248a029c09b0dbe 0x26e03489210f9e 0x248a029c00300a6)) (q (w 0xc02980bf198a 0x249c00a80ac80a7 0xc02980bf015e 0xda41048010815b) (w 0x2a9c40083ff06b6 0x309c29387f515c6 0x41c1388423147a 0x4628682d90a8e)))) (q (q (q (w 0x14042ec8a3b0c11 0x202c00889210ae2 0xc6258929123a 0xb6422a88871256) (w 0x460578271120e 0xffc0be87370bdd 0x2b8c40087a70f3a 0x108c6138ae50a4e)) (q (w 0x143416c8547020e 0x2bc48380110e9a 0xc6258929123a 0x2b402980bf1256) (w 0x32008c0030652 0x97c4c886d91bee 0x2e045cc86fd0cea 0xe742ed85dd0e02))) (q (q (w 0x2e444583990736 0x2bc0838091037e 0x1ac211800f00ea 0x14e0018011015e) (w 0x1b32035ca6312dd 0x1d600186b7058e 0x306c69e80db1ac9 0x67c4b740ad8d66)) (q (w 0xc007805300ea 0x28d41d680a480a7 0x13401b80870e86 0x41c5c28c670f3a) (w 0x1d600880af06c2 0x1b7c03a805712c9 0x86a029c01100a6 0x1adc53a8d350cea)))))) (q (q (q (q (q (w 0x14c05a405798ee 0x4402989130e12 0x25c4e88dc680a7 0x312c0078cc50852) (w 0x2bc08380110006 0x331400140758896 0x25e1b08c66810f 0x1a3c052c6750019)) (q (w 0x23dc28382d111e2 0x6ac0dd88ad10de 0x259c4e8888f012e 0x4403a8007010e) (w 0x14c2f380031896 0x14a03ac0af020e 0x319c057407d80fa 0x1f603e801106c2))) (q (q (w 0x6d43048ea9111d 0x15c4280807d034a 0x4403a808712aa 0x243a03ac0530006) (w 0xca40298075010e 0xf3c63340538006 0xd843848913072e 0x1d6057801104e2)) (q (w 0xf240a8839304ed 0x1f622580170a4a 0x1ec400481e3004d 0x219409d8063192e) (w 0x14946a280dd0b5e 0x82004c1c70896 0x242cb85b51206 0x2e3c162807d110a)))) (q (q (q (w 0x64c13883611c42 0x3c21187a101ea 0x1c6448a80750a1a 0x2bc00880531896) (w 0xb144a9844e8013 0xc0408e1f110a 0x8457e87be8043 0x1a7428086cd0d3e)) (q (w 0x1c242868009121a 0xc38c807504e2 0x26057801100a6 0x23c458c8cad0149) (w 0x221445188650a0e 0x6940da81ab0376 0x2bc03a87190012 0xc19480530022))) (q (q (w 0x312c4a489288013 0x3a142df80d08023 0x441fe89071226 0x240578003001e) (w 0x8603482288023 0x32029c3c90451 0xb6c3db81e3061a 0x362c4598cf70732)) (q (w 0x290c4d4802b000a 0x261c004873f0e7a 0x312c48a80af1252 0x23427f80c8800b) (w 0x1edc1b8800d0146 0x22cc5eb82db076e 0x21d40d281ad05a6 0x22540028e551796))))) (q (q (q (q (w 0x259c02b8225009e 0x24a448a8043002a 0x2bc00480031896 0x89463b80a8802b) (w 0xea015c44b1896 0x1bac7038e210d4e 0x342118067133e 0x228c16d8bad0f6e)) (q (w 0x2bc00483fd1a56 0x1c54485805c8077 0x245c0488d83051a 0x1f5c5458050809f) (w 0x1914416882b0e4e 0x182c45f86fa80a3 0x381c54b40638d4e 0x1440318075801a))) (q (q (w 0xec07d8105009e 0x125448b86450122 0x1edc006802b0dbe 0x34ac45182db175a) (w 0xc057800907fa 0x31ec1b8402b801e 0x2214365808d09fe 0x6940de81b710ca)) (q (w 0xec01586008077 0x2eb416d87b7001a 0xff469589071146 0xc00785e7002a) (w 0x562258009015e 0x74c1d289ff0219 0x2254002856d0b82 0xb64145818712ce)))) (q (q (q (w 0x24a448a804312fa 0x894033844b130e 0x312c05780150022 0x244a002c0090006) (w 0x1a9c54b4011998a 0xfec5d689fd0156 0x1b8438f81010326 0xff44838011121e)) (q (w 0xc0078015000a 0x240298009015e 0x1600480030042 0x312c00283271251) (w 0xc9c00240118006 0xe3401a40158006 0x196400185cd131e 0xc662893e8043))) (q (q (w 0xd600581de8057 0xee00b810b0cf9 0x249a021c3271245 0x144c6ee404f9ac2) (w 0x11743e187c70ef6 0x136c4d287d50e46 0xef439e874109be 0x19c0db805d025a)) (q (w 0x221a028c4230c8a 0xc9c4528931015a 0x34ac002805100a7 0xc05780090022) (w 0xc9c473893080bb 0x1d043ea8abf07f6 0x140578003025a 0x14a031c00900ce))))))) (q (q (q (q (q (q (w 0x1741a98063036e 0x446958003000a 0x33b2029c0af0012 0x347400680d709fe) (w 0x219c44383190786 0x140418015114a 0x34ac211864500ce 0x1440578009002b)) (q (w 0x4400180050086 0x4202ec0af0012 0xdac0578009002a 0x14021805300ba) (w 0x14001864b0006 0x14193891c802b 0x331449340538006 0x10c0298015064e))) (q (q (w 0xc04d8003000a 0x229402c8600802b 0x940808327110e 0x191421186e1060a) (w 0x112c02980110c96 0x140048003001e 0x54057850d0a4a 0x7ec03984768023)) (q (w 0x30420382cb0892 0xc64006887703ba 0x312c00783c31a3a 0x9628280050012) (w 0x2adc4338d5f114a 0x87444387fd0e8a 0x4d400a80090116 0x1a44948921123a)))) (q (q (q (w 0x2bc0018c4b0022 0x440348921009e 0x31dc02240118006 0xf0c68e8319001a) (w 0x566258011000a 0x10444a80210089 0x5445981010bbe 0x312c0088009015e)) (q (w 0x14200acc4b12ce 0x306c1f6404386be 0x26440f18b1b1a32 0x4438487bb0086) (w 0x2bc004801500ce 0x363a021c0030d6e 0x11644d8d191836 0xef40fd84d901e5))) (q (q (w 0x34059830d01d6 0xc6468e8e0701ae 0x11401088b903b6 0x2403380050612) (w 0x34ac0df80430006 0x5432284230e12 0x1ac05780090022 0x44001800f0e12)) (q (w 0x252010c5e70896 0x2f2c315862f01ea 0x1f643e8874514a6 0xfc44538abf0786) (w 0x108c695802107d6 0x2bc0df80150c8a 0x5600880050012 0x312c4b38cc512f9))))) (q (q (q (q (w 0x1bf2010c0150006 0xc6468e80750d4e 0x1466288b10786 0x192021c003002a) (w 0x1c1b080430202 0x24033801100ae 0xc00a80af0042 0x223c03f886e800f)) (q (w 0x2f7402c80b70806 0x2bc01084230012 0xc002800f12d2 0x10e00a800712ca) (w 0x136459881731c39 0x6ac3c288cd0e7a 0x1c02188ad0202 0x19140338011000a))) (q (q (w 0x2bc01084230012 0x1c0158936800f 0x16b40424007802a 0x295c1eb87a0802b) (w 0x5e439f85e105ba 0x4040d587851956 0x25f444a80591166 0x14340028c4b130e)) (q (w 0x9c400a870906c2 0x440338007015e 0x1a9c5f940218012 0xf0c68e800d152e) (w 0xae00280030632 0x10e68e86750699 0x342e2865b181d 0x217c28388f10086)))) (q (q (q (w 0x22c443e88b5007a 0x4041fd83eb0056 0x5401086e10e3e 0x1c13883610e12) (w 0x1400480af00ce 0x31dc02a40078022 0xf0c18c8d1d001a 0xc00287cf0022)) (q (w 0x4c02a4021800e 0x2c342ef8041111a 0x1c3e780211156 0xc00880af000a) (w 0x1a9c1a582468027 0x3045bc865b04da 0x2435a802510ee 0x3427b80110792))) (q (q (w 0xc18c83c31a3a 0x1c242014021800a 0x440078013008e 0xc0038034801f) (w 0x35844b24013801e 0xc007801312aa 0x2d0c00a400f800e 0x256402c888d016e)) (q (w 0x1c00280090006 0x9c438480170a4a 0x4e0078011015e 0x12e200ac57110b9) (w 0x174c13681fb005a 0x8443b80c1080e 0x4c27b80150cb6 0xf0c18c8d1d001a)))))) (q (q (q (q (q (w 0x5c29280050012 0x16001800f015e 0x1f9c0bc80bd0e7d 0x2c3418281ab0027) (w 0x14344ad89331156 0x25f200ac27106c2 0x4a00bcc4b1ac2 0x24fc01b88b10202)) (q (w 0x3584138870906c2 0x1400a8017060a 0x3c138850d0e12 0x240578c4b000e) (w 0xe00080110006 0x13bc33d80430301 0x574688400593f6 0x32003c1f309de))) (q (q (w 0x264148cbd018a 0x73a007c0030e59 0x381c12e80118006 0x17f444b803f07de) (w 0x4e001837b0c1e 0x264a00ac0030475 0x53200bc0011546 0x3c00b402181de)) (q (w 0xc0f78dcc801f 0x961fe8988802f 0x7e0078001003d 0x7c015c003065d) (w 0x25841918224805b 0x7c0478c4b0016 0x67c001802d001e 0x96a007c00f003e)))) (q (q (q (w 0x8200fc2d703c6 0x1c2400740218006 0xb411d892e805b 0xf600180011306) (w 0x253c74a863301cd 0x4c0558b270b02 0x145c00581ef061a 0x25e401e855f0042)) (q (w 0x260a009c0030002 0x544974041805a 0x1161cc80aa8087 0x19d437983651a15) (w 0x21e416885070d1e 0x108c235873d1c4a 0x2c009810712be 0xf40f7830d008a))) (q (q (w 0x2622009c0030002 0x40098007800e 0x4e0008043007a 0xc000847b0081) (w 0xc3c00f820e807b 0x1cf43a089a90ee6 0x6b40958003040a 0x19c14688b701fe)) (q (w 0xdf423d89830a46 0x262200fc0031132 0xf4497801f0032 0x2c44c895f0026) (w 0x1a9c18b40198002 0x313c3db800d1c0e 0xc1db82db13fa 0x1cec20f866c801b))))) (q (q (q (q (w 0x1a641308bb90c5a 0x294c3b9830f041e 0x1d041d183a11352 0x68c6298adf0e7a) (w 0x24bc00688b701fe 0x19c4c6800f0e12 0x19141028019036e 0x4c000800b12be)) (q (w 0x19bc0c086f4801b 0xc24006898902b2 0x3600089790026 0x78c07383e305a9) (w 0xc443d28773041e 0xc240048d1d0732 0x47474a8003040a 0x50c2c080f517a2))) (q (q (w 0xc2430f8b5d164e 0x145c005895f0026 0x344c1855f0042 0x2cea004c00112f2) (w 0x6c29e8a31102a 0x244c489e70de6 0x145c00689830abe 0xc000837b12f2)) (q (w 0xc2423982d48013 0x241fe89890a8a 0x4005895f0026 0x44c08d80788013) (w 0x362af8b5d0042 0x400482631231 0x3402040138006 0x4004891912f2)))) (q (q (q (w 0x240008919019e 0x1f5402f400d8006 0x1e1439e87411746 0x6621186450202) (w 0x197400c8203116d 0x340098e1d03ea 0xcc4c4800b12be 0xc00080091232)) (q (w 0x40048919019e 0x3655180098006 0x25c2009ca950011 0x24009856d005a) (w 0x344824013801a 0xcbc004400d8026 0x1c2401a40138006 0x34009800f07fa))) (q (q (w 0x1c244be40198012 0x312c0078cc50032 0x33140b440198012 0x3e0048019001e) (w 0x4c1fe85fb1251 0x24625800b11de 0x2e007800d0006 0x3c00585fb120d)) (q (w 0x22005c0030012 0x26001800b0646 0xc13e86af0091 0x3639689928017) (w 0x54497800f8e12 0x400740138006 0x1b2c45b400f8006 0x660de81ad10f2))))))))) (q (q (q (q (q (q (q (w 0x18437e839918a5 0x141461e88790db2 0x22dc07f89b10722 0xdf400c811f051a) (w 0x2fe402d401b8006 0x22dc07f8c530732 0x19c1be8019051a 0x9200cc00312be)) (q (w 0x15ec00c897908e6 0x24bc08f801b12be 0x242f38013001e 0xc1a007c0011232) (w 0xc00640138d5a 0x262200cc709001b 0xe40f181ef05e6 0x6e001800911f6))) (q (q (w 0x22dc62782c902c1 0x49c15e8148803f 0x8407f801e8043 0x5408f800912da) (w 0x6449781b70b4a 0x3c44c800912da 0x155a00fc0011232 0x1a6c285888301ea)) (q (w 0x1cfc4bc8a07166e 0x23a4033811f06ea 0x15ec00d8993002a 0x64497801f12be) (w 0x179c0078899036e 0x448c800912da 0x14a40dc80a6801f 0xc1bd8b7904fa)))) (q (q (q (w 0x7d432e8acc8033 0x6e62787cb0e92 0xc004872d12dd 0x9c44e4808e803f) (w 0x2e4a00fc00f003e 0x1cb44b0402587f6 0x2ab4416402d8006 0x182c37c866b0c5a)) (q (w 0x22e4627827d0d4e 0x262c5d3864518b2 0xac01680670e5a 0xb60018c4b037e) (w 0x17ec0168a331261 0x19c012402d8006 0xcbc30b859715aa 0xc046e6838b1a9e))) (q (q (w 0x243448d88330cb2 0x2400f802d121e 0x29aa00fc003001e 0x554010402d8012) (w 0xc09f846d041a 0x1de43538c7c806b 0x8201cc0030032 0xd401c88a5035a)) (q (w 0x24940838671152a 0x24a401582051392 0x312c01685a30e12 0x1a4549844b00d2) (w 0xb600f800f0896 0x3a01ac0030bf5 0x229201ec003065e 0x6b456a88670036))))) (q (q (q (q (w 0x8200dc003037a 0x4fa020c20501fe 0x1044528c4f004a 0x1dc01e80670036) (w 0x1c2447789231252 0xd400f86df1896 0x242f3800f005a 0x7c01a8a930006)) (q (w 0x9c4047400f801e 0x7e000896c8037 0x10d2012c003066d 0xc1a7402d8006) (w 0x106001837a807b 0x7d2022c00305c9 0xc1c540478006 0x13e00183228093))) (q (q (w 0x1de2028c0030e91 0xc13e40538006 0xce001803280ab 0x8a02bc0030bf9) (w 0xc0a240238006 0x176001813e80b7 0x7ba02fc0030601 0xc01840618006)) (q (w 0x18e00182628063 0x24a032c0030175 0xc0d7406b8006 0x1341fd8c548007) (w 0x19c02486171b9a 0xac4ac883300be 0x244b2865913c6 0x152024c035124e)))) (q (q (q (w 0x3162026cc4f0ede 0x2cb201bc8b1006e 0x943bb8281054a 0x1e0c3168893105a) (w 0x19ac1fd802f0c16 0x11c32e805d00aa 0x191401b8c4f009a 0x8145ea895900ce)) (q (w 0x249c02489850056 0x244b28041006a 0x44c18c4b12fa 0x11c0ea4025801e) (w 0x22c401c8d1d0f6e 0xc4201bc399073e 0x256401b8039973e 0x224c015820507fa))) (q (q (w 0x25f44bf809103e2 0x3c4b281071896 0xd449340378012 0x260c0128971006e) (w 0x16a012c00f0002 0x5c08b804b09de 0x44c9401780c2 0x5e0128e8b002e)) (q (w 0x165404e812f0319 0x194661851d0db2 0x1b9c1ec82a5055e 0x26a43de8c8505be) (w 0x1cf43a182090eb2 0x22dc07f881918b2 0x396443c81bb01a6 0x25b44c685970ed6)))))) (q (q (q (q (q (w 0xde74581090012 0x24627805104ed 0xe7c01b8bb28093 0x42402488b7013e) (w 0xde745800912da 0x2ac0ca83991871 0x25b40608ccd0132 0x72024ce8b0012)) (q (w 0xb1401384a70052 0x24627806b1c42 0x16b4024806f00c2 0x25b401b88990142) (w 0x244004861f0002 0x5c03080251d16 0x196c0088212802f 0x225c01f8cb704ba))) (q (q (w 0x1044c4860f00ae 0x3a2c00b800100c2 0x19740094011804a 0x4e6278019008e) (w 0x9474582d50021 0x67c24e40118792 0x258a00bc0090806 0x388402940198422)) (q (w 0xf64157807a803b 0x1b443de876b1446 0x1d0c2cb85a90dce 0x26cc57386270e7a) (w 0x156c286810715c6 0x178c5c8820903e2 0xe7c6b18b9f0bc2 0x156c00e88b7013e)))) (q (q (q (w 0xc0f8819b1312 0x25b44c68979020e 0x5c00485010056 0x1d1471280b0804f) (w 0x26242ad8c27100e 0x41c286800303e2 0xac4b6897912be 0x36fa001c009004e)) (q (w 0xe7c68e88b70906 0x7c42ad80390732 0x26344bc8107023e 0x3584001800912da) (w 0xff40028988804f 0x22ba002c97912be 0x2a014c4c31076 0x23dc00e805d1b4e))) (q (q (w 0xfec3c1400b8012 0x2e3c448803780ba 0x244b18e210016 0x22bc1cf80288073) (w 0x25cc03382050072 0x3662014cc4b12ae 0x2c4558941173e 0xff44ae81f1111a)) (q (w 0x41c04880090032 0x2ea41eb852c8033 0x178450389a908d6 0xe7c22b873f0e7a) (w 0x225400588b30f0a 0x2d9446b895b06ea 0xa408380191cb6 0x5c00180271896))))) (q (q (q (q (w 0x24400480110002 0x40214003804a 0x460128e8b0006 0x141c61a80231a89) (w 0x19ac4028d98802f 0x182c37e86f90732 0x22dc30d829f0c8a 0x8b4673802f12be)) (q (w 0x197401e848f1312 0x30c402380570592 0x44000892f023e 0x9400480411d16) (w 0x312c49440118006 0x165c271807a8033 0x23ba00bc0170ab6 0xa7401583fd1ac2))) (q (q (w 0xa3a011c9050012 0x69c010402783a6 0x41c013855b0b5a 0x5c204402192da) (w 0x347401088b7003a 0x257c28080891336 0x8141fe806912da 0x940008023002a)) (q (w 0x241401d8403020e 0x24008800f0006 0x112c0348006802f 0x5401a8004800f) (w 0x400b8019000e 0xe01280030022 0x228c0c98ddb0f09 0xdc44240059222)))) (q (q (q (w 0x14710800b171e 0x1a74483850d00ce 0x245401a89111ac2 0x3a2c00d802b152a) (w 0x244c00089191896 0x3c0048003121e 0x25b2002c0630007 0xc0048001009e)) (q (w 0x2e004801e800f 0x1b4006c0010019 0x8340eb400f8002 0x38740848501199a) (w 0x16b403840118006 0x7ac34688990cd6 0xa9415888790a0e 0xc242a280e30062))) (q (q (w 0x1c70e865d001a 0x26244af8645001e 0x1400180330002 0x14ac6e881ca802b) (w 0x2cb41ec86e706ae 0x1d0c50387730f7a 0x23a4322873f0e82 0x38c018895f002a)) (q (w 0x253400683090a8a 0x97c00280331312 0x1c00080031c3a 0x360098010800f) (w 0x7dc0fe8b3d0639 0x1dcc05586fd165a 0x1c32287410732 0x344af801511d2))))))) (q (q (q (w 0x14022800f1c3a 0xcc4c480310792 0xa003c0010006 0x2354003c007009e) (w 0x4670e8002801b 0x4402e877f0fcd 0x2400f88d50a1a 0x1e001804f000e)) (q (w 0x26001804f0019 0x2de43fe874511d1 0x2fcc44c86a70efa 0xf0c00780590156) (w 0x1040058001116e 0x1c0018031000a 0x16001804f0012 0xc000802d125d))) (w 0x1804f000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h44 h58 h59 h64 h76 h81 h92 h111 h114 h116 h120 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,(R Z1735 u50 50),(R Z2483 u111 111)⟩,⟨⟨Z262,Z3943,Z262,Z262⟩,Z1128,(R u37 Z1879 37),(R u120 Z2888 120)⟩,⟨⟨(R u12 Z519 12),Z4044,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1325 92),(R u120 Z2054 120),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z731,Z4136,Z731,Z731⟩,Z1540,(R u37 Z2284 37),Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,Z1772,Z2597⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R u85 Z1171 85),(R u37 Z1912 37),(R u121 Z2932 121)⟩,⟨⟨(R Z562 u76 76),Z4067,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u92 Z1422 92),(R u121 Z2109 121),Z3331⟩,⟨(R Z775 u111 111),Z1565,Z2340,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1026 92),Z1811,Z2655⟩,⟨⟨Z379,Z3987,Z379,Z379⟩,(R u120 Z1218 120),(R u37 Z1961 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z656,Z4086,Z656,Z656⟩,(R u85 Z1475 85),Z2168,Z3436⟩,⟨Z801,(R u127 Z1597 127),Z2368,Z3620⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3900,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1077 21),(R Z1844 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,(R u57 Z1251 57),Z2029,(R u64 Z3161 64)⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,Z1513,Z2251,Z3475⟩,⟨(R u21 (R u1 Z849 1) 21),(R u92 Z1643 92),Z2395,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,Z1751,(R Z2487 u128 128)⟩,⟨⟨Z286,Z3947,Z286,Z286⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1341,Z2059,(R u64 Z3280 64)⟩,⟨⟨Z743,Z4151,Z743,Z743⟩,Z1544,(R u37 Z2294 37),Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,Z1782,Z2613⟩,⟨⟨Z344,Z3968,Z344,Z344⟩,Z1188,(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4072,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,(R u92 Z1429 92),(R (R Z2139 u10 10) u44 44),Z3341⟩,⟨(R u12 Z782 12),Z1582,Z2346,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),Z1817,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,Z3997,Z403,Z403⟩,(R u120 Z1223 120),(R u37 Z1973 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z666 u69 69),Z4092,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),(R (R Z2191 u44 44) u59 59),Z3445⟩,⟨Z811,Z1606,Z2372,Z3644⟩⟩,⟨⟨⟨Z164,Z3904,Z164,Z164⟩,(R u21 Z1082 21),Z1851,(R u114 Z2798 114)⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,(R u121 Z1271 121),(R Z2036 u56 56),(R Z3183 u58 58)⟩,⟨⟨Z707,Z4118,Z707,Z707⟩,Z1518,Z2257,Z3498⟩,⟨(R Z906 u50 50),Z1659,(R u64 Z2438 64),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,Z960,(R u114 Z1755 114),(R u114 Z2573 114)⟩,⟨⟨Z290,Z3951,Z290,Z290⟩,(R u85 Z1156 85),(R u101 Z1898 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z551,Z4055,Z551,Z551⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2074 57),Z3318⟩,⟨⟨Z751,Z4158,Z751,Z751⟩,Z1548,(R u101 Z2320 101),Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1011 u28 28),Z1796,(R Z2619 u59 59)⟩,⟨⟨(R Z352 u69 69),Z3972,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1199,(R u101 Z1938 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,(R u92 Z1438 92),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3375⟩,⟨Z787,(R u127 Z1586 127),Z2356,Z3604⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1057 21),Z1825,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z429 u10 10),Z4011,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u120 Z1227 120),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,Z1496,(R Z2196 u59 59),Z3452⟩,⟨Z818,Z1620,Z2377,Z3652⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,(R u85 Z1105 85),Z1862,(R u120 Z2838 120)⟩,⟨⟨(R Z506 u76 76),Z4035,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1282 u81 81),Z2046,(R Z3206 u128 128)⟩,⟨⟨Z719,Z4124,Z719,Z719⟩,Z1529,Z2266,Z3509⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1678 1) 37),(R u64 Z2449 64),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,Z971,Z1760,(R (R u114 Z2591 114) u116 116)⟩,⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z557,Z4062,Z557,Z557⟩,(R u92 Z1373 92),(R u121 Z2096 121),Z3323⟩,⟨Z771,Z1553,Z2330,Z3566⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z1016,Z1800,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z366,Z3979,Z366,Z366⟩,Z1213,Z1957,(R u121 Z2976 121)⟩,⟨⟨Z647,Z4082,Z647,Z647⟩,(R u92 (R Z1445 u76 76) 92),Z2164,Z3403⟩,⟨Z793,Z1591,Z2362,Z3615⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3881,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1064 85),(R Z1839 u44 44),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u65 Z443 65),Z4019,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1239 57),Z2011,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z692 u10 10),Z4105,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1506,(R Z2220 u123 123),Z3460⟩,⟨(R Z826 u76 76),(R Z1627 u28 28),Z2381,Z3660⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3915,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1109 85),(R Z1868 u116 116),(R u120 Z2842 120)⟩,⟨⟨(R u12 Z515 12),Z4039,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2050,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,Z1536,(R Z2274 u76 76),Z3517⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1704 65) 101),Z2472,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,Z944,(R Z1737 u50 50),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u37 Z1885 37),(R u120 Z2889 120)⟩,⟨⟨(R u12 Z520 12),Z4047,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1328 92),Z2055,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z734,Z4138,Z734,Z734⟩,Z1541,(R u37 Z2285 37),Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z983 u81 81),Z1773,Z2604⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,Z1180,(R u37 Z1915 37),(R u121 Z2933 121)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z4068,(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,(R u92 Z1424 92),Z2112,Z3335⟩,⟨(R Z776 u111 111),Z1570,Z2341,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1813,Z2656⟩,⟨⟨Z396,Z3990,Z396,Z396⟩,Z1219,(R u37 Z1969 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z657,Z4089,Z657,Z657⟩,(R u85 Z1481 85),Z2169,Z3437⟩,⟨Z805,(R u127 Z1598 127),Z2369,Z3632⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3901,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1078 21),Z1845,(R u120 Z2795 120)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,Z1256,(R Z2032 u56 56),(R u64 Z3162 64)⟩,⟨⟨Z701,Z4114,Z701,Z701⟩,Z1515,Z2252,Z3488⟩,⟨Z883,(R u92 Z1644 92),Z2400,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u114 Z1752 114),Z2488⟩,⟨⟨Z287,Z3948,Z287,Z287⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,(R (R Z1363 u28 28) u59 59),Z2064,(R u64 Z3283 64)⟩,⟨⟨Z744,Z4152,Z744,Z744⟩,Z1545,(R u101 Z2307 101),Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,Z1785,(R Z2615 u59 59)⟩,⟨⟨Z346,Z3969,Z346,Z346⟩,Z1190,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4073,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u92 Z1431 92),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3351⟩,⟨(R u12 Z783 12),(R u127 Z1583 127),Z2347,Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),Z1818,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z3999,Z404,Z404⟩,(R u120 Z1224 120),(R u101 Z1985 101),(R u92 Z3094 92)⟩,⟨⟨(R Z668 u69 69),Z4093,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1488 85),(R (R Z2193 u44 44) u59 59),Z3446⟩,⟨Z812,Z1609,Z2373,Z3645⟩⟩,⟨⟨⟨Z173,Z3905,Z173,Z173⟩,(R u21 Z1086 21),Z1853,Z2806⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,(R u121 Z1274 121),Z2042,Z3194⟩,⟨⟨Z709,Z4119,Z709,Z709⟩,Z1519,Z2260,Z3500⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1666 1) 37),Z2439,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,Z1756,(R (R u114 Z2588 114) u116 116)⟩,⟨⟨Z293,Z3952,Z293,Z293⟩,(R u85 Z1157 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R Z1367 u59 59),(R u57 Z2076 57),Z3319⟩,⟨⟨Z753,Z4165,Z753,Z753⟩,Z1549,(R u101 Z2322 101),Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1013 u28 28),Z1797,(R Z2620 u59 59)⟩,⟨⟨Z353,Z3974,Z353,Z353⟩,(R Z1204 u56 56),(R u101 Z1939 101),(R u121 Z2973 121)⟩,⟨⟨(R Z642 u5 5),Z4079,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 (R Z1441 u76 76) 92),Z2147,Z3395⟩,⟨(R u12 Z788 12),Z1587,Z2358,Z3610⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1828,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1228 120),(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z675,Z4100,Z675,Z675⟩,Z1500,Z2205,Z3454⟩,⟨Z819,(R u64 Z1621 64),Z2378,Z3653⟩⟩,⟨⟨⟨Z180,Z3909,Z180,Z180⟩,(R u85 Z1106 85),(R Z1865 u116 116),(R u120 Z2839 120)⟩,⟨⟨(R Z509 u76 76),Z4036,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1288,(R u120 Z2047 120),(R Z3207 u128 128)⟩,⟨⟨Z720,Z4126,Z720,Z720⟩,Z1530,(R Z2271 u76 76),Z3512⟩,⟨Z926,(R u101 (R u65 Z1692 65) 101),(R u64 Z2451 64),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,Z1765,(R u114 Z2592 114)⟩,⟨⟨Z308,Z3959,Z308,Z308⟩,(R u85 Z1168 85),(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨Z558,Z4063,Z558,Z558⟩,(R u92 Z1375 92),(R u121 Z2100 121),Z3325⟩,⟨(R Z772 u111 111),Z1554,Z2335,Z3568⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1017 92),Z1801,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z374,Z3981,Z374,Z374⟩,(R u120 Z1215 120),Z1958,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,(R u92 (R Z1446 u76 76) 92),Z2165,Z3408⟩,⟨(R u12 Z794 12),(R u127 Z1592 127),Z2365,Z3616⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3888,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1066 85),(R Z1840 u44 44),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1242 57),Z2016,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z694 u10 10),Z4107,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1507,(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨(R u21 (R u1 Z836 1) 21),(R u92 Z1633 92),Z2383,Z3661⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3916,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1110 85),(R Z1869 u116 116),(R u127 Z2849 127)⟩,⟨⟨(R u12 Z516 12),Z4040,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 Z2051 120),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,Z1537,(R Z2275 u76 76),Z3519⟩,⟨(R Z930 u81 81),Z1712,Z2474,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,Z945,Z1749,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R Z272 u5 5),Z3945,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2895 120)⟩,⟨⟨(R u12 Z521 12),Z4048,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1331,(R u120 Z2056 120),(R u64 Z3276 64)⟩,⟨⟨Z737,Z4139,Z737,Z737⟩,Z1542,(R u37 Z2287 37),Z3543⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z985 u81 81),Z1774,Z2607⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,Z1182,Z1931,(R u121 Z2934 121)⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z4069,(R (R u12 (R Z587 u10 10) 12) u44 44),(R (R u12 (R Z587 u10 10) 12) u44 44)⟩,(R u92 Z1425 92),Z2117,Z3337⟩,⟨Z777,(R Z1577 u63 63),Z2342,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1029 92),Z1814,Z2657⟩,⟨⟨Z400,Z3993,Z400,Z400⟩,(R u120 Z1221 120),(R u37 Z1970 37),(R u121 Z2982 121)⟩,⟨⟨Z660,Z4090,Z660,Z660⟩,(R u85 Z1482 85),Z2170,Z3439⟩,⟨Z806,(R u127 Z1599 127),Z2370,Z3635⟩⟩,⟨⟨⟨Z160,Z3902,Z160,Z160⟩,(R u21 Z1080 21),Z1846,(R u114 Z2796 114)⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,(R u121 Z1265 121),(R Z2034 u56 56),(R u64 Z3173 64)⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,Z1516,Z2254,Z3491⟩,⟨Z894,(R u92 Z1649 92),(R Z2406 u63 63),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,Z1753,(R Z2511 u50 50)⟩,⟨⟨Z288,Z3949,Z288,Z288⟩,(R u21 Z1141 21),(R u101 Z1894 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z532,Z4053,Z532,Z532⟩,(R (R Z1364 u28 28) u59 59),(R u57 Z2067 57),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩,⟨⟨Z745,Z4156,Z745,Z745⟩,Z1546,(R u101 Z2310 101),Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,Z999,Z1787,(R Z2616 u59 59)⟩,⟨⟨(R Z347 u69 69),Z3970,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1193,(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z4074,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,(R u92 Z1433 92),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3353⟩,⟨(R u12 Z784 12),Z1584,Z2348,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1049 21),Z1819,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z4003,Z405,Z405⟩,Z1225,(R u101 Z1987 101),(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4097,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),(R (R Z2194 u44 44) u59 59),Z3447⟩,⟨Z813,(R u64 Z1610 64),Z2374,Z3649⟩⟩,⟨⟨⟨Z174,Z3906,Z174,Z174⟩,(R u85 Z1103 85),Z1855,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z504,Z4032,Z504,Z504⟩,(R u121 Z1277 121),(R u120 Z2043 120),Z3204⟩,⟨⟨Z714,Z4121,Z714,Z714⟩,Z1524,Z2261,Z3505⟩,⟨(R u114 Z922 114),(R u37 (R u1 Z1672 1) 37),(R u64 Z2443 64),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3754,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z967,(R u114 Z1757 114),(R (R u114 Z2589 114) u116 116)⟩,⟨⟨(R Z294 u69 69),Z3954,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1159 85),Z1905,(R u57 Z2925 57)⟩,⟨⟨Z555,Z4058,Z555,Z555⟩,(R u92 Z1369 92),(R u57 Z2080 57),Z3321⟩,⟨Z756,Z1551,(R Z2325 u111 111),Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1014 u28 28),Z1798,Z2639⟩,⟨⟨Z354,Z3975,Z354,Z354⟩,(R Z1205 u56 56),(R u101 Z1940 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z644 u5 5),Z4080,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1442 92),Z2154,Z3399⟩,⟨(R u12 Z789 12),(R u127 Z1588 127),Z2359,Z3612⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),Z1831,Z2753⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨⟨Z681,Z4103,Z681,Z681⟩,Z1501,(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨Z823,(R u64 Z1622 64),Z2379,Z3656⟩⟩,⟨⟨⟨Z183,Z3911,Z183,Z183⟩,(R u85 Z1107 85),Z1866,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,Z1293,Z2048,(R Z3208 u128 128)⟩,⟨⟨Z721,Z4127,Z721,Z721⟩,Z1532,(R Z2272 u76 76),Z3514⟩,⟨(R u114 Z927 114),(R u101 (R u65 Z1698 65) 101),(R u64 Z2455 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,Z1770,(R (R u114 Z2593 114) u116 116)⟩,⟨⟨Z309,Z3961,Z309,Z309⟩,(R u85 Z1169 85),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z559 u76 76),Z4065,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1393 u123 123),(R u121 Z2102 121),Z3327⟩,⟨(R Z773 u111 111),Z1558,Z2336,Z3569⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1020 92),Z1808,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z376,Z3983,Z376,Z376⟩,Z1216,(R u37 Z1959 37),(R u121 Z2978 121)⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,(R u21 Z1449 21),Z2166,Z3432⟩,⟨(R u12 Z795 12),(R u127 Z1595 127),Z2366,Z3618⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3896,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1842 u44 44),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u65 Z449 65),Z4021,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),Z2020,(R u121 Z3150 121)⟩,⟨⟨(R Z696 u10 10),Z4108,(R Z696 u10 10),(R Z696 u10 10)⟩,Z1511,(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨(R u21 (R u1 Z842 1) 21),(R u92 Z1638 92),Z2387,Z3663⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,(R u85 Z1111 85),(R Z1870 u116 116),(R u127 Z2850 127)⟩,⟨⟨(R u12 Z517 12),Z4041,(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1313 u10 10) u58 58),Z2052,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z725,Z4134,Z725,Z725⟩,Z1538,Z2276,Z3521⟩,⟨Z936,Z1723,Z2476,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u114 Z1750 114),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z284,Z3946,Z284,Z284⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4050,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1339,(R u120 Z2057 120),(R u64 Z3277 64)⟩,⟨⟨Z740,Z4148,Z740,Z740⟩,Z1543,(R u37 Z2291 37),Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z988 u81 81),Z1775,Z2610⟩,⟨⟨Z343,Z3967,Z343,Z343⟩,Z1187,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z4070,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,(R u92 Z1427 92),(R (R Z2138 u44 44) u58 58),Z3339⟩,⟨(R u12 Z778 12),Z1580,Z2345,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1038 u116 116),Z1815,Z2667⟩,⟨⟨Z401,Z3995,Z401,Z401⟩,Z1222,(R u37 Z1972 37),Z3052⟩,⟨⟨(R Z665 u69 69),Z4091,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1484 85),Z2188,Z3443⟩,⟨Z807,Z1600,Z2371,Z3641⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3903,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1081 21),Z1849,(R u114 Z2797 114)⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,(R u121 Z1268 121),(R Z2035 u56 56),(R u64 Z3174 64)⟩,⟨⟨Z706,Z4117,Z706,Z706⟩,Z1517,Z2255,Z3495⟩,⟨Z897,(R Z1656 u128 128),Z2435,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,(R u114 Z1754 114),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z289,Z3950,Z289,Z289⟩,Z1154,(R u101 Z1895 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z550,Z4054,Z550,Z550⟩,(R (R Z1365 u28 28) u59 59),(R u57 Z2070 57),Z3317⟩,⟨⟨Z747,Z4157,Z747,Z747⟩,Z1547,(R u101 Z2311 101),Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1005,Z1788,(R Z2618 u59 59)⟩,⟨⟨(R Z349 u69 69),Z3971,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,(R u92 Z1435 92),(R (R Z2142 u10 10) u58 58),Z3372⟩,⟨Z786,Z1585,Z2353,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1052 21),Z1822,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z421 1),Z4006,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1226 120),(R u101 Z1988 101),Z3105⟩,⟨⟨(R Z670 u69 69),Z4098,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),(R (R Z2195 u44 44) u59 59),Z3449⟩,⟨Z817,(R u64 Z1616 64),Z2375,Z3651⟩⟩,⟨⟨⟨Z177,Z3907,Z177,Z177⟩,(R u85 Z1104 85),Z1857,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z505,Z4034,Z505,Z505⟩,(R u121 Z1280 121),(R u120 Z2045 120),(R Z3205 u128 128)⟩,⟨⟨Z718,Z4122,Z718,Z718⟩,Z1527,Z2263,Z3508⟩,⟨(R u114 Z924 114),(R u37 (R u1 Z1677 1) 37),(R u64 Z2445 64),Z3692⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z969,(R u114 Z1758 114),(R (R u114 Z2590 114) u116 116)⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z556,Z4059,Z556,Z556⟩,(R u92 Z1372 92),(R u121 Z2093 121),Z3322⟩,⟨Z762,Z1552,Z2329,Z3564⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,(R Z1015 u28 28),Z1799,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z365,Z3978,Z365,Z365⟩,(R Z1206 u56 56),(R u101 Z1941 101),(R u121 Z2975 121)⟩,⟨⟨Z645,Z4081,Z645,Z645⟩,(R u92 (R Z1444 u76 76) 92),Z2156,Z3401⟩,⟨(R u12 Z790 12),(R u127 Z1589 127),Z2361,Z3613⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R u85 Z1062 85),Z1834,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u65 Z440 65),Z4018,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R Z2009 u111 111),(R u121 Z3138 121)⟩,⟨⟨Z687,Z4104,Z687,Z687⟩,Z1504,(R (R Z2219 u111 111) u123 123),Z3458⟩,⟨(R Z824 u76 76),(R u64 Z1626 64),Z2380,Z3658⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,(R u85 Z1108 85),(R Z1867 u116 116),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u12 Z513 12),Z4038,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2049 120),(R Z3210 u128 128)⟩,⟨⟨Z722,Z4128,Z722,Z722⟩,Z1533,(R Z2273 u76 76),Z3515⟩,⟨(R u114 Z928 114),(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,Z980,Z1771,Z2594⟩,⟨⟨Z331,Z3963,Z331,Z331⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨⟨(R Z560 u76 76),Z4066,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u92 Z1421 92),(R u121 Z2106 121),Z3328⟩,⟨(R Z774 u111 111),Z1559,Z2339,Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1023 92),Z1809,(R Z2646 u123 123)⟩,⟨⟨Z378,Z3985,Z378,Z378⟩,(R u120 Z1217 120),(R u37 Z1960 37),(R u121 Z2979 121)⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,(R u21 Z1461 21),Z2167,Z3433⟩,⟨(R u12 Z796 12),Z1596,Z2367,Z3619⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3897,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1076,(R Z1843 u44 44),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),Z2022,Z3158⟩,⟨⟨(R Z697 u10 10),Z4111,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1512,Z2250,Z3470⟩,⟨(R u21 (R u1 Z847 1) 21),Z1640,Z2389,Z3665⟩⟩,⟨⟨⟨Z258,Z3941,Z258,Z258⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u127 Z2852 127)⟩,⟨⟨(R u12 Z518 12),Z4043,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u120 Z2053 120),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z727,Z4135,Z727,Z727⟩,Z1539,(R u37 Z2278 37),Z3522⟩,⟨Z941,Z1727,(R (R Z2482 u111 111) u128 128),Z3716⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
