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
private def s2611505 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953575583) (lf 3383707) (lf 57349)) (node (lf 5838659591) (lf 5436465223) (lf 3457383) (lf 5838659591)) (node (lf 417827) (lf 53332555817045) (lf 14362001448) (lf 417827)) (node (lf 92484965266054652776169490) (lf 16980484269) (lf 14362280022) (lf 92484965266054652776169490))) (node (node (lf 4764917767) (lf 680003) (lf 3522857) (lf 4764917767)) (node (lf 18790744072) (lf 123709085573265) (lf 3383707) (lf 18790744072)) (node (lf 56627600613383) (lf 123709890928845) (lf 13087719478) (lf 56627600613383)) (node (lf 1396146124410372118) (lf 679987) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 95118293082253) (lf 1630279) (lf 3506497) (lf 95118293082253)) (node (lf 52231030431771) (lf 186923151433810) (lf 100066027552796) (lf 52231030431771)) (node (lf 4094042157) (lf 6510338129) (lf 12885778496) (lf 4094042157)) (node (lf 68723839311925) (lf 16980598971) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7748434236364146507923) (lf 1477224663142137864) (lf 3490133) (lf 7748434236364146507923)) (node (lf 6509830161) (lf 118761685926086) (lf 117658348077086) (lf 6509830161)) (node (lf 1450033) (lf 1612349146650951718) (lf 14227767368) (lf 1450033)) (node (lf 139101174472861) (lf 1949886) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1597573) (lf 105015642808479) (lf 3375385) (lf 1597573)) (node (lf 100615985488019) (lf 7449862223) (lf 3285391) (lf 100615985488019)) (node (lf 29139809902597) (lf 68725987057749) (lf 983080) (lf 29139809902597)) (node (lf 12550856883) (lf 1958095) (lf 15772418144) (lf 12550856883))) (node (node (lf 13355901063) (lf 1728707) (lf 3309867) (lf 13355901063)) (node (lf 102815008792731) (lf 1728595) (lf 98965710602256) (lf 102815008792731)) (node (lf 1333088032240467976) (lf 123709890863261) (lf 123157516910646) (lf 1333088032240467976)) (node (lf 12953510069) (lf 2056419) (lf 12953510069) (lf 12953510069))) (node (node (lf 113809185431687) (lf 56630687899719) (lf 3342661) (lf 113809185431687)) (node (lf 855771900802154638) (lf 8117540287063797563540) (lf 116558702215196) (lf 855771900802154638)) (node (lf 11611185293) (lf 123709823844560) (lf 1597512) (lf 11611185293)) (node (lf 95509714830349899919622172) (lf 8389369917) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 117108525670533) (lf 1695939) (lf 3473751) (lf 117108525670533)) (node (lf 106113677910173) (lf 123709622509781) (lf 10604183582) (lf 106113677910173)) (node (lf 12953460911) (lf 1007723) (lf 876616) (lf 12953460911)) (node (lf 139100905906333) (lf 8120967233) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 106662426886276) (lf 1581121) (lf 3522841) (lf 106662426886276)) (node (lf 118208171532423) (lf 13893165199) (lf 3375481) (lf 118208171532423)) (node (lf 12148121765) (lf 68725718556701) (lf 13087703092) (lf 12148121765)) (node (lf 1387141674136125476) (lf 1958097) (lf 983142) (lf 1387141674136125476))) (node (node (lf 2751537157) (lf 46734143692805) (lf 3506485) (lf 2751537157)) (node (lf 51131384602653) (lf 6107619411) (lf 9664266256) (lf 51131384602653)) (node (lf 876603) (lf 139103053717661) (lf 138550679928886) (lf 876603)) (node (lf 1573044) (lf 16980549845) (lf 1573044) (lf 1573044))) (node (node (lf 82209907429028706310520840) (lf 113263053914246) (lf 3162443) (lf 82209907429028706310520840)) (node (lf 53328528793629) (lf 9003002018649834291348) (lf 10469965852) (lf 53328528793629)) (node (lf 7449485359) (lf 123709555343520) (lf 15033172035) (lf 7449485359)) (node (lf 103916399665309) (lf 1139548161054703836) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1237015) (lf 5436448837) (lf 3342685) (lf 1237015)) (node (lf 123708011454623) (lf 1794139) (lf 983075) (lf 123708011454623)) (node (lf 11879686289) (lf 1639370194860736556) (lf 14227914836) (lf 11879686289)) (node (lf 34638576148511) (lf 3227907) (lf 34638576148511) (lf 34638576148511)))) (node (node (node (lf 13221601413) (lf 12953559201) (lf 3227941) (lf 13221601413)) (node (lf 153933775552520) (lf 53331750395977) (lf 3187075) (lf 153933775552520)) (node (lf 30239724216359) (lf 123709890977949) (lf 12080578612) (lf 30239724216359)) (node (lf 9002857884217955877012) (lf 130857723101360) (lf 16912449643) (lf 9002857884217955877012))) (node (node (lf 4899086345) (lf 117111747289221) (lf 3506487) (lf 4899086345)) (node (lf 8117414157133615939724) (lf 14295916691) (lf 9664659472) (lf 8117414157133615939724)) (node (lf 1532079) (lf 53332690001951) (lf 116561118134336) (lf 1532079)) (node (lf 68723839311931) (lf 16443416757) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7674638256168252833928) (lf 44535120437257) (lf 3178833) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 1540282755446358038) (lf 105563719991326) (lf 2214830097)) (node (lf 11745419407) (lf 1099008066618687652) (lf 983107) (lf 11745419407)) (node (lf 106115557138589) (lf 1139544861982818492) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 2080563207) (lf 14832738501) (lf 3309923) (lf 2080563207)) (node (lf 123708011454609) (lf 6376087579) (lf 548904) (lf 123708011454609)) (node (lf 3959857203) (lf 16980484301) (lf 123159664394326) (lf 3959857203)) (node (lf 106115691372703) (lf 3326211) (lf 106115691372703) (lf 106115691372703))))) (node (node (node (node (lf 548869) (lf 105015911309471) (lf 3178765) (lf 548869)) (node (lf 5838921751) (lf 6376005711) (lf 3539303) (lf 5838921751)) (node (lf 811043) (lf 68725718605909) (lf 15033172008) (lf 811043)) (node (lf 12282405043) (lf 15906480301) (lf 138552827412566) (lf 12282405043))) (node (node (lf 11208302727) (lf 811075) (lf 3162411) (lf 11208302727)) (node (lf 50029859676187) (lf 15101206733) (lf 85771570872336) (lf 50029859676187)) (node (lf 88859811120685952352403462) (lf 139103322218709) (lf 12214403126) (lf 88859811120685952352403462)) (node (lf 1396149973036613654) (lf 1666398938913718322) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 112710479126669) (lf 47834058006599) (lf 3547567) (lf 112710479126669)) (node (lf 7010483411371519295630) (lf 186922681647172) (lf 105563585773596) (lf 7010483411371519295630)) (node (lf 12685025453) (lf 6510321697) (lf 15772155968) (lf 12685025453)) (node (lf 33538661785629) (lf 2056411) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 117108525670547) (lf 876635) (lf 3539285) (lf 117108525670547)) (node (lf 6510092321) (lf 118761685926038) (lf 123155906297886) (lf 6510092321)) (node (lf 26941189333009) (lf 893035) (lf 14362001480) (lf 26941189333009)) (node (lf 103915996946589) (lf 8389599329) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 1204359) (lf 12819292335) (lf 3408153) (lf 1204359)) (node (lf 118208171532435) (lf 14027448519) (lf 3482023) (lf 118208171532435)) (node (lf 10773096719422698307588) (lf 53332555767837) (lf 16912449576) (lf 10773096719422698307588)) (node (lf 12282388627) (lf 1958063) (lf 15033368672) (lf 12282388627))) (node (node (lf 13356032135) (lf 1859779) (lf 3277107) (lf 13356032135)) (node (lf 120407194837147) (lf 5839167571) (lf 100065222246416) (lf 120407194837147)) (node (lf 1333091880732508168) (lf 139103322218653) (lf 12214648886) (lf 1333091880732508168)) (node (lf 12886393012) (lf 2056403) (lf 12886393012) (lf 12886393012))) (node (node (lf 96217938927759) (lf 47833655336967) (lf 3408201) (lf 96217938927759)) (node (lf 855771350710796430) (lf 9003002018649834406036) (lf 117658213859356) (lf 855771350710796430)) (node (lf 15906349229) (lf 1013430876934635680) (lf 14228676692) (lf 15906349229)) (node (lf 106115557187765) (lf 14020088513050138345532) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 117110136348821) (lf 1794255) (lf 3490135) (lf 117110136348821)) (node (lf 123705863954589) (lf 14564376788) (lf 138549069316126) (lf 123705863954589)) (node (lf 11879702673) (lf 1958123) (lf 983112) (lf 11879702673)) (node (lf 7084401006900703232156) (lf 3162371) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 4630585349) (lf 4362575905) (lf 3293467) (lf 4630585349)) (node (lf 118209782210711) (lf 16040714383) (lf 3408249) (lf 118209782210711)) (node (lf 11611185285) (lf 105181121531399715726917660) (lf 12080185396) (lf 11611185285)) (node (lf 169328817643570) (lf 16040730801) (lf 16912449638) (lf 169328817643570))) (node (node (lf 4899020805) (lf 11953832472922519257092) (lf 3522869) (lf 4899020805)) (node (lf 10478164998020239958042) (lf 5839151123) (lf 117657408552976) (lf 10478164998020239958042)) (node (lf 10994736881380318609442) (lf 139103053652125) (lf 12885450816) (lf 10994736881380318609442)) (node (lf 12819341499) (lf 16980549813) (lf 12819341499) (lf 12819341499))) (node (node (lf 6493974569610265067656) (lf 117661100425350) (lf 3244363) (lf 6493974569610265067656)) (node (lf 2214846481) (lf 1761367) (lf 138548935098396) (lf 2214846481)) (node (lf 3154436111) (lf 1859683) (lf 15033983072) (lf 3154436111)) (node (lf 139100906021045) (lf 1139548161054703804) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 2080563219) (lf 6241755205) (lf 3318163) (lf 2080563219)) (node (lf 106113677893777) (lf 6376104027) (lf 12080021544) (lf 106113677893777)) (node (lf 12953460881) (lf 2072813) (lf 15772319828) (lf 12953460881)) (node (lf 34638307647519) (lf 3252619) (lf 34638307647519) (lf 34638307647519)))) (node (node (node (lf 13221666949) (lf 869299194305052832) (lf 3309861) (lf 13221666949)) (node (lf 18790744086) (lf 53331750363153) (lf 3219847) (lf 18790744086)) (node (lf 56628003282983) (lf 139103053766869) (lf 138550545711156) (lf 56628003282983)) (node (lf 1499191) (lf 1007667) (lf 16912449656) (lf 1499191))) (node (node (lf 4899282953) (lf 13758931077) (lf 3522871) (lf 4899282953)) (node (lf 8117414157133615890572) (lf 14698602707) (lf 138548129792016) (lf 8117414157133615890572)) (node (lf 128655344124076) (lf 52232909938719) (lf 117660629778496) (lf 128655344124076)) (node (lf 68723570860085) (lf 3080313) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10109185075051814371347) (lf 1477224663142154308) (lf 3375445) (lf 10109185075051814371347)) (node (lf 4362346525) (lf 1540278906820018198) (lf 13087522846) (lf 4362346525)) (node (lf 16040452263) (lf 1612349146651181126) (lf 1597560) (lf 16040452263)) (node (lf 139101174472885) (lf 2048238) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 3691241495) (lf 13758931085) (lf 3342691) (lf 3691241495)) (node (lf 864779649745649808) (lf 14832853147) (lf 1597480) (lf 864779649745649808)) (node (lf 3557187603) (lf 16980484269) (lf 14362132566) (lf 3557187603)) (node (lf 12953575607) (lf 3350935) (lf 12953575607) (lf 12953575607))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819325111) (lf 3522833) (lf 9518817198302440767492)) (node (lf 47832447049751) (lf 7449747535) (lf 3178861) (lf 47832447049751)) (node (lf 1351717) (lf 51133398294557) (lf 835624) (lf 1351717)) (node (lf 12550840499) (lf 1957999) (lf 15033221216) (lf 12550840499))) (node (node (lf 11208351879) (lf 1614019) (lf 3195179) (lf 11208351879)) (node (lf 10404369013426501156891) (lf 14027432081) (lf 86871082516496) (lf 10404369013426501156891)) (node (lf 100617059360903) (lf 123709890928797) (lf 116560447045686) (lf 100617059360903)) (node (lf 12282290327) (lf 2056437) (lf 12282290327) (lf 12282290327))) (node (node (lf 112711552966797) (lf 56630151028807) (lf 3178821) (lf 112711552966797)) (node (lf 855771900802187414) (lf 186923151433796) (lf 13087506460) (lf 855771900802187414)) (node (lf 15906250925) (lf 12986944728738600452128) (lf 12885884992) (lf 15906250925)) (node (lf 68723570810925) (lf 2056379) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 117110136283283) (lf 12175328519692063703106) (lf 3359063) (lf 117110136283283)) (node (lf 87046201075363972919820304) (lf 118761685827734) (lf 10604036126) (lf 87046201075363972919820304)) (node (lf 35737416572945) (lf 909419) (lf 15033172040) (lf 35737416572945)) (node (lf 139100905971885) (lf 8389599297) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1597575) (lf 12819292319) (lf 3473689) (lf 1597575)) (node (lf 118209782145171) (lf 14027448463) (lf 3359091) (lf 118209782145171)) (node (lf 10773132750418740527108) (lf 68725987057693) (lf 100067638165556) (lf 10773132750418740527108)) (node (lf 1482805) (lf 16040714415) (lf 138553498501216) (lf 1482805))) (node (node (lf 2751537159) (lf 1613893) (lf 3309875) (lf 2751537159)) (node (lf 981886983818403986) (lf 6107603027) (lf 105562780467216) (lf 981886983818403986)) (node (lf 1333091880732491784) (lf 139103053717709) (lf 12214689846) (lf 1333091880732491784)) (node (lf 1491124) (lf 2056371) (lf 1491124) (lf 1491124))) (node (node (lf 113810124972175) (lf 56629748359175) (lf 3457353) (lf 113810124972175)) (node (lf 1318945) (lf 9002984002601856041108) (lf 123155772080156) (lf 1318945)) (node (lf 8707709976289488437388) (lf 123709823844512) (lf 14362001475) (lf 8707709976289488437388)) (node (lf 106115557187741) (lf 139105067049149) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 117110136283269) (lf 1794243) (lf 3539287) (lf 117110136283269)) (node (lf 106113677910161) (lf 15034163414) (lf 327715) (lf 106113677910161)) (node (lf 106114751766673) (lf 2056427) (lf 16912449608) (lf 106114751766673)) (node (lf 1564735) (lf 3187075) (lf 1564735) (lf 1564735)))) (node (node (node (lf 4630814725) (lf 4362477601) (lf 3391773) (lf 4630814725)) (node (lf 118209782145159) (lf 1712209) (lf 3506553) (lf 118209782145159)) (node (lf 98967590576260) (lf 123709890978005) (lf 123157382692916) (lf 98967590576260)) (node (lf 169328347856932) (lf 1941713) (lf 983147) (lf 169328347856932))) (node (node (lf 40134925950981) (lf 11953868503918561476612) (lf 3359031) (lf 40134925950981)) (node (lf 10478164998020239958028) (lf 14430150867) (lf 123154966773776) (lf 10478164998020239958028)) (node (lf 1433773) (lf 53332690034775) (lf 13087801408) (lf 1433773)) (node (lf 9224227824150620029082) (lf 2007253) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 7674638256168252850316) (lf 44535120453701) (lf 3293515) (lf 7674638256168252850316)) (node (lf 4362346527) (lf 52232641372183) (lf 10603528222) (lf 4362346527)) (node (lf 12819243183) (lf 13060772241828601151522) (lf 835651) (lf 12819243183)) (node (lf 139100906021021) (lf 1139548161054572732) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 3691175955) (lf 7315496973) (lf 3375457) (lf 3691175955)) (node (lf 123705863938193) (lf 8255152219) (lf 12214255656) (lf 123705863938193)) (node (lf 1466419) (lf 1941709) (lf 14228062292) (lf 1466419)) (node (lf 106115691405471) (lf 3260675) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 4764803079) (lf 565315) (lf 3211559) (lf 4764803079)) (node (lf 18790662152) (lf 12396644407632502292496) (lf 3391869) (lf 18790662152)) (node (lf 30239321546759) (lf 121510733455517) (lf 105565330604086) (lf 30239321546759)) (node (lf 1396149973036711974) (lf 811091) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 9195012228) (lf 14295801989) (lf 3178813) (lf 9195012228)) (node (lf 1302559) (lf 14430134419) (lf 86871887822876) (lf 1302559)) (node (lf 1417261) (lf 1843297) (lf 123158187999296) (lf 1417261)) (node (lf 35738221977645) (lf 2072827) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 10134659219) (lf 1477220814650114056) (lf 3391829) (lf 10134659219)) (node (lf 6509830173) (lf 1540282755446259734) (lf 10603790366) (lf 6509830173)) (node (lf 16040583343) (lf 1612349146651181094) (lf 16912449603) (lf 16040583343)) (node (lf 106115557073053) (lf 16779165886) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 5838725143) (lf 8707854109071898083468) (lf 3359079) (lf 5838725143)) (node (lf 303139) (lf 1126020867820241050) (lf 589864) (lf 303139)) (node (lf 3959873587) (lf 15906480301) (lf 14362173526) (lf 3959873587)) (node (lf 106115691307167) (lf 3416479) (lf 106115691307167) (lf 106115691307167))))) (node (node (node (node (lf 1106053) (lf 12819325087) (lf 3358995) (lf 1106053)) (node (lf 47832446984199) (lf 6375989319) (lf 3211631) (lf 47832446984199)) (node (lf 29140078370853) (lf 53332555767885) (lf 876584) (lf 29140078370853)) (node (lf 12148170899) (lf 1648378493627121710) (lf 15033262176) (lf 12148170899))) (node (node (lf 13355835527) (lf 1630403) (lf 3244331) (lf 13355835527)) (node (lf 87421711769747) (lf 15101206673) (lf 9664004112) (lf 87421711769747)) (node (lf 11678310534) (lf 139103322218701) (lf 117659958689846) (lf 11678310534)) (node (lf 855784546461073558) (lf 2007251) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 87420906365063) (lf 43435608825863) (lf 3227973) (lf 87420906365063)) (node (lf 855771900802187406) (lf 9003002018649834406084) (lf 10469572636) (lf 855771900802187406)) (node (lf 12684992677) (lf 123709890961569) (lf 138551351017536) (lf 12684992677)) (node (lf 68723570810909) (lf 2072701) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 99516339626117) (lf 1679555) (lf 3408215) (lf 99516339626117)) (node (lf 88521357631633) (lf 118211594469526) (lf 10604077086) (lf 88521357631633)) (node (lf 106114751783057) (lf 876643) (lf 835656) (lf 106114751783057)) (node (lf 139100905971869) (lf 8389402689) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1597587) (lf 12819226783) (lf 3490073) (lf 1597587)) (node (lf 100615985488007) (lf 16040714439) (lf 3252619) (lf 100615985488007)) (node (lf 99517413499013) (lf 68725718556749) (lf 105565196386356) (lf 99517413499013)) (node (lf 33538661834789) (lf 16040714415) (lf 876646) (lf 33538661834789))) (node (node (lf 4899020807) (lf 46734412161093) (lf 3391797) (lf 4899020807)) (node (lf 981886983952621714) (lf 5704933395) (lf 13087408144) (lf 981886983952621714)) (node (lf 483373) (lf 121510330736797) (lf 12214796342) (lf 483373)) (node (lf 1573046) (lf 2072821) (lf 1573046) (lf 1573046))) (node (node (lf 927837190414786694) (lf 56630687948871) (lf 3490121) (lf 927837190414786694)) (node (lf 2214846493) (lf 9003002017000365523092) (lf 10469818396) (lf 2214846493)) (node (lf 3288719399) (lf 123709823778976) (lf 14362894422) (lf 3288719399)) (node (lf 139101174472891) (lf 139104127525053) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 810733704834072708) (lf 1053962173398220994) (lf 3293533) (lf 810733704834072708)) (node (lf 123705863954577) (lf 15034163412) (lf 589859) (lf 123705863954577)) (node (lf 12953460909) (lf 1941613) (lf 123159530176596) (lf 12953460909)) (node (lf 35738356211743) (lf 3195139) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 11074117765) (lf 11806208975238779502624) (lf 3211553) (lf 11074117765)) (node (lf 819742003734659206) (lf 53331750412361) (lf 3539321) (lf 819742003734659206)) (node (lf 1368103) (lf 139103322218715) (lf 12080472116) (lf 1368103)) (node (lf 169328817643556) (lf 1941681) (lf 1925240) (lf 169328817643556))) (node (node (lf 2751602697) (lf 14295867589) (lf 3473719) (lf 2751602697)) (node (lf 6936696433977169445004) (lf 14698586323) (lf 9664512016) (lf 6936696433977169445004)) (node (lf 1532077) (lf 53332690001999) (lf 12885491776) (lf 1532077)) (node (lf 1548349) (lf 2007221) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850312) (lf 40136939708425) (lf 3342667) (lf 7674638256168252850312)) (node (lf 6509830175) (lf 1540282755446358086) (lf 100066161770526) (lf 6509830175)) (node (lf 16040468655) (lf 15906414757) (lf 1597542) (lf 16040468655)) (node (lf 106115557138605) (lf 1139548160517701820) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 5838659603) (lf 14832771277) (lf 3514795) (lf 5838659603)) (node (lf 123708011454621) (lf 6376087635) (lf 12885426216) (lf 123708011454621)) (node (lf 3691421747) (lf 1941677) (lf 138552693194836) (lf 3691421747)) (node (lf 12953575611) (lf 3293443) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 2617434119) (lf 581699) (lf 3457321) (lf 2617434119)) (node (lf 153933775552520) (lf 15101206735) (lf 3416479) (lf 153933775552520)) (node (lf 56628540153895) (lf 139103053766813) (lf 12214362166) (lf 56628540153895)) (node (lf 1396149973036711958) (lf 811059) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 9887797121271134789636) (lf 954875284410613892) (lf 3309885) (lf 9887797121271134789636)) (node (lf 52229017165847) (lf 1744981) (lf 10469310492) (lf 52229017165847)) (node (lf 3288703013) (lf 53332690051105) (lf 12885737536) (lf 3288703013)) (node (lf 35738221977629) (lf 16980599003) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 10403111059) (lf 1477224663142154248) (lf 3473749) (lf 10403111059)) (node (lf 4362346513) (lf 119311441649815) (lf 116558836432926) (lf 4362346513)) (node (lf 8781505959783715618958) (lf 1612345298024710182) (lf 16913031292) (lf 8781505959783715618958)) (node (lf 139101174472877) (lf 2048190) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 3691175943) (lf 1695823) (lf 3408231) (lf 3691175943)) (node (lf 319523) (lf 1810525) (lf 14227767336) (lf 319523)) (node (lf 3691405331) (lf 16980484301) (lf 15772336214) (lf 3691405331)) (node (lf 12953575599) (lf 3547567) (lf 12953575599) (lf 12953575599))))))
set_option maxRecDepth 65536 in
private def p2611505 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5a2cec24905ad 0xb62127c24f066e 0x7fc09d459f8556 0x119416e41f783ee) (w 0xf5a2d0c4090802 0x64a1ebc3d9074a 0x128423243d982ee 0x10d6250843488cb)) (q (w 0x127c24e45a38812 0x1696041809a893b 0xf422d3c3ab07b5 0xec41df85a986e6) (w 0x16b623284088b57 0xe8416c45af85b2 0xb441d382c88b63 0x2140bb819e8593))) (q (q (w 0xec41de83d085a3 0x16ce15582c0874f 0xe842dac1bf0325 0x16e61b985768b6f) (w 0x7d60fa81fd0275 0xf520fec49f0829 0x3c42a24415877a 0xe9a2ddc58b09d2)) (q (w 0xecc20a45bd86e6 0x100424683a28b7f 0x100615a82e28747 0x11a2246c20107bd) (w 0x1172234c4810916 0x10bc0ca45c1893e 0xef41e943fd87fa 0x17161b983d68b87)))) (q (q (q (w 0x994214847308a9 0x127c24944558266 0xad416545c7885e 0x172e24f842e8b93) (w 0xf5a2adc55b0021 0x10c22e6c33306f2 0x118623085cf88ee 0x11f2102c2050275)) (q (w 0xc9c1a4447d8942 0x174e1d082c28ba3 0x42214c4290265 0xe840c944db89b6) (w 0x175e1de83da8bab 0x14213848f07e1 0x74c0f2813a8bb3 0x117424f844a83a7))) (q (q (w 0x11760bb819c8897 0x7560ea81e90275 0x11aa0f4c3fb07f1 0x8ca1fcc43908ee) (w 0x1144119c3ed088a 0xc2c16043fb84ca 0x11ae0db821a888b 0x6822edc3c50275)) (q (w 0x11dc22743f987f2 0x10461ff8410889f 0xfc61f983f10009 0x6541f9c3a10581) (w 0x177e05480c48bbb 0x11441f6848506e1 0xffc21045e184ca 0x10ee1ff843a8843))))) (q (q (q (q (w 0x10ca05cc0a90171 0x176409943ff87fe 0x109e21381328867 0x9722ecc39f0339) (w 0x33405045e38076 0x114e22982648bcb 0x4ea0e5c1cb0275 0xbf20e8c1e303a2)) (q (w 0x102a2f3c3c30156 0x1132217c42f093e 0x127e206844d8916 0x129a2f4c44b0585) (w 0x102a2f5c03b0072 0xfac00245ed8b82 0x122c20f43ed87da 0xfaa2f7c40d083f))) (q (q (w 0xb6a119c0050466 0xdb42ed43eb87f2 0xb042f6809a87f3 0x17c601b84b28bb7) (w 0xf722f9c1ef0345 0x1f426b45f5877a 0x17e621781948bef 0x64a2fdc1770341)) (q (w 0x27a2e7c40f0b9e 0x5c402a449f893e 0x18c05380608bfb 0x13e0ac804e80c3) (w 0xb32031c1d70395 0x17bc05040a7856a 0x17fe01d812a8397 0xb6c300c39d06b5)))) (q (q (q (w 0x181618885b28c07 0xb0202bc04b00ad 0x112c13046078622 0x182615d82e08897) (w 0xf7a305c08d0ab5 0xdc258460d83f6 0x77409d44b18076 0xbec05641cd839a)) (q (w 0x120624584808c1f 0x57a245c29f06a1 0x2a40da415f8096 0x10061748400836b) (w 0x12308c37307a5 0x12c06441e983d2 0x81610582048c27 0xf7212ec5e904b9))) (q (q (w 0x9402945e987f2 0x73c09d40238046 0xe2c1fc405383be 0xd6230ac3e107be) (w 0x18661e886178752 0xfe409d820707bd 0x13e012804e8c37 0x8fa128c22704a1)) (q (w 0x89c129423f844a 0xdc61b1837084a7 0x602091c0ff0245 0x87411a41018202) (w 0x8d61b283868303 0x42a1aac36706a9 0x3f4086410b81fa 0xe1e04285f2821b)))))) (q (q (q (q (q (w 0x122f9c3af0c31 0xfbc00243f787ee 0x161fa800487df 0x4ca02dc40700b5) (w 0x109409943f58846 0x101e21581008267 0x992080c42d0201 0x115c132442388a2)) (q (w 0x109623d835484cb 0x16a1aac47906a9 0x11dc207405b8942 0x10162218404881f) (w 0x108a1fac49907e9 0x126c1f744238932 0x4ce24d813287df 0x111a20cc48f0831))) (q (q (w 0x1224002442b891e 0x104e2398412800b 0xfda216c47308dd 0x9a400843f788e6) (w 0x8a6114801084d3 0x42112c2250021 0x8ac0084227844e 0x99e13380108457)) (q (w 0x42136c26d0021 0x1524008444389f6 0x11462a58010888f 0x4222bc5350021) (w 0x153c008446f8abe 0x11de290801088e7 0x4223cc5570021 0x1444008447b8aa6)))) (q (q (q (w 0x123e25780108913 0x9ba008c4c50021 0x24137400f801e 0x36006826e8013) (w 0xd52137c1030849 0x5e421941038206 0x65c0c9810902f6 0x34007855a86ab)) (q (w 0x64a212c5970012 0x92c1f844998b8e 0x92e16c82dd0566 0xb1224dc29f0691) (w 0xc2c250c0a10bda 0x17042e98192895f 0x48421944c58b96 0xef41ef41218236))) (q (q (w 0x5b40b3813a8867 0x1d603a83f089f7 0xf6a0c2c1850369 0x80426b4511870a) (w 0xe840cf452183f6 0x170421a82c10a6b 0x1ec04d840b0812 0x152e10084328a93)) (q (w 0x115a2a7c11f06bd 0x154e004800d001e 0x86a2abc11d0341 0x1fc03a455f8402) (w 0x1fe03d819e80eb 0x22e04580910ab5 0x170a048c0950c15 0x3a42af459786f6))))) (q (q (q (q (w 0x108e21184588b8f 0x10ca0afc20902bd 0x3b42af4459841a 0x182e010835e8ba7) (w 0x182a30cc0310141 0x104424b401f803e 0x18761dd809f0c17 0x4a230fc20d07bd)) (q (w 0xeb41ea46218076 0xb3a311c3b30332 0xec12f4625856a 0xa5e14b825e8c4f) (w 0x154a314c03b0141 0xf8c2a345438a86 0xe242eb455387d2 0xecc0f285968c57))) (q (q (w 0x18540b7821a83cb 0x11ca2cbc20101d2 0x15fc0078009001a 0x79410283de8aff) (w 0xad4173462d877a 0xccc18f84248c5f 0x18ce0fb86148c63 0x5bc0b481f70bd1)) (q (w 0x18d608f81288bd3 0x3b60b980ed0435 0x186a31bc3c107a5 0x79421985d702ba) (w 0x74c1bd83d282bb 0x10ec24146398276 0x18ee10786148907 0x18f604f85a30345)))) (q (q (q (w 0x27a04cc40f0131 0x4ea2f7c12b0bde 0xf6a31fc16f02d2 0xb9a1b5c36b06da) (w 0x1906038836d8482 0xe9a321c38b07b9 0xd6a1d3c379065a 0x8d2142c2850502)) (q (w 0xe141ae4235890e 0x19161478250890f 0xefc323c3af0b51 0x76c1b985c28c93) (w 0xf8c284464b8766 0x16602080588c9b 0xe62167c357059d 0x92416e4357852a))) (q (q (w 0x1dc04081e88c9f 0x194622982650496 0x1722234c46906bd 0x11f430145c985d2) (w 0x55c1f0460388ca 0xbcc17b82c082af 0xbde04182da85e7 0xb2a329c4350921)) (q (w 0x12ba32ac2c70036 0x11840c944af81ba 0x19661c583e08caf 0x196e23284910775) (w 0x191a32ec2a7069d 0xe241f0465f877a 0xd4414680c88cc3 0x18461d78610851b))))))) (q (q (q (q (q (q (w 0x198e1b981e107ad 0x1554111821f0a9d 0x147c1dd849108fa 0x77c1e9451f89f2) (w 0xb9a2aac3af077a 0xe042aa466584a2 0xc8c1d885a88703 0xb2c13c82cc8aab)) (q (w 0x16a607b834e859b 0xd4228fc51f0ab1 0xa4171466781de 0x7041ec466985c2) (w 0x87411082c28cd7 0x19be195865e8cdb 0xd32338c3ab0cd1 0xe4c10d46738642))) (q (q (w 0x15561de85548727 0xe6231bc3730c6d 0xef4308467582aa 0x19e632b82c28cef) (w 0x197a33dc2bb0cd1 0x944170467d85fe 0x1a061de860c8cff 0xb1e19183b1058d)) (q (w 0x1142341c20d034d 0x15cc0068009001e 0x61610381848ae7 0x5ac09d83f903a2) (w 0x3c42af468582e2 0x20c2d8819e8abf 0x4ea2d8c465086a 0xf541e8814b0366)))) (q (q (q (w 0x1a26067809a8d0f 0x42a345c38306b1 0xfdc20c80870aae 0xeea043c429084e) (w 0x155e04d84198c16 0x3f607e80ff0c41 0x28207fc60b0141 0xde42e1460b806e)) (q (w 0x10dc240835c8c43 0xeec32981a08903 0x1a3e15383508d1b 0x125c21080fd09d9) (w 0x3f627884ef0776 0x16ca276c38507c1 0x121c1f044ef8612 0x13c606c80a0890f))) (q (q (w 0x14a348c03b0139 0x118416046938716 0x40e11181028d2b 0x174a111c22304dd) (w 0xebc31b426f82e6 0x16ae18d85aa8ba7 0x99231bc3b30c71 0xb3a180c301060e)) (q (w 0xf541eb86230756 0x79e03581e70662 0x8ca167c4990775 0x11840cb423381fa) (w 0xf4c17f81b70582 0xa5412f43d387a2 0x1266175834c88c3 0x2722ecc5d906b9))))) (q (q (q (q (w 0x92416d46238106 0x196e32d859e8c73 0x1a5e1518329069d 0xb62163c2e9058d) (w 0x64a16cc07d0676 0x35404f433b82f2 0x3f41aa469980fa 0x48607e812086ab)) (q (w 0x121f6c0fd07d9 0x3f41f7400581fa 0x7a607e81e887df 0xfda1f8c0fd07e1) (w 0x3f421443f781fa 0x109e07e84268853 0x4ca1fac0fd07e9 0x3f4125413381fa))) (q (q (w 0x115607e84548497 0x194203ac0fd00e9 0x3f4043465181fa 0x42c1fb841a810f) (w 0x24006847a81fb 0x992085c589001e 0x3cc10d458983d2 0x6841cf835c8d37)) (q (w 0x125c248843b08fa 0x194e32983ba8d3b 0x1a7e15e808d05c5 0xb922fac6930be9) (w 0x51410d42e584a2 0xcd422941458296 0x8bc2c4414b866e 0x5dc041819e845f)))) (q (q (q (w 0xffc2e085dc8b13 0x11722eec4970926 0x1ec0d1445d823e 0x34c04f4693823e) (w 0x1a8e08f812a8d43 0xd3a00dc01b047d 0x14d417b46a5864a 0x119424b843b0106)) (q (w 0xad416345358922 0x5e40bd8120858f 0x1aa623286388d4f 0x942355c105032d) (w 0x4841af4027804e 0xa76211829c8d5b 0xae40c5808900c1 0x109c08e83f080c3))) (q (q (w 0x1dc04081e8823b 0x7a611882c48317 0xb601680810139 0xae606a807d0aad) (w 0x3240128159024d 0x5660758683041a 0x108e26086830979 0xda409884070745)) (q (w 0x6a4261413186ce 0x53c09144078982 0x150a091c129025a 0xc02357c3190652) (w 0xcfc19b85570316 0x124c2e082ab0582 0x4bc08043018776 0xbd409183a3021a)))))) (q (q (q (q (q (w 0x90c328841d0836 0xfbc1fb82230076 0x1dc041818b0466 0x119416b821f0102) (w 0x45c341410184e6 0x8cc00980150252 0x13640c1853f0492 0x1c424b84210a3a)) (q (w 0x1f404080770106 0x119416b821f0cb6 0xb0416182730922 0xeec24985c10556) (w 0x186410a812c821b 0x8cc097c013002a 0x402111c21f0492 0x1dc04180050262))) (q (q (w 0x119416b821f0102 0xcde0c186828203 0x402111c2730445 0xb0c0868223025e) (w 0x1084208818d0582 0xb5c24985c1092e 0xeec24884650556 0x43632d808100ee)) (q (w 0x76c097c2ff0b89 0x124c2e082ab0582 0x92411941db8776 0x87c04080770202) (w 0x406139846505ae 0x101c29081d90435 0x6a429842238422 0x101c3028222880f)))) (q (q (q (w 0x186409680cd02c2 0x76c0808013002a 0x10440c682c10586 0x124c2e084970842) (w 0xaac32d807d0106 0x43608683bb0922 0x4c4313828304c9 0x8740c580050466)) (q (w 0x1616a80770106 0x85428e833709b1 0x186403e808300e2 0x540968129022e) (w 0x9cc00280130842 0x125c208802d0582 0x1254227810d05e6 0xaac161818d0922))) (q (q (w 0x4c61dd84930b82 0x8c409881a90a45 0x12440c68083000a 0x4341798495089e) (w 0x9cc24b8411005a 0x170415582c10586 0xfea098c3bb0926 0xa1c01d80310ad2)) (q (w 0x9cc09882db013a 0xb0416182f3043a 0x170424b84110556 0xeec24884650926) (w 0x3dc271410d821a 0xdac316413181d2 0x8561a5858683b7 0xae426a8159097d))))) (q (q (q (q (w 0x20c27a818300e2 0x88e08685030cb6 0xcde00982570465 0x28407180db0445) (w 0xb5c03b8081066e 0x125c20884f90cb6 0xb0c139849108ca 0x124c2e082ab0582)) (q (w 0x1352111c10d0776 0x60c03882b902b2 0xd2e086808309ea 0xa1c009825707f5) (w 0x28212bc2db013a 0x1044180833f0026 0xaac16182c1092e 0xa1e1dd84930b82))) (q (q (w 0x12fc30384590a15 0x13d414385030696 0x88c17982570106 0x141c27c82b909aa) (w 0x124423284970822 0xaac16082c304e6 0x4341dd84930b82 0x20c0d484f48447)) (q (w 0x167c17982568573 0xaac16082c304e6 0x88c27b82b90603 0x125c208850709f2) (w 0x124423284930b82 0x65a086c10d0776 0x4340d842238792 0xcfe00784888573)))) (q (q (q (w 0x58c095815300a1 0xbd41d181790852 0xc4c01f80e504c6 0x14b422c8598807f) (w 0xfc182865109ce 0x90c0818123020e 0x8cc050824904aa 0x10842088101066e)) (q (w 0x1f40418497080a 0x62c23883f70422 0x100c1f7841d082e 0xb5c10f807707da) (w 0x196c040849108ca 0xaac16082c304e6 0xfe1dd84930b82 0x334175834d0b0d))) (q (q (w 0x8cc05082430ca2 0x9cc01f8303066e 0xafc16082c305fe 0x170424b841105a6) (w 0x196c04080770926 0x119415582d7043e 0xc4a01fc3bb0922 0x10fc1fa842d04c6)) (q (w 0x2c40a081c9087a 0x144c0ca819702f2 0x88c28940518422 0x4a4096814f00a2) (w 0xb0c1398231002a 0xfc01886190582 0x108420882ab0572 0x124c2e0849707fe)))))))) (q (q (q (q (q (q (q (w 0x95a01fc10d0776 0xb42328517000a 0x5ec1d14005843a 0xc0419b836906ce) (w 0x992028c2db013a 0xa5414180cd042a 0xec31382eb0142 0x1dc16a818b0466)) (q (w 0x14410e802d05a6 0xb423282bf000a 0x9cc10e82ff05e6 0x104415582c10586) (w 0x124424985c1092e 0x4341dd8495089e 0x77430a4005807e 0xcfa028c597005b))) (q (q (w 0x144a058c009001a 0x170415582c30462 0x1408683bb0926 0x10741ad812281cb) (w 0x53c22a81330512 0x69a080c129025a 0x40429684e703f2 0xe7c0bc81410362)) (q (w 0x3940ca819702ea 0xb54094812d022e 0x2fc139801500e2 0xb0c1798623013a) (w 0x401886190582 0xaac01f80050006 0x125c1ff84210822 0x124423e84930b82)))) (q (q (q (w 0x282000c10d0776 0xc1c001c3370686 0x20410f82c10586 0xaac32d82d700ee) (w 0x124c2e084970822 0x161dd849108ca 0x166427384590359 0x19b416082870612)) (q (w 0xaac00080050672 0x4341dd84930b82 0x135407884988003 0x140c15c830100fa) (w 0x125c20882d3057e 0x141c27c849108ca 0xaac00082c105fe 0x161dd84930b82))) (q (q (w 0xb5c03b80810005 0x9cc00282870cb6 0x13e428382c10586 0x10442e084650002) (w 0xeec24b84930922 0x197c28d40018556 0x1607a865c8007 0x114a01fc36b0409)) (q (w 0x151a05fc30f0606 0x9409340e58cbe 0x6dc35585f2804b 0x65a080c3730b8a) (w 0xd82081c1070386 0x18ac058410d823e 0x14540018317064e 0x18b4296400386d6))))) (q (q (q (q (w 0x1a0428740b186d6 0xdac0fb41238a1a 0x4ae1b5813a8253 0x752096c36b03e9) (w 0xdac0e8413b86d6 0x18e1b580628283 0x14a0a7c36b0399 0xdac0e9405386d6)) (q (w 0x70e1b5861a82a7 0x13ea004c36b0011 0xdac00641c986d6 0x3e1b5800e801b) (w 0x17a20aec36b02b9 0xdac31b41cd86d6 0x74e1b5863283a3 0x1a1a0eac36b0c7d))) (q (q (w 0xdac34241f586d6 0x8161b585f483ef 0x146a10ac0090911 0x3c23b41238246) (w 0x3c23742238012 0x3c00684788467 0x3e434742578012 0x9962e0860684c7)) (q (w 0x4c426680f10979 0x3c00682148263 0x9ce01f8614842b 0xa1e004800f0885) (w 0x54c144c20f0cb1 0x2400682328573 0xb5606f84a28467 0x17341eb831f0215)))) (q (q (q (w 0xfc1c4813b06f6 0x16fa16dc20b099a 0x1f434442b98572 0x1f4067855685e7) (w 0x824101812a85eb 0x3c00680108413 0xc28d43018012 0xa1e00682868007)) (q (w 0x3f2111c00d0445 0x8ba00ac015037a 0x23c23d40fd8462 0xa7c1a741bd8112) (w 0x8242ef812a845f 0xc1e0ea821a860b 0x612058c0b10b31 0xbda0c2c12b07f2))) (q (q (w 0xe341cc42f788d2 0xc7e18485da8627 0x97a19bc0ab0849 0x18ec0e1433f889a) (w 0xd2e35484088687 0xe621b4c0df0971 0x26a1b5c38906ee 0x10bc1ec438d81aa)) (q (w 0xcdc06243a38b4a 0x64c00a8194866f 0xcac09d8414802b 0x134434a85b487df) (w 0xf7a1fac2ff0656 0x116427441f583ea 0x4140ca43f78672 0x8b417f810087f7)))))) (q (q (q (q (q (w 0xe32161c2c30582 0x4a4219438d80fa 0x38430543818702 0x101618b82868807) (w 0xd5207ec21d01f9 0x82c21944078206 0x10bc04e413b8276 0x105e07884d4882b)) (q (w 0xc1a20dc5d303a9 0x33410d412d825a 0x240068446860f 0x10bc0cb441d801e) (w 0xe040008544885b 0x15e0b58056887b 0x1ab20b5c03f0865 0x134221fc17b02f2))) (q (q (w 0x119c2e084450276 0x162c15583f70b3a 0x6ac2b586770b22 0x19bc09dc43d0422) (w 0x164412486ac8357 0x116c083810908fa 0xe7c0bd817907a6 0xbfc1fa83cd0582)) (q (w 0x10f42ac85950556 0xf3633b8373075e 0xd7c12e80350241 0x11fc1cf817b02f2) (w 0x164426286790492 0x4f40a385f3045a 0xf3432383c103d6 0x15642ca82110556)))) (q (q (q (w 0x19dc0db8373087a 0x142409d81ab0a32 0xccc1e840358ad6 0x6cc0f5413b86fe) (w 0x51e0a3835882f3 0x642052c2f90149 0xedc0f34191820e 0x79e077865c8357)) (q (w 0xb6209dc3af0275 0x5040c241eb8562 0x9761d783ee830b 0x188a028c20100a1) (w 0xe405042d98076 0xeb40d342f981be 0x82430983048667 0xc16241835e8413))) (q (q (w 0xe1c21c840f0b49 0x47c0ae84e901aa 0x76c297843d0b22 0x31201ac509006a) (w 0x4240ca437f8156 0xbdc1cf83ea832b 0x3ac1a742f78106 0xd60008034870f)) (q (w 0x16ba1e6c00f09b5 0x26a1e9c38d00fa 0x5d40d343ef8b42 0xfde02680c887eb) (w 0x10f618b83270ae5 0xcb618d832d0849 0x1032221c1550255 0x3c112433f867e))))) (q (q (q (q (w 0x111611e8237001a 0x147c0bb8107010d 0x20c2fb40878336 0xf041bd812c88b3) (w 0x432096c3d507ae 0x172c2db410d89da 0xbce17983d30816 0xf060bb811f0d19)) (q (w 0x77e0ef81290409 0xbfc1e783570689 0xd163158542840b 0x4b21abc18d0359) (w 0x4b61d8833101d2 0xd121e0c0830781 0xe041f483a70b56 0x1344198865e868b))) (q (q (w 0xce4274854505e6 0xec40fa42f389d2 0x18ac19641f5877a 0xd14179828903ea) (w 0x193c29b41f58702 0x554102847508ca 0xce41e380e50cb2 0x2140d584c301a2)) (q (w 0x143c0a9838b09b2 0x2161de86110a7e 0x794042816b0a39 0xfa40fa83810a1e) (w 0x34634e83ba810b 0x1982072c54b0109 0x7442a1816b840e 0xe9c15c82890636)))) (q (q (q (w 0x214072850f077a 0xe32042c1f507d2 0x14bc0f785b10812 0x13a419c854503b6) (w 0x7d428c864b0a32 0x5ac09540e5810a 0x79415c8289065a 0x3940fa80850a32)) (q (w 0xdec0a18398810b 0x4ae19f80a081cb 0x6fc0b5c42d0141 0x79624f825e8357) (w 0xfac0d0839d0609 0xc4a0f7c2f70742 0x73e0e7805303aa 0x15ac0fac03b0d31))) (q (q (w 0xc6c315810a840b 0x155404283a70cbe 0x81e1008660810b 0x7ba15cc1ff07c1) (w 0x7be08f82490106 0x13b215cc38f0571 0x14d430182f383da 0x1ba17bc0830922)) (q (w 0x17e416c430580ba 0xfa41c085388627 0x15bc2ba8035010a 0x14a198c035010a) (w 0x197c2e1843d0572 0xd41988373075e 0x7440bc42b9810a 0xe6407281b302aa))))))) (q (q (q (q (q (q (w 0x10f414f838907c2 0xef432f85c30656 0x2141e382b90b72 0x21619883af006a) (w 0xb5a072c1e10259 0x31a096c21f0442 0xc40c5404d809a 0x96c009818082ab)) (q (w 0x92417b401384be 0x74612485e282f3 0x112210fc41709ed 0x186404f81810316) (w 0xadc2f3418b81b6 0x96e067809e8443 0x1c434842b780fa 0x90417385690573))) (q (q (w 0x1244208847d06b6 0x141c1d583bb092e 0xd9c1b2860d0b2a 0xf9405881b08657) (w 0x14b419585950a82 0xad417482e08163 0x163c058857c8657 0x3fe07f83ba8163)) (q (w 0xb020f2c03b03c9 0x46408e43318baa 0xa0c1ce82d6823b 0x195c3034283850a) (w 0xcfe18b864885af 0x97a1a2c07b0aad 0x1044227809f0c82 0x12921adc497092a)))) (q (q (q (w 0x69a1b2c0df01aa 0xa3c1cc402b8056 0xdee01b86a086cf 0xec62bf80350ae5) (w 0x8821e3c6530345 0xb7c1294221863a 0x254046822485bf 0xf4e0e383d8879f)) (q (w 0x17220c8c1c50321 0x180a1eac3b900d6 0xabc16043d78a22 0xeac1c4866487d7) (w 0x94220bc3df07c2 0x3c41a8442d8516 0xb8c1708097085a 0xd3618a834c86a3))) (q (q (w 0xf821eac32507a9 0x9441a8828f03f6 0x8260498208851f 0xb5a1a8c0850b35) (w 0x36c0d542d7838e 0x119e08f85fa8357 0x18d2189c1770625 0xc7400444698076)) (q (w 0xec07f4471865e 0x17402f80b688eb 0x17e0e3819680bb 0x602057c2fb015d) (w 0xec257418184e2 0x1e003806e85f7 0x12a4037c03701fd 0x86a241c0cd01f2))))) (q (q (q (q (w 0x5f408e4489829e 0xb642f685b282fb 0x12661f1851885b3 0x86c0a3c279028d) (w 0x145424182a3069e 0xe2410a837d0932 0xf841d283a90786 0x7ec139860d0246)) (q (w 0x6b428c82110336 0x48c0b781d28247 0x5a4029841a8247 0x182433d825080a7) (w 0x106e04982e6842b 0x120e04980e90189 0x936126824501f9 0x82224cc1730d35))) (q (q (w 0x2c00340e781ce 0x1560238054800f 0x59c0e4814f0171 0xed411e86248173) (w 0x18ac21e865e829f 0xf941f485770ade 0x6413d823e82cf 0x72614082828033)) (q (w 0x50e0d981430885 0x2a40d3804f0185 0x1e41f8404f8312 0x17941a7407380e6) (w 0x1a2a03cc29504b2 0xa1a054c3b70222 0x1092061c3150642 0xb7a0d9c3150642)))) (q (q (q (w 0x3bc1fb42098052 0x8fe1e1860c81df 0x2e212cc1f90905 0x4b412540b981e6) (w 0x5610e801481e7 0x62a096c28f04a5 0xc642d4418b843a 0x92e1e183da843b)) (q (w 0x1992129c37d04f9 0x14ea13dc00b011a 0xa062a285390002 0x1842141c1c70325) (w 0xa3e1d783730c2e 0x1072018c0310139 0x21426942df8cc2 0x26604c843086fb))) (q (q (w 0x1a421d7c0390975 0x107615586390b5a 0xbf6055831905f9 0xf7a218c0010b35) (w 0xabc07e443d8786 0x110e16282c1055a 0x55604d81550141 0xb22121c243052d)) (q (w 0x8b40e842398472 0xb2602085fc852f 0x14641f283e90005 0x4e21580128007) (w 0x13ca16ec07d05b9 0xe001850f0246 0xe740d0864106bd 0x982091c3a10552)))))) (q (q (q (q (q (w 0x34c30e40338066 0xa4401342618072 0xf840a18398804f 0xc9c2bf8389053e) (w 0x191c1b98611062e 0x34c2704143877a 0xf1401b848d01fe 0x10ae0b981d50966)) (q (w 0x41c08486a7090d 0x15f41678197073e 0x11f4215846b0a9a 0xeec24b849107fe) (w 0x14040d480030af6 0x5cc2f886a28857 0x18c001446b82c2 0x11ac1ab821b00c7))) (q (q (w 0xeec29384970842 0xe2c2bd85010856 0x194c349442b87c2 0x138429385010af6) (w 0x10ac0f681fb0402 0x50c2c183e50a76 0x14ec1c085828857 0x10ac2bc83e907c6)) (q (w 0x33403785008857 0x15e421580f90966 0x10ae1c0858307c6 0xfa42c181430af1) (w 0x50e215853b07ca 0xd32068c11f01a1 0x5b410d442b85d2 0xd1c171416d83ae)))) (q (q (q (w 0x5fc0be40c5818a 0x160c218857682fb 0xa0c21784f082ff 0x102c1d083fc868f) (w 0xa18fc09b063e 0x426441a98352 0x42b843fd8996 0x12c430e442f8af6)) (q (w 0x33407c807d09fa 0xc841518563069e 0x3c41a7446b89ba 0xc84151846b0907) (w 0xb7e11f82de88d7 0xcaa235c46b03f6 0xba4334869f025a 0xb7a096c46b056a))) (q (q (w 0xb7e07b81fb0d2e 0xb3c24983a104c9 0x1a042b681c70776 0xb7c26381a90ac2) (w 0x2bc05b412d825a 0xca418c8008815f 0x9960a080ba816f 0x1960c380650331)) (q (w 0x8e20c3c5e709b1 0x68a11cc00908e2 0x66c28f819f02fa 0x12c10780c682fb) (w 0xc6018817c818f 0x2720bec31105b1 0x1a420cfc439081e 0x47403a81a10b46))))) (q (q (q (q (w 0x5dc0cd851f084e 0x7c40f982af020e 0x35c2a485db063e 0x29203ac30900f6) (w 0x3cc159805b0182 0x104c1898109010e 0x162423284270852 0x20c21a81a10232)) (q (w 0x1054141405b82ee 0xa0c0c8805a810f 0x36c16a405b82ee 0xd43028430814b) (w 0x3ce0ec80028183 0xa1a08cc1dd03a5 0x87c1a686730916 0x8f4053411d8422))) (q (q (w 0x19341c0850a814f 0x53e034814e82ef 0x171a0c8c2ed0599 0x1f413041d983aa) (w 0xd3c1248460841f 0x87c10380c30a0a 0x1254227820f09aa 0xba428082110776)) (q (w 0x17ac25385090a06 0x30c1a742b382ee 0xbdc27a81fb0cc2 0xa9c07c85050492) (w 0xba428083bb0566 0x13f40bb85030a12 0x5dc13185028187 0xace03d826084c7)))) (q (q (q (w 0x129c08e820f0a01 0x5dc28180c304c6 0x982107c50909fa 0x129c107840100e2) (w 0x1424061811d04c6 0x30e27e81770a06 0x13f401c80d301fd 0x51c143411d8a12)) (q (w 0x86c0a283a50752 0x8fc0fd860d0cc2 0x3e432e81d302de 0x6b20a2c1770a06) (w 0xfcc03f414782da 0x10ec2e0814703da 0x13d41dd84970926 0x3e432e82ff028a))) (q (q (w 0x13fc0e9811d094e 0x5dc28180c30a12 0xd3c05680c480ff 0x6b4151809304f6) (w 0x10f41d581d7050e 0x1234103855f00a2 0x1fc26a821f0402 0x74c0b781370422)) (q (w 0x30c27f80010a02 0x1fe0bb85030a12 0xa061c3d50005 0xa8c2e840c580d6) (w 0x197c1938404823b 0x1fc27b41458c56 0x142a0a3c3e500ff 0x5162848147028a))))))))) (q (q (q (q (q (q (q (q (w 0x51428183e900fd 0xe2c33a83dc80ff 0x1fe03f8508828b 0x9920a3c26b0429) (w 0xe9430b406b80d6 0x5de106843c82db 0xa0d6c1e30005 0x75c001410f821e)) (q (w 0x6660cc800283af 0xa0f1c3b70005 0x1b4001406780ce 0x83e1d9800280db) (w 0xa10ac3b90005 0x44400141838306 0x6c60c681b08223 0xa08ac18d0229))) (q (q (w 0x54c00141418282 0x76e0ed800282a7 0xa0aec15d0005 0x61400141f783ee) (w 0x87e0c68304830b 0x1a054c0a90005 0x1940014007831a 0xe035800280cb)) (q (w 0x65a035c1430b01 0xe4278418d820e 0x67e0cf81a084c7 0x99600680090799) (w 0x15aa135c38d0a89 0xc6400242878c52 0xb3e1f3859a859b 0x153a16ac0eb0d2d)))) (q (q (q (w 0x10ec23e819d073e 0x6620cec4970922 0xa3c13c83ad0036 0x78c0ef85c50c22) (w 0xd601a84308037 0x9e619083150a85 0x4320cec11f0339 0x12440ce847d03da)) (q (w 0x6761fe84d0821b 0x26a057c0af0175 0x170419840bb8b9e 0x2142c042d98b96) (w 0xc1609483e085bf 0x61e2a181870985 0xaa189c0d309c5 0x6a42a240298052))) (q (q (w 0xc7e08f85908057 0x312198c11b080d 0xe941d581910362 0x43e08781988323) (w 0xd360318393069d 0xb0e2da83a10585 0x4a168c1f105a1 0x149a009c453053a)) (q (w 0x11a214ec5250002 0x124a0e5c03b0396 0x56c1ee438d85b2 0x7dc02c81848727) (w 0x5bc0a6405780ae 0x4d4023812680b3 0x11e10680e70192 0xcbc0c883930005))))) (q (q (q (q (w 0xe3c17682388007 0x8a073c22102be 0x12011c04102e2 0x1740574135864a) (w 0x17609b81ad0082 0x2be26f800109d1 0x834064804b0049 0x66c05284bd0846)) (q (w 0x36c06a80cd0306 0x82c0ad83e0804b 0x169c173404b824e 0xb2414982910193) (w 0x137c150800109c2 0xc64194832504ca 0x69c01f84e9000a 0x5641b280cd0096))) (q (q (w 0x12e06a8183004a 0x3415080490bf9 0x1402083190652 0xfe41ef4041807e) (w 0x1040d381250046 0x60c0ac83650096 0x15ba011c025019a 0x15e402180010006)) (q (w 0xfdc023858b0216 0x138c106868306fe 0x60c01184cd096a 0x38c06f80cd0422) (w 0x39a001c0db01aa 0x8e106806702ae 0x8c0c28141021d 0x162c000856f042a)))) (q (q (q (w 0x6f40338183034a 0x12d427180930af2 0xf402b4023899a 0x22012c48f054e) (w 0x9433082d5087a 0xc011808f0112 0x37c07180d501b6 0x2ba012c20d019a)) (q (w 0x2da01ec4e1026a 0x17401f80050cc2 0x23404a84db00ce 0x8c0128365007a) (w 0x38c06a80db0006 0x132012c0cd01be 0xc8418a8301015a 0x31a01ec137033a))) (q (q (w 0x70a020c1390c1e 0x79c1068041007a 0x29425e80930112 0x36c0018023004a) (w 0x33406f80e301aa 0x11415182528007 0x9606a84e88047 0x12aa01ec0db09a1)) (q (w 0xbd413084c1026a 0xa74293852300fa 0xe0423740418a5e 0x11e042846e808b) (w 0xb1c23d83e90ab5 0x11bc112804508ae 0x115a022c04708e6 0x11e23783e90702)))))) (q (q (q (q (q (w 0x155c06d825d0021 0xb9c2eb80710716 0x9b41d88229044e 0x115c022826904ce) (w 0x11bc023847b0702 0x9a4133826d084a 0x11e10a8064808b 0x8e2024c4ef0069)) (q (w 0x7fc321404b80d2 0x15e15e827a809b 0x13a02ec3630bc1 0x5f401a404f8406) (w 0x19e1f1804480cb 0xae2034c1a908ad 0x156c1dd84970822 0x8a411382e7088e))) (q (q (w 0xf94022408980fe 0x29610881b0811f 0x7b40fc858908ed 0xd62057c08908e6) (w 0x2de0b78115072e 0x4141ac83950905 0x2dc10d81b7032e 0x10ec1ff80af076a)) (q (w 0x115c078822b044a 0xeea047c55b011e 0x23e2ad808f092e 0x104404e803b00fd) (w 0x136c03e83bb092e 0x111c0448473011e 0xdbc0b6408f8ab6 0xe6c082860d0796)))) (q (q (q (w 0xf4c141805f08ee 0x125c24983ff093a 0x71c1f284570776 0x23c17f83250022) (w 0x4602282250ab6 0x156c008806708f5 0x22400084728023 0x462ad801108a2)) (q (w 0x4402283e500d1 0xbcc0d140458ab6 0x11dc0f7847880cf 0x11cc03f8447008a) (w 0x8540cc40458112 0x160412482dc80d3 0xe14182408f8ad6 0x2be124807d0c06))) (q (q (w 0x45202ac0b900a9 0xd6413e8149002e 0x2de1518375002f 0x7600e80210139) (w 0xcea010c655043d 0x11240c040b98376 0x36e03883f4818f 0xd9a071c13b0999)) (q (w 0x5442ff40e78516 0xd7400e83550aca 0x1fc08b810706be 0x65c0ba839f034e) (w 0x16142c385510326 0xb4266401d83f6 0x3c60db801c805b 0x24c27186890059))))) (q (q (q (q (w 0xffc23e80f100e2 0x125c24884110842 0xb60d481fb0776 0x1332049c1d703a5) (w 0xffc04983d30232 0xb429483bb092e 0x33404d402d8b1a 0xe140f681cd0436)) (q (w 0x104421d80d10346 0x24e08f83bb092e 0xf7c08683ab06d9 0x1c403d84e30402) (w 0x16141dd807f0126 0x3c632c81268127 0xffc2ab80db0505 0x183206dc3bb092e))) (q (q (w 0x4560fd810f8666 0x454271807106f5 0x13340288499096a 0xeec24b841101b6) (w 0x7ec0d4807f01e2 0x12d41a1831281b7 0x33410d817302de 0x1fc0fd806f01e3)) (q (w 0x10840e3801c80df 0x1044248847d07fe 0x12d208ac3bb092e 0x454266849900de) (w 0x6a407880db012a 0xb4049852903f6 0x13c0ec402d8b1a 0x1f42718131040e)))) (q (q (q (w 0x126425a80370c3a 0x6a40fd8115099a 0x6d4266403780fe 0x62406980d909c6) (w 0x7540b784b507f2 0x33410d817302d2 0x1c42ab404f83f6 0xde027803700df)) (q (w 0x47c068843b00cd 0x20c1dd807f092e 0xde2c280370a52 0xeec17b82490ac9) (w 0x18e42b2404f8b0a 0xa0c00e83a100e2 0xdc0db81dd099a 0x125c1ff84210822))) (q (q (w 0xeec248847d08ca 0x6a42bc81d30b0a 0xb42bc804f0a52 0x14a200ec3810b1a) (w 0x3542ab807b03b6 0xb62c6815d09c6 0xf440a982770289 0x83c1de83790c42)) (q (w 0xb6016853c806f 0x197c161831b0add 0x170422e852905b6 0x125c249843b07fe) (w 0x10cc0f685850776 0x1704161404f8496 0x125c24983ff00cf 0x42c1d3856f0776))))))) (q (q (q (q (q (q (w 0x42c071862b009e 0xef429e802d009e 0xf9403f858d0c56 0x92a00ec01d0a7a) (w 0xdc0a985430716 0xeea016c1df0c56 0x24e29c804f871a 0x197c0db82ff0636)) (q (w 0x35633b802d03be 0x3542a183a70125 0x18ac32f81b705fe 0xfa433b802d03be) (w 0x7ec24c402d803a 0xd1420185310976 0x104402884eb01ae 0x154c03f83bb092e))) (q (q (w 0x46400e802d07c6 0x24e00e802d0aa6 0x15b403f80dd08e9 0xb41f1809309a6) (w 0x47c2ec401d803a 0x124423e84970876 0x340078088805b 0x197c19383170012)) (q (w 0x2140a1801d0c56 0x110c1ce801e810b 0x170423e809d0582 0x125c24984910822) (w 0x111200fc03b0776 0xcfc16383230936 0x37c1ad408985d2 0x8cc25d82bb0072)))) (q (q (q (w 0x24e14a82a3054e 0xd3c066847500fd 0xf942b680d5803a 0xa7c04940db810a) (w 0xf942b683bb01b6 0x61a049c085003a 0x34c14f85430576 0x12b401c82630142)) (q (w 0x104406a82a3054e 0x14dc00e83bb092e 0xbc00a40938126 0x84c0c780ff08ea) (w 0x13c2ee82c507d6 0x124c2e0849707fe 0x48c16040158776 0x170424b843b023e))) (q (q (w 0xeec248847d0926 0x14c400180fe805f 0xf9403f803b005e 0x164c2b68015010a) (w 0xbfc04283e502ce 0x19a433f40158126 0x1abc13f801e805f 0x13e00e854105fe)) (q (w 0xe7414282450c4d 0x13c2618607003e 0x151c2a082ff00fe 0x11f424985c1010a) (w 0xeec24a844f0922 0x5429c85370a7e 0xf9414040158126 0x56042801502fe))))) (q (q (q (q (w 0x122c20080cd00dd 0x5417482b5005e 0x1864063401f803a 0x33431381d102aa) (w 0x92400e834f00fe 0xa9c1d7825e809f 0x62c1be406f852a 0x189c0e8832504e2)) (q (w 0x1bc03f804f0076 0x125c24a8411089e 0x5415f801d0776 0x7c0a182490aba) (w 0x1be04283e50b26 0x1112049c1790775 0x83430f816d0cc2 0x1bc2b640c782ee))) (q (q (w 0x12b2037c08507ca 0xa54153825f0072 0x1254208844f009e 0xafc00e83bb092e) (w 0x50c1248533002a 0x1bc29b853f003e 0x356049851c809f 0x130c10682f509b1)) (q (w 0x13c13c83250cc2 0x14fc06a8015003a 0x1bc00f81430a6e 0x344320810c802b) (w 0xc603d8030803f 0xe0c089823b02d9 0x3c0068010809f 0x3dc34b406f8012)))) (q (q (q (w 0xf7c1d5801e81ab 0x133a00fc3e1070a 0xeea06dc59307a6 0xf0c12b8223003e) (w 0xd6a071c66107be 0xaec255829501a6 0xdaa078c2cd043a 0x33c23a40ff853e)) (q (w 0x88c07884c10217 0x148c290803b0776 0x38c094816f01fe 0x3c600e807f002a) (w 0x9041c280710191 0x47c086802d0346 0x1392016c4970876 0x1044016858f0062))) (q (q (w 0x4f41dd84970876 0x3c40f681290402 0xc603f801501c6 0x33406785210435) (w 0x74c23a816f03ae 0x1fc1ab85230982 0x7400a803101aa 0x18c18384748193)) (q (w 0x7c1e2856703aa 0x541dd865907be 0x159c08584ce803f 0x7b4100802d09ca) (w 0x35406483bb003e 0xd5c00e807f0062 0x24c2b0401f802a 0x50c217829d0002)))))) (q (q (q (q (q (w 0x3dc2444001803e 0x16240208520805b 0x741dd84970876 0x540f6801f0286) (w 0x12dc01c86a08063 0x130201cc56709ca 0xbc410e801304c6 0x106296851f067a)) (q (w 0x120c1d4845907ad 0x1040378321016e 0x9c41da82950392 0x9240e8825f045a) (w 0xafc291852b0076 0x11f423284970822 0xeec24a844f0922 0x1fc0a180150002))) (q (q (w 0x1392020c01f003a 0x36c02d822103e2 0x16242c9858f0ace 0xffc21d80850782) (w 0x18e1dd8491092e 0x159c27282d100b5 0x20c23385930b1e 0x1bc19082a30906)) (q (w 0x10ec1ff804100c6 0x19841dd84970922 0x50c0008015010a 0xc403f801d003e) (w 0x10618a80788063 0x11641bd81eb0025 0x88c190848309ae 0x9c414a81c90082)))) (q (q (q (w 0x11f422781d10c4e 0x124424a841108ca 0x14ac1dd8249092e 0x147c19e852d0a46) (w 0x1fc00e8001057e 0x4e00f8143002a 0x10604184ed01a1 0x19641f080cd0699)) (q (w 0x95c01d83150c3a 0x7433080410ace 0x86a02dc0150106 0x33c0b984cf01e6) (w 0xacc30e84b7019a 0x1042b384e50076 0x16c19082a30906 0x433080130106))) (q (q (w 0x54018807f003a 0xf1a018c01f0286 0xc541a74041823e 0x133c06a825680b7) (w 0x3e415382b700b6 0x159c27280390076 0x4c04184190082 0x4a4100816f01fe)) (q (w 0x50c03f803103da 0x5400e8001003e 0x3400480448003 0xa41734009801e) (w 0x9cc0278011012a 0x183402b83ab075a 0x8fc0fd86610012 0x1c408b810e801b))))) (q (q (q (q (w 0xe641c2860306c2 0x924248847d06ea 0x340a1842f0776 0x198400482a3025a) (w 0x54000823f03f6 0x5bc139400f803a 0x3e00a8001001e 0xe941908237016d)) (q (w 0x6a430680118752 0x8fc0fd86610012 0x5400081a9001e 0x19cc0044001803a) (w 0x3e174848b0856 0xe8415881950ca1 0x191417040138b3a 0xf7c1f083ab0ce2))) (q (q (w 0x198421e8008802b 0xf0c15d82fc803b 0xdc1258008803f 0xabc09040318c56) (w 0xc41c58152806f 0x3fc00440318cee 0x5c407a82cd0d2e 0xec12180128073)) (q (w 0x3600681a88027 0x944065800b0159 0x29a005c0270412 0x1440054027876a) (w 0xf0c0e981370836 0xf841c480150c1a 0x1ec12d400b83f6 0x15e33e82ce8083)))) (q (q (q (w 0xbfc031c49b005d 0x162c2ba82e9056a 0xb54004406f80ae 0x162c00f80eb045e) (w 0x7200fc2ff00ae 0x8b40f682730046 0x19ac26282170a5e 0x59432f859b0382)) (q (w 0x103c220840b0b96 0x15ac00284b905f2 0x1bc00f802500fe 0x7e02b858b05fe) (w 0x166c20585cb00cd 0xba42ba8311050e 0x134401e80570b16 0x126c0044023803e))) (q (q (w 0x18a033c11d067e 0x166c1888575056a 0x7c268802300ce 0x1fc17f80570b16) (w 0x8601082ca803f 0x126c15181470011 0x7140c640238692 0xbfc331854480af)) (q (w 0x39c1734063803e 0xefc11e8445079e 0xdcc02986470202 0x102c2e582b505fe) (w 0x15142b5803b0142 0x18c26880dd003e 0x18e03f83570b16 0xc2c26881e1025d)))))))) (q (q (q (q (q (q (q (w 0x15142c580630aea 0x10c02a4063803e 0x105a021c0e9054a 0x183431783ad0052) (w 0x53c1ab81fb0122 0xc34268801f0a8a 0x18c2cd83090aea 0xca014c2ff0b16)) (q (w 0x1c17240338462 0xed415a82cb0042 0x15d4174849b05d2 0x166c17f84d10622) (w 0xa400f85450702 0x2ac12c8356800f 0x58c03985ee8043 0x91405f84550236))) (q (q (w 0x15c05c803304be 0x102c20685cb089a 0x8427480d3050e 0xa5414f84b9084a) (w 0xbfc06a85a9000a 0xc0c01d85590b2a 0x3dc0078575061e 0x1fc1c0859b000e)) (q (w 0xa400f85450ad6 0xab412640058b22 0xc740044007855e 0xcb42de401f865e) (w 0x18c432f40218c56 0xa61f3859b0c56 0x6dc1d083fb051d 0xbec16c82c1045a)))) (q (q (q (w 0x172c00280210aea 0xec050840b0b82 0x91c1f6402181ba 0x1a9c242805d06be) (w 0x13a42c883710146 0xf2c15a800b04ea 0x5ec08485750a5e 0x2cc05a839b073e)) (q (w 0xa0c02f82d907b2 0x40c010859b038e 0x7f42e5849d08fa 0xec050840b0812) (w 0x15642ca80050ad6 0x162c03f854501ba 0x5a005c0a509a2 0x11140048391065e))) (q (q (w 0xf841d483c30712 0xddc1ab81fb0c1a 0x15141da800b03a6 0xeac07382e0802f) (w 0x14c2e286110c62 0x52010c1e106e6 0x8c403a852f03f6 0x14427480d70942)) (q (w 0x15d417780210b36 0x16540028545002e 0x15ac01d858b0016 0x2c2c5802900fe) (w 0x71c04c83d88017 0x15140068356802f 0xba41928022801b 0xb6420540218016))))) (q (q (q (q (w 0x2a014c575050e 0x5c407f40338112 0x14bc106803f01f6 0xc840d98017003a) (w 0x1004011800f00e2 0xa417480330b36 0x14268803d037e 0xec00682110016)) (q (w 0x2a007c56b00fe 0x12e200bc00f0cde 0x37c14481c30072 0x7040108029004a) (w 0x1fc00780170b36 0x16006800b000a 0xb02005c44b0589 0x10242e0847d0c02))) (q (q (w 0x128405082550816 0xb040038626801b 0x102c20685c1089a 0x284006803b0016) (w 0xd442c040078076 0x79403f400b800a 0x10241d086a8801b 0x84413580bb001f)) (q (w 0x142c0807d0382 0x8600282de802f 0x272011c29f070d 0x1fc01d8087001e) (w 0x3e002856b0b02 0x1fa014c1b303cd 0x15ac002858103de 0xfbc1a0800c8067)))) (q (q (q (w 0x142c0824901ba 0xa8c241400d8ad6 0x134201fc2070366 0xfc2c5800d00a2) (w 0xcc2978177084a 0x362a28591040e 0x15d403f841d0b21 0x142b58581001a)) (q (w 0x73c1968100801b 0x12e40e880ed045a 0xa6c2e5844d06e6 0x4ac205840d052a) (w 0x39426880dd0142 0x34041852f03f2 0x142c082490a8a 0x15ac2c8807f0076))) (q (q (w 0x11340a580128067 0x10341f885cb08ca 0x42414c840b0812 0x3740b5812b0142) (w 0x4e01d8249038e 0x12e414d80e10255 0x12c212855b0086 0x184103843d003e)) (q (w 0x16542ac801309a2 0x92419e82ed03f2 0x15ac01d80050b02 0x1fc019859b0b22) (w 0x20c29780770102 0x142a28581001a 0x41c23e843e8027 0x5ac204839f0212)))))) (q (q (q (q (q (w 0xec06c8263068e 0x3bc014401f838e 0x1564268801f0972 0x9241c0859b0b2a) (w 0x15ac00285810b22 0xa606a8336803f 0x1fc00f83250046 0x2f4009858b0b76)) (q (w 0x20c29781f900e2 0x15140028581001a 0x3f40e8807e8027 0x11342ce824f066a) (w 0x12422d845f08ca 0xaac03b80810b2a 0xd7a00fc0050b02 0xe7c23f83ff0662))) (q (q (w 0x30416b82d908c6 0xd415581c70622 0x8c01484d08047 0x162c2dd828d00fe) (w 0x15642c88249003e 0x1c42b580bd0b2a 0x20c29781f90102 0x15d42a28581001a)) (q (w 0x36002801305d6 0x13a406b807d0135 0x10440028581001a 0xce42c8808f08da) (w 0x142c0800d09d2 0x1094008804c8027 0x7ec11f822f005a 0x15ac20e8575064a)))) (q (q (q (w 0x164400784d101ee 0x1fc1c0859b06ae 0x160400684e900fa 0x4c2c58545000a) (w 0x2bc204837a801f 0x3c0b9816f0972 0x13a403e85450b22 0x15ac0028581001a)) (q (w 0x84167400d80fe 0x1642007c58b001a 0xe8c2974011802e 0x2c0e080050b02) (w 0xb5400e4013801a 0x1a941754017841a 0x7e15380eb0cce 0x1644010c29702d9))) (q (q (w 0x9cc30f844d06ee 0x284082852f081a 0x134401e81ab0746 0x2c0e080050b02) (w 0x15ac03f803b001a 0x7c1b480128047 0x340028023002e 0x442b54005801e)) (q (w 0x34002802509d2 0x22002c0010016 0x2e245867300b6 0x166a006c0050061) (w 0x1b4013400f8002 0x36006800e8023 0x1a2007c1ef0b21 0x42009c175020a))))) (q (q (q (q (w 0xf9c0064011800a 0x30c011c58b003f 0x11a2012c0050002 0x10d420f81a10026) (w 0x1408f8409081a 0x13a403d80d7013e 0x162c062803b00a2 0x1426880f30186)) (q (w 0x1fc01285450b22 0x4e00084d10ad6 0x2422283a90151 0x81c2468343087a) (w 0x8d2004c0050402 0x153c1ae8133048a 0x684234839f027e 0x7c421a847d083e))) (q (q (w 0x17bc204840d03e6 0x13a403d80410c7a 0x341f385450012 0x4c06e803b0b2a) (w 0x1fc000856b023e 0x2600085810b22 0x4140238219035d 0x68c21b841f08d2)) (q (w 0x66c005866103da 0x25c2168005023e 0xbc19580710116 0x1fc0cd84010cd2) (w 0xba400882b50ad6 0x42c080090b16 0x1fc00780010b22 0x112004c0010ad6)))) (q (q (q (w 0x1004008808d012a 0x14bc2c0802305d2 0x14bc01580010012 0x2e00280090002) (w 0x10341eb844d0041 0x92403e81f50812 0x4406384e88023 0x1fc139811106ee)) (q (w 0x14bc2c8856b0016 0xac00280010012 0x1400080090a5e 0x2e018859a8013) (w 0x35c25c826f09d1 0x7b400a401181c2 0x144274807b0c7a 0x15ac01d80f30022))) (q (q (w 0x3c2c04011800a 0xc7c2b582ef0022 0xcf403f801f0a8a 0x3e000852f0012) (w 0x2e1f380050015 0x41403f81cb0b21 0x4600280090036 0xaa40cf807105c5)) (q (w 0x16042e086070742 0xec18f80650816 0x442cd807f050e 0x2c2a2856b05de) (w 0xcf400784d101ba 0x429780090aea 0x3e00085748017 0x75a008c0050351))))))) (q (q (q (q (w 0x140f14013800a 0x6e0028182802b 0xa00fc0050221 0x42c54003800a) (w 0x8440d740058016 0xe1424086928017 0xd4c1ef83db03da 0x64274835902da)) (q (w 0x4c02c85910abe 0x74c00f816f06ee 0x1fc0008545063e 0x2c0028009002a) (w 0x14000852e800b 0x2e004800e800b 0x1a009c0010045 0xe6426883850622))) (q (q (w 0x59425c82a70072 0xb4c058800302c2 0x9cc1bb800d0336 0x16442b580130016) (w 0x1e03f80050002 0x6e416081e9006d 0x11042ff82170792 0x103420785c1083e)) (q (w 0x15ac00382870816 0x66c16980b10006 0x1fc2c88559001a 0x40028273027a) (w 0x2440d3400d8016 0xf7c2ff804f022e 0x10340f6841f003a 0x15ac0038287001a)))) (q (q (w 0xc03f801b04e6 0x1ac003c001000a 0x15ac1a58204801b 0xaac000859100fa) (w 0x1c004800f00d6 0x1044143400780fe 0x5c26880c108c6 0x2c00084e90026)) (w 0x1c002800300fe 0x442a24003801a 0x180050002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2611505 : (runProg 5 (evenMask 217) (s2611505,get4 s2611505 0) p2611505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611505 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z1589 127),Z3341,(R u1 Z3 1)⟩,⟨(R u12 Z521 12),(R u37 Z1959 37),Z3789,(R u12 Z521 12)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2330,(R Z4024 u84 84),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1256,(R u114 Z2797 114),(R Z4130 u124 124),Z1256⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1677 1) 37),Z3515,(R u1 Z103 1)⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z2046,Z3881,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,⟨Z946,Z2366,Z4052,Z946⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z2928 57),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z287,Z1765,Z3618,Z287⟩,⟨Z740,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3945,Z740⟩,⟨(R u21 Z1078 21),(R u64 Z2443 64),Z4073,(R u21 Z1078 21)⟩,⟨Z1513,(R u121 Z3138 121),Z1513,Z1513⟩⟩,⟨⟨Z455,(R (R Z1844 u44 44) u52 52),Z3713,Z455⟩,⟨(R u12 Z795 12),(R (R Z2217 u111 111) u123 123),Z3971,(R u12 Z795 12)⟩,⟨Z1182,(R (R Z2619 u52 52) u59 59),(R Z4103 u100 100),Z1182⟩,⟨Z1542,(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1596,Z3432,(R u65 Z23 65)⟩,⟨Z550,(R u37 Z1972 37),Z3823,Z550⟩,⟨Z897,Z2341,(R (R Z4031 u84 84) u124 124),Z897⟩,⟨(R u121 Z1274 121),(R u127 (R u120 Z2840 120) 127),Z4136,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1703 65) 101),Z3524,(R u65 Z129 65)⟩,⟨Z647,Z2064,Z3901,Z647⟩,⟨(R (R Z1013 u28 28) u52 52),Z2370,Z4056,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u92 Z1421 92),(R u121 Z2939 121),(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩,⟨⟨Z333,Z1773,Z3641,Z333⟩,⟨(R Z775 u111 111),Z2165,Z3950,(R Z775 u111 111)⟩,⟨(R u85 Z1108 85),(R (R Z2482 u111 111) u128 128),(R Z4080 u100 100),(R u85 Z1108 85)⟩,⟨Z1524,(R u64 Z3174 64),Z1524,Z1524⟩⟩,⟨⟨Z503,(R u101 Z1894 101),Z3721,Z503⟩,⟨Z806,Z2250,(R Z3978 u124 124),Z806⟩,⟨(R u120 Z1217 120),(R u37 (R u21 Z2720 21) 37),(R Z4108 u100 100),(R u120 Z1217 120)⟩,⟨Z1546,(R u64 Z3283 64),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1606,Z3439,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z556,(R u101 Z1997 101),Z3858,Z556⟩,⟨(R u114 Z927 114),Z2348,Z4037,(R u114 Z927 114)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u120 (R u116 Z2891 116) 120),(R (R Z4151 u115 115) u124 124),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z155 12),Z1727,Z3569,(R u12 Z155 12)⟩,⟨Z687,(R u57 Z2076 57),(R Z3906 u100 100),Z687⟩,⟨(R u21 Z1057 21),Z2374,Z4063,(R u21 Z1057 21)⟩,⟨(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u124 124),(R u121 Z2978 121),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u124 124)⟩⟩,⟨⟨Z376,(R (R Z1814 u100 100) u115 115),Z3661,Z376⟩,⟨Z781,Z2169,(R Z3958 u124 124),Z781⟩,⟨(R u21 Z1133 21),(R (R Z2486 u111 111) u128 128),Z4085,(R u21 Z1133 21)⟩,⟨Z1532,(R Z3205 u128 128),Z1532,Z1532⟩⟩,⟨⟨Z512,(R u37 Z1906 37),Z3749,Z512⟩,⟨Z813,Z2276,(R Z4011 u124 124),Z813⟩,⟨(R u120 Z1224 120),(R (R Z2776 u50 50) u56 56),(R Z4117 u115 115),(R u120 Z1224 120)⟩,⟨Z1565,Z3321,Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1644 92),Z3491,(R u65 Z68 65)⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z2022,Z3866,(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,⟨Z941,Z2359,(R Z4047 u124 124),Z941⟩,⟨Z1339,(R (R u120 Z2909 120) u128 128),Z4158,Z1339⟩⟩,⟨⟨(R u12 Z159 12),Z1756,Z3578,(R u12 Z159 12)⟩,⟨Z721,(R u121 Z2100 121),(R Z3915 u124 124),Z721⟩,⟨(R u85 Z1066 85),Z2389,Z4068,(R u85 Z1066 85)⟩,⟨Z1504,(R u121 Z2982 121),Z1504,Z1504⟩⟩,⟨⟨Z405,Z1831,Z3689,Z405⟩,⟨(R u12 Z788 12),(R (R Z2193 u44 44) u59 59),Z3966,(R u12 Z788 12)⟩,⟨(R u85 Z1167 85),(R u114 Z2592 114),(R Z4097 u124 124),(R u85 Z1167 85)⟩,⟨Z1538,(R Z3210 u128 128),Z1538,Z1538⟩⟩,⟨⟨(R u12 Z517 12),(R u101 Z1936 101),Z3773,(R u12 Z517 12)⟩,⟨Z823,(R u37 Z2291 37),(R Z4020 u84 84),Z823⟩,⟨(R u57 Z1242 57),(R u120 Z2793 120),Z4124,(R u57 Z1242 57)⟩,⟨Z1585,Z3327,Z1585,Z1585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1591,Z3372,(R u1 Z7 1)⟩,⟨(R u12 Z522 12),(R u37 Z1960 37),Z3792,(R u12 Z522 12)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2335,(R Z4025 u84 84),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 Z1265 121),(R u114 Z2798 114),Z4131,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1678 1) 37),Z3517,(R u65 Z117 65)⟩,⟨Z622,(R u120 Z2051 120),Z3896,Z622⟩,⟨Z962,Z2367,(R Z4053 u100 100),Z962⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z288,Z1770,Z3620,Z288⟩,⟨Z771,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3946,Z771⟩,⟨(R u85 Z1104 85),(R u64 Z2451 64),Z4074,(R u85 Z1104 85)⟩,⟨Z1517,(R u127 (R u121 Z3143 121) 127),Z1517,Z1517⟩⟩,⟨⟨Z492,(R u37 Z1885 37),Z3715,Z492⟩,⟨(R u12 Z796 12),(R (R Z2219 u111 111) u123 123),Z3972,(R u12 Z796 12)⟩,⟨Z1188,(R u37 (R u21 Z2710 21) 37),(R Z4104 u100 100),Z1188⟩,⟨Z1543,(R u64 Z3276 64),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z1597 127),Z3433,(R u65 Z25 65)⟩,⟨Z551,(R u101 Z1985 101),Z3830,Z551⟩,⟨(R Z906 u50 50),Z2342,(R Z4032 u84 84),(R Z906 u50 50)⟩,⟨(R u121 Z1277 121),(R u127 (R u120 Z2841 120) 127),(R Z4138 u124 124),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1704 65) 101),Z3559,(R u65 Z130 65)⟩,⟨Z648,(R u57 Z2067 57),Z3902,Z648⟩,⟨(R (R Z1014 u28 28) u52 52),Z2371,(R Z4058 u115 115),(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R u92 (R Z1442 u84 84) 92) u124 124),(R u121 Z2940 121),(R (R u92 (R Z1442 u84 84) 92) u124 124),(R (R u92 (R Z1442 u84 84) 92) u124 124)⟩⟩,⟨⟨Z334,Z1774,Z3653,Z334⟩,⟨(R Z776 u111 111),Z2166,Z3951,(R Z776 u111 111)⟩,⟨(R u85 Z1111 85),(R Z2483 u111 111),Z4082,(R u85 Z1111 85)⟩,⟨Z1527,(R Z3183 u58 58),Z1527,Z1527⟩⟩,⟨⟨Z504,(R u101 Z1895 101),Z3722,Z504⟩,⟨Z807,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3979,Z807⟩,⟨(R u120 Z1218 120),(R u101 (R u85 Z2742 85) 101),(R (R Z4111 u100 100) u124 124),(R u120 Z1218 120)⟩,⟨Z1547,Z3317,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z1622 64),Z3447,(R u1 Z39 1)⟩,⟨Z557,(R u101 Z2000 101),Z3859,Z557⟩,⟨(R u114 Z928 114),Z2353,(R Z4038 u100 100),(R u114 Z928 114)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R u120 Z2895 120),(R Z4152 u115 115),(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z156 12),(R Z1735 u50 50),Z3570,(R u12 Z156 12)⟩,⟨(R Z694 u10 10),(R u57 Z2080 57),Z3908,(R Z694 u10 10)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2375,Z4065,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1475 85),(R u121 Z2979 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z400,(R (R Z1815 u100 100) u115 115),Z3665,Z400⟩,⟨(R u12 Z782 12),Z2170,Z3959,(R u12 Z782 12)⟩,⟨(R u21 Z1141 21),Z2488,Z4086,(R u21 Z1141 21)⟩,⟨Z1533,(R Z3206 u128 128),Z1533,Z1533⟩⟩,⟨⟨(R u12 Z513 12),(R u37 Z1910 37),Z3756,(R u12 Z513 12)⟩,⟨Z817,(R u37 Z2278 37),(R Z4017 u84 84),Z817⟩,⟨(R u120 Z1228 120),(R u120 (R u114 Z2790 114) 120),Z4119,(R u120 Z1228 120)⟩,⟨Z1570,Z3322,Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1656 u128 128),Z3495,(R u65 Z70 65)⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z2029,Z3868,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,⟨Z943,Z2361,Z4048,Z943⟩,⟨Z1341,(R u57 Z2925 57),(R Z4165 u124 124),Z1341⟩⟩,⟨⟨(R u12 Z161 12),(R u114 Z1757 114),Z3579,(R u12 Z161 12)⟩,⟨Z723,(R u121 Z2102 121),Z3916,Z723⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2395,Z4069,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1507,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z1507,Z1507⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z1839 u44 44) u52 52),Z3707,(R Z429 u10 10)⟩,⟨(R u12 Z789 12),(R (R Z2194 u44 44) u59 59),Z3968,(R u12 Z789 12)⟩,⟨(R u85 Z1168 85),(R (R Z2615 u52 52) u59 59),(R Z4098 u124 124),(R u85 Z1168 85)⟩,⟨Z1539,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z1539,Z1539⟩⟩,⟨⟨(R u12 Z518 12),(R u101 Z1938 101),Z3774,(R u12 Z518 12)⟩,⟨(R Z824 u76 76),(R u101 Z2311 101),(R Z4021 u84 84),(R Z824 u76 76)⟩,⟨(R u57 Z1245 57),(R u120 Z2794 120),(R Z4126 u115 115),(R u57 Z1245 57)⟩,⟨(R u127 Z1586 127),Z3328,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u127 Z1592 127),Z3399,(R (R u1 Z18 1) u5 5)⟩,⟨Z531,(R u37 Z1961 37),Z3810,Z531⟩,⟨Z883,Z2336,(R (R Z4027 u84 84) u115 115),Z883⟩,⟨(R u121 Z1268 121),Z2806,(R Z4134 u115 115),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1692 65) 101),Z3519,(R u65 Z126 65)⟩,⟨(R Z642 u5 5),(R u120 Z2053 120),Z3897,(R Z642 u5 5)⟩,⟨Z979,Z2368,Z4054,Z979⟩,⟨(R u92 Z1375 92),(R u121 Z2931 121),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨Z293,Z1771,Z3632,Z293⟩,⟨(R Z773 u111 111),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3948,(R Z773 u111 111)⟩,⟨(R u85 Z1106 85),(R Z2457 u44 44),(R Z4076 u124 124),(R u85 Z1106 85)⟩,⟨Z1518,(R u127 (R u121 Z3144 121) 127),Z1518,Z1518⟩⟩,⟨⟨Z495,(R u37 (R Z1888 u5 5) 37),Z3716,Z495⟩,⟨Z801,(R (R Z2221 u111 111) u123 123),(R Z3974 u115 115),Z801⟩,⟨Z1199,(R u37 (R u21 Z2716 21) 37),(R Z4105 u100 100),Z1199⟩,⟨Z1544,(R u64 Z3277 64),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z1598 127),Z3436,(R u65 Z27 65)⟩,⟨Z554,(R u101 Z1988 101),Z3833,Z554⟩,⟨(R Z908 u50 50),Z2345,Z4034,(R Z908 u50 50)⟩,⟨Z1288,(R u120 Z2842 120),Z4139,Z1288⟩⟩,⟨⟨(R u12 Z149 12),Z1712,Z3560,(R u12 Z149 12)⟩,⟨(R Z669 u69 69),(R u57 Z2070 57),Z3903,(R Z669 u69 69)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2372,Z4059,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R u92 (R (R Z1444 u76 76) u84 84) 92) u124 124),(R u121 Z2941 121),(R (R u92 (R (R Z1444 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1444 u76 76) u84 84) 92) u124 124)⟩⟩,⟨⟨Z335,Z1775,Z3656,Z335⟩,⟨Z777,Z2167,Z3952,Z777⟩,⟨Z1128,(R (R Z2484 u111 111) u128 128),Z4083,Z1128⟩,⟨Z1529,Z3194,Z1529,Z1529⟩⟩,⟨⟨Z505,(R u101 Z1898 101),Z3724,Z505⟩,⟨Z811,(R (R (R Z2274 u76 76) u100 100) u124 124),(R Z3981 u84 84),Z811⟩,⟨Z1222,(R u101 (R u85 Z2746 85) 101),(R Z4112 u100 100),Z1222⟩,⟨Z1553,Z3318,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z1626 64),Z3452,(R u1 Z45 1)⟩,⟨Z558,Z2011,Z3863,Z558⟩,⟨(R (R Z930 u81 81) u84 84),Z2356,Z4041,(R (R Z930 u81 81) u84 84)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 (R u116 Z2897 116) 120),(R Z4156 u124 124),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩,⟨⟨Z157,(R Z1737 u50 50),Z3572,Z157⟩,⟨(R Z697 u10 10),(R u121 Z2093 121),Z3909,(R Z697 u10 10)⟩,⟨(R u85 Z1060 85),Z2383,Z4066,(R u85 Z1060 85)⟩,⟨Z1496,(R u121 (R u114 Z2980 114) 121),Z1496,Z1496⟩⟩,⟨⟨Z403,Z1819,Z3668,Z403⟩,⟨(R u12 Z783 12),Z2188,(R Z3963 u84 84),(R u12 Z783 12)⟩,⟨(R u85 Z1157 85),(R Z2511 u50 50),(R Z4089 u115 115),(R u85 Z1157 85)⟩,⟨Z1536,(R Z3207 u128 128),Z1536,Z1536⟩⟩,⟨⟨(R u12 Z515 12),(R u37 Z1915 37),Z3758,(R u12 Z515 12)⟩,⟨Z818,(R u37 Z2284 37),(R Z4018 u84 84),Z818⟩,⟨Z1235,(R u120 (R u114 Z2791 114) 120),(R Z4121 u124 124),Z1235⟩,⟨Z1582,Z3323,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1666 1) 37),Z3500,(R u1 Z92 1)⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z2035 u56 56),Z3874,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,⟨Z944,Z2362,Z4050,Z944⟩,⟨(R (R Z1363 u28 28) u59 59),(R u57 Z2926 57),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u114 Z1758 114),Z3598,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z724,(R u121 Z2106 121),Z3940,Z724⟩,⟨Z1076,Z2435,Z4070,Z1076⟩,⟨Z1511,(R u127 (R u121 Z3132 121) 127),Z1511,Z1511⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1842 u44 44) u52 52),Z3708,(R u65 Z434 65)⟩,⟨(R u12 Z790 12),(R (R Z2195 u44 44) u59 59),(R Z3969 u100 100),(R u12 Z790 12)⟩,⟨(R u85 Z1170 85),(R (R Z2616 u52 52) u59 59),Z4099,(R u85 Z1170 85)⟩,⟨Z1540,(R (R u127 (R Z3259 u123 123) 127) u128 128),Z1540,Z1540⟩⟩,⟨⟨(R u12 Z519 12),Z1957,Z3784,(R u12 Z519 12)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2325 u111 111),(R (R Z4022 u84 84) u100 100),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1248 57),(R u120 Z2795 120),Z4127,(R u57 Z1248 57)⟩,⟨Z1587,Z3331,Z1587,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z1595 127),Z3401,(R u65 Z19 65)⟩,⟨Z532,(R u37 Z1969 37),Z3820,Z532⟩,⟨Z894,Z2340,(R Z4028 u84 84),Z894⟩,⟨(R u121 Z1271 121),(R (R Z2830 u56 56) u63 63),Z4135,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1698 65) 101),Z3521,(R u65 Z127 65)⟩,⟨Z645,(R u120 Z2057 120),(R Z3900 u84 84),Z645⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2369,Z4055,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R Z1393 u123 123),(R u121 Z2933 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z331,Z1772,Z3635,Z331⟩,⟨(R Z774 u111 111),Z2164,(R Z3949 u100 100),(R Z774 u111 111)⟩,⟨(R u85 Z1107 85),Z2474,Z4077,(R u85 Z1107 85)⟩,⟨Z1519,Z3158,Z1519,Z1519⟩⟩,⟨⟨Z502,(R u101 Z1890 101),Z3718,Z502⟩,⟨Z805,(R (R Z2222 u111 111) u123 123),Z3975,Z805⟩,⟨Z1216,(R u37 (R u21 Z2719 21) 37),(R (R Z4107 u100 100) u115 115),Z1216⟩,⟨Z1545,(R u64 Z3280 64),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z1599 127),Z3437,(R u65 Z32 65)⟩,⟨Z555,(R u101 Z1996 101),Z3854,Z555⟩,⟨Z926,Z2346,Z4035,Z926⟩,⟨Z1293,(R u127 Z2852 127),(R Z4148 u115 115),Z1293⟩⟩,⟨⟨(R u12 Z150 12),Z1723,Z3564,(R u12 Z150 12)⟩,⟨(R Z670 u69 69),(R u57 Z2074 57),Z3905,(R Z670 u69 69)⟩,⟨(R u21 Z1046 21),Z2373,(R Z4062 u124 124),(R u21 Z1046 21)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u124 124),(R u121 (R u114 Z2977 114) 121),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u124 124)⟩⟩,⟨⟨(R Z349 u69 69),Z1782,Z3658,(R Z349 u69 69)⟩,⟨(R u12 Z778 12),Z2168,(R Z3954 u115 115),(R u12 Z778 12)⟩,⟨(R u21 Z1130 21),(R (R Z2485 u111 111) u128 128),Z4084,(R u21 Z1130 21)⟩,⟨Z1530,Z3204,Z1530,Z1530⟩⟩,⟨⟨(R Z506 u76 76),(R u101 (R Z1904 u69 69) 101),Z3747,(R Z506 u76 76)⟩,⟨Z812,(R (R (R Z2275 u76 76) u100 100) u124 124),(R Z3993 u100 100),Z812⟩,⟨(R u120 Z1223 120),Z2753,Z4115,(R u120 Z1223 120)⟩,⟨Z1559,Z3319,Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1627 u28 28),Z3470,(R u65 Z67 65)⟩,⟨(R Z559 u76 76),Z2016,Z3864,(R Z559 u76 76)⟩,⟨Z936,Z2358,Z4044,Z936⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R u120 (R u116 Z2898 116) 120),(R Z4157 u124 124),(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z158 12),(R u114 Z1755 114),Z3577,(R u12 Z158 12)⟩,⟨Z718,(R u121 Z2096 121),(R Z3911 u115 115),Z718⟩,⟨(R u85 Z1062 85),Z2387,(R Z4067 u100 100),(R u85 Z1062 85)⟩,⟨Z1500,(R u121 (R u114 Z2981 114) 121),Z1500,Z1500⟩⟩,⟨⟨Z404,Z1822,Z3670,Z404⟩,⟨(R u12 Z784 12),(R (R Z2191 u44 44) u59 59),Z3965,(R u12 Z784 12)⟩,⟨(R u85 Z1159 85),(R u114 Z2586 114),(R Z4090 u115 115),(R u85 Z1159 85)⟩,⟨Z1537,(R Z3208 u128 128),Z1537,Z1537⟩⟩,⟨⟨(R u12 Z516 12),(R u101 Z1933 101),Z3763,(R u12 Z516 12)⟩,⟨Z819,(R u37 Z2287 37),(R Z4019 u84 84),Z819⟩,⟨(R u57 Z1239 57),(R u120 (R u114 Z2792 114) 120),Z4122,(R u57 Z1239 57)⟩,⟨(R u127 Z1583 127),Z3325,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1672 1) 37),Z3512,(R u1 Z102 1)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u120 Z2045 120),Z3875,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z945,Z2365,Z4051,Z945⟩,⟨(R (R Z1364 u28 28) u59 59),(R u57 Z2927 57),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1760 u100 100),Z3603,(R Z272 u5 5)⟩,⟨Z731,Z2117,(R Z3943 u84 84),Z731⟩,⟨(R u21 Z1077 21),Z2439,(R Z4072 u115 115),(R u21 Z1077 21)⟩,⟨Z1512,(R u121 Z3137 121),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1843 u44 44) u52 52),Z3712,(R u65 Z443 65)⟩,⟨(R u12 Z794 12),Z2205,Z3970,(R u12 Z794 12)⟩,⟨Z1180,(R (R Z2618 u52 52) u59 59),Z4100,Z1180⟩,⟨Z1541,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z1541,Z1541⟩⟩,⟨⟨(R u12 Z520 12),Z1958,Z3786,(R u12 Z520 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2329,(R Z4023 u84 84),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1251 57),(R u114 Z2796 114),Z4128,(R u57 Z1251 57)⟩,⟨(R u127 Z1588 127),Z3339,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2611505 ok2611505)
