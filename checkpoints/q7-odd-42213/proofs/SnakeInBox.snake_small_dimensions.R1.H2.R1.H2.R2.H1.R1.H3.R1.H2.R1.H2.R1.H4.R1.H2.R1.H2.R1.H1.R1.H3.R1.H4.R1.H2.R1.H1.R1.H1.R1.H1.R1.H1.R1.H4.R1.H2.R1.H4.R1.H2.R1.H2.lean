import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s2692193 : Store4 := (node (node (node (node (node (lf 57349) (lf 95509714816837451367415836) (lf 1957999) (lf 15436374118)) (node (lf 113810124972175) (lf 7315529805) (lf 141304157569248) (lf 14362173526)) (node (lf 51129237069845) (lf 14899929286) (lf 3522881) (lf 51129237069845)) (node (lf 11879686285) (lf 1585320401457348688) (lf 3506553) (lf 11879686285))) (node (node (lf 872488965) (lf 1630403) (lf 7584194609) (lf 11275165736)) (node (lf 1220629) (lf 7449862223) (lf 3227913) (lf 136354743648356)) (node (lf 88521357615255) (lf 53332555767885) (lf 3162451) (lf 88521357615255)) (node (lf 7583703087) (lf 6778560549) (lf 3539327) (lf 7583703087))) (node (node (lf 1543626759) (lf 15503909063) (lf 2072805) (lf 138550545711156)) (node (lf 117108525670547) (lf 132505178595473) (lf 3490079) (lf 117108525670547)) (node (lf 88255274378863047984037892) (lf 123709890928797) (lf 3293535) (lf 88255274378863047984037892)) (node (lf 3557187603) (lf 130857387475110) (lf 116558702215196) (lf 3557187603))) (node (node (lf 9731907719) (lf 745551) (lf 1711436586065690716) (lf 16643981379)) (node (lf 118208171532435) (lf 102157552558725185994768402) (lf 3391797) (lf 118208171532435)) (node (lf 792726454291169416) (lf 6376054863) (lf 3211631) (lf 792726454291169416)) (node (lf 2031784) (lf 1007723) (lf 131951999451166) (lf 2031784)))) (node (node (node (lf 548883) (lf 139100905906333) (lf 7449927759) (lf 16643981347)) (node (lf 44533509398537) (lf 14027432133) (lf 3227907) (lf 138552827412566)) (node (lf 121506840682651) (lf 1794139) (lf 3260741) (lf 121506840682651)) (node (lf 15906218125) (lf 141302345490593) (lf 3375485) (lf 15906218125))) (node (node (lf 1409392645) (lf 11953940561512599404548) (lf 1153054011731837104) (lf 138549740404776)) (node (lf 46732801122323) (lf 16040714439) (lf 3277077) (lf 136354877866086)) (node (lf 88521357631633) (lf 68725987057693) (lf 3391829) (lf 88521357631633)) (node (lf 3288670225) (lf 1892455) (lf 9664225296) (lf 3288670225))) (node (node (lf 11208302727) (lf 127008023044231) (lf 1876149) (lf 14362894422)) (node (lf 810733704834072708) (lf 132506252353741) (lf 3227943) (lf 810733704834072708)) (node (lf 6912598055) (lf 121510330736797) (lf 3440993) (lf 6912598055)) (node (lf 33538661720085) (lf 8121098343) (lf 126454307012636) (lf 33538661720085))) (node (node (lf 11342585993) (lf 1679555) (lf 1153060608667254972) (lf 117661971955796)) (node (lf 153933104447496) (lf 1531274456545771540) (lf 3359031) (lf 153933104447496)) (node (lf 1433773) (lf 123710025195735) (lf 3457393) (lf 1433773)) (node (lf 1548349) (lf 68727060930661) (lf 11275624488) (lf 1548349)))) (node (node (node (lf 1335429) (lf 2621488) (lf 132507192058063) (lf 98967321215016)) (node (lf 7674638256168252850312) (lf 13758931085) (lf 3326211) (lf 15772418144)) (node (lf 8117414157133615939732) (lf 14832853147) (lf 3162443) (lf 8117414157133615939732)) (node (lf 7449468967) (lf 1013431976714698912) (lf 3506557) (lf 7449468967))) (node (node (lf 10000343173) (lf 14295801989) (lf 1007699) (lf 117659824472116)) (node (lf 3556941829) (lf 53331750412305) (lf 3424537) (lf 16643981419)) (node (lf 88521290514576) (lf 105181121531399715726917660) (lf 3359063) (lf 88521290514576)) (node (lf 132503030849705) (lf 61029808136231) (lf 126453501706256) (lf 132503030849705))) (node (node (lf 13356032135) (lf 114362498449544) (lf 2105593) (lf 15302418532)) (node (lf 5838659603) (lf 15101206673) (lf 3244331) (lf 5838659603)) (node (lf 127005338427527) (lf 53332690034775) (lf 3391845) (lf 127005338427527)) (node (lf 1387141674136010772) (lf 7584129065) (lf 92369580261406) (lf 1387141674136010772))) (node (node (lf 112710479093893) (lf 1794255) (lf 25636487262) (lf 14227955796)) (node (lf 18790645768) (lf 120960574849172) (lf 3522871) (lf 18790645768)) (node (lf 1433763) (lf 123710025097375) (lf 3424627) (lf 1433763)) (node (lf 68723570860085) (lf 68726792429613) (lf 1335363) (lf 68723570860085)))) (node (node (node (lf 1335443) (lf 581699) (lf 1974385) (lf 117659019165736)) (node (lf 10134659219) (lf 6376005711) (lf 3514795) (lf 126459138850916)) (node (lf 1288046537603203086) (lf 53332555817045) (lf 3293515) (lf 1288046537603203086)) (node (lf 12819226767) (lf 1153045214430625952) (lf 3408255) (lf 12819226767))) (node (node (lf 7231862348606289805445) (lf 56630687948871) (lf 2072825) (lf 12080472116)) (node (lf 46732801187861) (lf 15101206735) (lf 3293467) (lf 136355548954736)) (node (lf 1368227) (lf 123709890977949) (lf 3539287) (lf 1368227)) (node (lf 797232803100295312) (lf 15973802150) (lf 92369446043676) (lf 797232803100295312))) (node (node (lf 1140924421) (lf 13960249480) (lf 1007707) (lf 1925187)) (node (lf 5838659591) (lf 6107603027) (lf 3178801) (lf 5838659591)) (node (lf 3288670247) (lf 6510338127) (lf 3309929) (lf 3288670247)) (node (lf 20804059158) (lf 1925227) (lf 116558836432926) (lf 20804059158))) (node (node (lf 9961593105863934074886) (lf 1053962173398220994) (lf 141304224686305) (lf 138552693194836)) (node (lf 120407194837147) (lf 1540282755446358038) (lf 3408193) (lf 120407194837147)) (node (lf 4094042157) (lf 1843297) (lf 3375481) (lf 4094042157)) (node (lf 4094009373) (lf 139104396091597) (lf 14362001443) (lf 4094009373))))) (node (node (node (node (lf 155653) (lf 103916399665309) (lf 7584211047) (lf 1335403)) (node (lf 927837190414786694) (lf 6241755205) (lf 141303889133792) (lf 15772336214)) (node (lf 10478164998020038557708) (lf 122060220711062) (lf 3547567) (lf 10478164998020038557708)) (node (lf 15906250925) (lf 193520556818512) (lf 3539321) (lf 15906250925))) (node (node (lf 1409359877) (lf 1613893) (lf 7583965233) (lf 15771959336)) (node (lf 1946329107) (lf 14027448519) (lf 3211535) (lf 138553766936676)) (node (lf 122606218076311) (lf 68725987057749) (lf 3227987) (lf 122606218076311)) (node (lf 3288703017) (lf 59930162274341) (lf 10939924496) (lf 3288703017))) (node (node (lf 4764917767) (lf 14430036103) (lf 2072789) (lf 14227767363)) (node (lf 99516339626117) (lf 15101206733) (lf 3522847) (lf 99516339626117)) (node (lf 1368103) (lf 139103322218701) (lf 3318163) (lf 1368103)) (node (lf 483379) (lf 7584145509) (lf 117658213859356) (lf 483379))) (node (node (lf 11342520455) (lf 745539) (lf 1711436586065690684) (lf 16644595832)) (node (lf 118208171532423) (lf 1744981) (lf 3424565) (lf 118208171532423)) (node (lf 483375) (lf 6376054815) (lf 3244399) (lf 483375)) (node (lf 4094124083) (lf 1941739) (lf 136350046027806) (lf 4094124083)))) (node (node (node (lf 9518817198302440767492) (lf 21475328048) (lf 7449927727) (lf 16644333688)) (node (lf 10035389073414974177288) (lf 14832771277) (lf 3252619) (lf 125359358771296)) (node (lf 103914654638221) (lf 6376104027) (lf 3293509) (lf 103914654638221)) (node (lf 1433647) (lf 123709890896033) (lf 3391869) (lf 1433647))) (node (node (lf 2483200005) (lf 14295867589) (lf 1085498367919390896) (lf 12080144436)) (node (lf 1946329093) (lf 8781650092566125265038) (lf 3326229) (lf 138553901154406)) (node (lf 123705863954589) (lf 68725718556749) (lf 3424597) (lf 123705863954589)) (node (lf 7583703081) (lf 7449927751) (lf 13087408144) (lf 7583703081))) (node (node (lf 13355786375) (lf 14027382981) (lf 1745077) (lf 15033172035)) (node (lf 1237015) (lf 123709085556881) (lf 3309863) (lf 1237015)) (node (lf 6912532487) (lf 139103053717661) (lf 3490145) (lf 6912532487)) (node (lf 1387141674136125476) (lf 7584145449) (lf 136349911810076) (lf 1387141674136125476))) (node (node (lf 42333143965709) (lf 1794253) (lf 210014909087838) (lf 123159530176596)) (node (lf 18790662164) (lf 1531270608053633044) (lf 3408183) (lf 18790662164)) (node (lf 1417379) (lf 123710025195679) (lf 3482023) (lf 1417379)) (node (lf 4094124085) (lf 68727060930637) (lf 12080021539) (lf 4094124085)))) (node (node (node (lf 1597573) (lf 21475328048) (lf 132507192058031) (lf 11274838056)) (node (lf 7674638256168252833928) (lf 15906611405) (lf 3350935) (lf 131956428636256)) (node (lf 8117414157133615939724) (lf 14967070875) (lf 3195211) (lf 8117414157133615939724)) (node (lf 11879702695) (lf 1153045214564941984) (lf 3539325) (lf 11879702695))) (node (node (lf 13221568645) (lf 15369543813) (lf 1007667) (lf 123157382692916)) (node (lf 5704425477) (lf 62128917192781) (lf 3490073) (lf 16644923512)) (node (lf 303139) (lf 105181121517887267174711324) (lf 3408215) (lf 303139)) (node (lf 132503030849681) (lf 13208364209366475784230) (lf 15771762704) (lf 132503030849681))) (node (node (lf 1122313) (lf 114362498449544) (lf 1024123) (lf 15435874371)) (node (lf 2080563207) (lf 16174948497) (lf 3260715) (lf 2080563207)) (node (lf 783718705347707014) (lf 6510338139) (lf 3457383) (lf 783718705347707014)) (node (lf 20804157478) (lf 8120999977) (lf 98966650126366) (lf 20804157478))) (node (node (lf 918828891648401540) (lf 1925327) (lf 210014909087838) (lf 15772319828)) (node (lf 1269787) (lf 1761367) (lf 3277117) (lf 1269787)) (node (lf 1925295) (lf 122610245099679) (lf 3506547) (lf 1925295)) (node (lf 4094074925) (lf 110016382146554406048989228) (lf 1597603) (lf 4094074925)))) (node (node (node (lf 1597587) (lf 680003) (lf 62129856946225) (lf 123156577386536)) (node (lf 10403094675) (lf 7449747535) (lf 3547567) (lf 15301697636)) (node (lf 1288081172555055126) (lf 68725987057755) (lf 3342667) (lf 1288081172555055126)) (node (lf 1450033) (lf 6913040483) (lf 3441023) (lf 1450033))) (node (node (lf 1543577607) (lf 56630687883271) (lf 2040037) (lf 15772057652)) (node (lf 46732801122309) (lf 16174948559) (lf 3326235) (lf 138554572243056)) (node (lf 1351717) (lf 139103053766813) (lf 3178845) (lf 1351717)) (node (lf 1080961229026328744) (lf 130857387475110) (lf 98966515908636) (lf 1080961229026328744))) (node (node (lf 2751537157) (lf 630851) (lf 1007675) (lf 1597547)) (node (lf 712727) (lf 5704933395) (lf 3309873) (lf 712727)) (node (lf 11879653543) (lf 6510338079) (lf 3342697) (lf 11879653543)) (node (lf 16711590057) (lf 893035) (lf 123155906297886) (lf 16711590057))) (node (node (lf 9961593105864873598982) (lf 1679437) (lf 141303956250849) (lf 123159664394326)) (node (lf 120407060603027) (lf 1540278906820018198) (lf 3440961) (lf 120407060603027)) (node (lf 7315267629) (lf 53332690051153) (lf 3408249) (lf 7315267629)) (node (lf 8389107757) (lf 139104127590605) (lf 14362632278) (lf 8389107757))))) (node (node (node (node (lf 155655) (lf 139100906021021) (lf 7584211023) (lf 1925283)) (node (lf 26939175854089) (lf 7315497029) (lf 3162371) (lf 131955757547606)) (node (lf 88521223397525) (lf 14899929238) (lf 3178821) (lf 88521223397525)) (node (lf 15906218149) (lf 193520556802128) (lf 3187075) (lf 15906218149))) (node (node (lf 2483101701) (lf 55531042086981) (lf 13577312605488510795824) (lf 131952670539816)) (node (lf 5704425491) (lf 14966989007) (lf 3244303) (lf 15772467302)) (node (lf 8191075032088930599054) (lf 53332555767837) (lf 3342675) (lf 8191075032088930599054)) (node (lf 3288702993) (lf 13134568224772871192612) (lf 92368640737296) (lf 3288702993))) (node (node (lf 4765048839) (lf 15503777927) (lf 2072757) (lf 14228676692)) (node (lf 117108525670533) (lf 16174948557) (lf 3309861) (lf 117108525670533)) (node (lf 3154452519) (lf 123709890863261) (lf 3375457) (lf 3154452519)) (node (lf 417811) (lf 8121016421) (lf 123155772080156) (lf 417811))) (node (node (lf 9731907717) (lf 12175328519692063703106) (lf 1711436586065559612) (lf 16912449603)) (node (lf 86871553228934) (lf 51132995624981) (lf 3506485) (lf 86871553228934)) (node (lf 876591) (lf 6375989279) (lf 3285391) (lf 876591)) (node (lf 8254890043) (lf 1958123) (lf 138549069316126) (lf 8254890043)))) (node (node (node (lf 1106053) (lf 21475328048) (lf 7449731119) (lf 16912449571)) (node (lf 7674566190327676371080) (lf 14832738501) (lf 3260675) (lf 126458870415456)) (node (lf 6936696433977169445004) (lf 6376087635) (lf 3227975) (lf 6936696433977169445004)) (node (lf 3288719399) (lf 141302345474209) (lf 3416479) (lf 3288719399))) (node (node (lf 4630683653) (lf 15369609413) (lf 1153054011731607728) (lf 13087703092)) (node (lf 3557007381) (lf 1712209) (lf 3375385) (lf 16107044971)) (node (lf 123705863954577) (lf 68725718556701) (lf 3490133) (lf 123705863954577)) (node (lf 7583703057) (lf 7449927719) (lf 116557896908816) (lf 7583703057))) (node (node (lf 11208417415) (lf 14027382921) (lf 2039929) (lf 15033983072)) (node (lf 2080563219) (lf 132505178579089) (lf 3162411) (lf 2080563219)) (node (lf 88859811084653856798556166) (lf 139103053652125) (lf 3514795) (lf 88859811084653856798556166)) (node (lf 1387141674136125460) (lf 8121016361) (lf 138548935098396) (lf 1387141674136125460))) (node (node (lf 86321394720901) (lf 1925325) (lf 25636585582) (lf 125358553464916)) (node (lf 153933104447496) (lf 12544200348022960848916) (lf 3424567) (lf 153933104447496)) (node (lf 1532077) (lf 123710025162959) (lf 3359091) (lf 1532077)) (node (lf 4094124061) (lf 68727060930605) (lf 12080930868) (lf 4094124061)))) (node (node (node (lf 1335431) (lf 1597507) (lf 1080995317913600174) (lf 13087604776)) (node (lf 1543675923) (lf 15906480269) (lf 3416479) (lf 136354475212896)) (node (lf 8117414155484147122316) (lf 122060556427418) (lf 3244363) (lf 8117414155484147122316)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 3359103) (lf 16040468655))) (node (node (lf 13221601413) (lf 8412670172895966150788) (lf 679987) (lf 125356405981236)) (node (lf 5704687637) (lf 53331750395921) (lf 3522841) (lf 16912449643)) (node (lf 319523) (lf 123709890978005) (lf 3424599) (lf 319523)) (node (lf 132503030833321) (lf 131407143297191) (lf 136349106503696) (lf 132503030833321))) (node (node (lf 1140924423) (lf 13289160840) (lf 8389615707) (lf 15436636262)) (node (lf 253975) (lf 132506252353681) (lf 3309867) (lf 253975)) (node (lf 1384489) (lf 53332690001999) (lf 3539303) (lf 1384489)) (node (lf 20804157462) (lf 8121098281) (lf 10603749406) (lf 20804157462))) (node (node (lf 918828892453707908) (lf 1794243) (lf 141304224751857) (lf 131955623329876)) (node (lf 10404369013426366930962) (lf 52232641372183) (lf 3350935) (lf 10404369013426366930962)) (node (lf 1053944579064430754) (lf 122609976598687) (lf 3539315) (lf 1053944579064430754)) (node (lf 4094074909) (lf 110016824881924623630434348) (lf 14227767331) (lf 4094074909)))) (node (node (node (lf 873787397950718084) (lf 811075) (lf 62129856716849) (lf 125355600674856)) (node (lf 10403111059) (lf 6375989319) (lf 3383707) (lf 15772450916)) (node (lf 1288081172555055118) (lf 68725718605909) (lf 3178833) (lf 1288081172555055118)) (node (lf 3288719401) (lf 1876069) (lf 3473791) (lf 3288719401))) (node (node (lf 2617319431) (lf 12027736546106338197510) (lf 2040021) (lf 131953475846196)) (node (lf 83418980840616371454885892) (lf 132506252353743) (lf 3490077) (lf 138555109113976)) (node (lf 55528894308389) (lf 123709890928845) (lf 3277149) (lf 55528894308389)) (node (lf 434227) (lf 15503769766) (lf 10469531676) (lf 434227))) (node (node (lf 2751602697) (lf 745549) (lf 2072701) (lf 16107044931)) (node (lf 5838659603) (lf 6107619411) (lf 3326257) (lf 5838659603)) (node (lf 11342766217) (lf 6376087639) (lf 3309933) (lf 11342766217)) (node (lf 1474728) (lf 909419) (lf 125354929586206) (lf 1474728))) (node (node (lf 87420906365063) (lf 5436448837) (lf 141304157634800) (lf 125358687682646)) (node (lf 837756402579759250) (lf 1540282755446259734) (lf 3473729) (lf 837756402579759250)) (node (lf 7315234853) (lf 1585320401457348688) (lf 3424633) (lf 7315234853)) (node (lf 8389107741) (lf 8855504637150434525356) (lf 15033720928) (lf 8389107741))))) (node (node (node (node (lf 548871) (lf 103915996946589) (lf 7584210991) (lf 16107462768)) (node (lf 44533509398543) (lf 7315628109) (lf 3187075) (lf 136353804124246)) (node (lf 103914654638235) (lf 14430027926) (lf 3227973) (lf 103914654638235)) (node (lf 12684992653) (lf 141302345490653) (lf 3219847) (lf 12684992653))) (node (node (lf 4630585349) (lf 55531042021381) (lf 1153054011731837136) (lf 136350717116456)) (node (lf 29139004465171) (lf 16040730831) (lf 3522833) (lf 131956831289446)) (node (lf 8191210140627843104918) (lf 68725987057741) (lf 3375445) (lf 8191210140627843104918)) (node (lf 7583703085) (lf 129757741613220) (lf 98965710602256) (lf 7583703085))) (node (node (lf 10134560903) (lf 127008023109831) (lf 1876181) (lf 14362001475)) (node (lf 117110136348821) (lf 14027432081) (lf 3211559) (lf 117110136348821)) (node (lf 6912548903) (lf 139103322218653) (lf 3408225) (lf 6912548903)) (node (lf 1482805) (lf 6913040425) (lf 125354795368476) (lf 1482805))) (node (node (lf 11342520453) (lf 1695949) (lf 1711436585126035516) (lf 16913031292)) (node (lf 117657878806662) (lf 1531274456545771588) (lf 3522869) (lf 117657878806662)) (node (lf 10994736881380318609442) (lf 105784551419033653416149022) (lf 3342703) (lf 10994736881380318609442)) (node (lf 12685107355) (lf 1941613) (lf 11274616867) (lf 12685107355)))) (node (node (node (lf 1204357) (lf 2621500) (lf 110620845065368920025317422) (lf 16912769148)) (node (lf 7674638256168252850316) (lf 15906480325) (lf 3293443) (lf 15033262176)) (node (lf 8117288054694580748428) (lf 14967087323) (lf 3342663) (lf 8117288054694580748428)) (node (lf 7449485359) (lf 1153045214564942032) (lf 3441021) (lf 7449485359))) (node (node (lf 4630814725) (lf 13758931077) (lf 1153054011597390000) (lf 116560312827956)) (node (lf 5704491029) (lf 62128917192783) (lf 3408153) (lf 16108052592)) (node (lf 123705863938193) (lf 68725718491165) (lf 3539285) (lf 123705863938193)) (node (lf 91882494582086001678942224) (lf 6912794663) (lf 117657408552976) (lf 91882494582086001678942224))) (node (node (lf 13355901063) (lf 13960265924) (lf 3080313) (lf 15301640259)) (node (lf 188435) (lf 16175079633) (lf 3195179) (lf 188435)) (node (lf 127005338443943) (lf 1826911) (lf 3539297) (lf 127005338443943)) (node (lf 1387137825643986964) (lf 8121098341) (lf 10940039198) (lf 1387137825643986964))) (node (node (lf 112710479126669) (lf 1695939) (lf 25636585566) (lf 126458065109076)) (node (lf 18790662152) (lf 1531274456545656852) (lf 3506487) (lf 18790662152)) (node (lf 1925293) (lf 123710025162911) (lf 3391859) (lf 1925293)) (node (lf 8389107771) (lf 68726792429645) (lf 548899) (lf 8389107771)))) (node (node (node (lf 1597575) (lf 565315) (lf 1076488969238724782) (lf 116559507521576)) (node (lf 1812127763) (lf 8707854109071898083468) (lf 3449251) (lf 138553498501216)) (node (lf 1302559) (lf 1810525) (lf 3260747) (lf 1302559)) (node (lf 16040452263) (lf 1153045214564843680) (lf 3383707) (lf 16040452263))) (node (node (lf 13221666949) (lf 1630279) (lf 1666398938913718322) (lf 126455917625396)) (node (lf 29139004465157) (lf 12396716465226540220432) (lf 3277083) (lf 16913358972)) (node (lf 417827) (lf 139103322218715) (lf 3490135) (lf 417827)) (node (lf 132503030800529) (lf 15973802182) (lf 10940022812) (lf 132503030800529))) (node (node (lf 2751537159) (lf 13960265864) (lf 8389615675) (lf 876611)) (node (lf 188423) (lf 5839167571) (lf 3326251) (lf 188423)) (node (lf 22542605918217) (lf 6510338135) (lf 3228009) (lf 22542605918217)) (node (lf 170427658059798) (lf 1621361844068073512) (lf 13087522846) (lf 170427658059798))) (node (node (lf 43432789811215) (lf 1925339) (lf 141304224751841) (lf 136353669906516)) (node (lf 87421711769747) (lf 1540282755446358086) (lf 3375425) (lf 87421711769747)) (node (lf 3288703013) (lf 1004422578034032798) (lf 3252619) (lf 3288703013)) (node (lf 8389107765) (lf 139104396091621) (lf 14228414548) (lf 8389107765)))) (node (node (node (lf 1089541) (lf 1614019) (lf 7584194641) (lf 126455112319016)) (node (lf 84672462880915) (lf 7449731143) (lf 3178761) (lf 131956697071716)) (node (lf 1288081172555022350) (lf 68725718605853) (lf 3211601) (lf 1288081172555022350)) (node (lf 3288719377) (lf 7315693637) (lf 3506559) (lf 3288719377))) (node (node (lf 4764803079) (lf 14430101703) (lf 2039989) (lf 136351522422836)) (node (lf 99516339626131) (lf 123709085573265) (lf 3359007) (lf 99516339626131)) (node (lf 55528894341157) (lf 139103322218709) (lf 3211615) (lf 55528894341157)) (node (lf 3959857203) (lf 130857387475110) (lf 13087506460) (lf 3959857203))) (node (node (lf 9740061023700435124228) (lf 647235) (lf 68727732019293) (lf 16107724912)) (node (lf 5838725143) (lf 5839151123) (lf 3375413) (lf 5838725143)) (node (lf 11879653513) (lf 6376087583) (lf 3342701) (lf 11879653513)) (node (lf 2031796) (lf 876643) (lf 126454441230366) (lf 2031796))) (node (node (lf 96217938927759) (lf 6241787981) (lf 141304157634784) (lf 126458199326806)) (node (lf 1286173) (lf 12617996332616565440534) (lf 3506497) (lf 1286173)) (node (lf 7315365933) (lf 193520556818524) (lf 3449251) (lf 7315365933)) (node (lf 68723570810909) (lf 9298226494919463764140) (lf 15302156388) (lf 68723570810909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afe258857f0a91 0xbe2360c45308dd 0x10c417346c385ae 0x10c423746c588c2) (w 0x15462c685508d8f 0x8d2039c29100e5 0x732364c4490896 0x14c2365c1bd016a)) (q (w 0x165c27446cd8b2e 0x754368c4ad0d9f 0x2d4369c1bd01d6 0x1b5e1ad86c08dab) (w 0x45236cc58d0b15 0x2a148c291051a 0x3aa36dc05700b6 0x100c23646dd81b6))) (q (q (w 0x41404d80fc8dbf 0x11bc21981d48137 0x12642cd84ef020b 0x1b8629a8537092e) (w 0x752371c43505f1 0x1b9e06f86e5837a 0x1652374c2d705d1 0x37c17d46eb8b2e)) (q (w 0x1b8417c46ed85ae 0x1bbe16b80df06c6 0x1bc61b6823f0605 0x11c2379c0ad0399) (w 0x19b237ac49d0b2a 0xfde33a867907ee 0x1bde21f84450d79 0x113c2ca85970af1)))) (q (q (q (w 0x1bee2c684f88df3 0xe3a37ec5870a25 0x165c2a246ff859e 0x1c0e1c187018b2a) (w 0x15b624e856d086d 0x13dc24e859508dd 0x1c1e2bf84e28e0b 0x14a2384c6cf09bd)) (q (w 0x15f4227470b8b1a 0x1bd42a2470d892e 0x152e2a6854a8deb 0x1bec270470f89fe) (w 0x1c4e12083068e23 0x14aa38ac45308d5 0x13940e747178afe 0xc1238cc52d0932))) (q (q (w 0x10c4235471b86de 0x1c7e24c859e8e3b 0x11b2390c70d0a91 0x90c181472388a6) (w 0x1c9e2cb84f68e4b 0x1254394c57b089d 0x1c3427d472b8a52 0x1a2a397c2110e5b)) (q (w 0x13dc1084731878a 0x11b4399c595093a 0x1cde36784f68e6b 0xbc239cc21103a6) (w 0x6f40e7473b8456 0x10fc21c86408e7b 0x1d06219846c8e7f 0x19da25ec4990979))))) (q (q (q (q (w 0x1d1621c87438886 0x1d1e22284430c5d 0x14623a4c7210705 0x59c13284d50a86) (w 0x1d36121801c8e97 0x135e0b3849309ad 0x1b023a7c6c705ed 0x11c21c0c3810e02)) (q (w 0xa2412b47518806 0x1634270428984aa 0x182c331801c8ea7 0x1d561fc84688cc7) (w 0x15342724757869a 0x1c6417547598a5a 0xc1a3adc1bd0e33 0x1c9c2ca475d8486))) (q (q (w 0x1cce39984708e4f 0x1d323afc54d0a59 0x15fc2be474d8442 0x1c2c2bd476189f6) (w 0xb5c3b1c44f05d6 0x116622c846e8ecb 0xe3a3b3c43308dd 0x10d417547698686)) (q (w 0x135626a81668ed7 0x109a3b6c2a9082d 0x1b1c17c476f851e 0x173c2eb801c8ee3) (w 0x175e19481028b9f 0x163a3b9c737041d 0x15fc2c747078e0e 0x1c1e38384648eeb)))) (q (q (q (w 0x12543bbc4f9041d 0x1dee0e6877989c2 0x1dfe0fa877d837a 0xd2439d4781815a) (w 0x1e0e22984648693 0x11ba3c2c19b0425 0x13dc1074787869e 0x1e2e3b981d28f13)) (q (w 0x83c3c6c6fb0b15 0xbfc24d85388f1f 0xd5c17b479189e2 0x1e5624e85310f27) (w 0x103c13286fd0ac1 0x166c29b874e8ac3 0x13b427784970932 0x14d23a7c35703a6))) (q (q (w 0x11bc17b859b0afe 0xd5c3a78433086a 0x166c2bf84ec8e9f 0x1e5e23781d309db) (w 0x2c28a85770911 0x15dc28a479984ca 0x1e763ca85268f37 0xcee07c833b0629)) (q (w 0x5d23cfc1bd03a5 0x1242104c2050412 0x152c1be44918926 0x153429b437d8b3e) (w 0x1b023d0c4ef0927 0xbdc29a84970b36 0x114c230453585ae 0x1e962c484648f47)))))) (q (q (q (q (q (w 0x11923d3c2d705ed 0x7dc3bd478f8f1e 0x1e7a3d4c0b5037a 0x109a3d5c49d09d2) (w 0x8420c1c42d0306 0x60c1ff47ad8356 0x1e342314183884e 0x6f40fb878a8f5f)) (q (w 0x54c0ed86310f17 0x75a3d8c1430272 0xfb423147a18f42 0x1ed620d84628f67) (w 0x50c0ed878b0c5d 0x12d624d84b48f6f 0x10fc21e87b703b9 0x1d3c12087b08f6f))) (q (q (w 0x53c0288143046e 0x1ee605785ba8f63 0xba238bc7170b1d 0x163c29684650862) (w 0x138c27284970932 0x122c244800a8f77 0x125c29582e88f7b 0x11940e6858f086a)) (q (w 0x64c0a947bf8f76 0x1f0602881390852 0x4ec1d387930cf9 0x11840e783e707d2) (w 0x1264298858f09ca 0x14ac296849d092e 0x114c19182e90a4e 0x1f0e21d867c874f)))) (q (q (q (w 0x4f43e147c587d2 0x125c27181cf0f87 0xb5c3e284610b1e 0xe9e2298323074e) (w 0x1e7616b879d05d1 0x88c3e083a70d09 0x14b423082ef07ce 0x139424b84990b1e)) (q (w 0x6f43e181cf09c6 0x8dc3ce83b50482 0x2d43d8832308a6 0x90430c43a78f6e) (w 0x8dc05a879d074e 0xe9e3db87b10646 0x1624173839f08c1 0x1e4c298849d0a4e))) (q (q (w 0x904229863105ae 0x8dc21f843b0c6a 0x1f1434244e38646 0x14c621981d68a5b) (w 0xe9e3db83a709c5 0x138e05a81f70f7d 0x118415683e70855 0x151c2c78793870a)) (q (w 0x14a42958495092e 0x16243c9452b8646 0x11823c9c3230a8a 0x66c1084285850a) (w 0x1e4e27b87930f3b 0x1cf2278c49b09e1 0x126c273473d816a 0x10cc3dd81cc8937))))) (q (q (q (q (w 0x138e27181f7016a 0x13440b344e78c22 0x145628a82648f63 0x80e103820302e9) (w 0xc52103c56b0ad1 0x1634257456981f2 0x2d40e747b789c2 0x1f0606a86d48f77)) (q (w 0x74a3dcc0b50f71 0x127427485950ece 0x1f0e27d82108b2b 0x3ba3e2c0d503b1) (w 0x1f1e0ec86d18da2 0x2a3e4c70b095d 0x1792242c487090a 0xc9417444878f82))) (q (q (w 0x126427781d88f97 0x36c17d84998a6e 0xb5c0a182370f9b 0x11aa3e7c2410d12) (w 0xdfa29bc5370e3e 0x1e8417d471f864a 0x14d61ab85348f43 0x1f4617487c901d5)) (q (w 0x1eea3e9c2370a69 0x1e4a3eac133026e 0xde424081d30d9e 0x1ea40ed86308903) (w 0x1e4e12087cf0fa6 0x125434284f90f59 0x10d417485290a56 0x1202295c3230866)))) (q (q (q (w 0x18640c9852b08a6 0x50c09c879302a6 0xe9c3e983b500a2 0x83a1d3c2410f9e) (w 0x76c0a9448183fa 0x162c3c1452b8272 0x83c27c84950f27 0xf9c215852c8f5b)) (q (w 0x14c4230452d855a 0x13a42a483850a5a 0x12b4258849d092e 0x1b6c00580d701de) (w 0x59c268848b0912 0x162c3c981fb03de 0x1a042fc86470646 0x127606b80ee892f))) (q (q (w 0x122c24486db0016 0x7ec0f7816709a2 0x125425784f9041e 0x64c0a78619092e) (w 0x294059852b0316 0x1a043d48631074e 0x50c3e986470bf2 0x1f3c12083b500a2)) (q (w 0x64e2bf84b08317 0x1bec29443a789f6 0x62e21c818a876b 0x122607887b7039d) (w 0x8dc3a782410cd1 0xe0a0c5c18b0286 0x10d40eb441d883a 0x10d417d448b85f6))))))) (q (q (q (q (q (q (w 0x62e21e818a892f 0x1192258c0b101e1 0x162c268c1cd0866 0x186224ac49509c2) (w 0x7f43d644e186ae 0x164427284d089d3 0x844387838489a3 0x14ae3bc81ca8a53)) (q (w 0x14fa296c3e908c1 0x732298c2650dfa 0x1cdc0ec453f8e12 0xdbc1c845498422) (w 0x17e61b1846e8b17 0x1b6e0ff832d0f7d 0x1ba437dc71708c9 0x35436887c48dd3))) (q (q (w 0xcb437d82e88da3 0xdb418046fb88a6 0x1c3e1b483008dfb 0x1d2a38bc2a90829) (w 0xe6239bc4090816 0x154a3a7c3430586 0xdb41cb45538ad6 0xd141cc456b857a)) (q (w 0xda419c83928ef3 0x1efe1f484628f27 0x15f23acc75905d9 0x15e22bec4650eea) (w 0x100c33747758d9a 0x12c1de47cf8cea 0x1f4e167842c8097 0x1a7a248c4910015)))) (q (q (q (w 0x2423ebc3d507a6 0x140c28047d980fa 0x2bc16b86fa8a03 0x130e28184c28df7) (w 0x8a4132879b0a0d 0x1ce01a80728a0f 0x8d220bc3e5082d 0x87c3644235843e)) (q (w 0x54e09c81528d93 0xff220ac3e50829 0xf8c1ff43fd87c6 0x1db61f2876c87ff) (w 0xfd238bc3e50e2d 0xf6c1f943f587b6 0x53609a814c87e7 0x8a2170c21b05c1))) (q (q (w 0x86411e4229842e 0x103e1ee840e847b 0x1b6a0a0c1330281 0xf7439b46db8172) (w 0x123e247800a8e6f 0x59a005c48d0015 0x133c0b3448d899a 0x59e2698166899b)) (q (w 0x992267c51104c9 0x145c13244d38a26 0x144e28c82648a23 0xb82132c51b04c9) (w 0x149417045178a46 0xb8629082e08a33 0x10da28dc56f086d 0x15d421b45218ae2))))) (q (q (q (q (w 0x10de2b984368a47 0x146a25fc597097d 0x15fc290451b8b1a 0x12ce2a684b28a43) (w 0x129a260c54d0981 0x161424644a78a06 0x133e2c284ce891b 0x1332170c58505c1)) (q (w 0x161c26944cd8b0e 0x12862bb84a089a7 0x1432264c5770991 0x15dc2ab45038aee) (w 0x145e2bb85168a1b 0x2a284c5650a11 0x15940b3400b8aca 0x14462b2851082cf))) (q (q (w 0x142a25cc5430971 0x150c2a0450b8a86 0x123e2a1848e8a4b 0x12ea289c5430a25) (w 0x13d425544bb89ea 0x137627a84dc8957 0x72137c26f0039 0x196c00e421f843e)) (q (w 0x85610a801c89eb 0x72110c2210039 0x9d400e426984d2 0x150630a801c84eb) (w 0x722a1c6510039 0x199c00e454d8c8a 0x159632f801c8aaf 0x722b7c6490039)))) (q (q (q (w 0x193400e45718caa 0x15d6316801c8ae7 0x722bbc5ab0039 0x6c13c401d8b7e) (w 0x15fe2f982788037 0x9e2009c01304f1 0x18142bf4017802e 0x13d630184f484f3)) (q (w 0x150210ac5f10429 0x17fc2a145418bd2 0x15362fb854c8a87 0x15922abc60f0aad) (w 0x17ec2b745658c0e 0x15c630085708adf 0x15d22b9c5fd0ae5 0x168c2bb45758bda))) (q (q (w 0x762db801c8aef 0x15fe0fa81f70b99 0x4c00b801b0cc5 0x13c40ea45858d66) (w 0x83a2c6c5a10b0f 0x18da2cbc44f0ec2 0x18d22d1c63d0806 0x1aea2d5c63d079e)) (q (w 0x19d22dbc6a3079e 0x1a9a2dfc66d079e 0x16ea2f8c3c5079e 0xe3a2f9c1f703fa) (w 0x1b8436145fd857a 0x1816200846c8c07 0x181e16d82d90f31 0x73230ac7c905dd)))))) (q (q (q (q (q (w 0x18b63a9870b0ed6 0x1162322c0cf0f79 0xacc132445986a6 0xdcc19d42af855e) (w 0x3dc070809e8677 0x1c041bf409f817e 0xc641a984590c93 0x7160e281d48c9b)) (q (w 0xf443504651819e 0xd4c1bf465587aa 0x1b1c174465b8632 0x151c2a2870b0dd6) (w 0x10d40ea465f86fe 0x8040b384f28ccf 0x2e00584a88403 0x74a051c0a3091d))) (q (q (w 0x19404944f38866 0x1843ec406580da 0xace159838480db 0x752322c0d70c89) (w 0x38c392470181aa 0x1d86261811a8e4b 0x1bac08247998b42 0x153c2a284f1020b)) (q (w 0x1f2619183848f37 0xf6c1f084630d69 0x1f6e22987be8fb3 0x146a3aec0e30eb9) (w 0xdd418147dd8386 0x1f8622b84648fbf 0x1f8e032806d0cc5 0x198a3f2c3e90f45)))) (q (q (q (w 0x11b23f3c0e101c6 0x85c17347e9831e 0x13cc3f447eb8436 0x133c28e44f3831a) (w 0x904180451d856e 0xfd60bd83f48fdb 0x76226ec4dd04c9 0x5e423347ef831a)) (q (w 0x1f860f787e08fe3 0x3c2005c00b0179 0x181a02dc05b0166 0x1fac17482ef044a) (w 0x1fd612083bc8fe7 0xf6c1fa84d70abd 0x157e22d846e87eb 0x11aa3fbc241076d))) (q (q (w 0x11ae1ac83830536 0x12723fcc1ef041d 0x5c2a1405780ae 0x1fc224ec0130036) (w 0xd6423747f182f6 0x1ff622d846c8ff7 0xb0420882470555 0x882155c3750102)) (q (w 0x15741f942c18036 0x159c20747ff8a26 0x20061f3842e8acf 0x842401c15503c1) (w 0x5c2b748058a02 0x201e341801b0026 0x1fe23f1c1290fc5 0x11ba3c6c7e10f1a))))) (q (q (q (q (w 0x140410748098c92 0x1c16382820e9017 0x83a406c2d905cd 0x3c2407c19309f6) (w 0x128c03c43a7874e 0x416367810480f3 0x204610884a389ee 0x1612409c24104ad)) (q (w 0x1aa240ac2bb058a 0x19243604817878e 0x20661d382108c93 0x1e3e19481fd0f1d) (w 0x144a3d7c7af041d 0x194240dc35906a6 0xd4c28a481d89da 0x2bc32f481f86b2))) (q (q (w 0x16842384821864a 0x2096191837e9047 0xc84413c2b50709 0x20ae35f83829053) (w 0xb0611f82430581 0x1abc00d80170ac9 0x20be36781d4905b 0x8bc12c483189ee)) (q (w 0x32c12083029067 0xa2411a8254906b 0xedc0cb8152906f 0x64c3e14839877a) (w 0x95c019824e8f87 0x20ee11a824e8067 0x23a41ec43f1005 0x105203fc1b300fe)))) (q (q (q (w 0x67c108408f854e 0x20fe3f586428367 0xfcc114850b0ab9 0x5fe174817f005a) (w 0x1c2c1f782250d89 0x5240e943f38db2 0x15760d282128a17 0x1faa362c37908fd)) (q (w 0x2cc17748418e56 0x7dc2314843844e 0x211e15c8396908b 0x664041484986e2) (w 0x9c41b58127024a 0x49628d85988107 0xbe2024c0490095 0xbe2025c5450d9a))) (q (q (w 0x12c1bf41278862 0x18741e786248097 0x121428282288333 0xedc0c583b884e3) (w 0x1416167842e8317 0xc6c1a882dd0095 0x7ec3f882129097 0x114c37c846c8fe3)) (q (w 0x213e1678396909b 0xc36185830d05d1 0xbea428c13703a5 0x12e407a485381b6) (w 0x2140d2811909aa 0x4bc07785a90422 0x113a42ac5bd0bde 0x86442987758eea)))))))) (q (q (q (q (q (q (q (w 0xf3c32748578436 0x86c05a876290b3 0x1b3c2bc4763842e 0x75442ec44f10b7) (w 0x732430c1bd10bf 0x20bc26f4863837a 0x16f40fa80ad10c6 0x32c0de80e501f2)) (q (w 0x146a417c313060a 0x274417486588a6 0x18aa417c313060a 0x20be4178867887e) (w 0xc9430ac61501d5 0xd6c3cc4869815e 0x12d4075486b8dae 0x21be19187ea90db))) (q (q (w 0xd8c438c6e105fd 0x2bc19282ee90e7 0x21de1ab86e090eb 0x86410d885301b6) (w 0x8343da846c90f3 0x13e42cc85890f6b 0x6f40fb851b0ada 0x21ee229821d0436)) (q (w 0x21f610d821910a5 0x14e425a80af0db9 0x21fe07c85bd10fa 0xd8c17f87610a71) (w 0x86443f85d501be 0x190a3b0c0f30436 0x1d863b0887f887a 0x191a3f5c32d0fd5)))) (q (q (q (w 0x15e23b0c82f0ec2 0x21ba3cac44f0f2a 0x21942bd482f8e56 0x6f410e821b089e) (w 0x22062bc844e90cb 0xc4c1c948838ada 0x8c417843118622 0x10841fa40c5818a)) (q (w 0x5e40f581c9074a 0x1e7c108820f031a 0x13c4385855105d6 0x113c2c1857b0a02) (w 0x1114321864f0c56 0x17bc10d84430882 0x199412d821d042e 0x96e16883908393))) (q (q (w 0x7263b081c90cc1 0x86c229856d0f11 0xe960fb81bd043a 0x1d8433088650391) (w 0x215c182864687eb 0x16f407c80fb01ca 0x113c2bd870b0fd6 0x18ac22586430626)) (q (w 0x1d8433081c907ea 0x1334042807881f7 0x1fbc077811903f6 0x12d4261820f0ff2) (w 0x1cbc2c1850109e2 0x195c2f7825f089e 0x11f2003c0d5000e 0x1e61c98391059e))))) (q (q (q (q (w 0x7f4042c32d0f59 0x86c10c87948233 0x97e2c1844e8393 0x87410d81e50fb9) (w 0x7dc2b687a48627 0xfd610e821b037a 0x37c10d821910e5 0x154642086428843)) (q (w 0x1d8600d80130429 0x1d640e64789857a 0x1e5605c81cc8eb3 0xbea3d2c581089d) (w 0xb243c447dd8eea 0x27409180e48f13 0xf1432987ed0e26 0x20ee019883a8247))) (q (q (w 0x18ac3b184470c85 0x48c32348418892 0x48e420864f10ae 0x18aa2c3c5870a71) (w 0x110c3218763088a 0xc4c0bc82009083 0x1cbc432c20f09e6 0x13c438586eb10ea)) (q (w 0x160c2bd85790a02 0x184a439c763089e 0x50c0ab819b02c2 0x3c4029879f0422) (w 0x4ec28084f1096a 0x2d4175875b0a5e 0x19820abc2170436 0x2216091875b8872)))) (q (q (q (w 0x221e06a879b06fd 0x1d62444c1bd0e01 0x1d6610b821b0172 0x83c27c870b10e9) (w 0x22360f4880a9117 0x19821fac45307e9 0x1eb2447c123087a 0x20c4107489183ee)) (q (w 0x22560fe85bc9127 0x114c2b681bd10cd 0x149c332821d0436 0x190c332864b10de) (w 0x225e120828890df 0x223c091886f0cc1 0x19643c4486f910a 0x114c09286c08f13))) (q (q (w 0x6f410e821b069e 0x22660de851a911f 0x42418b84e90b79 0x42623d8397071e) (w 0x191a17fc0db05fd 0x6ac402487d90fa 0x86c10c82fe900b 0xdbc44485d485ff)) (q (w 0x124c27882ff0c8e 0x86c0de84370a46 0x226e1a78453043a 0x6f421b489d90ce) (w 0x10de229821d0436 0x197244fc7890211 0x76c309889f100a 0x10dc3158539113a)))))) (q (q (q (q (q (w 0x90443e48058926 0x19741e586531072 0x22740ed889f0c26 0x3ec4428665100a) (w 0x3ee091866110de 0x3ec091c3a50c55 0xc1207dc8850cca 0x18aa027c301009e)) (q (w 0x1d7c21b43a583b6 0x85c10d80b505d6 0x46c26084ee900b 0x1752260c0d50f8a) (w 0xd3c0a384c10eba 0x184c44783a48983 0xe9602780f30982 0xe94260c4390cc9))) (q (q (w 0x13418343a581f6 0x13612483bd0492 0x92607d83a50ca6 0x544047c08f04ad) (w 0x9141de8049076e 0x54643c864b08f6 0x10f421d8049106d 0xe4a1d2c00d048a)) (q (w 0xc5c1a785d50256 0xb9c3d386ed0b7a 0x192c3af84930fd6 0x190c3328535086e) (w 0x10fc21e84390c56 0x85c10d821902a2 0x546124864701f6 0x21c221bc34f071d)))) (q (q (q (w 0xb3c06d8109069e 0x76c30983cb0cba 0x1304091821b0432 0x191c0a886530c96) (w 0x21e432341098492 0x1b02084c1090492 0x724330412386ae 0x1c942ea41518212)) (q (w 0x72636086d7069e 0x1992124c43310bd 0x21ca0e4c4430392 0x85c32b85ef105e) (w 0x72229ac1090cc2 0x190c22785790dd6 0x19840a886470a6a 0x220a0a8c0fb0212))) (q (q (w 0x72610e821b037a 0x14d632187630c55 0x842376c34f0d81 0x17be32b85ef10ca) (w 0x1d7608488410cc1 0x17543b1c36f0e49 0x3cc42b8647000e 0x192c3ae86610cca)) (q (w 0x1e07d810902a2 0x213207dc2c30721 0x12cc3d241098806 0x20fa3aec0ef02a3) (w 0x11ba3d2c3170682 0x19943d3c4530df2 0xe441cc834f08f2 0x1e2600b87888fd7))))) (q (q (q (q (w 0x83c0d9831310a9 0x4bc2ea85a901aa 0xbac05785bd0256 0x140425a84c30e16) (w 0x195c10d85830af6 0x113c13182170012 0x1fac22580098c86 0xcfc0044263859e)) (q (w 0xc4e0cd872e8013 0x2002004c00904c5 0x7f410984670336 0x1c2c36c87a50b7a) (w 0x113c2c1857b0a02 0xe2c18b80090cca 0x1d82004c263071a 0x1cb4109438b802e))) (q (q (w 0xaf432c8788871b 0xc5c19a855088cf 0x195e14584668aa3 0x1b6423287a51129) (w 0x19942bd84530e16 0x1cb618b8479089e 0x20fc19f86ed0cc9 0x15ec2bc870b0dd6)) (q (w 0x1cb41cb844f062e 0x2413185510cae 0x98e32c838a8013 0xe421c5c1e90221) (w 0xda418a455186e2 0x197422488588caf 0xd143f540098012 0x2429a472d8592)))) (q (q (q (w 0xda41b682628a6b 0x1e2622185348ec3 0x444087818700e5 0xe4405082d105e2) (w 0x19940fb888f039a 0x113c2c1849b0f12 0x2431581bd000e 0x1cba039c5350682)) (q (w 0x1cc09785a9035a 0x13ac124851a80e7 0x4ac2ea870101aa 0x191a087c21d0436) (w 0x1b341a7836905ee 0x8642278579062a 0x1fac23380070436 0x6f4087872d0682))) (q (q (w 0x1cc32e80090c56 0x7d437940738a6a 0x126c03985bd037a 0x24315844f0b06) (w 0x16f40ff87588013 0xd0c1a2866500e7 0x1e44373410f862e 0x9041df411181be)) (q (w 0x199443d865c830f 0x1d6a1dfc47708f6 0x226c33244678012 0xcf408786428a37) (w 0x43c28d838e821f 0x19840de83bf08ce 0x7ec3d9410f8012 0xd14095839088cf))))))) (q (q (q (q (q (q (w 0x198408788668a37 0x36c372410f8012 0xc5c19c80728a6b 0x18ac43d866480e7) (w 0x24330843f0872 0xe3c1a784728b53 0x114c290859b00e6 0x6f4200841104c6)) (q (w 0x18ac32186650306 0x10fc21e84390876 0x87610e821b0cb2 0xdac088c1110ba9) (w 0x10461a7821b0432 0x104413183710221 0x191c1a7821b0432 0x13c40ec41118ec2))) (q (q (w 0x36c24c82fe8823 0x18ac0ed8613028e 0xd3c3b086470222 0xcfc1fa86648223) (w 0x7dc33242ff862e 0x14bc24d81cd0872 0xbfc32180b505da 0x2433082170436)) (q (w 0x10fc31581bd062e 0x8743298111071e 0x198408785a90cba 0xefc433410f8012) (w 0x43e0048661021e 0x13602682411071 0x1ca088c2b904c5 0xc543158643037a)))) (q (q (q (w 0x1c088843f087a 0x130408780090cc2 0x1752003c0090cc2 0x191c131836b0842) (w 0x43c0038761054a 0x2622986da800f 0x1e08782c3000d 0x72a039c2070849)) (q (w 0x13c4411410f83ee 0x87638184708223 0x18ac21c88050cc9 0x24a131c87f087e) (w 0xb36166809380de 0x1c2c37588750bdd 0x15ec2bc850109e2 0x20bc10b844f0b06))) (q (q (w 0x98c33080070c96 0x112c321400782ae 0x110c3324157800e 0x724003864308a6) (w 0x98c33081570c56 0x55e1678258800f 0x1b720e4c1f7041d 0x1b8c0eb4263816a)) (q (w 0x4c00d854c83af 0x1f7217fc673002e 0xc2c13243bf85ae 0x2ec24843f5850e) (w 0xcdc32b40bb8152 0xae416180168843 0x36c37181d488e7 0x20b224cc6cd0d9e))))) (q (q (q (q (w 0x1dc2260c6af0026 0x4dc087452186ae 0x203c075410f8266 0x1740d488188267) (w 0x5460a880ea8a5f 0xbe22cdc2cf0855 0x17407845a98e3a 0x4d442e81d280bb)) (q (w 0x11b209bc609026e 0x20f42f345bd89da 0x1b0209bc13703b6 0x43c2f545d58dd6) (w 0x2142087c753026e 0x43e09a810f09d6 0x17aa159c3210565 0x137a2f3c1370faa))) (q (q (w 0x17ac09a85e70f56 0x110c2fa4135826e 0x43e087860d026a 0xe6209ac4f10f3d) (w 0x9fc1994137854a 0x179e3c285048667 0x10ba2f5c85d0f3d 0xfd22f7c3f90592)) (q (w 0xcac1f943f587b6 0xf341e9869887e7 0x189c03485b48beb 0x189c03186628c13) (w 0xc64190826480c7 0x43c05580a28c1b 0x2ae08782708147 0x75e36786cd03ad)))) (q (q (q (w 0x3b20f1c1e303a5 0x1a7424e427181b6 0x195e06882f8893b 0x2ac132831d05cd) (w 0xb9a36dc10f0922 0x1b64385832b050a 0x4de09b8392850b 0x8322bec57d089d)) (q (w 0x1c3a373c1bd1062 0x92423647018482 0x143e287823c8493 0x43c1ae83610e95) (w 0xe0c13f837e8e07 0x1cb608787368e3b 0x181a242c10f0909 0x43c2484607821e))) (q (q (w 0x1cde08787bc8923 0x1352247c10f091d 0x43c26b44d5821e 0x1d6608787b089af) (w 0x1332246c10f0919 0x43c0b344cd821e 0x1d6e08787f282cf 0x8023a5c10f0e95)) (q (w 0x43c0054201821e 0x191608786448017 0x1dea05dc10f0175 0x532087c35b0ece) (w 0xeb4265c48f0996 0x47402084908ec3 0x2dc08080a70236 0x46c020811c814f)))))) (q (q (q (q (q (w 0xccc05480bb01ea 0x133c25d853b014e 0xe0c38e829b04ca 0x13dc25f83dd06fe) (w 0x1352020c4ff0a96 0x6943a540a7891e 0x1c02040a98a3a 0x11bc22d810f041e)) (q (w 0xd6c23886c108b2 0x2de05a877a8083 0x104080c80b0b41 0x17c242849e8083) (w 0x50424784c4821f 0x4c00b85728283 0x9920d2c6910036 0xac0a043338922))) (q (q (w 0x1452015c1cb039a 0x103a0a0c35506a2 0x7d43ca41cb831e 0xbc40188250881f) (w 0x111c34e44858462 0x12ee11b83ba893f 0xf941dc8051076d 0x1454281823c80a3)) (q (w 0x9b41e2849c847b 0x1e7a136c27704e6 0x114c36f4273828e 0x1b041af872c84ef) (w 0xbc0e844bf88da 0x133e06d82fc898b 0x122a281c4910a1d 0x160c2bc84f10d9a)))) (q (q (q (w 0x50c11b80db089e 0x1fdc34183b9076e 0x1440a9450f87ca 0xb5421340518772) (w 0xf940c5869108f6 0xc4c359415387c6 0x5bc0dc81bb02a6 0x36c408415382e6)) (q (w 0x21dc17e416f86ae 0xa6419941b986ae 0x54e0ad81528377 0x36c0adc66710a5) (w 0x15e4366858309e2 0xf940a983b88533 0x7dc22086b682a7 0x113c2c185010f0a))) (q (q (w 0x9b60a986a504da 0xf1429dc4490d39 0x1a9413686678c76 0xf1424f415382a6) (w 0x7ac0f984d684db 0x1a76388820c893f 0x1adc31d81f70d96 0x1c460cd8439087e)) (q (w 0x1c443c4c43d0ce5 0x207a0a9c1530d66 0xc7423047118e6e 0xf2c352479188aa) (w 0x1e9621c86b68f2b 0x1460b983e500a1 0x7dc0de80b70f11 0x5ce3d281db0c76))))) (q (q (q (q (w 0x5cc31180510f29 0xf940a984290d5e 0x1634238405187c6 0xd5c06d88770dc6) (w 0x75404a802a82e7 0x52c0de8273039a 0x7dc3cf84670f7e 0x168424d84f108a6)) (q (w 0xae13b85990db2 0x6e437183b10f2d 0x36c0b9835710ee 0x6e618d872c812b) (w 0x18b2028c45100a1 0x1b8c2c64277816a 0x36c36086e10b1b 0x133e1ab84ce8c47))) (q (q (w 0x162a362c45d0d89 0x14436247898682 0x1b142cd86908d8b 0x1abc0a983e307ca) (w 0x54c1f183e50852 0x2d4333459b8d5e 0x110c33980510d66 0x160c25a86b701e2)) (q (w 0x199e1f287f70d4a 0x181c05d850705d5 0x19cc31d83210c1a 0x1a941e2826d0a76) (w 0x1fdc2d9805900aa 0x19641ec82d30cce 0x54c21580510d66 0x15ec38583e307ca)))) (q (q (q (w 0xc2c1ac83570d06 0x16042a583850706 0x1a44215844f055a 0x54c1f183e508f2) (w 0x1adc02886b30d5e 0xf94357859b0852 0x118205dc15307c6 0x135c15741538656)) (q (w 0x34406c849084db 0x7ec0d3820c87b3 0x17c250875887c7 0xf96194837e80bf) (w 0x122e01f803d0915 0xb441ca44a181b6 0x53426684c68a77 0xf2428786a4898f))) (q (q (w 0x14602886b30176 0x76205dc2d70509 0xc9c41344cd8286 0xbdc14f87148a1f) (w 0x14f4198429f86c2 0x11542be45118a22 0xfc4231457d863a 0x99432884908b37)) (q (w 0xc3414182270942 0xa7417482eb04e2 0x36c36182d710a6 0x115e22b846284e3) (w 0x141a2d9c0270155 0xbec076829d004e 0xbac14186c3061a 0x76231dc2d705d2))))))))) (q (q (q (q (q (q (q (q (w 0x140c12486598762 0x4fc0e84667853a 0x7ec2cd413f83e6 0x19ce167824e8b37) (w 0x15b222bc1ef08ad 0x1424114456d83ca 0x8a614183310a7a 0xcc6195831d0a29)) (q (w 0xba417582830155 0x14260f9820c8157 0x5d206ec0dd0389 0x144104417580a2) (w 0x80e0288202838b 0x4a0c1c0510305 0x14400b401380a2 0x6e028801a802f))) (q (q (w 0x11ca104c0510581 0x9f41c2405180a2 0x11ce0e1856c8583 0x155a29ec0130ae9) (w 0x144009856d8036 0x15c2028c2c30572 0x1a0e009801b002e 0x14f600d80170a79)) (q (w 0x1a46009801b0a81 0x15b600980170ad9 0x1a960f581f309a9 0x18ca357c1fd0b71) (w 0x2d431e46b3816a 0x6c40da81748d6f 0x9c406d863a8d8b 0x2ae01780aa84e3)))) (q (q (q (w 0x9c2348c0170d21 0x13c425a870b0d9a 0x9c62c1857b0af2 0x1e5605280b30921) (w 0x14f23cbc40708d9 0x8323d2c36b06e2 0x1c5c1dc47ab8fd2 0x1ec605785ca8e2f)) (q (w 0xe623d9c3390b09 0x161216ac47905aa 0x89428847bd86e2 0xd5c43b86c28f7f) (w 0x18ea3eec0db0fab 0x13bc38584b30926 0x13ac0ea47eb89d6 0x70c09287fc8fe7))) (q (q (w 0x1d040ea412588b6 0x1c0a400c6eb0e83 0xd1400d480587e2 0x1284076480b8672) (w 0x1f0e3e180ee901f 0x1f1a408c1a10421 0xd143d947c780a6 0xcdc1a1853c8f67)) (q (w 0x1b2c38485349033 0xeee20083ba8e13 0x161220dc41b1089 0xc743a548238586) (w 0xb1421748278656 0x8ec11c8332885f 0xeee11b83ba8667 0xba2416c1ad0421))))) (q (q (q (q (w 0x1c2c20782eb0f7e 0xbc11447bf8ea6 0x103c0e782eb05d2 0x75427587530e16) (w 0x1b0a0e7c1bd05ae 0x67c39942298b0e 0xd743df87f28b0f 0x1efe0de82d706c2)) (q (w 0x1fce19b83430b09 0x7420e7c35d039d 0x1d4c385862d0156 0x36c0de82288157) (w 0x103c3db82628453 0x1efc0e74263837a 0x1ede06d86d4839f 0xedc0a182370f41))) (q (q (w 0x10040c543b98772 0x1cf41d082ea8f43 0x1f5c0cc47bf8e16 0x1a4c1e7868a8333) (w 0x1dd63ba86c28faf 0xef2417c3cf0a85 0x110435048318e2e 0x21061e186a0907f)) (q (w 0x1a623bac0db0ee9 0x742428c69f0792 0x1c9c3b348558742 0xeee0a183ba90af) (w 0x187a42cc3cb0d31 0x1d3c3d2485d8786 0x1d3e42488190726 0xd34163806f052d)))) (q (q (q (w 0x1dea1a6c3fb045a 0x1a740e647a590ae 0x11e42f7469d837a 0x1e2609587888bdf) (w 0x181a427c47b109d 0x864281421b8436 0x16ce10c85b28a07 0x8f210bc2170a0d)) (q (w 0x864199423d8432 0x141e10d86da8667 0x16ca303c2190ccd 0xf7c29145b3807e) (w 0x14d40e784f107c2 0x1c16b81bd0452 0x18fc22e80db0faa 0xdac3de41cf8872))) (q (q (w 0x73c22e86f68453 0xb0c15c8012839f 0x148e3d2820e87bf 0x94a333c43903c1) (w 0x1b6e077825380a6 0xe523d2c0af0b71 0x13b40ec43958256 0x1f5637785e28f7b)) (q (w 0x1b340c984a101dd 0x128627b84fb0d9e 0x214c0ec80450a05 0x37416b80b301b6) (w 0x102c088850a90af 0x217e1e186368223 0x21960e787dd0d65 0x1bbc2e9812b0e9d)))))) (q (q (q (q (q (w 0x11dc0e780b50f72 0x199e33381db10ca 0x1bbe0d381a109ad 0x199c31f80b5039d) (w 0xf4c2a141cf888a 0x18741e2861e8ccf 0xae42a845f58bea 0x1d3e1b088568aa3)) (q (w 0x13c43ba80db0c76 0x15ec3858583096a 0x18ee22785790d9a 0x215e31a83c50c6d) (w 0x14d2398c7310d19 0x1d3c3ba486589e2 0x15e4366858309e2 0xf14300474f889e))) (q (q (w 0xf7412447758bfe 0x113c2bc82710dd6 0x219e0e780db000e 0x8ec27886eb0c0d) (w 0xefc3a785830af2 0x2940598603089e 0x73e0e780db10ce 0x18da2f8c5f110a1)) (q (w 0x1222301c63d0792 0x1afc0754489827a 0x14de29b82f68c0f 0x135235fc72106fd) (w 0x7323a7c1ed03f2 0x12ec14c4851837e 0x1bac124844f0802 0x36c36784cd01b6)))) (q (q (q (w 0x16a2266c8810977 0x133e26781d70776 0x84a433c0c10cc5 0x5de0f981d102ee) (w 0x36c36686eb099d 0x69c34e44cf86ae 0x1b142f741a783e6 0x21be0d6838c8d8b)) (q (w 0x14821a5c34b0ad1 0x133c2bc452181b6 0x13b43b84569889e 0x21c621c81de89db) (w 0xbe2415c82b01dd 0x195a16ec35d05ba 0x1f404642df85be 0x195e082888080fb))) (q (q (w 0x159a439c4f10dc9 0xf1434d456789ae 0x158e264856290f3 0x32243ec2b9071d) (w 0x14fc29a487f8132 0x6760ce82108a7f 0x37c370858d0ee1 0x1b42a040df86c6)) (q (w 0x8f2032c12900ca 0x10e17b82f90086 0x1b611b82f50db5 0x144c10788110e9d) (w 0x1bac366852085eb 0x1d3a17bc44f0af2 0xb1400940a38146 0x4bc12d458d8576))))) (q (q (q (q (w 0x6bc24684d88db7 0x25443b81268ee3 0x1eba04ac35701b6 0x1c342c7412783ee) (w 0x1a5c23d86ba8b1f 0x164c20d846c8e1b 0x1a7426f849b0dd6 0x1a7622981bd039a)) (q (w 0x2740f3810701f9 0x26c01c40fd8242 0x8840b68189030a 0x13c1fe824b049a) (w 0x3f423484410602 0xe6182809d0242 0xe4c135809b8842 0xcdc1c782cf0c16))) (q (q (w 0x10e43a281cf0d0e 0x1d1c0fa838c81fb 0x16b41678675035a 0x5b60e784430b82) (w 0x7d4167886f0d09 0xc142e185af0c62 0x5b422283150242 0xe3c095812d01fa)) (q (w 0x1a1207ec3370726 0x5ac01c867d079e 0xc54083846907fa 0xb3c22081cf04d6) (w 0xe4c1c782d10262 0x1a1a01cc0fd066e 0xb3c21c860b0136 0xcdc1c7839304d6)))) (q (q (q (w 0x1d1201cc039039e 0xb3c22184410b7e 0xe619b838f0072 0x26e21a81c10155) (w 0x18c201cc3690071 0x1532055c62f039e 0x542fd8443039e 0xc0207ec0190022)) (q (w 0xdb443e4107847e 0x41e1b681068263 0x19ca0b6c36d108d 0x4c260821f0412) (w 0xbfa0c2c0170036 0x3920e0c807039e 0x9c17741e7801a 0x153c25a80b301e2))) (q (q (w 0x3aa0fac5470e16 0x1244011c0ef0046 0x13ec36781930ca2 0xec3ad424b89ee) (w 0x93642180eb01e2 0xba401d80270435 0xbfe07580f105de 0xff60cf81a10a39)) (q (w 0x1cbc227885b0fdd 0x70c01e80a68843 0x7540ec802301de 0x13c432884b50842) (w 0x13ca210c44f0b06 0x88418044c18df2 0x170e0fb820c8a3b 0x19aa29fc1bd0a7d))))))) (q (q (q (q (q (q (w 0xef237cc1cf0886 0x17ec12087478272 0x2ae22180aa8eb7 0x201e1a2833904f1) (w 0xd9a408c4011099 0xd1407d45318a62 0x17fe21d85fe81f7 0x5c409c84191061)) (q (w 0x20c41e185709063 0x17fc00a80110032 0x20c60d682128bff 0x1d1a3dac4530f69) (w 0x10641e486010e2e 0x17fc33181710272 0x4e600a80190022 0x15c22ffc2d10b15))) (q (q (w 0x11921e0c1430782 0x1a412a4717863a 0x6f40fb88928e8f 0x1d4420083c09087) (w 0x4e411087330b2a 0xf0610884f70dd6 0xf043a8c34f0a39 0x1d42423c1390356)) (q (w 0x1d1c2bb47518272 0x15043a883c1035a 0x4e4110821f108e 0x294059848e8783) (w 0xedc0cb84148e8f 0x112424e4197877a 0xf543314415879e 0x10ec1e8854287ab)))) (q (q (q (w 0x20bc33143d587aa 0x20c224ec43d088e 0x15dc05a81f7074e 0x155c12a805300d2) (w 0x150424e854d0382 0xf04110821f07aa 0x4e4134826f04ea 0x7040ed85748383)) (q (w 0xf560cb8570874f 0x9d41d384150cc5 0x15d409c826904de 0xf2c1ea41c18382) (w 0x88420c81c10a82 0x13a09cc13904de 0xda402741c186da 0xf5621882fa874f))) (q (q (w 0x1c06e85350015 0x186030807c8017 0xc1203ec32f0e95 0x91c37e441586e6) (w 0x12761b48304848f 0x8f237ec3ff0a09 0x11ec1c7423d853a 0x9043394751857a)) (q (w 0x20be1a083908ce7 0x1dea418c439107d 0x20fe0fe81bd015a 0x4a390c7210709) (w 0x16aa104c209047e 0xa2c29e48478882 0x1eb2152c30f054a 0xf2c31e430f8be6))))) (q (q (q (q (w 0x216e20288268797 0xf2e31b83cb0c21 0x1472308c8710c81 0x147618280e301c2) (w 0x1fdc0a7815d011d 0x7741208419077a 0x217e120885e811f 0x188a296c52d0a0d)) (q (w 0x8ac29e486f86ae 0x91e12386730e02 0x91e123844710ad 0x32c40980530eb9) (w 0xab43a4487d8e26 0x215c3f6834f10fa 0x111c2d54749888e 0x1d24319824710af))) (q (q (w 0x1d260cd842a848f 0x1c8215dc2bb108d 0x1c863198317055a 0xe3215dc2bb1032) (w 0x18f419c81ad0be6 0xa2c15c82cf0a7a 0x190439082d10b4e 0xae429e42bb8576)) (q (w 0xe061ad83808e43 0x1ba2390c28b0e41 0xce431785f30f72 0x114c18b8721066a) (w 0x21b42c946e98c22 0x17cc3dc80cb08ca 0xcd419c83050c5e 0x1c863088453062e)))) (q (q (q (w 0x14f4151c2a30601 0xa9437486310e42 0x3c2374c6330516 0xa602c808b0052) (w 0xc5c1ab837d0245 0x22e30886e9055a 0x1cb4091c4350509 0xa16229846d03aa)) (q (w 0x10f431787f10fc2 0x140427886d90dd6 0xe142a785470a8a 0xc2418b82ad0c56) (w 0xc0412086370196 0x18c4151853d060a 0x18fc30886e90116 0x22e14582a50576))) (q (q (w 0x195a123c2470c7d 0x1174308428b81aa 0x1c7c1ac824c8547 0xdd429e424d864a) (w 0x3842ba42a586e6 0xb601682168577 0xc2620087f70b45 0xb6173802d05d1)) (q (w 0xa5a145c35b0515 0xe4a038c22f00e2 0xb2045c3970116 0xaea016c2d706a2) (w 0x4a42f940e381c6 0x8be1bf835b0ba6 0x14f215dc35b06fd 0x91a1a8c36906da)))))) (q (q (q (q (q (w 0xb1c0304247887a 0xb1e0fe85c080c3 0x186209cc1390ac9 0x1a1a1bac617039e) (w 0x9621bec677039e 0x122a1c9c22b058a 0x15e4366858309e2 0xa641d781d8872f)) (q (w 0xebe2c184f101b6 0x7ec106817b08c5 0xcd419e8584841b 0x159616b87cc8917) (w 0xaa2bac12d0bfd 0xf742b3402b90f6 0x61613c81848acf 0x2a6054816507f9))) (q (q (w 0x59635583c50d45 0x12d407685b3077d 0x1c2c17482830b06 0x1d9416b844f0af6) (w 0x9c6003827087fb 0x1b0c001829d042d 0x15e436683bf07fa 0x2d43204003889e)) (q (w 0x73c22485b687fb 0x16cc1fe82708b67 0x9c60e7844f0d6a 0xe8404d80d90005) (w 0x7440e687650506 0x2d4271857d0fb2 0x160c24d800703ee 0x73c227857b0db2)))) (q (q (q (w 0x36c0a8400384e2 0x140c01f80ee8137 0xa7404d80b3014a 0xea406d83bf0d86) (w 0x1b342c184b50be2 0x180a04dc44f0af2 0x26c00184cd0892 0x1e440bf880c8007)) (q (w 0xb5c12e831d0afa 0x113c2bd86d90e16 0xce41b583948137 0x9761d7844e82ff) (w 0x11b41d783dd0c75 0x1082138c5790dd6 0x974355428383f6 0x157212ec1cf099a))) (q (q (w 0x1c138439583f6 0x9742278453073a 0x94e111825284bb 0x160c25a876501da) (w 0x9c61df8237089e 0x1e54281887904c9 0xc74195875d007e 0x294036822305ce)) (q (w 0x86414e82710166 0xb3c16b83bf0d86 0x1c2c2c184b50006 0x113c2bc86cd0af6) (w 0xe0e7825d02ca 0x1e4404d839f1019 0x15ec36c870b063a 0x36c001406d889e))))) (q (q (q (q (w 0x26e3b781828007 0x4e2001c4cd0005 0xc2c23241658026 0x73c336421988aa) (w 0x3bc06b879484bb 0x36c025427181e2 0xe7e0ff86f2873b 0x11f2030c06f00c1)) (q (w 0x4de09b8391057a 0xf9c37586050855 0x114c10787af09ee 0x406080846c857b) (w 0x36c429823d05f1 0xbe61658682847b 0x73c1d0c4430cdd 0xd1c1b4825a875f))) (q (q (w 0x96e09781cf0cfe 0x17c215fc2bf05f1 0x1a0c23b86a9069a 0xafc1c8839906da) (w 0x4bc1a382d504b6 0x96e1d081cf0cfe 0x1a0a15fc3af0cfd 0xfec2f841318262)) (q (w 0x1aa41a384690eae 0x1b142fa42d58872 0x180416a82050be2 0x4c421c86a90882) (w 0x4c615f83470072 0x6b421c872f0d51 0x16c409884790d4e 0x110c30b413184b6)))) (q (q (q (w 0xc44041425b8c52 0x1792028c05105a2 0x14d4444868906de 0x124c1a784ec8107) (w 0x190404180db09de 0x10f43e086788107 0x39216ac36f0bca 0xb3c095838f1016)) (q (w 0xf0c35d870d109e 0x41c35182410d56 0x10ec1808305009e 0x1d4c365857f06f2) (w 0x19e406586e509d6 0x13e16a843d060a 0x1cfa17cc3450ad9 0xc4621e8679016a))) (q (q (w 0x14e2073c00f01cd 0x8dc1a6c85310e6 0xb5c39f843b106e 0x39a1d0c43d0cf2) (w 0x39e34483a1001a 0x3b425787530f7d 0x1a2416b80e700a6 0x10f433c843b0d46)) (q (w 0xc4439f804f0e7e 0x1cfc16a8304809f 0x20c42740e7809e 0x17942e686bb0256) (w 0x1bdc3e082630786 0x10ec351873f089a 0x39c344843d0cf2 0xe640bf82f88107)))))))) (q (q (q (q (q (q (q (w 0x1794095884900a2 0x98c1d285cd0f82 0x1a2404186ab08a2 0x19e439f804f01ce) (w 0x1c6c2f2404f887a 0x32c06d80d50d12 0x16743a0404f809e 0x1462aa855309e2)) (q (w 0x20e127828d1075 0xc52073c0fb0411 0x1af2076c0f90672 0x1a5a07dc04f0006) (w 0xe5a07dc0fb0fba 0xa541ff403b8076 0x5540ee417f8312 0x7bc0e1889282ab))) (q (q (w 0x98e06d84a08313 0xf401f85650179 0x1406d80ef01d6 0x11424b403d8002) (w 0x1b3c36681d903aa 0x59c254803d095a 0x84410781a103fa 0x36c0c4826307c6)) (q (w 0x132436f814c807b 0x84421981a10eb2 0x13fc0ec81d507c6 0x12b425986cf0dd6) (w 0x11630881890c72 0x17e0d681a100bd 0x10cc05d83310a59 0x754005829d0e6e)))) (q (q (q (w 0x126438586d901ba 0x84427b84f90d9e 0x3bc0c4862b00be 0xf4022802301d6) (w 0x7f406d81550c72 0x56a005c61103f6 0x84206ec6cf0d9a 0x2c06e84f700be)) (q (w 0x11401180ef0312 0x36c0aa8639007a 0x992005c61103f6 0x1b641f5829d0432) (w 0x92c3d7849901ba 0x83c21984f709f2 0x18e401e800b1126 0x2e06d86110c56))) (q (q (w 0x98c125832f04c9 0x16ec2f9820f0f5a 0xd742e9808b0256 0x188c06f834f06c2) (w 0x1844315863901b6 0x2e005863d08f6 0xf6289855907ad 0x1de2022c15f0a09)) (q (w 0xaa40c1405f8256 0x14f423d83010876 0xe3c308845d0672 0x2c318847b06a2) (w 0xd441c78317061e 0x11ec00586310c22 0xa4c02281568117 0x1e4407a4045851a))))) (q (q (q (q (w 0x141426a83e70972 0x166c0cd87ef03fa 0x84410786510236 0x140427884c30db2) (w 0x3540c485a10b32 0xdbc2e984530d82 0x18e4022838f069e 0x18bc045847b0c22)) (q (w 0x18c421d8635087a 0x22e16781dd0016 0x1d1c26a411b8796 0x4bc405839082ab) (w 0xf041a8820f0be6 0x8fc31a8233045a 0x95c12c885f0486 0x20b42d382d100d2))) (q (q (w 0x46c23685a10a02 0x18f4229808f0b46 0x184400586310116 0x8cc03382588017) (w 0x23e03388328117 0x174c15d835b0f35 0x18bc19180cb01c6 0x2c3198611048e)) (q (w 0x167c2a5882481c7 0x18bc182834f08de 0x18cc229824701c6 0x174a071c6110016) (w 0xab41808381054a 0x18bc19180330512 0x2c3198611048e 0x114c1a788088237)))) (q (q (q (w 0x1844123862f0646 0xa120adc00b0c66 0x151c2a284f10dd6 0x5241d9415f8a9e) (w 0xad4396874b00a2 0x3e4086822f0b4e 0x82401a80370736 0x22c04782590c6a)) (q (w 0xd640af87c9055a 0x19342dd81e903f6 0x1e3c3d6878d1012 0x17b418280cb01ca) (w 0x34007862b0c72 0x91c317832308a6 0x8dc00586330c22 0x46c0ad82410c6e))) (q (q (w 0x202201ac0e300ce 0xd40ee403786b6 0x1462298036806b 0xd4318886f0c21) (w 0xb9a005c00b0c66 0xb201ac32305ae 0x1b3438585450566 0x1842016c3550a66)) (q (w 0x8c1994067909a 0xd5c3d3402385fa 0x190412386310117 0x2c31f86330546) (w 0xa8c0458640811f 0x22e005863f0c66 0x10a2071c4190611 0x18f423f80f98626)))))) (q (q (q (q (q (w 0x10043d183e701c6 0x113c2bd884d0db2 0x18bc191808b0c62 0x18fc1518641011e) (w 0xa0a045c6330016 0x209a047c20f01aa 0x102c20487a308ae 0x114c42683e7041a)) (q (w 0xa8c16786410856 0x15ec28086d90f3a 0x91c317844f0b06 0x18dc045862b0c72) (w 0x1962071c00b0c7e 0x21342c1829909e2 0x2ac06d8641089e 0x2ae005863f0c62))) (q (q (w 0x2ac071840100cd 0x19e005863f0c6e 0x1f84195831d0ac1 0x20d40ec40ab82c6) (w 0xa8405585670322 0x1bac10686ed0d82 0x15e428084f10db2 0x113c42685830af6)) (q (w 0x133431882470c5e 0x18e4151864108a6 0x2c31f84190c56 0x160a033c0670752) (w 0x18fa055c0db0822 0x38e033800b10ae 0xc3188107032d 0x2c31f80e30c5e)))) (q (q (q (w 0x19c30180670116 0x18ba071c00b0c7e 0x9043188003088e 0x22c005863f0b56) (w 0x19c30180e300ce 0x822005c00b0c7e 0x1404047406784f2 0x5a045c44f0b06)) (q (w 0x1da2047c3a70382 0x110c12e40e388f2 0xd5c3718892821b 0x1e5c3ff411b90ee) (w 0x1b0423682a10e96 0x186094806082b7 0x10e1ab829f0085 0x57e34480fb0cf1))) (q (q (w 0x22220b1c645103d 0xdac07641978d9e 0x7fc196870681db 0x7fe19e873a8383) (w 0x9c13e80d70375 0xe1407882db05b2 0x1f2c43a871f01d6 0x160c25a8325015e)) (q (w 0x16042a5857b0e16 0xc412c41bb889e 0x17dc00185fa8063 0x8be1b486fe8433) (w 0x19ba119c17d03a1 0x1be433d4247816a 0x436086867c8497 0x21120dcc3270371))))) (q (q (q (q (w 0x13c34b425d8866 0x49e229812684c7 0xe62141c6f506fd 0x7ec26b42858596) (w 0x97612e81cc8513 0x2a146c31709c5 0xce40094293907a 0xf9c2f34295868a)) (q (w 0x126c27c8593108a 0xa760fb84530ea6 0x1b0214fc7a90525 0x8f2151c1c90e4e) (w 0x1b3c36684b3101e 0x137c272832b063a 0x36c05a86cb09c6 0x73c07d81f705ae))) (q (q (w 0x7760e381dc847b 0x882152c79b0839 0xca154c2951016 0x7f437d42bb87be) (w 0xb5621f800a8597 0x126122804904a9 0xdda122c6af0c51 0x1d216cc38f00be)) (q (w 0x1d6048808d0302 0x23600d801702c9 0x8720b2c12f0509 0x3540774181880a) (w 0x15c02d80a6850b 0x12d43fc819d0ca2 0x15e003850109e2 0x16e05280b30a0d)))) (q (q (q (w 0x132a053c1eb0ef5 0x14ac06780b1027a 0x6f400388930ef6 0x1684278888885b7) (w 0x19ec347823c85cf 0x5cc334423d8cd6 0xb5421c815f0f52 0xbe63d4866882bf)) (q (w 0xc2611e87a102bd 0xb541d4815f0479 0x3411a8048847b 0x1260ae83bc801b) (w 0x10ec21e800d1072 0xc041b980e482bb 0x3c009823d0e26 0x1004153815d106e))) (q (q (w 0x10f400683b71076 0xea4184400d8876 0xb5c1dc415d85aa 0x62c33d866b01b6) (w 0xd320c5c2d5037a 0x19ec33580db05ae 0x62c200815e847b 0xb5411b8241047a)) (q (w 0x1f1a006c43d001a 0x1c4c44b81430196 0x3421e815d0fea 0x114c2de86e4801b) (w 0x19d423d87d282bb 0x1b9c05a84010336 0x7dc06d853f02ba 0x57e16a8439009e))))))) (q (q (q (q (q (q (w 0x1a14365847b0539 0xb540fb815f0cd2 0x57e21c800d009e 0x170c229841b02b9) (w 0x13ac36786d909ee 0x13c16a80db0a6a 0x1a720aec439001a 0x574334818b816a)) (q (w 0x13c16a81f702be 0x57621e8439001a 0x10f441b80490099 0x90421d87010576) (w 0x232006c00d02ba 0x181c3e440498586 0x5760fb869c809b 0x114c23687270391))) (q (q (w 0x64406b82da82bf 0x7dc0af878b1126 0x16243f2415f837a 0x76c0054237862e) (w 0x140410781f7047b 0x13c1a786c10b42 0x17741b7867c854f 0xa9e21c82a685b7)) (q (w 0x1db40ca81690df9 0x5a6167883b0306 0xe3a0c1c1f70eed 0x11ec1678169008a) (w 0xe8c3b54045801a 0x1b640e881cd08c6 0x2d40c187530e16 0x1a7a0c1c1f708a6)))) (q (q (q (w 0x1140c186990056 0x60e027800d0876 0xe42070c0e10609 0x7dc0c54195851a) (w 0x10e415381828317 0xac33a4183847a 0x19bc21d8045051b 0x2c21c804f001a)) (q (w 0x10f4153818303b6 0x60e1e1868c808b 0x8720edc3c30cfd 0x9b6201811104da) (w 0x7620b2c34502c9 0x111c0cc42a78292 0x52c0aa43098c4e 0xb0417f414b8292))) (q (q (w 0x16e43d28875064a 0x1c0415d41558c42 0xd640aa86168583 0xdec20f846082ab) (w 0x1b6436683d505fa 0x113a187c4af095a 0xee00686270076 0xc8c17d802d0739)) (q (w 0x18840fe80bd05ae 0x118a002c0d9000a 0x13e436686d907aa 0x12016c21309ee) (w 0xc3c075802d03ee 0x36442582af0956 0x187c1e186210c26 0x189420f84230076))))) (q (q (q (q (w 0x343134005807e 0x160411d844f0c3e 0x1407784b3061e 0x620c800101b2) (w 0x160c2bc84f11001 0x16e41228084800b 0x112c005402d88ba 0xfe063800a8077)) (q (w 0x21622e824503ee 0x38a05ec36d0ea1 0x1ea430b40e38592 0x1522109c629087a) (w 0x168432284f10fde 0x15040a4846d003e 0x7bc392874b0e5a 0x207c1ac809f03f6))) (q (q (w 0xb43d6864d069e 0x112c30b83230c92 0x187c13d86210c26 0xb60058453001a) (w 0x152c412843d0c2d 0x17441ad86c10b3e 0x18a4109802d0c52 0x152c27083e4805b)) (q (w 0x31c2dc820f09fe 0x187a042c00b010a 0x16e2063c00d012a 0x21604283e50692) (w 0x12d436682df0045 0x1884042854f0a8a 0x187c13d80db1096 0xb42708619001a)))) (q (q (q (w 0x8439b40238c52 0x175c06c80d10282 0x12f407580f107ca 0x125426884af0a8e) (w 0x722010c329015a 0x28436e84b309fe 0x184c01085b90692 0x8c0fb827b0c42)) (q (w 0x8601686190c52 0x1f2402a8001056d 0x147c25a854501de 0xbec26985390d9a) (w 0xccc1aa81410e6e 0x212c02580b3014a 0x188430980db0fa2 0xb5c006861f04f6))) (q (q (w 0x8430b86290646 0x74a000c02d0c32 0x1f840a584530246 0x140427886d90fe2) (w 0x1884309854f0a8e 0x86191800d0c3e 0x27c03285010f39 0xdc23085d10b26)) (q (w 0xab414085a508a6 0x1e9401087c90a1e 0x1f7a010c32309ce 0x17a420a86910412) (w 0x185413e804c8047 0xdc2e880230196 0x4191802108a6 0xc8c02840218c52)))))) (q (q (q (q (q (w 0x5243de846c805b 0x9940fd84d70e5a 0x193432483590f5a 0x8c065818908a6) (w 0x3430f86210c26 0xb42e840238646 0x430b80210046 0x1862000c43d0c52)) (q (w 0x2aa000c001018e 0x1422740218762 0x11e416784270802 0x36c17980950496) (w 0xf241e2867507ee 0x13340e7845d0cde 0x8e0568176800b 0xb6037807f0389))) (q (q (w 0x2a01bc1c70191 0x30c005404b8d92 0x14605f800a809b 0x2a032c4450015) (w 0x71c0ef407f8892 0x2ae37b800a810b 0x2a05fc2030015 0x71c359400b813e)) (q (w 0x30e0e387b8813f 0x21c2063c1c70d6d 0x71c43f40c9838e 0x5061c483048247) (w 0x9417584350f75 0x343374025804e 0x1f5434341778cee 0x71e1f9874a838b)))) (q (q (q (w 0x1b040e9c2a10a61 0x1ce20efc45308da 0xaca0a4c1490342 0xd6440d860d03ea) (w 0x7ac24f848f04da 0x33c06b81a70d4a 0x1b5432680b5016e 0x12615c8048834f)) (q (w 0x1ecc3c988230731 0x7bc144416d82da 0x84e121824e8407 0x972125c0c510cd) (w 0x177212ec7530db2 0x218406a85c70f12 0x10f4350803b0f02 0x122136c2cf088e))) (q (q (w 0x232140c4850e1e 0x1aaa046c1850832 0xec22180cb1086 0x6163808369060a) (w 0x1d4c144c1f710c5 0x22242ef42b789d6 0x1b94065830506de 0xec22186ab056e)) (q (w 0x23215bc1ff0142 0xadc0c2c107030a 0x9440238138856f 0x1c4c12082810132) (w 0x8ac0ff82b70ce6 0x2102023c1850586 0x1ae20c2c3a90be2 0x111c0c2869f078a))))) (q (q (q (q (w 0x9b20c2c43d008e 0x6160238185078a 0x137a018c0310245 0x172c0de839f0baa) (w 0x110c0c286bd0496 0x8ac109803b087a 0xc20c2c1ff0586 0xc1404c80e50f12)) (q (w 0xec1098185069e 0xc6161822b03fe 0x48c09083150025 0x4860188107060a) (w 0x39424e8067060d 0xc4033c107011e 0x1bc424e801a81cb 0x150a04cc0310132))) (q (q (w 0x1e2091c663078a 0xec2218121087a 0x1e604c80e506de 0x19c09c82cf0f11) (w 0x1e406280c1011e 0x111c09140678062 0xbc4118843d008e 0x11e0188067011e)) (q (w 0xda4182809d0629 0xc408380470036 0x11e24a857a8063 0x1aa2033c453097d) (w 0x41c04640798be2 0xc60188335067a 0x23e19b83430411 0xca04cc2c7041d)))) (q (q (q (w 0x162c2a6833901ce 0x4ac2fb87630016 0x19a401082988067 0x1b041a780990066) (w 0x15e428086eb059e 0x213422785d90b06 0x19d432186710116 0x16a41d8866e8043)) (q (w 0x1bac0eb84cf05fa 0x36c22785790d9a 0x19a2019c66906ae 0x14d40104099899a) (w 0x19bc227858309e2 0x1064019866b0132 0x1633480050cf2 0x19a41e484bb0cdd))) (q (q (w 0x19d2019c44f0af2 0x3e2002c033000a 0x84236847f0802 0x114c22e8419089a) (w 0xce22785790dd6 0x115c0fd81b90cd5 0x1bac321802108da 0x1e8c22984630af2)) (q (w 0xf9c227857b0db2 0xa42010c4190066 0x20443fb4033813a 0x82002c0050cde) (w 0x160c3e785010392 0x141d4844f109a 0x860e780fa800b 0x2662b587f30731)))))))))) (q (q (q (w 0x6bc03d82b50051 0x1364252881f0922 0xa617085170a32 0x76a03dc46b0e95) (w 0x10043a4409d801a 0x37e06f85e28183 0x96a072c0c90d79 0xb3c41740f98042)) (q (w 0x41e096839081f7 0x17441b8812b026d 0x15e437584530bf2 0x3e4221844d089e) (w 0x4861a080310c32 0x48e22182450b2d 0x113418441218242 0xb243c3851a826f))) (q (w 0x17e42e881210d22 0x114c22785790dd6 0x486018861901f2 0x4ac090836b01f5) (w 0x15e437585f90ba2 0x186407c8453089e 0x3e609b81230062 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1135044006570106920),(1,123703179010133),(2,116556622143572),(3,67),(4,68725181423645),(5,968361341596360756),(6,2040039),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,8322211925),(17,1441321209106374685),(18,102770058244427991660699653),(20,7730872592671565745624687847400505574738253490739368451163509265268883462),(21,68727060881461),(22,42041723942457465297727444645611544721),(24,15101255893),(25,61964717119177838510112915),(26,12544348973408069525572),(27,702643465285042229),(28,1153060607929049303),(29,1744948),(30,2434166483047298137000809954033704),(31,117108525670452),(32,53330340913183),(33,63477573692331231921579323170702901324),(34,16711950505),(35,13909408032111985074196),(36,131956496613585),(37,112163407560756),(38,86321663090740),(39,138555177050236),(40,86321663205428),(43,15975443376065713897513),(45,56494725384532895667503592563737272326),(46,153934379515921),(47,9445746390018416697501),(48,923325345322639495),(49,9150242661430939549736),(50,2072628),(51,945823972746265076228264656927),(54,4612231015561058508885),(56,8707854109071897763973),(57,15680241429891399680048),(58,515044717463179285298995593348),(60,1117024664420122726),(61,520009945161724952724048341904122095976492),(62,20771337599841348607198328976205774877),(63,1876020),(65,1026942225304125638),(66,2031669),(69,563016480988872735),(70,1013429777355882700),(71,9335065932723656384674),(73,62871706577752443885592712),(74,6913007703),(76,5192923331156999191128259740041336),(77,77380550699847784177729733),(78,1121513962543554646),(79,1008859098793811989),(81,32038969464750270773895174),(83,32439150198804),(84,2271892346101135253292024943034417),(85,8322482228),(91,46733271146546),(93,15385147574503235821645),(94,9187564039927376830671),(95,851275997957562420),(96,1085497266527920177),(97,85767611654165),(98,120960574529669),(99,1080925488924762133),(100,2072629),(110,227054990180374),(111,136350046027863),(112,122060220391571),(113,1139543211977195725),(114,136347764326453),(115,557140121105158535093331165341),(118,123709756268701),(124,1013427025422000168),(126,16980295843),(128,8188182588),(130,27716730902),(131,8302034753246813479057),(132,68727597834343),(134,139103523487844),(135,19948751844240868136501252),(136,56631157473327),(140,8389304349),(141,53332152909846),(146,60479716868155),(147,8389492789),(152,1139537164662710374),(153,4026712084),(154,29058572326),(156,131951194325124),(159,1387164214124453908),(160,1157548813722067094),(164,62129319591983),(165,262474421304599456974683562005),(166,10847144907794660253702),(168,8120352788),(169,14020088513050138288205),(170,7140250064344731597018164752015400),(171,132506252247176),(173,519972228317351986096842500730718748360748),(174,68727060471828),(175,68726322667573),(177,32040113316021723254153220),(178,1153045213423575185),(179,1806001728584532012),(180,633901471333117019188083982540),(182,77380403053824951515848824),(183,6510272560),(185,7382769751),(186,102266259734690),(187,116556286443604),(191,138554371768461),(192,508960090515701839),(193,1035951067181654112),(195,130857387614374),(196,8389091350),(197,68727060734005),(201,3449113),(202,68010268644528309930729525),(203,27716395039),(204,131956697530489),(206,21475221545),(210,1008926177124515936),(211,2292174759634386164793574678741038),(217,21475221521),(221,4464589500730231504925),(224,11400650854581838192669),(226,1117010365936238677),(227,567611759361745005446402918074190282473516),(229,13503521126143398363185),(233,2251609938311388875172779078991902),(238,1376309),(239,7748189985644835847037650700091422),(241,170428396429350),(243,86871553228933),(250,194069977014277),(255,123709353992340),(256,307041168527758110209454997532),(257,1842040974185308206),(259,3481969),(260,981902929958592674),(262,1711543788650840109),(266,80273342496835),(267,32040223973969267557703684),(268,1013427578130948217),(269,32039670540121858879045636),(270,60479649857616),(271,887298196832829572),(272,896305396087570564),(276,9150598493085333971064),(279,9445818456959310586071),(281,11363685274753373151252),(282,1026937276964839556),(283,1855604550901047397),(286,16711491636),(290,1134999475543580712),(291,1035944469373296661),(292,210014841978902),(294,7140250064340820585500926894383124),(297,114362497409033),(302,15385147566804842225684),(303,3539065),(305,138555176222816),(306,15053020595190753755202),(308,923326993851793540),(311,932334193106534532),(312,1842126184927215624),(313,170431214952489),(314,986377388634980484),(315,1878047778421571637),(316,119860593524899),(321,60479649857628),(322,18790735880),(324,169333179719700),(325,8120967199),(326,8855391987227976958005),(329,426025),(330,1013431426018943109),(332,25300754502),(334,11401240891563361411125),(335,8389304361),(337,8389378101),(338,4169464113549619372054),(339,170431214903318),(340,68010231742054406217244806),(341,8892371093253319286929),(343,123314603042287727034376258),(345,1585329197751640141),(349,123709689479301),(350,1085481871217762364),(351,139103657705574),(352,1040455223410737285),(357,68725315903517),(358,72845344589573134576918664),(362,2039860),(364,5192853998051469872759626201145501),(365,8412728730129971986462),(366,188022595969046),(371,25703129119),(378,792315781208162599688567537693),(379,8120967255),(380,963886876879142965),(383,841883855432555732500256227348),(390,1531276106215890964),(413,1139531116677685405),(421,9335052420825128099997),(442,1139528367697362984),(446,1139547059529613432),(448,563003285909930015),(453,8117288054694580748349),(454,8120664112),(457,132505447014536),(458,175930249420817),(474,2793793),(477,127001042673703),(492,1842020080779714564),(505,1878069770868924493),(506,15053034108739421585474),(511,1135037413527748780),(519,1387155418031472669),(522,120410952949910),(523,131407076245678),(528,544993833457647638),(535,1153054011597365424),(539,1153045214430625887),(555,208915598770235),(556,25636380763),(563,1711436586065731629),(565,1720568579890094159),(569,1860040527677202491),(576,21475860509),(579,1134993975838154805),(580,3726481021160122384392),(581,9150598491986426708088),(582,1751958533056086060),(583,1823994134176776196),(584,1842008532686258180),(585,3514711),(589,3547445),(591,1842030525804879918),(593,21542715414),(595,3547409),(600,153935184723973),(601,3514649),(602,3547417),(604,3318043),(605,227064654274647),(606,3514653),(608,170432422879279),(609,3547423),(610,11363505130768278126597),(611,262474118076930293647676858374),(612,3252519),(614,15503138903),(616,15790975927630359339028),(618,1819512527466643500),(622,11252991316006586122306),(625,68725651447861),(628,8389361693),(632,3547447),(633,210027525054511),(634,80273342496875),(640,3547457),(644,175925417607213),(645,170431214927919),(646,3252585),(647,1585335794821341201),(648,2515281263158786803703400460992540),(649,14942340130748496445506),(650,14610298737421724516418),(653,8302034746649542385821),(654,999917325649174660),(656,210029672931415),(657,51681073471508),(658,3318111),(660,53332488618032),(663,2751627281),(664,2150173131189928875084353894891550),(666,20804460597),(667,4501501001627026997318),(669,9445746397716004733073),(673,1026900988382969956),(677,3514721),(678,954843394345042004),(680,1013430876330262687),(683,1134987379439861884),(687,25636356155),(688,2271904730338006202848682145497134),(689,3006759),(690,47834460635174),(691,33854018585804027250196524),(692,127001713975383),(695,963850593599782998),(696,1035908187637710950),(697,1008886589873487968),(698,1013430876867125393),(699,657604719426961424),(706,1117012568181407864),(707,60479448145937),(709,8302025743298779676831),(710,132505782591621),(711,3121273),(714,27716730918),(715,991292),(717,1711436586065633325),(735,1080989269122555988),(743,711649014467035166),(757,8120606758),(759,1139543211977056432),(760,131956832239737),(762,126459139391609),(766,9445818456959444811983),(772,1116968032187777040),(774,123314344747336099095494722),(785,8389378135),(790,15384967400829514850324),(802,218257487486980),(804,68725987065948),(806,6510305365),(808,2539539),(810,136354743590953),(812,1396176914292989974),(813,193520556793941),(815,436900847076155412),(817,1116972980930379896),(819,8412372896833290051625),(825,1085494518890553540),(840,981897982156013608),(863,66526963810396),(864,25636610142),(867,25636356179),(869,169330495422517),(870,3383639),(871,3383607),(872,2550390792),(873,3556950036),(874,5704687638),(875,210015110307871),(876,3416445),(877,1013431976714281105),(879,210014909112423),(880,23019110422),(885,3383679),(887,1842034377115516977),(888,123709488226454),(892,139103254085719),(895,1153054010859307228),(896,127008694296791),(897,262472003526792244406432153644),(898,8188051516),(899,1391681012522254396),(900,47834460553269),(901,3416405),(904,262472608284849956897687650308),(905,15503909014),(906,210015110414430),(907,14020088513048997437500),(908,25692699239112873404039188),(910,193520556818509),(911,1585320401457291293),(913,25636610158),(914,122060220391559),(916,3407993),(917,2793593),(918,33551491928950896100589612),(919,991280),(920,1035953273654157408),(921,7382745136),(922,8188182576),(923,1787965337157812228),(926,169330495365156),(929,139104864895060),(930,16979525716),(931,1824004582758588422),(933,262470492037476332793191841836),(934,968383332164452484),(935,1819512527667970077),(937,3416373),(938,9445872508950931939516),(939,9445872508949925167261),(940,1783483730447679532),(941,15503482966),(943,3514709),(944,274842637694658682617046548484),(945,123709487833223),(947,25636356147),(952,277330607474187983474303238160),(953,2547772),(954,126459139350649),(955,3407932),(958,4026966036),(959,3557007380),(961,208915598639164),(962,21476286524),(967,68727664812061),(970,1842018981268070406),(972,1724930336409993238),(973,23690199062),(974,2621617),(975,20804182054),(978,756690505009790997),(980,8389304373),(981,1720550987703746607),(982,8389361724),(983,68727664902204),(984,1116978477548609557),(986,14095024016102748201020),(987,5839167541),(989,1387155418031472676),(992,5704687647),(993,3221405704),(994,20804059167),(996,1585335794821406800),(1003,1080989269927862368),(1005,1711436585461653564),(1008,208915598639163),(1009,614081130122138649675026276472),(1010,1711436585461653596),(1011,9150553421901131186296),(1012,210014908588079),(1013,770030744659466993303550083092),(1014,15503966423),(1015,170427591024662),(1019,15973802199),(1020,21475860539),(1021,210014908981327),(1022,25636487227),(1025,2031657),(1026,20771398479259925756917312190813782062),(1027,1013431426018992285),(1033,127008023117960),(1034,1117025213370474616),(1035,1117019159478968361),(1037,14942340134597927993410),(1038,3137555),(1039,14610298741271156064322),(1040,53332622876701),(1043,2535563671855448907461402672087084),(1044,1585320400853245969),(1045,436900846270332936),(1046,21475762193),(1047,8302034749398522790045),(1048,16979525732),(1049,114362967720069),(1053,1026937277233332422),(1055,8389042205),(1057,8389042198),(1058,1711436586065690677),(1062,8389599342),(1063,1121528813467713696),(1064,1387141674538803220),(1066,11363649250904626339860),(1068,1035953266204901417),(1069,20771479621279251839931340023090495532),(1070,1035920280856076328),(1073,169328817643540),(1074,29058850869),(1076,436895897662758934),(1077,563003281815846934),(1079,8389402711),(1082,1531277205324726301),(1091,53332622934047),(1093,436895897663012893),(1094,3547325),(1096,8389361717),(1100,1878068121400131637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692193,get4 s2692193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc6c0bd87f900f5 0x21143d5838d064e 0x140422981f70f06 0x152c2bc86eb0b06) (w 0xdfa03dc44f0b02 0x186a07dc3530636 0x188430980f900f6 0x18a203dc58f0076)) (q (w 0x189a03dc07b0886 0x99203dc07b087a 0x1bfa07cc35f06ca 0x304236412188f2) (w 0x1ec0aa40c18e5e 0xbbc13e82fe8247 0x55621c8000826f 0x6640bdc1dd00fd))) (q (q (w 0x6e6006885c830b 0x160a0e4c15503c1 0x1a442278757111a 0x10e41b4836d0c4e) (w 0x186c1a3812108f2 0x80c07c41cf8392 0xfcc37582bd08de 0x15ec2bc819b031e)) (q (w 0x114c227872f109a 0x148c1a2843683af 0x11ec05a81f702d2 0x75c313800d05aa) (w 0x5ec30e86130c42 0x186c167807b0c2e 0x73e0e786290392 0xdbc095884f03c1)))) (q (q (q (w 0x72430d81cf0ba2 0x189a0c2c1850393 0x18740c281b98372 0x6160e4862502f6) (w 0x5ec30e81990371 0x11ec0b441998c4a 0x9ac0b441b9801a 0x5ec03d81b88393)) (q (w 0x99c1a282d88373 0x5ec16781c90372 0x189c23d800d06ea 0x186403d86170006) (w 0x10a0dcc199030a 0x1b41f986cd0dd6 0xf3c1e2857b0af2 0x186c0008627089e))) (q (q (w 0xdd401082d70372 0x187431081850c32 0x603d861702f6 0x1ec30b82cb0041) (w 0x185a021c0010b72 0x1b6000807b0f4a 0x10d421881c1081d 0x616268875f05da)) (q (w 0xcb40c2829d10a9 0x18a412282d508f6 0x55421c861b00da 0x185c0bd861d0332) (w 0x1b600085b900f6 0x3c402988130be9 0x1e942278583096a 0x40bd807b0c2e))))) (q (q (q (q (w 0x189c16780430c32 0x48c38f404380da 0x160c2c084b50a96 0x42dc807b0c2e) (w 0x189c22780430c36 0x1ca4313400180da 0x1c2c000404380da 0x1d52000c1990086)) (q (w 0x3c0f340438686 0x1b61b48584801f 0x203dc4550e2d 0x6f405b4123847a) (w 0x8941138162816f 0x5240d341558266 0x1dc08e4149837a 0x130c2d0411d86ca))) (q (q (w 0x6163cc846e82f7 0x165c10187e90421 0x114c28780fb04ca 0x15e437585830a02) (w 0x3ee22785810a96 0x19da01ac0350041 0x104c0c34199838a 0x67424f820e834f)) (q (w 0x11b41508566833b 0x19fa0dcc4330ece 0x1bac0ef41c1801a 0x16d400185ac838b) (w 0xc341b341c98b5e 0x10e23c8042839f 0x75e1b4836d04f1 0x410c84470ccd)))) (q (q (q (w 0x1e7421641db843e 0x13dc2d0846d0802 0x114c0ec86cf09e2 0x3423d8571028e) (w 0x36c16781db0c16 0x87c00081390ade 0x7763ad877483b7 0x26a0f0c21f05e6)) (q (w 0x182c23d8439082e 0x5c411a826703c2 0xc410f82f30eb6 0x12a04dc139059e) (w 0xe54033404b89c6 0x1b6c3fc85cf0aee 0xcac1c8801d0256 0x1bac0258317065a))) (q (q (w 0x113c2c185790a02 0x10ec2ab81d70cc6 0x153404d8441045a 0x1d6c01882cf0ae2) (w 0xbcc10f82150272 0x26e20b84268097 0x3020ebc04b03b5 0x198c22785790dd6)) (q (w 0xb3c22981d7008a 0x5ac22e83ff0272 0x183a060c22b043e 0x111c10f80c10886) (w 0x8402281da8183 0x3042a680030c16 0xe10f804b0ade 0x3409c81710135)))))) (q (q (q (q (q (w 0xa7c0914045843e 0x11423a85570f52 0x99c09c82c50a9a 0x87a022c235051e) (w 0x114331804b83ba 0x88c39580348137 0x198c2a680030ae6 0x182a01ac09b008a)) (q (w 0xd410f804b087a 0x3404a8570806b 0x11601a80030ae6 0x11433185690ee9) (w 0xc2b9821f006a 0xd2022c447006b 0x2d403f404b8876 0x113c2bd870b05de))) (q (q (w 0x1534191804b0cc6 0xc2b98223008a 0xe01a84410aae 0x110421c81dd0cc5) (w 0x155c07e855705e6 0xef40a185ea806b 0x155c21c86630442 0xf142b84035806a)) (q (w 0x198c2208543006a 0x12201ac5570872 0x10e40274045859e 0x12e40382a88093) (w 0x1582010c0bb0041 0x7dc12e404f87ba 0x26e22987aa812b 0x2012c0b30049)))) (q (q (q (w 0x6dc00040b3836a 0x3060d880008177 0x2034c0690001 0x58400040fd829e) (w 0x53e057824c8003 0x10820adc3db02b5 0x586108820f02f2 0xd4032416b81aa)) (q (w 0x11412740358aae 0xd3c065882a82e3 0xab41108301060e 0x69412a824f00a6) (w 0x9a4110800302e2 0x7740b8c26f04ea 0x1ea401a41a585e6 0x6c421e854c8363))) (q (q (w 0x5c422381dc836b 0x198c0d8854d05e6 0x11c2274171836a 0x10f4331404783ee) (w 0xbc40568317008e 0xc01a8037003a 0x26c381846e803b 0x5f422f8287037e)) (q (w 0x25437581cd03a2 0x15ec2bc85010936 0x198c023844f0b06 0xd0417880a1087a) (w 0x13d410a81f7003a 0x5c42b780350006 0xc43785728007 0xe0b8856f006a))))) (q (q (q (q (w 0x7dc0b887090add 0xe01a80030a9a 0x7600182d50cc5 0x74001807f0349) (w 0xde3f48770806b 0x7640e181910371 0x13342b7404783aa 0xf142b8801d006a)) (q (w 0x166c0234095803a 0x150a023c45308da 0xe001807f012a 0x205a04ac2cf1025) (w 0xd6c44340a18e26 0x2cc060817482e3 0x1b61b6806c8167 0xd3c18280cb1085))) (q (q (w 0x5d616a80490d82 0x13c436c86eb008d 0x11e2c1857b0af2 0x66c0a1813b0001) (w 0x8443cf82730f76 0x6f428084f10936 0x4ee0f888508003 0x2320d2c58d1065)) (q (w 0x17f2046c343066e 0x30420b41b186da 0xa060c42f084e 0x4e00d80170026) (w 0x5aa00bc6ef04c9 0x204009401b800e 0x4400a803482d7 0xce407340358032)))) (q (q (q (w 0x1a436d812f04ae 0x1cba01ac03505a2 0xac413282710112 0x113c2c184b5000e) (w 0x6c2f24069856a 0x6de00d85e081cf 0x6400880150005 0x1a3c00d85da8023)) (q (w 0x1ab40db40158a02 0x25e04b80f48033 0xde3fc80fb006d 0x4a4166816b0121) (w 0xf841ee846c8123 0xd640ce860c81f7 0x29e0df80a682d7 0x47a0c0c3590301))) (q (q (w 0xbc10b4097812e 0x1ccc1588770833b 0x6de1ac821d0222 0x1ccc2d0818d0269) (w 0x4d61ac840d08e2 0x6720c6c72d036d 0x1d4c31681d1027e 0x182404885b4827f)) (q (w 0x127c09f87768123 0xc8418c860d0e96 0x67c048413f814e 0x61a048c8150336) (w 0xcec04841878802 0x156c0c683d68123 0xc8418c849f0e96 0x6f420c86610d62))))))) (q (q (q (q (q (q (w 0x63605b81eb03e6 0x13dc2f180910421 0x142c08886cf06b6 0x4d4289855907ae) (w 0xc8418c81bd031a 0x24620c86610d62 0x1ccc15881f30ee1 0xd64204821d0a46)) (q (w 0x602088c0a7027e 0xc6424f874b055e 0x4fe0f581f30642 0x1ccc27e837b00e5) (w 0x4fc0d084070422 0x2dc0f4846907ce 0x120c33086b1062e 0x1ce04886b906f2))) (q (q (w 0x1c2c25980250961 0x13ac27784910ea6 0x35c09a850b0c1a 0x6f436a8111019e) (w 0x1d1421c8072804b 0x172c192874480e7 0x58a039c43900e6 0x1df442182a30162)) (q (w 0x1984358809183ee 0x2c603986bd064e 0xc8c05bc28d02ed 0x1aea088c0b1087a) (w 0x199435a86ab0292 0x1cc21e81110cf2 0x242088c0b1001a 0x24621e86430ce2)))) (q (q (q (w 0x4d60588323064e 0x10f433c80b50049 0x1aac35a86650832 0x2c40888135001a) (w 0x1f9c050402580e6 0x31435080410bc6 0x7dc33b85cb088e 0xc8c19483270122)) (q (w 0x1af2020c317004a 0x1952039c0410886 0x10435e86b90882 0x94c2444091804a) (w 0x44c07b801c8143 0xfe4037806100e2 0xb4c19d81290b0a 0x1d9c0508718803b))) (q (q (w 0x2d409e82e70d8e 0x14bc2da82d31062 0x14ba030c241016a 0xb4009406f816a) (w 0x2054155801d0252 0x16d200ec0110676 0x1842f1801d00de 0x1742da402d8d52)) (q (w 0x13ec2f18193003a 0x244016816b06b6 0x172c05a86610d62 0x1cc33b86a9064a) (w 0xc5c01280410d7a 0x741e38830803b 0x7601280410d7a 0x3402084390d55))))) (q (q (q (q (w 0x68c284402d803a 0x5ac2af84710e5a 0x1b3c27884f70b42 0xb202ec1470f3e) (w 0x1a8a030c025078e 0x7421c8679088e 0x172030c0610082 0x1ad400383210632)) (q (w 0x7401680610872 0x1a3200ec0250082 0x11ec11740258262 0x176406a8842805b) (w 0xb400982c900be 0x10f433580bd08f6 0x17602283908083 0x98c020843d016d))) (q (q (w 0x10600e83170872 0xa2402fc1c509bd 0x192c34782f3022e 0x1242030c263013e) (w 0xfd43a9862d098a 0xd9427c80d3019a 0x49c291820f0266 0xc740fb80610bb6)) (q (w 0x27c32582630656 0x1a34015826280c3 0x10e4030406f801a 0x56a030c01d0082) (w 0x1c627b83ed0dd6 0xb241c7834f0545 0x2f423d802d0026 0x1ab402f86ca805b)))) (q (q (q (w 0xbcc015800703ee 0x1a9a02fc117005a 0xb4006805f0316 0x1d4c119806680bf) (w 0x29c27b84f90dd6 0x31c2f08127041e 0x1ce01581f70cba 0x83c05383e900e1)) (q (w 0x194c35380b5024e 0x34229805f00e6 0xa22016c02d03ee 0x166424d889905ca) (w 0xb4030405f8b42 0x10e4131831d0656 0xb600e83170082 0x1702020c43904c5))) (q (q (w 0x18621e8041107e 0x1c6061877f0b89 0x171c1cd805f02e9 0x114c00685c90876) (w 0x1840388041065a 0x19da016c02d003a 0x7434a80418062 0x9dc27c405f805a)) (q (w 0x6a414b820b0446 0x7a404c85b50216 0x1d5c1fc82c902ca 0x11e401c81b10b0a) (w 0x81405985ee80c3 0xe40d885850eae 0x186030801108f2 0xdbc095833b00b9)))))) (q (q (q (q (q (w 0x8440cb84f680bb 0x1ae40d5805d0bc6 0x7434a805f00c2 0x24a038c02d062e) (w 0x6b430485b5025e 0x1b439980450336 0x1092036c34f06d2 0x81c288827f050e)) (q (w 0x1ccc27e830b06ca 0x1b6c2da81ad0422 0x1ac434a831700da 0x1aa2036c0ff0cc2) (w 0x100420180738fee 0x117402e85e300da 0x1a5402f80610d72 0x1c40168317003a))) (q (q (w 0x18621886de80bb 0x1ca036c2cf0b15 0x744200817d0e5a 0x13e437587530e46) (w 0x49c10780a709ee 0xc740fb80b50cc2 0x17435e805f0656 0x6c4009405d805a)) (q (w 0xe623c80e30072 0x10635e832d0081 0x172c3bf80b90e85 0x172c020802d00ba) (w 0x74016869500ba 0xb63e085e0803b 0x216a020c3650e95 0x1c1c431405d880e)))) (q (q (q (w 0xbc13e821a80bf 0x1cf417482ef070a 0x12d43a9870b0a9e 0x2fa017c0b5095e) (w 0x4410440718022 0x246008851c80e7 0x1d32047c011011d 0x18417440118022)) (q (w 0x12bc256870b0dd6 0x20e047808280c3 0x1682047c2410581 0x52402980fb0002) (w 0x1c05a806101e2 0x1aac0af86988003 0xac000867880c3 0x10ec037800d00c2))) (q (q (w 0x7404280c9087a 0xac123815c8003 0xde4018843904c6 0x6042800d0002) (w 0x1c42015c43d0109 0x4e4039801f04f6 0x105439280e10606 0x32c06b80cf069e)) (q (w 0x31c01686d50cbe 0x197400e802b0cea 0x7e00086930d5a 0x7dc22980c700bd) (w 0xc421c82630cea 0x74000801f06f2 0x22441314001810a 0x14c0d2401f8872))))) (q (q (q (q (w 0xc0c07881b500e6 0x1054017872501c2 0x32c06b834f06b2 0x1ad405a86d30cbe) (w 0x19e424384390cf2 0x7c21e84391122 0x60428001003a 0x1a843ed88650b25)) (q (w 0x434381f7088e 0x743d48676803b 0x11200ec6b901ca 0x178c095882f0696) (w 0xd3c1ab83630d2a 0xae1148106803f 0x1e0c04d802300f9 0x1b640fb835d06c2))) (q (q (w 0x12cc27f84ad0dd6 0x12bc3a980ad0276 0x134425e81028047 0xd741b08515065e) (w 0x36c421402d83ee 0x17e0278714805f 0x1861be833f0241 0x1cdc132806b0059)) (q (w 0xd841ae805907b2 0x364056802301e2 0x204245402d81a2 0x16d4096802b00ea) (w 0x55c1c98231005a 0x178c00480eb0cee 0x3c402982cf06c6 0x1a5403086bd0046)))) (q (q (q (w 0x1ac400e834f06ae 0x1a1c2e580ad0cc2 0x7c1be40098002 0x19da00fc6870d7a) (w 0x178c095882f032a 0x1a54167834f06c6 0x74004801f06ae 0x1f8a004c0010d0e)) (q (w 0x102c2c3401d8176 0x7e02c87370eb2 0x1a1a00ec2d30039 0x39400480010c46) (w 0x7e02a801e8013 0x1a22011c0490011 0x10f4004402b8872 0xaa016c0010cd2))) (q (q (w 0xb8c000800905f2 0x10f43354001805a 0x13c424985a10a42 0x4004853509de) (w 0xbc00040098046 0x1edc00040098012 0x8e429b40018012 0x1aaa004c3610812)) (q (w 0xcfc01c4023857e 0xb637c86968057 0x9635580250b91 0x6000844d0109) (w 0x4a017c2bb0121 0xd040ff855101da 0x90401740398256 0x1e12017c36f0e02)))))))) (q (q (q (q (q (q (q (w 0x10e02185ef03d2 0x15d2024c191009d 0x4091404f811a 0x186000807e80ab) (w 0x8343fd80370421 0x1b642c18501000e 0x113c2bc86eb0af6 0x1dcc3e2403788a6)) (q (w 0x1be1ad870480d7 0x95a01dc0010075 0x403240118022 0x16420181ae80cb) (w 0x1cdc26d8271029a 0x207c40d860d0992 0x157c3fe81e308d6 0xc8c190820103ca))) (q (q (w 0x6ba039c00102f2 0x1e543a382af09b6 0xe141ac813700d2 0x5e406b80730d7e) (w 0x83c32881bb0982 0x3ec108865b02c2 0x160c25a84f10a02 0x15e4375857b0e16)) (q (w 0x1a622785810a96 0x5e10882b3002d 0xacc43a83b505e9 0x35c08781f5004e) (w 0xc9407580f1019e 0x153c15982f4804f 0x9c25984b509fe 0xfe000803e804f)))) (q (q (q (w 0x2aa039c00105a9 0x403840758002 0x2e000800a80e3 0xa4a03ec0010401) (w 0x4028407f8002 0x6000804c80a3 0x12e403b80970239 0x80c26a882701f2)) (q (w 0xcac0fd81ef0366 0x83c033817b063a 0x42026c32b072a 0x6000805100c6) (w 0x172a008c6d90419 0xd9408240518232 0x5140d184ad104e 0x1b443e182850312))) (q (q (w 0x4402b407781aa 0x77c2d085990a02 0xc74195845300ee 0x1c2c010805a8023) (w 0x76411d84eb0fd6 0x860a380db0aca 0x15e42683dd03bd 0x15c15080490f89)) (q (w 0x126229846f109a 0xcac18e853100bd 0x24010805480af 0x177c02785b08013) (w 0x32c06a81ad0de2 0x19bc05781510e5e 0x861e486ab004a 0x1a1a012c2630d79))))) (q (q (q (q (w 0x4dc1c2404f8382 0x16e25685270a8a 0x17e2f2828b0d79 0x15e437580fb006d) (w 0xc6c1c04077889e 0x12dc0d780f5010e 0x47c246816709b2 0x130c10886510fde)) (q (w 0x16840fd84f709e2 0x1e3c4358189020a 0x3541ad86d700de 0x114c03b86b10bc6) (w 0x1bc221805e80df 0xa2c2ec405f80fe 0x97a02fc05f0cee 0x5602f8695002a))) (q (q (w 0x28c0d7805901e1 0x123406b864509b2 0x5e40f684210eb2 0x84410784f301f6) (w 0x140427884b50dd6 0xa202cc5830af2 0x1fdc337402980fe 0x100401484730736)) (q (w 0x116c3fe855f08d6 0x116406b817900fa 0x58410786510982 0x12d425386eb0a96) (w 0x160402c850109e2 0x113c39785830af2 0x19b43388677000a 0x1fc08b80070076)))) (q (q (q (w 0x72a02fc061002a 0x11cc1cd814d0ac6 0x1ff42af846b0052 0x5e403e845b03c6) (w 0x1944260845901ae 0x1bac2a58161041e 0x140427884b5094e 0x160c2bc858100b2)) (q (w 0x1a0401b844f0e5e 0x1fc02f86870cfa 0x18400a8117000e 0x19ac2218696802b) (w 0xa841e285668053 0xa43fc86c1109a 0x1cbc10784c102f2 0x13c42bc86eb0a02))) (q (q (w 0x184345844f0b06 0x19da00ac0150d2a 0x5420c803b0b7e 0x1fc034401580c2) (w 0x61a01bc0070053 0x17e0f187fd0286 0x1d1c42682a1039d 0x135403e85950a4a)) (q (w 0x5e406b805f098e 0x84410781610982 0x15ec38584f100b2 0x3ec2c185010036) (w 0xf4c22785790dd6 0x1a2c0038731078a 0x17e0308015006e 0x17c20c80370fad)))))) (q (q (q (q (q (w 0x3ba01bc061002a 0x12b41c182110112 0x17e082879b09ee 0x1a63a5819f0e69) (w 0x14a42a3819f038d 0xc8c03a406f8f92 0x844279876080ef 0x140427886eb0b2a)) (q (w 0x15140fa80a501ae 0xa0c32f805f0a9e 0x1cb41eb407d86fe 0x207c054850d0e6a) (w 0x7ec0f7806f056a 0xd6432684530f5a 0x742da807500fa 0x1dc0b885e30016))) (q (q (w 0x1a8435880070d72 0x1af200ec0610d2a 0x1f6324806f80ca 0x7bc280854b002d) (w 0x1f943d685930b22 0x1dc03e835900de 0x1a843588007003a 0x5e03086950c9a)) (q (w 0x1d2c24781f51051 0x7619281ed0e9e 0x1be41081551115 0x1d2c06b822510d1) (w 0x760fc81ed003a 0x1c2c0c9854b029d 0x1de27c84fb09fe 0x7426c8027035d)))) (q (q (q (w 0x1dc10884f3091a 0x194403781ed03f2 0xd6402d86cf0dd6 0x172c3d883251042) (w 0x1a5403f864d002e 0x5401b86b10d42 0xa200bc061000e 0x1a1c00a867b0c8e)) (q (w 0x3f40d34015802e 0x1fc02a8014802f 0xb7414d84dc802b 0x1b841c181af0e3a) (w 0x17c0bc818f0f36 0x1ac40b781730236 0xbdc06d800706ae 0x1cc4018055002a))) (q (q (w 0x5bc1528172803b 0x7400a835701b6 0x18408686a2803b 0xa61e38054804f) (w 0xde006868d0d16 0xb600e802d0029 0x92406e8659008d 0x160c278868b01b6)) (q (w 0x7422785790dd6 0x560168061002a 0x1a54030801d006d 0x201200ac01d002a) (w 0xf3c00a402d865e 0xde030801d0d16 0xdc34a800d0305 0x18400a801d0d16))))) (q (q (q (q (w 0xb3c04186fe802b 0x76030802b08f2 0xae03080650d45 0xa5201bc0310029) (w 0x1b4001883b047e 0xb3c095800b0a36 0x171a001c0610ec6 0x177416d800300b2)) (q (w 0x1a6c32783cd0116 0xac00a844f0d3e 0x2e030867d006e 0x160c27884c10e5d) (w 0x1f842b34037889e 0x2c1bc803700ae 0x83434d864f0116 0x160c280857b0db2))) (q (q (w 0x1bac23686c10542 0x114c00a844f0af2 0x19b2005c0610056 0x2e030800b0076) (w 0x18400580730d41 0xec40e185668017 0x7640ea83610322 0x188c14c846d041a)) (q (w 0x13c4280845301b6 0x1bac2bd86d90b06 0x2c023c44f0af2 0xfc01c40578056) (w 0x19b416b80088073 0x114c34d864f087a 0x15c350800d0d32 0x26030802b0016)))) (q (q (q (w 0x6a005c0430025 0x3ec2c180138a02 0x173200dc5790dd6 0xc400e80e70006) (w 0xda400585e4803b 0x16400e836f06da 0x3ec2c18501000e 0x6c00a85790dd6)) (q (w 0x2e00483d3089e 0x98403d81ef0acd 0x1bac01b820d0092 0x140427886d907e6) (w 0x21342c1857b0af2 0x2400a8379089e 0x1200dc453000e 0x2c1e2801b0062))) (q (q (w 0x1a22005c009002a 0x19a200ec00b00ca 0x241e2801b0076 0x62005c00b003a) (w 0x160c28085f1005e 0x2c3428015089e 0x6603a800b80c2 0x6140f480f30229)) (q (w 0xf9c0bf834f0f5e 0x99c1a280c10dfe 0xc4229845d02d2 0x6e0308015059e) (w 0x20ec18380710065 0x254339801700c6 0x4018808f0482 0x19a00bc061059e))))))) (q (q (q (q (q (q (w 0x1bac00ec46107de 0x114c25784ad0db2 0x614079838a8057 0xd3c1c383890e0a) (w 0x168400e4033802a 0x644020401d8db2 0x1c14197831f07e2 0xde3d7806b0202)) (q (w 0x1bac36c859b00cd 0x16d402684f709f2 0x1aa400d8033006a 0x114c16780170002) (w 0x62407f86610d62 0xec33b832b01aa 0x4201fc009002a 0xf1c354809500a6))) (q (q (w 0x1ac40048379007e 0x5401d86770cc2 0x4600580190bc6 0x7e360881d003d) (w 0x18411a800f0281 0x9ec3968068801f 0x7c1b2835f001e 0x90c11f804b0722)) (q (w 0xec029825904ae 0x35401980150312 0x13c400e400f88a6 0x3a40a587c509d6) (w 0xcc01a85b5001e 0x4354801b0056 0x1ac422982cf002e 0x5401d86770cc2)))) (q (q (q (w 0x7ec2f180d50312 0x1f12000c0090f5a 0x13dc278821102b2 0xd3c36081050b42) (w 0x41e386a90fda 0x35400c80090022 0x54a000c00b0bc6 0xdbc001400f87de)) (q (w 0x600a803b0002 0x7f42748189006d 0x198435880d508a6 0x74a001c5cb0bc6) (w 0x404382832f063e 0x541bc81fd0f5a 0x172c33086b108a6 0x2c0008003022e))) (q (q (w 0x603980090032 0x43438029009d 0x1a9a000c00b0012 0x435c800d0052) (w 0x11c000c0090016 0xec425d80228007 0x36c12481d90532 0x1bac2c184f105e6)) (q (w 0x422780030af2 0x2e06f80008007 0x1eb43d7802d0e09 0x42e581fd0312) (w 0x2422986610d62 0x5e01c80148023 0x3740ec83bb0e45 0x172a00cc6cf0dd6))))) (q (q (q (q (w 0x6427b80170902 0xec439140178d52 0x1b3c37580dd03b2 0x7f420581008037) (w 0x5401c85cb0022 0x5c229800101b6 0x19435e800b01b6 0x1592005c0030002)) (q (w 0xa9a008c3ad0756 0x4942d0870309e2 0x166c007801108da 0x36c1cd801b0b12) (w 0x188c16b800908a6 0x3c01e40118002 0x4435480190b12 0x19dc311836106ba))) (q (q (w 0x19435e84530016 0x1ac4000800901b6 0x1cc40180030cc2 0x1772001c3c30003) (w 0x113c01785830026 0x41bc80310042 0xf3c03080150d36 0x128c41640098002)) (q (w 0x3543f68609069e 0xbc02285e304ae 0xf0c35482410e02 0x243508001002a) (w 0x184000865500c2 0x1e401785dc8013 0x1ed40f788270fca 0x1b64375808b041a)))) (q (q (q (w 0xf7420384050a02 0x21342c1857b0af2 0x540188005089e 0x42422980070832) (w 0x1600480610002 0x19dc028812f02d9 0x117423e80150062 0x20b42da80010832)) (q (w 0x115c02e400b8002 0x1b6439184670fca 0x114c27b84f90dd6 0x2c007c00107d2) (w 0x1a84358803b0cee 0x1840038009000a 0x2004c055000b 0x46030800b90b2))) (q (q (w 0x2400883d10001 0x1a1a002c005001a 0x1433e8001079e 0x19f4000809d00c2) (w 0x2002c061000a 0xbcc0138009879e 0x133434c4011800a 0x408480050012)) (q (w 0x2a004c0610022 0x18400486a1001a 0x6411b853a8017 0x20b4095834f0392) (w 0x3c35481990c46 0x9406d800300a2 0x1ac4350847d0cee 0x106400a837906fa)))))) (q (w 0x1c004800505e6 0x154030803b0002 0xc1e8800a8007 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h100 h108 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692193 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1525,Z2806,Z4004⟩,⟨Z335,(R u37 Z1908 37),(R (R Z3314 u96 96) u127 127),Z4127⟩,⟨Z678,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3619,Z678⟩,⟨(R u85 Z1105 85),(R (R Z2459 u16 16) u64 64),Z3863,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z36 1),(R u101 (R u65 Z1698 65) 101),(R u52 Z2872 52),Z4028⟩,⟨Z459,(R u37 Z1972 37),Z3353,Z4145⟩,⟨Z751,Z2340,Z3697,Z751⟩,⟨(R u32 Z1191 32),(R u52 Z2557 52),Z3886,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z99 1),(R u100 Z1799 100),(R u122 (R u121 Z2977 121) 122),Z4048⟩,⟨Z492,Z2047,Z3465,Z492⟩,⟨Z906,Z2368,Z3755,Z906⟩,⟨(R u57 Z1245 57),(R (R Z2646 u113 113) u123 123),Z3950,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z174 100),(R u37 Z1879 37),(R (R Z3179 u58 58) u64 64),Z4097⟩,⟨Z551,Z2086,Z3564,Z551⟩,⟨(R Z1038 u116 116),(R u63 Z2399 63),Z3820,(R Z1038 u116 116)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u37 (R u21 Z2720 21) 37),Z3977,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1546,(R u63 Z2823 63),Z4011⟩,⟨Z372,(R u101 Z1932 101),Z3321,Z4131⟩,⟨Z701,Z2276,Z3637,Z701⟩,⟨(R u85 Z1112 85),Z2471,Z3873,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1735 u36 36),(R Z2907 u116 116),Z4032⟩,⟨Z469,(R u101 Z1996 101),Z3417,Z4151⟩,⟨Z805,Z2345,Z3708,Z805⟩,⟨(R u32 Z1199 32),Z2594,Z3904,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1811,(R u122 (R u121 Z2981 121) 122),Z4084⟩,⟨(R Z506 u76 76),Z2051,Z3501,(R Z506 u76 76)⟩,⟨(R u27 Z954 27),Z2373,Z3760,(R u27 Z954 27)⟩,⟨Z1305,(R u52 Z2652 52),Z3954,Z1305⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1890 101),(R Z3208 u125 125),Z4114⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z2140 u44 44) u58 58),Z3572,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u85 Z1060 85),Z2409,Z3829,(R u85 Z1060 85)⟩,⟨Z1500,Z2764,Z3982,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2838,Z4017⟩,⟨Z404,(R u101 Z1938 101),Z3327,Z4136⟩,⟨Z720,(R u101 Z2311 101),Z3661,Z720⟩,⟨(R u21 Z1142 21),(R Z2483 u108 108),Z3878,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u100 Z1753 100),(R u57 Z2924 57),Z4040⟩,⟨(R u12 Z473 12),Z2020,Z3434,Z4156⟩,⟨(R (R Z824 u76 76) u96 96),Z2353,Z3716,(R (R Z824 u76 76) u96 96)⟩,⟨Z1215,Z2613,Z3911,Z1215⟩⟩,⟨⟨(R u65 Z130 65),(R (R u100 Z1866 100) u108 108),(R u122 (R u92 Z3091 92) 122),Z4088⟩,⟨(R u12 Z516 12),(R u100 Z2055 100),Z3521,(R u12 Z516 12)⟩,⟨Z981,Z2383,Z3776,Z981⟩,⟨(R (R Z1314 u28 28) u58 58),(R u52 Z2660 52),Z3963,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z291,(R u101 Z1895 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4118⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z2165 u105 105) u108 108),Z3579,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1065 85),Z2417,Z3837,(R u85 Z1065 85)⟩,⟨Z1507,Z2771,Z3991,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),Z2859,Z4024⟩,⟨(R u65 Z434 65),(R u37 Z1960 37),Z3337,Z4141⟩,⟨(R (R Z745 u16 16) u31 31),Z2330,Z3668,(R (R Z745 u16 16) u31 31)⟩,⟨(R u85 Z1169 85),(R Z2487 u108 108),Z3882,(R u85 Z1169 85)⟩⟩,⟨⟨Z87,Z1782,(R u122 (R u121 Z2973 121) 122),Z4044⟩,⟨Z478,(R u100 Z2042 100),Z3447,Z4162⟩,⟨(R u85 (R u65 Z868 65) 85),Z2359,Z3724,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1229 u96 96),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3943,(R Z1229 u96 96)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 (R u57 Z3117 57) 63),Z4092⟩,⟨(R u12 Z521 12),(R u57 Z2070 57),Z3545,(R u12 Z521 12)⟩,⟨(R u52 Z996 52),(R u63 Z2390 63),Z3799,(R u52 Z996 52)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2700,Z3970,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z323 u5 5),(R u101 (R Z1904 u69 69) 101),Z3304,Z4122⟩,⟨Z648,(R (R Z2193 u44 44) u59 59),Z3615,Z648⟩,⟨(R u21 Z1078 21),Z2435,Z3858,(R u21 Z1078 21)⟩,⟨(R u32 Z1514 32),Z2793,Z3997,(R u32 Z1514 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1532,(R u63 Z2811 63),Z4007⟩,⟨(R Z349 u69 69),(R u37 Z1910 37),(R (R Z3315 u96 96) u127 127),Z4128⟩,⟨(R Z697 u16 16),(R (R Z2218 u105 105) u108 108),Z3620,(R Z697 u16 16)⟩,⟨(R u85 Z1106 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3864,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z37 1),Z1712,(R u52 Z2878 52),Z4029⟩,⟨(R u12 Z460 12),(R u101 Z1985 101),Z3384,Z4146⟩,⟨Z763,Z2341,Z3701,Z763⟩,⟨(R u32 Z1193 32),Z2560,Z3899,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u100 Z1800 100),(R u122 (R u121 Z2978 121) 122),Z4081⟩,⟨Z502,(R u100 Z2048 100),Z3467,Z502⟩,⟨Z936,Z2369,Z3756,Z936⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u52 Z2648 52),Z3951,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u100 Z177 100),(R u37 Z1882 37),(R (R Z3180 u58 58) u64 64),Z4098⟩,⟨Z556,Z2117,Z3566,Z556⟩,⟨(R u21 Z1050 21),(R u63 Z2401 63),Z3821,(R u21 Z1050 21)⟩,⟨(R u21 Z1452 21),(R u101 (R u85 Z2736 85) 101),Z3978,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u63 Z2824 63),Z4012⟩,⟨(R Z375 u16 16),(R u101 Z1933 101),Z3322,Z4133⟩,⟨Z711,(R u37 Z2278 37),Z3639,Z711⟩,⟨Z1129,Z2476,Z3874,Z1129⟩⟩,⟨⟨(R u1 Z43 1),(R u100 Z1749 100),(R Z2908 u116 116),Z4036⟩,⟨(R u12 Z470 12),Z2009,Z3420,Z4152⟩,⟨Z807,Z2346,Z3710,Z807⟩,⟨(R u32 Z1200 32),(R u52 Z2600 52),Z3905,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1845 100),(R u122 (R u121 Z2982 121) 122),Z4085⟩,⟨Z512,Z2052,Z3505,Z512⟩,⟨(R u27 Z956 27),Z2374,Z3762,(R u27 Z956 27)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u52 Z2654 52),Z3958,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z262,(R u101 Z1891 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4115⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3574,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1061 85),Z2412,Z3830,(R u85 Z1061 85)⟩,⟨(R u32 Z1501 32),Z2767,Z3983,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2839,Z4020⟩,⟨Z405,(R u101 Z1939 101),Z3328,Z4137⟩,⟨Z721,(R u101 Z2317 101),Z3663,Z721⟩,⟨(R u85 Z1156 85),(R Z2484 u108 108),Z3879,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u100 Z1754 100),(R u57 Z2925 57),Z4041⟩,⟨(R u12 Z474 12),Z2025,Z3437,Z4157⟩,⟨(R u21 (R u1 Z836 1) 21),Z2354,Z3718,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1218,(R Z2620 u59 59),Z3913,Z1218⟩⟩,⟨⟨Z141,(R (R u100 Z1867 100) u116 116),(R u63 (R u57 Z3106 57) 63),Z4089⟩,⟨(R u12 Z517 12),(R u100 Z2056 100),Z3522,(R u12 Z517 12)⟩,⟨(R Z983 u91 91),(R u63 Z2385 63),Z3789,(R Z983 u91 91)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u52 Z2662 52),Z3964,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1896 101),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4119⟩,⟨Z618,Z2170,Z3602,Z618⟩,⟨(R u85 Z1068 85),Z2421,Z3840,(R u85 Z1068 85)⟩,⟨(R u32 Z1511 32),Z2776,Z3992,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1677 1) 37),Z2863,Z4025⟩,⟨(R u65 Z437 65),(R u37 Z1961 37),Z3339,Z4142⟩,⟨(R (R Z747 u16 16) u31 31),Z2332,Z3670,(R (R Z747 u16 16) u31 31)⟩,⟨Z1182,(R u57 Z2490 57),Z3883,Z1182⟩⟩,⟨⟨(R u1 Z90 1),Z1785,(R u122 (R u121 Z2974 121) 122),Z4045⟩,⟨Z479,(R u100 Z2043 100),Z3449,Z4163⟩,⟨Z883,Z2365,Z3742,Z883⟩,⟨(R Z1230 u96 96),(R (R Z2643 u113 113) u116 116),Z3944,(R Z1230 u96 96)⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z1874 37),(R u63 (R u57 Z3118 57) 63),Z4093⟩,⟨(R u27 (R u12 Z522 12) 27),(R u57 Z2074 57),Z3550,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u92 Z1020 92),(R u63 Z2392 63),Z3800,(R u92 Z1020 92)⟩,⟨(R u92 Z1435 92),(R u37 (R u21 Z2710 21) 37),Z3972,(R u92 Z1435 92)⟩⟩,⟨⟨(R Z326 u5 5),Z1905,Z3307,Z4124⟩,⟨Z651,(R (R Z2194 u44 44) u59 59),Z3616,Z651⟩,⟨(R u21 Z1080 21),Z2437,Z3859,(R u21 Z1080 21)⟩,⟨(R u32 Z1515 32),Z2796,Z3998,(R u32 Z1515 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1536,(R u63 Z2814 63),Z4008⟩,⟨Z359,(R u37 Z1911 37),Z3317,Z4129⟩,⟨Z698,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3632,Z698⟩,⟨(R u85 Z1109 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3866,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z38 1),Z1729,(R Z2883 u64 64),Z4030⟩,⟨(R u12 Z463 12),(R u101 Z1986 101),Z3385,Z4149⟩,⟨Z772,Z2342,Z3706,Z772⟩,⟨(R u32 Z1196 32),(R Z2566 u58 58),Z3900,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z1801 100),(R u122 (R u121 Z2979 121) 122),Z4082⟩,⟨Z503,(R u100 Z2049 100),Z3495,Z503⟩,⟨(R u27 Z941 27),Z2370,Z3758,(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u52 Z2649 52),Z3952,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u100 Z180 100),(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u64 64),Z4099⟩,⟨(R (R Z559 u76 76) u91 91),Z2124,Z3569,(R (R Z559 u76 76) u91 91)⟩,⟨(R u21 Z1052 21),(R u63 Z2402 63),Z3823,(R u21 Z1052 21)⟩,⟨(R u21 Z1456 21),(R u101 (R u85 Z2742 85) 101),Z3979,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2826 63),Z4013⟩,⟨Z401,(R u101 Z1936 101),Z3323,Z4134⟩,⟨Z718,(R u37 Z2287 37),Z3645,Z718⟩,⟨(R u21 Z1130 21),Z2477,Z3875,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u100 Z1750 100),(R Z2910 u116 116),Z4037⟩,⟨(R u12 Z471 12),Z2011,Z3432,Z4154⟩,⟨Z812,Z2348,Z3713,Z812⟩,⟨(R u32 Z1202 32),(R u52 Z2601 52),Z3907,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1851 100),Z3052,Z4086⟩,⟨(R u12 Z513 12),Z2053,Z3517,(R u12 Z513 12)⟩,⟨Z959,Z2375,Z3763,Z959⟩,⟨(R (R Z1311 u28 28) u58 58),(R u52 Z2656 52),Z3959,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z284,(R u101 Z1892 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4116⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z2142 u58 58),Z3575,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),Z2413,Z3833,(R u85 Z1062 85)⟩,⟨(R u32 Z1503 32),Z2768,Z3984,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1659,(R Z2856 u127 127),Z4021⟩,⟨(R u1 Z408 1),(R u101 Z1941 101),Z3331,Z4138⟩,⟨Z722,(R (R Z2325 u105 105) u125 125),Z3665,Z722⟩,⟨(R u85 Z1159 85),Z2485,Z3880,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1763,(R u57 Z2928 57),Z4042⟩,⟨(R u12 Z475 12),Z2026,Z3439,Z4158⟩,⟨(R u21 (R u1 Z842 1) 21),Z2356,Z3719,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1221,Z2639,Z3915,Z1221⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z3111 57),Z4090⟩,⟨(R u27 (R u12 Z518 12) 27),Z2057,Z3524,(R u27 (R u12 Z518 12) 27)⟩,⟨Z989,Z2387,Z3792,Z989⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u52 Z2665 52),Z3967,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1898 101),Z3301,Z4120⟩,⟨(R Z643 u5 5),Z2188,Z3613,(R Z643 u5 5)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2426,Z3841,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1512 32),Z2777,Z3995,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1678 1) 37),Z2869,Z4026⟩,⟨(R u65 Z443 65),(R u37 Z1969 37),Z3341,Z4143⟩,⟨(R (R Z748 u16 16) u31 31),Z2335,Z3689,(R (R Z748 u16 16) u31 31)⟩,⟨(R u32 Z1187 32),Z2541,Z3884,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1788 u36 36),(R u122 (R u121 Z2975 121) 122),Z4046⟩,⟨Z484,Z2045,Z3456,Z4165⟩,⟨Z898,Z2366,Z3746,Z898⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3947,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u12 Z158 12),(R u37 Z1875 37),Z3158,Z4095⟩,⟨(R u27 Z528 27),(R u57 Z2076 57),Z3551,(R u27 Z528 27)⟩,⟨(R u92 Z1023 92),(R u63 Z2394 63),Z3816,(R u92 Z1023 92)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R u37 (R u21 Z2716 21) 37),Z3973,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨Z331,(R u37 Z1906 37),(R (R Z3312 u96 96) u127 127),Z4125⟩,⟨(R Z665 u69 69),(R (R Z2195 u44 44) u59 59),Z3617,(R Z665 u69 69)⟩,⟨(R u21 Z1083 21),(R (R Z2456 u44 44) u64 64),Z3860,(R u21 Z1083 21)⟩,⟨(R u32 Z1516 32),Z2802,Z4000,(R u32 Z1516 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1543,(R u63 Z2815 63),Z4010⟩,⟨Z363,(R u37 Z1913 37),Z3318,Z4130⟩,⟨Z700,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3635,Z700⟩,⟨(R u85 Z1110 85),Z2464,Z3868,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z39 1),Z1732,(R Z2906 u116 116),Z4031⟩,⟨Z465,(R u101 Z1987 101),Z3399,Z4150⟩,⟨Z773,Z2343,Z3707,Z773⟩,⟨(R u32 Z1197 32),(R (R Z2590 u113 113) u116 116),Z3901,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z116 65),Z1808,(R u122 (R u121 Z2980 121) 122),Z4083⟩,⟨Z504,(R u100 Z2050 100),Z3500,Z504⟩,⟨(R u27 Z945 27),Z2371,Z3759,(R u27 Z945 27)⟩,⟨Z1288,(R u52 Z2651 52),Z3953,Z1288⟩⟩,⟨⟨(R u100 Z183 100),(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64),Z4100⟩,⟨(R (R Z562 u76 76) u91 91),(R (R Z2138 u44 44) u58 58),Z3570,(R (R Z562 u76 76) u91 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2404,Z3825,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1481 85),Z2753,Z3981,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2829,Z4014⟩,⟨Z403,(R u101 Z1937 101),Z3325,Z4135⟩,⟨Z719,(R u101 Z2304 101),Z3651,Z719⟩,⟨(R u21 Z1133 21),(R Z2482 u108 108),Z3876,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u100 Z1751 100),(R Z2911 u116 116),Z4039⟩,⟨(R u12 Z472 12),Z2019,Z3433,Z4155⟩,⟨Z818,Z2349,Z3715,Z818⟩,⟨Z1205,(R u52 Z2604 52),Z3908,Z1205⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4087⟩,⟨(R u27 (R u12 Z515 12) 27),(R u100 Z2054 100),Z3519,(R u27 (R u12 Z515 12) 27)⟩,⟨Z969,Z2382,Z3764,Z969⟩,⟨(R (R Z1312 u28 28) u58 58),(R u52 Z2658 52),Z3962,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z288,(R u101 Z1894 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4117⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z2143 u44 44) u58 58),Z3578,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1064 85),Z2415,Z3835,(R u85 Z1064 85)⟩,⟨(R u32 Z1504 32),Z2770,Z3989,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1666 1) 37),(R Z2858 u127 127),Z4023⟩,⟨(R u1 Z417 1),Z1957,Z3333,Z4139⟩,⟨Z724,Z2329,Z3666,Z724⟩,⟨(R u85 Z1168 85),(R Z2486 u108 108),Z3881,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4043⟩,⟨Z476,(R Z2034 u36 36),Z3446,Z4159⟩,⟨(R u21 (R u1 Z847 1) 21),Z2358,Z3722,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1227,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3942,Z1227⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z3112 57),Z4091⟩,⟨(R u27 (R u12 Z520 12) 27),(R u57 Z2067 57),Z3525,(R u27 (R u12 Z520 12) 27)⟩,⟨Z992,(R u63 Z2388 63),Z3795,Z992⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u52 (R Z2672 u36 36) 52),Z3968,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z309,(R u101 Z1901 101),Z3302,Z4121⟩,⟨Z645,(R (R Z2191 u44 44) u59 59),Z3614,Z645⟩,⟨(R u21 Z1077 21),(R Z2434 u127 127),Z3854,(R u21 Z1077 21)⟩,⟨(R u32 Z1513 32),Z2790,Z3996,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1692 65) 101),(R u52 Z2871 52),Z4027⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 Z1970 37),Z3351,Z4144⟩,⟨(R (R Z749 u16 16) u31 31),Z2339,Z3690,(R (R Z749 u16 16) u31 31)⟩,⟨(R u32 Z1190 32),(R u52 Z2553 52),Z3885,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1796 100),(R u122 (R u121 Z2976 121) 122),Z4047⟩,⟨Z491,Z2046,Z3460,Z491⟩,⟨Z901,Z2367,Z3752,Z901⟩,⟨(R u57 Z1242 57),(R (R Z2645 u116 116) u123 123),Z3948,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z164 u36 36),(R u37 Z1878 37),Z3166,Z4096⟩,⟨(R u27 Z531 27),(R u57 Z2080 57),Z3563,(R u27 Z531 27)⟩,⟨(R u92 Z1032 92),(R u63 Z2398 63),Z3817,(R u92 Z1032 92)⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u37 (R u21 Z2719 21) 37),Z3974,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨Z334,(R u37 Z1907 37),(R (R Z3313 u96 96) u127 127),Z4126⟩,⟨Z671,(R Z2196 u59 59),Z3618,Z671⟩,⟨(R u21 Z1085 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3861,(R u21 Z1085 21)⟩,⟨Z1519,Z2804,Z4002,Z1519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
