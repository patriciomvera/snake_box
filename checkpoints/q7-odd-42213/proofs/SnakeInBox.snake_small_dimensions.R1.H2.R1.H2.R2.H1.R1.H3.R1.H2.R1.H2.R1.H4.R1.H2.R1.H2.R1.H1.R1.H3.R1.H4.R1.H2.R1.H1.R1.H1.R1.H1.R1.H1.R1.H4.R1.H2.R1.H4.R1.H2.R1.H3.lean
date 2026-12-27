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
private def s2692193 : Store4 := (node (node (node (node (node (lf 155653) (lf 9224227824150620029082) (lf 68726792429645) (lf 11274616867)) (node (lf 936828446616682632) (lf 745551) (lf 16443547861) (lf 16644595832)) (node (lf 999903581552459926) (lf 14698569875) (lf 3244331) (lf 999903581552459926)) (node (lf 15906218149) (lf 123710025195679) (lf 3539321) (lf 15906218149))) (node (node (lf 10000343173) (lf 21475328048) (lf 7584210991) (lf 1925155)) (node (lf 5704425477) (lf 14027432133) (lf 16980599003) (lf 136353804124246)) (node (lf 99517145063557) (lf 1761367) (lf 3375425) (lf 99517145063557)) (node (lf 16040452239) (lf 140752589652176) (lf 1294480) (lf 16040452239))) (node (node (lf 11208302727) (lf 13758931077) (lf 141303419347121) (lf 126455112319016)) (node (lf 5838659603) (lf 16040730831) (lf 9445872510601273245884) (lf 15772467302)) (node (lf 127005338427527) (lf 16846135515) (lf 3424597) (lf 127005338427527)) (node (lf 3557187603) (lf 6912794663) (lf 16912613500) (lf 3557187603))) (node (node (lf 11342585993) (lf 15503777927) (lf 2023635) (lf 138550545711156)) (node (lf 121506572181645) (lf 132506252353741) (lf 3293443) (lf 121506572181645)) (node (lf 1925293) (lf 139103322218709) (lf 3211625) (lf 1925293)) (node (lf 9002857884217955877012) (lf 8120999977) (lf 1294371) (lf 9002857884217955877012)))) (node (node (node (lf 1335429) (lf 8389107765) (lf 132507057823949) (lf 1335363)) (node (lf 1204243) (lf 1679555) (lf 16712130775) (lf 15034122324)) (node (lf 303139) (lf 1531274456545771540) (lf 3375413) (lf 303139)) (node (lf 8707709976289488437388) (lf 122610245099679) (lf 3391869) (lf 8707709976289488437388))) (node (node (lf 11074117765) (lf 680003) (lf 132507192058063) (lf 16107462768)) (node (lf 117110136283283) (lf 14832738501) (lf 68727732019293) (lf 1835115)) (node (lf 125906229436549) (lf 12617996332616565440534) (lf 3178821) (lf 125906229436549)) (node (lf 7583703081) (lf 8634112179769926238370) (lf 12080775220) (lf 7583703081))) (node (node (lf 11208417415) (lf 125908377247941) (lf 1153054011731607728) (lf 138549740404776)) (node (lf 117657878806662) (lf 16040845519) (lf 25636487262) (lf 16107044971)) (node (lf 11342766245) (lf 9224371956933029675162) (lf 3408215) (lf 11342766245)) (node (lf 12148170899) (lf 1108016365720846502) (lf 1278019) (lf 12148170899))) (node (node (lf 112710479126669) (lf 8486466157489704943750) (lf 2056371) (lf 14362894422)) (node (lf 990878240020267148) (lf 16174948497) (lf 3449251) (lf 990878240020267148)) (node (lf 1532067) (lf 139103322218653) (lf 3285391) (lf 1532067)) (node (lf 20804059158) (lf 893035) (lf 1294403) (lf 20804059158)))) (node (node (node (lf 1597575) (lf 139100906021045) (lf 139104127590573) (lf 14362001443)) (node (lf 12013707411) (lf 1794255) (lf 17249018103) (lf 131955623329876)) (node (lf 1351843) (lf 121510330785989) (lf 3522869) (lf 1351843)) (node (lf 12819243183) (lf 141302345490653) (lf 3539325) (lf 12819243183))) (node (node (lf 13221798021) (lf 1728707) (lf 1080995317913796814) (lf 16912769148)) (node (lf 117110136283269) (lf 14832738445) (lf 1711436585126035516) (lf 16913268860)) (node (lf 1368103) (lf 1108007568553951382) (lf 3342663) (lf 1368103)) (node (lf 97318390276241) (lf 1099008066820260004) (lf 14362476630) (lf 97318390276241))) (node (node (lf 1122313) (lf 56630687948871) (lf 679987) (lf 117659824472116)) (node (lf 87421711769747) (lf 16174948559) (lf 141303956250849) (lf 16912449643)) (node (lf 11342749833) (lf 1567320846287716428) (lf 3178845) (lf 11342749833)) (node (lf 1387141674136125476) (lf 7584145509) (lf 1835164) (lf 1387141674136125476))) (node (node (lf 87420906365063) (lf 114362498449544) (lf 9224480056518695862450) (lf 15302418532)) (node (lf 87421577519247) (lf 5839167571) (lf 3375385) (lf 87421577519247)) (node (lf 7315267629) (lf 139103053652125) (lf 3391859) (lf 7315267629)) (node (lf 2031784) (lf 1941739) (lf 1835166) (lf 2031784)))) (node (node (node (lf 4630585349) (lf 139100905971869) (lf 9298226494919463764140) (lf 15301640227)) (node (lf 7748434236364146507923) (lf 1053962173398220994) (lf 1024123) (lf 125358687682646)) (node (lf 1351717) (lf 1098999269653364884) (lf 3473719) (lf 1351717)) (node (lf 11745419407) (lf 123709958095056) (lf 3441023) (lf 11745419407))) (node (node (lf 4764917767) (lf 55531042021381) (lf 62129856946225) (lf 116559507521576)) (node (lf 188435) (lf 6375989319) (lf 9445872513900345131196) (lf 131956697071716)) (node (lf 6912598055) (lf 1794139) (lf 3293515) (lf 6912598055)) (node (lf 1080961229026328744) (lf 1099008066820014244) (lf 1179755) (lf 1080961229026328744))) (node (node (lf 11342520455) (lf 15503843527) (lf 2007267) (lf 12080472116)) (node (lf 837756402579759250) (lf 132505178595473) (lf 3162371) (lf 138555109113976)) (node (lf 10994736881380318609442) (lf 139103053766869) (lf 3318163) (lf 10994736881380318609442)) (node (lf 12148170901) (lf 7584145449) (lf 1925276) (lf 12148170901))) (node (node (lf 927837190414786694) (lf 13960249480) (lf 16712114357) (lf 1597547)) (node (lf 122608365592727) (lf 14698586323) (lf 3195163) (lf 122608365592727)) (node (lf 11879686285) (lf 6376087639) (lf 3375481) (lf 11879686285)) (node (lf 12685107355) (lf 1941613) (lf 1925278) (lf 12685107355))))) (node (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 68726792429613) (lf 11275624488)) (node (lf 936845489248256140) (lf 745539) (lf 16443547829) (lf 16912449603)) (node (lf 999903581552459918) (lf 1744981) (lf 3309867) (lf 999903581552459918)) (node (lf 12684992653) (lf 123710025162959) (lf 3187075) (lf 12684992653))) (node (node (lf 11074084997) (lf 1597507) (lf 7449927759) (lf 1335403)) (node (lf 5704687637) (lf 14832771277) (lf 16980598971) (lf 138552827412566)) (node (lf 125906229469349) (lf 1540282755446358086) (lf 3408193) (lf 125906229469349)) (node (lf 1450033) (lf 6913040483) (lf 1179683) (lf 1450033))) (node (node (lf 13355786375) (lf 15369674949) (lf 1153054011731837136) (lf 15771959336)) (node (lf 118208171532435) (lf 14966972615) (lf 210014909087838) (lf 131956831289446)) (node (lf 783718705347707014) (lf 14832853147) (lf 3490133) (lf 783718705347707014)) (node (lf 483379) (lf 61029808136231) (lf 1335452) (lf 483379))) (node (node (lf 756683911430455428) (lf 127008023109831) (lf 2023603) (lf 14227767363)) (node (lf 121508719730837) (lf 123709085556881) (lf 3326211) (lf 121508719730837)) (node (lf 1433763) (lf 123709890928797) (lf 3309929) (lf 1433763)) (node (lf 20804157478) (lf 8121098281) (lf 1335454) (lf 20804157478)))) (node (node (node (lf 1597573) (lf 8389107757) (lf 132507057823917) (lf 1597603)) (node (lf 1543675923) (lf 1794253) (lf 16577781975) (lf 125358553464916)) (node (lf 319523) (lf 1531270608053633044) (lf 3391797) (lf 319523)) (node (lf 7449485359) (lf 122609976598687) (lf 3416479) (lf 7449485359))) (node (node (lf 13221601413) (lf 811075) (lf 132507192058031) (lf 16643981347)) (node (lf 99516339626117) (lf 15906480325) (lf 1711436586065690716) (lf 1925344)) (node (lf 6641602578041397330052) (lf 135804653068439) (lf 3227973) (lf 6641602578041397330052)) (node (lf 11216124826914795126824) (lf 1876069) (lf 1179715) (lf 11216124826914795126824))) (node (node (lf 13355901063) (lf 125908377182341) (lf 1153054011597390000) (lf 12080144436)) (node (lf 188437) (lf 16040714383) (lf 141304224751857) (lf 16108052592)) (node (lf 11879653543) (lf 1810525) (lf 3424599) (lf 11879653543)) (node (lf 12550824083) (lf 1071983720075411622) (lf 1597596) (lf 12550824083))) (node (node (lf 112710479093893) (lf 14027382981) (lf 1859795) (lf 1835075)) (node (lf 990895282651873428) (lf 132506252353681) (lf 3514795) (lf 990895282651873428)) (node (lf 1925307) (lf 139103053717709) (lf 3342703) (lf 1925307)) (node (lf 16711590057) (lf 909419) (lf 1597598) (lf 16711590057)))) (node (node (node (lf 1335443) (lf 139100906021021) (lf 130307497500845) (lf 14362632278)) (node (lf 14161191059) (lf 1925327) (lf 17249018101) (lf 136353669906516)) (node (lf 1368227) (lf 121510330671253) (lf 3359031) (lf 1368227)) (node (lf 11879702671) (lf 141302345490641) (lf 3359103) (lf 11879702671))) (node (node (lf 1105927) (lf 1859779) (lf 1080995317913600174) (lf 98967321215016)) (node (lf 810733704834072708) (lf 15906480269) (lf 141304224522429) (lf 126459138850916)) (node (lf 3154452519) (lf 1108003719927611542) (lf 3195211) (lf 3154452519)) (node (lf 132503030833321) (lf 1062975421309026468) (lf 1835152) (lf 132503030833321))) (node (node (lf 2751537157) (lf 56630687883271) (lf 1666398938913718322) (lf 15033860148)) (node (lf 102815008792731) (lf 14027448465) (lf 141304157634800) (lf 16913358972)) (node (lf 11879653513) (lf 123709890978005) (lf 3277149) (lf 11879653513)) (node (lf 1387141674136125460) (lf 8121016421) (lf 15302099044) (lf 1387141674136125460))) (node (node (lf 96217938927759) (lf 114362498449544) (lf 16980582645) (lf 15435874371)) (node (lf 122606218076311) (lf 6107603027) (lf 3408153) (lf 122606218076311)) (node (lf 7315234853) (lf 9298167940976811344076) (lf 3506547) (lf 7315234853)) (node (lf 1531963) (lf 1958123) (lf 15302115428) (lf 1531963)))) (node (node (node (lf 2483200005) (lf 139100905906333) (lf 1957999) (lf 15302156388)) (node (lf 1220629) (lf 6241755205) (lf 8389615707) (lf 126458199326806)) (node (lf 88255274378863047984037892) (lf 1098995421161226388) (lf 3506487) (lf 88255274378863047984037892)) (node (lf 16040452263) (lf 140752589668572) (lf 3506559) (lf 16040452263))) (node (node (lf 4765048839) (lf 11953940561512599404548) (lf 141303419363537) (lf 117659019165736)) (node (lf 5838659603) (lf 7449862223) (lf 9445872513900345000124) (lf 136354743648356)) (node (lf 6912532487) (lf 6376104027) (lf 3342667) (lf 6912532487)) (node (lf 1466419) (lf 1892455) (lf 1925264) (lf 1466419))) (node (node (lf 92918464454789) (lf 13893165191) (lf 2007251) (lf 15772057652)) (node (lf 981886983818403986) (lf 15101206733) (lf 3187075) (lf 981886983818403986)) (node (lf 1433773) (lf 121510733455517) (lf 3514795) (lf 1433773)) (node (lf 12685058213) (lf 8121016361) (lf 16107405424) (lf 12685058213))) (node (node (lf 114908697043081) (lf 647245) (lf 16980549861) (lf 16107044931)) (node (lf 122608365592719) (lf 14295916691) (lf 3309861) (lf 122608365592719)) (node (lf 15906250925) (lf 6376054863) (lf 3408249) (lf 15906250925)) (node (lf 12819325107) (lf 68727060930661) (lf 16107421808) (lf 12819325107))))) (node (node (node (node (lf 1106053) (lf 4094124085) (lf 110016382146554406048989228) (lf 12080021539)) (node (lf 936845489248256136) (lf 12175328519692063703106) (lf 16443416757) (lf 16913031292)) (node (lf 999903581552427150) (lf 51132995624981) (lf 3326251) (lf 999903581552427150)) (node (lf 15906349229) (lf 123710025162911) (lf 3219847) (lf 15906349229))) (node (node (lf 13221568645) (lf 565315) (lf 7449927727) (lf 1925283)) (node (lf 99516339626131) (lf 15906513101) (lf 16846119099) (lf 15302656100)) (node (lf 125905424130181) (lf 1540282755446358038) (lf 3522881) (lf 125905424130181)) (node (lf 7583703087) (lf 106993846205060452603936802) (lf 1335440) (lf 7583703087))) (node (node (lf 11208351879) (lf 14295801989) (lf 1153054011731837104) (lf 131952670539816)) (node (lf 118208171532423) (lf 16040714439) (lf 25636585582) (lf 136354877866086)) (node (lf 1384489) (lf 16846151899) (lf 3539285) (lf 1384489)) (node (lf 417811) (lf 13208364209366475784230) (lf 11275567144) (lf 417811))) (node (node (lf 86321394720901) (lf 127007486173319) (lf 2056419) (lf 14228676692)) (node (lf 121508719730829) (lf 16175079633) (lf 3350935) (lf 121508719730829)) (node (lf 1532079) (lf 139103322218701) (lf 3309933) (lf 1532079)) (node (lf 20804157462) (lf 1621361844068073572) (lf 11275583528) (lf 20804157462)))) (node (node (node (lf 1204359) (lf 68723570810925) (lf 139104396091597) (lf 14227767331)) (node (lf 10134659219) (lf 1925325) (lf 2039929) (lf 126458065109076)) (node (lf 417827) (lf 12544200348022960848916) (lf 3424565) (lf 417827)) (node (lf 7449468967) (lf 1008928926708973774) (lf 3441021) (lf 7449468967))) (node (node (lf 11074183301) (lf 1614019) (lf 132507191861423) (lf 16644333688)) (node (lf 117108525670533) (lf 13758931085) (lf 1711436586065690684) (lf 16107962480)) (node (lf 8412490009117514285188) (lf 1108007568553951430) (lf 3260741) (lf 8412490009117514285188)) (node (lf 97318524493969) (lf 6778560549) (lf 1597584) (lf 97318524493969))) (node (node (lf 13356032135) (lf 8412670172895966150788) (lf 1007699) (lf 13087703092)) (node (lf 153933104447496) (lf 8781650092566125265038) (lf 141304224751841) (lf 16643981419)) (node (lf 11342766217) (lf 68725718605909) (lf 3490135) (lf 11342766217)) (node (lf 837768498751226002) (lf 1108012517094375590) (lf 14228357204) (lf 837768498751226002))) (node (node (lf 918828891648401540) (lf 13356277897) (lf 1859763) (lf 1835203)) (node (lf 990895282651873420) (lf 8855446076609906966672) (lf 3547567) (lf 990895282651873420)) (node (lf 1053944579064430754) (lf 121510330736797) (lf 3482023) (lf 1053944579064430754)) (node (lf 1474728) (lf 876643) (lf 14228373588) (lf 1474728)))) (node (node (node (lf 1597587) (lf 103915996946589) (lf 8855504637150434525356) (lf 1835043)) (node (lf 10403111059) (lf 1794243) (lf 140754200477940) (lf 138552693194836)) (node (lf 1466531) (lf 1098999269653364932) (lf 3408183) (lf 1466531)) (node (lf 16040468655) (lf 141302345474257) (lf 3383707) (lf 16040468655))) (node (node (lf 2617319431) (lf 1613893) (lf 1076488969238724782) (lf 11274838056)) (node (lf 954862087049461892) (lf 8707854109071898083468) (lf 139104127525053) (lf 15301697636)) (node (lf 2751782919) (lf 1108007568553853078) (lf 3244363) (lf 2751782919)) (node (lf 132503030800529) (lf 1099004218327990436) (lf 15302000740) (lf 132503030800529))) (node (node (lf 92918464454791) (lf 12027736546106338197510) (lf 2023669) (lf 125356405981236)) (node (lf 120407194837147) (lf 132506252353743) (lf 141304157569248) (lf 136355548954736)) (node (lf 792726454291169416) (lf 139103322218715) (lf 3162463) (lf 792726454291169416)) (node (lf 1387137825643986964) (lf 6913040425) (lf 15436316774) (lf 1387137825643986964))) (node (node (lf 113810124972175) (lf 13289160840) (lf 16712114405) (lf 15436636262)) (node (lf 105014032031887) (lf 5704933395) (lf 3490073) (lf 105014032031887)) (node (lf 11879686309) (lf 9298167940976811278492) (lf 3539315) (lf 11879686309)) (node (lf 11585104750433446281242) (lf 1925347) (lf 15436333158) (lf 11585104750433446281242)))) (node (node (node (lf 4630683653) (lf 1135011022429913260) (lf 7584211047) (lf 15435874339)) (node (lf 3556941843) (lf 7315497029) (lf 8389615675) (lf 15772336214)) (node (lf 99517413531813) (lf 9003002017000365523092) (lf 3522871) (lf 99517413531813)) (node (lf 12819226767) (lf 1153045214564942032) (lf 3539327) (lf 12819226767))) (node (node (lf 9597689991) (lf 14295867589) (lf 141303419363505) (lf 15033761832)) (node (lf 5838659591) (lf 14027448519) (lf 9445872513899808129212) (lf 138553766936676)) (node (lf 127005338443943) (lf 6376087635) (lf 3375445) (lf 127005338443943)) (node (lf 434227) (lf 7449927751) (lf 16107307120) (lf 434227))) (node (node (lf 9731907717) (lf 15503909063) (lf 2056439) (lf 131953475846196)) (node (lf 981886983952621714) (lf 16174948557) (lf 3227907) (lf 981886983952621714)) (node (lf 1417379) (lf 139103053766813) (lf 3228003) (lf 1417379)) (node (lf 12685058197) (lf 8121098341) (lf 16644276344) (lf 12685058197))) (node (node (lf 114910844559501) (lf 630851) (lf 16980549845) (lf 16107724912)) (node (lf 855771350710796430) (lf 14698602707) (lf 3457321) (lf 855771350710796430)) (node (lf 12684992677) (lf 1576312102422495310) (lf 3424633) (lf 12684992677)) (node (lf 12819325083) (lf 68727060930637) (lf 16644292728) (lf 12819325083))))) (node (node (node (node (lf 1204357) (lf 8389107771) (lf 139104396091621) (lf 12080930868)) (node (lf 936845489248239752) (lf 1695949) (lf 16712130791) (lf 117661971955796)) (node (lf 8191210140077751713934) (lf 1531274456545771588) (lf 3211569) (lf 8191210140077751713934)) (node (lf 15906218125) (lf 123710025097375) (lf 3375485) (lf 15906218125))) (node (node (lf 10000375941) (lf 581699) (lf 110620845065368920025317422) (lf 16107044899)) (node (lf 117108525670547) (lf 14027432077) (lf 2072701) (lf 15436873830)) (node (lf 125906229502117) (lf 1540278906820018198) (lf 3547567) (lf 125906229502117)) (node (lf 7583703085) (lf 15504023779) (lf 11275468840) (lf 7583703085))) (node (node (lf 13355835527) (lf 15369543813) (lf 1085498367919390896) (lf 136350717116456)) (node (lf 86871553228934) (lf 13893165199) (lf 25636585566) (lf 138553901154406)) (node (lf 10920688686960707141640) (lf 14967070875) (lf 3359063) (lf 10920688686960707141640)) (node (lf 12550840499) (lf 1108016365720846534) (lf 12080873524) (lf 12550840499))) (node (node (lf 95118293082253) (lf 127008023044231) (lf 2056403) (lf 14362001475)) (node (lf 846763051944411276) (lf 15101206673) (lf 3416479) (lf 846763051944411276)) (node (lf 1925295) (lf 123709890863261) (lf 3211631) (lf 1925295)) (node (lf 170427658059798) (lf 1621361844068073512) (lf 12080889908) (lf 170427658059798)))) (node (node (node (lf 1335431) (lf 103916399665309) (lf 139104127590605) (lf 14228414548)) (node (lf 10403094675) (lf 1695939) (lf 3080313) (lf 15772319828)) (node (lf 811043) (lf 1531274456545656852) (lf 3506485) (lf 811043)) (node (lf 11879702695) (lf 1008928926708908190) (lf 3506557) (lf 11879702695))) (node (node (lf 13221666949) (lf 1630403) (lf 131407143362735) (lf 16912449571)) (node (lf 117110136348821) (lf 15906611405) (lf 1711436586065559612) (lf 16644833400)) (node (lf 8412526040113556504708) (lf 999917328870719638) (lf 3227975) (lf 8412526040113556504708)) (node (lf 132503030849705) (lf 1099008066820260036) (lf 14228258900) (lf 132503030849705))) (node (node (lf 7305658333200028598407) (lf 1630279) (lf 1007667) (lf 116560312827956)) (node (lf 155037179535378) (lf 15101206735) (lf 141304224686305) (lf 16644923512)) (node (lf 11879653541) (lf 68725718556749) (lf 3539287) (lf 11879653541)) (node (lf 1482805) (lf 1108016365720617126) (lf 14362574934) (lf 1482805))) (node (node (lf 918828892453707908) (lf 13960265924) (lf 1728691) (lf 15301640259)) (node (lf 990895282651824268) (lf 1728595) (lf 3383707) (lf 990895282651824268)) (node (lf 1417261) (lf 139103053717661) (lf 3359091) (lf 1417261)) (node (lf 2031796) (lf 1007723) (lf 14362591318) (lf 2031796)))) (node (node (node (lf 873787397950718084) (lf 139100905971885) (lf 9298240007368015970476) (lf 1835171)) (node (lf 12013723795) (lf 1925339) (lf 2056315) (lf 15034138710)) (node (lf 1859747) (lf 990909030104334484) (lf 3424567) (lf 1859747)) (node (lf 12819226791) (lf 1153045214564942032) (lf 3408255) (lf 12819226791))) (node (node (lf 4764803079) (lf 55531042086981) (lf 1974385) (lf 13087604776)) (node (lf 1237015) (lf 1695823) (lf 9445872513900345131228) (lf 15772450916)) (node (lf 6912548903) (lf 9076798001593970114710) (lf 3260747) (lf 6912548903)) (node (lf 797232803100295312) (lf 9003074083391570215076) (lf 15436218470) (lf 797232803100295312))) (node (node (lf 9731907719) (lf 14430101703) (lf 2056437) (lf 126455917625396)) (node (lf 120407060603027) (lf 123709085573265) (lf 141303889133792) (lf 138554572243056)) (node (lf 483375) (lf 123709890977949) (lf 3211615) (lf 483375)) (node (lf 1387141674136010772) (lf 8121098343) (lf 1278059) (lf 1387141674136010772))) (node (node (lf 113811198713999) (lf 13960265864) (lf 16712114389) (lf 1925187)) (node (lf 105014031999119) (lf 14430150867) (lf 3522841) (lf 105014031999119)) (node (lf 12685025453) (lf 1826911) (lf 3252619) (lf 12685025453)) (node (lf 12819341499) (lf 2056427) (lf 1294443) (lf 12819341499)))) (node (node (node (lf 4630814725) (lf 12819316910) (lf 7584211023) (lf 15436374118)) (node (lf 5704425491) (lf 7315628109) (lf 1007675) (lf 131955757547606)) (node (lf 125905692598437) (lf 1098999269653250196) (lf 3391803) (lf 125905692598437)) (node (lf 16040583343) (lf 140752589668560) (lf 1278096) (lf 16040583343))) (node (node (lf 10134560903) (lf 15369609413) (lf 141303419347153) (lf 125355600674856)) (node (lf 712727) (lf 14966989007) (lf 9335178535360133824700) (lf 15435915366)) (node (lf 127004935774343) (lf 14967087323) (lf 3391829) (lf 127004935774343)) (node (lf 3959857203) (lf 7449927719) (lf 16644178040) (lf 3959857203))) (node (node (lf 11342520453) (lf 14430036103) (lf 2023651) (lf 136351522422836)) (node (lf 121508719730843) (lf 14027432081) (lf 3252619) (lf 121508719730843)) (node (lf 1532077) (lf 123709890928845) (lf 3408231) (lf 1532077)) (node (lf 12148056213) (lf 7584129065) (lf 16912711804) (lf 12148056213))) (node (node (lf 792713258540826760) (lf 647235) (lf 16980549813) (lf 16643981379)) (node (lf 999886538786652302) (lf 14430134419) (lf 3195179) (lf 999886538786652302)) (node (lf 11611185293) (lf 123710025195735) (lf 3449251) (lf 11611185293)) (node (lf 16845889723) (lf 68727060930605) (lf 16912728188) (lf 16845889723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9236dc499098d 0x113418346dd85e2 0x113426346df8956 0x41402582cc8dc3) (w 0x6440ca80dd070e 0xab403646e382ca 0x120c242824c80db 0x130422b84bc8dcb)) (q (w 0x130605181d2897b 0x16542a346e7837a 0x1ba62ca85128a8f 0xee2375c58b0b11) (w 0x13121d9c3b308b2 0x113c0f243b9883a 0x166428d86ed898e 0x152c2a684e909d6))) (q (q (w 0xe1c1c082988ddf 0x1bce22883248de3 0xc5e18f845b062d 0x12dc18fc4670631) (w 0x6f40f246f588fa 0x1be62ca85928def 0x118419a46fb8b0e 0xe0c12b832f865e)) (q (w 0x1bf6122831a866b 0x101c34546ff8162 0x1b62380c6910d2a 0x15e2381c47908fe) (w 0x1c1624785930b2a 0x14ca383c58b0a45 0xb941cb47098b0a 0x13bc2b784528e17)))) (q (q (q (w 0x1c3623984948adf 0x1432387c4770929 0x1ba428447118afe 0x1c562c5853e8e27) (w 0xf3238bc4ef0a11 0x1c1c285471984ba 0x1c6e12e83328e0f 0x150238ec4990985)) (q (w 0xe14198471f8afe 0x1c8e275859a8e43 0x1312392c23d0629 0x1adc0b647278932) (w 0x476088811d0246 0x1482394c25f065d 0xf4c35245958b2a 0x1cb617282768e57))) (q (q (w 0xc5a27cc58509f1 0xb941d0472f847a 0x1cce0de81d48e63 0x1cd623c84730cc1) (w 0x12f239bc44f0989 0x11f43494739880e 0x156429c473b88e6 0x140e0ac82850a06)) (q (w 0x1cf623f84730cbd 0x141239fc25f002d 0xc62282c15909ca 0x11fc25d474185ee) (w 0x107426447438432 0xdbc23e83188e8b 0x9d415082768e8f 0x1d2e2c5850a8e93))))) (q (q (q (q (w 0x1a063168681002d 0x12f23a6c45b0975 0x1d461b8874f881a 0x1d4e2a1855b0a1d) (w 0x164a3aac25f0665 0x156c2a145958b2a 0x1d4e3a9830a8eaf 0x15f239fc22f0e7d)) (q (w 0x1c542bd47598afe 0xbc43adc48f0616 0x1d7e1e886ac8ebb 0x131a3b0c4070885) (w 0x12841a44763889e 0x1d9e1b283968ecb 0x1d0a3b4c4510615 0xb1421a476b86d2))) (q (q (w 0x1dbe15584428edb 0xb0c19f82a90531 0xd223b8c39f0742 0xc9206bc30101ae) (w 0x17ac00b46e18dc2 0x1c442c645eb8bc6 0x1dce2bf858c8e23 0x11c23bac711095d)) (q (w 0xdb439747778682 0x1dee24c84ae8ef3 0x161a3bec4990959 0xddc263477f8dd2) (w 0xb0c1a3838c8f03 0xed21c6c10501fa 0x129423847838486 0xa1438485668f0b)))) (q (q (q (w 0x15fc2a54567884e 0x1e2619185990f0f 0x145e2cc857f0a2d 0x105a2bfc57709b9) (w 0x1e2e1d783b50302 0x846108821702d9 0xa14001857f0a69 0x15fe2bb8534842f)) (q (w 0x1e3606a835d0691 0x11c23c7c40f075d 0x78a3c8c1cb0946 0x86c0b64793837a) (w 0x7f410f42138426 0x138a0fec10501fe 0x8d41d744e389ca 0x1e562ad854c89cb))) (q (q (w 0x17413c47978a36 0x13a42cc86da8f33 0x1264255454b8a96 0x1e7624384948f37) (w 0x12523cfc587095d 0xbc419147a188ea 0x13bc28987928f47 0x11240bd844289df)) (q (w 0x50a0bdc4430832 0x79a0c7c18f0296 0xffc25645138f2e 0x1e9621c84ac8f2f) (w 0x163227bc4ed09ed 0x8d4255830f0e3e 0x1c7e1d883b507f2 0x150c257844d0611)))))) (q (q (q (q (q (w 0x143c27484eb0b1a 0x1374001450d8a1a 0x150418444dd89be 0x74c2c6845109d2) (w 0xeba26fc50d095e 0xbf43c244e988ea 0x28c10484de8a83 0xa7614e84aa8a87)) (q (w 0x1472187c09b061d 0x4f40b6451d89da 0x1cce05187328b1b 0x74a276c4ed0a21) (w 0x28c286c44f0a1a 0x562288c5430412 0x14d414245018a02 0x854107816c8a6b))) (q (q (w 0xc1c22684ae842b 0x14fe273853f0b12 0x1e422a1c0d50691 0x28c0ea479185fe) (w 0x1ea620883b08f4f 0x136626d84d90005 0x7a226dc3df0d79 0xc9c2a684eb0a36)) (q (w 0x151c28444eb817e 0x13f62b684fc8f57 0x15362a687230985 0x1e9a289c513064d) (w 0x1dea2b6c109021a 0x63a391c4e70b12 0x11cc3ce418f8226 0x26c1a583188f5b)))) (q (q (q (w 0xc9c22881e68f5f 0x1ece12583b48f63 0x3aa3dac4750761 0x113c25747b781a2) (w 0x139c285858903a6 0x142e125831689cf 0xcc22c4c08f01fd 0x1c242ab47b985ee)) (q (w 0x1c4c0e94557850a 0x1eee1c283988e13 0x1ef61da82ab0761 0xf32261c41d0985) (w 0xcb23dfc487074e 0xdfc19647c18706 0xb1421947c385fa 0xd9416d83a08f8b))) (q (q (w 0x164e38b85928f8f 0x193432d86f10bcd 0x1c5e16a839e8de3 0x1f2616a8383073d) (w 0xe6a3e5c3670741 0x12b23e6c37f06ae 0x1dcc2be47cf87f6 0x151c2bc457d895e)) (q (w 0x80606982008ee7 0xf323e8c4070971 0xb9422447d38086 0x1f5e159806e8fab) (w 0xcba271c4e30005 0x122c1e647d986fe 0x1ae23eec3a70fb7 0x2123efc3e307c2))))) (q (q (q (q (w 0x98413b47e185ce 0x149629385248fc7 0xc62293c0750599 0x8fc1d747e586c2) (w 0xddc1cd47e78812 0x1fae1d383c68fd3 0x14aa3f6c2610e59 0x14ae11d82850afe)) (q (w 0xa6014817f0259 0xa2036c02b00d9 0x4540e640298222 0x5fe1f98434825b) (w 0x9a20e6c3f30861 0x8cc1d44269845e 0x936116824c8753 0x50a218c22d0dc9))) (q (q (w 0xfcc21941438226 0x10561f884148867 0x106220bc3f1082d 0x444095441987e2) (w 0x4be088812e8257 0x1c3a21ac3f30ed9 0xfcc3e2457f8912 0x10161f484048dcb)) (q (w 0x95211dc2250475 0xfac2134255844e 0xe961f683a4884f 0x1e0a08dc1090235) (w 0x11ec3d4476d8902 0x1ea624087b28f07 0x1b8a3b8c22d0ee1 0x138400141938326)))) (q (q (q (w 0x56627f81588007 0xa120fac51f03e9 0x14dc14244e18a66 0x147e29c828489ff) (w 0xe92142c53b0509 0x15c422943a58aba 0x14de2ba84528a67 0x7d2229c57308a5)) (q (w 0x162c29941f58b16 0x13d62ad84f48a67 0x56229cc5830aa9 0x161427041598b0a) (w 0x14be2bb852e89c3 0x14b21d2c5770749 0x15a427f452d8ad2 0xe2ac800289ff))) (q (q (w 0x5a28fc5590a3d 0x8c400b428f851e 0x8b611680168463 0x5a29dc679002d) (w 0x8bc00b42238446 0x8ce1198016845f 0x5a144c289002d 0x18dc00b4295852a)) (q (w 0x156633880168aab 0x5a2adc665002d 0x19f400b455d8d0a 0x15c633480168ad3) (w 0x5a2b9c675002d 0x193400b45758cda 0x160e2d680168aef 0xa6200bc5cb002d))))))) (q (q (q (q (q (q (w 0x182c14c4015802a 0x2e00582988b0b 0x1612008c0110531 0x45c1d442998c4a) (w 0x14ee311853a8753 0x8ca111c6090445 0x43c1d24233822e 0x15563018554874b)) (q (w 0x156a2acc61b0ab1 0x18c42ae455b8c1e 0x15a631485688abb 0x15ca2b8c6130ae1) (w 0x185c2ba45738c3e 0x15de30385768aeb 0x5a2c1c5a50b05 0x340c940178b86))) (q (q (w 0xbec12282308327 0x11f41b08319062e 0xb9412182788b0b 0x4400a86808b17) (w 0x9e22d2c6cf0016 0x7922d6c2e5048e 0x172e2ce85c38a3a 0x182e20a81850975)) (q (w 0xc6418b82ab08ce 0x188e1b086f508fa 0x189632e83dd0ca9 0x18de35e83dd0dad) (w 0x193634583dd0d21 0x19961e983dd0d85 0x12da334c2090b8d 0xb541cb460b8c16)))) (q (q (q (w 0x19c637786dc8cdb 0x85a33ac1bb03c9 0x74a10bc2f505e6 0xbce3a587150ed2) (w 0x1e3217ac50d09bd 0x137e250838905fa 0x72417f80c30131 0x782286c0a501a2)) (q (w 0x19d604d80cb0cea 0x2e433cc1c503c9 0x19f604d830a8173 0x11440f246858e2a) (w 0x1bd605783188dc7 0x1da605480b10445 0x21a3c6c36b0e49 0x1ca23d9c06500ba))) (q (q (w 0x1be43764729818a 0xfbc25686d08ddb 0x12643e747c587d2 0x1fc61f784aa8fdf) (w 0x12ba3aac0c50ea9 0x1bac3cd47f3893a 0x1bfe24286fe8feb 0x13123fbc3fb0f35)) (q (w 0x89418347f98316 0x97419647fb8452 0xfa43f847fd8916 0x1fce10387f28fe3) (w 0x12ea3edc25d0fb5 0x11a623f81e108d2 0xc723ffc25d078d 0xbdc37a480185ee))))) (q (q (q (q (w 0xc41164803890a 0x540088558900b 0xbdc38d48078016 0x201608888049013) (w 0x20a405c49f0989 0x8ba16cc07505b2 0x1594202480d802a 0x15ac21344058a3e)) (q (w 0x15960a281f0884f 0x5400580110ae1 0x128c25f456b8d3a 0x1bb637486ec901f) (w 0x12e23fec2f70ff9 0x10ac1e748118946 0x205600888049027 0x1d4626582190ea1))) (q (q (w 0x205e05780b1002d 0x203612b825f1019 0x20660f0802901cd 0x1b2c00a80110ad1) (w 0x207637481e49037 0x2a4117481f8a42 0x208e17b86fe9043 0x209605b825d065d)) (q (w 0x209e12b838b0659 0x9da414c05704ed 0x93413a482b85a6 0x2a440b482d8e92) (w 0xf1c0cd8142902f 0xf542b9482f879a 0x20ce15f82769063 0x9ba1d4c3f50751)))) (q (q (q (w 0x9ba41ac277004a 0x2a418d4837849a 0x20ee10184b09073 0x8c241ec03f04e1) (w 0x77418c483f85fe 0x118418c48418976 0x211616084329087 0x1b7a3fdc7fb0cc5)) (q (w 0x1bac38a8401046e 0x211e10484ac8dbf 0xd4c046800b045d 0x12c18a831b06be) (w 0x212e167839e9093 0x67403c484d870e 0xa441c0810101fe 0x676299859680f3))) (q (q (w 0x9c15880e100dd 0x9e040808502f2 0xc6a037c2c304d1 0x133c25b417988ee) (w 0x213e1b083168563 0x1312428c407096d 0xeca429c7950b36 0x1043e9485587f2)) (q (w 0x18fc1ee86448fa7 0x1364294823a90af 0x102c09383b089b3 0x21661d383b08a53) (w 0xcca42dc3a709d1 0x974137485d85ee 0x218617b831490bf 0x12f2431c2430629)))))) (q (q (q (q (q (w 0xb94225486586c2 0x126438284c490cf 0xb3c41e833490d3 0xd4c189835f0022) (w 0xb941cf486b84be 0xcec19e830890db 0x21be08681e2867b 0x123a438c0bf064d)) (q (w 0x21ce43887738ee6 0x19ba43ac229044e 0x28c3ad487787ba 0x15e243cc2250452) (w 0x79443dc48f0dd2 0x21fe0de81d290fb 0xc62440c0d50b91 0x11dc441c315005e))) (q (q (w 0x221e1ec867a910b 0x1312444c6ef0651 0x161c3d2c2210f4a 0x14cc2b785230b2e) (w 0x8ac11481bd0412 0x22042f4488b8932 0x8a411388709103 0x223e2bc848e911b)) (q (w 0xd0e1a183470735 0xc5a448c8750ccd 0xe62449c0ad048a 0xbac1ce489585ce) (w 0xb941cc4897899e 0xe6417284d29133 0x9641e3489b8736 0x8242b7879e913b)))) (q (q (q (w 0x1e7e1158229037a 0x2a3adc09b0eb5 0xe6244fc39905b6 0x1ffa450c383059e) (w 0x228e1d387ff8916 0x88a452c3d70ce5 0xb54453c0150016 0x1c8e391857a9153)) (q (w 0xc9a455c2430635 0x122c19948ad8ee6 0x22c61d3882e915f 0x1c6a459c1810255) (w 0xb84454471b8916 0x1c8e391848e9153 0x31a45ac25d04e9 0x1ff438d809501e6))) (q (q (w 0x22de17b83d30ce6 0x22e623e836f097d 0x88a41bc835106d 0x1ea245dc08f015a) (w 0x200406f81e108da 0x37e09484830496 0x19ac1c288a1113d 0x88c06f87fb0696)) (q (w 0x17a42bd80d10e2a 0x21d43338677091e 0x2ac11140df8b92 0x37e2e480df011e) (w 0xd2c258c8550961 0x74412581191002 0x34427686eb0446 0x123c2f485810af6))))) (q (q (q (q (w 0x21e433184811176 0x37c32581bd0412 0x37e43a86670b92 0x19bc43a88b70ccd) (w 0x2006341888101be 0x19ac42ac3851131 0x199c40087fb0696 0x19bc1ee867b10ea)) (q (w 0x1c542f4888101be 0x37e341848f0af6 0x2292400c0d10bd1 0x170c2a7489f8916) (w 0x22861d3876c8b87 0x1722452c2430765 0x11f43f248019002 0x220c17b8890916f))) (q (q (w 0x2246111847d06c2 0x4860f0812103e1 0x21e432585c90432 0x11be237845b091a) (w 0x123c23786850af5 0x11be33182250452 0x79406e80b70e41 0x48423181bb038e)) (q (w 0xc2c04d85c90432 0x15ec23f851d0e2a 0x123c32586670b02 0x894114887910ea) (w 0x2244331846f091a 0x200411180df1102 0x6f440e40df8cd6 0x22ec2c2412189e2)))) (q (q (q (w 0x119c25d81f901b6 0x18242668361110a 0x118e335822308e6 0xe841c382a50015) (w 0x28c3a986e688df 0x86432582250452 0x36e10181f901b6 0x128c06e846f0735)) (q (w 0x19dc1b484bd0976 0x172406d84cd08e6 0x220423186630cd6 0x36e11180df0cfe) (w 0x125206ec4cd0ed5 0x11be33384638912 0x161619882c30665 0x19aa304c4890661))) (q (q (w 0x14240e94685899a 0x133424a47538ade 0xd2c186476b88e6 0x207623987e4861b) (w 0x1d2206dc80101b5 0x19dc454480184ba 0x19ec1a583991123 0x22a624c888b0f3e)) (q (w 0xddc24c819d0db5 0x22ee0de822b0452 0xe7a45ec1bd0a65 0xd2c38f48bf89a2) (w 0x1ea433a80ef0cc6 0x88c09480ab00ca 0x17242f485ab01a2 0x149428e82210406)))))))) (q (q (q (q (q (q (q (w 0x2fc19445ab8932 0x19d644686668653 0x19cc33783a70b55 0x16ae0d483d907be) (w 0x167423c81eb0c6a 0xddc45d86db0c96 0x230e24387a09183 0xca611482270651)) (q (w 0xca433383850bd1 0x6f42298795118b 0xddc24c822b0452 0x152c194846e918f) (w 0x1344463864b08f2 0x152e1bb88c10cf6 0x8ac11481bd08a5 0x224445f44538932))) (q (q (w 0x23042d5867a9183 0x153c2a581eb0c6a 0x1e54229864b08f2 0x20bc12e86748b57) (w 0x19cc3378487074e 0x18d433d83d907be 0x16ac2a581eb1182 0x19ac44080db0d06)) (q (w 0x192a2d5c0df0cfe 0x22042a585ab1152 0x36c34180df0cfe 0x12c19840db8cd6) (w 0xb5400840df865a 0x152e33b88bf05c2 0x118a2d5c2ab0829 0x192a33ac68508e6)))) (q (q (q (w 0xbdc06f468583d6 0x82437348818912 0xc2c3ab84529153 0x230611282290146) (w 0xf6433d854b0cd5 0x18d424480df05fa 0x1a0c460864b03d6 0x152e44086630cea)) (q (w 0x152c2f483850cd5 0x19ec1ec86348a97 0x152c06d467583d6 0x50416484328a97) (w 0x42460c3cd078e 0x16413b8749057e 0xe9c33783df0c6a 0x122433b83471182))) (q (q (w 0x37a1a3c67b04ce 0xcba460c48908d6 0xd1c46083cd0092 0x421a3c2670912) (w 0xccc19782bf05fa 0x12424482770e92 0x99c33b88c18082 0xcde06283369193)) (q (w 0x232e24484d10929 0x23241e684590cd6 0xd1e1338489068e 0x19ca464c4070761) (w 0xd1e06d854b068e 0x9da2a5c3df0cdd 0xf1c0a088cd908a 0x152c1d387bf0fa6))))) (q (q (q (q (w 0x121c13081eb0c6a 0x222c32581418cf6 0x133426886830cf6 0x1f4c41648cf8cd6) (w 0x125422c847708ea 0x2346243800504c2 0xc1c3d1834b0fd1 0x114c33587570f2a)) (q (w 0x11cc32586630d06 0x233c24a847908ee 0x36c1128229044e 0x114e24383470cce) (w 0x17223d1c1db0761 0x11cc24a845d01ba 0x234e2308494919f 0x7ac31a48d5903a))) (q (q (w 0x19ec445864b07b2 0x235e26684d10d06 0x2fc45f83771111 0x18d41ec867b05ca) (w 0x2226114822703d6 0x1e7c33d834b1131 0x222432588bb1116 0x1e54446479f8932)) (q (w 0x6f405f81e50a36 0x1e7c34188cf0c96 0x114c339866b11ae 0xeba1a3c3470cce) (w 0x120445544538486 0x1e3623e878c8f3f 0x8f4137488985ee 0x21f6227887c911b)))) (q (q (q (w 0x1d32455c2d104f1 0xe2c394474d88ce 0x198c43c864a917f 0x233e1bb86da90f3) (w 0x1bb2428c47b10a1 0x154429c80cb06fa 0x1c543fd830b06a2 0xc0c247857b0af2)) (q (w 0x9f4112822904fe 0x227c06f427d8506 0x19ec13e866305ee 0x199c253866b099e) (w 0x9fe1b4839a84fb 0x17a4141c3850e51 0x19ac33f88750cce 0xe6206dc0db068e))) (q (q (w 0x1074434434785b6 0xd2c1b187fa8a73 0x1bb604d875c8aa3 0x131a44fc243062d) (w 0x133c34184990e0a 0x1c161cc83a106ee 0x1c12448c0111121 0xbec18c470585ca)) (q (w 0x229e00888a691af 0x2242408c4071021 0x1722448c2d50cee 0x123c2bd87150aa2) (w 0x19dc45345518e0a 0x229e0c384168e0b 0xbec3cf48d98766 0x26406185e891b7)))))) (q (q (q (q (q (w 0x199c06d81c905fe 0xe9c1da48dd90ea 0x4a412388d891bf 0xa0c1cc8223054e) (w 0x3ac10c80e9070a 0x1fec1a585c90bd2 0x2374247857b0e2a 0x154406d88750cce)) (q (w 0x894114875b0606 0xbdc4358314854f 0x1d6c43986668eb7 0x8a433b82270ed2) (w 0xd7c235878a8eb7 0x1d6c18b879f109e 0x120c15386630486 0xe62153c5510cee))) (q (q (w 0xa9c43b4663870e 0x1f42153c5510cf6 0xa9c43c455188f6 0x9f405382228eb7) (w 0xe143f288830736 0x21c433385e905ee 0xd8c114822708fa 0x1d6c24785790a8e)) (q (w 0x3a40c1806c84fb 0x26c173831701d6 0x82445d81d30732 0x1604276827d0d06) (w 0x192c0de80db091e 0x17243ad8363054e 0x9f61b385c88307 0x1344341888b0cf5)))) (q (q (q (w 0x1d6e23182a7899a 0x6f419480bf0b85 0x1da43ad86668ed3 0xe5c1bb81830cfe) (w 0x19fc153847306ca 0x231c341475b8306 0xa9c3ad827d072e 0x1fea13ec1830cfe)) (q (w 0x1c541d0834b06be 0x11e423783290a92 0x1e1c462432986ee 0x133434186db0b32) (w 0x3b2194c3770652 0x82c3cb446f80d2 0x1da61b383988eb7 0x9f432583290b92))) (q (q (w 0x1bda13ec1830cfe 0x7ac3258329817e 0x10741e281370c6a 0x122424386670ce6) (w 0x17221e2c22b044e 0x157c1e245c986ae 0x126429b85330a3a 0xf160de822b0452)) (q (w 0x17a22afc3810bd1 0x17a62af8705070e 0xe7a333c51d03d1 0x105a3cbc27d0bd2) (w 0x96445847d1830a 0x7ac31a854b0282 0x19d433984870cf6 0x1e5c26882a70c96))))) (q (q (q (q (w 0xe623f2c1830cfe 0x72418084710682 0x1c140a082470446 0x19dc1d3878b0fca) (w 0x11e40f586350a96 0x19cc243867b0bd2 0x1344153864b0cea 0x19fc3cb84cd04fa)) (q (w 0x9ac417427d8306 0x152c339878b0282 0xb9433d81ed07b2 0x9f40c1867f0cee) (w 0x1c120a0c4a7028a 0xe5424a4341859e 0x504232846b0692 0x19fc13e834101b6))) (q (q (w 0xb9444341418306 0x60c33f84870ce6 0x17241a4454b84fa 0x17a622b845b0b93) (w 0x36c1a0854b0282 0x1dac341414184fa 0x152e0c1867f0282 0x19ce06d83490681)) (q (w 0x118433983550681 0x504341854b08ba 0x157c382414184fa 0x9f40a0854b857e) (w 0x36c2f484948283 0x157e0c1867f0abe 0x19fc2af82a70d09 0xd040a086350306)))) (q (q (q (w 0xd5434142a784fa 0x192c38283c50692 0x9f406d81eb059e 0x118422e81410c6a) (w 0x5060c1867f054e 0x50433d85c91121 0x118422e827d01b6 0xb6c13e854b054e)) (q (w 0x74206dc66b04fa 0xbfc38d41418412 0x20bc46083cc8307 0xe9c13ec25d0912) (w 0x21e0348086854f 0xeba1a0c2190e71 0x90c13743c5874e 0x157e12b82d10a97))) (q (q (w 0x21822e4c42d0889 0xbf419845e98486 0x19ce23583ae8c6b 0xeba33ac19502fd) (w 0x116c23583b51166 0x1c1617282788d0b 0x1e5e1d381250769 0x1f961b0847d0629)) (q (w 0x12fa145c28b071d 0x542ad438f8696 0x1fee34780110016 0xcbc1988267107d) (w 0x654219483f8916 0x21ae17888ac909f 0x9e4162804304d1 0xcec14242c584de))))))) (q (q (q (q (q (q (w 0x122c404433b853e 0xc6018812a9013 0x11941d884e902fa 0x132c2038739096e) (w 0x149e169852690e7 0x203e0b68213101d 0x422c4c08d0b11 0x206a43ac2cf05b6)) (q (w 0x4b240dc6cb0016 0xcea096c09103b2 0x74c256801b09c6 0x17a20ecc1d1095e) (w 0xd7c392433b8902 0x13441ef86268bd3 0x1c960f586010c2a 0x125424383d50c39))) (q (q (w 0x7ac30084790e4a 0x424086814090ef 0x21e617284468283 0x78a3eec25d0fb9) (w 0x434085887b90f6 0x133443d862a910f 0x189a43dc10d0216 0x154430e889187b2)) (q (w 0x125430c845d090e 0x21ec0f5860110ee 0x22b6443862b08fe 0xec430e84071121) (w 0x125430c845f090e 0x76c0f5860110ee 0x21ec443862b115a 0x18aa43bc61508fe)))) (q (q (q (w 0xbdc3cf462b910e 0x221e235876c90f7 0x125439282a70c31 0x7ac24484790c42) (w 0x180426888908c43 0x187424a889183d6 0x188624484790c42 0x78c456c5170989)) (q (w 0x18bc086810b0932 0x188430a48b190ee 0x63c03987e08c43 0x14402685a30286) (w 0x106c0a383c9078e 0xe9c45881a90bc2 0x124430c861d0c4e 0x424392889109a2))) (q (q (w 0x146427e81eb0c02 0x188430880bf03ce 0x14ca0a3c10d0216 0x43e087810d05e2) (w 0x18643b681df0f3d 0x1184243861d07aa 0x43c306870f08be 0x180443b862f0932)) (q (w 0x2fc0f3851503d6 0x43408586210c22 0x4363158615028e 0x1812087c13d1025) (w 0x5063a5810d0282 0x51e09f82610799 0x42c0a0851510dd 0x13f615282788283))))) (q (q (q (q (w 0x181228cc2a5075d 0x1422299c10d0ada 0x42c29984ef89de 0x75a299c10d0c0a) (w 0xc64101809b09de 0x1c3c22e84610976 0x42408584cd06c2 0x183423e810d0c0a)) (q (w 0x18540a0862f0a66 0x42e1b784ba8213 0xe82084c1090c55 0xb040bf410d857e) (w 0x112a0a0c4450896 0xe92277c40d05c2 0xacc453422b8456 0xe9623b87408567))) (q (q (w 0x218a299c2f70c11 0x1224390456d8902 0x178623d88108b47 0x64a300c34f0dbd) (w 0x11d443941938522 0xf2c22f83ce8c0b 0x9d4017882c8797 0xf6c1f086b2879f)) (q (w 0x191c03085be8c13 0x16d41e985b68c1b 0xd061b483408c23 0x136230ac0151029) (w 0xa407744d98212 0x12841ae87428053 0x1876265870c8c33 0x18862a8845d0929)))) (q (q (q (w 0xe82313c2ab0979 0x2fc066462b85ce 0x1b7e35b88068c5f 0xc1a386c0b11041) (w 0x138c26c8285069a 0xa7418347218212 0xa763758715069e 0xe72086c10d0735)) (q (w 0x123a392c2e106ce 0x207c110457d8afa 0x10c1974741837a 0x9743e147e1807e) (w 0x21f426248078916 0x14c629882549023 0x4241bc837b0a05 0x164429282209027))) (q (q (w 0x13060df84c0902b 0x207e17182d70015 0xc7622c846b0639 0x85a30ec4890c39) (w 0x42427142178212 0x137608484dc89c7 0x1412001c1090005 0x42428045058212)) (q (w 0x56608481588a03 0x762281c1090a05 0x108c36141098212 0x91413a41d9883e) (w 0x1a64450869a9043 0x6040ba844690c7 0x46c00184fa90df 0x2c00885748007)))))) (q (q (q (q (q (w 0x112a08dc6ab002a 0x189a225c2e5080e 0x44c2c644fb8552 0x74c00d80028b1b) (w 0x99c1e6400383a2 0xe6200dc48b027e 0x9c2152c2af054a 0x189e12283170042)) (q (w 0xfd41f8848108a5 0x21ce12783ca88a7 0xfcc1e4804d078d 0x14bc12a487787ea) (w 0xf4c36f487d8a6a 0xa3614b8293051a 0x1e4a149c3db0d9d 0x12641dc4297826e))) (q (q (w 0x229e1ff85029123 0x14c2458c3d10d95 0x22e42ec453189c6 0x151c3d848b38da6) (w 0x123c2c085790a3a 0xf1c098824f017e 0xfd43ff869d0792 0xc41d748b987e6)) (q (w 0xfc40b080318762 0x21dc0a148bb87ea 0x50a460c3c910ef 0xbac22148c58092) (w 0xfc41f986ab09a2 0xf240b38876918f 0x21aa43bc3f307ea 0xd8c34788d9817e)))) (q (q (q (w 0x1b6c1bb83990bb2 0x93c43b848b0d3a 0x1b4c24785790df2 0xfc41758443099e) (w 0x6e446386cf07e6 0x21de0b38161036e 0x1142fc837703f9 0xf2c0a186db0092)) (q (w 0x1b4c24785790df2 0xfc41758443099e 0x6e446386cf07e6 0x1160b38161036e) (w 0x11e025804703f9 0x11635588770089 0x12e017808f045d 0xec243bc1a30441))) (q (q (w 0x5ac0b386b7023a 0x11208ec3f507e2 0x1b8c43848c78296 0x160428e80bf0dc7) (w 0x1a7446ec5790a8e 0xf241e5848b049e 0x123c1fa83f3118e 0x121c0a583c8918f)) (q (w 0xfd41f988c70d9e 0xbdc3f24045808a 0x11f417b88828297 0x82445948c786c2) (w 0x22ce1f883f70406 0x1f41d081b509a5 0x176435580ef00da 0x14fc179834b0136))))) (q (q (q (q (w 0x8d434786d3043a 0xec41d9848108f6 0xfc40b58161029e 0xec2036c1cf07ea) (w 0x824369847b029e 0x12341fa83f100da 0x9e2036c48f0af6 0x1b4146407d80c2)) (q (w 0x472036c0450d82 0xf4c08ec6b70906 0x114360806d0cb6 0x5ae383822080db) (w 0x1b4c32d82090dce 0xa360d1847308f2 0x1adc2dd81b51161 0xfc4146814f0762))) (q (q (w 0x53e02286c107ea 0x17e417b85a30d55 0x1d0405b80bf0d3a 0x7ac0d1865b1166) (w 0x1b4367814f0d1e 0x110c17586aa80db 0xf5435b414f8922 0xa3632180450d82)) (q (w 0x53e1f883f3029d 0x53c24a84d10d55 0x6e40db828d08ea 0xa4c036816702c2) (w 0x1b432180450d82 0xfd41f887b4808b 0x53e1ec86c080db 0x1a720b0c4871181)))) (q (q (q (w 0xda42ec41b788c6 0x1b4c23984b70d56 0x582146c3f107ee 0x5861fa816707e6) (w 0x26c38783631085 0x6f437381d30d1e 0x1aac0f5865b0412 0x6da0b3c28d0bb2)) (q (w 0x59c28486e90652 0x53a0b3c1eb0cb6 0x59c0a7c64302c2 0xfcc02284450d96) (w 0x16443be416787e2 0x8241fd86e709da 0x11dc32d86b70d1e 0xa340b3847908ea))) (q (q (w 0xfcc02284450d96 0xf44360416787e2 0x59c26686aa836f 0x7940458002851b) (w 0x4ec0de829703a6 0x8243c9875b0f9e 0x1674276851d0932 0xe44885970dd6)) (q (w 0xfcc1e481310f25 0x5840db408b87ea 0x1aac26886cb03d6 0xc360413b82ce) (w 0x164428e808b02c3 0x4ec32d82090f9e 0x1b4c24c84910cee 0x1aac26886cb051a))))))))) (q (q (q (q (q (q (q (q (w 0x7ac0a7408b82ce 0x59c35584d10d96 0x5241e481608277 0x1b409d865b1176) (w 0x1344365808b0d6e 0x1b4c24884930d56 0xfd41f98167051a 0x1bcc2e5406d8cee)) (q (w 0x22e05f86db0dde 0x1f3a09dc7890985 0x16541104149902a 0xd8c3dd414f9122) (w 0xfcc43c86aa82c3 0x116365804507e2 0x13720b3c34f0955 0x1120dbc501026a))) (q (q (w 0x1b4367864307c6 0xa4e0d48220851b 0x1b0214bc4990985 0xfd41f983d70ffe) (w 0x1ec21f9c06d0d9e 0xd605f8037006a 0x13921fbc2e70739 0x28c45c875d08aa)) (q (w 0xfcc229869d0d1e 0x1b0435b811d0cb6 0xfd41f883d707ba 0x1b43678045051a) (w 0x1b6178829c808b 0x7a208ec0ad0a15 0x4bc0aa428d8262 0x13fc2a98350825f)))) (q (q (q (w 0xd3424d857c87e3 0xfd620184ac87e7 0x138a201c03b03d1 0x8e401a82850172) (w 0xc2c317833d0536 0xbc443882b90612 0xd0205cc0bf0dba 0x12742564239899e)) (q (w 0x111600c84d88683 0x33415c80190a55 0xa6c36e833d064e 0x6617883090616) (w 0x2044229c3c303d1 0x1362248c2b90a62 0x2ee11380bd0176 0x9ba1fac20b07e9))) (q (q (w 0x81c1a044ab85ca 0xfbc1f6856e8683 0x13e038804e89bb 0xd442a9852d0475) (w 0xd3429a423b8536 0xda42e94351869e 0x101c1d944e38d4a 0xc2c14d84d889cb)) (q (w 0x133c32e44d98612 0x11941d744ff8ca6 0x30606086788a03 0x1dc20b6c04502d9) (w 0x114109450b808a 0x85602282148427 0x5ea296c0450f15 0x114108417b808a))))) (q (q (q (q (w 0x2e022800a8423 0x52008c0450021 0x1144244015808a 0x15be022880c8aa7) (w 0xa9a13ec04504f9 0x11443a42a7808a 0x16ee022880e8afb 0x18522e5c045103d)) (q (w 0x1142c645d9808a 0x16360058576808b 0x2c2fcc0150ab9 0x185616d82cf0afa) (w 0x2c00a80110ae5 0x54008858c8c5f 0x47c20583b08b1b 0xfe441d81e08817))) (q (q (w 0x190e1da83b308da 0x196e00580150aa9 0x17e600580110bf1 0xe7a33bc0a30ca5) (w 0x28c32e467985ce 0x1a7605186548d1f 0x1aae241812311bd 0x3c410981ad00fd)) (q (w 0x1fe03280e901de 0x3c60d781b302d9 0x2e605c80bf0031 0x2c00a8011002d) (w 0x6ce00f84d8835f 0x2e226cc0110cb5 0x147427b87150a8e 0x2e62c0857b0af2)))) (q (q (q (w 0x163232dc4210989 0x74235bc381070e 0x133c33641d182e6 0x1b2e3fc82208d83) (w 0x2144203847b0a01 0x1b4e05d83228d9f 0x1e0a377c6e50791 0x10ac1e446f3823e)) (q (w 0x1d6e1ab85a48e0f 0x133c3b8c2eb0741 0x1e0e1c385a48efb 0x1b0211bc23707e1) (w 0x1e5400c43f1870e 0x145428d871509ea 0x1e2e26788508f13 0x9e21e7c261079d))) (q (q (w 0x20b414382bd049a 0x131420d83c88f27 0x1ed601d85308f63 0x202a3ffc51503c9) (w 0x67624f81c3033a 0x127e37c873703c9 0x229a39bc24d04e5 0xd9c00a43fd87fa)) (q (w 0xd4066480b86ae 0xc1c11a8642806b 0x20361bb808a8c87 0x1d6a407c0bf0ce1) (w 0x114383475b86ce 0xd942c6470782da 0x1c4c194481586aa 0xaf413447138dce)))))) (q (q (q (q (q (w 0xf2a15ec27504f2 0x10e4423481f8836 0x210e16d85a49077 0xed2424c4f30199) (w 0x1ed243ac45508be 0xc9c36e81e70572 0xd3428147b585e2 0xb841d04879869e)) (q (w 0x22c605f86dc914f 0x212459c24f103d 0x207c36248b980ea 0xc2c11b8308903f) (w 0x7c11d42378e2a 0x1c540ea830b0612 0xbc40f285150e96 0x170c36e423b837a))) (q (q (w 0xde411b87fe8b87 0x8de0de82f106f6 0x232211dc3790475 0x22ee23d878b08ca) (w 0x1c5417981b303ad 0x140425b41b38e96 0x12de23d840f047e 0x140605f81bd0b85)) (q (w 0x93211bc2370475 0x5440a988c909de 0xb94396883504de 0x44446486288477) (w 0x4c412785128b87 0x7f2289c3c9078e 0xb2e21782c90596 0x67c0d0838d0f7d)))) (q (q (q (w 0xe3616584330336 0xf2a217c20303ad 0x1cda460c2590852 0xc2a39bc0050082) (w 0x238638a8733075a 0x1122471c17d0255 0x4a41da48e58852 0x1241e648e7848e)) (q (w 0x232623d88c891d3 0x1a923efc7df10ad 0xf84319485787ba 0xf8c31948eb8caa) (w 0xf8c36148ed8cba 0x91c3cb48ef8c82 0x1dce3b986dc8f2f 0x1aea478c6ef0799))) (q (q (w 0x2fc3b948f387a2 0x1ae41eb86b28ee7 0x1e3e11f878e91eb 0xf3a472c2d111c9) (w 0x10a444e43cf80b2 0x23de1ea86a6913b 0x10b422148f98d4a 0xc40ba83b091f7)) (q (w 0x22ce09888b28063 0x1ab247ec3df0d49 0xf6435948ff87be 0x240e1ec86a69203) (w 0xf7c2e949058d5a 0x24261e88640920f 0xb3c485c387072d 0x243e1e8863e921b))))) (q (q (q (q (w 0x1d12488c497098d 0x1f1c35b49138a2e 0x1ade42688150736 0xdc416f80690569) (w 0x74a48ac40f047e 0x13ba0b5c1bd02d6 0x45c2e144ef899e 0x245e268886c8b87)) (q (w 0x112a473c48311cd 0x8a410b444b899e 0x8a61138530842f 0x14aa222c2270889) (w 0x89c43e4225844a 0xff61f483fc8a57 0x8ea03fc00900fd 0x85c390423b899e))) (q (q (w 0x14c606d87b4842f 0x170a248c2270921 0xdc22245c388f6 0x11cc266879c806f) (w 0x1c8639b818e888b 0x1ab239bc24f04dd 0x1e8c2a847b587b2 0x1c84472487d880e)) (q (w 0x46c16882591182 0x132c22286190ea2 0x1a942e888ff0e43 0x17623a8c4450606) (w 0x216c42c84a1047e 0x132c203887d113a 0x17661d3848708e6 0x1efc41780490719)))) (q (q (q (w 0xe9c24382590a4e 0x1efc02480fe871b 0x35c14a826100e2 0x46c250835d01aa) (w 0x111430b8915071a 0x16cc1bb85d1071b 0xe9c47385d90ce2 0xc8422285f10ea2)) (q (w 0xddc33845d9817e 0x167a3a8c0bf04fe 0x1e5436e83770cf2 0x175409b81e90a36) (w 0x2fc47c84cd0ea2 0x4dc3c481e88cf3 0xeac05f86a70d52 0x216617382768ea3))) (q (q (w 0x21c4028824f0b3e 0x146c27a8795019a 0x3742ea813703d2 0x1d4426687a108ba) (w 0x36c17885d90cf2 0x132c3ce45d9817e 0xe5a3a8c4730cf3 0x7b2472c38106aa)) (q (w 0x9fc2e245d98bb2 0x19c431e8377099a 0x14da2ecc5d9017e 0x8dc28e83ef07da) (w 0xbc40de85010652 0x1ada11bc0bf01b6 0x8dc32985e7099a 0xf443524237894e))))))) (q (q (q (q (q (q (w 0x17640f582368a03 0xc3611a830c846f 0x12fa29bc3810f05 0xda444a45d988ca) (w 0x203c1bb85dd0b7e 0x8de11b87838d5e 0x203e16d82cf0015 0x23da216c42d02d9)) (q (w 0x1c8618186a50e42 0x23de35688fd0c79 0x11cc26586210e41 0x239c1c646218432) (w 0x23dc2d98903074e 0x1ab433885f106ee 0x174431e80bf0c42 0x9d21c6c32103da))) (q (q (w 0xe340f84621848e 0x8640148468871b 0x1752014c4cd06d2 0x11142e9872187aa) (w 0x8dc04d80290b8a 0x1e82014c1ed071a 0x37626680dd08ba 0x117c43e83d90bb5)) (q (w 0x11143d085d508ba 0x3742e28473099a 0x7c401481ed071a 0x7a401d82288053) (w 0xbc405080bf10e2 0xf4432b403b8182 0x37633b82368183 0x8dc05186b70bcd)))) (q (q (q (w 0xa40f580dd099a 0x69c0d285048053 0xa6014878281bb 0x19020d3c3e10ab1) (w 0x8de304863f07a6 0xe3631e83db0d4d 0x18261eb83db0c89 0xe6a35bc8e50dbd)) (q (w 0x198a3c1c3550702 0xdec01d4663859e 0x1dcc05f80190077 0x1c542c084f70a3a) (w 0x123c2bc85470af6 0x19541e986568033 0x1cae39586a690fb 0x1dca472c51d0651))) (q (q (w 0x151c2c0851d0076 0x187a01dc48f0af2 0x20423b9c61b07a6 0x15e405c86f907d6) (w 0xa405f80db091e 0x147437c849091ef 0xec2c0857904a6 0x284338848f10d6)) (q (w 0xa405f88f7013e 0x5400582328053 0x199447a403b8022 0x18a41ee861a8923) (w 0x19741eb86568ccb 0x23de05b86f691eb 0x1a2247ec4cb0e1d 0x13343874919888a))))) (q (q (q (q (w 0x247616b83989237 0x247e05382fb0e8d 0x92c3d4802d062d 0x24861ef85f2805b) (w 0x248e03280ad01dd 0x5b22a6c54d0645 0x56c09749258322 0x1fa493c84f025f)) (q (w 0x4943d4405b80b6 0xda42e6407f874e 0x119c158492986c2 0x2372206c40d0f1a) (w 0x2044247841b10e6 0x1ba414680bf0df2 0x223e4478873817e 0x1052495c0a70aed))) (q (q (w 0x5b42dd80d308de 0x1eda237c1b1035a 0x29c34045bb814e 0x24be37787be925b) (w 0x5540d6846f074e 0x4fc0aa81b5090e 0x46449185bb0aea 0x185c0e981d50406)) (q (w 0x16cc2e8874b06de 0x1bdc28a86af0be2 0x1440de80290e76 0x14da0eac0bf019a) (w 0xb9c1cc8279047a 0x24a434985fd0b7e 0x754344446f888a 0x144447802908de)))) (q (q (q (w 0x2fc09080bf019a 0x121c48d86528243 0x223c090865f0c9e 0x1ec2090c1ed0052) (w 0x75622e8465092e 0x8b2237c4670ad9 0x14de14c8011002a 0x150a124c24b0492)) (q (w 0x92e1b784a105f2 0x150e26688c30c45 0xbec17c8299045d 0x9641308245047a) (w 0x16ee13b82790632 0xf343e981130461 0x94136846b05f6 0x121c2dd8319062e))) (q (q (w 0x144c160811a8b77 0xc5c177846b047a 0xddc12585bb0e8e 0x1e542ce85f10dc2) (w 0x26c37b851b0a3a 0x6f405f848708e6 0x7bc2a185d106de 0x1b82289c1210136)) (q (w 0x19e4289473b8a2e 0x7ba289c1ef08e6 0x144e28980291232 0x194c23986790a85) (w 0x7bc04d80290c9e 0x52090c5130242 0x94040451381ae 0x6a42d340258056)))))) (q (q (q (q (q (w 0x20603880808057 0x422a1c51d0ded 0x1cc2150c2a10582 0x1ec6267867986c2) (w 0x1e7a213c505084d 0x11f420382430ce6 0xd6417c83148a0b 0x11942a8467388fa)) (q (w 0x1b3c25082488aa3 0x119c18a46cf90a2 0xd641b5811a88cf 0x3c42e4816c86b3) (w 0x101c23284a30de6 0xb3c1cb40f18d9e 0x128e04680b286d7 0xca22e4c2db072d))) (q (q (w 0x11943d146cf8e12 0x101c42887390c0a 0x1c2623e88408c0b 0x246a39cc2d51215) (w 0x11f446a47a388ba 0x235614c82309083 0xd8423e87a30975 0x118438481ec8f47)) (q (w 0x6e2384c36108ba 0x119c25d41b982ee 0xe4295446788fa 0x22e201cc323064a) (w 0x90c13948b985a6 0x16402f85689217 0xbec05483189247 0x24ce00582309263)))) (q (q (q (w 0xc7425f809b085d 0x1db218ec46508fa 0xac2217c111022e 0x101c1c6836108de) (w 0x1032158c47d046e 0x9ba1c6c36108fa 0x1822206c2790086 0xac615888ef0562)) (q (w 0x11be16882dd0015 0xe34172890d0d6d 0xf4c2f984cf06c2 0x1e2a35bc4910e56) (w 0x10dc2e1836101e2 0x221c2b640f1899e 0xdbc276831c8f17 0x194c24785d10b02))) (q (q (w 0xebc27281190246 0xf5c35684070486 0x15f413c431d88fa 0x494491856909cb) (w 0x15b43c5867305f6 0xd8407883d70486 0x3c615886b7063a 0x17d439c83810c5d)) (q (w 0x1244267870b071a 0xc7607886a706c2 0x4942b9805909c9 0x15b43c5867305f6) (w 0x1a9c1b0831d0486 0x3c644782b101e2 0x51e2358461028d 0xcb2158c4fb0829))))) (q (q (q (q (w 0x10a43f5431d85ee 0x105622d832c871b 0xff60e183fd0959 0x211a0dbc133036d) (w 0x134436b442987f2 0x20ec26244e58d62 0x142427686f90b22 0x12640de81d302d6)) (q (w 0xe041a983988d6f 0x1e2e1c3891c8e73 0xf241e3804d0285 0x221e1aa839a809b) (w 0x6ca0b4c16901b1 0x1a7a0d9c4510382 0x67c10f41c187c6 0x5a60098168843f))) (q (q (w 0x1942486c37f110d 0x156a48ec64f0052 0x184c491c0f10052 0x24d60098009001e) (w 0x1a8249bc3e10c71 0x95c196493987c2 0x231c05988b69277 0x24e434c48c785ee)) (q (w 0x20d42ad49398c76 0x1b141e886d4927b 0x24ea49fc4910d76 0xe0c425493b8706) (w 0x8b42b784aa9097 0x4400a800b1036 0x15ac01487fa9283 0x21d4235832c9287)))) (q (q (q (w 0x52a4a2c47b076a 0x4400a8299045a 0x172e17185cb0ff6 0x9da20ac4550829) (w 0x81c40947fb8fc2 0x135c25e49478416 0x1fae24387ea897b 0x252624582590719)) (q (w 0x252e124835f0629 0x253611782310659 0x5222c9c5930989 0x82411041498932) (w 0x113c21483b2929f 0x8240eb81d30232 0x1b3e0de86ce8853 0x254601480f10d11))) (q (q (w 0x254e08981170799 0x2556309848b04ba 0x255e32880f11239 0xa624acc4d10f39) (w 0x1f241cd895b86ae 0xf542ac47c98e4a 0x256a4afc55512bb 0x106c434495b86ce)) (q (w 0x19a6334877a92c3 0xeda1bec55706f9 0x45c088847b080e 0xd1e1b38346876f) (w 0x105c08b81110f79 0x45c088815d0762 0x181c40b81e08aaf 0x205e23a85568f7b)))))))) (q (q (q (q (q (q (q (w 0x15c23fac7f50af5 0x118e307802908c6 0x3c00480130eda 0x258e23981170222) (w 0x5544b2c0610b05 0x3c00480130346 0x1e724b3c1130222 0x1eac438496989aa)) (q (w 0x24be243892e8f57 0x45c089843711e1 0x15ca478c48702c6 0x2400988f107a2) (w 0x8243de48f1801e 0x44400781150406 0x23c440b861a822b 0x1c2448d47bd886e))) (q (q (w 0x1c2630b87bd099a 0xd8443282b108cd 0x1c244b3816a8563 0xac410181dd0aee) (w 0x10dc4b186230136 0x3c004801302ba 0x118c30b87bd099a 0x4c3de8473099a)) (q (w 0x57630b800f0012 0xe6a0b5c5570cc9 0x1bac3f742b186a6 0xf5c3ed861e88c7) (w 0x57434081170226 0x119e00780130012 0x1e922abc3631005 0x1bbc4a946178932)))) (q (q (q (w 0xf5c0b5861f08aa 0x58c08b8113086e 0x4c004815d0d02 0x5743408923001e) (w 0x44e00780130012 0x3c08984670ae1 0x1eea089c0130012 0x1224196415d85ce)) (q (w 0x17ac1b4815c82d7 0xa3c14a8583035e 0x15ca0d7c1130512 0x1a04196848b0a72) (w 0x44c118822f02d6 0x17aa0d7c1af0aba 0xa5408d81af070a 0x6be0898289051e))) (q (q (w 0x10ca233c34d095d 0x188e1e683c70336 0x14b2332c4850629 0xf7c36f86ef88ea) (w 0x8cc21b83e30b4a 0xa24147822d052a 0xc52384c4a70226 0x250a3d2c47706c6)) (q (w 0x8b4384855d0fca 0xa2414781af0462 0xa3c08d8113052a 0x1c2608982950512) (w 0x1c242aa896504e9 0x1c26089822f045a 0x37a3dec487105d 0xdfc06f48038706))))) (q (q (q (q (w 0x146628c852c902f 0x15c040486584de 0xbc43d586e68103 0x23c612c88368f57) (w 0x56c0ba81810281 0x1e7c12186848283 0x246e17b817882eb 0x1f02474c8e9105d)) (q (w 0x219a3e0c48b04c6 0x121441c49238832 0x258e1af88a69073 0x2596046809501cd) (w 0x14aa41cc2fb1071 0xd8c44f49678572 0x25ae1bf8634913f 0x25b616a84d1072d))) (q (q (w 0x10a24b7c47511bd 0x16042bd84ed0dd6 0x25c61c482488853 0x9e24b9c25d0955) (w 0xd6c18c443f887e 0x25de1b1839892eb 0x1b1a498c4851261 0x123c32f497987b2)) (q (w 0xa1c148837492f7 0x15bc12b800a92fb 0x15dc3c880448adf 0x6c24586f30e32) (w 0x23d423d83a70f2e 0x23c2022c62511da 0xf1c31182870582 0x125426686528de7)))) (q (q (q (w 0x11432f873d0912 0x1cf621b8719923a 0x1e4621b87fd11e9 0xf6432a88a10cad) (w 0x154c329497f87be 0x14cc19680c7104e 0x1c24484770c0e 0x154e17b8245000a)) (q (w 0x154c13a833f0add 0x91402f82790546 0x154e17b8607110a 0xcfc15f82a30b19) (w 0xf444528654904f 0x15bc0a88657055e 0x209c137827904ba 0xbdc3038315067e))) (q (q (w 0x1842d448a588ee 0x213c09788449303 0x2340d780490796 0x9dc15f88270632) (w 0x195c404825d1302 0x2294121865507a2 0x12623b82f7086e 0x195c43d83d10ca9)) (q (w 0x14cc4a687fd011a 0x4be24486071102 0x4ac121818110b5 0xf644bf86550cae) (w 0x4bc024863307be 0x4be1a9858c8093 0x1c62413c3d90cb9 0x1984181891d0c3a)))))) (q (q (q (q (q (w 0x195c41386328e33 0x195c1ec8632904f 0x1bc4385860a914b 0x1174230878d0ada) (w 0x198426683610e1e 0x194c38c864f0e6a 0x314061894c8de3 0x140594719907e)) (q (w 0xb54170858c907f 0x24761cd83a106fe 0xbdc2f4893b0b19 0x179a4bfc48908ee) (w 0x1bcc235832d070a 0x97424484370756 0x23324bfc80712fe 0x1efc451813d029a))) (q (q (w 0x97421b897f0caa 0x97406048cd83da 0x25fe0e181b68183 0x25cc403823d0b19) (w 0x4ba4c0c2f70f82 0x120419d855f0bd2 0x4be17b898110fa 0x252e240894b0b19)) (q (w 0x244198834508e1 0x10241e24091811a 0x1f041bf894a868b 0x197447a86250f22) (w 0x4be17b8653025e 0xf1632982e70b51 0x102616788070b19 0x90c24083a70a59)))) (q (q (q (w 0x122418e44718c4a 0x90c23586ee863b 0x4bc32f46ef8f3e 0x163440a84b68f23) (w 0x9bc486887d04ae 0x11417284cf12e6 0x129c378865f12ae 0x43c10985c6896f)) (q (w 0x21f412e88eb0916 0x1bc432f8957008a 0x20da087c607094e 0x13fc17284b709f6) (w 0x4bc39e810f0ca6 0x255c43e825d008a 0x43e25386f10cbe 0x43c022844b0ca5))) (q (q (w 0x129c378865f12ae 0xf6c1d38656825f 0x15da018c6330062 0x6d42d4444b8186) (w 0x101c0978031096f 0x255c022810f08f6 0xc625386f10cbe 0xf3200ec01d0449)) (q (w 0x122c12e83a70336 0xa2a022c1cd0866 0x1d42c6410f850e 0x90403582b4825f) (w 0x7361e2839e80d7 0x242a120c267115d 0x1352145c05904b6 0x1974253857f119a))))) (q (q (q (q (w 0x154c02442b58de2 0x12615a865d114a 0x8ba15ac0ad1255 0xc744408533011a) (w 0x1242688652878b 0x31422540498afe 0x13ee006883e8897 0x12e18a804b0691)) (q (w 0x13fe1bf83830b19 0xc52024c0490f21 0xf141d2453388ee 0x10ca1e2c2f7110a) (w 0x9b44b74553833e 0xe9c0a68151079a 0x12642c9426d890e 0x7dc0bb89248b1b))) (q (q (w 0x20616f808082ef 0x1e7a0fbc3630c55 0x152c230825b0e1a 0xc043bb45938f42) (w 0x1cf618087848c57 0x49c1d8818503c1 0x120c29441278906 0xed43d4822c830b)) (q (w 0x15a638485688a53 0x14a624185290252 0x18a23bbc7f5091d 0x2ac2b446298226) (w 0xa431d4785814a 0x9241d747918c72 0xa435047a98902 0xd6c27d47f58d26)))) (q (q (q (w 0x205617c831b062a 0x166c110865b128d 0x15243ca852500da 0x13622cdc4990a9e) (w 0x15a241fc35306be 0x8bc2ba822d0956 0x8bc11682748957 0x220616e827890fb)) (q (w 0x45410484850c0d 0x44e08985c2822b 0x2fc46e83c103d1 0x15da2e1c5810a3a) (w 0x5c4256460785fe 0x13aa0b8c20b0442 0x34c08144eb85e2 0xede1db862881a7))) (q (q (w 0xd62304c60911dd 0x2bc15a435986c2 0x11ee23d878e856b 0x225a2e4c35f0b91) (w 0x1334420478f86d2 0x1e8e26687a29083 0x205a1e3c487078d 0x222c001481785fa)) (q (w 0x16ee23b85ba8007 0x172a302c4750c09 0x122c38c45cb85ae 0x102616d84088e33) (w 0x24ba213c3eb084d 0xa644a0488b874e 0x1f263e48628912f 0x1bca452c28711e1))))))) (q (q (q (q (q (q (w 0xf8c36b46f3890e 0x23be1eb86c6915f 0x13dc066803710d5 0x1c54184829b0b02) (w 0x1d74178848f0af6 0x2e606d80b8806f 0x1b7400082b90449 0x15e42a3886b006e)) (q (w 0x28c3304001891e 0x8964478608806f 0x14c227bc8ef0dad 0x28404f81270376) (w 0x2e420b80bf0136 0x48c35583b1047e 0x151c2c0851d0906 0x1b5c1eb86d10af2))) (q (q (w 0xa431b84f7074e 0x14c401b80b88a63 0x2e6014848f0da2 0xeb40d980bd0001) (w 0x75c0e9875d0536 0x28c28883f30f8a 0x160427680db0412 0xa4247857b0dd6)) (q (w 0xfda05ec2250172 0x8d4183834b09a6 0x6ce03082e704e6 0x1c5424683dd0b7a) (w 0x6cc2da43f386ee 0x1b74127837707e6 0x1c5417880bf10d6 0x123c2bc85470af6)))) (q (q (q (w 0x6ce112848d0052 0x89c1a78403042d 0x28404f86430572 0x160428e82f10136) (w 0xeac2bd86eb0e2a 0x15e42a386dd10d6 0x89e0918483091e 0xc2419e829b0001)) (q (w 0x223c47a82270eba 0x15ec38a82f10dba 0x2e424785790a8e 0x6cc1d580bd044a) (w 0x8d43764001817e 0x6ec35f88df03c2 0xf5c24181230406 0x1b2432c87c509ba))) (q (q (w 0x89405e81b30002 0x123c2bd85790dd6 0x72000c2f10052 0x7618383090fe2) (w 0xe7205cc23f0689 0x123a05ec3570702 0xfac00c41b38b86 0x15e437c84c50b86)) (q (w 0x89629f857a8033 0xa444781b30d8d 0xeac06d80188367 0x660d9848f0932) (w 0x5fa00ec06d0039 0x18420d9c41902b6 0x93c11b827300c2 0x9ce1a58398844f))))) (q (q (q (q (w 0xddc1138235060e 0xb94178886b0dba 0x151c2bd87150002 0x2fc00c848f0af2) (w 0x663b7817a8003 0x15a2000c88f0001 0x35406882278016 0x201c11f88968537)) (q (w 0xae621b89731292 0x1a64183c0290d15 0xd1626887708613 0xe321f9c2470769) (w 0x8c4008852d04ca 0xc6c41c82af05f2 0x202132c3a7062e 0xb54269408180d2))) (q (q (w 0x235a086c10d0732 0x259c192438d814e 0x21c2192c0bf10e2 0x100e1e083bf10a6) (w 0x1b402980a11091 0x140a114c52b0452 0x1494375806d02e2 0x8a4438854f0a92)) (q (w 0xde40998137026a 0xbc404581e906f6 0x2840664133817e 0x5c40db405380a6) (w 0x4d60e281c3089e 0x1a320dbc2e30c5d 0x172a114c02901e2 0x10661b483a10f9a)))) (q (q (q (w 0x52c3be82490921 0x8a434d868d06d2 0x14ae1bf889489bb 0xda4114869b09ba) (w 0x1a6c1b4852a89bb 0xb5c0db452b8052 0x1b1448a8490836f 0xe841c1862f099a)) (q (w 0x1df429581b70732 0x6de014869b06d2 0x137416b83830731 0xda420c84cd0d8a) (w 0x13340fb4419836e 0x106434d80f10d8a 0x6de2db81b70d1a 0x36c0f2813503d1))) (q (q (w 0x39c0bb8102826b 0x18e220cc58901a2 0x1e226ec64901e2 0x1e630a82e70686) (w 0x17fa158c3810561 0xca43518343870a 0x14c60a682768a57 0x146c3ca83770e75)) (q (w 0x219c16481b28a7f 0x1cb42a5815302f6 0x11dc2f482e50f3a 0x14fa0d9c70f08c2) (w 0x14ae330852b017e 0x95c167831d106d 0x5742e0453f850e 0x17fc1a385f906ae)))))) (q (q (q (q (q (w 0x14fe1a1853f0bbe 0x17042ef835702b9 0x1842e0454b8bfe 0xa3a2dac23f04f2) (w 0x20d413b82ff00b2 0x16d42fc856f1276 0x7b4318854b0c2a 0x14fe244853f039e)) (q (w 0x1cd22a5c3670bf1 0x16d623b86950146 0x8413a825d0191 0x2341e780b5005e) (w 0x2d600380c8805f 0x32643885430a9d 0x1cd423a882d049e 0xf3e23b869505e2))) (q (q (w 0x1a8c1e780050169 0x13cc3a588e0816b 0xbc405a8051019a 0x1a5423a86bd0d46) (w 0x1cd429f873508ee 0xd0c19840518b6a 0x2d6028845b08aa 0xf4436b852b122d)) (q (w 0x11d435e848d0e06 0x152a05ac0b50d46 0x213403c83a1017a 0x124c46885df0bfe) (w 0x14602880b50d8e 0x2fc35185a30bfd 0x14602880b708b6 0x19240f5853f0cc1)))) (q (q (q (w 0x2d61b1889480f3 0x7ac29585c10bbe 0x2f632480790d46 0x1ccc18583ad0f11) (w 0x2f434a82f1006e 0xca428a874b0e2a 0x7ac33086830da2 0x192403c86a3017e)) (q (w 0xc6417c8614806f 0x177a03cc4770b76 0x228426d40bd86c6 0x7b405e807903be) (w 0xdc4bc8037028a 0x15b41a985f880f3 0x17a41ea86bd0b26 0x1c3c17286c708c2))) (q (q (w 0x1e436b84e50f3a 0x5140f684770c62 0xd0c0b54079806e 0x51413e825d08d6) (w 0x25408140bd806e 0x1cc0cf855d020a 0xf3444583c904c2 0xb2a066c3a7090e)) (q (w 0x93c31183c711d2 0x239c066813109d6 0x1a5401b8145074e 0x20da066c48700f2) (w 0x136a0b5c26f0552 0x17fc2e08377019a 0x7b435180bf0ce2 0x5141ec86c7017a))))) (q (q (q (q (w 0xdc21b80790d2a 0x3361bb8916817b 0x7a428d87950dba 0x1b1c3518137017e) (w 0x1b5c272879d1196 0x1a5401b8051017a 0x1d4012403780f2 0x1e61b18892804b)) (q (w 0xd2205ec3470add 0x15b20cfc0d506ae 0xdca165c2f906a6 0xd0e07680ff067e) (w 0x1ac401b80010db1 0xeb612d827686e7 0x7b21e7c2611051 0x151c3714493828a))) (q (q (w 0x93c42c44db8dd2 0x193c178859b064e 0x1540458377016a 0x18cc05f864b0cb2) (w 0x16a432986f10926 0x166c19344e58b8e 0xc9e05f82f10116 0xad44bb85bb00dd)) (q (w 0x93c193864f06c6 0x196403082e704ee 0x124c31983210c96 0x171c2d486530de2) (w 0x4bc04242b589ca 0xd1c1cc81a306ae 0x18cc03082e7056a 0x179c2d486530926)))) (q (q (q (w 0x1bc404583770b8e 0x22c1bb81cc825f 0x4bc32e84d10de2 0xef42ce84c4825f) (w 0x100c0f484eb0a3a 0xf9a15ac0bf05e2 0x219a1f3c51f0ac6 0x13fc0e6440382a6)) (q (w 0x736268812f0ca2 0xaa415784030e09 0x734268891d0553 0x232a0e6c12f0ca2) (w 0x7340f642af88ea 0x179a201c827039b 0x13fc17f83310896 0x1954123823f035e))) (q (q (w 0x9dc13c80c104be 0x100c2d482e700c2 0x12240e6865d119a 0x9e2060c12f0ca2) (w 0x1db2097c24700be 0x6be23586850046 0x25ec060c0c10ca5 0x100e0188660839b)) (q (w 0xd2c334444b90d2 0xddc272c9770732 0x197c4ab86610db6 0x1f5a27fc0490182) (w 0xae432b4187830e 0x432883db11d6 0x30432f86530c9e 0xb9427f451f8c66)))))))))) (q (q (q (q (w 0x15e437586f90ca6 0x73628f81cd0af6 0x108c3cd834110f1 0x21a41fc8171084a) (w 0x12dc0e643418932 0x19841a08446839b 0x1bac0e6803105ca 0x123c2c0857b0a4a)) (q (w 0x192c32c80490c9e 0x30432f86570ca6 0x237428e8452839b 0x198424788690b02) (w 0x197c3288957017e 0x106c22543418182 0x197c32b8341039a 0xd342b341cd8182))) (q (q (w 0x55e0ab87f3069e 0x109c0c6882503d1 0x233c36d82bb02ae 0x147437586f902e2) (w 0x16042bd85790a4a 0x124327848f10d2 0x198424c888f0ca2 0x10dc32586590062)) (q (w 0x7341dd80c10cbe 0x194c16d888c8063 0x2fc33385808093 0x129c024847082af) (w 0xc4060865f0806 0x4bc303893a8093 0x122c00d84090c46 0x12432780010ca2)))) (q (q (w 0x197c4768625074e 0x23d401886530182 0x126060865f0062 0xb2c4a582fb0aed) (w 0x1944000864f00fe 0x189412e825904c2 0x194c060865f11da 0xc447a80490062)) (w 0x18c0c10cbe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(1,68727060881461),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,85771705958532),(12,77380550699847784177729733),(13,1040455773166313607),(14,4650222659586080175621638772194707298239266894),(18,7674777888098605998213),(19,8154397711225463095432),(20,16979255381),(21,92368641335345),(22,1031448574247477381),(23,69823878752904534786498709),(24,1474612),(26,103374595819432220255485959),(27,138555177050236),(28,6936846558568276579038940627583052),(29,124809201172684),(34,1080995317578129614),(35,999908530361458823),(37,340322912878049595222002457726033773895814),(38,9076870067985174610088),(39,59847953106111429574983815),(40,1135044011738538108),(41,1261054627659563013),(45,5131994374424140835061297017135237),(53,8707854109071897763973),(54,15385147574503235821645),(55,1035950524204638342),(60,123709353599109),(62,114362364010641),(64,923325345322639495),(67,7674768869354344947848),(69,8389378135),(72,609140252142318315476731732115),(90,1013431976244519057),(92,1099010815733571789),(93,30226355566147163803279364),(94,68010268689594547740885149),(100,391858252256026646),(102,136905372737631),(105,8191210155471250104462),(107,9224371956933029240979),(109,67),(110,1842034377115516977),(111,1108007568553951367),(120,139102516093015),(132,34714098371530974360876913147404806476809793323014),(133,77380587633871625771253917),(134,9298276029567159992527),(135,123160269267102),(137,16980418723),(138,117108928127037),(141,123159933731020),(142,1031445275242373253),(144,139103724535895),(147,8449626698792509481108),(149,810742502202318980),(150,12483715221),(153,51510120439955355863794402822354968594),(154,940931155360002513187522134020),(157,36876406926329292692013126),(160,1153054011194450085),(161,95668787273862),(163,127007754363015),(164,563012082606768176),(165,1139534415213011140),(167,563012082740985904),(171,25300754470),(172,1769972931565568044),(174,1013430876867125393),(176,8302003224201131188381),(179,14020088513050138288205),(180,89620802142363),(181,1026942225304125638),(182,102266259734690),(184,1711543788650840109),(186,8449568151446926557316),(187,105016045478050),(188,1121513419298078868),(189,77380550699847784177729740),(191,131407076245678),(193,127008022642835),(194,1085493419445756077),(195,130302598029444),(199,11879637126),(201,68009752131199995640766599),(206,60479716868155),(207,75566165760667020611018909),(211,8412372896833290051625),(215,69218862436280206116585609),(217,5192920855579152075275765617836201),(219,1139537164662710374),(220,1080967826297438376),(224,1080981566433968169),(232,11363685274753373192237),(234,210023567122598),(236,131956831281231),(250,15385134029617613914138),(251,1153045213960446097),(254,999894785459404942),(256,75564874335441879278280861),(264,1139514621721690274),(265,1139514621251829917),(266,851279847053607069),(267,462804790350093481308189430282135533568004),(271,16040583354),(273,80273342496835),(274,13909408032113662918716),(275,8855419053362740609158),(276,1139537157682937943),(277,218259904036963),(278,887298196832829572),(279,896305396087570564),(280,950348591616016516),(281,124804368744580),(283,126459139391609),(284,9335137994716411764893),(285,626471413245747492231690371241),(288,1040449725516660871),(292,1031444175731146949),(293,9335052420825128099997),(294,1026937276964839556),(298,1468229558850871302),(306,2810228773410170093795065044638402214334988420),(308,1035945575865442438),(310,1121523316177576073),(313,123709957996637),(318,1121523315976626344),(319,1153060607929073821),(321,123709487833223),(322,15053020595190753755202),(324,923326993851793540),(325,8449568166842706763911),(326,20805115926),(327,932334193106534532),(329,175929444237353),(330,986377388634980484),(331,1720443784716410974),(332,119860593524899),(333,72543150154257864512987270),(334,15385147574503101579341),(336,1076480171736342663),(338,130307229204685),(339,1121523316177952936),(340,9445818456959377580201),(343,1121528813736173783),(344,1153045214363558047),(345,138554573168781),(346,67077122220117),(348,1085494519159070935),(350,1035945575193837702),(354,1076486769141743812),(357,125909182669013),(364,8892262985418564313228),(377,15384967400829514850324),(378,4612100396326377136148),(387,1139536064278200407),(388,1139536064413335652),(390,12544781373947744239636),(391,1531305793096949828),(395,120960574849172),(398,1121518367436087494),(399,1130537661654278292),(402,846783027168961058541601914886),(403,309519165886850785526915022896),(404,20804460597),(407,122060220711062),(410,123709488226454),(411,74357129229057803179778183),(413,125908847091925),(414,1531276106215890964),(417,343041848540563921151085769570711130718348),(418,1121528813467697297),(419,123709957972125),(424,119688268305299409180672066),(428,139103053717710),(437,1153045214564942031),(441,138546787311701),(446,32040039506532928642973762),(454,1098999269652930707),(455,9335178535360133562461),(466,1121517267924459668),(468,15436906723),(470,114363101937799),(473,129757741613220),(475,139103590449315),(476,210014909112423),(482,9187478468785342161058),(483,1121527164602958022),(485,130857387475110),(487,127007552839815),(499,2434166483047298137000809954033704),(504,9335137992517053178015),(505,1099004218327728261),(506,1711436586065633325),(507,1153045214564941969),(510,63140865403075485482535979445863735342),(514,2271899778577775274351287710793772),(517,9003096601389706879145),(518,13960249479),(522,134705074331846),(523,1135039063399170220),(524,549698878387688027940367483020),(531,33854018585804027250196524),(532,13909876463652198326292),(534,8892407117650882560162),(535,15369674915),(536,1103494072113733764),(537,131957436039342),(538,131407076188334),(543,1157557611291771016),(546,139104932913377),(553,1396176914292989974),(561,1878069771674361916),(563,14020088513048997437500),(564,77380587498732848476881044),(567,132505782591621),(573,139103590695117),(584,131956832239737),(585,1474601),(591,227069955784726),(593,810733704968315012),(597,89070240841860),(600,114856402354971225879183420),(606,76473708756679523212951740),(608,1387155418501308469),(609,1720442135448969310),(620,981897982156013608),(621,227054990180374),(622,6198664521646495924264),(623,1139531116677685405),(624,14499618272979467206722),(625,139103523545188),(626,114856254898139170120040573),(627,15385147558008749203476),(628,1121526064957112516),(629,47834460635174),(630,3547445),(631,1139543211977056432),(634,3514649),(635,1135039062928752761),(636,3219739),(637,98966516703367),(638,130305886814344),(640,125359358877799),(641,262470492037476332793191841836),(642,1139543212245557396),(645,1153045213625245893),(646,968373436358566035),(648,68725651447861),(649,75566055071188231870718099),(651,3137847),(652,76171329727819428086292676),(654,3547447),(658,3547457),(659,8781650092015765151889),(660,594280438199043157025853948038),(662,76171329727819428086251716),(663,3252551),(664,114362498228391),(665,1121517267790217412),(666,14610298737421724516418),(667,981897982156251268),(668,68727597834343),(669,80273342496875),(672,74357940935341591244529842),(675,3383639),(678,4501501001627026997318),(680,9445872508951536099516),(681,131957436039359),(682,756685010740740136),(683,1013428127954018461),(684,1026900988382969956),(685,954843394345042004),(686,1134987379439861884),(687,1085493418707820751),(690,2031657),(692,131951194325124),(693,981902380337037398),(694,125908847075538),(695,981902929958592674),(696,963850593599782998),(697,1035908187637710950),(698,123155101302916),(702,123709689569415),(703,140754200223957),(705,80274013601924),(706,1108003719927685270),(708,999886538451083406),(709,1085493419378909320),(710,20737663086),(714,3137857),(721,9187491976835109216406),(722,1117012568181407864),(725,1080994217999245484),(726,1085493419378278533),(733,9187519001181854236820),(740,1153045214564884685),(748,9335151509363719110844),(752,9445872508951535780027),(756,1099002018432434381),(757,86871217586308),(768,1878069770868924493),(770,77380587629366377950445736),(772,131956831748217),(773,633901773896676373164203933900),(774,136348636741672),(779,14095024016102748201020),(780,1153060607526084765),(782,139104932995287),(784,125907370049669),(787,990909029970133125),(788,1966243),(789,74357940935342691024519315),(791,1035947774888738918),(794,1108007568822427798),(806,1080989269122555988),(813,210014909112367),(817,123709823770783),(818,990909030104334517),(822,9445818456959444811983),(824,51682885672982),(825,139102919499972),(826,131407076245681),(827,123157382602773),(828,1153060609002840277),(830,1531305792627163204),(832,1116972980930379896),(834,8449559153044570308740),(839,1080962874132307989),(846,1026919677798555669),(859,563012079855247380),(864,9335137992517187502287),(869,1720550987703746607),(871,47832782774292),(873,6936831700869695224794506349174788),(877,25636610142),(878,1540282755446382614),(879,1026940575633997924),(880,1720563080452825110),(882,131957435981998),(883,169330495422517),(884,3383607),(885,3416445),(887,76171514195260164309352596),(889,75264487748622920126726342),(890,9003002017000365400221),(891,20804182038),(892,3383679),(893,3137917),(894,1098995421160833157),(895,117112082702469),(896,8744711522236567945300),(898,132506252247176),(899,609139345632452554493869236386),(900,80273342496881),(901,1153054010859307228),(902,7859209291242790887558),(903,140754200477909),(904,3121461),(905,47834460553269),(906,3416405),(907,1153054010859307215),(908,8523395679379462021252),(909,127008023134358),(910,210015110414430),(911,4949474988139360190908788021829652),(912,126454307004457),(913,68727597662268),(914,9445818456959444689053),(915,25636610158),(916,122060220391559),(917,126459139850361),(918,132506252263560),(919,120960574922900),(920,140753663434972),(923,13960249415),(924,1013430326977495199),(926,74357940935341589365407891),(927,968383332164452484),(928,32988905996310),(929,9445872513898734067869),(930,210014305050718),(931,1139527817807241364),(932,13758939272),(933,3416373),(934,1153060607593439420),(935,9445872508950931939516),(936,139104932995303),(937,36875853429412795251048468),(938,1108003719927292039),(939,3514709),(940,3449209),(941,9150598491985956544632),(943,131956428562533),(944,9445872508952140095696),(945,25636356147),(946,9335052421375286984858),(947,9445872500154973159629),(948,1013431975909367965),(949,139104933036257),(950,125909249728676),(953,126459139350649),(954,1391681012522254396),(955,68727597793372),(956,117111746961556),(957,208915598639164),(959,3121463),(960,25637412986),(961,1153060607929049247),(962,1080963426908545158),(963,3449175),(964,770030744659466993303550083092),(965,1013430876330254481),(966,139102516822221),(967,9335137992517186986129),(968,1139528367697362984),(969,1026937277165666436),(970,3514711),(971,1099005318040723589),(972,114362363814021),(973,208915598770268),(974,140754200461543),(975,125908377288852),(976,140754200477925),(977,1139547610023633084),(978,9187491975735597891741),(979,1387155418031472676),(980,8707894651365021622478),(981,391859901523525685),(982,140754468937959),(983,1098995421160382485),(984,139104395993301),(985,936845490053587077),(986,131956428562473),(987,8117414156583860076691),(988,1108007568553975958),(989,1013430876867526815),(990,9187519004479382159494),(991,1121523316177813670),(992,1040455223410835663),(993,1108009218089869510),(995,140754468741325),(996,9445746397715669213341),(997,1153045213625295005),(998,1153045214363574429),(999,14020088513050473963580),(1000,1135039063399170237),(1001,1108012517093875847),(1002,1153054011731746992),(1004,1013430327111630998),(1005,127008761372838),(1006,127008962699430),(1007,131956697530489),(1008,122060220211335),(1009,127007552766087),(1010,1139534415078768836),(1011,1099010815599329485),(1012,140752589652063),(1013,1121527164602982598),(1014,1085494518889906311),(1015,1711436585461653564),(1018,1139547059529613432),(1019,1711436585461653596),(1020,210014908588079),(1021,999917328736501895),(1022,127008492937429),(1023,27917697046),(1024,127008023093384),(1025,9076811512392852299911),(1026,108312969494662),(1027,127008694296791),(1028,127008023158934),(1029,1013431426018943123),(1030,14966300759),(1031,123709689569413),(1032,210014841978902),(1033,262472003526792244406432153644),(1034,9002997513399798497415),(1035,1108009218089869447),(1036,4949472500775113761823840569344148),(1037,1080983771162443888),(1038,9335174021313602404500),(1039,9150476864553676038246),(1040,117111277027461),(1041,118211795656837),(1045,113812742217864),(1046,1026937276561686660),(1047,9076838540037124849798),(1048,8486159873128128094249),(1049,122609439654024),(1050,13960265861),(1051,1026937277233332422),(1052,117111143178387),(1053,114852565098909483380678705),(1054,936857587298787463),(1055,8302030245798761267240),(1056,1139547610023633044),(1057,9150598490336890830968),(1058,131957436063918),(1059,1711436586065690677),(1061,140752589611215),(1063,131957436039345),(1064,9445872513900143747292),(1066,1085491220020125855),(1067,125359358943345),(1069,1121526065091354820),(1070,1108003720128938134),(1071,127008023118020),(1072,1098999269787607236),(1073,7896165820435117408342),(1074,76171329727819428086202564),(1075,1153054011597529264),(1076,8389599342),(1078,140753663434974),(1079,1085498366040055973),(1080,188022327492678),(1081,227064654274647),(1082,135805055565988),(1083,21476286524),(1084,2535563671855448907461402672087084),(1085,125908511531156),(1086,729663413110751364),(1087,169328817643540),(1088,132504910069896),(1089,1098999269653364869),(1090,1121517267790217349),(1091,1153060607929073883),(1092,139102651064525),(1095,15503138903),(1096,210015110439015),(1097,120960574529669),(1098,123709958094993),(1099,8302016736099391078512),(1100,132506252460252),(1101,1135043460640522460),(1102,1108018014988288207),(1103,1031448024021442708),(1104,127008962683044),(1105,130857387729111),(1106,1040456872476934351),(1107,1153054010859290829),(1108,169333179981877),(1109,132505044287624),(1110,20871856238),(1111,1135039055815188521),(1112,188022797295701),(1113,127001042673703),(1114,127008023019656),(1115,1139534415078768788),(1116,932341890560434312),(1117,9335137994716412084388),(1118,1878068121400131637),(1119,118211392823431),(1120,132506654990502),(1121,140754200355045),(1122,95668787273879),(1123,76472860093849494552281234),(1124,1139543212245663908),(1125,1121530463808921815),(1129,140754200461523),(1130,65894242622850078675615876),(1132,66526292648006),(1133,125908376780947),(1134,25300754502),(1137,851279296895164548),(1138,29058850869),(1139,125909249466501),(1140,9076838540037124849815),(1145,1117018059967438951),(1147,20804984885),(1148,126459139850281),(1149,9445818463005819134127),(1150,1139547611433148629),(1151,131956428546089),(1152,1035953266204901417),(1153,126458870505513),(1154,131956832206889),(1155,125354795474985),(1156,1035920280856076328),(1158,1153060607929049303),(1159,1026913081601351720),(1160,25637642334),(1161,170981642264670),(1162,1139536613564719249),(1163,136905372737758),(1164,1139547610426277972),(1165,1121514519011033236),(1167,139102516387987),(1168,125354929692713),(1169,633901471333108010338152218796),(1171,39881687934005673171805183348067860612),(1172,139103322218580),(1174,74961259836229473207877752),(1176,120960574726291),(1177,65894242622850079749456006),(1178,139102583545977),(1179,954855488100278356),(1180,1117018066276122710),(1181,1108009217821393103),(1182,7822356344836793090132),(1183,136355549855972),(1185,9335034403677772824780),(1186,76473007699328382340202660),(1188,1085494519158989007),(1190,74357129229031411410845828),(1191,175930249486384),(1192,139103254290519),(1193,135255433986211),(1194,15503482966),(1196,1121530463808970977),(1197,1013431426018992285),(1198,8412372896833289904169),(1199,8412471982622296277095),(1200,16040042617),(1201,1153054010859233485),(1202,846763051743076492),(1204,9298280543613355876576),(1205,1108009218089869462),(1206,9187564039927511089359),(1208,69219231389185426411004063),(1209,1085494518890553540),(1210,9002997513400737833108),(1211,1013431976244936861),(1212,1135033558256984105),(1214,1135030266232430748),(1215,262463237486290336104581316612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692193,get4 s2692193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d82024c2990add 0x1e0c2b5407f899e 0xd942b540c18f8e 0x200c008412f86aa) (w 0xe9c0c241cd902e 0xd062678766830b 0x1b7a183c0f1060d 0x1a94201c381070e)) (q (w 0xe2c1c486de8813 0x102405a86a4884b 0x1ec16640b580d2 0xb5c0c9808480f7) (w 0x1564008803f0d4a 0x1ee021807a8327 0x802204c0690811 0x129406b81cb01ca))) (q (q (w 0x1c436f816d0ab2 0x19c30d807500e6 0x35e204806500d2 0x354068819302d9) (w 0x35c08180d3020a 0x19403480670c36 0xb5c35240d38812 0x87c0c8807b010a)) (q (w 0x95203dc61b02da 0x21c4409852f0272 0x1e1c0b881e90a6a 0x149428e86eb053a) (w 0x13142ce85970b32 0xb5c1bc82cd0836 0x1af435284990116 0x31434c802905e2)))) (q (q (q (w 0x7cc02381fd016e 0x1ad415b807b02ca 0xe62023c0330cde 0x102417386a506ae) (w 0x11c03486df0d4a 0x34c20480b50d16 0x126415a404780ce 0x3940f5881880f7)) (q (w 0x1a7423c82e70732 0x1aec0328559012e 0x21634c86a50002 0x4cc173807d0c7d) (w 0x1af424c866f0d6a 0x7940e186a50052 0x30c34c80850f12 0x162406880ff016e))) (q (q (w 0x1ad402385590112 0x2d4126868b0cde 0x11e204806500d2 0x7ec04c80e10691) (w 0x5b42ac830103fe 0x1cc03880f50dbe 0x34c02380f700ea 0x19c03480650812)) (q (w 0x67c35240478c36 0x1cc30d816d03fe 0x202c352406581f6 0x1fe415d887880d3) (w 0x1be411086db098a 0x1c62c885870a4a 0xaec281865b0809 0x101203ec6db098a))))) (q (q (q (q (w 0x1b72042c503034a 0x1a64042837b0da6 0x7c24786bb0b46 0xbcc3ac87870442) (w 0x16742cb85990a4a 0x1144038884700fa 0x19bc35a84c103a6 0x1c6288834f0d4a)) (q (w 0x211c15d84390809 0x164436d84c50442 0x1d2c27686f90a46 0x1c40eb40858a12) (w 0x1ad4288834f010a 0x1af424b82030cde 0x1a43b2851301da 0x1b7c19c806502de))) (q (q (w 0x3ec03a80d1008e 0x29c34580930136 0xe62032c0a50062 0x1a94405807185c6) (w 0x19607d807500ca 0x1d4032806901d1 0x1b7a032c0d1008e 0xcfc04182a3057e)) (q (w 0x186c07380e902ee 0xd0c01486988113 0x3fc0238403084a 0xd9c35240978d16) (w 0x3fc04480e3012e 0xb8c2014097808e 0x3b40bb80830d4a 0x3fc04480a7012e)))) (q (q (q (w 0x344023861b00ca 0x1a9416b880a80cb 0x23420c80e90106 0x186c03280f701f2) (w 0x40a032c0d1008e 0x1a944058075070e 0x344023808d01d2 0x22c34c408980ca)) (q (w 0x84c35e86a5070a 0x40407e837700e6 0x194068861b0112 0x3f403a806880e7) (w 0x194039896501da 0x25fa023c04701a2 0xdcc34a4065838a 0xf5435c40698d46))) (q (q (w 0x22605686fc80e7 0x142c03780430e09 0xa0c2b4409785ca 0x2d61c0819e8133) (w 0x34e07880290d21 0x9ba06bc35f0e5d 0x34c36b40e184b6 0x38e12e883481a7)) (q (w 0x39e1cf833f0741 0x3b630780010c25 0x3d62e780010b99 0x1a3207bc37f0e15) (w 0xa3a07cc69b0002 0x28c34640fb8042 0x40e114869a8203 0x1a62082c9510d2d)))))) (q (q (q (q (q (w 0x20cc1964133860e 0x9b412e804505fe 0xe9c00d84870e12 0x77c132885a8037) (w 0x121c450824311ce 0x13020b2c3a708ea 0x1cf400a416f840a 0x646227884682ef)) (q (w 0x64e09084cd0d2d 0x1a5a0cfc0370d61 0x1c4442341a58052 0x224c1c68708838b) (w 0xcbc23588e883bf 0x7ce13183830f82 0x74a0fdc0c50481 0x824228844d038a))) (q (q (w 0x6460c881d2838b 0x15143ab84ed0b1e 0xd2c28841fd8412 0x173401485ce83ff) (w 0x8161ef86988403 0x1bca109c36f0749 0x11ac38d421f84ba 0x15d412287988453)) (q (w 0xd5c0054241879e 0xd2c1d0425586ce 0xb9427685910ef6 0x10ec1e542638412) (w 0x99602c813f04ee 0x151c27a80350649 0x143c1a7834d0dd2 0x28c37385110a12)))) (q (q (q (w 0xdcc10482f1017e 0x10ec42240358052 0x66c02082b584ee 0x66e1d387bf0f7a) (w 0xf2c21e81950371 0x2c40f641b9831e 0x11dc43042b7862e 0xf2c150827685af)) (q (w 0x98402c813f04ea 0x2b438442a183be 0x1bda056c213123e 0xddc05b84c90a2e) (w 0xf2c20d832d0666 0x1a22109c48704ba 0x1b940cd41a5834a 0x230c1d38487009a))) (q (q (w 0x79403281e8809b 0xac110406581b6 0x52610181488057 0x25d2171c1cf03d9) (w 0x1f4c3f1430785f2 0xf2c05b828c864b 0x8a413e428d8666 0xce616f82788453)) (q (w 0x1d5407987851031 0x11e43ce84cd0be2 0x8a423682a70ea2 0x7ac13e846b065a) (w 0x174410c848704ba 0x69423c879d099a 0x3ce23c879d099a 0x8140cdc19b0fd5))))) (q (q (q (q (w 0x1eda102c63b0d3e 0xcfe14985ef0406 0x17bc05b80d1020d 0x4c40cc819703d2) (w 0x13141bb841b0792 0x148437486f90db6 0x239c117880b067e 0xf7c34c83a7009a)) (q (w 0x81412c82610f0a 0x256434f84990b9e 0x7ac30986970c76 0x1a424384790f3a) (w 0x136c290404d81e6 0x202c1174107817e 0x17dc193419784aa 0xa22102c0db0bda))) (q (q (w 0xa6c06882db00d6 0x3bc07582b3040a 0x41c1498203032e 0x93c12c82610f0a) (w 0x20d2035c1a90c52 0x20341a340eb901e 0x3ac384857d106e 0xf2a06ac0d101aa)) (q (w 0x10445280fd0aa6 0x20b42be803f007a 0x524023403d81d6 0x1e1411980631032) (w 0x2d4075882d007a 0x11b4235892101aa 0x1ac0cd86f308ca 0x1354026806903d6)))) (q (q (q (w 0xc407984790f3a 0x66c483403d8352 0xc423c879d03d6 0x196c1fe4047807a) (w 0x1ba437c86eb03ca 0x36c11085210a46 0x175c193406b8932 0xf4023824f0b9a)) (q (w 0x3cc03480db0352 0x229201ec031009a 0x5aa023c2590336 0x65c2ed40d58336) (w 0xf3c1cc804701aa 0x19c41bb85bd05ce 0x2fc0f5803d0d22 0x1e7426a8629009a))) (q (q (w 0xf601880f308f2 0x169a023c2cf008d 0x13641ab839905ce 0xddc2e28347008e) (w 0x135401e86390ce2 0x3cc23c879d03d6 0xf6018804d017e 0x4d2023c19b106d)) (q (w 0x161c278851d00a6 0x21c426d854f0a42 0x3a2077c2f1017e 0xab42e880d1014a) (w 0x9bc06a80470aea 0xf3c077824f106a 0x18f42f885b305d2 0xf426886890d52))))))) (q (q (q (q (q (q (w 0x1a423c879d03d6 0xf6018804d01e6 0x38a026c05300c9 0xe2426a857508de) (w 0xa32029c0c50186 0x11c2ce843b0a3a 0xddc26a810f0db6 0x11ac1968053033e)) (q (w 0x8a4243825d04fa 0x10cc0d0808280cb 0x66404140d5909e 0x3541e588c5031e) (w 0x11c156803f00c6 0xe4c075885f04ee 0x1944ac880703e6 0x974114846b065a))) (q (q (w 0x7ac079803d04fa 0xc424384790f3a 0x4439c85a0807b 0xe4c4988569079e) (w 0x11e37f85e90722 0x1961cc82e70b3d 0x441a98319015e 0xf44ac80470bd2)) (q (w 0x11e01884790f3a 0x15a449883530029 0x11e42f48959008e 0x11e018803d0dfe) (w 0x165c37587f70ba5 0xb3403b814281ab 0x3542ed40778796 0x106c06ac499098a)))) (q (q (q (w 0xd2c1c8836300ee 0x7ac2b480631262 0x11140b280370f3a 0x9dc23c89590c52) (w 0x35203bc259059e 0xe6420d834b06c6 0x1dc02083cb0592 0x11c167825904ee)) (q (w 0x11140b280370dfe 0xf423c89590c52 0x2c411840418062 0x11ac24383250b76) (w 0x15f4499404785f6 0x2a03bc2db059e 0x8c43de835f04b2 0xbec03b8325008e))) (q (q (w 0x18a4020846b05f2 0x7ac23c848712b2 0x9d2020c03d0062 0x2352023c2610fa6) (w 0xdb42e840b18016 0x11c3de82590162 0x11ac17c82fb0622 0x15d206ac48703d6)) (q (w 0xd6c2e840e39072 0x8f42ba801501d3 0x1bfc12c826101c6 0x23f447f40d581aa) (w 0x1a94074801512fa 0x121c0f5863d0486 0xb62071c839047a 0x206426a81b901ca))))) (q (q (q (q (w 0xdbc2f885b301a2 0x3406a879d01c6 0x3a400a80a90392 0x8f423c81eb0486) (w 0xb4c08d40d19072 0x2bc183836d0482 0x11e406885d10b66 0x346020803d0062)) (q (w 0x4206ac245056d 0x1de412082d3060e 0x15d42e885b3015e 0x7ac23c80d51262) (w 0xc401e804101a2 0x149401585bc807b 0x1aa015c4c50b3a 0x4411340418352))) (q (q (w 0xd9c405835700d7 0x1ae00a806a81a3 0x114422688ad03c9 0x2c600880b081ab) (w 0x27e04f80a1042d 0x2861ae837100d5 0x174405681fb0be1 0x13340c986ad05ee)) (q (w 0xf40e789190f5a 0x28402d40ad8ea2 0x1c15f82ed018e 0x5343a4882d04ee) (w 0x84c196802f027e 0x1d4410f846b0e36 0x97424381ed0606 0x2b40e781930ba2)))) (q (q (q (w 0x111401e84730f3a 0x1e5c00d88a2805f 0x64c35681ed005e 0x11cc3a8879d088a) (w 0xad200dc03d039e 0x228c3ee826d027a 0xbe461825d054e 0x16e461801b09a9)) (q (w 0x9b4461843f10b5 0x2b601e81cf03da 0x38e135843b0fd5 0x1c1c072c1cb02ed) (w 0x38c19285750026 0x7b43cb840b015a 0x230c02d80b9113a 0x73c2438475074e))) (q (q (w 0xc1c2e8405b807a 0x2b405385d0815b 0x1c02d824d015b 0x4b431540e3802a) (w 0xc0424385330636 0x1a5c354803481e7 0x53445a40fd8d12 0xeec0f680fd0fb6)) (q (w 0x38c079803d039e 0x38e243801501ca 0x39601e83bb01f9 0x3ce1e3843b106d) (w 0x1354079825d01f9 0x1e7402d801b0776 0x2242e840f3807a 0x9842ba800b05f2)))))) (q (q (q (q (q (w 0x21f2044c0f301c6 0xf3409f814d1042 0x7b4079808912a6 0x121c01e81cf01c6) (w 0x38e192882e8113 0x1e74044889d09a9 0x11a044c01b090e 0xf32079c005049a)) (q (w 0x3cc4178107829a 0x121c02d808908ee 0xcb41c480c6825b 0x2c07281358e36) (w 0xb04096882d000e 0x3cc22d83c7106e 0x121c02d808908ee 0x2fc17880c881e7))) (q (q (w 0x93c12e86970d12 0x22423b80f3007a 0x3260e784928113 0xafc08d83890be1) (w 0x39412e832d106e 0x224235805b090e 0x9dc0a681ec80b7 0x73c16482bf0796)) (q (w 0x121c12e832d007a 0x7b413284d481cb 0x73c3ce801b04c2 0x3ce0448459007a) (w 0xc5444180ad0459 0x45c01d80f301d2 0x22402d845908d6 0x2304168853080b7)))) (q (q (q (w 0x73c0f686ad04b2 0x25a202dc05b007a 0x116400d805b086e 0xa8c42f405b8112) (w 0x2002044c23d05ae 0x1bda056c7db029a 0xce2074c499115a 0x3f411e85b300c2)) (q (w 0x16c079c03d0776 0x43a056c05b015a 0x97438d832d00a6 0x1e74235805b0036) (w 0x3cc0568459090e 0xf40e781ed00b6 0x1a4426887d480a7 0x1d04051841b0346))) (q (q (w 0x82405f86cf01d2 0x16e01e801b006e 0x1a7c37384d104c5 0xf4104805b0d0e) (w 0x16e00d8053006e 0xbc41f783ed0ea5 0xd60de80a3006a 0x253c24c883b01d1)) (q (w 0x145437486eb0a42 0xf4056c0bf0652 0x3ce00d8053006e 0x1a1c07ec0a30d6d) (w 0xf4104805b01e6 0x16e00d8053006e 0xb2c1e589270865 0x98409f80590522))))) (q (q (q (q (w 0xd8c03c81df0542 0x145423185d281e7 0x26c19480d70dde 0x73c07986b70b9e) (w 0xdc23b820912b2 0x3ce01e801b00a6 0x26c18c81470ad1 0x1b3c1b18079071a)) (q (w 0x824079869f0bb6 0x16c23b895903da 0x6c0298037039e 0x2564035401b807a) (w 0x11dc04482f701ca 0x84a02dc053100e 0x7b4379814d08d6 0x20b401e81cf12b2))) (q (q (w 0x201c075802f00b6 0xf600d825d00a6 0xf422c810704f9 0x201c075805b105a) (w 0x121c00d825d005e 0xb6c035401b80a6 0xf610486b6805f 0x214291859102e1)) (q (w 0xd3c1a6874b09da 0x126410480db0dce 0xd2c2c387f680a7 0x8340e884ac80b7) (w 0xd41e081e6810b 0x1b9c3d585090dd2 0xdcc05f81bd0412 0x7ac01840358052)))) (q (q (q (w 0x39603085b68113 0xa5c079c6fb0fdd 0x6c00185d4820f 0x176c0f580370062) (w 0xb9c0308086821f 0xe1c1c085bd1036 0x21e11085fb0346 0x149404382090111)) (q (w 0xdc1bb86db0b3a 0xe1434c4087821e 0x3cc36d41178be6 0x227c34640f38412) (w 0x1adc359809b0146 0x22410480f30006 0x43c01b83770036 0xe1c0604087810e))) (q (q (w 0x1e3430540c18bde 0x43e1b080f38ada 0x1a34096c9130651 0x304014810f0d22) (w 0xc422e84610912 0x11cc26681eb092a 0x21e1bb801b010e 0x117c33c80970475)) (q (w 0x6c239861d092a 0x54c3ea40c189a2 0x43e16182c90e5a 0x9bc41a82a90a6d) (w 0x232c04b83a101ce 0x134408782e50036 0x15bc04b4143810e 0x39c154816b0532)))))))) (q (q (q (q (q (q (q (w 0x25e08782e50742 0x43e0ca815b1245 0xb9441b817b086a 0x50c23a8096828f) (w 0x25e00d808709a2 0x112400c81530e09 0x43c0bf414385ca 0x17a402c858b0286)) (q (w 0x6cc230806f0586 0x25c23b870f0afe 0x21c268801b0182 0x25e2668886810f) (w 0x3061e283530add 0x9e2087c3630719 0x16dc1738399061a 0x7140fe83d101ca))) (q (q (w 0x1e4a072c0a307f6 0x18440d8279004a 0x16f41a380b505ce 0x116c22b85fb0bb6) (w 0x9600d80e508ea 0xb940a382a9072d 0x1ae20a1c01b09a2 0x50c01286b30006)) (q (w 0x9601b801b08ea 0x3f20a4c1ff0731 0x14c3ba40fd8412 0x28c07e86c910fe) (w 0xcc2029c2090932 0xbbc24486e911ee 0x21fc3a9869f0a12 0x1b0c1d181bd006a)))) (q (q (q (w 0x82424c80a30036 0x14c072808700a6 0x1c7a029c0870036 0x75c22f834b0232) (w 0x98c0a187a1072e 0x9402984d105ca 0x21c01b84990412 0x9fc10040258146)) (q (w 0x11cc26684950912 0x960448087004a 0x67c266827f0b99 0x7ac0188691015a) (w 0xc3484053922e 0x1a343d0814301cb 0x50e3b580370036 0xdc0a184d101c9))) (q (q (w 0x12240f580310ed6 0x9434680530d0e 0x302012c0870036 0xc7446585e90c52) (w 0x173a029c47705ee 0x13942c8851d0652 0x1ac167836300a6 0x21c018835f06a6)) (q (w 0x22a060c1eb004a 0x7643a586eb0212 0x1b3c0748515013a 0x1b2434f80bf0652) (w 0x4260de82090932 0x42400180ad0d35 0x15a401981eb0062 0x3040328079071a))))) (q (q (q (q (w 0x14c23b80db0036 0x21c48b8087004a 0xdac385806a8067 0x13341b080970b92) (w 0x21c0128033033e 0x1ac2be83ac804b 0x14e1e886a68067 0x224a032c3d10d35)) (q (w 0x133431e407986de 0x24ea056c649010f 0x7a2060c48905ee 0xb2c26c41098272) (w 0x191c3ef82db059e 0x157c3fe82368273 0x1554498812a8287 0x14b4011841306be))) (q (q (w 0x22841d38279075e 0x182409c84810486 0x1cda0a6c6470fbe 0x126426c813b047e) (w 0x4ee1cc86630702 0x16042bc851d093d 0x56e2ab803082a7 0x824057c0af0061)) (q (w 0xe0c4b641658b8a 0x5ee170834082ef 0x1c3a0c7c1c90061 0xf0c0ab419389a2) (w 0x106c0a9848e82af 0x41426782e50886 0x1a4438080bf0642 0x129c34683d707a6)))) (q (q (q (w 0xc2082c88f0052 0x73c059419983c2 0x66e21880308167 0xc2055c0ab0061) (w 0x2a401840a5814a 0x6860ee80308153 0xc20d1c4790061 0x121401841a988fe)) (q (w 0x6e624180308367 0xc20e2c1c70061 0x48c01841c7841e 0x4a609480308247) (w 0x4aa0e4c1cf03dd 0x73c10e412b839e 0x7460ed80308397 0xc20ecc2190061))) (q (q (w 0x85401841db8e86 0x786108803083bb 0xc20f3c50d0061 0x11a401841eb8dfe) (w 0x7be0e7868483db 0xc20f9c8230061 0x186401841fb8472 0x7fe386803083fb)) (q (w 0x1a3a102c1cf0ced 0x239c018420d839e 0x4860e78120841f 0x231a108c1cf0945) (w 0x24c40184213839e 0x85e3328030842b 0xc210cc1cf11c5 0x14a4018421d9072)))))) (q (q (q (q (q (w 0x49e0938030843f 0xc2110c1cf1029 0x73c27d42278f0a 0x6be0e781ae8453) (w 0xc20bac1cf02e9 0x1bd40184185830a 0xc2c22887a68063 0x1a4c00d868c839f)) (q (w 0x8e61d383f2846f 0x131436d82bb06f9 0xcf41be423b8932 0xd6c1b6806a8483) (w 0x9961ec869e84b3 0x9ae2f680290bdd 0x9b611b80290d35 0x662017c2cf005d))) (q (q (w 0x2620e3c1c5038e 0x210c1d0409983ce 0x9f6425875b0f9a 0x7fc10f846b0f3d) (w 0x87413782790086 0x7fe449892c8087 0x6463a586eb0321 0xcec2e981610be5)) (q (w 0x1f0c017421f85ca 0x11dc465427f8c4e 0xa341e98680851b 0x10dc03542918ad2) (w 0xdfc44c4293912e 0xf14362833b0922 0xa5e403837f0c3e 0xc6404687fb0ae5)))) (q (q (q (w 0x24ec12b862708aa 0xcd416783830f82 0x82443f429b85ee 0xa8e28a874b0543) (w 0x2dc3dc83850be9 0x222436382a30dee 0x35c04d823d042e 0xa8e17b85e908aa)) (q (w 0xa5e14d82970525 0xfc2b4429b8546 0x97413f808d04e2 0x115414d89731012) (w 0xb6c11e80d70bd2 0x217213fc2f7052e 0x23ca14bc25f107a 0x1b5214dc3bb0922))) (q (q (w 0xcec14d86b907a6 0x8f417b853304fe 0xa6c1e9821e8537 0x7fc2ee421f84fe) (w 0x115414b8533043e 0xb6c11e82f70bd2 0x12c00a41ff81ae 0x2cc19a832f0026)) (q (w 0x115422e88830422 0x1562025c1ff05ee 0x124199421f8522 0x24ec0e680c712d6) (w 0xa641bf83488093 0x31c116833502d2 0x420b4c04908ba 0xa4612f83350fb2))))) (q (q (q (q (w 0x124214bc4d30735 0x12fc14b429b8776 0x3640af81f90b56 0x3641a4803281b3) (w 0xa44195803f1132 0x1224441831502d2 0xbdc024845508ba 0x18d2019c1ff0676)) (q (w 0xcd400a837f0096 0x7fc0068215011a 0x1a041e98558801b 0xcec0f9821e8097) (w 0x226a06cc28304fe 0x3640598213110a 0xbdc0068033070a 0xa0c14d85fc801b))) (q (q (w 0x1cb419d827f0912 0x7fc12f8291007e 0x9fc19d84890096 0xce00680a71126) (w 0x1242b482e502c1 0x224c0538033039a 0x360ff82f7001a 0xe9413f833b0095)) (q (w 0x11540e68317048a 0x7fc17b800d0632 0x12604a83488067 0xcc00a837f0c6a) (w 0xc6422a84571276 0x3617b81ff001a 0x17f2019c4e70af5 0x5406083350186)))) (q (q (q (w 0x12e006835f06a6 0x30c39680610b41 0xd4c00a83350ade 0x50c006835f0026) (w 0xd4c00a804b0706 0x1b12025c00d06be 0x12c49f40958922 0xcd43e0808d10f6)) (q (w 0xd4c17b80150182 0x2192025c00d06be 0x1b541e886bb0486 0x1f8407d40d9882a) (w 0x90c3cf80fb84e2 0xc4c07d414385ee 0x50c24880d881f7 0x117c0a180950c52))) (q (q (w 0x3041c187c11276 0x18a4035802f0ade 0xd7c1a9836105ee 0x9da060c04b001a) (w 0xb9402580c7007e 0x36612b83350182 0xbdc07d86fd051d 0x1dcc07dc257082a)) (q (w 0xb941c180d90506 0xbdc3e0800d0096 0x3ec31680c10abe 0x12c00680d90506) (w 0xe0c060828d05ca 0x341a9835f0526 0xd541b2856e801b 0xd5c05e88348097))))))) (q (q (q (q (q (q (w 0xa0c0f387bb0ab6 0x55c46e40c18c1e 0xddc2e680c10d0e 0x15e437c82e50db6) (w 0x1a44434848f0bda 0xcbc061893c8183 0x183c1cc8357017a 0x173414182e5070a)) (q (w 0x1a1a06cc3d70d22 0xca406040fb911e 0x1a3424785810a3a 0x1a5421b868901f6) (w 0x1a32060c687020a 0x15e434383d710e6 0x30434840fb891e 0x68c46540c181f6))) (q (q (w 0x50e4b088a281f7 0x30c0c141578c9a 0x97441680590ab6 0x1a340a1868d0182) (w 0xbf409a415f8182 0x1402f827708de 0x122c0af8157000e 0x24dc34680c104ba)) (q (w 0x1a340a185ed0d16 0x36434441358182 0x3662f681350182 0x228a09ac02906e5) (w 0xf5434c4143808a 0x57e237827882af 0x1a6a032c01b00c9 0x1ea20b0c01b04ca)))) (q (q (q (w 0xee1ba803b080e 0x90c13782e50ba1 0x3fe07f85a082d3 0x5403082c3058e) (w 0x2cc108812b011e 0xebc3cf80230302 0x120422f846110ea 0x162c1af82cb0486)) (q (w 0x8c00a822e8307 0x10bc1d388a1113a 0x21bc0a8812a839b 0x3fe03080fe83ff) (w 0x18c1cf84410105 0x7fc1d9818701fe 0x8bc46d808f011a 0xb94162806f085e))) (q (q (w 0x73413482c70486 0x162c165835f0306 0x1e7a041c1690ba2 0x90c02f8021035e) (w 0x17442c580830043 0x20c00685d08107 0x1f9c2c583748107 0x14140ba846b00b2)) (q (w 0x1411482210f3e 0x1612184810106 0x11ac17d802d0165 0x12040028315062e) (w 0x22ac00840058486 0x7bc11887e700b2 0x4741c6846b05f2 0x90c240842f062a))))) (q (q (q (q (w 0xb44145402d800a 0xbec05881ef0462 0x382041c243085e 0x18a046c01105a2) (w 0x9bc3b682e902a2 0x29c117823304ea 0x23421780830f3e 0x14016836d06b6)) (q (w 0x840af40638486 0x14016835b00c6 0x83c14740058486 0xc1c23580b1011a) (w 0x10bc05787790f3e 0x90c002821d0902 0x85c172803a8043 0xa24147823104de))) (q (q (w 0x1410e842f045e 0x1032010c0210486 0x7aa016c08d05ba 0x8201dc20f08d6) (w 0x1401d8243005a 0xba416585b28043 0xec0108295081a 0x90c002821d085e)) (q (w 0xbec17c80b0800b 0xb637584b08043 0xee25988fb03c1 0x1e2c035891509a5) (w 0x17f4165836303ee 0x1435785dd0b7e 0x20e05388da80c7 0x21ec0f980a90ad1)))) (q (q (q (w 0xbc021408d800a 0x90c21782cb0087 0x29e09a84dc811f 0x432058c2e512ed) (w 0x3c424685e5070e 0x17141b1800d0c76 0x4e4121840c81c3 0x3c4246814d0fbe)) (q (w 0x1da207fc00d0c76 0x38426c82e10f02 0x126424785790df2 0x29e006863b014e) (w 0x179405383810161 0x29e31e80ff0b8a 0x82058c00d0c79 0xac01880710f16))) (q (q (w 0x11dc2e2836305c6 0x190420e84370932 0xae05386470036 0x29c32384d10e15) (w 0x1c438b883e80e3 0x191c015864509a2 0x1dc1cc402b814e 0xc1c1b1838d0062)) (q (w 0xac0b285c50412 0x29c32384770c06 0x1c401783968057 0xdc2668361012e) (w 0x179405386470056 0x10c31e402b8c7a 0x180c1218673025a 0x2c431d801b0c82)))))) (q (q (q (q (q (w 0x191c21b802b06ee 0x6c320890f014e 0x2072021c0a70c8e 0x117423084bb0342) (w 0x18f41b088fd05c6 0x10c32284cb08ee 0xaa021c0a70c8e 0x1924058863b101a)) (q (w 0xbc409d402b8086 0x169c0ae82e70c76 0xac31c863d0bca 0x12243b5863c8087) (w 0x18ec32483d70c8e 0xac31c8043026a 0x1c626586048087 0x18ea03bc2af0c79))) (q (q (w 0x1c432480770116 0x19143ac848f0c8e 0x1b6c09a40978086 0x29e01586390c76) (w 0x25c2cc86db0c91 0x17941c2870a8163 0x29c058863d099e 0x10c32280970b32)) (q (w 0x25e267839c8087 0x29e31d80010c79 0xac31c801b0c8e 0xae401780e28163) (w 0x97424583a7100e 0x2c4071c63d01c3 0x73a021c0430c82 0xebc1d882350232)))) (q (q (q (w 0x215431e40b18146 0x3fe07186090bca 0x21e24480870f41 0xec4123821903a1) (w 0x8c10c410d875e 0xed416d827903a2 0x43608687d1047e 0xba08cc2a50fa1)) (q (w 0x8c0fc82790692 0x74410c817d0396 0x124119411d8766 0x47411f824709b2) (w 0x24ec19880df0232 0x1354086846508d6 0x11d40218377010e 0x191c24487a100ee))) (q (q (w 0x30c2f2404981fe 0x37c1988233010f 0x167a086c48908d6 0x31c0cc815d044e) (w 0x43400380030252 0x37c05684a709aa 0xddc236846b0662 0x11d407186410086)) (q (w 0x12243d080770c8a 0x1e02480ff0c8e 0xc10780870e11 0xddc19880df015a) (w 0x191407186410086 0x191c24487a100ee 0x1792024c00701fe 0x2512043c3770e52))))) (q (q (q (q (w 0x11d431088650046 0x8c27e40ad848e 0x13a405683b50ade 0xbf40438231048e) (w 0x1dc003804905fe 0x180c07f864708ea 0x29c003c04306ee 0x4d2011c02b0c72)) (q (w 0x1904015863900f6 0x18ec01186470036 0xc3c0cc4007800e 0x16643c388b08047) (w 0x126400d86410986 0x4d431e80010c8e 0x72021c02b0c72 0x4d417887150dd6))) (q (q (w 0x742cb83b8803b 0x1264003834b0756 0xde400d8641026a 0x4323804306f6) (w 0x10e31e802b0c72 0x1914024c0cd0115 0x4d400086470086 0x10e31e802b0c72)) (q (w 0x18ec31e88cb03e1 0x38430440778086 0x1ee31e80430c76 0x9dc17f80570461) (w 0x34405e893b01d6 0xe542d385c506ae 0x191c24487a10722 0x1c301807700f6)))) (q (q (q (w 0x6e431e80430c76 0x10e244876a800f 0x1f7c003c2e3000d 0x1ee00d890880ef) (w 0x17941c2891703e1 0x1de03b80878c7a 0x1dc03dc07b0c8d 0x21c32280070c7e)) (q (w 0x18fc3ef807a80ef 0x51a03dc645000e 0x1c015801b09a2 0x13443c882e50f96) (w 0xac31c80010c8e 0x18f403d80770c76 0xd943a740078b8a 0x169400d862e8057))) (q (q (w 0x1ee3d784ae80ef 0x16c2043c49b08cd 0x9b2014c5af0052 0xf541f089390036) (w 0x12e2053c309028a 0x101c26583b108ca 0x4bc16a803a815b 0x184c20380ad00e2)) (q (w 0x51406480a708e6 0x6c0ab869a814f 0x1fc2f0842c815b 0x29c16a803b0282) (w 0x1c41b0812f0192 0x132c30980ad080e 0x1a038c01b028a 0x1c634b8071004a))))))))) (q (q (q (q (q (q (q (q (w 0x99203fc089000d 0x1c00d869b00e2 0x1c4012869680e3 0x226112848e80e3) (w 0x15e437c891110a1 0x1c435084cf091e 0x2b61b485ce814f 0xb8404b8377014e)) (q (w 0x15ac1f885ee812f 0x133c42884a1012e 0x48c0034097815a 0x1abc00d8902814f) (w 0x1aea063c3e3015b 0xf7c35940d180c6 0x1bac03d887e81bf 0xe2408d407b8e96))) (q (q (w 0xaec21340e18716 0x38e2278763098a 0x8ea07fc01b0d35 0x42d7410d8df2) (w 0xaa08cc5b10b7e 0xe0c14c402b899e 0x10bc0d3411b86fe 0x3b6116800701da)) (q (w 0x14742ce80cd0db5 0x15cc09b811d83d2 0x2fc076862d0036 0x8b400385690ae2) (w 0x48e4aa877281db 0x62097c22d0642 0x18b4268861d02fe 0x58c1268287025e)))) (q (q (q (w 0x34116832112aa 0xec2097c56905ca 0x1ddc28883f90336 0x157408d868104e6) (w 0x4bc089823f055e 0x15a400682e50ab6 0x44e11688050466 0x198c14c411b81da)) (q (w 0x1c8c2f1834b0e72 0xb9408d80250d02 0x8f411681150ad2 0x12ec0d088b6822b) (w 0x9422e846105c6 0x11f431688fd0237 0x18c426780f106c2 0x44c2b88569022a))) (q (q (w 0x940764115845a 0x156c000862d026a 0x8b40898571022a 0xedc4af40ed8aea) (w 0x1f942ba411381da 0x24d431688fd08c2 0x1a0208ac0ed0ad2 0x187c00d812f8246)) (q (w 0xedc08a83210226 0x1e3c00b411381da 0x4d44aa8830822b 0x156400381130ab6) (w 0x44e2ae80ed076e 0xedc2b4861d025d 0x4be2ae832101da 0x24d431680250ae9))))) (q (q (q (q (w 0x962ae8113025e 0x8c40768359042d 0x44e012828f0aba 0x5e418a836f0165) (w 0x3c42d2811308fa 0xa54147823101da 0x44e2ae80250512 0x1574076814b0ae9)) (q (w 0xba089c1130ae2 0x4c012402f85ca 0x1462398050804b 0x382097c10304d9) (w 0x6cc01840e1870a 0x4e64ad81968063 0x242036c06d0269 0x8240c840918126))) (q (q (w 0x4ee24c86ca8127 0x1a01dc4b50075 0x6d400341418362 0x5360d680068297) (w 0x1a030c061000d 0x164003405580aa 0x4f609e800680b3 0x1a09fc13f000d)) (q (w 0x494003411f823e 0x17e02f8006824b 0x4aa003c155000d 0xfa403e412b828a) (w 0xe1408a858280fb 0x250c2b485750bd6 0x94144828f052a 0xed2012c1130aba)))) (q (q (q (w 0x4aa089c1b9014e 0x4561da83af0302 0x15a41f080050ab1 0x9405184288257) (w 0x11d4340848f01da 0x3b42558111076a 0x48c25541458466 0x5160a281518642)) (q (w 0xe144a687c9002d 0x12242ba84d10bd6 0x5160a286810ad2 0x246c05987a50ae9) (w 0x5142ad82f701da 0x4ae095855a82ab 0xc8425580050245 0x55434081450ab6))) (q (q (w 0xcc24741238ad2 0x234c3d240338412 0x5c2b4847709a2 0x204c263414581da) (w 0x12a414f81bf0276 0x1be40e981d702e6 0x15e429284ed0126 0xcc24785810af6)) (q (w 0xc5c04d81450d02 0x88c104801706c6 0x15c401280ed0a76 0x4441da40178246) (w 0x5e00b85748067 0x82409187130ae1 0x5e01280170ab6 0x12aa012c68100fe)))))) (q (q (q (q (q (w 0x68c11980ed0066 0x944ae80170d02 0x96340801b0ae6 0x9e2019c11302a1) (w 0x25cc2b983db00c2 0x160c175802501da 0x63407141118ad2 0x38e0f281e90386)) (q (w 0xcc012848d0ac9 0x9400b823301da 0x9400085748067 0x15c2091c0330ae2) (w 0x15cc0128033111e 0x38a019c02507a6 0x38e24c84c507ea 0x4aa019c0330ab1))) (q (q (w 0x5c01981130246 0x5e01280ed0466 0x96366801b0d7d 0x14436d837710d9) (w 0x5a019c4d11196 0x1141608325106a 0x97424588a3074e 0x98409f83ca808b)) (q (w 0x97c01f885c80a3 0x3b611f8880807f 0x147437586f901c5 0x38e2c0857b0af2) (w 0x163208ac46b0229 0x454299412b883a 0x1ab208ac4770486 0x1a9c39583d7000a)))) (q (q (q (w 0xd941aa82928277 0x5461c1866c828b 0x5a0abc5511191 0x2c00b415d848e) (w 0xe1c005c0150022 0x62200ac2b10023 0x19e08f80670282 0x7d206ec0dd0509)) (q (w 0x564067849d0386 0x33e0d5850709f2 0x4c004800f0221 0x19e20880668223) (w 0x225413b83570179 0x2f608882e700c2 0xec411a846d0045 0xfe4011c1b90766))) (q (q (w 0x2400781228223 0xf5c34f411f8026 0x15ec11a802c8247 0x1a9a016c48f0112) (w 0x80c088408987ae 0x47e08f860e8223 0x13a0acc1250471 0x99c09f8055018a)) (q (w 0x15a439f833680ab 0x7142a040c5823e 0x57e0538006823f 0x4c004800f002d) (w 0x15bc415806a8013 0x30c0aa400f8012 0xecc23581250662 0x122411f840f08f6))))) (q (q (q (q (w 0x17c31040138e52 0x15bc19682ff02aa 0x342009c7290026 0x242035c6c507a2) (w 0x8da048c00b0752 0x1ec2cb40c381ca 0xf1423b8377098e 0x2424c820905ee)) (q (w 0x3961c4800a81a3 0x1a9a092c38b12e1 0x232c3444155836e 0x58e23984cb0afe) (w 0x17c20b2c00d0d49 0x5a624481250ed6 0x5a4006875f02c9 0x6c0aa83c505ae))) (q (q (w 0x1dac34441658012 0xd2c0b1848902ca 0x1a9409285f082c7 0x3de26880f6824b) (w 0x3dc00582e10f95 0x344344817709a2 0x1ab4083812481a3 0x67c104801b0d4e)) (q (w 0x41c2fa412586ee 0xddc10481170bf6 0xe0c1bf83850492 0xc841e282d7024a) (w 0x41e004819f0036 0x30a092c02f0731 0x58c0cf80d1020e 0x18743da40c38696)))) (q (q (q (w 0x1762068c01b02aa 0x1c5437380b10406 0x103c2ce859709da 0x4c1bb80e10e8a) (w 0x11cc24485f109be 0x5541a5861d0d5a 0x2406886a50036 0x19e10d80668027)) (q (w 0x6c0aa83d10025 0x1dac061861d0d5a 0x43428440138912 0x1aa419082a10163) (w 0xd340cf82050cd6 0x67a068c19f069e 0x41e00d86a70006 0x346061801301a1))) (q (q (w 0x134407b88a70015 0x2c437340f782ee 0xc06d82090d92 0x1b0a058c0f70642) (w 0x3dc00d80b101fa 0x22f418282a08163 0x3de2ce859709da 0xd341a780b101a1)) (q (w 0xd2c0618013033e 0xcec11e80908027 0x11dc10880b30b0a 0xbdc16b83a5110a) (w 0x2462e684890036 0x2c62e88043033d 0x174c1d180f70065 0x126400d85d5055e))))))) (q (q (q (q (q (q (w 0x30e00185da8167 0x174405885d50166 0x4c00d834b0122 0x2461ec82368027) (w 0xe1439286c10015 0x137c09240b1899e 0x1abc2fe80b3870a 0x2152068c0130696)) (q (w 0x17f400986af0696 0x9f435740f78026 0x4c06880f709a6 0x24340a8800a81a3) (w 0x177207bc4cf02f6 0x37a009c01301a2 0x1dd443f40d187b2 0x436004816c81fb))) (q (q (w 0x782092c00903b9 0x242b741518012 0x596004871882c7 0xea025c0090095) (w 0x12c0b540098012 0x1ec06587fe8077 0x8240de849901fa 0x18448a800e8097)) (q (w 0x174426f85b30a02 0x72400d86a70be2 0xf2007c1c9020e 0x67c01ec0030202) (w 0x6c007800d0ed6 0x1ab4007c1c90912 0x126410680fc8203 0x1dac0cf86910412)))) (q (q (q (w 0x4c0078101001a 0x3e06481c90912 0x11dc30e804b033d 0xcc34440fd85ee) (w 0x1dec2c386f90a22 0x18740cf80fd0412 0x3e0e4800f0026 0x1b64090806b0fe9)) (q (w 0xce00786a10027 0x1fbc035c8e50b21 0x1a8410480630d76 0x3740a740fd801e) (w 0x406104812b02de 0x15241fb83770071 0x28c36680930b7e 0x1abc00786a105e2))) (q (q (w 0x16544a740398d26 0x1d4c0df80dd00fa 0xe41fd83ff0456 0xd3c1a683510202) (w 0x3f434980a305e2 0x12641a586cd0cfe 0x1a8410484a709a6 0xe636a8033001e)) (q (w 0x75c191801f0175 0x28c17886dd05e6 0x1f3c35d80630d26 0x165c2cc86eb0f0e) (w 0x107c1bd858d0e3a 0x82424c803904f6 0x3c35086d50066 0x25dc125802e803f))))) (q (q (q (q (w 0xbe1bb86af0bfa 0x3c35080130da9 0x824035877a8027 0x3c350801f0026) (w 0x7e22b831e8027 0x1bac04e8085019d 0x1454367818b0e96 0x2fc194874101d2)) (q (w 0xce24c8209037a 0xbe36c802f0fe9 0xddc4bb81490d25 0x177401786af05ca) (w 0x16fa017c00f0026 0x1fd435784cf03ee 0x1774009800f0db2 0x3c04586a08027))) (q (q (w 0x792009c013005e 0x1fd2017c7ef0efe 0x1184079403986c2 0x1ae239870f08ba) (w 0x173c09a8929099a 0x4c007819f0402 0x30c2ea407d8ba2 0x1f603e80130036)) (q (w 0x1a9a038c0710d45 0xb4c00540858036 0x16cc13b87490127 0x92c3ca8871049e) (w 0x17c41bb80d50a36 0x107409680bf0652 0x1c41b781df00b2 0x2760098477001e)))) (q (q (q (w 0x9e4299846b0a31 0x67a05dc4770486 0x4c03e8085013a 0x1e408a80de810b) (w 0x1f41ec836f0036 0x25e203cc0850026 0x45204ec0130036 0x1e404e40c39126)) (q (w 0x1c409a8689010a 0x1e6356800f0026 0x1aa039c0c300e5 0xdc03e84cd06d2) (w 0x4b2035c01300f2 0x6c0aa83690fd2 0x1e401b84cd00fa 0x1c409a806b0d22))) (q (q (w 0x5a035c00f0026 0x96202fc05f00b2 0x2ec13a82bd04b6 0x6c121808300be) (w 0x6c00186a680f3 0x20e356801300d6 0x6c00780030d35 0x1aca042c06b0026)) (q (w 0x21405f8003005e 0x1e4104801b037a 0x4c03e800f094e 0x30c068400380d6) (w 0xd8c009801b0006 0xca001c07d0106 0x1b24017c08b06f2 0x1b0c34f80730067)))))) (q (q (q (q (q (w 0x3c04183630006 0x1ac03e80130036 0x4c00d803c8007 0x9ba01ec06b0006) (w 0x2c11f808100de 0x1be17388950702 0x1ac00780330d3d 0x198c0374033807a)) (q (w 0xcc1ea86b90b7a 0x1b0c17a85fb0696 0x1a4410480a30036 0x20c01e800f0006) (w 0xe009807d00d6 0xd2c2cb87e90db5 0x1c3c230804b00f6 0x11dc24c869709a2))) (q (q (w 0x4c03882090006 0x22a2019c00f0d0e 0xc34b84d104c6 0xcc007801300e2) (w 0x80c08585d0801f 0x1d1c2e8403383a6 0x67a019c0330136 0x11742308033005e)) (q (w 0x1aa434484770e1e 0x4c19485150e96 0x3c0de8003086e 0x167406686e08067) (w 0xca428d851d0f2a 0x2fc01980130006 0xd40074033801e 0x1aa401740338066)))) (q (q (q (w 0x13442658437033e 0x4c00780030066 0x5438b800a8007 0xa007c9630562) (w 0x3c2f940038192 0x64c352400f8d4a 0x9442a64013800a 0x16e200ac37b0846)) (q (w 0x9a2017c6a9068a 0x1b1a019c26f081a 0x137c05840358206 0x12e1bf800a807b) (w 0x2a035c36101ed 0x2544358406f87e2 0x1b1c0aa85d480e7 0xc24681c880f3))) (q (q (w 0x1ee16f80928007 0x59203ec7b3002d 0x2d4005408181d6 0x35c331801f0042) (w 0x140e0401f86c6 0x3b41c1804a8043 0x202025c061017a 0x2061c2880704ba)) (q (w 0x1c143f68245002d 0xbfc49d408380be 0x2162458143008a 0x21da049c1390a25) (w 0xae01584ef0406 0x2761a7834d0475 0x21ec054804509ed 0x11600186a3000a))))) (q (q (q (q (w 0x28e0868003023d 0x1b5c1eb88a10069 0x29c0228321000a 0x1445740458006) (w 0x16413a4045808a 0xc121808d04be 0x218c078812280b3 0x16405383ab000a)) (q (w 0x166001804501e2 0x23424583a7008d 0xf8c1ed86c30486 0x11e02c80050006) (w 0x3c4023802100b1 0xc03f4021808a 0x97c01f8274808b 0xc2448243011a))) (q (q (w 0x860108062807f 0x11e00180a71175 0x166001807f0041 0x1e8a046c19f0041) (w 0x2a600188410342 0x14054801b1209 0x86046802100b2 0x23a02cc1c70219)) (q (w 0x228409d408d8006 0x232047c003014e 0x23e031808f000a 0x176c35680af003d) (w 0xf8c054c0030bf6 0x18e031808f000a 0x1fc031403f807e 0x140b0407f8006)))) (q (q (q (w 0xfe031803f00fe 0xc600183630061 0x1674448808d0d59 0x2fc09b81e90a3a) (w 0x23435340218042 0x14031801b0042 0x8a002c07f007e 0x8600181b9071e)) (q (w 0xc01681110f35 0x56409f8016805b 0x8201fc0030372 0x101c46481d908ca) (w 0x2a010c003014e 0x228c05c842b0146 0x2c1c580c480c7 0x7b422e840f0156))) (q (q (w 0x7640ed84bd0e9a 0xc00281e709be 0x9c0ca805880ff 0x1ec29380751172) (w 0x2841b8806702c6 0x18405381b909be 0x22fc07240278006 0x1f9c10780170e52)) (q (w 0x24202cc0030372 0x4d40384067800a 0x15c02e801680e3 0x176001819880af) (w 0x63a03ac003015d 0xc0d4407b8006 0x23e00181b2811b 0x712048c0030371)))))))) (q (q (q (q (q (q (w 0xc09440a18006 0x2ae00181248147 0x79a057c00302a1 0xc0fd40b18006) (w 0x2f600181fc8177 0x56a061c003041d 0xc09340c58006 0x33600181848193)) (q (w 0x89a052c0030149 0xc0e340cf8006 0x35600180fa81a3 0x262004c0030011) (w 0xc08940998006 0x29e00180a681af 0x57a011c0030045 0x842e840038006))) (q (q (w 0x1a24247857b0e2a 0xdf2010c3db000a 0xaec016834f069a 0xf6c36d84c5014e) (w 0x1bac38a86a901b6 0x123c2bc86f90af6 0x8435884990d12 0x8600286ad0642)) (q (w 0x236424c83bd0989 0x840d2869700d2 0x1a2424785790df2 0x2440314021800a) (w 0x122c4a480cd074e 0x18e35680210d4e 0x1a9c03188730d2d 0x8624785790042)))) (q (q (q (w 0x15c3aa815d04f1 0x1642d9846b05d2 0x174424485f10162 0x15e35680210d5e) (w 0x1e2438a829d013d 0x7a400a82530a2a 0xbc405f849901de 0x36c1d58045026e)) (q (w 0x1a2400d86a70d52 0x15c0388697000a 0x1434480210d5e 0x17c2d680168043) (w 0x2ec2ff80b10506 0x240a240578bbe 0x15c267804702ae 0x2601080a705ca))) (q (q (w 0x1be41f5809d0059 0x15e443487150dd6 0x1406c848f0af6 0x12c2df402d81b6) (w 0x29c004802d055e 0xb42ee80210642 0x29c01082af0642 0xabc2b240098012)) (q (w 0x25a004c0210012 0x5a023c005020a 0x75446082610126 0xa74120404b8796) (w 0x78c0f484510196 0x2e4025813100af 0x29c07a83db01f2 0x4048802d0146))))) (q (q (q (q (w 0x1c5428e841b0182 0x16042bd80db07d6 0x1b6c15d83770932 0x21a424785790df2) (w 0x84002804700d2 0x2ec10040478012 0x27a025c00500d2 0x14543c4871500da)) (q (w 0x2fc27581e904a6 0x18340a5800280b3 0xeac02c81310b7e 0x22c1bd86cd0932) (w 0x342001c0050d26 0x4f401f810d014a 0xe6202fc0a70122 0x33402f88c10eb6))) (q (q (w 0x22c1bb80030d8a 0xb9402286a10bba 0x24023804b01b6 0x2fc08e40038042) (w 0x1a4c11b8687026e 0x24e09b805880c7 0x1dc22e84610169 0xf9203bc8c1079a)) (q (w 0x145403684e10ac2 0x2e403b813103d2 0xdec04986c5074e 0x17f4045824f06f2) (w 0x1a842ee80bf01de 0x36c04883ab0d9a 0x1400180630932 0x8400480470096)))) (q (q (q (w 0x39c00885ee80db 0x4626882e5122e 0xde400e834b005d 0x5404585150126) (w 0x4405f82f103d2 0x1a6a008c499026e 0x117c3f380110092 0x1b400d84d10f42)) (q (w 0x1404883ab00c6 0x24023804b01b6 0x8ea001c0030042 0x2ca004c86907d6) (w 0x1b5c2ed801186d2 0xf6c053802d0bf6 0xbe01083210006 0xecc23687d100b9))) (q (q (w 0x33c05182470186 0xe141418099068e 0x176c04885fb008f 0x8401786d50086) (w 0x214361402f8006 0xbe0018021005e 0x5600a80930089 0x1b0c17886c90756)) (q (w 0x126400086d50036 0x1a7c0028691026a 0x36c0108003005e 0x245407080268007) (w 0x29c001843700fe 0x135c2f885b30ba2 0x860018437091a 0x84013c0450d5d)))))) (q (q (q (q (q (w 0xbe1f180028043 0xc01080ad0042 0xc8401640218d62 0x8601380a70042) (w 0xc01080ad005e 0x1a5c44780888043 0x31c01380030042 0xf5c03c40218006)) (q (w 0xc840168003004f 0x442ee4049814e 0x1772008c6d90bfa 0x10dc269804b84fa) (w 0xc0248011094e 0x10dc0428021008a 0xbc008c0210006 0x1b1402186c68093))) (q (q (w 0x84008800307b2 0x67c36c40438092 0x8404280428093 0x17d2021c003086e) (w 0x10dc04885d5008e 0xc02183d9094e 0x10dc04280210022 0x302008c0210006)) (q (w 0x2dc0a94043800a 0x984028804f0836 0x3d406783d70d36 0x43405780a100ba) (w 0x244003814d0282 0xa403080a7086e 0xa60028001091e 0x2bc11a867d00b9)))) (q (q (q (w 0x1a6c1d3813d01ae 0x6ec22784510772 0x17bc014813103c6 0x1a428e87150df2) (w 0xb42c0857b0af2 0x2440218001091e 0x440108003000a 0x1143494001814e)) (q (w 0x1c43fa4029800a 0x224440f402d80d2 0x136c1278499098a 0x105c01140438df2) (w 0x5041a583670156 0x46400383f7029a 0x29c021853d0c1a 0x177421b84a709a6))) (q (q (w 0xb405f808b06ee 0x322003c6a1000a 0xfc02f809b00f6 0x7a43628789074e) (w 0xdec003813100b2 0x1b3405f808b0bba 0x126406d83ab0d42 0xa40028011005a)) (q (w 0x11400180210002 0x1a82003c02f0003 0x13cc026402381fe 0xd2c105801d0a2a) (w 0x4641fb801d8082 0x22c1bb837906f6 0x10dc1d584d3017e 0xf640118025094e))))) (q (q (w 0x19c002802d0932 0x840088001000e 0x7444a40298006 0xddc1bc837b0b6e) (w 0xa400d80bf0116 0xf6401180250756 0x4033802d0932 0x1c00180050042)) (w 0x18022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(4,115457028004200552279408706),(5,14631420108),(6,15101255893),(7,1153054011060559972),(9,1121531563320451172),(10,41374756972095372923266249887517917250),(11,9798992004),(12,77380550699847784177729733),(13,2040039),(15,1013427024818315412),(17,117655798071382),(19,126452159684721),(21,1441290985154552013),(24,123709354033309),(25,1035945575999717572),(26,1035945570361876582),(27,138555177050236),(28,9335169517714511937656),(29,76472970819354333479076048),(30,76473450434699700171169949),(34,2039848),(36,16912449656),(37,1153057859149947000),(41,126458870505573),(42,8523364123394603802664),(43,4650168209422767841275863608260112626802507814),(45,1855604550901047397),(50,1121513962543554646),(53,9335137992517187461333),(55,76473450434699700372865183),(57,123153624801367),(58,14295474325),(62,7674638254519052542086),(64,127008694263967),(65,8892371098751279972392),(67,1711436583985127484),(69,8389378135),(70,2072821),(71,2007253),(74,1117024664420122726),(84,16107872368),(88,118208171581587),(94,140754468692125),(98,123709488275613),(105,1080932088410931287),(106,136905372737751),(108,116556622143572),(109,67),(113,13909408043109920317462),(122,1013427578130890873),(132,170431214903318),(135,1099002018432000147),(139,1026944425064693846),(140,1117016417009041552),(141,633901773859796398014488871125),(151,1139537163924963430),(153,1139536064412590180),(154,8322211925),(163,633901471333117019188083982540),(165,132503030603816),(179,14020088513050138288205),(184,1711543788650840109),(206,60479716868155),(298,1013431426018943109),(309,139102583947422),(321,123709487833223),(388,1139536064413335652),(499,2434166483047298137000809954033704),(506,1711436586065633325),(507,1153045214564941969),(531,33854018585804027250196524),(553,1396176914292989974),(584,131956832239737),(621,227054990180374),(625,139103523545188),(629,47834460635174),(654,3547447),(658,3547457),(668,68727597834343),(690,2031657),(768,1878069770868924493),(779,14095024016102748201020),(826,131407076245681),(877,25636610142),(884,3383607),(885,3416445),(892,3383679),(901,1153054010859307228),(903,140754200477909),(906,3416405),(912,126454307004457),(915,25636610158),(917,126459139850361),(920,140753663434972),(948,1013431975909367965),(984,139104395993301),(1018,1139547059529613432),(1019,1711436585461653596),(1032,210014841978902),(1033,262472003526792244406432153644),(1051,1026937277233332422),(1066,1085491220020125855),(1067,125359358943345),(1075,1153054011597529264),(1076,8389599342),(1081,227064654274647),(1084,2535563671855448907461402672087084),(1095,15503138903),(1113,127001042673703),(1134,25300754502),(1148,126459139850281),(1152,1035953266204901417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x52c174805500f9 0xf842e885b30162 0x17c435686a50e56 0x1abc00088570002) (w 0x1602280038d2e 0x14001801b11f1 0x34c36a40038002 0x1aec09986bc800b)) (q (w 0xf5402240078002 0x6c35386a50023 0xc03986af003b 0x114c07140218002) (w 0x1a9405f881109b6 0x15e437c85810a3a 0x840008003091e 0x1abc000801c8007))) (q (q (w 0x1a941ee80038006 0x6c029401d8002 0xc352801d0d5e 0xec38540038002) (w 0x403584cf05ca 0x138c01e85d2803b 0x1ae400185f30002 0x435e80010d32)) (q (w 0xd8408d80128043 0x8419080070612 0xc35e808d099e 0xa009c0010d72) (w 0x95c12a4021801a 0x1da442a8017106e 0x414182e50162 0x17cc08b85d3002f)))) (q (q (q (w 0x1a6401080030d72 0x63402b40218002 0x15ec38a85810a3a 0x1be426286db0576) (w 0x9624c848f0af2 0x6341e181c3084d 0x5c40f481e506f6 0x2fc04588dd098a)) (q (w 0x160428e85250932 0x15e437c857b0dd6 0x4c0108029891e 0x7e03a801e805b) (w 0x400184d1001d 0x1a2c1788014801f 0x126435a866f001e 0xb435d801b0d66))) (q (q (w 0x400986b90042 0x2e015800a801f 0x742ff80170bbd 0x2c2ff4013801a) (w 0x4c1c2838306fe 0x123c00185810a4a 0x21c10384268017 0x940b880090502)) (q (w 0x149437586010df2 0x16042bd857907d6 0x36c007848f10d2 0x3406c40098932) (w 0xc00583d30012 0x2f4037400b801e 0x133c01580f506d2 0x123c2c0852504d6))))) (q (q (q (q (w 0x2c35180030f62 0x20c08785ce8027 0x1a6c0048687011e 0x3c00183d307c2) (w 0x17ea004c00b0026 0x1a7c00184910102 0x17f4004c0010012 0x4e20081668017)) (q (w 0x3140058385002d 0x35400485dd0006 0x44011400b8006 0x24007800b0d42) (w 0x6c00886c28017 0x3c004800b0daa 0xd2005c0290013 0x7a446e83c310e6))) (q (q (w 0x147419080bf1022 0x2c2bc86f90b02 0x1cc2008c009091e 0xa00ac4cf0072) (w 0x22cc3934017803e 0x1ba437c84db03d2 0x5e00b85dc803b 0x136c0f483c30e4d)) (q (w 0x17f200fc6e90df2 0x860088017802e 0x8e1df83bd09d5 0x1674409851d0211) (w 0x4c01184c5033a 0xe8c00f858707ea 0xbc40078499017e 0xf9a00fc0090116)))) (q (q (q (w 0x1b1400e85870026 0x22c1bd8379003e 0x1b6424c80210d26 0x3c00180bf002a) (w 0x19fc36680090642 0x114008c5650022 0x118401887208027 0x134400d800f0e1e)) (q (w 0x5600180110026 0x3c01b83d5025d 0x4c00d80090642 0x3e0088003002a) (w 0xaac00c867510cd 0x129c0a382870066 0x2419082e5001e 0xc00884d10036))) (q (q (w 0x12007c001002a 0x3c00486d50016 0x2e00780a8800b 0x1b0c364867b003d) (w 0x1a4409a80050036 0x16004800f0016 0x2042f9400987a2 0xc00280270017)) (q (w 0x3e00283dd0002 0xf4436280810bf9 0x3c35d80050006 0x2c04a400f8002) (w 0x185c10388790fee 0x149437586f902e2 0x15e41f58421083e 0x123c43485810af6)))))) (q (q (q (w 0x10dc001800d01b2 0x1429c849901b6 0xa005c00f0002 0x10dc25384d30096) (w 0x2e007800b000a 0x2404002400d808a 0x12008c001001f 0x6c006801107be)) (q (w 0xf74350400b8016 0x40058699000a 0x2c34c800500ca 0xf74002400b8002) (w 0x2c1908007001b 0x223c3594007891a 0x1429c800b001a 0x3a003c001000e))) (q (q (w 0x400386bb0036 0x1c35d8045001b 0x11400b400f8002 0x3c00283df000e) (w 0x7402d83f6801f 0x1b1404583770232 0x134c02480bf0012 0x10dc00187f50d76)) (q (w 0x14003800b0642 0x60228001001e 0x1400083df0019 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h100 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692193 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1496,Z2770,Z3981⟩,⟨(R Z401 u80 80),(R u37 Z1879 37),(R u121 Z2980 121),Z4098⟩,⟨(R Z773 u80 80),(R u121 Z2109 121),Z3521,(R Z773 u80 80)⟩,⟨(R u85 Z1109 85),Z2412,Z3864,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z63 65),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2815 63),Z4006⟩,⟨(R u12 Z474 12),(R u101 Z1932 101),(R u121 Z3137 121),Z4130⟩,⟨Z923,Z2170,Z3614,Z923⟩,⟨(R u85 Z1171 85),(R (R Z2487 u80 80) u108 108),(R (R Z3897 u8 8) u15 15),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1751 100),Z2900,Z4027⟩,⟨(R u27 Z528 27),(R u101 Z1987 101),Z3210,Z4149⟩,⟨Z981,(R u101 Z2310 101),Z3710,Z981⟩,⟨(R u57 Z1245 57),(R u52 Z2604 52),(R Z3916 u8 8),(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1801 100),(R u121 Z2937 121),Z4048⟩,⟨Z715,Z2051,Z3325,Z715⟩,⟨(R u85 Z1064 85),Z2367,Z3794,(R u85 Z1064 85)⟩,⟨Z1339,(R u52 Z2662 52),(R Z3961 u15 15),Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1513 32),Z2791,Z3991⟩,⟨Z406,(R u101 Z1890 101),(R u121 Z3028 121),(R Z4115 u48 48)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2140 u44 44) u58 58),Z3563,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1128,Z2421,Z3874,Z1128⟩⟩,⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1677 1) 37),Z2838,Z4010⟩,⟨Z495,(R u101 Z1936 101),Z3166,(R Z4135 u48 48)⟩,⟨Z929,(R Z2196 u59 59),Z3632,Z929⟩,⟨(R u32 Z1200 32),Z2537,(R Z3901 u8 8),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z128 65),Z1755,(R Z2910 u116 116),Z4032⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 Z1998 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4154⟩,⟨(R u92 Z1017 92),Z2325,Z3718,(R u92 Z1017 92)⟩,⟨(R u121 Z1271 121),(R Z2642 u116 116),(R Z3947 u14 14),(R u121 Z1271 121)⟩⟩,⟨⟨Z288,Z1817,(R u121 Z2941 121),Z4084⟩,⟨(R Z719 u80 80),(R u100 Z2056 100),Z3333,(R Z719 u80 80)⟩,⟨(R u85 Z1069 85),Z2371,Z3823,(R u85 Z1069 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u37 (R u21 Z2710 21) 37),(R Z3967 u15 15),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1533,Z2797,Z3997⟩,⟨(R u65 Z440 65),(R u101 Z1895 101),(R u92 Z3085 92),Z4120⟩,⟨(R u85 (R u65 Z862 65) 85),Z2148,Z3570,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),Z2464,Z3879,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1703 65) 101),(R Z2853 u127 127),Z4014⟩,⟨Z505,(R u101 Z1940 101),(R (R Z3184 u58 58) u64 64),(R Z4139 u48 48)⟩,⟨Z936,(R Z2219 u108 108),Z3651,Z936⟩,⟨Z1220,(R Z2589 u116 116),(R Z3908 u8 8),Z1220⟩⟩,⟨⟨Z141,Z1782,(R u57 Z2928 57),Z4040⟩,⟨Z645,(R u100 Z2043 100),Z3307,Z4158⟩,⟨(R u92 Z1029 92),(R (R Z2353 u14 14) u48 48),Z3742,(R u92 Z1029 92)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u52 Z2648 52),(R (R Z3952 u14 14) u48 48),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z331,(R (R u100 Z1866 100) u108 108),(R u121 Z2945 121),Z4088⟩,⟨Z761,(R u57 Z2067 57),Z3432,Z761⟩,⟨(R u21 Z1080 21),Z2375,Z3835,(R u21 Z1080 21)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u101 (R u85 Z2736 85) 101),(R (R Z3972 u15 15) u48 48),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1545,Z2804,Z4001⟩,⟨Z455,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3106 57) 63),Z4125⟩,⟨Z883,(R Z2166 u108 108),Z3577,Z883⟩,⟨(R u85 Z1167 85),(R (R Z2483 u80 80) u108 108),Z3883,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1732,Z2863,Z4023⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 Z1969 37),Z3206,Z4144⟩,⟨(R u27 Z954 27),Z2276,Z3668,(R u27 Z954 27)⟩,⟨(R Z1230 u96 96),(R Z2593 u116 116),(R Z3912 u8 8),(R Z1230 u96 96)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1797 100),(R u121 Z2932 121),Z4044⟩,⟨(R Z665 u69 69),Z2047,Z3317,Z4165⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2361,Z3756,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1317 92),(R u52 Z2654 52),(R Z3956 u14 14),(R u92 Z1317 92)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2976 121),Z4093⟩,⟨Z769,(R u121 Z2096 121),Z3443,Z769⟩,⟨(R u85 Z1105 85),(R u63 Z2394 63),Z3858,(R u85 Z1105 85)⟩,⟨(R u85 Z1481 85),Z2753,(R Z3976 u15 15),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,Z2771,Z3982⟩,⟨(R Z403 u80 80),(R u37 Z1882 37),(R u121 Z2981 121),Z4099⟩,⟨(R Z774 u80 80),Z2117,Z3524,(R Z774 u80 80)⟩,⟨(R u85 Z1110 85),Z2413,Z3866,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1659,(R u63 Z2823 63),Z4007⟩,⟨(R u12 Z475 12),(R u101 Z1933 101),(R u121 Z3138 121),Z4131⟩,⟨Z924,(R (R Z2191 u44 44) u59 59),Z3615,Z924⟩,⟨Z1182,(R u57 Z2490 57),(R Z3898 u8 8),Z1182⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1752 100),(R Z2906 u116 116),Z4029⟩,⟨Z551,(R u101 Z1995 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4150⟩,⟨(R Z983 u91 91),(R u101 Z2311 101),Z3713,(R Z983 u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2613,(R Z3942 u14 14),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R Z188 u76 76),Z1808,(R u121 Z2938 121),Z4081⟩,⟨Z716,Z2052,Z3327,Z716⟩,⟨(R u85 Z1065 85),Z2368,Z3799,(R u85 Z1065 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u52 Z2665 52),(R Z3962 u15 15),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1515 32),Z2792,Z3992⟩,⟨(R u1 Z408 1),(R u101 Z1891 101),(R u121 Z3039 121),Z4116⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2141 u44 44) u58 58),Z3564,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1133 21),Z2426,Z3875,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1678 1) 37),Z2839,Z4011⟩,⟨Z502,(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),(R Z4136 u48 48)⟩,⟨Z930,Z2215,Z3635,Z930⟩,⟨(R Z1205 u8 8),Z2541,(R Z3904 u8 8),(R Z1205 u8 8)⟩⟩,⟨⟨(R u65 Z129 65),Z1758,(R Z2911 u116 116),Z4036⟩,⟨(R u16 (R u12 Z566 12) 16),(R u101 Z2000 101),Z3301,Z4155⟩,⟨(R u92 Z1020 92),Z2329,Z3719,(R u92 Z1020 92)⟩,⟨(R u121 Z1280 121),(R Z2643 u116 116),(R Z3948 u14 14),(R u121 Z1280 121)⟩⟩,⟨⟨Z291,(R u100 Z1845 100),(R u121 Z2942 121),(R Z4085 u48 48)⟩,⟨(R Z720 u80 80),Z2057,Z3337,(R Z720 u80 80)⟩,⟨(R u85 Z1073 85),Z2372,Z3825,(R u85 Z1073 85)⟩,⟨(R u92 Z1435 92),(R u37 (R u21 Z2716 21) 37),(R Z3968 u15 15),(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1536,Z2798,Z3998⟩,⟨(R u65 Z441 65),(R u101 Z1896 101),(R u92 Z3091 92),Z4121⟩,⟨(R u85 (R u65 Z868 65) 85),Z2161,Z3572,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1158 85),Z2469,Z3880,(R u85 Z1158 85)⟩⟩,⟨⟨Z88,(R u101 (R u65 Z1704 65) 101),(R Z2856 u127 127),Z4017⟩,⟨(R Z506 u76 76),(R u101 Z1941 101),Z3200,Z4141⟩,⟨(R u27 Z941 27),(R Z2220 u108 108),Z3663,(R u27 Z941 27)⟩,⟨Z1221,(R Z2590 u116 116),(R (R Z3909 u8 8) u48 48),Z1221⟩⟩,⟨⟨(R u12 Z155 12),Z1785,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4041 u48 48)⟩,⟨Z647,(R u100 Z2044 100),(R (R Z3312 u96 96) u127 127),Z4159⟩,⟨(R u92 Z1032 92),Z2356,Z3746,(R u92 Z1032 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u52 Z2649 52),(R Z3953 u14 14),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z334,(R (R u100 Z1867 100) u116 116),(R u121 Z2973 121),Z4089⟩,⟨Z763,(R u57 Z2070 57),Z3433,Z763⟩,⟨(R u21 Z1083 21),Z2376,Z3840,(R u21 Z1083 21)⟩,⟨Z1447,(R u101 (R u85 Z2742 85) 101),(R Z3973 u15 15),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1546,Z2806,Z4002⟩,⟨Z459,(R u37 Z1910 37),(R u57 Z3111 57),Z4126⟩,⟨Z906,(R Z2167 u108 108),Z3578,Z906⟩,⟨(R u85 Z1168 85),(R (R Z2484 u80 80) u108 108),Z3885,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1735 u36 36),Z2893,Z4024⟩,⟨(R u12 Z516 12),(R u37 Z1972 37),Z3207,Z4145⟩,⟨(R u27 Z956 27),(R u37 Z2278 37),Z3670,(R u27 Z956 27)⟩,⟨Z1235,Z2594,(R Z3913 u8 8),Z1235⟩⟩,⟨⟨Z179,(R u100 Z1798 100),(R u121 Z2933 121),Z4045⟩,⟨(R Z669 u69 69),(R u100 Z2048 100),Z3318,(R Z669 u69 69)⟩,⟨(R u85 Z1060 85),Z2362,Z3763,(R u85 Z1060 85)⟩,⟨(R u92 Z1325 92),(R u52 Z2656 52),(R Z3957 u14 14),(R u92 Z1325 92)⟩⟩,⟨⟨Z392,(R u37 Z1873 37),(R u121 Z2977 121),Z4095⟩,⟨Z770,(R u121 Z2100 121),Z3495,Z770⟩,⟨(R u85 Z1106 85),(R u63 Z2399 63),Z3859,(R u85 Z1106 85)⟩,⟨(R u85 Z1484 85),Z2764,(R Z3977 u15 15),(R u85 Z1484 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1501 32),Z2776,Z3983⟩,⟨(R Z404 u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2982 121),Z4100⟩,⟨(R Z775 u80 80),Z2124,Z3525,(R Z775 u80 80)⟩,⟨(R u85 Z1111 85),Z2415,Z3868,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1666 1) 37),(R u63 Z2824 63),Z4008⟩,⟨Z491,(R u101 Z1934 101),(R u121 Z3150 121),(R Z4133 u48 48)⟩,⟨Z925,(R (R Z2193 u44 44) u59 59),Z3619,Z925⟩,⟨(R u32 Z1191 32),Z2511,(R Z3899 u8 8),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u100 Z1753 100),(R Z2907 u116 116),Z4030⟩,⟨Z556,(R u101 Z1996 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4151⟩,⟨Z989,(R u101 Z2316 101),Z3715,Z989⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2620 u59 59),(R Z3943 u14 14),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z284,Z1810,(R u121 Z2939 121),Z4082⟩,⟨Z717,(R u100 Z2054 100),Z3328,Z717⟩,⟨(R u85 Z1066 85),Z2369,Z3816,(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u52 (R Z2668 u36 36) 52),(R Z3963 u15 15),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1518,Z2793,Z3995⟩,⟨(R u65 Z434 65),(R u101 Z1892 101),Z3052,Z4117⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2142 u58 58),Z3566,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),(R Z2429 u127 127),Z3876,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1692 65) 101),Z2842,Z4012⟩,⟨Z503,(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64),(R Z4137 u48 48)⟩,⟨Z932,(R Z2217 u108 108),Z3637,Z932⟩,⟨Z1214,(R u52 Z2557 52),(R Z3905 u8 8),Z1214⟩⟩,⟨⟨(R u65 Z130 65),Z1763,(R u57 Z2924 57),Z4037⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2009,Z3302,Z4156⟩,⟨(R u92 Z1023 92),Z2335,Z3722,(R u92 Z1023 92)⟩,⟨(R Z1282 u91 91),(R Z2644 u116 116),(R Z3950 u14 14),(R Z1282 u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1848 100),(R u121 Z2943 121),(R Z4086 u48 48)⟩,⟨(R Z721 u80 80),Z2061,Z3339,(R Z721 u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2373,Z3830,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R u37 (R u21 Z2719 21) 37),(R Z3970 u15 15),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1543,Z2802,(R Z3999 u48 48)⟩,⟨(R u65 Z443 65),(R u101 Z1898 101),(R (R Z3099 u108 108) u116 116),Z4122⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2164 u108 108),Z3574,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1159 85),Z2475,Z3881,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1712,(R Z2858 u127 127),Z4020⟩,⟨(R Z509 u76 76),Z1957,Z3204,Z4142⟩,⟨(R u27 Z944 27),(R Z2221 u108 108),Z3665,(R u27 Z944 27)⟩,⟨Z1227,(R Z2591 u116 116),(R Z3910 u8 8),Z1227⟩⟩,⟨⟨Z173,(R Z1788 u36 36),(R u121 Z2930 121),Z4042⟩,⟨Z648,Z2045,(R (R Z3314 u96 96) u127 127),Z4162⟩,⟨(R Z1038 u116 116),Z2358,Z3750,(R Z1038 u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u52 Z2651 52),(R Z3954 u14 14),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z335,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2974 121),Z4090⟩,⟨Z764,(R u57 Z2074 57),Z3437,Z764⟩,⟨(R u85 Z1103 85),Z2379,Z3841,(R u85 Z1103 85)⟩,⟨(R Z1470 u31 31),(R u101 (R u85 Z2745 85) 101),(R Z3974 u15 15),(R Z1470 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1548 u96 96),(R u63 Z2811 63),Z4003⟩,⟨(R u12 Z462 12),(R u37 Z1911 37),(R u57 Z3112 57),Z4128⟩,⟨Z920,Z2168,Z3579,Z920⟩,⟨(R u85 Z1169 85),(R Z2485 u80 80),Z3886,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u100 Z1749 100),Z2894,(R Z4025 u48 48)⟩,⟨(R u12 Z521 12),(R u101 Z1985 101),Z3208,Z4146⟩,⟨Z969,(R u37 Z2287 37),Z3707,Z969⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u52 Z2600 52),(R Z3914 u8 8),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z1799 100),(R u121 Z2935 121),Z4046⟩,⟨(R Z670 u69 69),(R u100 Z2049 100),Z3321,(R Z670 u69 69)⟩,⟨(R u85 Z1061 85),Z2365,Z3769,(R u85 Z1061 85)⟩,⟨(R u92 Z1326 92),(R u52 Z2658 52),(R Z3958 u14 14),(R u92 Z1326 92)⟩⟩,⟨⟨Z395,(R u37 Z1874 37),(R u121 Z2978 121),Z4096⟩,⟨(R Z771 u80 80),(R u121 Z2102 121),Z3512,(R Z771 u80 80)⟩,⟨(R u85 Z1107 85),(R (R Z2404 u15 15) u48 48),Z3860,(R u85 Z1107 85)⟩,⟨(R u85 Z1487 85),Z2767,(R Z3978 u15 15),(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1504 32),Z2790,Z3984⟩,⟨(R Z405 u80 80),(R u101 Z1889 101),(R u121 Z3027 121),Z4114⟩,⟨Z776,(R (R Z2138 u44 44) u58 58),Z3546,Z776⟩,⟨(R u85 Z1112 85),Z2417,Z3873,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u37 (R u1 Z1672 1) 37),Z2829,Z4009⟩,⟨Z492,(R u101 Z1935 101),Z3158,(R Z4134 u48 48)⟩,⟨Z927,(R (R Z2194 u44 44) u59 59),Z3620,Z927⟩,⟨(R u32 Z1197 32),(R u121 Z2516 121),(R Z3900 u8 8),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u100 Z1754 100),(R Z2908 u116 116),Z4031⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 Z1997 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4152⟩,⟨(R Z1010 u28 28),(R u101 Z2317 101),Z3716,(R Z1010 u28 28)⟩,⟨(R u121 Z1268 121),(R Z2641 u116 116),(R Z3944 u14 14),(R u121 Z1268 121)⟩⟩,⟨⟨Z287,Z1811,(R u121 Z2940 121),Z4083⟩,⟨(R Z718 u80 80),(R u100 Z2055 100),Z3331,(R Z718 u80 80)⟩,⟨(R u85 Z1068 85),Z2370,Z3820,(R u85 Z1068 85)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u52 (R Z2672 u36 36) 52),(R Z3964 u15 15),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1532,Z2796,Z3996⟩,⟨(R u65 Z437 65),(R u101 Z1894 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4119⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2143 u44 44) u58 58),Z3569,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),(R Z2432 u127 127),Z3878,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1698 65) 101),Z2851,Z4013⟩,⟨Z504,(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64),(R Z4138 u48 48)⟩,⟨Z934,(R Z2218 u108 108),Z3645,Z934⟩,⟨Z1215,(R Z2588 u116 116),(R Z3907 u8 8),Z1215⟩⟩,⟨⟨Z139,Z1765,(R u57 Z2925 57),Z4039⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z2042 100),Z3304,Z4157⟩,⟨(R u92 Z1026 92),Z2346,Z3724,(R u92 Z1026 92)⟩,⟨Z1288,(R Z2645 u116 116),(R Z3951 u14 14),Z1288⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2944 121),Z4087⟩,⟨(R Z723 u80 80),Z2064,Z3341,(R Z723 u80 80)⟩,⟨Z1076,Z2374,Z3833,Z1076⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u37 (R u21 Z2720 21) 37),(R Z3971 u15 15),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1544,Z2803,(R Z4000 u48 48)⟩,⟨(R u65 Z446 65),(R u101 Z1901 101),Z3105,(R Z4124 u48 48)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2165 u108 108),Z3575,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1166 85),(R Z2482 u108 108),Z3882,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1729,Z2859,Z4021⟩,⟨Z512,Z1958,Z3205,Z4143⟩,⟨(R u27 Z945 27),Z2222,Z3666,(R u27 Z945 27)⟩,⟨(R Z1229 u96 96),Z2592,(R Z3911 u8 8),(R Z1229 u96 96)⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1796 100),(R u121 Z2931 121),Z4043⟩,⟨Z651,Z2046,(R (R Z3315 u96 96) u127 127),Z4163⟩,⟨(R u21 Z1050 21),Z2359,Z3752,(R u21 Z1050 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u52 Z2652 52),(R Z3955 u14 14),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z336,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2975 121),Z4092⟩,⟨Z767,(R u121 Z2093 121),Z3439,Z767⟩,⟨(R u85 Z1104 85),Z2382,Z3854,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),(R Z3975 u15 15),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u63 Z2814 63),Z4004⟩,⟨(R u12 Z463 12),(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63),Z4129⟩,⟨Z922,(R Z2169 u108 108),Z3591,Z922⟩,⟨(R u85 Z1170 85),(R (R Z2486 u80 80) u108 108),(R (R Z3896 u8 8) u14 14),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1750 100),Z2899,Z4026⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 Z1986 101),Z3209,Z4148⟩,⟨Z972,(R u101 Z2304 101),Z3708,Z972⟩,⟨(R u57 Z1242 57),(R u52 Z2601 52),(R Z3915 u8 8),(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z183 100),(R u100 Z1800 100),(R u121 Z2936 121),Z4047⟩,⟨Z707,(R u100 Z2050 100),Z3322,Z707⟩,⟨(R u85 Z1062 85),Z2366,Z3786,(R u85 Z1062 85)⟩,⟨(R u92 Z1328 92),(R u52 Z2660 52),(R Z3959 u14 14),(R u92 Z1328 92)⟩⟩,⟨⟨(R Z400 u80 80),(R u37 Z1878 37),(R u121 Z2979 121),Z4097⟩,⟨(R Z772 u80 80),(R u121 Z2106 121),Z3519,(R Z772 u80 80)⟩,⟨(R u85 Z1108 85),Z2409,Z3861,(R u85 Z1108 85)⟩,⟨(R u85 Z1488 85),Z2768,(R Z3979 u15 15),(R u85 Z1488 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
