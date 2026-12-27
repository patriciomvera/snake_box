import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2755655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455112319016) (lf 57349) (lf 57349)) (lf 128105521225897) (lf 56630687883271) (lf 7584194661)) (node (lf 1155085) (lf 35737416605713) (lf 13893165199) (lf 679987)) (node (lf 450583) (lf 105015777091751) (lf 1794139) (lf 141304291786944)) (node (lf 1351717) (lf 69823350956079) (lf 123709890961617) (lf 3285391))) (node (node (node (lf 1409392645) (lf 117659958689846) (lf 1409392645) (lf 1409392645)) (lf 1532079) (lf 5369266184) (lf 62129856897103)) (node (lf 44533509398537) (lf 97318390276241) (lf 62128917192721) (lf 974935)) (node (lf 180244) (lf 105565532881064) (lf 6510321755) (lf 3227941)) (node (lf 125905424130181) (lf 140200551833775) (lf 8634112179769926238370) (lf 126453501706256))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 6241787981) (lf 140203773452463)) (node (lf 5570207763) (lf 3691405331) (lf 14698602707) (lf 17114816699)) (node (lf 121506572230797) (lf 9224227824150620029082) (lf 69825498701915) (lf 3178813)) (node (lf 56628540203047) (lf 106115557171377) (lf 9003056068993060733092) (lf 131951865233436))) (node (node (node (lf 2751537159) (lf 139653010145376) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 8707854109071898083468) (lf 132507192107217)) (node (lf 237589) (lf 134702591025301) (lf 531472590289027094) (lf 572024230804963390)) (node (lf 106113677893777) (lf 103916399665309) (lf 123710025162959) (lf 3293521)) (node (lf 1384489) (lf 6778626117) (lf 1044962122311188646) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 127007486173319) (lf 7584194605)) (node (lf 112710479126669) (lf 62125695639569) (lf 7583965263) (lf 2007251)) (node (lf 5838921751) (lf 855785096552530086) (lf 4501428942933745877018) (lf 3187075)) (node (lf 55528894308389) (lf 8523341883) (lf 123709622460577) (lf 3187075))) (node (node (node (lf 9463472261) (lf 15772074038) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 1695949) (lf 62129856700463)) (node (lf 360314359609655304) (lf 132503030833297) (lf 132506252353741) (lf 8523800631)) (node (lf 1269787) (lf 4094124059) (lf 6241869853) (lf 3211559)) (node (lf 125906229436549) (lf 1581121) (lf 59930162274341) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 7315628109) (lf 9372026984762365821102)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 6241804309) (lf 8255152189)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 6510338127) (lf 3277119)) (node (lf 88859811120685952352403462) (lf 7121298999747529801888) (lf 61029808365639) (lf 12080021539))) (node (node (node (lf 2751537157) (lf 139653278580836) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 7449747535) (lf 8892402629997261095088)) (node (lf 1946329093) (lf 9002857885867424759956) (lf 122610110881943) (lf 140204578824383)) (node (lf 105563922071696) (lf 103915996946589) (lf 140202699579599) (lf 3162467)) (node (lf 22542538801160) (lf 6778626117) (lf 128108608659625) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 385069) (lf 1035945575395639430) (lf 132507057823949)) (node (lf 112711552966797) (lf 91882494649641645491191824) (lf 6510223437) (lf 2056371)) (node (lf 5838659591) (lf 855784546461073558) (lf 14832853147) (lf 3293443)) (node (lf 88253503491431971867082756) (lf 8523341871) (lf 9445746397716005191840) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 1695939) (lf 13503584177088541343790)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 1008921229322190992) (lf 2056315)) (node (lf 120407060603027) (lf 8254906427) (lf 6510321741) (lf 3195179)) (node (lf 1368103) (lf 4362584112) (lf 486444291670442020) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 15906513101) (lf 62129856946225)) (node (lf 14161207443) (lf 33538661720085) (lf 6174687252) (lf 8188035132)) (node (lf 4228079639) (lf 4362575917) (lf 8523604059) (lf 3293511)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 531481387455791142) (lf 12885426211))) (node (node (node (lf 2751602697) (lf 16108052592) (lf 2751602697) (lf 2751602697)) (lf 35737416622121) (lf 7449862223) (lf 1007735)) (node (lf 99516339626117) (lf 1499191) (lf 122609976533143) (lf 1153061709118423230)) (node (lf 303139) (lf 1564735) (lf 53332622934096) (lf 3342691)) (node (lf 128104447402149) (lf 125357547602052) (lf 128108541542568) (lf 17046986878)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 1417379) (lf 5436383241) (lf 1080994218401956012)) (node (lf 96216999387271) (lf 106114751783057) (lf 53331750395921) (lf 1126034062429536434)) (node (lf 100065692762246) (lf 106115288703145) (lf 14698569883) (lf 3162383)) (node (lf 95119098552453) (lf 106115691372719) (lf 1859683) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 1925339) (lf 132507192058031)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 745555) (lf 8523833435)) (node (lf 119859250946194) (lf 12819325083) (lf 6241755165) (lf 3326251)) (node (lf 30239321546759) (lf 106115691389105) (lf 134705812644005) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 13758931085) (lf 62129789829168)) (node (lf 3556941843) (lf 32988905898004) (lf 52232641372183) (lf 69826975227999)) (node (lf 34086605471758) (lf 4094009373) (lf 8523604047) (lf 3244363)) (node (lf 127005875298439) (lf 1728707) (lf 128108608413863) (lf 14362632278))) (node (node (lf 79174032212100) (lf 62125695688721) (lf 14966989007) (lf 1007699)) (node (lf 188435) (lf 531458844581576742) (lf 999917878962077846) (lf 141304358904001)) (node (lf 1351843) (lf 35738356211759) (lf 123710025212113) (lf 3342701)) (node (lf 128104984289445) (lf 6912925767) (lf 1958123) (lf 13087604776))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15771959336) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 128105521160329) (lf 12027736550504854511622) (lf 62129722662989)) (node (lf 9887797121271134789636) (lf 62126769446957) (lf 16040714383) (lf 549504032302579762)) (node (lf 712727) (lf 105015777091735) (lf 6376104027) (lf 141304291655872)) (node (lf 29140078370853) (lf 8523358271) (lf 141302345474265) (lf 3309935))) (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 745549) (lf 62129856897071)) (node (lf 360297316978098184) (lf 132503030833321) (lf 101553901350691461298487312) (lf 974903)) (node (lf 1476558856) (lf 1531963) (lf 6510321755) (lf 3309861)) (node (lf 99517413499013) (lf 864796144299327662) (lf 1876069) (lf 15771762704))) (node (node (node (lf 4764803079) (lf 15302418532) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 7315529805) (lf 131407143362735)) (node (lf 1812127763) (lf 12282405043) (lf 14430134419) (lf 16846119099)) (node (lf 103914386137229) (lf 1548349) (lf 6510338139) (lf 3244349)) (node (lf 56628540137479) (lf 141300197728433) (lf 9003074083391570215076) (lf 139648446742556))) (node (node (node (lf 73735) (lf 126459138850916) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1695823) (lf 141303419314353)) (node (lf 3556941829) (lf 134702322458773) (lf 531476438915268630) (lf 572024230268092478)) (node (lf 123705863938193) (lf 106115557138605) (lf 140202833862871) (lf 3211615)) (node (lf 26940786663461) (lf 827461) (lf 1071984270166769830) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 127008023044231) (lf 7315693645)) (node (lf 112711552868493) (lf 62126769446929) (lf 5436465169) (lf 2007219)) (node (lf 5838659603) (lf 855785096552530070) (lf 14967087323) (lf 3195139)) (node (lf 55528088969221) (lf 4228309039) (lf 141302345441441) (lf 3219847))) (node (node (node (lf 10000343173) (lf 131953610063926) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 1679555) (lf 69826438291535)) (node (lf 88520417992841) (lf 106114751733905) (lf 123709085556881) (lf 7986798679)) (node (lf 6107144219) (lf 8254890043) (lf 6510321741) (lf 3227943)) (node (lf 6641602578041397330052) (lf 35738356260913) (lf 59380406698052) (lf 10940022812))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 7315496973) (lf 9372022478413690945710)) (node (lf 10134659219) (lf 12282388627) (lf 5570600981) (lf 7315628093)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 8523620447) (lf 3350935)) (node (lf 100617059377319) (lf 9445602264933595545776) (lf 61029808136231) (lf 12080930868))) (node (node (node (lf 73733) (lf 15772467302) (lf 73733) (lf 73733)) (lf 16040452239) (lf 6375989319) (lf 9445818464107209818288)) (node (lf 3557007381) (lf 9002839869819446395028) (lf 119311441649815) (lf 140203773386943)) (node (lf 123156108116112) (lf 864795044787683500) (lf 1008928926708973774) (lf 3195235)) (node (lf 26391030841352) (lf 6778560517) (lf 132506789404841) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 483375) (lf 5436399685) (lf 132507057823917)) (node (lf 918828892453707908) (lf 106114751783081) (lf 7583965261) (lf 1859795)) (node (lf 5838921751) (lf 106115288719541) (lf 14967070931) (lf 3326211)) (node (lf 88255274378863047984037892) (lf 96114251527134608856891438) (lf 9445746397716005126304) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 1794255) (lf 13503584176538181550126)) (node (lf 7674638247921714299016) (lf 8855301943827497320616) (lf 1080978823360118928) (lf 1040507)) (node (lf 120409073885339) (lf 12819341499) (lf 6510321693) (lf 3244331)) (node (lf 30239724216359) (lf 4362567728) (lf 59380406452260) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 15772336214) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 14027432077) (lf 62129856716849)) (node (lf 14161240211) (lf 32988906012708) (lf 5503483924) (lf 7248511036)) (node (lf 4228046863) (lf 4362575901) (lf 69825364418639) (lf 3342663)) (node (lf 127004935774343) (lf 9445602263833815416992) (lf 531485236082032678) (lf 12886237248))) (node (node (node (lf 335881) (lf 17047576702) (lf 335881) (lf 335881)) (lf 62125695688745) (lf 7449731087) (lf 974931)) (node (lf 85771907383428) (lf 34638307680295) (lf 999917878962176198) (lf 1153061708313116862)) (node (lf 319523) (lf 35738356244535) (lf 6510329948) (lf 3178861)) (node (lf 101716705222823) (lf 1630279) (lf 131957033582760) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 5369282628) (lf 1067481769849749676)) (node (lf 113809185431687) (lf 132504104607919) (lf 7584096337) (lf 16443547829)) (node (lf 117657878806662) (lf 105565532897460) (lf 16846119067) (lf 3211535)) (node (lf 125905692598437) (lf 140200686117047) (lf 6913040483) (lf 117657408552976))) (node (node (node (lf 7231862348606289805445) (lf 131954281152576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 1053962173398220994) (lf 140203907735759)) (node (lf 1204243) (lf 3959857203) (lf 679955) (lf 8523833403)) (node (lf 1286173) (lf 16845889723) (lf 123709890977949) (lf 3178801)) (node (lf 56628540153895) (lf 141300197744825) (lf 9003074085041039229124) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 15906611405) (lf 62129789599792)) (node (lf 172051) (lf 103916265447589) (lf 531476438915366982) (lf 69826438225983)) (node (lf 51681207468054) (lf 95507501207548606221221916) (lf 105785658228184424664186958) (lf 3293515)) (node (lf 6715398561535624495238) (lf 1859779) (lf 131407143297191) (lf 15033172003))) (node (node (lf 92368171745412) (lf 35737416605737) (lf 16040730831) (lf 1007667)) (node (lf 3691175955) (lf 531458844581576726) (lf 999917328870719638) (lf 141304358772929)) (node (lf 1368227) (lf 4362592311) (lf 123710025179345) (lf 3162479)) (node (lf 101716168319113) (lf 5839052807) (lf 1925347) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 127008023109831) (lf 62129722662957)) (node (lf 86321394720901) (lf 35737416572945) (lf 1712209) (lf 2056437)) (node (lf 3691175943) (lf 101717107859607) (lf 6376087635) (lf 141303352131776)) (node (lf 55528357437477) (lf 4228341815) (lf 123709890961569) (lf 3342703))) (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 745551) (lf 69826572574799)) (node (lf 360314359609671692) (lf 106114751766673) (lf 132506252353743) (lf 8523800679)) (node (lf 180232) (lf 4228358203) (lf 761947) (lf 3326245)) (node (lf 125906229502117) (lf 1144019871287689390) (lf 59930162520101) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 6241755205) (lf 140203773255855)) (node (lf 3422740499) (lf 12550840499) (lf 14698569875) (lf 1144052309766652090)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 69825498701911) (lf 3277117)) (node (lf 88858040197222780681601030) (lf 106115288670369) (lf 9003074085041038983332) (lf 11274616867))) (node (node (node (lf 2751537159) (lf 15772450916) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 5436465223) (lf 9445818464107210014928)) (node (lf 172037) (lf 6936804533563976614036) (lf 119311441748167) (lf 572022031244836926)) (node (lf 123708011454621) (lf 106115557138589) (lf 140202833862863) (lf 3318163)) (node (lf 26940786663433) (lf 565253) (lf 1071983720075411622) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 963883583311200390) (lf 7315693613)) (node (lf 112710479093893) (lf 91880723694654925561987088) (lf 62128917192783) (lf 2056419)) (node (lf 47832446984211) (lf 828762948696850582) (lf 14832853203) (lf 3227907)) (node (lf 55528894341157) (lf 69823216672815) (lf 9445746397716005191888) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 1794253) (lf 69826438291503)) (node (lf 97317584773257) (lf 132504104607913) (lf 132505178579089) (lf 7986798647)) (node (lf 10404369013426366930962) (lf 4228341811) (lf 794717) (lf 3309863)) (node (lf 8412526037914533249156) (lf 35738289143856) (lf 59380406698020) (lf 92369446043676))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 14027432133) (lf 1974385)) (node (lf 14161191059) (lf 12550824083) (lf 6241689621) (lf 8188166236)) (node (lf 8117414155484147122316) (lf 35738221977645) (lf 69825364451415) (lf 3211591)) (node (lf 127005338443943) (lf 9445602264933595545760) (lf 531485236082262086) (lf 12214255651))) (node (node (node (lf 2751602697) (lf 131956831289446) (lf 2751602697) (lf 2751602697)) (lf 8781505959783715618958) (lf 7449731143) (lf 9445818464106941382832)) (node (lf 3556941829) (lf 9002857884217955877012) (lf 122609976631495) (lf 1153061709118554334)) (node (lf 123158188531868) (lf 864795044787617948) (lf 1843297) (lf 3228003)) (node (lf 26391030824968) (lf 125907840311429) (lf 132506789388457) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 1342104577880981538) (lf 4765294601) (lf 132507057627309)) (node (lf 5301739535) (lf 97318524493969) (lf 5436448785) (lf 1859763)) (node (lf 118209782145171) (lf 101717107974313) (lf 16846151899) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 106115691405495) (lf 9445746397715736690848) (lf 100065222246416))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 1925327) (lf 140203907735783)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 1728595) (lf 1007707)) (node (lf 119857237680274) (lf 12685107355) (lf 761933) (lf 3260715)) (node (lf 25841275035655) (lf 106115691421873) (lf 130307497681061) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 14832738501) (lf 62129722499121)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 6174572564) (lf 2089087)) (node (lf 6375530511) (lf 4094074925) (lf 6376054863) (lf 3162443)) (node (lf 100617059360903) (lf 1614019) (lf 131407277777095) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 139654083887216) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 4058707078566841466894) (lf 974899)) (node (lf 98966046916740) (lf 34638307581975) (lf 999917878962176150) (lf 1148555359906676926)) (node (lf 417827) (lf 4362592315) (lf 6510329936) (lf 3244397)) (node (lf 128104984289447) (lf 5839118407) (lf 131957033566376) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 4698177544) (lf 1957999)) (node (lf 113811198713999) (lf 132503030849681) (lf 6510223377) (lf 1040503)) (node (lf 1543675913) (lf 101717040857256) (lf 9224371956933029675162) (lf 3293467)) (node (lf 99517145063557) (lf 140200686117039) (lf 1594330349893869602) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 1679437) (lf 140203907735727)) (node (lf 1543675923) (lf 3557187603) (lf 6107619411) (lf 8255135803)) (node (lf 33537050976269) (lf 12550824091) (lf 123709890863261) (lf 3211569)) (node (lf 56627600613383) (lf 106115691323553) (lf 9003074085041039229092) (lf 126454307012636))) (node (node (node (lf 7305658333200028598407) (lf 15772418144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 14832738445) (lf 62129655382064)) (node (lf 3556941843) (lf 103916265447573) (lf 423386199232135190) (lf 572024230805094494)) (node (lf 51681207468046) (lf 106115557187765) (lf 123710025195735) (lf 3342667)) (node (lf 8486285992611741450374) (lf 1613893) (lf 1071984270166999238) (lf 15033720928))) (node (node (lf 92368641532038) (lf 26941055115281) (lf 14966972615) (lf 811091)) (node (lf 5838659603) (lf 531454995955236886) (lf 1777878) (lf 141303419248833)) (node (lf 1466531) (lf 69823350956087) (lf 141302345490649) (lf 3211631)) (node (lf 128105521160357) (lf 6912794631) (lf 2056427) (lf 123156577386536))))) (node (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 118211393151111) (lf 7584194637)) (node (lf 95118293082253) (lf 62126769446953) (lf 6510223439) (lf 2007267)) (node (lf 5838659591) (lf 105015642742935) (lf 8255168603) (lf 3162371)) (node (lf 29139809902597) (lf 69823216705591) (lf 141302345441489) (lf 3252619))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 181425459019852) (lf 69826572574767)) (node (lf 360314359609671688) (lf 132504104607917) (lf 123709085573265) (lf 8523800663)) (node (lf 163848) (lf 4094124083) (lf 6241869853) (lf 3162407)) (node (lf 125905692565637) (lf 1144019321196298414) (lf 55531981545509) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 7315497029) (lf 8855513644349823500462)) (node (lf 5570224147) (lf 12148170899) (lf 981902380672499858) (lf 8255283293)) (node (lf 8117288054694580748428) (lf 4362575931) (lf 69825498701903) (lf 3309885)) (node (lf 88859811084653856798556166) (lf 141300197695665) (lf 1892455) (lf 11275624488))) (node (node (node (lf 1140924421) (lf 131956697071716) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 6376005711) (lf 9445818464107210014896)) (node (lf 434197) (lf 9002857885867424759972) (lf 122610110881991) (lf 141304358756543)) (node (lf 123708011454609) (lf 106115557073053) (lf 140202699612375) (lf 3342687)) (node (lf 26391030841380) (lf 6778560517) (lf 132506789404901) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1035941177349128326) (lf 13429734148748914294828)) (node (lf 112711552835717) (lf 91882494582086001678942224) (lf 53331750412305) (lf 2056403)) (node (lf 3691175943) (lf 855785096552431766) (lf 16846135515) (lf 3252619)) (node (lf 55528894275589) (lf 8523341879) (lf 8302034753247350751392) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 1925325) (lf 13503521126143398363182)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 132506252353681) (lf 7986667575)) (node (lf 102814874558611) (lf 4228341787) (lf 6510321693) (lf 3162411)) (node (lf 8412526040113556504708) (lf 4362584124) (lf 55531914428452) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 14832771277) (lf 62129856946257)) (node (lf 10403111059) (lf 1482805) (lf 6174687300) (lf 8188166204)) (node (lf 8117414157133615890572) (lf 4362575925) (lf 6376087639) (lf 3227975)) (node (lf 100616656707719) (lf 9445602264933595480224) (lf 531485236082262054) (lf 12215148598))) (node (node (node (lf 139273) (lf 139653412798566) (lf 139273) (lf 139273)) (lf 1450033) (lf 5302181903) (lf 9445818463007429755056)) (node (lf 99516339626131) (lf 9002857885867424645268) (lf 118211661586583) (lf 1153061709118554302)) (node (lf 1335331) (lf 851282596235411612) (lf 53332690051153) (lf 3309923)) (node (lf 97318121824421) (lf 112163408068740) (lf 131957033582820) (lf 17046683683)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 5436399625) (lf 130307497500845)) (node (lf 9961593105863934074886) (lf 132503030849705) (lf 62128917192781) (lf 1728691)) (node (lf 118209782145159) (lf 106115288719529) (lf 14967070875) (lf 3178765)) (node (lf 99517413531813) (lf 140200686117051) (lf 9445746396616225063072) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 1794243) (lf 132507192058063)) (node (lf 7674638256168252850312) (lf 1466419) (lf 712787) (lf 1007675)) (node (lf 119859250954395) (lf 16845873339) (lf 761885) (lf 3309867)) (node (lf 56628003282983) (lf 141300197744829) (lf 130307766132901) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 15906480325) (lf 62129789829200)) (node (lf 1220629) (lf 29140413874196) (lf 1761367) (lf 69827243663455)) (node (lf 6375858199) (lf 4094074909) (lf 8523604055) (lf 3195211)) (node (lf 127005875364007) (lf 1630403) (lf 131407277777063) (lf 1597603))) (node (node (lf 92918464454789) (lf 62126769446959) (lf 14027448519) (lf 1007715)) (node (lf 1237015) (lf 279253416822489110) (lf 972895731106496662) (lf 141304358904033)) (node (lf 811043) (lf 69823350956091) (lf 6510313552) (lf 3309933)) (node (lf 101716705222821) (lf 6912860231) (lf 1941739) (lf 105564391079976)))) (node (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 5369282568) (lf 69826572574823)) (node (lf 113261375774854) (lf 106114751766697) (lf 7583965201) (lf 974951)) (node (lf 1476558856) (lf 105565532897448) (lf 1810525) (lf 3178789)) (node (lf 125906229469349) (lf 140200551866551) (lf 15504023779) (lf 125353990062096))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 5436448837) (lf 140203773452495)) (node (lf 1812111379) (lf 3959873587) (lf 5839151123) (lf 17114816731)) (node (lf 86322065875085) (lf 16845856923) (lf 1826911) (lf 3309873)) (node (lf 30239724199943) (lf 141300197744817) (lf 8707908163813707907236) (lf 15771861020))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 15906480269) (lf 141303419363565)) (node (lf 3557007381) (lf 101716973625493) (lf 531476438915366934) (lf 572024230805094462)) (node (lf 51681207435278) (lf 106115557187741) (lf 140202833862875) (lf 3211601)) (node (lf 8486322024707295297670) (lf 630853) (lf 1071984270166999206) (lf 15301640227))) (node (node (lf 92368641532036) (lf 62125695672361) (lf 16040714439) (lf 811059)) (node (lf 188423) (lf 531458844581478422) (lf 1835225) (lf 141304291786976)) (node (lf 1859747) (lf 4362592303) (lf 141302345490641) (lf 3244399)) (node (lf 101716705222793) (lf 56630687948871) (lf 1941613) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136a43bc37b075d 0x39c090487987f2 0xb9434582ee90f7 0x3c40d1836905cb) (w 0x21f6161830a85df 0x21fe078819d05c9 0xe3c440c6b30dc1 0x137a442c6a91107)) (q (w 0x19e42674887896e 0xf8c2d948898d9a 0xe74114488b8c02 0x19e43704397872e) (w 0x19cc26e488d8ce6 0x39c16a44dd89c6 0x13ca447c2b909c7 0x19fc17e48918ad2))) (q (q (w 0x152c44248938ba2 0x225e2988572912b 0x16fe2df86870b89 0x1b7a2e2c6950bbd) (w 0x1a3c37648998c3e 0x53c19a81389137 0x19ec17d489d828e 0x19d434084de913f)) (q (w 0x228e15c82fa9143 0x12dc26848a58226 0x22a635986d0914f 0x22ae357811309c1) (w 0x37c16a48ad896e 0x22c62cd85cc915f 0x16ba459c78b0ead 0x1acc36e48b58cfa)))) (q (q (q (w 0x22e615c82d6916f 0x136c45dc6790db9 0x22fe29784d4917b 0x8a2460c6b30dbd) (w 0x5e40cb819f10ca 0x23161be86e09187 0x8a2463c69d0dbd 0x6c45c48c9853e)) (q (w 0xab41e948cb803a 0x233e1b883b0919b 0x1d6a468c69d0dc1 0x85421387370eca) (w 0x23560e7830c91a7 0x22f246bc2c705d1 0xc2a237c46f08e6 0x1c5439c447386e2))) (q (q (w 0x1a2427b4739842a 0x23661cd83cc917b 0xec246dc2390451 0x7442f148dd86fa) (w 0x23860e5830e91bf 0x16ba471c39f0451 0x1ae437048e58b36 0x23a634b830c91cf)) (q (w 0x852475c68109a5 0x187c37247378e6e 0x23be37e866c91db 0x4c626281310a39) (w 0x1f3a262c2ad07a1 0x23c60bd817d061a 0x23ce29983570da1 0x23d6354837d05f1))))) (q (q (q (q (w 0x1a6247bc28b0765 0x22cc3be48f98d86 0x23ee31788b3884e 0x1c3247ec3830761) (w 0xc39988ff8f0e 0x170412186189203 0x90c10749038b76 0x1d62121c619047e)) (q (w 0x23fe213800311fe 0xb4a482c5ff0d9d 0x19dc2d649078572 0x242e15c82f89213) (w 0x15d2486c1890b5d 0x1c54389490f8a96 0x1c5616380d48e27 0x133c488c67d0b55))) (q (q (w 0x245616486989227 0x235a361c4c10d86 0x6240f348d781de 0x24661648228922f) (w 0x134a48dc6b30d99 0xe541e6491d8cfa 0x24861f18834923f 0x20aa26dc6af09b5)) (q (w 0x136a491c8250c02 0xd3c16a44db896e 0x249e24d8576924b 0x199c23b86150875) (w 0x1992494c3d70cda 0x2292495c66d047e 0x24ac30d48a58d5e 0x1b04114492d8cca)))) (q (q (q (w 0x24c61a783b2925f 0x492499c6090d9d 0x35c0a649358206 0x24e607b8124926f) (w 0x133a49dc4a10ae9 0x3843d7493d87c6 0x25062428576927f 0x16f44a1c5ff0d99)) (q (w 0x1c3c3868002928b 0x98c12d83ca8e1b 0xb5c34084d08e1f 0x19b4228861a928f) (w 0x1b4092461b8cce 0x23e626088f89293 0x204a4a5c0730839 0xd3c368494d87c6))) (q (q (w 0x254639c8784929f 0x4824a9c5ff0cd1 0xf8c412495581ee 0x256622386cc92af) (w 0xc2a4adc26f0761 0x25760bd81d71232 0xb9a4afc0d709a9 0xcec34c49618586)) (q (w 0x8a44ae82c912c7 0x205a4b2c1d702f6 0x73411449678586 0x25ae1b886de92d3) (w 0x25b6039849b083d 0x8524b7c0e71171 0x12742bb49019202 0x25ce33d82d492e3)))))) (q (q (q (q (q (w 0x25d64a7834f01ce 0x25ca4bbc7f70fe6 0x106a4a7c94f069e 0x1ccc10a49738936) (w 0x25e633f82f88e67 0x1b324bdc3710de9 0x16aa4bec4d10cf2 0x1d64213497f8cee)) (q (w 0x26061ae82288eb3 0x260e1b483610451 0x1b424c2c8390f66 0x262626789878cf2) (w 0x49a4c5c3e30835 0x185c2de498d80be 0x264647582d6931f 0x1ea4c9c0e10f81))) (q (q (w 0x9041744995805a 0x266607382d6932f 0x24fa4cdc10110f5 0x1bc3c8493f81ce) (w 0xf74269499d80e6 0x1aa408082fe933f 0x268e33d86e09343 0x1c1e38487070005)) (q (w 0x1342384c38f1341 0xd0c1e449a18a5e 0x15ca4d3c26f134b 0xe6c37749a98a5e) (w 0x24be2fe892e9357 0x26b60b881751331 0x4924d7c06d0f35 0x35c09049b1820a)))) (q (q (q (w 0xbfc33a82f69367 0x254217fc37105ef 0x1b8412c862f06ee 0xae417e49518dba) (w 0x26de02f8124936b 0x26e6270868105f9 0x26ee123833706d9 0x49a4dec6010d99)) (q (w 0x6240f449bf81c6 0x270e33d86d09383 0x1cc4e049c585aa 0x20740e887f6938f) (w 0x231635488c49393 0x1a624e5c51f0d99 0x1b3a19ec33f067a 0xdaa4e6c60906aa))) (q (q (w 0xe7c37a4335866a 0x5ec11086c103b6 0x26061b1898086d7 0x273e2e084570b79) (w 0x1b824e8c3530765 0x1b424e9c5570706 0x275e1ab89d58a6e 0x276616b867f0b59)) (q (w 0x276e33684510ccd 0x7aa4eec265013d 0xa644c049df80e6 0x1ec24f0c3d1079a) (w 0xa941cb49e381c2 0x1b724f2c3cd07a6 0x14dc26849e78c3e 0x85c10d83a493d3))))) (q (q (q (q (w 0x27b6320822893d7 0xf34130823b0569 0xccc1b649ef87a2 0x13042ae84f293e3) (w 0x45426184f693e7 0x27de0b2814e93eb 0xe6c4fcc5630de1 0xd7c1b3822893f7)) (q (w 0x27fe1ee85c293fb 0x173a500c92109a5 0x1acc4ea4a038b36 0x28160b283d293ab) (w 0x281e02c805b0619 0x1922504c18105c9 0x18b44694a0b88fe 0x167c2ef4a0d8c56))) (q (q (w 0x284630f85ce941f 0xf441e9839913f9 0x8a44fe891e9427 0x247e50982a70536) (w 0x165250ac6770b99 0x165a50bc4a50ac2 0x164250cc4a90a7a 0x1b3a50dc55d0a76)) (q (w 0xfcc2f24a1d8c02 0x28862428596943f 0xe6c37785d70611 0x289630085b29447) (w 0x1082513c4190b65 0x96c1e84a29893e 0xe6415382289457 0x28b61e683d3072a)))) (q (q (q (w 0x8a2517c1d70611 0x1a744404a31872a 0xc2251ac5571467 0xb41724a378736) (w 0x35c5044a398056 0x27ee37d89fa9413 0x98c183805703b5 0x23b634e88ec9477)) (q (w 0xb9251ec3f909c1 0x97446d4a3f81ae 0x290602885e091b7 0x221a521c3f3083d) (w 0x14fc5194a458d42 0x292630f88b6948f 0x1702525c5e50be5 0xe9c1e44a4d805e))) (q (q (w 0x29162ab8a44874f 0x293e2f2868d0ddd 0x2946343869505cd 0x294e343869505d5) (w 0x13e2389c7130005 0x179c2f04a558ac6 0x1c42104a578b3e 0x296e14d898094b3)) (q (w 0xc2252ec49f0cb9 0xc32515c3991456 0xe644c04a5f83b2 0x238a530c3d307a2) (w 0x6a417548e38742 0x99c1844a638d36 0x21f4131830c94cb 0x265c1754a678586))))))) (q (q (q (q (q (q (w 0x29a62b184f4932f 0x1e92535c61f0cb1 0x1a62536c287050a 0xd4c4544a6f866e) (w 0x12bc05c4a718a6e 0x29d6018814e94e7 0x274a53bc59b0ba1 0x21f24e9c6a70d66)) (q (w 0x24bc3774a798736 0x3400280f294f7 0x85c110836e94fb 0x29fe34886ee86df) (w 0x16f2540c59f0bb9 0xa2441d4a83847e 0xd4c3d84a858f2e 0x1bc431e892e950f))) (q (q (w 0xdc43784a898de6 0x2a2e33d86b105f6 0x28b65308a5b1459 0x296e1b182a707a5) (w 0x2772530c68d0b85 0x5ec51d405380a6 0x1b162fe86c493bb 0x191a325c5f90c95)) (q (w 0xf5c20746478bf2 0x16861ed85a0881f 0x131a206c3d70819 0xf541f744c787b2) (w 0xfc61ea83f087df 0x77a0edc17b03b5 0x5ec0ee41df82f6 0x10461eb841083bb)))) (q (q (q (w 0x1862324c5f90c91 0x5e40d546198bee 0x6b60bc81ac8357 0x29e20d7c179035d) (w 0x5e446d4a3b8626 0x282e2fc8a0a91b7 0x7220e2c1730389 0x5cc0e341c982e6)) (q (w 0x6460b88190838f 0x6520c9c1710325 0x1f4c4c2419582e2 0x21e63558878930b) (w 0x24a253cc6a51131 0x17dc1214929843a 0x11be2a9846e8487 0x28f2545c6711515))) (q (q (w 0x1c4400146ab8d56 0xe38580028e23 0x852385c72f0429 0x1cd410a472f8e62) (w 0x1cc63aa8426842b 0x109a39ac757084d 0x1d7421347558eb6 0x1d5e3b6859c884f)) (q (w 0x16723adc7710b39 0x1dbc2ce475d8ed6 0x16763b4859c8ed7 0x1c9a38cc7890e31) (w 0x1e243bd47278f12 0x1c2e3c4870a8ed3 0x1672398c7890e61 0x1e2c001459d8f12))))) (q (q (q (q (w 0x1cbe3c5872e8007 0x1d7239ac78b0e69 0x1e1c390475d8f16 0x1cae3c3872a8e43) (w 0x1d5a3a7c7870e9d 0x1e0410a47578f0e 0x1c763b2871c842b 0x1d823a8c7650ea1)) (q (w 0x1d9438847618eca 0x1d563b287548e23 0x5a392c74b0e49 0x10c400b474b908e) (w 0xf661ec80168863 0x5a1eac3d5002d 0xf5c00b47658faa 0xf6e1ed801687af))) (q (q (w 0x5a215c42b002d 0x1fe400b4437886e 0x1dbe42180168edb 0x5a3b8c82f002d) (w 0x212400b477b9096 0x1e1e41f80168f03 0x5a3c4c81f002d 0x210400b478b908a)) (q (w 0x1fe640680168fab 0x5a3ccc799002d 0x5421d40178f6a 0x1ed63eb843a802b) (w 0x10ea005c00b0875 0x1fa43da40118022 0x1d2e3f4874a8877 0x1d922d0c17f0b41)))) (q (q (q (w 0x5fc1ed476582de 0x1d6e0bb875a87b7 0x16723b5c1770ed5 0x5dc3ae459d82ee) (w 0x1d5e0bb87568ebb 0x1dba3b6c7c70ed9 0x1f4c3b8476f8fc2 0x1dee3f8877a8ee3)) (q (w 0x1e1a3c0c7ed0f01 0x1f3c3c447878fb2 0x1e2e3f2878a8f13 0x1fe23dac7dd0fa9) (w 0x1e3c3cc47d58f96 0x5e3d580168f1f 0x11ba3ccc95d061d 0x19fc16b446f8d4e))) (q (q (w 0x1fe60c489d88faf 0x203636985ff0b85 0x240240fc1890b65 0xbea417c2bd0576) (w 0x178241fc37b0226 0x12a4332484183a2 0xae416a48438c22 0x67c16382ea908b)) (q (w 0x2126471830a908f 0x2972425c383075d 0x18d4333495d8c02 0xfec38649d98bd6) (w 0xfee26f84dd097e 0x28f640c861f1029 0xec2546c3e310d1 0xe7c46d4a8f8516)))))) (q (q (q (q (q (w 0x1714106820b0612 0x2a460e886350bd6 0x2a4e31a85eb0b89 0x177a54ac35310ed) (w 0x2a6631a8a9783a2 0xb4a54dc06d03d9 0xa945184a9d8312 0x28c61e983cd0532)) (q (w 0xeca54fc4850171 0xd41734aa18686 0x16b433b86cc9547 0x12ec25c88fe954b) (w 0x2aa607084d4954f 0x49a555c49b0841 0x125c2bb4aad81c2 0xb940c085ae955f))) (q (q (w 0x135426780d70cfa 0x2ace47582d49563 0x2ad60db81bd1201 0x8a255bc61d0cb1) (w 0x2e255cc2a50532 0x3ec3864abb80be 0x2afe2a58572957b 0xbea560c3710791)) (q (w 0x4040904ac38202 0x239e2a088e6958b 0x2b1e2468497084d 0xbda564c6b90db9) (w 0x15045644acb83ca 0x1ce2564c653158e 0x194c56386df0d76 0x6ec5014acd91ce)))) (q (q (q (w 0x2b462a18572959f 0x2b4e09282f503d5 0x240256ac5f50bbd 0x2aec0924901857e) (w 0x2b5e14388fc9577 0x79a56cc2870765 0x48256dc17302e2 0x2b7e0808add81c2)) (q (w 0x12e42684ae18f86 0x36c082871295c7 0x2b96093812501ca 0x2b9e07d80db0241) (w 0x2b9403480610e25 0xb0417d4ae595ce 0x3fc3894ae781f6 0x49c09280e501b6))) (q (q (w 0x36c07c812095d3 0x184576c71315d7 0x2b42574cae900d2 0x2bbe5638ad18a42) (w 0x2bba578c521099d 0x9c26a4ae995d2 0x2bd6189896095e7 0x2aba57bc68105f5)) (q (w 0x2bb45634aaf8a56 0x4040924aed95a2 0x2bee1bd83b095f3 0x15da57ec1bb0ba1) (w 0x543b84aff891a 0xbe2580c00b0022 0xf8c2104b038cf6 0x195a583c073160b))))) (q (q (q (q (w 0xc4c1854b098bfe 0x2c361c486e09617 0x184587c0ff0249 0x5dc2d687de9623) (w 0x41455e4b1382e2 0x2c560398124957b 0x2b3436e83310e71 0x152c2ba86531592)) (q (w 0x2b2c0924ac98d3a 0x2b362a586dc9597 0x16aa58bc1170ef5 0x14b42bb4b198c02) (w 0x19545898ac89637 0x2b2613f8273121e 0xd6a589c6b31439 0x1ce45634b1d8e82))) (q (q (w 0x1b342bb86b50656 0xcae300852d0da6 0x1bfa58fc8250f9a 0x2c861e983c90736) (w 0x2c8e300852d1549 0x1adc2bb86550d99 0x36c38687330a5a 0x494090806900c2)) (q (w 0x2bb2592c27f04e6 0x14b459185770316 0x3dc51d886901fe 0x9cc13f8b1f164a) (w 0x5c459187de95db 0x2b265648aed163f 0x15d2576caef0aed 0x109c5638aef8a92)))) (q (q (q (w 0x2b94576852b0a42 0xcaa563cac9163e 0x9fc56388350fa2 0x2c72195c28704e6) (w 0xe6c37a4ac78e62 0x15dc56d8ae89593 0xec2195c32b0a5a 0x1adc3684adb86fe)) (q (w 0x1b7a576c34b15d3 0x1b92592c25104a6 0x49a593c25104a6 0x1cd43af4b2981ae) (w 0xbb4161831e9657 0x1140f44b2d85ca 0x2c92597c061024a 0x2c0e128824f1606))) (q (q (w 0x2cc6148870b0e75 0x2cce15f838705f1 0x2cd6161831305d1 0x2cde09281e505f9) (w 0x2a2259cc07315f1 0xc4c1cd83cb06c6 0x93c17b4b3b8df2 0xc9c3414b3d84a2)) (q (w 0x5cc0b881e8967f 0x2d0e11786d29683 0xfa44894b458c1a 0x1cc5a04b478c16) (w 0x2ba61a38ae89683 0x2d262338ad111a5 0x1b3430585430e69 0xa44598873d0d6e)))))))) (q (q (q (q (q (q (q (w 0xa462bb8467168a 0x3e407f818b0e19 0x1d64039812503d2 0x2d2e2bb84670a86) (w 0x2d36305843f1225 0x2d34148824f1695 0x2d22148cb410aee 0x2d045748577169a)) (q (w 0x12745a2829104e2 0xa462b9832b0aee 0x280a5a2c0470ba1 0x49a5a4c253049e) (w 0x16b25a5c06901ca 0xfa45534b4f8b36 0x17325a8c4d109aa 0x49a5a9c46b08e2))) (q (q (w 0x1145a24b5580e6 0x2d5e31a866c968b 0x7a25acc59b0b55 0xe6c1e54b5b80e6) (w 0xbd617a81e896bb 0x2d7e1bb86bb11a1 0x2d125b0c6350de5 0x29da5b1c69f0b36)) (q (w 0xd0c1d74a778d3e 0x2d9e039841e96cb 0x151c2ba84690db9 0x2dae11786ce96d3) (w 0xddc1d74b6d8c1a 0x25fe4bf86ce96df 0xf52585c2c31615 0x1b2c2d94b718072)))) (q (q (q (w 0xd1c1ba83ae96e7 0x2dde24e842096eb 0x2426306890916d9 0x1a0a148c52d0521) (w 0x1844d84b6d8992 0x2dee07b8b1496f3 0x13425bec02303d1 0x2cba5bfc0db018e)) (q (w 0x1ccc3888721032a 0x2dfc597cae90e6e 0x2dfe5a587df059e 0x2dfc09080db165d) (w 0x9ec13887df059e 0x152c4344b2f9696 0x54008876e96ff 0x2cec5bf4b818016))) (q (q (w 0x14fc41a87e1104a 0x2e0e30786cc96ff 0x133a5a1c2311685 0x2cdc2138681087e) (w 0x1a8c572810115a2 0x15cc2bb846716fe 0x2cbc43387df04de 0xa4619582910a5a)) (q (w 0x28ca195c69f1405 0x6c40f54ae58a96 0x2cde0c081ec965f 0x4825b8c17916e1) (w 0x20e45804b7f82ae 0x133c0228aa69603 0x2d34243812503d6 0x5c409380e50842))))) (q (q (q (q (w 0x2e1603983e303da 0x18ba5c3c6b10de9 0xa445c24b898efe 0x1aec36f42918a5a) (w 0x2e2e08082fc970b 0x22224b5c61d12d5 0x23fa5c6c43f0886 0x2d2c5688b1115d6)) (q (w 0x15dc2b98467171a 0x183a47fc7df0a5a 0x8dc5c7c7550eee 0x15dc45486cd171a) (w 0x1e143174b918a5a 0xa4614888fe9727 0x1bd447fc9dd09f5 0x2e5e2ff866e972b))) (q (q (w 0x1b425ccc52d0ae5 0xd1c5b74b9b8d6a 0x9c413d873696df 0x2e7e1c083b0973b) (w 0x2e8631c81d70bbd 0x2a22567c6a3159d 0x1be41cd8b3b054e 0x2c00887869677)) (q (w 0x2afa5d1c853002a 0x1a3437a4ba58a5a 0x2ea60d881e8974f 0x1b8a5d5c4b9099d) (w 0x2312371c6e50ce2 0x2a22372c2fb0cf6 0x29ea5d6c6f9072e 0x1be4153829b072e)))) (q (q (q (w 0x2ebe1f3841c94f7 0x2d25d8c1bb03d1 0x119c2b94bb3810a 0x2bac5a5870c976b) (w 0x15043aa4b119622 0x15043ac4bb78a8e 0x12e45784bb98a8e 0x2eee35486de95e3)) (q (w 0x2bf25dec3f31295 0x24e41864afd8d5a 0x2f063198658977f 0x15da5e1c6010cb9) (w 0xa6c11444998932 0x12742ba4bc5854e 0x17f43768872978f 0x5f40bc82e69793))) (q (q (w 0x2f262fc8bc89797 0x13ea5e6c69105d5 0x2f4607b8bcf87e6 0x2f4e27d86930bc1) (w 0x2ac655883431311 0x14b45eac6011225 0x2f6615883d297af 0x1eae3d583651795)) (q (w 0x21c400a80110f01 0x1b9635486e497b7 0x1b925eec3510765 0x17ec2d046e586fa) (w 0x2a8e55182e88b43 0xbb25efc2690c8d 0x130c1ec4be181e2 0x24b631d892c97c7)))))) (q (q (q (q (q (w 0x1bba5f2c089029d 0x3843db4be78c7a 0x2fae3a9840297d3 0x15d25bbc06f16ed) (w 0x20925f6c41b08d6 0x2fb25f7c7ff062a 0x9d456d4bed890e 0x2b6e07089e884eb)) (q (w 0x2cf41d84bf18972 0x5cc0ba82fc967b 0x2d241d841758202 0xf8430585aa97e7) (w 0x2fde390819097eb 0x2fe6080837b05f5 0x100a5fdc48715dd 0x2ff6210841b00c6))) (q (q (w 0x15da5a9cb530ae9 0x70c17e4bb5976a 0x1cdc3998711157a 0x11a423285cc97ff) (w 0x1dc25a9cb531803 0x49a601c07500ee 0xdfc5f94c058832 0x2dc01480b497e7)) (q (w 0xd4414083b28053 0x301e0e583088503 0x13ca604c3e31561 0x8d40c84c0b8ace) (w 0x2a662f58a98981b 0x303e080837b05ed 0x30461f580e509a9 0x173a5ffc6ad17fd)))) (q (q (q (w 0x1ac433b86f50c3a 0x1b3a609c69f0da2 0x13c42064c15869e 0x4e260bc05908fa) (w 0x3442634c19819e 0x30761be83ae9837 0x1962524c6a51491 0x18044bf4c1f8c02)) (q (w 0x29ea611c3e31843 0xf8c20e4a7b8c6a 0x29060278a40984b 0x15d2610c34f1841) (w 0x12842bb4c278936 0x30ae1fb85cc9853 0x1a6c1744c2d8c42 0x30c61f985dc985f))) (q (q (w 0x22a2619c54b184d 0x6942de4c358686 0x14b44544c378c26 0x30ee2cf85bc9873) (w 0x299261ec6a71101 0x3bc3b64a6584d2 0x2aa61f18aa8987f 0x1c4a620c05703b9)) (q (w 0x109c1fd80fd020e 0x11bc23a40fd8eb2 0x11be35289e6820f 0x64423ac7210eb1) (w 0x1bc4532892e93cf 0x16ba621c8e30de6 0x1bc5144c4587c6 0x31261ca88da988f))))) (q (q (q (q (w 0x2582625c25b03b9 0x14dc5544c499892 0x31360788a629553 0x1352488c91109a5) (w 0x3c461f4c4f87c6 0xd445a183b2987f 0x231e35988c698a3 0xbec57381c11201)) (q (w 0x1414268490185ee 0xdc446045058a06 0xc644664c538c3a 0x315606f8120919b) (w 0x1a0a45fc0e1117d 0x18f43794c578572 0x316e257859298b3 0x227262ec6350dd9))) (q (q (w 0x1594379408d811a 0x211a630c63b18bf 0xdc417d48478d36 0xd5c16a4c638202) (w 0xae45614c6581be 0x31a615189da98cf 0xce619f83390de1 0xcfe354838f18cd)) (q (w 0x13d2635c1650b25 0x223a636c4f300b2 0xfbc2e04c6f869e 0x31ce037812498e3) (w 0x2f7e3768bdf0de1 0x231a44fc6a3113d 0x31de1c78c758c3e 0x49a41fc6a3107d)))) (q (q (q (w 0x31ee0708c7980da 0x170263ec2490c31 0xdf41d64c7f8b3e 0x157c35f851c9903) (w 0x11e423d86f29907 0x24ce1a88932990b 0xa2c643c49f0cb5 0x322e12386189913)) (q (w 0x22ba646c4c118d9 0x6042df48af8572 0x32460f085f0991f 0x13d2649c63b0cd9) (w 0x7441054c958982 0x326646786f4992f 0x164a64dc3710759 0x327e29f8c9d890a))) (q (q (w 0xc3a650c2570c61 0x7441864ca38736 0x329e15b82d4994b 0x32a61b8826f0759) (w 0xb0c655c69b05d5 0x32be2b186ec995b 0x32b23b0c7610e59 0xeba658c315033e)) (q (w 0x12944964cb3869e 0xbf2496c6f70852 0x102c5f14cb59142 0x51a65bc4f909ea) (w 0x192265cc53d0112 0xb141734cbb84c2 0xa4c4644cbd833e 0x32fe25b84e09193))))))) (q (q (q (q (q (q (w 0x234a660c6350bc5 0x6aa661c387071a 0x95c0e24cc58072 0x2102663c5cd0ba2) (w 0x3b43894cc98b3e 0x14b44c44ccb81ba 0x1abc45082fa999b 0x2f6a667c1091143)) (q (w 0xb525edc8710016 0x1304605482f905e 0x23ce35988f29817 0x822668c10309bd) (w 0x334e03b81990542 0xfb466ac6170b85 0x1afc4978bdb034e 0x33225edc7ed0d0a))) (q (q (w 0x8d43694cc98bd2 0x9ac241864699af 0xd5466b82d299b3 0x336e3488a2a99af) (w 0xc22041c44b0105 0x32c3b24cdd83a2 0x1cc49a4cdf85d2 0x301e1cc8c0699c3)) (q (w 0x1f8a671c6b50d05 0x17a42f687eb1422 0x5dc0b98b410f8a 0x31143ef41738d3a) (w 0x5ce0bb817102e6 0x1f123f1c11711a9 0x235618a87c59682 0x3112508c1cf0ec9)))) (q (q (q (w 0x11ca0b8c17702e2 0x5de09083af01ee 0x32c417380d70686 0x5c43ef869b033e) (w 0x1f140b8c8d50586 0x7c44c082e688e7 0x28dc3f3816f0396 0x1fbc46a84730fa2)) (q (w 0x1a6c3e282c302e6 0x2d065518cde83e3 0x3dc1b28add0f51 0x1fbc23987d11476) (w 0x288c0ee4cdf82e6 0x1faa387ca370e1e 0x1bec37c87db163e 0x2d04342870f0fb7))) (q (q (w 0x235451b805719be 0x11cc3e88a3b0586 0x1c3e0f881730fde 0x7d44c087db0795) (w 0x28dc0f8870f0396 0x235423987d10736 0x1f9c0b781730fde 0x16844b141738586)) (q (w 0xb8c0cb819f0452 0x1f420f8c7e702de 0xe7c1ca87ef14e2 0x1a6c55487de85c7) (w 0x263410744738f52 0x8a423982e70476 0x3bc3d481f105c6 0x5cc3f3816f019a))))) (q (q (q (q (w 0x74443e8a6701ae 0x7c618a82c3061a 0x8a411d84731545 0xac3d4820f05c6) (w 0x7c43b2819d01e2 0xc34533887d039e 0x5cc16187e702de 0x5ce06b8955062a)) (q (w 0x21f418480cf1421 0x65c11483950682 0xba41728685033a 0xb0c3f3816f1302) (w 0x5c43e88173062a 0xc540b887d1180e 0x14fc26f416f8586 0x283a0b8c6a10dea))) (q (q (w 0x22ec26f417383ae 0x5be0b787c483e3 0x5bc3e686a302e9 0x5d6223841a82df) (w 0xfba171c53f0de5 0x1a3c27d447388ae 0x1a6c1ae8cbc8b43 0x12e4341470f8632)) (q (w 0x13161cd84c48ecb 0x177c3d4c47f0819 0x1f3630e86568f8b 0xc223e2c7c51081) (w 0x26b43e447d18592 0x11e42cb416f82de 0x1f6e24285748f93 0x1a8c17e47df8a7e)))) (q (q (q (w 0x1fae351890a8fcf 0xf323f7c03907dd 0x14fc61348bb8686 0x258e22f8c7c91ab) (w 0x2d1a4c6c1631971 0x10d449649ad8a6a 0x283e1898a2c925b 0x2f6a508c6a91605)) (q (w 0x1a8465f4a238d1a 0x24261168908945b 0x7c2538c6af1969 0x1403f41f18d4e) (w 0x11045a6407d80fa 0x2c0e29a8b8c80ff 0x109a58fc1891171 0x2cc2290c5210a56))) (q (q (w 0x14ae0b7834906aa 0x3a607680e906b5 0x316a0c7c18f05ad 0x6ec17e4b418dee) (w 0xc9419382f8968f 0x25e64bc85ce969b 0x2e025c6c25304a2 0x19f42684b8190ca)) (q (w 0x316e02081c497b7 0x19f41f086030b55 0x31f626084fa8c07 0x32d629a8959099d) (w 0x29c265cc22d0329 0x1a8c4164cbd8212 0x1a8c4104cbf8d3a 0x25744384cdf8d42)))))) (q (q (q (q (q (w 0x16c630085b092bb 0x27b2672c9a90f6d 0x1e3a4f6c5e50bf2 0x1e8c008800b002a) (w 0x1f263e4859099cf 0x134426a83e5154d 0x33a60b786cb0c0e 0x164a675c56309f5)) (q (w 0x196a676c4a90a7a 0x28da677c24f04ae 0x207a678c31703a2 0x180455287f9099a) (w 0xd4436847f98312 0x15c02d84f8903f 0x111c30288d2954b 0x33ce0b785af0b5a))) (q (q (w 0x33d6081855703e1 0x153e081854f09bd 0x234a67bc89f0dbd 0x33e60b7854d0aa6) (w 0x2a271c2bb09c5 0x254267dc4ab094e 0x5bc506495182de 0x2ad60b78ab4941b)) (q (w 0xa383c16f0e0d 0x5bc553400382de 0x1c4e0b78712954f 0x1c42386c16f0e19) (w 0x5bc39b471182de 0x1ce60b787388e6f 0x1c2a399c16f0e65 0x5bc397470b82de)))) (q (q (q (w 0x8560b782148e5f 0x2d421fdc16f07f5 0x5bc4694b5182de 0x2e760b78b9c91a7) (w 0x2c42598c16f1661 0x5bc55e4b1182de 0x2ffe0b78bfe957b 0x3f2480c16f1201)) (q (w 0x5bc66140fd82de 0x20be0b7882e9987 0x234a0b7c16f1995 0x19d44d14ccb890e) (w 0x1894315886c8ceb 0x1c4439681c69347 0x33fe388873699fb 0x56e05e80bf02b5))) (q (q (w 0x3406317870d0efd 0xc32088c11109bd 0x17a42ef4d038b8a 0x532682c59f03a2) (w 0x1c01a80310272 0x1ccc39581c48063 0x53624d865a806b 0x5400580110f69)) (q (w 0x1c4c2134d0790ba 0x28164fe8a049a13 0x173a685c161079d 0x13d2686c2fd0cfe) (w 0x234a687c4c3022a 0x1b4c35b86b50c16 0xb41034d118da2 0x91c0a74d13841a))))) (q (q (q (q (w 0x5ec4b442498492 0x32dc20784f892d3 0x91c11f83ce996f 0x345e0d385be9a2b) (w 0x234c46382571215 0xd2429a85251986 0x119c32b4d1986aa 0x48268dc6250dba)) (q (w 0x3fc3864d1d8206 0x2582690c7331a3f 0x102c2f04d23862a 0x94c3174d2583a6) (w 0x21240e589188c5f 0x3ac4e24849861e 0x238c37a40eb8a6e 0x349e1ef8d089233))) (q (q (w 0x334250fc1b1143d 0x21c2668c6a70aae 0x1c43d182b10ff2 0x1fe60c4826f03da) (w 0x339a694c1d10bc9 0x257615582ad12ba 0x10bc13787f91006 0x229a695c439086a)) (q (w 0x158c5d148a781ce 0x14fc5198873114e 0x229e2cb85950a3e 0x10e421a842f0966) (w 0x17e459785de9a5b 0x1fbc2de4b2f8bf6 0x1c459747ef8b76 0x179c1568803165f)))) (q (q (q (w 0x10bc1378ce71a5a 0xef41b88439086a 0x34ae1df8d2b10ca 0x17ec2fb842f0fdd) (w 0x34b60d885e48fdf 0x17e45b38a1f13bd 0x9bc24288030bf6 0x10bc69582ab114e)) (q (w 0xef41b88439086a 0xd2446948a7877e 0x11c431388a90a82 0x18242b8853f1792) (w 0x53432e852d0c0e 0x9bc438849b1a57 0x2c145c04d2f877e 0x127403886650bce))) (q (q (w 0x34bc1588ce70962 0xefc2fb85f91006 0x10e421784351a0e 0x21c424e8d2a9a5f) (w 0x34bc15582ad19ce 0x10d468383bf04de 0x229c695c439085e 0x1e8c1588870914f)) (q (w 0x21ca697c49d0936 0x16fc4324a35946a 0x6c43f588289a63 0x21942f485df1a0a) (w 0x17ec2fc865d0c02 0x339c24f826f06e2 0x10bc21c84350556 0x339a3f5c2ad10e2))))))))) (q (q (q (q (q (q (q (q (w 0x9bc15885e7165e 0x2cbe21c8435085e 0x139c41484db10a5 0x21cc5e4839b0a7e) (w 0x272c2c944db87e6 0x28cc463853f0c9e 0x107c24284db0d66 0x17ec2fc85e507e6)) (q (w 0x1cc0f581b106e2 0x1fe44328b2f10e2 0x229c1de826f1a56 0x136e3f58803077e) (w 0x7b23f5c5e70bbd 0x16c2ee47f98312 0x17ec2fc88a78bbe 0x76450385e49397))) (q (q (w 0x214a597c5fb0bf2 0x22b61f9840b115a 0x6045d188bd05cd 0x200c17b81e70212) (w 0x17940d881f513ba 0x10bc2fc826f115a 0xdc42fd8439086a 0x22b659788291396)) (q (w 0x27a42d4835b0d9d 0x1d0c5c084d3030a 0xb94386869b01ae 0xb040c0801d05ce) (w 0x7ac33d8681057e 0x7d440182f903ce 0x10d4217826f0362 0x20a435188170872)))) (q (q (q (w 0x179420584fc917b 0x272c59788ad117a 0xdc42fd85f9007a 0x327420d48ad902e) (w 0x302428f852d10ba 0x1a6434d8b8107c6 0x17f420684e709ca 0x17ec21c8435085e)) (q (w 0x288420d48bd87e6 0x302428f852d10ba 0x10e434d8b8107c6 0x272e1f98435085e) (w 0xba434c80cd0e95 0x28862fd85fd1546 0x272c2f281f503b5 0xbc42fd82230bf2))) (q (q (w 0x2cbc4e585dc965f 0xef41dc85fb0bf2 0x2cbe26d8817077e 0x10d4217826f12b9) (w 0x22f42f2495d8872 0x76a45ec5fb0bf2 0xbc459788bd12ba 0x288434d8b810446)) (q (w 0xea41de83bf115a 0x136c40b83b9076a 0x2cbe21a842f0872 0x74464ec9df1005) (w 0x13ca45ec8bd0362 0x14fc2ab8ba31396 0xe6c43988bd1466 0x28843448b2f1052))))) (q (q (q (q (w 0x10bc1d4826f115a 0xee41b88439086a 0x205c1da83bf077a 0x1a8c63143bd89b6) (w 0xef41618829056e 0xbe21dec4db102e 0x6ec0f544db8376 0x1a7c15c84da915b)) (q (w 0x22f6037812689b7 0xaac67389cb81ce 0x2cbe21784350872 0x200c695c0e716a9) (w 0x40417b4b2f965e 0x17c269ac1bb1a67 0x35c17282e90b72 0x34d441482c316aa))) (q (q (w 0x21ac1dc83711006 0xed45978817077a 0x226635988988b73 0x21cc1cd8ac51051) (w 0x21c417280d71132 0x205c2dc82ad03f2 0xed41dc8371165e 0x16e61de886b0d3e)) (q (w 0x16b2597c54b1a0d 0x24040c088c30c12 0x49402f80670416 0xaac1568ce710e2) (w 0x19fc40181b10386 0x2b0c69a82f7102e 0xe6c414810118ce 0xee41b882270446)))) (q (q (q (w 0x1a7c21784350872 0x19e2dc83bd10d6 0x1b40f585cb083d 0x19946738803090a) (w 0x1b7c43882b1055a 0x19c43986b31132 0xdc42fb85f904de 0x10bc21a8439077e)) (q (w 0x16e41de886b0d3e 0xee62a88a0c80cf 0x10841dec18113fd 0xefe2fd85f703da) (w 0x6ec4148939061d 0x9bc03881eb0362 0xac4673880300ce 0x16e62178439086a))) (q (q (w 0x2cd426980e7102d 0x6ec0de8829154e 0xefc245849503d6 0xfbc0388019006e) (w 0x10d4673880307ba 0x2a6a24ac42f0872 0x17dc24a85c30302 0x10d467388030bf6)) (q (w 0x16e41e0842f0872 0x48a24ac2b104de 0x240607b85b981ce 0x6c40dd88290622) (w 0x20a254dc07103d6 0x34de0d881bb0612 0x1a2c34d8a9b102d 0x9bc1588ce7092a)))))) (q (q (q (q (q (w 0x19c21c8435085e 0x126c2b844959006 0x14b437a853f1537 0x174a69ccd070dfe) (w 0x21cc30f865b082e 0x17e42fe8d390df6 0x21c421c8435085e 0x1a2c69b81eb0d3e)) (q (w 0x1254401806704de 0x17ca69cc3c710ca 0x34ee0c085bd0b8e 0x7b269ec0731005) (w 0x9bc69c8d3d1a76 0x219424a85fb0bee 0x1acc5664d399006 0x21ca566c69f0c3e))) (q (q (w 0x17f45668d3b8dde 0x1acc69d4acd8bf2 0x17e42fe851f0da2 0x1bba69fc3cd0686) (w 0x1b726a0c5f90bfa 0x187c359865b193e 0x59c69f8d4110e6 0x2b3634f8acd10ba)) (q (w 0x6f440b82d119d1 0x1cc4ef869b03da 0x147c36885f30fde 0x121429f84670b26) (w 0x1acc535865b0dba 0x171c6a088730c3e 0x200c438869f10ca 0x34ec30f814c993f)))) (q (q (q (w 0x2b341e28c9f1a0e 0x10bc2fc85fd04de 0xad40338439086a 0x12544388223043a) (w 0x234a1e2cd3910ca 0x1cc0f644958c12 0x327e1618d36959b 0x205c64f88ad1051)) (q (w 0x34f40f681eb0312 0xf14401806704de 0x6241898816993f 0x22b40f688291a6f) (w 0xf14401826f1a7a 0x310418543c5993e 0x1b40f54c9f8612 0x31041844d398376))) (q (q (w 0x1bd2620c2c31616 0x341c25085750a7e 0xaac6738d410df6 0x21c42178439086a) (w 0x17e403383c5055a 0x9bc64344a18bfa 0x10e421a82ab19ce 0xab4438861f085e)) (q (w 0xf162508873078a 0xc22250c0e716fd 0x7b40d8818912ce 0xaac3d1496783d6) (w 0x2d9c20f880300de 0x177a618cc31190f 0x200c69dc9df0362 0x127c3d182ab1a7b))))) (q (q (q (q (w 0x321c242866510e2 0x21ac2fd85f704de 0x17741f985f9078a 0x17e41e2886b0bf6) (w 0x6c40fa8c9c9a7f 0x17ec13785e5193b 0x34fc2fc83c510d6 0x35161f1894a9a87)) (q (w 0xab42f388031702 0x21ac21c8435085e 0x22ec4474d47878a 0x170c34d8817063a) (w 0x7b420e818107ba 0x59c40185f500e6 0x21c424f87a30556 0x321c697885d1a8e))) (q (q (w 0x17dc1378d4307e6 0x34fc03388290bf6 0x34be28f891a9177 0x59c092806f19cd) (w 0x350e21c8435085e 0x32726a3c1b113bd 0x240440b4d4984de 0x170c345869b0622)) (q (w 0x7b420e818107ba 0x17dc13785f500e6 0x17ec6a485e507e6 0x17e403383c510d6) (w 0x34dc4b34d4b9006 0x179c5c0807303da 0x19c13788031a96 0x10d421c83c510d6)))) (q (q (q (w 0x22ee45d8d3f085e 0x21c44b3c49f190d 0x22ec15582ad19ce 0x34fc6a485e507e6) (w 0x17e421784350872 0x22ee1e2886b0bf6 0x10bc155896719cd 0x10724b3c439086a)) (q (w 0x17d403981ed077a 0x259c40185fb0bee 0x179418483f30d16 0xf1c2fd85f904de) (w 0x22ec033866310e2 0x9bc64e83c510d6 0xef601b83ee80cf 0x10bc34d82e50b86))) (q (q (w 0x48a4b3c5fb0bee 0x205c0738c878202 0x17d41e383c312ce 0x60403388290cc6) (w 0x9bc45d807303da 0x25745c040679006 0x10d421c80670bd2 0x19e1e2886b085e)) (q (w 0x339c438849f1861 0x17ec2fc82ab055a 0x10e41e2886b00ce 0x9bc69e842f086a) (w 0xf1443585fb0bf2 0x33142dd406780ce 0x14fc44243c38b7a 0x43608684de878b))))))) (q (q (q (q (q (q (w 0x27521e3c05703b5 0xf8c69848bb8686 0x133a4aec5f707ba 0x6044ae4c31954e) (w 0x20e413788fc993b 0x339e4398cc580ce 0x9bc2fd85f91a75 0x1fe440b4d319006)) (q (w 0x1fe6432826f0522 0x9bc2b188fd10e5 0x2f2269bc0671072 0x1fe442e8d3711fa) (w 0x198c401826f00e6 0xacc69885e71072 0x1fe61118067043a 0x1fe44298ce11005))) (q (q (w 0x34c62338d088ff3 0x88c43288c30b79 0x34de2fd85f7044e 0x2a5e2fd85f9152d) (w 0x22aa33ac67505f1 0x21ca69dc10915ee 0x32644394d3d8dea 0x9bc2fc85fd198a)) (q (w 0x1cba64cc0671072 0x71c67987290466 0x189431386770d72 0x2d7c37188c5008a) (w 0xdf433a86e51902 0x14fc0f085c704de 0x17a443286a31932 0x19c41c85eb10e2)))) (q (q (q (w 0x9bc57d46758ff2 0xc3a372c0671072 0x74454b8201119e 0x9bc60b86e51052) (w 0x32643fc80671072 0x17ec2fc8d28918b 0x27b433a887296bf 0x1fa42fc821d0bc6)) (q (w 0x2d7c41485fb044e 0x7d42ee46758ff2 0x1fe42fd85f90cea 0x7dc1764675918a) (w 0x42409080d705d2 0x39c55941f78686 0x1fe607384d48fd3 0x2316033834f1071))) (q (q (w 0x17e42fe85630de9 0x9bc46283b296bf 0x1d2a462c0671072 0x42c3894c99833a) (w 0x11a40b88111084e 0x19e435a8027088a 0x2d3c369865d0cb2 0x21c43008b19143a)) (q (w 0x1bd429f856b0dee 0x10d42fc85fd0dde 0x166c429826f0872 0x326c33a886b0d3e) (w 0x42e033883904de 0x4460338ca91071 0x10e618a82c30611 0x21cc0888c811052))))) (q (q (q (q (w 0x19c41c826f0216 0x34da085c8c5102e 0x20e2088c8650d36 0x5c24e9c06713a6) (w 0x17f441483a30226 0x19c11382230bf2 0x233c1844c8190e6 0x12dc4e98c81062a)) (q (w 0x19c41c826f0d16 0x3dc35549d3902e 0xc54161830d096e 0x3206429867510d6) (w 0x20a40fb82b7107d 0x214c08589d31902 0x205c08880671072 0x8dc2d6410b918a))) (q (q (w 0x326410541118466 0x45418a82c30fc6 0x20a418a82c3061a 0x42c46288170dca) (w 0x7de1618bbe8217 0x7dc372cafb1051 0x205c085805f03fe 0x19c41c826f118a)) (q (w 0x17e42fe8cae8217 0x7fe12c88d283ef 0x231a41fc68b0611 0xe0c51949d38706) (w 0x2efe1a888d295f7 0x20e4161834f102d 0x3dc1884c8180ce 0x4946408c9986e2)))) (q (q (q (w 0x9bc03983b30762 0x19c41c810b1006 0x320613788ce8217 0x20e4137810b0dc9) (w 0x24c440b410b80ce 0x24c639087328dcb 0x326e35a85250d99 0x32c41a188771051)) (q (w 0x19c41c803712ce 0x17ec2fb869b0b86 0x10bc34d85c307de 0x17bc37285fb0bee) (w 0x198c15981f90402 0x20e41378223043a 0x42e085867500ce 0x7e60fb8ce110a5))) (q (q (w 0x17f4331c3710ddd 0x20e44ad86e58bf2 0x42e673810b00ce 0x259e552830703bd) (w 0x1e12552c3831101 0x16c2074ca98e72 0x339e49c84f8995f 0x2d7a69bc34f0fd1)) (q (w 0x21cc13784fd119e 0x21740338839198a 0x2d7c4b38a549a7f 0x32bc1fc88530ac6) (w 0x6c421a822314ee 0x21cc33a886b0216 0x259e69f885d198a 0xd3c16c8c9d1565)))))) (q (q (q (q (q (w 0x1fbc34d881701ce 0x259c43280671072 0xacc37b81f892cf 0x21cc4b381f51006) (w 0x88c10e885d198a 0x42a0fac10b00ce 0x60416941f99a92 0x333433d895d12cf)) (q (w 0x205c296834f0da2 0x7d40fc87ef0d36 0x234a0fcc0671072 0x14b462747ef8c46) (w 0x7e443282e501ae 0x7cc462881703ea 0x9bc550810b03de 0x15ca462c0671072))) (q (q (w 0x1e1429086310db6 0xec412c83250e72 0x79c32681850766 0x87446288030566) (w 0x280c236826f0446 0x20e40fa8a770d3e 0x21ac0fc886500ce 0x19e08581b10cea)) (q (w 0x1b3a085c52d12e9 0xc9446941f58d66 0x15602a840e83f3 0xe6c0398af91051) (w 0x17f44ec86ef1006 0x19c2fb85f90df2 0x5841b283d2843b 0x12c42bb85330f7e)))) (q (q (q (w 0x19c21a842f10ba 0x1bc20f4521890a 0x12bc42987a307f2 0x121418c852103ee) (w 0x17e4335821d10d6 0x148637c80670bee 0x19d62fc85fd1355 0x7dc20f83f910a5)) (q (w 0x10bc3d184b100de 0x15d2217c485086a 0x2174561837105c6 0x205c15c842f095e) (w 0x17e433584850a42 0x21ac34f80670bee 0x1be433a8829043a 0x12c61b88d3485c7))) (q (q (w 0x20a417188031a82 0x87443586f90cea 0xb8e0358abc843b 0x2172290c4f910a5) (w 0xdc45724785921e 0x21cc2428784918b 0x17dc2fc866b043a 0x1e16438883900ce)) (q (w 0x2e0a4aec06f15f1 0x2c4413e84cd0eea 0x1a6c40183bf024e 0xf8c1ef88650bda) (w 0x87443986b30842 0x1e8c03784850cce 0x17dc2fc866b095e 0x49a13ec87100ce))))) (q (q (q (q (w 0x9f440b83bf81ce 0x1e1425787a300de 0x19c2fb85f90cd6 0x15c213ec8711072) (w 0x1e165dc87590a46 0x243a4d5c0fb0241 0x17e40338669090a 0x1cc5214a558bee)) (q (w 0x2b962968c089543 0x217410e8a5510e5 0x295643888390dfa 0x1a0a620c3131881) (w 0x36415e8123018e 0x31e21083e70e1a 0xaf40b089a505a9 0x1bc38687a301b2))) (q (q (w 0xfdc3c280c700d6 0x2fd4359806707fa 0x23cc3df886b0b36 0x1e1215ec8730d3a) (w 0x18c3158cc70e56 0x2fd415e841f0b9a 0x231434e886b0b36 0xd0c61c42bd90e6)) (q (w 0x12743d181610792 0x20a44628317057a 0x23cc3df81e100ce 0xaf6439889510e6) (w 0xf9e2d78c0d0b55 0xaf440b831915c9 0x8742f585ed10ca 0x342215ec6fd10ba)))) (q (q (q (w 0x2a9c268478581b2 0x39c4d2c3df07ca 0x10841fe83f70a5a 0x205c401807316ce) (w 0x148c50686dc981b 0x1b722b7c6b30ade 0x1ddc3858bb70c5a 0x15bc366860f0ee6)) (q (w 0x1acc34e834906aa 0x205c60684911872 0x1bf442e821d10e6 0x171c2f885a310e2) (w 0xb4a2b7c871057a 0x14ac5988bb78576 0x30363a784028a57 0xf842a28bb9008e))) (q (q (w 0x2f1c5b38b69024a 0x2424295849d16ee 0x21940c481ed164a 0x205c2b7886b0bce) (w 0x874439869d0d66 0x200c03986fd10ba 0x21c441c8a55057a 0x88c4628c4087c3)) (q (w 0x2ccc598452b8b8e 0x8b42e183dd16ee 0x22b45c681e90302 0x1a6c29588290376) (w 0x17ec2fb85c70be2 0x20e410e88730d3a 0x876401807310e2 0x87443585e70521)))))))) (q (q (q (q (q (q (q (w 0x295415e880307c2 0x21c441c86fd10ba 0xaf603489be843b 0xeba10ec21d04f9) (w 0x17e42fe834f12f6 0x19a42428b1a84fb 0x21c403385f70bf2 0x1cf45e3828e87c3)) (q (w 0x148c13e87350a7e 0x24245fa8b531a22 0x7842f688650b36 0xecc1d7825110e2) (w 0x9f610e869f069e 0x49c05e83751a41 0x1cc13d89bf024a 0xebc128827d1006))) (q (q (w 0x9f610e834f0766 0x304462889e70b5d 0x2fd429683e315e2 0x17b4432859b16a6) (w 0x14ae34f887103c2 0x1ce435a87791705 0xdc41d8827111a6 0x3144574853f0dea)) (q (w 0x17e42fe852d0ae6 0x15be25b88788a8b 0x2c6c24884870a89 0x14ac40185f10b46) (w 0x1c0c2e383e104fa 0x9f610e83a90ada 0x177c41481b1181d 0x17ec2fc85eb152e)))) (q (q (q (w 0x17742428aa087c3 0x17ec2fb85f90cd2 0xaec690452b80ce 0xecc12782d304f6) (w 0xd3c4df89c10312 0x1cc0938125017a 0x151414888168a8b 0x200c29585e710ca)) (q (w 0x21c413e886b07c2 0xfe4290427d843a 0x20a21f0c41f07e6 0xf844358a970202) (w 0x1e8c037812501ee 0x12142bf8587095e 0x19c2fb85f90cd2 0x4945b180c687c3))) (q (q (w 0x1cbc39e828f00de 0x2dbc1d98b250e66 0xd3c367860d0b36 0x2aca063c6b30d3a) (w 0x212a1fcc0e707c6 0x242467f4521869e 0x231c1d88ae70c5a 0x14ae34e8b6f06fa)) (q (w 0x16bc1fb860d13cd 0x2ac4292841b0b56 0x14ac414831507c6 0x784582806b00c6) (w 0x151640b859b17ea 0x18342bfc7230321 0x3942d585af0e22 0x49c05e8b6307c6))))) (q (q (q (q (w 0x1c0e432859b024a 0x14ac2518761198d 0x1ac0378063082e 0x1a742cd8c0117ea) (w 0x2eaa295c8650e06 0x1d861f187038a4a 0x2194290852b0a89 0xf842f585ed10d6)) (q (w 0x217437b887303c2 0x2f467f43e190e2 0xd4402483810046 0x7b45b78125024e) (w 0xa141d989df0762 0x12142578b670f46 0x1c2c3b9452b80e6 0x8c43078b2510f3))) (q (q (w 0x22a436783b30892 0x231634e8b6f0d66 0x9446385cb0839 0x7a40f68ab50756) (w 0x205c34d8b2d0302 0x23141a1834f06a2 0x49409380bd01ae 0x1cc10e83a916de)) (q (w 0x171c2f885a31006 0x21cc401852b0cd2 0x21c4033821d10ba 0x277a1d5c5f70bf2) (w 0x1d440d888c5973a 0x17e426b84030bca 0x1d461f9886b0bf6 0x24260c2827b03d9)))) (q (q (q (w 0x1d444a884d910a5 0x351434e804708ca 0x1acc5b78125160e 0x21ac2f388651212) (w 0x21c4033852b0cd2 0x136603985f70bf2 0x13623a8cb2b0945 0x21cc1f088030756)) (q (w 0x21c413e885d0dee 0xfac2d7427d843a 0x1b941d8418b8316 0x14ac3d18873050a) (w 0x17dc2fc866b095e 0x11ac3ac428580ce 0x15dc2ba85230a62 0x94386828510ba))) (q (q (w 0x4940938047017a 0x12145b380730842 0x19c2fb85f90cd6 0x21cc0638544850b) (w 0x21ac24284af085e 0x200c2f688650bd6 0x19c333866b050a 0x31e43885f70bf2)) (q (w 0x12140638b1b10b9 0x17dc2fc827d0cd6 0x31e10e887100ce 0x1cf210ecabd0241) (w 0xa3c03580630006 0xa161bb8b8484fb 0xeae0638ad71005 0x78e19581e3169d)))))) (q (q (q (q (q (w 0x1b44292838911a5 0x189431383e18d66 0x8cc566442f818e 0x110429288d309b3) (w 0x151603981228a57 0x1b3c292853503f1 0x1b7431286510d9a 0x7e6359869d1466)) (q (w 0x181c372c5350d99 0x1b742178a328e7b 0x1cca217c69d0d66 0x10bc19287a39622) (w 0x1b743138a330c12 0x10be063869d0d66 0x1b3c32e83250a55 0x10ba295c0c70d9a))) (q (q (w 0x189c312852b0c0e 0x1a743598a330dba 0x2c443ac442f818e 0x1d04073835a8a57) (w 0x1b76469870b0a0a 0x1d0621785510a55 0x234c36e80e10a09 0x119c312865a8dbb)) (q (w 0x21c439e874090e3 0x10be06386b3085e 0x200a39ec25513bd 0xc9436e442f885e) (w 0x181c463855907c2 0x9fc13981f90ca2 0x14d429543e1818e 0xf8468d86cd0a06)))) (q (q (q (w 0x9cc34e86b303f2 0x10820fcc0c704fe 0x7e421743e180e6 0x31a0fcc8030756) (w 0x6e438643ab9536 0x152c1d5442f8e66 0x40c44343ab8a5a 0x1d060398b368dbb)) (q (w 0x21c641c86fb0dd9 0x12fc3864909850e 0x1a4030873302e2 0xdfc49a8b750206) (w 0x5c61b885f90bfa 0xdc40b88b5f10a5 0x17f43318cce82e3 0x2f740b846638bf2))) (q (q (w 0x217440181f910e6 0x214c331882882e3 0x198e37d81f70cea 0x217433181711071) (w 0x20e41d881f910e6 0x7e4439885d0cc6 0x200c3318839050e 0x31c42e81f910e6)) (q (w 0x17e42fe897a82e3 0x198e29f81f910e6 0x140c366495182e2 0x25441d8497b8d6a) (w 0x21cc2fc85fd10e2 0x21740b8853f03f2 0x21740b8853f1212 0x200c06385f90bfa))))) (q (q (q (q (w 0x309c0b8c1f910e6 0x1a8c6334871818e 0x198c43849099052 0x35c61782908cc7) (w 0x40409082b7102e 0x20a43518ac318ce 0x2f241cd83bb076e 0x198c1d888390dea)) (q (w 0x17e42fe88710a7e 0x5c440181f910e6 0x1adc1a486ce82e3 0x2b2a4a8c8d30cc7) (w 0xdc41cd88290202 0x20e4438853f0dea 0x7e44398171050e 0x31c2fc85fd1006))) (q (q (w 0x7e611788d282e3 0x1c3236ec6a10db9 0x16420648038036 0x19d637d867490e3) (w 0xc3c1e480f71a85 0xd0c1c18839062e 0x7446828865143a 0x19c2fc846f10d6)) (q (w 0x21cc35980c702e2 0x214c42e837116be 0x329420749c18dba 0x1a2408a8ceb13cf) (w 0x21fc3f18a210e96 0x205c3df83150586 0xebc1a1834f06a6 0x28cc43989fb1072)))) (q (q (q (w 0x21740b884350bfa 0x10d64e086dd10a6 0x14d429286091985 0x270635988a90d9e) (w 0x1ce425c8607084d 0x34641aa84d10d9a 0xf2418c881701ce 0x5c403389c10686)) (q (w 0x1acc35180c706e2 0x20a24e0c387071a 0x2d7c4398435110a 0x1b74429885d06e2) (w 0x166c1f18b1894ab 0x2a6e34d85c2952f 0xeb2550c8651186 0x2b2e1a88ab18506))) (q (q (w 0x7dc5af86fb0745 0x89c111888110e6 0x1a8c36e885310ba 0x309c52a84351052) (w 0x112432b4435818e 0xecc1418cf90882 0x31c36d838106ee 0x155c43946dd886a)) (q (w 0x2c1613b88d294ab 0x42402180411371 0x1bec1b88a349373 0x2a8251ac3d30792) (w 0x25ec5d5860107ba 0x17dc11382230a06 0x31c21a81710bf6 0x1c940c885b28bef))))))) (q (q (q (q (q (q (w 0x24cc3668427099a 0x5c40f086b30aa6 0x31c30080e5086a 0xec45658b048bf7) (w 0x1bd41b8855516ea 0x17e42fe85fb10e6 0x26b42fb84350a7e 0x5c406b8cb110ca)) (q (w 0x28d22aac0c7102e 0x155441c836502ca 0x205c0b88067062a 0x1cda2aac0e10f7e) (w 0x1adc44f82591686 0x32d429a86570cba 0x1c343ac8b030c0e 0x49423589b90e22))) (q (q (w 0x155441481091156 0x1a8421a80db01ca 0x31c40b85f7096e 0x1556429885d1a3a) (w 0x29522fdc72f0e51 0x110432b46758cea 0x330a455c6070d9a 0x153436d88ab139a)) (q (w 0x31c21a86b30aa6 0x1b74454454d914a 0xd3c1d783711a7a 0x10d429f85f90bfa) (w 0x20e236ec55510a6 0x217421a86dd0cea 0x259c102467590a6 0x1bec41c831b069e)))) (q (q (q (w 0x21cc0d8805f0de6 0x153417e812506e2 0x20a415c8109114a 0x1a842aa82cf0cea) (w 0x5c403385f910a6 0x153642e84350a7e 0x15561b288bb0f7d 0x19c1138223074e)) (q (w 0xe9e36a81710632 0x21aa33ac46b0835 0xe0c184889903a2 0x88c18a82c3074a) (w 0x1b540638171044e 0x234a36ec3a90d3a 0xec413b86510dca 0x189406389330bee))) (q (q (w 0x1b74414837b0dbe 0x1acc34e80c716de 0x2264652886a8dbb 0xf243a58371022a) (w 0x14dc3df816510fe 0x1a6c43286010d9a 0xb0c3f185551442 0x1acc34e80c700ce)) (q (w 0x1efa2aac1710632 0x21741d3816515be 0x119c33a43a79052 0x20e42aa83a68ceb) (w 0xe9e2a6885d0dba 0x119c23886010cad 0x1d9c34d855b10ca 0xd0c13b87391442))))) (q (q (q (q (w 0xec45658b750bee 0xc5416187e3075e 0x135c063843502e2 0x1bec41c8b5f06e2) (w 0xe9c439854d03ee 0x2d7c37d83a310ba 0x88c1d3887303ee 0xe9e2a6885d044e)) (q (w 0x18043658af30325 0x27043858d1b0e3e 0x31c0b881e1071a 0x71a2aac6b30d3a) (w 0xbec02286270bf6 0x155448586df1132 0x25bc07383550692 0x1acc0b881e1111e))) (q (q (w 0x155615c80c70d3a 0x17de1d38521102d 0xf241858343194d 0x17ee0b8831700ce) (w 0x81443281811115 0x226443581d11a0a 0x17e418b85fb06e2 0x48407b817100ce)) (q (w 0x1a74073812700be 0x1efc2fb883902ca 0xe9c40b80c713ae 0x20a2033c85d0d66) (w 0x20e40b280670aaa 0x21744eb87bf0bee 0x19e35983a7102e 0x1bec1b88cb31071)))) (q (q (q (w 0x19c43981f716be 0x21742a683a7102e 0x230a0fbc3ab00cf 0x35c17281811646) (w 0xe6c41481010242 0x1bd438283b70776 0x17f40fb88730dda 0x193411382230bf2)) (q (w 0x15b421a853f02e2 0x1cda063c0c700ce 0x34f20b8c38106ee 0x17e42fe83710756) (w 0x19e03384350a7e 0x24242fc85fd1591 0x32cc41c81f710e6 0x14fc063881700ce))) (q (q (w 0x285453c4067886a 0x183446940c78c3e 0x88e35d8a7883ef 0x173a113c4af0cd5) (w 0x11a446943a78cee 0xede29884988757 0xeee12a82590b9d 0x243221ac4f10bc9)) (q (w 0x6260c483e30fae 0x197224cc24f11a5 0xf8c45a454d846e 0x10c02481ea8aab) (w 0x3c4077876e8bef 0x17ee01381ec8bf3 0x2e6a2fec5031755 0x183436746dd8a4a)))))) (q (q (q (q (q (w 0x1d2e02189348dcb 0x1f0c3d88a3b0f65 0x7b412781c88ecf 0x14f458041c983d2) (w 0x18409147bf8a76 0x205e35b86ce8faf 0x7aa237c6b108dd 0x24d2414c1e91972)) (q (w 0x1a8408184e1082a 0x1d2c3894839896e 0x1a84270846b084e 0x20e426785350a06) (w 0x221c68e80db01ca 0x12de25b86a10206 0x1b923a5c6cb05b1 0xd1c40b46e586a2))) (q (q (w 0x17ee00f85fa902f 0x8a241cc1d90bc1 0xc341ca839902f6 0x2df2429c0670616) (w 0x8c0f6485d8036 0x1ca40e448658036 0x21ce34d8b3490d7 0x1b82443c6bb1619)) (q (w 0x2a0235dc6bb064a 0x1daa445c5e70c6a 0x1dac34148998eaa 0xe6c3e988e28ed7) (w 0x9cc39948a580ce 0x14943ac427384fe 0x229418848b58a6a 0x230e1a48bb69177)))) (q (q (q (w 0x24261ba837f0e65 0x1b32198c3310d05 0x1d9c3d7490d8cf6 0x259e55a85ce8ecf) (w 0x27060be817b0611 0x1fae2cf86350fd5 0x174a4ebc39b0de1 0x187c3b54a158376)) (q (w 0x179c2dd46d78dae 0x20543f588188ed7 0x1972510c8131036 0x167c3b54a35850e) (w 0xe5e03383968ed7 0x1e62114c0670451 0x19c4b2479980ce 0x186e033861a92cb))) (q (q (w 0x240a4c1c0671305 0x19c4c0490380ce 0x27f603389fc9303 0x283a509c0671425) (w 0x19c46d4a0f80ce 0x238e03388e291b7 0x2a424f0c06713c1 0x19c0054a5580ce)) (q (w 0x28c60338a308017 0x2ae24f2c06713c9 0x19c0084a9180ce 0x5603380148023) (w 0x2f12550c0671759 0x19c53d4ab980ce 0x247e033891e94f7 0x3122564c0671885))))) (q (q (q (q (w 0x19c4644af380ce 0x2c160338cfa9193 0x2462502c0671409 0x19c4b4491980ce) (w 0x19e033884892d3 0x1f92424c2350329 0x1f843f887ed0fd6 0x8dc3074b0d82f6)) (q (w 0x2cae42481e69647 0xb0c1cd8a2b193d 0x1ee41b28b349457 0x1bf45074b339046) (w 0x2cde00587d4941f 0x5625afc3790e6d 0x1c2c58e4b69812e 0x1bec37c885e96ef))) (q (q (w 0xd940b288cc96fb 0x2e0e2f58cc0919b 0xf4c5c2c363072d 0xe5c1e64b9d87a2) (w 0x2e74149829f1302 0x2cde0088b36973b 0xa7c1cb4bad802a 0x16f25dbc3cd07a6)) (q (w 0x2ee62f6819b0c26 0x5f40bc8cab0fc1 0x2f2630985be978b 0x2032617c5ed0336) (w 0x2294544480d8686 0x2c00a876c914b 0xe5c46483d09887 0xf341ca88c89893)))) (q (q (q (w 0x2d146634c9d87a6 0x329e1a786d2993f 0x31fa655c67b05a5 0xd3439b4c7f8bd2) (w 0xd4c3d64caf868a 0x32e607388109967 0x1bca660ccab0da1 0x67c63f4cc38c3a)) (q (w 0x1bec5ce4c7f8d36 0xd7c1b38c48998b 0xc5c1afc6fb176e 0xa5c1518228976f) (w 0xc5c4e08bb6852f 0x332441b4bb78736 0x1a6c0cf8d229893 0x33e623f86ec998f))) (q (q (w 0x19aa033c8e300cd 0x4400b4cfb8c7a 0x1422688c00b002a 0x22d42674d198d6a) (w 0x310e0088c429a3b 0x196a1cac3950451 0xb0c6524d218c46 0xde413b83b09a7b)) (q (w 0x329434a88409a7f 0x291607b8a44994b 0x23326a0c255038d 0xe641ca48cd8dfa) (w 0x349e1f28d26872b 0x350e06d80e50e25 0x1b7a6a2c22d0765 0x17a41054d498c4e)))))))))) (q (q (q (q (w 0x282c68241d383a6 0x18bc1d6420b9992 0x1bf448f4d4b8dbe 0x35363138658923f) (w 0x64a652c5eb1949 0x110420d4d4f8466 0x284c14989fc9aa3 0x282c2ef4d53993a)) (q (w 0x81411d88e29aab 0x3843e14d578612 0x356e07087b89ab3 0x9646aec23716ed) (w 0x358660389809abf 0x35823d5c7ab0fa5 0x25ac3334d618586 0x18e42ef496b8796))) (q (q (w 0x35960b083c89ac7 0x1f020e9ca4103a5 0x2c946a64a418a6e 0x35a66a184269acf) (w 0x17042de803708e5 0x35b633d86de9ad7 0x5224ac6070929 0x19626b7c53b0a7a)) (q (w 0xbb26b8c65d08d2 0x10467e4d7386d2 0x35de1f789029aeb 0x2cda6bcc1651aa5) (w 0x2cde29e853b1ade 0x4946bdc06f0f25 0x35326bfc1631afb 0x18c0914d4d84ee)))) (q (q (q (w 0x66c54182089b03 0x360e50383d69507 0x234a64bc5e9192d 0x134a6c2c5350a4a) (w 0xc5c65145a78b4e 0x21e643c860e9947 0x35e26c3c70d1211 0x184c3374d79862e)) (q (w 0xd7e0b2835e9b13 0x13426c5c3431439 0xffc6844d8d8d92 0x9a418744018802) (w 0x363e0e88d050416 0x53a1b9c37316bd 0x7416c4b5f8686 0x364e24e841e9b23))) (q (q (w 0x7240f6872b04e5 0x9ce32085de8393 0x223a395cd550bc1 0x28da4b7c96f1a9e) (w 0x9ca6a7c7cf062e 0x1472139c22912d2 0x355634486850266 0xf0e1e182390b79)) (w 0xaca61dc5e71875 0x97e05c80b104be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,7674638256168252850309),(24,66498963705999737574629509),(26,17531416839961858464342022),(41,13825794191),(42,126457663250575),(51,77075810226505036154028182),(62,11275468937),(63,6778658893),(65,9887945740058838016004),(70,544759511306622050728527675525),(99,4686004481607575584830),(116,95507501207548605684162565),(117,4026966045),(126,35666780071889218503802884),(131,38387453479846891496267846),(133,6510092341),(134,4353854987594686193683),(136,55531914371117),(152,9224371956933029240979),(166,62129789739056),(173,51681207427091),(183,224853684822022),(184,1819524072808636460),(185,8781695141208258961583),(186,59928753053766),(187,6789226075717821235220),(196,55528894308372),(197,55531914207237),(199,454892702778163205),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599370608644),(213,810742502202318980),(214,1026919682362613892),(215,1026919682631049348),(226,10846928735012546469894),(227,10847144907794660253702),(228,279805278626961644643747430406),(233,574474002144125892829205790855),(237,819750800968704134),(238,1035923583082487942),(239,1035927981531652230),(241,4058770141607484596265),(248,572017632124526614),(250,8523710524),(251,32946955232168386857746478),(252,27203708975711765798461486),(255,33551012259561783922475052),(261,76775645023141753464930473),(266,220455974060076),(270,218256749264900),(273,572019281995743291),(275,77380144857966263972266129),(276,102266259734690),(289,72544293978515964895240328),(292,8744747577974843482260),(303,4868293345967529398097962876371080),(313,631419546256495266526410383522),(314,4362461201),(318,277313379838514095941117673481),(320,4362444817),(322,572022031244599355),(328,125356473065513),(331,1085469776657326242),(350,3557105669),(369,218256749289481),(370,846777897163456660),(375,828761848849604741),(378,2324537473809313357832),(379,34088551759894),(383,105007051751446),(405,60480052568102),(408,4353872999243141570610),(410,864795044384964763),(412,1153061707239088283),(414,1099002567986733211),(415,8523276341),(431,77077322904561673680732317),(437,77077802650513628523192454),(439,103915929854108),(441,1819489987813892140),(458,869299743725289634),(459,1148524020670759074),(467,554007632735428646),(469,33551012273072582468943916),(475,6510190609),(476,38387490413871833339609132),(477,531481387455733807),(478,13691822229),(479,434184),(481,604186074354943536044875063464),(482,14966317111),(483,819750800968704151),(490,887298196832829572),(491,896305396087570564),(492,950348591616016516),(493,124804368744580),(496,5369266217),(499,88255311515560969450618884),(503,13691822212),(504,15302434948),(508,6778486837),(509,14647246270964298858500),(512,31133160660864922755940356),(518,117661570228358),(519,126457663250566),(520,126458200121478),(531,224306412503116),(533,923326993851793540),(535,143617668984422448746939432964),(536,932334193106534532),(538,71939609680768615469858967),(539,986377388634980484),(540,855784546662424742),(541,119860593524899),(567,1130473333042503774),(569,15906414724),(570,161084493905996),(586,4169455102501000265774),(588,27203708975710115926999079),(592,6375858229),(600,105010273116201),(603,87),(610,633902378027315072781677568160),(611,119861130453138),(620,33538326241321),(621,463904850171043881),(622,51682885550102),(625,4027015221),(642,6376087572),(656,8523358261),(661,49483258363945),(674,2751643668),(678,508950742452011053),(679,64877293658194),(682,6778675236),(695,6912983127),(703,14905203422929881440260),(718,213861857525859),(720,1130525566690705558),(723,454917993693224980),(728,508962289807294500),(732,3556950024),(735,1062977070777794724),(738,1071984270166614182),(763,39035884347399),(764,8412530535465772695652),(765,37936372719621),(766,6376087620),(769,62129185644621),(780,131957301805228),(781,77380144857964065150337196),(791,13503521126143398363185),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(817,7248240693),(826,6375989316),(853,56630687973398),(861,572022030170824763),(865,9003029041897000100023),(866,139654822838458),(875,8194407952312734480611273505128498),(878,745532),(881,69826371108926),(882,67076987822125),(897,745540),(899,213856219611140),(900,8523276326),(901,213858904293420),(902,218254266122244),(903,1031430430090764457),(904,222652312633348),(905,224851335888900),(906,7748447747163028619411),(908,3186959),(910,3318043),(912,3252517),(914,3350821),(915,3186983),(917,76775645027646455489609894),(919,216057927548972),(920,213861052039244),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(926,34637837885481),(928,11073355817),(933,490943490231140372),(935,3252551),(936,33853465129440271045066768),(938,222657145061452),(939,218259904036963),(940,217709342736460),(941,224307217989731),(942,216060880781411),(944,827483),(946,549504032302653490),(947,47153641555681391724101660),(948,3187055),(949,9003096605238333579460),(950,756685010740740136),(951,1026900988382969956),(952,864771401797632064),(957,1143994578694602878),(960,1080944183911415920),(962,27203708975707365268570116),(963,963850593599782998),(964,819735405523927094),(965,1035908187637710950),(967,657604719426961424),(972,8523251547150365327510),(977,31888924573737),(980,131406002446470),(981,9002839869818438942748),(986,1008886589873487968),(991,8302030241949530955840),(994,574474002033391384641664237702),(996,9445746396616225054880),(998,131399223705680),(1000,855786745887121574),(1002,810728206269186100),(1003,22541464928263),(1005,14026547294),(1007,14966988897),(1009,7932928714643804070023),(1011,30239925518358),(1012,4563894325),(1013,1148550411634647206),(1015,279808000370424894123485380652),(1020,6174572597),(1025,1787940598146211846),(1030,73752924623199419241889884),(1035,7248289851),(1039,67076383842349),(1044,88255274414892394825711620),(1047,18135842856281024290144260),(1052,8560329705973257527431),(1055,1103486374659940518),(1056,8560329705973257527465),(1057,77380144857964065217847501),(1058,32989040254996),(1059,8449437547607555735699),(1060,10773389486384832880644),(1061,8523358268),(1065,7121271975400583823510),(1070,22542538678277),(1074,26391030702085),(1077,118478493701241618152095750),(1080,117661570228375),(1081,8449478083853432561812),(1083,4362567735),(1084,33853944789819433645621292),(1085,434198),(1086,855785096552554646),(1087,6936804533563372576901),(1088,69826907979838),(1089,69826907979831),(1090,8523595831),(1091,69826907979835),(1092,7248511044),(1093,1148550411634647238),(1094,69825297276990),(1095,4026982453),(1096,9408812373322977894598),(1097,4353895510643671613462),(1098,8523620407),(1099,6510329933),(1100,3763586205431351590988),(1101,1153061708313116883),(1102,66498963579883003948712076),(1103,67624126308374),(1104,423386197889835030),(1105,531458844581601302),(1106,633902378027445676620377243712),(1107,1071984270166999175),(1108,8523579452),(1109,67077793497165),(1110,463901001410486280),(1111,32989040255005),(1112,531485236082286662),(1113,201766424133708),(1114,26575872078),(1115,69826908110942),(1116,30240126828564),(1117,77075773310498890396647488),(1118,163857),(1119,6510116893),(1120,69826908110910),(1121,3959857188),(1122,1819489987478233126),(1123,8523726910),(1124,869296994543542434),(1125,30240126607365),(1126,8892344059559182409885),(1127,12818325552),(1128,69827176415294),(1129,3320765255823988736044),(1130,14966202465),(1131,9002857885867424587923),(1132,77380661164111953577566368),(1133,105015844151461),(1134,69823350890544),(1135,8781695141206178586793),(1136,7010591510958125162646),(1137,1148522920622260386),(1138,56631627382820),(1139,572022030372397118),(1140,950360688727212182),(1141,4563820564),(1142,572019281996005438),(1143,72846562326919316090921136),(1144,101166009729078),(1145,69825498357789),(1146,571992890495352870),(1147,62126769537041),(1148,9003029041897000100018),(1149,33854018585810625662386222),(1150,8523358256),(1151,67103316034428400521511079),(1152,10133872648),(1153,73753330478608783041462468),(1154,15905800252),(1155,32989040255012),(1156,217707664891948),(1157,531458844581601318),(1158,7248511027),(1159,8523620432),(1160,59380406452244),(1161,59380406648900),(1162,9224471039422762541239),(1163,454892702644117542),(1164,77078245444448234050519202),(1165,8523710556),(1166,6644334612),(1167,596755108134178590791965081757),(1168,125357211033664),(1169,1080989267109191734),(1170,35737685082132),(1171,7584096348),(1172,633898146676441616215547707565),(1173,9445818464106941382829),(1174,9408924972660719100111),(1175,1148555905367113890),(1176,161082346160172),(1177,67077793128493),(1178,712712),(1179,8117414155484147056661),(1180,1237000),(1181,62128917299217),(1182,6778749010),(1183,12080873493),(1184,14026547292),(1185,15905800284),(1186,73753035317191151377662044),(1187,50581091942420),(1188,2751643665),(1189,4698177577),(1190,125356405727284),(1191,50581897388052),(1192,32644317894850811370258476),(1193,8892402627796626964589),(1194,1237012),(1195,125356539945014),(1196,67076383940677),(1197,11878801470),(1198,450577),(1199,9999974468),(1200,9002857885867559002276),(1201,16108069005),(1202,4949479939901214698630587385962646),(1203,2393596711172995571834372174790660),(1204,1040433780048076967),(1205,348489191507637136154797062633595545272438),(1206,62128917102633),(1207,10773348929249242054660),(1208,6510313489),(1209,62128917102660),(1210,6174548021),(1211,864790095776677928),(1212,4353927053983474966566),(1213,7248535643),(1214,7248510996),(1215,59380406452284),(1216,869298644079460514),(1217,851279847053607069),(1218,7084401004151520624668),(1219,6174695484),(1220,6174572604),(1221,6778650694),(1222,8301958157414907936913),(1223,73753035317191154129543332),(1224,37386952409108),(1225,131951865233429),(1226,92370050818182),(1227,9002839869819446468756),(1228,3557179428),(1229,450613),(1230,11275468809),(1231,13221117972),(1232,53331817111572),(1233,1080990362929848399),(1234,414374051302244358),(1235,7121298997546894991409),(1236,6510329885),(1237,3691151379),(1238,827469),(1239,963849490866184201),(1240,3691053063),(1241,1220630),(1242,531454996156563478),(1243,1122326),(1244,531472588476588039),(1245,1130533811484336284),(1246,67077793423452),(1247,3556835333),(1248,104465954168995),(1249,6174507059),(1250,50581561843732),(1251,55528894308390),(1252,8523260544995784310824),(1253,434193),(1254,67077793030189),(1255,9003056068993060806820),(1256,4362469405),(1257,8523726913),(1258,8523317277),(1259,9445881521098123124919),(1260,77380661380311127124476073),(1261,9445818464106941358256),(1262,105014636109975),(1263,3221561382),(1264,633883637795502616463772221585),(1265,100066027552789),(1266,633902376256405123706014400657),(1267,510091447034328576784682107014),(1268,5503164436),(1269,139650863194285),(1270,631419243840446821342454792354),(1271,5192891141994123632034088530215056),(1272,864796144500572316),(1273,1013430327178879174),(1274,972895730301067411),(1275,68010194790013415992754316),(1276,9445881521098324631742),(1277,9408965501208202059959),(1278,869298643609600157),(1279,9003074083391569952837),(1280,1026926273660190740),(1281,531485236082286630),(1282,633893309312739995191453434013),(1283,896317493198864519),(1284,846777897162416149),(1285,1144046262788087982),(1286,38387490413869084560539692),(1287,72846082535909922618753184),(1288,69822679752751),(1289,633883637574137181230851162269),(1290,4353927053984011837481),(1291,77380144799408473029337248),(1292,77380144799408472357863581),(1293,77379554476576516559077533),(1294,67077793423420),(1295,1071983720074371111),(1296,54407786769205916978675764),(1297,631425288986193351135894478960),(1298,62129185521700),(1299,486444290529329161),(1300,62126970511368),(1301,5192928277475219072287273213296800),(1302,5839044630),(1303,8523251547150365376687),(1304,633883637721715641268445642897),(1305,8523595838),(1306,508966136890007593),(1307,9408708773487305965734),(1308,846777897163235461),(1309,1148524020133961878),(1310,8855473082259450224692),(1311,846777897163456533),(1312,131951865233501),(1313,13355319304),(1314,10134478935),(1315,14966317118),(1316,69826572509278),(1317,72544330876519807509135526),(1318,73753035317191151377784965),(1319,77380661366797577248817318),(1320,1022420481855627428),(1321,1022418282630906004),(1322,77077913371508819166044296),(1323,1085494519158849702),(1324,43985028849681),(1325,77380144655275690485457056),(1326,62129655119889),(1327,8523224525002509566087),(1328,9261364533069014925476),(1329,8449437547608159715461),(1330,1076461478293684399),(1331,828762948898250902),(1332,9408852906269715611798),(1333,572019282331623472),(1334,1080943079768596521),(1335,9003029036947452944562),(1336,423386197419933718),(1337,72846082459336082153635976),(1338,66497856797758229383905413),(1339,56631627399206),(1340,572024230469492798),(1341,9408924972108614082722),(1342,10470203527),(1343,1153061708312854707),(1344,1071984270167023814),(1345,604184865318429917036764512392),(1346,8855301925678172479529),(1347,819740898450972726),(1348,77380661380303427791585442),(1349,9445881505698315427862),(1350,139653278580805),(1351,62126769553425),(1352,869296994543485073),(1353,9408924972107674493094),(1354,4362526749),(1355,7584145509),(1356,9408924972110828724393),(1357,8707894651363544965284),(1358,454896551270432809),(1359,6493974569610130817105),(1360,9408924967160811716770),(1361,9002857885867424759941),(1362,69826907979841),(1363,373841655125557252),(1364,827421),(1365,62128917086216),(1366,237576),(1367,7584096333),(1368,508942496182009901),(1369,37387422310420),(1370,31131979875570177766735876),(1371,131399223705648),(1372,1085473625552068770),(1373,7674638256168252833814),(1374,218256749289476),(1375,8523620444),(1376,7121289990348714803263),(1377,64875347238962),(1378,450580),(1379,1825610005946730888148992617971740),(1380,633902377326298265033976938658),(1381,62126769553453),(1382,3221561380),(1383,495452590638030889),(1384,794715),(1385,283757016315666440),(1386,72544330867513709645070502),(1387,69826572197929),(1388,62126769537065),(1389,671773),(1390,237590),(1391,450589),(1392,139648446742583),(1393,6174760980),(1394,101167217287265),(1395,64875347238931),(1396,6174548027),(1397,19),(1398,6174498845),(1399,6510215247),(1400,6510305348),(1401,604173076889564994062798725297),(1402,9002880406064719110308),(1403,531470389923471382),(1404,450568),(1405,8523595841),(1406,463924642386993193),(1407,62128917282895),(1408,981897982156210240),(1409,663629),(1410,1013429776952729733),(1411,6778650665),(1412,130299712094288),(1413,869299193969549462),(1414,734156016010969188),(1415,65543),(1416,3252265),(1417,69826572492860),(1418,335894),(1419,76774722469722402436710526),(1420,62129185767492),(1421,794704),(1422,117268165960611931365933084),(1423,454893802491289620),(1424,594278925824170941534547869856),(1425,13429734148748914294845),(1426,572024230804594735),(1427,572022030170726447),(1428,1220616),(1429,722989929860829607499663720452),(1430,73751559392992931148497044),(1431,8265123243004034801759),(1432,33852284393686771224117264),(1433,604182446138422438739300499484),(1434,9002880406064719110292),(1435,8302030241948725649460),(1436,450601),(1437,77077913330981370322133154),(1438,292768064330915862),(1439,4501537032622733500475),(1440,77077913344508114605703313),(1441,6174416941),(1442,531481387455406087),(1443,4353895502396998885398),(1444,531481387656945711),(1445,335877),(1446,531458295094239270),(1447,59380540940324),(1448,3726656676937343221764),(1449,531481387456012367),(1450,335892),(1451,77380661380308928101482672),(1452,59380540940356),(1453,2751774756),(1454,77380661164111953577566384),(1455,8117288054694178029629),(1456,9445881516150925017278),(1457,56631627014151),(1458,12684107838),(1459,5369282601),(1460,668511197555191278732404981766),(1461,67077457453101),(1462,4501537032623471607829),(1463,8523358267),(1464,108312969494662),(1465,454914694219014180),(1466,532539),(1467,19345063877848428137775132),(1468,3691323399),(1469,1237033),(1470,1157565304919687264),(1471,6375858196),(1472,1026940575633997924),(1473,9408924972108949561510),(1474,9408708777335999340706),(1475,1148548761762906235),(1476,14610325770565971460142),(1477,64874877435942),(1478,4353895502396931825702),(1479,33853944789827131569438764),(1480,38387896282776601784696910),(1481,15053047628335000698926),(1482,5172633490890096238072543470485671),(1483,9445818460806795624557),(1484,794718),(1485,6174761020),(1486,633902376256387107658707255456),(1487,69823350833199),(1488,8892375605650314944687),(1489,981902380337037398),(1490,1040481),(1491,1148548762098712766),(1492,91811972677640),(1493,6174761028),(1494,981897982156111924),(1495,55530034888709),(1496,463901000940683272),(1497,62870636594536924620898437),(1498,6510313551),(1499,77077322904561123924902045),(1500,9003096601389706879145),(1501,572024230267830327),(1502,13355221033),(1503,27203708975713965023117358),(1504,906210194089666827543604756526),(1505,62129185620016),(1506,828761848178442340),(1507,6510329873),(1508,8892375604548789969060),(1509,1098981675520925859),(1510,9261364504478491115668),(1511,999917328870326343),(1512,999917328869679127),(1513,70126220933327874010955926),(1514,62129185718340),(1515,62129185759300),(1516,77380144655277889709932689),(1517,6644531220),(1518,4362469421),(1519,77380661420845722727334094),(1520,73751411787513494544556165),(1521,968389929234120836),(1522,66498484090639526938181777),(1523,9445881521099398168751),(1524,117658213859349),(1525,15053002578593220976646),(1526,6510207044),(1527,8412548563055132721192),(1528,745501),(1529,531481387657076783),(1530,6778798157),(1531,14646949005897947717636),(1532,64875548565554),(1533,794703),(1534,12027736550504988786756),(1535,255033179546539802133392408580),(1536,531481387455881295),(1537,7084310912915574169664),(1538,5436383252),(1539,7121271975400583848105),(1540,101167217287260),(1541,1148538315999994054),(1542,14647174208971610841094),(1543,4362526758),(1544,6778748933),(1545,77077212210541897152167974),(1546,67077457584181),(1547,14966907031),(1548,119859250946199),(1549,119861130453143),(1550,69823350931511),(1551,62129789771824),(1552,508962287794004021),(1553,7584129084),(1554,6778568712),(1555,7584096350),(1556,62128917282833),(1557,531485236082262095),(1558,531486885349703759),(1559,1085493417432424617),(1560,3394552232119497703428),(1561,8523751521),(1562,12684615772),(1563,73753367372096930460377261),(1564,8523620412),(1565,9003096605238333579428),(1566,69825297309758),(1567,6678478045741919027240),(1568,69520355926838176094994600),(1569,981897982156013608),(1570,6778798116),(1571,7583858705),(1572,69218308948382454345678912),(1573,1035925232349929606),(1574,8449437547608159789189),(1575,6778748948),(1576,6174548013),(1577,131404458352758),(1578,3557007382),(1579,4501537032622733451317),(1580,9445881516150320775343),(1581,10846928735012546469897),(1582,9445881521099398504670),(1583,9445881514501254799550),(1584,9445881516150522241214),(1585,105011279749170),(1586,3557179421),(1587,64875347238965),(1588,77380144857964063606808745),(1589,77379554490089513994952861),(1590,999917878962176135),(1591,4362526773),(1592,73753035317191154062360708),(1593,180241),(1594,69826572509246),(1595,69826572509239),(1596,2751627281),(1597,2751701009),(1598,999919528229519510),(1599,1040457421158785193),(1600,12819243073),(1601,9408852908469007302810),(1602,1153061706366836926),(1603,3691151368),(1604,62129789476881),(1605,131957301805245),(1606,999919528296767623),(1607,1062977070777794597),(1608,128108541542441),(1609,77380661380308926557970608),(1610,999919528296767638),(1611,69823915520293541906776200),(1612,824256599484260375),(1613,884827),(1614,633883637721715641268915421344),(1615,727944410211952903635519995927),(1616,13503584177088541343783),(1617,9408708772936610529430),(1618,72846303919357355160314006),(1619,59379802447925),(1620,201764276387884),(1621,67623992074276),(1622,8449437548707872800916),(1623,1819489987679658030),(1624,1031424932129874068),(1625,756690503667785768),(1626,8187953229),(1627,549710667369995814319500083332),(1628,123157382692885),(1629,1144046262788145329),(1630,51682885427238),(1631,17047142519),(1632,50581561843748),(1633,1153061707239112815),(1634,631417429234169237390098710688),(1635,1031427681043259561),(1636,1040457421293019305),(1637,29319771904421380357472300),(1638,6510116924),(1639,51682885484599),(1640,8523538514),(1641,8560068465856640852101),(1642,73752924623204367514050724),(1643,50581092057133),(1644,131957436235919),(1645,77380513590157164810723488),(1646,8523251547150365376681),(1647,14362787959),(1648,712745),(1649,531478638207057970),(1650,963856088674582614),(1651,999917878962077704),(1652,4169455095902789337094),(1653,9408852905719624155286),(1654,77380144799411770892746909),(1655,62127776063527),(1656,9408879915220948369577),(1657,279804977871408416812245041188),(1658,8523726935),(1659,4686004479955556556822),(1660,9445881521098123239623),(1661,77380661380311125580972207),(1662,30829305680793252013326340),(1663,2140029502323630850052),(1664,277332120254906584634660798468),(1665,71939646596753318401589398),(1666,1071983720276615337),(1667,1008926177124515936),(1668,3320765255821304053764),(1669,77378373754336014173970577),(1670,4353927053983005065238),(1671,999917878961954963),(1672,981897982155915292),(1673,8560118009301034123397),(1674,9445800424966601416864),(1675,8707908163811694452869),(1676,423388948615282714),(1677,4686022498755535536207),(1678,217708805865540),(1679,218254601764868),(1680,508963388110798895),(1681,9002857885317668872356),(1682,8560329705974398263431),(1683,405366852047486982),(1684,8781690634857772146857),(1685,434217),(1686,1071983720075411495),(1687,14832099436),(1688,28715308994614063085436932),(1689,4161200166),(1690,56629010030633),(1691,4563935285),(1692,463901001410486289),(1693,531472589483655223),(1694,8523224525002711048342),(1695,62126769496111),(1696,10847144917140509089798),(1697,27447697414),(1698,35738154803237),(1699,11207573545),(1700,4686022498755535159343),(1701,60814756975272601977334515503026651196),(1702,572019282331312175),(1703,77076142245378715320344630),(1704,51132458647620),(1705,633883637574137177382560465053),(1706,9039904516195933970589),(1707,42372976196676532995588376372647837832),(1708,139648446742549),(1709,123155772080149),(1710,32945590042491546430193692),(1711,274855634311405921422960656412),(1712,58337644494428668788285602),(1713,8892375605650314879142),(1714,58337681405931764137042065),(1715,4686022498755535536175),(1716,405366852517273606),(1717,9003056068993060470933),(1718,572022031244574771),(1719,1013431426018943123),(1720,62129655373872),(1721,73751153519582914949652628),(1722,30829305680793252013350916),(1723,73753330478608783041462404),(1724,77379554359464781218594973),(1725,98965710602249),(1726,98965710602262),(1727,8301845569623447470102),(1728,1476558855),(1729,60150848751903525773131908),(1730,418877650191630380),(1731,2398360480549229871108),(1732,77380144830940816776495277),(1733,103912037032037),(1734,67625468534804),(1735,628946084029577244935070228630),(1736,270245116042616837),(1737,53331011706888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755655,get4 s2755655 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755655 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba120c2410b85 0x18843f74caf84ee 0xb4e0c182d28fdf 0x4e26cac1b703d5) (w 0x146426345178a2e 0xb2448a834101a6 0x365e03281ea8a33 0x34f263ec56718f9)) (q (w 0x1a7445b4d3d862a 0x2ede0b28bb69b33 0x153a1dac3b515e5 0x1ab450a44bd897a) (w 0x285618c8d608a9f 0x3312579c3171939 0xc645ce4c9d8632 0x247e0b2891e973b))) (q (q (w 0x354a262c6f90989 0x1abc69d4cc5862e 0x28ae1898a2a9a77 0x26e25c6c1c11719) (w 0x1a7467b49b98d5e 0x1b5e36c86d699ef 0x13121dac3130769 0xd5c07544c5862e)) (q (w 0x1b663568b8c81d7 0xc425c6c3e309a5 0x3843d64d538d22 0x366e07087bc9ac3) (w 0x1b8a6cec44d07dd 0x24a41394d9f8706 0x18d42ef4da1852e 0x368e0bd817f0fe2)))) (q (q (q (w 0x9ce34a82c904e5 0x36960e888e30612 0x284a6d3c2690415 0x18e43364da982c2) (w 0x5f40bd830c9b57 0x36be0eb82289b5b 0xec25cfc271173d 0x8a2657c3af195e)) (q (w 0x7443e24db184ba 0xf6c1eb88408f8b 0x369e6d38d049083 0xb6215dc2bb05a9) (w 0x36ce1a68d459a8a 0x7c41fd846d1711 0x21aa1fdc6a709ba 0x964446486b8006))) (q (q (w 0x1a9c1fd81f109be 0xebc141890883e3 0x4c400a43fb8766 0xcc01780b089bf) (w 0x43625f810c911b 0x12fe143828b0f21 0x10242f2848300b9 0x102638886d680bb)) (q (w 0x27fa36bc7391725 0xae454e49ff8bfe 0x2e2615c8b46953b 0xf2a5c9c9b305d9) (w 0x49a6dac2ad0632 0x36e60398db781be 0x31726c9c06f1b25 0xe7462f4dbb8abe))))) (q (q (q (q (w 0x5ec6a74dbd8c8a 0x2cc3c84d4f82fa 0x2d7618b8b5c9b7f 0x2d526e0c0d70245) (w 0x17fc5a74dc381ae 0xa7614e82289b8b 0x78e535861f03c5 0xc226e3c39b0639)) (q (w 0x2f2c3e54dc983b2 0x1d2610a87489797 0xecc1d7828306e5 0x16fc2cf85f29b97) (w 0xf742ff81810b86 0x1c452c865d03da 0x6c417f4a598512 0x3736242865685ff))) (q (q (w 0x20726e7c3910dc5 0x2040a74c499892 0x28605083b28103 0x16aa6e8cb090b75) (w 0x7c2d94dd3804e 0x11342dd4dd5803a 0x36440934dd788a2 0x1aae57b86aa9b23)) (q (w 0x107257bc06b175d 0xdec3554baf80d6 0x74421c41098212 0x1aae5aa87f68873) (w 0x1cea6ecc2610411 0x1fd2147c28f0e16 0x191a6edc80706fa 0x99c2ed8ddd88fe)))) (q (q (q (w 0x1bcc3478d5309f6 0xf8c5eb4d538de2 0x1774494822897af 0x1a3435f86c11742) (w 0x1be431a8a7b0dde 0x58c2c949298736 0xc546ab82e49bbf 0x355e16181d1033a)) (q (w 0x2a026f0c0f70245 0x1bf46354de38c6e 0x379e34484f29bcb 0x13ea0f7c1ef0795) (w 0x6cc2174de9896a 0x37ae2ff8c14885f 0x76a6f6c4470c1d 0x37be2ef85dd00b6))) (q (q (w 0x103a6f8cac51041 0x2f4420f4df398da 0x37d60378bd1824a 0x109c07c80ff0e25) (w 0x24444094df7937e 0x16c1884df9929a 0x37f64ce81269bf7 0x275a6ffc4b7101d)) (q (w 0x37c45e4e018abe 0x38161f18b589c07 0x292a703c0e712a9 0x36ba525c3f30c3a) (w 0x36be2cf85e502f6 0x3522704c1671bf9 0x1ab45a34e0b8722 0xae43f34b478572)))))) (q (q (q (q (q (w 0x38361c7890a8fcf 0x462707c93f0241 0x13ac2084e11800a 0x18fc20285dc8823) (w 0x45c08a83d49c27 0x22be1ab88ae9c2b 0x6e092801b0241 0x385e6288ae90e65)) (q (w 0x484093803f16a1 0xbc1044b519822 0x1faa70cc1a10b82 0xb4a02dc88b00b6) (w 0x17fc36942d386aa 0xfc00f8aa69c37 0x48409384d509a2 0x10402185d09c3b))) (q (q (w 0x2efa70fcb63024a 0x3525dfc98915d2 0x388626182cb022a 0x49415f804119fd) (w 0x2cf417d82f70036 0x13ca59ec6a315ce 0x2082711c3d707b2 0x12dc4184e25896e)) (q (w 0x296624f8a589c4f 0x38a635b86b50929 0x90a715c1990409 0x37ac2df4243805e) (w 0xb6416a81810cf6 0xf843f94deb869e 0x5fc2f04e2d929a 0x14ec21d4e2f82f6)))) (q (q (q (w 0x5fc0bd85e49c63 0x38c629e8e309c67 0x106a71ac4451aa1 0x234c600cc0107ee) (w 0x70c1fe85d29c6f 0x12ec2684e398d5a 0x38f620784fa9c77 0x2f2c2688343130d)) (q (w 0x261c2684e3f81ae 0x5f471f82ea9c83 0x273a71fc7cb02f2 0x18644e7c17f02f2) (w 0xb8c0934e438b7a 0xfd426e42e38242 0x5e410c8e4287eb 0x46427d4e4382fe))) (q (q (w 0x62607381889c8b 0x391e1ef86071111 0x1db2724c52d124d 0x119c70e4e4b80e6) (w 0x4043c44e4d8aee 0x1b2416a4e4f9176 0x14b44be46c98cf6 0x116422680b89ca3)) (q (w 0x114405c4e5387de 0x394c2e1861912c6 0x3847204e5382c6 0x5c72ac5370686) (w 0x395e0048013001e 0x1fc43c48313146d 0x5f4009869d0d46 0x39660bd800f0012))))) (q (q (q (q (w 0x2400980f305c9 0x2b143c440f382f2 0x38407983131cb7 0x4c0048e57002e) (w 0x261c4f440f3801e 0x395e07089878a6e 0x3cc3b88e5d86a6 0x3c0098009002e)) (q (w 0x80c1008e5281e7 0x308c3b74201863e 0x3c00980090d36 0xebc64c87888407) (w 0x2a9a43bc8770242 0x5f443b4e5f8912 0x3c009800902f6 0xacc03d8e5290ef))) (q (q (w 0x23dc3c782011962 0x390c43b80d7178a 0xea41018c230fc2 0x5fc0bc82190c9a) (w 0x3cc72487dd043e 0x80e00780130012 0x1db45e2c073190d 0x2bd418c80d70f12)) (q (w 0x1f8434d8bcb05da 0xb3c0bc817d1846 0x80c3e980f306ca 0x80e009800f0012) (w 0xbb406b8af51cb5 0xd0c34d817902fa 0x3c00980090406 0x80445e878e9ca7)))) (q (q (q (w 0x48464c83b08403 0x804691876d050e 0xbb406b8e530ee2 0x193434d8e431796) (w 0x5ec0bc817d0432 0xb3c72487dd02fe 0x3c009800901e6 0xec2079c2030686)) (q (w 0x28d460f846903fe 0xd441a389ad050e 0x18044be85250ee2 0x7fe00780130012) (w 0x41407d8dd519fd 0xd1c09081271a7e 0x1e22100c60106a2 0x7fc3e38201062a))) (q (q (w 0x3c00480130ee2 0x24342668b1883ff 0x2fe4486c6010cfe 0x4c3b887890d46) (w 0x2b5251ac00f0012 0x338a56ac17f02f6 0x166c3f7890d0996 0x2b543c5869f16b2)) (q (w 0x1db41438c1f0c3a 0x19340ff8a35062a 0xd1c3b789ad0c02 0x24009877106a2) (w 0x255447841ff801e 0x7fc17280d70402 0x1dbc1a181790ee2 0x7fe00780130012))))))) (q (q (q (q (q (q (w 0x396a100c9551b59 0x804009800f0012 0xd0c0bc82e501ae 0x1fc437d89f88403) (w 0x132e5618371071e 0x243417689f98d0a 0x1db43c48bc501ae 0x396410083190626)) (q (w 0x1f740bc817d03fe 0x4c3b783431c92 0x80c079800f0012 0x7fe25b87d881e7) (w 0xb4451240f381e6 0x2c64611867d171a 0x1f54101c3e30403 0x3c009800901e6))) (q (q (w 0xae44fc8e42921b 0x27e66a785e90d46 0x1cc09180f71c9d 0x1f844fc876d01ce) (w 0x5f410c864d121a 0x1e1c07987d502f6 0x3c0098009096e 0x243672487dd0752)) (q (w 0x1a3c3798ddd09f5 0x46456184cb06e2 0x4c37d8563043e 0x193415c82f1001e) (w 0x1e2c34f8e490fba 0x12dc3c380f30faa 0x132e00780130012 0x22ec3b680f70a89)))) (q (q (q (w 0x39c26587891a9e 0x5ec0be8219121a 0x3c07987d50752 0x21da10cc0130012) (w 0x8643b880e7069e 0x4c00480f30faa 0xcfc3f84219801e 0x2407987d50432)) (q (w 0x23c2265c00f0026 0x2d5407b87c7062e 0x3c00487890242 0x1f5407384cb0026) (w 0x3c009800901e6 0x31d45bf8a488997 0x1fc429087708a8b 0x132c07987d50432))) (q (q (w 0x3ce00780130012 0x8666e5835106e5 0x10e43b78a970f15 0xdc410c87891962) (w 0x1db407387d501ae 0x494031871100e6 0x3dc09080db01ca 0x3cc1eb83d919d6)) (q (w 0x9dc1a387328433 0x8641d883af0506 0x39409280630e1a 0x33ac07b812101b6) (w 0x86607983d907ae 0x10c410c8e491a0d 0x86607984370856 0xec414181011679))))) (q (q (q (q (w 0x8643bd84cb86fa 0x1e2c30e8d2890ef 0xf5c1ed88ed0dc6 0xec4143876d01e6) (w 0x23c629a8e4691db 0x3940318713084e 0x1564090812501b6 0x14fc27d80f70aa2)) (q (w 0x1dec07983d907ae 0xe0c476490d8432 0x1e2410c877b121a 0x30b4469421990ee) (w 0x23b61c7878890ef 0x243606d80e50e21 0x1f54688836510e5 0x35c073887381c2))) (q (q (w 0x1db41c7878916aa 0x10c410c8b010bd2 0x27e6079842b086e 0x17842ee82670c91) (w 0x28d44fc85f4946b 0x3cc1eb84310daa 0x74456ac64d07b6 0x3dc4db4b1991da)) (q (w 0xc5c4708205183f 0x10dc10c8b0115aa 0x6bc65d83710856 0x85c51a89f9059e) (w 0xf5c58c85e50c92 0x3cc21886d507b6 0x23b2470c8ed0c9a 0xdc447087d50872)))) (q (q (q (w 0x193451a89f90bea 0x3cc21883d707b6 0x24e458548e18daa 0x2c04039838f0f12) (w 0x10ac21b84310432 0x27e63b6837101e6 0x23242e18c8b0791 0x2a5c5c0870f033e)) (q (w 0x366429f8e230b16 0xdc41ea83db0c9a 0xc64470878b0c3e 0x10c410c8b0113f2) (w 0x2326079842b086e 0x2b5634d8a970edd 0x2326470878b1192 0x2b564708ad50f15))) (q (q (w 0x285418481ef1a45 0x2b5447683190586 0x86458089f91192 0x3cc21584370862) (w 0x152c23741ef86e2 0xf641ed82c30d32 0x7bc68388e10f16 0x3cc21b842b0862)) (q (w 0x1acc4de446f91da 0x1a6c3b7852d1193 0x10dc0f78d0708de 0x7be079842b0862) (w 0x11be30f84a11b31 0x23843c581ef0faa 0x238603985b883df 0xd0c1b289d5002d)))))) (q (q (q (q (q (w 0x10dc21882191602 0x28ca476c0f30856 0x10dc218842b165e 0x1db24fcc0f303de) (w 0x170c0cf818103ce 0x17fc3288b810d36 0x10dc1ed86cd137a 0x3cc215843107aa)) (q (w 0x1db413789de95ab 0xc4c18381d10792 0x14dc68881650232 0x13ec0d889f915aa) (w 0x31d430e878b0bca 0x1acc519853f0dbe 0x2c041ec83d707b6 0x10ac21b84310432))) (q (q (w 0x23b434e81ef01e6 0x39c7258122860f 0x13ec2f280f703a2 0x31d429f861d0f16) (w 0x319c3c48a33118e 0x3cc1ec83d707b6 0x1a7418387d503de 0x158c46a8d0683df)) (q (w 0x10c421b81ef0ef6 0x21ca183c0f30856 0x48408c80d710f6 0x10dc21882191602) (w 0xc1c27d80f70856 0x21ce07983d907ae 0xf843ea8b9d0ed9 0x164c5c6848501ce)))) (q (q (q (w 0x244c2d5851f0cfa 0x59c30083e30df6 0x2c041f18c470f1e 0x10ac21b84310432) (w 0x7bc3bd80f3060e 0x7bc27f84f283df 0x3cc18383d907ae 0x32aa0f7c8730ede)) (q (w 0xc1e4e68355031a 0xd2c1ac8d6711a5 0x17d2294c5390a52 0x14e62f285dd03a2) (w 0x10c40f784b71745 0x21ce07984370856 0x177243dc55d18d9 0x1a3435f86c11b42))) (q (q (w 0x1bdc62e86350bd6 0x1a6428d801491ab 0x170a476c59f080a 0x26ee16d89139376) (w 0x28da4fcc6791279 0xb0c1898a3b00ae 0x346c2948a1c95ab 0x14a630086b31236)) (q (w 0x133a58cc5371811 0x14c42bb45558aaa 0x10146f14b2f8922 0xa6614c89fc9703) (w 0x8a2636c67b1439 0x2ec2655c8530592 0x18c5874bb180e6 0x1cc5e84cb18e1a))))) (q (q (q (q (w 0x2c5e08a8b1699c7 0x5124d8c0631361 0x4e2688c0cb019e 0x10ba288c14f0a22) (w 0x18243694d298692 0xcd40a74d4f86b2 0xab41034335828e 0x1bdc5ab4da18632)) (q (w 0x1b3440f860e9b97 0x121c3ac87610d6a 0x1dd429684910936 0x377648483b09bab) (w 0x2c442968dd50aed 0x11e42278bac9bab 0x129c5d644798a16 0x14f4046450b8956))) (q (q (w 0x9ac04f408d885a 0x27be4f786ee84d7 0x2ab23e6c7cd0bc9 0x6146794de380e6) (w 0x388e6a188bc99e7 0x2eb25ecc16117b1 0x1f52721c4a50952 0x78a725c117022a)) (q (w 0x36620f1c8190c02 0x2dac5354e4f8c3a 0x15442ac849511a6 0x22ac52483910712) (w 0x28f440a86b3118e 0x6ec3844b6b9032 0x1c2c1dd88c69ca7 0x37b42238773141a)))) (q (q (q (w 0x2bb41ac867d0972 0x39044f486cd09aa 0x1acc3d7893f0a6e 0x9bc6ca44478d4a) (w 0xc9411b83cf16ee 0xea436886cd0686 0x13345bf4d9586e2 0x147c2c9848507c2)) (q (w 0x231c6cc853f1b2a 0x1fcc03986b30dfa 0x39661fe841c9b2b 0x109c5aa84cd1a86) (w 0x1fcc03985250a6a 0x2ddc1918ab89cb7 0x1b342ff82370cce 0x18b43158e5b0da2))) (q (q (w 0x4ec0b28d950c3a 0x19341d487cb088e 0x2dac2d186b30dfa 0xe246c24447902a) (w 0x22c4126846b16d7 0x187432588c71b32 0x18343378667094a 0xd0c36886cf0bfe)) (q (w 0x205435286b30daa 0x1e4c49f8c789b2b 0x381272dc16702ca 0x231c30e86670bfe) (w 0x1bf472d83cf06e2 0x111c37e88131b2a 0x37826cac8150fe6 0x6141888737121a)))))))) (q (q (q (q (q (q (q (w 0x7b40d881b7037a 0xe54164806d03d6 0xc8c40a87f30f96 0x61469c8808830b) (w 0xac41538ab90f26 0x1fcc3e58d9504de 0x78c2238813102a 0x20543f984471026)) (q (w 0x170422b8242830b 0xf3a0f1c1a10b7a 0xafc217424393fa 0x27e64fc86cc888f) (w 0xe361c3838d16ed 0x204a69cc27f0cb9 0xa645184d95937a 0x146c36242999426))) (q (q (w 0x2042509c33d0d32 0x378629f85631732 0x398640d84b7101e 0x2c6c23385430a55) (w 0x9042f84b1b9732 0xf3c120c66f08aa 0x204472d84a90b26 0x2eb421e86151636)) (q (w 0x1a1434686bf0c76 0x398445289d70de6 0x206c1d487cb0736 0x14fc60949d783c2) (w 0x396c408852d1732 0x12c41e583d10686 0x275c404831d0376 0x12c640a81e11036)))) (q (q (q (w 0x12c41538e611541 0x2022258c81b0f96 0x3984379839b15f2 0x206c258863500e6) (w 0x231c0ab8d988963 0x35616680d493af 0xb366058c8d081d 0x1c32135c48304d5)) (q (w 0x2502241c06b00c6 0x10324a0c8110a3e 0x203a58dc88b00b6 0x1e4c0378ce7126a) (w 0x160423c8477094e 0x255464a49359282 0x14ec49f84b7101e 0x25042c08935175a))) (q (q (w 0xbf223cc44f08f2 0x24d634084bb085e 0x231a4a0c6f918b9 0x231a605c38f147a) (w 0x226c4484c8d871e 0xe361be838c9123 0x224623d84771121 0x1fca5ddc37d1775)) (q (w 0x24fc7204c959622 0x339e29b83530276 0x367a72dc7ef0b99 0x4047074d9f8a96) (w 0x13cc1f985cc9cc3 0x2022279c4b50cfa 0xac46854e6386f6 0xf9401184d29a17))))) (q (q (q (q (w 0x179c5c04e65832a 0x399e02381249703 0xc943668d5f1b31 0x357e3598a331152) (w 0x3492049c2450125 0x30c2692c59f0bd2 0x1be43254c3181ca 0x3422325c6690cde)) (q (w 0x4541864e698a86 0x1bf41134e6b8596 0x150c46942278562 0x39be2f686689cdb) (w 0x2eb2738c2330b65 0xec2739c55d0ac2 0xdf459e8c1d045e 0x39d60808808983b))) (q (q (w 0x49273bc6bf17bd 0x1be45b04e798906 0xec41178b3c96c3 0xdec73dc101075e) (w 0x39fe0b1858e9cfb 0x1bd2740c4830eb1 0x9a432444e789ce 0x2d2470f8cfe8c93)) (q (w 0xfba5a4c69f0b36 0x37e2019c03308b2 0x244222cc8130c02 0x7d2488c3e30c02) (w 0xc224d3ca6b134e 0x36c267fc6f50d22 0xc426d8c3330476 0x7442e285e3182e)))) (q (q (q (w 0x167c2fa4df98bd6 0x7ac0d885e30bca 0xf8420e865307e6 0x48a741c07303c2) (w 0x37c3db4e85933a 0x35f2744c80f1d0f 0x3fc6c340df81be 0x49413d8d8781f2)) (q (w 0x347a745c3af0766 0xdd43854d1f81f2 0xc1438a4e8d86fe 0xc42182c2c305d2) (w 0x75c0b98e8f84d2 0x167c3d485e09d23 0xba23d4c4c3001a 0xcce16183330602))) (q (q (w 0xb6c2e084730b79 0x1a6c2cf851910fa 0x344261868f000e 0xccc3d485de81a3) (w 0x1a6c2cf80cd01a2 0xcce08a840c81a3 0x17842ef831108fe 0x34434c833b001a)) (q (w 0x11ce34d859f0586 0x32c43e82df1ad5 0xcdc19d8473060a 0x167c0688699067a) (w 0xbb2068c69b0586 0x6942de82471ad6 0x167c0eb8229060b 0x344009869b0586)))))) (q (q (q (q (q (w 0x16f4309864888e7 0x1a6411482df0dd2 0x3347488311061a 0x4c34d82c30196) (w 0x177c2f0847f01a2 0xbb2066c59f08e6 0x1a6c0d285bd048e 0x8a41998e908a33)) (q (w 0x177c23f80cd0a32 0x4c06884730bc2 0x336161859f001a 0x1a6c0d48d6b14c5) (w 0x28d40ec843081a3 0x167c0688d830bc2 0x29ba199c0cd0586 0x10cc1768229098e))) (q (q (w 0x16f42068d6b0c26 0x11ce34d80050352 0x215a3d4c4b70f0d 0x29be25b883113a6) (w 0x1dec0d28a4512c9 0x76457a878707b2 0x360c5d085e11302 0x344066869b0666)) (q (w 0x3462cf82c30626 0x1f643ee85571731 0x34653780d10fe2 0x35ac1f685190c31) (w 0x6a423985c10b7a 0x5cc0bd81d907ae 0xb0c2cf85df0bba 0xfba199c0cd0d36)))) (q (q (q (w 0x186448185bd0352 0x24bc34c84c7085a 0x33434d82c30b3e 0xc12239c3330c6a) (w 0xc1634d82c30b3e 0x16ec32f86610b19 0x144c286842d07de 0x34419d8699098e)) (q (w 0x164505831109fa 0xb0c2cf81d90bc2 0xccc30e80cd0d36 0x1e1c67a877a898f) (w 0xccc30e80cd098e 0x131e18284730452 0x2c289850d0b19 0x18dc32f86610d32))) (q (q (w 0x34427e8619066e 0x16f46b583ed05da 0x11cc26381a90b82 0x1a6c161859f0452) (w 0x34618283330c3a 0x190c74888710bc1 0xb0c2cf80d103ae 0x326451640d18666)) (q (w 0x1f6471783f3118e 0x3440bd80f3161a 0x171c2d183330c3a 0x1a6c61b40d18586) (w 0x6a45ad876c8667 0x21cc3c043378302 0x131e205883888e7 0x16f400586370c31))))) (q (q (q (q (w 0x167c1ea8b7107da 0xcdc2e0450d8d36 0xc1411488f90a1a 0x177471781b103ae) (w 0x1a6c16185e11992 0x167c06884c7019a 0x75c6b18618866f 0xfb400588f90452)) (q (w 0xf5c0d485c10b7a 0x33434d82c3060a 0xcdc202859f098e 0x273c63840cd81a2) (w 0x167c066800902f2 0x3cc3f640cd8d36 0x17fc520897c81a3 0x38842e180d701de))) (q (q (w 0xf5c26188ed07de 0x3342f380d10816 0xc1634d859f0586 0x185c19bc8e30d89) (w 0x3882286c42d0676 0x146c18282df85be 0x1a642ec8e6b085a 0x34420583d70986)) (q (w 0x167c16180cd0bce 0x6942e143058d36 0x1b1428683a1125e 0x252c1ee8305002a) (w 0x130c18886990676 0xb0c2cf83d7022a 0x17641f980d10d36 0x17a440284050816)))) (q (q (q (w 0xc42182c0cd0bce 0x130400545139272 0x238c51186170d32 0xf742e185130742) (w 0x1a6c161859f1296 0x10142ec83f301a2 0x179c40280730352 0x1f0228cc0cd0bd2)) (q (w 0x7d429b834317c2 0xf742e185ff1236 0x167c28c88751296 0x6a41f9869b0586) (w 0x3342f485e7100a 0x17f43ac4305860a 0x252c403848311a2 0x146620e841b0912))) (q (q (w 0x17f624f899d083d 0xb0c7358c4d1b05 0xee078803a8cbf 0x130c188850d0d31) (w 0x258c01d81ef022a 0xf740f681810b86 0x1e5c03982871296 0x167c03e85fd0f22)) (q (w 0xfcc2f4869b0586 0x176432f83130816 0x1f606685e701a2 0x1b1447181a51ae5) (w 0x1c541888699025e 0x167c08a84c301de 0x179c068869b0586 0x30e441e4661819a))))))) (q (q (q (q (q (q (w 0x4e44c683af1066 0x1e06216837111c6 0x227405580ad04d9 0x260c1b0845b0f02) (w 0xbb42e1834306d2 0x6a41f680f10076 0x1f4044866107ae 0xb0c2cf865f0626)) (q (w 0x17542f380d10d36 0x10b420580cd0bb2 0xfb44dd8b928077 0x13bc1eb86990352) (w 0xc4418980f7022a 0x1a6c161859f0612 0x3342ec85e701a2 0x1f6182803b0816))) (q (q (w 0x35c015825f1bf9 0x2ac4f882ec8157 0xf64276858d02da 0x1a6438084c309ca) (w 0x116c228850d11c6 0x167c2db89630c2e 0x3442f4869b0586 0xec20580cd0bce)) (q (w 0x170a055c07d060a 0x2b634d81a907da 0x9bc1d8894b0fed 0x4dc71082dd0496) (w 0x39ac06888e306e2 0x6942e183dd0066 0x1a6419d86c511c6 0x2ac05681ef0986)))) (q (q (q (w 0x17a434d82c30b3e 0x17641f985e701a2 0xec216840b019a 0x92a01dc07d060a) (w 0x26040d28617011e 0xe541da8e6b1b06 0x1a6c16183130732 0x179c068807d0076)) (q (w 0x170a01dc0cd0bb2 0x2a8c01b807d9916 0x39ac6c181a914c6 0x34434d82c30b3e) (w 0x23e06685d90bce 0x1e443cb899d1d15 0xdb40a381630bfa 0xc0c27a84ff13d6))) (q (q (w 0x1ff2055c3430626 0x1cc20d81630936 0x2b60a3841d133a 0x1214059899d0249) (w 0x85c11d809f0836 0xc4407b80ad06da 0x146c28785150156 0xdc34c82ed0d7e)) (q (w 0x13041ee8033005e 0x6a400585c311f2 0x1a6c161859f0032 0x3342ec83f30bd2) (w 0xc4c18284050816 0x170a04fc03b011e 0xfbc26188ed05be 0xb0c2cf809f03de))))) (q (q (q (q (w 0x23c182840b0d36 0x354426a408f8076 0x14dc366409f8a32 0x30145b340ab8f5a) (w 0x1ac435f80ab013e 0x3bc188869906e2 0x2ec08a84c3002a 0x2aa04fc0d70586)) (q (w 0x130434c86b116aa 0x27c1eb800b01e2 0x16dc64582ed01ae 0x167c01d808f0bfe) (w 0x3442f4869b0586 0x3342ec83f30bce 0xee18284050816 0xc32047c23303e9))) (q (q (w 0xb0c1898a070236 0xb0c4cb8336813f 0x244a056c33b01a2 0x6a40788aa3006e) (w 0x2b4065809f07ae 0x10342198c1b0d32 0x167c1848a07061a 0x3442ec869b0586)) (q (w 0xde01d80cd0bce 0x12dc04fcb550ff5 0x2ce25b8be9015b 0x1f208dc0590235) (w 0x1fea03ec69b05b6 0xa1c09bc4b7159a 0x17a425b87fb1062 0x60403e82ec82db)))) (q (q (q (w 0x1c06583ef02da 0x16420684290236 0x179c34d82c30b3e 0xdc189803b019a) (w 0xec06b80ac80fb 0x215a056c0cd0bd2 0x12dc3fd883115ae 0x2b4176836911c6)) (q (w 0x3442f4869b0166 0xdc189803b0bce 0x3342ec807d0622 0x6040b6407d8586) (w 0x33401b831300fa 0x12dc42a40378076 0x179c01d803700fb 0x75c7474037819a))) (q (q (w 0x34416182291b5e 0xee01b80cd0bce 0x2604056ca651b5d 0xc4c59a899706ba) (w 0x179c068869b0586 0x3352059c037019a 0x192208dc69b034a 0x69457a416d91c6)) (q (w 0x7be34d83951302 0xb0c1898dc914ca 0x179406685e701a2 0x9b601b859f03b2) (w 0x34443e8a6703dd 0xb6e18980cd0bce 0xd744c083630159 0xb6c06584731546)))))) (q (q (q (q (q (w 0xb0c18980b304da 0x3342f380d10d36 0x370c40240ad806e 0x2ce06685e70bd2) (w 0x11cc065c11714bd 0x179c16180b314c6 0x2d9417640b3819a 0x21d447181a504db)) (q (w 0xc4430e8371118e 0x1a6c161859f0bca 0x2b441d803701a2 0x2ba216dc0cd0bce) (w 0x1c7c3e0870b0a6e 0x6417688291306 0x11cc0c0822d04e2 0x75c0ec81e913be))) (q (q (w 0x34416182cf0362 0xc0c16d42dd80e6 0xb0c2d182dd0a26 0x1cc056883b0d36) (w 0x3342f385e9100a 0x215405980731652 0x179c2f48805096e 0x158c27f40b3819a)) (q (w 0x370c710833d0d8a 0x27d434c84fb0a2a 0x215405981150986 0xb0c2cf8805096e) (w 0x3342f485e70d36 0x33ac36240b3806e 0x1a6427f833d0a36 0xb6e26189f51c42)))) (q (q (q (w 0x179418882691305 0x6040d887b705da 0xb6c09b89df13a2 0x2dec14384b70586) (w 0x3442f4869b0b3e 0x2cc01b80cd0bce 0xdc46a38310826f 0xb0c1768343075a)) (q (w 0xc42134c2870d36 0x6c402e85e502da 0x7b40f3847300be 0x167c0c081a9034a) (w 0x3342f380d10586 0xda401d405d806e 0x174134416d86c2 0x2cc143813716f6))) (q (q (w 0x167c08a82da80bb 0x4de01b869b0586 0xdac37785630e09 0x1b0418885d703b2) (w 0x17a4161803b11c6 0x2b406685e701a2 0xb6e6b0898684d3 0x17a41a1816d0f5a)) (q (w 0x1a7462942dd819a 0x201c2f2831105bf 0x694239826903b2 0x167c16e82ed0352) (w 0xdc2f3869b0586 0x12dc2f487fb026e 0x120c1fd42dd819a 0xbb40928aeb0686))))) (q (q (q (q (w 0x3dc08b84730352 0x1743fd813705ba 0x179c34d82c3096e 0x17606685e90166) (w 0x14dc16ec3531c81 0x46c25a899e860b 0x18fc3748c430d32 0x231c4038c7d04d2)) (q (w 0x1794188861d06e2 0xc143d68c3f03b2 0x167c6e184b70ff6 0x17a401b869b0586) (w 0x255402e80d7019a 0x1fda01bc05d01ae 0x2b406685e916f6 0xf419181c880bb))) (q (q (w 0x6a40d284730076 0x179c2e382f10302 0x395c3d9403b819a 0x2b41a1816d0393) (w 0x4dc01d82ec82db 0x12dc418869b0586 0x17a43fb816d00e6 0x2b4059805d019a)) (q (w 0x3c4239403b806e 0x370c01d405d81de 0x2b406685e90fee 0x12dc3fd4037806e) (w 0x2b65368a848077 0x1e4a059c07303d6 0x149468c40cd917a 0x140c47d41378972)))) (q (q (q (w 0x1b7c129865108e2 0x112434e83ad11a2 0xd3c45486b3182a 0x94422188d282db) (w 0x2ba41d983af0da6 0xc946ae41d998a2 0x352c22488b284d3 0x1acc34e88a90d9e)) (q (w 0x11c435986d10a06 0x21ca191c8c71466 0x1a6c0d482e9058e 0x104c3e6433785ca) (w 0x19f42cc84e107e6 0x1fda19dc5b30b5a 0x1f4c419883b11aa 0xf8c4a587c6867b))) (q (q (w 0x38cc58685eb07e6 0x171c1b5cda30c6a 0xdb607987ed0daa 0x24f41fb860d1b09) (w 0x17c3f08c251c0a 0xc646d082050bda 0x1f2c0e087c7055a 0xbdc69a8681057e)) (q (w 0xdb43f28ac31146 0x3cc3f6817b02f2 0x1f3c1b881010d46 0x1f921b6c3970736) (w 0x3cc3f686d506d6 0x29dc65088b086d7 0x128c21043b58d3e 0x135425d852d0906))))))))) (q (q (q (q (q (q (q (q (w 0xff46a188bd171a 0x1cd43af877d076a 0x166c6008759084e 0x1a7c1f189ad0ec2) (w 0x116e2578dde87f7 0x13543c780170a3e 0x1f742b188bd060a 0x2400984d50a5a)) (q (w 0x138607987ed001e 0x39c3e5869b04d9 0x5e40be84e101ae 0x3cc1b583fb0fc2) (w 0x2034176426d8daa 0x39c26687cb0d36 0x5fc0bc817d01ae 0x17fc54d44e187ba))) (q (q (w 0x5e44ba897d0f96 0x58c5a0417f82fe 0x1f74277c56309db 0x5c0bf851f0a5a) (w 0x138445e83050f1e 0x3c004801307ba 0xdac1fd87e10fda 0x13ca0bfc6d501e6)) (q (w 0x2cbc2678bbf04a6 0xec42968bed15e2 0x1bdc37387dd09fe 0xdac34f817f04da) (w 0x7fc07987ed06e2 0x97449740f38fa6 0x332a0bfcdcb18ba 0x225c2b985750a46)))) (q (q (q (w 0xbec6a082fc83ff 0x243425d8b8c84bb 0x1ac38f87230e0e 0xc5c603426d80c6) (w 0x4544f389f4860b 0x362c1e4436b8fc6 0x341415581671026 0x1bc3f98793062e)) (q (w 0x303445a43fb80e6 0x125469386cd083a 0x3e407f8151026e 0xe0c40583fb024a) (w 0x18943138a3d06e2 0x220452488090c3a 0x193435988851b32 0x1b6c34e8887096e))) (q (q (w 0x1cd445a8e4682a3 0x2c3c201874d0e9e 0x187c31284b70aa2 0x2d521fdc69d1102) (w 0x341436687f3099a 0x107420f88130c9e 0x187435983fb184a 0x5460a8864d147a)) (q (w 0x187474185cb1029 0x2c446ee43fb8c9a 0x1ccc0da890c89e7 0x12e42928ae909a2) (w 0x1c7c39187210e62 0xeb20dac2351092 0xddc35e869d167e 0x1cc438586330972))))) (q (q (q (q (w 0x65438f87690b3a 0xddc1198e8a86ef 0x277c0da865904ae 0xf7c6128287159a) (w 0x107c244841d07ca 0x233c67f41b580e6 0x196440d861d0ac6 0x20242df85ff14d6)) (q (w 0x6d42e388ad0be6 0x25b440983dd1022 0x37fc3268c25083a 0x277c0d8807303c2) (w 0x6d61438acd0302 0x196432e841307f5 0x350c25c84d286ef 0xfee3a687530e6a))) (q (q (w 0x6d41bb823509e5 0xa1c19089df159a 0x13520dac1e10752 0x105c09343219862) (w 0x36c072870c86ef 0x104c1908377116a 0xdde1fb83fd0926 0x84c1928ac30389)) (q (w 0xd6c12a83b089eb 0x173433f84f50e66 0x19543278acd0ba6 0x13d634f8c9b0c12) (w 0x385c286c2771a41 0xc941948b688a1f 0x474287835b0426 0x1b4427a841f00de)))) (q (q (q (w 0x326c35a86091092 0x1c340708a97084a 0x24343a3872d0e46 0x39406d80030e36) (w 0x33bc287828c8653 0x196c2e9806f1686 0x1224310841f16ce 0x1a7c7238329084e)) (q (w 0x39406d870d1a86 0x32a2194c90d0e7e 0x1b3a212c62f1422 0x13d61a883ad0462) (w 0x38d448d844302e9 0x30f412c88b682eb 0x14566d180d08a27 0x104228cc6fb1b79))) (q (q (w 0x1abc086441180b2 0x146e35f8e00821b 0x22422cec4c110f5 0xe640f745b78ad2) (w 0x236003808c83df 0x15522eac0091aad 0x1a94063455587c6 0x175e3568d0c818f)) (q (w 0x29622ecc0731d15 0x352439b45fd83c2 0x17fc647462f8eaa 0xf742668ca71982) (w 0x92419a4633869e 0x96c6f7424992c6 0x36ea19ac6690bbe 0x3792324c6f70d7e)))))) (q (q (q (q (q (w 0x238c544465f8a76 0x1abe47187d08cc3 0x1af61b680f311c5 0x1a34497825b0bbd) (w 0x1b6e37d8c6a8d8b 0xbfe37982ff0bbd 0x1a0a374c00b08e5 0x140c368471b9132)) (q (w 0x4146a146b58d6a 0x26aa39fc127024a 0x1ac03187131a86 0x1854230473f8e7e) (w 0x8b42d647698122 0x3408a8e3c8f03 0x23741418b3c801b 0xe5418447cd86fa))) (q (q (w 0xc9417d47d18626 0x367419a47e1864e 0x30ec2cf81a9033e 0x1f9634d85e70ed6) (w 0x1fb603480e50245 0x1fc6235846d1b31 0x11a623484671b31 0x1a541648bb90451)) (q (w 0x8dc3038ac6901b 0x20e636886cd0fc2 0xace10d82210565 0x212612a82590ba5) (w 0x1652438c5b70b29 0x396243dc591089e 0x30043ac8aa70906 0x19ce33984b90976)))) (q (q (q (w 0x2e3243ecdf31bcd 0x1904497489181ce 0x22ce3468d2c9133 0x224a1fdc3fb0805) (w 0x2b9a467c69f0376 0x1c1c15f80c10662 0x8d41f3871f0e16 0x166c4728b590046)) (q (w 0x27bc66d82b48183 0xe6c1e883cd0476 0xad637c8b568477 0x1352198c6851799) (w 0xb0c18648ed934a 0x244e2a4875891f3 0x2b0a49cc1011839 0x11245534965871e))) (q (q (w 0x25b61f184d5171a 0x265e29285350ea1 0x350a39fc73f084d 0x1d4463c8125008e) (w 0x1d845838465084e 0x1cc1f1894b135a 0xff45fa8d688ea3 0x350c5f5499f8b36)) (q (w 0x26ae13d8bdc934b 0x446306811103e9 0x494160806b0e25 0x1a8c0808ac31362) (w 0x26ee1b8839b1012 0x92c2d181fd0be1 0x1b341a18b8f0796 0x1854045866f0da2))))) (q (q (q (q (w 0x1ac435f863b175a 0x26ec5b086f10de6 0xac437c8543084e 0x1f2c40c8aa10456) (w 0x1e0c1da8b8e8117 0x2bfc71441fd8eaa 0x5fa3c1c6d10da6 0x19243798e431256)) (q (w 0x5fe37b87cb0c6a 0x2eb44ddc40f13e5 0x279e588890893a3 0x122409280471349) (w 0x38b422c80731296 0x12dc0f085a3129a 0xf3c6e389e4934b 0x27be54b89a493d7))) (q (q (w 0xa724f8c10309b9 0x1a14376429d8552 0x21f6344887c8553 0x12ac253859d13a1) (w 0x243439b49f38a16 0x282e06b8b5e940f 0xdaa508c54911a5 0x1f544fa8d0f08fa)) (q (w 0x1214495436b8fc6 0x109c3078c9a8fc7 0x78c3ea49f58ef2 0x246c13486d09447) (w 0x33843f94a2d8d66 0x22d41198bf69483 0x287451280e51a36 0x1acc48886011192)))) (q (q (q (w 0x288a522c3e30d3a 0x202c18b883f1cd6 0x369c692861d13a6 0x204c2cf8d050bd2) (w 0x20640e881e1148a 0x20fe40d84b7101e 0x254e24289530b55 0x9bc4a94a238836)) (q (w 0xdaa4a9c8fd0836 0xab46818d1309d6 0x25344a9880b062e 0x237c2e2859907e6) (w 0x168c2f581d10bbe 0x45c2058ca486d7 0xab47358d130faa 0x17162f581d1062e))) (q (q (w 0xdac4a9c61d13a5 0x231a1b5c5c51016 0x20324e9c31106e2 0x254c682480d8d16) (w 0x1714405836b1026 0x206c25b880f107e 0x38445a8a2c86d7 0x15645bf83911622)) (q (w 0x231c3f98d990706 0xdac40d861d0b8b 0x17140398150907f 0xdac40d88190fe6) (w 0x5445d2881082a3 0x11a44fa41519036 0xf7c1f281950e4a 0x7ac5b3841d045a))))))) (q (q (q (q (q (q (w 0x17740d883f303d2 0x54432685e70bbe 0x204c2cf883f00e6 0x5461b587f31036) (w 0x1d643a78e670805 0x2c1c3b0894b08ca 0x6564d683e300e6 0xdac3f981510b8e)) (q (w 0x1bac27d4151896e 0x1dc715436b8a72 0x37fc1b5840b0faa 0xec4137828b0f26) (w 0x1a5447487cb00ce 0x206418783710596 0xc345498ca31016 0x1f521b5c1d102a2))) (q (q (w 0x17a40f1819b03a6 0x1a541658a9306d6 0x1f2c18680670d16 0x345a033c1d102a2) (w 0xa8411f8079005e 0x36940cd8207192e 0x74466485e900b2 0x8141508d7c83a7)) (q (w 0x26dc03380f703a2 0xcea0f1c06701ee 0xcee40786a10c02 0xcec73581170431) (w 0x45c19d421981ee 0x202c67882cb0faa 0x307c52a88190432 0x7440f181810332)))) (q (q (q (w 0x19c0e9881301ee 0x1bd20ccc7cb02a2 0x8a44f68641182e 0x337434886950592) (w 0x5443e5819911c6 0xec2033c06703a2 0x1bc14580a702a6 0x2892053c49f18e6)) (q (w 0x8cc51341538322 0xa0c30283b30cba 0x56433a80968333 0xec405f815b04ee) (w 0x25e38c8e8d0e0e 0x48404b871f02a5 0x204c092819900c6 0x1d4c2328402812f))) (q (q (w 0x4746a1841d0842 0x9b433e83e6817f 0x54e0938b8d00d6 0x135c04b80ff017d) (w 0x25340a980e50b8e 0x202c40c8813014e 0x25e0f08067062e 0x1af4151894d1445)) (q (w 0x1bd2053c5991026 0x1a341f980a71bf2 0x2a6431a8b830bd6 0x25e0e88151012e) (w 0x392c3ea82cb0621 0xec42418908814f 0x3dc304812515d6 0x9cc13783110cb2))))) (q (q (q (q (w 0x68466980770412 0x34942f487cb014e 0xc5c4058c890f26 0x2884682861d00ce) (w 0x54436a80970b46 0x49a053c5c703a2 0xebc0b18d6f1416 0x32dc10484ff00be)) (q (w 0x334c15080870faa 0x1af418186eb0336 0x339c3d780a706e2 0x18fc69285e90f96) (w 0xc5c4058c890f26 0x2884682861d00ce 0x54436a80970b46 0x19e6ff85c703a2))) (q (q (w 0x146a04bc80f1482 0x24bc48a40a78df6 0x122439841598452 0x24fa0adcc9b0cae) (w 0x2eb43c980d7131a 0x306431f85fd0246 0x1bcc34286c101ee 0x1bec4fd851b1aa6)) (q (w 0x6d440580730ac6 0x25c40c89ef1026 0x66603387f302a2 0x20640cc8e491021) (w 0x13ec2ed86f48333 0x1bdc6ea881083a7 0x1fcc5b086f31016 0x5440cc863500ce)))) (q (q (q (w 0x1b5437c84b08333 0x5446f0819883c7 0x28445cc4097812e 0x9c45688b75165e) (w 0x202c3f9822b0762 0x25c1b886bd0736 0x204a0ccc15100ce 0x5fe0bf85e70ea2)) (q (w 0x203c2b187f30c9a 0x20440a88067096e 0xec414388190332 0xdc41cd880b0fe6) (w 0x19e0a88067012e 0x166c5018e1f0069 0x1a143468bb91026 0x1bcc37887f30c3a))) (q (q (w 0xbc41b889e706fe 0x1a7c3e586610456 0x2d6204bc067102a 0x2d2460883eb0d96) (w 0x66c019824a82a3 0x1cca0ccc613185e 0x1fcc10ccb1104e2 0xd0c0a888130332)) (q (w 0x25c1d883af04de 0x19c40a8b7515d6 0x1f2c37b86610456 0x161c01e89d0812f) (w 0x199c334890d094a 0x17fc6f685ed09aa 0x2c4448d843d0fe6 0x36144098a0d0ef2)))))) (q (q (q (q (q (w 0x154439c87370e66 0x2c9430e862b02a2 0x1acc4638b751102 0x9bc4258aeb045e) (w 0x25c40d838311fa 0x193403388150d3e 0x8bc35c8a0c812f 0x212c37088870dc6)) (q (w 0x10f41c1869f11fa 0x14fc2b18e731036 0x25e0338815012e 0x49c09280ff1a85) (w 0x2bac21387590906 0x2fec5978ad102a3 0x25c164c8110333 0x94c1d386cc812f))) (q (q (w 0x2fcc1d8860f049e 0x2dd462888d306fe 0xcee3aa87770d3e 0xc8204bc0971bfd) (w 0x104c287436b916a 0x23c445a836b0652 0x12241fb841e8a1f 0x39407f8d1f0a1e)) (q (w 0x71229cc127024a 0x12241fb85d319de 0x143c26841c58c42 0x1cb40e28aa7116a) (w 0x1ac03184830e22 0x23c40da8aeb0a72 0x206440a869f05e2 0x39ba04bc067012e)))) (q (q (q (w 0x7642bb41c58c26 0x93c12985d283b3 0x1a7c42483b10a1f 0x15be2b788148a73) (w 0x14c42b884430d99 0x15c6262881a8a63 0x20642a581e31035 0x1fca0f1cc290ae6)) (q (w 0x78c40c854b0ae2 0x202c2968c290ae6 0x93c0a641e3812e 0xd0c60987830c46) (w 0xaac2628b211032 0x15b40338815062e 0x14fc29681e30f26 0x202c2a5881b0736))) (q (q (w 0x2cbc3ac414d812e 0x15242a1814d192a 0x1244045414d9732 0x206c2bb84850936) (w 0x14bc29f85490a96 0x5343c981610f5e 0x14bc2b980971016 0x202c3c981610f5e)) (q (w 0x25c2045c14d012e 0x2b32045c08b0a5a 0x14940a8414d84de 0x37f20f1c53502a3) (w 0x17fc0708af3044e 0x1b443668d5f0686 0x22dc30e862b03c6 0x1a7c35986fd0f96))))) (q (q (q (q (w 0x202c4088067102a 0xf82262c08b012e 0x168c5c78b0307be 0x8dc57987f30be2) (w 0x78c36886cd0686 0x1f2c26285590aa2 0x19c35986fd0c9a 0x22c04b880b1022)) (q (w 0x59c49f80cc83c7 0x202c0f180cd82ca 0x78e0458811012e 0x1b341a185ff12d5) (w 0x35e43d785370da2 0x1f2c0c28317055a 0x1bf403388150d3e 0x202c04588110d66))) (q (q (w 0x204a0f1c1e3012e 0x35e45dc87af1552 0x1bf43e584b10fe6 0x1a3445280971016) (w 0x206c4fd85630d0a 0x1bf425b880f03c6 0x202c04588110f96 0x15bc40741e3812e)) (q (w 0x2042262c53f0ac6 0x25c405808b019a 0x2bb425c8e5a819b 0x14dc4f48bdb1a9e) (w 0x23c434f87af127e 0x1bec26286f28adf 0x187451e881b0736 0x22c40880971016)))) (q (q (q (w 0x8ea2b8c06703c6 0xd7e37d835f0532 0x1824516855916d5 0x31d41b88849134e) (w 0x4ec1af881b1492 0x204434f87cb0ade 0x206404b880b0116 0x334033881503c6)) (q (w 0x206c0a888a88b8b 0xf441e486fb0686 0x9bc1fb80cd11e2 0x20442e283770cb6) (w 0x205404b880b0116 0x19c0f188190ae2 0xe6c463881a82a3 0x25c405815106e2))) (q (q (w 0x2a445d941518ae2 0x48c3c9893f160a 0x336407b8e4b0bfa 0x1bcc6a986850d82) (w 0x1bec28d84c513f6 0x1cc0c2881b0736 0x54418b87f30be6 0x37fc54b8813019a)) (q (w 0x22c40888150f96 0x78c40c80971016 0x1564295406780ce 0x2924455808b8aa2) (w 0x6e40328828812f 0x19c40487210e1a 0x3363048d3880cb 0x262c5c683f31bd1)))))))) (q (q (q (q (q (q (w 0xab42f582b482a3 0x1b5c1268dee830b 0x11c41a385e70b3e 0x220419188130c3a) (w 0x1acc3a888c709ea 0xdf4326856d0d46 0x2054033880b1012 0x39920f1c2c90fe6)) (q (w 0x1ccc38f8abd0316 0x19fc34082bf0e16 0x23d417b822d04e2 0x78c0dd8bb1115a) (w 0x1fcc404837d00e6 0x203a0c5c0671016 0x202429f8563199e 0x15b40bf82c900ce))) (q (q (w 0x206c3f9864d0592 0x19c731417f8316 0x5fe405817f0317 0x19c40481bb181d) (w 0x202c3f9817f102a 0x147c276879282ff 0x30419087af117a 0x7041fb894d19ce)) (q (w 0x166c1958bf51162 0x5fc0f086a30b46 0x38e440582c90ac6 0x30640a80671012) (w 0x1f2c54483711cf5 0x158c37b80671012 0x77a0f1c80b0592 0x81c1078377809e)))) (q (q (q (w 0x131615185ed0336 0x78c26280c11025 0x18740bf80670636 0x42440a40c18c7a) (w 0x19c40788090d46 0x30640580c10213 0x204a084c1091015 0x19ac2f685ff1c0a)) (q (w 0x1afc14b8e430cda 0x4242b186ed0d82 0xb243e586f70182 0x1082060c81502fe) (w 0x19ac24284af1af6 0x204c4a68e050bfe 0x205c6c241098592 0x2dbc4d88a0683c7))) (q (q (w 0xdf435984f5117a 0x23745b7828e852f 0x231c27a862d052e 0x5fc0f0864d0d66) (w 0x202c404837d102a 0x306060881b00ce 0xa5e238842511b9 0x2ba429a852511f5)) (q (w 0x220423882970426 0xdf435988c709ea 0x202c32688090d46 0x84e06085c700ce) (w 0x390c0c5895b0cd9 0x206c37b86490c6a 0x5fc06085eb0426 0x1082060c2c91016))))) (q (q (q (q (w 0x12144b6817f80d6 0x7f471c864b133e 0x1d84600861d0bfe 0x1a8c4a681091c0a) (w 0x1bf432680671012 0xb2440d892d0182 0x2054409859b17ea 0x2a84153822b042e)) (q (w 0xb2440d85630f96 0x13046fa418b8182 0x12142578e430f26 0x62a0fec2c90ac6) (w 0x2a8415386fd1b12 0xb2440d85630f96 0x1b6c3d7418b8182 0x2534190851f0a6e))) (q (q (w 0x166c5fa88b107ee 0x38e416486a31026 0x17b440a80671012 0x235423c861d0316) (w 0x12dc40785630f96 0x1bf425887f31036 0x4220c5c2c90182 0xab4550818b038a)) (q (w 0x203c2b188d5102a 0x1fcc40d87cb096e 0xb2406086fd0962 0x1b6c730410988f2) (w 0x203c2b1810903fa 0xb24060881b096e 0x3982084c0671012 0x202416480c11bca)))) (q (q (q (w 0x19c40483c500ce 0xf7c39f40c18212 0x107c3f880671012 0x1e4c280806f0842) (w 0x30424284af1c86 0x23ea060c1090592 0x133c1ef8d270386 0x95c34085590aa2)) (q (w 0x2b9c56186e10dbe 0xe3c351889f0e12 0x19c404864d0202 0x306060851f0212) (w 0x23b4084c1051b01 0x1544478862e8317 0x28cc1a583590ab2 0x30440c86a31152))) (q (q (w 0x20241c785370d66 0x100467e41c580ce 0x12f4086838b1372 0x49400d8a7109ba) (w 0x59c54a880a821b 0x35fc09087af01be 0x37e03388090592 0x7f61bd8acb1679)) (q (w 0x84e367822f0cb1 0x1b443a187e106b5 0x36c07084cd00ca 0x1fb406683e10246) (w 0x1a8c0da89a500e6 0x30440c80671012 0x3360fe880a80cb 0x1a140cd86f1072e)))))) (q (q (q (q (w 0x20243e585bb0b7e 0x158c060881900ce 0x6d640d8dff0592 0x1c1f9811918f9) (w 0x11341f7841b175a 0x195c2ff81b507ba 0x17a417f8e130c3a 0x1943f9859f1a4a)) (q (w 0x206440d85631516 0x37fc06080671012 0x6d624285c70592 0x8bc14bc26d0321) (w 0x289407284210cba 0x11644a686011846 0x121403281b51026 0x206c2b18a8b0b8e))) (q (q (w 0x30440c82c91bfe 0x20220dac0671012 0x30440c806703fa 0x206c0da86fb1016) (w 0x27cc16441b58592 0xc6e0da8d7d1bfe 0x1e4c28584a71ced 0x6d418d858718e6)) (q (w 0x37fc16485630182 0x10cc73b41b59036 0x48c20a84d48637 0x30440c893f0ade) (w 0xc8420a832886fb 0x30440c806311da 0x1cdc286835a8803 0xff4209890d0e8e)))) (w 0xca220ac0c11032 0x202435188930386 0xca6060881900ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,216055242866692),(5,119860593524869),(6,69521425950599287018021011),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,180229),(20,7674638256168252850309),(24,66498963705999737574629509),(25,1613965),(26,17531416839961858464342022),(27,127008962437301),(29,14362673192),(41,13825794191),(42,126457663250575),(45,1148550411634647175),(46,1080963426908545158),(50,54406163347623443939270678),(51,12282396724),(62,16107880560),(63,6778658893),(64,8117414157133615890445),(65,9887945740058838016004),(69,69825364328489),(70,8301958159064376705157),(71,69826236489765),(73,918838238302544004),(75,4686022496006555099177),(79,117659019165716),(80,364827307971584009),(83,1148541614736023735),(85,756690507493376040),(86,1080969473349263401),(89,1080969473349197862),(95,3763523137989641412614),(96,16174710836),(99,572019281995808830),(101,8523364137141049639047),(102,7084360434363492892694),(104,1966243),(106,7748474768760792842387),(111,98966851452950),(116,95507501207548605684162565),(117,434205),(121,140200619008163),(126,35666780071889218503802884),(131,38387453479846891496267846),(132,3691151367),(133,6510092341),(134,292182262238186465697248641046),(136,69825767161901),(141,8449626711987857039533),(152,9224371956933029240979),(155,6308978714),(166,11878604836),(168,8191322725117076307988),(169,454900949249753108),(172,631423172849414610433667858594),(173,1751962384836952140),(182,572013232131653685),(183,224853684822022),(184,1819524072808636460),(185,8781695141208258961583),(186,8523456582),(187,6789226075717821235220),(191,5369266181),(194,9408924972109620846761),(196,6778429481),(197,50582769819668),(199,454892702778163205),(200,10773132750418941878276),(201,10773348923201055662084),(202,56081871716393),(204,97),(213,810742502202318980),(214,1026919682362613892),(215,1026919682631049348),(218,941351286623076374),(226,98964569751581),(227,10847144907794660253702),(228,105563585773628),(233,5172633488774476053746941877870742),(236,3579082730948629372988),(237,819750800968704134),(238,1035923583082487942),(239,1035927981531652230),(241,3984915597571924541484),(247,8449478085502700003490),(248,38387527302855832113430532),(250,8523710524),(251,32946955232168386857746478),(252,27203708975711765798461486),(254,62126769496086),(255,436900844794134572),(256,62129185521717),(257,7584129077),(261,76775645023141753464930473),(265,549501284329029677),(266,220455974060076),(268,292765864904982569),(270,218256749264900),(273,572019281995743291),(275,8892402629996791210129),(276,102266259734690),(285,5192928280497533621323845277581456),(288,23386747216280086030456383016501067263988024582312),(289,633883637795466583818462560413),(292,594282855829226881257624019092),(302,727944410174865749708068012038),(303,4868293345967529398097962876371080),(308,32945590051500394952376348),(309,16040190086),(310,19663724553),(313,631419546256301607894142754978),(314,4362461201),(318,277313379838514095941117673481),(320,4362444817),(322,572022031244599355),(327,33852062992223840661471248),(328,125356473065513),(331,30527295604833428774658052),(332,633883637574137173534135525521),(334,1085469776657268881),(340,1153061708783010014),(345,1080969476235993256),(346,77077913376038258994585776),(349,32989308690452),(350,3557105669),(356,15033860148),(358,77077507502626044578029774),(361,29140413947945),(365,756690503332069405),(366,50581897191444),(367,16040583295),(369,26642669588),(370,846777897163456660),(375,828761848849604741),(378,2324537473809313357832),(379,34088551759894),(383,5192928279894509769247105644683286),(386,869295345343258793),(387,62129185398829),(397,9445881515601102094555),(400,414374051772399622),(401,4685977453959947206716),(404,54405462326307149144309781),(405,60480052568102),(408,1130504673687797908),(409,8892375604550803300525),(410,4888650045273936100151234779332776),(411,69217939977471082215030897),(412,1153061707239088283),(413,33853723392869450035855425),(414,631419243692845806467982819368),(415,8523276341),(431,5172608728159231565936791244767389),(437,1783468338493030406),(438,140200686117036),(439,103915929854108),(441,1819489987813892140),(443,1035927981531652233),(446,6641530484708331651094),(454,38385719337267581029810204),(458,869299743725289634),(459,1148524020670759074),(467,554007632735428646),(469,33551012273072582468943916),(474,110621361578704934185582662),(475,6510190609),(476,38387490413871833339609132),(477,531481387455733807),(478,13691822229),(479,434184),(481,604186074354943536044875063464),(482,14966317111),(483,819750800968704151),(490,887298196832829572),(491,896305396087570564),(492,950348591616016516),(493,124804368744580),(496,5369266217),(499,88255311515560969450618884),(503,13691822212),(504,15302434948),(506,51682885623830),(508,6778486837),(509,30830781591476279139926022),(512,54405462326311548801679369),(516,21103786620223667493201326541576912900),(518,117661570228358),(519,126457663250566),(520,126458401448087),(522,29909719169158125062065691173337661461),(531,224306412503116),(533,923326993851793540),(535,17531453724441157293981700),(536,932334193106534532),(538,71939609680768615469858967),(539,986377388634980484),(540,1040435979809628329),(541,119860593524899),(547,16624611785777595736539140),(557,77380144799411771899355281),(564,8523489359),(567,572019281995751477),(569,131951194325124),(570,161084493905996),(577,26642366473),(586,4169455102501000265774),(588,27203708975710115926999079),(592,6375858229),(603,87),(606,7919591511),(607,756683909819277361),(610,596756620619618681836570779817),(611,8560329705974398378119),(613,69826572197943),(620,33538326241321),(621,463904850171043881),(623,75566055071188231870718099),(624,125905020690453),(625,4027015221),(627,77078245444445487419154622),(630,77077913344508114605678737),(631,77077913344507014758506641),(633,35737349488681),(634,67074571878445),(642,6376087572),(647,531481385576570927),(648,465521675725580317569332691084),(649,572022030171037743),(650,127558852305022),(651,122608030015634),(652,1148541613930717359),(653,9445881507354026451127),(656,8523358261),(660,572022031446220829),(661,49483258363945),(664,67076719624269),(668,56629546983471),(674,69826572509204),(678,508950742452011053),(679,495452588557656105),(682,6778748964),(703,14905203422929881440260),(718,1013430327178879111),(720,1130525566690705558),(723,454917993693224980),(728,508962289807294500),(731,9445881502405955821775),(732,3556950024),(735,1062977070777794724),(746,631419242253950260462308360325),(747,495452587550883862),(748,35738154770436),(763,39035884347399),(764,8412530535465772695652),(765,37936372719621),(766,9003092097782495125521),(769,62129185644621),(780,131957301805228),(781,77380144857964065150337196),(793,8560320612453413462037),(803,1080995317645164718),(804,1148550411634614491),(805,4888645092304779248445423617441966),(815,72846082666534104833990813),(816,77380661380303427321823394),(817,7248240693),(825,3800470677582483324932),(826,6375989316),(853,105564391079956),(855,77075920911479125554020514),(858,6376087612),(861,572022030170824763),(862,140200551833772),(865,9003029041897000100023),(866,631425288912419899384035377314),(868,67626206666772),(875,33854018585804027250196524),(876,56628540219439),(877,77077323035185856701276317),(878,745532),(882,67076987822125),(884,8855419053362740609158),(897,745540),(899,213856219611140),(900,8523276326),(901,213858904293420),(902,218254266122244),(903,1031430430090764457),(904,222652312633348),(905,224851335888900),(906,7748447747163028619411),(909,2474746156326073295823278390738994),(910,3318043),(912,3252517),(914,3350821),(915,3186983),(917,76775645027646455489609894),(919,216057927548972),(920,213861052039244),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(926,34637837885481),(928,11073355817),(932,175375997321260),(933,490943490231140372),(935,3252551),(936,61579429937193),(938,222657145061452),(939,218259904036963),(940,217709342736460),(941,224307217989731),(942,216060880781411),(944,827483),(946,549504032302653490),(947,47153641555681391724101660),(948,72845898136035275568423069),(949,9003096605238333579460),(950,756685010740740136),(951,1026900988382969956),(952,864771401797632064),(957,1143994578694602878),(960,486444291670286381),(962,27203708975707365268570116),(963,963850593599782998),(964,819735405523927094),(965,1035908187637710950),(967,657604719426961424),(972,8523251547150365327510),(977,31888924573737),(980,117657543164036),(981,9002839869818438942748),(986,1008886589873487968),(991,8302030241949530955840),(994,70126220951341721758015622),(996,9445746396616225054880),(998,572019279445549078),(1000,58337423119986236008480930),(1003,22541464928263),(1005,14026547294),(1007,14966988897),(1008,531458295094239254),(1009,9445818464106941096017),(1010,72846562344937014544482485),(1011,30240126844950),(1012,4563894325),(1013,1148550411634647206),(1014,2751643653),(1015,34156250045217882449068076),(1016,8523472967),(1020,6174572597),(1025,1787940598146211846),(1030,72846230064824316528500898),(1035,7248289851),(1039,67076383842349),(1044,88255274414892394825711620),(1047,18135842856281024290144260),(1052,166077403462495891062828329122734188757014),(1056,574474000446768720772995268740),(1057,77380144857964065217847501),(1058,32989040254996),(1059,8449437547607555735699),(1061,8523358268),(1065,7121271975400583823510),(1070,22542538678277),(1074,26391030702085),(1077,252556090025577527100190015492),(1080,633902377437149884406499500192),(1081,80273342496881),(1083,2393604138813231428248802972516396),(1084,33853944789819433645621292),(1085,9445746397715736666272),(1086,9039940546092263465166),(1087,6936804533563372576901),(1088,69826907979838),(1089,69826907979831),(1090,8523595831),(1091,69826907979835),(1092,7248511044),(1093,1148550411634647238),(1094,7674732831760427630725),(1095,4026982453),(1096,6778667061),(1097,4353895510643671613462),(1098,8523620407),(1099,6510329933),(1100,9408970012505484394658),(1101,1153061708313116883),(1102,66498963579883003948712076),(1103,67624126308374),(1104,423386197889835030),(1105,531458844581601302),(1107,1071984270166999175),(1108,8523579452),(1109,67077793497165),(1110,463901001410486280),(1111,3691421725),(1113,1130534363857469479),(1114,26575872078),(1115,69826908110942),(1116,30240126828564),(1117,77075773310498890396647488),(1118,163857),(1119,6510116893),(1120,69826908110910),(1121,3959857188),(1122,1819489987478233126),(1123,8523726910),(1124,69826572492892),(1125,30240126607365),(1126,8892344059559182409885),(1127,463909248217456662),(1128,69827176415294),(1129,3320765255823988736044),(1130,77077913371531361771659426),(1131,9002857885867424587923),(1132,77380661164111953577566368),(1133,105015844151461),(1135,8781695141206178586793),(1136,3557105686),(1137,1148522920622260386),(1138,56631627382820),(1139,572022030372397118),(1141,4563820564),(1142,50582769532934),(1143,72846562326919316090921136),(1144,925773),(1145,69825498357789),(1147,62126769537041),(1148,828762948898177174),(1149,33854018585810625662386222),(1150,8523358256),(1151,67103316034428400521511079),(1152,10133872648),(1153,73753330478608783041462468),(1154,15905800252),(1155,32989040255012),(1156,217707664891948),(1157,531458844581601318),(1158,27179261958),(1159,8523620432),(1160,7584129044),(1161,1783478785128742988),(1163,454892702644117542),(1164,77078245444448234050519202),(1165,8523710556),(1166,6644334612),(1167,72846082535910472508784797),(1168,125357211033664),(1169,1080989267109191734),(1170,35737685082132),(1171,7584096348),(1172,77077913376038257987870882),(1173,9445818464106941382829),(1174,9408924972660719100111),(1175,1148555905367113890),(1176,161082346160172),(1177,67077793128493),(1178,292178936622176783153389289476),(1179,8117414155484147056661),(1180,8523358263),(1181,62128917299217),(1182,6778749010),(1184,9408965510005369061569),(1185,15905800284),(1186,73753035317191151377662044),(1187,50581091942420),(1188,2751643665),(1189,4698177577),(1191,50581897388052),(1192,32644317894850811370258476),(1194,1237012),(1195,125356539945014),(1196,67076383940677),(1198,450577),(1199,9999974468),(1200,9002857885867559002276),(1201,16108069005),(1202,69826907660338),(1203,2393596711172995571834372174790660),(1204,1040433780048076967),(1207,10773348929249242054660),(1209,62128917102660),(1210,6174548021),(1211,864790095776677928),(1212,4353927053983474966566),(1213,7248535643),(1214,7248510996),(1215,59380406452284),(1216,869298644079460514),(1217,851279847053607069),(1218,7084401004151520624668),(1219,4026769428),(1220,6174572604),(1221,6778650694),(1222,8301958157414907936913),(1223,73753035317191154129543332),(1224,37386952409108),(1225,131951865233429),(1226,92370050818182),(1227,4132503069207894278160),(1228,3557179428),(1229,450613),(1230,11275468809),(1232,53331817111572),(1233,1080990362929848399),(1236,6510329885),(1237,4362444841),(1238,827469),(1239,963849490866184201),(1240,450567),(1241,1220630),(1242,531454996156563478),(1245,69521536649081426923864198),(1246,67077793423452),(1247,3556835333),(1248,104465954168995),(1249,6174507059),(1250,50581561843732),(1251,55528894308390),(1252,8523260544995784310824),(1253,434193),(1254,67077793030189),(1255,1099005867796832419),(1257,6752310062980900315246),(1258,8523317277),(1259,8523726871),(1260,77380661380311127124476073),(1261,9445818464106941358256),(1262,105014636109975),(1263,3221561382),(1264,633883637795502616463772221585),(1265,100066027552789),(1266,633902376256405123706014400657),(1267,35738356121641),(1268,5503164436),(1269,42540468357467920428179198600027570321),(1272,6308945990),(1274,15053047622286076117036),(1275,68010194790013415992754316),(1276,7248584796),(1277,9408965501208202059959),(1278,869298643609600157),(1279,9003042556540749717573),(1280,1026926273660190740),(1282,633893309312739995191453434013),(1283,261234070107889670),(1284,846777897162416149),(1286,38387490413869084560539692),(1287,72846082535909922618753184),(1289,9372044992012438880411),(1290,7121294493398921978018),(1291,77380144799408473029337248),(1292,77380144799408472357863581),(1293,77379554476576516559077533),(1294,67077793423420),(1295,1071983720074371111),(1298,62129185521700),(1300,62126970511368),(1301,633902377621486702610177392800),(1302,38386789261939053112442908),(1303,8523251547150365376687),(1304,633883637721715641268445642897),(1305,8523595838),(1306,76775645027646455489872070),(1307,9408708773487305965734),(1308,846777897163235461),(1309,1148524020133961878),(1311,846777897163456533),(1313,13355319304),(1314,572019281861443624),(1315,14966317118),(1316,69826572509278),(1317,72544146377521985036869703),(1318,73753035317191151377784965),(1319,77380661366797577248817318),(1320,1022420481855627428),(1321,1022418282630906004),(1323,1085494519158849702),(1325,77380144655275690485457056),(1326,62129655119889),(1328,9261364533069014925476),(1329,8449437547608159715461),(1332,9408852906269715611798),(1337,72846082459336082153635976),(1338,66497856797758229383905413),(1339,56631627399206),(1340,572024230469492798),(1341,9408924972108614082722),(1342,10470203527),(1343,1153061708312854707),(1344,1071984270167023814),(1345,604184865318429917036764512392),(1347,819740898450972726),(1348,77380661380303427791585442),(1349,9445881505698315427862),(1350,139653278580805),(1351,62126769553425),(1352,869296994543485073),(1355,7584145509),(1356,9408924972110828724393),(1358,454896551404675113),(1359,6493974569610130817105),(1360,9408924967160811716770),(1361,9002857885867424759941),(1362,69826907979841),(1363,373841655125557252),(1364,827421),(1365,62128917086216),(1366,237576),(1367,7584096333),(1368,508942496182009901),(1369,37387422310420),(1370,31131979875570177766735876),(1371,131399223705648),(1372,1085473625552068770),(1373,7674638256168252833814),(1374,218256749289476),(1375,8523620444),(1376,7121289990348714803263),(1377,64875347238962),(1378,450580),(1380,633902377326298265033976938658),(1382,3221561380),(1383,495452590638030889),(1384,794715),(1385,283757016315666440),(1386,1148524020133961863),(1387,69826572197929),(1388,62126769537065),(1389,671773),(1390,237590),(1391,450589),(1392,139648446742583),(1393,6174760980),(1394,101167217287265),(1395,64875347238931),(1396,6174548027),(1397,19),(1398,6174498845),(1399,6510215247),(1403,6778568709),(1404,450568),(1405,8523595841),(1406,463924642386993193),(1408,981897982156210240),(1409,663629),(1410,1013429776952729733),(1411,6778650665),(1412,130299712094288),(1413,869299193969549462),(1416,3252265),(1417,69826572492860),(1418,335894),(1419,9371914363979785339006),(1420,101167217287197),(1421,9408924972111030304974),(1422,117268165960611931365933084),(1423,454893802491289620),(1424,594278925824170941534547869856),(1425,13429734148748914294845),(1426,572024230804594735),(1427,572022030170726447),(1429,722989929860829607499663720452),(1430,73751559392992931148497044),(1431,794701),(1432,33852284393686771224117264),(1433,604182446138422438739300499484),(1434,9002880406064719110292),(1435,8302030241948725649460),(1436,450601),(1437,77077913330981370322133154),(1440,77077913344508114605703313),(1442,531481387455406087),(1443,463901001746030614),(1445,335877),(1446,531458295094239270),(1447,59380540940324),(1448,55531511857172),(1449,531481387456012367),(1450,335892),(1452,59380540940356),(1454,77380661164111953510400169),(1456,9408924972110560370878),(1457,56631627014151),(1459,5369282601),(1462,4501537032623471607829),(1463,8523358267),(1464,108312969494662),(1465,454914694219014180),(1466,532539),(1467,19345063877848428137775132),(1468,3691323399),(1469,1237033),(1470,1157565304919687264),(1471,6375858196),(1472,1085494519158989007),(1474,9408708777335999340706),(1475,1148548761762906235),(1476,4353895502397200211990),(1477,64874877435942),(1478,6778667028),(1479,33853944789827131569438764),(1480,38387896282776601784696910),(1482,5172633490890096238072543470485671),(1483,9445818460806795624557),(1484,794718),(1485,6174761020),(1486,77380661164108104280064160),(1487,69823350825001),(1489,981902380337037398),(1490,1040481),(1491,1148548762098712766),(1492,91811972677640),(1493,6174761028),(1494,981897982156111924),(1495,4698177541),(1496,56628540153892),(1498,6510313551),(1499,9408852893623184072861),(1501,572024230267854903),(1502,13355221033),(1504,906210194089666827543604756526),(1505,62129185620016),(1506,3691323412),(1507,6510329873),(1508,8892375604548789969060),(1509,1098981675520778292),(1511,999917328870326343),(1512,999917328869752840),(1513,70126220933327874010955926),(1514,62129185718340),(1515,7584129121),(1516,77380144655277889709908113),(1517,6644531220),(1518,4362469421),(1519,77380661420845722727334094),(1521,968389929234120836),(1522,66498484090639526938181777),(1523,9445881521099398168751),(1526,6510207044),(1527,8412548563055132721192),(1528,745501),(1529,531481387657076783),(1530,6778798157),(1532,64875548565554),(1533,794703),(1534,12027736550504988786756),(1535,255033179546539802133392408580),(1536,531481387455864900),(1537,7084310912915574169664),(1538,5436383252),(1540,101167217287260),(1541,8855473082259449765940),(1543,4362526758),(1544,6778748933),(1546,67077457584181),(1552,508962287794004021),(1553,7584129084),(1554,6778568712),(1555,7584096350),(1557,531485236082262095),(1558,531486885349703759),(1561,8523751521),(1562,12684615772),(1567,6678478045741919027240),(1568,69520355926838176094994600),(1569,981897982156013608),(1570,6778798116),(1571,7583858705),(1572,69218308948374753267679286),(1573,1035925232349929606),(1574,8449437547608159789189),(1575,6778748948),(1576,6174548013),(1578,3557007382),(1579,4501537032622733451317),(1580,9445881516150320775343),(1581,10846928735012546469897),(1582,9445881521099398504670),(1583,9445881514501254799550),(1584,9445881516150522241214),(1585,105011279749170),(1586,3557179421),(1587,64875347238965),(1588,77380144857964063606808745),(1590,62129185456179),(1591,4362526773),(1593,180241),(1594,69826572509246),(1595,69826572509239),(1596,2751627281),(1597,2751701009),(1598,1148538315932745878),(1599,1040457421158785193),(1600,12819243073),(1601,9408852908469007302810),(1602,1153061706366836926),(1603,3691151368),(1604,62129789476881),(1605,131957301805245),(1606,8523726903),(1607,1062977070777794597),(1608,128108541542441),(1609,77380661380308926557970608),(1613,884827),(1614,77077322904560024413290656),(1615,727944410211952903635519995927),(1621,58337460022479383659036822),(1622,8449437548707872800916),(1623,1819516376227233845),(1624,26642366468),(1625,756690503667785768),(1626,8187953229),(1628,123157382692885),(1629,1144046262788145329),(1630,51682885427238),(1631,17047142519),(1633,1153061707239112815),(1634,77378373722800370482413725),(1635,1031427681043259561),(1636,1040457421293019305),(1638,6510116924),(1639,51682885484599),(1640,8523538514),(1643,50581092057133),(1644,131957436235919),(1647,14362787959),(1648,712745),(1649,999917328869752873),(1650,963856088674582614),(1652,4169455095902789337094),(1653,9408852905719624155286),(1654,77380144799411770892746909),(1657,2292162378722577750525911377485865),(1658,8523726935),(1659,572017629976780822),(1660,9445881521098123239623),(1661,77380661380311125580972207),(1662,30829305680793252013326340),(1664,277332120254906584634660798468),(1666,1071983720276615337),(1667,1008926177124515936),(1668,3320765255821304053764),(1669,77380144655278989489971345),(1671,999917878961954963),(1672,6936696433976968110220),(1674,9445800424966601416864),(1677,4686022498755535536207),(1678,217708805865540),(1679,26642407428),(1681,9002857885317668872356),(1682,1040457422433755271),(1683,405366852047486982),(1684,151045309478389147428267900932),(1685,434217),(1687,14832099436),(1688,28715308994614063085436932),(1689,4161200166),(1690,56629010030633),(1691,4563935285),(1693,47833453936695),(1694,1040432131384615062),(1695,62126769496111),(1697,27447697414),(1698,292766964685053972),(1700,4686022498755535159343),(1702,572019282331312175),(1705,633902377990552206066352316566),(1706,9039904516195933970589),(1708,139648446742549),(1709,123155772080149),(1712,92369446043669),(1713,8892375605650314879142),(1714,58337681405931764137042065),(1715,4686022498755535536175),(1717,9003056068993060470933),(1718,572022031244574771),(1719,1013431426018943123),(1720,62129655373872),(1722,30829305680793252013350916),(1723,73753330478608783041462404),(1729,60150848751903525773131908),(1730,418877650191630380),(1731,292768613348335620),(1734,67625468534804),(1735,628946084029577244935070228630),(1736,32988905766917),(1737,6510133265),(1738,8412526012622275575860),(1739,26391030841351),(1740,8523726942),(1741,126454307012629),(1742,14027366532),(1743,69826371133505),(1747,76775645023141754001875113),(1748,633883637574137181230851137681),(1749,77380144830941916288123055),(1750,101167352012950),(1752,105016045478050),(1753,35737685041172),(1754,77380144655278989490167977),(1755,3557007368),(1756,3557105693),(1759,515036255277526834930159779856),(1760,9999400968),(1761,1220649),(1762,130299040931876),(1765,77077913376038260135559344),(1766,114906549305452),(1767,69826371108911),(1768,604184865318429929677389676624),(1769,486444291670188037),(1771,9003056068993060839629),(1772,72241877799447149084442760),(1773,9371765736939972976680),(1775,77379554490089513994657937),(1777,335901),(1778,72846082666534654589804701),(1779,1103503968993730758),(1781,8560320682272401825812),(1782,13429734148748914237484),(1783,71939646596776408078729384),(1784,117659958689812),(1787,3320765255823653003272),(1788,72846562322414615743881385),(1789,7342659925882862485639),(1790,11275468820),(1791,14362771508),(1793,3557007377),(1794,7248601189),(1795,1237045),(1796,1013416030306050068),(1797,572024230805119023),(1798,572022027553513510),(1799,12080873494),(1800,100065692762245),(1801,9408884439714182652111),(1802,7932987261437885997188),(1803,217709476847662),(1804,604184865318429918686031954053),(1805,15905554492),(1806,50582769991700),(1807,531481387657347079),(1809,27447664646),(1810,14362787894),(1811,14362869824),(1816,1013431426018992285),(1819,2393579378500993235165046339125292),(1821,6174179347),(1823,1098979475087654964),(1826,67103316034428399917351046),(1828,925793),(1830,436901396831895572),(1831,16040058974),(1832,7248551956),(1833,69825901027369),(1834,1548317),(1835,491549),(1838,532509),(1839,4169338003962751664132),(1844,29319956358351315886194692),(1845,968375087236694163),(1846,29319956358351318570876972),(1848,486444289657118765),(1850,100067638149143),(1852,26642399250),(1854,532535),(1855,68010268698602297355378833),(1856,405366852517249033),(1857,72544330867450480008134697),(1858,92368640589844),(1859,963856087936049173),(1860,963869286773473301),(1862,213859374194732),(1864,70126220964835477874401430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755655 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca41fe84150641 0x2eb423184010246 0x18241be813b0a7a 0x147c36886cd0fc2) (w 0x6d406f88f10b26 0x20643518a8b102a 0x158c18d80671012 0x30440d82c91bfe)) (q (w 0x226c2f488fe8653 0x101417f85e50de6 0x383a17fc59f0c7e 0x147c6ca82ff166e) (w 0x202454580df0b26 0x37fc164856300ce 0x6d406088191036 0x1bec06640df8652))) (q (q (w 0x206c033880901be 0x33606088190592 0x33606680671ce9 0x7842f48a451025) (w 0x37e06680c11032 0x277c69386511935 0x6c406f87f31d06 0x13ec34985dd0bca)) (q (w 0x187407b810501f6 0x206403388090c4a 0x246a0dac0cd0182 0x194091864f099a) (w 0x171c35980731d06 0x33406088190c3a 0x37c540881280cb 0x6d403287f3148a)))) (q (q (q (w 0x33430e80c11032 0x3340338809078a 0x323406640659bfe 0x302c033880900ca) (w 0x33406080671012 0x193c697858e80cb 0x133409140df890a 0x40420e81fd1072)) (q (w 0x15443ac8ae70906 0xfcc5198175038a 0x1a8c31286b300ca 0x206406680671012) (w 0x19c404838f0182 0x19c4048c8d019a 0x120402a4065819a 0x15d411783aa80ab))) (q (q (w 0x2c9c4738887112e 0xe0c1d8884b1b3e 0x30669a885080cf 0x18d42cf85e71bdd) (w 0xac44d788ac819b 0x260403241b584de 0x1fec06680c0838b 0x1c3c03240c19042)) (q (w 0x7f62228958819b 0x27f40328e891089 0xac61a187d91302 0xb262af85651745) (w 0xca62cf85e70665 0xf3a1bec1bb0bad 0x1bc2152c363054a 0xd0c04043ab8d7e))))) (q (q (q (q (w 0x49c06b88f70152 0x2e3a040c28b00de 0x1b7c23888d31a92 0x8404143c59102) (w 0xc42010c237027a 0x349442082cb022a 0xe2c6ba40838bd2 0xa3639d828c827b)) (q (w 0xc6a200c2c1088d 0x98c0ef44158ace 0x109619f887483bf 0x7c21f81051a61) (w 0x15dc09384bb0972 0x268445f89a90242 0x2d4221fc52f01c2 0x24bc1a04447976a))) (q (q (w 0x270a22cc22906da 0x11e663283570a66 0x14b45cc8b2f1c99 0x19226ec0e70963) (w 0xc4c47c450b8626 0x45c08a84728a1b 0x14ce6c284d08a5f 0x1e6a2b7c5630cc1)) (q (w 0x15c63fd87b718f6 0x215a2e2c0e7128d 0xefc03245db896e 0x17fc1ee8c8e8c5f) (w 0x199e25b87b68cc3 0x192334c4b710a1 0x25243cd46e39676 0x17c2375c4b70ff6)))) (q (q (q (w 0x17c6336866b0c22 0xb62288c5110289 0x1c3e1aa81f5046a 0x1c661c4839111a5) (w 0x1cb63dc8d5b130d 0xf2c6da8a7b1895 0x1cfe25b884c8e77 0x138a3a1c0e30f09)) (q (w 0xfb40054777868a 0x1e1633d8c148f07 0x165a3c9ca050f61 0xd4439c45978956) (w 0x1e163c282d48f5f 0x20d23e5c16506bd 0xe6451741898312 0x1f5614880648733))) (q (q (w 0x1fce29e853b0015 0x18de31b84050bc5 0x1f52404c46d0dad 0x7346b1480b8216) (w 0x3f61fa80fc901f 0x177a1fac9cd12a1 0x20464b482291bb2 0xbda409c05f04bd)) (q (w 0x317a200c2fb0802 0xd5469448158c7e 0x27945c289e09033 0x37407688189037) (w 0x1fcc6b783d69033 0x21063f68400907f 0x1fda148c2910ff5 0x4437448499966)))))) (q (q (q (q (q (w 0x2296148884c8dd3 0x14f46b7853b0dd1 0x1ba600a86e89163 0x39fa2cbc1630b2d) (w 0xd0c50448bf8956 0xf8c6118911144a 0x127624e87a491bb 0x872473c6250929)) (q (w 0x8765bc8b4b1a86 0x16c642785b110a9 0x16443e4855f0dd1 0x33e443e47c98b2e) (w 0x1b4a43ec6851bce 0x23a64bf82d5099a 0x196432e84410fdd 0x23d61ee8dea8883))) (q (q (w 0x23a63008c6d11d1 0x1922cbc53d0b2d 0x267421048ff86ca 0x24fe2db88b0922b) (w 0x251e0d2836305cd 0x2536388872312dd 0x23b2130c2610051 0x319a4a8c67d185a)) (q (w 0x31cc3c8495386e2 0x19ac358894292b3 0x223c032495b8dda 0x1921b2c34306ca) (w 0x26741df49699546 0x321462184ab12d7 0x1941cd86fb0a36 0x594403835f0626)))) (q (q (q (w 0x25b63e381990ffa 0x25c603580e30245 0x1a8408184bd01fa 0x158c62187fb087a) (w 0x1ff4403853f0aca 0xf0c3ff40fd8332 0x17fc30083cf0be6 0x146440a897d13fa)) (q (w 0x1a3428f88b101ce 0x3f437885930d0a 0xe6c189806512da 0x1bec3e3835f0a36) (w 0x1ff40b2864d100e 0x70417b40fd8332 0x20041678b770716 0x1ffc4f282ff063a))) (q (q (w 0x26f43c887e1046e 0x2a2c63986d10d9a 0x14643fd89fd0202 0x164c28f88b1096e) (w 0x201c37d83a90f8e 0x1ff40b2813b0c9a 0x3f43fa86a30332 0x44c0868cce85ff)) (q (w 0x158c62187fb087a 0xbfc29f855f0aca 0x1a8c0cc87fd100e 0x2562086c0fd0fea) (w 0x15e43fd87c90226 0x201c37d85630af6 0xbfe0cc87fd02ca 0x2e3434c859f0ffd))))) (q (q (q (q (w 0xadc34080d705c2 0x2b0c043814f13d6 0xe5c54889fd140a 0x1bb4099864106e2) (w 0x1afc28e84150de2 0x12ac2538c430982 0x16040808c730f22 0x1a8c0b286fb0f8e)) (q (w 0x1ff425b87fb05fe 0x1642170c8070332 0x12dc3fd82e1127e 0x201c37d810d05fe) (w 0x6643fe81650c9a 0x354a07ec0fd0fea 0x1fd4086c39b12aa 0x158c32686fb158a))) (q (q (w 0x358440381990ffa 0x3f607e84b70ff6 0x18ba170c53f13e1 0x1bc4ae87f51676) (w 0x12dc3fd85630f8e 0x1ff407e8805100e 0x90462142ff8332 0xf3c68a86850d1a)) (q (w 0xe6c4fd8c6116c2 0x2a8415386fb0a36 0x158c5a084af0f8e 0x1ff40b384b70ff6) (w 0x3f440288070332 0xa9418e83d08483 0x7040e18a068627 0x1ffc3f5880086bf)))) (q (q (q (w 0x134449e835f0362 0x2b0c17b8681057e 0x1a8c080831306e2 0x2d0428f82410fea) (w 0x1bec17f879102ce 0x1f1c55082a70456 0x201c25b87fb0ac6 0x6643fe80fd100a)) (q (w 0x90651f806481fb 0x266217fcc751001 0x39c33f867d0b4e 0xd7e2a580fc8627) (w 0x19e34e854b00cd 0xe5e2d98c210321 0x1d84608847507cd 0x14661158a888787))) (q (q (w 0xb3228dc6070da5 0x192166c4330ace 0x1a1453042c7858e 0xda61b480648a3b) (w 0x1920d1c1a300c9 0xb9c0324197832e 0xbae175806485cf 0x192177c2ef00c9)) (q (w 0xd7403242e985d2 0xd8e1b1806486bb 0x192176c2ed00c9 0x21fc03242e585ca) (w 0x3d616780f48acb 0x192078c0f100c9 0x1a6c03240ef81de 0xc6618c80648af3))))))) (q (q (q (q (q (q (w 0x1920cec19d00c9 0xb0c0324315862a 0xb1616280648587 0x1921b0c36100c9) (w 0x694032419f833e 0x6a60d48064834b 0x6aa18ec2cf0639 0xb3c0d641ab859e)) (q (w 0x6be16781ae835b 0x25da2bdc96100c9 0x26140324591859e 0x18be4c180648b4f) (w 0x19234cca5b00c9 0x28e4032469b9476 0x1f2653180648d43 0x19240ac9e100c9))) (q (q (w 0x294c032487f94a2 0xdbe167836e927b 0x192423c84700c9 0x2cb4032493f9616) (w 0x256659a806492ab 0x1924b0cbef00c9 0x3134032496d987e 0x1c5638a806492ef)) (q (w 0x1924c0ccad00c9 0x310403249839812 0x267e6918064930b 0x1924d0cae500c9) (w 0xb3c65c45f98bf2 0x269e5158064934b 0x1924d7ca1500c9 0x31fc03249b79a7a)))) (q (q (q (w 0x26f666380649373 0x1924e1cc9d00c9 0x283c03249d1973a 0x2336466806493c3) (w 0x1923d5c7ab00c9 0x235c03249e59666 0x27ae6da806491af 0x19221cc43900c9)) (q (w 0x2b5403245d58baa 0x7be0f7806493db 0x19208dc11b00c9 0x17403243338666) (w 0xcde19b806480bb 0x92201bc03700c9 0x1f440324249859e 0x1f463f28064859f))) (q (q (w 0x1923f2c8f900c9 0x2c6403243318662 0xa96152806491f3 0x19239dc73b00c9) (w 0x143403243298652 0x206e40d80648a1b 0x192148c29100c9 0x237403248a5914a)) (q (w 0x1964a3806491bb 0x63e1f588eb031d 0x7e00f801d1321 0xfae0b08bf91061) (w 0x23ae33389d50bb5 0x7b24a3c0e11be1 0x4143eb49d58512 0x59472a86668faf))))) (q (q (q (q (w 0x26f44c1884e93df 0x142c29b81670ae2 0x59433380eb128e 0x30d44de457193de) (w 0x251c464884e928f 0x359c1fa494790aa 0x1acc3008d1b1936 0x15642a8871893df)) (q (w 0xd0c47f88ea8e33 0x280e28283c493e7 0x16c2503c99b1041 0x1740918847099a) (w 0x71c01e80410f0e 0x234c39486cf0466 0x154439a84951072 0x23342b2885518ea))) (q (q (w 0x2b6c65a866706ca 0x11c433f8681057e 0x220417d82f704ae 0x337c41083a90dbe) (w 0x176c359831903c2 0x1f642b88a071386 0x270c2ed8821071e 0x4043ec8571140e)) (q (w 0xe3c41045659042 0x1326264871a8b63 0x1fec38dcb111169 0x16c444085590aca) (w 0x14ac3fd478799be 0x1acc36f84710aca 0x20e666f88810aa2 0x55405281e50145)))) (q (q (q (w 0x112c34082fb05f2 0x208441c8b03196a 0x1e6c44085650ff6 0x1acc36f861d044e) (w 0x1e1c48d85ff10aa 0x28e410838f19be 0x1fb4034802705e9 0x13543eb84bb0e22)) (q (w 0x107a034c0e115b6 0x280a052c4690fe2 0x1acc48583491032 0x2dda0aac881046e) (w 0x1acc1d483c517e2 0x2a9c20441e5846e 0x33a43128865017a 0x1f841938b4d0372))) (q (q (w 0x1944312815503ca 0x16c436f88811a92 0x246c05188c90c0e 0x208435987870da2) (w 0x28e2b287fb19be 0x1f8205ec1011041 0x55666f88210202 0x2ddc34080e913d1)) (q (w 0x2f445182fb0802 0xea40d982150e8a 0x15943fd8cdf1042 0xd6a074c23702aa) (w 0x384082890d0e8e 0xbe417b868109a2 0xea411b80e91216 0x3a60aa8cdf1042)))))) (q (q (q (q (q (w 0x3a43668101113d 0x35c442a40e99042 0x1c4c1e7842714f6 0x8ac11787ed06da) (w 0xbec3f082c116ee 0x6cc42880bd1146 0x1f641d481b90376 0x1fec66f88210ae2)) (q (w 0x28c2ed86fb0aca 0x1b2c29a85250686 0x208469980e90a6e 0x213c2318b1a81d3) (w 0x1824306842710aa 0x21443f684010e26 0x6e40dd85250a6a 0xbdc36886cf0582))) (q (q (w 0x3a405e889f05f6 0x15943fd8cdf1042 0x24d205ec0a30bb6 0x322074c7ed070a) (w 0x1c4c6a18739065e 0x182407486830eb6 0x3263f686cf143a 0x1ac43638ab70ddd)) (q (w 0x214453d88550192 0x6e40dd825505e6 0x32613783710fb2 0x1baa074ca1d1655) (w 0x1c1a0aac6fb1a16 0x3a40f5871f00c2 0xb04367815510aa 0x1fb406482fd0cf6)))) (q (q (q (w 0x199c47f83cf04de 0x337c41085710a6e 0x176c37d85650ff6 0x32605e83710146) (w 0x215448686090e6d 0x95442886ef0c6a 0xbf426881b90376 0x19ec35886790d6e)) (q (w 0x208406486d10da6 0x1bec2b287fb19be 0x2f41b880a30bb6 0x1b443ad8b6c8193) (w 0x6e40dd86b702de 0xb4c54e82fd085e 0xae442280ed01ba 0x1fec66f88210192))) (q (q (w 0x363462b40c98aca 0x22e43ab8187126a 0xd5440c8733163e 0x13645bb40dd8376) (w 0x9bc19283a90a6e 0xd0c2b287fb079e 0x1bec2b880bd06e2 0x1cda074c0a30bb6)) (q (w 0x3a426c8b7700d2 0x20841d4825501ba 0xc942b287fb19be 0x3241a183cf04de) (w 0x1bec2b880bd06e2 0x2c72034c0a30bb6 0x79c03082330e0e 0xb043f68adb03d6))))) (q (q (q (q (w 0x1a417e86810572 0xd0c19283cf04de 0x20842b883a90192 0x1bec2b287fb19be) (w 0x2f41b880a30bb6 0x2142030c8210202 0x3642034ca7b036a 0x1643e240a381da)) (q (w 0x17a42cf8d8f1992 0x2f42a28850817b 0x18469587fb062e 0x39c488884f0c9a) (w 0x2edc04f40bd8daa 0x39c33380bd0bb6 0x8ea04fc06101d6 0x27c1cd850b102a))) (q (q (w 0x1842b887d90df6 0x292c2df40bd8c9a 0x196c20f86870362 0x7ac1ee81810bfe) (w 0x275452e849f0bfa 0x193414480711452 0x287c20f40c983c2 0x346c1fa40dd83d6)) (q (w 0xb9a074c6b31936 0x15e447f81558e82 0x23ac1a1815482df 0x18428582c302de) (w 0x27cc1e441558af2 0x213c0f7815504de 0x2f404f850b11ba 0x1842b887d903c2)))) (q (q (q (w 0x14dc47f8666817b 0x176c4278947137a 0x15c43ec89c311ba 0x2f43fd83170c9a) (w 0x1fea04fc09f00c2 0x3ac3338cc51a56 0x27c42a86fd13c2 0x1863ec857100c2)) (q (w 0x27e4fe83c119f5 0xc6a05ec95d0f35 0x16fa0aac1390a2e 0x5be308866f089a) (w 0x25ec1928b2503f1 0x231c0fa8d1b0cb2 0x1acc34e88ab116e 0x1a4c5ca85e2830f))) (q (q (w 0x384c31f88df0d1a 0x2f520dac4050ad2 0x326c6c288d307d2 0xd8417641e58c02) (w 0x99405b41f9858a 0x856317816304b6 0x1eba11dc671074d 0x14ec2764289868e)) (q (w 0xd4c36842d38abe 0xbd6300818685e7 0x1dcc3888af70c1d 0x2834385873712f6) (w 0x172c0e182bf02ea 0x231c31682f705f6 0xc6e354888115ce 0xcbe17c867f15f9)))))))) (q (q (q (q (q (q (q (w 0x1bb2118c2310f01 0x231a1d3c6bf0ace 0x1d621dcca330772 0xf06071870d112e) (w 0x165414e87f302d1 0x1854254866b0b1a 0x179427584051602 0x1bcc4ee821b0d1a)) (q (w 0x192446a856f18ba 0x158c3e986350dee 0x5a608a81170ee2 0x274a14ec0370fa9) (w 0x203c278861d101a 0x1f4c2cf8a571a0a 0x20742f58563107a 0x13521f4c1e11392))) (q (q (w 0xfe42d584098d96 0x39c1898921085f 0xfa64cd83e9106a 0xdc41c784391039) (w 0x20f41f48a470873 0x341441a43e98ac6 0xe3c21c881d13de 0x1a746cc8a330c3a)) (q (w 0x2c0421e83e91076 0x158c41e85610aba 0x221441e43e98a7e 0x112e72785dc8873) (w 0x23840c080ff10d5 0xf9401b86110b7e 0x309420e883507ba 0x1dc405d844b07e6)))) (q (q (q (w 0x1cc41e85c7098e 0x15745808439103a 0x1fdc29f85630ac2 0x65441a40bb87d2) (w 0x11362e3859f032b 0x60407f80f910d5 0xdc30885bf11c2 0x309420e883507ba)) (q (w 0x112c05d83f30032 0x207422680730b8e 0x14fc2ae8b010872 0x158c41e83e90fee) (w 0x65205dc4d70ac2 0x171c26b80bb0bce 0xda05dc3e90fee 0x1cc2fa8195877e))) (q (q (w 0x30940ca8834877f 0xfea226c0730897 0x16ac24486550bee 0x167c41a8921160e) (w 0x11341f98a350b32 0x207405d883b077e 0x10f41f487f70872 0x158c2ae85611602)) (q (w 0x2ee2e384d70a7e 0x16ac024865513bd 0x1fc244859907f6 0x17d45838c25146a) (w 0x20ec2e388351242 0x135c0ca87f700e6 0x1fe3fb80730daa 0x1cc03f83f30895))))) (q (q (q (q (w 0x17c480407f8fee 0x68434588111d22 0x20c10b82211c32 0x34146d3820b1976) (w 0x7442cf85e9006e 0x248410088348107 0x65418a88dc832b 0x1f4c03f8083106a)) (q (w 0x1eca03fc83b0daa 0x2324294851f1bbe 0x1a7436a883b0e02 0x24846238797094e) (w 0x20ec05d8037106a 0x3324355408380fe 0x39c27d84b51402 0x1fdc62481948403))) (q (q (w 0x20c10080f711c2 0x2ec2e3807f080a 0x175203fc83b05e2 0x300c09080d701ce) (w 0x45407b8c730f2e 0x20f42978b7b0fee 0x2fc488408380fe 0x24844a58b15008e)) (q (w 0x20ec2e384d7106a 0x2fc6958036817f 0x66c5268a82817f 0x1a2c165827307ae) (w 0x122474042018b3e 0x106c29284bb0417 0x9ce26a84d3083a 0xf746028b090b7d)))) (q (q (q (w 0x22ec0cd88f104e6 0x1f4c682861d0402 0x8061f989b701ce 0x12ec25c86030415) (w 0x20d45008151184a 0x2f4c1f9840b0402 0x2ee4db80e70176 0x2ec2f489111069)) (q (w 0x1fdc4e489b701ce 0x1fc41e8083017e 0x397a03fc83b05e2 0x280457b898b0c06) (w 0x349c5d74083906a 0x12ec2448493154e 0x25344dc40bb8972 0x2ec20d83dd07ca))) (q (q (w 0x97205dc5a30976 0x1c7c393870701f6 0xf944dc82b912de 0x1fdc05d84d307ba) (w 0x168c35181090b8e 0x20e0848083178a 0x12241a18b9b1a4d 0x1fdc18f8b67066e)) (q (w 0xf7449084cd1372 0x35c41d840b07e6 0xdaa05dc0db01ce 0x2ec20d84890926) (w 0x20c06d80e50e1a 0x2ee40e83f31076 0x944196827f1261 0xbdc17e81eb1052)))))) (q (q (q (q (q (w 0xf744dc87f70372 0x18c612841d106a 0x39c07280bb020a 0xfcc40e86a30106) (w 0x158c43840839076 0x2fe34e8d488177 0x54639a87630ab5 0xcba100c69d1c15)) (q (w 0x153a105c1bb0d5a 0x82e10583711986 0xcb627b857d09f5 0xcbe1f18b730aa9) (w 0xcde15686f916b9 0x1b4460a84490c1d 0x184426436b869e 0xa6c1e543bf8a5a))) (q (q (w 0x60462243e98df2 0xd3c3198ccc87f7 0x224221cc52d129e 0xfac05e444b954e) (w 0x337c05ecac51d0e 0xf3a1f5c8210572 0xae463183eb0562 0x26821f5ccdf1042)) (q (w 0x18442683eb0632 0x20c442a82ad0df2 0xf3a1f5c8550c7a 0x1be463182b1017a) (w 0x208415c8cdf10aa 0x3342628228817b 0xfac42780bd0632 0xab43ec86350c7a)))) (q (q (q (w 0x339205ec8551062 0x1bcc4f5853f11fe 0x37c2066c6f906da 0x65c1b182e501ae) (w 0xc64030884d019a 0x1f6c33640cd90aa 0x1dfa1f5c6f30a7e 0x10641da8125157a)) (q (w 0x2d3c0138b530826 0x337c36a859b16b2 0x1f7c33585ff1042 0x1bcc29f857510aa) (w 0xed42f6884e876b 0x318c1f585eb10a2 0x18442680cd0572 0x20c437c82ad017a))) (q (q (w 0x2f64108cdf10aa 0xf2c0b0836f0561 0x336410831d07a2 0x121c3ac80231579) (w 0x148c5d88b1516aa 0x1fec45285e710a2 0x148c1e042b18ada 0x1e6c63c848f01b2)) (q (w 0x15cc15887fb019a 0x1bcc29f8575112e 0x20843fd8b790df2 0x184c15c8290819b) (w 0x337c066836d18c6 0x1be433688210cd6 0x1e6c0b38aba819b 0xb24080845f1292))))) (q (q (q (q (w 0x208433587fb0de6 0x336066884d0df2 0x10044278dd30b59 0x8ac309867f0202) (w 0x3341b8836d18c6 0x17fc3fd882119be 0x1e6a066c6f90cd6 0x12a41644291978e)) (q (w 0xac637987df109a 0x12bc63380c11149 0xe7408089490f36 0x337c37c82b106e2) (w 0x1a2060c7fb1042 0x1a63fd88210fb2 0x1a603480c10199 0x21440dd81010bad))) (q (q (w 0x1fec034861d0c6a 0x21544188821017a 0x2f60738c7880d3 0x342c060c4790f6d) (w 0x27f406040cd8df2 0x3343cd40c18fb2 0x18d44c280c1017a 0x347a05ec7fb0736)) (q (w 0x37dc4a440cd937e 0x1e6c247852300da 0x342c29885750ae6 0x261406084790f6e) (w 0xac63fd839b0df2 0x11e43db8d0b0521 0x1ac4158829d0182 0x2f437986ef0a7e)))) (q (q (q (w 0x21343fd839b0df2 0xd0c482809e817b 0x1f6468587df1b52 0x26a43db839b0df2) (w 0xa6c42682910a7e 0x1bbc3588c590a7e 0x1be403080bd0c7a 0x1a4418839b10aa)) (q (w 0x18f453f8304813f 0x27c19b89af0182 0x1a4030839b109a 0x215441886f90fb2) (w 0x27e6db87b880d3 0x37ea05ece7d1065 0x386c2df40c180b2 0xa7637c8be68523))) (q (q (w 0x2552158c8e30ddd 0x24fa182c5b51916 0x11d40c943378a5e 0xed637b8c6086df) (w 0x68e1b481a305d9 0xd21e0c1a505d9 0x1a9455240358092 0x164c6b08e0887d7)) (q (w 0x1584252844d9bca 0x49a22fc6fd0076 0x314742448f9ac2 0x109c69386831a86) (w 0xf7c1fe85c9154e 0x1404210841f07ca 0x12a42578c43133a 0x1bf422640c5890a))))))) (q (q (q (q (q (q (w 0x1fd44b58984889b 0x17c41c782270536 0x11342ae8c430c22 0x1874315845f018a) (w 0x1acc44088b706e2 0x171c01d86a50dfa 0xfac3fb8a49100a 0xfac5d287fc87d7)) (q (w 0xbce29b82f287d7 0x1e444ce849f17a1 0x164c17987ad02c6 0x1a3c35885f31bae) (w 0x158c4028bdf0d1a 0x347c39942f38852 0xa0413a8c7301ca 0x13b43c88dfd16ea))) (q (q (w 0x1eb442482da8927 0xbcc249c49305b7 0xbce2e385630fee 0x124e2b184930fed) (w 0x129c2c480810f21 0x31ca262c4850b6e 0x39454782811b0e 0x58c2a2cdfd0f22)) (q (w 0xb6c2b184c50b26 0x124c40284151886 0xbce3fb85c705e6 0x127c52e80210151) (w 0x863c88dfd133a 0x2a63fb88bf0a89 0x14e2040c49f0101 0x4dc09388d3082e)))) (q (q (q (w 0x52c0a7812901ae 0x4a61a18351068e 0xa0c32a81e30da5 0x122409483b304ee) (w 0x234c6c28b9a8253 0x22421e8128826f 0xb6c3fb80810f22 0x2e643fe86f7100a)) (q (w 0x4a61f5880701fa 0x4e4093821b1025 0x52c0a780d701de 0x52e3fb8343069e) (w 0x17c37a868f17a1 0xdc405a80b919b2 0x52c1d983af04de 0x2043c880890252))) (q (q (w 0x10b4054858b0b0e 0x201416d85630fee 0x2e643fe82f30dee 0x171c1f5880701fa) (w 0x16f41b88ba68103 0x9bc11c823f075a 0x2c405c825f19b2 0x92418240a98fee)) (q (w 0xbc01585c10b7e 0xcb2094c07b132a 0x1340288d770d26 0x1fd2002c129000a) (w 0x146297804d9cfa 0x187415988db09cd 0xfcc02a85cd016e 0x14419640558b8e))))) (q (q (q (q (w 0x1a34349859900aa 0x2144b189030b7e 0x1405480518066 0x58c2b1858f0be6) (w 0xb6c3fb88f70f22 0xbcc37b88050d3e 0xb3462140558b8e 0x154054c587094e)) (q (w 0x20143fb88f70f22 0x15617985c70dee 0x58c34f80510fed 0x1bdc2e385f30152) (w 0x8fc1de85be80a3 0x2e412f814f0472 0x163c2f9800500a2 0xb6c2b181630152))) (q (q (w 0xd0c2e382f30dee 0x188c385400580aa 0x12fc0108c890e2e 0xd1c00280218f22) (w 0x20143fb805506a2 0x204002c2f30dee 0x1ff41f5880701fa 0x23d43f440519732)) (q (w 0x17cc02ac34f01ce 0x1e4407587ad09da 0x158c02885791396 0x1ff407e87f70b8e) (w 0xec1f588071732 0x3f402687f680a3 0x3a341d740818daa 0xb6449981930e3e)))) (q (q (q (w 0x28c2c880e70d92 0x1fdc0408037069e 0x20142d186d501fa 0x2a627181368103) (w 0x1aec3658ae311cd 0x189c31280e90152 0x1a7445b88f10e1e 0x120c09340a981ce)) (q (w 0x200405480368253 0x19741178d848153 0x182409b414b9236 0x220c3fa41e383ea) (w 0x204403869d0152 0x2a60288801100a 0x8e604280f1029d 0x1992124c1990ff9))) (q (q (w 0xe0c30e87f70dfa 0x12a434e8881116e 0x158c62188070c22 0x97e25b87fb0aba) (w 0x22dc30e8a430bb9 0x164c24284af133a 0x167c07e86fd0d3a 0x12dc3fd8b8104be)) (q (w 0x2a42f38b990ffa 0x376a12fc0511002 0x1a7402a8881006e 0x210c62142b38daa) (w 0x179c31a86490dee 0xc1625b87fb1702 0x59c0b2899d091d 0x201c15987f704be)))))) (q (q (q (q (q (w 0x179c5cc87fd060a 0x14602888010152 0x231a054c46713e9 0x201212fc8071bb6) (w 0x14b412f8635124e 0x10e401b425f8c3a 0x1fda12fc25f0567 0x2e1c40342b38566)) (q (w 0x20121d6c91b0d9a 0x16ec3e883dd12e6 0x10e42bc83ad0bfe 0xfcc1598def04c6) (w 0x1fdc12f85dd0bbe 0x14b42cf80510a7e 0x2f8a12fc05106be 0xfcc20184fb007a))) (q (q (w 0x201a159c5c709ae 0x6c43fa87090102 0x61c31380e886bf 0x195a074c69d02ea) (w 0x54423883ad8912 0xdc64d88f101d2 0x135c028880506be 0x17741f985df04be)) (q (w 0x8a21afc5ff0b3e 0xef62cf81730d86 0x15641c788fb118d 0xef43fa81db049a) (w 0x310c48d85010a6a 0xc143098611100e 0x1f1c2ff835f0c9a 0x97c3fe85c700a2)))) (q (q (q (w 0x177c2ee8405114e 0x17c6df43058b3e 0x201420d841d093e 0x76c19a825b04ca) (w 0x17741f985df114e 0xdc073899084b7 0x60401c8d9d04b6 0x16ec2de83dd0066)) (q (w 0x171201cc59f060a 0x9ca12dc0e70e96 0x201c074825b0cc2 0x39c40288f10102) (w 0xf3c6aa8ab881d3 0x247c42183011886 0x1fdc37e816513fa 0x1f1c0b980e900aa))) (q (q (w 0x97c3fe80510a7e 0x177420283f30bbe 0x15e407587ad0b3e 0x383440340e98072) (w 0x76c35182630dea 0x1a142bc80e90fea 0x229c2ef81b10072 0xe62cf80510a7e)) (q (w 0x231c074c38f0fe9 0x231a0b9c0390c3a 0x18d4040425f8942 0x97c01c8273900e) (w 0x97e01c861d00a2 0x9cc12f803702e5 0x179c04040398072 0x64a040c8070072))))) (q (q (q (q (w 0x1c8c1a488c30146 0x8041fa8755092a 0x1acc4e685510ab2 0x179c40285a311e2) (w 0x20401c8051006e 0x2ac0b280de82e7 0x13ac24a81f50296 0x187415f81b10bca)) (q (w 0x33dc17d82f70402 0x15641c787fd113e 0x14429f854b0aa2 0xe42f388050b3e) (w 0x5cc3fa80810d3a 0x132c3fb40ab81ee 0xe42f388050156 0x2ae0b987f50102))) (q (q (w 0x20143fb87cd0fe9 0x2040b980390bce 0x5cc08087f481bf 0x133420e40df81be) (w 0x8e408082b30246 0x1e443a6848302c2 0x246c52e87350eb2 0x2ddc304822f1936)) (q (w 0x2fc47883a90f8e 0x4ec15f82c10d66 0x37c055853f11fe 0x5cc3fa82bf03c6) (w 0x2fc02888c708e2 0x201404088f10d66 0x1eb2055c0390bce 0x2ae34080ab15b6)))) (q (q (q (w 0x1ca43ae87650e69 0xbe417d8045038e 0x11415c80aa808b 0x1acc46380bf08e2) (w 0x171c02885a311e2 0x1a7401c85e7100a 0xe3c0b987f50102 0xe60b987f50102)) (q (w 0x61a022c74d17f9 0x1442a8861f092a 0x1442ac80391002 0xe2411188008103) (w 0x2041c882fe8157 0x231a040c0390156 0x2004055c62d0722 0x5d405440bf8072))) (q (q (w 0x1ce438683fd083e 0x36c0728b6f0e66 0x1e444ce88bd0502 0x14fc3fb82db08b6) (w 0x36c5bf40a9900a 0xff40628d27118e 0x140420f842108d6 0x12a42578c43133a)) (q (w 0x2a422f844d090a 0x1a94028853f0b46 0x20040408805017e 0x2e42054c6b30072) (w 0x31635985410a8e 0x12ec21083fd1005 0x13542678b0302ea 0x37e48d8ded0c1e))))))))) (q (q (q (q (q (q (q (q (w 0x2eec2e98c5b083d 0x3614506846b08ce 0x1ca406f85350a06 0xa2439787330ef2) (w 0x1acc352834706a2 0x21e4238828481bf 0xe0c27a414b971e 0x1ad445485350296)) (q (w 0x1bf43fb80df03ea 0x1acc06287fd0152 0x168c0408805017e 0xe440086a500a2) (w 0x15442ac84268103 0x2c94127823a8153 0x1bdc2f940bf8d4a 0x17fc2bc85bb05e6))) (q (q (w 0x1fdc36886cd069e 0x201c0cc87fd01fa 0x31601c88010102 0x1bdc40285f31ba1) (w 0x20407e880705e6 0x166423381990ffa 0x11ac238869f0b9a 0x2004028867507ba)) (q (w 0x24942bc40df8072 0xf7406284cd01be 0x19d433f86770b32 0xe4400869f0b9a) (w 0x11c404080fd0fee 0x542062c05108d6 0xd3c3f486b507be 0x135c02882f30af2)))) (q (q (q (w 0x6643fe80fd0fee 0x20040628081100e 0x58c5f240df8072 0x2ba416d8021000a) (w 0xd0c06b8507103e 0x141431985790d6a 0x5442818bab0be6 0x37c37b880511e2)) (q (w 0x1fdc02884d7018a 0x201c0cc87fd01fa 0xec01c88010102 0x147c16e87ac800b) (w 0xeec4004021800a 0x168c326876b10f2 0xeec43b40398bfe 0x200401b80e880a3))) (q (q (w 0xf1401c880500a2 0x19f425c83dd07be 0xd641a589e909aa 0x3f434e86b30da2) (w 0x168c4be80210fee 0x3ac2bc80050a3e 0x132010cd610f5a 0xea428f8591006e)) (q (w 0x19143764039800a 0x22a436888070d62 0x1463e383430c5e 0x15bc35e852f1aa5) (w 0x23b2040c1a9034a 0x31606b896d007a 0x5c439b862d118d 0x130c08a84fa81bf))))) (q (q (q (q (w 0xf448688ec81d3 0x207c06f80e90eda 0x6a404088070d66 0x1f1c026805112aa) (w 0x12dc3fd85610af2 0xe440080c515d2 0x310c23183a90b22 0x160c28f853d0a76)) (q (w 0x327c63940df800a 0x284c3c887290b32 0x14e404080b10e5e 0xc7c0a08e7d18a2) (w 0x1db416388d70e2a 0x1444aa81a9132a 0x104427284070902 0x160c2c080df07e6))) (q (q (w 0x15842bc87c70b0a 0x2ba434f84b70ff6 0x164401c8801018a 0x14ec62184630752) (w 0x1428f80210a7a 0x1ac432289188073 0xda445486d1100e 0x6a44aa83430c5e)) (q (w 0x15e43e38d0f0eda 0x134002851f0b22 0x45c02640518752 0xe4028840709f2) (w 0x12dc3fd8561018a 0x14f429d8c4308c6 0x1428f80210b22 0x3144ac40398752)))) (q (q (q (w 0x136002851f0af2 0x64c25c83df08e9 0x171426884d5004e 0x6fc5bb405181ce) (w 0x20608287e105ee 0x1d1c1ad83271585 0xe340c58081121a 0x168c028804d0fea)) (q (w 0x1b4411b83430276 0x1428f891b0d66 0xe43fb80fd0d3a 0x14f429d8c4308c6) (w 0xcea002c0050042 0x922010c5430a92 0x257c1764005800a 0x234414480a88073))) (q (q (w 0x231c12989ad075e 0x1361c186b311fa 0x792040c0d705d9 0x24cc40b8d4d1a36) (w 0x2e32062c6010d66 0x19f418981910046 0x309206fc5ab0b66 0x166413685dd07e6)) (q (w 0x11206fc5ab01be 0x1a7406240458e6a 0x16ca062c0050ffe 0x1ffc1f18605011e) (w 0x11c17e408f800a 0x243461287f50092 0xb94391826d0a16 0x143ff88ff0322)))))) (q (q (q (q (q (w 0x39c01180d70302 0x16cc33f867d171a 0x143ff83e30b56 0x3143fb808f0d3a) (w 0x31613683e6811f 0x143ff8601011d 0x3a6076818e811f 0x3b600286010ffd)) (q (w 0x37c38f861d02b5 0x17d44788933072e 0x23c07e87f70c9a 0x8c33b8e051002) (w 0x16cc2d5867d171a 0x143ff83e301da 0x37e11b8e70811f 0x3b600289ad0ffd))) (q (q (w 0x50650b8a191885 0x54c072890d0afd 0x19ca0a5c8e516c6 0x5462698123003a) (w 0x64433987211a39 0x3b40a5815101ca 0x239411a859b1802 0x1ffc34f83e316b2)) (q (w 0x19cc269414b800a 0xf8c0a580e701d2 0x143ff859b01da 0x742018c2481d3) (w 0x1c943a683e70002 0x311425c84270e6a 0x119461240018cfa 0x7414b414b8842)))) (q (q (q (w 0x16ac11a80010296 0xf8c26b867d188a 0x3a407680050ffe 0x8c1f180c48003) (w 0x31600287ff171a 0x31433b86e5052d 0x1ffc0008b8d0046 0x19dc37240c5800a)) (q (w 0x109c39283e70322 0x8c38180c50296 0x45c680ed07c6 0x31ca062c0050ffe) (w 0x265c3a78403008e 0x128c0508c25116a 0x1cd43a7875f17fa 0x33aa050c703116a))) (q (q (w 0x226c37985e513ba 0x201c2b186f70c6a 0x201a0a8c3f30fe2 0x122c234879109de) (w 0xcbc05081510836 0x147c06285af0b32 0xf8c26b8001099e 0x23c40280050ffe)) (q (w 0x200407681990ffa 0xf8c69b400181d2 0x400287ff0143 0x1bf450d81408003) (w 0x1ff40b2808f100a 0x39c21740c58332 0xe3c3fa893f0626 0x14fc2748a3306e2))))) (q (q (q (q (w 0x143ff83e319da 0x59404788050dfa 0x43fb80c501fa 0x2452062c1990ffa) (w 0x157432f845b090a 0x1ffc1f1845f1886 0x23c40286fd000a 0x6643fe80010fee)) (q (w 0x118c1e14001818a 0x310c30585a501ce 0x14ec4fc855509aa 0xf8c06280010a3e) (w 0x6643fe80050ffe 0x2aa43d640018076 0x600287ff0002 0x182002c69d0a51))) (q (q (w 0x1aa44b2403b896e 0x1e0038e10811f 0x3160be817905d9 0x3a60808c730f19) (w 0x12602080491849 0x11a43158553020d 0x187c11d8a7881db 0x41e1a788e881fb)) (q (w 0x39b20a0c9bd0001 0x1c1a0a8c1ff17f6 0x97207dc0fb020a 0x3ec4da85b90082) (w 0x1a8c4b7871f0e4e 0x54e48d882c820b 0x56e41985630679 0x572082c2b90209)))) (q (q (q (w 0x20aec559012a 0x7bc19b4171841e 0x1a1c34a82e882e7 0x4d609a845882eb) (w 0xf4a0c5c19f0001 0x12720c7c6fd0536 0xb141a0419f8936 0x1bec4e889a6837f)) (q (w 0x78e309866a838f 0x2c6c53d84770cd9 0x179c37c888b0c6a 0x179c4ed8d0683cb) (w 0x1a344a0420f9702 0x341c111c5691c26 0x27640c285eb08a2 0x1be41d387dd14f6))) (q (q (w 0xf1c2f241858c6a 0xe741cd868d09f6 0x10145b089411136 0x8ee37c86350ad2) (w 0x19ac256895d0f39 0x9261cd86151046 0x341c53d8b611542 0x1be41d381850476)) (q (w 0x208a12ec7dd0c6a 0x9ce000825f9672 0x142c1e583990389 0x27e1b3809e852f) (w 0x92c0d6803102d5 0x1e74038809f079e 0x19ac2278453095a 0xc42018c0010c2a))))))) (q (q (q (q (q (q (w 0xc40ac81d7086a 0x1a3c34886c1052e 0x1bbc13986850d1a 0x8ec6838a7b041e) (w 0x18d437c83a7030a 0xdb2018c25d0fba 0x8ec68380310492 0x1be431a8185074e)) (q (w 0xbda018c7dd14f6 0x14fc1f989411166 0xdc431a88a11a76 0x208c018884d0226) (w 0x1f740f240718736 0x3214683409f8062 0x1f7453d89db056a 0x18d403886ef0d7e))) (q (q (w 0x271c14b41138df2 0x293c0d88cbd1046 0x14fc3ee8a7b08fa 0x1c4377869116c2) (w 0x213442c86f90c6a 0x15ac04f80010062 0x1c437786bf16c2 0x17ac01886f90c6a)) (q (w 0x208c05e80318226 0x1b9c63486bc80e3 0x18d42b38df91a0e 0x27e03885eb036a) (w 0xd0c1a78197133d 0x24645d38371075e 0x18d43ee809f0227 0x1c454c86870d1a)))) (q (q (q (w 0x44a04fc0311066 0x20cc34686350fba 0x1c454c86870062 0xfcc04f884d05c2) (w 0x18d42f5807111be 0x1b9c3f186bc80e3 0x2134278831116ce 0x1c434a800113e2)) (q (w 0x18d42f183f30a7e 0x1bbc64089da813f 0xecc11989e68227 0x1e8a0acc1e70762) (w 0x2dd40ac827104f6 0x1c401888330002 0xec204fc09f0362 0x5661d783470432))) (q (q (w 0x24645d3822b06e2 0x18d43ee868d013e 0xc441980710002 0x27e153824a80e3) (w 0x14420b5c4710dad 0x86c1b480871a22 0x161c1358260830b 0x55435f82cd0dea)) (q (w 0x51c44e862f06c2 0x3c42b1823909da 0x12dc3cd4147810a 0x182c0fe8b5882ab) (w 0x270407983a4835b 0x2b4446940f3843e 0xebc246849706ea 0x6d614182770aee))))) (q (q (q (q (w 0x75e2ae85610875 0x7961ea89cf07dd 0xd0c00b89f70ee1 0x2acc1ab805508aa) (w 0xcc1f780e701ea 0x7961ee81e50af2 0x1c0c4cb8e23084d 0x107423283fd0642)) (q (w 0x1cc1f7843d07c2 0x17b42f380010f16 0xf74439847303ca 0x15e20f2c3f10ada) (w 0xe20f3c4d501ce 0xd0c040420f8686 0x14b41078ccc8103 0x5f60be852d0ff2))) (q (q (w 0x2dc41ee852d03ce 0xf541f881e50f6a 0x79e2b182c883cb 0x192107ce31107d) (w 0xe741f440658af2 0x87e1ce829c8433 0x144a119c1610531 0xb0c167423b8d4e)) (q (w 0x36261800c8493 0x15ba12ecdad1955 0x89407942618dee 0x896356889281e7) (w 0x239a05fc253017d 0xd3c3c242738c4e 0x8560bd8214852f 0x3b214cc52d132d)))) (q (q (q (w 0x5ec39d40ed87fe 0x7e072801e853b 0x2159c59b1c3d 0xa84000429f853e) (w 0xa8e15180008543 0x20cbc1970001 0xaac00042938526 0xab615680008557)) (q (w 0x2163c5ed0001 0x17ac00042c98bd2 0xb6e18b8000859f 0x216ec3190001) (w 0xa5400042af855e 0x7ce0f98000852b 0x203bc0770001 0x674000407580ea))) (q (q (w 0xb8618a8000833b 0x20e5c1cb0001 0x74400041cd839a 0x66e0cd800083a3) (w 0x20d0c1a10001 0x73c00041fb83f6 0x81e1038000839f 0x2102c2050001)) (q (w 0x824000420d841a 0x76e0f081da8003 0x6aa0eec1e103b9 0x78418f41ab83c2) (w 0xba60f085f48413 0x1ea179c1e10be5 0x78418e407b83c2 0xf5c5bd84f683c3)))))) (q (q (q (q (q (w 0x7bc49f42ff87b2 0x33ac57d877a83df 0xf641eb8b990f6a 0x1dc469581ee8603) (w 0x2dec27d853f0602 0x11cc16383d907ae 0x1c24675877a8603 0xf641eb84ff0232)) (q (w 0xe2c0ff43058f12 0xc120ffc38502ae 0x1e2c18087890376 0x11cc16385e705fe) (w 0xaf615e85d885ff 0x303c5c582bf1661 0x1b645d8822d12ba 0x62c2e0430183d6))) (q (q (w 0x842b943058af2 0x222c3c585770922 0x11cc4398abf0ef6 0x33aa010c52d07ae) (w 0x1e2a08cc2610232 0x14d41dc8789006e 0x7d41a383511272 0x4643bd83831236)) (q (w 0xf641eb80210f6a 0x16ec2ff84730666 0xbfc1ed81e50af2 0x2ec412487888043) (w 0x7a40d88a570f16 0x604239833307ae 0x7941ed85790b82 0x843b8807305fe)))) (q (q (q (w 0x14fc5cc8d068043 0xf5c2398aa10232 0x10c421b842b07b2 0x14941fb8498862b) (w 0x2b340f485c50a6a 0x12140c08b671186 0xa9c309864b0b7e 0x10c423982170456)) (q (w 0xc5e0f280730b8e 0x14942dc8a0d13ad 0x7d433183550a6a 0x16fc3bd85ff1236) (w 0x1cc18b81ab062a 0x6ae0f282ff0042 0x840d580550ee1 0x55c47041ab85fe))) (q (q (w 0x1dec30e88c71b32 0x6ac3c5888b0bba 0xf5c23983db0042 0x32343c4402185fe) (w 0x17743bd81d10c3a 0xf6c3c5888b0bc2 0x55e17f83d708e6 0x3ac3da891f002d)) (q (w 0x1dc416d8473174a 0xe3c1c187890357 0xf6c0f282ff060a 0x1540d543158042) (w 0xf6c0f282ff060a 0x6ac63387888357 0x79417f8305062a 0x840ab869f07b6))))) (q (q (q (q (w 0x6ae156820c82af 0xc12106c0f90905 0xf6c0f282ff09ba 0x66c5e443158042) (w 0x7940ab877b0232 0xbfc1ec83d708e6 0x8618a87b50042 0x64208cc1d10bc1)) (q (w 0x313c39280e70faa 0x109c19780df1822 0x1c0c4d68ccd0a5a 0x98c0ed41578b46) (w 0xc56163830485ff 0x155466682d1189d 0x1e2168c3e30a5a 0x437e81d708b6))) (q (q (w 0x147c29682ad0f6a 0x39c6f5897d0ee2 0x3ac00b861102f6 0x840bc85bf0bfe) (w 0x11cc69582c703ca 0x14541eb85dc83af 0x1dec1ed84730c6a 0x381420483f8862f)) (q (w 0x1fa218cc0e707c6 0x39c12d85a90812 0xc741f185aa863b 0x75c3b783138626) (w 0x11cc167831683af 0x75e0eb87a8862f 0xdc41c1893f0ee1 0x1dec34e86b30dc2)))) (q (q (q (w 0xc760eb853f0ac6 0x1dc45aa8081075d 0xc4428682e106e2 0xf640bc817b1b5a) (w 0xb0c18e84fb0d12 0x2060eb8af90f12 0x1dbc17084e11295 0xfcc1eb8c251b5a)) (q (w 0x49c09280f70102 0x2060eb8af90f12 0x23f40bdcb25051d 0x1a743598b6f0dca) (w 0xf6c18a876f10e6 0xa3e0eb847303ca 0x3dc39b890d0241 0xf5c1308ceb0456))) (q (q (w 0x1a7c5f98b7507b2 0x1dec18b878b01e6 0x1bc03182e1051e 0xf6c0eb83150ede) (w 0x204039847303ca 0x39f43c4428f8ee2 0x24a147c771051e 0xf4c05c845d11fe)) (q (w 0x1bf416e81670b26 0x12bc02f81d7051e 0x1cc037878f055e 0x2782049c4730102) (w 0xb844e0877102ce 0x22043c483710706 0x158c3bd88850d3a 0x1bc3c780930a7e)))))))) (q (q (q (q (q (q (w 0x2040eb847300e6 0x119c35a81d88103 0xa7451b40938aee 0xa3e4d0876e83b3) (w 0xf6c0f28473062a 0xa7604087b503ae 0x1f542bc8e3f0041 0x1ed40eb852d053a)) (q (w 0x1384728429d8102 0x5e40be85c30bfe 0xb843ea85790042 0x75c1ed81e5053a) (w 0x39420bec0810f6a 0x3142e180d70bfe 0x15e401088ff02f2 0xf6c0f287d50412))) (q (q (w 0x1e2421f801703ae 0x5e04087b502fa 0xacc5f9870d1c2d 0x1e2c49c8316818b) (w 0x304422380db018a 0xc5416e876f0ee2 0xf6c0f28473002e 0x1e2435181d70a5a)) (q (w 0x5e04087b502fa 0x2043da81d7051d 0x24c2b940c5802e 0x845e587ab0686) (w 0x10fc00b80c50af2 0x1ed4296817d0f12 0x1ea400bc1d70102 0x3160b18a728043)))) (q (q (q (w 0xb5a0bcc085055e 0x760718123003a 0xabc0e882cf0001 0x7ec735801682fb) (w 0xb6c0d54017805a 0x17940ed82ce805b 0x317431a868d0bba 0x1a1407881a28357)) (q (w 0xb741e541a38d22 0x74416d8a3683b7 0x103402c879883cb 0x16608c839505b6) (w 0xab437e82c70cdd 0xeb20fdc4a90c22 0x2a44560428f8c42 0xa7615b82c505f6))) (q (q (w 0x12e05c804b0169 0x2e637988990de1 0x5b20d0c1a1040d 0x45c187416d8706) (w 0xd3455842d7839e 0x10c023812285f7 0x11e09780d48087 0x2b0a06ac39b066d)) (q (w 0x772097c38f1ada 0x454735830b04c6 0x62c4c043158596 0xc7e0b68832863b) (w 0x9601380251171 0x177a15dc3490575 0x112443c432783a2 0xc246d882068667))))) (q (q (q (q (w 0xe0431688c0866b 0x9342368d84866f 0x27f40c185d10b9e 0xc443dc82db0362) (w 0xadc33f85370616 0x138c16a89c505b2 0xe6c1a187dd01ce 0x1a7c703803110b6)) (q (w 0x72a0c1c03110b6 0x71412480f7162a 0x1f740c183630d36 0x19ac0c08dc48307) (w 0xb1c256833110b2 0x2574039879d05ba 0x2b1409289db01ae 0x159c2b481011a0e))) (q (q (w 0x2a8455c821f0c7a 0x1f741b1835d038a 0x60c411803110b6 0x2ffc0c688588663) (w 0x276c5a38385058e 0x15a4683810118ce 0x87c31e8c590d7e 0x27f4126829b073a)) (q (w 0x241c06c80e30f72 0xcc442282b9115e 0x1f741a181831046 0x60e018885b0d3e) (w 0xdc46858c730f39 0x31943dc869f1146 0xc442d81010572 0x65c1208ac4831b)))) (q (q (q (w 0xab416e81db06da 0x6c5bc8002843f 0x96416086310efa 0xdf417e82f708da) (w 0x6ec34f864d119e 0x63410f81010007 0x7620c6c03110b6 0xe6c28582c313da)) (q (w 0x97402b81dc83b3 0xab455c82a70d5e 0x8661cd83cb0432 0xb6c03689a5024d) (w 0x1f7401881d90432 0x36e43dc8d0b0f3a 0xe6c0ec821905b6 0x1f740c1818d1046))) (q (q (w 0x72c12440318062 0xdb2036c363038a 0xb6c16b4183832e 0x60c172418d8736) (w 0x1e9a0c1c2dd03b6 0x358a0edc7c31c06 0x25e20e6c2cf039a 0x19f45a242198376)) (q (w 0x134447688e1043f 0x87c476424180a2 0x1cc091821f89a2 0x1a2408b8cea8493) (w 0xbbc2bd80211b06 0xb0c3e987b30b4e 0x3bc172429b842e 0xa6e3d985a70536)))))) (q (q (q (q (w 0x1ecc3df84630481 0x27141ab83550632 0x90634f851f01ce 0x29da14dc2170535) (w 0x3004190804907fa 0x248441a859b135a 0x24ac36240498d3e 0x1e2160c6351b96)) (q (w 0x59c40d42d78056 0x8a40cd898e8643 0x1a1436086e90c82 0x34437883ab0de6) (w 0xa7c1e543318b3e 0x1b043208229038a 0xcee16e86f10de6 0x2102152c1670549))) (q (q (w 0xfb428e433d8202 0x75a0d3c617034e 0xd0600580150022 0xd2e41383191049) (w 0xd363de83190f75 0x27a1adc16519d9 0xf740198ab30686 0xb1c0cd86130b7e)) (q (w 0xd020cdc0e70696 0x158c1da86f10d7e 0x13042428bd08683 0x32421a5c5630cbe) (w 0x129431d866d03c6 0xd7e44d8cea86bb 0xbdc1f9861d01ee 0x158c0dd820b0432)))) (q (q (q (w 0x90e0b282428433 0x821becc730f41 0x2e00a80110016 0xab415a89db094a) (w 0x4631a8649059e 0x6ac2f2805719d5 0x317434686351136 0x185433540158ac6)) (q (w 0x101400580578952 0x3c0eb41ab802a 0x30467542b58012 0x69c0eb81170703) (w 0x98430a864b1922 0x343478691056a 0x12a42b189fb18b2 0x29c1cd83b50016))) (w 0x14f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,8891898153709592715286),(2,69826572492829),(3,12215050373),(5,14631420108),(6,8486502191234995904659),(8,77380661380308377942892584),(10,5192928280801167213442283418861742),(11,64986515060305552884154408),(13,180229),(14,29140413759493),(15,3556843525),(16,9798992004),(18,37936842579973),(20,7674638256168252850309),(22,72846340790326953545629736),(24,633902378027454701413227020384),(25,1613965),(26,21460573363691889757585447),(27,127008962437172),(28,73751411773994994248482868),(29,15101247681),(33,4764893191),(34,30830929201459865328386116),(35,7748474770410060284051),(36,1026926275069706304),(37,7674638256168252833927),(38,8523653185),(40,3689763188792139022376),(41,13825794191),(42,127558717284405),(43,77380144857960215316136109),(44,38552297673994586739347457191703756840),(45,1148550411634647175),(46,1080950232232017972),(48,123709421002838),(50,8449478081654073696308),(51,8523620417),(52,1148535560240545856),(54,7121294493397645951016),(56,631422266376505428131087573088),(58,79723788034088),(59,79723788017704),(61,75325540171817),(62,16107880560),(63,72544072586067930839965760),(64,1013428123457339524),(65,72544072541023138473230400),(69,69825364328489),(70,8301958159064376705157),(71,8523276338),(73,436901396831805500),(75,4686022496006555099177),(79,72846488364282292471103628),(80,6778527797),(81,4026966021),(82,8523472904),(83,348491517758036865688078576527849634045993),(84,224308895670348),(85,8523669551),(86,1080969473349263401),(89,1080969473349197862),(92,77380661335267431517880482),(93,77380661308242536896782496),(94,123158187999287),(95,69825900978223),(96,896320791733747847),(98,72846082459334432886194312),(99,572019281995808830),(100,125901665017873),(101,8523364137141049639047),(102,218256615071752),(104,1966243),(106,77077876405968025511034932),(110,71939609680689989180268552),(111,55529901105197),(116,85771571093532),(117,434205),(118,69825901289551),(119,86321663205428),(120,86321663090740),(121,105565465796771),(122,81923415244853),(125,213858702778372),(126,572019281995743270),(130,3763586181239612440580),(131,62129185497141),(132,3691151367),(133,6510092341),(134,633902377990552206066553643028),(136,69825767161901),(137,633902378359572668580665860161),(140,8560329705973257527336),(141,8449626711987856973876),(148,26642382866),(151,69826908110903),(152,9224371956933029240979),(154,42373564408839470758464555374125219986),(155,2878034382059611734060),(158,252558810625198520023753236484),(160,1031427681042202664),(163,190834665365092635774564244684767738795570103355220020),(165,55530639360008),(166,11878604836),(168,436890949189484588),(169,1144014368158744630),(170,14362476560),(171,55531847401540),(172,35738289012777),(173,631419243434591389436049096744),(174,572000587546312721),(180,5172611205853879597356539876401216),(181,33854018585813373099032620),(182,69825834000437),(183,77380144830940816575168676),(184,8560118009300698333224),(185,594280437793124716511207915572),(186,1022420481855356980),(187,6789226075717821235220),(188,72846082373759442292351016),(189,2576168112700791787168167268515856),(190,72846303851792363083071528),(191,5369266181),(193,633902376256405119307027480616),(194,52291945363584463420923956),(195,69826572566636),(196,1026926272452141097),(197,125905154768936),(198,9408807857626910089256),(199,72846082535912671599255712),(200,10773132750418941878276),(201,10773348923201055662084),(202,1026926275740565557),(203,95118829191208),(204,97),(205,596756619291444096374371950632),(206,90718635196456),(207,131951059804241),(208,70126146975193350708174888),(209,1130498624762978356),(210,125905692565556),(212,125905155432500),(213,2854842513474000277851872620734457832185118893),(214,67077122334797),(215,1026915284114505781),(218,4169401060404111048753),(223,9224227824150619832372),(226,869298643609600052),(227,631418941572075909889666580532),(228,105563585773628),(229,100617059360808),(230,1085494518957334568),(231,100616522227752),(232,127005875298344),(233,5172633488774476053746941877870742),(236,77380661380287484738854964),(237,1144000076923781173),(238,1035923583015108649),(239,1035932929870848134),(240,101717039816745),(241,77380144857962414540718253),(242,9408879915220948369448),(243,1148541615004549206),(247,8449478081103243952180),(248,38387527302855832113430532),(249,101716705206312),(250,8523710524),(251,32946955232168386857746478),(252,9002853371271070253108),(253,8892362091551488745512),(254,8187912261),(255,436883802162561047),(256,69827176570927),(257,7584129077),(258,6789194543930004275240),(259,8560118009300832780328),(260,105565532897321),(261,77380661294669605875671081),(262,26642407433),(263,8302030241950000717958),(265,549501284329029677),(266,557135888794662531743066685492),(268,5192928275964873157226666106740777),(270,224876770549801),(271,4353895522739842899988),(273,77077913376038259464462529),(274,463909248217432086),(275,8892402629996791210129),(276,102266259734690),(280,55531914272813),(281,77378373727311666691154065),(284,66497856775238581174181940),(285,69825297309743),(288,8302030234246976110645),(289,633893309312767016789217656989),(292,4353895522739843047444),(301,7315300388),(302,7121271975400315388054),(303,123157516910633),(304,77077913344504263832076450),(308,32945590051500394952376348),(309,16040190086),(310,19663724553),(313,4685981962510329921594),(314,4362461201),(318,277313379838514095941117673481),(320,4362444817),(322,572022031244599355),(324,224854490456110),(326,117268165906562138230816784),(327,62129655570511),(328,8560320682279045922876),(329,106114751782952),(330,97318524297256),(331,59377990410260),(332,504454290992644112),(333,347125403157932172869102236145013766914076),(334,262729227853272037890109266130839248732182),(335,106114751766568),(336,97318390079528),(337,132503030833192),(338,77379554359468629777588276),(340,1153061708783010014),(341,106114751537192),(342,132504104607784),(343,132503030603816),(344,77380661420844620061180066),(345,64878099079175),(349,3959857172),(350,35738154868777),(352,5192928283823850728894325843427490),(353,12282388532),(354,12550823988),(355,132506789388328),(356,128108608659496),(358,1148544363515281623),(359,132506789404712),(360,6778789941),(361,9408924968811823866001),(363,81923281068166),(365,106115288719400),(366,106115287646248),(367,16040583295),(368,101717106917416),(369,26642669588),(370,846777896022474804),(371,9002857885867223318580),(372,131957033566249),(373,9002839868169239298100),(374,9002857882567748780084),(375,828757449729155124),(377,131957033582633),(378,69826572566629),(379,34088551759894),(381,508942496181952557),(383,860287595594170409),(384,35667444213205072534093832),(386,8560320698773867495464),(387,62129185398829),(393,827445),(394,69521167556555819269013545),(395,8523053361275547402280),(396,6913040437),(397,38387527307341837407453206),(398,8449437548705657290792),(399,8265006105976168513589),(400,633902377437019262421562433588),(401,4685977453959947206716),(403,8781695141208057634856),(404,1085494519158644788),(405,60480052568102),(406,9482639882014462361750),(407,6778495012),(408,42540468473847584186827321349858902056),(409,33853944789828779494457388),(410,4705987024999377424435598043922472),(411,572022030774837295),(412,1153061707239088283),(413,5192928277778520478883449321979944),(414,531458844581527593),(415,8523276341),(416,633902378027459205013593112629),(421,631422266118196961304475049992),(422,1035953269090197532),(429,77380144799411770893017245),(430,5192928280801130319949736476778537),(431,633902377916778744420364763286),(432,103916399468596),(433,106115557072948),(434,106115556941879),(436,103915459944500),(437,110016751094943378238251052),(438,140200686117036),(439,247615211566051757398566412292),(441,1819489987813892140),(443,1035927981531652233),(446,126453501706262),(448,5172571586936365671812076296913031),(454,38385719337267581029810204),(458,869299743725289634),(460,8523265057949247488175),(467,1153061708313092311),(474,1148550411231813822),(475,6510190609),(476,4685936907269448351788),(479,117660696944726),(480,73752924452052736723288116),(482,21103969179243981175828082661788172332),(496,5369266217),(499,88255311515560969450618884),(503,13691822212),(504,15302434948),(508,6778486837),(509,11073790050),(512,35665599322618872151064580),(519,126457663250566),(522,9445881515601102069975),(530,1144046254264082485),(531,224306412503116),(544,279807093676073700546348187692),(549,3726593625445262999556),(557,77380144799411771899355281),(564,8523489359),(567,572019281995751477),(572,6509994013),(577,26642366473),(586,4169455102501000265774),(600,794644),(603,87),(606,7919591511),(611,8560329705974398378119),(612,20273120512623192550100789816210112533),(620,33538326241321),(621,463904850171043881),(622,794677),(623,75566055071188231870718099),(630,77077913344508114605678737),(633,35737349488681),(634,67074571878445),(645,106115288719412),(647,531481385576570927),(651,122608030015634),(652,77380661380303427791503405),(653,62128581615676),(654,1130533264211607716),(656,8523358261),(661,49483258363945),(663,1080982120351064196),(664,67076719624269),(665,3025617340748225937428),(678,508950742452011053),(700,16443547700),(701,9002857885867558862900),(715,9445746394416463192209),(718,1013430327178879111),(720,1130525566690705558),(735,1062977070777794724),(748,35738154770436),(749,17047404670),(764,8412422444675662381108),(765,37936372719621),(780,131957301805228),(781,77380144857964065150337196),(791,851275997957562420),(795,8892375605649576943782),(803,1080995317645164718),(804,1148550411634614491),(817,7248240693),(819,14362574876),(820,15436791910),(844,77380144655275689948479540),(845,1148524020133707828),(848,846777894210412596),(862,140200551833772),(868,67626206666772),(875,33854018585804027250196524),(877,77077323035185856701276317),(878,745532),(881,77077913330981370321977396),(882,67076987822125),(884,131956026753228),(897,745540),(900,8523276326),(901,213858904293420),(902,218254266122244),(903,69822545502228),(904,222652312633348),(905,224851335888900),(908,572009384579162156),(909,6241763369),(910,3318043),(912,3252517),(914,3350821),(917,76775645027646455489609894),(918,123155772080188),(920,213861052039244),(921,217707194990636),(922,216060075294796),(923,222105241501740),(924,224854020571180),(926,34637837885481),(927,15034138720),(929,3320765255823652986886),(932,175375997321260),(936,61579429937193),(940,217709342736460),(944,827483),(947,47153641555681391724101660),(948,72845898136035275568423069),(955,4362559541),(961,1031444175261311109),(969,42539859885178602026033845146686504988),(977,31888924573737),(991,8302030241949530955840),(996,8449437545956878884916),(997,631421963886624947013768462493),(1008,531458295094239254),(1010,828762947891413044),(1011,30240126844950),(1013,1148550411634647206),(1014,2751643653),(1015,34156250045217882449068076),(1016,8523472967),(1028,33854018585800178959499308),(1029,125350835658793),(1044,88255274414892394825711620),(1047,18135842856281024290144260),(1061,8523358268),(1065,7121271975400583823510),(1070,22542538678277),(1074,26391030702085),(1085,9445746397715736666272),(1086,77380661398322226495422679),(1087,1022420481855488052),(1088,69826907979838),(1090,8523595831),(1091,69826907979835),(1092,7248511044),(1094,7674732831760427630725),(1095,4026982453),(1098,8523620407),(1101,1153061708313116883),(1103,67624126308374),(1108,8523579452),(1109,67077793497165),(1110,463901001410486280),(1111,3691421725),(1112,1080987620459790493),(1114,26575872078),(1117,77075773310498890396647488),(1118,163857),(1120,69826908110910),(1122,1819489987478233126),(1123,8523726910),(1124,69826572492892),(1125,30240126607365),(1129,3320765255823988736044),(1132,77380661164111953577566368),(1134,101162653884468),(1137,1148522920622260386),(1142,50582769532934),(1143,72846562326919316090921136),(1144,925773),(1145,69825498357789),(1148,101161848176669),(1149,33854018585810625662386222),(1150,8523358256),(1151,106115556941876),(1156,217707664891948),(1158,27179261958),(1159,8523620432),(1160,7584129044),(1161,1783478785128742988),(1163,454892702644117542),(1165,8523710556),(1166,6644334612),(1167,72846082535910472508784797),(1168,125357211033664),(1169,1080989267109191734),(1171,7584096348),(1172,77077913376038257987870882),(1173,9445818464106941382829),(1174,9408924972660719100111),(1175,1148555905367113890),(1179,8117414155484147056661),(1181,62128917299217),(1182,1022418281489924148),(1185,15905800284),(1186,73753035317191151377662044),(1188,2751643665),(1189,4698177577),(1192,35667481106713563736735750),(1193,105011279749173),(1195,125356539945014),(1197,633902378027517755657307947100),(1198,450577),(1200,8412548518521824772136),(1203,2393596711172995571834372174790660),(1204,9002857885867223064628),(1208,3556950021),(1210,6174548021),(1211,8449437545957482864692),(1215,59380406452284),(1217,101161848504372),(1219,4026769428),(1220,6174572604),(1222,8301958157414907936913),(1225,131951865233429),(1228,3557179428),(1229,450613),(1233,1080990362929848399),(1234,123151745196053),(1237,4362444841),(1238,827469),(1240,450567),(1241,1220630),(1245,69521536649081426923864198),(1250,50581561843732),(1252,8523260544995784310824),(1254,67077793030189),(1259,8523726871),(1261,9445818464106941358256),(1263,3221561382),(1264,72846082535909921343668276),(1265,100066027552789),(1266,604182446138273791361476362268),(1267,35738356121641),(1268,5503164436),(1270,1148524020133584948),(1272,6308945990),(1274,15053047622286076117036),(1276,7248584796),(1277,9408965501208202059959),(1279,9003042556540749717573),(1282,633893309312739995191453434013),(1286,38387490413869084560539692),(1289,9372044992012438880411),(1295,1071983720074371111),(1298,62129185521700),(1302,38386789261939053112442908),(1304,633883637721715641268445642897),(1305,8523595838),(1307,9408708773487305965734),(1316,69826572509278),(1323,1085494519158849702),(1332,9408852906269715611798),(1338,66497856797758229383905413),(1341,9408924972108614082722),(1342,10470203527),(1347,819740898450972726),(1348,77380661380303427791585442),(1350,139653278580805),(1355,7584145509),(1359,6493974569610130817105),(1360,9408924967160811716770),(1364,827421),(1365,62128917086216),(1366,237576),(1367,7584096333),(1370,31131979875570177766735876),(1375,8523620444),(1377,64875347238962),(1378,450580),(1380,633902377326298265033976938658),(1382,3221561380),(1383,495452590638030889),(1384,794715),(1385,283757016315666440),(1387,69826572197929),(1388,62126769537065),(1389,671773),(1390,237590),(1391,450589),(1392,139648446742583),(1395,64875347238931),(1396,6174548027),(1397,19),(1398,6174498845),(1399,6510215247),(1404,450568),(1410,1013429776952729733),(1416,3252265),(1417,69826572492860),(1419,9371914363979785339006),(1424,594278925824170941534547869856),(1425,13429734148748914294845),(1426,572024230804594735),(1431,794701),(1436,450601),(1445,335877),(1450,335892),(1459,5369282601),(1463,8523358267),(1466,532539),(1467,19345063877848428137775132),(1470,1157565304919687264),(1472,1085494519158989007),(1476,4353895502397200211990),(1477,64874877435942),(1479,33853944789827131569438764),(1483,9445818460806795624557),(1484,794718),(1487,69823350825001),(1490,1040481),(1492,91811972677640),(1496,56628540153892),(1502,13355221033),(1504,906210194089666827543604756526),(1505,62129185620016),(1511,999917328870326343),(1515,7584129121),(1516,77380144655277889709908113),(1517,6644531220),(1518,4362469421),(1519,77380661420845722727334094),(1526,6510207044),(1529,531481387657076783),(1530,6778798157),(1533,794703),(1534,12027736550504988786756),(1536,531481387455864900),(1553,7584129084),(1555,7584096350),(1557,531485236082262095),(1558,531486885349703759),(1561,8523751521),(1578,3557007382),(1582,9445881521099398504670),(1587,64875347238965),(1591,4362526773),(1593,180241),(1594,69826572509246),(1595,69826572509239),(1596,2751627281),(1598,1148538315932745878),(1601,9408852908469007302810),(1603,3691151368),(1605,131957301805245),(1608,128108541542441),(1609,77380661380308926557970608),(1613,884827),(1623,1819516376227233845),(1624,26642366468),(1629,1144046262788145329),(1631,17047142519),(1638,6510116924),(1640,8523538514),(1643,50581092057133),(1644,131957436235919),(1648,712745),(1649,999917328869752873),(1653,9408852905719624155286),(1657,2292162378722577750525911377485865),(1658,8523726935),(1659,572017629976780822),(1662,30829305680793252013326340),(1664,277332120254906584634660798468),(1668,3320765255821304053764),(1677,4686022498755535536207),(1679,26642407428),(1683,405366852047486982),(1685,434217),(1695,62126769496111),(1697,27447697414),(1698,292766964685053972),(1700,4686022498755535159343),(1705,633902377990552206066352316566),(1708,139648446742549),(1709,123155772080149),(1713,8892375605650314879142),(1714,58337681405931764137042065),(1715,4686022498755535536175),(1717,9003056068993060470933),(1720,62129655373872),(1723,73753330478608783041462404),(1730,418877650191630380),(1731,292768613348335620),(1737,6510133265),(1739,26391030841351),(1740,8523726942),(1741,126454307012629),(1749,77380144830941916288123055),(1753,35737685041172),(1760,9999400968),(1761,1220649),(1766,114906549305452),(1767,69826371108911),(1777,335901),(1793,3557007377),(1794,7248601189),(1795,1237045),(1801,9408884439714182652111),(1802,7932987261437885997188),(1806,50582769991700),(1810,14362787894),(1811,14362869824),(1819,2393579378500993235165046339125292),(1821,6174179347),(1826,67103316034428399917351046),(1828,925793),(1833,69825901027369),(1834,1548317),(1835,491549),(1838,532509),(1844,29319956358351315886194692),(1845,968375087236694163),(1852,26642399250),(1854,532535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755655 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186a0d3c59d1375 0x71431c81cd0b3e 0xab4167869907a6 0x31e43ca41d785ba) (w 0x65c2bd42b593c6 0xeae0cc8822872f 0x361c1d6c711195d 0x73c08b87e48777)) (q (w 0x6d41d941cf85c2 0x21520dac34f0a5a 0xef625b852d124e 0x3fc00f89090759) (w 0x4840938db30906 0x217c4d283ad95d6 0xe5a1e1c1991066 0x24c564887d0686))) (q (q (w 0xb0c29685730a7e 0x20ea1cbc0d105c2 0x1cb21cbc3971c92 0x50418e834300ba) (w 0x216c42f8a9710b2 0xb8427f81cf072e 0xe5e38283ab0786 0xe5e1cb83bd0e7d)) (q (w 0x2f21dec22f0a99 0xe5e1cb80bd8332 0xf0e0c987210ee9 0x1521e3c2310765) (w 0x20cc18c8859058e 0x72c31787b887ab 0x35c1a18335130e 0xb1c18e818b0282)))) (q (q (q (w 0xf5e16182e10fba 0x38145f98c0103ed 0xf8c4d687610b36 0x1a7c5ba83d710b2) (w 0x7dc73e882283ef 0x66442d883307aa 0x12d467541f7872e 0xdaa1cbc0f709a6)) (q (w 0x1c943988779185a 0x8d433f81930e3e 0x1b2416a82d90a6a 0x28c0738975052e) (w 0xc6434f834f0dba 0x9dc314865a87ab 0x1c7c398870b0912 0xa5c16c82350326))) (q (q (w 0x308c47880e70eee 0xf541a786dd10da 0xdba11ac34f0146 0x19ec33f89cd185a) (w 0x28c36e82d505b2 0x1d241c9429791e2 0xa3c3658bda85ab 0x173a1b7c69f185a)) (q (w 0x93c2878413123a 0x36143f784410cae 0xdbc02885250d96 0x23c415d829706aa) (w 0x20ec34f80e7152e 0x2ba11ac235106e 0x1740a1809900ea 0x1ba20a1c0d10c5e))))) (q (q (q (q (w 0x12c05b80890136 0x12ac25386e88113 0x26411440898112 0x161c02580b7010e) (w 0x2242198415034e 0x391204cc0d100ea 0x1afc260840f09be 0x164a04dc433085a)) (q (w 0x20406780d3065a 0x103c046898d0956 0x1ac6c340cf8016 0xecc09381210506) (w 0x39e439941a7875e 0x3941bf82831b0e 0x69c1d783b316ea 0x30046c241a795d6))) (q (q (w 0xf8c2cd89830462 0x94418e837510ce 0xb841d9805d075e 0x21b4415869f039e) (w 0x4cc0df4231834e 0x50c04c80890d82 0x22602e807502c6 0x3364323847b0161)) (q (w 0x24bc0df86f5027e 0xa8414a862f0452 0x3440b180750112 0x196a03ac05d0ac6) (w 0x1b743f781370912 0x39f4118408991e2 0x2c40d387c08163 0x3fc48640b19cae)))) (q (q (q (w 0x2bac2418127024a 0xdfc48487370267 0x1cdc0998732826f 0xd4409b83b104ee) (w 0x166c1fd4133868e 0x50402e886705ca 0x20ac3e081cf05c2 0xd4c1a1813310da)) (q (w 0x1ccc48682e28267 0x4fe1bc89b106e6 0x1cdc399890d0251 0x4fc5738d3f1362) (w 0x4a63518351068e 0x8d40588e7d0265 0x12dc0d388548163 0x4a40a08e248267))) (q (q (w 0x2a5c42781330686 0x12dc05888550cd2 0x17418e40b1846a 0x222094c1cf05c2) (w 0x33a044c70b051a 0x26437a809b0c8a 0x1b4c14a86b10a3e 0x8ac30482290d9e)) (q (w 0x58c03a81f90112 0x25741c2838b0f2e 0x15e40c5856301a2 0x395c3d98129103a) (w 0x20ec41b8a97106a 0x1824044409986e2 0x227c15f81c10d9e 0x25740808ac305ee)))))) (q (q (q (q (q (w 0x4a440e80990d3e 0x2a5c72b88350f66 0x1bd2044c8371076 0x1964176861d0d22) (w 0x9a43d9822f00ea 0xe2c3cb8add16ee 0x62c2b1895d0202 0x20d40a0881d0af2)) (q (w 0xd0c41d8837152e 0x1d6044832506e2 0x384084836f11d9 0x106426940998a6e) (w 0x2ddc06b8dc1077a 0xadc34081c105da 0x40456187e105ee 0x26403a83430d3e))) (q (q (w 0x62c2bc8141103a 0x2241a18a97106a 0x2c471388371076 0xdaa03ac23503ee) (w 0x25d416c86c90786 0xd3c05180e707f2 0x2261a780e71a8a 0x26e03a80998c9a)) (q (w 0x1464058c375026d 0x1bdc067c3af06e2 0x4ce3e781298ac6 0x2c30a80910495) (w 0x2a2437881970d7e 0x4de2b186f7076a 0x320c31e83390745 0x1bdc260853b074e)))) (q (q (q (w 0x1294649413f8ac6 0xb1c0c5816f0016 0x2fcc71b41438dee 0x255c4d687610b36) (w 0x4dc09f8143104a 0x1f3c05883b104de 0xd4454383430d3e 0x1d44138133068e)) (q (w 0x33aa099c1f70136 0x18ec090840f01ee 0xb9434482a901ae 0x1bdc09483430af6) (w 0x65c17081cf0ac6 0x4cc17080f304c2 0x3ce04d807503ee 0x3ca094c63b12b5))) (q (q (w 0x3c04040f39cfa 0x552040c0130012 0x79c05885970502 0x1f6437b80cf075e) (w 0x1b2c4c140b1896e 0xd0c0a0884f1c0a 0x2c433340cf85c2 0x12dc71280cf1cae)) (q (w 0x3cc33484fd1cfa 0x26e03a81f70136 0x14dc1a181410091 0x2c60cb829b1cae) (w 0x1ecc22d88bd0f2d 0x33e07580e70482 0x98406782e10161 0x20dc2b187d30dee))))) (q (q (q (q (w 0x158c37b80ce8163 0x50c28f804881e7 0xabc3d982d309da 0x2574080879715ba) (w 0x158c058881d01e6 0x1d404d8e27106e 0xdb41e6404983ee 0x70c1124075853e)) (q (w 0x1e7204dc3fd021e 0x9bc13c8b2102c2 0x14943658d850882 0xd0c1aa836f00a2) (w 0x1ee454b82bb052e 0xb6c26e885f134a 0x2c6075869f0756 0x5c402e829f0269))) (q (q (w 0x1a840e585ef05ca 0x28dc0a08115033a 0xb0c036869b01aa 0x3ce0c682db01a2) (w 0x2c442d8e4910d9 0xb3402483ab01e6 0x269456240b189fe 0xa74173410f89ba)) (q (w 0x15e43dc816111fe 0x216456e879d0316 0x217c54b810112ba 0xb7435180d10332) (w 0x66442d410f821e 0x2c602480b1021e 0x2c437c81990061 0x3732058c0490daa)))) (q (q (q (w 0x149436586db0fde 0xd541b780510a3e 0x20ac3d888f1052e 0xaec18c869f01d6) (w 0x158c37d810d01ce 0xb6c3e5405181ce 0x3ac02888270f7a 0x1d41e940518102)) (q (w 0xb7437d816511fe 0x47c1b7821e80eb 0x278c0378e570a6e 0x1a7c41587950f62) (w 0x3ce20a80f2821b 0x1d4079810d104d 0x20402882dd0642 0x2b7c07440518df6))) (q (q (w 0x266c16e80750642 0x2c437d808100a2 0x7ec1a640518092 0x66c1cd83410486) (w 0x85c15686fb01d6 0x14404085631542 0x3ce4cd80490162 0x29f40ef82d70409)) (q (w 0x65c19083cb0306 0xb74371807506c6 0x3cc02482ad0df6 0x158c04080511542) (w 0x2aaa028c0490162 0x39a2012c0251196 0x309c5fd8b2f01b2 0x960128ac50136))))))) (q (q (q (q (q (q (w 0x20625b81991099 0x144024803b00a2 0x1462468aee8093 0x65c17280d71c39) (w 0x24c2338ac90686 0x2abc2b985770a7e 0xb0c32680d10a5a 0x39743dc409385c2)) (q (w 0x34673e8e248163 0x16f41ee86950071 0x17fc01cc5790b7e 0x1b7428d875881e7) (w 0x3c010410d916a 0xa42004c0130012 0x3592007c98907ba 0xd0c07940138556))) (q (q (w 0x1784205826a81e7 0x152029c0530bbe 0x47e024810f8592 0x2cbc1f18bed0895) (w 0x7c01f81b510ce 0x47c07381270242 0x217c0838858803f 0x20ca00fc11f003e)) (q (w 0x209200fc01f0332 0xfe087899b020e 0x12401f8c6f1055 0x9c1cb801c807f) (w 0x20c0738999020a 0x207415c85c70b46 0x12401f883b032a 0x47c713401d803e)))) (q (q (q (w 0x41c4274027803a 0x389c42a8027007f 0xeea00ec4b7003a 0x49c0908db300c6) (w 0xd3c05180e715d6 0x9c0508866804f 0x7400f807f023e 0x47c01f401d8092)) (q (w 0x12dc00e8e2710aa 0x208c4ab8ccc803b 0x42c4478822803f 0x1243f581d1069e) (w 0x7c0388326807f 0xfc1a7810b111e 0x12400e82cf0c6a 0x1f9c0ff82f8803f))) (q (q (w 0x1a8c15c852d19ae 0x743f581b11392 0xb4441a403f8092 0x7e00f8833007e) (w 0xb0470984a90015 0x1bdc2b18c5d0d1a 0xa8c02b403f8c92 0x1a3437682b103ce)) (q (w 0xb3c31a81d10bbe 0x31bc41040578dee 0x7c01f84b700ae 0x24024801d059e) (w 0xb3c00f803f1c4e 0x760248009003a 0xb6c0e88e07061d 0x7402483ab0736))))) (q (q (q (q (w 0x88c005401f9336 0x15e31a86f9074e 0x1c60f2869113f5 0x1dc35f813101e9) (w 0x21c05786e9029e 0x1e5203bc8b10956 0x14c03b8083917a 0x1b6c1b6829f06ce)) (q (w 0xb2470988b10662 0x59448888250b3e 0x20ac07380eb0f62 0x1c42b186fb0022) (w 0x12400e801f0076 0x2f5c41a401d9336 0x2c4419401f8126 0x20ec72e87c080e3))) (q (q (w 0x238c1778071003e 0x39ac0e78309062e 0xb0c17081d1006e 0x12400486d50756) (w 0x222200fc705003a 0x16f42e085ff07ba 0x1c62cf818b0af2 0x35ac11482c505d5)) (q (w 0xca40c58579039a 0x1de16780090b3e 0x20942bb848702ad 0x208c296807112ae) (w 0x67419a857a80e3 0x73c2ef83170d0e 0xb0c17081d11cd6 0x7c31a82cf00e2)))) (q (q (q (w 0x7402480090daa 0x1c616282e6803f 0x7e04080bd003d 0xb92049c2c303c9) (w 0x17046b584571916 0xb240c585790b7a 0x15a050c2dd0b3e 0x1be431a82cf13b6)) (q (w 0x237442c4057855a 0x66442f82dd0142 0x12400e801f00ae 0x1c0e9401f8102) (w 0x1afc26080010746 0x1e0c10b821b047e 0x115c30c83ef005e 0x15e42de85c11c26))) (q (q (w 0x167c01b82c90316 0x12400e801f0ac6 0x9b40a5873080af 0x8e01181910e3e) (w 0x25fc1a8832f1222 0x209464d89f90a6a 0x20ac40e89571246 0x1eec46e87c08103)) (q (w 0x238c177807f1cba 0x39ac0e78309062e 0x20416182e103a2 0x7c00e80570daa) (w 0x74a02bc0090092 0xbe417e837101ee 0xadc34886970362 0xfbc01782ed0002)))))) (q (q (q (q (q (w 0x115c30c823f048e 0x15e42de85c11ad6 0x1242cf82c90316 0x37c01140018d46) (w 0x308c3b08911144a 0x56c41a892111e2 0x15c000856d1cfa 0x7c00e80490ac6)) (q (w 0xdc46e884e8003 0x12dc00e804905c2 0x389c25b885501a2 0x7cc03b40018002) (w 0x8e32487eb0286 0xb0437b81131c4d 0x8c496800b0952 0xb3c32486f7007e))) (q (q (w 0x12400480010c6a 0x2092000c01f003a 0x35c56287b11552 0xdb414f83630306) (w 0x442b1833b0142 0x24c37d80750076 0x2400e801f0002 0x36409e40018092)) (q (w 0x4045c5801b024a 0xae43518ac518ce 0x195c1378a9e8023 0x6f46cb401d8cb2) (w 0xfcc2d086f0803f 0x2e24105837101ee 0x99c0ee402389b6 0xbe06086f50622)))) (q (q (q (w 0x82024cd711781 0x1ba426f8c7d0816 0x202bc6e90d7e 0x136427940759a56) (w 0x20656c828700ef 0x2abc0288ad10a55 0x326a049c00100a3 0x2792051c70313fe)) (q (w 0x99c06b86f50d0a 0x3dc0ee8add0242 0x27b434d839b146e 0xb0c04088330a16) (w 0x29d417640af9046 0x2ce405740b181e2 0x2be049800100ea 0x5846b8826f1641))) (q (q (w 0x2c446ad879d0eb2 0x3dc0e281211292 0x20cc285869b0732 0x26b416180090102) (w 0x216430080011936 0x2f60498075006e 0xe2c39940c1815e 0x122068c401070a)) (q (w 0x344108827f0c12 0x2d2c58881010efe 0x2bc2e386d50093 0x406088230d46) (w 0x1740a240af8126 0x145c0b0808511fe 0x2b74110879d0f72 0xc5407b81dd1292))))) (q (q (q (q (w 0x27b434d80d5146e 0x20cc12f82c30a16 0x2bc05e805d8102 0x216000809300ea) (w 0x21441186a30091 0x24c057805d0b8e 0x12600080750daa 0x1762bc83690781)) (q (w 0x754132802900f5 0x7e41768229042a 0x277c0f4826f0302 0x22ec6a981b10b0e) (w 0x1e5c6e1805d0d7a 0x1cc41a85790192 0x20dc40e8a970586 0x12400080810ac6))) (q (q (w 0x35da014c00900ea 0x1a4434a8bdf0852 0x6040a683ce80f7 0x23fc02e82ed06da) (w 0x11fc67540858af2 0x1a4434b8bdf0dda 0x2a5c6e18825010a 0xa437d81c7104e)) (q (w 0x1d402480010ac6 0x147c4c440298012 0x16fc0a3834307ba 0x15e430c830305da) (w 0x2344bb81a9030a 0x45c3cb883501e2 0x2a5c16181150a5e 0xbcc41b881d1292)))) (q (q (q (w 0x1d402480010102 0x24e01480f70012 0x37042bc807b0109 0x1c54b8073104a) (w 0x24c37d81c7104e 0x24179802901ee 0x1242b1800100ea 0x248402e88e2800f)) (q (w 0x20744a5802f1b86 0x158c03a80010012 0x2f7a014c3f30092 0x1a5c01486fb0176) (w 0x158c53484f90d1e 0x1240008081000e 0x8a404e888c8053 0x186400581f90b7e))) (q (q (w 0x6a458281850af2 0x1e5c41a80f1011a 0x20744a48a970a5e 0xbe07b82f3106e) (w 0x1bec43d80bb0015 0xb340408029005e 0x158c00080750012 0x2072003c0070092)) (q (w 0x114c0a7402980fe 0x158c45886db00ae 0x18fc202835e805f 0x8e425940578ac6) (w 0x22c401786db011a 0x1bec2b18dc300ae 0xdb405c402f91fe 0x1cc6e0818480af)))))))) (q (q (q (q (q (q (q (w 0x1f2a03dc0f70f2a 0x252402b807b0a16 0xa437d802f01ee 0x1c2b180010102) (w 0x1e00480750092 0x204017cde30f65 0x278c5aa407b8002 0x2403d81c700ff)) (q (w 0x1c02480750002 0x1fc28588d8810b 0xa437d805706c6 0x1c2b180010102) (w 0x2403a8049010a 0x21643f8d6a800f 0x1e0008b39000d 0x23620083710549))) (q (q (w 0x22ec54b805d1069 0x20440e88370586 0xec441b409381ee 0x35c0498ad30376) (w 0x1cc0d88125024e 0x1ec0b180b3015a 0x403a8049000e 0x2ce4040802880f7)) (q (w 0x1ee000804900f6 0x3dc07080e90ecd 0x59c0398125024e 0x1b5403d83a902ca) (w 0x1c000804900ea 0x1a141b18968800f 0x217a024c0d51592 0x231203dc0070332)))) (q (q (q (w 0x3fc1a88ab5121a 0x4945a585d916ea 0x21b45aa80db00e6 0xdc3a888668127) (w 0x1ec000856d0126 0x122049c00700ea 0x20ec5be89fb0a16 0x1d400482c30126)) (q (w 0x1ec2b1856d000e 0x24e73e883a8093 0x27600380491056 0x1cc35181bb0601) (w 0x1fb404687a4815b 0x8ac351810112ba 0x2df4056886d00ae 0x158c024882b013a))) (q (q (w 0x24003807b0ada 0x2132003c0750002 0x425b800700a2 0xec04088308093) (w 0x1c0248001096e 0x542003c00700fa 0x1c7c414403b965e 0x12642e80fb023a)) (q (w 0x14600080770765 0x2e645978ad11225 0x1d600080579622 0x1be425b80311099) (w 0x1b5402880751066 0x219426a4077800e 0xccc367407b8bf6 0x1be401840818da2))))) (q (q (q (q (w 0x279c00040318daa 0x183c5888774811b 0x27621e864d0d9e 0xb52019c033013d) (w 0x1b5404e83250e7a 0x1bc435f800b0d62 0xdc437b8563076a 0x12dc003864d00d2)) (q (w 0x2760008077011a 0x1ecc23081a307e1 0x19bc153823d0312 0x12a428f85371922) (w 0x76441b409f8c2a 0x95448b832b104e 0x1b441a1832505aa 0x1b5404e85a3013e))) (q (q (w 0x2c358861d0002 0x18d41da86f10d7e 0x242b18a890de6 0x193403483710dee) (w 0x1dc04684b7000e 0x1de410e8774811b 0x10f432686cf0c1e 0x8c0d282e6813b)) (q (w 0xbc441b88350412 0x46c0d280328047 0xf2c0f086151922 0xd0c01182a70cde) (w 0x435182f1013a 0x1ac4348868d0d0a 0x185425486f30c6a 0xed437886bf0016)))) (q (q (q (w 0x1a42b180091512 0x1c37b84b70c9a 0xd6c6cd8ac48047 0x18740008acf106e) (w 0x1afc00586f30c6a 0x193403485630de2 0x1c1da86f7096e 0x2341bd80238046)) (q (w 0x2a22019c37100ee 0x1a2046c6f70ac6 0x8ac046864d17ba 0xdc403b84b70066) (w 0x20ca019c009000e 0xbfa018c0750062 0x1b3202dc7eb00b6 0x2a03ac6d1046e))) (q (q (w 0x1bdc1da86f10d7e 0x33c41b409d8ac6 0x1bdc3798635013f 0x29c3d840ad8ac6) (w 0x3ac05682a706b6 0x274004808d0002 0x158c37b86f30c6a 0x38541c040a7800e)) (q (w 0x68c00687690042 0x18d404683b50f7e 0x1a3c04e84a90de6 0x1bdc2b186f10d22) (w 0x38ec33e8966815b 0x2b6c57680e100f6 0x1a7c05687b30a6e 0x234115881d106e)))))) (q (q (q (q (q (w 0x18d4053861d0012 0x1a42b186f70de6 0x400384b70c9a 0xad203dc07700a2) (w 0x1ec371835b054a 0x240468001014e 0x1a42b186f7013a 0x1dc25b864d00a2)) (q (w 0x1bdc04f407b800e 0x7843c9409d8ac6 0xdb41ce82a7013f 0x1bdc004809d0736) (w 0x27a04ec001000e 0x6241cd8a7b073a 0x3ac04e803f0bce 0x400386f70012))) (q (q (w 0x252c2458d26813b 0x1e5c1f98ce315d6 0x116c28084c118fa 0x158c37b87bf0016) (w 0x1c32680690002 0xfbc28e409f896e 0x1bb411f8c910346 0x129431d835d1256)) (q (w 0x158c37b8001013e 0x12dc003864d00d2 0x4e449b8b54815b 0x10b4048853d001a) (w 0xa6c18180ad0852 0x18bc566801f0302 0x27441b85630276 0x1a403b82610002)))) (q (q (q (w 0x2425b80070c9a 0x14440e839f0742 0x144000802f00f6 0x1cc1a5800a801b) (w 0x158c37b835b06ba 0xbe03f801f854e 0x4006839b06da 0x1c326806900f6)) (q (w 0x3603b8051096e 0x5a44908bbd19d5 0x1bdc31a889b103a 0x255c5de40918ac6) (w 0x2441cd839d002a 0x24006803f0bce 0x14403480010dee 0x1dc25b80070c9a))) (q (q (w 0x8ac011400d80f6 0x19340348009011a 0xcf200ac007096e 0x441b836d0456) (w 0x287c0f5407b8d46 0x16c49080731296 0x3174346863505e2 0x1a8c10c801500f6)) (q (w 0x158c019800d0002 0x12dc326805100d2 0x16e00380770dee 0xdb453d839d0355) (w 0x1ec31a864900b6 0xbc43518219002a 0x1bdc0288069001a 0x400484b700ee))))) (q (q (q (q (w 0x3601980070c9a 0x2cbc2bb848713e9 0x562968ae90e72 0x9c413d8b750f45) (w 0xc4019c00d0002 0x168c4054031800e 0x2134138827b002a 0x425b803100d2)) (q (w 0x5600680070c9a 0x168c7028c91172d 0x18d432481aa8063 0x2a028c2170dee) (w 0xb4c29e851f0252 0x274053400b88b6 0x2a8400f87b080b7 0x158c004881d155a))) (q (q (w 0x12dc32680690002 0x7e00380150066 0x27c41a84a90061 0x35c07b80ff00ba) (w 0x2ab43d98c791292 0xb0c371835d106e 0x9bc004801f04c2 0x1cc2b186f7001a)) (q (w 0x1934034800100b6 0x1c00a8033096e 0x1e5c3718794803f 0x20740178aa080bb) (w 0x193403485630002 0x1c0198015096e 0x1efc22d402f8012 0x9245ed8c2a80ef)))) (q (q (q (w 0x1dc3d9853701c2 0xc441a81e30c3a 0x1b8c1ae88370d3e 0x174257802f04c2) (w 0x341378009003e 0x402d85630dee 0xcc25b864d00d2 0xdf200fc007002a)) (q (w 0x7c08086d50006 0x2a001c001000e 0x341378003095e 0xcc03485630dee) (w 0x5425b80070c9a 0xdc411680228007 0x1bdc00682191762 0x1c326803300d2))) (q (q (w 0x1a8c0008015096e 0x2c6cd8c868017 0x7c000800300e6 0xe6c0288aa08007) (w 0x1bdc2b186350de6 0x5a45e7894a8017 0x1bdc31a889b0002 0x9bc00589210ac6)) (q (w 0x1a401f85e7001a 0x2400a84b70c9a 0x179200fc033000e 0x1444978263177a) (w 0x1a340058921003e 0xfc62e86f30bce 0x3413780090c6a 0x1a42b180010dee))))))) (q (q (q (q (q (q (w 0x12dc003864d0066 0x9f2000c003002a 0x2cbc684400380de 0x25c406c8ad117f6) (w 0x44080809b158a 0x36061812c8017 0x565068dcf11a5 0x1d0a006c00d02bd)) (q (w 0x68200fc3f707fa 0x177c20280211976 0x74408c84c71cd6 0xf940bf40238b3e) (w 0x8e1648022805f 0xc600482db123d 0xce1a483550e65 0x1b3425c83df171d))) (q (q (w 0x7a01fc4d109aa 0x24114401f8a86 0x16e004862e80a3 0x28c202ec0090389) (w 0x2450240698012 0x1ee004839480ef 0x2782046c009123d 0x2449440918012)) (q (w 0x27e0048232813b 0x162053c00903dd 0x240b940598012 0x2be0048242815b) (w 0x1b2059c00903ad 0x9ac11340098012 0x914123804b016a 0x59c03483d100f6)))) (q (q (q (w 0x7aa025c6fd095e 0xd2034c1b7017e 0xddc0b84035850a 0x190c02c406d840e) (w 0x74439585df042e 0x2ba02cc59f0592 0x14203dc6fd1b56 0xcfc43040af853e)) (q (w 0x22540128874816b 0x243a008c011016a 0x1bfc3e0809f033e 0x20ec41582db11e6) (w 0x2d600880259866 0x8e02c82db0045 0xea02cc0670169 0x2f0c331865704a6))) (q (q (w 0x8c43483070c02 0x126c008882d10de 0x20f201dc05910ea 0x21d401d80b5804e) (w 0x19c012403b80b2 0x364c00f88bc804b 0x27c3d3893b076e 0xb6c23c86ff0f86)) (q (w 0x21d441680b510ea 0x7e008803b004a 0x1e7403780cd18e5 0x359c3dc8033013e) (w 0x1acc0028b130c02 0x8c16d88590dfe 0x1642f88610d3a 0x38c06c8cb10e65))))) (q (q (q (q (w 0xeb417d834504ee 0x21841c1884b11fa 0x208c42f80051066 0x7c42d801f0022) (w 0x462378c74800b 0x7c430800510be 0x20da002c0071a56 0x834399401f8052)) (q (w 0x9615d81270242 0x1acc4e6820101ce 0x7c011882c8053 0x1ac164810500aa) (w 0x39c101812710d2 0x7e002802910de 0x80c418810f109d 0x1400f885100c2))) (q (q (w 0x96c00e401f9a56 0x188c12e8193010e 0x3dc02f8025049a 0x18c388872305b6) (w 0x49c035812101f2 0xa3c086401d8406 0x1f0c00e83550c12 0x347c416816701d6)) (q (w 0x48456287a700d6 0x9c41e88bd024e 0x7c002801101ce 0x2ba002c0071a56) (w 0x380c3d040118526 0x12dc002401d8f7a 0x8c1898866800b 0x21b419f80011056)))) (q (q (q (w 0x20ea00fc00110ea 0x443a801f0a42 0x20ea00fcd2b000a 0x421240238112) (w 0x20bc31689d6804f 0xf12014c35718aa 0x1b740fa85350722 0xce35989c50102)) (q (w 0xee42ac8535007d 0xd0c00983711466 0xa43e083190066 0x18c035806f0f4a) (w 0x9c41582db024e 0x1acc34f82bb0e1e 0x8c073800110ea 0x16695801f000a))) (q (q (w 0x32a009c0011059 0x81c00b84c70d2a 0xb3c15682db005a 0x4437401783a2) (w 0x8e4b881f0803f 0x148c234825911f5 0x243c2988d991102 0x1acc34e854b157e)) (q (w 0x193419f8823004f 0x19340134029800a 0x213400b831e804f 0x14014802710b6) (w 0x18441840279a56 0x19b416f807a8053 0x12bc041402d8dfa 0x39c07587b1005a)))))) (q (q (q (q (q (w 0x2072016c2cf055a 0xcfc413802d02da 0x72016c027000a 0xc416d80170096) (w 0x167c0d7401d855a 0x5f405b808700a6 0xabc0b18179018a 0x17c0378797095e)) (q (w 0xb3c17889c90c6e 0x39c07587b3024e 0x14014801d106e 0x34ac290802d004e) (w 0x40c2ab8022803b 0x76002864d003a 0x215a011c0011079 0x5e167809d002e))) (q (q (w 0x8c00b800b0025 0xd944a983ce8017 0x2c43086fd02ca 0x4c35188af0f86) (w 0x401182ad002e 0x7400f80051a56 0x5e00088608017 0x2c1a782bd0131)) (q (w 0x92005c4b7000a 0x2c07380ab0e1e 0xc402581da8017 0x4c16d84b110c2) (w 0x401182ad158a 0x224002800b01ce 0x39c5aa80050c9a 0x4541658852800b)))) (q (q (q (w 0x7600088748017 0x176a012cb9f0f45 0x43e140278002 0xc615688ee805b) (w 0x106a019c08b1b31 0x23ea01dc7f108d2 0x72c1d2404b84ae 0x130c73580470616)) (q (w 0x26c467e40478596 0x1c24100801b15ce 0x14e3518101071e 0x2e3c22181fd07c1) (w 0x156359891b00ea 0x166454833303e9 0x1400780f31235 0x144a18038801f))) (q (q (w 0x17e04282e48073 0x62c2bc88ff05ba 0x1b42030c005058e 0x1c2031c6cd1646) (w 0x17a035c00506c2 0xb9a02fc0050af2 0x142854071800a 0x20600282ec80f7)) (q (w 0x15e2041c00505c9 0x141614085800a 0x22600282c4810f 0x17202dc00500b5) (w 0x143e4405d800a 0x266002887e8117 0x258204ec0051279 0x144bb409f800a))))) (q (q (q (q (w 0x2be00289828157 0x17e205ac0051051 0x1404840b7800a 0x2e6002838c8123) (w 0xda05dc00507cd 0x143f24037800a 0x2fe0028a2c817b 0xca2060c00511f1)) (q (w 0x1407740c3800a 0x1960028064818b 0x2372064c00511fd 0x1407840cb800a) (w 0x33e0028238819b 0xc12068c00503f1 0x140c540d5800a 0x37e00282dc81b3))) (q (q (w 0x5d2053c005014d 0x140ce40e1800a 0x39e00282e081c7 0x502074c005032d) (w 0x1418e40eb800a 0x2b600280ac81df 0x73a059c0050165 0x1400440f1800a)) (q (w 0x28600280a08013 0x122058c0050161 0x340ae4005800a 0x3614054871d012a) (w 0xd1c13a82890e6e 0x36292853506a2 0x231c1a3835102d5 0x284a024c3231466)))) (q (q (q (w 0x2c40a4802101a6 0x102c028805b0112 0x167c0428a571ac6 0x16202dc5e70186) (w 0x14ca02cc3870172 0xbdc34082bf000a 0x1d401f400585f2 0x33401040898a6e)) (q (w 0x1b41338206812b 0xc606f82ad0062 0x172c03a82990835 0x1c2404d831b1a4e) (w 0x1b84080895d0aa2 0x231c3158ae70d66 0xd0c01c406d871e 0x1b201cc5250dba))) (q (q (w 0x1c22036c001197e 0x1b8446384710096 0x14d4036838f0d66 0x3643598039001e) (w 0x12e0008cbf058e 0x18402f8e550059 0x39f4025802301be 0x3402025c2c701b2)) (q (w 0x2b9c0dc81b30ab2 0x1c2444287ed19ee 0x394c02fc101071e 0x8b402c800480db) (w 0x2ab405288ad00d2 0x160dd80731762 0x24c025cb390095 0xadc04740598752))))))))) (q (q (q (q (q (q (q (w 0x1a606f80c900e2 0x2f6c3f889a30b99 0x264c29b810911da 0x28443680690f82) (w 0x1a6354808501b2 0x20ec034800500bd 0x12c2d186a900b2 0x283200ec04b003a)) (q (w 0xe0c27a88c116ea 0xe436a8cbf0d66 0x36400785350d66 0xe600e882b058e) (w 0x7346b580d100a1 0xe4413859f0186 0xb1c00785370f62 0x74415808501b2))) (q (q (w 0x13d45ba8024801f 0x152012c6b30706 0x3a01cc4230a6a 0x12bc03c400f804a) (w 0x167c04e80310056 0x1acc0278537128a 0x1840b882070f62 0x36416380df055a)) (q (w 0x20ac007881d010a 0xae00e81991046 0x1c9438981bd0169 0x109c29280628063) (w 0x36c018404b8ef2 0x83c02d403181ca 0x209c0d88b8114ae 0x350c01880b5007a)))) (q (q (q (w 0x59409380d701ca 0xe40258725103a 0x1b543598073014a 0x208c415800f0056) (w 0x3e2d1801d0332 0x3c3d889e30111 0xac3598073014a 0x74712801d0b46)) (q (w 0x31dc007c01d0026 0x28c1a18098803b 0x14a015c0850dba 0x76007801d0d66) (w 0xf629b895113d1 0x13e6c284950425 0x149c25c812b0a11 0x72028c6b90aa2))) (q (q (w 0x1334021401d9672 0x1b341f08b671a4e 0x189432886531936 0x442b40438d66) (w 0xdc400883c880ab 0x1ac03882b71586 0x364042836502ca 0x42401e401181be)) (q (w 0x21bc0088d59005a 0x32fc73e883d0142 0x5c007864d0002 0x4659c8199003a) (w 0x187c063803501f9 0x58c28f80ce802f 0x115c1f78a8702a6 0xb2406a85bd0bfe))))) (q (q (q (q (w 0x1e5400b88270b3e 0xa2c14182770686 0x21447e83831096 0x3c06c81991046) (w 0x5e0088001197e 0xe242ac804f017d 0x31d4524802b0402 0x3c30f813b0d66)) (q (w 0x395c1ac8718803b 0x1acc63a8a491156 0x209c00e87b10c3e 0x5c40e80df0142) (w 0x44007864d01b2 0x25a00bc0110026 0x5c00ec61f0d66 0xae0088013001e))) (q (q (w 0x2040a982b70991 0x3740c0864f0146 0x168c30e804303da 0x465f859f010a) (w 0x2b5c40e807f0192 0x35c47880a50d66 0x3c039812701b6 0x5c01588270026)) (q (w 0x3c47880330022 0x3e00880170026 0x3ac1a1808702ed 0x3c07380ef01ae) (w 0x2ac06280208023 0x3c07380ef010e 0x1740e58206802f 0x5c0e4402b855a)))) (q (q (q (w 0x3ac1a180f10012 0xaa00bc011001e 0x5c713402b81ce 0x36407582c70056) (w 0x5c03e8011001e 0x215c1df88a88057 0x1a019c4b71062 0xca003c02b0c9a)) (q (w 0x4400780eb0686 0x562003c007002e 0x4600389ab13ce 0x22a00bc9b30115) (w 0x45c091802101ae 0x2c053807301ee 0x3c043807b00ca 0x2e94426402b800e))) (q (q (w 0xd65d288328067 0xf600880330056 0xe40258031024d 0x1c2d18073014a) (w 0xdc01588370d66 0x20da015c00f0022 0x1c0078037003a 0x3dc00b40318022)) (q (w 0xc403d80a7015a 0x21c014802b0c9a 0x5e01e800f0022 0x1e00b8ce1000d) (w 0x840558add0059 0x2c05380f7022e 0x154011807b00ca 0x1c008800f010e)))))) (q (q (q (q (q (w 0x340bd4007896e 0x1acc47e83af16ea 0x1c0268858801b 0x82007c03500ce) (w 0x37c07480e30016 0x2fd43ac400b81e2 0x2be4020801b0e1a 0x2b9c2ac85510cfe)) (q (w 0xe3c442808f0e12 0x252008c69d0202 0x4442c4017818a 0x1ee200dcba5000e) (w 0x2c04180170182 0x6c41180f10012 0x3c06f8ba510b2 0x1a74036401b800e))) (q (q (w 0x19fc15f8cf28047 0x227c6a486250aa2 0x221456187ed0802 0x1a74080838f025e) (w 0x6c02b88590046 0x29438d4023800e 0x216403d8073015e 0x15c0118823000e)) (q (w 0x12dc019800f0036 0x1eec1b28bd8801f 0x4044ae8add0f3e 0x20d400286fd01be) (w 0x3c35488671cfa 0x5943dd4005800e 0x40402f8add0166 0x3c37e88630d52)))) (q (q (q (w 0x39f441a800710ce 0x347a002c007000a 0xfc092801b81ca 0x34001862b0e66) (w 0x23f457588c709ea 0xcdc5b786b30706 0x12a001ce5d0d3a 0x1cc39c80a50072)) (q (w 0x2dbc19b80031356 0x2ab2001c69d0d66 0x59c3dd879f00de 0x20d403d8091011a) (w 0x20944338003001b 0xe003800f000a 0x31cc1d884f502f5 0x2f418480f706e2))) (q (q (w 0x21c359809f03a2 0x2dbc00188630d3a 0x940038005104a 0x144128867001a) (w 0x234a001c007001e 0x15440248005835a 0x231c5198b2508e2 0x1b945b7838311fa)) (q (w 0x3600186b30d3a 0xafc08880050dad 0x15642a882570cfe 0x4bc4428709011e) (w 0x16359869d0006 0xbc022859b0175 0x3fc6a181268047 0x8c14c8c7300de))))) (q (q (q (q (w 0xec45a84270e42 0x39c4908761015e 0x3440e8003135a 0x14aa002c007000a) (w 0x2484012c7610076 0xc4d6800d000a 0x63c03b4005800e 0x37c37e81650192)) (q (w 0x6c093400d855a 0x8c251806f18e6 0x22d439a87210ebe 0xf8c3b080af0076) (w 0x26b4007856d01be 0x92002c0050006 0xc4d6800507c6 0x6e0238020800b))) (q (q (w 0x155c25e88870029 0x3b408880050d4e 0xc359859b035a 0x8ec4044015800a) (w 0x155c67a89f1110e 0x442010c0050d4e 0x5466880210cfa 0x2ff2001c003000a)) (q (w 0x1d4c054891b088a 0xa242ac86530ca2 0x80463a8a33118e 0x1acc1c1884b11fa) (w 0x4bc41240058006 0x1c34e80030c3e 0x56001861f05ea 0x1441a80111039)))) (q (q (q (w 0x14c0014011800e 0x1c00a88250d66 0xc00880df0196 0x4459c88248023) (w 0x346c38d4015800e 0x1a7446486b30c02 0x4600880150006 0x2b7448d827313ad)) (q (w 0x1eec29b805115da 0x240058083016e 0x1c001807b01e2 0x6045d4872a802b) (w 0x49c06b808301c2 0xe6402e82e900e6 0x1ec00a801d10c6 0x1432686d5106a))) (q (q (w 0x1c00880870006 0xc07380ca802b 0x246c0c386250e36 0x4400180150c02) (w 0x14014800e8007 0x4a001c4b70006 0x6a002c0031cfa 0x3c400b80e7162e)) (q (w 0xd0c1e3400f8006 0x38c38680830e66 0x2bac5ba800f0032 0x2fcc72e802d002e) (w 0x12dc42b80f10566 0x1a7c00088690b36 0xc00280e70752 0xc00f400f800e))))))) (q (q (q (w 0x35c1a180828023 0x2c5c09083af01c6 0xc07b80e710ae 0xc341848371096e) (w 0x44073808703a2 0x160008005001e 0x1441e800d15c1 0x32c43a400d8006)) (q (w 0x20b40cc8861001a 0x1441e80df10d2 0x1f0a006c0070006 0x2404180170182) (w 0x3401380f10016 0x1441e886901be 0x1600080070006 0xc003800110d1))) (q (w 0x1d840a5852a8013 0x244d68a8d00e6 0x40038003000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4027,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1033,Z1785,(R u62 Z2764 62)⟩,⟨Z247,Z1196,(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1372,Z2276,(R (R Z3312 u124 124) u126 126)⟩,⟨Z883,Z1562,Z2472,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1066 85),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2812⟩,⟨Z372,Z1220,Z2031,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R Z1446 u76 76) u124 124),(R u42 Z2330 42),Z3491⟩,⟨Z925,Z1597,Z2537,Z3911⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2850⟩,⟨(R u1 Z415 1),(R u57 Z1251 57),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z706,Z1496,Z2385,Z3598⟩,⟨Z954,Z1643,Z2591,Z3957⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4140,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1159 85),Z1957,Z2888⟩,⟨(R u42 (R u12 Z472 12) 42),Z1330,(R (R Z2194 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨Z817,Z1532,Z2413,Z3694⟩,⟨Z989,(R u36 Z1724 36),(R Z2644 u123 123),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,Z1810,(R u62 Z2768 62)⟩,⟨Z288,Z1201,(R u36 Z2017 36),(R u121 Z2933 121)⟩,⟨(R u12 Z522 12),(R Z1389 u123 123),(R Z2299 u173 173),Z3318⟩,⟨Z898,(R u15 Z1569 15),Z2479,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),Z2816⟩,⟨(R (R Z379 u16 16) u136 136),Z1224,Z2051,(R u57 Z3012 57)⟩,⟨Z618,(R u21 Z1455 21),(R u62 Z2339 62),Z3500⟩,⟨Z929,Z1606,Z2560,Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2856⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),(R u42 Z2124 42),(R u62 Z3168 62)⟩,⟨Z720,(R u62 Z1507 62),(R u15 Z2391 15),Z3610⟩,⟨Z962,Z1653,Z2606,Z3983⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4147,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1170 85),(R u37 Z1961 37),Z2908⟩,⟨(R u42 Z477 42),Z1337,Z2203,Z3252⟩,⟨(R (R Z824 u76 76) u79 79),Z1543,Z2425,Z3765⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u42 Z1729 42),Z2677,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R Z1815 u100 100),Z2791⟩,⟨Z293,Z1206,(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨(R u15 Z530 15),(R Z1393 u123 123),(R u101 Z2311 101),Z3325⟩,⟨Z904,(R u15 Z1573 15),Z2484,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R Z2830 u53 53)⟩,⟨Z401,Z1228,(R Z2059 u100 100),Z3105⟩,⟨Z651,(R u21 Z1462 21),(R u62 Z2343 62),Z3519⟩,⟨Z936,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z2863⟩,⟨(R u65 Z447 65),Z1305,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z736 15),(R u62 Z1515 62),(R u15 Z2398 15),Z3649⟩,⟨Z971,Z1657,(R (R Z2618 u52 52) u179 179),Z3987⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4155,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1187,(R u37 Z1972 37),(R u57 Z2919 57)⟩,⟨Z502,Z1341,Z2214,(R Z3260 u123 123)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z1019,(R (R Z1762 u100 100) u106 106),(R (R Z2697 u100 100) u124 124),Z4016⟩⟩⟩,⟨⟨⟨⟨Z35,Z4046,Z35,Z35⟩,(R u85 Z1061 85),(R u36 Z1831 36),(R Z2803 u126 126)⟩,⟨Z332,Z1216,Z2026,(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R Z559 u76 76) u79 79),Z1431,(R u101 Z2320 101),Z3382⟩,⟨Z921,Z1584,Z2488,Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z1901 101),Z2839⟩,⟨Z405,(R u57 Z1239 57),(R u57 (R u42 Z2070 42) 57),(R u57 Z3117 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1487 85),(R u62 Z2349 62),Z3525⟩,⟨Z944,Z1637,Z2582,Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u12 Z462 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3228⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u62 Z1520 62),(R u15 Z2402 15),Z3665⟩,⟨Z982,(R u101 (R u65 Z1703 65) 101),Z2630,Z3998⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1192,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R Z1363 u28 28) u155 155),(R Z2221 u123 123),Z3299⟩,⟨(R u85 (R u65 Z862 65) 85),Z1558,Z2463,Z3817⟩,⟨Z1028,(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4029,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1035,(R Z1791 u33 33),Z2765⟩,⟨(R Z272 u5 5),Z1197,(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1373,(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z894,(R u15 Z1563 15),Z2473,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u37 Z1875 37),Z2813⟩,⟨(R (R Z375 u16 16) u136 136),Z1221,Z2035,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1447,(R u62 Z2332 62),Z3495⟩,⟨Z926,(R Z1600 u79 79),Z2541,Z3913⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u37 Z1908 37),Z2851⟩,⟨(R u1 Z417 1),(R u121 Z1265 121),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨Z714,Z1500,(R u15 Z2386 15),Z3601⟩,⟨Z956,Z1647,Z2592,Z3960⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4141,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1166 85),Z1958,Z2903⟩,⟨(R u12 Z473 12),Z1334,(R (R Z2195 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z818,Z1537,Z2414,Z3752⟩,⟨Z990,(R u42 (R u36 Z1726 36) 42),(R Z2645 u123 123),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,Z1811,(R u62 Z2770 62)⟩,⟨Z289,Z1202,(R u36 Z2018 36),(R u121 Z2934 121)⟩,⟨(R u15 Z525 15),(R Z1390 u123 123),(R u101 Z2304 101),Z3319⟩,⟨Z899,(R u15 Z1570 15),Z2480,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4061,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u101 Z1890 101),Z2823⟩,⟨Z384,Z1225,Z2052,(R u57 Z3013 57)⟩,⟨(R u15 Z622 15),(R u21 Z1456 21),(R u42 Z2340 42),Z3501⟩,⟨Z930,Z1608,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4102,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R u37 Z1915 37),Z2858⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R u42 Z2126 42),(R u62 Z3178 62)⟩,⟨Z721,(R u62 Z1510 62),(R u15 Z2392 15),Z3613⟩,⟨Z967,Z1654,Z2613,Z3984⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4149,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1171 85),(R u37 Z1969 37),Z2909⟩,⟨(R u42 Z478 42),Z1338,Z2205,Z3257⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1548 u126 126),(R Z2430 u79 79),Z3767⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u42 Z1732 42),Z2680,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),(R u36 Z1819 36),Z2792⟩,⟨(R Z298 u69 69),Z1213,(R u36 Z2023 36),(R u121 Z2942 121)⟩,⟨(R u15 Z531 15),Z1421,(R u101 Z2313 101),Z3327⟩,⟨Z906,Z1575,Z2485,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R Z2832 u53 53)⟩,⟨Z402,Z1230,(R Z2060 u100 100),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z654,(R u85 Z1475 85),(R u62 Z2345 62),Z3521⟩,⟨Z941,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3946⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1935 101),Z2869⟩,⟨(R u65 Z450 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z741 15),(R u62 Z1516 62),Z2399,Z3651⟩,⟨Z972,Z1658,(R (R Z2619 u52 52) u179 179),Z3988⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4161,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1189,(R u37 Z1974 37),(R u57 Z2921 57)⟩,⟨(R (R Z507 u76 76) u106 106),Z1352,(R Z2217 u123 123),(R Z3262 u123 123)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1554,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨Z1020,Z1765,(R (R Z2698 u100 100) u124 124),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2804 u126 126)⟩,⟨Z333,Z1217,(R u36 Z2028 36),(R u121 Z2981 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1443 u76 76) u124 124),(R u101 Z2322 101),Z3384⟩,⟨Z922,Z1586,(R u57 Z2490 57),Z3908⟩⟩,⟨⟨⟨Z87,Z4075,Z87,Z87⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2840⟩,⟨Z406,(R u57 Z1242 57),(R u57 (R u42 Z2074 42) 57),(R u57 Z3118 57)⟩,⟨Z671,(R u85 Z1488 85),Z2359,Z3545⟩,⟨Z945,Z1639,Z2588,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u42 (R u12 Z463 12) 42),Z1325,(R (R Z2191 u44 44) u171 171),Z3231⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1521,Z2403,Z3668⟩,⟨Z983,(R u101 (R u65 Z1704 65) 101),Z2639,Z3999⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1193,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨(R u12 Z515 12),(R (R Z1364 u28 28) u155 155),(R Z2222 u123 123),Z3300⟩,⟨(R u85 (R u65 Z868 65) 85),(R u15 Z1559 15),Z2466,Z3818⟩,⟨Z1029,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,Z1808,Z2766⟩,⟨Z284,Z1199,Z2011,(R u121 Z2931 121)⟩,⟨(R u12 Z520 12),Z1375,(R u37 Z2287 37),(R (R Z3316 u124 124) u126 126)⟩,⟨Z896,(R u15 Z1565 15),Z2474,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),(R u37 Z1879 37),Z2814⟩,⟨(R (R Z377 u16 16) u136 136),Z1222,Z2045,(R u57 Z3010 57)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u21 Z1449 21),(R u62 (R u42 Z2335 42) 62),Z3496⟩,⟨Z927,(R Z1603 u79 79),Z2548,Z3914⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u37 Z1910 37),Z2852⟩,⟨(R u1 Z420 1),(R u121 Z1268 121),(R u121 Z2109 121),(R Z3155 u126 126)⟩,⟨Z718,Z1501,Z2388,Z3602⟩,⟨Z957,Z1649,Z2593,Z3981⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4143,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1167 85),(R u37 Z1959 37),Z2906⟩,⟨(R u42 (R u12 Z474 12) 42),Z1335,Z2198,(R (R Z3236 u64 64) u191 191)⟩,⟨Z819,Z1538,Z2416,Z3756⟩,⟨Z995,(R u42 (R u36 Z1727 36) 42),(R Z2646 u123 123),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R Z1813 u100 100),(R u62 Z2771 62)⟩,⟨Z291,Z1203,Z2019,(R u121 Z2939 121)⟩,⟨Z528,(R Z1391 u123 123),(R u101 Z2307 101),Z3321⟩,⟨Z901,Z1571,Z2482,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z1891 101),Z2824⟩,⟨Z396,Z1226,Z2053,(R u57 Z3014 57)⟩,⟨(R Z643 u5 5),(R u21 Z1458 21),(R u62 (R u42 Z2341 42) 62),Z3505⟩,⟨Z933,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u101 Z1932 101),Z2859⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),(R u42 Z2135 42),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z722,Z1511,Z2394,Z3644⟩,⟨Z969,Z1655,(R (R Z2615 u52 52) u179 179),Z3985⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4150,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1180,(R u37 Z1970 37),Z2910⟩,⟨(R u42 Z479 42),Z1339,Z2207,(R Z3258 u123 123)⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1550 u126 126),Z2435,Z3769⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1757,Z2686,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z1822 36),Z2795⟩,⟨(R u15 Z309 15),Z1214,(R u36 Z2024 36),(R u121 Z2943 121)⟩,⟨Z554,Z1422,(R u101 Z2316 101),Z3328⟩,⟨Z908,Z1580,Z2486,Z3902⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R u101 Z1896 101),Z2837⟩,⟨Z403,Z1231,Z2064,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1481 85),(R u62 (R u42 Z2346 42) 62),Z3522⟩,⟨Z942,Z1634,Z2574,Z3948⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z2875⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3211⟩,⟨(R u15 Z742 15),(R u62 Z1518 62),(R u15 Z2400 15),Z3661⟩,⟨Z979,(R u101 (R u65 Z1692 65) 101),Z2626,Z3990⟩⟩,⟨⟨⟨Z173,Z4164,Z173,Z173⟩,Z1190,(R Z1983 u167 167),(R u57 Z2922 57)⟩,⟨(R (R Z509 u76 76) u106 106),Z1358,(R Z2219 u123 123),(R Z3263 u123 123)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z1556 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3813⟩,⟨Z1022,(R u36 Z1770 36),(R (R Z2699 u100 100) u124 124),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2806⟩,⟨Z336,Z1218,(R u36 Z2029 36),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u12 Z567 12),(R (R Z1444 u76 76) u124 124),Z2325,Z3447⟩,⟨Z923,Z1588,(R (R Z2511 u33 33) u53 53),Z3909⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u85 Z1105 85),Z1905,Z2841⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z688,(R u85 Z1490 85),Z2370,Z3546⟩,⟨Z946,Z1640,Z2589,Z3954⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,(R u85 Z1157 85),(R u101 Z1940 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u42 Z469 42),Z1326,(R (R Z2192 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1527,Z2409,Z3670⟩,⟨Z985,Z1712,(R Z2641 u123 123),Z4000⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1194,(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨(R u12 Z516 12),(R (R Z1365 u28 28) u155 155),(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),Z3310⟩,⟨(R u85 (R u65 Z873 65) 85),Z1560,Z2467,Z3820⟩,⟨Z1030,(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,Z1809,(R u62 Z2767 62)⟩,⟨Z287,Z1200,(R u36 Z2016 36),(R u121 Z2932 121)⟩,⟨(R u12 Z521 12),Z1384,(R u37 Z2290 37),Z3317⟩,⟨Z897,Z1566,Z2478,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815⟩,⟨(R (R Z378 u16 16) u136 136),Z1223,Z2046,(R u57 Z3011 57)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u21 Z1452 21),(R u42 Z2336 42),Z3498⟩,⟨Z928,(R Z1605 u79 79),Z2551,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2855⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),(R Z2112 u106 106),(R u62 Z3166 62)⟩,⟨Z719,(R u62 Z1504 62),Z2390,Z3603⟩,⟨Z959,Z1650,Z2594,Z3982⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4144,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1168 85),(R u37 Z1960 37),Z2907⟩,⟨(R u42 (R u12 Z475 12) 42),Z1336,Z2201,Z3247⟩,⟨Z823,Z1540,Z2420,Z3757⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z1728 36),Z2674,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R Z1814 u100 100),(R Z2776 u53 53)⟩,⟨Z292,Z1205,Z2020,(R u121 Z2940 121)⟩,⟨(R u15 Z529 15),(R Z1392 u123 123),(R u101 Z2310 101),Z3322⟩,⟨Z903,(R u15 Z1572 15),Z2483,Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R Z2829 u53 53)⟩,⟨Z400,Z1227,Z2057,(R u57 Z3015 57)⟩,⟨Z650,(R u21 Z1461 21),(R u42 Z2342 42),Z3517⟩,⟨Z934,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z2862⟩,⟨(R u65 Z443 65),Z1288,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z723,(R u62 Z1513 62),(R u15 Z2395 15),Z3645⟩,⟨Z970,Z1656,(R (R Z2616 u52 52) u179 179),Z3986⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4153,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1182,(R u37 Z1971 37),Z2911⟩,⟨Z491,Z1340,Z2211,(R Z3259 u123 123)⟩,⟨Z830,(R Z1551 u126 126),Z2437,Z3773⟩,⟨Z1016,(R (R Z1760 u100 100) u106 106),(R (R Z2694 u100 100) u124 124),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),(R u36 Z1825 36),Z2798⟩,⟨(R Z323 u5 5),Z1215,Z2025,(R u121 Z2944 121)⟩,⟨Z558,Z1425,(R u101 Z2317 101),Z3372⟩,⟨Z920,Z1583,Z2487,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),(R u101 Z1898 101),Z2838⟩,⟨Z404,Z1235,(R u57 (R u42 Z2067 42) 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1482 85),(R u62 (R u42 Z2348 42) 62),Z3524⟩,⟨Z943,Z1636,Z2580,Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,Z3225⟩,⟨(R u15 Z743 15),(R u62 Z1519 62),(R u15 Z2401 15),Z3663⟩,⟨Z980,(R u101 (R u65 Z1698 65) 101),Z2627,Z3992⟩⟩,⟨⟨Z179,Z1191,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨Z512,(R (R Z1362 u28 28) u155 155),(R Z2220 u123 123),Z3298⟩,⟨(R u21 (R u1 Z849 1) 21),Z1557,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3816⟩,⟨Z1026,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2811⟩,⟨(R (R Z352 u69 69) u79 79),Z1219,(R u36 Z2030 36),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R Z1445 u76 76) u124 124),Z2329,Z3488⟩,⟨Z924,Z1592,(R u121 Z2516 121),Z3910⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z2849⟩,⟨(R u1 Z411 1),(R u57 Z1248 57),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z702,(R u85 Z1493 85),Z2382,Z3550⟩,⟨Z953,Z1641,Z2590,Z3956⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R u85 Z1158 85),(R u101 Z1941 101),Z2887⟩,⟨(R u12 Z471 12),Z1328,(R (R Z2193 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1529,Z2411,Z3690⟩,⟨Z988,(R u42 (R u36 Z1723 36) 42),(R Z2642 u123 123),Z4001⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1195,(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R Z1366 u28 28) u155 155),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u15 Z1561 15),Z2469,Z3821⟩,⟨Z1032,Z1782,Z2753,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
