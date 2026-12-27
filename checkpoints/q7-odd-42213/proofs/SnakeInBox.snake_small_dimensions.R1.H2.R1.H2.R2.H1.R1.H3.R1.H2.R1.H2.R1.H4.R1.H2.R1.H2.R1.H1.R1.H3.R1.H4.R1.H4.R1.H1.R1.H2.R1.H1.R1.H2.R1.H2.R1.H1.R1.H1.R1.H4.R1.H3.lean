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
private def s2755658 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416622121) (lf 119311307415701) (lf 3178821)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 6376054863) (lf 15771861020)) (node (lf 119859250946194) (lf 141300197728441) (lf 131957033566376) (lf 14362894422)) (node (lf 127004935774343) (lf 6241755205) (lf 1892535) (lf 127004935774343))) (node (node (lf 1409392645) (lf 91882494649641645491191824) (lf 15034163414) (lf 3277139)) (node (lf 5704425491) (lf 4362575901) (lf 123710025212065) (lf 15435874339)) (node (lf 123708011454621) (lf 5704818693) (lf 1957999) (lf 126458199326806)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 69826438225983) (lf 6789194545579406164104))) (node (node (lf 4764917767) (lf 3959873587) (lf 6241869853) (lf 3309935)) (node (lf 117110136348821) (lf 4362592315) (lf 59930162520101) (lf 139649252048936)) (node (lf 55528894275589) (lf 6912794631) (lf 140203773452495) (lf 16108052592)) (node (lf 1532067) (lf 62128917192783) (lf 3252619) (lf 1532067))) (node (node (lf 139273) (lf 34638307680279) (lf 123709890863261) (lf 126453501706256)) (node (lf 5838921751) (lf 140200686117051) (lf 1892455) (lf 123157516910646)) (node (lf 30239724216359) (lf 745549) (lf 9445818464107210014896) (lf 30239724216359)) (node (lf 12684992653) (lf 1080987069898670284) (lf 3162411) (lf 12684992653)))) (node (node (node (lf 1204357) (lf 62125695688721) (lf 120960574849172) (lf 3211591)) (node (lf 1543675923) (lf 8254906427) (lf 140202833862875) (lf 12080930868)) (node (lf 6936696433977169445004) (lf 7121298999747529801888) (lf 7584194661) (lf 1925315)) (node (lf 26940786663461) (lf 14027432133) (lf 1007675) (lf 26940786663461))) (node (node (lf 2508919334607006007301) (lf 132504104607919) (lf 8255152219) (lf 3293533)) (node (lf 5704491029) (lf 95507501207548606221221916) (lf 141302345474257) (lf 17046986878)) (node (lf 319523) (lf 11953940565911115702276) (lf 69826572574799) (lf 125359358771296)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 69826371108926) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 29140480991253) (lf 6510321741) (lf 3219847)) (node (lf 1237015) (lf 69823350956087) (lf 59380406698020) (lf 116560312827956)) (node (lf 99517413531813) (lf 118211393151111) (lf 62129856946257) (lf 99517413531813)) (node (lf 3288703013) (lf 62128917192781) (lf 3350935) (lf 3288703013))) (node (node (lf 92918464454789) (lf 30239925518358) (lf 69825498701915) (lf 10469269532)) (node (lf 100065692762246) (lf 1144019321196298414) (lf 60480052543558) (lf 131953610063926)) (node (lf 56627600613383) (lf 1794253) (lf 9445818463007429755056) (lf 56627600613383)) (node (lf 1433647) (lf 5704933395) (lf 3309867) (lf 1433647)))) (node (node (node (lf 1597575) (lf 35737416605713) (lf 52232641470487) (lf 3195211)) (node (lf 3422740499) (lf 35738222026805) (lf 1144036915530088654) (lf 1597603)) (node (lf 6375530511) (lf 9445602264933327044768) (lf 7315693645) (lf 123159530176596)) (node (lf 26391030841380) (lf 15906480325) (lf 8255152189) (lf 26391030841380))) (node (node (lf 11074183301) (lf 132504104607917) (lf 14832853147) (lf 3342691)) (node (lf 46732801187861) (lf 106115557138605) (lf 8302034753247350751392) (lf 13087604776)) (node (lf 1368227) (lf 954875284410613892) (lf 69826438291503) (lf 139653010145376)) (node (lf 483375) (lf 14027448519) (lf 141304358772929) (lf 483375))) (node (node (lf 1122313) (lf 29140413874196) (lf 6241820701) (lf 98965710602256)) (node (lf 188423) (lf 4228341815) (lf 130307766132933) (lf 126455917625396)) (node (lf 125906229502117) (lf 5436399685) (lf 62129789829200) (lf 125906229502117)) (node (lf 4094009381) (lf 7583965201) (lf 3178789) (lf 4094009381))) (node (node (lf 918828891648401540) (lf 101717107974313) (lf 6510338135) (lf 100066027552796)) (node (lf 180244) (lf 4362584124) (lf 1071984270166769830) (lf 117660629778496)) (node (lf 88858040197222780681601030) (lf 1925327) (lf 811091) (lf 88858040197222780681601030)) (node (lf 4228243495) (lf 1744981) (lf 3244337) (lf 4228243495)))) (node (node (node (lf 1089541) (lf 62125695639569) (lf 47834259308566) (lf 3342667)) (node (lf 10403111059) (lf 35738221977645) (lf 6510329948) (lf 14362632278)) (node (lf 51681207468046) (lf 1613893) (lf 132507057823917) (lf 131955623329876)) (node (lf 97318121824421) (lf 15906480269) (lf 8188035132) (lf 97318121824421))) (node (node (lf 2617319431) (lf 132504104607889) (lf 53332555817045) (lf 3342701)) (node (lf 117108525670547) (lf 864795044787617948) (lf 9445746396616225063072) (lf 125355600674856)) (node (lf 29139809902597) (lf 5839118407) (lf 140203907735783) (lf 139653278580836)) (node (lf 1532077) (lf 16040845519) (lf 3162371) (lf 1532077))) (node (node (lf 1140924421) (lf 103366442524820) (lf 123709890977949) (lf 116557896908816)) (node (lf 5838659591) (lf 69823216672815) (lf 129757943210148) (lf 105565330604086)) (node (lf 8412490009117514285188) (lf 5369282628) (lf 62129655382064) (lf 8412490009117514285188)) (node (lf 15906250925) (lf 123709085573265) (lf 3162407) (lf 15906250925))) (node (node (lf 44533509398541) (lf 101717040857256) (lf 69825364451415) (lf 117658213859356)) (node (lf 1269787) (lf 106115691389105) (lf 132506789388457) (lf 15772155968)) (node (lf 96218610196615) (lf 1679437) (lf 2089191) (lf 96218610196615)) (node (lf 12819226791) (lf 50583239802900) (lf 3178813) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 26941189333009) (lf 120960776315076) (lf 3227973)) (node (lf 7674638247921714299016) (lf 4094124059) (lf 8523604055) (lf 131951865233436)) (node (lf 1286173) (lf 106115557105825) (lf 1941739) (lf 15033983072)) (node (lf 127005338427527) (lf 7315497029) (lf 1761463) (lf 127005338427527))) (node (node (lf 2483200005) (lf 106114751783081) (lf 1794139) (lf 3178845)) (node (lf 46732801122323) (lf 4094074925) (lf 123710025179345) (lf 15436374118)) (node (lf 123708011454609) (lf 6778560517) (lf 69826572574823) (lf 15772336214)) (node (lf 8560118009301034123428) (lf 5436465167) (lf 69827176546398) (lf 8560118009301034123428))) (node (node (lf 4765048839) (lf 3691405331) (lf 53332555767885) (lf 3342703)) (node (lf 117110136283269) (lf 69823350956091) (lf 55531981545509) (lf 100067638165556)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 140203773452463) (lf 17047576702)) (node (lf 1925307) (lf 53331750412305) (lf 3260675) (lf 1925307))) (node (node (lf 2751602697) (lf 34638307581975) (lf 1008927827197264028) (lf 15771762704)) (node (lf 47832446984199) (lf 106115691372719) (lf 61029808365639) (lf 125356540198966)) (node (lf 56628003282983) (lf 181425459019852) (lf 8892402629997261095088) (lf 56628003282983)) (node (lf 15906349229) (lf 1008921229322190992) (lf 3195179) (lf 15906349229)))) (node (node (node (lf 1335429) (lf 35737416605737) (lf 990910679573102740) (lf 3227975)) (node (lf 1812111379) (lf 12819341499) (lf 123710025162959) (lf 12214255651)) (node (lf 8117414157133615939724) (lf 9445602264933595545776) (lf 62129722662989) (lf 16107724912)) (node (lf 22542605918217) (lf 14832771277) (lf 8523833435) (lf 22542605918217))) (node (node (lf 10000343173) (lf 132503030849681) (lf 6376087635) (lf 3318163)) (node (lf 3556941829) (lf 106115557187765) (lf 123709890896033) (lf 98967321215016)) (node (lf 417827) (lf 125908377247941) (lf 69826572574767) (lf 126458870415456)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 1153061708313116862) (lf 8560118009301034107016))) (node (node (lf 13355835527) (lf 33538661720085) (lf 53332555702301) (lf 85771570872336)) (node (lf 188435) (lf 4362592303) (lf 55531914428452) (lf 117659824472116)) (node (lf 125905692598437) (lf 127008023044231) (lf 62129856946225) (lf 125905692598437)) (node (lf 4094042157) (lf 53331750395921) (lf 3227925) (lf 4094042157))) (node (node (lf 79174032212100) (lf 34088551759894) (lf 6510338139) (lf 10940022812)) (node (lf 117657878806662) (lf 1581121) (lf 60480052543526) (lf 139650191573046)) (node (lf 30239724199943) (lf 1925325) (lf 1007715) (lf 30239724199943)) (node (lf 3288719399) (lf 6107619411) (lf 3326251) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 62126769446957) (lf 52232641372183) (lf 3244363)) (node (lf 5570224147) (lf 4362575931) (lf 1843297) (lf 14227767331)) (node (lf 6375858199) (lf 9445602263833815416992) (lf 7315693613) (lf 125358553464916)) (node (lf 22542538801160) (lf 13758931085) (lf 7315628093) (lf 22542538801160))) (node (node (lf 13221666949) (lf 106114751733905) (lf 14967070875) (lf 3178861)) (node (lf 46732801122309) (lf 106115557138589) (lf 9445746397716005191840) (lf 116559507521576)) (node (lf 1351717) (lf 1026932878448541828) (lf 13503521126143398363182) (lf 126459138850916)) (node (lf 1342104577880981538) (lf 14966989007) (lf 141303419248833) (lf 1342104577880981538))) (node (node (lf 1140924423) (lf 32988905898004) (lf 6241755165) (lf 100065222246416)) (node (lf 450583) (lf 69823216705591) (lf 128108474179749) (lf 15772057652)) (node (lf 125906229436549) (lf 4765294601) (lf 62129789829168) (lf 125906229436549)) (node (lf 7315234853) (lf 62128917192721) (lf 3227941) (lf 7315234853))) (node (node (lf 918828892453707908) (lf 106115288719529) (lf 69825498701903) (lf 105563585773596)) (node (lf 1476558856) (lf 4362584112) (lf 132506789404901) (lf 123158187999296)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 811059) (lf 88859811084653856798556166)) (node (lf 7449468967) (lf 51132995624981) (lf 3326257) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 62126769446929) (lf 51682885550102) (lf 3211601)) (node (lf 1220629) (lf 35738221977629) (lf 6510329936) (lf 15033720928)) (node (lf 423372451578298382) (lf 5704884293) (lf 1080994218402152652) (lf 139652204838996)) (node (lf 128104984289445) (lf 1695823) (lf 7248511036) (lf 128104984289445))) (node (node (lf 4764803079) (lf 3691421747) (lf 6510321755) (lf 3211631)) (node (lf 117110136283283) (lf 851282596235411612) (lf 6913040483) (lf 126455112319016)) (node (lf 55528894308389) (lf 6912860231) (lf 132507192058031) (lf 15772467302)) (node (lf 1925293) (lf 1712209) (lf 3187075) (lf 1925293))) (node (node (lf 2751537157) (lf 101167217803412) (lf 121510733455517) (lf 117657408552976)) (node (lf 5838921751) (lf 8523341879) (lf 1062977070777794724) (lf 13087719478)) (node (lf 8412526037914533249156) (lf 4698177544) (lf 141303419314353) (lf 8412526037914533249156)) (node (lf 12684992677) (lf 132506252353741) (lf 3211559) (lf 12684992677))) (node (node (lf 360297316978098184) (lf 105565532897448) (lf 6376087639) (lf 123155772080156)) (node (lf 6107144219) (lf 106115691323553) (lf 131957033582820) (lf 131954281152576)) (node (lf 127005338443943) (lf 5436448837) (lf 2089175) (lf 127005338443943)) (node (lf 16040452239) (lf 46734747664404) (lf 3244349) (lf 16040452239))))) (node (node (node (node (lf 1161947396767268868) (lf 62125695688745) (lf 120960776315028) (lf 3293509)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 8523604047) (lf 139648446742556)) (node (lf 51131384569877) (lf 141300197728433) (lf 1958123) (lf 15302418532)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 1040507) (lf 8486322024707295297670))) (node (node (lf 4630683653) (lf 132503030849705) (lf 6376104027) (lf 3244381)) (node (lf 1946329093) (lf 4094074909) (lf 141302345490641) (lf 1925283)) (node (lf 105563922071696) (lf 55531042086981) (lf 62129856897103) (lf 131955757547606)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 69827176546366) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 92484965266054652776169490) (lf 6510321749) (lf 3252619)) (node (lf 810733704834072708) (lf 35738356211759) (lf 59930162274341) (lf 105565196386356)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 9372022478413690945710) (lf 139654083887216)) (node (lf 1053944579064430754) (lf 6510223437) (lf 3293443) (lf 1053944579064430754))) (node (node (lf 335881) (lf 34088551858214) (lf 1826911) (lf 131951059927056)) (node (lf 118209782145171) (lf 140200686117047) (lf 56631493189671) (lf 126456051843126)) (node (lf 30239321546759) (lf 1695949) (lf 9445818464107209818288) (lf 30239321546759)) (node (lf 15906218125) (lf 5839167571) (lf 3244331) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 26941055115281) (lf 1761367) (lf 3342663)) (node (lf 3422724115) (lf 104466222637210) (lf 140202833862871) (lf 12215148598)) (node (lf 8117414157133615890572) (lf 9445602264933595545760) (lf 7584194637) (lf 17047249022)) (node (lf 26940786663433) (lf 15906513101) (lf 8523833403) (lf 26940786663433))) (node (node (lf 11074117765) (lf 106114751766697) (lf 4501428942933745877018) (lf 3228003)) (node (lf 5704425477) (lf 106115557187741) (lf 141302345441489) (lf 100066832859176)) (node (lf 811043) (lf 117111747289221) (lf 62129856700463) (lf 15772418144)) (node (lf 385069) (lf 7449731087) (lf 141304358904033) (lf 385069))) (node (node (lf 11208417415) (lf 32988906012708) (lf 6510321693) (lf 10939924496)) (node (lf 3691175955) (lf 69823350956079) (lf 486444291670442020) (lf 123157382692916)) (node (lf 99517145063557) (lf 963883583311200390) (lf 62129856716849) (lf 99517145063557)) (node (lf 3288702989) (lf 7584096337) (lf 3277077) (lf 3288702989))) (node (node (lf 86321394720901) (lf 855785096552431766) (lf 53332690001999) (lf 92369446043676)) (node (lf 1543675913) (lf 35738356260913) (lf 56631426072614) (lf 13087801408)) (node (lf 56628540203047) (lf 1695939) (lf 1007699) (lf 56628540203047)) (node (lf 4228259887) (lf 5839151123) (lf 3178801) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 35737416572945) (lf 51682885648454) (lf 3260747)) (node (lf 10134659219) (lf 4094124085) (lf 53332690051153) (lf 14228414548)) (node (lf 51678791516174) (lf 1614019) (lf 13429734148748914294828) (lf 126458065109076)) (node (lf 26391030841352) (lf 15906611405) (lf 8188166236) (lf 26391030841352))) (node (node (lf 13221798021) (lf 132504104607913) (lf 122060556427418) (lf 3244397)) (node (lf 83418980840616371454885892) (lf 106115557073053) (lf 9445746397716005126304) (lf 117659019165736)) (node (lf 29140078370853) (lf 1026937276495052932) (lf 13503584177088541343790) (lf 15772450916)) (node (lf 1433773) (lf 16040730831) (lf 141304291786976) (lf 1433773))) (node (node (lf 2751537159) (lf 846777897163456660) (lf 105180088500219139439820828) (lf 105562780467216)) (node (lf 712727) (lf 8523341883) (lf 130307497435301) (lf 131953475846196)) (node (lf 6641602578041397330052) (lf 5436399625) (lf 508967238280806448) (lf 6641602578041397330052)) (node (lf 7315365933) (lf 101553901350691461298487312) (lf 3309861) (lf 7315365933))) (node (node (lf 1171471) (lf 106115288703145) (lf 6510338127) (lf 13087506460)) (node (lf 180232) (lf 4362567728) (lf 128108608659625) (lf 125357211287616)) (node (lf 88859811120685952352403462) (lf 1925339) (lf 679987) (lf 88859811120685952352403462)) (node (lf 7449600047) (lf 51132995510293) (lf 3227955) (lf 7449600047)))) (node (node (node (lf 2483101701) (lf 91880723694654925561987088) (lf 999917878962077846) (lf 3293521)) (node (lf 1946329107) (lf 4362575925) (lf 6510313552) (lf 15301640227)) (node (lf 106113677893777) (lf 6778626117) (lf 1080994218401956012) (lf 123159664394326)) (node (lf 128105521225897) (lf 5436465223) (lf 2089087) (lf 128105521225897))) (node (node (lf 4764852231) (lf 3959857203) (lf 53332555816989) (lf 3244399)) (node (lf 99516339626117) (lf 1564735) (lf 1594330349893869602) (lf 15771959336)) (node (lf 55528088969221) (lf 6912925767) (lf 140203907735759) (lf 131956831289446)) (node (lf 1532079) (lf 6510223439) (lf 3195139) (lf 1532079))) (node (node (lf 73733) (lf 103366241058964) (lf 123709890928845) (lf 123154966773776)) (node (lf 47832446984211) (lf 8523341871) (lf 127558718357668) (lf 116560447045686)) (node (lf 8412526040113556504708) (lf 5369282568) (lf 132506789224625) (lf 8412526040113556504708)) (node (lf 11611185293) (lf 123709085556881) (lf 3227943) (lf 11611185293))) (node (node (lf 360314359609671692) (lf 1531963) (lf 8523604059) (lf 125354795368476)) (node (lf 10404369013426366930962) (lf 141300197744817) (lf 128108541542568) (lf 139650862661696)) (node (lf 100616656707719) (lf 6241787981) (lf 2089143) (lf 100616656707719)) (node (lf 8781505959783715618958) (lf 50583239688212) (lf 3309885) (lf 8781505959783715618958))))) (node (node (node (node (lf 1106053) (lf 62126769446959) (lf 118761551593620) (lf 3342661)) (node (lf 1204243) (lf 4228341811) (lf 123710025195735) (lf 11275624488)) (node (lf 414364153013288972) (lf 141300197695665) (lf 1941613) (lf 15436636262)) (node (lf 1384489) (lf 7315496973) (lf 1007707) (lf 1384489))) (node (node (lf 4630814725) (lf 106114751783057) (lf 6241869907) (lf 3277149)) (node (lf 3557007381) (lf 4094009373) (lf 123709890961617) (lf 16107462768)) (node (lf 303139) (lf 55531042021381) (lf 62129856897071) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 69827176415294) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 1482805) (lf 53332555767837) (lf 3187075)) (node (lf 954862087049461892) (lf 4362592311) (lf 59380406698052) (lf 13087703092)) (node (lf 88255274414894044026257412) (lf 12027736550504854511622) (lf 1974385) (lf 88255274414894044026257412)) (node (lf 1417261) (lf 7583965261) (lf 3326211) (lf 1417261))) (node (node (lf 92918464454791) (lf 34088551858198) (lf 53332690034775) (lf 139647641436176)) (node (lf 118209782145159) (lf 140200686117039) (lf 61029808136231) (lf 15772074038)) (node (lf 56628540153895) (lf 1679555) (lf 9445818464106941382832) (lf 56628540153895)) (node (lf 8707709976289488437388) (lf 6107603027) (lf 3260715) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 52232641470535) (lf 3162443)) (node (lf 5570207763) (lf 1548349) (lf 140202833862863) (lf 12886237248)) (node (lf 6375858203) (lf 9445602264933595480224) (lf 7584194605) (lf 117661971955796)) (node (lf 26940786647049) (lf 14832738501) (lf 8255283293) (lf 26940786647049))) (node (node (lf 13221601413) (lf 106114751766673) (lf 14967087323) (lf 3309923)) (node (lf 5704687637) (lf 103916399665309) (lf 9445746397716005191888) (lf 105564391079976)) (node (lf 1351843) (lf 125908377182341) (lf 69826438291535) (lf 131956428636256)) (node (lf 483373) (lf 4058707078566841466894) (lf 141304358904001) (lf 483373))) (node (node (lf 13356032135) (lf 32988906012692) (lf 6241820749) (lf 92368640737296)) (node (lf 5838659603) (lf 8523358271) (lf 59380406452260) (lf 125356405981236)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 62129722499121) (lf 125906229469349)) (node (lf 7315267629) (lf 6510223377) (lf 3277083) (lf 7315267629))) (node (node (lf 95118293082253) (lf 106115288719541) (lf 69825498701911) (lf 98966515908636)) (node (lf 1476558856) (lf 35738289143856) (lf 60480052314150) (lf 116561118134336)) (node (lf 56628540137479) (lf 1794255) (lf 1007667) (lf 56628540137479)) (node (lf 7449485359) (lf 12470404365078758055954) (lf 3211569) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 62126769446953) (lf 51682885648406) (lf 3293515)) (node (lf 10403094675) (lf 4094124061) (lf 53332622934096) (lf 14362001443)) (node (lf 51681207468054) (lf 1630403) (lf 132507057823949) (lf 15772319828)) (node (lf 26391030824968) (lf 14832738445) (lf 8188166204) (lf 26391030824968))) (node (node (lf 1105927) (lf 132503030800529) (lf 1810525) (lf 3309933)) (node (lf 99516339626131) (lf 103915996946589) (lf 9445746397715736690848) (lf 123156577386536)) (node (lf 55528357437477) (lf 1630279) (lf 13503584176538181550126) (lf 131956697071716)) (node (lf 1417379) (lf 16040714439) (lf 141304291655872) (lf 1417379))) (node (node (lf 73735) (lf 103366442524836) (lf 123709890978005) (lf 13087408144)) (node (lf 3691175943) (lf 4228309039) (lf 129757943210180) (lf 139650057355316)) (node (lf 8412526040113757855906) (lf 5436383241) (lf 62129789599792) (lf 8412526040113757855906)) (node (lf 12685025453) (lf 132506252353743) (lf 3326245) (lf 12685025453))) (node (node (lf 5301739535) (lf 105565532897460) (lf 8523620447) (lf 116558702215196)) (node (lf 163848) (lf 106115691421873) (lf 132506789404841) (lf 126456722931776)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 67076786634802) (lf 100617059377319)) (node (lf 12819243183) (lf 50583239802948) (lf 3277107) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3227987)) (node (lf 3556941843) (lf 4362575917) (lf 123710025212113) (lf 15302156388)) (node (lf 123705863938193) (lf 6778691653) (lf 1067481769849749676) (lf 125358687682646)) (node (lf 128105521160329) (lf 6376005711) (lf 69827243663455) (lf 128105521160329))) (node (node (lf 2617434119) (lf 3557187603) (lf 6241869909) (lf 3285391)) (node (lf 117108525670533) (lf 35738356244535) (lf 1876069) (lf 131952670539816)) (node (lf 55528894341157) (lf 5839052807) (lf 140203907735727) (lf 139653412798566)) (node (lf 1925295) (lf 7583965263) (lf 3227907) (lf 1925295))) (node (node (lf 2751602697) (lf 1499191) (lf 123709890928797) (lf 125353990062096)) (node (lf 3691175943) (lf 106115691405495) (lf 129757741613220) (lf 117659958689846)) (node (lf 1368103) (lf 5369266184) (lf 9445818464107210014928) (lf 1368103)) (node (lf 15906218149) (lf 132506252353681) (lf 3309863) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 4228358203) (lf 69825364418639) (lf 126454307012636)) (node (lf 120409073885339) (lf 106115557171377) (lf 131957033582760) (lf 14228676692)) (node (lf 127005875314855) (lf 7315529805) (lf 1892567) (lf 127005875314855)) (node (lf 1450033) (lf 121510599237829) (lf 3350935) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10523a3c2c705e1 0x2bc0784749867a 0x1d362c285a68e97 0xf9420b474f85b6) (w 0x76c0ee81088ea3 0x16542b683f68ea7 0xb8417381c48eab 0x1d5e2b685a685c3)) (q (w 0x106a038c39300e1 0x2bc127475988e2 0x9a23aec23b0eb7 0x106a3afc4ed0ae6) (w 0x11dc3a74761867a 0x1d9622484988ec7 0x6cc16c816104c9 0x17042e885e5028a))) (q (q (w 0x142dc85bf0b76 0x1da606d80f08ecf 0x99a3b5c5230b49 0x1dbe2d3876d8ade) (w 0x99a3b8c575082d 0x1dd607087738476 0x10623bbc5850b31 0x29c127477981c2)) (q (w 0x1d6606a87588ef7 0x18423bec4bb09d1 0x16142d1477f8c92 0x1e0e11d82508f03) (w 0x10543c2c56d0b45 0x1e262c285a48f0f 0x5240a787350389 0x8b40e2478b825e)))) (q (q (q (w 0x7400d87828f1b 0x1e4611a83128f1f 0xd8c2f4862b0c2d 0x2ec12c47938366) (w 0xea41d687868f2b 0x6cc2e485ea8753 0x17ae2b984ca875b 0x9b23c3c2c905e5)) (q (w 0x12ec265479782ee 0x1e6e2c585a68f33 0x6ca3cec57507f5 0x8d418845e98bd2) (w 0x1e862c1868c8f3f 0x1e8e22682a50b31 0x9923d2c4370b31 0x15d412747a78592))) (q (q (w 0xd8c3bf863a8f53 0x6423d5c5330eff 0xc641ac47ad8266 0x1ec616782f28f5f) (w 0x17943d9c6450b7d 0x77c28e47b5800a 0x10223dbc4d709ba 0x1ecc30947b9886e)) (q (w 0x9323d9c363000a 0x15ac26447bb8476 0x1efe14785968f7b 0x126a3e0c23b04c9) (w 0x17242e347c388ee 0x17262b884c68b8f 0x16142ca47c587ee 0x1f262b883fa8f8f))))) (q (q (q (q (w 0x1bd23e5c2df0619 0xa3c18747cd863e 0x1b8c28486e88f9f 0x1f4e1e6849c8fa3) (w 0x106a3eac29d05e9 0x143c2cb47d781b6 0x1f6e06a80f48fb3 0x126a3eec0c901e9)) (q (w 0x2a433743d387a6 0x1f861dd849c8fbf 0x1f8e26c85070b29 0x16fe2e085bf0009) (w 0xfe22e0c3e30abd 0x147a3f2c2510aea 0x147e2b08567071a 0xd6a3f3c05f01e9))) (q (q (w 0xa742cc47e980ca 0x1fb61d686428fd7 0x16523f7c0c901e1 0x26c1fe47f18706) (w 0x1fd605787828fe7 0x12723dac7b50365 0x15bc12747f7879e 0x1fac14e80af0ff3)) (q (w 0x1fac14e87f88ff7 0x17962f281b28fd7 0x16523fcc57304c9 0x131a3fec3f90ada) (w 0x184c1b147ff8ad6 0x200615581c48c27 0xabe15b82af0389 0xfdc15bc56d0b31)))) (q (q (q (w 0x201602880f69007 0x962403c0a90d05 0x2bc128480983b6 0x1d2e069874a9017) (w 0x193a3efc0af0fbd 0x9aa406c06500c2 0x16e4002480f81a6 0xb6c40745b98b76)) (q (w 0x204614783088b77 0x3d2409c05f0cb5 0x26c078481581ae 0x14cc16187ec902f) (w 0x1fb62d185a703ea 0x9a240cc05d01ed 0x15d4134481b8476 0xcbc26e481d8832))) (q (q (w 0x20862848594903f 0x64a411c0ab01ed 0x15bc2cc48258276 0x1022414c24f104f) (w 0x20b6127882b8136 0x165a417c0651049 0x19ca418c50f0546 0xac44004833854a)) (q (w 0x20d629585a29003 0x20de26e839109b1 0x169a41cc2a105e9 0x166241dc483059e) (w 0x1940ca483d88a2 0xcf4241841a907f 0x10642b884e89083 0xc3411388009087)))))) (q (q (q (q (q (w 0x8bc17048458622 0xd72423c30d0626 0x148c2d1484987a2 0x213622883f89097) (w 0x26004800701d5 0x3ae15682b50389 0x13aa156c31909bd 0x161441e484f8976)) (q (w 0x21460908312907b 0x1e4a429c13304a9 0x13b242ac52f0a62 0x148c42748578ae2) (w 0x216e241874e90b3 0xc4418982e301d5 0x71407587ca90bb 0x1f2e42e82310452))) (q (q (w 0x12da42fc56b09d1 0x165a430c3d70916 0x142426748638a12 0x219e1e8835e90cb) (w 0xb7c17182310389 0x13b2434c30d0626 0x21b625d886b867a 0x712437c8570831)) (q (w 0x120c3a6487185be 0x21d618c84ca90e7 0x1052429c09b10a5 0xcf420c485790ae) (w 0x21e6291878090ef 0x1243dc4830ea1 0x123420e45c78b8e 0x21fe031835e90fb)))) (q (q (q (w 0x220614782bd0619 0x1baa441c2291001 0x221615e82e110e6 0x2002443c3d10ab1) (w 0x2226189831105c6 0x96a445c33d09dd 0x141c2b2488d82a6 0x2026404825a911f)) (q (w 0x13b2448c02d0219 0x161441d48938976 0x6d40de82ba9077 0xaee1508670837b) (w 0x21a6444888310d1 0x220e01681dd02b1 0x220a017c02f00e1 0x14142a24071825e))) (q (q (w 0xd3e18b834e8a8b 0xcc218bc3170699 0xc541994331862a 0xcd618a83348667) (w 0x146a0c2c1310309 0x140c28e434d8a06 0x56609781588a37 0x56a0aac12f02a9)) (q (w 0x4bc0ae415b825e 0x55e097815682bb 0x5d20b8c12902e1 0x4a40b941758252) (w 0x916095824482e7 0x5120a1c1270285 0x49c0a34145824e 0x147606a8840828f))))) (q (q (q (q (w 0x12621d4c47f0751 0x1b9c4424883889a 0x1d9e0938766910b 0x122e2c5c50009) (w 0x170c00245bd8b7a 0x170e2f081b2800b 0x6ca2f0c5e30365 0x17d412241b38bce)) (q (w 0x9162fb82448bc7 0xd8a2f3c60f06c5 0x18541b145f58c22 0x183e30b83628bef) (w 0xfba1b1c61906c5 0x18841f746118c3e 0x185631684bc87df 0x12f230bc6310979))) (q (q (w 0x191c2ec44bd8c5e 0x170e32385c28bb3 0x16f22f3c6470bcd 0x19242f045bd8c92) (w 0x17d632485f48bc3 0x174a2e5c6450b95 0x19142ee45d38c8a 0x180e32286028bbb)) (q (w 0x178a305c6450c15 0x191430845e38c8a 0x185632286148c23 0x6ca002c63f0009) (w 0x18fc2fb41b38c7e 0x181631586048bef 0x18a230cc62b0c39 0x18ac2e2461d8c56)))) (q (q (q (w 0x183e315860e8b8b 0x17ca2ebc5ff0bad 0x1c2400b45f38bfe 0xdb61b680168bff) (w 0x5a18ac315002d 0xdcc00b436786ce 0x187e358801686e7 0x5a310c705002d)) (q (w 0x1bb400b46298dfe 0x18b638680168c57 0x5a317c70b002d 0x1b6c00b46318e02) (w 0x191638380168c7f 0x5a323c703002d 0x195c00b46498d8e 0x5e33a80168caf))) (q (q (w 0xdda00ac01506ed 0x341bb46758d22 0x460088376801b 0x17fa1bbc6a50ce9) (w 0x4b430b45ff8d4a 0x12f609684bc8c2f 0x187a30ac12d0c29 0x1a7c310461f8d0e)) (q (w 0x18a634a86288c43 0x18b2315c68f0c55 0x1a9c317462d8d52 0x18c634c86308c5f) (w 0x191231fc68d0c7d 0x1a6c32346458d46 0x192634486488c8f 0x5a326c64d0cad))))))) (q (q (q (q (q (q (w 0x1a3444240178cd6 0x19ae28384de8caf 0x19d611f823d0f69 0x1a4616380e104cd) (w 0x96a352c23b049d 0xb3c17846b1829e 0x1b6e28488868d8f 0x1b42376c29b0d8d)) (q (w 0xcfc2df46ff867a 0x1c0620b841b07da 0x1c0e240847b0c1d 0x1c1636a85230da1) (w 0x1baa383c31f0e71 0x96a384c2cf058e 0xa84337470b829a 0xa843a3470d853a))) (q (q (w 0x222602f8196910b 0x4ec12648958432 0x89c1178870912f 0x1022438c313061a) (w 0x15bc44b48998632 0x15ac2ca489b90c6 0xf9c3d9489d8992 0xf341af489f87d2)) (q (w 0x228e05480f69143 0x1e4a452c3c90939 0x4cc26548a784fe 0xfdc04d857104aa) (w 0x15444f48a987fa 0x22b63ce824e9157 0x22be0b181690f69 0x8be11782270389)))) (q (q (q (w 0x16fa458c0510109 0x11dc24c48b3819a 0x22de0698266916b 0x1e6a45cc0d301e1) (w 0xf241b1479b88d2 0x2dc31448bb8782 0x11a42c585a2917b 0xeb245fc54d1176)) (q (w 0x153445d85a50b1a 0x29407b48c18f36 0x231623584989187 0x231e07a82630329) (w 0x4f43dac2410f69 0x1c52464c19304ca 0x1322465c1670afe 0x3342b988c9031e))) (q (q (w 0x232c135826501ae 0x81434987130a96 0x22c407a48c9841e 0x232e10b87b09163) (w 0x642466c21705e9 0x8ba467c129024e 0x234632986e70d1a 0x3dc1fc805b1155)) (q (w 0x19c2223c4470152 0x3c2455c653023a 0x1a1406988d38152 0x28406b85c691ab) (w 0x235e07b80f5015a 0x236606680a101e1 0x235c02d80550b8d 0x14a41b148d791b2))))) (q (q (q (q (w 0x236e121826691b3 0x3442e348dd819a 0x3dc07a80ad0142 0x28406580f091bf) (w 0x154471c5c711c3 0x231246fc8df00b6 0x239e45d88e58872 0x10e4474c4690931)) (q (w 0x237e46f88e691d7 0x99a476c26f04ad 0x110c45248ef8aea 0x239447188ba91e3) (w 0x173600285cc91c7 0x237401180b501ae 0x231c07b80f5032e 0x23a621e88e8918f))) (q (q (w 0x1712479c0d301e9 0x5431548f5813a 0x156247bc00d0022 0xf341af8197098a) (w 0x15bc13248f980ca 0x19418f835e91f7 0x23fe0b2826891fb 0x1d0c00680110c59)) (q (w 0x240e16a85a69203 0xa2482c58d08ee 0x4f402d80ad064e 0x241e06880f48053) (w 0x132439c490980aa 0x4b4264869c9217 0x35c459490d824e 0x3ca487c2691167)))) (q (q (q (w 0x243c1308243016a 0x243e2e58193027a 0xeb2488c06501e9 0x22fc46085a30512) (w 0xa2623b849b0a9a 0xc6445fc09b0f71 0xf341af80f7093a 0x148c2a848c180ca)) (q (w 0x245628484c69227 0x1f0c2a7890d0511 0x218a144c20f040a 0x17e4154490d8b0a) (w 0x246614285c3122f 0x161c14283ad1175 0xa162cd8595093a 0x1b8c3458509088a))) (q (q (w 0x1424222889c9237 0x12742a78594923b 0x16fc2f284450b12 0x3c402d80550142) (w 0x247e107820501ea 0x247424e813d11c5 0x15f439c80d1088a 0x814107891b123e)) (q (w 0x49c48e869c91c7 0x1c6a471c8e31237 0xa2447186dd0afa 0x238e473849c8513) (w 0x22ec473c4750935 0x238c221843906c6 0x99221cc91b11ae 0x63c0c485e5121e)))))) (q (q (q (q (q (w 0x15bc2b585890992 0x23241d588a68887 0x83c102849b0aa2 0x942df48a78d26) (w 0x6340b284cf01ee 0x9fc46e82650312 0x22ec30983ad0482 0x110c43188a70782)) (q (w 0xa14224843b089a 0x10e438986930a12 0x83c10282470512 0xa262f389168313) (w 0x111424e88cf11bd 0x23e438944398312 0x10120c4c1890872 0x24642ca44398136))) (q (q (w 0x153c24e44438b36 0x23040c44285850a 0x229e12085768313 0xa5c460c5890b31) (w 0x434038825c9193 0x19e406082b3023a 0x10dc222844d0e1e 0x83c32d86f1050a)) (q (w 0x61c10c8217040a 0x62438f88f90d2e 0x7b40f785a480e3 0x7b40f785a88313) (w 0x237e06887b2850b 0x186a471c0a111ca 0xfc0c948f98bea 0x622487c05501ea)))) (q (q (q (w 0x23ee0f681eb11f6 0x246611085c30bd9 0x246e12082d304c9 0xbc248ec26f04b1) (w 0x634134491f8226 0x9407b492181ea 0x249606989209247 0x237a493c06511e5)) (q (w 0x7ac13548df88d6 0x49c0c9492983da 0x72c2cd492b8252 0x1f12497c513125b) (w 0x200a192c511064a 0x8840d8831f0552 0x23942f385ed0bf2 0x12741cf892f088e))) (q (q (w 0x1944954447864a 0x2302223c4471263 0x23943c949338526 0x24c4499849d073e) (w 0xc9449784470402 0x24ac01488e2888f 0x17c03c80f701ea 0x12741cf8325088e)) (q (w 0x144423585f48053 0x24642f785890b2a 0x12741cf892f0442 0x34409e85be80f3) (w 0x19407a81930196 0x12741cf846b0c26 0xdec3ff8594888f 0x7ac22348e38a22))))) (q (q (q (q (w 0x24c424e88e300f2 0xe7c2358792888f 0x24ae499849d11c6 0x24bc22382011262) (w 0x17362e680b4888f 0x1c424e83cf088d 0x10427644478932 0x7bc0f5884e925f)) (q (w 0x16c05680f6909f 0x24d625d84c89263 0x24de1d283ab09d1 0x173449cc06501ed) (w 0x248e02d89229277 0x17c2497c03f125d 0x4cc12e493d8b7e 0x250629c8566927f))) (q (q (w 0x64a4a1c4bb098d 0xef4309494580ca 0x25261318192928f 0x17324a5c58d0b4d) (w 0x12ec497494d81a2 0xbc41418118929f 0x24242df85e50582 0xa0e032835c8233)) (q (w 0x11cc24d83a10b45 0x144c0e5859692a3 0x255616182f092a7 0x19a426580c11131) (w 0x19a6093812d0d26 0x13062c784c10aed 0x25322c7c7ff0b2d 0x91c07a80f70112)))) (q (q (q (w 0x10dc222844d0cd2 0x17320c7c13d031e 0xe8c24d46938112 0x171c1b184750232) (w 0x1ffe01a83148233 0x10ec22480cb0231 0x10dc222844d0cd2 0xb042f04119921e)) (q (w 0x164c0ba82f10bb6 0x64c26584cf0976 0x19a408c805b1246 0x243c21b8445089a) (w 0xa4c16082f08233 0x126c1d181149133 0x22c44c879308ea 0x3d4078805b0b9a))) (q (q (w 0x10ec22482470232 0x10dc222844d0cd2 0x33449d4119921e 0x98c2c982f08747) (w 0x16c4918193099e 0x243c08c89110746 0x19a412382010416 0x63c21b8445089a)) (q (w 0x1a4c49c4119888e 0x17c21d1c669048e 0x73c0ba82210bba 0x132c26781eb0976) (w 0xe8c02d89230326 0xf0c03b807a8443 0x12ec0ba85db0bea 0x173401089230996)))))))) (q (q (q (q (q (q (q (w 0x80c0c980f70112 0x19a4123822100be 0xd7a010c90f1222 0x1ef44a94077879e) (w 0x249c01042038a26 0x10ec226818f0232 0x111c21b84450892 0x160c371402180e2)) (q (w 0xd1c0c981670233 0x104349860b0046 0xef407a80f70c26 0xc64032835f06b6) (w 0x1c4c33e80c10812 0x1114224843b089a 0x10dc010869d048e 0x8861f98576831f))) (q (q (w 0x64a1d1c0551029 0x3dc0b383f38046 0x17142bf805b0e66 0x111e1d1869d019a) (w 0x3d4121805b0b89 0x1a742f484471242 0x90449244478746 0x8042c186e3088e)) (q (w 0x11dc39c44478416 0x11d637184990afa 0x11a42ca837f06c5 0xe7c2bd87390b0a) (w 0x72c08781068be3 0x173448c826b039a 0x90c02d805f031a 0x248407a80f10482)))) (q (q (q (w 0xe8c24c80d31252 0x111c23a869d048e 0x540088620820f 0x63c083410f801a) (w 0x1652083c02100e2 0x73c49641cd8a2a 0x15d41bd83f6888f 0x34c472892106c6)) (q (w 0x12741cf811911ae 0x63c083869d0932 0xef424d40218042 0x4f402d8196820f) (w 0x3dc01f8692831f 0x11d6467819501ea 0x11d2334c4770e99 0x91c226818f00ca))) (q (q (w 0x235e099819688eb 0x22e223ac02108e9 0x11d2487c4050136 0x3042044475888a) (w 0x1ffe09787fe9243 0x1072491c11301e1 0x1be447b492588ca 0xdec1bf87c491ef)) (q (w 0x249619b89248f8b 0x6541fb803f113d 0xd7c3e283bd01ea 0x65c09380f7015a) (w 0x14ca093c065063e 0x8e43a247c58c7a 0x22446f492d8cce 0x233c46fc0f501ee))))) (q (q (q (q (w 0x238c24c839f031e 0x11d40108065093a 0x233e2c685a488eb 0x1d5249dc0d304d1) (w 0x1eca4a6c37b06fe 0x24c4472890911c2 0x12641cf894d0f67 0x254e34e8445093a)) (q (w 0x113424e85f10931 0x33401188c70b8e 0x1b8c07b81970746 0x254c488857d00ca) (w 0x231a2f8c69d048e 0x91c2c186e300ca 0x22d234ec3f10d3a 0x1a7634e88c7889a))) (q (q (w 0x254e30786370a29 0x1ddc2ca894d03aa 0x23ac4abc445093a 0xdfc4a948eb8b0a) (w 0x23ac34e871292b3 0x17c439c858512a2 0x1a7632185328be3 0x1c401084750be1)) (q (w 0x11d62c385988043 0x23f41de83c50f65 0x17c421c870e8be3 0x124c210806501ee) (w 0x17c6010871f0d2e 0x1264100820b1255 0x7c43d6825c8f67 0xa7c33c892b0182)))) (q (q (q (w 0xbd41798839051e 0xa4c4aa47ad8f66 0x80410585e88f67 0x24ae16682f291d7) (w 0x1bc424c86970f59 0x8438f85f1086e 0x1c3c01481268f5b 0x126403882470f5a)) (q (w 0x8438f85f1086e 0x247449386de8053 0x113433c82b30182 0x64a093c4450e1e) (w 0x7a40f58801127e 0xf3c07b80790136 0x1a5c34c872300ca 0x49c24e849905d6))) (q (q (w 0x19446f40798e3e 0x63c24e8499073e 0x1a5c093849d11c6 0x18c203cc71f00f2) (w 0x1c8c00a800d0022 0x1c403c8028824f 0xf9c1fb40218042 0x1c6191835a8053)) (q (w 0x1e615980c11239 0x10720c7c1670325 0xe3c19945f1866e 0x12623d6c405080e) (w 0x24c42df48df873e 0xd6a484c90911c2 0x443ff49318632 0x11cc234860e927f)))))) (q (q (q (q (q (w 0x11cc234861292ab 0x1d0c00a890092b7 0x257608980f49203 0x12624afc5090ab1) (w 0xf2c24e4961886e 0x8c411481c48797 0x258e1e7849a8463 0xd1a4b2c12f04ad)) (q (w 0x9842bb49678c12 0x22a4147880284c3 0x30406180169153 0x25ae11c831292d3) (w 0xbd24b6c5870b29 0x2ec4b4496f853e 0x25c60b3819092d3 0x18403b49738266))) (q (q (w 0x25d61d2849a80ef 0x25de249857b0b6d 0xf9c4bcc0a91099 0x24a649482f292f7) (w 0x4ac134497d858e 0xbca095c0d30252 0x1444263497f909e 0xb1c1334981863a)) (q (w 0xe44199498381a6 0x261e1de88e6930b 0xd7c1ac8057068d 0x262e49b849a9313) (w 0x9a246fc8df0939 0x17942e288b302de 0xe74274498d8bd2 0x262e4c5898f8742)))) (q (q (q (w 0x25fa4c8c63b0a69 0x84417a497f8596 0xc7c4544211853e 0x264e0e981429153) (w 0x265606982c704d5 0x12624cbc29d0b2d 0xb24178499988e2 0x2676064826c9337)) (q (w 0x163a4cfc5090aa5 0x268e18f89a18a12 0xd6a3d2c28f0f49 0xa744d049a5863e) (w 0x269e1e6849a9343 0x26a6292833b09d1 0x125a4d5c477134d 0x57c42b49ad88e2))) (q (q (w 0x1d8415e80c904da 0x1dda42bc33d0e9a 0x2dc30f49af851e 0x30c05d861e9363) (w 0x26d60af826c9367 0x171a4dbc5290b45 0xd8c38080cf01b2 0xea41d749b98c26)) (q (w 0xebe29483390753 0xd724ddc5d30c25 0x11dc36049bd867a 0x270620f8404937f) (w 0x2122433c06110cd 0x17241fd484980c2 0x26c605e89b08b93 0x270e21d84670931))))) (q (q (q (q (w 0x271614f844705e9 0x99c46e816d0f69 0x10ac1fc47b584d6 0xaf43c449c7884a) (w 0x9d43c849c98a42 0x272e05380f08f23 0x16aa4e6c23b0aed 0x11344cc49cf8a7e)) (q (w 0x274e1ef84b493a3 0x14f44eac48f0b55 0x34c15e826693af 0x29c152824e93b3) (w 0x27761ec84b693b7 0x101a4efc23b116d 0x277a1c7c405071e 0x48425a49e185b6))) (q (q (w 0x27961a4841c93c7 0x3d24f3c06101e9 0x57c13549e981b6 0x27b615082f093d7) (w 0xb6c4f7c5230f11 0x27ce02f80f693e3 0x123425749f58152 0x7960f2851a93ef)) (q (w 0xed61d983b50b55 0x155a3ecc29f0fb1 0x27ee10d89f987a2 0x9320f1c1e30a35) (w 0x8ec3bd49fd853a 0x27fe0c384fc8ef7 0xbc2500c53d0acd 0x7cc29a4a03857a)))) (q (q (q (w 0x281e0ee8154940b 0x96230cc6190bbd 0x9c43584a0984e2 0x283614e82f09417) (w 0x95a507c77104d1 0x88c3c64a11829e 0x5ec11281a88f1b 0x13c42bf8316844b)) (q (w 0xcf40c5835a862f 0x10941b1418b90da 0xb643c94a13870a 0xd40aa4a1585a6) (w 0x13b40f98170942f 0xe041ac4a1989d2 0x286e28683c70b2a 0x287605180b30b8d))) (q (q (w 0x99a401c4451005 0x93a50fc0db0ee2 0x16143d146758cea 0x288615185988f47) (w 0x512511c0d5082d 0x17142e980e311fe 0x166a47fc5e90bca 0x2896151824d03a6)) (q (w 0x21aa513c0650fb5 0x1c2a094c12d0252 0x1034010412d8186 0x160c09486968e17) (w 0x105a094c5810d42 0x4ac34546978f0a 0xe0c1ac41298252 0x1a2e2fb83ee8257))))))) (q (q (q (q (q (q (w 0x16aa350c33710f9 0x21ae290878588ca 0x168a43ec3910661 0xc5a514c58508de) (w 0x2842515c4f10762 0x1e7a155c2750556 0x10dc4cc479f85ca 0x28b61d984b89423)) (q (w 0x1194517c3bb0935 0x28ce1ef84b69463 0x101251ac45f1381 0xe640f24a3788be) (w 0x89627b822483cb 0x21a2192c44f0649 0x724101486984de 0xebe23f83ae8407))) (q (q (w 0x2532471c37d11c5 0xefc1d7494d889e 0x28e609d8782875f 0x4a414a82a31231) (w 0x4a405288f49477 0x24fe00a893e91eb 0x64a51ec14104a1 0x274a51fc16900aa)) (q (w 0x33c20c49d38b5a 0x2362520c33d07da 0xfac1f685a30b8e 0x87a46cc1290ada) (w 0x99249ec129127a 0x13aa521c27f0502 0x1fe60f781ed0ff2 0xe3c01a84d30665)))) (q (q (q (w 0x291e19e84e8948b 0x36c0794a498976 0x43e39a810e9497 0x5c2526c57107f1) (w 0x33c20b4a4f8072 0x294e3d7840a94a3 0x15c418e850b098d 0x37412182688a17)) (q (w 0x113c3f883f694ab 0x29660e4814694af 0x1c9a52dc0db141d 0x269a52ec47708e2) (w 0x142449a4a5f88e2 0x1b6e36d874094c3 0x1ef628487bd10c5 0x19e2266c5090999))) (q (q (w 0x543264a639106 0x29963318011001a 0x227a516ca2d0965 0x14341fc83fd0642) (w 0x12d2533c1290b26 0x155a534c3db08c2 0x26da535c1eb03e6 0x10ac1f749b78ada)) (q (w 0x134027841c8857 0x114024841c809b 0x162c23c85a2809f 0x35424186968b17) (w 0x35423d841694db 0x29c63b685a494df 0x4a423c847f0f25 0x1d6e11e875a94e7))))) (q (q (q (q (w 0x21523f6c1290fd9 0x4a445748558252 0x16e609485b8915f 0x16f2002c1290009) (w 0x4a444f45bd8252 0x171e09485c6913f 0x17122dfc1290b7d 0x4a42f445c58252)) (q (w 0xeb609483ac8bd3 0x170a2f2c1290bc9 0x4a42f045c38252 0x6ce09481b28bc3) (w 0x110a380c1290e01 0x4a43c944438252 0x23ae09488ea8f27 0x242248cc1291231))) (q (q (w 0x4a42e649098252 0x1a4e09486928b9b 0x2632459c1291165 0x4a43da498d8252) (w 0x26e609489b88f6b 0x19d250ac1291429 0x4a450e46758252 0x4a609488fe943b)) (q (w 0x131a47fc3bd0f25 0x1cf253ac793063a 0x5ca53bc5290a5e 0x17a253cc5c50bbe) (w 0x177c0b84a7b8b8a 0x22449785c514fb 0x224045811694ff 0x14cc2df863c822f)))) (q (q (q (w 0x5142e285d49503 0x17942ee81709507 0x34008864682e3 0xd8a542c72d002a) (w 0xce41ac4a878b8e 0x3ac4284a89877a 0x2a2e08e830e90a3 0x2a36134857309d5)) (q (w 0x2a3e2f3862308a9 0xd3e2bf834f0839 0x93412780231505 0x168c1cf85509523) (w 0x3540784a938a52 0x740e48674952b 0x3c407b825301b2 0x2a6606885be952f))) (q (q (w 0x184a54dc27104ad 0x14ca54ec46d08ce 0x2c44144a9f83de 0xc6c54340b188a2) (w 0x4b6138812c9543 0x2992511c4831445 0x1b6e11982350db6 0x1b9a551c46f0e99)) (q (w 0x8e43a04aa58eea 0x15fc0934aa78cc6 0x2aae43987429553 0x2a9439182bd05ca) (w 0xdac55482bd081a 0x1b9a552c37506e2 0x4ec0cb4aad8b02 0x1940cd86bc955f)))))) (q (q (q (q (q (w 0x26c19b80f309e2 0x15d40af82590ef2 0x141406d826704d6 0x7fc36d4ab184ae) (w 0x1b6e1ba837106d6 0x15fc3738ab10e45 0xbdc17c82bd0b02 0x992552caa50da6)) (q (w 0x59c0ca4ab182ce 0x2ac611d8ab09567 0x170255ac13b021d 0xdc41b585050472) (w 0x18407b45c18a06 0xf44156835e956f 0x29943a084fb00c2 0x140c11982350336))) (q (q (w 0xdac1b88375154a 0x49c20f872c9573 0xdac3a6887308ee 0x24e255dc37506e2) (w 0x2aec38b8abd815e 0x2ac437382e50e86 0x1cec15e8ab90d7a 0x59c4074ab9954a)) (q (w 0x2afe02f8aa69577 0x1af449c809b04b1 0xbdc55c86d305f2 0xb9445c86e69583) (w 0x95404d89ef0e86 0x2b0411a819b0e82 0xbe415e8ab90da6 0x2ae6552873b05ee)))) (q (q (q (w 0x1af40cd881704a9 0xaf44ef8abb0da6 0x2a9439d82f705f2 0x66e17286e701a6) (w 0x157425b84771509 0x27bc3a6874108ca 0xdd417e82fb057a 0x2a9439d836b06e2)) (q (w 0x66e0cd87431572 0x4cc3c5850f0991 0x14402c81a70f6a 0x8d4532874101ea) (w 0x1af40af816f0466 0x2aec13586d30ae6 0x1b9c06989df116e 0xaf40e181bf05ca))) (q (q (w 0xdac1b8837505f2 0x1660cd8aa50e76 0x17c0ca84e706b9 0x157c53286bd0776) (w 0x16943a08239046a 0x1643a1858513de 0xaf4281850503fe 0xdac1b8837505fa)) (q (w 0x1660cd8aa50e76 0x65c1af81330559 0x25c4373419b8a06 0x137c099888885ef) (w 0x8e4532850303fe 0xbe61b5837506e2 0xcf43738583024d 0xdac0ca835b02ce))))) (q (q (q (q (w 0xc64031837506e2 0x299435e81ff05f2 0xdac1ba83710472 0xbee05780f285f3) (w 0x4cc26c84e109fd 0x157603286bc85fb 0x7fc2ae82fd032d 0x1af439a82f90a06)) (q (w 0x140c27f84d885f3 0x1ed6287879285fb 0x1b9c444c16714b5 0x15ec2be84650e46) (w 0x16435e89718b56 0x95c3694aa58a0a 0x59c0c881330276 0xc140ff857d0dce))) (q (q (w 0x2a9418382f90d7a 0x2ae60328196954b 0x15742c18ab30dcd 0xdd409386bd03fe) (w 0x6522aec36b06e2 0x2afa560c16700be 0x7fc49a81970a12 0x62a55fc6bd05f2)) (q (w 0x95c1478597098a 0x157455f81330b0a 0x1af417c8aa50e86 0x9b406488408317) (w 0x1640ff819102be 0x4ec2ae8aa50e86 0x62c36986bd05f2 0x62c369813b05ee)))) (q (q (q (w 0x16635e82f903fe 0xbe435e813b157d 0x59c42c8aa68317 0x1b4c13786e71582) (w 0x2a943a180590316 0x1660ff86bd05f2 0x279a0c5c0e10ec1 0x1c8c37382f781b6)) (q (w 0x8cc532857b0afa 0x1641b5837506e2 0x29940ff89f885f3 0xdac1ba83710466) (w 0x16411a87410a46 0x248a02cc2f90e86 0x48c25c42f9815e 0x210619b84f08abb))) (q (q (w 0x15fc391846f14b5 0x216628284f102be 0x1af403082330cc5 0x1b9a4fcc28306ba) (w 0x27e419b858110b2 0x2a142e08741079a 0x1d0c1ba837106d6 0x170602c873b0af2)) (q (w 0x57c2c085bb0dcd 0x40c2e6485989e2 0x1de4525807307da 0x1c8c040813b063e) (w 0xd2c024804b021e 0xc6418b84db000e 0x57c0b28133004e 0x19441f819706b6))))))))) (q (q (q (q (q (q (q (q (w 0x198c11981230d7a 0xeec2af874107a2 0x17042c086e713f2 0xdc41b581bb03fe) (w 0x16439d850306ea 0x1d0c42c83370a0a 0x141402c873b0af2 0x6ee0af85ba8093)) (q (w 0x4a604f82d30251 0x65c1e3802311b1 0x1d04032819b1496 0x8cc11c86bd0a02) (w 0x105c02182f70cc6 0x1d0c0ff8a0f0836 0x36c02c873b0af2 0x15e43a186e70906))) (q (q (w 0x2aa402480590e76 0xdc41ba80590e76 0x1940cd404986d6 0xbde2bf873a8337) (w 0x16439d85810091 0x1642c0873a8093 0xd2e06980f2862f 0x8ec09a81390251)) (q (w 0x1c8c36987751496 0x15e42bf874304ae 0x12fc0b081970266 0x1af4280883f00ca) (w 0x156c183830503fe 0x1b9c02480590e76 0x1b6c0874129862e 0xdc41ba812909ea)))) (q (q (q (w 0x4a602c873b06d6 0x1c8c36980db1035 0x6642bf86e704ae 0xcdc278858102be) (w 0x29943a083d113f2 0xc142828233046a 0x1cec0248129060e 0xdac1b8837500b2)) (q (w 0x136455a86d280b3 0x1940cb813304ae 0x140c0ff80590d7a 0xdd40248307060a) (w 0x126094836b06e2 0x1d3a02cc0db1039 0x23c2bb412988ca 0x66606e8416811f))) (q (q (w 0x1ec2182c89f07ed 0xc1e02486f903fe 0x107c38b831f0fd1 0xdd622f84b4862f) (w 0x36c280c8ef0ef1 0x170643a84088ab7 0xb1c37346db8266 0xc1c3a188598afa)) (q (w 0x7fc17980490df2 0x22b2024c0490df2 0x2bc1fe4307815e 0x2366162879290eb) (w 0x50a4fcc29d05dd 0x7542644a658046 0x7d43c94aa583a2 0x2aa62be8742954f))))) (q (q (q (q (w 0x21be1a280e310dd 0x17924b8c50512e1 0x10fc2ca4ab58ba6 0x289c3914abf8b0e) (w 0x1b40404ac18af6 0x267615e899c8103 0x1072561c3ad0c85 0x15ec39147dd8fba)) (q (w 0x2b0656086bc958b 0x1e4a563c1330499 0x11143fd4ac98a4e 0x142409d89349597) (w 0x2b3e2c28596959b 0x2b4650c85c50bbd 0x1e4a569c43b10a9 0x3045294ad584fe))) (q (q (w 0x474159831294a7 0xf8c24e844d0d02 0x1241b8836b0e5a 0x1841ae43718776) (w 0x1c8c331833d07c7 0x9d41b8857b07be 0x15942bc873b0776 0x16bc02485030a0a)) (q (w 0xd7419e872286e3 0xeec33180610af6 0xaf43c2849a95af 0x2b5c1ef872d116e) (w 0xeec1b886d30476 0x12428185050aca 0x15f437385790e76 0xaf455d43718b5e)))) (q (q (q (w 0x1b9c1b886bd12e2 0x15e439d85af0afa 0x2ab449386bc86e3 0x1d04282856109ee) (w 0x22ca3c2c0490a06 0x1074391497180ba 0x2b663e1872c955b 0x2b6256dc2bd0cd1)) (q (w 0x15941b887430776 0x1be402485030a0a 0x1844794ad98e82 0x15941ef866315bb) (w 0x2b7e28185050092 0xcf4570c5830e45 0x2b7c373835d15c7 0x2b641ef866300c2))) (q (q (w 0x15941dd87850e76 0x1d0402485030a0a 0x2b6623787d68f0b 0x256c309843b092d) (w 0x3cc121808e95bf 0xd7c19188b30b7e 0x2b9606680f0811f 0x1242b183bb0f85)) (q (w 0x215a573c5030a0a 0x2b9c3a1485788de 0x1be42d9872d06e2 0x24c2bb4ae78e82) (w 0x16fc04f823f01e6 0x93a049c35f0646 0x27c11f811d1022 0x17403085bf0cc6)))))) (q (q (q (q (q (w 0xd0419d8adf0126 0x12ec4c085850092 0x1d0c3d186810e76 0x28642ee8ade9023) (w 0xd7427480570a5e 0x1cec25d89811022 0x1842408c74315b6 0xa1c1278577013e)) (q (w 0x1d342d1861310aa 0x125421d84450a26 0xc2414787770b2e 0xef41e78663023a) (w 0x2b6c13988571022 0x61c2c280490dce 0x1a0439d84bb1302 0x1d0c3b187430f46))) (q (q (w 0x204642b8ae08c23 0x264e2658993098d 0x174c047805d06a6 0x16141a0833b15be) (w 0x1b9a047c4bb1302 0x1b4c13a88110ec6 0x13e439d87350c22 0x1cb41b8874309ee)) (q (w 0x27c54346118b66 0xc8444f83f895b7 0x2b8c1414adf8636 0x21542d14ae38d7a) (w 0x2ba62c284950876 0x170c4aa85310b45 0x165428a86330c6e 0x161414a82a315d2)))) (q (q (q (w 0x208c4dc8ae08c6f 0x18dc3bb84950876 0x19457183c5077a 0xdc43a186d30d7a) (w 0x12fc3a085b30e5a 0x35c0668766892b 0x64c13481350272 0x8ec558816705a6)) (q (w 0x13f425f84950dce 0x1941b8874309c2 0x1b4c3a086110d7a 0x18de11e824c892b) (w 0xd1a3b3ca3b1232 0x11bc4ad80410c16 0xa0c4a880f5063a 0x1d9c1e7807712c6))) (q (q (w 0x4ec0cb81890406 0x125439d84f30e6a 0xdc43a185850da6 0x1af403285b30e5a) (w 0x1d0437c8ae70c22 0x1d9e1378810892b 0xc6403b891b1231 0x64c09981c909be)) (q (w 0x1b9c0b38ab30ff2 0x140c27084fd0ece 0x1d0437c83710e86 0x1dfa3b3c6bd00ca) (w 0x15c41f585331302 0x36c56c84170672 0x1d340fa85810dce 0x1cd4010846f1452))))) (q (q (q (q (w 0x12543b3873b09e6 0x1d0c57386110d7a 0x1be42d9872d06e2 0x14bc2d143718e82) (w 0x16c411449588e6 0x1d9e21d84988c23 0x2a5a1b8c3710f09 0x15ec39184210872)) (q (w 0xa7417a82f103da 0xbac4bb87228f0b 0xcf42108a528ff3 0x1a043fc840d1023) (w 0x10dc3c286d3089a 0x1c5c24982eb0b6e 0x1a4a48dc49d088a 0xeec48d4955804a))) (q (q (w 0x12428185050ac6 0x1e1248dc3710e82 0x1c5c249849d086e 0x270c2fa47859596) (w 0x29240f985350c76 0x26044c587f910da 0x1d0427c87350976 0xbac24985b70b3a)) (q (w 0x124c2db891b1582 0x1cea3fcc37105d6 0x16dc3fc891b8af2 0x1fe61b882eb0926) (w 0xd7419b833d1559 0x160406986e692b7 0x3d4064895b0e76 0x12b41ef866300c2)))) (q (q (q (w 0x14142b183bb094a 0x24a252c0490a06 0x87c03080f5129e 0x6242f285e10bde) (w 0x144c25d87b305ea 0x24e2c2829d0b2e 0x12b6057831f1159 0x1b9a4adc29d0d8d)) (q (w 0x3d406989778b06 0x28a61018a7a9387 0x1e2417988dd0a62 0x25dc51dc7b30592) (w 0x25de4e1805d00ae 0x16f451d85db1431 0x29041ae805d00ae 0x61c4bb8723067a))) (q (q (w 0x6451d49778976 0x160c20386e70666 0x3d44a7836b083e 0x6607b809b0e6a) (w 0x144c1b5c5d50285 0x2b426384cb0b8a 0x253c00c8717063e 0x12ec07a80f70112)) (q (w 0x186450c40198e6a 0x15c1aa8a3b07aa 0x263c4c0805d00c2 0xc8c53f46198976) (w 0x292406d835b0a62 0x64391833d10da 0x1cb430c80f501ee 0xa200cc7350976))))))) (q (q (q (q (q (q (w 0x270e18f8619887e 0x1cd44ad801912ed 0x129427b84f90e76 0x1cb42d68743030e) (w 0x22453d40198e82 0xa7c02182cd0046 0x65c3d980f501ee 0x85417a883f05e6)) (q (w 0xeec1ef82830cc6 0x170c31944a580ca 0x73c28a81891477 0x1ddc2cb82f5070a) (w 0xd6a529c7b30b0a 0xbb4012878909ce 0x4cc0c98197115e 0xa7414f86d304ba))) (q (q (w 0x22404d8a53051e 0xdc43d980f501ee 0x13f425f86bd00ca 0x1af4252856309c2) (w 0x1241b8872d0e86 0xbb628185050e82 0xbd401f85c511d5 0x22414e88251046)) (q (w 0x13f603280f701ea 0x171415088eb05e9 0x1041918a538b9a 0x194141835f11fa) (w 0x82c0cb48fd8112 0x104c3914a7f826e 0x104e1ce82f70fda 0x294a18bc317080d)))) (q (q (q (w 0x1c5c18b872301b2 0x1fa418c831f0646 0x26c27e88fd0826 0x1ecc07a80f70112) (w 0x13cc39a8a7f0b0a 0x12425285630e76 0x19428185050e82 0x104e47c83d4862f)) (q (w 0x6435e82ed062d 0x1fe439685ad0e86 0x132a00cc3710e82 0xbca176c13d064e) (w 0x198c3a1821510b2 0x14142b283df094a 0x184a10ac0490a06 0x126c21d8449074a))) (q (q (w 0x16fc10a872d093a 0x3dc0208089004a 0xa0c032835f01ea 0x140c28285650776) (w 0x25dc3a142158092 0x1cec1dd83df15ae 0x1af427c873509ee 0x1242b08565042a)) (q (w 0xc5e3a085030a0a 0x1b9c18c808f06b1 0x1b4c39185831242 0x10dc24d809308de) (w 0x113434084450e2e 0x2044391408f893a 0x1d0c3c2857b0da6 0x113438b8681011e))))) (q (q (q (q (w 0x1cb424e8437088a 0x13e439d8735062e 0xeec10a86bd09ee 0x141400c85610aca) (w 0xdc43a080490a06 0xd7c1c0849c8033 0x22cc078408f878a 0x15c2de85ee8127)) (q (w 0x233a10ac21f00ba 0x232c35e43178586 0xb543c943718032 0x16142cc843f094b) (w 0x64294852b09fb 0x1d060e88ab88ac3 0x1e161be843f0f26 0x2b523f6c06501e5))) (q (q (w 0x16542cb843f089e 0x1d342d185290a96 0xe9414147f98b0a 0x143422785949023) (w 0x168c2b0874c90b3 0x24242f245618b0a 0x143c2b0827f11f3 0x16142d1852b0e9a)) (q (w 0x9fc3c245618032 0x642ca85970ab2 0x1e1428685608f0b 0x1d342d1852b0a52) (w 0x184a2b0c0190b0a 0x2bc15447859212 0x1e4c2e189c70bf2 0x158423e878491fb)))) (q (q (q (w 0x23f405489c692ef 0x14a42ab48fd8f26 0x21644bb4a53873e 0x642c2856114a6) (w 0x15240cd87348ac3 0x1a4a0cdc0190a12 0xfc01181050496 0x19407a80f7032e)) (q (w 0x66c2ca8597107e 0x41635e85850b46 0x65c01180a7028d 0x2a3c2eb806501ee) (w 0x1e4a42cc4251426 0x7c441f497788fa 0x21643bb827f12ee 0x143c286819b0f12))) (q (q (w 0x15840828a530a12 0x1e4a41fc0190d7a 0xdf45478297054e 0x154c2ac84250a56) (w 0x294c41f85950b2e 0x642c28561020a 0x9fc47e41058d7a 0x14343c4848509fa)) (q (w 0x83c10287f90a96 0x113c3c244fd8032 0x13f45498595084a 0x83c10285850ff2) (w 0x109425244fd8032 0x143410782050eee 0x4142a585a30f12 0x129600c86bd0b0a)))))) (q (q (q (q (q (w 0x814252827f12ed 0x16142d1850d041e 0x64082854b0f12 0x153c2d188110d7a) (w 0x41400c85850a96 0x29bc57044a58d7a 0x1104154824704f2 0x170c2fc8595084e)) (q (w 0x153e2c2859704fe 0xe042b0c06506bd 0xc242f4854f0c1e 0x168c15e827f0a9a) (w 0x83c10280490e9a 0x2a4c10c86630246 0x16142cb828f0b2a 0x153e35e80190df2))) (q (q (w 0x17e63c98297151d 0x17e41c0837d0ac1 0x16542cb854f084a 0x83c27e84a51526) (w 0xdc42c28105040a 0x41639680190d7a 0x16fa1b8c1f10329 0x66a252c5e502ca)) (q (w 0x161400c85a30a96 0x474331419b88ee 0x74437c8895061e 0xaf413f8793053e) (w 0x16d4024874d106a 0x2a4c2a384930b3a 0x165c14784490876 0x66c2ca844d0d02)))) (q (q (q (w 0x41423b85850032 0x19446b41058d7a 0x13f6535826a8337 0x15e437388890e75) (w 0x1d0c35e8ac50afa 0x59c48d454f820a 0xbf22fcc0db141e 0x15e4373873b12e6)) (q (w 0x1cd42a386bd0afa 0x6408287430a12 0x9ac0b3873a85fb 0x16ac15e85790cc7) (w 0x1b9c06d85f908ca 0x16c42bd857d0e46 0x141417e82170df2 0x6408287430d7a))) (q (q (w 0x15bc3ec85e485fb 0x15452a82690b7e 0x2acc06d816700b6 0x1c8c373873b057e) (w 0x15ec2be85790df2 0xaf40fa85ab0b62 0x119408287430a0a 0xbf435e85530a9e)) (q (w 0x165217ec0190e5a 0x198a2fcc587084a 0x1b9c331c57901b6 0xbf42bd857d0e46) (w 0xbf635e81050e86 0x1c8c37382bd0cc5 0x16c42bd857d0b56 0x119417e82170df2))))) (q (q (q (q (w 0x64282872d0a9e 0xbf608287430d7a 0x33e06780d90b8d 0x1d0c2a784711589) (w 0x165a082c2fd020a 0x1e4a17ec589052a 0x6c2df454f8396 0x1cec43c8aa88cc7)) (q (w 0x1cd235ec0190b02 0x176c27a85f50a16 0x26dc39d817309e2 0x61c00c85051096) (w 0x1fe62b6815f020a 0x1d0c2bc87610e75 0x10c19b83eb0ff2 0x283c20d841703e2))) (q (q (w 0x1cee35e86e701b6 0x1cec35e8a1f0dcd 0x1af43a786e68e77 0x1cec391857b0e86) (w 0x12ec18f89148d7b 0x1cd43c584de8e77 0xa7c10982ee8ff3 0x20d619f85be9023)) (q (w 0x207241fc4830e85 0x207606d803b0072 0x2aaa42cc4710d79 0xc4c18485b1057a) (w 0x142418c87f89113 0x6fc21285f90052 0x1af408285030386 0x50c26740298032)))) (q (q (q (w 0x16541b183f50bae 0x61c2c2847f0fb2 0x142405686bd020a 0xc940148aa90032) (w 0x41404d8a0b0e6a 0x48444445038da6 0x9c428186f90566 0x1a0436981050092)) (q (w 0x111c2f445038152 0x15642c4876d03ea 0x143452b844f0aa2 0x17142df8613129a) (w 0x1de407a83a5103a 0x2b428186e701b6 0xa41f286bd0142 0x1cb454a80190da6))) (q (q (w 0x4cc3de40298e46 0x282c12d828f0e6a 0x6408282711412 0x140e2f085da888f) (w 0xa840be8a0304d9 0x3c434085ff0192 0x4b404d80c10176 0x4b60828271088e)) (q (w 0xbc446e82a10b99 0x3d400d881d058e 0x4b437380db01e2 0x2a52096c6d30e2e) (w 0x111e22385ff8136 0x1e2a340c4830d79 0x96c3b6828f10c6 0x16c42d582bd04b2)))))))) (q (q (q (q (q (q (q (w 0x3c404d86810e86 0x9d422386e701b6 0x1b4c014812d0df2 0x4140e181bf0a0a) (w 0x1c8c39686bd08ca 0x15f441f40298032 0x16541be8550825b 0x20c450a41bf8a1a)) (q (w 0x11fc23c85a1037e 0x1dd400c86bd0b0a 0x1c8c09686bc8387 0xa7456381a0825b) (w 0x16ac2d886f904ee 0xaf43a1815f00a2 0x1dd40e1826901ea 0x4b4373823b01b6))) (q (q (w 0x14143918029048e 0x1af423281050092 0x27bc17b40298e5a 0x642c186e705b6) (w 0x15ec01440198052 0x5ca00cc0190e86 0x11dc35e40298a06 0x216400c40498032)) (q (w 0x660248743158a 0x12616682c30bd1 0x416291885f0ed5 0x1daa096c5130f25) (w 0xf7c2b241c38b1a 0xbde2b584ea84ef 0xf2a223c3a10f25 0x5bc43743cb8892)))) (q (q (q (w 0x7c40fa84ea8a0b 0x171c1a284188d03 0xa1c17846bd819e 0x10a621485768da7) (w 0x11d2373c0550fb5 0x20ec3604475887e 0x1c5e28985968df3 0x1cfa391c03b0fb5)) (q (w 0x7ac0ba472d8b02 0x23da0bac193032e 0x3ca39ac45908c2 0x10c0c9474380aa) (w 0x1e2e06c80550832 0x1fb23ecc5890b2d 0x7fc18747ed81aa 0x64c52c81948ff3))) (q (q (w 0x10641a980f2907f 0x216606a83e507f6 0x156242fc4e704d5 0xd4c3ed486f8436) (w 0x22261f280d50832 0xe941b187230b8d 0xfdc22784250832 0x216405080ad1112)) (q (w 0xf961f280d50ea2 0x1cfa391c59304a5 0x1c5a3a8c5810afa 0x138c2bb4717853e) (w 0xfce00d83f290b3 0x222600d8023032d 0x240a44ac5db02e9 0x73c0cb48d78b1a))))) (q (q (q (q (w 0x240e169894a91fb 0x8140ca81f30aa9 0x12f625e85768aab 0x246e227843f0c25) (w 0x179231bc2950c6d 0x16524a5c2c10596 0xb450349738ade 0x167c29184bc805b)) (q (w 0x167e0e98196897b 0x236a4bbc4f309ad 0x85c2ac40dd81ba 0xb8600c82e091b7) (w 0x147a0e2c0190389 0x64157451f8032 0x1ede00c87b6855f 0x3aa400c0191001))) (q (q (w 0x6442e40eb8032 0x21a600c886890bb 0x32422c0191089 0x64438400d8032) (w 0x211e00c884690e3 0x42117c019045d 0x6400a40118032 0x8c600c8230802b)) (q (w 0x1e323e5c0190f95 0x6449f478d8032 0x6600c8850927f 0x1a8a428c1d3028d) (w 0x280e35489b78af2 0x642503c1d50a29 0x1624453485190a2 0x21a62d98868914f)))) (q (q (q (w 0x19224dac9b50325 0xb142f44a53801a 0x7cc0f8878894b3 0x2aa62e18916952f) (w 0x165a555c2d10f25 0x16bc3974aad8ade 0x4843c84ab18b62 0x48c51947918566)) (q (w 0x2b0615882e09467 0xc32562c3110626 0x88c116880105c2 0x44529422d958a) (w 0x96a562c01514a7 0x5430f4ac7825e 0xb7c3c64acb801a 0x166a186c313061a))) (q (q (w 0x15bc1264ad5853a 0x2b8627a84dc95af 0x2b8e14882990bd1 0x1662573c2a10cd9) (w 0xcfc20c4ae995ae 0x2bb629085aa95d7 0x2b82575c0e315d5 0x16c41164aef829e)) (q (w 0x2bc602980f4845b 0x2a6a4e5c0d51395 0x12ec50c4af3829e 0x161c2164a198bb6) (w 0x2bd648d83f6885b 0x712565c0111595 0x81c1794af785be 0x7c40b94af9858a)))))) (q (q (q (q (q (w 0x295652a80dd15f7 0x1e4243dc0e110f5 0xb8c57b47918b66 0x6a427c815c95ef) (w 0xc84550415d8342 0x28405685c68353 0x2bf60e482f49543 0xd7a57fc52b0b49)) (q (w 0x152c1774b0186fa 0x165c41880490b4a 0xbba024c585053a 0x1f2a581c5a5153e) (w 0x62417747cb8b66 0x14ae2958552960b 0x512583c5dd0c25 0xdf41ac4b0983a2))) (q (q (w 0x2360468a949617 0xc3442e822301d5 0x2c360548684861b 0x1e5a587c1d51551) (w 0x4741844b1195ee 0x14ae0c4852a9627 0x137426c803310f9 0x1ed628687b48067)) (q (w 0x21f622c84610029 0x29e258aca6b14f1 0x4841864b178072 0x116443e8a529633) (w 0x3d4030865094a7 0x2c161668b049637 0x22b258ec05701e5 0xafc46c48ad804e)))) (q (q (q (w 0x2c7e0f2810c91b3 0x2c86227843f0f25 0x1452261c4c307f5 0x16fc4a54a3b9476) (w 0x2c961ed84b89647 0xfe258cc2731631 0xd0c5434b278b22 0x2ad40a24b29868a)) (q (w 0xafe15f8a58956b 0xd7252cc01d04a5 0xd144214b2b879e 0x2c243ae434581b2) (w 0x13cc26c47f58fea 0x2b262928ac89613 0x402596c1350499 0xfac53744338866))) (q (q (w 0x8b613a822c94df 0x1e7a3e5c1210f95 0x9cc186479f8b5e 0xe0018a54861b) (w 0x2c23cfc2730f3d 0xc7c1fd40b1854a 0x14de561853694ab 0x3d2597c0a90cd9)) (q (w 0xbc0864b31903a 0x2cce16785a8805f 0x94259ac5790d51 0xcdc4984b37847e) (w 0x2ce629d85669263 0x432495c2011255 0x156259dc06d017e 0x71259ec1d30392))))) (q (q (q (q (w 0xc8c2f541f783ee 0x184a2f5c141147a 0x105c38083eb0a16 0x2cfe1c483328a17) (w 0x156a5a0c23d049d 0x36c53885211082 0xa2420c0db13d6 0x7c440e81d104fe)) (q (w 0x1dd41348a4b0d4a 0x27ae06d823b0f06 0x2bf614c8afd04a5 0x38c13480430835) (w 0x2d16030835e9687 0xc525a3c83b0db1 0xcac1bb8011002a 0xe9c3e24b49865e))) (q (q (w 0x1c0620d86970e02 0xca23e2c5bd1129 0xdec1ad48958c02 0x105c0fa87569697) (w 0x105a380c7010d2e 0xfb40cc475787d6 0x126c47489468333 0x171425e49478eca)) (q (w 0x1a761d6869c897b 0x225a156c5070559 0x4fc4c648978476 0x2d3e4e58670969b) (w 0x2d4611a82750615 0x2d4e13a814904ad 0xba60da81b905d1 0x1945aac0a701ed)))) (q (q (q (w 0x2cae0308b2a96af 0x4f609e83230995 0x210a5acc0610fb5 0xcf402c486b90d6) (w 0x210c15e8aec80b3 0x21da576c0db0ab6 0x1a4607086910aea 0x36c57684650835)) (q (w 0x27a603289e895db 0x12725adc09b1271 0x2d761e2844b8896 0x1d225afc2e504f1) (w 0x1a225b0c84b0ada 0xf242254b6392ca 0x112e02d80ce8793 0x1df2461c05b1185))) (q (q (w 0x14ca5b2c5250686 0x137a5b3c5a303ea 0x65c18c85070266 0x864031887f0ab2) (w 0x8662dc860080c7 0x126c24c843d1175 0x16a616e85a8887b 0x2642285c3390a15)) (q (w 0x292443685f503e6 0xd6400f83288c03 0xcf4576486d86ba 0x2ac04f85c690ff) (w 0x126c1aa841a9177 0x15c420784e89323 0x2da601384c6881f 0x7e00e801f099d))))))) (q (q (q (q (q (q (w 0x94c11f80d91505 0x29c12780f115fa 0x296407b4a838536 0xa6e14d80a71506) (w 0x181a52cc33d0fd1 0x1bfc5764a83819e 0x23be477887696d7 0x2942038c05d00e1)) (q (w 0x29045684a5187da 0x98c2774ad1867a 0x168420d4b6d9086 0x2dbe06d855b1086) (w 0x15c02e857115a1 0x2dc606a87db10ee 0x106a146c2df0519 0x20642e242df8a16))) (q (q (w 0x20662f4850b91ea 0x17b25b9c09b0ed1 0x12d22f6c21f0b86 0x30c4464b75823e) (w 0x278e2d989e2911b 0x12923d4c7a907f1 0x141c4cb44a582c2 0x2de61c1851496ef)) (q (w 0x263c1cf85710829 0x1294459826896f7 0x2df611d809f0156 0x171a5bfc8b90dbd) (w 0x2e061b180cb01a2 0x1e5a5c1c7470db9 0x203407b4b8584e6 0x1b241f286ca970f)))) (q (q (q (w 0x2e2e0538ab69713 0x65a5c6c3e50c51 0x4ec032882503d6 0x2e3e18f8942904b) (w 0x2bfa5c3c123170d 0x122c4ee4b9185ba 0x3a6074841c93bb 0xc525c9c7df01e1)) (q (w 0x1dea5cac0e701ca 0x1424548477b854a 0x6c0784b978a1e 0x1174201401b81ea) (w 0x2cb61518b2c9733 0x105a5cdc153103d 0x1794213861504c2 0x240c29481f50f6a))) (q (q (w 0x16143c0874d1096 0x104413342618a1e 0x18542f48241114e 0x184c3078aff13de) (w 0x98423f8425142a 0x98628783850b0a 0x13b2208c43b06c5 0x253c07a80390076)) (q (w 0x240e06089c0914f 0x3d4120803914f5 0x24a4133826b0036 0x248400b492991ba) (w 0x10dc222844d0c52 0x3d434980f69243 0x229c265832306ae 0xf9436e46938976))))) (q (q (q (q (w 0xf9437849c18dbe 0x18e1e88062942b 0x1d225b0c46f16c1 0x136a23cc3eb08f2) (w 0x93c099856f16ee 0x10525bbc29d04a6 0x2c2a5cec3eb084a 0x4bc26c4b0b8702)) (q (w 0x263c19d8358973f 0x2e8e1d287929743 0x148c4f7899d1085 0x2e9615b83f8933b) (w 0x146c41bc12f106d 0x25c407b4ba789b2 0x25a412d497181e2 0x1a8a5d4c12f001e))) (q (q (w 0x1aa25d5c33d0b02 0x16042be864516c2 0x1a64007800b0026 0xce420d4b618b06) (w 0x4c5b0863e975b 0x2e9a5b0c00f0016 0x18c25d3c12f036e 0x4c52f8baf8af6)) (q (w 0x97252fc00f0016 0x15425d8c68912d2 0x1e2416982d90f6a 0x2c00986450a46) (w 0x18c42bf86a9001e 0x1aa4234846f08e6 0x3c005801314be 0x297e4d38b61079a)))) (q (q (q (w 0x1d5618d850d0ea9 0x93a4b6c43b12d9 0x2122c8c56f0b22 0xe4e19883930712) (w 0x146c0f2838d0109 0x79608f839309be 0xa3c14e82a11761 0x1aa21c6c12f001e)) (q (w 0x2a45d243938d8e 0x2ec6228828f16c3 0x4c00780170d2a 0x115c2594bb38016) (w 0xe943d74bb5890e 0x11043da8403073e 0x165c16c82d3086e 0x16144f788790b32))) (q (q (w 0x160c2bd863f0d52 0x191420f828f002e 0x2ecc52f869b0afe 0x1ebe00780130016) (w 0x9bc30f89e90c7d 0xae43d7869904ea 0x4c00581b70382 0x17fc12d41c1801e)) (q (w 0x1ebc34c812f0382 0x7042ff825c8383 0x26c12e41c1825e 0x18fa5d9c12f0573) (w 0x2ecc4b2826f1172 0x70431887af176f 0x2ee600780130016 0x15ec31f82c90d51)))))) (q (q (q (q (q (w 0x24e44f686871536 0x2ee45d9862b025e 0x5c0e086310f5e 0x7060058013001e) (w 0x1ebe22882b71099 0x9ec0cf819d03c9 0x67e2be863e833b 0x3c009800b0e8e)) (q (w 0x1941a541e58726 0x9d404d863f0c3e 0x2eda1a5c25d11da 0x1a3c1c9c1c10566) (w 0x4c007800b03ca 0x4c005839283cb 0x2adc3264393801e 0x26c1c98583033a))) (q (q (w 0x151c5d38b6304ba 0x297c34d812f036e 0x4c00581c1048e 0x6760f2828f001e) (w 0x267c1d08aa705e5 0xa4c192821711b6 0x1ff421f862b053e 0x3c009800b0a12)) (q (w 0x33400f8a7a8727 0x3c407b8af901ae 0x236e284829f0526 0x1a1c46d82710c7d) (w 0x2c009862b0726 0xa3c09782b9001e 0x3c00580130c42 0x26c46d87a08573)))) (q (q (q (w 0x4bc31582b904aa 0x4c0058621051e 0xa3c4b242b9801e 0xa3c09782b90696) (w 0x674007800b0026 0x240a0cec69503ca 0x1a6c0ce81e588be 0x18fa0cec1c114be)) (q (w 0xacc31582b98e8e 0x18a4060825d051e 0x67434c812f07ca 0x704007800b0026) (w 0x9c4466861e8697 0x2ea4159862b0696 0x30412e828f0206 0x1a6409783e50c52))) (q (q (w 0x3c0058013033a 0xa7415c419d8382 0x15f40058013001e 0x2c0ce86490c56) (w 0x1aa20e0c00f0026 0x2c31581c11076 0x18fa0e0c00f0026 0x4c00582b98b02)) (q (w 0x9cc4ce434b801e 0xd2c32284ff067a 0x141c5cf82610c7e 0x218c2cc85970d3e) (w 0x16140e081310a8e 0x3c009800b0d52 0xd2e42d863e84c3 0x3c35483938b02))))) (q (q (q (q (w 0x1a56351800b0026 0x6fc53981f11115 0x1a7e29189ef10f2 0x98415182950d2a) (w 0x67432486a90b0a 0x98600780130016 0x3c19e8aed033d 0x16c434ac00b0026)) (q (w 0x297c34d81c104c2 0xdda0e0c261136e 0x5a130c45d08ae 0x92c432469b9396) (w 0x24544d1857114aa 0x7045d746a3863e 0x236e00780130016 0x192446d89e10d51))) (q (q (w 0x3c009800b033a 0x7043d08630833b 0x3c009800b033a 0x27bc4918878833b) (w 0x236e2c1863e8383 0x27bc481c57f0c89 0x25962278754922b 0x18fa4cec9a90f25)) (q (w 0x17124cfc58305b6 0x101a4dbc0a1015a 0x16144104a5f883e 0x2a6e17c862894e7) (w 0x43a553c06505f5 0x267c48a410f8cd6 0x24562bd862c8cd7 0x117c201466b8cd6)))) (q (q (q (w 0xa8c09f8ad6933f 0x2844201413f9062 0x18a418a8a850842 0xdb4335812707ca) (w 0x10860ce837306ce 0x284615280a71051 0x2d8e21b845f002e 0x2c6431f887f13d5)) (q (w 0x265a58cc61f0b62 0x15bc0998863021e 0x2e9e14e824f04a6 0x218c2cb8133021d) (w 0x27ac15c410f84a6 0xdb433581270c8a 0x1a7c0ce837306ce 0x1614418810f052a))) (q (q (w 0x2e9c47b8b190c5a 0x2d8c204809b018a 0xf943148315048e 0xd9c1b6866b024e) (w 0x43e210819d06e6 0xaf431f827104d9 0x27bc5b780c902be 0x212c207887709de)) (q (w 0x49c2c2833d0a46 0xdcc1b3836d0cd6 0x14ac3c942b9833a 0x114c2208297054e) (w 0x10dc2048969081f 0x1884410850910c6 0xebc15c864515de 0xf9431483150b0a)))))))))) (q (q (q (w 0xd9c1b6866b024e 0x67a15cc19d06e6 0x10dc204809b0ed2 0x49c1f286291042) (w 0xdcc1b3836d0cd6 0x2bbc31082b90c5a 0x5ca0cfc19d062a 0x7c434fc339160e)) (q (w 0x1db4575877904d2 0x15f44c0863f01b6 0x15bc2b5856d0b0e 0x19145778621033e) (w 0xdb43358127062a 0x18b40ce837306ce 0x23da0cfc61f0572 0xcf43488aed0b62))) (q (w 0xae4316819f16e2 0x49c30f810f0c92 0xdcc1b3836d0cd6 0x49c5138421033a) (w 0xdcc1b3836d0cd6 0x10f833a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(4,14362534021),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,633893309312739995191453434013),(13,180229),(15,59380405968901),(16,1026920227353051177),(20,30829748429675369062522886),(22,98967322140813),(23,544753163818933820264635596944),(25,1044961021859758229),(36,1819524076029878325),(38,999917878961823879),(39,999917878961578119),(44,56630687752230),(49,125901665017873),(56,6778568709),(59,6510116881),(60,959372835784401053),(64,62870046285209169761992837),(70,5838888979),(71,6510190600),(73,218256749264900),(88,5704687645),(103,224855966539780),(110,47832917008403),(116,67103352950434545473306758),(117,869298643609600157),(130,572019281995808830),(131,6510329935),(135,80273342496881),(139,51681207427091),(140,125358754791478),(147,981902380337037398),(148,14966317111),(149,59928753053766),(150,32946955232168386857746478),(158,55531914207237),(159,62129185398829),(161,10773132750418941878276),(162,10773348923201055662084),(163,10773348927599370608644),(170,810742502202318980),(171,1026919682631073957),(172,1026915284316102788),(173,1026919682362613892),(174,4888516330822665503396764843049092),(184,17531416839961858464342022),(185,10847144907794660253702),(186,88859811120683203371794438),(194,1035927981531652230),(196,69827176046639),(197,56631157776439),(199,463901000940683272),(204,51682885427219),(205,11073355817),(206,1335409),(212,3320796782121629925382),(217,220455974060076),(221,11208220727),(222,103915929854108),(223,67077793497165),(224,69826572509204),(225,572019281995743291),(226,102266259734690),(230,110016751094943380050378796),(241,131957301805245),(242,1013428127954018461),(251,860289795288826018),(257,6778396717),(264,4362444817),(266,277313379838514095941117673481),(268,178671847522308),(272,4501446957881608257557),(274,8892371076208741654664),(278,77077322904560024413290656),(279,869296994543485073),(280,1085473625552068770),(290,14757656497436332810258),(304,1013431426489106595),(315,77380144857966263972266129),(321,5369282601),(322,69825296998447),(324,1825610005946730888148992617971740),(326,869298094726373530),(333,3689740663647176556573),(341,1031430430090764457),(342,125905088127045),(343,851279847053607069),(347,6174695484),(349,819740898450972726),(351,1819489987813892140),(367,4169419075903608242180),(368,1148524020670759074),(372,139650796011693),(374,454917444138770437),(379,67627347927078),(380,52232507088949),(381,46732801130504),(382,7248240693),(386,27808430148951558582222852),(387,46733808074805),(390,77378373722800370482413725),(394,887298196832829572),(395,69826370871355),(402,6778691661),(408,116561924366468),(409,125358017388676),(410,125358554259588),(418,60480052453383),(421,6715272442052011352151),(422,131957302001868),(423,8191327264457878585478),(433,224306412503116),(435,923326993851793540),(437,14905203422929881440260),(438,932334193106534532),(440,283753167957860360),(441,986377388634980484),(442,77379554490085665703985309),(443,119860593524899),(454,117108927635517),(455,118761551667348),(457,8523053361275547410519),(465,3691323399),(468,38387453479846891496267846),(470,224854020571180),(471,69826572378191),(474,1153061706366836926),(484,62128917159965),(485,6510190609),(489,62128917299217),(497,5369282577),(498,712789),(503,14757800630218742456338),(505,22542538678277),(519,314473646385435436564846452765),(520,1837521980522872908),(521,33853465129440271045066768),(532,441403896880578610),(533,14757823148216879308818),(534,423388948615282714),(537,122608030015634),(540,120960776314901),(542,1837530776884461597),(545,32644391618763516815966236),(547,33551012273072582468943916),(549,1842020079101992969),(570,6107603004),(572,69825901322327),(586,572024229798355023),(594,17531453724441157293981700),(598,55531041947701),(606,21103786620223667493201326541576912900),(608,4021845122763840700453),(609,3726688205987186515988),(614,508962289807294500),(638,4169324482717100138518),(640,391851654649405462),(641,162181857787948),(642,56630687752199),(645,222653050929158),(653,131957301805228),(654,8523669591),(655,77380144857964065150337196),(661,572024230469533743),(667,38085258954455229361668140),(674,1144045712428351662),(679,27203708975711765798461486),(682,4169450593401734242312),(685,47833453936695),(686,77379554481080115716956305),(688,5369266217),(709,69826371084375),(711,59380406452284),(712,67626206666772),(719,490918750682685448),(724,69826371108911),(732,213856219611140),(733,8523276326),(734,216055242866692),(735,218254266122244),(736,8117526740523471880228),(737,213858904293420),(738,222652312633348),(739,224851335888900),(740,486444290798026772),(741,3252501),(742,25389360799403214108672004),(745,3252517),(747,3350821),(748,3186983),(750,3252519),(752,216057927548972),(753,14646976032994075500562),(754,217707194990636),(755,213861052039244),(756,222105241501740),(757,55528894136325),(758,33852062992223840661471248),(760,999917878961684551),(761,3350833),(762,216060075294796),(763,220458121805900),(764,7248535643),(767,1220695),(768,311994743623349231121865490508),(769,3252549),(770,3318085),(773,3252551),(775,222657145061452),(776,3557105669),(777,217709342736460),(778,218259904036963),(779,224307217989731),(780,6107603012),(782,3318109),(783,756685010740740136),(784,1026900988382969956),(788,954843394345042004),(789,864771401797632064),(790,1143994578694602878),(791,1080944183911415920),(792,963850593599782998),(795,3959857188),(799,819735405523927094),(802,1035908187637710950),(803,1008886589873487968),(804,810728206269186100),(806,657604719426961424),(811,7121303500047816253494),(817,1787940598146211846),(820,8523620414),(826,18135842856281024290144260),(832,56631426015279),(837,27204004159657838140555282),(840,56630687834167),(841,31133566475726492988112924),(842,1153061703278977111),(843,572017632124526614),(845,5756041750219114340405),(846,33854018585804027250196524),(847,2069028635076482553190354870657030),(848,9408852906269715120199),(849,62129185660981),(850,32989040254996),(856,1031425481885687956),(862,15089900570890291265540),(867,8523358268),(873,35738154917939),(877,8117526749872474857570),(883,5838807047),(886,69823350874141),(892,1144006670167842856),(895,1035926876180766772),(896,38387527302855832113430532),(897,222657480679500),(898,8855473082259450224692),(899,1144039658134085701),(900,139650191073343),(901,1026938924687958057),(902,98966516015165),(907,67076987822125),(913,490943490231140372),(918,139650258681958),(922,8302030241949530955840),(925,62129320009813),(928,33538326241321),(929,22541464928263),(931,4362567735),(932,56631157776466),(933,5704704053),(934,8523595838),(935,8523595831),(936,12281954406),(937,6383316631413488566420),(938,62128581681229),(939,51683154124822),(940,6510272582),(941,46733271195701),(942,46733271162933),(943,463909248217432086),(944,56631157776406),(945,8523620407),(946,6510329933),(947,6510329947),(948,5838921748),(949,572024230469492798),(950,67624126308374),(951,572008833883758614),(952,51682885394454),(953,34088551882774),(954,47832917008437),(955,8523579452),(956,47834259308599),(957,3691421725),(958,60480052568134),(959,201766424133708),(960,8523726942),(961,30240126828564),(962,405370700942639145),(963,69823350890544),(964,8523726910),(965,391858250309730311),(966,869296994543542434),(967,30240126607365),(968,8892344059559182409885),(969,3320765255823988736044),(970,959370087072440467),(971,7010591510958125162646),(972,56631627382820),(973,69825498669118),(974,46733808001044),(975,9408924951217222000800),(976,14429741110),(977,69825498357789),(978,14832607354),(979,571992890495352870),(980,414377898989232148),(981,33854018585810625662386222),(982,1026939476591673476),(983,46733270949908),(984,8523358256),(985,8523358267),(986,4169455102501000265774),(987,1080991469287342276),(988,117111142907997),(989,32989040255012),(990,62129185456164),(991,12684574828),(992,34088551882790),(993,8523620432),(994,252556090025577527100190015492),(995,8523710556),(996,54431530385428),(997,72846082535910472508784797),(998,1026926273861558336),(999,9445602264932790042685),(1000,1080989267109191734),(1001,7584096348),(1002,4362510384),(1003,51682885550135),(1004,7248248891),(1005,712712),(1006,999917878962077704),(1007,98966516178965),(1008,14026547292),(1009,1044961018638188636),(1010,414377898519330836),(1011,2751643665),(1012,4698177577),(1013,50581897388052),(1014,5838807060),(1015,1237012),(1016,67076383940677),(1017,81919790981188),(1018,88255274563518880117227524),(1019,6510313489),(1020,9445602264933595349041),(1021,50583239663669),(1022,59379802611732),(1023,108312969494662),(1024,869298644079460514),(1025,53332018757692),(1026,1122324),(1027,1080949679992774677),(1028,101167217877140),(1029,46732801359908),(1030,11275468809),(1031,4161200166),(1032,62126769553453),(1033,963849490866184201),(1034,3691053063),(1035,1220630),(1036,2140029502324369145862),(1037,30240126844950),(1038,47832446869511),(1039,1044961021926867077),(1041,3556835333),(1042,55528894357545),(1043,6174507059),(1044,50581561843732),(1045,120960574849045),(1046,8117526766908999114802),(1047,55528894308390),(1048,67077793030189),(1049,864776894657568821),(1050,1787976885586771972),(1051,127558718431395),(1052,4362469405),(1053,8523538497),(1054,69824693108765),(1055,88255274414892394825711620),(1056,8560329651539981877303),(1057,495452589698629654),(1058,633883637795502616463772221585),(1059,633902376256405123706014400657),(1060,7583875089),(1061,572024230469492830),(1062,46734747344916),(1063,56631627227183),(1064,722989929860829607499663720452),(1065,846777897162416149),(1066,38387490413869084560539692),(1067,6789226047682825166935),(1068,4501505510174121058354),(1069,8523538487),(1070,633883637574137181230851162269),(1071,4095641094161963606038),(1072,77380144799408473029337248),(1073,67077793423420),(1074,62129185521700),(1075,7583858705),(1076,72846082535909922618753184),(1077,633902376145341804362129260566),(1078,11953940565911384195142),(1079,508966136890007569),(1080,633883637721715641268445642897),(1081,8523538494),(1082,50583239688245),(1083,56630687973398),(1084,69826572509278),(1085,69824827531319),(1086,1013431426018943123),(1087,1153061699252314167),(1088,9445602261633180622909),(1089,6510329885),(1090,4362526749),(1091,62129655119889),(1092,26391030702085),(1093,60480052453414),(1094,1031441425005715589),(1095,9445818464105330507885),(1096,66497856797758229383905413),(1097,56631627399206),(1098,14315123807345938309124),(1099,454896551404675113),(1100,532539),(1101,508962287257034793),(1102,59380406648868),(1103,3136320334185749331972),(1104,62128917086216),(1105,5704491016),(1106,62128917282893),(1107,56631627628551),(1108,828761844017234005),(1109,7121262956098378498064),(1110,3136216737647807332357),(1111,31131979875570177766735876),(1112,7674638256168252833814),(1113,218256749289476),(1114,8523620444),(1115,4161200178),(1116,450580),(1117,224853684822022),(1118,64079746868077093224218708),(1119,117111142457365),(1120,6174507067),(1121,2751700997),(1122,6510313563),(1123,8523620381),(1124,6174498845),(1125,69826572197929),(1126,62126769537065),(1127,69826370846779),(1128,7121280982050014674960),(1129,5704491030),(1130,1144000075715485751),(1131,8523595835),(1132,27203708975713965157310508),(1133,968354193227153462),(1134,4161200147),(1135,6510313551),(1136,696339),(1137,6778658893),(1138,6510305365),(1139,6510215247),(1140,69825498669085),(1141,1819489987478298665),(1142,869298094457921700),(1143,463918594536169494),(1144,62128917225549),(1145,450568),(1146,222653050953734),(1148,382837857251065897),(1149,69822679752751),(1150,490917101146767368),(1151,29319771904421380357472300),(1152,1144034165945630846),(1153,968354193227153510),(1154,8523620411),(1155,65543),(1156,26642915369),(1157,9371972879435973804068),(1158,69826572492860),(1159,120960776314935),(1160,335894),(1161,572019282331623504),(1162,968354193227153534),(1163,117268165960611931365933084),(1164,33852284393686771224117264),(1165,217709544120398),(1166,869298094457921684),(1167,52231164887063),(1168,59244043540070734152605789),(1169,6375858196),(1170,972895727079120967),(1171,450601),(1172,292768064330891286),(1173,69823350825001),(1174,9371815281487770419216),(1175,56631425687559),(1176,13356277768),(1177,6174548027),(1178,59380540940324),(1179,56631426277455),(1180,335892),(1181,3691397158),(1182,2271751207637107473949635981131780),(1183,981897982156251301),(1184,77380661380308928101482672),(1185,59380540940356),(1186,2751774756),(1187,1783495277937410077),(1188,2324537473809313357832),(1189,217707664891948),(1190,5704917069),(1191,56631627014151),(1192,69827176439887),(1193,33853944789827131569438764),(1194,25389988096791959916683270),(1195,314473646348505921820237144142),(1196,33853944789827131770781740),(1197,8523358261),(1198,6375858184),(1199,62129185620016),(1200,14831853662),(1201,6510329873),(1202,7583998029),(1203,14462706768234515324934),(1204,959366236432547868),(1205,77380144655277889709932689),(1206,7248552027),(1207,4362469421),(1208,26642669588),(1209,7248511027),(1210,53331683303495),(1211,1085497268072390852),(1212,5704925213),(1213,6107602973),(1214,35737819275286),(1215,56631627358255),(1216,6778798157),(1217,4362526770),(1218,130307430326404),(1219,794703),(1220,12027736550504988786756),(1221,56631426293839),(1222,255033179546539802133392408580),(1223,56631426162767),(1224,436900846740094985),(1225,88255311515560969450618884),(1226,4362526758),(1227,67077457584181),(1228,6510313559),(1229,69823350931511),(1230,279805582334318223027320766508),(1231,1013428677709955229),(1232,508962287794004021),(1233,62129185660988),(1234,55531042029576),(1235,7584096350),(1236,62129319985231),(1237,8523751521),(1238,53332488675408),(1239,12684615772),(1240,6678478045741919027240),(1241,7859128219301800099880),(1242,57430765657755208846180360),(1243,222656809050118),(1244,3468393257657849970692),(1245,161084493905996),(1246,56630687957000),(1247,1144006670839177256),(1248,117661972742198),(1249,6778740821),(1250,6174548013),(1251,52232909922324),(1252,16040583295),(1253,5838905373),(1254,549493036112338997),(1255,9445881516150320775343),(1256,6510272541),(1257,77077913344508114605703313),(1258,9445881514501254799550),(1259,9445881516150522241214),(1260,12818243634),(1261,3557179421),(1262,77379554463065167384281233),(1263,4161200181),(1264,8523276341),(1265,72846082666534654589804701),(1266,8191327264457945694343),(1267,180241),(1268,5838921769),(1269,3763527634444456624148),(1270,4362584093),(1271,69826572509246),(1272,69826572509239),(1273,2751627281),(1274,46731995881489),(1275,77380661308244735987212496),(1276,35738289086512),(1277,62129789476881),(1278,35737685082148),(1279,128108541542441),(1280,77380661380308926557970608),(1281,10939777126),(1282,13503584177088541343783),(1283,13429734148748914294845),(1284,846777347407683732),(1285,1031424932129874068),(1286,4362584117),(1287,423386197419933718),(1288,6174449693),(1289,1837528577726980174),(1290,117660629770304),(1291,887308094182588581),(1292,118478530806414892184436742),(1293,67077793226822),(1294,1842018980395655174),(1295,51682885484599),(1296,67076383744045),(1297,8523538514),(1298,50581092057133),(1299,712745),(1300,30527516988283608685920260),(1301,8781695141206916644998),(1302,9445746396616225054880),(1303,14026547294),(1304,14966988897),(1305,77380144799411771631214737),(1306,1013428127953821844),(1307,1013428677709635732),(1308,454893802491289620),(1309,33853944789819433645621292),(1310,454892702778163205),(1311,56627600588807),(1312,6912925715),(1313,33539064520742),(1314,8597155632979373236372),(1315,60480052543575),(1316,60480052568151),(1317,47832446959624),(1318,54432000286740),(1319,10846928735012546469897),(1320,6308945939),(1321,68010231742057156204273716),(1322,55531042127892),(1323,67075914219597),(1324,56630687858729),(1325,51682885427238),(1326,139652338819167),(1327,1013428127954141332),(1328,62129320009764),(1329,963856088674582614),(1330,10773132750418941878293),(1331,34156176177170196241481734),(1332,77380144799411770892746909),(1333,62127776063527),(1334,8523726935),(1335,745559),(1336,572017629976780822),(1337,69826572492892),(1338,267425577478554614063253798956),(1339,1080990362929848399),(1340,30829305680793252013326340),(1341,2140029502323630850052),(1342,14905212431228647825414),(1343,454899299512557576),(1344,277332120254906584634660798468),(1345,178676478173188),(1346,1008926177124515936),(1347,3320765255821304053764),(1348,53332153065540),(1349,77378373754336014173970577),(1350,495452587550883862),(1351,29017651170518961356374044),(1352,247606143699950350403966746630),(1353,572024230469533775),(1354,712724),(1355,8523210791),(1356,218254601764868),(1357,64078455492399793659437109),(1358,1783478785128718412),(1359,13503521126143398363185),(1360,224855832305670),(1361,69825498636350),(1362,55531914371117),(1363,46732801286166),(1364,19345063877848428137775132),(1365,27203708975712865108738092),(1366,7248248883),(1367,454892702644117512),(1368,1157565304919687264),(1369,463901001410486280),(1370,30225285519868054475153412),(1371,163857),(1372,3221561380),(1373,56629010030633),(1374,5704687657),(1375,7248502869),(1376,9408708777335999340706),(1377,201764276387884),(1378,981897982156111924),(1379,101167217795220),(1380,34156250045217882449068076),(1381,981897982156013608),(1382,508963389520125993),(1383,8523710524),(1384,31133455808758005400387588),(1385,314470321470447075264389660716),(1386,59379802447925),(1387,67623992074276),(1388,572010484829044791),(1389,27203708975707365268570116),(1390,450577),(1391,3394583758416468148230),(1392,1040457421158686884),(1393,1819489987679658030),(1394,3691151379),(1395,756690503667785768),(1396,50581561843748),(1397,47834259185671),(1398,9445881440274957778999),(1400,1476534279),(1401,1031427681043259561),(1402,1783472187186462788),(1403,869299743725289634),(1404,62126769496111),(1405,10847144917140509089798),(1406,35737685041172),(1407,572024230469156911),(1408,51132458631176),(1409,7423676388582859890083266424193084),(1410,572024227247915055),(1412,1085497268072390820),(1413,6241755206),(1414,1144000075715485717),(1415,32945590042491546430193692),(1416,477900472504155614534926876822),(1417,58337681405931764137042065),(1418,279805279438555332391464910852),(1419,30829305680793252013350916),(1421,98965710602262),(1422,1476558855),(1423,72544293924463971663061140),(1424,3431477246563149266988),(1425,2398360480549229871108),(1426,77380144799410672119685280),(1427,553989488914178068),(1428,31133160660864922755940356),(1429,6510133265),(1430,29140413947945),(1431,756690505009790997),(1432,47832446976007),(1433,69826371108929),(1434,15503483006),(1435,29139474219027),(1436,77380144830941916288123055),(1437,66498779238544706290983045),(1438,62127776047141),(1439,125358352932996),(1440,32989308690452),(1441,423386197420032007),(1442,5369266193),(1443,864791192536801334),(1444,1031444175731146949),(1445,44535388880904),(1446,17115859112718429925053224698771554308),(1447,819740899927310389),(1448,77380144655278989490167977),(1449,869298094323638441),(1450,3557007368),(1451,3557105693),(1452,712721),(1453,1220649),(1454,6510190621),(1455,9408708777335730897064),(1456,50583239622685),(1458,508963389520404559),(1459,906210496653181138927253831743),(1460,486444291670188037),(1461,633902377621428111828247306292),(1462,4058747614811174461495),(1463,572013783363928119),(1465,9999933495),(1466,77379554490089513994657937),(1467,8560320682272401825812),(1468,13429734148748914237484),(1469,463918595811434566),(1470,119988027666791615414214677),(1471,117659958689812),(1472,405366852517289988),(1473,954863182198349884),(1474,7121298996998146695318),(1475,1013416030306050068),(1476,117661972725812),(1477,3557007377),(1478,954843394345042007),(1479,59380540940373),(1480,69827176570927),(1481,98966516178966),(1482,7932987261437885997188),(1483,279807394320928447888084844550),(1484,1013428677710028996),(1485,1044961021927006341),(1486,51133398310982),(1487,129757943210147),(1488,56631426146372),(1489,28715308972093318854197292),(1490,50583239622676),(1493,100616253399111),(1494,51682885623830),(1496,12684271645),(1498,77379554476576516559511712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67e1f585f90829 0x3da15cc56d0831 0x165a20ac0f512aa 0x10861d687b5054e) (w 0x15762d983df0ab9 0xa9c106859f0b2d 0x2a4c2078862841b 0x103e28485850f8e)) (q (w 0x17322cfc09f0b79 0x220a335c0dd0eea 0x15c568482194ba 0x112424e48f780ba) (w 0x29142034955878a 0x10dc14e8ae8948b 0x89e11380ea95a3 0x27f2577c46d0835))) (q (q (w 0x29c3c14b078476 0x1d143de87389633 0x2d245cc890096c7 0x1b025b8c48b090e) (w 0x26c0a78b999272 0x2e6604d8b98974f 0x1e0c5d4c5830dd5 0x1b5c04d8133175f)) (q (w 0x27c36b4ba7974e 0x1b04309814f0b7e 0x19402b83c508d6 0x3d400d849d0932) (w 0x324202843701e2 0x1b025d9c71b174e 0x3d45dbc14f00ca 0x117c3428b190dae)))) (q (q (q (w 0x2eca58cc4050266 0x2c64398843711be 0x3243548b950dd6 0x2e9c2038035080a) (w 0x24b42db48df8e36 0x158e2a385630abe 0xede1db83b90839 0x16de1ac8925092d)) (q (w 0xd3c039804f0105 0x10bc0da822b03f6 0xedc49f854508b6 0xeec1e687450ac6) (w 0x124c03b86670b6e 0x10dc26a8319071e 0xd446f857f148a 0x1c6c5d38407080a))) (q (q (w 0xd6c5db86d68107 0x160c19b86eb0ef6 0x2dc422f841d0d0a 0xc6446f80830e62) (w 0x2e9c38d8407080a 0x6d6032818e8107 0x1dcc13481f11319 0x27c14a82a303f7)) (q (w 0x8ec3c187bb01da 0x174360814f0dae 0x8ae39f813300ca 0x18d4309851512d9) (w 0x27c05582a30b7e 0x1b021a7c7830f76 0xd3c36b814f031e 0xd6c1de83c50682))))) (q (q (q (q (w 0x1bac11588a106be 0xc6425f81330b06 0x107c398857f0e7e 0x1b020c7c71b0106) (w 0x5844a2422b9572 0x24743c986c10dd6 0x1b5c37e839f029e 0xa841538499093a)) (q (w 0xa3c09982a516ba 0x72c0478792869f 0x1940c98ab903d6 0x16fc02b890689ab) (w 0x12741e286130a8b 0x94404f80ab0736 0x1354360814f0dae 0x1a1422d89010736))) (q (q (w 0x166c2c38589069e 0x4cc283859512e6 0x63c5d38409086e 0x1c6c041841f0e62) (w 0x15c01f80f4869f 0x63c1a784d688b7 0xd3c1ca84d6869f 0x1c6c0c78ba70812)) (q (w 0x13e43e98744831f 0x1cfc37581b50d82 0x1cc4099857f0b06 0x102421b8083083e) (w 0x2e9c38d818f09a6 0x32448886c08107 0xd3e2328960831f 0x1cfa1cac02102b5)))) (q (q (q (w 0x10341ca44d38f32 0x24621cac0830d82 0x209428482950fee 0x2b4444e8ae91572) (w 0x55c0e38409086e 0xd4018870b0dae 0x1b0439c8133072a 0x101a0abc71b0106)) (q (w 0x27921cac41f0062 0x2ec480862d0916 0x100c203845d08ae 0x56e20f839502b6) (w 0x56c01a8b990f59 0x63c0ab8731083e 0x101201ac0830e36 0x15fc39f415788ae))) (q (q (w 0xc6409984cb0976 0x1ce20adc0830e72 0x29843a2418f89a6 0x134e04d8bae872b) (w 0x5b60b68681101d 0xc8c0b680930bc9 0x15fc39f84bb0996 0x160c46485130dd6)) (q (w 0x30421b8685113a 0x26c26986d70806 0x1ce438d815b0266 0x1c6c0ad84070106) (w 0x5b622e8b248127 0x1c242b98aa51251 0x1bac4c180d30e8e 0x7540e782f489a7)))))) (q (q (q (q (q (w 0x20c269873889ab 0x15c40a44d38b06 0xd5c3dc849c8ac7 0xb442f045b78996) (w 0x9a40f88afb0bb6 0x26c2db85730976 0x158c0c380f101ea 0x1cc4099873901a6)) (q (w 0x24c2c186eb083e 0x20c38d803502b6 0x160c06986ea8c6b 0x15cc04d85b68e13) (w 0x1c2413380f101ea 0x107c39881330c6a 0x20c0ad87390126 0x18d62c186eb0e36))) (q (q (w 0x1a1413a82b31625 0x29e404f809d0dae 0x8cc1338269057a 0x16dc33385730976) (w 0x3c407a809b00c2 0x34c2b181870036 0x1cc40998635035a 0x56c39c8093083e)) (q (w 0x1bac38d8083006a 0xd626986fd0b06 0x20e3ca817d0c59 0x1cfc25d88f701e9) (w 0x61c0a787390b02 0x1b02049c0c904be 0x1c9c049815b944e 0x26643984093806a)))) (q (q (q (w 0x25404c8108835b 0x29c15282528133 0x117c01784088213 0xc2411982350b6a) (w 0xbe1398af7061a 0x199c1e58b290eb1 0xbc090811d0e62 0x1aa40aa85810e7e)) (q (w 0x29bc09981090d0a 0xe7430944d38dae 0xf2c3ac85bf0936 0x1cc4333805314ba) (w 0x29bc090811d01ea 0x10c408040538e4e 0x14c3a98099021a 0x32426981b903ba))) (q (q (w 0x4cc39381090d0a 0x1fbc055809f0136 0x165a004c0090dae 0x1af41d28ae91426) (w 0x8fc3b880ab0832 0x934129856f0aea 0x2414785810e7e 0x4cc06480930dae)) (q (w 0x2638d80350e4e 0x354238899101e9 0x1aa43e5873100a7 0x199a049c2730e4e) (w 0xc3408e8a5d07a6 0x1d1435484930b6a 0x4340ee802e8133 0x52c1ca8738805f))))) (q (q (q (q (w 0x5f4136875115ee 0xbc01880b90c5a 0x264398845f0242 0x42434286a90126) (w 0xbe13981330dae 0xbc0ed8b1101d5 0x42434286a904e6 0x22fa017c1330dae)) (q (w 0x76c5748253142e 0xc609986d7051e 0x47433380d50fcd 0x10dc22f81ac8127) (w 0x4243428093021a 0x26c3f640938266 0x1b0401680310126 0xb639386d7005e))) (q (q (w 0x20a017c15b0e4d 0x2bdc3cb826d1002 0x9bc0178149029a 0x1c6c3548009005a) (w 0x205c12c4009806a 0x1bac01a872701b6 0x14d2016c2750012 0xd4c523841b0756)) (q (w 0x18ec39f818f0976 0x14440e85bd044a 0x3c407a801b013a 0x7a439c80db0266) (w 0x2d8c2a380350e4e 0xacc342828f04ea 0x53c01686a91002 0xb609980090dd6)))) (q (q (q (w 0x29e2017ca2b0acd 0xa544c680319662 0x7c404f80ab0546 0x1dd413487830f76) (w 0x61c01686d70476 0xd439380db0266 0x1292016c0090dd6 0x27a43604083852a)) (q (w 0x1c9c00486eb005a 0x143c2cd4009806a 0x27a4393402d854e 0x164c3a34093806a) (w 0x15ac0a7890a8133 0x4cc3dd85970dae 0x13242b989828173 0xa7436b814f0e72))) (q (q (w 0x1b0409980990172 0x1ce40a786d68133 0x2e6099889d15aa 0x10c1a985cd1495) (w 0x36c2ad80dd04d6 0x176c520800282b7 0xafc2f085630b8a 0x56e191815b058a)) (q (w 0x2bac162850315f5 0x15cc2b8826704d2 0x1ce40c784cb09c2 0x56e150815a831f) (w 0x161c3b6833911b1 0x56c15b85990832 0x1ce42898511031e 0x36c0998247029e))))))) (q (q (q (q (q (q (w 0x1b0404c80b91266 0x1c9c00486fd0126 0x1bf458386d7006a 0x1702049c1330012) (w 0xa3c2cc84370ae6 0x15bc36b85ff1412 0x87a04cc1330e4e 0x17142f780d915e2)) (q (w 0xbc40f685e90bc2 0x94c05580b985ea 0x26414e823f047a 0x1bf439381330d82) (w 0x56e51387268133 0x14242898099006a 0x1bac00480350e36 0x2342e240998126))) (q (q (w 0xbcc14381f10bd2 0x1e2c0cb819100b6 0x1b4a0c7c5750266 0x145431985c30526) (w 0x6b604c80090dfa 0x6b41c1837f0ac1 0x1c9c0c782170402 0x135400486fd006a)) (q (w 0x1dc20d6c0090dfa 0x17a42e280d90e06 0x135417a82f103da 0x94c57480ab070a) (w 0x1b5c14e823f047a 0x1ce40d686c1029e 0xd439381330132 0x178a04cc0090dfa)))) (q (q (q (w 0x63c10085e5011a 0x1a140608a090d82 0xa7c14982a10dae 0x2642cb8997051e) (w 0xd4393871b0ade 0x24c37580090dfa 0x304504822a811b 0x1bac14782a10d0a)) (q (w 0x2344fe86d70126 0x1c6c00486fd0266 0x26600486fd05ea 0x12ec34988f71379) (w 0x53c2c087390e7e 0x1b5c04986eb0d82 0x1bf4099808d13fa 0x63e01a87270012))) (q (q (w 0x116c20a8a590e59 0x27f40c780650326 0x2437e8133011a 0x24c37580350e4e) (w 0x80c05c40938206 0x53c39c8b630a8e 0x23aa05cc133030e 0x2e4360805511ea)) (q (w 0x226454a801b013a 0x1a1415080d50fb6 0x27f436b80990126 0x4cc00486fd011a) (w 0xca2004c0350e4e 0x8d40d1403586f6 0x252c179408d84ea 0x11144a6849c8127))))) (q (q (q (q (w 0x145c27c85688133 0xd941b784628173 0xecc1c58ac4831f 0x115c56241ad885e) (w 0xf741ec8ac483b7 0x8965508ab6843f 0x2b12115c11d12d5 0x12ca143c3d707b6)) (q (w 0xdbe4308a6914a6 0x12cc25c8487050d 0x1ed422a85948707 0x189c16e82d50842) (w 0x16141cac3630bee 0x10560b385ba8767 0xe0c430816d03b5 0xd041ad41db883e))) (q (q (w 0x10662c186c28707 0x1aac368805f1566 0x3ac187405f83fe 0x118e12084a48863) (w 0x132e16982d91551 0x3ac15a853b0a3d 0x140e107855889a7 0x21c22dbc5210f01)) (q (w 0x1b5a113c85d044e 0xf9436585c18af6 0x1e2408987808bc7 0x17be14287928227) (w 0x1742ffc0570b7d 0x18d621b87e08c4f 0x26b436646938d9a 0x1f743ed86ca8da7)))) (q (q (q (w 0xec41ec865100c2 0xec634984a7035a 0x1b241f2857f0d95 0x1a4c1d88ac508ae) (w 0x129413443b18716 0x1e22349c57507d2 0x1e22381c2db0e0a 0xcec0d4470985b6)) (q (w 0xff41ae83e90682 0x1b243ef806107f2 0x76c1b786510846 0x129c25583df050e) (w 0xeec31a86cd0952 0xec436881ad086e 0xaf418786c4835b 0x1ddc4f7828f0e1a))) (q (q (w 0x155c0ff857b0dae 0x1d54464802d1592 0x115c22c86c90cde 0x1b5421b83bb0846) (w 0x12a41d886d1035a 0x1fe436241db8956 0xa3c4fd8557057a 0x1b5c3bb870513de)) (q (w 0x76c10f86510af6 0x10dc1dd84a90956 0xec436881ad0daa 0xdbe16484ca83b7) (w 0x244c4f786c303aa 0x15ec36b85830eee 0x76c1f0818f0206 0x1b541c584370776)))))) (q (q (q (q (q (w 0x63e1d886d1035a 0x87c32886ff07c5 0xf9436483bb08ae 0x1b4c1d8818f0d96) (w 0x63c36584370776 0x6b616485a4831f 0x2cca0edc60310d9 0x1d8c361421f88ee)) (q (w 0xec60698b928717 0xf8621b88b50d99 0xfea1f1c2391515 0x51e0a383210046) (w 0x1ca253cb670b4d 0x216c361407383c2 0x12dc0c784b283c3 0xc1605683048953))) (q (q (w 0x251a255c46b150d 0x17ba265c4770b7e 0xbc40e588d70f36 0x17be23b82cf05e6) (w 0x16143c08859068d 0x9142e3802506b6 0x3d4550808907de 0x182c2fb836301ee)) (q (w 0x9cc0ae42458c26 0x14403286ab02fa 0x1e4c36181c7048a 0x1b543a682dd05b6) (w 0x10ec46b8037000e 0x17bc362823908ee 0x12641e686d5077a 0x11dc4b186510eca)))) (q (q (q (w 0x9da003c40d0f86 0x12a20aec2390b66 0x2b12122c48d0b62 0xd3c366848b08ba) (w 0x7442674277885e 0x9de13b8404869f 0x1e221f0c3e10809 0xd6416d837f10aa)) (q (w 0x10742c183370d86 0x23d40f985e887df 0x158c07885bb0f12 0x3245ca86c305b6) (w 0x297c18c832f07de 0x169213bc2770d12 0x144442a87930d02 0x161413b86cf0976))) (q (q (w 0x159411a805e84ef 0x1c140ae85b30ca2 0x9dc23e87810a42 0xa9c36287c70a0e) (w 0x19bc3bb870d052e 0x2b142bf86d10736 0x10dc0c7845f08ae 0x17e1c7840507c2)) (q (w 0x3c40c7c0d30831 0x17e02f809b04ef 0xbca1c7c5ff0c25 0xb24494899b0396) (w 0xeec03a808087c3 0x1c3e181150c92 0x21c337805108ee 0x15c1f885cd0116))))) (q (q (q (q (w 0x279c328801b01ea 0x9dc02f841f0d9a 0x11dc1678116800f 0x1734003811d0d8a) (w 0x15c00d83f10cde 0x9dc4f3865101ea 0x1e02f841f0d9a 0x15c003809d0995)) (q (w 0x1b3413b801b01ea 0x1e0c7805f083e 0x189c07a405f8b82 0xbcc0e589288103) (w 0x21e16380d305e2 0x184a045c11f0961 0x229c53d4117930e 0x17220c7c4bb109e))) (q (q (w 0x167a13bc31f0a12 0x11431443ef8156 0x2dea015c0950056 0x75c0fb4095873a) (w 0x1e3c41141d78516 0xa2e40680f283ef 0x1b2c20cc0a70cf1 0x12a60538b1a885f)) (q (w 0x12c606580d11645 0xbc417a80f50416 0x133e0658a988997 0x1c6a2cfc3e50c61) (w 0x207c18a45c987ca 0x43c31745ef89ba 0x54e2f781530bef 0x1ad20cec19d0d4d)))) (q (q (q (w 0xf9439245ef9272 0x20040a888ec8bff 0x2cbc3d7415195ee 0x18be1508ba48c17) (w 0x17da31ac45116c1 0x1ad205bc0b7017a 0x1a9e359864987ca 0x1eaa367cb4909ad)) (q (w 0x7bc2a583ab084a 0xe1417785a70b4a 0xa743bb8585132e 0x115c22e8aca8da7) (w 0x1c2e13f8b0e8e0b 0x1dfa386c12313b9 0x1ddc2cb8b03070a 0x16142cc84250b0a))) (q (q (w 0x1d1e3c4874d0756 0x1a1c13a8817158d 0x34c3b98abb0d12 0x1a3415e859d1406) (w 0xbc2344c2e505c2 0x28143be4753871a 0xf7c5ba47559126 0x1dfe08f89d28ee7)) (q (w 0x9ac00d80430cd5 0x19ae06d855b0ed2 0x126424d843b11fd 0x2bec134478b8eca) (w 0xfa452a479784ce 0x17442ea85b9136e 0x24a3d6c05700ba 0x15fc36840939212)))))))) (q (q (q (q (q (q (q (w 0xc1618283fc8f5f 0x1ee654f88fb1585 0x165a3eec83b0d95 0xbbe14f82ef039e) (w 0x2c2c3e3837f0255 0x1d340fa87808257 0x1f861718b848fbf 0x55a3f7c2b116a5)) (q (w 0xb8c0a84157883e 0x1fde19c8aee82a3 0x23da3fcc09f166d 0x194265481580ca) (w 0x8d413981a28997 0x3ac07f828c902f 0x207e00685f6851b 0xa8c56781d30f75))) (q (q (w 0x108422a87c6909f 0x188c1b185850f6a 0x10942cc44218bce 0x35c55046238b0e) (w 0x2b9242ec0f701ea 0x17402b85c71542 0x2854377485d90ba 0xa0413f826690e3)) (q (w 0x16c05680f291b3 0x23de2c186e491bf 0x1e0247dc6270bc9 0x1e0247fc3a5074e) (w 0xa221d0c3a1073e 0x165446c81d50a1a 0x7d427742898b32 0xd41ad490183e2)))) (q (q (q (w 0x2204127403586ba 0xe0a440c23b04ce 0x2e84309889f0c4e 0xd2483c3e707d2) (w 0x59c3af42198432 0xaac3c681a29217 0xaae27c8275029e 0x60c278804b03f9)) (q (w 0x16bc4a0404b89e6 0x171c54e843c8307 0xff20fec5cd0b7e 0xb6c3b7443d95be) (w 0x173647a8ae489e3 0x22da1f0c0d307c1 0x113c209476f85b6 0x21741b1478d887e))) (q (q (w 0x3c422580f690bb 0x244e105896e8897 0x24662898aa5159d 0xd723acc33d0eb1) (w 0x18f42fa86271696 0x291a492c5350c76 0x15ac2c3850d1592 0x252a496c5990b36)) (q (w 0x2d7c423493f9212 0x67c5434941861e 0xc74471835e928b 0x251e06a841a91c7) (w 0x17a2196c32d0815 0x145455f4961936e 0x16624b5c63906c6 0x1c2e2c287c70e16))))) (q (q (q (q (w 0x264a4b6c4451169 0x295402e87ad0ae2 0x113424e47ad81ee 0x17924b9c3cd12df) (w 0x34455049918402 0x184c31380f701ea 0x26447288e106c6 0x1c3ee4099930e)) (q (w 0x7ac0f784ee8fbb 0x26b648082f31337 0x112424b837f0b29 0x126423b85e2892f) (w 0x1b5a2f1c6c9088a 0x1604368857d0a3a 0x1e124dec5830d96 0x21e40df847d090a))) (q (q (w 0xe2e4de838a93bb 0x2e222f1c5e30d99 0x143c28145c18b82 0x279623886ca8a07) (w 0x27943eb85790dfd 0x1b2c36b89bd0d86 0xe2c36685e300be 0x13dc0c1405f8d9a)) (q (w 0x216c3654183846a 0x178e3ee86c48717 0x1b241f287af0d95 0xbb40a346cd8bc6) (w 0x170c2f285d11166 0x8042b985750482 0x2acc3d3826b0392 0x1943668167036a)))) (q (q (q (w 0x178c36486c30592 0x51e4de86c50d56 0x51c176c5790dad 0x1b0c0b38994828f) (w 0x1aac0a386d1137a 0x11c0c241478d8a 0x1b0c34886d0830b 0x1b142bd89bd0d96)) (q (w 0x1ecc2b189608bc7 0xb242c282ef156e 0x1e1c3d985ec8d57 0x1e2417785310d56) (w 0x51c0c385470b0a 0x1b0c36482c90da2 0x1b5c4de86c5000e 0x217c2ad45ed8bc6))) (q (q (w 0x1b0c36580db0f12 0x1b5c16485ed137a 0x1b1436186d10bc6 0x1ee43c345e3937a) (w 0x10fc3d545ed8756 0x17b40d88933089e 0x1e24177874d0756 0x210436580070d92)) (q (w 0x151c36182c90b0a 0x13dc27089bd0d8a 0x178c17681470bc6 0x26f45b586c2828f) (w 0x1741af41b18da2 0x3c4254866e8593 0x91406981210246 0x26f4361805f083e)))))) (q (q (q (q (q (w 0x16cc0d842458dae 0x1b2c2bc805f028e 0x170436b8147048a 0x51c4f183b0848b) (w 0x4a44de86c300be 0x26f436180070d92 0x26f4361838b048a 0xc6c42e4129848a)) (q (w 0xe2a0a3c9bd0d86 0x51c3648007800e 0x1841af835d11fe 0xf7c14386510846) (w 0x1b0c02f81290776 0x2e2094c245137a 0x5bc3d540b987b6 0x11f41fb831b0352))) (q (q (w 0x16940f98575090a 0x16ec46e88b70b4e 0x151c06982db0eda 0x10dc12289bd0d86) (w 0x2c72094c6c90252 0xa1e21e814781ae 0x1b0c12280070251 0x117c0454007937a)) (q (w 0x20745948a788117 0x106c537819905ae 0x4a607a801b141e 0x24a20d8c5790361) (w 0x1b0c06d82c71022 0x1b2c00386d5137a 0x165c0e58552848b 0x1b142d881b085db)))) (q (q (q (w 0x1b5c02f86cb048a 0x78202fc6d70af6 0x15fc365805f137a 0x1c4de86c30e06) (w 0x23642f2400780be 0x17e46e862701da 0x1d9424d81cb088d 0x87c142879b11ae)) (q (w 0x6c616782f30d8e 0x2aca0f0cabb0e41 0x87e0ff82391026 0x78211cc801000d) (w 0x78636f86b50af2 0x1a92122c3810fe1 0x20040758007085e 0x49a075c28f0d32))) (q (q (w 0x2a32142c489091e 0x107c5da438b82ce 0x1e4c57f89528763 0x10be3a685a50756) (w 0x111e3c9820712a5 0xcb2254c2d7162d 0x90c231432d88ba 0x134e17f84d288c7)) (q (w 0x23022e0c9e10e89 0x117c25945e3852a 0x8ec0fd45ed8242 0x194602888f283f7) (w 0x276c152844d104d 0x1aae13780068cdf 0x1962361cb2107f1 0xf9406a86b30fce))))) (q (q (q (q (w 0x19e44fa865a8cb3 0x1f92362c70f0d6a 0x172439346c9815e 0x19e41f286768d97) (w 0x11c022826c8d9b 0x1c841f28714808b 0x1ad43f3865a8da3 0x24643c946598cb2)) (q (w 0x1e603c80068dab 0x2b3c36bc1d304a5 0xb743c946ff8546 0x1124569470385aa) (w 0x1e6e0558ada8f0f 0x2a423adc2910eb5 0x265a3d3c24f013e 0xf7425c47af8ade))) (q (q (w 0x1f5e14f83ac8f73 0x1a3d7c7af049d 0x116400647dd8042 0x116c3e247e588c2) (w 0x20461d3869c8fe3 0x204e33b80bd1179 0x1d5a413c0bb04b9 0x2eb44dc446788ce)) (q (w 0x38c19f841a8eaf 0x1424286844681c7 0x2106109859b1266 0x9aa42ec5bd12cd) (w 0x2752231c26708c6 0x2a9453a45418a82 0x20e151808290bf 0x21164238ac11089)))) (q (q (q (w 0x211e23880e105bd 0x20e05180b30105 0x1ad245ec31f0d65 0x2b9c35740218042) (w 0x207e008881e9183 0x207a494c0210e39 0x47c3dc481f802a 0x219414788528f73)) (q (w 0x9de18f89a304ee 0x1c921e7c3cf0cc9 0x2252266c71f099a 0x122440f48538bce) (w 0x1ee42598a2d103f 0x12cc1ee881e8f73 0x179240fc1230972 0xdf4564486596fa))) (q (q (w 0x1a1bec5530ab2 0x2d2420148958566 0x15c44d4843c92c3 0x265659788b892cf) (w 0x193a4dec2bd13bd 0x1d7400349d593ce 0x1b023aec28f0566 0x62c34f49e58af6)) (q (w 0x99c2b682d7092e 0x105c233841b141e 0x11c407087711686 0x1ab20c5c9e50d6a) (w 0x160c356469f8afa 0x1b040c5869e93d3 0x17405580f28317 0x27ee2be86c093eb))))))) (q (q (q (q (q (q (w 0x1acc1f2857b0d69 0x1b042d88375140b 0x28260c586b70242 0xde40708129143d) (w 0x123c2468acb0d6a 0x1b0450484650912 0x27ec356818b0d6e 0x1ee407089d48253)) (q (w 0x1234251849f0d6a 0x1adc09086c10b62 0xacc13c449f8316 0xa2159c30f0622) (w 0x71c120833f14d6 0x22dc2ad826b11de 0x8bc15982bd05c2 0xf64565843501fe))) (q (q (w 0x36c4f3864f07ba 0x117c2f6841f0d6a 0x48436085b10d0e 0x127c1dd818b0d6e) (w 0x151c4fd86ad0252 0x1ae207fc6c1140a 0x154c27f85090f6e 0x117438283ff0a82)) (q (w 0x1acc2a384b7096a 0x6c3ab412987ca 0x2b2c53780d506f2 0x1b042328489091e) (w 0x24b2117c18b0d6e 0x4a435d81ff0f9e 0x148401688c90a82 0x12d42d584370e0a)))) (q (q (q (w 0x19b436085b1045e 0x1ad41f286b301fe 0xb60c586b713ca 0x12e4094c48f0e09) (w 0x287c35a422f896e 0x1adc3608465091a 0x13f402f42b38316 0x1da42ad859906aa)) (q (w 0x1ad4070876d01ea 0x12dc25a841f086e 0x62c35b85b10566 0x1a1c17081c7057a) (w 0x1b0401682e50d5a 0x17c4ca86b280bf 0x1b0401682e50d5a 0x22e434f402d81fe))) (q (q (w 0x17e07f8b2f0d82 0x150c356887f0d75 0x16c4343880104de 0x386360818b0d6e) (w 0xc44070857d04f1 0x14842ab81ff061e 0xeec36085b10b56 0x107c35a802d0946)) (q (w 0x17c359818b0d6e 0x3742b18b1481c3 0x1ab400d826b11de 0x38415e82e501aa) (w 0x1adc360841f0d6a 0x1acc01683bb0316 0x23d42f440dd80be 0x9ac1208a6b0072))))) (q (q (q (q (w 0x34c45b88b901ea 0xb8417281c70d5a 0x1ad2070c687057a 0xace327826f96b2) (w 0x1c14259881f091a 0x1adc2d880e1076a 0x3fc33685470316 0x1acc06e802d0776)) (q (w 0x1ad2016c6c100be 0x1f6c1ae80c90d42 0x1b0440683d113ce 0x1adc01681230c9e) (w 0x107c13740dd8316 0x17c35980dd01c3 0x1adc01681230c9e 0x38435b402d8316))) (q (q (w 0x1b0202fc18b0c9e 0x11944a340dd8af2 0xb944eb8705096a 0x1aec19e8aed0d5a) (w 0x17c1ef812301ba 0x1adc2d8841f0d6a 0xb435f86c10316 0x157409484b680bf)) (q (w 0x1adc2d883df0246 0xb435f86c10316 0x2b2c24484b2805b 0x5b411783d70e0a) (w 0x17c01682b281bb 0x1b0450286c10af6 0x17e3b186ac805b 0xb4070c9ef0d75)))) (q (q (q (w 0x130c40540ff8d7e 0x4a605785730ae2 0x1a0c5c4770361 0x30400341b183ca) (w 0x79631388228183 0x31a083c46d020d 0x31e22f87e510fa 0x12bc2468a950d69)) (q (w 0x20345aa422f8b5a 0xf7c092426f8aba 0x1b042d6822f01ba 0x29c38282eb0dda) (w 0x9bc35740dd8cda 0x376382866d01ba 0xa5411e890d0f4d 0x2dba092c5851062))) (q (q (w 0x72456b422f867a 0xa6426a82f5132e 0x9141e3835e84df 0x5260a480068533) (w 0x1a12bc257000d 0x964003425b84b6 0xac6158800684b3 0x1a12ec25d000d)) (q (w 0x91c062425584aa 0x2f605e8006818b 0x1a05dc0bb000d 0x9d400340c38186) (w 0x5360a6800684eb 0x1a138c271000d 0x91c13c414f829e 0x556123815484f3)))))) (q (q (q (q (q (w 0x1a157c2af000d 0x91c0de42b39012 0xb863588006837b 0x1a1dac8ed000d) (w 0x26cc00343d9923a 0xffe4b4800687bb 0x1a21ac9b1000d 0x22a4003448f9416)) (q (w 0x128e5798006893f 0x1a116c22d000d 0x1e4400344b390d2 0x12e65a88006896f) (w 0x1a261c7ef000d 0x248400344fd9736 0x236046800689ff 0x1a2a0c795000d))) (q (q (w 0x54c003415182a2 0x2de05b800682a7 0x25022a1c88d000d 0x209c00345ed848e) (w 0x1a8640980068d0f 0x1a155c2ab000d 0x8400346b1908a 0x1bb649480068043)) (q (w 0x31a003c277000d 0x1e7451e40c7848e 0x260c3784247864e 0x20f43654277823a) (w 0x2a45bf43278d9a 0x1d0e06b87428eaf 0x4843668bb10e1d 0x128c24f871e8edb)))) (q (q (q (w 0x1aac22881230d8a 0x1b3438780b10eae 0x128a362c76d0242 0x29cc38f4757935e) (w 0x1c0a3abc7250eae 0xc9a381c48508fa 0x10ba3b6c28f112a 0x1d2c36f4791938e)) (q (w 0xfd4266474b8e1e 0xe405b80f305c2 0x165c0e88173006e 0x1ed414487930bb6) (w 0x1c944f7847d0bea 0x25e452b86cd096e 0xeac2b985750482 0x1d34133826b03e6))) (q (q (w 0x1c3c36f82eb0b4a 0x1b2c2c28275030e 0x1a64362874b045a 0x8b436586df05b6) (w 0x34c34c86c50e96 0xb6c36f40b78dbe 0xa26484891a82e7 0x1d3424280b70d6a)) (q (w 0x1ad2170c70f02e6 0x16941d580b70f0a 0x1c3c3a6847d0b0a 0x1f40c6807a87eb) (w 0x15d413382650222 0xfd44a68a57070e 0x1d3405b86b50dbe 0x1694290815d0cb6))))) (q (q (q (q (w 0x1f1c28387250b0a 0x1b7c16d870f05c2 0x16c013894880f7 0x1d0c1f485c511be) (w 0x16e054897907fa 0x1f61d088ff06b9 0x1f0414a80830f21 0x2a63a681d50b0a)) (q (w 0xbac217897b1551 0x12f2088c1d50b0a 0x14a44448089113e 0xa04521816514ce) (w 0x14a4054811111b2 0x16943a68aff0a96 0x1ec539850d02e6 0x161417085990f8e))) (q (q (w 0x2dc35a870f0dbe 0x2a606986de80f7 0x59c088c5790e41 0x2dc35a86df02e7) (w 0x1b7c407807b0d96 0xb864318850831b 0xe1e2d883e30cb1 0x6542e880550b71)) (q (w 0x165c1c3872505c2 0x5cc134856f0486 0x225418781ff11be 0x1b7c36284510d9a) (w 0x16c405b86b50e1e 0x63415e807b0d96 0x15bc0b9826885c3 0x1ad436f82e10b32)))) (q (q (q (w 0x5ce03d86cb016e 0x28742cc86170441 0x12940b281670b12 0x28c596889704d2) (w 0x5cc11d86a50166 0x2dc35a870f0dbe 0x1a4c59389cc8147 0x28e43c186150272)) (q (w 0x59c15180830bca 0x11443a08aa88107 0x7fc13f870f05d6 0xa3c05b86b5061e) (w 0x16c4362818d057a 0x17a20b9c07b0d96 0x5cc3a08aa900b6 0x1b7c17581f10106))) (q (q (w 0x9fc05b86b50e1e 0x28c147830f03fe 0x16c4362818d057a 0x245a02dc07b0d96) (w 0x64402a81d10b72 0x90c46f8979032a 0x16c13485750476 0xa3c13f830f03fe)) (q (w 0x1b7c36282eb0146 0x16c405b86b50e1e 0x63415e807b0d96 0x1c8202ac6df01a6) (w 0x94a02dc579043e 0x1c8203dc0b3115a 0x2bc02a85810382 0x15f436540838e1e))))))))) (q (q (q (q (q (q (q (q (w 0x152041c0550106 0x66c12b40a38afa 0x2da0b9c895016f 0x1c3c0b98327051e) (w 0xc2205bc0550d56 0x54405b81ff0eda 0x20c35580070e3e 0x1b1438786990146)) (q (w 0x225436640a380aa 0x1c7c3ab84a308a2 0x1a6411680070d96 0x9cc2a386c50e1e) (w 0x20c02a80a30d6a 0xc3455e86b48107 0x16cc25980b10d9a 0x1b1402a80830e4a))) (q (q (w 0x2b3a02ac6990e1e 0x20e14782ff111e 0xd941b4849114d1 0xd2051c5b30242) (w 0x181c321853309ce 0x4d409383ad0736 0x2abc13e828d0272 0x8c41148ab9032a)) (q (w 0x1484041830f03fe 0x1d343c082bd03ea 0x117c1f889e308ca 0x48418686b500ca) (w 0x15f405187270b66 0x1c9402a86990f96 0x254c41287928107 0x1f1c2cc8a21052a)))) (q (q (q (w 0x23fc1228423151e 0xf5c1418561024e 0x161405180830776 0xc3435a857d0e4e) (w 0x1a6424981030242 0x15439285b307e2 0xf7c5c5865a8107 0x5742db87268147)) (q (w 0x12d42838465050a 0x196c21b85970246 0x276c5c588290ade 0xa942d980a30832) (w 0x1e7c2f740a38cf2 0x119429087810e4e 0x48c28384b502ba 0x2e2c2b7865b0b2e))) (q (q (w 0xa942d9841913b6 0x28c22e83db0cf2 0x20e02a87250106 0x2bdc09980c91369) (w 0x26c159825b13ce 0x28e03086ab1272 0x26c25d86db04b5 0x32415580ef0e3e)) (q (w 0x1ddc3f08177086e 0x2bdc25c828f0472 0x160426187270e42 0x18405186b50afa) (w 0x12cc35581230cb6 0x16cc02a86990106 0x2b7432d40838e4a 0x20c36f81230147))))) (q (q (q (q (w 0xe14096871e816f 0xaac242847d0482 0x2b3c3a788b70b32 0x7e4393858513c2) (w 0xa3c07581e905ce 0x2dc1888313057a 0x20c36f85b30d32 0x9d205bc725046a)) (q (w 0x20c36f80b7137a 0x2dc4ef827481df 0x49e35a80830dbe 0x1c7c1688b4d0e41) (w 0xa141ed80b90306 0x8ec11a85b3139e 0x2c2426940b983d2 0x141c4c6872109ee))) (q (q (w 0x1c9c4278acf05a6 0x3ac0f481270172 0x4cc0118419013e 0xc3c14787bb0d4a) (w 0x8d42d9869901de 0x2dc13a823b0e4a 0x2e604186df0d6a 0x3be090841916fd)) (q (w 0x1ad405b82750172 0xb5c43240b78106 0x34c45b82d11102 0x8ec13c80ef165a) (w 0x20c36f87250b66 0x136a041c0b7030e 0x2e628b85690712 0x17e413f81890a9d)))) (q (q (q (w 0x1e245678a930aa6 0x3be2c281bf0f02 0x6fc23e84850765 0x4b620f8960824f) (w 0x1dfa09cc2930fad 0x1c320b9c48908b2 0x142407741838b66 0x17140388514831b)) (q (w 0x170c2f485f90c66 0x5bc120812b10aa 0x14c4135826709ce 0x6463a688dd0f12) (w 0x184a0cdc85b0e1d 0x70605585bf0eca 0x23f20f4c59307f9 0x18c39241f9826a))) (q (q (w 0x265c1c2851480c7 0x1c7210fc29d0b32 0x8861f8844500aa 0x8b60f981f50f81) (w 0x22e420c82770145 0xc3a118c6df0476 0x8ec4ec823101d6 0x130c34442318dbe)) (q (w 0x8c413a82390616 0x1c9411a85af0d32 0x8c6392853f0de2 0x12e4232889514c5) (w 0x99e2d786890b56 0xac412a809b16fd 0x2dc38e82670292 0x99e3928275030e)))))) (q (q (q (q (q (w 0x16ac2328a2f0acd 0x3d4459863c84ef 0x262c1a883570eaa 0x12ec4a18935004e) (w 0x159428386df0b3a 0x119424d87251462 0x13e438f427d8b56 0x9dc27b872104fa)) (q (w 0x1c74133823b13b2 0x61c11a8231016e 0x1b7c39286f10b5e 0x4740de80ea8463) (w 0x1b7c13c83110616 0x184c01188b281d7 0x6d44888939077a 0x1bb427987210876))) (q (q (w 0x7020dec4930d6a 0x27cc1e1809f0876 0x6f435a80eb0cb6 0x119424d87650932) (w 0x1ad41d185af0b56 0x8ec01040eb8dbe 0x3ac34489d90a32 0x16bc2b386df0aca)) (q (w 0x196c09188b08043 0xa1406983990fce 0x1b7c2b286b50b56 0x86010871d0b5e) (w 0x118c38f8b690991 0x71c28c857301a6 0x8415e868913b2 0x159428386b50dbe)))) (q (q (q (w 0xf6c14240218b5e 0x3ae2d58a310e3a 0x16bc07582bd03c1 0x1ad402d86de81d7) (w 0x16c075802080b7 0x59c0698a8c8043 0x8429085390e42 0x1bc436f82310d6a)) (q (w 0x1c72010c57d0e4a 0x2ab4127405b8ec6 0x2a606a80a881d7 0x1eaa0dec0870de5) (w 0x2b6434b88ff09ce 0xb64224843b14b6 0x36c2378aa30f8e 0x1c9c04380208383))) (q (q (w 0x544355826c83c3 0x112c37388ba82a3 0x99e4dd81448463 0x107c13bc43901e1) (w 0x37213cc7050192 0x187c19680c3017e 0x13c435680e701ca 0x123424586c11596)) (q (w 0x2fe064841f08ca 0x271407a81ed11f5 0x10dc49989ed1072 0x193c0c184050d5e) (w 0x107c04d89e7013a 0x19b404589d481bb 0x32407883d701ba 0x22e05f8279083e))))) (q (q (q (q (w 0x324045845704ed 0x29142af408b883e 0x23041ee825d0b66 0x1ddc3bd8507051e) (w 0xedc1a4866d0f8e 0x10dc382845f07ae 0x10742c186ad121e 0x22c2bd86c1083e)) (q (w 0x160c3a786ac8117 0x1b040458465017f 0x34c4f4408b8af6 0x101406ec09b01e2) (w 0x21e2072c41f0e0a 0x161429180e7824e 0x1afc249802d01fe 0x161c42040ff8d76))) (q (q (w 0x1abc46088390b32 0x10dc22f80ff0cda 0x22c35f83f1080a 0x107c072857f0736) (w 0x1a4434f408b81ba 0x1ad435785790d76 0x1ad435786f90116 0xa9c40c40dd8116)) (q (w 0xa8c4fa8a7a81cb 0xcfc072866d00f2 0xb7416a83ed128e 0x35451184830d5a) (w 0x22c35a885b10e6 0x1eaa072c0dd005a 0xb544a383390842 0x1474536848305ba)))) (q (q (q (w 0xe1407fc87314de 0x16140728acf0b32 0x22c35a80dd005a 0x1ada045c3f10926) (w 0x171a06ec08b020e 0x106c00d80f50076 0x1d9421d836301aa 0x22c35b8a510932)) (q (w 0x284c3ec403b81ba 0x1adc238803a81bb 0x261c509403b8116 0x1e2c14e89970b32) (w 0x512072c1ed075a 0x2ac04f86bb031e 0x15bc4fe824f0af2 0x1b042f285d301ca))) (q (q (w 0x283414e82f503da 0xb435786b704de 0x39444c86ae81cb 0x19a2072c08b005a) (w 0x49e1b183ad05ba 0x10ec2c289510892 0x2ac04f85448307 0x10ec30981830dfe)) (q (w 0x16144a885990892 0x60e072808b0d6e 0x1adc2c28951024d 0x1d9a093c2a30116) (w 0x2554093418f88d2 0x1adc0728183031e 0x8b42d241278116 0x1adc48280e48307))))))) (q (q (q (q (q (q (w 0x220a072c1270116 0x49e016859d137e 0x49c336807900bd 0x39404586b7005a) (w 0xec2c186b480bf 0x17c35780870d5a 0x17e02181708077 0x278c25a8b2f170d)) (q (w 0x1a9c359848b07ae 0x3da045c5b30076 0xec35989e3165e 0x2a84048828a81cb) (w 0x227c1b181a90aee 0xc8418d834109c6 0x2034211835f06ba 0xeec1ed83df1596))) (q (q (w 0x2032048c03b0d66 0x16cc25a80e50246 0xec05f86a681cb 0x19b4460860a817f) (w 0x2792093c03b0d66 0x21c35640bf817e 0x1acc05f8648831f 0x189c07b40bf8076)) (q (w 0x1b405e810c845b 0x9de04c86b680db 0x154213cc39f12d5 0x1c8c364427d877e) (w 0xb6c356427f815e 0xa2e3048988850b 0x11f429187b501dd 0x12142bf86bb017e)))) (q (q (q (w 0x70c35d40ef817e 0xb7407041c385aa 0x3862bf81c301de 0x3be29882dd0f11) (w 0x9e20e1c57f0d76 0x16fc1a0835d0256 0x2b43d985e5075a 0x203455b82110142)) (q (w 0x1abc09387730c9e 0xec35986bf08ca 0x1e240508922824f 0xe941a080910352) (w 0x2034211835d06be 0xeec1ed83df1596 0x12fc093808b01ca 0x1afc0e180bf08ca))) (q (q (w 0x1acc2bf86bb01c2 0x255a045c5850076 0x2462c2846908e6 0xfa41af83410cc5) (w 0xff41fb894d0256 0x3963e38b790a2a 0x6b42778a4f06b9 0x2c8442a83a5073e)) (q (w 0x176c072844f084a 0x4e42f085e50c72 0x3962c28293053e 0x254c51d83ab062d) (w 0x49c16782ee824f 0x2b3c3118777089e 0x22c2d986af01ca 0x70c2c280910d6e))))) (q (q (q (q (w 0xec35980e10d7e 0x15fc35d80bf097e 0x11f424283628117 0x6240f582f68123) (w 0x192404589e4817f 0x19b2045c03b0d66 0x10dc01d86b30c5e 0x1a0435d40e18116)) (q (w 0x12fc2a389771476 0x1a044ce40e58a0e 0x1aec2c08284824f 0x10bc07286bf024e) (w 0x15c41f383190636 0xa9c14b884d07fa 0x1abc01685850b32 0x10dc25f87fd01c2))) (q (q (w 0xec359866d0116 0x38601d86b3165e 0x26c21a80370879 0x63a072c03b0d66) (w 0x1acc1f286b50b06 0x3941ec41278076 0x26ea072c08b086e 0x9c0a283e70636)) (q (w 0x2bc36483f907fa 0x9ac0b58aa8831f 0x22da0b5c0d711b2 0x26dc2fe82a90502) (w 0x1ab41b7828702d6 0x40c25f818f01ca 0x16142cc81d5051e 0xb404584370f8e)))) (q (q (q (w 0x49c357803b0d66 0x118422c8acb0736 0x1acc13b808b01c2 0x1fcc12e402d8076) (w 0x3862fa828a8117 0xd3a059c0b3048d 0xc9435940e583aa 0x49e01686b90076)) (q (w 0x1eb405689b706d5 0x241a0b5c799129e 0x6b61fd80f3003a 0x50c48385d315e9) (w 0x49c0b581ad015a 0x1e640e984bb1742 0xec45e89430d66 0xfea0a1c02d0d72))) (q (q (w 0x50c05780b3120e 0x49c01d88bd0d66 0xb601686b90976 0x2ce1af839d1349) (w 0x1924016857f0d75 0x152016c03b0d66 0x10c4d2403b87ca 0xb640c141278072)) (q (w 0x184c20981da8287 0x14bc23f83a882d7 0xbdc3b541838742 0x128c01641ad8a46) (w 0x33406b85b88387 0xbec01c8796819b 0x17442ec80cd1036 0x1f1c37540d78fea)))))) (q (q (q (q (q (w 0x35e11d80d683b7 0xb2108c3d110dd 0x225412a41ab8356 0x53e0a7802c848f) (w 0x8a62d982290625 0xf3a13bc7630c59 0x69c0164279879a 0xa061d5869c834f)) (q (w 0xa1628882451285 0xa1e49c80a50995 0xbf4520852714f5 0x2b8428386e50aa2) (w 0x52e0e3814b03ce 0x7bc09989350a6d 0x154417e855903ce 0x52c37187d1069a))) (q (q (w 0x1fc03a811b0902 0xdc03386e90776 0x18fc3bf837506d2 0x25c20084330202) (w 0x2cec085810d01f2 0x117c15a806f0bda 0x16c432988ab11a2 0x279c4fa86710b3a)) (q (w 0x1a3406a89cb05d2 0x195c0e381b9057a 0x1b7201bc9c10dbe 0x62c36c406f8132) (w 0x121c245837680eb 0x107c19580e900ff 0x2444016409784be 0xee413040e981b6)))) (q (q (q (w 0x16cc0ae8a330aba 0x3a6074863081f3 0x12bc32683bb1689 0xe3431585b30aba) (w 0x141c2ca8acf086e 0x1fc198841f173e 0x17dc2c283150632 0x15ec18a862d106e)) (q (w 0x160c04b863e8203 0xb418c87e9066e 0x17dc18a810109f2 0x1e341128362812f) (w 0xe741a083050c32 0xcc41bc856106b6 0x191403280970c52 0x40427c84f3005a))) (q (q (w 0x124c18c810f0bee 0x18447987a0812f 0x107c2fb80f90c9a 0x4062d689f681f3) (w 0x3e4347838d0d8d 0x4043168985062a 0xcd420f833308ba 0x25e2fb8097167e)) (q (w 0xde41f8849301fd 0x1aa207cc0970c62 0x3fe18a80f90afa 0x18fc2bc887f0c89) (w 0x16b404b863101fe 0x17dc18a80f90d52 0x276c0b9801681f3 0x8ec29e806b1692))))) (q (q (q (q (w 0x13e40468567034a 0x16cc07c87ff0666 0x15f431f80e9046a 0x17dc04b83150262) (w 0x8d427c81a4811b 0x15f431f80e900d6 0x1ffc04683df0666 0x3e404b83150262)) (q (w 0x2964322408d8bee 0x17dc27c84f3005a 0x2eac3f440ff8632 0xc6401680e90d1a) (w 0x3a604b8631062a 0x1ffc07488170695 0x3fc2fb83150262 0x23431680970c62))) (q (q (w 0x18c2046c0f90666 0x23434780971076 0x16b434a408d862a 0x17dc04686a91406) (w 0x2e3404b8631062a 0x1d9a046c0970c62 0x9dc31f40978c46 0x23432385830af6)) (q (w 0x6c4dc40e98c62 0x3e606a847114de 0x191c18c83791512 0x3a60748333011a) (w 0x1114401828f0115 0xc64314844510ea 0x22e04686470ffe 0x15fc31f81c10c61)))) (q (q (q (w 0x2c2459a85070b02 0xc543ff810f0bee 0x3fe046864701d2 0x2ac31383830b8d) (w 0xd8c309825d013e 0x2b3c224843b051e 0x26c2c284950f8e 0x16bc34483e28203)) (q (w 0x17dc147838d0c56 0x42e0458315036e 0x171c313892f01e9 0x112421d83630c26) (w 0x165c2b5859b1742 0x29c05580170216 0x1aa403b864d013e 0x3fc32285070202))) (q (q (w 0xc643ff808d0c8e 0x98c07a410b862a 0x123c0d2863f00a2 0x23ac29a802d09d6) (w 0x1d4c17a868103fe 0x2254307868f0c82 0x10ec2b580171742 0x1f642cb844d0892)) (q (w 0x42c12e828f0b36 0x4c428384d10202 0x22c07f86450136 0xc54046864701d2) (w 0x22e08783190ffe 0x5c44a858304f5 0x4060468647089a 0x4043bb857b0d51)))))))) (q (q (q (q (q (q (w 0x1ffc12d825d051e 0x28840e64101862a 0x18e41b1843b0b0e 0x40404f80ab0b8e) (w 0x18c419d8341078a 0xb452c87e90ac2 0x19140458b9f09f2 0x43c2fb809b01fe)) (q (w 0x12fc04686470632 0x692045c31501d2 0xb427c8237100a 0x4c43ff85f71272) (w 0x3a418a80770c9a 0x22c04686470632 0x2361ff86a08117 0x12a074c11d044d))) (q (q (w 0x22c27f404b8a76 0x4060ce815281ff 0x2fa085c11f0f71 0xa743d740bf83de) (w 0x476222878c8237 0x60a0a5c5851609 0x73c22341538686 0x60e18084d282bb)) (q (w 0xb20cec4bb114d 0x88c01641498292 0x706119802c836f 0xb20e3c2350059) (w 0x13d401641cd89f2 0x79e27b802c839f 0xb2111c2730059 0x8dc016422584ea)))) (q (q (q (w 0x1a6034802c844f 0xb2033c0670059 0x9c4016414d829a 0x5de0bb802c8467) (w 0xb20bcc1790059 0x604016417b82f6 0x5fe0bf802c8303 0xb20bec17d0059)) (q (w 0x68401641a38346 0xb60d2802c8343 0x5520acc18702b1 0x16ec48a4155830e) (w 0x160c31f81670c7e 0x17dc0e684f30c8a 0x69630884ca830f 0x107c06280c70805))) (q (q (w 0x7e456740c794be 0x10ec46242358546 0x9862678613046f 0x236a131c14f09b9) (w 0x4cc2bf8645036a 0x9c60c3808b09ba 0x137426b81df02a9 0x191c0638a9a82ab)) (q (w 0xdb43c485a308ee 0x22c0c382630b0a 0x1f2c00b41df84e2 0x17dc4b680b10c8e) (w 0x2a14151878684e7 0x141c0638acf0f8e 0x88c13986290d9e 0xb3c16a863f0c56))))) (q (q (q (q (w 0xdb41b9836705b6 0x240c045818704c6 0x18fa063c1df04e2 0x98c063858313be) (w 0x31e138808b030e 0x24520c3c0cb0c4d 0x73426e40c7818e 0x2ba445f825283bf)) (q (w 0x10dc2b7882c84e3 0x137c283859b0b2e 0x98a138c2710266 0x1dcc0354273839a) (w 0x191c01685b300fe 0x18ac21b8445038e 0x4c40578b770ffa 0x141c05880170a2e))) (q (q (w 0x22c063812f09b6 0x1fe2fb8abd039a 0xc7c5c781e90959 0x7a41834131815e) (w 0x7a6057827f098a 0x4a40f4831f098d 0x28a203fc07f0c42 0x20945578637007e)) (q (w 0x4a6032813b105e 0x13cc0c988af0c89 0x55415182950496 0x27c094862104e2) (w 0x17dc03289391222 0x1fc31486110116 0x5fc111826c82ab 0xef44ba835c83d3)))) (q (q (q (w 0x23c12580971702 0x23e0a080f701ea 0x92c3138097022d 0x9840784097813e) (w 0x50404b8987022f 0x164c264408f811e 0x25e12882530ae6 0x22c24e84371056)) (q (w 0x2554047807f0c52 0x189c5c080f48283 0x98630980ab013e 0x2554047843b012e) (w 0x45a047c141077a 0x126423582610bd6 0x25540a083bd011e 0x77c09780c6811f))) (q (q (w 0x17dc0aa808f0c42 0x10dc414408f8116 0x5c20580a7054a 0x191c20f808b018a) (w 0x267c03f8629011e 0x18a40478647083e 0x18c200bc08b00fe 0xc4203fc017152a)) (q (w 0x22c204408f8446 0x1a6a03fc07f0136 0x5c318807f08be 0x5c4cc863080ff) (w 0x3e204bc07f0c8e 0x25c22480c5930e 0x1fc32380170c62 0x18a400b859e80ff)))))) (q (q (q (q (q (w 0x23cc46d401780fe 0x160c043863e80ff 0x225403940978c56 0x12d41898085072e) (w 0x25c2d982250246 0x89c1ef8051002e 0x1fc03280610c9a 0x1d3c46d40738bee)) (q (w 0x1cc232848d0c5a 0x3fc45a891480e7 0x1ce00b80730c8e 0x18c41c985790c59) (w 0x24dc300407f80e6 0x1de420d85a107d6 0x291c19e80db0a02 0x1af432140858976))) (q (q (w 0xcf4300875507d6 0x33c4f340979482 0x215c23c841306c6 0x8cc1ae898f012e) (w 0x1c4042863f102a 0x5c087833d1302 0x18c403f86450976 0x1f6c318407f80e6)) (q (w 0x188403f806500e6 0x1fc513827280ff 0x18c42fb808b002e 0x27d453c401780e6) (w 0x942039c043067a 0x7605580f3003a 0x9f203fc6070069 0xefc43640858a4a)))) (q (q (q (w 0x189c2e386130c0e 0x91a045c05d00ae 0x139440d40c78182 0x3e62b880db0ef2) (w 0x15da07fc3e50335 0xf408a410f87d6 0x1dc407e801d0b7e 0x272c537894714a2)) (q (w 0x6cc2e785e501aa 0x235c2c288310fbe 0xb3c369401d8906 0x148c07389ee807b) (w 0x15fc37b40e78b0a 0x23e172808e81fb 0x96208ac32f080d 0x96a08bc4050f4a))) (q (q (w 0x943c1412f829e 0xa545a04141804e 0x140c29b855082ab 0x21dc48f87488337) (w 0x77e1c28a3a8367 0x1e22123c3c7151d 0x189a130c2cd0a62 0x1a045d142719482)) (q (w 0x21542d2877d0f02 0x16f2139c5850976 0x14d431d801b0746 0x9ac1d381f50486) (w 0x151c485838b04d2 0x6aa121c0d302ce 0x5e402381c50292 0x2a9c2b8892e8293))))) (q (q (q (w 0xe6c0c783f9087a 0xa8c09886730e6a 0x10dc05787a9054a 0x49c1a08892838b) (w 0x12ec1928ba1060a 0x25a093c7cd0dea 0x2604038835d012a 0x1c625d833d102a)) (q (w 0x10c204bc1230d61 0x279c33042758242 0x1ae0bc806a84ef 0x5a0a4c1490345) (w 0x3600a8011001a 0x107c43083b102da 0x5602281a08023 0x14ec0bd804b005d))) (q (q (w 0xbe0e3827503ce 0x1bba025c06f0dc1 0x264387416d8132 0x12e2be804a82f3) (w 0x5ee25f84fb0059 0x6f40b680870095 0x109c214404b8096 0x160c04386dc82db)) (w 0x9f604386e084f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(3,828724460621832244),(4,139649050722388),(6,14631420108),(8,9445818456958974992544),(10,470472832268447833186288853032),(11,9798992004),(12,633893309312739995191453434013),(13,180229),(14,69826572378165),(15,59380405968901),(16,1148535560240545856),(20,30829748429675369062522886),(21,954846144130785364),(22,8560081975006121230376),(23,42540184497829305440416754102036570152),(24,2069021197763733339731811557851140),(25,1044961021859758229),(26,11953940565910712549380),(27,557138609800210980628679016501),(29,1013427578131193941),(30,69825834000437),(34,855785096552194183),(36,1819524076029878325),(37,140202766663872),(38,999917878961823879),(39,999917878961578119),(41,794711),(42,1013427578131193942),(44,56630687752230),(45,1008923972798693431),(47,21460573363691889757585447),(49,8855468597348768489489),(51,79723788034088),(52,79723788017704),(53,6457112606110146134056),(54,66497856775238581174181940),(55,116560447152182),(56,4649083966364700041270),(57,215423027224516386889220145170),(58,864791192536883254),(59,6510116881),(60,959372835784204340),(61,46733271146501),(62,8523472904),(63,15052993570293917220868),(64,26642399250),(65,8301998709599944491061),(66,62129655570511),(67,532535),(69,279804675344778585279127765001),(70,671110017394835484),(71,77380661164109204261437480),(72,224308895670348),(73,382841705675980841),(74,56630687965263),(75,633902377437019262421562433588),(76,794709),(81,117657408553015),(84,14362787863),(88,5704687645),(89,454910296910757896),(91,8301998709599944491048),(92,77380144830940816575168676),(93,117107988783156),(94,86321663090740),(95,69825900978223),(96,117108525670452),(97,117107988668468),(98,6510272588),(99,7859182271294428389428),(102,213858702778372),(103,224855966539780),(107,30831298131823994318684164),(110,15052971057244119990331),(112,30830929201459865328386116),(113,51682885427207),(114,55529901105197),(115,572019281996021844),(116,77378373727311666691154065),(117,59377654865940),(119,8523669551),(124,463925193283657781),(126,118210385723456),(127,963886877013368887),(128,72544109497569374169514036),(130,572019281995808830),(131,6510272591),(132,3557064733),(133,633902377990565719615758114961),(135,549493036716580914),(136,140202094674006),(137,8523726871),(138,1031443076219043973),(139,7969952807728159080500),(140,125358754791478),(141,59377990410260),(142,4132489554010965655568),(146,4685981933919269093382),(147,8412580045371034214464),(148,3726481016211112083460),(149,8523456582),(150,69219305198682468769243342),(151,1031425479670136872),(152,56631627522101),(156,224854490456110),(158,55531914207237),(159,62129185398829),(160,37936842579973),(161,572024226576769071),(162,10773348923201055662084),(163,3691151367),(164,4705979597358883394684320961953832),(165,69823350931503),(166,90718635196456),(167,125905154768936),(168,69218124440399974285623348),(169,69825901289551),(170,3959857172),(171,1013430327111753876),(172,1026915284114505769),(173,139652339056681),(174,269901155030468521481835331633),(181,2271877492634384626566694634569744),(182,53882311630898),(184,17531416839961858464342022),(185,9408924968811823866001),(186,88859811120683203371794438),(187,100617059360808),(188,117661972045910),(189,594280738585611974782112014376),(190,100616522227752),(191,127005875298344),(192,127004801294376),(193,4888635188482159655959931496186013),(194,1035927981531652233),(195,26642407433),(196,69827176046639),(197,8523620417),(198,69826572566629),(199,30226540074124144762257448),(200,38387527307341837407453206),(204,51682885427219),(205,2555863417153749595076360365522985),(206,6913040391),(207,59379735519302),(208,6789194543930004275240),(209,8560118009300832780328),(210,35738154868777),(211,8560118003803140194344),(212,3320796782121629925382),(213,8560118009300698333224),(214,572019281995743270),(216,1013428127953821748),(217,463918595878428732),(218,56628540153892),(219,106114751782952),(221,11208220727),(222,123158187999287),(223,67077793497165),(224,106114751537192),(225,1031427681042202664),(226,68010231678951229707780149),(227,132504104607784),(230,132506789388328),(231,128108608659496),(235,105016045478050),(237,1144014368158744630),(239,33853944789828779494457388),(240,963839597006733367),(241,131957301805245),(242,218256615030789),(243,132506789404712),(244,8523265061247782141992),(251,3691421701),(252,490921499461754888),(253,255033179546553311831286497284),(254,18777313049620447998804770585506267140),(257,6778396717),(262,4501208238510296932360),(264,62129655259153),(266,277313379838514095941117673481),(268,30226244858631982629830660),(271,110016751094943378238251052),(272,963876429371195477),(273,106115288719400),(274,106115287646248),(275,132503030603816),(276,72846082535912671599255712),(277,77380144655277889709908113),(278,26642382866),(279,69825901289527),(280,224855966785577),(281,101717106917416),(282,571986292754423816),(283,794715),(284,869298643609600052),(289,1085436786341503017),(290,8187912261),(291,279803466529666461088759791644),(298,846777896022474804),(299,103366442385460),(300,103366442254388),(301,101166076821556),(302,103365100077108),(304,69825901109295),(305,1044961020785098792),(307,247615211566051757398566412292),(311,4362510381),(312,218259971039241),(313,38387195256956705952972844),(314,633893309312767016789217656989),(315,126453501706262),(316,131951059804241),(317,118211727753281),(318,123157516910657),(320,33854018585813373099032620),(321,5369282601),(322,67077122334797),(323,35738154770461),(324,51132995584041),(332,67077793226760),(333,3689740663647176556573),(342,125905088127045),(343,851275997957562420),(345,101166680801332),(347,6174695484),(348,67625804152854),(349,819740898450972726),(351,1819489987813892140),(356,5369266181),(367,4169419075903608242180),(374,549501284329029677),(380,52232507088949),(382,7248240693),(395,69826370871355),(402,6778691661),(408,116561924366468),(418,60480052453383),(433,224306412503116),(439,38385719337267581029810204),(440,283753167957860360),(446,279807093676073700546348187692),(455,3320765255821304078340),(458,2576168111189044360973953905819711),(464,8523489359),(471,69826572378191),(474,869298094457782324),(484,62128917159965),(485,6510190609),(489,62128917299217),(492,869298094457651252),(496,8523358263),(498,712789),(503,216057591799814),(505,22542538678277),(519,69826572492829),(520,1837521980522872908),(522,69825901027369),(528,2576145823130181102813050780991534),(533,14757823148216879308818),(534,423388948615282714),(542,414377900196921350),(545,32644391618763516815966236),(557,319495),(561,2287643987311497232388),(563,53332421566486),(570,6107603004),(572,69825901322327),(586,572024229798355023),(587,67076719624269),(591,828717862948085812),(595,110621398517234025747955790),(596,252558810625198520023753236484),(597,29319956358351315886194692),(600,292768613348335620),(601,72846082535909921343668276),(608,4021845122763840700453),(613,35738154770436),(615,26642407428),(618,7315398701),(638,1044961021926613044),(642,56630687752199),(645,222653050929158),(653,131957301805228),(654,8523669591),(655,77380144857964065150337196),(661,572024230469533743),(667,38085258954455229361668140),(672,959370087072161844),(673,1031441425005322292),(682,4169450593401734242312),(685,47833453936695),(688,5369266217),(689,450567),(709,69826371084375),(711,59380406452284),(712,67626206666772),(724,69826371108911),(732,213856219611140),(733,8523276326),(735,218254266122244),(736,1144046254264082485),(737,213858904293420),(738,222652312633348),(739,224851335888900),(740,139652204838999),(741,3252501),(742,1823988087601127430),(745,3252517),(747,3350821),(750,3252519),(753,6174498869),(754,217707194990636),(755,213861052039244),(756,222105241501740),(760,999917878961684551),(761,3350833),(762,216060075294796),(763,131951194325124),(764,7248535643),(767,131955757547605),(769,3252549),(770,3318085),(775,222657145061452),(776,3557105669),(777,217709342736460),(778,218259904036963),(779,224307217989731),(780,6107603012),(782,3318109),(785,6376087612),(787,26642366473),(794,5704744989),(795,3959857188),(808,1122359),(820,8523620414),(821,391859351230799900),(823,6509994013),(826,18135842856281024290144260),(835,959370085729984564),(837,27204004159657838140555282),(840,56630687834167),(846,33854018585804027250196524),(849,62129185660981),(850,32989040254996),(853,106115288719412),(856,633902376256387097212742672436),(862,15089900570890291265540),(865,25692699284151618188443668),(867,8523358268),(869,139652339761278),(872,126458200227942),(873,572013232131653685),(874,314467298971399064510628577326),(875,490925348289355796),(883,5838807047),(895,69822545502228),(896,38387527302855832113430532),(897,572009384579162156),(899,1144039658134085701),(900,8523726903),(901,38386789261939053112442908),(907,67076987822125),(918,139650258681958),(925,62129320009813),(928,33538326241321),(931,4685977453959947206716),(934,8523595838),(935,8523595831),(936,12281954406),(940,6913007703),(941,46733606740021),(942,869298642468118583),(943,463909248217432086),(944,56631157776406),(945,8523620407),(946,6510329933),(948,5838921748),(951,8523276338),(953,77380144799411771899355281),(954,47832917008437),(955,8523579452),(956,47834259308599),(957,3691421725),(959,77077913344508114605678737),(960,8523726942),(961,30240126828564),(962,405370700942639145),(964,8523726910),(967,30240126607365),(969,3320765255823988736044),(971,88859811125191751070040070),(973,3320765255823652986886),(977,69825498357789),(981,33854018585810625662386222),(984,8523358256),(985,8523358267),(986,4169455102501000265774),(989,32989040255012),(990,62129185456164),(991,12684574828),(993,8523620432),(994,252556090025577527100190015492),(995,8523710556),(996,54431530385428),(997,72846082535910472508784797),(998,1026926273861558336),(1001,7584096348),(1002,4362510384),(1004,7248248891),(1005,712712),(1006,1026874047126208553),(1007,8523595823),(1009,1044961018638188636),(1012,4698177577),(1013,50581897388052),(1014,5838807060),(1016,252556090025591047795347881988),(1019,53332153065494),(1020,3557064723),(1021,50583239663669),(1027,1080949679992774677),(1032,33854018585800178959499308),(1034,463924643527835657),(1037,30240126844950),(1038,47832446869511),(1040,139652338819101),(1042,55528894357545),(1044,50581561843732),(1047,55528894308390),(1048,67077793030189),(1049,864776894657568821),(1050,1787976885586771972),(1052,4362469405),(1053,8523538497),(1055,88255274414892394825711620),(1057,495452589698629654),(1059,4169419077552875954180),(1060,7583875089),(1061,572024230469492830),(1062,46734747344916),(1065,30226466282644251840389124),(1066,38387490413869084560539692),(1068,4501505510174121058354),(1069,8523538487),(1070,30830781591473526803578884),(1071,267425577478554614063455223854),(1073,67077793423420),(1075,7583858705),(1077,633902376145341804362129260566),(1080,117661972824128),(1081,8523538494),(1083,56630687973398),(1084,69826572509278),(1085,69824827531319),(1087,1153061699252314167),(1090,4362526749),(1091,62129655119889),(1093,60480052453414),(1096,66497856797758229383905413),(1098,106115556941876),(1100,532539),(1101,508962287257034793),(1102,59380406648868),(1104,62128917086216),(1105,5704491016),(1106,62128917282893),(1111,31131979875570177766735876),(1113,218256749289476),(1114,8523620444),(1115,4161200178),(1116,450580),(1117,224853684822022),(1121,2751700997),(1123,8523620381),(1124,6174498845),(1125,69826572197929),(1126,62126769537065),(1127,69826370846779),(1129,5704491030),(1130,1144000075715485751),(1131,8523595835),(1132,33539064520726),(1134,4161200147),(1135,46731995824133),(1136,696339),(1137,6778626056),(1138,6510305365),(1139,6510215247),(1140,69825498669085),(1141,1819489987478298665),(1143,463918594536169494),(1144,62128917225549),(1145,450568),(1146,222653050953734),(1147,126458266435638),(1148,382837857251065897),(1151,8523472967),(1152,56629546967087),(1156,26642915369),(1158,69826572492860),(1160,335894),(1161,4362444841),(1164,69825767161901),(1165,217709544120398),(1170,311994743918447590107106361362),(1171,450601),(1173,69823350825001),(1176,13356277768),(1178,59380540940324),(1179,56631426277455),(1180,335892),(1181,3691397158),(1182,2271751207637107473949635981131780),(1183,382841706682613801),(1185,59380540940356),(1186,267421345500253145117245882372),(1187,6308945990),(1189,217707664891948),(1192,69827176439887),(1193,33853944789827131569438764),(1194,794701),(1196,33853944789827131770781740),(1197,8523358261),(1198,6375858184),(1199,62129185620016),(1201,6510329873),(1202,7583998029),(1203,34155954847770358885548038),(1206,8523620437),(1207,6510215197),(1208,26642669588),(1209,7584096285),(1214,35737819275286),(1215,56631627358255),(1216,6778798157),(1219,794703),(1220,12027736550504988786756),(1224,14610114072242869862441),(1225,88255311515560969450618884),(1227,67077457584181),(1229,56629546852399),(1232,508962287794004021),(1233,62129185660988),(1235,7584096350),(1236,62129319985231),(1237,8523751521),(1238,56629546983471),(1243,222656809050118),(1246,12818243637),(1248,117661972742198),(1249,6778740821),(1252,16040583295),(1253,5838905373),(1256,6510272541),(1257,77077913344508114605703313),(1261,3557179421),(1262,38387896287285699372818473),(1263,4161200181),(1264,8523276341),(1267,180241),(1269,3763527634444456624148),(1271,69826572509246),(1272,69826572509239),(1274,3556950021),(1276,35738289086512),(1279,128108541542441),(1280,77380661380308926557970608),(1283,13429734148748914294845),(1288,6174449693),(1292,118478530806414892184436742),(1293,67077793226822),(1296,67076383744045),(1297,8523538514),(1298,50581092057133),(1299,712745),(1306,1013428127953821844),(1307,1013428677709635732),(1309,33853944789819433645621292),(1311,56627600588807),(1312,6912925715),(1315,60480052543575),(1316,60480052568151),(1317,47832446959624),(1318,54432000286740),(1320,6308945939),(1324,56630687858729),(1325,51682885427238),(1327,1013428127954141332),(1330,10773132750418941878293),(1334,8523726935),(1335,745559),(1336,572017629976780822),(1337,69826572492892),(1339,1080990362929848399),(1340,30829305680793252013326340),(1342,14905212431228647825414),(1343,454899299512557576),(1344,277332120254906584634660798468),(1345,178676478173188),(1347,3320765255821304053764),(1351,29017651170518961356374044),(1353,572024230469533775),(1354,712724),(1355,8523210791),(1360,224855832305670),(1364,19345063877848428137775132),(1365,27203708975712865108738092),(1366,7248248883),(1367,454892702644117512),(1368,1157565304919687264),(1369,463901001410486280),(1370,30225285519868054475153412),(1371,163857),(1372,3221561380),(1374,5704687657),(1375,7248502869),(1380,34156250045217882449068076),(1382,508963389520125993),(1383,8523710524),(1386,59379802447925),(1390,450577),(1393,1819489987679658030),(1398,9445881440274957778999),(1404,62126769496111),(1406,35737685041172),(1407,572024230469156911),(1408,51132458631176),(1413,6241755206),(1414,1144000075715485717),(1417,58337681405931764137042065),(1423,72544293924463971663061140),(1424,3431477246563149266988),(1429,6510133265),(1430,29140413947945),(1436,77380144830941916288123055),(1438,62127776047141),(1443,864791192536801334),(1447,819740899927310389),(1451,3557105693),(1452,712721),(1453,1220649),(1458,508963389520404559),(1462,4058747614811174461495),(1465,9999933495),(1470,119988027666791615414214677),(1472,405366852517289988),(1473,954863182198349884),(1477,3557007377),(1480,69827176570927),(1483,279807394320928447888084844550),(1486,51133398310982),(1492,139652406165558),(1496,12684271645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179c31c89a9043d 0x15cc0a285d10bae 0x93c129844f03a6 0x2bc3fd811b0b22) (w 0x4c414e847500f6 0x81c29685568263 0x17442f385c3077e 0x46c12981d3028a)) (q (w 0x268c4b280af0eb6 0x4c414e84750e7a 0x99a098c29d00f6 0x15bc2b988311352) (w 0x1ec23a824f04a6 0x164c526407b92ca 0x13aa0e9c9a9010a 0x7ac4cd83510f92))) (q (q (w 0x2c84564837d0aa2 0x74c0c7843f0b26 0x25940aa807b0546 0x1bdc37d80af0e76) (w 0x174258407b8262 0xbd407b80f10426 0x2042f2413185e2 0xb2c10980818962)) (q (w 0xbc417a8899015a 0x1ba20c7c8e10262 0x21c0c781d38b06 0x3d406889b683d7) (w 0x87e470862701ee 0x99e165894b0bd2 0x81c2f4821f0bc9 0xa4c14f826705e6)))) (q (q (q (w 0x26dc4b8421f83a6 0xb142b182bf0bca 0x17944db822c84cf 0x237457c85630bd2) (w 0x8b614f829304ce 0x7ae0f58087043d 0x63e1f2818f0e49 0xa3c11681c31381)) (q (w 0x1b4439d871f031e 0x1ec1f281eb0e4a 0x1ec2bd887080f7 0x27c055808080f7) (w 0x4c416082cb04de 0xa7417887190103 0x29943de8712831f 0x252c04d85d3025e))) (q (q (w 0xbc417a82130262 0x63c38c8b830466 0x1bba098c07b0dde 0x1ed20c7c07b04f6) (w 0x15c41f589971352 0x24040d982c10ada 0x152c52341eb867a 0x15b42b889f9132e)) (q (w 0x1c5438781b303d6 0x217a0d9c29d0e32 0x12ec2848527033e 0x7ae19e8a4916ca) (w 0x1c4c0e186910db9 0x4c4149828f03d6 0x1c640c7870f0366 0x1ee03d86ef0e2a))))) (q (q (q (q (w 0x2e400683d71401 0x2e62d681cd029e 0x15ec043857d1381 0x5c60f981708263) (w 0x210c4d684811249 0xcf406a894714de 0x2adc32a418f9482 0x2bc0e286730ee6)) (q (w 0x6ce24685ad0162 0x1dfc05c8437024d 0x234c113867302e6 0x6cc56e80d30caa) (w 0x1bdc246857d0db2 0x1ec09886ef10e2 0x5bc3af404b8096 0x228203dc34101be))) (q (q (w 0x12aa05cc1410f1e 0x269c4c38955013e 0x2e605c88b900f6 0x1c742bd83e502f1) (w 0x1c4206fc57b07ca 0x37c38a870f0eb2 0x15f436e40df8af6 0xcf42d88aed024f)) (q (w 0x37c368805507ca 0x239a025c57b0096 0xa8431a40df8782 0x50628384d88263) (w 0x2ad20b7c1c11625 0x1a943c181550546 0x5e622488a482e7 0x194a0d9c1c10cb5)))) (q (q (q (w 0x4c434141c5956e 0xe440f182548263 0x53c26c84dd0066 0x12a10fc225039e) (w 0x66453c404b8af2 0x11c452d82d701c6 0xc2df40e38eea 0x27c25440038bba)) (q (w 0x34c49d801b01ea 0x66611d88b913be 0x20614e808105e1 0x27c40d81f10061) (w 0x1dd44f580db0156 0x78e1c881e28063 0x85c049c7410125 0x23943c24217919a))) (q (q (w 0x2afa116c8f101be 0x972133c619055a 0x179205ec0bd1122 0x9ee23182d105ae) (w 0x1bea13fc9270095 0x8b438e428b810e 0x8b602583e50af6 0xf9401d82170de1)) (q (w 0x17fc2bd822d0096 0x1b7201dc1270af6 0x174441f41278b06 0x3361f980cd01da) (w 0x2df201dc27f0075 0x277c13d80f305a2 0x15540cd421781a6 0x12c04982f48337)))))) (q (q (q (q (q (w 0x151c2bd80208127 0x9ee1f2803b045b 0x2cb2116c3e50459 0x7542ca427f8476) (w 0x24c13d41d58b32 0x82c44c88f88127 0x24e049804b0402 0x90e01d859d0485)) (q (w 0x24e01d80930459 0x312116c57d0ca5 0x25545c040c58eca 0x9ee11b8911130e) (w 0x90c025428d8c22 0x24c38a857d0dba 0x12c49386dc8487 0x12e12185810126))) (q (q (w 0x17da049c0610429 0x165a033c06700d2 0x2b8c33a406982ba 0x344065805d0b8a) (w 0x57657e80f101ee 0x4c005800f002d 0x5e404f838e8017 0x3c411b80df01ea)) (q (w 0x2554543400f93ea 0x27d404f8237130e 0x4e069807b1172 0x4cc0a787bd0e51) (w 0x2ec2a0825b051e 0x85613e86f282f3 0x90e5478a250f25 0x68213ec62706b5)))) (q (q (q (w 0x662152c1ff00a2 0x22cc40d40138026 0x158c2e6850a8557 0x6bc4a982fc855b) (w 0x12c404980f4835f 0x57413780ab013e 0xa743ea82f103da 0x34409482188127)) (q (w 0x24e430880f5013e 0xb2c09c415d80ca 0x183c47582f505e6 0x8dc44c898706c6) (w 0xa8414341ed92aa 0xa1e2be86e08433 0x1e4a158c29d1065 0x182215ac8550b52))) (q (q (w 0x136215fc34707de 0xd043cd42c1839e 0x9c19442cd8676 0x121c245812c85b3) (w 0xb2619082c8825b 0xb7600582230f95 0xb8614a82a30bc9 0xaba173c46b0599)) (q (w 0x2c11c42af8016 0x6600580188473 0x3a2174c00b0965 0x2c0eb40e98016) (w 0x60e005818283af 0x542177c00b0d61 0x2c01741518016 0x9d60058274805f))))) (q (q (q (q (w 0x25a0a4c00b0291 0x7040d0400b8016 0x58c05f8194812f 0x17e18b805e817f) (w 0x122c096845d0019 0x68c0c281aa801b 0x8fc16c827c825b 0x184c30189db0212)) (q (w 0x141c160410988a6 0x16cc59c827482c7 0x88c0bf81a2830b 0xbde18c84dc84eb) (w 0x3ee23d80fb0859 0xbee44e824b0b35 0x1cc217fc1f309d9 0x10c01a430193c2))) (q (q (w 0x179401482aa860b 0x1d8c05c87448053 0x1b7a05cc1990602 0x1f0a155c7210b02) (w 0x16d434180e904f2 0x1bec37482230f46 0x62c05c82799356 0x2e439686ea8603)) (q (w 0x20437e43018602 0xd0402b835c860f 0x9e60c582788613 0xf2c59582e7156d) (w 0x1a14074866707a6 0x1d14111866f0b6a 0x9e43a286eb060e 0x1b82074c0b90602)))) (q (q (q (w 0x1cac07480b90b02 0xbe407340b981d2 0x1cbc13cc9ef10f2 0x2e607487310172) (w 0x10415f40e9851a 0x34429482be8083 0x10340aec11302ba 0x19407a8939015e)) (q (w 0xd8c124810e857f 0x1b9c11887c50c2e 0x278415f871d075e 0x24e407a809f0252) (w 0x1942c282990c22 0x17141828192821f 0x16642f4824b0c0a 0xdc457f42bf8bc6))) (q (q (w 0x43c39742e7840a 0x2a3c1d08282821f 0x27c15f8425059a 0x1943088939015e) (w 0x43c56688790b0a 0x20c414c8b5705ce 0x3a439787310b0a 0x3a05cc0b900ca)) (q (w 0x3a605c857b0152 0x1bc406482e503d1 0x15ec3908081001e 0x3a607480b900a6) (w 0x38e4f580ab01c5 0x2e42bd80530e49 0x171a074c28d01d2 0x32c1b1861303ca))))))) (q (q (q (q (q (q (w 0x10ec4aa800f01be 0x1c941e683090fa6 0x32e2368924801f 0x2e42bd8759001d) (w 0xefc141400f81d2 0x15e439540df8672 0xd8a074c00f0172 0xae44d483eb1436)) (q (w 0x1da407c87791176 0x43e19e856301b6 0x1cbc2bd871d050e 0xcf4435876083cb) (w 0x2e40f280e883d3 0x1104084400f801e 0x15c42e40b99422 0x27d407880f5013e))) (q (q (w 0x4262bf88f681d3 0xd54074804101ed 0x4940144041877e 0x20c42b181f70286) (w 0x1dec08440298b0a 0x3c40c385e481d3 0x19c2092c15501ee 0x49404d8a370b06)) (q (w 0x16140148b911062 0x2ea2074c41f01d2 0xaaa074c0e90332 0x3a607487270052) (w 0x2bc38a85810db9 0x3a40148b91024a 0xa62c28831001e 0x35c0a1c5810dd5)))) (q (q (q (w 0x2bc35180f700ba 0x3a4014873f0e36 0x15fc33f4029801e 0x35e20f840508be) (w 0x29c06b815d0e35 0x24e407a809b015e 0x9240b640d780ca 0xd402184550326)) (q (w 0x180c30a85bf0c3a 0x27c03285e50bd2 0x19414c8831057e 0x35c0074043813e) (w 0x1042b040d78052 0x141c26f83190fd2 0x10c31b82fd0266 0x2bc04f81290e3e))) (q (q (w 0x194308893901ea 0x1c9c2c28b5705ce 0x124c014806501ae 0x22e45d44029801e) (w 0x1c6c51a86848083 0x10404d80af014e 0x10624982790e4e 0x57c028817b02e5)) (q (w 0x27d4079813305ae 0x34c3c189df1276 0x3a021c4e10476 0x442014c0290082) (w 0x9fc10b40418af6 0x106020802881af 0x1bc456e81b30085 0x15f436f40438102))))) (q (q (q (q (w 0x24e42bd804301d3 0x91a021c0410052 0x289459e80850b0e 0x17943dd8b971062) (w 0x16fc16b82d105c2 0x3a411d807b13be 0xec2bd83f10926 0x19406b80e8810b)) (q (w 0x2ac053809f010a 0xa42bd80410086 0x88c04b4029801e 0x1bf4333805102fe) (w 0x3cc004873f0dd6 0xf9406a801d13ce 0x15241af404193d6 0xb6422a858b0c4e))) (q (q (w 0x52c302861d0bca 0x143c14e83e50092 0x1ce2021c50d0a12 0xa6c021873f0582) (w 0x141c284823f0266 0x46c3f5824f04a6 0x5542498041053a 0x15c440a40418fda)) (q (w 0x35443b80f30087 0xa40078041021e 0x126076807e8083 0x214c309883506b5) (w 0x2161f2829900ff 0x2a3c19c83bf06b9 0x50a04bc3e511c6 0x35e00e873f0062)))) (q (q (q (w 0x16241e3850d0335 0x1941f2808500fe 0x2ac53780e981be 0x7406b80f3813e) (w 0xb7a00ec0290082 0x22743c98111884a 0x4a609488e3052a 0x4ec2848825027e)) (q (w 0x19406f801d1136 0xa404f80ab01ae 0x189c312401d8082 0x2b542c38455012e) (w 0x26842848863063a 0x21206bc29d07ca 0xae42408571102a 0xcf406a894710ee))) (q (q (w 0x4ce0878a6f010b 0x260417d819f151d 0xf9425d850916ca 0x2a0c01a413f867a) (w 0x7409f81328287 0x10405580a7013e 0x76014800f0926 0x1063ed804310ed)) (q (w 0x10e3388b8b0ca5 0x4ce37282c10dc5 0xc42be8b590ca5 0x5762bc86e48297) (w 0x48c0e0808f0062 0x1bda018c5b10296 0x3c2bc80310102 0x185a018c029003a)))))) (q (q (q (q (q (w 0x188c20b8577019e 0x924074858707d6 0x19455c8aaf0496 0x1fb2040c09f0156) (w 0x142409440cf81e6 0x814067889b0276 0x2ac04f8081041e 0xc403280df0fda)) (q (w 0xc6014801d0b3a 0xa4018810f169d 0x35401b81e88103 0x23c040845f0216) (w 0x16c411681230382 0x43c00e803b081a 0xc419e8849001e 0x26a4547401d8052))) (q (q (w 0x14345ce8573006f 0xf9408d87eb049e 0x2a3a040c29d067a 0x188c15b85251436) (w 0x1d8443b88430572 0x50a047c33d07ca 0x26a405c40cf81da 0x276c07585730a12)) (q (w 0x3a619e83e5014e 0x20445d80ab0091 0x23c33980d901ae 0x29041f282b101d2) (w 0x2c2c01b4049867a 0x93c4148573173a 0x21201bc33d07ca 0x29bc06a89f503d6)))) (q (q (q (w 0x43c5208155006e 0x90a01bc1030926 0x14942938a1b052a 0xae4047857507d6) (w 0xcf41f288771086 0x2ac09f80ce8103 0xf942498081006e 0x740248103067a)) (q (w 0xc4014800f0926 0x2e406a8080803b 0xcf400e80df159a 0x124c01483e50062) (w 0x15fc39e401d801e 0x16043744029803a 0xde39e89eb0063 0x206c0f8845b14f1))) (q (q (w 0x27c05580db0eea 0x1c9439e8031006e 0x1c94513801d0052 0x1702014c01d0052) (w 0x7439281d30af6 0x1e4c48087888063 0x11e409586ff10aa 0xde0aa833d02a6)) (q (w 0x16c443f857d0dd1 0x178c51282728093 0x1af4547807f0aea 0xd8c05580a704e2) (w 0x11e409580370c26 0xde520833d02a6 0x1d14024818f0df5 0x124c01883e5006e))))) (q (q (q (q (w 0x3e014801d001e 0x1baa00ec0210e4d 0xc3a010c6df0af6 0x18443f840298306) (w 0x4ec3fc882f00ca 0xde4fa87008063 0x10ec1d081f50f55 0x1f0c24b87810e9a)) (q (w 0x1262c28477116a 0x2b3a03fc68b0981 0x1b82040c2a30a26 0x3c2a389e10092) (w 0x1262a38048810b 0x124047c5830e39 0x652024c00f010a 0x2162c28189152e))) (q (q (w 0x1bc205cc5810e55 0x20e00785470106 0x10e09081230085 0x16cc2b389c90309) (w 0x35c1ef81c481af 0x1b7405780b10ce2 0x16cc0e380430022 0xf436c40b183ce)) (q (w 0x278436f86e50162 0x20a01ec049001e 0xf4058c0490b06 0x4436e403d92b6) (w 0x1b6402180af0b66 0x3c04189e101ee 0x256c01e80650092 0x28ea058c0b10093)))) (q (q (q (w 0x1ddc1c282c30062 0x2c414e89970da6 0x8d4042804904be 0x3c2a3803d00ca) (w 0x120c01b40318b0a 0x3c2a3803101aa 0x1bf42bd86f08063 0xf62c18726806f)) (q (w 0x4c01040498afa 0x26f418740138092 0x484008871b0eba 0x1a1400987310b66) (w 0x71c02480210ef6 0x4e00e857b006e 0x21614680498a8e 0x4840088abd0e35))) (q (q (w 0x1cc42d98b570d0a 0x742bd8049010a 0xc40078547006e 0x1c742bd87308093) (w 0x6942a38092810b 0x1260078049053a 0xf94375800904e9 0xc42058c73f01c6)) (q (w 0x1dd415e802f0052 0x16cc16e81210dd6 0x79c0e380b10e62 0xa639f86fd0d0a) (w 0xbe2bc80530e55 0x294420d82d700e5 0x119411d87751276 0x48422f89d30dca)))))))) (q (q (q (q (q (q (q (w 0x1bdc33f827705ba 0xa4017804b01aa 0x3c02480311396 0x3c4e580290af2) (w 0x24f2014c0490062 0xbd4137809f0596 0x27d44f3805705e2 0xa7406a87db152a)) (q (w 0x12400785470052 0xad2014c049144e 0x125423b823712aa 0x1bfc0aa802f8b0a) (w 0x1fc0d740318052 0x18dc17e85e30876 0x214c13e4049847a 0x288421d82cd0c26))) (q (q (w 0x2ac05784950102 0xbc2c28955013e 0x27c05784950092 0xc4017c58512aa) (w 0xc600785470052 0x12607786ff0249 0x1c74039c5830dc1 0x19da018c9e10062)) (q (w 0x10a03fc6dd05ba 0x29c03f80110b06 0x16cc4f08049015e 0xa400780310106) (w 0x19cc51a86f28063 0x2bc053802f0dde 0xc437880490136 0xbe014800f0a8e)))) (q (q (q (w 0xc62d981210021 0x3c2a3802f0025 0xd040ce80348027 0x179430285c50c4e) (w 0x17141a08034805f 0xbc2f440438c0a 0x151c0498012805f 0x15c01a4013801e)) (q (w 0x17442ea85b90c0a 0x21dc01f81708093 0x15cc2ba8a4709da 0xfe19e814504a2) (w 0x1a944fa81d103f5 0x55452080db0f06 0x291c0b884ec80ff 0x94c12882a30ae6))) (q (q (w 0x402e835b004e 0x3aa013c155067a 0x12401f82a30dae 0x55403f8071004e) (w 0x151c52083e5067a 0x24dc49240278a3a 0x1d84421890107d6 0x36c3ba80f90ef2)) (q (w 0x249201fca41067a 0x15c41f583ab05fe 0xcf43b088771086 0xfbc50c40499482) (w 0xfc02480d9019e 0x151c28e80270156 0x3c00983e5067a 0x9e49c80138052))))) (q (q (q (q (w 0x235c467842b10b1 0x8f41a0800505aa 0x22ec04840058b1a 0x1fa41bd80d111ae) (w 0x3d401780050506 0x2fc04f80ab015e 0x20bc021400580ca 0x2bc03288af0bd2)) (q (w 0x168a01fc09f0156 0xd427385a512ba 0x22ec12686070ade 0x28fc0c989350396) (w 0x1409a81f91572 0x1603280ab015e 0x1c6c018828d0e61 0x7401b857b0d0a))) (q (q (w 0x1405380af0a8e 0x22bc1008194800b 0x27c0558065007e 0xc414884ca8063) (w 0x932002c0ab000a 0x7e455c81cb155a 0x3c0138005026a 0x1600980650052)) (q (w 0xdec23c823106c5 0xcf4141809514b2 0x9c06a8048804f 0xa400980050a8e) (w 0x15ec38f4005801e 0x15ec3a2400f8e72 0x12c36540138e4a 0x1a142bd8678804f)))) (q (q (q (w 0xc6025871a8053 0x1bc201ac4490821 0x1bc201fc71d016e 0x12c2e4404380aa) (w 0x23fc1d083588093 0x1fe0f987aa80ab 0x2492040c9ff0a3d 0xb145b68a4108ce)) (q (w 0x36c3fb833d0ab6 0x24e06181148107 0x4b40d5812300d5 0x16cc00884fd0346) (w 0x53c2bf81cd038e 0x1372035c005044a 0x53c0e782c103c6 0x6dc11c4095800a))) (q (q (w 0x13c02682570342 0x110407d404d800a 0xbdc03b404f87d6 0x27e05d825a80ef) (w 0x8940e381bb0345 0x1d8c39781cd037a 0x31a053c005029e 0x21c01b40ab844a)) (q (w 0x6aa058c0a7015f 0x2c411280c78ca2 0x15ec03b8667044e 0x29c00981cd010a) (w 0x29c0f08005029e 0x29e2bf872a80ef 0x2c61f8876301ce 0xf8433c80ab0de1)))))) (q (q (q (q (q (w 0x2c438e83cd12de 0x2c60028077029e 0x2bc055c0050155 0x2141e6896f0052) (w 0x140a780770162 0x15c001861280ef 0x255408380f50036 0x20e06d84670106)) (q (w 0x1d845b689010195 0x1bdc19e8a4111de 0x36c23386fd0af2 0x96a041c85b0106) (w 0x14452580af8136 0x53c0e681c70356 0x2a1a058c005044a 0x25540838563013a))) (q (q (w 0x2c43418769014a 0x53c23380830156 0x20e002807701b6 0x1bcc2bc86910e55) (w 0x20c398872f0162 0x7f2041c07710b6 0x29407a809d103a 0x1406d83c90ed2)) (q (w 0x32e0298076814b 0x16439540cf837a 0x6ac0d081cf02be 0x279c32e81c100ce) (w 0x32c067822502f2 0x1dc06d80830a8e 0x5aa02cc005029e 0x121423e84e70256)))) (q (q (q (w 0x1d3c38485bb15ba 0x10744988a5e80ef 0x279c07b80c90136 0x3f2041c41f00c2) (w 0x21c01b803f00ee 0x16424983f1097e 0x24e00280928197 0x1d142bf80770e79)) (q (w 0x32c05b857b00d6 0x124c12f83f1097e 0xb1c33540b780b2 0xfc4067c8850197) (w 0xa3c5b9825c81af 0x1bdc1608507159e 0x366002814f045e 0x15e42d6887f0ded))) (q (q (w 0x2c406b80d90dfa 0x35e00282568163 0x8bc56781630e79 0xbba06cc005029e) (w 0xa3c06c87451562 0x279c332812301ae 0x2c404386fb044a 0x124c0a780b701b6)) (q (w 0x39a058c00500b2 0x29e205bc49307e2 0x2e4400d88dd0ac6 0x36606982db0b76) (w 0x22e205bc585016e 0x2be0028225015e 0x53c04380b7006e 0x25458f40b7800a))))) (q (q (q (q (w 0x14060814f0582 0x32e1f880ca81bf 0x752071c85b016d 0xfac2928aab151e) (w 0x2db415c8a1b1202 0x3a619e88ef10ee 0x52403382250ca9 0x6e40ec8181005a)) (q (w 0xc6428d810110ce 0x25413183910d0e 0x151c0a781cf0582 0x22c479402d800a) (w 0x21dc15c8a1b07d6 0x19e06d833d1482 0x19842d882250015 0x279c033873f0dee))) (q (q (w 0x36c04380e3005a 0x12fc02c80b1016e 0x27a02cc00507e2 0x7544ac4067800a) (w 0x11344b788e90f8e 0x162045c58512a2 0x9145804059924e 0x9142b04095951e)) (q (w 0x1f1c0ea895306fe 0x114c3e3409f8b0a 0x16c400540b18a1a 0x2ac03a400b800a) (w 0x164010814f0dc2 0x1f4c0454075800a 0x8403a8671089a 0x14c02c86e1097e)))) (q (q (q (w 0x1fa203ac0590dc2 0x9ec1f9802509ce 0x22e48889390226 0x1f424c8469013d) (w 0x190425340b780ca 0x255430784770116 0x10ec032807d0b0a 0x26ac25f8021016e)) (q (w 0x16437080750042 0x1d602c86e100a6 0x2b3c22984d51475 0xaec071c7b30eee) (w 0x1ac37286d904c2 0x19c425f86e90afe 0x1401086df0362 0x1b6415d86c680d7))) (q (q (w 0x212c232804c81d7 0x15fc03386e5002e 0x53c03580eb044a 0x107c04981b10b0a) (w 0x16401080750dbe 0x2ac5a3404d800a 0x1b92035c005029e 0x2ac36c8579031e)) (q (w 0x24e00286eb029e 0x10620680a90081 0x141c08f82110ca5 0x104372813301be) (w 0x1b6403580930a8e 0x53c25f845f0156 0x624071406b800a 0x161433888390576))))))) (q (q (q (q (q (q (w 0x13f402380168127 0x71c03381ab0346 0x73404986d9044a 0x140a784bf0a8e) (w 0x1ddc2208420808f 0x20e415d82070f66 0x222a049c6710162 0x183c480834514fa)) (q (w 0x11e419e89ef0a46 0x2c4049802d0dca 0xfc402386e9075e 0x104372402d8ce2) (w 0x1ac01686eb0af2 0x1d402c804d0926 0x2b3c2298a3a805b 0x82c10087b30eee))) (q (q (w 0x11e33888390576 0x26c04181570019 0x4409189390ca6 0x151c02386d90b66) (w 0x1b7c0d88021097e 0x39c084400d800a 0x8436f800d0dd2 0x1d4249805907e2)) (q (w 0x289c016400d805a 0x75c022400d801a 0x5f411981a3034e 0x15f4393402d800a) (w 0x1c944b980e7008b 0x16041f887210cf2 0x5c0e1802d039a 0x3042a1814f00ce)))) (q (q (q (w 0x141198583025e 0x20e415280f6808f 0x11a026c0050466 0x8cc097809b152a) (w 0x139c0894047800a 0x8c1f987e902ea 0x177405a8001004a 0x3d42f280890b96)) (q (w 0x24e4489892b0f66 0x1bca000c00500ca 0x1bc437b81b10116 0x40c2c083f10002) (w 0x8e002804700f2 0x1e401b81ed0109 0x16400680470046 0x6c40224025800a))) (q (q (w 0x1640068023004a 0x40144023800a 0x160c33c40258432 0x2dc2c1801c808b) (w 0x372035c4bf089a 0x171c46b88c9052e 0x34404e820d0bca 0x3d4461865b099e)) (q (w 0x1f417481231272 0x1c7437880bf0b0a 0x1ac2c18721003a 0x1403285810a8e) (w 0x1ae4b9806a80eb 0x1aac00580e70e4d 0x18c38e86f10cb6 0x1ac2c187210e4a))))) (q (q (q (q (w 0x8c012804500ea 0x34023858107e2 0x2b3a011c00500b2 0xe52012c77703be) (w 0x2c42c28873009e 0x289c0114045875e 0x1f1a006c00d008e 0x1d8c38d40238282)) (q (w 0x1bc04c800d0096 0xcc12a4047801a 0x3444a822500b3 0x18e00281cd029e) (w 0x1ae2ca8a070b31 0x166002800d00b1 0x962037c00504b5 0x143554075800a))) (q (q (w 0x216002825c8107 0x2ea045c0050181 0x140614093800a 0x2c600282a88157) (w 0x8e205ac005055d 0x1415940b7800a 0x30600283b48177 0x1f72061c00507b1)) (q (w 0x1424f40dd800a 0x38e002883e81bf 0x2aa2073c00505d1 0x140d840eb800a) (w 0x3be002844281db 0x264a079c00506dd 0x1438540f9800a 0x236002808c81f7)))) (q (q (q (w 0x225203cc00500f1 0x1400340fd800a 0x1b6002806c800f 0x98a080c00502a1) (w 0x140a74107800a 0x43e00282248217 0x8ca08ac0050299 0x140e1411b800a)) (q (w 0x4a6002812e824b 0x87a08bc005022d 0x1405e412b800a 0x1600280cc817b) (w 0x1e24149829f0501 0x1f8a066c7470e9a 0x734031867b08a2 0x4b600687110216))) (q (q (w 0x4be16980f30049 0x21c37984150259 0x3402587310b0a 0x1b0a096c0470e5e) (w 0x9ac2ba8241000a 0x4b4053400584ca 0x21ec38e40a7808e 0x1c440258731014e)) (q (w 0x212053c047001a 0x136401985070f7e 0x71c0634033801a 0x42c00686ef021e) (w 0x4741ac40c7839a 0x6440d484e703aa 0x2b7423e85bb00f6 0x23742c285a701a6)))))) (q (q (q (q (q (w 0xb6c06387890a5e 0x4b621f87e280f7 0x16ea03dc08700f5 0x169c3c483ab00fe) (w 0x113c03d82db0b0a 0x42c2c2812d0046 0x8e04380c7039a 0x18c02c8bb10051)) (q (w 0x31c0118037021e 0x734085840d010e 0x5842428a808047 0x237c53888dd02ca) (w 0x34c16d85bb0e9e 0x724097800480b3 0x228c03e8ab3017e 0x160b38065036a))) (q (q (w 0x10a011c9270045 0x3402586cb01fe 0x8e05380870046 0x35a031c2eb0516) (w 0x13a203dc10f01fa 0x10f452688ff14ee 0x1a0c4038451028e 0x42c095873d00f6)) (q (w 0x16203dc00d0e32 0x18c37d807b000a 0x340118719097e 0x17fc011840d0026) (w 0x4e00680230e32 0x42c0e685850065 0x27a011c0130dd2 0x38a019c361089e)))) (q (q (q (w 0x1662eb85c702d2 0x18e41b1843f00d5 0x2b4050805880c7 0x1642bf86e480b3) (w 0x1f4019806301ee 0x1b74011858500ca 0x8e25f800d0026 0x2702019c0fd00e9)) (q (w 0x8e009800d0046 0x4c011804b0dd5 0x8e4f88013801a 0x4c011858501b1) (w 0x11444b3884c8047 0x2c843da82ec80b3 0x8e493802280c7 0x35a035c04b0e4d))) (q (q (w 0x43c018810b0eba 0x51c02c4075801a 0x1cfc03a8b0d0052 0x12c04386fd0256) (w 0x3401880130a8e 0x8c01883e50046 0x6b2011c927001a 0x166291810500be)) (q (w 0x76c08f843700d9 0x141c1c883310576 0x1b940e7810709b2 0x81c147865300b2) (w 0xb3c363821b0426 0x42c02386e10f62 0x8c006804b0026 0x121403180fa808f))))) (q (q (q (q (w 0x21e41338b9105aa 0x1b74081858513de 0x4c2918023001a 0x18d4153870280b3) (w 0x16144f78879037e 0x1b9402c86710a46 0x42c02386d90256 0x3436e80130a8e)) (q (w 0x103401180210046 0x148c2c289dc808f 0x3401186dd008e 0x8c20680210026) (w 0x8c4e080230212 0x8e2c18013801a 0x11040a987b300d1 0x16143bb82f508a6))) (q (q (w 0x1c5438784bf0062 0x8c0098581001a 0x1c640e6802d011a 0x46c094810b001a) (w 0xb60098125051e 0x5dc0e680b50261 0xaf4028826d0356 0x3240ff82f101ee)) (q (w 0xa3c08580f105ea 0x46c094809b024a 0x68a016c02d0026 0x11e0e380b702ee) (w 0x3438c86ef039a 0x4c092811b0216 0x46c0234051805a 0x1bc41f28050808f)))) (q (q (q (w 0x4940e680470046 0x17fc01680130216 0x9a016c0510046 0x494147800d0d8e) (w 0x402013c0230026 0x6dc0bb81a10056 0x42c00686ef016e 0x4c08d8129024a)) (q (w 0x8843bb402b804e 0x11e1f286f10e4e 0xb42a3800d0075 0x4941478046805b) (w 0xac01180270026 0xa840004023805a 0x97c25f8913004a 0x4c01887b31256))) (q (q (w 0xc4465800d0046 0xbca000c00d0046 0x24fc48488991322 0x600080231226) (w 0x1c3a012c00d0091 0x9e009800d0b06 0x4c2c1896d0e39 0x160c0214027804e)) (q (w 0x9c0098001001a 0x451380228003 0x4c2c1806a8003 0x4012800d0002) (w 0x62c3b186d88003 0x2ac00b400d842a 0x45403740138126 0x62c04740238156))))))))) (q (q (q (q (q (q (q (w 0x160c3784025801a 0x194a006c00d004a 0x19a415e816f12c6 0x1d8c338847701fa) (w 0x344638583021e 0x9e0458032804b 0x16fc015c9810c25 0x15cc47980390036)) (q (w 0x16ec46e848508fa 0x34c16d874f0ede 0x1b840008729005b 0x374012c0250b06) (w 0x249c01240338002 0x1b52012c03300e6 0x22dc1208573064a 0x7cc3a7847d090a))) (q (q (w 0x16ec16d80d314e2 0xe6012805a8067 0x1e433c859d1041 0x1c3c11088b48077) (w 0x1c7401c86df0076 0x216c006c025001a 0x3423780c4804b 0x9e08780268073)) (q (w 0x2e201dc9d10ce1 0x1b8401c800d0a3a 0x1da006c039004a 0x96006849307e2) (w 0x197c33e875d0455 0x43c0698add11a6 0x21c37a80050b66 0x3439b80250e26)))) (q (q (q (w 0x15fc39940058002 0x16000871f000a 0x462012c0ad099d 0x16000871f000a) (w 0x216c00240399076 0x48c5ac865e808f 0x1bd402386e301ce 0x1400687370072)) (q (w 0xa143c940058002 0xeac23e80cd0073 0x1ec43c4874d0312 0x161438b87b3059e) (w 0xe434e4047800a 0x7cc2b982411232 0x16ec3b7848508fa 0x161400287090e9e))) (q (q (w 0x1bbc07686728073 0x1462c186d88093 0x18407b809b022d 0x442c181230ca6) (w 0x342d98585083e 0x1660288127021e 0xc6425085f10fd1 0x26c0648407080a)) (q (w 0x107c008893901ea 0x1442d9812700ca 0xe4023800d00b2 0x38425d80f88023) (w 0x2a8407b40518592 0x4744f3806101a2 0x246c1b185d300a2 0x1f344e180df00aa))))) (q (q (q (q (w 0x4400283250236 0x401c80470db2 0x270c02a878480b3 0x11c02c87cd00b7) (w 0x40088005064a 0x3f4114801880b3 0x71c08785b30242 0x279c01280f68033)) (q (w 0x186c02883d500c2 0x15448d85f50ba6 0x43c18f89c301be 0x14192800d0926) (w 0x16a012c01100b2 0x441928025063e 0x11c3784011800a 0x160404040258022))) (q (q (w 0x30c05d85210606 0x24e44f3809b0226 0x39c091803f0cb6 0x9417585b30106) (w 0x124c00880390dbe 0x74a008c001001a 0x4600887250072 0x120c53788d70569)) (q (w 0xa140a989190022 0x4400285850976 0x235c3ef8810804b 0x442418a6d128e) (w 0xe42b889188073 0x1400880251446 0x2140ee8158800b 0x4045810d017a)))) (q (q (q (w 0x1f1c1c089888023 0x15342a5860d0122 0x1d343c48139090a 0x1b1c3d88b9113de) (w 0x960028585059e 0x1429187090dc5 0x14291818d0002 0x103c01980488073)) (q (w 0x9400686f50db2 0x1201fc001000a 0xe4371858501b2 0x3b438a40478002) (w 0x34207867f000e 0x43c023857f000a 0x1b8a01cc039007e 0xfe0008039124e))) (q (q (w 0x3cc09b820f032d 0x19404a85f90e9a 0x243400684930066 0x29cc2c285091526) (w 0x1401c803f081e 0x3b414486dc8067 0x3420780330ce2 0x29cc2c285091526)) (q (w 0x160c01c803f000a 0x48400880268067 0x10dc147840f0cf2 0x3402187c7159e) (w 0x1c7c28480250de2 0x9600080050066 0x216c37140339076 0x39201cc001004a)))))) (q (q (q (q (q (w 0x103c21080eb048a 0x2a4c00683e50926 0x9428485850a56 0x9c338403f800a) (w 0x103c01686d91382 0x9420680050072 0xb401c40438066 0x19c40908010805b)) (q (w 0xb436c89c1081e 0x2434539828f086e 0x1400680430072 0x460198025081a) (w 0x1c4c03c80450cf9 0xf9400284930dea 0x440198025001a 0x235c01f400d8002))) (q (q (w 0x34486848314de 0x160128033000a 0x3600280870041 0x33a008c0870dd5) (w 0x96006804107ca 0x4c342817d0099 0x24037809b0116 0x15f400283f10236)) (q (w 0xf9401e4013804a 0x4c016c0310096 0x42009c005004a 0x32c0254011800a) (w 0x1cca012c00d0022 0x1de41a980f90af2 0x175413485730aea 0x27440e88f514f2)))) (q (q (q (w 0x3c407a897d0036 0x3400980db004a 0x572006c0010022 0x3600680110026) (w 0x1400680130ea1 0x1bac00480ae801b 0x4e002800d0dfa 0x6446a40258132)) (q (w 0x66002800d0dfa 0x4c00c80070e89 0x1ce437580250e62 0x1400686fd021e) (w 0xb8c00a40078002 0x5c05b817d036e 0x2401180c100ce 0x3437e810f0062))) (q (q (w 0xb2009c005000e 0x14003801307e2 0x34029801c800f 0x4e00280070af6) (w 0x56191801f1141 0x1b6437a8509108e 0x4006857b0de2 0xa200bc0070026)) (q (w 0xd200cc00512de 0xeac10e80ef0be6 0x15440f7820305be 0x14244f3895f002a) (w 0xec06d80a50cfa 0x3400b80270032 0x40188013079a 0x15e437b4013800a))))) (q (q (q (q (w 0x16b400686d910fe 0x15ec00e86f30df6 0x56002800d000e 0x1b842bc887f0e55) (w 0x1b8c43f8732802f 0x21fc13b40198002 0x7c03886e4803f 0x2c2bc80a90032)) (q (w 0x342bd801d002e 0x140038ab1021e 0x2c200ac013002a 0xc742c780e511b2) (w 0xc24085fb0c26 0x142402e805705be 0x3d40068a6f01b6 0x36c37a810301d2))) (q (q (w 0x4006857b0de2 0x260419189448007 0x29044a18505067a 0x5e28484bb16ca) (w 0x1e5c24085730055 0x27431385df05be 0x23cc2b182ad0036 0x5c06d8a95009e)) (q (w 0x1bc40018673002f 0x400686f50af6 0xc8c08880968007 0x1b6200cc86700c2) (w 0x1c009800d0006 0x2c0514003802a 0x142bd80210e3a 0x2c4f3865e8037)))) (q (q (q (w 0x4371872901b6 0x7e14b87d8803b 0x64101820901dd 0x19ec005864b110e) (w 0x3406d80170a12 0xce429b400d821e 0x15441018209067a 0x194c1e888871092)) (q (w 0x19c4370801f0016 0x6c00e8509001a 0x1c001810f004e 0x1400a80130062) (w 0x12a001c0070afa 0xe003800307e2 0x14001858302b5 0x4f401740078022))) (q (q (w 0x22439084bb12fe 0x3c53f80f701ea 0x14000800300ca 0x1c2bd88990af2) (w 0x82003c003144e 0x289c0028003124e 0x2d6c037400b8006 0x1c01b80830012)) (q (w 0x15f400280030016 0x19407a80d50016 0x261f880078006 0x4004804b0e71) (w 0x2cc3c2400b800a 0xc9438380651386 0x1400180070016 0x4804b0002))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h16 h28 h33 h36 h44 h52 h53 h60 h62 h64 h76 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u59 := (R u123 Z2999 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1187,Z2158,Z3632⟩,⟨Z401,(R u21 Z1452 21),(R u15 Z2400 15),Z3956⟩,⟨(R (R Z670 u69 69) u79 79),Z1645,(R (R Z2699 u100 100) u124 124),Z4084⟩,⟨Z972,(R u37 Z1910 37),(R u123 (R u121 Z3040 121) 123),Z972⟩⟩,⟨⟨(R u1 Z40 1),Z1206,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3703⟩,⟨(R u12 Z463 12),(R u62 Z1516 62),Z2465,Z4003⟩,⟨Z819,(R u36 Z1727 36),Z2806,Z4126⟩,⟨Z1036,(R u37 Z1961 37),Z3231,Z1036⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1248 57),(R u62 Z2339 62),Z3824⟩,⟨Z504,(R u15 Z1556 15),Z2548,Z4033⟩,⟨Z903,(R u36 Z1775 36),Z2849,Z4155⟩,⟨(R u85 Z1069 85),Z2019,Z3322,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1353,Z2370,Z3911⟩,⟨(R u15 Z531 15),Z1583,Z2594,Z4056⟩,⟨Z941,(R u37 Z1875 37),Z2907,Z941⟩,⟨(R u85 Z1110 85),(R Z2058 u100 100),Z3517,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1192,(R (R Z2168 u105 105) u122 122),Z3644⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),Z2411,Z3984⟩,⟨Z718,Z1653,(R u62 Z2764 62),Z4094⟩,⟨Z990,(R u101 Z1932 101),(R u62 (R u57 Z3112 57) 62),Z990⟩⟩,⟨⟨(R Z61 u130 130),Z1217,(R u37 Z2284 37),Z3747⟩,⟨(R u12 Z472 12),Z1521,Z2475,Z4016⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1737 u33 33),Z2814,Z4133⟩,⟨Z1040,(R u37 Z1971 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1040⟩⟩,⟨⟨(R u65 Z118 65),Z1296,(R u62 Z2343 62),Z3868⟩,⟨Z512,Z1560,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4039⟩,⟨Z920,Z1809,Z2862,Z920⟩,⟨(R u21 Z1077 21),Z2025,Z3328,(R u21 Z1077 21)⟩⟩,⟨⟨Z179,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2385,Z3941⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1605 u79 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4061⟩,⟨Z946,(R u101 Z1891 101),Z2911,Z946⟩,⟨Z1129,(R u57 Z2074 57),Z3524,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1196,Z2183,Z3663⟩,⟨(R u1 Z420 1),Z1501,(R Z2434 u79 79),Z3992⟩,⟨(R u15 Z742 15),Z1657,(R u62 Z2770 62),Z4115⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u62 Z3168 62),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1223,(R u101 Z2311 101),Z3774⟩,⟨Z478,Z1537,Z2483,Z4021⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1760 u100 100),Z2824,Z4140⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),Z3300,(R u21 Z1050 21)⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2348 62),Z3901⟩,⟨(R u15 (R u12 Z517 12) 15),(R u15 Z1565 15),Z2579,Z4043⟩,⟨Z927,(R u36 Z1819 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z927⟩,⟨(R u21 Z1081 21),(R u36 Z2030 36),Z3488,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1422,(R u15 Z2389 15),Z3945⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2643 u113 113),Z4069⟩,⟨Z957,(R u101 Z1896 101),(R u57 Z2926 57),Z957⟩,⟨(R u21 Z1140 21),Z2117,Z3547,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨Z35,Z1201,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3670⟩,⟨(R u65 Z443 65),Z1511,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3998⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1712,Z2792,Z4120⟩,⟨Z1016,(R u101 Z1941 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1016⟩⟩,⟨⟨(R u1 Z91 1),Z1228,Z2330,Z3817⟩,⟨Z492,(R Z1550 u126 126),Z2487,Z4026⟩,⟨Z897,(R u36 Z1770 36),Z2837,Z4147⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3317,(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1337 u89 89) u122 122),Z2359,Z3907⟩,⟨(R u12 Z521 12),Z1571,(R (R Z2589 u113 113) u122 122),Z4050⟩,⟨Z932,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z932⟩,⟨(R u85 Z1106 85),Z2046,Z3498,(R u85 Z1106 85)⟩⟩,⟨⟨Z369,(R (R Z1444 u76 76) u124 124),Z2394,Z3951⟩,⟨Z618,Z1637,Z2686,Z4074⟩,⟨Z968,Z1905,(R u123 (R u121 Z3036 121) 123),Z968⟩,⟨(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3598,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1188,(R (R Z2164 u105 105) u122 122),Z3635⟩,⟨Z402,(R u21 Z1455 21),(R u15 Z2401 15),Z3957⟩,⟨Z671,Z1646,(R u101 (R u85 Z2736 85) 101),Z4086⟩,⟨Z981,(R u37 Z1911 37),(R u123 (R u121 Z3041 121) 123),Z981⟩⟩,⟨⟨(R u1 Z43 1),Z1213,Z2276,Z3742⟩,⟨Z469,(R u62 Z1518 62),Z2466,Z4004⟩,⟨Z823,(R u36 Z1728 36),Z2811,Z4128⟩,⟨Z1037,(R u37 Z1962 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1037⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1251 57),Z2340,Z3825⟩,⟨Z505,Z1557,Z2551,Z4034⟩,⟨Z904,Z1782,Z2850,Z4161⟩,⟨(R u85 Z1073 85),Z2020,Z3323,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1358,(R Z2379 u126 126),Z3913⟩,⟨Z532,Z1584,Z2606,Z4057⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2908,Z943⟩,⟨(R u85 Z1111 85),(R Z2059 u100 100),Z3519,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1193,(R Z2169 u122 122),Z3645⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),Z2413,Z3985⟩,⟨Z721,Z1654,Z2765,Z4096⟩,⟨Z992,(R u101 Z1933 101),(R u57 Z3117 57),Z992⟩⟩,⟨⟨(R u65 Z63 65),Z1218,(R u37 Z2287 37),Z3756⟩,⟨(R u12 Z473 12),Z1527,Z2476,Z4017⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,Z2815,Z4134⟩,⟨Z1041,(R u37 Z1972 37),(R Z3261 u125 125),Z1041⟩⟩,⟨⟨(R u65 Z127 65),Z1305,Z2344,Z3896⟩,⟨(R u15 (R u12 Z513 12) 15),(R u15 Z1561 15),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4040⟩,⟨Z922,Z1811,Z2863,Z922⟩,⟨(R u21 Z1078 21),Z2026,Z3415,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u15 Z2386 15),Z3942⟩,⟨(R (R Z560 u76 76) u79 79),Z1606,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4064⟩,⟨Z953,(R u101 Z1892 101),(R u57 Z2923 57),Z953⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),Z3525,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1197,Z2188,Z3665⟩,⟨(R u1 Z421 1),(R u62 Z1504 62),Z2435,Z3995⟩,⟨(R u15 Z743 15),Z1658,(R u62 Z2771 62),Z4116⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u62 Z3178 62),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R u101 Z2317 101),Z3810⟩,⟨Z479,Z1538,Z2484,Z4023⟩,⟨Z883,(R Z1761 u100 100),(R Z2829 u53 53),Z4141⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1986 101),Z3310,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2349 62),Z3902⟩,⟨(R u15 (R u12 Z518 12) 15),Z1566,Z2583,Z4045⟩,⟨Z929,(R u36 Z1822 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z929⟩,⟨(R u21 Z1083 21),Z2031,Z3491,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1425,Z2390,Z3946⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2674,Z4070⟩,⟨Z959,(R u101 Z1898 101),(R u57 Z2927 57),Z959⟩,⟨(R u21 Z1142 21),Z2124,Z3551,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1202,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3690⟩,⟨Z459,Z1512,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4000⟩,⟨(R (R u15 Z750 15) u143 143),(R u36 Z1723 36),(R Z2800 u126 126),Z4123⟩,⟨Z1028,Z1958,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1028⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),(R u62 Z2332 62),Z3820⟩,⟨Z495,(R Z1551 u126 126),(R u57 Z2490 57),Z4027⟩,⟨Z898,(R u36 Z1771 36),Z2839,Z4149⟩,⟨(R u85 Z1064 85),Z2011,Z3318,(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1338 u89 89) u122 122),Z2362,Z3908⟩,⟨(R u12 Z522 12),(R u15 Z1572 15),(R Z2590 u113 113),Z4052⟩,⟨Z933,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2903,Z933⟩,⟨(R u85 Z1107 85),Z2051,Z3500,(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R (R Z1445 u76 76) u124 124),(R u15 Z2395 15),Z3952⟩,⟨(R u15 Z622 15),Z1640,(R (R Z2694 u100 100) u124 124),Z4075⟩,⟨Z969,(R u37 Z1906 37),(R u123 (R u121 Z3037 121) 123),Z969⟩,⟨(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3601,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1189,(R (R Z2166 u105 105) u122 122),Z3639⟩,⟨Z405,(R u21 Z1456 21),(R u15 Z2402 15),Z3960⟩,⟨Z690,Z1647,(R u101 (R u85 Z2742 85) 101),Z4088⟩,⟨Z988,(R u37 Z1913 37),(R u62 (R u57 Z3106 57) 62),Z988⟩⟩,⟨⟨(R u1 Z44 1),Z1215,(R u37 Z2278 37),Z3745⟩,⟨(R u12 Z470 12),(R u62 Z1519 62),Z2469,Z4008⟩,⟨(R (R Z824 u76 76) u79 79),Z1729,Z2812,Z4129⟩,⟨Z1038,(R u37 Z1969 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1038⟩⟩,⟨⟨(R u65 Z116 65),Z1256,(R u62 Z2341 62),Z3854⟩,⟨(R Z506 u76 76),Z1558,Z2560,Z4035⟩,⟨Z906,Z1785,Z2858,Z4164⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),Z3325,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3914⟩,⟨Z554,Z1586,Z2610,Z4058⟩,⟨Z944,(R u101 Z1889 101),Z2909,Z944⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),Z3521,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1194,Z2170,Z3651⟩,⟨(R u1 Z414 1),(R (R Z1496 u89 89) u125 125),Z2414,Z3986⟩,⟨Z723,Z1655,(R u62 Z2767 62),Z4102⟩,⟨Z995,(R u101 Z1934 101),(R u57 Z3118 57),Z995⟩⟩,⟨⟨(R u65 Z67 65),Z1219,(R Z2299 u173 173),Z3769⟩,⟨(R u12 Z474 12),Z1529,Z2478,Z4018⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,Z2816,Z4136⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z3298,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2345 62),Z3899⟩,⟨(R u12 Z515 12),Z1562,(R (R Z2566 u58 58) u178 178),Z4041⟩,⟨Z923,(R Z1813 u100 100),Z2869,Z923⟩,⟨(R u21 Z1079 21),(R u36 Z2028 36),Z3417,(R u21 Z1079 21)⟩⟩,⟨⟨Z284,(R Z1388 u89 89),Z2387,Z3943⟩,⟨(R u12 Z567 12),Z1608,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4066⟩,⟨Z954,(R u101 Z1894 101),(R u57 Z2924 57),Z954⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),Z3545,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1199,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3666⟩,⟨(R u65 Z434 65),(R u62 Z1507 62),Z2437,Z3996⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u101 (R u65 Z1692 65) 101),(R Z2776 u53 53),Z4117⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1226,(R (R Z2325 u105 105) u125 125),Z3813⟩,⟨Z484,Z1540,Z2485,Z4024⟩,⟨Z894,(R Z1762 u100 100),(R Z2830 u53 53),Z4143⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R (R Z3311 u124 124) u126 126),(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1335 u89 89),Z2351,Z3903⟩,⟨(R u15 (R u12 Z519 12) 15),(R u15 Z1569 15),Z2586,Z4046⟩,⟨Z930,(R u36 Z1825 36),(R (R Z2882 u52 52) u184 184),Z930⟩,⟨(R u21 Z1085 21),Z2035,Z3495,(R u21 Z1085 21)⟩⟩,⟨⟨Z300,Z1431,(R u15 Z2391 15),Z3948⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2677,Z4071⟩,⟨Z962,(R u101 Z1901 101),(R u57 Z2928 57),Z962⟩,⟨(R u21 Z1144 21),Z2135,Z3557,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1203,(R Z2218 u105 105),Z3694⟩,⟨(R u12 Z460 12),(R u62 Z1513 62),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4001⟩,⟨Z817,(R u36 Z1724 36),(R Z2803 u126 126),Z4124⟩,⟨Z1033,(R u37 Z1959 37),Z3211,Z1033⟩⟩,⟨⟨(R u1 Z101 1),(R u57 Z1242 57),Z2333,Z3821⟩,⟨Z502,Z1553,(R (R Z2511 u33 33) u53 53),Z4029⟩,⟨Z899,(R u36 Z1773 36),Z2840,Z4150⟩,⟨(R u85 Z1066 85),(R u36 Z2016 36),Z3319,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1339 u89 89) u122 122),Z2366,Z3909⟩,⟨Z528,(R u15 Z1573 15),(R (R Z2591 u113 113) u122 122),Z4054⟩,⟨Z934,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2904,Z934⟩,⟨(R u85 Z1108 85),Z2052,Z3501,(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1447,(R u15 Z2398 15),Z3953⟩,⟨(R Z643 u5 5),Z1641,(R (R Z2697 u100 100) u124 124),Z4078⟩,⟨Z970,(R u37 Z1907 37),(R u123 (R u121 Z3038 121) 123),Z970⟩,⟨Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3603,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1191,(R (R Z2167 u105 105) u122 122),Z3641⟩,⟨Z406,(R u21 Z1458 21),Z2409,Z3982⟩,⟨(R (R Z695 u16 16) u142 142),Z1650,Z2753,Z4090⟩,⟨Z989,(R u37 Z1915 37),(R u62 (R u57 Z3111 57) 62),Z989⟩⟩,⟨⟨(R u1 Z45 1),Z1216,(R u37 Z2281 37),Z3746⟩,⟨(R u12 Z471 12),(R u62 Z1520 62),Z2472,Z4010⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,Z2813,Z4132⟩,⟨Z1039,(R u37 Z1970 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1039⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2342,Z3866⟩,⟨(R Z509 u76 76),(R u15 Z1559 15),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4037⟩,⟨Z908,(R Z1791 u33 33),Z2859,Z908⟩,⟨Z1076,(R u36 Z2023 36),Z3327,Z1076⟩⟩,⟨⟨Z173,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2383,Z3917⟩,⟨Z558,Z1588,Z2613,Z4060⟩,⟨Z945,(R u101 Z1890 101),Z2910,Z945⟩,⟨Z1128,(R u57 Z2070 57),Z3522,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,Z2181,Z3661⟩,⟨(R u1 Z415 1),Z1500,Z2416,Z3988⟩,⟨(R u15 Z740 15),Z1656,(R u62 Z2768 62),Z4114⟩,⟨Z1001,(R u101 Z1936 101),(R u62 Z3166 62),Z1001⟩⟩,⟨⟨(R u65 Z68 65),Z1222,(R u101 Z2304 101),Z3773⟩,⟨(R u12 Z475 12),Z1532,Z2482,Z4019⟩,⟨(R u85 (R u65 Z862 65) 85),Z1758,Z2823,Z4137⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),Z3299,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3900⟩,⟨(R u12 Z516 12),(R u15 Z1563 15),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4042⟩,⟨Z924,(R Z1814 u100 100),Z2875,Z924⟩,⟨(R u21 Z1080 21),(R u36 Z2029 36),Z3446,(R u21 Z1080 21)⟩⟩,⟨⟨Z287,Z1421,Z2388,Z3944⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4068⟩,⟨Z956,(R u101 Z1895 101),(R u57 Z2925 57),Z956⟩,⟨(R u21 Z1133 21),(R Z2086 u33 33),Z3546,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1200,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3668⟩,⟨(R u65 Z437 65),(R u62 Z1510 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3997⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u101 (R u65 Z1698 65) 101),Z2791,Z4119⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,Z1227,Z2329,Z3816⟩,⟨Z491,Z1543,Z2486,Z4025⟩,⟨Z896,Z1765,(R Z2832 u53 53),Z4144⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R (R Z3313 u124 124) u126 126),(R u85 Z1061 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1336 u89 89) u122 122),Z2356,Z3905⟩,⟨(R u12 Z520 12),(R u15 Z1570 15),(R (R Z2588 u113 113) u122 122),Z4049⟩,⟨Z931,(R u36 Z1831 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z931⟩,⟨(R u85 Z1104 85),Z2045,Z3496,(R u85 Z1104 85)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1443 u76 76) u124 124),(R u15 Z2392 15),Z3950⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1634,Z2680,Z4072⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z967⟩,⟨(R u85 Z1157 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3559,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1205,Z2250,Z3701⟩,⟨(R u12 Z462 12),(R u62 Z1515 62),Z2463,Z4002⟩,⟨Z818,(R u36 Z1726 36),(R Z2804 u126 126),Z4125⟩,⟨Z1035,(R u37 Z1960 37),Z3225,Z1035⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),(R u62 Z2335 62),Z3823⟩,⟨Z503,Z1554,Z2541,Z4030⟩,⟨Z901,(R u36 Z1774 36),Z2841,Z4153⟩,⟨(R u85 Z1068 85),(R u36 Z2017 36),Z3321,(R u85 Z1068 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1341,Z2368,Z3910⟩,⟨(R u15 Z529 15),Z1580,(R (R Z2592 u113 113) u122 122),Z4055⟩,⟨Z936,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2906,Z936⟩,⟨(R u85 Z1109 85),Z2057,Z3505,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,(R u21 Z1449 21),Z2399,Z3954⟩,⟨Z654,Z1643,(R (R Z2698 u100 100) u124 124),Z4082⟩,⟨Z971,(R u37 Z1908 37),(R u123 (R u121 Z3039 121) 123),Z971⟩,⟨Z1182,Z2154,Z3613,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
