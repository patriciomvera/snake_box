import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 2751766537) (lf 56630687883271) (lf 1892455)) (node (node (lf 900812294115631238) (lf 14362894422) (lf 900812294115631238) (lf 900812294115631238)) (lf 11215841098488869093392) (lf 5436465223) (lf 1007715)) (node (lf 3691175955) (lf 106115288719541) (lf 8117540287063797563540) (lf 16846119099)) (node (lf 794657) (lf 4362592303) (lf 139103322218701) (lf 3178813))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 40136939708425) (lf 6913040425)) (node (node (lf 2951623176328392572936) (lf 14227898452) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1466419) (lf 8781650092566125265038) (lf 2056403)) (node (lf 117657878806662) (lf 12819325083) (lf 9076798002144061571222) (lf 1139544861982818492)) (node (lf 123708011454609) (lf 140200551833775) (lf 69825498701911) (lf 3342667))) (node (node (node (lf 2617434119) (lf 109963242962996) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 972888033719779464) (lf 16980484269)) (node (node (lf 10403111059) (lf 15435874404) (lf 10403111059) (lf 10403111059)) (lf 522450545680990244) (lf 123709085556881) (lf 16980549845)) (node (lf 119859250954395) (lf 68723570810925) (lf 14967087323) (lf 3187075)) (node (lf 99517145063557) (lf 106115557171361) (lf 140202833862863) (lf 3309935))) (node (node (node (lf 1140924421) (lf 126456051843126) (lf 1140924421) (lf 1140924421)) (lf 7449600047) (lf 6241787981) (lf 9372022478413690945710)) (node (lf 46732801187861) (lf 279253416822489110) (lf 14430134419) (lf 17114783927)) (node (lf 4228128791) (lf 139101174472877) (lf 53332555702301) (lf 3195173)) (node (lf 100616656707719) (lf 46734143692805) (lf 123709890961617) (lf 126453501706256)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 112710479126669) (lf 1925315) (lf 112710479126669) (lf 112710479126669)) (lf 12953460911) (lf 6375989319) (lf 679987)) (node (lf 712727) (lf 105565532897460) (lf 9003002018649834291348) (lf 563017031416119356)) (node (lf 2214830097) (lf 69823216705591) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 5436416009) (lf 827433)) (node (node (lf 7674638256168252850312) (lf 139652204838996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 53331750395977) (lf 1728691)) (node (lf 1476558856) (lf 1548349) (lf 123709622509781) (lf 572024230804963390)) (node (lf 319523) (lf 1144019871287656622) (lf 8523620447) (lf 3277149))) (node (node (node (lf 11208302727) (lf 12080414772) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 181425459019852) (lf 1957999)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 101716973740181) (lf 14027399313) (lf 1040503)) (node (lf 88521223397525) (lf 95509714830349899919622172) (lf 16846151899) (lf 3260675)) (node (lf 98967322140804) (lf 869299194305118384) (lf 1144037465621479630) (lf 3219847))) (node (node (node (lf 4899086345) (lf 13087801408) (lf 4899086345) (lf 4899086345)) (lf 11745419407) (lf 7315628109) (lf 15973843152)) (node (lf 117108525670547) (lf 531458844581478422) (lf 522468140014780484) (lf 1144050110474928310)) (node (lf 6375858199) (lf 139100905971869) (lf 105180088500219139439820828) (lf 3227943)) (node (lf 127005875364007) (lf 117111747322053) (lf 1013431976714764496) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 14227767331) (lf 1597575) (lf 1597575)) (lf 101716168319113) (lf 118211393151111) (lf 1108016365720846534)) (node (node (lf 918828892453732493) (lf 117661166649416) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686313) (lf 14966989007) (lf 2007267)) (node (lf 3691175955) (lf 4228358203) (lf 423386199232135190) (lf 563013732344234044)) (node (lf 53330676293661) (lf 8523341879) (lf 8265136760400524181660) (lf 3227975))) (node (node (node (lf 11074183301) (lf 11275108392) (lf 11074183301) (lf 11074183301)) (lf 128655344124076) (lf 119311039013063) (lf 1958123)) (node (node (lf 3422724115) (lf 15772336214) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 123709085573321) (lf 958549)) (node (lf 3959660571) (lf 68723570860085) (lf 123159866687700) (lf 140203773386943)) (node (lf 29140078370853) (lf 35738289143856) (lf 69825364418639) (lf 3309923))) (node (node (node (lf 11208417415) (lf 139650057355316) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 1925325) (lf 17114718439)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 134702322458773) (lf 6107603027) (lf 8523800679)) (node (lf 121506840682645) (lf 139101174472891) (lf 53332555817045) (lf 3178761)) (node (lf 30239321546759) (lf 869298094524989600) (lf 53332690051105) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 123158187999296) (lf 110510650499207) (lf 110510650499207)) (lf 16040452239) (lf 15906513101) (lf 15973613744)) (node (lf 117110136348821) (lf 105015642841239) (lf 121510330785989) (lf 8389615675)) (node (lf 423372451980951566) (lf 9298010295745849426076) (lf 139103322218715) (lf 3244331)) (node (lf 1035923583082487942) (lf 954875284611965122) (lf 1013431976446263456) (lf 13087506460)))) (node (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 828755251310133384) (lf 8486466154191170060422) (lf 1108016365720617126)) (node (node (lf 113259362508934) (lf 138551887888456) (lf 113259362508934) (lf 113259362508934)) (lf 106114751733905) (lf 16040714439) (lf 2023651)) (node (lf 47832446984199) (lf 12819341499) (lf 122610110881991) (lf 1139548161054703804)) (node (lf 53330676293649) (lf 106115691372719) (lf 53332690034775) (lf 3195211))) (node (node (node (lf 1006706695) (lf 139649252048936) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 119310502109321) (lf 68726792429645)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 123709085573265) (lf 8389566517)) (node (lf 120409073885339) (lf 35738221912093) (lf 6376104027) (lf 1148555359906676926)) (node (lf 55528894275589) (lf 106115691421857) (lf 123710025195735) (lf 3342701))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 1794243) (lf 17114718383)) (node (lf 3556941829) (lf 9002839869819446395028) (lf 14430150867) (lf 7986798647)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 53332555767885) (lf 3277077)) (node (lf 88859811084653856798556166) (lf 1859779) (lf 53332622835744) (lf 116557896908816))) (node (node (node (lf 110512261111941) (lf 138551351017536) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622097) (lf 15906611405) (lf 958515)) (node (lf 954862087519248530) (lf 9076653869361651925142) (lf 134705007206597) (lf 16980599003)) (node (lf 4362346525) (lf 69823350956091) (lf 139103053766813) (lf 3178801)) (node (lf 22542605918217) (lf 47834058006599) (lf 7315693637) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 3288670217) (lf 12027736546106405347334) (lf 7449927751)) (node (node (lf 900812294115631236) (lf 15033983072) (lf 900812294115631236) (lf 900812294115631236)) (lf 106114751783081) (lf 6376005711) (lf 1007699)) (node (lf 5838659603) (lf 101717107974313) (lf 9003002018649834406036) (lf 2072701)) (node (lf 4362346513) (lf 69823350956079) (lf 123709890863261) (lf 3277117))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 44535120453641) (lf 843849)) (node (node (lf 2951695242168969052172) (lf 126458065109076) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3691421747) (lf 1712209) (lf 2056371)) (node (lf 2214780949) (lf 16845889723) (lf 9076770979996205891734) (lf 2089087)) (node (lf 105563922071696) (lf 864796144299327662) (lf 6510338135) (lf 3211601))) (node (node (node (lf 4764917767) (lf 116560312827956) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 972891882211819656) (lf 15906480301)) (node (node (lf 14161207443) (lf 1925220) (lf 14161207443) (lf 14161207443)) (lf 522450545680990228) (lf 14027432081) (lf 16980549813)) (node (lf 119859250946194) (lf 68723570810909) (lf 16846135515) (lf 3195139)) (node (lf 810742502202318980) (lf 106115557105825) (lf 140202699612375) (lf 3342703))) (node (node (node (lf 2751537157) (lf 15772074038) (lf 2751537157) (lf 2751537157)) (lf 11879702695) (lf 7315529805) (lf 16040960209)) (node (lf 46732801122309) (lf 531458844581576742) (lf 14698569875) (lf 16577781975)) (node (lf 6375612439) (lf 139101174472861) (lf 68725987057693) (lf 3227941)) (node (lf 127005875314855) (lf 55531042086981) (lf 123709890961569) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 118210990497927) (lf 131407143526599)) (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (lf 11879702673) (lf 7449731143) (lf 4501537042519412064306)) (node (lf 3691175943) (lf 101717040857256) (lf 1761367) (lf 563017031415988284)) (node (lf 4362346525) (lf 8523341883) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 114912455614661) (lf 6778593321)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 53331750395921) (lf 9224480056518695862450)) (node (lf 2147663880) (lf 35738222026805) (lf 119311441764553) (lf 572024230268092478)) (node (lf 417827) (lf 1144019321196298414) (lf 69825364451415) (lf 3293533))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1695949) (lf 69826438291535)) (node (node (lf 1946329107) (lf 138553901154406) (lf 1946329107) (lf 1946329107)) (lf 103916265447589) (lf 15101206673) (lf 974951)) (node (lf 103914654638235) (lf 95509714816837451367415836) (lf 14967070875) (lf 3293443)) (node (lf 98967590576260) (lf 869299194305118368) (lf 1144036915530088654) (lf 85771570872336))) (node (node (node (lf 4899282953) (lf 109964048269376) (lf 4899282953) (lf 4899282953)) (lf 16040452263) (lf 7315496973) (lf 15973843120)) (node (lf 117110136283283) (lf 101717107957927) (lf 522468140014780436) (lf 2056315)) (node (lf 279240770828025870) (lf 139100905906333) (lf 105181121531399715726917660) (lf 3309863)) (node (lf 127005338427527) (lf 112713432342661) (lf 8302034753247350751392) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 127008023044231) (lf 1108016365720846502)) (node (node (lf 918828892453707908) (lf 123158724870216) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 16040730831) (lf 2007251)) (node (lf 47832446984211) (lf 4094124083) (lf 531476438915366934) (lf 139105067180253)) (node (lf 4362346513) (lf 8523341871) (lf 9298167940976811278492) (lf 3293511))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 114912455614601) (lf 1925347)) (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 14027448521) (lf 958517)) (node (lf 6107144219) (lf 35738221977645) (lf 119311374647496) (lf 1148555360443678942)) (node (lf 29139809902597) (lf 35738289143840) (lf 6376054863) (lf 3342691))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 1695939) (lf 16040911055)) (node (node (lf 1946329093) (lf 139654889193596) (lf 1946329093) (lf 1946329093)) (lf 6936804533563976614036) (lf 5704933395) (lf 8523800663)) (node (lf 121506840682637) (lf 103916399665309) (lf 68725987057755) (lf 3211529)) (node (lf 56628540153895) (lf 1614019) (lf 53332622934096) (lf 105562780467216))) (node (node (node (lf 110512261111943) (lf 12885721152) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 14832738501) (lf 15839396016)) (node (lf 117110136283269) (lf 105015642742935) (lf 121510330785941) (lf 8523833435)) (node (lf 1318945) (lf 1564735) (lf 123709890977949) (lf 3260715)) (node (lf 1035927981531652230) (lf 918844288368394372) (lf 1013430876934635680) (lf 109961632350236)))) (node (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 828759099802173576) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 113261375774854) (lf 139651399532616) (lf 113261375774854) (lf 113261375774854)) (lf 12953460905) (lf 13893165199) (lf 2023635)) (node (lf 118209782145171) (lf 12685107379) (lf 122609976533143) (lf 1139548161054572732)) (node (lf 106113677893777) (lf 140200686117047) (lf 69825498701915) (lf 3244363))) (node (node (node (lf 1543577607) (lf 100067638165556) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 972891882211819716) (lf 68726792429613)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 123709085556937) (lf 7852564565)) (node (lf 120409073868947) (lf 68723839311917) (lf 6241869907) (lf 1148553160883421374)) (node (lf 88255274378863047984037892) (lf 106115691389089) (lf 140202833862875) (lf 3211631))) (node (node (node (lf 1140924423) (lf 117659958689846) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 1053962173398220994) (lf 16040714415)) (node (lf 5704425477) (lf 9002857884217955877012) (lf 14698586323) (lf 7986667575)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 68725987057749) (lf 3293461)) (node (lf 100617059377319) (lf 1613893) (lf 53332488618016) (lf 117657408552976))) (node (node (node (lf 110512261177481) (lf 139650862661696) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605737) (lf 14832738445) (lf 1007735)) (node (lf 954862087519248516) (lf 9076626847213796245654) (lf 121510330671253) (lf 16980598971)) (node (lf 6509830173) (lf 35738356211759) (lf 123709890928845) (lf 3211569)) (node (lf 2751782949) (lf 56630687899719) (lf 6778560549) (lf 10469802012))))) (node (node (node (node (node (lf 155655) (lf 11274616867) (lf 155655) (lf 155655)) (lf 216195324652584968) (lf 118211393167559) (lf 7449927719)) (node (node (lf 86321394720901) (lf 1597540) (lf 86321394720901) (lf 86321394720901)) (lf 11879702697) (lf 7449747535) (lf 1007667)) (node (lf 188423) (lf 106115288719529) (lf 9002984002601856041108) (lf 68726792364093)) (node (lf 6509830161) (lf 8523358271) (lf 139103322218653) (lf 3309885))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 483363) (lf 4899528713) (lf 843817)) (node (node (lf 6493974569610265067656) (lf 15772319828) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 53331750412361) (lf 1859795)) (node (lf 17593662603272) (lf 12550824091) (lf 9076798002144061472918) (lf 572024230805094494)) (node (lf 123156108116112) (lf 1144019871287689398) (lf 69825498701903) (lf 3293521))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 972891882211803272) (lf 139104127393965)) (node (node (lf 12013756563) (lf 16912449636) (lf 12013756563) (lf 12013756563)) (lf 522446697188851732) (lf 15101206729) (lf 16443416757)) (node (lf 1286173) (lf 68723570745373) (lf 14832853147) (lf 3227907)) (node (lf 98967590600869) (lf 106115288670369) (lf 140202699579599) (lf 3252619))) (node (node (node (lf 4899020805) (lf 138550679928886) (lf 4899020805) (lf 4899020805)) (lf 12819243183) (lf 6241755205) (lf 16040960177)) (node (lf 83418980840616371454885892) (lf 531458844581576726) (lf 1744981) (lf 16577781943)) (node (lf 6375858209) (lf 103915996946589) (lf 68725718556749) (lf 3309861)) (node (lf 127004935774343) (lf 55531042021381) (lf 123709890896033) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 127007083520135) (lf 131407143297191)) (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766697) (lf 7449862223) (lf 2023669)) (node (lf 5838659591) (lf 105565532897448) (lf 52232641372183) (lf 563017030879117372)) (node (lf 6509830173) (lf 4228309039) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 119310502125765) (lf 598057)) (node (node (lf 1204243) (lf 14362116182) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 53331750363153) (lf 1024117)) (node (lf 2147647496) (lf 35738222026781) (lf 123709622509769) (lf 572022031244836926)) (node (lf 811043) (lf 1581121) (lf 6376087639) (lf 3318163))) (node (node (node (lf 10134610055) (lf 15772057652) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 1679555) (lf 69826438291503)) (node (node (lf 3556941843) (lf 139653412798566) (lf 3556941843) (lf 3556941843)) (lf 103916265447573) (lf 1728595) (lf 974935)) (node (lf 121506840682651) (lf 106115557187765) (lf 9224371956933029675162) (lf 3326211)) (node (lf 1368103) (lf 869299194305052832) (lf 1843297) (lf 92368640737296))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226767) (lf 14027432133) (lf 130857723101360)) (node (lf 99516339626117) (lf 105015777091735) (lf 522464291522641940) (lf 8523849851)) (node (lf 423372451980984342) (lf 7084401006900703232156) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 127005875298439) (lf 117111478853765) (lf 1013431976714764448) (lf 100066027552796)))) (node (node (node (node (lf 106662426886276) (lf 15033172003) (lf 106662426886276) (lf 106662426886276)) (lf 828759099802173604) (lf 7896134315035445444742) (lf 1071983720075411622)) (node (node (lf 1171471) (lf 13422592072) (lf 1171471) (lf 1171471)) (lf 12953460909) (lf 14027448463) (lf 2007219)) (node (lf 5838659591) (lf 4094124059) (lf 531472590289027094) (lf 139104127525053)) (node (lf 6509830161) (lf 106115691405495) (lf 9298154428528259072156) (lf 3342663))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 119310502125705) (lf 2056427)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 114912858284177) (lf 8389566565)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 123159866687688) (lf 1148555360443678910)) (node (lf 55528894308389) (lf 35738289045536) (lf 8523604055) (lf 3178861))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 1794255) (lf 16040911023)) (node (lf 3557007381) (lf 9002857885867424759972) (lf 6107619411) (lf 8523800631)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 53332555816989) (lf 3326217)) (node (lf 56628540203047) (lf 1630403) (lf 436900847076114464) (lf 13087408144))) (node (node (node (lf 92918464454789) (lf 126456722931776) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 15906480325) (lf 1007733)) (node (lf 810733704834072708) (lf 7010591510958326464662) (lf 121510599237781) (lf 8523833403)) (node (lf 270365) (lf 35738356244535) (lf 139103053766869) (lf 3309867)) (node (lf 1384489) (lf 954875284410613892) (lf 1594330349893869602) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 828759099802157192) (lf 1646665) (lf 843877)) (node (node (lf 26939175854089) (lf 117661971955796) (lf 26939175854089) (lf 26939175854089)) (lf 11879653521) (lf 16040845519) (lf 2023603)) (node (lf 118209782145159) (lf 12685107355) (lf 9076798002144061571270) (lf 1139548160517701820)) (node (lf 123705863938193) (lf 140200686117039) (lf 6510338139) (lf 3260747))) (node (node (node (lf 2617319431) (lf 105565196386356) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 7969930299079227113608) (lf 1639370194458083372)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 14027432137) (lf 7852564533)) (node (lf 102265051635858) (lf 68723839311901) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 99517413531813) (lf 106115691323553) (lf 123710025162959) (lf 3244399))) (node (node (node (lf 2751537159) (lf 123157516910646) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 1679437) (lf 140203773452495)) (node (lf 5704687637) (lf 9002857885867424645268) (lf 14295916691) (lf 17114783975)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 53332555767837) (lf 3244315)) (node (lf 96218610196615) (lf 46734412161093) (lf 123710025212065) (lf 123154966773776))) (node (node (node (lf 756683911430455428) (lf 13423370312) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416605713) (lf 15906480269) (lf 974931)) (node (lf 1237015) (lf 9076653869361651826838) (lf 134704470204565) (lf 17114816731)) (node (lf 270353) (lf 4362592311) (lf 139103322218709) (lf 3244337)) (node (lf 26940786663433) (lf 47833655336967) (lf 59930162274341) (lf 126454307012636))))) (node (node (node (node (node (lf 1161947396767268868) (lf 12080021539) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 97318121824421) (lf 127007486189767) (lf 6912794663)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 5436465167) (lf 811059)) (node (lf 450583) (lf 106115288703145) (lf 9003002017000365523092) (lf 563017031416119388)) (node (lf 6510092321) (lf 4228341815) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 1342104577880981538) (lf 4899512329) (lf 827465)) (node (node (lf 7674638256168252850316) (lf 138552693194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 53331750412305) (lf 1859763)) (node (lf 2147663892) (lf 9224227824150620029082) (lf 9076798001593970114710) (lf 572024230805094462)) (node (lf 303139) (lf 1144019871287689390) (lf 6510338127) (lf 3178845))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 745549) (lf 1135037413930401964)) (node (node (lf 7748434236364146507923) (lf 17046683748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 522450545680875540) (lf 123709085524113) (lf 2023543)) (node (lf 33537051025429) (lf 95507501207548606221221916) (lf 14967070931) (lf 3252619)) (node (lf 94569275629700) (lf 7121298999747529801888) (lf 1008928926708973774) (lf 3187075))) (node (node (node (lf 2751602697) (lf 139650191573046) (lf 2751602697) (lf 2751602697)) (lf 12819226791) (lf 7315497029) (lf 15906513073)) (node (lf 99516339626131) (lf 531454995955236886) (lf 51132995624981) (lf 16577650871)) (node (lf 6375530511) (lf 139100905971885) (lf 68725718556701) (lf 3211559)) (node (lf 100617059360903) (lf 11953940561512800755716) (lf 123709622460577) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 13422362659) (lf 1204359) (lf 1204359)) (lf 101716705222821) (lf 127008023109831) (lf 135805189808295)) (node (node (lf 918828891648401540) (lf 116561655005256) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 14027448519) (lf 2056437)) (node (lf 5838921751) (lf 105565532881064) (lf 531476438915366982) (lf 4612235521360850026556)) (node (lf 53328528777233) (lf 69823216672815) (lf 9298167940976811344076) (lf 3211591))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 110514274869385) (lf 1941739)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 12396576851988690042896) (lf 958565)) (node (lf 1269787) (lf 68723839311931) (lf 123709622493385) (lf 140204578693311)) (node (lf 1351717) (lf 35738221944865) (lf 8523604059) (lf 3228003))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 1794253) (lf 1648378493358686254)) (node (node (lf 5704425491) (lf 16913358972) (lf 5704425491) (lf 5704425491)) (lf 103915996881045) (lf 5839167571) (lf 974903)) (node (lf 103914654638229) (lf 106115557187741) (lf 1810525) (lf 3350935)) (node (lf 30239724216359) (lf 869299194036617376) (lf 53332690051153) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 117660629778496) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 14832771277) (lf 130857723101360)) (node (lf 117108525670533) (lf 101717107859607) (lf 522468140014665748) (lf 8389615707)) (node (lf 423372451980984334) (lf 9298023808194401632412) (lf 123709890978005) (lf 3195179)) (node (lf 819750800968704134) (lf 117111747289221) (lf 1013431976714698912) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 819235) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 8486430125394151096454) (lf 1108012517094375590)) (node (node (lf 9961593105863934074886) (lf 126457259802696) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686289) (lf 14966972615) (lf 2056439)) (node (lf 5838921751) (lf 4228341811) (lf 531476438915268630) (lf 1139548161054703836)) (node (lf 6510092321) (lf 140200686117051) (lf 1826911) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 119311039013061) (lf 1941613)) (node (node (lf 5570224147) (lf 15033204832) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 15101206735) (lf 8389566549)) (node (lf 120407060603027) (lf 68723839311925) (lf 123159866671304) (lf 1148555360443547838)) (node (lf 55528894341157) (lf 35738154827808) (lf 8523604047) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 109963377180726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 1925327) (lf 17114718415)) (node (lf 5704491029) (lf 9002857885867424759956) (lf 5839151123) (lf 7986798679)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 68725718605909) (lf 3211535)) (node (lf 56628540137479) (lf 1728707) (lf 53332622934048) (lf 109960827043856))) (node (node (node (lf 110510650499205) (lf 15772155968) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622121) (lf 13758931085) (lf 958547)) (node (lf 954848892909928580) (lf 9076653869361651925158) (lf 119311307415701) (lf 17114833147)) (node (lf 2214830097) (lf 4362592315) (lf 121510733455517) (lf 3326251)) (node (lf 26940786663461) (lf 1630279) (lf 128658297348290) (lf 117658213859356)))) (node (node (node (node (lf 2483200005) (lf 17046683683) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 4899528773) (lf 6913040457)) (node (node (lf 44531361898505) (lf 123159530176596) (lf 44531361898505) (lf 44531361898505)) (lf 12953460881) (lf 16040714383) (lf 2056419)) (node (lf 100065692762246) (lf 16845873339) (lf 8191327264458147414166) (lf 9335178535360133824700)) (node (lf 123708011454621) (lf 140200551866551) (lf 53332690001999) (lf 3293515))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 936859236700815496) (lf 16980484301)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (lf 270245118056103956) (lf 15101206733) (lf 7852433461)) (node (lf 119857237680274) (lf 33538661785629) (lf 6376087635) (lf 3162371)) (node (lf 95119098552453) (lf 106115557171377) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 4899020807) (lf 12214632502) (lf 4899020807) (lf 4899020807)) (lf 7449468967) (lf 5436448837) (lf 140203773452463)) (node (lf 46731190509573) (lf 1499191) (lf 14698602707) (lf 17114783959)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 68725987057741) (lf 3178789)) (node (lf 127005338443943) (lf 55531042054213) (lf 123710025179297) (lf 9664495632))) (node (node (node (lf 900799099506311300) (lf 14228676692) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416572945) (lf 1695823) (lf 974899)) (node (lf 188435) (lf 9076653868811560468630) (lf 9003002018649834406084) (lf 17114816699)) (node (lf 532513) (lf 69823350956087) (lf 123709890928797) (lf 3309875)) (node (lf 3288670247) (lf 56630687948871) (lf 4280131069392286416932) (lf 15771861020))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23560bc837d0765 0x235e1ff859f0a1d 0xbd617a869d05f9 0xb7217ec0dd024d) (w 0xbe2169c2d30d2a 0x70416948d9855e 0x1bb439448db81da 0x237e36a839111bb)) (q (w 0x552470c4cf0a25 0x13a2471c2470492 0x8c2472c7070d06 0x1ca21cbc397073a) (w 0x1442473c67d0d06 0x23a288c5170cfa 0x1a3c38e408f88ee 0x168c28845178e42))) (q (q (w 0x1c7606e82c28cfb 0x1472390c2a30d7e 0x237a474c6df0b8a 0x9ac17f48eb8b52) (w 0xdac11883a10e6a 0x184a476c51706ae 0x49a477c69d0d4e 0x1a8439948f1821e)) (q (w 0xcc1f948f38d36 0x136c36084ff0a06 0x52405d813c91eb 0x23de34282e48293) (w 0x1a2428948f98e52 0x1a4c28048fb8cfe 0x1a8428145018a12 0xb92284c6c10e2e)))) (q (q (q (w 0x23fe08b88fd8546 0x240636086f70e2d 0x1482481c4cf09d5 0x1bb438549058dbe) (w 0xb6c10882d6920f 0x1b6c08b85149213 0x147c34d85249217 0x14962de84050a3f)) (q (w 0x3cc486c3ed0a09 0x244606a82c2921f 0x1c5a33ec1090cf9 0x1bdc38d49138d2e) (w 0x245e267850e922b 0x245248cc7c90f31 0x24761ae891b8d86 0x102437181e30c2d))) (q (q (w 0x2094435887510a6 0x102430b491f90de 0x248e20485229243 0xb12492c6ed0e49) (w 0x1a0c39249278546 0x13be35884ee9253 0xfa427f492b8aba 0x24be3768726925b)) (q (w 0x147a498c6f70e31 0x1b3448b49338816 0x24ce2df8932922f 0x1c9a49ac61d116d) (w 0x6f411849378d92 0x24ee34e82d69273 0x22a249ec28d0461 0x249a49fc8a5072e))))) (q (q (q (q (w 0x6c00c89418d66 0x25161f485009287 0xed24a3c29b07a1 0x19e415f494986e6) (w 0x1a8c38c42bf858e 0x1b0442142c78d2a 0x1b24394494b8d86 0x253e3758728929b)) (q (w 0x11243ba87ad0f3d 0x19641184951844e 0x78417d49538c62 0x255e15982d692ab) (w 0xa6c1e4495981d6 0x2576205801492b7 0x1c6a4afc6c10e35 0x1c6a4b0c6c306ba))) (q (q (w 0x1d3c3bb49638652 0x1a4c2914777844e 0x259e26c850292cb 0x143a4b4c6e105f1) (w 0x133c276496b91ce 0x6f41cb83c892db 0x1b0c38d496f86ba 0x1bec118497186d2)) (q (w 0x162c360850292e7 0x1104236844292eb 0x25e62cb85d892ef 0x145a4bdc2410461) (w 0x25fe2c6897d8c7e 0xfa42c480e90a01 0x260e1bf83b49303 0x524c2c54b0b91)))) (q (q (q (w 0x1b9430c4987856e 0xda416b498983c6 0x26360ed82f49317 0x25724c7c39f0461) (w 0x1ac44b6495d87aa 0x2646379872892db 0x264e34d86a905f5 0x245a4cac6f90a99)) (q (w 0x16042f4491787ee 0x266634484ec932f 0x24523bac775044d 0x86a4cdc6c10afa) (w 0x16144b8499d83ca 0x268623a8668933f 0x1b94206898705f5 0x1a5438b498783c6))) (q (q (w 0x1532476c8ed1347 0xf3a4d2c4e3026e 0xa4433949a78536 0x239c28949a98c82) (w 0x26b637382fa9357 0x262e15786c31315 0x22424d7c29b0435 0xafa4d8c40f080e)) (q (w 0x150c35549b3836a 0x26de2c48944936b 0xb8a4dcc0590889 0x26f636a89bb86fe) (w 0xb0a380c7010d55 0x24643dd49bf8d12 0x246632787bb8892 0xed24e0c54f09fd)))))) (q (q (q (q (q (w 0x1bdc39949c3870a 0x271e3e28744938b 0x8c24e4c0070ee2 0x1e6a4e5c35506ce) (w 0x271e2248007138e 0xb0249cc93905b1 0x1f143cd49cd8546 0x1b4c2d0850e939f)) (q (w 0x274e15182e293a3 0xdac11849d58daa 0x16a42ec49d786ae 0x1d363a7874c93b3) (w 0x255a3a7c2b50d55 0xad4118495781ce 0x2776076898a93b7 0x277e26786d30a1d))) (q (q (w 0x27524f0c6ed0e0d 0x1be435549d586fe 0x157407084ea93c7 0xe541e549e58d7e) (w 0x27a619483cc93cf 0x19ac247864308b5 0x19a24f5c3d50ce2 0x23fa4f6c671048a)) (q (w 0x27b432348ff8db6 0x1bfc11849ef8cd2 0x27ce19b83b693e3 0x4aa4fac10f0a21) (w 0x35c3f549f78212 0x27ee25185da93f3 0x1a4fec6370e0d 0x1c2a3a2c7470e8a)))) (q (q (q (w 0x98c1e447478d6e 0x1a2427549ff84ce 0x11c43234a01858a 0x4aa501c66b0ce2) (w 0x137c3804a0580ce 0x1d1e19b8746940f 0x49a504c7770f85 0xf7c42b4a0b81fa)) (q (w 0x119c3834a0d90be 0x7a44ed82f8941f 0x284e15782d49423 0x8c2191c3230d55) (w 0x3744934a1583be 0x285e14c83c6924f 0xb0a4e4c9c9044d 0x1adc3a383370d0a))) (q (q (w 0x89a50cc0dd0e8f 0x1a0c38347718ee2 0x1e6c2244a1b89d6 0x28761a682308f37) (w 0xd4e1b283530461 0x24e21b2c8770fde 0x24e631a86a3063e 0x13a450fc6830e15)) (q (w 0x288e02c812c9443 0x1afc512c9990589 0x28a606b87f2944f 0xb12515c24705ad) (w 0xbf2516c6bf01ba 0x3744fc4a2f820e 0x1ac03487cc93f3 0x1b5408382e89463))))) (q (q (q (q (w 0x65c0c687ee9467 0x28de3428728946b 0x156427449bb9376 0x1d0439f80069473) (w 0x1d061c88a328e7f 0x1aaa519c55d09d5 0x15742eb40c38186 0x28f60c685d69477)) (q (w 0x277a51fc39b0e69 0x3f428849df8b42 0x27c631a89f09483 0x290e0d381ab1459) (w 0x4aa522c5970bad 0x6044fb4a478216 0x292615a832693ef 0x1cd2525c0c9024d))) (q (q (w 0x19fc1704a4d8dee 0x15743f642e185d2 0x193c1bc8a0885d3 0x2826392872904c2) (w 0xb9a527c0650259 0x4b2528c5150d12 0x1a143854a5381b2 0x3340934a558586)) (q (w 0x296615082f894af 0x296e26e82b70d55 0x297642981e31049 0x148252fc37d13a5) (w 0x9fc1db4a6189b2 0x29961a187ee94c7 0xdba50ec3591439 0x13642824a67848e)))) (q (q (q (w 0xcf40c583b694d3 0x16d41c2872894d7 0x19c4238866a94db 0xfec2da851094df) (w 0x29ce06b87ec94e3 0xe5a53ac0b901ed 0x29de1e583d10526 0x1c64351824105a9)) (q (w 0x5f43e84a79848a 0x29f62b384ea94f7 0x4c6098813312a1 0x4ce114822b074d) (w 0x29fe00580090241 0x1472540c5bd0a39 0x148a541c4df0b72 0x1b9c08d8a8589c2))) (q (q (w 0x149c2ef8522950f 0x1ac03387d69513 0xd3c1af82309517 0xac40e382d4869f) (w 0x67c1e84a8d8456 0x192c3268950951f 0x2a4e2da88de9523 0xd3a54ac289079d)) (q (w 0x2a5e1e783d10732 0xa24118834f13cd 0x17ca4f3ca97052a 0x2a6e2c08a998976) (w 0x2a7625b85bd0be1 0x2a7e32483f70c35 0x2a8645985b511a5 0xb6416b831914cd))))))) (q (q (q (q (q (q (w 0x2a8e13183ce94cf 0x8c2552c6a305ad 0xf441ca8399052a 0x7a417b4aa78796) (w 0x2aae35689069553 0x8c2556c6490e49 0x1b2446e4aaf872a 0xbda559c5b51563)) (q (w 0x148255ac6e10736 0x14a45304ab78bc6 0x2ae603e844294c3 0x159c26786ad09d5) (w 0x18b431288969577 0x2afe02881ee957b 0xb4a560c26705e6 0x9944bd4ac38192))) (q (q (w 0xb5c16e82b112f7 0x1ac453e42dd87a2 0x2b1e36688e0958b 0x2b1a564c5971561) (w 0x13143384acb8b6a 0x1d363a68006959b 0xbda567c2891439 0x28fa551c3991546)) (q (w 0x2aca51fc68f0d1a 0x7b417d4ad186e6 0xf3c1cc8a1c95a7 0x1b4c5364ad587a2) (w 0x2b6618c83a695af 0xbda4c7c3a1131d 0x1bdc1d0873504d6 0x99c17d4adb8dc2)))) (q (q (q (w 0x8c456ec2af11b2 0x19ba56fc6970df6 0x1b945544ae18c6e 0x2b8e1fb850e9553) (w 0x2b6646c8add15b1 0x2412515ca2b05b1 0xcf448349058b7e 0x263c46c4ae58ace)) (q (w 0x2ba626580aa95cf 0x29b636986ed14d9 0x2b661578ad905ad 0x2372573c6e115cd) (w 0x1b8446c4aeb8b6a 0x2b6c4e54aed8736 0x27c439a4aef855e 0x2bce0e382d895e3))) (q (q (w 0x140a57ac4c50885 0xd441184af78afa 0x8bc1b84af986c2 0x1a8c39a43718452) (w 0x2bf62068af495f7 0x1cec39b865913e1 0x232c19e87fc95ff 0x11244e7878a9603)) (q (w 0x2b3c553478b87ce 0xa541e849cf95aa 0x18bc38c4acf86b2 0xf2c16b82dd0d46) (w 0x1a5c39d42dd86ba 0x9240e347398e72 0xbc047473b805a 0x19863188660811f))))) (q (q (q (q (w 0x105a20dc3d50835 0xf642fb441787aa 0x10561ea84148bef 0xfd21f8c3d307e1) (w 0xf4c1f943f587a6 0x1496296852487e7 0x191a20cc3d50831 0xc0457646478c5e)) (q (w 0x7660d481d895ab 0x6ea156c1ab0559 0x14b449941bb834e 0x2676039899c9267) (w 0x235a493c6bf124d 0x42453848d78dae 0x29e61b38a7894e3 0x27aa508c6e51421))) (q (q (w 0x1a3c49c422d845a 0x23d622c88f49273 0x1ca24c3c3d5130d 0x158c51e49eb8daa) (w 0x23b637b88ec95db 0x1a3a5c74b000d 0x1d2400347438e86 0x1d263b68226800f)) (q (w 0x89a3b6c76f044d 0x1dfc15642278ee6 0x1dbe3cb8448855b 0x11223b9c7990891) (w 0x1e7c224477f8f3a 0x11263d084488f2f 0x17d23ccc7af0be9 0x1ec42fa479d8f66)))) (q (q (q (w 0x1d263e387488beb 0x1d823b7c7c70edd 0x1f243a147618f92 0x1db63e4876c8e87) (w 0x1d8a3b9c7c90ee5 0x1f143b447638f8a 0x1e463e287908ed3 0x1a3ccc7c50f31)) (q (w 0x1efc11340078f7e 0x1dfe3df877e844f 0x1e323adc7ad0eb5 0x1eb43c9478d8f5a) (w 0x1e7e3d687a48f27 0x1d2a3d0c7ad0f55 0x1eb43cb474b8f5a 0x1d563c387548f2f))) (q (q (w 0x523c3c8890029 0xf5c00a445388a6 0xf4e1e9801487af 0x523d2c80d0029) (w 0xf6400a43d587aa 0x1136226801487b3 0x5222cc4590029 0x221400a47ab904e)) (q (w 0x1ebe43e80148f5b 0x523d8c87f0029 0x222c00a47b390d2 0x1f1644680148f7f) (w 0x523e3c8810029 0x221c00a47c990aa 0x209e4418014901b 0x5241fc83f0029)))))) (q (q (q (q (q (w 0x1fc400a47d58faa 0x4e009845a802b 0x116a006c00d08b5 0x6b43ce40118022) (w 0x17d60d685f488b7 0x29e23ccc1ad0f31 0x284417a479d8d86 0x215622788f48fe3)) (q (w 0x25ba434c18713b1 0x1b84476487d860e 0x4400683d690ff 0x137447986571103) (w 0x22161be88fe9107 0x18fc44185c11101 0x142426e84db0c5e 0x2206360857d0a06))) (q (q (w 0x140426e83ed07ad 0x220e360857d0a06 0x221e19a83371001 0x222631686291129) (w 0x222e15382a51391 0x22361be811705c9 0x78c476c6e50c2d 0x16ec2e0801091eb)) (q (w 0x2726126871a92df 0x267410c82410395 0xe4447f4a1183ca 0x28ac1b782d694f3) (w 0xb0a1b7c6a30dfe 0x263c4b44b038546 0x2c1e1c283b2960b 0x1abc4504b09866a)))) (q (q (q (w 0x19443354b0b8d62 0x1cdc13783a2961b 0x1d12587c6f7138a 0x144c28884d707fa) (w 0xe141be88669623 0x2c560e082d89627 0x231a58bc6c3055e 0x215a58cc89b0c4e)) (q (w 0x223a58dc85f0c4e 0xdba58ec8a10c4e 0xcf43f5436f8d1e 0x7841eb4b1f866e) (w 0x1abc46249939326 0x12dc2f44b218d5a 0x215a592c5c11647 0x1acc4244b2786fa))) (q (q (w 0x189c4244b298d5e 0x189c44c4b2b9082 0x19444774b2d918a 0x2cc619e88d4965f) (w 0x184a46ac33511a9 0x2cd63288b3383c6 0x2cde0da86bd0581 0xf2c1438293155d)) (q (w 0xe641e74aaf87a2 0x2abc57c82871673 0x186c32487269677 0x148a59ec69f0dd6) (w 0xca41db4b3f81fa 0x2d0e01882d49683 0x8c4546ca8d0562 0xf441e5879d04ca))))) (q (q (q (q (w 0x13444e342dd85ba 0x35c277479d89a6 0x2d164cc82c2938f 0x145c38d824512e5) (w 0x2d1e37b873692e7 0xb761ae86c305b9 0xb5c018824b038d 0x145c38d86a305aa)) (q (w 0xac454682d69693 0xa4c1438230951b 0x2d2e08087448527 0xb925a6c5a90bad) (w 0x41c0934b4f820e 0x26462cd899096a3 0x148a5a9c0e70f61 0x34c0964b558d42))) (q (q (w 0x2d662ce85d696af 0x49a47cc10711f1 0x13ba5adc10701ae 0xaac1724b5d88ce) (w 0x49a5b0c10116bf 0x2d625b1c0cf01fe 0x5cc5054b658aa2 0x2da62cd85d696cf)) (q (w 0x1b7c5a34b6b8aa2 0x2dbe1808a1296db 0x1c6a5b8c68905c9 0x89c3c14b738df6) (w 0x1c3ac434b8696 0x1d662aa8b68800f 0x4aa5b4c241038d 0xce41db4b75820e)))) (q (q (q (w 0x2de601a83f296ef 0x1cb25bdc5970e51 0x140a5bec3910b52 0x11e438d4b7f81e2) (w 0x2e0e20288e89703 0x140a5c2c5871259 0x32c3a54b8781e6 0x4400987b29713)) (q (w 0x1a141714b8b801a 0x3400887c4971b 0xc0417c4b8f91a2 0x2e4e1c587289723) (w 0x4aa5cac6f50b52 0x2e6602e8b97820a 0x4aa5a5c10b1695 0x10243fe4b9b80d6))) (q (q (w 0x2cfc0954b9d8fe6 0x2e7e08e87c4967f 0xd1a5d0c55b0bb5 0x169c2ec47818f02) (w 0x2e9601783f29747 0x3c40af850708ee 0x14ac2814ba78d8a 0xed25d5c0f11753)) (q (w 0x1bc43854bad8702 0x243e362890e975f 0x2ec612b825b0e4d 0x2ece12b825b0e59) (w 0x4b25dac6490cdd 0x1dcc3d14bb78192 0xb6c157830c8ee7 0x1dcc25747a385a6)))))))) (q (q (q (q (q (q (q (w 0x9545c68bb08ee7 0x102428e4b8d84ae 0xc0416b4bb98dc6 0x14ac2904bbb855e) (w 0xd6457f4bbd89b2 0x2efe180839b0792 0x2f0608e811b0f7d 0x95612b825505c1)) (q (w 0x2eba5e1c2370e21 0x1c0724baf865e 0x2f160c085d6800f 0x2f1e03180db0259) (w 0x13ac27783e30f39 0xd741ad88009793 0x1b0c1ae8bba9797 0x1df63a2877c979b))) (q (q (w 0x5ba5e7c6510ce1 0x3fc3a14135826a 0x284a5e8cb990256 0x2f4e18086c306ba) (w 0xf2204bc487012d 0x32c2b644878736 0x1dfc3a287a9019e 0x13645d44bd58f36)) (q (w 0xb6c351871a97af 0x2f6e361835d17b3 0x2f761bc86f51299 0x2f7e1808bcb05a5) (w 0x1ce25ecc6c317b1 0x1b144534be18ca2 0x2f96204861097c7 0x132421f4be78ca2)))) (q (q (q (w 0x23343f2840917d3 0xca41d94beb9136 0x1764242872497db 0xde41d94bef8b4a) (w 0x1b1426c8baa97e3 0x2e461578b909757 0x4b25f9c03507a5 0xddc1d94bf580d6)) (q (w 0x96409a4bf7865e 0x9660f482fe826b 0x140c20580eb0f59 0x13642958523121e) (w 0x3245d4889497f3 0x1364095812700d6 0x2fee32081c69753 0x291a273c4e70d15))) (q (q (w 0x443d64a4780ba 0x2f0a5fec00d0026 0x194439e4bc38472 0x1364295892297ff) (w 0x300e0fc82e69803 0x2f8a602c5a91561 0x1b9c5c84be38d86 0x302607987be980f)) (q (w 0x302e36f86510c31 0x50a606c0c916a1 0x71c607c15d0016 0x1bec37c8c118e76) (w 0x145c4b88bdb0c82 0x1364078850697b7 0x30561b987289827 0x149a60bc169024d))))) (q (q (q (q (w 0x147a60cc2ff00aa 0x306e2eb80fd0b2e 0x2e2a60ec1690bad 0x1ef43274b8b90ee) (w 0x308637a8726983f 0x1122611c10705cd 0x11cc2c94c258b3a 0x195c4e24c278a0a)) (q (w 0x30ae32089309853 0x2fe2616c6c306ce 0x2ea63628ba901fa 0x23925fcc01307a9) (w 0x18f2617c45f08c6 0x193a618c7970f6e 0x2b042934c338f86 0x9d45e74c358e7a))) (q (q (w 0x1c1c31b8672986f 0x25a61cc6ed0ab6 0x2f440b785d90eae 0x4bc2d483851732) (w 0xda43d1873b02ba 0x1fec61c88c50d86 0x2f1c09680c901ae 0x1f7c2648c37118e)) (q (w 0x9d4101827f04ee 0x2284585881703ea 0x230437188731752 0x25e31488890c4a) (w 0x272a0b7c55b0bad 0x231448d8a4d04ce 0x1a9461a859702de 0x302c32886110d3e)))) (q (q (q (w 0x80e37188c303ea 0x80c3abc9c3118d 0x1b8c5d488a1012e 0x222431288c10812) (w 0x147204bc62910e6 0x80e26c852b148a 0x30dc585cb4d118d 0x230413f87df0992)) (q (w 0x2f4644486290c4a 0x1a7c3528a451869 0x7d460586510c22 0x153c5e887570dc6) (w 0x23042048873012e 0x25e44486290c4a 0x1eb430b81eb0461 0x39c34f86fb0c82))) (q (q (w 0x2f6c4b8851701da 0x15744628bcb0ff6 0x7ba3abc8c30ab6 0x30d45b785c30022) (w 0x12cc11483590496 0x280c34f86910d4a 0x19ac308867114de 0x1b8c6058651123a)) (q (w 0xe5c39a4bd18812 0x2f4430882950d3e 0x2c2c20486e30ca2 0x7d45d488a10eae) (w 0x1d5e20486e31186 0xa546168a6f0b1d 0x1cd439983970a82 0x2c2c32886110d3e)))))) (q (q (q (q (q (w 0x25c3ab854f0406 0x102437188c30b9a 0x222431486251182 0x1bbc38540978302) (w 0x163e32886128407 0x1dd23abc32f17e1 0xed2585c27704f6 0x7a43094ba98706)) (q (w 0x18a44564bd18caa 0x2bfa04bc09717b7 0x1b841cd8bbf052a 0x3400887c6977f) (w 0x18425f8c8b10026 0x102432885270d4a 0x30e634f873c986f 0x302c61b86111582))) (q (q (w 0x2b0620486e30ca2 0x3ac579ca2b15e5 0x302e48786c50566 0x1b9c205811d0a45) (w 0x30ee1f4843c986f 0x1bdc616898f0e6d 0x30fe26c8526987b 0x1caa620c4d109d1)) (q (w 0x2bfa395c72d0cf6 0xe5c578472d872e 0x2eea578c2950512 0x310e362835b01e2) (w 0x29ba622c7c10c9d 0x311e3288af10ca2 0x2ee629584d91771 0x185c308826b0461)))) (q (q (q (w 0x1c6c320869f0df6 0x199438c4c498a2e 0x31361b983c89897 0xfca627c4090885) (w 0x3146281850508e6 0x1c1a629c00b01d6 0x315e2748c558bf2 0x234a62cc4830bad)) (q (w 0x195430c4c5b8b52 0x272c320871898bb 0x14c08f4c5f8462 0x1d12630c5210a3a) (w 0x2e665cc8b63178e 0x175a5e3c01117e5 0x341f94c638ac6 0x194c4d8861898cb))) (q (q (w 0x319e1b48bd89363 0x2e3e4688013171d 0x1caa4ddc6d51375 0x153c2eb4c698c92) (w 0x31b625585da98d7 0x31be14a82890461 0xe5a638c4ad0bb1 0x54407b4c73985a)) (q (w 0x149c352861698eb 0x31e62ad886498ef 0x31ee07880f30029 0x2fe263ec29f07a1) (w 0xf525fcc4050816 0x13644874c7f81d6 0x320e1f584449903 0x147a642c33b076d))))) (q (q (q (q (w 0x1102643c0fd0812 0x31ea4bbc97707ea 0x18cc2fb4c7b81d6 0x110c015843a8bef) (w 0x322e1fa843a9913 0xb5a646c0eb0a09 0x11c21e4b439686 0x15744b887ec991f)) (q (w 0x47428f4c918a9e 0x13841eb4c938816 0x325e32b89ee992b 0x240264cc6590e69) (w 0xb5a64dc63f0b0e 0xb6a64ec0f106a6 0x2fc239dc73b0d52 0x2fec16a4c9f88fe))) (q (q (w 0x1a5c34e87191686 0x20c4181885e9943 0x329602f812a9947 0x2b125d6c2791759) (w 0x9541da4ca781ae 0xb9a654c37d04ab 0x41c655c1a90356 0x32be211812a995b)) (q (w 0x32c6083837d05c9 0x2e8a659c47507e5 0x1e343db4ba3894a 0x843dbc63d07ce) (w 0x239265ac4eb047e 0xf8e35a863907c6 0xb8a472cc590bb5 0x316636c837b03aa)))) (q (q (q (w 0x1d2c5a581d705cd 0x86a65bc7750ee2 0xe8417b4cb984ea 0x19443364cbb83b6) (w 0x32fe13e83b6997b 0x1472660c1db05ed 0x1b7c5f34cc38b86 0xf9406d84ee97cf)) (q (w 0x1b6636c8cb6998b 0x105265bc3370e11 0x331e02984970a36 0x175a664c0c10285) (w 0x6546384ccb8b46 0x2a4012809298e3 0x64451d4093814e 0x333e1bf83b2999b))) (q (q (w 0xea2668c4b10be1 0x26a1d2c3a5045e 0x125c20d43a9809a 0x33563708a4c99a7) (w 0x140266bc5dd0e35 0x31bc59c4cd98afa 0x2a9e553835115f2 0x2bc2569c6e515a5)) (q (w 0x24c266dc6dd0ca2 0x196457c83c90cca 0x16a45764cdd949a 0x9ac30681f099bf) (w 0xe5c1e5460d80aa 0x5cc5224ce1959e 0x33962d18ac699c7 0x20ca673c117158d))))))) (q (q (q (q (q (q (w 0x20e2674c8290c46 0xfb40e34ceb9556 0x315e3768c5699db 0xf9a677c6cd0a25) (w 0x141a3c4c73f0f12 0x168c2e94cf189b6 0x61c2d185d899e7 0x33de266851299eb)) (q (w 0x148a67cc6d311b9 0x33b42804cfb89b2 0x3cc07587aa99fb 0x33766398cdc99ff) (w 0x2ad24e3c3df138d 0x34060f4865f15f6 0x2452681c05103e1 0x145a682c3630b16))) (q (q (w 0x1a40924d0798d6 0x40c086874c9a13 0x342e3cd84491622 0xf42686c2450791) (w 0x20e2149c19b0526 0x14bc67e4d0f8b52 0x259e294896699fb 0x25ea688ccfd05b1)) (q (w 0x424565497b872a 0x345613181f09a27 0x25ec5094d1785ea 0x34662be851692f7) (w 0x2cea68dc4c50ce5 0x16642eb4b3b8342 0x2f0c1db4d1d8aa6 0x1bb449b4d1f8676)))) (q (q (q (w 0x348625885e8926f 0x13142f84d238b7a 0x13aa693c52d1a4b 0x24ba29fc5390a7e) (w 0x251a497c64906e6 0x1b3c1724947860e 0xcc2814d298546 0x6342ed4d2b89fe)) (q (w 0xb5c1598bf29a5b 0x3540934d2f85a6 0x49a699c18d1a63 0x35c4954d35832e) (w 0x34de32c87389257 0x158c69cc5a31479 0x131429685e89a77 0x34fe0838d309a7b))) (q (q (w 0x350607783ed0a01 0x350e290868d0a05 0x18426a2c4cb0bdd 0x19443994d47880e) (w 0x1b8c5f24d498dba 0x195c2e0873897cb 0x38419a82c29a97 0x145a6a6c6b10546)) (q (w 0x1b8c4914d4f86c6 0x35461b1871a9247 0x18fc645cc891915 0x354e68d84c50a5a) (w 0xb926aac3610e31 0xb0a6abc10706e6 0x32c26acc0d50686 0x1bdc4cf4d5b8546))))) (q (q (q (q (w 0x357e3608af69abb 0x2d3a6b0c1970bad 0x11cc2824d638546 0x309c2814d658a06) (w 0x359e1488a6e984f 0x358a04fc09f0255 0x35ae36a8d698722 0x14826b6c19f0bdd)) (q (w 0xed26b7c51d00a6 0x35ce1be8d71830e 0xfca6bac5970bd1 0x1a40954d778c7e) (w 0xa8c35c82c29af3 0x2e163608b849af7 0x23da6bec4d90a56 0x73417048f78d9e))) (q (q (w 0x1a5c3508d6e9aff 0x360e0c583b29b03 0x5d40934d85867a 0x349a6c4c0d71b0f) (w 0x5fc1d94d8b8b7e 0x22326c7c37d1b1b 0x19c096488d8d9e 0x17a26c9c0d71b23)) (q (w 0x13742814d958b7e 0x3666132866e9b2f 0xec26cdc5b91329 0x1b046824d9d86fe) (w 0x16ec37e854c9a0b 0x124424987389b3f 0x368e35087169b43 0x369637184090c31)))) (q (q (q (w 0x369e151837f05c9 0xb026d4c4df1add 0x2240554dab866e 0x2d326d7c4c31b5b) (w 0x12cc3384db1831a 0xa8c35989109b67 0x36d620b851c9223 0xeca6dbc55b09d1)) (q (w 0xdcc17f4db9830e 0x36f626f85209b77 0x1cf26dfc4c50889 0x1b9c17f4dc19292) (w 0x15f436084fe9b87 0x371e2be89009b8b 0xb0a6e4c1e305f5 0x5e45844dcb8542))) (q (q (w 0x343668689309613 0xeda614c5c11851 0x9240e14dcd830e 0x138c09b80c69b9f) (w 0x374618182d6826f 0xeca6e9c0790431 0x11d41fa4dd5866e 0x325a6ebc43b1912)) (q (w 0xb9a64bc44b096e 0x4c3d84dd991f6 0x22964528011001a 0x147c29084131929) (w 0x2240ab4c958dc6 0xa0c49e41578b06 0x1954142866a927b 0x86a6edc51713ae)))))) (q (q (q (q (q (w 0xbda6eec1df050a 0x133c28a4ddf8dca 0x1264025841a9bc3 0xfd26f1c43b088a) (w 0x1842019c03309f6 0x14e422444fb8dba 0x1b8c6004de588d2 0x1d3e372874e9803)) (q (w 0x379e32886dd0c31 0x1d326f4c3690fdd 0x28826f5c0d101c6 0x137c6cd4a218ab6) (w 0x12ec0084d9b8ae2 0x263c66a4ded8962 0x1b6c47d82e499ab 0x8c26f8c10f1bdf))) (q (q (w 0x1c6c38b824d0632 0x2f416482b89be7 0x37d60ba8d308593 0x9601680250425) (w 0x330a445c88b0585 0x1762661c6df09be 0x4242894df7830a 0x37ee26786cd1bf3)) (q (w 0x1a4434f83630e31 0x24b62bd892c9bfb 0xd04160823d0e21 0xb9c02285149bff) (w 0x12042014e018232 0xdfc2d089aa9c07 0x69c0d58daa9c0b 0x26aa703c8070d72)))) (q (q (q (w 0x38262da86c9070a 0x27da061c5f70185 0xe6466049f780d6 0x1b140798b149c17) (w 0x255608e8954962b 0x32020bcc179024d 0x6446314c818a56 0x383e0f087a49c1b)) (q (w 0x6f411885f70645 0x2072191c81b05a2 0x202c16a86c315ca 0xe7c1ca8319103e) (w 0x2b963588303055e 0x205429689c7101d 0x165c2d488130a42 0x2b5440f8ab11566))) (q (q (w 0x20742b38d851016 0x1f9c1b986c3102e 0x8740c58a22938f 0xb5450e82431016) (w 0xc8c5728231138e 0x2fc07388110fce 0x2b74064881b01d6 0xabc17d81e311b2)) (q (w 0x1a4c4e342d58606 0x2b9411882431686 0x9c40887e7043a 0x1e9458a81c101da) (w 0x2b7446c81e105aa 0xc0c157881b05f6 0x704013821885ab 0x202c704881e8647))))) (q (q (q (q (w 0xb3c0de897b131e 0x204c10c821b05a2 0xc8c3d2811d008e 0x3f4181881b05e6) (w 0xa6c40542d18172 0x9c3f3821d02f2 0x1443d281c101da 0x3f405c82d105ee)) (q (w 0x32418182af05aa 0x206430e881685a3 0xb44191c6e505ab 0x25ee02c821c85a3) (w 0x202c4e3c1091c11 0x2aee06b8aba95cb 0x78c36280c30241 0x25a417b881100a2))) (q (q (w 0xecc093837301ae 0xca449c83530fce 0xb4418182af1036 0x1b840bf81090a16) (w 0x482061c9c7103e 0xc9c0f089398182 0x263c1188e0985ee 0xb4c34781bd15ce)) (q (w 0xabc40d80c305ae 0x1b8428582d10606 0x1b8465d89c7103e 0xc0c15789c7103e) (w 0x1e940e082148187 0x2b7417b811b04ca 0x1b9c181895503b6 0x35c3f34ae7855e)))) (q (q (q (w 0x20441698353024e 0x1e940bf8b150382 0x255440d80fd0236 0x2b9c15786e70606) (w 0x32ee16880c31026 0x20746c283530fcd 0x70458b8e1185a6 0xdcc57382d11036)) (q (w 0x1b9c1818cbb11b2 0x3842709c0c31026 0x8c451581bd0d86 0x1e9427080c70642) (w 0x32ec46c83731c26 0x204c373895515ce 0xc0c157881b0186 0x30470740c385a2))) (q (q (w 0xe5419388d905ee 0x1a3c0e081bd0462 0x287416b82d30d1a 0xb4418182af1036) (w 0xb52168c0c31016 0xb441cc81db1bbe 0xabc18180c31016 0xb462cb85128187)) (q (w 0xca4573c17f160d 0x383e0bf81269977 0x205a708c7910f79 0x38564028e138c52) (w 0x1ac448140c38186 0x36c62ae8db09c2f 0x144a70cc181024d 0x45c17349299252))))))))) (q (q (q (q (q (q (q (q (w 0x4400987a49c37 0x1b3c65647a5801a 0x32aa061c0c31012 0x23dc4f54cab821e) (w 0x27ae08385a90722 0x1944656c6dd1499 0x387e0de82149c3b 0x1c92710c00907e5)) (q (w 0x240a711c6ed0b42 0x77c62e49038ab6 0x389607e852698bb 0x4b2605c4dd1815) (w 0xe5c54a4e278312 0x2a566708acf143a 0x381a4d3c39b134d 0x15dc3d24ce18186))) (q (q (w 0x26ba3d2c81b0b12 0x20140f188f5086a 0x205c30e86291032 0x381e28385010d22) (w 0x10e447a86910a05 0x20140f189af085e 0x205c30e86291032 0x194c30c4e079c0e)) (q (w 0x206440281e3080e 0x1e9440b861d0c52 0x6b434584cd1c0e 0x1f9c0648ce11016) (w 0x6ac35c82c501aa 0x203c0618807034e 0x189c40b47a59022 0x3852191c3230f4a)))) (q (q (q (w 0x202c19187a5860a 0x386c404432399c2 0xc8e0d581a90646 0x36ca665c1811995) (w 0x165c39b4db38cae 0x4241cd86e10a26 0x1a0c3758cab1012 0x338440586ed103e)) (q (w 0x6fc10e43238646 0x381e15a82f69957 0x30c4038a430645 0x30c52188068647) (w 0x69c0d582c49c2b 0xf2270dc0c3100e 0x1a842834e298652 0x38b619482c09c57))) (q (q (w 0x17ca717c65915f1 0x1bcc3454e318922 0x1acc0d681ab09aa 0x15b2719c0c3100e) (w 0x16846b04e3588c2 0x131429785f29c6f 0x1a845d285069c73 0x1f9c38d897f02be)) (q (w 0xb0406480d50652 0x69c0d58e39058a 0x30c40386b30d82 0x207470a88110afa) (w 0x37d43f34e3b8646 0x201c0848e3b033e 0x16845e24e3b8186 0x271c4058e3b102a))))) (q (q (q (q (w 0x38fe0c085d89c7b 0xd243c287a11c6a 0x385419182250442 0x30c40380d50b42) (w 0x120434189d08443 0x1e9c3b7822597de 0x65c2ec8e3508c2 0x35471982c10442)) (q (w 0x69c0d585a11c36 0x201c3598e150646 0x2b92110ce3d0186 0x88611088151c76) (w 0x1c6a3d0c3f70cf9 0x35419487e70b16 0x207c37b82c50582 0x1b040d381ab0442))) (q (q (w 0xc8c40e8e151022 0x1b3406188070d66 0xc8e3678a5e8443 0x274a572c6cf05cd) (w 0x290c4084e158d9e 0x38ce06188070b16 0x1acc0d381ab1c59 0x17fa716c0c3100e)) (q (w 0x1364360850707b6 0x386c06480dd1022 0x88440981ad034e 0x18dc06188070d66) (w 0x38cc40b8e2d0a2e 0x205e3208516835b 0x38b631f84bf0ce5 0x6b43f380d50589)))) (q (q (q (w 0x201c35981a70356 0x14a457b41ad8186 0x25fa57bc4d90d82 0x6b440e4e3386c6) (w 0x2e9240ecce1035b 0x38e40af8501097e 0x20442bf85290be6 0x884409819f1486)) (q (w 0x1f9c194881d1016 0x1acc0d382c10686 0x30c40381ad0356 0x23741828c4c8fcf) (w 0xa6c3a085a91012 0x202c0d48e13100a 0x69c1608329103a 0x201c35987e7102a))) (q (q (w 0x1b240d581ad0186 0x201c3598e1b0192 0x194416a41ad8186 0x6b440f86df0e6a) (w 0x308a16ac2211026 0x6a41cd88090d9e 0x1e941e447e78356 0x308c40482c10652)) (q (w 0x1acc0d381ab0352 0x2012061c0c3100e 0x2f9c59a880f0c5a 0x1b3c36588091032) (w 0x30c11088130dbe 0xb5434f86ff18de 0x206c0d6881f0fce 0x19a2061c81d1016)))))) (q (q (q (q (q (w 0x11cc01941a78c6e 0x6a61818b168067 0x2cd20d5c6c51825 0x1b145c341ad8dba) (w 0xb5637389548443 0x21520abc19d02ad 0x1b545be47a58aea 0x201629788828fcf)) (q (w 0x314a1b7c6f706dd 0x15941f148078d8a 0x20260c18bac87c7 0x325a405c52d1a45) (w 0xc044e7480f88ae 0x204e0048a109023 0x26ea40ac6bf1689 0x1b8461e481986fe))) (q (q (w 0x207636e8c469037 0x327240fc6d51719 0x19dc50f48558d8a 0x220e3468ca08cef) (w 0x34024aac6c31691 0x1b346f049bb8dca 0x284636d8e00939f 0x317a50fc6971679)) (q (w 0x1adc6174a438d86 0x2cd636f8c34962f 0x24a259ec6db1bb1 0x1b745ff49298da6) (w 0x2d265158d10968b 0x20a5bec6d51c09 0x3ea040c0810012 0x1862041c0f90016)))) (q (q (q (w 0x201a07cc6150d32 0x1b4c71140fb89ba 0x186603988128c2b 0x2072403c6b31605) (w 0xe844dd445188a2 0x20762b28b169027 0x2d224ddc6c319b9 0x18a44604b178d8a)) (q (w 0x18743f04b498c4a 0x2e45424b878fbe 0x2e360da8940950b 0x11225d6c1bd17a5) (w 0x2e225ffc5510ab2 0x2f1a5c4c0c301a6 0x19c432d8bc78026 0x71c1f9820f086e))) (q (q (w 0xb5c118803508ea 0x1be412585030a0e 0x18d435086a30df6 0xda44b88bd90a2e) (w 0x304e360858b01e2 0xb0a617cabd19d1 0x37c1a34c358d66 0x6e41624c3d81c6)) (q (w 0x1e260618788988f 0x313632082970ce5 0x25c2629c5850fdd 0x145a62fc6f90af2) (w 0x131c2f94c9788ea 0x135c0818514993b 0x337635e82c49943 0x17b42f784c50a65))))) (q (q (q (q (w 0x30c3be828099c3 0x33a608781288efb 0x1aaa5fec8c317f9 0x344637b8d018dc2) (w 0x348e32083670a2d 0x37662b8858117f9 0x19641268df315fd 0x18fc5fe85bb138a)) (q (w 0x30a46ec89150e2e 0x17a26ecc6f71186 0x144a6f0c4c50a5e 0x67c2f94e018206) (w 0x3816262852f0afe 0x176a709c6291071 0x3cc63f4e1b8a9e 0x388e216850298ff))) (q (q (w 0x149a71dcc7f0a0e 0xb9a71ec6df09be 0x13a2720c1130556 0x2cf2721c565141e) (w 0x63c2ed4e45821e 0x391e1f98506831f 0x39262d485a31169 0x392e36686cf10b5)) (q (w 0x45c2da83911355 0x1fdc63188b29357 0x5ec0c287ca98c7 0x38c671885ec9c9b) (w 0x17ba38fc5850e3d 0x3712727c4bf0b06 0xabc6e84e518a52 0x32fe0c98cbe9ba3)))) (q (q (q (w 0x394e023804b0a3d 0x2a0e37184091505 0x395637985ab0e49 0x395e08485b51251) (w 0x16b608485ad0a25 0x100a72cc8f70e4d 0xa9438e4e5b8f2a 0x1a4435285068e3b)) (q (w 0x397e0bf812a9cbb 0x11842eb4e618212 0x30c50444618bb2 0x4c606181309413) (w 0x1cfa548c0c31521 0x30c3a1473f8186 0x1e76061879c8e87 0x1d123a6c0c30e99))) (q (q (w 0x30c3a547458186 0x1dd606187748e97 0x1dc23bbc0c30eed 0x30c3a447718186) (w 0x1db6061876c8e93 0x2c42113c0c3044d 0x30c5e44b118186 0x254606189509793)) (q (w 0xd2a585c0c31615 0x30c5cc434b8186 0x2f560618bd49733 0x2d2a003c0c3000d) (w 0x30c36c4b4b8186 0x342e0618d0a8db3 0x37aa445c0c31115 0x12944a840c38186))))))) (q (q (q (q (q (q (w 0x19fe33f8a369bd7 0x28de3a5876b03b1 0x398e42f861d10c1 0x38d4732c77f0f51) (w 0x399e1c28db89c6b 0x1ef2734c74b0ee9 0x2542735c64f0e8a 0x144a13ec77304fa)) (q (w 0x23bc17d4115822a 0xbec0ed82309cdb 0x39be34b86a30df6 0xb4738c14302b9) (w 0x19b2739c00b0062 0x1d42336c24b0482 0x1d923a8c06d0e7e 0x4d273ac1bb0e96))) (q (q (w 0x1d2c3a287750eba 0x340088826826b 0x19a23aec8bb0026 0x112273bc63f097a) (w 0xdd45854e798e9a 0x2a3a73dc3b3076e 0x66c1e64a8f869e 0x1b9c08d85209cfb)) (q (w 0x11cc64b4e7f89c2 0x145c37c8590992f 0x6d416245918e32 0x38be7178a4c9d03) (w 0x3a0e10d80290429 0x28ba4d1c6a31345 0x1b2c4664e8582ea 0x3543fa4e878d92)))) (q (q (q (w 0x57a745c0dd1d13 0x3e2746c24f049a 0x1e9c2b44e8f942a 0x105c28f45698ede) (w 0x7c73a47a7992a 0xf3264ac2c10586 0x49a122c24d048a 0x3a460bf8e758212)) (q (w 0x3a4e114822f06d9 0xb0274ac1050e89 0x284a74bc6b3036e 0x16643cd4e998606) (w 0x96c3274e9b8b3e 0x2c140ed89da9d3b 0x38452a49db85ea 0x263c39e4a558ace))) (q (q (w 0x3a861ee8e789d3f 0x10f26e4c6e51b91 0x3a8e1f68501004e 0x37e258ac3031629) (w 0x3a9e3698ea58b6a 0x20d2754c1e30c35 0x186a755c6290536 0x12c20a4ead839a)) (q (w 0x3aae75588c29d5f 0x3e2599c6e51665 0x1e442014eb187ee 0x5f40964eb38f36) (w 0x3ad275bc0691d6b 0x41c1704eb99516 0x2d4275ec1d31d77 0x5f40954ebf82fa))))) (q (q (q (q (w 0x3b0e06e81289d83 0x3912762c5a90ba5 0xe441704ec783a6 0xbdc68182f89d93) (w 0x2e4468182f69d97 0xe1c47f4d03855e 0x3b3e0d085f29d9b 0x1cd2768c6cd1355)) (q (w 0x1d3472d4ed38dba 0xbfc1fb8a409cb7 0x3b56372861b1483 0xfdc431810f14a1) (w 0x184c30881cd03c6 0x18cc5f288b10d9a 0x165c46f4ed78c62 0x3b6e08985129db3))) (q (q (w 0x35c24d5c9ab1161 0x18a44614edd86e6 0x5fc4e14835906a 0x3b862418e789dbf) (w 0x2cce31986311665 0x2ccc431837f1ae1 0x21dc45d827511a2 0xb8a771c8351d56)) (q (w 0x3b7439e4ee58cfe 0x18d445d8ee30dba 0x3aac43b82750c62 0x3b407387869dbb) (w 0xca419e82d30ffe 0x1cf446783730762 0x18c431a86dd138a 0x794755887704ea)))) (q (q (q (w 0x1e1e41a8207041a 0x3b941da816305c1 0x7343c388d106fe 0x3aac43b86cf04ea) (w 0x43c5b8890a8f0f 0x1b8c4d588d096e3 0x18c43c386130dba 0x1c7a3c3c6cf0c66)) (q (w 0x233c3ff86130d1a 0xca419b8335039a 0x18c431a83b113a6 0x1b3c13a86330c5e) (w 0x1cf238fceab10ee 0xdcc1bf88d10dba 0x213239ec6310c6a 0x1cf476e87870e3e))) (q (q (w 0x394238fceab10ee 0x1364695473d89b2 0xed23c3c57d0d82 0x9d476f47ff82fe) (w 0x233e7558877109b 0x233c468817f1b81 0x1b9413a86310c6a 0x1c7c4318eab10ee)) (q (w 0x23441bf896a8c6b 0x218c363871f8dba 0x104c4588b330c26 0x21dc319863100aa) (w 0x18d42cb88351d56 0x35cc45d48cf87ee 0x21dc31a82750b7e 0xdfc77248bb9d56)))))) (q (q (q (q (q (w 0x1b3c45d88d191a2 0x18d42cb8eab10ee 0x18c43198613039a 0x2ccc43148bb8dc6) (w 0x115c46784151176 0x1b947544457906a 0x3e245dc6330c62 0x1b1c46848cf8c62)) (q (w 0x233c0e6861109f6 0x18cc31888bb10c6 0x165c41a8eab10ee 0x183c76b48bb8c6a) (w 0x183e41a88bb08ae 0x1b6c307871f0c25 0x102459988b110c6 0x165c45d83f708ae))) (q (q (w 0x18cc31888350c6a 0x3a5a22bceab10ee 0x64c1da460f8666 0x18d606e88148c67) (w 0xbda38fc61d1185 0x9844a84835855e 0x21de34a82f690c7 0x2ac2458cd6f1b69)) (q (w 0x230e2cb88bb870a 0xbfa467c74d0f29 0x1c1a468c37301fa 0x37ea4b5c6ef0aae) (w 0x1ddc3e149ab8b2e 0x35ce2978af49667 0x23226e0c055082d 0x286222bc4570e3e)))) (q (q (q (w 0x1bb4384471f8ab6 0x3946664815c9193 0x1b6274bc37311fd 0x19aa754c0d9019a) (w 0x115e22b862f0c62 0x1dc2317c3731809 0x16844fa46319696 0x3b5e02c821a9d57)) (q (w 0x39e24ecc19513b1 0xa941604edd819a 0x169432587249dc7 0x3b9e19b8ae68c97) (w 0xafa774c7490f69 0x1b045eb4eeb81ba 0x17c3a1877a97af 0x3082776c28100ca))) (q (q (w 0x2e643b84c2186f2 0x3bc626385ea9ddf 0x13a427580db0f15 0x1dc40e887449de7) (w 0x3bde08788e09deb 0x3be637785390e0d 0xb1277dc18102dd 0x1b3c6b14efd91f6)) (q (w 0x40c086874c9dff 0x37560cb8dd49e03 0x2942781c5590bb5 0x43c782c03f007a) (w 0x17b426385329e0f 0x5f40364f098bde 0x1d9a3aac4490eaa 0x32473a4f0b8eda))))) (q (q (q (q (w 0x3c2e78581d89e1b 0x3c3e1c183790ee9 0x3c4635684cf1c85 0x353a789c63b12a1) (w 0x153c70b4f158b0a 0x3c5e265866e9c2f 0x325664a82350581 0x223278cc48512a1)) (q (w 0x168c446c11711f6 0x31b62af8c6c9e37 0xb02672c11719c9 0xa8c1d889d303ee) (w 0x2024253895083ef 0x3c7e251843c9e3b 0x3c861b981cd13a5 0x4a2791c1af1281))) (q (q (w 0x3c3a792c05d021a 0x380a793c3b70672 0x8ec3ba48cf919e 0x1d3420085149e53) (w 0xc4c1d84f2b9e02 0x233218bc2ad062e 0x22e43fe88cb1aba 0x1b0c3708dd89e5b)) (q (w 0x217c45b88c5118e 0x319e2c28c669bb3 0x16c4287848b1249 0x1dfc3d4856a9e5f) (w 0x1dfe701850e8ad7 0x80e35885570405 0x1c223d4c9c71071 0xd746f44f318c76)))) (q (q (q (w 0x15cc2c18b8a9bd3 0x2f4c01880f69e67 0x3c045ff4f35979a 0x17442cf81271e6f) (w 0x3ce626786b109d6 0x25525efcbdf10c9 0x3c1c3aa4f3b86ba 0x14fc23283df07ca)) (q (w 0x13ac27688f119d2 0x133c48584890d62 0xf7e366810f11c2 0x1d560cf858519c1) (w 0x176a72ac6cd1ca9 0x2ffc2748f3d88be 0x217c5e688c497ff 0x7421087889e7f))) (q (q (w 0x74210878a9e83 0x108628a81290912 0x3ce42e8801d0259 0x1ac426784ed09d6) (w 0x238429f84208ba3 0x133c27584ed08ca 0x2ffe5ff84488843 0xbec37286e11199)) (q (w 0x2c2c79383b49e73 0xd2411387829e4f 0x3d0e748883c8693 0x37ea7a2c4810bb1) (w 0x6dc15f4f478b46 0x3a444124f498666 0x17462e88dfa9e97 0x10ea798c33b1e61)))))))) (q (q (q (q (q (q (q (w 0x31a407c4f4d898a 0x2b7e22b8ade98d3 0x8c27a7c1ed0c2d 0x115c17c83950732) (w 0x3d4e67388529ea3 0x3d560d88333057d 0x186a37ac6f51725 0x1e5c2fa4b938caa)) (q (w 0x3d5e37082fe8beb 0x3d663f6836310a5 0x263a66ac45719a9 0x155c3cd498f88ae) (w 0x263c7ab4f5b8aca 0x22dc2c287fa9ebb 0x224c2c287f29ebf 0x314e62988709ec3))) (q (q (w 0x1dc2771c3311dc5 0x217a7b1c3770702 0x3d9622b88491022 0x1e225bbc27b16ed) (w 0x1e2627584ed08ca 0x3d9e07181b31281 0x1c1a7b4c37b0ee1 0x1be45c74f6b8d0a)) (q (w 0x3dbe72488be9edb 0x2d1a016c02d1b9d 0x21cc6e7c6e10736 0x19447694f7190be) (w 0x1b841cd87369ee7 0x3dde3c687649eeb 0x3de636e865f1389 0x100a5afc11316bd)))) (q (q (q (w 0x115c1cb4f7b83a6 0x8c622b8230872f 0x21f243fc45710fd 0x115c3f8487d88ae) (w 0x280e22b8a028fe3 0xd4a4ebc45713ad 0x115c50e435388ae 0xd3e22b834e943b)) (q (w 0x2a5a4f7c45713dd 0x115c4084a9788ae 0x2be622b8af89023 0x2bba4e5c4571395) (w 0x115c5824aef88ae 0x3622b800c960b 0x2aba16ec45705b9 0x115c53b4aaf88ae))) (q (q (w 0x25ce22b897294ef 0x4a008c4570021 0x115c4b7401388ae 0x206e22b881a92df) (w 0x2bc2624c4571891 0x115c5214af188ae 0x1cb622b872c9487 0x2152632c45718c9)) (q (w 0x115c4dd485588ae 0x31be22b8c6e9377 0x31ca54ac4571529 0x115c66d4c7388ae) (w 0x2a9e22b8aa699b7 0x2fe24f3c45713cd 0x115c59d4bf988ae 0xa4e22b82929677))))) (q (q (q (q (w 0x24f26f9c4571be5 0x115c6ed493d88ae 0x37b622b8dec9bb7 0x2a3a5e3c457178d) (w 0x115c74f4a8f88ae 0x3a3e22b8e8e9d3f 0x38ba50ac4571429 0x115c4ed4e2f88ae)) (q (w 0x115e22b8e6e93b7 0x1b841cd8aa31d95 0x3441f4aa3855e 0x3df61bd87749cdf) (w 0x1c223c0c7490f01 0x159c3884f7f8d0a 0x4c3e44f818d62 0x4c3df4f83801a))) (q (q (w 0x4c008880c9f0b 0x19243384f87801a 0xd6c0cf89469f13 0x35c1b282d29f17) (w 0xd641cb43658192 0xf2a7c6c3cf07a2 0xa0c1468a1d072e 0x447374f8d9f1a)) (q (w 0x39227c8c0131f1f 0x263c57f4f938a16 0x1d544fc4f958dc2 0x24f27cbc4e5108e) (w 0xb4c16b887d0562 0x256a43ec6c306ba 0x4c3d54f9998e6 0xd747cc4f9b801a)))) (q (q (q (w 0x3e761ae89469f33 0xf441e583951279 0x2be449e8b389f3f 0x374259ccf9f06a2) (w 0x2c3a577c6c315de 0x27127d0c69d0562 0x1c6c28b868d0cc6 0x24ea7d1c5ef0dee)) (q (w 0xad4704493b8d1a 0x382637089db0462 0x3e127d2c6850581 0x1dd27c2c00d0022) (w 0x1fa27d3c32b0666 0x3744234fa9867a 0x3eb67d2870a9f57 0xeca7d7c29d0435))) (q (q (w 0x3247484fb1865e 0x3ed64c78cc09f67 0x4aa7dbc9d71f45 0x33c3a68fb980b6) (w 0x5cc73a4fbb81b6 0xa1414882309f7b 0x10827e0c2171f7f 0x1b3435883df021e)) (q (w 0x3f0e0848df487bf 0x6ea7e2c38112a1 0x4246c34fc78ebe 0x208c6e788249b0f) (w 0x361c4014fc9906e 0x214406e8e909f97 0xa0c1468e089f9b 0x1762704c39b0792)))))) (q (q (q (q (q (w 0x16478f4fcf9c06 0x171a78fc12d0bb2 0x3f465a38a4d093a 0x2e2a4edc98f13b5) (w 0x190443f4fd38af2 0x3efc32c866e90ff 0x1c6423783551396 0x1b0c37b863f0e2e)) (q (w 0x4c00880149fab 0x3c8470e4fd7801a 0x9d44a44f219bce 0x3de67bc8fb69293) (w 0x3ede32882910cd5 0x3e6a7bcc5851ef1 0x447c14f9b8022 0x3f661ca82309f07))) (q (q (w 0x32406b898b1005 0x3f761578dc89fb7 0x3f7e6e486a711e9 0x2d7c7f0c25d03b1) (w 0x12042244fe39c82 0x17645b584611e02 0x3f962d0812301b6 0x377a7f3c8f51019)) (q (w 0x2f3445e4fe983c6 0x378c5664feb90ba 0x45c5654fed8536 0xd7455289609597) (w 0xe647ec4aa58d86 0xf861f08ea09fb3 0x3a8606780db0e99 0x1fea7f3c3d91fcd)))) (q (q (q (w 0xeda7f7c8c51316 0x9941094ff1846a 0x8f41604ff39396 0x1c9c74e83b09feb) (w 0x3fe625b85ee9fef 0x37ca7fdcbb10761 0x72c10a4ffd98ba 0x261c7ef4fff9d06)) (q (w 0x1bce3798ad6930f 0x1982800c7690f35 0x8ec0dd50038966 0x31bc1e650058586) (w 0x2a5c141834ea00f 0x35c40150099f3e 0x403606b87f8a017 0x143a807c10d0e95))) (q (q (w 0x1b4c26788e11fca 0x28ac7a88ad89fcb 0x8fc3c05011855e 0x382c50e501384c2) (w 0x15ae232856aa02b 0xbda167c2cf1fe5 0x3f644c64ad195a2 0x405615790149fe7)) (q (w 0x10fa80bceaf0435 0x1ec7d750198836 0x406e32a86129f5f 0x17ca6b0c5a31ac1) (w 0x66c1e3501d8996 0x40867508448a03f 0x3172811c0451cb5 0x8c2812cddd086a))))) (q (q (q (q (w 0xb5c16982b1037a 0x40a61fb890aa04f 0x40ae3e480e70fd9 0x40b62b985830025) (w 0x35e2817c03d146d 0x67c80450318326 0x197436e89c4a067 0x19641428acca06b)) (q (w 0x40e62cb8d48a06f 0xd3c1af86591405 0x15cc8168f8ea077 0x4ac03487ce9f1f) (w 0x8c450a901aa05b 0x15c42c08f90a07b 0x12647df9016a07f 0x37247ef82b511de))) (q (q (w 0xe0c7fd501783c6 0x410657184409ff7 0x2052821c64901f1 0x122481150458046) (w 0x133c28a88e105ce 0x41260e682e6a08f 0x3d8a774cee90c79 0x1dfc2e9504b8e8a)) (q (w 0x413625f85f28eff 0x40ca827c4bd0ce5 0x375c68d5033860a 0x414e0bf82fca0a3) (w 0x39e23b4c7691d35 0x410a1ffc40107fe 0x15ac2754e7987ee 0xf9479b456b89da)))) (q (q (q (w 0x3cde26784ed09d6 0x3df278fc3f71e3d 0x275c48a4f7d86ea 0x6c15f50438b0a) (w 0x27a61b989e8a0ab 0xc441a4c23b0691 0x19047ec83c8a0af 0x382282cc3050536)) (q (w 0x1c6a704c3050dee 0x16347e9505b93ae 0x417613289729fa7 0x1bdc39a849d168d) (w 0xb742f18954a0bf 0x654502506186ba 0x418e0848e18940b 0x3e6a832c1951b21))) (q (q (w 0x27fc76550678ae2 0x194c07c4ecb85ee 0xfd61fa843ea0d3 0x1c6a835c641072d) (w 0x41b67e98b8b0df2 0x41be70e8641131d 0xdcc1e5817311e1 0xa8c16188ff0652)) (q (w 0x24c2838c0dd0d7e 0x19c2839ce1d20d6 0x41ac33550758ca6 0x41ae66d86511c3a) (w 0x13ac3bf80c30f29 0x1dfe35886cd099e 0x1fea83bc8891051 0x18a445b50798c52))))))) (q (q (q (q (q (q (w 0x131483ec82f20f7 0xad46ef507f8ce2 0x420e49e821aa103 0x41ac709ce13118d) (w 0x421e31488c6a10b 0x184a656c65f1959 0x18a441050898cbe 0x20ca846c8492117)) (q (w 0x10c467508f9692 0x2b1c2e980af01be 0x1ac426784eb13a2 0x1f9a06fc55d0b42) (w 0x3f646ef48cf8c92 0xc1c15781e3175a 0xd841cb8caca123 0x2b6c6814cad95f2))) (q (q (w 0xc0415786e10736 0x340e5d68fd895b7 0x423a3c4c2a70f11 0x7d46899093a10a) (w 0x195483f50958c4a 0x11c03f507f98de 0x443d750979d06 0x258284cc013001a)) (q (w 0x1b342eb854f129e 0xf241b9894702e6 0x22e24a7c29b060e 0x27fc137901b159a) (w 0x6f435382b10462 0x24ec16982d71ec2 0x1b0c06480d7154a 0x24ee183829b0792)))) (q (q (q (w 0x423a7b0c173024d 0x406e41890850c3a 0x4216425906b10a1 0x423e433906b10c1) (w 0x426e1828fbd1671 0x25b27cbc0dd1f2d 0x2a9284ec9410bf6 0xc1c06480d71ebe)) (q (w 0x373c1859070a13f 0x1c0c41c88211f92 0x344c6fd8597212a 0x41c606e83de9f93) (w 0x142c2d18f9707bd 0x3e5e6fd8597212a 0x416444d8d1b1edd 0x3e5c14d908f1c12))) (q (q (w 0x344c6fd850b0c3a 0x38244634f6f9f92 0x142c7b78f9710be 0x2582704cfc91a26) (w 0x19542a782310df6 0x131456684eb1352 0x23347c988bf1276 0x133c14d8f991136)) (q (w 0x187480d86b1060e 0xc1c7cc88c69277 0x382449d88311edf 0x24ee84a8dfb1a26) (w 0x1fa441989e520fd 0x279630e88291042 0x211c689c6551599 0x21826fdc8411096))))) (q (q (q (q (w 0x344e58d885d1a26 0x382618281db1ffd 0x187467390631a25 0x42746fd4f939c12) (w 0x3e4c2d0861d1a26 0x133c4f2893d1c12 0x382442f49e593f2 0x24f42da8ce71bf7)) (q (w 0xd8457c89e51062 0x42541ae836306a2 0x3e4e30e908493cb 0x38247c98721211d) (w 0x3e4e30e9093127a 0x1fac5199037108d 0x1c84410884110a2 0x27e457c86b1099e))) (q (q (w 0x3e5e194835d06c6 0x208c7e4c65919a9 0x24f46fd4fff9072 0x2be47c98f971ffe) (w 0xd441b08329212a 0xd4649d89e506ba 0x230249dc62d20e1 0x5cc09380fd202e)) (q (w 0x142c42f83051672 0x189c31688310c46 0x2cac06e893b083a 0x253a49dc351083a) (w 0x23c24a7c35d0b42 0x5cc42f894f213e 0x20c446089472122 0x188c313862d06ba)))) (q (q (q (w 0x24ea4a3c3511276 0x18b431388311ede 0x21ca1a8c351128e 0x37484e493b8c52) (w 0xa84468867e928f 0x25b42fd8a2d158e 0x41b24a7c0dd0b42 0x314c4bf8c49080e)) (q (w 0xd443728d870fde 0x1a4448b861693cb 0x1b944a780dd13ca 0x251c429861d10ea) (w 0x101c834491786a2 0x15c42c08b8a93cb 0x29742da89169893 0x20f430e8875128e))) (q (q (w 0x21cc1a8886b1276 0x189c439491786a2 0x245e1a8891718a7 0xc7431f854d1715) (w 0x1a4435282310e2e 0x165c47a8c5d0d3e 0x42428a8ac707ee 0x21c42628c491352)) (q (w 0x297437289e5129e 0x187443a872110a6 0x209441e86cd099e 0x21ac48b83291276) (w 0x245e1a8887306a2 0x33544a7c6411f6d 0x19442cb8ef710a6 0x1b3430e88751a92)))))) (q (q (q (q (q (w 0x21ec37b893b104a 0x21cc1a88c53122e 0x2854844491786a2 0xd92624c6dd0462) (w 0x19c410681df040e 0x2e2c259865313ca 0x35c3f78c5f12fe 0x37ee259907486cb)) (q (w 0x12f477bc63f0ce5 0x1bec7df8dfb1716 0x385c38d4f6f8df2 0x21d47b786c306ca) (w 0x245c31488250c3a 0xd961a8862710d6 0xa1456680df10e1 0xd944e58de90caa))) (q (q (w 0x21ac3148825122e 0xd4430e88750c4e 0x165c66a8f5281bf 0x21ec6168d490ca2) (w 0x21ac43a8f6f01be 0x18a4313861d104a 0x19a206fc91706a2 0x37c43943658966)) (q (w 0x190411840df86a2 0x1bec5e8851706a3 0x39b248bc71b0d3e 0x4e42a64de98dca) (w 0x351a70bc6930d1e 0xdac7e44d478ca6 0x73473c4e6d93ae 0x3dbe54d90669ea7)))) (q (q (q (w 0x1a7c37d8bd10461 0x197e32f8cd49f27 0x4b27cbc4a70bb1 0x3ffe0338fb78326) (w 0x4aa80dc74b1f4d 0x153c6f9503780ba 0x41a618c836ca0cf 0xb024b1c6eb12c5)) (q (w 0x14b4541506d8362 0x38f62e18e3c9507 0x1e1a58ac2af1629 0xc0c7ee47878a52) (w 0x390636d8e409fbb 0x2782838c6c91249 0x1b6c5af49e18d5a 0x21f6183887c96bf))) (q (q (w 0x369a7ccc3071f31 0x1b945e84da78daa 0x16b626a85ac97a3 0x1c72623c6bd188d) (w 0x1b8474f471d8d7e 0x31de3718c769d3f 0x4052325c6d10c95 0xc147cf46d1860e)) (q (w 0x3e361838f8c9f3f 0x40224f3c19f13cd 0x1ae465b5009860a 0x2ce61828b38996f) (w 0x37fa510c6b71441 0x1b1471d4dff8d72 0x390e35b8e429c77 0x2952500c6bf1401))))) (q (q (q (q (w 0x1b6c5b84a558d72 0x3b9636a8ee496e3 0x2a8a7d0c2af1f41 0xc0c5774aa38602) (w 0x4056083905295df 0x3c1a829c6ad0e15 0xb341674f078db6 0xb3e2c28fa2859b)) (q (w 0x2f22002c0051fc5 0x1b2472c46bb8d76 0x396636b8f2a9793 0x255e361836912ad) (w 0x269a795c03f1e81 0xd0c52a49a7860a 0x1636d800494ab 0x411a7a0c3632075))) (q (q (w 0x16144aa4fa38db6 0x1bec1a8495586d2 0x275c1a8c71b0a2e 0x196e32d86709fc7) (w 0x1a4096503b8966 0x193a83ac193208f 0x12c40064e119c22 0x2e04498507f8976)) (q (w 0x3ca63a58f289703 0xb12842c3e109d9 0x16421f50898366 0x3042849c12b211f) (w 0x145c5ec86fb0496 0x35c3f44c1198be 0x427607087fca12b 0x25c284fc0e10ff5)))) (q (q (q (w 0x30461b485851822 0x43c485902305c1 0x408e5af84cf01b6 0x16ec4b780131cdd) (w 0x3f6e7ed88669cdf 0x86a850c0d70ff9 0xd544e58fbf03b6 0x32851c6c31ba2)) (q (w 0x272c81346458c8a 0x429e4e380dea14b 0x42a6418861d1065 0x189445c50ab9692) (w 0x3f962d08fe4a15b 0x16844e881971e3d 0x42be4c78e1c9e3f 0x189c41850b1985a))) (q (q (w 0x2332859c88920ee 0x3aca85ac8390c4a 0x10c3bf85590aa2 0x1dfe36684cf0a26) (w 0x42de313862d1061 0x27447728f530e55 0x351c5c74f538b42 0x1caa85cc6970df2)) (q (w 0x2b8c27d50bb870a 0x48c2eb4ae38b2e 0x1a446f9854f09d6 0xfdc6f384fb04ce) (w 0x1b3426785130a1e 0x165c3288e1d0d62 0x42f685586f71a92 0x16ec5fe86291f35)))))))))) (q (q (q (q (q (q (q (w 0x39dc85e907d1852 0x1bdc3288d490dba 0x42f685b90772156 0x384a7a9c37f1ea5) (w 0x42f606f90bd138e 0x10842d8c5b12045 0x1ac43668ce7021e 0x143c240877e8843)) (q (w 0x2144724862719ea 0x1b34267850b118e 0x38744a7898e8eff 0x1dfe3bf88be929f) (w 0x408e7df822d1891 0x1bdc3288ae31a91 0x180406f84cf0efe 0x11fc72d4ae38d9a))) (q (q (w 0x171c057841f0042 0x153c2a084eb09d2 0xfdc0218c5d1be6 0x35242cb85130a1e) (w 0x1a7c348877f1c3a 0x133c2858ae30d32 0x1b3430090bd01be 0xfdc4e740af8d62)) (q (w 0x1dfe7e680de8b8f 0x160481f89d31f05 0x7340f186911be6 0xfdc6f384fb18ba) (w 0xdcc2cb85bb0a1e 0x19446a486dd1852 0x2bc3bf86f71c3a 0x2be85e86cd099e)))) (q (q (q (w 0x1dfe463861d1199 0x2b8e424861d1095 0x45423084811d65 0x61c67a8b650a1e) (w 0x189c30e88b90b46 0x217a7e6c6cd099e 0x168c6fc50bf9e36 0x1b342678fcd116e)) (q (w 0x22e27e6c0df015e 0x251c43050c1926a 0x165c6fc49478c3a 0x13144d4898f15fe) (w 0x189c30e889715ff 0x1b8485e86cd099e 0x188c57f8894a187 0x133c37090c31182))) (q (q (w 0x2bfe3bf90bd0d9a 0x251c861c88510bd 0x37c0578ae315fe 0xdcc39540af9f9a) (w 0x3e4353864905fe 0x144c1fb80fd0c2e 0x251e2d086e513a2 0x3582057d0a7015d)) (q (w 0x180c2874aff8a9e 0x233473687fc9f9b 0x6647ed8126a14f 0x22fc58c8faf0fca) (w 0x3f740f1894f01fa 0x3e1a862c30305be 0x3f5466a849d0a8e 0x2ff2863cc2d1036))))) (q (q (q (q (w 0x3f5466a849d0a8e 0x30b4863861d1036 0x43142fb877f1a22 0x219a2a3c6c3055e) (w 0x3ff2862c1f507be 0x13ac287854f07ee 0x42f435886cd099e 0x1b7470e80af0d86)) (q (w 0x431437b8d490b2e 0x37c85e80af0a8e 0x167c7838e5a9ffb 0x339c087890b0256) (w 0x133c06780db032e 0x231c45f88670c4e 0x37c85e80af0a8e 0x332a7fecffd0c02))) (q (q (w 0x2bc673885d1922 0x1b0c8524c918b2e 0x1bdc6488d48a14b 0x42f405785471ffa) (w 0x3c6c7314c9181be 0x37c2a38c912182 0x251a2a3c0af217a 0x42f40f186cd099e)) (q (w 0x3ff60c981269923 0x189c4498faf0fba 0x37c2a38c91116e 0x3f7407e81e30606) (w 0x3172648c0af217a 0x324406490a50b8e 0xc0c7ee86e501fa 0x28322e3c0af217a)))) (q (q (q (w 0x25b47a983db1e3e 0x133c272850b0a62 0x28341ef885c941b 0x37c2a390bd03ea) (w 0x16c46734a0d8b8e 0x21742d8c62706fe 0x171c5068fe5116e 0x171e06f85470c02)) (q (w 0x176479584811e6d 0x40c2ac812d13a2 0x65c4b681270bae 0x28362d086b1099e) (w 0x37a648c61d0ff5 0x3fba506d0c1141a 0x32485080d70c3a 0x28344c5c0c91316))) (q (q (w 0x2bc85e87030606 0x398a506c5c70a8e 0x151c2e38a0d1596 0x3ebc7fe87e48a8f) (w 0x3f740f18b1901fa 0x42f418180df129e 0x431c68845c7815e 0xabc36185f70efe)) (q (w 0xc0c7ed85c6941b 0x376430e8a0d129e 0x151c2e682df0e06 0x13aa2e3d0bd015e) (w 0xfdc62e8a1f20ce 0x1ac436684cf139e 0x3f7407e86e50d86 0x78c1578ddf06e6)))))) (q (q (q (q (q (w 0x283685e80af0606 0xfdc0648c5d2149 0x1b9407e89cf141a 0x42f405783031fba) (w 0x2dcc11845c78b8e 0x24a506c6c31396 0x115c265826d133e 0x64c07e8b8705ea)) (q (w 0x164096812902e6 0x76c1428e2d0436 0x153c6918303141a 0x171c4c586b109d6) (w 0xc0c2a384cf0e06 0x24e06f90bd015e 0x115e313861d112d 0x115c44a86231181))) (q (q (w 0x3a3c8148d1288af 0x180411782850caa 0x173485e85c7941a 0x13ac2a78d230126) (w 0x151c05786b1099e 0x1a7c4bf90b89317 0x2c64805899f06d2 0xf641ea84fa943f)) (q (w 0x17044b78013001a 0x19446a48fd50b76 0x29ca4b7ca1f0dee 0x17342c28f5f0b62) (w 0x171a2d8c0d701be 0x173426785b11a46 0x24c85e896f0c02 0x16c605785471316)))) (q (q (q (w 0xf7a2e3cc911e59 0x24c73190bd03ea 0x35742e340938b62 0x271c2e687030efe) (w 0x37c2d8809301ae 0x3a3a049c547015e 0x8bc32a8ddd1d5e 0x4c00683d8815f)) (q (w 0x1a4438d40df8022 0xad462445478d3e 0x263c6ef85b18d4e 0x221442e45c783c6) (w 0x262e240877292df 0x282250fc4230bb1 0x40c0934a0997de 0x2b2e086812694e7))) (q (q (w 0x3d2415f81b91115 0x14ec2874b738d7a 0x344e3c987971c06 0x1e5c689853b0229) (w 0x15d42c38f9a822b 0x344e1f48b8a8a77 0x357607484dd12e9 0x353a6ecc39b20bd)) (q (w 0x66c54b4d4f8b16 0x380e6568914952f 0x140278fc6550ce1 0xf0c78f4f2b8062) (w 0x131471c891715f2 0x25ca796c57d0dca 0xe64143c3cd050e 0x3d2637289169e6f))))) (q (q (q (q (w 0x1b0437b89c91201 0x27261958b0a9203 0xecc161837314b1 0x3f562458e5a9ea7) (w 0x3ca6188801b1e51 0x263c2cb8c6b1201 0x3f6e37b8e1d1a92 0x1354473848b10c5)) (q (w 0x118428985111252 0x218e36685a117ba 0x21b27f2c2771751 0x3ff60498fef9d22) (w 0x3bf264ec52f1939 0x21cc2f581b50b2e 0x1f4c2be852f098e 0x396a77ec87110d6))) (q (q (w 0x23ec28a90298912 0x3bf285cc689054e 0x418c3598ffd1d22 0x19c0358e7502e6) (w 0x3d2c7a181090252 0x15c42c088a49dfb 0x42e410082c49e97 0x424094806b00c6)) (q (w 0x210c41586b31e4a 0x80604986010d9a 0x22da7fec0f50a05 0x18c85c82c5036a) (w 0x3c94300812900d6 0x20bc42386b30212 0x225285ed0630d9a 0xb140da87df193a)))) (q (q (q (w 0x1ac03380632172 0x180435981090252 0x3c96792857d0d9a 0x19c4208c9d0f9d) (w 0x3c94084812900d6 0xdcc1434f258afa 0x1fa4289836311ce 0x5f40ba85b50f9a)) (q (w 0x380c41c8109024e 0x15f436086cd1e4a 0x3bf410090bd1f7a 0xf2c82e83d08403) (w 0x3a0c12581ca8797 0x9941184efd842a 0x3c96324892884cb 0x3ef614d90590ce5))) (q (q (w 0xa6c1b08e0915f1 0x15f4372891720bb 0x1fe471b8802922f 0xeca85cc54f0b16) (w 0x23460c5817911a2 0x234285ec54f1995 0x2902468c3351b96 0xdcc32480f911de)) (q (w 0x251c34188e70e4a 0x21c24a3c6e50b42 0x1fd2520ce9120c6 0x23d2831c57d0b0a) (w 0x3c7a862c3d907aa 0x431e7f1829d0996 0x15f482189010cbd 0x19247588510a087))))))) (q (q (q (w 0x410c43d8e570b6a 0x20f40848fc30fde 0x78c0498e9110da 0x3fba520ca410402) (w 0x29060498a410d82 0xcb619683390ee9 0x2902236c46d07e5 0x2e12520c2012136)) (q (w 0x35c25c2c63f1b46 0x3a444294d7184f2 0x327453d4da39482 0x19c253dc1730afa) (w 0x351426585971e4a 0x215c03487d10536 0x49c094817314f6 0x1b042be8e0310ce))) (q (q (w 0x29ee084809310b2 0xb0c16282611e51 0x24a426b88e7007e 0x1684289851111f6) (w 0x6343f68d0510ce 0x24c42c81270252 0x368c53d885d0212 0x1b34520883b0d66)) (w 0x2018402 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,25389360799403214108672004),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(18,6789194545579405975685),(22,98967322140813),(25,14832672917),(64,109962438246537),(65,116560313417877),(71,108313439240333),(73,16979255381),(75,99512312578089),(79,364809163479588879),(87,571992983282154449124866752681),(97,1842018980395655174),(111,124809201172684),(124,130857387475110),(125,972894630923640979),(138,67294560863512778165330033480385003592),(152,2878034374362090676251),(153,139650863194285),(154,127961125034878453847724438508667156873220),(155,8080475631340185878675),(164,102265387180181),(171,8301958157414907936913),(183,563003286044188704),(188,35736074240020),(199,436899746758762513),(211,15973613677),(212,9334876759545986842757),(213,8117535783463230546077),(214,1148544913740587177),(221,10773348923201055662084),(236,10847144907794660253702),(251,292188910518474554870438731817),(256,9335092931772841115668),(257,68725584339004),(272,8117540287063797440645),(274,38387748641262869798314016),(275,220455974060076),(278,1071976571437711533),(280,12483674284),(290,1067459227310989472),(298,2398355982998862823446),(300,74357461157846294518423702),(306,105015844151468),(318,1825617434191872281639170223775790),(323,626471412470835603105121566865),(329,7121289991448763277457),(342,14905230450026009223186),(351,32988905898004),(355,139104060145843),(356,837771247731761301),(358,626455393059973521956687487112),(359,77078356066365881487458461),(360,1004367593928802326),(361,846777897163456660),(362,7932928714643804070023),(366,9334921797192333459616),(368,34088551759894),(372,6715317457704702353462),(378,855785096552431766),(382,46732801212438),(395,122103906101030099490308114),(401,35737819324454),(406,1819489987679600669),(420,37479061866046405432614940),(421,37478951172067865758367772),(423,106115557081245),(424,1139544860908814510),(425,103915996954781),(434,130857723093193),(439,77078282130749907755303060),(440,1135011022027219100),(459,140200686117036),(466,139650863194294),(468,113261375840399),(485,76473561092631299072917664),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(495,391859900516728852),(496,27203967239142594794635270),(497,68726255427661),(504,116561924391109),(505,112163609419908),(506,64080743203954847623741572),(511,31133160660864922755940356),(522,963883583378350214),(523,1035941177416278150),(524,1035945575462789254),(525,1035945575865442438),(528,314467601276627437511900643383),(548,224306412503116),(550,112709740839044),(552,140203236368577),(553,113809252466820),(555,1884360),(556,120406322233476),(557,224307217989731),(560,53332622811168),(566,114912388489348),(579,9408708775686396371120),(627,302093037177397447633133781013),(631,50583239688212),(637,1148548762367180998),(640,990910679573102740),(644,9335115471769868869780),(648,51682885550102),(651,139104060407996),(655,999917878962077846),(658,1013428127551529110),(669,9335047913926496157736),(671,522469789684899860),(675,139103456428220),(692,29017651170518961356374044),(693,2515306021959461808328657206476820),(711,1148553160413692070),(712,626471413061271037147977580700),(726,7919591511),(728,9408879909723121746089),(739,9408879910273145995433),(744,53332153114644),(762,3763586205431351590988),(763,1884387),(774,131404995559591),(775,454899300049502253),(778,572025879535558743),(780,8523301086746065051783),(791,105011884302433),(792,2140070035821533782020),(793,35738289045521),(794,46733808074805),(802,9335119974269313196165),(803,138554371571884),(805,572024229798355023),(813,114363102265519),(815,9408979015303471423660),(816,1144045712428351662),(822,130855843766437),(827,68725651431484),(830,6510272582),(831,69825297104947),(861,30528771529027799841030148),(872,9076667382909313130665),(876,255033179546539802133392408580),(889,69825095983169),(890,69826907979835),(896,74357940935341590908985522),(910,46733271195701),(911,563003285440045109),(912,46733271162933),(917,69826371108926),(918,1148553159809441964),(924,140203706269886),(925,73752260369267732111327373),(926,1139534415213011140),(927,213856219611140),(928,8523276326),(929,216055242866692),(930,218254266122244),(931,4612100396326712680468),(932,213858904293420),(933,222652312633348),(934,224851335888900),(935,75566866777478066511241399),(936,21762140573662811898560516),(938,76472860125375243847475357),(939,572025876515348512),(940,572010485097168925),(941,3318037),(942,1008926177124515936),(944,3219749),(945,3252517),(948,1328615222764298316),(950,216057927548972),(951,213861052039244),(952,217707194990636),(953,3320778767723590647824),(954,222105241501740),(955,224854020571180),(958,121332028120386467543837097988),(959,17047535742),(960,19345063877848428137775132),(963,1139534415213011077),(964,19275834390316237638534209163440996356),(965,30226466255621554296102916),(966,3318085),(968,3252551),(969,3318087),(971,222657145061452),(972,218259904036963),(973,217709342736460),(974,3136320334185749331972),(975,3318097),(976,13355458647),(977,73751559392992931148497044),(978,1139531116745236680),(979,549710667369995835210221011076),(980,1144006670167842856),(981,756685010740740136),(982,80273342496868),(983,900800198816596040),(984,954843394345042004),(985,864771401797632064),(987,32946918275626545650696196),(989,201766424133708),(991,1134987379439861884),(994,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(1002,657604719426961424),(1011,69826371133495),(1016,8523251547150365327510),(1023,4362584112),(1026,9335065928324669931654),(1027,32989040254996),(1028,4362461201),(1029,1013430876867518665),(1030,1035908187637710950),(1031,140204645818575),(1032,106115154485408),(1033,9408879915221015519407),(1034,382843355748802580),(1035,139102986404013),(1036,572008834085085222),(1037,1148557008100057269),(1038,68725181653069),(1039,69822679752751),(1043,1008886589873487968),(1050,9076653869361651949734),(1055,810728206269186100),(1062,11879309377),(1066,7859141737249454276765),(1073,38386973832963680612122646),(1076,69825498579009),(1083,9076901570639759335590),(1086,9408978994412616229012),(1087,77078356043826441867206806),(1088,9408979012007151444116),(1089,9335164993771436155048),(1090,47833118335029),(1091,1134992872366907445),(1092,1638441),(1093,287220224957064504800886964228),(1094,51682885509175),(1106,981901280825409620),(1112,609136020754362200886062203080),(1117,69827377741889),(1121,122604070346817),(1124,572025879938302012),(1127,131400163139639),(1128,609121813809495950301142949908),(1130,35737819324445),(1131,463924093772251215),(1132,9076653869361651949718),(1133,6936804533563372576901),(1134,572025880072405054),(1135,69827377741879),(1136,531476438915391510),(1137,6383316631413488566420),(1138,53332488609824),(1139,69825297276990),(1140,9408812373322977894598),(1141,69827377766455),(1142,1040455772025577638),(1143,130857387319462),(1144,47832447057940),(1145,140203706269907),(1146,1040455772025577641),(1147,67624126308374),(1148,572022030170832951),(1149,51682885394454),(1150,531458844581601302),(1151,47832917008437),(1152,1148557007966085293),(1153,4612208489316315996180),(1154,9408852906269715611798),(1155,572025879938170940),(1156,73751411787513494880026761),(1157,47834259308599),(1158,73752444949314405024301189),(1159,7969952822025367494789),(1160,32989040255005),(1161,1139546511787262172),(1162,1148557009576755388),(1163,5132053814286811959783645269885097),(1164,4095636601008770613294),(1165,1148557007965880501),(1166,1148557007965921461),(1167,559606929959856526646206447656),(1168,9076838540038265970854),(1169,8523368657784919367830),(1170,572025880072536158),(1171,46732935602212),(1172,572017632124526614),(1173,53332018757661),(1174,73752777004220180550230217),(1175,1076465322825850998),(1176,1148557009576886460),(1177,9408852905719019782279),(1178,15033229408),(1179,69827377872958),(1180,117658147283078),(1181,12885426217),(1182,106115355779241),(1183,7822288786995836600404),(1184,30240126828564),(1185,30240126607365),(1186,8117540287063462060180),(1187,69822218338743177586679895),(1188,105015239254048),(1189,139104663273524),(1190,69827176415294),(1191,1148557008704037033),(1192,3320765255823988736044),(1193,140203773083820),(1194,9335065912380409315485),(1195,1139511872942481555),(1196,9002970478057333629075),(1197,869299194305118377),(1198,968384434159108228),(1199,1139548159443902652),(1200,1139548159443738805),(1201,1139544860908281917),(1202,9076901584935490994326),(1203,9003024538847128756372),(1204,9408695262688423854230),(1205,563013732344225877),(1206,47834460618772),(1207,8264961052936457691189),(1208,1139548159443640477),(1209,9335151500565008490670),(1210,9335025395928627650708),(1211,7969948313477736104068),(1212,122602056712224),(1213,828759099802157065),(1214,139102986543292),(1215,139101979771037),(1216,7969952819276588228755),(1217,571992890495336480),(1218,1144037465621381275),(1219,69822882502625414171771012),(1220,1071983718196240553),(1221,3320778766623810576400),(1222,7010591510958125162646),(1223,140200551833772),(1224,572022030372397118),(1225,63777626210742464689619076),(1226,9335052421375286984858),(1227,9335065933273479381197),(1228,522464290582978580),(1229,1148557008301629628),(1230,8523301086745796616327),(1231,1139548159779184797),(1232,130855844028613),(1233,139104060407987),(1234,9224371956933029240979),(1235,1148524020133863584),(1236,139102180974761),(1237,14965989461),(1238,7932928714643804045462),(1239,869295894495019144),(1240,9076838529589616230472),(1241,454896551270359060),(1242,74357940935342691024781490),(1243,7969952819276588228756),(1244,972891882211803145),(1245,9408979023550479794357),(1246,571992890495352870),(1247,522463190534496276),(1248,9002984002601856041053),(1249,69823350833184),(1250,1148557009711120606),(1251,8523538497),(1252,14905261979071758606377),(1253,139100905971886),(1254,522450545815232548),(1255,47834460635158),(1256,572010484829143110),(1257,531458844581601318),(1258,571992890495377446),(1259,139100905914525),(1260,69825498578961),(1261,9408668240540165546134),(1262,9334881264245931221125),(1263,572010484829167686),(1264,69827377856604),(1265,76473634987712128990462130),(1266,127007486189734),(1267,1013416031379972253),(1268,869291495843684413),(1269,8523620407),(1270,15973613741),(1271,138554438713548),(1272,140204578291884),(1273,562985691106377760),(1274,51682885550135),(1275,53332153016361),(1276,98966516178965),(1277,114905475416096),(1278,1067421839351775324),(1279,869298094524981415),(1280,414377898519330836),(1281,138554438451372),(1282,53329065590801),(1283,74357940935341591244529842),(1284,2576168112700423027951818965876768),(1285,10133700628),(1286,1139531664151920812),(1287,4612235521359776161861),(1288,391858251249369095),(1289,9002857885867559002276),(1290,1040433780048076967),(1291,58337681405931763667304593),(1292,563000536660975669),(1293,4612208495363965493268),(1294,106115557138606),(1295,3579091728801565245449),(1296,563003285440069692),(1297,9194176532),(1298,4280027468455894876180),(1299,382843355278901268),(1300,900805693085909013),(1301,9002839869819446468756),(1302,46732801359908),(1303,46732935602208),(1304,92368641007625),(1305,4280081520999218257940),(1306,105563586043937),(1307,30829305680793252013326340),(1308,4280081520999218651204),(1309,436900846605959197),(1310,53332622934045),(1311,1148552611127369911),(1313,1139548157161939118),(1314,122602056810528),(1315,30239321489415),(1316,9224227824150620070042),(1317,9999482902),(1318,1148557009711120574),(1319,40134322061317),(1320,4353823453049633685526),(1321,29139205685253),(1322,68725181423645),(1323,29139205799955),(1324,9076653869361651695667),(1325,75566940623001156706558099),(1326,8523260544995784310824),(1327,531460493849042982),(1328,9076811516241478590614),(1329,292766963879641105),(1330,7084252354570109820981),(1331,5111771392894879038909064716451988),(1332,9002984003701568995476),(1333,68723839205405),(1334,69827377684545),(1335,15973589168),(1336,69825901289545),(1337,47830903455763),(1338,954848893044170884),(1339,9408708775686396182673),(1340,69824827285557),(1342,4612208482718910226452),(1343,14362534021),(1344,74357239914028594649227462),(1345,1040455223679312073),(1346,9076770979995400183955),(1347,972895730301067411),(1348,74357239909522245437104278),(1349,109960826789897),(1350,9002857887516893552808),(1351,8301904129064263073949),(1352,38387490413869084560539692),(1353,69827377684535),(1354,1148524020201070752),(1355,7121271975400449482897),(1356,8302025743848334500000),(1357,9335065929974206242976),(1358,1013428677844263072),(1359,9076838540034976899143),(1360,1144052858179518559),(1361,77077507372001861825790112),(1362,9335043399330276221076),(1363,1139516820946346144),(1364,8523251547150365376687),(1365,69827377725500),(1366,1076430138118160478),(1367,7121289990349184565393),(1368,69827377741886),(1369,69827377684542),(1370,9408708773487305965734),(1371,609134509597110200597730304150),(1372,534852968530387162199607001220),(1373,68725315903517),(1374,15436677161),(1375,819750800968704151),(1376,9408879931166014644392),(1377,846777897163456533),(1378,562996688168656916),(1379,51682885672982),(1380,122604070346814),(1381,47830903455751),(1382,130856984846512),(1383,869295895300382880),(1384,609122116668419431171762397271),(1385,8523224525002509566087),(1386,1148524020133961878),(1387,69827176357953),(1388,5152341179578412069757485218709652),(1389,77078356088867936370335912),(1390,9076626847213997645974),(1391,76473819184913246393303190),(1392,130855843790957),(1393,15436513332),(1394,30239925518358),(1395,8523358268),(1396,8301827554674377588872),(1397,572025880072347710),(1398,68725987065885),(1399,9408978988915058090132),(1400,1148553160883183793),(1401,73751264213560905136504964),(1402,1013428676904665224),(1403,1139534415213011092),(1404,139101174472878),(1405,1148553160883159219),(1406,8523409190730717003911),(1407,121502545141825),(1408,9298194926832661831741),(1409,522450545815232532),(1410,9408668240540568223894),(1411,69823350931488),(1412,69823350874141),(1413,1819489987478298665),(1414,140203572125872),(1415,77078356160941473930887350),(1416,119990241451739539671531524),(1417,139650191073343),(1418,959367338091946117),(1419,4564086918821627727067571132104852),(1420,17047289982),(1421,13423263798),(1422,14228717652),(1423,810733703222796349),(1424,2064501),(1425,1013431976714764495),(1426,1148541614803321039),(1427,900819985864597567),(1428,1474677),(1429,13423247412),(1430,16913072252),(1431,140203236155558),(1432,68723839262749),(1433,201764276387884),(1434,5172633490890096238072543470485671),(1435,454896551270432809),(1436,1139516820879122592),(1437,9335065917328413089937),(1438,423386197419933718),(1439,74356907868128918664118280),(1440,103908211294240),(1441,9002857885867424759941),(1442,1148555359436914878),(1443,1148557009710989502),(1444,1884201),(1445,218256749289476),(1446,69825498677280),(1447,64875347238962),(1448,3691249684),(1449,64079746868077093224218708),(1450,9261373529272213880982),(1451,17594132267013),(1452,53332488708128),(1453,46732935430173),(1454,490942942623146004),(1455,47832917008403),(1456,64875347238931),(1457,5704515603),(1458,53332421550112),(1459,10805764116),(1460,97318054699140),(1461,572010485097603104),(1462,1148557008100319422),(1463,9002880406064719110308),(1464,47833453936695),(1465,30527775292244086690578438),(1466,3691249672),(1467,292758717542432797),(1468,112163609419941),(1469,1004372544080232510),(1470,4685909891719199383574),(1471,73752592536779443454517405),(1472,9408979025752925774012),(1473,9408812373322977894601),(1474,76473561092643945134530761),(1475,15436218384),(1476,222653050953734),(1477,981897982156210240),(1478,454893802491289620),(1479,1144034165945630846),(1480,9076667383459068944534),(1481,9076838540037124907174),(1482,69826908004411),(1483,2147549191),(1484,218258762702880),(1485,40134926139414),(1486,7932996253789706584092),(1487,76774722469722402436710526),(1488,563003285440167968),(1489,53331616145440),(1490,112163609419917),(1491,544758000333995134208894566557),(1492,571992890025566240),(1493,8117535783463566090397),(1494,9334921796642577686697),(1495,563013731270271035),(1496,572024230804594735),(1497,572022030170726447),(1498,129756332163183),(1499,9999482888),(1500,1040453574143418569),(1501,9002880406064719110292),(1502,9076798001594171465878),(1503,1148539963723669685),(1504,9298127387684947132540),(1505,563013731270139949),(1506,6510329948),(1507,981897982156251301),(1508,572017629976780822),(1509,869298644079050780),(1510,1139516820879220884),(1511,140203236393136),(1512,127008761110703),(1513,1139516820879220900),(1514,307037240588845604124800106500),(1515,9335043411426850447508),(1516,9335043396581295685780),(1517,14362001449),(1518,69825297129531),(1519,623980117149088090800767025180),(1520,140203236507838),(1521,134702322122836),(1522,1071983720075550921),(1523,1148544913740849353),(1524,905332389907144840),(1525,628938526951513701686440427536),(1526,103908211408928),(1527,4686022498754461556768),(1528,981902380337037398),(1529,108312969494662),(1530,40134926139412),(1531,68723839295520),(1532,8043748802220925706372),(1533,1139541009128267908),(1534,119860593524836),(1535,1010194134484712849564615950368),(1536,1040449725718405270),(1537,35665341045682192544612361),(1538,69827377766462),(1539,7932969250889076744342),(1540,76170185763930494244798588),(1541,65289853477490068022427795),(1542,9999671328),(1543,544759510679549845812714504325),(1544,9335065910730269368468),(1545,139102516584605),(1546,860257356004376670),(1547,52231030439956),(1548,4990022472863264925714901640593543),(1549,65289927250907729248911383),(1550,436899745617936407),(1551,1783486482179801134),(1552,572022031244599355),(1553,64874877435942),(1554,1837521980657090636),(1555,5111771402567281864138860839272596),(1556,1148557009711014095),(1557,1148557009576493229),(1558,140204712566957),(1559,15436677288),(1560,4021840617514677665836),(1561,1837529677708247086),(1562,32988906012692),(1563,7969961829224622252167),(1564,9408947493957323702462),(1565,65289853509026811628535944),(1566,782403796863485137507091390469),(1567,9076798001594171441302),(1568,522468140417458244),(1569,959372835784401053),(1570,1819515279198765102),(1571,454892702778163205),(1572,9408879933363091505321),(1573,9335178535360334889137),(1574,139102180974737),(1575,8523368657784785150088),(1576,73752444949314404957192324),(1577,12885499968),(1578,4612235521360380264517),(1579,38388006981255991971717202),(1580,463906499438460975),(1581,1144052852139499615),(1582,1108012515215138985),(1583,139102919237789),(1584,74357129233564152391712914),(1585,76170222544800060187263008),(1586,981897982156275909),(1587,9335065910730000933012),(1588,8523287566048020906046),(1589,121502545199136),(1590,563003284902903825),(1591,12953534641),(1592,53332622778385),(1593,1148557006153965749),(1594,8154415732221310812292),(1595,8523395679381877997718),(1596,9297978721614351212598),(1597,959366236432547868),(1598,869298094524858513),(1599,959376134184804486),(1600,968391031363379333),(1601,7969930301278451204229),(1602,562985690770808864),(1603,8523395679932774948887),(1604,972891882211819653),(1605,7969948317326429987014),(1606,73752444949314404689027219),(1607,65289669010057028514799751),(1608,10469826588),(1609,8191327264457543311495),(1610,2353007120167293719531033894993926),(1611,139101979844796),(1612,1148555360443285679),(1613,140204712829133),(1614,8302025742198798286993),(1615,981902380201853007),(1616,64877025083411),(1617,833265443577184296),(1618,40134322077703),(1619,68725181661213),(1620,292764215503224854),(1621,6789194547778630516869),(1622,1148557008704118973),(1623,364831706756415510),(1624,64875548565554),(1625,130305551278212),(1626,19276016969143894476424433561640673341),(1627,563017030878896181),(1628,828755251309903921),(1629,12684615745),(1630,1148547662855405744),(1631,35738154803217),(1632,74355948497810652570968233),(1633,1148538315999994054),(1634,55531511914501),(1635,122608969900183),(1636,119859250946199),(1637,6510313559),(1638,436900846606229533),(1639,571992890830938144),(1640,8302034751047723458720),(1641,1035950524204638342),(1642,1148557009173799084),(1643,76473782561664169179316385),(1644,9335065929974743072916),(1645,140203236270257),(1646,454892702778294292),(1647,69827377766429),(1648,8302034753247216566432),(1649,122606351818844),(1650,53332153114679),(1651,51682885673015),(1652,47832446959624),(1653,9371702662907501707304),(1654,7859218307238809895077),(1655,51682885648406),(1656,9003002020299101733012),(1657,53332488675408),(1658,53332153073729),(1659,950324398870159382),(1660,572025878461734974),(1661,9076770979996407218326),(1662,557139516457718221803860828308),(1663,7859128219301800099880),(1664,77078245471472032650027186),(1665,9334921801040758481065),(1666,1148557007496159389),(1667,9335115454169695895584),(1668,328780366460649489),(1669,292182262348916477983153790980),(1670,631425893596514972658419826861),(1671,1144006670839177256),(1672,77078356151936474907336882),(1673,65894316409824727669407808),(1674,1035925232349929606),(1675,569509848836932696514374058118),(1676,1139540463198052540),(1677,129757473218736),(1678,563003285842878496),(1679,4612208486566060204064),(1680,8302034753247350743241),(1681,139102986346669),(1682,1013431976446206112),(1683,1013431976379097248),(1684,34088551882774),(1685,9003002018649834406021),(1686,53332488618013),(1687,73751743860435318383739014),(1688,29139205857302),(1689,53329870954518),(1690,53330676203540),(1691,140202632265903),(1692,53332488675357),(1693,68725987008541),(1694,1013431976714756297),(1695,30240126795805),(1696,8117540287063193264261),(1697,549711876332749477534313398420),(1698,1013431976714305681),(1699,1108012517094449353),(1700,140204511650014),(1701,140202833731774),(1702,382841706145816605),(1703,1139540462392582301),(1704,9335178535359059861661),(1705,76472860093848946206097584),(1706,9335178535360133603501),(1707,105011279749170),(1708,563013728652902429),(1709,64875548565557),(1710,1139529467276009619),(1711,9335065929974743187604),(1712,53332488675393),(1713,64875347238965),(1714,9002984002601856114836),(1715,130855642439849),(1716,69826907660341),(1717,8523276341),(1718,8302034753246813757597),(1719,9076798002144061571207),(1720,436884902143975441),(1721,1013427027637223560),(1722,1013430876934635615),(1723,1139541011276013700),(1724,40134322077713),(1725,562982942461566996),(1726,1139528917520589001),(1727,91813382119446),(1728,1130525566757953671),(1729,35738289143837),(1730,68723839320093),(1731,5838708756),(1732,5704491030),(1733,1148541614467653792),(1734,4362584124),(1735,4362567735),(1736,22542136016913),(1737,382828510462582801),(1738,9408852908468806017232),(1739,9003002018649833898131),(1740,1071986467646464175),(1741,1139534415481462938),(1742,571992890830938160),(1743,9408852908469007302810),(1744,140201759989950),(1746,1071983719337238694),(1747,571992890495377430),(1748,9076798003793396162695),(1749,4612208471721847963684),(1750,62871706577752443885592712),(1751,7563957791726800871560),(1752,69825498619933),(1753,140201625723056),(1754,4990042282019735149658621567631494),(1755,4612208489316181753924),(1756,53330676531260),(1757,9076622340864584368191),(1758,9076798003793396162710),(1759,1013428676904648840),(1760,1035941177416278183),(1761,7932955736241568268438),(1762,9335065929974743187652),(1763,1148557009039925461),(1764,8523224525002509721750),(1765,806208109000695828),(1766,53330676514864),(1767,1148557008100139191),(1768,9002857885317668872340),(1769,7416419872882549883013),(1770,563003284097843253),(1771,8744729585020032327878),(1772,9408979023551419392183),(1773,9335115477817450897565),(1774,1040432680737775752),(1775,8523251547150365376678),(1776,1013431976714739913),(1777,72241804197143180798927044),(1778,1837528577726980174),(1779,140203236311206),(1780,8781690611767021191318),(1781,240187571441019956135555612716),(1782,1013429776953188487),(1783,423386197889835030),(1784,51682885484599),(1785,9335178535359059845294),(1786,3557007382),(1787,53332622835729),(1788,64877494984786),(1789,127007486189744),(1790,1139540463332106397),(1791,563000534513369133),(1792,531476438915366931),(1793,9408979022453518598337),(1794,1013427027637182621),(1795,9076653871010986516646),(1796,58337423115481537070858409),(1797,74356059178275094828277929),(1798,563003286044024861),(1799,4362256404),(1800,1472738107891236910),(1801,17047027838),(1802,34088551882790),(1803,9039904516195933970589),(1804,6509740052),(1805,121502545084448),(1806,140204712976574),(1807,6789217067426303516838),(1808,112163609419911),(1809,604181237950603220591673122964),(1810,9076798001593970114583),(1811,15944260919304),(1812,869299194036617277),(1813,9261364524271848161428),(1814,139103322087600),(1815,9408979023550479843517),(1816,1013430876934627488),(1817,139101979811997),(1818,307037240588872628475169177628),(1819,572010485164728385),(1820,1013430876733251744),(1821,66498779337646440900370566),(1822,1148538315932745878),(1823,6510329936),(1824,47832447107091),(1825,563017029335531597),(1826,51682885427238),(1827,604181237950603222241007272068),(1828,139652338819167),(1829,14362787959),(1830,85771571437601),(1831,1013431975707672733),(1832,544759510679549845812915896460),(1833,999917878961578119),(1834,69826371084375),(1835,8523726935),(1836,15089900570890291265540),(1837,30830486416546749686530052),(1838,1022438075987951764),(1839,4362256392),(1840,5839003656),(1841,15436529718),(1842,191870819483724),(1843,69825498456124),(1844,2140029502323630850052),(1845,33551454981403057256972292),(1846,1148557005885464733),(1847,77077323039681759478710324),(1848,544759510679549845812714553484),(1849,66498963705999737574629509),(1850,5838733332),(1851,139104194502857),(1852,127004733988935),(1853,14905261978522136944672),(1854,7121298999746992775313),(1855,999917878961954963),(1856,4280099517803394310164),(1857,828759099802173573),(1858,46732935602205),(1859,17047535735),(1860,954848888547090453),(1861,116558701961237),(1862,8744747577974843482260),(1863,8781690619463803961513),(1864,5839003668),(1865,864795044384989340),(1866,218254601764868),(1867,105009199374389),(1868,9002857885317668872356),(1869,1783478785128718412),(1870,1648378493358686257),(1871,9408965508355497320620),(1872,224855832305670),(1873,66498890031625530464845957),(1874,69826907922514),(1875,8523538514),(1876,255033179546553315131432206357),(1877,572010484829044791),(1878,9076870067985174806567),(1879,963883583378350217),(1880,130857387212871),(1881,30830929165428868883472390),(1882,1342316552),(1883,4899110929),(1884,900799093062926353),(1885,4161200166),(1886,56629010030633),(1887,3691151377),(1888,1476534280),(1889,46732801130504),(1890,69825498677328),(1891,463922444504588329),(1892,69822679662614),(1893,4990042273254063605149242020479144),(1894,47832715681845),(1895,8302025743848535761041),(1896,8523538487),(1897,1148555359906750654),(1898,4827785482278566801817606686490711),(1899,828759099802173449),(1900,122604070346807),(1901,4353854987594686193683),(1902,27203708975707365268570116),(1903,8523358256),(1904,28715308994614063085436932),(1905,563013729055580196),(1906,572008833883758630),(1907,69827377504309),(1908,4021840609816753848364),(1909,46733271146532),(1910,180754056774254434498985984009),(1911,3136207726600731828256),(1912,68010268698602296885641361),(1913,2353007129840065493153653249900616),(1914,143617668984422448746939432964),(1915,139102181236912),(1916,563013732344258651),(1917,68725987065941),(1918,8744585452237622681766),(1919,4161200181),(1920,224855966539780),(1921,436895898468458528),(1922,4353823444801081647111),(1923,47832446869511),(1924,68010268698601198112211089),(1925,30829748429675369062522886),(1926,9999933472),(1927,1819524072808636460),(1928,563017029469773901),(1929,309517956776577237111638802478),(1930,1139540463197888669),(1931,1071986468787191953),(1932,33551012273072582468943916),(1933,53332152950839),(1934,240187571441019951737509085201),(1935,127007553093807),(1936,77078356093374280413667381),(1937,90713400713236),(1939,122106193546838133239447581),(1941,8117540287062857785477),(1942,626471412876808100560063963319),(1943,4686036009552672604239),(1944,4612235521360380043309),(1945,8302030241949530955840),(1946,76472380379407893694480530),(1947,5132053810961085251627208848703633),(1948,55617340012335922936791142),(1949,9335043399330276221096),(1950,436899746557763616),(1951,7121258445356623757366),(1952,1148524020536574109),(1953,864790090340532244),(1954,436900846203625504),(1955,6510272597),(1956,9335151506614470017207),(1957,9335065932723455115348),(1958,1013428676904665284),(1959,9076838540037124972679),(1960,74356059178275094828253334),(1961,40877493286884628375772194670289092628),(1962,292763115857453076),(1963,9408695262138332397718),(1964,9334903781686459678748),(1965,1783494178157273166),(1966,9408663734191759081622),(1967,1139532208471277596),(1968,10804707348),(1969,217707664891948),(1970,869282695724056628),(1971,382836208453361669),(1972,14610114074992253001772),(1973,563013732344234035),(1974,9372085538152712339582),(1975,5132006769542672493382499042590760),(1976,9408979010350098153526),(1977,140204511649982),(1978,1148555358832697527),(1979,2662693),(1980,77078356093389130800824477),(1981,807160482324201356930176049158),(1982,1819489987813892140),(1983,563013732343971891),(1984,563009332753956893),(1985,981897982156128310),(1986,1135026966690889852),(1987,1035947774888738918),(1988,13960085615),(1989,1013416031178530973),(1990,1148524019999645856),(1991,68010231742057156204273716),(1992,981897982156111924),(1993,9335183040058936975532),(1994,140202632208556),(1995,436900846203306001),(1996,1148557006153883817),(1997,981897982156013608),(1998,1139516820744904864),(1999,869298094457823392),(2000,9408979010356273127603),(2001,2069021206831636285093404989341700),(2002,554006529867948068),(2003,1819489987679658030),(2004,6198808639032118452264),(2005,1008905279020638229),(2006,4612208486565724725284),(2007,905324691513983121),(2008,562985691710447648),(2009,9999933505),(2010,631423775762676315618001911977),(2011,35735470219272),(2012,17593662578695),(2013,15089819475856402325521),(2014,9334989356135016226985),(2015,12483698857),(2016,837762450564874376),(2017,5838905373),(2018,27203708975713965157335084),(2019,14315123785353289572356),(2020,1148557005482746028),(2021,1144000075715502100),(2022,4353931557585250082898),(2023,807167736801559840529993433094),(2024,77078356160942575187574974),(2025,9335047910077265846336),(2026,33551454954395203388096516),(2027,981897982155915292),(2028,106115691372716),(2029,77078356093382531113295904),(2030,1040432131384615062),(2031,8523287575947384266902),(2032,10847144917140509089798),(2033,1139544860908699805),(2034,571992889958408224),(2035,59848580340443732211957862),(2036,8523251547150365376681),(2037,67706967156864590407270454),(2038,4665511347147453021144332090482857),(2040,292766964148117536),(2041,58337460022479933414908054),(2042,4280135550448905371693),(2043,7423676388583081251012150938812476),(2044,1013431976714690720),(2045,4686022498752313917487),(2046,4949452702198146668784348896051332),(2047,35736879530001),(2048,162184005533772),(2049,9372022476213258363054),(2050,5922750836580503042455890636734468),(2051,869299194305134752),(2052,869295344739156125),(2053,1144000075715485717),(2054,1008892084881104917),(2055,1824005679384510468),(2056,628947897897719350262158770324),(2057,274855634311405921422960656412),(2058,46733606707253),(2059,69823362190029475353534614),(2060,569517103277397695814928760966),(2061,19647295310230786880356356),(2062,1013430876934242449),(2063,58337681405931764137042065),(2064,3320796782122099712006),(2065,631421359645224706064170565801),(2066,74357461279453380464730281),(2067,73751411801025943365296276),(2068,30831113605845255811284996),(2069,55012803184930330922893340),(2070,6641476425017444270102),(2071,30829305680793252013350916),(2072,40136536670225),(2073,1013416031312748701),(2074,1148557008704356559),(2075,22542136033287),(2076,140204511649887),(2077,113812943798447),(2078,9076838540036319576233),(2079,9335065932723052249140),(2080,534850852725456145193412255826),(2082,3136216737647807332357),(2083,40134322061329),(2084,752166012648308758),(2085,2398360480549229871108),(2086,1013430876934611104),(2087,129756131041456),(2088,68010047301640217305858224),(2089,68727664771132),(2090,270245116042616837),(2091,37479061875055253954797596),(2092,9335119960524209971369),(2093,9335178535359059706013),(2094,9334921799941246845097),(2095,1148557009710866622),(2096,76472860102845698959384744),(2097,1139534415614607388),(2098,53329065574417),(2099,9335178535357113548893),(2100,7084410015749225414812),(2101,140204712976577),(2102,4279914870218672152617),(2103,1148557009107083447),(2104,69827377872990),(2105,9408979022453518377148),(2106,40136536653841),(2107,13423149128),(2108,10469318684),(2109,15033172009),(2110,15033761888),(2111,1013429776953188485),(2112,8523251548799699968166),(2113,7121280983148990349448),(2114,2352982368923364421787225772146694),(2115,17046683689),(2116,4279883343371408932869),(2117,98967321616436),(2118,12080971828),(2119,936859236700815369),(2120,9335092938926110187689),(2121,7674750867053079691286),(2122,756690505009790997),(2123,495231632795869496454073680009),(2124,981897982156275784),(2126,8486204891529061244949),(2127,702616523155873813),(2128,1035913683047981077),(2129,76471347316702669368885384),(2130,9334881263145949929620),(2131,76473044444180145037426716),(2132,15436415016),(2133,1884328),(2134,126458870366249),(2135,1148557008704037036),(2136,1148557008704037045),(2137,1638568),(2138,139653413142654),(2139,1376329),(2140,628950012780200562587410636828),(2141,69826371108929),(2142,14831853655),(2143,819710114273091649),(2144,15436873824),(2145,819710113601822773),(2146,8523220013704153186436),(2147,626471412876808104406206881937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x377a520c2a50585 0x19241b9861b0d4e 0x144449488e707ee 0x16d453dc6e50a26) (w 0x19247588b709b47 0x43c6bf810f1792 0x73402c82189aff 0x25040d782e719d2)) (q (w 0x3d0c08786db0546 0x3ac610082df0612 0x802792c4d7146d 0xc447854f299da2) (w 0x201c12e8f070476 0x250447f82e719d2 0x3d0e08786db0546 0x15f4423818d1ce9))) (q (q (w 0x21446828e030fd6 0x3d0c421894b1e52 0x180404981f51d62 0x300c7a14e758402) (w 0x43c36d82a31282 0x21446568a769807 0x1f3c748883d1da2 0x5cc601882100ce)) (q (w 0x39d41858ce9024e 0x80408782df0c02 0x144c1c78f248403 0x43c36d8df1167a) (w 0xccc7f882be94ef 0x39d635e8e809807 0xb9c740c0450a21 0x416a758c6db0232)))) (q (q (q (w 0x1fb2792c6c10b16 0x3ca60f181df1fc6 0x194c6328fbf1c59 0x1bec37c86130a0e) (w 0x1b0434b869f0d42 0x2ab476a4fef8afa 0x1b4c34f86a30dd6 0x3b564e387ee955b)) (q (w 0x1bac3698c151559 0x3fbc2978d5e955b 0x136c2e54c158d42 0x14bc6f089e512ea) (w 0xfdc7474fef8afa 0x42472b85110c92 0x305438d836b06ae 0x3ca476a857d0d82))) (q (q (w 0x80406a80c90afa 0x271c43843578d82 0xd5e2da835706d7 0x141a747c19d1a89) (w 0x34632801307ae 0x7a47f14ff18022 0x271c4298a7b2087 0x1b0484dc6d30212)) (q (w 0xc3c2da8ed50afa 0xd5c1b5820101aa 0x3b564e3886c86af 0x251a1abc09306ae) (w 0x3bf2864c6d303c6 0x376c7f18f29050a 0x1b043f683090b16 0xd5c10080d52192))))) (q (q (q (q (w 0x2c2c80788629bb7 0x3d2419483b704f6 0x1fbc51a90b917ba 0x173439187ed0fd2) (w 0x426a431c5a10d82 0x1b042d088630b16 0x36406a8ddb061e 0x3b541ab8201019a)) (q (w 0x122c60f430f8126 0x1b4c28889291622 0x218e01f8e5a86af 0x78c18281091b45) (w 0x67c1e54b118da6 0x3d64185858b0797 0x305260fc7ed10ba 0x3d642c5871b1e52))) (q (q (w 0xeb458887ed10ba 0x3cb44444b118d82 0x368e36087e90ff2 0x410c38d85b51559) (w 0x1b046d183630b16 0x32406a830f1622 0x3245888c1f0402 0xc3c1d6820101aa)) (q (w 0x42453d4b118d82 0x307e36981e3060a 0x14d4324842d0c21 0x1bac28389750e4a) (w 0x151c38d86970d42 0x7a457c4da38b16 0x1b043698f49128e 0x368a6edc7ed217a)))) (q (q (q (w 0x17342d08ddb06c6 0x32428586c11622 0x1b4c187820101aa 0x125c24e86109623) (w 0x57c2a5847d114a 0x3c543aa854702b2 0x1fd41b19063033e 0x1d5631488a082b3)) (q (w 0x168460f882b0126 0x21643728159113e 0x324049850b1622 0x566187820101aa) (w 0x3a340478fd9050d 0x3f52047c36302be 0x1444494806b00ba 0x43481b430f8256))) (q (q (w 0x307e0868ca49623 0x24a424584d50ee5 0x1b4c2888a050a26 0x271c41e4ca58b42) (w 0x211a6edc1591b47 0x23c7154e8d8302 0xd8c0cf8f150e36 0x4324423408f8b16)) (q (w 0x24c4a58843122e 0x144c13088e6922f 0xd5e36983571252 0x210406985b50212) (w 0x3240478f2d0fd6 0x24c300894b1086 0x634084830e9dab 0x245c41080cb01a6)))))) (q (q (q (q (q (w 0x2ab2069c6010b46 0xd8c2c5871b2086 0x211c2d180d30fd6 0x252c41d8ddb1daa) (w 0x80404981591086 0x5661b183ca81a7 0x43c59e8e8114ed 0x1c6c0ef8c14861f)) (q (w 0xf2e2be83631fc6 0x19c2069ced101a5 0xde4585428b8516 0x5621bcc3b70766) (w 0x197c79249178616 0x197e37b858b1202 0x30a431f85bb1fad 0x1bdc36e8dc71a92))) (q (q (w 0x1f9253bc8030ff2 0x1ac0348839218e 0x2ab4730887a955b 0x245a60ac6c10b16) (w 0x32460a808f0796 0x35453b858b0d82 0x3fc2047c0d30402 0x3524614863f0b76)) (q (w 0x23c37b86dd1b8e 0x29dc2c586c10192 0x1074069820101aa 0x21746ad8870811f) (w 0x22fc366865f1a0a 0x3f8c0f58fee8797 0x162c360889b100a 0x444028ff083d7)))) (q (q (q (w 0x3524614863f0b76 0x1bdc36e8dc7122f 0x162c1e5808f03d6 0x32428586c114ee) (w 0x23e069820101aa 0x21640f5ce6d12fd 0x165c2dd8df1114a 0x38746a48c2906e6)) (q (w 0x1fd444f86f70dba 0x34c049808f1152 0x28da047c20101aa 0x4ac173837b1e0e) (w 0x14542cf88628797 0x11844c548638a26 0x29de12e8a369317 0x2f5260ac2a32091))) (q (q (w 0x1764230803f0902 0x19f42d68ccb0256 0x142c72481090302 0xe8485e8df29ab7) (w 0x1c0c6ad86f71c3a 0x1b04047820101b2 0x2fb44294ddb8d9a 0x162c68281810e36)) (q (w 0x38741b988ff0fda 0x1b346ed8d5b0dee 0x80406c80d50e06 0x4d26adc6c1011e) (w 0xed409583150072 0x16b4119886d0766 0x4240c0816d02e2 0x37c442c898f0736))))) (q (q (q (q (w 0x38746a483730b2e 0x356c45486cd0dee 0x3540698093011e 0x23e10080cd01b2) (w 0x3246e3857d122d 0x24c4a588430402 0x34c42886dd0dee 0x2fb441e4135811e)) (q (w 0x24c4a58e030e36 0x4d442381810dee 0x23c4288e1d06e6 0x4d442390bd01a6) (w 0x135428940d3811e 0x5b626b8eda826b 0x8061c781cf13a5 0x143a18ac1871fb5))) (q (q (w 0xe3e473872b153e 0x1fa248bced11075 0x1ddc6194a9f9612 0x30ce1f98dc49613) (w 0x3f626adc2a3166d 0x37161e486730c82 0x41ca6e3c6e11bb1 0x12443374cad995a)) (q (w 0x376e0848d329bb3 0x3242701c1b70db1 0x1ff2740cd051bb6 0x3a066828e811f86) (w 0x25d276ac1d31845 0x49c3f780c919ee 0x33de0c086cd1f86 0x3b6e74081170b46)))) (q (q (q (w 0xb0c37080d50fd9 0x1fb2794c3291c5e 0x42447d4f2d9f86 0x3ca61b083971e52) (w 0xe5c7e886e11e59 0x245449885750c82 0x1acc360850b1e52 0x3b6c2e685a31a0a)) (q (w 0x168c0848cf69db7 0x1c541218dd899ef 0x195c6f9898f138a 0x1b8437b8b8b1fa2) (w 0x33de76d8cf69bb3 0x33de67b8e971c39 0xbda74bc1091a61 0x200a76dc69b0d52))) (q (q (w 0x25d26edc3631bb6 0x4240c081270192 0x200c2c5871b0d42 0x376e3608ddb1f86) (w 0x20a2794c18d11e1 0x45c2888ec707f6 0x1b046568e809e5b 0x3f8c0cd8f369d03)) (q (w 0x200c3f2858b06c6 0x219c0848fc3140a 0x233436088391d8e 0x3db279bc50b1c92) (w 0x38cc7f1871b2076 0x3d26360858b06c6 0x6047a48e971005 0x142c79b829b0a6a))))))) (q (q (q (q (q (q (w 0x2cdc4394f378b9a 0x168c412810911f6 0xc6c6884b378652 0x136c48085f706da) (w 0x39b47498dd90aea 0x21d41fd89f510a6 0x326c15d86c10a16 0xdcc47f885293eb)) (q (w 0x27d64fa8e1d129e 0x19c45c5843719e1 0x3f8c14286592076 0x49c3f780c90b16) (w 0x21ac08481811d2e 0x17343608b3713ea 0x1fba4fac5a31936 0x27d438d858b1f86))) (q (q (w 0x2b8a4fac6f70d82 0x2cde3608cad06ba 0x3b1c410829b0ce1 0x326c7c886571b42) (w 0x15d44988641072e 0x33c63608b37122a 0x3e6430e8ec71061 0x3e648554cf199e2)) (q (w 0x1b046568cf11096 0x1b847314cf18b46 0xe5c7e84dd9995a 0x15d43208cf11bb2) (w 0x142c59b89151262 0xf2259bc5cd0d82 0x2e4a678c29b060e 0x348c2a38a0d0d2e)))) (q (q (q (w 0x37c25c9c35d12c2 0x20e46788dd986e6 0x226a749c35d1d8e 0x17545c789e5195e) (w 0x2e4c2a785750b0e 0x2cf428881cd07ee 0x45c74988cd10a2 0x2144609880302f6)) (q (w 0x38741b98dee8bab 0x18744394b9390ea 0x168c08b8b93195f 0x8a411583aa9727) (w 0xd841cb8e2e9d27 0x3d2626d86aa9c5f 0x1aaa7b6c2b51a21 0x24042fb836d0636))) (q (q (w 0x38747e8857509b6 0x32ca18dc6f70d82 0xb2415c85070016 0x1904121866e8593) (w 0x1c6c792831a9fab 0x3f4452685750cb2 0x3f5218dc6f70d82 0x8ac1d14f258922)) (q (w 0x162c6a843a38452 0x4c07a4d518d82 0x12fc7f88fd5801a 0x38e42f98e310f4a) (w 0x15f436083630782 0x3fbe4e6885c9fc7 0xc6a807c49d0cdd 0x3fbc81bc6e1131e))))) (q (q (q (q (w 0x211c0da850b1202 0x335479289c49fdf 0x3522792c6570dc2 0x165c76350438b76) (w 0x1d7442e86570e72 0x32b42ba8adb1172 0x20bc360891d18e6 0xa2c3ee4adb9936)) (q (w 0x4ac29a843700ce 0x49c06485030a0e 0x1b04285818b021e 0x335442e8c130ff2) (w 0x3762145cc2d0cb2 0x23cc52684378b2e 0x335442e828b0d36 0xa2e61689cb0cb2))) (q (q (w 0x376670e84371a91 0x187e37b861f1172 0x1d7430f83651125 0x217414585750e2a) (w 0x326c4e5865919aa 0x10dc4e2428b985a 0x21741868883149a 0x15d43ae865719aa)) (q (w 0x2b6c438828b1236 0x22dc4178c9b185a 0xc045a181c68517 0xd961ae82af17a6) (w 0x10de5e681751e19 0x283230fc1731495 0x1c562be8d231f92 0x18fc58b8b7905b1)))) (q (q (q (w 0x357c2848cd90d52 0x226a284c57d0d82 0x2be41a848838c5a 0xa6c2598dc486a3) (w 0x40dc7928c2a9237 0x1d724b7c96f0d82 0xb2256dc5750b0e 0x3bf400780bd100a)) (q (w 0x136c38b86ab0572 0xae62be86c10df2 0xae2164c1891af1 0xa6c70442b98dd2) (w 0x1a473046e98452 0x2ab41fd88cc900b 0x42473088030a22 0x3f52556c5971f86))) (q (q (w 0x245444085bb029e 0x22062be86c11936 0x4f400580eb1c8d 0x3fc258bc4db1b3e) (w 0x326c58b8b8b1f66 0x28341178c130d82 0x2c5e58c857d1a46 0x21ec26d8fb30a05)) (q (w 0x2b347168659171e 0x28341428b170a5e 0x2c5e2be8d230d82 0x21d41b983fb16e1) (w 0x170436e873910a6 0x245461486571e4a 0x141a5bcc87b10d6 0x12840a784191c42)))))) (q (q (q (q (q (w 0x3fe46f9826d20d2 0x170434d86dd0e72 0x245461486571202 0x112c2be86c10dee) (w 0x3a3c3f24c2b896e 0x3f0c730880300d2 0x30ac44d8851155a 0x15f4360850b16f2)) (q (w 0x196e142865a955b 0x2ab469184b7141a 0x275c0d14aad8afa 0x2b34142829d12e6) (w 0x2ab471c8de1093a 0x30ca4b9c57d0d82 0x2ab62be86c11a56 0x3d25bcc52f1a41))) (q (q (w 0x12ec2f44c2b8172 0x1af47f74c338a5e 0x1bdc38d8329108e 0x162c3fc46bd8d82) (w 0x18fc3508aac99b3 0x1b047f18d190e36 0x19843374d218afa 0x371637088589b3f)) (q (w 0x40d2243c305090d 0x348c5064e218b82 0x3b1e2cb85109c8f 0x30ba792c9ed131d) (w 0x211a7eac6c1195a 0x24ec4124fe38516 0x30ba7f8cfd51fdf 0xc5441150358c02)))) (q (q (q (w 0x22146178629105e 0x6443fd43159fe2 0x230442f8fdb0cbe 0x40d44428315116e) (w 0x1e947e843159fe2 0x214c370898f0a6a 0x142c41e8c2d1726 0x197e18a8fe31faa)) (q (w 0x212c33886591419 0xedc1b982751c3a 0x240438d83290766 0x33d42eb84a30a9e) (w 0x1bdc36085a3030e 0x197c18a8fe30c3a 0x1e9482f8bfc9203 0x1b846168535131e))) (q (q (w 0x3c6c480885f1092 0x326c18a8fe30cbe 0x29e446643158a16 0x240606988328cbf) (w 0xaec4fb80d3112d 0x41f430e82bb1202 0x240485b88949203 0x142c72485d49203)) (q (w 0xd9485e8d228bab 0x21442ea886706cb 0x1ff22eac6c110f6 0x3b442ea49f7831a) (w 0x20922eac901062a 0x1b04410882306ca 0x24042ea862906cb 0x28360ba812a8bab))))) (q (q (q (q (w 0x224c417806b021e 0x24044238c130ff2 0x5cc5fa4a798baa 0x3fac4088b938192) (w 0x211c4388a7910ba 0x1c0c2ea882f1126 0xcb473d45d59202 0x15862b085da94f3)) (q (w 0x9dc1da4e7b8952 0x3c9a53cca7906f6 0x894793c7590f2e 0x1fcc0c884610bb2) (w 0x226c60985a117ba 0xc5431388291082 0x3f5636685d51202 0x17547ea89c7117d))) (q (q (w 0x2e4c79f45d5862a 0x20c43818ed11eca 0xcb41db4b939092 0x1e5c7238b0b04a6) (w 0x175c3ac84a50a9e 0x6445ee84610bb2 0x16843fd8b9310e6 0x20c442488c71826)) (q (w 0x24042ea88b7112a 0x3a0459b4315862a 0x240641288390bab 0x11243b980610e99) (w 0x3540968a731596 0x16842ec84610eb2 0x2b2e06990aa80c3 0x2b2c15d8ed106c9)))) (q (q (q (w 0x32921b2c6291202 0x1764230841d0212 0x231a480c1810b42 0x20c2565c8730baa) (w 0xc541b28acb1202 0x419c2eb4365a0fa 0xc6c0c385a30742 0x1bdc1d686c10a16)) (q (w 0x240641c88230dc2 0x263c2fb8f491fa1 0x30b437082af2162 0x20e441189010dee) (w 0x3c6c31486c10a16 0x3844201490186ca 0x2744304825f0916 0x239c395867f05c6))) (q (q (w 0x1b345be837f0232 0x162c4b148e78b42 0x1b0454f8e6715ae 0xce465f49638c52) (w 0x89419cc77312a2 0x11842a78e4704a6 0x6443ac85d90bae 0x10744108c130fd2)) (q (w 0x27462d08bdd0d9a 0x38d2112c6cd0449 0x89479386f38de6 0x1c0c2ec85d708c2) (w 0x27442d08bdd0126 0xc54480818712c6 0x1b8442f490186ca 0xeb4285831b1e36)))))))) (q (q (q (q (q (q (q (w 0x240419a83b306e6 0x430a18dc3650576 0x1fec2c5871b1cda 0x1bdc48086c10636) (w 0x335485f431b86ca 0x30b4723865912c7 0x2ff432b896293a3 0x212461689d10aea)) (q (w 0x24040c38c9b0636 0x9fc3b9431b86ca 0x1bcc19a8759076e 0x175c2ec8461044a) (w 0x20c420e80930e06 0xce2379c5a1030e 0x17642308759044a 0x391c12985a117ba))) (q (q (w 0x10740c38c130ff6 0x168463586f31092 0x24040c3831b118e 0x2b6a18ac365062a) (w 0xa2c7f186bd12de 0x22dc41783ad0a16 0xd92145c365062a 0xc5414588bf138e)) (q (w 0xc561f4875c8517 0x28f218dce8113e9 0x2bfc38d43398b2e 0x1af60f68dde86cb) (w 0x25a2379c5cd0515 0x57a3acc2a101fa 0x15b239dcba70e76 0x18c5ab456d9cca)))) (q (q (q (w 0x258e0318a529203 0x3112112c2250bb1 0x16841124115822a 0x1c94130864e92d3) (w 0x144c0218eb292df 0x168c23049d18a1e 0xed413b832c93eb 0x1434849432d8766)) (q (w 0xe4c395450d87ee 0xc6e18d8cf6947b 0x2a7e06c80cd0e99 0x3a6c2ec84230a21) (w 0x15545ea44239cf6 0x175c23085110902 0x12ac2b045558bb2 0x108c03685551d36))) (q (q (w 0x32c3a287430ea6 0x1e4c3b5406d8032 0xd9c7da89ca8847 0x155637082af0606) (w 0xfc03684d7000d 0x49c28985110032 0x33c2036c1090256 0x376a2b0c35d1a06)) (q (w 0x39523a9c8511e6e 0x128c2b686710c92 0x17642eb846100c2 0x2b8c3c9c5a1044a) (w 0x24c381829b0ea6 0x175431180d30de6 0x218432f884a8ea7 0x197e06985d50ea6))))) (q (q (q (q (w 0xc6c47f839110f5 0xc6e32f883d10a6 0x5b47588c95076d 0x245473183290546) (w 0x187430085d70a9e 0x1b042d186cd0d66 0x197e18d86f303ea 0x18043bf88e71cc5)) (q (w 0x197c57147538c46 0x1d4c18d465f81a6 0x3341e5465f8cbe 0xa8c7a18d2901b2) (w 0x1b34430884b021e 0x7d418d80d30cbe 0x168c036431b8de6 0x7d436680930e06))) (q (q (w 0x1b618d82bb0de6 0x21aa18dccaf10e9 0x197e43983cb8c4e 0x1e4a036c18100d9) (w 0x2a9c571877f02e6 0x1584182829b0baa 0x1c0c22b831b083a 0x175603686f30126)) (q (w 0x1d4e26a8fcd1ca9 0x175c23080610ad9 0x3c7a030c5a1044a 0x21ea112ce47050a) (w 0x253c06985612192 0x1756379806d0baa 0x136c3c9c00d07ad 0xbac1068d111b66)))) (q (q (q (w 0x1b8437b8a5b03c2 0x2342106cc9b0d82 0x324485342eb81aa 0x1b041b287231cda) (w 0xd9637b85d500da 0x49c10680fd1ea5 0xd9406a833505d6 0x115c03686f30dc2)) (q (w 0x2ca457181970bee 0xe0c08a420d8baa 0x1844c88e550ea6 0x25a471b85d908c2) (w 0x2b8c106877f0b42 0x107436680930e06 0x1862ea819708ae 0x344457784f30e35))) (q (q (w 0xabc36086f70aaa 0x4544e3877e822b 0x1b437985f700c2 0x188c42040618baa) (w 0x34c03041159096 0xb347c98c4a841b 0x4cc07c821b2146 0x1b948628053008e)) (q (w 0xabc6ef8fdd129e 0x3ec099c1e30606 0xb3658a86c10a6a 0x409462e842f0a09) (w 0x137407590a3214a 0xc0c37286c10266 0x8341668133962a 0x17541d685cd0a16)))))) (q (q (q (q (q (w 0x186379806d00c2 0x4b2036c0bb01e9 0xe5484040bba0aa 0x40ec2e5420da106) (w 0x258448e82890df2 0x15f43608b84859b 0x5fc1db43658a5e 0x1114025843a8707)) (q (w 0x2be41dc8cc08097 0x4302279c6a90d36 0xae42e545d580c2 0x22041178e0904d6) (w 0x17dc360850b06a2 0x1274855829b0afa 0xae41668e468573 0x378471c8acd1352))) (q (q (w 0xa6c22b852f098a 0x17542be90ab0a16 0x187c7c642b98636 0x25cc58b45d590fa) (w 0x12cc25e800c8de7 0x25cc37988808ea7 0x378471c89c70efe 0x430422b857d0a5e)) (q (w 0xae41d690ab00c2 0x1bce26b8e008573 0x283243ec19d1de1 0x234603588818212) (w 0x22fa473c3951491 0x43c76888710baa 0xa2c069909110ba 0xa2e03082b910e2)))) (q (q (q (w 0x184430980550829 0x175606982b8882b 0x25a645f86f71bb1 0x21744b4837f1afd) (w 0x34c14583ad0266 0x22dc83e86271126 0x1d2a030c2b900c2 0x272a099cb89149e)) (q (w 0x1a941868bd917a2 0x14bc6af850919fa 0x391a145c57d1a46 0x1314112422f845e) (w 0x3abc16582168a13 0x195425b80f9015e 0x285472382251f7e 0x184a057cd23045e))) (q (q (w 0x195438d85470d2e 0x20d2057ce47015e 0x8960f183030dca 0x2ba165c1330ee9) (w 0x34c691822f142a 0xae4360850b2166 0x31fa057c0610afa 0x19c413180f9081a)) (q (w 0x391c16686550516 0xa2e2be8de1098a 0x1754145857d0a11 0xae403080af0a16) (w 0x2be0ba8bf480c3 0x1de2145ced110a5 0x8c215cc2810e92 0x1bfc5e88611045a))))) (q (q (q (q (w 0x336c769869f0dfa 0x852166c39b0ca2 0xd3c1e445098606 0x31dc39880f88bab) (w 0x1364294851c8e63 0x25a6349851c906b 0x13aa4b9c165182d 0xa6c2ea49a9937e)) (q (w 0x73c77a45d583b6 0x119e233863c937f 0x3644df8b4b05cd 0x4f2506c2a3019a) (w 0x2926060831d0296 0x411a3d2c4c50f49 0x2d4442d4a4f81ae 0x15c426285e89597))) (q (q (w 0x147c007841695df 0x2bfe18e8a49027a 0x2bfc38d868d1161 0x2bfe06e812c9163) (w 0x1f6c448884500d2 0x105c5e88230962f 0x36f428e8d6f023e 0x1c6c28b868d0c82)) (q (w 0x366c09c814b0a8e 0x26942f6845509be 0x2c5a594c5710df2 0x68c4b88b290126) (w 0x1be457785ed02e6 0x2c5e2b885e90996 0x198c1e482ef0c25 0x151c28b83950cce)))) (q (q (q (w 0x304524811f027a 0x22c43718dbd1ade 0x1be422a84df1b36 0x15c42f6819f0bd2) (w 0x22b431388908ccf 0x24c58b86671163 0x2b9c45a4aef95de 0x132c33381a2962f)) (q (w 0x2ca42b885e90bda 0x223c0848d788ccf 0x1e963d287d9113a 0x2ca6436806110dd) (w 0x21142a683550291 0x1be403084db1abe 0x37145a341498ae2 0xecc454837306fa))) (q (q (w 0x52444e8b37938e 0x1be44a5871b0652 0x5cc3d281a11652 0x199c2b885ed0bd2) (w 0x3a5c3fa414995de 0x1b42a6494b913a 0x1b0426d8d5f1a56 0x6740a482bb1296)) (q (w 0x5cc2f486f90f4a 0x199c57785710bda 0x1b62b885e9098a 0x112407f81050e99) (w 0x199e0958a530293 0x2c723d2c61d1141 0x228c069889d0a5a 0x15c44b8806d0f4a))))))) (q (q (q (q (q (q (w 0x188c45747a58df2 0x5fc58388b51ef2 0x153459483290296 0x14a46a888910e36) (w 0x184360852f09b6 0x1b42b886f90f4a 0x1e96182898c8297 0x4b41cc806b105a)) (q (w 0x4f40ba80c11596 0x93411888910fee 0x1b0438d831d0e2e 0x153418e824d06da) (w 0x136c06a871b0e2e 0x1fdc42286c10a5e 0x1b42b886f9113a 0x3c243ec431d8296))) (q (q (w 0x1fd21b6c1730312 0x184421894b9f86 0x2cda18ec14b063a 0x1843fa836d00c2) (w 0xca44b08b290296 0x1c0c18e8be30e36 0x141a1b6c6f90ae2 0x4f400580eb1966)) (q (w 0x227429784db0a9a 0x1c6c38b835506da 0x1be4381831d17c6 0x52e0a5806d0ae2) (w 0x52c29685291639 0x5f43e9414b80da 0x29244c6431d82fe 0x145a1aac3b915f2)))) (q (q (q (w 0xc141aa836da0b2 0x116408e8c1886ab 0x2441f881c5006e 0x4f41158321064a) (w 0xde26f86e7089e 0x2467ec82590461 0x20a212cca310259 0x96612c87d71b22)) (q (w 0x67c1aa814b13f2 0x15c44b081730342 0x1b429686f91b36 0xd8428b414b8b72) (w 0x105c04883258c82 0x30409d80c50a4e 0x11540408037001e 0x258404184df0dce))) (q (q (w 0x14a46cd8d450df2 0x16e42b8806d0a5a 0x3f641e640379672 0x3c5409c8c6f0c82) (w 0x52c6cd803706c6 0x210c0498844806f 0x24634688768103 0x2584346905d0e35)) (q (w 0x482062c6f90ae2 0xbdc15b821b00e6 0xf0c57c81db131a 0x227209dc71b0772) (w 0x1b0404087f51f86 0xef477e85168297 0x1a540f18ddf0772 0x21de30e88ae86ab))))) (q (q (q (q (w 0x24c0a54971915a 0x18a44164a4992e2 0x24c4568a4906aa 0x1be42b889610296) (w 0x3546c84355806e 0x21143fb87db105a 0x6840b989611493 0x15c41aa80370276)) (q (w 0x252c040413b8df2 0x4ec1aac09300c2 0xdc37c857112c2 0x29244b083548277) (w 0x15c44b0813b018a 0x6840b980370df2 0x4ee2dd8f74818b 0x1f6c44880d5208d))) (q (q (w 0x15c44b088450fee 0x6840b986f9006e 0x1f64034888e9297 0x25841aa894a9493) (w 0x31437c80370ae2 0x1f6c6c8882c818b 0x1c6c0a5835513f2 0x68406283c1060a)) (q (w 0xdc2b8896102e6 0x2f6c41640c58df2 0xdc4a5cb390297 0x15c44b08355018a) (w 0x252a062c6f9006e 0xdc062819f0126 0x34c59c90aa86ab 0x67c6a88355113a)))) (q (q (q (w 0x15c44b08037018a 0xc0416e40378df2 0x18442140c59672 0xd563aa882a85bb) (w 0x252e450861d1145 0x2bbe03080c501a6 0x15f42b086e906a1 0x24f41e446e98d82)) (q (w 0x67c21b87f49653 0xb7221bc06115de 0x1fd40b984371a62 0x1845778109033e) (w 0x227473f8f3485bb 0x3cec830857d0bba 0xb7418080c512aa 0x34646008cb2818b))) (q (q (w 0xd840f883550e7a 0x46c7a882fb0452 0xadc007800b0dce 0xd5221bc2dd0296) (w 0x101428e49558d82 0x1e1c07a8d5e95df 0x5640a584d90a52 0x10dc4aa83550afa)) (q (w 0xf4a0acc0c505ba 0x35f461b8bf9150e 0x14a439e87871a42 0xd540a5803709b2) (w 0x31616e80c502b2 0x5cc0cf8e890259 0x10de37480c482b3 0x325c452891b07e1)))))) (q (q (q (q (q (w 0x114a1f8c305006e 0x101421e8c9300f2 0x1ba62de8e7f0962 0xdb20acca4902b1) (w 0x56429686e91e96 0x210c59d8b3907e2 0x372c17b4159860a 0xca41dc8af903b6)) (q (w 0x210c35980d502b2 0x2ce481987f50dce 0x46c7a84159860a 0xdb61578bad1e6a) (w 0x2274373903302b2 0xb740628305086e 0x1b9c182836c818b 0x31c1ca814082b3))) (q (q (w 0xadc270811b05f2 0x191428b42dd8dce 0x148429185dd07aa 0x25ea1b6c52d0a4a) (w 0x178c28b812d0496 0x2a246e085bd0a42 0xc14373803706da 0x40cc4fc8b3902e6)) (q (w 0x6fc511821c86db 0xee41de836d1326 0x372417c8f5105f6 0x2ce40b986e705aa) (w 0xc1481982dd13f2 0x263457c436d806e 0x1c6a1f8c3050772 0x1aa41f88cd7156e)))) (q (q (q (w 0x1b9c1b686a30d2a 0xbc4594436d9672 0x24f2178c305056a 0x49221bc3c9064e) (w 0x1916125821300b2 0x10dc7ec83bd05e6 0x2ce40b983050e32 0x3f401b9033027e)) (q (w 0x9412846e985e2 0x9628e83d5037e 0x1a842ee85e30e26 0x3f5c6988f909237) (w 0x246c322851692ab 0x24f41e48fd905e6 0xc1437386e90df6 0x40cc4fc8b3902e6))) (q (q (w 0x1912374c11d01fa 0x27e459c8173060a 0x178c0124645a066 0xbcc32285170bba) (w 0x1a4c21b8fd9077a 0x1b9c17886e90d1e 0xc1416e813f1672 0x47407e80372066)) (q (w 0x1264139402586da 0x14741ea800d0936 0xbc62c085dd0bc6 0x17a424784710019) (w 0x30d43e744378a3a 0x1a461a88408937 0x3224dc1250936 0x10de21b85bd0c7e))))) (q (q (q (q (w 0x10dc229844d12a9 0x86a21bc2f102e6 0x126a03fce8300fe 0xbc44d184370a5a) (w 0x13cc0ed82f70542 0xca41dc83c315f2 0xdb407e811d004a 0x56404189f905ba)) (q (w 0x40cc59c8b3b02e6 0x1b9c06284e5006e 0x12643374025860a 0x2ce40b98a4e8107) (w 0x1fdc1828b3b0fb6 0x9406280932066 0x22442628fbc82b3 0x9406281590126))) (q (q (w 0x56450583f082b3 0x2ce43fb817301ae 0x31404980252066 0x56636488b4804b) (w 0x31404980250295 0x16f42968aee818b 0xbc61e1851685bb 0x324c73f8c8907ad)) (q (w 0x14b4258840505ba 0x28021b6c5bd0dce 0x948594437836a 0x126e545812c804b) (w 0x13ce29685bd19a1 0x3d32322c0671d81 0x4c00683d317f2 0x38b2374c52d0022)))) (q (q (q (w 0x160454d863f05e2 0xdc1b6852d0dd2 0x2292012c0c5004a 0x271201bcbf10126) (w 0x4420b40c58dbe 0xa8c57242f1891e 0x25561e9873c9237 0x1b2489c68d1225)) (q (w 0x1a344b4406d8b72 0x25ee1c888fc92d3 0x944d1cd6b0f91 0x14b408f89229447) (w 0x3e6c66b8f9c949f 0xe442918ebd0d2e 0x943e4806d023e 0x147a544c35d0d86))) (q (q (w 0x288c41f8a89023e 0x94527880d0a5a 0x1b45fc87c508a6 0x1acc4214a238a5a) (w 0x27e40934a4f8d62 0x16f472984429513 0x288c55bcded0022 0x288e296806d17f2)) (q (w 0x18d642886351151 0x2fe45118ab707ad 0x2a22511c52d00da 0x2162544c19f02e6) (w 0x18d454488431ad6 0xf6c64b832906ba 0x9407e8047087a 0x14b454d84bb1afa))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c5aa46358816 0x244c4b287169513 0x18d46eb89139512 0x12ec6be85810816) (w 0x18d6511844d0a5a 0x14924b2c013001a 0x47a511c4f316ce 0x19e47b54ab78012)) (q (w 0x1c3433a87108cf3 0x197420784fa8ceb 0x47408d83d28e1b 0x24461a1891095cb) (w 0x660958019024d 0x2bbe68f8baf0ee1 0x2ca636f85bf168d 0x49c096803b0d75))) (q (q (w 0x6840544b37998a 0x2d1e1a0906c9677 0x16b433e898b19e9 0x1e724c5c6cd0b46) (w 0x13bc275803b003a 0x1dca3cec127025a 0x3c44b3427984f2 0x46c06349678d8a)) (q (w 0x39a25aac4e1056e 0x6409582a9007a 0x2d8412a82e505c2 0x1aa428e403d8d9e) (w 0xf5c28e469d8d3a 0xdf46dc4b5787aa 0x216c049885896cf 0x2e1619b8e6696fb)))) (q (q (q (w 0x298a5c9c0b90241 0x18444f4a638326 0x1ab46d54ba78126 0xc1c50e9026975b) (w 0x17142e18f90982f 0x211403080809833 0x31162df80c48103 0x28ca625c37f1791)) (q (w 0x134c2754a338d62 0x324e20b883498d7 0x2a6264ac4170a4d 0x120c3ce4a998af6) (w 0x1ab450d4ca58bb6 0x330608f85209437 0x33462dc856f0bd9 0x324e22a85b91925))) (q (q (w 0x2b1266ac63713c1 0x383a33bc5670cee 0x15fc4b34cd781fa 0x12641cd873892cf) (w 0x16fc36f84171982 0xabc3618d109983 0x33de525850099eb 0x33f606780db0e95)) (q (w 0x141a681c6c509fd 0x1b142a7856318f6 0x34061578d009a23 0x30d4690c68520a5) (w 0x366e1a180d51b23 0x7661fc900103b1 0x35ba6d5c5bd1add 0x408c27d4dc18b72))))) (q (q (q (q (w 0x194434f86fd0dfe 0x1a0c28a44fb9a92 0x132c767467b8cf6 0x28160838a049b8b) (w 0xc0456a80511569 0x3343a14dcb855e 0x2d7c47f80069bb3 0x143b4816c9bb7)) (q (w 0x12a42af85da8ed3 0x380601a8f2a9bdb 0x66c05584950149 0x38260668a36892b) (w 0x8c2707c2a31759 0x2502708cf51056a 0x127428f4e3581aa 0x97436c4e538932))) (q (q (w 0x2e5a72ac8fd05ce 0x4aa5cbc74500be 0x2e7a732c05f0082 0x1b3c60a4b9f8236) (w 0x16242bb800c982b 0x1b8c2078a809ccf 0x3a062928bc69503 0x13642dc856f1a85)) (q (w 0x2f1c1f48b189a87 0x1a342918521092e 0x3142757cd4309b2 0x350c7578d651d02) (w 0x1dfa6a1c03509b2 0x1482740c4d91246 0x1a34225844f0b92 0x350c7408c5107e6)))) (q (q (q (w 0x200a6a1c03509b2 0x38d411582471ca2 0x113c23b88510396 0x31441f986c509f2) (w 0x200a1f9c035035e 0x332423bc15d1c6a 0xd45728867035e 0x152c6b787c498a3)) (q (w 0x92462884770182 0x21440e5822b048e 0x6bc34686c509f2 0x136401a8ae510ce) (w 0x15045dc877e88ef 0x110c10580f898a3 0x1dfc5dc8491093a 0x140c6288bf9178e))) (q (q (w 0x219c1f983e908ee 0xd426c8d4315ca 0x370c18283a687e7 0x14ac58c43a79b92) (w 0x78c1d343f387e6 0x8a41158e3510ce 0x2f442881cb1006 0x104c3e28c7f01d2)) (q (w 0x13640d786e30a46 0x1dfc1f984f7006a 0xfca05ec8a91c26 0x3c440181751496) (w 0x2b944338f2310a2 0xfcc06480bd01fa 0x2f670988a9006a 0x24842a080b91cb9)))))) (q (q (q (q (q (w 0x11c1058b8f0f8a 0x110425984bd0052 0x30042048bb90876 0x2c643bf852b0dc6) (w 0xe9e3628c8c8417 0x79429180470435 0x41321f9c6e30826 0x2f410544778af6)) (q (w 0xeda05ec8a91c26 0x23f2105c23f0472 0x7843e244f786e6 0x8943bf492192b2) (w 0x31460de8fd9178f 0x29fc6c380c915e5 0x200c18082af0d8a 0x2f445a8c511886))) (q (q (w 0x332c45f4c519152 0x350e297854f191b 0x55605c80c102a9 0x372606a8343057d) (w 0x92405284950751 0x285a052c2290482 0x2947ec81c3060a 0x16453f817d0fca)) (q (w 0x3f4093812902e6 0x234c4288dc91006 0x2960d788b500c2 0x1d142ec84810f35) (w 0x16c7248c6d0cfa 0x66c09588bf0fca 0x1b342d68173033e 0x15140a143a9916a)))) (q (q (q (w 0xea4471815502be 0x3f40e5822b0492 0x1844698dc91006 0x33406481af116a) (w 0x29fc42880a501b2 0x3eb46f28708814b 0xa9c72c88cc8287 0x1454244814317a2)) (q (w 0x1a2447d8e5d069e 0xb042a788030d0a 0xd40188fad1b92 0x1ab436681af002e) (w 0x3f445a806111a6 0x3144052832910a2 0x91c0e588a9017a 0x22a405e8c51014a))) (q (q (w 0x176404f8170814b 0x39241b987e50212 0x40241e48a9702e6 0x279c45f829b116a) (w 0x21446e48803060a 0x6bc45a806111a6 0x91c7f9834e813f 0x37244018305013e)) (q (w 0x22d403088d310a2 0x91c0e2409f835e 0x55608486448287 0x32320b8c19b0fca) (w 0x7160af854f0afe 0x70e01681c30062 0x372440181710389 0x7160d7806111a6))))) (q (q (q (q (w 0xea641c80671d69 0x22fc05584c71135 0x4a4724805900d6 0xea43f2810911f6) (w 0x9040e280c9058a 0xb40a181710386 0x3724401809f1072 0x234c35681af10a2)) (q (w 0x141a016c8b500c2 0x1a6c67685051a86 0x226c06490111456 0x22040ba806b024e) (w 0xc0415786c50212 0x22d441c8c431006 0x2874490409f805a 0x7047ec898d05ea))) (q (q (w 0x1b14180809f037a 0x2f445480a5005a 0xf1c30f9026805b 0x27e183820703ba) (w 0xf1c0788283204d 0x49c6c381731006 0x4aa052c3070d8a 0xa0c1e381731dae)) (q (w 0x27c05280c9204e 0x219c05e88b5021e 0x1b144ac87c5005a 0x27e0e088a9060e) (w 0xb5c06480f11f95 0x43c36682e50542 0x22d404f83730d8a 0x22a40168867017a)))) (q (q (q (w 0x13741d3409f860e 0x1f142178435014b 0x28546ee865501f2 0xa0c58c877f133a) (w 0xc1c04f8a1d069a 0x27e45481bd0382 0x11409581650a21 0x50e51b80ab9e0e)) (q (w 0x3641a083310db2 0x25044e6825d019a 0x214415188ff05ce 0x1b340d781f5013e) (w 0x22a403088d30d5a 0x219c05e88b5021e 0xcc44df402d805a 0x5962978f4c813f))) (q (q (w 0x36fa0b8c4891d65 0xb470941c38a5e 0x7165c48a78805b 0x19ec2898a1102e1) (w 0x1c2423286830a7a 0x17fa0b8c5f90cea 0x3920eec7090d02 0x4ac674818b000a)) (q (w 0x1d9c7f080011e0e 0xb9c7be876d0eb6 0x43c172837b06ea 0x5c40ee40018d9a) (w 0x1ab4000833b0c76 0x18743668e0f021e 0x3df40c082548003 0xcf43cb856912a2))))))) (q (q (q (q (q (q (w 0x17fc77c84650676 0x6bc46386790e12 0x122415486870d0a 0x43c47d86890a2a) (w 0x22a403088d30d5a 0x21ec05e88b50d9a 0x6044fd4005805a 0x35cc45f867301cb)) (q (w 0x3c448482d7041e 0xca4382833d1006 0x2144362887b11a6 0xfdc0028d8f0c6e) (w 0x415086890a2a 0x21ec70788c7021e 0x22a403088d3005a 0x6bc05e88b50d9a))) (q (q (w 0x2c6420e90871072 0x1626e85048003 0xdcc7d7831d0765 0x2c643bf822503c6) (w 0xc0c7d98dd10652 0x21ec45a88510d8a 0x4347dc828082e3 0x1dd43b6874b0ef6)) (q (w 0x7761db83b304ae 0xa9415f80d902fe 0x20e40b88337054e 0x22d403088d3035e) (w 0x234c31d862910f6 0x2f445a88a900c2 0x231c0008867005a 0x3c46e88e1282e3)))) (q (q (q (w 0x214440186c5040f 0x1c2465b8329067a 0x234c356868502e2 0x2f445a88a900c2) (w 0x4433802d10f6 0xcf4103880282e3 0x1b1400088670652 0x6bc0b88bad10a2)) (q (w 0xb443d806111a6 0xe0c45480bd116a 0x12ba103c02d10f6 0x83e2ed85d70906) (w 0x15fc0ce852f0bd5 0x1bcc26488bf0b2e 0x18c003889b1316 0x5fc748805d00d6))) (q (q (w 0x20e413f87e51cc2 0x234c0d78171175a 0xb443d88a900c2 0x81c05e88b50d9a) (w 0x1646ee4241828a 0x215430e8e61119a 0xabc1208303118e 0x6bc0b88bad10a2)) (q (w 0x21ec454806111a6 0x219c05e88b5005a 0xdcc5e342418002 0x2e2458542558766) (w 0x3a4412a883900ba 0xcf40c58e6117ee 0x81c120880311a6 0x219c0b88bad10a2))))) (q (q (q (q (w 0x6bc016887b0002 0x2f445a806111a6 0x16e46de40019152 0xafc2fd88c6805b) (w 0x2f619b80dd12da 0x140a0b8c4091e99 0x3ac28142078aee 0xafa120c6c509ba)) (q (w 0xed212ac237046a 0x20742ed42a79ec6 0x190c82743838ab6 0x2fe4202800c874f) (w 0x12442378f908753 0x9c404d43c78a82 0x1246137823084e3 0x3d224ac4c31ded))) (q (q (w 0x66c63e44af8012 0x12dc25f8f908a2b 0x15a60ce85f28a7b 0x2a747278f8f0bd9) (w 0x6840aa87ce8bd7 0x19c4126849082ab 0x41c2248c3190ce6 0xa2433045fb8c92)) (q (w 0xd3c1e645ff8cd2 0x19ee15489be8cf3 0x280a2ffc5ff0ce5 0xd3c1af86818caa) (w 0x1d6e32489248d0f 0x41c23b3c1f52119 0x3e420b4c93702d2 0x2a040b88a8307d2)))) (q (q (q (w 0x2cac2948ae309b2 0x1f3c0ca812a91c7 0x3f4627805900f6 0x1f3a490c4d91246) (w 0x248425184c91bee 0x2b8c8468bb90b2e 0x10a42ec49219656 0x24842958b2a8853)) (q (w 0x248447188469243 0x330c6d4841691c7 0x9c624f82709243 0x127e032805f0e89) (w 0x386a4c5c4c50229 0x12d442387cf030a 0x34220c2c4a30962 0x27e43e780fd02ee))) (q (q (w 0x12e428f88430fd6 0x21042f0857d0b0a 0x2042478185078e 0x153c2518ec482ef) (w 0x21420bbc177108e 0x2042498177018a 0x128c6964177878e 0x3e442bc87eb0a9e)) (q (w 0x5dc81f884708de 0x13240c787ce82ef 0x211c2a789fa830b 0x4920c7c8470302) (w 0x27e40c480690212 0x210429e85730fd6 0x21140c784cb0f9e 0x2aec3f541259086)))))) (q (q (q (q (q (w 0x4942588f910ae6 0x5dc427846f108a 0x3e42092c18f1086 0xb220bbc4b11506) (w 0x17ac6de87eb01fa 0x1b8c0bb88410a7a 0x262c26587cf024a 0xf1c0c785e10bca)) (q (w 0x15bc29e412588de 0x128c0c24177824a 0x2cac0bb88470a9e 0x49609285770fd6) (w 0x3e420bbc6e10e59 0x11bc59581250966 0x6161c88936824b 0x23a2072c54f01c9))) (q (q (w 0x124c247818f91e6 0xe4436488f8878f 0x14b40b88ae28927 0x30646a444b58102) (w 0x28ec2d28b368bc3 0x9d46a988470aba 0x27e41948849076e 0x1fac0c588e31086)) (q (w 0x42343718c5d13ae 0x16960408ae30812 0x1bdc3288e770bc1 0x169442845e18102) (w 0x1f3a2d2cae30bc2 0x179625184c913b2 0x2b8c2f0886910a1 0x21a60cb8b4c8bd7)))) (q (q (q (w 0x23d40e688191075 0x153c2e785470c2e 0x1b8c84685eb10d2 0x214404085a50812) (w 0x322a2e7cae30bc2 0x131429684b5192e 0x238c2d285cf108e 0x12d60408ae30812)) (q (w 0x3ef433888cf1075 0x211c3718c5d15f2 0x12d441e829b1aa6 0x20420488e3211a) (w 0x179457185e110a2 0x20f414d8d53108e 0x102484688e3096a 0x2b8c2f088510102))) (q (q (w 0x16962d490ba896b 0x153c2e7c5a91789 0x17962d48e3e8bc3 0x20ea2f5c10b05cd) (w 0xdfc5f6481986fa 0x23d614f8e7c919f 0x23e632b85c50189 0x1ca24c5c3dd1471)) (q (w 0x12d4595496f92de 0x1c1c8099070931b 0x1bb45588aab0622 0x284636f872c93b3) (w 0x1b9c15b811b05f5 0x285e14f8f16942b 0x20ec25a88df109d 0x29e62ce89509473))))) (q (q (q (q (w 0x2762585c57b1f21 0x1ab42eb8197031a 0x62c19e8b0693b3 0x2f1e2b189d8969b) (w 0xf22257c00f095d 0x6546bc43f187e2 0x232635688c897db 0x27125fcc2370079)) (q (w 0x1bdc39b8df304de 0x3a7a60cc6c104df 0x127c3cd495392a6 0x15bc5854c518196) (w 0xfb45728c009617 0x31f606c8dd898bb 0x90e18c824304c9 0x1a342c742658426))) (q (q (w 0x250c529458f8d22 0x3e466382fe9287 0x323637281e311de 0x562663ca311051) (w 0x3543fb41598d9a 0x412a696c8451a13 0x9ec6a1c0ff020a 0x5fc1d983b70256)) (q (w 0x35e607f8e949ae7 0x36a61c083770e91 0x32760ce857f1939 0x1c024dac4e31369) (w 0x271c43c44e389c6 0x3d3a6e8c8d30e03 0x278a6ecc6e50826 0x271c45949e389be)))) (q (q (q (w 0x37de08e8ad29be7 0xabc5158b0515b1 0x19de84a867695b3 0x335a497c6c9125d) (w 0x24c4164cd78192 0x299443c4e1b9056 0x39460c187dc94cb 0x96c24685391231)) (q (w 0x1b241d8894d0e4e 0x241c3768cb708d2 0x3e6a73ec6ad066e 0x1112740c56f0af6) (w 0x254274ac3e9097a 0xecc388825708c6 0x1c4668f8baf076e 0x3f8268fc6db1e09))) (q (q (w 0x389a211c4030846 0x2c443a24eaf81aa 0x11a43dd4ec59202 0x1ab455587091fee) (w 0x1c2c29c86ed0d92 0x2ac424686ad0dda 0x1bfc62447bb926e 0x13ec4124aab8d3e)) (q (w 0x640228dda9893 0x43c5b888f105c2 0x2dc430382e09bb7 0x154c6f54ecf821e) (w 0x37ae23085d70bb2 0x20f2705c3051c15 0x2e641534e5f9cbe 0x207c59942a782fe)))))))) (q (q (q (q (q (q (w 0x8e4384481f9d3a 0x24921d8c33b0762 0x7ba599ccf904c2 0x1284372804f04d2) (w 0x3d2a027c61101f2 0x15f456d41ef8afa 0x2566362895884d3 0x30ca3d2c3990f49)) (q (w 0x16147474adb8af6 0x5b636d816c9867 0x4ea36dc52f1259 0x137c6e0413b8dfa) (w 0x5c62968170925b 0x25aa1e3c5c5078d 0x1b8416646b78d6e 0x25ae35c8b46859b))) (q (q (w 0x63a248c2430921 0x114211418f8b8a 0x2d1e34b8f928847 0x251a2eac3050ba9) (w 0x3c439d49478da6 0x37060348ec08e77 0x9f253dc6d314f5 0x330420c427984f2)) (q (w 0x10660358d7284fb 0x232a660c0e91289 0x18744624d738c46 0x346a760c8cb1d3b) (w 0x3b5e2b38cd599aa 0xe547ec893d1c3d 0x1dfa70fc1e3044a 0x2f3a778ce1f0736)))) (q (q (q (w 0xc147f44ef5898a 0xc1410a4ef79fb2 0x1e2c4b64ef98536 0x2742001c0030162) (w 0x32d462040b18b6a 0x111c2ab82030d6e 0x410a101c6b1099e 0xadc09b44478dfa)) (q (w 0x5fc19d803c826f 0x21ec6c78b13007b 0xdfc767842093a3 0x2c4e2b98d6c8843) (w 0x1bb47888f2f0161 0xca431b88c8996b 0x381e4c78e069d9f 0x18ca782ced110c9))) (q (q (w 0x1d6c566463386e6 0x203c72b88cc8eb7 0xa6c56686490126 0x339c7314f09a156) (w 0x1ff46b690330b2e 0x24c76084c51576 0xa6c33984792156 0x29f26b6c4c52156)) (q (w 0x16ec58987fd2142 0x3e1c32382290cc2 0x133c3588f091ada 0x131433980931d82) (w 0x29f6855829b159a 0x35b60498abb1d81 0xa8c39089e905c9 0x3e2c7318849021e))))) (q (q (q (q (w 0x35b43fd819f2066 0x1b3414d8a7d0c3a 0xf6c84749e9a156 0x273c1fb896d0252) (w 0x64c03d8b8694fb 0xfdc855850d087e 0x4ac01f90208a1b 0x13a42ab856502fe)) (q (w 0x122453e850d07b6 0x131426789cf158e 0x24c76089e90636 0x17e4620450d8d62) (w 0x1ac42ab86b70406 0x1436084850c8407 0x32d24f4cc571de5 0x18a441b4a7d8406))) (q (q (w 0x26844f74b87918a 0x310666d8bce9343 0x67c81983ab0489 0x387c1d542458456) (w 0x2954428830719e2 0x8ac12682451006 0x19cc5e788d30c8e 0x234a122c6550536)) (q (w 0xf321d5c0931576 0x67c343815b0642 0x11e411883ab1006 0x1954122864308fa) (w 0xa6c5e78673159a 0x91628684c50126 0x2b341d5c6491cad 0x2e1a62bc29b1577)))) (q (q (q (w 0x133c0498c5714fa 0x1b342868601083a 0x32dc19782ac94fb 0xc5a156c6ed1192) (w 0x18f411c823d1dd6 0x1a2c00182ad0e0a 0x1dbc3cb87990f6a 0x27a443984211eb6)) (q (w 0x80c79786ed1e22 0xe35884cf0d9a 0x80c79783e30161 0x1434300841d099e) (w 0x29f404987010d9a 0xab400188c4855b 0x180420e809314fa 0x98c30940038a1a))) (q (q (w 0x98e36e869f13e2 0x165c4c78ce710bd 0x27b41318d491da6 0x13144638651179e) (w 0x3522156c50d0006 0x19445e782631356 0x3aca18bc50d098a 0x273c563803f0b66)) (q (w 0x18047ee80fd1cc2 0x24c46980bd10a2 0x1434122887b074a 0xf8c20e82031c26) (w 0x24c001831711a6 0x43c4e842ad855a 0x234c7098867048a 0x21ea1d2c0930006)))))) (q (q (q (q (q (w 0x89442880bd048a 0x384c46982ad074a 0xc2868093062e 0x9160018244855b) (w 0x2f442881bd0a11 0xa440f1824510f6 0x24c70988d3074a 0xe15680030a1a)) (q (w 0xab4001865113d9 0x2ff2001c4c50a1a 0x12dc25f90990c4e 0x115c328844713da) (w 0x194464690b2817b 0x2f47ca898f08ae 0x339c58d42458006 0x91612280030b2e))) (q (q (w 0x1282156c4fb2165 0xab422b4317896e 0x1a2a122c003048a 0x16ac22442ad8bea) (w 0x2c21d2c7c312de 0x1bb478886010406 0x2cb41228b191e5e 0x1b3426780030126)) (q (w 0xab405a83e08163 0x13ac20f8557139e 0x133c35886cd12da 0xe9475086271e22) (w 0x3c442678f2f0162 0x2c640498b2d0dda 0x1b3400182450c02 0xff408689ce816b)))) (q (q (q (w 0xc22b80b1016a 0x232411e89cc8163 0x42ca05ac6ad0682 0x14e438542458536) (w 0x24c45042ad8dde 0x3c0a20fc8ad074b 0x46c64a44218952 0xbda254c6e7001e)) (q (w 0x21ba284c3011fb2 0x286a286c86d0162 0x189c51484ef0bf2 0x1ae46ac4539828a) (w 0xc4c18882e48b57 0x12e426090988623 0x1b7c2df8d6e8627 0x15bc2bd90988973))) (q (q (w 0x17d60748d968983 0x4a2345c6071f45 0x228a382c06301b6 0x40723b7c09300c2) (w 0x26ae2c28799833a 0x16fc1948ae71199 0x24c4578c3312fe 0x2744719887493a3)) (q (w 0x3e1c2de8c3293a3 0x274604988af13a2 0x22bc4e885b91865 0x14a44d549d18126) (w 0x22ba4d5c9d11146 0x274445189ab00c2 0x1dbe3b788ae9357 0x360428e84bb082d))))) (q (q (q (q (w 0x1a8434b844b0bd2 0x21d40c18b0693a3 0x23344bf832906c6 0x1dbc4d587e10b7e) (w 0x60c25f85e88307 0x3f481841838b0a 0xbc40cf851f10ea 0x202c71885e9112e)) (q (w 0x1b40c18f870b7a 0x1dbc4d587e10b0a 0x12fc7fc8f868307 0x37483a49e98b0a) (w 0x27a462f884b192b 0x14a445185ef112e 0x1f840c1876f0a5a 0x21824f4c5851356))) (q (q (w 0x32d643a802516ea 0x225c034817d13d2 0x1f840c1876f0a5a 0x196c7c349e99356) (w 0x2f644bf8e73038e 0xda462f822f1a46 0x32406e884b1c8e 0x179c0b98585208e)) (q (w 0x26ac3f085291146 0x1dbc0c1852d112e 0x2c1c194897e8bcf 0x3e1c466817d196a) (w 0x27a42de85b90b7e 0x14b444b80690bce 0x26ac3f0876f0306 0x122424590708307)))) (q (w 0x121424190708913 0x49c0b680068917 0x6040958d1f0032 0x179e2ad85630b46) (w 0x196e41b80611055 0x425c69f1d59 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(1,123708547719253),(2,9002984002600916123795),(3,25389360799403214108672004),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2147663877),(18,139103321989303),(22,9076811514592278274198),(25,14832672917),(27,9335034403677772824780),(30,4611978786492121538582),(37,972891882211803271),(39,589329282504851990483918438568),(48,16980287575),(54,1139534415481471191),(63,60453080175277038141309062),(64,139102583685172),(65,1062963875161890992),(71,1139537711398051893),(72,1103486374659940518),(73,16979255381),(75,99512312578089),(79,2535452245765937192140834678652932),(82,972894630655205523),(85,3210017225841173512199),(87,40134926114836),(88,15100207189),(90,572025875844210733),(93,270245116848013317),(94,140202833674413),(97,1842018980395655174),(98,1148557009174118615),(105,139103724535895),(111,124809201172684),(114,14832771169),(124,130857387475110),(125,972894630923640979),(138,126457260441652),(146,121510062096436),(152,2878034374362090676251),(153,14942191480071667204102),(154,531476439183843350),(155,8080498149338322731155),(157,1148541614736023735),(161,16949421671890264452108659426204991492),(164,405366852517289988),(165,14362673238),(170,68009198607271792415768617),(171,8301958157414907936913),(172,17047404663),(178,1013427027637223620),(180,69827377872919),(182,51682885427219),(183,563003286044188704),(184,1040455223410761924),(187,1148539963723669676),(188,35736074240020),(193,1139537164662710374),(194,69827377872951),(199,9408911453064871403718),(211,15973613677),(212,9334876759545986842757),(213,8117535783463230546077),(214,1148544913740587177),(221,10773348923201055662084),(225,1013427027637207176),(226,19647073895251010994216966),(236,16949482578546545149634956684547121158),(238,1764730585858829741031511661101060),(245,1148557006959206557),(247,1139534415615606868),(251,292188910518474554870438731817),(256,4686004449718382747689),(257,562999987039543368),(259,73752555643291296035217556),(261,59927746158624),(262,69822587354720234819076232),(263,101553347930352102320373776),(272,8117540287063797440645),(274,1040435979809628329),(275,220455974060076),(278,1071976571437711533),(279,139102986395829),(280,12483674284),(288,990910679572979859),(289,12819341489),(290,13423354033),(298,29140346839060),(300,900812294114770964),(305,9408970011955728621740),(306,57733181584613656612864136),(308,1139532216055480416),(311,9408979023553902657756),(312,16040190086),(316,222853690697250034379781521457),(318,42373807876991340754220011892117749894),(323,626471412470835603105121566865),(325,864791192536801344),(329,7121289991448763277457),(339,382841705675980841),(342,563013731471810620),(348,2140043014223769698320),(351,32988905898004),(355,139104060145843),(356,40134120751121),(357,180756776857348563017320775686),(358,140203236270263),(359,77078356066365881487458461),(360,1004367593928802326),(361,846777897163456660),(362,7932928714643804070023),(366,9076811512392852299977),(368,34088551759894),(372,6715317457704702353462),(373,74355690162291986120744989),(376,8486484173537817460935),(378,855785096552431766),(382,46732801212438),(391,38387158331941710465400836),(392,531458295094239254),(393,8302016732800453058632),(394,67707889638215354966122592),(395,8781663611061588770958),(397,15436611648),(398,12886081569),(401,35737819324454),(402,139102986444973),(406,14905261979620708974621),(412,122602056810525),(420,37479061866046405432614940),(421,37478951172067865758367772),(423,106115557081245),(424,1139544860908855470),(425,103915996954781),(426,14228455508),(427,38387158331941711673212932),(434,1139534415078727881),(437,1008911878170869847),(438,1013428127551529143),(439,77078282130749907755303060),(440,1135011022027219100),(444,14905541204448148529184),(449,563003285440143392),(455,4990044759106894469259077324824638),(459,140200686117036),(465,105565935550637),(466,139102448812119),(467,112713432170669),(468,981902929958609095),(469,16040058967),(472,4612235521357964099629),(483,1148536666665394383),(485,109964048506944),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(495,391859900516728852),(496,27203967239142594794635270),(497,68726255427661),(504,5131927532009802431814276725612694),(505,571993588077150685762566824071),(506,64080743203954847623741572),(511,31133160660864922755940356),(522,74357719596934553090506952),(523,1035941177416278150),(524,328798510952816644),(525,1035945575865442438),(527,139102583947364),(528,436895898267099168),(529,30830486416546752706707495),(532,436900845800652809),(539,3726656680787848798228),(547,140203236532443),(548,224306412503116),(550,112709740839044),(552,140203236368577),(553,113809252466820),(555,1884360),(556,120406322233476),(557,224307217989731),(560,53332622811168),(563,1639370194458026028),(566,114912388489348),(571,1013428677710028960),(579,9408708775686329204905),(580,69827377619015),(581,69827377635407),(584,13960208573),(585,8523595831),(586,139101979672721),(589,900799093063024660),(591,218257957208073),(596,569519521387309359252769267859),(599,98966516703367),(602,139101711269940),(604,9408852906269715611783),(608,8302030245798761529416),(625,74357940935341589365407891),(627,302093037177397447633133781013),(631,50583239688212),(633,1013428127551529120),(635,860252403705225238),(637,140203236507817),(640,990910679573102740),(644,74356059173770395689255078),(646,1013427578131185728),(648,51682885550102),(650,869298094524833937),(651,139104060407996),(655,999917878962077846),(658,1013428127551529110),(668,7379260634968753872925),(669,9335047913926496157736),(670,1013429776953016372),(671,522469789684899860),(675,139103456428220),(682,9408978992213727289513),(688,1139516820879220905),(692,8302025743848535466129),(693,2515306021959461808328657206476820),(694,37480131907821365579317276),(711,140204176105638),(712,626471413061271037147977580700),(722,69826371133505),(725,68723033915421),(726,7919591511),(728,9408879909723121746089),(739,9408879910273145995433),(743,8523620444),(744,53332153114644),(746,7121298996997744025757),(752,14832099425),(754,8523620432),(755,37782510950190059155259414),(757,531454995955236871),(762,9003002018649833971859),(763,1884387),(765,131400163369054),(767,9372008965414309183681),(774,131404995559591),(775,454899300049502253),(778,572025879535558743),(780,8523301086746065051783),(783,10805747734),(791,105011884302433),(792,2140070035821533782020),(793,105007722922001),(794,628950012817067022547109953668),(802,2751643665),(803,138554371571884),(805,572024229798355023),(813,756672912958324776),(815,13423345728),(816,1144045712428351662),(819,3320765255823653077000),(822,130855843766437),(826,68726725247036),(827,50780640370962109410115613),(828,7121298993149788815517),(829,16624611785777595736539140),(830,6510272582),(831,69825297104947),(832,1135034111502966956),(835,9298199450779093696669),(837,14457078637262096629574906081605468164),(846,999917878962077875),(859,68726725238869),(861,30528771529027799841030148),(862,8523251547150365376647),(872,9076667382909313130665),(876,255033179546539802133392408580),(877,9003024534998502449353),(884,8302016736099391078601),(889,64877494984723),(890,69826907979835),(896,1135012667737473111),(898,46731995824133),(902,1148544913740849359),(904,2535588430354187641121376878166048),(906,9408979012006949871797),(910,46733271195701),(911,563003285440045109),(912,46733271162933),(917,69826371108926),(918,1148553159809441964),(920,77077544364577448055324822),(924,140203706269886),(925,4949452701290972589648819325763741),(926,1139534415213011140),(927,213856219611140),(928,8523276326),(929,216055242866692),(930,218254266122244),(931,4612100396326712680468),(932,213858904293420),(933,222652312633348),(934,224851335888900),(935,75566866777478066511241399),(936,21762140573662811898560516),(937,119860794826885),(938,14227767337),(939,572025876515348512),(940,9408695262688422813719),(941,68009493737143884112117854),(942,1008926177124515936),(944,3219749),(945,3252517),(947,12080021545),(948,292184680458810123172515741715),(950,216057927548972),(951,139103657705574),(952,217707194990636),(953,3320778767723590647824),(954,222105241501740),(955,224854020571180),(958,121332028120386467543837097988),(959,17047535742),(960,19345063877848428137775132),(963,1139534415213011077),(964,19275834390316237638534209163440996356),(965,30226466255621554296102916),(966,3318085),(968,3252551),(969,8043730788922128744582),(971,222657145061452),(972,1013430876934217873),(973,217709342736460),(974,35062243352582663004487700),(975,3318097),(976,13355458647),(977,73751559392992931148497044),(978,869295345141883030),(979,549710667369995835210221011076),(980,1144006670167842856),(981,756685010740740136),(982,80273342496868),(983,900800198816596040),(984,954843394345042004),(985,864771401797632064),(987,32946918275626545650696196),(989,4686036000755103023164),(991,1134987379439861884),(994,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(1002,657604719426961424),(1011,69826371133495),(1016,8523251547150365327510),(1023,4362584112),(1026,47833655287825),(1027,32989040254996),(1028,4362461201),(1029,1013430876867518665),(1030,1035908187637710950),(1031,140204645818575),(1032,106115154485408),(1033,9408879915221015519407),(1034,382843355748802580),(1035,139102986404013),(1036,819754092590522420),(1037,1148557008100057269),(1038,68725181653069),(1039,314470321433467999481187672108),(1043,1008886589873487968),(1050,9076811516241478590662),(1055,810728206269186100),(1061,9261373541367915528231),(1062,11879309377),(1066,7859141737249454276765),(1073,19608181983793746379245087631119294468),(1076,69825498677313),(1083,126458199318614),(1086,68010268698602296885616785),(1087,77078356043826441867206806),(1088,5838708744),(1089,139651399532585),(1090,47833118335029),(1091,1134992872366907445),(1092,1638441),(1093,287220224957064504800886964228),(1094,51682885509175),(1106,981901280825409620),(1112,14362935382),(1117,69827377741889),(1121,122604070346817),(1124,69827377856572),(1127,851250152923914272),(1128,47833655091229),(1130,35737819324445),(1131,463924093772251215),(1132,9076653869361651949718),(1133,6936804533563372576901),(1134,572025880072405054),(1135,69827377741879),(1136,531476438915391510),(1137,118211795648564),(1138,53332488609824),(1139,9224241334949502181530),(1140,9408812373322977894598),(1141,69827377766455),(1142,1040455772025577638),(1143,130857387319462),(1144,47832447057940),(1145,140203706269907),(1146,869299194304897169),(1147,67624126308374),(1148,140204712845519),(1149,51682885394454),(1150,531458844581601302),(1151,47832917008437),(1152,22542136090629),(1153,4612208489316315996180),(1154,9408852906269715611798),(1155,572025879938170940),(1156,73751411787513494880026761),(1157,47834259308599),(1158,73752444949314405024301189),(1159,7969952822025367494789),(1160,68723168157725),(1161,76473265944738765915865238),(1162,1148557009576755388),(1163,819754096751468596),(1164,4095636601008770613294),(1165,30240126844950),(1166,1148557007965921461),(1167,559606929959856526646206447656),(1168,5172623584951930333818784113606856),(1169,8523368657784919367830),(1170,572025880072536158),(1171,46732935602212),(1172,572017632124526614),(1173,53332018757661),(1174,9076811514592278274183),(1175,131404458352765),(1176,1148557009576886460),(1177,9408852905719019782279),(1178,15033229408),(1179,69827377872958),(1180,117658147283078),(1181,12885426217),(1182,106115355779241),(1183,7822288786995836600404),(1184,30240126828564),(1185,30240126795781),(1186,8117540287063462060180),(1187,8523220012053610373207),(1188,105015239254048),(1189,15436775508),(1190,69827176415294),(1191,1148557008704037033),(1192,3320765255823988736044),(1193,9408965499556988379308),(1194,76472860093849492270399620),(1195,1139511872942481555),(1196,959370087072440467),(1197,869299194305118377),(1198,968384434159108228),(1199,1139548159443902652),(1200,1139548159443738805),(1201,29139809861637),(1202,5152358504997523792227912499404993),(1203,1013428127954018461),(1204,1103503968993730758),(1205,562979093835259945),(1206,47834460618772),(1207,110621398517237324282839118),(1208,15436791894),(1209,6375858196),(1210,9335025395928627650708),(1211,7969948313477736104068),(1212,122602056712224),(1213,572022027553513494),(1214,139102986543292),(1215,139101979771037),(1216,7969952819276588228755),(1217,571992890495336480),(1218,1144037465621381275),(1219,69822882502625414171771012),(1220,1071983718196240553),(1221,4280081520999218651209),(1222,16980017204),(1223,140200551833772),(1224,572022030372397118),(1225,63777626210742464689619076),(1226,9335052421375286984858),(1227,9335065933273479381197),(1228,522464290582978580),(1229,1148557008301629628),(1230,8523301086745796616327),(1231,1139548159779184797),(1232,138554438713541),(1233,6715272442052011352117),(1234,9224371956933029240979),(1235,1148524020133863584),(1236,4280059002999605207060),(1238,7932928714643804045462),(1239,869295894495019144),(1240,9076838529589616230472),(1241,454896551270359060),(1242,74357940935342691024519315),(1243,7969952819276588228756),(1244,972891882211803145),(1245,9408979023550479794357),(1246,571992890495352870),(1247,17531453724441157293981700),(1248,9002984002601856041053),(1249,69823350833184),(1250,1148557009711120606),(1251,8523538497),(1252,14905261979071758606377),(1253,139100905971886),(1254,522450545815232548),(1255,47834460635158),(1256,621515421257923492424256774349),(1257,531458844581601318),(1258,571992890495377446),(1259,139100905914525),(1260,4686035998008270356532),(1261,9408668240540165546134),(1262,9334881264245931221125),(1263,572010484829167686),(1264,69827377856604),(1265,76473634987712128990503090),(1266,127007486189734),(1267,1013416031379972253),(1269,8523620407),(1270,15973613741),(1271,138554438713548),(1272,140204578291884),(1273,562985691106377760),(1274,53332153049120),(1275,1035913683048079393),(1276,98966516178965),(1277,114905475416096),(1278,1067421839351775324),(1279,869298094524981415),(1280,414377898519330836),(1281,138554438451372),(1282,53330005270545),(1283,74357940935341591244529842),(1284,2576168112700423027951818965876768),(1285,10133700628),(1286,982960056644340609500383092757),(1287,4612235521359776161861),(1288,1148539965200146604),(1289,9002857885867559002276),(1290,968375087236694163),(1291,1071986468787331217),(1292,563000536660975669),(1293,563009333223923732),(1294,106115557138606),(1295,3579091728801565245449),(1296,563003285440069692),(1297,1013428127551528980),(1298,4280027468455894876180),(1299,382843355278901268),(1300,900805693085909013),(1301,9002839869819446468756),(1302,46732801359908),(1303,46732935602208),(1304,92368641007625),(1305,436895898602283028),(1306,105563586043937),(1307,30829305680793252013326340),(1308,7416410871727991275572),(1309,436900846605959197),(1310,69826371108911),(1311,1148552611127369911),(1312,522450546083667988),(1313,1139548157161939118),(1314,122602056810528),(1315,30239321489415),(1316,954873081829687305),(1317,9999482902),(1318,1148557009711120574),(1319,14228553845),(1320,4353823453049633685526),(1321,29139205685253),(1322,68725181423645),(1323,29139205799955),(1324,9076653869361651695667),(1325,75566940623001156706558099),(1326,8523260544995784310824),(1327,531460493849042982),(1328,9076811516241478590614),(1329,35738154770449),(1330,9298023790044271583285),(1331,5111771392894879038909064716451988),(1332,9002984003701568995476),(1333,68723839205405),(1334,69827377684545),(1335,15973589168),(1336,69825901289545),(1337,47830903455763),(1338,954848893044170884),(1339,30829932870091758138081284),(1340,29319956358351318570876972),(1341,571983915489803958286568579094),(1342,8301940162805795315797),(1343,14362534021),(1344,8523409190731657134287),(1345,1040455223679312073),(1346,9076770979995400183955),(1347,972895730301067411),(1348,1130522268155822230),(1349,109960826789897),(1350,9002857887516893552808),(1351,8301904129064263073949),(1352,38387490413869084560539692),(1353,69827377684535),(1354,1148524020201070752),(1355,7121271975400449482897),(1356,8302007727800557576352),(1357,9335065929974206242976),(1358,1013428677844263072),(1359,224853684822022),(1360,1144052858179518559),(1361,77077507372001861825790112),(1362,9335043399330276221076),(1363,1139516820946346144),(1364,8523251547150365376687),(1365,1148555909192319145),(1366,76472860098353096193310920),(1367,7121289990349184565393),(1368,69827377741886),(1369,69827377684542),(1370,9408708773487305965734),(1371,100065692762245),(1372,534852968530387162199607001220),(1373,1013420428889153623),(1374,15436677161),(1375,819750800968704151),(1376,9408879931166014644392),(1377,846777897163456533),(1378,562996688168656916),(1379,51682885672982),(1380,122604070346814),(1381,963870381587038228),(1382,130856984846512),(1383,869295895300382880),(1384,609122116668419431171762397271),(1385,8523224525002509566087),(1386,1148524020133961878),(1387,69827176357953),(1388,609140250887782074883392061588),(1389,1013431976244912329),(1390,9076626847213997645974),(1391,76473819184913246393303190),(1392,130855843790957),(1393,15436513332),(1394,968382234062151812),(1395,8523358268),(1396,8301827554674377588872),(1397,572025880072347710),(1398,68725987065885),(1399,119688268350334854356123680),(1400,1148553160883183793),(1401,73751264213560905136504964),(1402,1013428676904665224),(1403,1139534415213011092),(1404,139101174472878),(1405,1148553160883159219),(1406,8523409190730717003911),(1407,46732801212424),(1408,9298194926832661831741),(1409,522450545815232532),(1410,9408668240540568223894),(1411,69823350931488),(1412,4095636594410358423596),(1413,8302030245798761365556),(1414,140203572125872),(1415,77078356160941473930887350),(1416,47831507533831),(1417,8302034752697057943709),(1418,959367338091946117),(1419,1144031958868172860),(1420,17047289982),(1421,13423263798),(1422,14228717652),(1423,810733703222796349),(1424,2064501),(1425,1013431976714764495),(1426,1148541614803321039),(1427,900819985864597567),(1428,1148557008301646014),(1429,13423247412),(1430,16913072252),(1431,140203236155558),(1432,68723839262749),(1433,4686036009553142407215),(1434,5172633490890096238072543470485671),(1435,3726656680789526446100),(1436,1139516820879122592),(1437,68009752068149049088393352),(1438,423386197419933718),(1439,74356907868128918664118280),(1440,103908211294240),(1441,9002857885867424759941),(1442,1148555359436914878),(1443,1139548709937668268),(1444,1884201),(1445,218256749289476),(1446,69827377504285),(1447,64875347238962),(1448,3691249684),(1449,64079746868077093224218708),(1450,968374535534575763),(1451,74357129233564148096352388),(1452,53332488708128),(1453,46732935430173),(1454,490942942623146004),(1455,47832917008403),(1456,64875347238931),(1457,5704515603),(1458,53332421550112),(1459,53330676514871),(1460,97318054699140),(1461,572010485097603104),(1462,1148557008100319422),(1463,9002880406064719110308),(1464,47833453936695),(1465,30527775292244086690578438),(1466,3691249672),(1467,292758717542432797),(1468,8302034753247149416649),(1469,1004372544080232510),(1470,1139528367697477686),(1471,73752592536779443454517405),(1472,9408979025752925774012),(1473,9408812373322977894601),(1474,572025878662881333),(1475,16912810108),(1476,222653050953734),(1477,981897982156210240),(1478,454893802491289620),(1479,1144034165945630846),(1480,9076667383459068944534),(1481,117657878831238),(1482,69826908004411),(1483,1787969186388131844),(1484,218258762702880),(1485,40134926139414),(1486,7932996253789706584092),(1487,9371914363979785339006),(1488,563003285440167968),(1489,53331616145440),(1490,112163609419917),(1491,139103254085719),(1492,571992890025566240),(1493,8117535783463566090397),(1494,562985691106394148),(1495,563013731270271035),(1496,572024230804594735),(1497,572022030170726447),(1498,129756332163183),(1499,9999482888),(1500,1040453574143418569),(1501,9002880406064719110292),(1502,9076798001594171465878),(1503,1148539963723669685),(1504,9298127387684947132540),(1505,563013731270139949),(1506,6510329948),(1507,4686035998008270028829),(1508,572017629976780822),(1509,869298644079050780),(1510,1139516820879220884),(1511,140203236393136),(1512,127008761110703),(1513,1139516820879220900),(1514,307037240588845604124800106500),(1515,9335043411426850447508),(1517,14362001449),(1518,69825297129531),(1519,623980117149088090800767025180),(1520,140203236507838),(1521,134702322122836),(1522,1071983720075550921),(1523,1148544913740849353),(1524,905332389907144840),(1525,628938526951513701686440427536),(1526,53331213074449),(1527,4686022498754461556768),(1528,981902380337037398),(1529,108312969494662),(1530,40134926139412),(1531,68723839295520),(1532,19647332239752681201336342),(1533,1139541009128267908),(1534,119860593524836),(1535,1010194134484712849564615950368),(1536,1040449725718405270),(1537,292763115857379348),(1538,69827377766462),(1539,7932969250889076744342),(1540,76170185763930494244798588),(1541,65289853477490068022427795),(1542,9999671328),(1543,544759510679549845812714504325),(1544,9335065910730269368468),(1545,139102516584605),(1546,91812912341014),(1547,9002880402215824334996),(1548,9408979023552426246357),(1549,65289927250907729248911383),(1550,436899745617936407),(1551,47833655017479),(1552,572022031244599355),(1553,64874877435942),(1554,1837521980657090636),(1555,5111771402567281864138860839272596),(1556,1148557009711014095),(1557,810733704968315012),(1558,140204712566957),(1559,15436677288),(1560,4021840617514677665836),(1561,1139534415682314385),(1562,32988906012692),(1563,7969961829224622252167),(1564,9408947493957323702462),(1565,65289853509026811628535944),(1566,782403796863485137507091390469),(1567,9076798001594171441302),(1568,140203236393153),(1569,959372835784401053),(1570,1148557009174143191),(1571,454892702778163205),(1572,9408879931164470018088),(1573,572017630178107414),(1574,139102180974737),(1575,8523368657784785150088),(1576,27203708975718360921841673),(1577,12885499968),(1578,4612235521360380264517),(1579,8301940162808614215767),(1580,463906499438460975),(1581,1144052852139499615),(1582,8523364153085176357047),(1583,139102919237789),(1584,74357129233564152391712914),(1585,76170222544800060187263008),(1586,981897982156275909),(1587,9335065910730000933012),(1588,8523287566048020906046),(1589,522468140014272531),(1590,563003284902903825),(1591,12953534641),(1592,53332622778385),(1593,1148557006153965749),(1594,8154415732221310812292),(1595,8523395679381877997718),(1596,9297978721614351212598),(1597,959366236432547868),(1598,216057591799814),(1599,959376134184804486),(1600,968391031363379333),(1601,7969930301278451204229),(1602,562985690770808864),(1603,8523395679932774948887),(1604,972891882211819653),(1605,7969948317326429987014),(1606,71939609667245170526445737),(1607,65289669010057028514799751),(1608,10469826588),(1609,609136020865056176127402901638),(1610,382846104863416337),(1611,139101979844796),(1612,1148555360443285679),(1613,140204712829133),(1614,1013427027636887697),(1615,981902380201853007),(1616,64877025083411),(1617,833265443577184296),(1618,287231409070629630438961053716),(1619,68725181661213),(1620,292764215503224854),(1621,6789194547778630516869),(1622,1148557009576845505),(1623,12885745728),(1624,64875548565554),(1625,130305551278212),(1627,563017030878896181),(1628,828755251309903921),(1629,12684615745),(1630,1148547662855405744),(1631,35738154803217),(1632,66498890031623881197068435),(1633,1148538315999994054),(1634,55531511914501),(1635,900812294114836489),(1636,119859250946199),(1637,6510313559),(1638,436900846606229533),(1639,571992890830938144),(1640,8302021240249378316448),(1641,1035950524204638342),(1642,8301940153459946791004),(1643,10134659137),(1644,9335061429123893952540),(1645,140203236270257),(1646,454892702778294292),(1647,69827377766429),(1648,8302034753247216566432),(1649,122606351818844),(1650,53332153114679),(1651,51682885673015),(1652,47832446959624),(1653,9371702662907501707304),(1654,7859218307238809895077),(1655,51682885648406),(1656,869299194305093801),(1657,53332488675408),(1658,9408979012556504359093),(1659,8117540287062856695830),(1660,572025878461734974),(1661,9076770979996407218326),(1662,222656809050118),(1663,7859128219301800099880),(1664,77078245471472032650027189),(1665,8117540287063797563573),(1666,1148557007496159389),(1667,9335115454169695895584),(1668,963856087936049173),(1669,292182262348916477983153790980),(1670,631425893596514972658419826861),(1671,1144006670839177256),(1672,527425932573040667241065750621),(1673,65894316409824727669407808),(1674,1035925232349929606),(1675,569509848836932696514374058118),(1676,1139540463198052540),(1677,129757473218736),(1678,563003285842878496),(1680,68725651243059),(1681,139102986346669),(1682,1013431976446206112),(1683,1013431976379097248),(1684,34088551882774),(1685,9003002018649834406021),(1686,963869286773473301),(1687,73751743860435318383739014),(1688,29139205857302),(1689,53329870954518),(1690,53330676203540),(1691,140202632265903),(1692,53332488675357),(1693,68725987008541),(1694,1013431976714756297),(1695,30240126795805),(1696,8117540287063193264261),(1697,292768613348335620),(1698,1013431976714305681),(1699,1108012517094449353),(1700,140204511650014),(1701,140202833731774),(1702,382841706145816605),(1703,1139540462392582301),(1704,1139548158973976733),(1705,76472860093848946206097584),(1706,9335178535360133603501),(1707,105011279749170),(1709,454896551404675113),(1710,1139529467276009619),(1711,9335065929974743187604),(1712,53332488675393),(1713,64875347238965),(1714,9002984002601856114836),(1715,130855642439849),(1716,69826907660341),(1717,8523276341),(1719,9076798002144061571207),(1720,436884902143975441),(1721,138553901154377),(1722,1013430876934635615),(1723,1139541011276013700),(1724,26642407428),(1725,562982942461566996),(1726,1139528917520589001),(1727,1040401338749927479),(1728,1130525566757953671),(1729,35738289143837),(1730,68723839320093),(1731,5838708756),(1732,5704491030),(1733,1148541614467653792),(1734,4362584124),(1735,4362567735),(1736,563000534983155732),(1737,382828510462582801),(1738,9408852908468806017232),(1740,1071986467646464175),(1741,68725651185693),(1742,571992890830938160),(1743,76775497444674020832575662),(1744,140201759989950),(1745,864790093025173556),(1746,1071983719337238694),(1747,571992890495377430),(1748,213859374194732),(1749,74357239914028594649227399),(1750,62871706577752443885592712),(1751,7563957791726800871560),(1752,69825498619933),(1753,140201625723056),(1754,4990042282019735149658621567631494),(1755,4612208489316181753924),(1756,53330676531260),(1757,9076622340864584368191),(1758,9076798003793396162710),(1759,1013428676904648840),(1760,4899127313),(1761,7932955736241568268438),(1762,1013430876934512785),(1763,1148557007093506231),(1764,68723033800733),(1765,1148524020133961863),(1766,53330676514864),(1767,1148557008100139191),(1768,1144052856703123543),(1769,7416419872882549883013),(1770,563003284097843253),(1771,8744729585020032327878),(1772,1040455773166428295),(1773,3210111805282712813596),(1774,1040432680737775752),(1775,8523251547150365376678),(1776,1013431976714739913),(1777,72241804197143180798927044),(1778,1837528577726980174),(1779,140203236311206),(1780,8781690611767021191318),(1781,309514329740787404001386004512),(1782,563003284903239712),(1783,423386197889835030),(1784,51682885484599),(1785,1135024762365378625),(1786,3557007382),(1787,8523364137141049639047),(1788,64877494984786),(1789,127007486189744),(1790,1139540463332106397),(1791,563000534513369133),(1792,990910679572848773),(1793,17115859112718429925053224698771554308),(1794,1013427027637182621),(1795,77078097640791172657283238),(1796,252555787978608090124245843972),(1797,9076667379610442653865),(1798,563003286044024861),(1799,562985691240636452),(1800,74356059178275094559817878),(1801,17047027838),(1802,34088551882790),(1803,9039904516195933970589),(1804,6509740052),(1805,1139528367697362984),(1806,140204712976574),(1807,8523265057949247512745),(1808,1148557008704381135),(1809,604181237950603220591673122964),(1810,9076798001593970114583),(1811,15944260919304),(1812,869299194036617277),(1813,9261364524271848161428),(1814,139103322087600),(1815,1148557009710751933),(1816,1013430876934627488),(1817,139101979811997),(1818,30240126828573),(1819,572010485164728385),(1820,1013430876733251744),(1821,66498779337646440900370566),(1822,1148538315932745878),(1823,6510329936),(1824,47832447107091),(1825,563017029335531597),(1826,51682885427238),(1827,139102986346670),(1828,139652338819167),(1829,14362787959),(1830,85771571437601),(1831,1013431975707672733),(1832,1008885487811174433),(1833,1076479072627450006),(1834,19608202169634354490088709730781511684),(1835,8523726935),(1836,15089900570890291265540),(1837,30830486416546749686530052),(1838,1022438075987951764),(1839,864790087991476232),(1840,5839003656),(1841,15436529718),(1842,40134791921671),(1843,995412629462950021),(1844,2140029502323630850052),(1845,33551454981403057256972292),(1846,1148557005885464733),(1847,77077323039681759478710324),(1848,544759510679549845812714553484),(1849,66498963705999737574629509),(1850,454892702778335252),(1851,139104194502857),(1852,127004733988935),(1853,436891499951816733),(1854,4686036000755103023157),(1855,999917878961954963),(1856,8302030245798761267240),(1857,828759099802173573),(1858,46732935602205),(1859,17047535735),(1860,954848888547090453),(1861,116558701961237),(1862,123157382332449),(1863,1013431976714281105),(1864,5839003668),(1865,139650796011693),(1866,972894631259349128),(1867,47832312840221),(1868,9002857885317668872356),(1869,1783478785128718412),(1870,16912449639),(1871,9408965508355497320620),(1872,224855832305670),(1873,66498890031625530464845957),(1874,69826907922514),(1875,8523538514),(1876,255033179546553315131432206357),(1877,572010484829044791),(1879,29139004432392),(1880,423386197420032007),(1882,1342316552),(1883,4899110929),(1884,900799093062926353),(1885,4161200166),(1886,56629010030633),(1887,3691151377),(1888,16913318012),(1889,46732801130504),(1890,14647106630235101306898),(1891,122601385541654),(1892,69822679662614),(1893,4990042273254063605149242020479144),(1894,47832715681845),(1895,130304812507261),(1896,8523538487),(1898,531481384569946153),(1899,68009493737143884111847453),(1900,122604070346807),(1901,950363987329343654),(1902,27203708975707365268570116),(1903,8523358256),(1904,28715308994614063085436932),(1905,563013729055580196),(1906,572008833883758630),(1907,69827377504309),(1908,4021840609816753848364),(1910,180754056774254434498985984009),(1911,3136207726600731828256),(1912,58337718281404963626492030),(1913,2353007129840065493153653249900616),(1914,1148544913673625776),(1915,8523265057399156080809),(1916,869295344739205284),(1917,68725987065941),(1918,8744585452237622681766),(1919,4161200181),(1920,224855966539780),(1922,1135007170179334231),(1923,47832446869511),(1925,30829748429675369062522886),(1926,9999933472),(1927,1819524072808636460),(1928,563017029469773901),(1929,309517956776577237111638802478),(1930,1139540463197888669),(1932,33551012273072582468943916),(1933,53332152950839),(1934,240187571441019951737509085201),(1935,127007553093807),(1936,77078356093374280413667381),(1938,1148548760823390391),(1940,436896996301971476),(1942,7379454290852376666167),(1944,4612235521360380043309),(1945,8302030241949530955840),(1948,55617340012335922936791142),(1949,9335043399330276221096),(1950,436899746557763616),(1952,1148524020536574109),(1953,3763527634444456624148),(1954,436900846203625504),(1955,6510272597),(1958,1013428676904665284),(1960,74356059178275094828253334),(1962,292763115857453076),(1963,9408695262138332397718),(1964,9334903781686459678748),(1966,9408663734191759081622),(1967,1139532208471277596),(1968,10804707348),(1969,217707664891948),(1971,382836208453361669),(1972,14610114074992253001772),(1974,77078356151936474907369655),(1975,5132006769542672493382499042590760),(1976,9408979010350098153526),(1977,140204511649982),(1978,1148555358832697527),(1979,2662693),(1981,807160482324201356930176049158),(1983,563013732343971891),(1984,563009332753956893),(1985,981897982156128310),(1986,1135026966690889852),(1988,13960085615),(1989,1013416031178530973),(1990,1148524019999645856),(1992,981897982156111924),(1994,140202632208556),(1995,436900846203306001),(1996,1148557006153883817),(1997,981897982156013608),(1998,1139516820744904864),(1999,869298094457823392),(2000,9408979010356273127603),(2002,554006529867948068),(2003,1819489987679658030),(2004,6198808639032118452264),(2005,1008905279020638229),(2007,905324691513983121),(2008,562985691710447648),(2009,9999933505),(2011,35735470219272),(2013,15089819475856402325521),(2014,9334989356135016226985),(2016,837762450564874376),(2017,5838905373),(2018,27203708975713965157335084),(2019,14315123785353289572356),(2020,1148557005482746028),(2023,807167736801559840529993433094),(2025,9335047910077265846336),(2027,981897982155915292),(2028,106115691372716),(2030,1040432131384615062),(2031,8523287575947384266902),(2032,10847144917140509089798),(2034,571992889958408224),(2035,59848580340443732211957862),(2036,8523251547150365376681),(2038,4665511347147453021144332090482857),(2039,12886278208),(2042,4280135550448905371693),(2045,4686022498752313917487),(2046,4949452702198146668784348896051332),(2047,35736879530001),(2049,9372022476213258363054),(2050,5922750836580503042455890636734468),(2051,869299194305134752),(2052,869295344739156125),(2053,1144000075715485717),(2054,1008892084881104917),(2055,1062972121566273712),(2056,628947897897719350262158770324),(2058,46733606707253),(2059,69823362190029475353534614),(2060,569517103277397695814928760966),(2061,19647295310230786880356356),(2063,58337681405931764137042065),(2064,3320796782122099712006),(2068,30831113605845255811284996),(2069,55012803184930330922893340),(2070,6641476425017444270102),(2071,30829305680793252013350916),(2072,40136536670225),(2073,1013416031312748701),(2076,140204511649887),(2077,113812943798447),(2078,9076838540036319576233),(2080,534850852725456145193412255826),(2082,3136216737647807332357),(2088,68010047301640217305858224),(2089,68727664771132),(2091,37479061875055253954797596),(2093,9335178535359059706013),(2095,1148557009710866622),(2097,1139534415614607388),(2098,53329065574417),(2100,7084410015749225414812),(2101,140204712976577),(2103,1148557009107083447),(2104,69827377872990),(2107,13423149128),(2108,10469318684),(2109,15033172009),(2110,15033761888),(2111,1013429776953188485),(2114,2352982368923364421787225772146694),(2115,17046683689),(2116,4279883343371408932869),(2117,98967321616436),(2118,12080971828),(2122,756690505009790997),(2123,495231632795869496454073680009),(2124,981897982156275784),(2126,8486204891529061244949),(2127,702616523155873813),(2128,1035913683047981077),(2132,15436415016),(2133,1884328),(2134,126458870366249),(2135,1148557008704037036),(2137,1638568),(2138,139653413142654),(2139,1376329),(2144,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ae21d84731915 0x1f8a4f4c57f1a81 0x18244944bd9832a 0x24a62d18e448c13) (w 0x4102655c0791955 0x15643a288991d36 0x43402c8427003a 0x49c09684eb0206)) (q (w 0x14c4267896d07b6 0x1b34358850b09ca 0x2f52081c0b1117a 0x175c02184810aa2) (w 0x143c23085d911c2 0x36c05888bd099e 0x273c21288628087 0x133c7808e590256))) (q (q (w 0x167c2cc8bff0d9a 0x40c06d80cf0086 0x1ac405888bd099e 0x2c445e81810d9a) (w 0x108c4c587688087 0x39045af89cf0c0e 0x33e36684cf0226 0x26b2081c37113fd)) (q (w 0x169c3cd4113855e 0x6ae2c581aa8847 0x3432213c391169d 0x78c106450f86c2) (w 0x14c613d8c84841b 0x93e127847d0c8d 0x2e8223ec5a11665 0x1a0c6fc4607832e)))) (q (q (q (w 0x218e0be8b988ed3 0x14024b6c1090a21 0x1e464143ef87de 0x26b635a8f309317) (w 0x1ada4ffc4a50bb1 0x18f63dc84490c7a 0x232235bc1bf1ba5 0x1f044b747b98416)) (q (w 0x18042d08bef0f2e 0x157c2a986ed0d92 0x213c4ec80d3109e 0x21440c085a101a6) (w 0x78c1d588ee8f83 0x1fac58f8d8291df 0xc145684b5f907a 0x1b940f188ef1b46))) (q (q (w 0x2102477c0d3109e 0x210c0aa8e390c5a 0x368c42388210162 0x194c4f7415591de) (w 0x554092857b1616 0x211c058884301a6 0x2caa0aac8510f82 0x3f7a3e0c9890812)) (q (w 0x3a0c41f811d0826 0x78c182829b142a 0x24dc4c6884e91df 0x20f43e08649070a) (w 0x21440aa884511de 0x1f062ad85ce82ab 0x3ce20aac1552119 0x5543918601165e))))) (q (q (q (q (w 0x16465c48ef83c6 0xdcc0bf8e5f076a 0xadc55a8fe9107a 0x18642e386b7107e) (w 0x55447780fd1656 0x49465e45c783c6 0x2c7c0ee461982ba 0x92c12482470c32)) (q (w 0x16411981f5042e 0x213c00c8bf71cbe 0x211441e817f096a 0x23be02d87448d6f) (w 0xa3c1da87cf1ec6 0x397c00c86b704ea 0x46c05c80c102fe 0x20f40f1815501fa))) (q (q (w 0x2b411985c7060a 0x27401c8750851f 0x32430c812f02d6 0x49c1258249048e) (w 0x9d410b8b5f0032 0x42409583b500b2 0x213c20e81f5108a 0x20f40bf8373096a)) (q (w 0xe420487308073 0x2b415b828f1eae 0x171c18281e302aa 0x5542068de68073) (w 0x1e47e0409d83c6 0xe404e883f037e 0x211201cc1e30456 0x165c28d83f70a22)))) (q (q (q (w 0x3f45558e9f1312 0x263c0f185b11eae 0x55432881550072 0x1d3a01cd08b1656) (w 0x212204ec23113e2 0x3a8201ccae30072 0x127c096812b020a 0x2d945b184490f36)) (q (w 0x3582097cba30842 0x1c442ed41558ab6 0xa3e2b1833d0493 0x1c1a1ffc01907fd) (w 0x10862af85d308c6 0x19f408486f307fd 0x4ba1ffc5a30302 0x12d4420812f8302))) (q (q (w 0x1c2c49e8e2888c7 0xe6c7ba86eb0dfe 0x16c61bd87488a37 0x379a2e3c1d31251) (w 0x179c2e94619839a 0x167c08785110902 0x20442780391076 0x3f822f3c8470a16)) (q (w 0x10843cb876b07fe 0x144c022868309aa 0x1b3c59e8df10a22 0x179c356908d03ea) (w 0xe441d8847021e 0x168c2858081109e 0x64414744d5908e 0x238c23188428bcf)))))) (q (q (q (q (q (w 0x118e42384d5108a 0x210c2318efb109d 0x1354422884711c6 0x11247dd87728d6f) (w 0x1e742ce812f020e 0x3a341c18ba10906 0x210c527884f0ab6 0xe441d88e308c6)) (q (w 0x1adc26a8845108e 0x135614d8bce88c7 0x206235bced11089 0x41c01e47118072) (w 0x14fc842403d9b1e 0xb8409186890216 0x207c12f8983137a 0x1b3c1bf8b611612))) (q (q (w 0x155c48c453f891a 0x88e1118baf0aca 0x2104170852d190d 0x88c584853f04be) (w 0xec446188dd091a 0x21144718843126e 0x213c35686ed1afe 0x20ec367837f131a)) (q (w 0x180401c883d08c6 0x9d43ff422395c6 0x194429e87110ce2 0x2b8c1118851088e) (w 0x2122111c463107a 0x51c0b5453d8d5e 0xfdc18b870f012a 0x18dc0ba8d8716e2)))) (q (q (q (w 0x1ce433786eb06e6 0x17043f58af10e66 0x494585857f0cae 0x14f423182230a9e) (w 0x51e01c883b021e 0x21040b981a12059 0x12dc2e08b790bde 0x2b8a18bc4630446)) (q (w 0x37842dd8f9108a2 0x118c0a383171656 0xe441d8845021e 0x21444718081109e) (w 0x2c9473740818446 0x4542978de10db6 0x2b3408a414788c6 0x170439c8397052a))) (q (q (w 0x1b740a38b0b0cae 0x88c040868d0d36 0x2b8a040c85108c6 0x2c442285bf09f6) (w 0x1d9c41084631086 0x1ada040c8510102 0xe448b411591c6 0xe451c41478102)) (q (w 0x88e59585970102 0x2cac0a38d3d1089 0x27820a3c4630446 0xe4449b8649034e) (w 0xe441d84b5109e 0x51c092854f0102 0xf840eb8918824b 0x16dc2d784e907ba))))) (q (q (q (q (w 0x1ca4393825f0d12 0x23dc3a08b61169e 0x20ec08383910d9e 0x51c2a780810072) (w 0x293c42181251082 0xe441d8081022a 0x1b0c5468c6e8073 0x3c62040c29b06ba)) (q (w 0x1bd423085d9046e 0x2c1c2d28bb31322 0x4561c28187076a 0xe2092c17d0fb5) (w 0x34244034147943a 0x216c1948363034f 0x38ac6a841d7804a 0x194c45742238d82))) (q (q (w 0x52a18bc61d0ce2 0x131462043dd9f3a 0x118e2628fec87c3 0x12d62b8858117e1) (w 0x75c274c35d0071 0x13ee2328a0e83af 0xd3c01c8d2d1af5 0x2fc229ec329143a)) (q (w 0x302229fc5bb0b82 0x1b1450e8c1712b2 0x10bc0024557860e 0x3e43df8c7f086a) (w 0x37740ef865500f2 0x2cb414d899d0aae 0x18418386c51d82 0x16960758c08800b)))) (q (q (q (w 0x2264035818116e9 0x1c3e08086d88d6f 0x42388c17516e9 0x3342398c92d1b56) (w 0x1574453474f8a52 0xe9603083a48ecf 0x110218fc31f0461 0xe34817476b98ba)) (q (w 0x1fae2bd83ee8f9f 0x19ea1b7c36f0071 0x136c68942ab8556 0x229a33dc5030a02) (w 0xf4240cc8b30086 0x1aea40fc35d0102 0x243235dc55b198a 0x374481482181de))) (q (q (w 0xefc343483b8d7e 0x81615e8204877f 0xaf641481b51b91 0x3b2a133c26703e5) (w 0x19aa343c39b059a 0x257241ec6732006 0x20fe37e85c3134a 0xd22420c1071c31)) (q (w 0xb9c172831104ba 0x8c2fe87b68693 0x8e4a08a1b09de 0x1ede15186cf1ca9) (w 0x210e36f85c31b79 0x2d6a422c57b1289 0xfa467b484782ea 0x42c77048498af6))))))) (q (q (q (q (q (q (w 0x134c268801d08be 0x28ec09385db025a 0x157406b8a331256 0x120c2ed44d3831a) (w 0x21464728b36909f 0x8c41cb89f1064d 0xd0c2b18d209187 0xffc72d45ab8b56)) (q (w 0x17642308481007e 0x1b342d18d1d0cfa 0x12060c080190256 0x156c0b783831949) (w 0x238e0c086b301ba 0x23962248e9b1f2d 0xe2481c3010071 0x12421e490d9f86))) (q (q (w 0x9c222405580aa 0xfb429684bb0fd6 0x245e2048c888fd7 0x191a494c3050419) (w 0x346c4c5892d9956 0x131401283050536 0x25162df8f94927b 0x301c17a81031c21)) (q (w 0x191a081cfd90dce 0x20d42ca498388f2 0x12822cac5bd1016 0x2322250c4050b7a) (w 0x245c855498b8686 0x14b449e84c50a5a 0x11542028594931b 0x27e474445958896)))) (q (q (q (w 0xa541d349918072 0x22841a189b2933b 0x264405887f51056 0x29543fb43438576) (w 0x52a1a1c343113a 0xc14001c3550006 0x24a480c4355931a 0xfac225800900f2)) (q (w 0xd544f3834287d7 0x263440c84c507d6 0x19143ec4355804a 0x269605881091056) (w 0x20b43fb8d930fb5 0x26ce0d089a5113a 0xc0440889e702e6 0x13141f583550072))) (q (q (w 0x114420d4355931a 0x2b6c2bd8ea30b96 0x112c22783550a5e 0xd564c68009098a) (w 0xe6c09d8d4b0019 0x14040138dbe87d7 0x14bc006856f137b 0x101c7a64a0f87da)) (q (w 0xef41e28d169467 0x12642f88a7f0ce2 0x24f400484c519a6 0x14bc1f68a0f1466) (w 0x24f6262852f1912 0x283e2f885410be5 0x26ce0b9819f1365 0x1dc05482711599))))) (q (q (q (q (w 0x2426281a1053e 0x22d405888a88153 0x28e662b89a49467 0x20440338aff0071) (w 0x5f444e89b3105a 0xa6c4968d1a949f 0x1f6a496c025060a 0x28cc0548a39149e)) (q (w 0xd541f5893d125a 0x2c43fa40a9931a 0x361c44e43558fee 0xfae01c899114aa) (w 0x28e414d8ed71139 0xfac40881a11366 0x9440c8a3306aa 0x17bc2cb875a87d7))) (q (q (w 0x1f6c14f8cd50a9e 0x28cc0ac84c5149e 0x67c81980251032 0xa7c55d415987d6) (w 0xfac8198159134a 0x2c445241599466 0x4ec6a5875b97e2 0x24320acc1590736)) (q (w 0x10f403e81a11546 0xf841e983d508c6 0x352c00880131fae 0x118e262839b0276) (w 0xf5421e80591101 0x440098fd707a6 0x24362978e05098a 0x592496c8110071)))) (q (q (q (w 0x17c424e84971342 0x59629784c5004a 0xc0415786c515e5 0x42432287e8892f) (w 0x24f606a87cb8f96 0x26364f786532155 0x3c3424b8e970071 0x38140d081730f96)) (q (w 0xadc17980c6892f 0x114c77e81410792 0x1cc60b822b049a 0x13e422180330c8e) (w 0x378c24c8de109e2 0x346c81d8dfb093a 0x125c182829b159a 0x14bc70284c5004a))) (q (q (w 0x5644868165121a 0x19840f18ef88067 0x346c32382290496 0x506012829b159a) (w 0x5960f6860d1571 0x1a440078b6f1ff9 0x1b94221861700fa 0x3f449e812683db)) (q (w 0x296c6df84fd018e 0x116403e8039056e 0x7b4206860b1c76 0x3814323824b049a) (w 0x1524507817309b6 0x5943728de10a96 0x11540a0802513de 0x1314297856f1b8a)))))) (q (q (q (q (q (w 0xf0c4738c6e80fb 0x3814231807d1a36 0x1524262852f141e 0x1f62b78de10a96) (w 0x19842ff82290c8d 0x131401289ef00fa 0x11542978e0508c6 0x52a019c1590066)) (q (w 0x1f622a813b0282 0x131414d83171159 0x31e01284c5131a 0x2fc20a0c39b1a95) (w 0x2a4019807d018e 0x2b941ea843a8067 0x10ea03ec11d0236 0xea4008801307a6))) (q (q (w 0x14b41b6807d005a 0xb41d440c78dce 0x1b9c296811b150e 0xcc26280c6805b) (w 0xf1433740338152 0x198423984750be6 0x370c17c81e700aa 0x24cc373844b098a)) (q (w 0x14b461b86a9023a 0x31bc3218d9e80ab 0x31e1ca8fd90732 0x131408e893300aa) (w 0x112c06340558896 0x34543068a6e818f 0x24140638dc3150e 0x46c26284e10a5a)))) (q (q (q (w 0x180402a844d056e 0x241406382f9060a 0x113415b811b09c2 0x14b4262860100aa) (w 0x267408141598dce 0x2e72081c02513ce 0x2a1c4c585f3033e 0x17fc226863708f2)) (q (w 0x9402a88cb119a 0xe4296844b098a 0x40c180899d128a 0xf4c0248dc280ab) (w 0x5c46278a870d52 0x3f6402a84091246 0x12629684c5133a 0x12408e811b0899))) (q (q (w 0x14bc422404982b2 0x22bc05888a280ab 0x26cc72783ea8207 0xf844ce85cb1dee) (w 0xadc05c80550206 0x17ba0acc44f0896 0x172c29784731366 0xf8457e8929087e)) (q (w 0x596227844b098a 0x594081852f1875 0x5642268053008e 0x372c0904159898a) (w 0x15405c8c2b0b96 0x113c2258e0515b6 0x7b65df803882cb 0x269441686450fb5))))) (q (q (q (q (w 0xc5e14f8b3a85f3 0xc5c17c8305135d 0x1314028804d008e 0x269c1f5431781fa) (w 0xd0c01c43eba066 0xbe40d081571022 0x28ca0abc0251032 0xf240bb83291192)) (q (w 0x18dc6eb8fd90bbe 0xa6c1f58d1b133a 0x30405c8157060a 0x180418b844d0836) (w 0x3f422584c502b2 0x55e01281651032 0x2b344ce89db0cc1 0xc1414d89870f4a))) (q (q (w 0x188445641598896 0x5640014165905a 0x9ac51f400382ae 0x11447ab86db03e2) (w 0x12bc15b84dd02b2 0x172c1cd8ad501ea 0xc7028adb00aa 0x112c227804902ae)) (q (w 0x4aa001c0a90066 0x41da019c8291516 0x112c2f785cb134e 0x1262bd84bf089e) (w 0x2a610681e3212d 0xcc182829b202e 0x1240b981a10212 0x126001889108ae)))) (q (q (q (w 0x5cc0198305202d 0x55e44881090342 0x55c182829b0151 0x68408484570066) (w 0x3f62019c89102e6 0x78c1e78ef9048e 0x2a6182829b1f3e 0xdcc1cd8aeb1135)) (q (w 0x122458441578d9a 0x2ccc47d851112d6 0x4242da86f51cae 0x20a4300889b0d9a) (w 0x224440880390152 0xc01980251132 0x4ec6a590988067 0x395c30185108153))) (q (q (w 0xcc44b81090b6a 0x22640ab80a91136 0xc0248891004a 0x11dc3a790988067) (w 0xaf2024c529153a 0x225409e822b1dee 0x1a3c34a80390a9a 0x39fc3d78d2b0442)) (q (w 0x130484c8c930b72 0x1cc43f980251132 0x4f626c85290dce 0x19bc01c86371315) (w 0x226c617829b162a 0x20d43d7827d0932 0x12dc2de8a811cfe 0x9444c8731027a)))))))) (q (q (q (q (q (q (q (w 0x1fcc26c85290dce 0x262a09ec049033e 0xdc401c866115c2 0x112c06383c90da2) (w 0x1fa063c29b060a 0xa6c06383f303c6 0x340a03fc6e7060a 0xe41108c0715ca)) (q (w 0x1fc5588373057a 0x22542cb85bf1136 0x4f425f857b0bd2 0x1240cf81a10fe6) (w 0x2264019852909b2 0x14e2019c0250006 0x134461840498ace 0x6d427584ef09f6))) (q (q (w 0x286c8298a01047e 0x226a03fc6ad0dda 0x17bc2a7807f0282 0x226423f84b70b7a) (w 0x223c0588891004a 0xc40880390066 0x16fc72780a8818f 0x1f5a054c19f0736)) (q (w 0x2c4c265813d9d72 0x67c0a0ce4f2132 0x3b3c1e641579052 0x4f414f8159942e) (w 0x55c2cb90710c92 0x5020abc829033e 0x55c1b988dd0b2e 0x31c054889b0d92)))) (q (q (q (w 0x2044414803901ba 0x9444c819f2066 0xcc44780b11122 0x12444a40a98006) (w 0x2a43f980251132 0xce0018033111e 0xe2024c5a911b9 0x18bc44d40a99886)) (q (w 0x290c01c40c78736 0x19041b08d068283 0x6042d480c71132 0x31e7ec839b1136) (w 0x22520abc5cf1125 0x226c70e88970c3a 0x55e44980c702ae 0xc1414d83f11671))) (q (q (w 0x60409380fd20ee 0x158479d4221818e 0xbc60742478602 0x88c37d86f91966) (w 0x1fcc6a88d4f06c6 0x32406e80d5111e 0x153c12380390442 0x256a017c89302ae)) (q (w 0x169c7cb4157860a 0x8860958d790f36 0x224c06381572165 0x4f609e882884fb) (w 0x126c4148a0b0f49 0x22642b187f3069e 0x224c3eb8195005e 0xac01a8212857b))))) (q (q (q (q (w 0x140c283853515ca 0x17543d280911db6 0x882015c289060a 0x1f5c2a9855f032a) (w 0xac4148a8b01b2 0x153c06382bd0192 0x9f41a7855b111e 0xbc44c85630fe6)) (q (w 0x4024859402b9126 0x158c3f9802b0336 0xcc01788991126 0xd611e82be8057) (w 0x5da110c3411192 0x173c2eb889b0b2e 0x175a0bbc1810452 0x1d3425384ab184a))) (q (q (w 0x33409581050bb6 0x23d43eb813d1516 0x8a60c08829018e 0x5dc09e834f11e9) (w 0x364114413d818e 0x224c0bb813d069e 0x146a09ec02b0066 0x5de18289a719c6)) (q (w 0x4f40bb85cf1135 0x1ab401585ab0fe6 0xcc449802f1132 0x4f61ad8cf08057) (w 0x1f0444d86e10d0d 0x310c1ad888f027a 0xabc1808893018e 0x4f65228bbe818f)))) (q (q (q (w 0x158c09e8cdf1135 0xe406387f3031a 0x224c01788990056 0x2cc677402b8066) (w 0x4240c08481024e 0x2e42059c5a9005f 0x1ec408d8ab106e6 0x25c41588db05aa)) (q (w 0x1b9c1ad82af0602 0x16a40598c43113a 0x30dc63d85028167 0x31e36284d90a56) (w 0x140c1208e0107ad 0x48480841778d8a 0x8a6362869b09ba 0x10e467681db135d))) (q (q (w 0x28740bb82291a22 0x31ec51582d705b2 0x31c36282af0602 0x71a0bbc54f0ac6) (w 0x79c17a8047135e 0xb5c16c8fd9143a 0x1b1415783011456 0x29cc24041e78012)) (q (w 0x79c06481090302 0x1fd406387f702ee 0x153c2ad85630166 0x1c8c01c802b0b9e) (w 0x20640028b868167 0x28ec45340059166 0xabc16a8e0b0aae 0x2e1c18080050dce)))))) (q (q (q (q (q (w 0x6f45ef40c7831a 0x1efc5e080e71c22 0x20dc16a8e0b11b6 0x31c4008bcb012e) (w 0x1428586e718b6 0xabc18082df0166 0x1fd2059c7230072 0x4302063c55b0ac6)) (q (w 0x2cc180907d1c3e 0x3452059c0390066 0x5de1e48cf119b6 0x79e0d284c90ce1) (w 0xd6c50e83c30cb2 0x2a546e58ab502ee 0xabc18088bf0736 0xc040f38a948453))) (q (q (w 0x9ac1a68c6f06b6 0x2aa40ed90b5143a 0xabc1808a1d1fb2 0x34e445a41e786b2) (w 0x200c28485630dce 0xd640f38ab511a6 0x8a4157830106b6 0xc047788e1283cf)) (q (w 0x1dfc1128e128453 0x5dc55a42298452 0x79c114839b1b96 0xc0401580330166) (w 0x3132059c039055e 0x5440e381a50992 0x2f3440f82471686 0x1b0c2b0835d17a6)))) (q (q (q (w 0xe418082af0166 0x692059c02b0066 0x2a9c33981518992 0x145c2c5839518de) (w 0x2f120bbcfd90c82 0x8a645581e79c92 0x8a41d4852b0a45 0xe9c030817705da)) (q (w 0x145c2a7839518de 0x1c6437c86a10d2e 0x403a0bbcfd90c82 0x149a13ec5c90966) (w 0x79c5d342bd8752 0x79e17682bd0452 0x1c9c41c86450fc9 0x3a1c0f882fb01fa))) (q (q (w 0x343378dfb0c92 0x9440e480090ea6 0x79c5538a9702a6 0x1be40bb859104fa) (w 0x1a5c35086a30dd6 0xe9c1cc83730e32 0x145c2a7839518de 0x28020bbcfd90c82)) (q (w 0x227c0da82bb1f56 0x22a20f3c82f116e 0x214446342298b9e 0x8a406e81810b9e) (w 0x153c01981e783ce 0xcc0bb86c10166 0x145c01580b30576 0x6920bbcfd90c82))))) (q (q (q (q (w 0x78c21988ed1bfa 0x3ef441e84c9041a 0x19040bb83051672 0xac0198fd918de) (w 0xe6457c8399072a 0x5dc0ab90aa82ef 0x8a6230856c841b 0x184213ecba71155)) (q (w 0x102428b85470cca 0x1af40d28121029a 0x1fc415a88e70182 0xf2414f829518de) (w 0x149a090c6e5154e 0x102430b82ef130a 0x151c3498d470296 0x34c372815706a2))) (q (q (w 0x79a090c1210576 0x4fa0a6c54f02ae 0x1514600858b0182 0x239c090814b029a) (w 0x48615d80d302ae 0x15e4128800d0391 0x19cc26481a502a6 0x37ec320899d0a2e)) (q (w 0x48463790070462 0x1d72090c1570576 0x153c0b9867313f6 0x31bc8038641133a) (w 0x1be45a383511a8e 0x484347869f0df6 0x2cc019820d0dca 0x262090c02b02ee)))) (q (q (q (w 0x19c417f804d0992 0x7a46fd86a704e6 0x42ac3728bd10caa 0xac0ab81210512) (w 0x10240a5409982ee 0x19540f480d301f2 0x48657c82bb2156 0xaa09fc3a51159)) (q (w 0x48605980990242 0x2ce40ed8faf0349 0xd8c57c8121060a 0xae01580330132) (w 0xde204cc32b0e39 0x4a090cfe51f4e 0x1a1465b414d89c6 0x55e19d877682a7))) (q (q (w 0x1fda0bbc1530585 0x143a0d2c7f50126 0x25c01c41e78736 0x34ac2a08752812f) (w 0x34c44841e99912 0x103c07c420d9132 0x3b45a942738ca6 0x1f449142bd8fea)) (q (w 0xb562c2856880fb 0xa3a176c1071b81 0x934323428f855a 0xacc07582da849b) (w 0x1dc03887c485df 0x1de2cc813480e3 0x4d60068e6707dd 0x1442180c3751f61))))))) (q (q (q (q (q (q (w 0x31da08cc11907fa 0x369c4ea80fd039a 0xb9415582e0862f 0x38c1a0809e8557) (w 0x136c103409f81a2 0xd0e83f8c88840f 0xd364128fa9106d 0xd46437833d0fed)) (q (w 0xd76436809310dd 0x1e4a1b0ce250255 0x5360a683718022 0x37d21bcc181145d) (w 0x29240954395820e 0xe9638f889c8733 0x35ea1f5d0290a25 0x3fd438443ef866e))) (q (q (w 0x1dc21f8c6b90682 0xa8c4b58d7b141a 0x10ce2bf85f487e7 0x16c221cc4cf1b6d) (w 0x5fc412444f86ea 0x11ce2dc8f9a88c7 0x5fc41780251049 0x14ec4af44978302)) (q (w 0x12761ad80388937 0x2712257c5c31f35 0x1b7c2e288e90932 0x1264717849a8933) (w 0x18441686df09b2 0x158c19c44998dee 0x13dc39b4339906e 0x1cdc27b80388983)))) (q (q (q (w 0x1346367868f0d8a 0x17da271c5ab106d 0x47c15986ab0c16 0x309c28185430e66) (w 0x1344271803919fe 0x12640a282df0b9a 0x148407e851d1ade 0x126419c84d90dbe)) (q (w 0x34ec41643399072 0x20e424c88370672 0xce4269882a8673 0x134684a8b508673) (w 0x134c4168d3b0cb5 0x49c628812a89c7 0x176c24181070b3a 0x63473d856315da))) (q (q (w 0x1e6c2a78b5889e3 0x32c01c849f123a 0x2e8c0938df50256 0x39ec2788837020e) (w 0x138c2958829031a 0x20e419c84d31056 0x163447c8f9a8673 0x341470d891d18be)) (q (w 0x13c61b98d6289c7 0x16342bc8f9b20be 0x138c01c8e1b0dbe 0x1cb2271cd050d9e) (w 0x23e4320863f095e 0x1b7c1b184e30a2e 0x42a2271cd051c36 0x1e6a27bc6fd1a92))))) (q (q (q (q (w 0x2d8c2d3877311de 0x5bc5d0812f16ca 0x2ef466344f98302 0x57c4158cc90336) (w 0x6406484f902ba 0x41c0c0812b024e 0x8ac36f84e3106e 0x28441af808b08ba)) (q (w 0x284414a8db289f7 0x57430f815a8a1f 0x1f320aec0fd1992 0x3f40ae808717da) (w 0x143c414822d0a4e 0x13ec7cd865711e6 0xd7c11586df09ee 0x57650882950fd2))) (q (q (w 0x1ccc33786eb13f9 0x8b43288c2e845b 0x1b7c41b86ad01ca 0x2b0485540e58a9e) (w 0xa5427180e509ef 0x6427c40e59422 0x604083812b0706 0x1fa4072815c89f3)) (q (w 0x66c14f8dac81cb 0x20a429589b682bb 0x324251815d1462 0x20ac02c81270bb2) (w 0x60408384f90256 0x165c2e285c31f36 0x1fa4271883701ca 0x16242958cc081cb)))) (q (q (q (w 0xd6c39080388337 0xce4072435b8652 0x3cb40ec40e59072 0x107424041d99052) (w 0x1a0c1c6842103b2 0x1dc2888b3d05ca 0x5b447d8eb10a26 0x1ab436785a3022e)) (q (w 0x3bca0ecc4e3106e 0x133c78887070bf2 0x1a1434582e689c7 0x33c4e7802109c6) (w 0x1b3c2ad84390ba2 0x76441640cf8d5a 0x20e419c87e901ca 0x7666bc8a5681cb))) (q (q (w 0xce641182cd185d 0x126c31f84af1c35 0x126e37b8e2f0a2e 0x153c3708dc71b9e) (w 0x1bcc084848089c7 0x20dc20e802e8903 0x168c411833909c6 0x66c42183a889f7)) (q (w 0x35043d5811b150e 0x143e26c852b186e 0x1fa441584fb105a 0x138c41b85630ab6) (w 0xce6411854f0672 0x20ac271c8e30165 0x13ee20e88230a1e 0x16242bb8b831f35)))))) (q (q (q (q (q (w 0x20ac287c4d90a56 0x208c20e84fb09c6 0x1f341af88f489c7 0x175c25685971f2a) (w 0xce41cd81810bb6 0x12b627188291046 0x373c2cb84970bad 0xce441184ad106e)) (q (w 0x161c51d882a892f 0x170c7cd849b02f6 0x1b846e38dcf0b2e 0x12b684a81268937) (w 0x16ac01c817b0279 0x1fa424d88370fd2 0x4f619c8823092e 0x20b224bcb430071))) (q (q (w 0x39419c813d1996 0x36409440e59072 0x1704740413d80ca 0x1dd219cc5f10be6) (w 0x165c4b6449b9712 0x3e6c2dd85ec89c7 0x11dc19c84b71d02 0xce6297833889f7)) (q (w 0x20ac0588d8b1059 0x208a19cc4c50672 0x5cc20e803309a2 0x20e48598339033e) (w 0x3a02268c0e5105e 0x16fc36f8d3d0b2a 0x92c56180388a37 0xeec33788ff16a2)))) (q (q (q (w 0xdcc1cb83bd0772 0x5cc2628d4b0cae 0x16ec4248f9a8773 0x20b41dc8e811bc2) (w 0x20ac29784990a36 0x5cc0cf810709a2 0x107401988230672 0x20e4072882f2166)) (q (w 0x29f4549865a81cb 0xc41180e5105a 0x2ac441b4339883a 0x17cc7b783b98b2e) (w 0x131429683910be2 0xc41180e50672 0xee456d43bd883a 0x20ac072839106ca))) (q (q (w 0xc4118107095a 0xef40b9819f083a 0xee42398de08773 0x41c256882b1d02) (w 0x208c1de8173033e 0xee619c841d0006 0x1284098809502d5 0x192432686390c76)) (q (w 0x20cc41b893713c2 0x20ac5dc857d1062 0x3942628391095a 0x11fc20e80031046) (w 0x202c2a781730b7a 0x67c3f4852501fa 0xce429683b9153a 0x2564f588228007))))) (q (q (q (q (w 0x24ac2ae8f3d0f39 0x1f2098c7e9212a 0x208c25190ab122e 0xc41789eb0bca) (w 0x20ac29584d901ca 0x20b4017865a80fb 0x20bc2d4841d00fa 0x246203ec0e50006)) (q (w 0x1bb4101847d1e22 0x20dc0b484890c06 0x20b470d88e113be 0x39427285a90d92) (w 0x18146d2883282d7 0x1f9c77281cd0c92 0x20dc01588230722 0x16a403e816b0f82))) (q (q (w 0xc417841d0e46 0x2a0c1a1400381ca 0x1b242d4811480fb 0x5ae3dc8f0e822b) (w 0x12ba098c6b10261 0x1b7c47c8c191936 0xbe2d1802e8673 0xf21a1c9670071)) (q (w 0x3c401c403d86fa 0xee6058882c81e3 0x3e6c1dec4bf132d 0x1cd2239c5bf11f2) (w 0x27fa24cc6591b32 0x170c49044ad8b3e 0xacc01c44af88aa 0x13462a985d68567)))) (q (q (q (w 0x20942df8e911059 0x146e39180e50bd2 0x4ac2dc81091059 0x1f345188f9b02fa) (w 0x14e66e284770bda 0x388406981ef1239 0x300a069ced11152 0x3e920f7c18b01aa)) (q (w 0x82c1db8cb7046a 0x49a105c3330d66 0x6f401c4543946a 0xb6616c8038837b) (w 0xe22a2c8d90071 0xd6401c42d785ae 0xb6e16d803886b3 0x3d2169c2d30071))) (q (q (w 0x3b401c40f58576 0x39e073803881db 0xe2075c0eb0071 0x1b0c01c40f381e6) (w 0x155e36280388a9b 0xe2183c3070071 0x242401c41c18382 0xc0e18180388ac3)) (q (w 0xe2157c2af0071 0xaec18542b18562 0xc2615d83088617 0x72a0e4c2bb0391) (w 0xda401c41cb8576 0xd9e1b3803886d3 0xe22b4ca130071 0xd4c01c456d93ba))))))))) (q (q (q (q (q (q (q (q (w 0x161e567803886a7 0xe22c8ca2b0071 0x272c01c459594ce 0x16c656e80388b33) (w 0xe20d4c1a90071 0x2e4401c45cb97c6 0x177e5e680388bab 0xe22f6c81b0071)) (q (w 0x1e8c01c45f9985a 0x180e5dd80388bff 0xe207dc0fb0071 0x243c01c46059816) (w 0x183648e80388c17 0xe230fc8550071 0x26ec01c462f98f6 0x191e65180388c73))) (q (q (w 0xe2330ca950071 0x2eac01c466598e6 0x1a2e69780388d0f 0xe2349c9610071) (w 0x348c01c46959902 0x1af671d80388d37 0xe2361cc5f0071 0x31fc01c46c59826)) (q (w 0x1c7674c80388deb 0xe23c9cadf0071 0x319c01c47a3933e 0x1eae80880388f4b) (w 0xe23dccfa10071 0xaec4fc46d18da2 0x1f2e7ee80388f83 0xe23f3cf8d0071)))) (q (q (q (w 0x3e2c01c47f19f3a 0x204655280389017 0xe240dcf990071 0x304401c481fa056) (w 0x20f64ab8038906b 0x23a38ac7150071 0xaec834408f8576 0x21266788038908b)) (q (w 0xe2112c2250071 0x1cec01c45558aaa 0x8be11780388e77 0xe2428ce470071) (w 0xaec6154855982e 0x906120803891b3 0xe246dcd030071 0x2bcc01c48e19a02))) (q (q (w 0x296052803891cf 0xe2474c9590071 0x2b6401c48ed99ea 0x1426284803891df) (w 0xe2089c1130071 0x1401c41ab8356 0xbbe1778038800b 0xe22d2c5a50071)) (q (w 0x20401c42bd857a 0x91e12380388103 0xe2106c2bb0419 0x2dfc01c42bb87ba) (w 0xf944cc8c468073 0x7400d8a2487bb 0x5d406b8aca803b 0xd54012889d07cb))))) (q (q (q (q (w 0x35ac5be49058b0a 0xe5c1e64909804a 0x75c0a583250536 0xaec48289091466) (w 0x67c1f283548577 0xaee44e80250576 0x241645686270065 0x67c1aa889d07ca)) (q (w 0xa6475f87da87cb 0x3741948d57079a 0x216c1f282a30e42 0xd52484c89d1c96) (w 0xb943448ca71016 0x242444e8e4b10b6 0x216c1c882bb1032 0xf9448487e71466))) (q (q (w 0x216a405c85b020e 0x165c67049098722 0x20642a7890911ba 0x242672583e50576) (w 0x202c41688630f35 0x192450b87db091a 0x278431b86ed0e4e 0x206446e85af1212)) (q (w 0x218e725889d0576 0x58c05181fd0141 0x1a2417282e302ce 0x218c40e8e4308d6) (w 0x2374405882d10b6 0x1c9c3248a170fb6 0x24244f086370dda 0xaec40c889d1c96)))) (q (q (q (w 0x4a2050c85b0722 0x41c42d40a39696 0x216c083831082cf 0x30f456241fd9c96) (w 0xb9415587810d12 0x89c3c1816711fa 0xaec40c83ad039e 0x20b444e8e4b10b6)) (q (w 0x89e11f81fd1016 0x42c67e8785068d 0xb8434484eb01ae 0x8fc11389d305c6) (w 0x1ac4725885b075a 0x23da0fec1fd113a 0x20640fe8707020e 0x2274358885b0576))) (q (q (w 0xe5c66d83cc83fb 0x23f418887810466 0x74c0e788af02ce 0x392c42d83e5075a) (w 0x284519880b105a 0x20640fe85670652 0x216c75d889d0576 0xaac31d88ac83fb)) (q (w 0x59c47b87090e0a 0x216c15d881903fa 0x20b444e86b11c96 0x336c45741fd9016) (w 0x23d417c422783a6 0x159c1aa849d047f 0x202c44e82bb1032 0x22ba155c1fd06e6)))))) (q (q (q (q (q (w 0x1bac17381d31ee6 0x2064155870b0d0a 0x1ac4725885b0576 0x28cc405882d113a) (w 0xaae0fe83730142 0x30c829845b09cd 0x26fc0e881d30de2 0x3444b58d5b05ce)) (q (w 0xaac151880701c6 0x392c42d82bb1032 0x202c416889d0d62 0x20b4113885a8187) (w 0x30c19483cd1016 0x28cc1f281fd06e6 0x8fc1aa40a18142 0x2841738689194e))) (q (q (w 0xaec40c80c30652 0x202c44e8e4b10b6 0x216c08381fd06e6 0x38c82282be8143) (w 0x3460b188dc8187 0x1fa092cdc50249 0x153c2c18573193e 0x14cc4168bf5024a)) (q (w 0xf94019841d2012 0x206452a83550142 0x1fe44e80dd0576 0x4ec6a5858317e1) (w 0x4b451981250736 0x20b403580dd00fe 0x29541aa90090a66 0x284019892d083a)))) (q (q (q (w 0x227415d881907ca 0x4960348eae80ff 0x215209dc6271159 0x155c56689af04d6) (w 0x37d444880590192 0xa6c164812b024e 0x67c3ed87f7020e 0x216c03f81730342)) (q (w 0x3c4c4564163920a 0x16dc2d782a908d2 0x232446f8b4f0e16 0x94c1ce88b50dda) (w 0x75c45986ad0a7a 0xf3c1e883730652 0x241442d8e4b02c6 0x13c418341638536))) (q (q (w 0x2414725885b02c6 0x58c6b1830683fb 0x20b4482885b1c96 0xe1c70188ae844f) (w 0x14fc25f84d5115a 0x8fe12982a31a6e 0xe2436c83bf115d 0x89c11f88b5016a)) (q (w 0x3424066853d04a6 0x273440388b3003e 0x7f41e6832903ae 0xc1c15186b30536) (w 0x241442d882d02c6 0x67c6848aca816b 0x58c18380b502e6 0x2f6c05ac905105a))))) (q (q (q (q (w 0xb9c100863082c7 0x36484441d78546 0x274c1c481d683fb 0x3e20d8c1b30362) (w 0x262434f86a5166a 0x103c2e2870d0cba 0x184c53780de8367 0x1bfc15886aa83af)) (q (w 0x8fe2968c4e844f 0x55a129c6df187d 0x15cc7474157865e 0x14ac5c1426b8b76) (w 0x90c58642a989b2 0x5da155ce1d0a2e 0x16fc6f041778d72 0xcc45d88728577))) (q (q (w 0x231446d8d6b10be 0x16e45fe836507d2 0x231c6f085970b7a 0xaec26c852d083a) (w 0xbe630e887485c7 0x1fac2268a850812 0x15461b86e710e6 0x1ff2188c4d90a5a)) (q (w 0xe263fd83478c3a 0x1dfa1f2c41d0065 0xc440cd888715ce 0xb42df84091afa) (w 0x14b41208e7f150e 0xfb44de431187ca 0x165c5ab445b8a5a 0x1efa235c3851562)))) (q (q (q (w 0xaec3e2846b12aa 0x30dc373845b0f66 0xc441f2852d09b2 0xf962dc8de08623) (w 0x24dc43a86351195 0x12841c886491896 0x140c05c880d009a 0x3f475188610d1a)) (q (w 0x2a0416e8405119a 0x14b415485250962 0x25ea22dc31109b2 0x3b64530446b8d9e) (w 0xc44430846b01fa 0xfa446d8d7d1196 0x136436d868d0a5a 0xc4415d88cc8623))) (q (q (w 0x116c1f286e88577 0xfa40b882bb0623 0x323c67d42bb8622 0xaec30e82e28623) (w 0x201c19887b68577 0xa8c66e81b70372 0x3546b588028373 0x35ac46941b98372)) (q (w 0x35a446341b98372 0x366c43241b98372 0x346a0dcc1b90fda 0x68c2f842e38536) (w 0x1ec2b0824d05c6 0x25a40dc869d15ea 0x136407e82dd0d8e 0xea415484b10b7a))))))) (q (q (q (q (q (q (w 0x14b42a7857f015a 0x15bc00985250172 0xaec2be857b005a 0xbbc764800087cb) (w 0xc0e985f10782 0x13941f28605061a 0xb7436389690372 0x12c42de84d901fa)) (q (w 0x2b401683a90552 0x1494296854f0afe 0x15f42bd856f0026 0xb8c47340ad8576) (w 0x398a0dcc5f10782 0x14b4540802d015a 0xaec2bd856f0026 0x6e443a40ad89b2))) (q (q (w 0x6e6194824d199e 0x9364658b01120d 0x2da449b824b1769 0x93443a8307038e) (w 0x358c0dc868b05de 0x218435a81750722 0x232c3fe88cd1182 0x15fc2be854f015a)) (q (w 0xaa4016800f0016 0x1b1c34e8a810962 0x16f44b4850505ba 0x149405c852d0752) (w 0xaec2bd856f0026 0x11c221402d89b2 0x1494262802d023e 0xb74373852d080a)))) (q (q (q (w 0x15bc2bd86e909b2 0x16041d4402d8576 0x34c45140ad8ae2 0x22820dcc89d01a7) (w 0x229c70e88a30c42 0x1f6425e815c849b 0x1ac03380c7111e 0x60409585d700b2)) (q (w 0x227c452824d020e 0x165c2df85c30b8a 0x9364548a11127e 0x1b7c37e85c30e65) (w 0x1e1c6bb873c8577 0x1e6a171c02d1a32 0x364091874508c2 0x10e04980428247))) (q (q (w 0x5d418e80890fdd 0xbbe005811e8113 0x2e2a1e0c02d0cbd 0x214a1f2c57b0ade) (w 0x26c1368d6b191a 0x29c037807b04e2 0x5d414e87ef1b5e 0x12fc0b9831d0112)) (q (w 0x16411f83ca80df 0xf0443680dd025a 0x2e2c03784bf10e6 0x16fc43d85bd0b72) (w 0x21e42fd866880df 0x21ec2cb858108f2 0x16e45c584bf0b7e 0x89442940898b7a))))) (q (q (q (q (w 0x214204dc3730722 0x2b2443c8e2d050a 0x21ec03780890136 0x16f42dc8b8b0b7e) (w 0x226204898880df 0x8a037c06f1fdd 0x26a2011ca1b16ba 0x7442f5409b8d7e)) (q (w 0x89614d8486814f 0x13942ad807f1155 0x9c614483c884db 0x19aa18ec44f1f8d) (w 0x22aa1e5ca4d0486 0x194443b444f822a 0x1274631445b915a 0xe5c39c88490b2e))) (q (q (w 0x11ae3f381731036 0xd6416980c91595 0x2d4455846b037a 0x1f9c0b9830703ea) (w 0x19c42518e3e88d7 0xa8c6ab87390b2e 0x116c05a88ab08d6 0x392c43781f50536)) (q (w 0x1fda22dc14b10b6 0x2be41a788b30b56 0x59416688ae88d7 0x382a0b2c45b10de) (w 0x1b44235865915f6 0x1b844558165044a 0x21bc22d89050736 0x8964f588aa82cb)))) (q (q (q (w 0xa3a22dc85b02c6 0xd343f485d70b3e 0xa3e356882d105e 0x1f72235c46f0b25) (w 0x59a243c7f91d5e 0x6543ed41678212 0xdc2250cbd900c2 0x21c21b8c4dd09b6)) (q (w 0x182418744db807a 0x16840878e451d56 0x1a6461c430f81b2 0x14ce4c7873489cf) (w 0x21f21ffc5ad07fd 0xa3c41b453d8a5e 0x20bc41287e90322 0x1586021865a851f))) (q (q (w 0x1c220b5c16b0765 0x1dd211cc2390ed2 0x95c099823917ee 0x29ac19e83b3183e) (w 0x158435686f30316 0x28c444041338d9a 0xa7c0d081588473 0x33e432483730472)) (q (w 0x4cc41280e5124a 0x1b342b08aed105e 0x42ca099c7e91052 0x4241644159805a) (w 0xa7e53688248473 0x158414f8b251071 0xb262bf8159105a 0x15fc164819f1c61)))))) (q (q (q (q (q (w 0xc6ba81328593 0x20e414f8159105a 0x20b42b084b7164a 0x33aa14fc2c902b2) (w 0x184001834d101e 0xb240ac882d0ac2 0x20e22c9c29f0a9e 0x414c48386eb1a92)) (q (w 0x3922f5c6ad069a 0x4cc2cb85eb0b6a 0xa7c2a790ab0b26 0x20b403085610592) (w 0x67c29c429f82b2 0x39441485b50266 0x3a040ac882d0006 0x2b5c41242c9853e))) (q (q (w 0x20b42b086ed0592 0x111c855453982b2 0x20e414f84bf1f36 0x20143e645938a72) (w 0x17a42cb8133033a 0x56441688290b26 0xb24412829f1d02 0xb2629c883909f6)) (q (w 0x3e6c02a80c90a35 0xb242628de10b76 0xa7c74085391072 0x1ce432890aa853f) (w 0x4cc2cb89c71072 0xd340c583b306e6 0xa7c29780610fd2 0x4ce4128159105a)))) (q (q (q (w 0x9ac0ce8daf1f35 0x352c73080591462 0x14bc41482750f52 0x20940ac882d053e) (w 0xeda135c3730266 0x9ae412826b08c6 0x209413584630765 0x6745188e6084d7)) (q (w 0x4cc2bf88290e76 0x155c194829f0a5e 0x1584412826b066e 0xb2a099c159105a) (w 0x39a2135c34502ea 0x1fa40548341027a 0x135c4b683fd04d6 0x16d441183930716))) (q (q (w 0x2a4c55981091d4a 0x1b3414f852f1052 0x3940ac882d0ac2 0xfe448c426b8266) (w 0x395c2da839312da 0x1b3455985ad14e2 0x9ac464870b08d2 0x20a409980e50dda)) (q (w 0x1584356829f0a5e 0x2462099c159105a 0xc41483fb0b5a 0x1084366847d0c2a) (w 0x12242d086ad0dda 0x566099882f0ac2 0x19f40ac89c71049 0x12020acc133105e))))) (q (q (q (q (w 0x1584366859f095a 0x5640728825032e 0x1d32135c133105e 0x144400c812b007e) (w 0x11842a984490212 0x158436686f30bae 0x5640728825032e 0x168c1358133105e)) (q (w 0x379201fc133105e 0xcdc65b90531746 0x95c3bb81971bd6 0x9ae30e81ba82b3) (w 0xb0c5a280d91066 0x56434286eb175a 0x37ac3b885970ec6 0x95c1b988390d5a))) (q (q (w 0x82c6ea8337076e 0x394412882f032e 0xa7e5fb882482b3 0xfc4168bb92151) (w 0x9e425382808593 0x165c26885d908c2 0x5643bc88290592 0x95c105829f0e92)) (q (w 0xcdc0cb8dd5076e 0x4cc41780e5104a 0x1261c9804882b3 0x2fbc2af84490eee) (w 0x9e62a986c90dda 0x88406c80cd172d 0x157c2a9879b04f2 0x2094001882920a6)))) (q (q (q (w 0x20bc3768bef170a 0x9e60ac86c90266 0x2fbc4a886c90091 0x1b24099882f0dda) (w 0x166c26840498682 0xa7c6f68048853f 0x2094001882904f2 0x4cc4178159170a)) (q (w 0x126099882f0302 0x20bc0ac86c91729 0x2bb2024c0490266 0x56607287231a1e) (w 0x5643f480a90129 0x124099882f01ca 0x42cc2878686812b 0xfc41681151072))) (q (q (w 0x2094099882f0092 0x120c7064049812a 0x1c2c37785db0bce 0x1fa41a680e58ac6) (w 0x25441281970092 0x1ab43818133105e 0xce447c853a8093 0x12441b803f105a)) (q (w 0x4cc08a882e807f 0x20e48598003104a 0xd3433b403f807e 0x20dc01f882b0fd2) (w 0x25611a89cc8093 0x14742f489d105e1 0x16dc22441338d42 0x157442741598b5e)))))))) (q (q (q (q (q (q (w 0xfc41587e90262 0x4ac02d87728263 0x1e7406d8ea11af2 0x9e635884490f36) (w 0xb264e9804111f9 0xb2e277845f0f39 0x18fc4bf849913ad 0x1bdc7cd82f1897a)) (q (w 0x13da19cc6df11f2 0x20e40cb816f0b2e 0x20ac0018825022a 0x3f443f4345807e) (w 0x19641188b0f024e 0xaec4ca813901ba 0x15e426f85c30d86 0x1b7c1a288370672))) (q (q (w 0x20ac0cb81151072 0x4e60018825007e 0x20e47cd8cbb12fd 0x34f42dc85bf0b7a) (w 0x20bc00188250b0a 0x55c0ac43398272 0x96c1f183b3129a 0x5fc37689c3126e)) (q (w 0xfc4158831070a 0xce441b8003104a 0x195c0c741599072 0x15cc7cd818f8752) (w 0x5642df85e90b06 0x4e4417852d098a 0x38e07183dc8273 0xee409cc1392165)))) (q (q (q (w 0x33a0acc03f1056 0x10c0878ac70b3e 0xc6b08824819f 0x564417855b2166) (w 0x20ac09c882d0086 0x2c41474139807e 0x159c049850b075a 0x1fa401f882b0086)) (q (w 0xc85941598272 0x5660ac825b904a 0x160431f8cbb0a2d 0x1494024806d1f36) (w 0x42540c5812701fa 0x4e43f4803f1056 0x20940ac882d0a5a 0x4e4024428f8006))) (q (q (w 0x12403684728093 0xc296828f1072 0x532001c159105a 0x17dc1138a070b02) (w 0x1ee43288b0f04de 0x30a462285ed0a9a 0x42ca024c5bf0dbe 0x4c466640038006)) (q (w 0x1fa40c8803f1056 0x96c001882f0272 0x1f442c08dc48007 0x4b408380671f06) (w 0xc51181751b12 0xfe296806d004a 0x5d45a88bf510ad 0xfe0128003007e))))) (q (q (q (q (w 0x4c612c81890fad 0xd2209cc58112f9 0x25045a88c3502ea 0x2e3a0a6c2a3020e) (w 0x14b403684f31536 0x67c805812682b3 0x22a4083815902e6 0x345ab4159805a)) (q (w 0x23e44cb80130022 0x13140ac86df0b7e 0x22a20acc52d00da 0x56445a809300c2) (w 0x1394049807e8313 0x183419481a684b3 0x2842be899b1a0a 0x3a2c40340a185be))) (q (q (w 0x34c30e813e834f 0x62412c80a100c2 0x177428e40a182b2 0x1c6428b86970d42) (w 0x346c1e18c9681a7 0x2820acc1710c7e 0x16042f485970926 0x109a0b8c4bb0a5a)) (q (w 0x1b44b241898daa 0x10146eb425b8a5a 0xb4296825b0962 0x2e0058ab6851f) (w 0x2843918171051d 0xca40d384e882e3 0x13cc4b480d3034f 0x14b401684050b7a)))) (q (q (q (w 0x145a069c1711e2a 0x34c12d8581034e 0x1c8c01681711e2a 0x3b4403f40d38142) (w 0x1dba0b8c0d30142 0x18422d41a78c3a 0x5c406980a105be 0xb7c0b38f608143)) (q (w 0x16f40b3812681a7 0x15f4718817305be 0x1e1c46c851e82e3 0x5c42f4848f01a6) (w 0x3242be8e31033e 0x5c60308d0881a7 0x140c26c81671ec2 0xb7c718819f01a6))) (q (q (w 0x49a069c57d0d82 0x5cc0cf816702e2 0xa3e069852905be 0x392c1d687030299) (w 0xce6069852905be 0x88c1b18ba502bd 0xa3c19c80c902e2 0x112c05080d30a52)) (q (w 0x170416740d38afa 0x3a2c454819f06c6 0xeb4381814d1ad6 0x532069c0d30d9e) (w 0xeb438180d301ba 0x2f41cb40d38d9e 0x35ac44d85bf16da 0x2f605080931122)))))) (q (q (q (q (w 0x38b20a6c329100d 0x1b484c815f848a 0x5c603088910a52 0x2840b880bd111d) (w 0x53438d40bd81a6 0x189c5fe86f90ae2 0x18b4001829b1c5a 0x1fea0a6c0d3017a)) (q (w 0x1a4481e8e171d0a 0x15c42dc8325029a 0x189c06986e317fa 0xc14d8e2d01ba) (w 0x28422b80bd0c5a 0x6e20a6c0a1163a 0x2f4311814d04b2 0x1b40af8c64829b))) (q (q (w 0x53409f873d0a52 0x2f406980a10c4e 0x5d441a87f4817b 0x1ac09480c90256) (w 0xe62069c88f0006 0x34c3f881730342 0x34e08380a1017a 0x2d20a5c0610295)) (q (w 0xb8c0a581f500c2 0x34e06980bd09d2 0x1a5c2de8a810265 0x47c54441338d42) (w 0x1cc4006801307aa 0x1a5c35081330c7e 0x28416f86930a2e 0x4ce03680bd09d2)))) (q (q (q (w 0x34c2de88471fad 0x4cc2c0858500da 0x4c08f87a68297 0x1c6208fc011001a) (w 0x20c28e414d97f6 0xf140a686970e26 0x13a416b82db060e 0x303415984e10a9a)) (q (w 0x2a740b984b7017a 0x4cc2c0814b023e 0x20e16f80a100da 0xb5c16d83070299) (w 0x114c6c084110d3a 0x1534274808301ee 0x161406984e5017a 0x4cc2c0814b023e))) (q (q (w 0x20e16f80a100da 0x394c33883c50101 0x12dc54e80830016 0x28416f814b023e) (w 0x4cc2c0806d017a 0x20606b8e268017 0x5cc2f18c0d1021 0x2c05e87f1060e)) (w 0x17 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,1376296),(2,1135024766794563636),(3,25389360799403214108672004),(5,9335065929423644860471),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2147663877),(14,4280027460207342854149),(17,309512818251466987139720642580),(18,139103321989303),(21,1144053406526529608),(22,123709488275657),(23,68725987008584),(25,123708011634760),(26,490925348289355796),(27,9335034403677772824780),(28,73752592536779443454320692),(30,8389140535),(31,626465669888724980777905004564),(33,8322211925),(36,9408979012007084163124),(37,972891882211803271),(39,589329282504851990483918438568),(42,1013427027905683604),(48,16980287575),(54,1139534415481471191),(55,8523409194579947683904),(56,9371851293243634425982),(59,531478088451285014),(62,69823768090473734640025733),(63,1013427578131193942),(64,46731190476808),(68,8781690628810659520681),(71,139103723774005),(72,1103486374659940518),(73,16979255381),(74,4279914871318385139757),(75,53332085735465),(76,46733606740021),(77,414377898989232148),(78,631423173033954123608812273836),(79,309510701745762383706624155669),(80,1139534414273323063),(81,1787959289978093572),(82,972894630654926900),(83,531454995955261447),(84,959372835784204340),(85,3210017225841173512199),(86,9335065932723656401095),(87,40134926114836),(88,15100207189),(89,106115153592372),(90,1013427576855248936),(93,270245116848013317),(94,1139534413735321653),(97,46733271146501),(98,1148557009174118615),(99,954848891298914397),(103,29319771931447926863618088),(104,4686036009550994481175),(105,1139534413735559223),(111,124809201172684),(113,522473087816867845),(114,37783211944467164335177757),(115,86321663205428),(117,117107988783156),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,702643465285042229),(124,130857387475110),(125,972894630923362356),(129,1035951623716372582),(137,7932928714642998607924),(138,8523620417),(140,423386198628032519),(144,14905541204447678767136),(145,1967626491485306554722645574828038),(146,40135731421201),(151,6510256201),(152,7379454313390888165396),(154,65894427121817113412665477),(155,8080498149338322731155),(156,139103322087612),(157,14362001481),(158,40135731363845),(159,16980295780),(160,1139548157161881652),(161,16949421671890264452108659426204991492),(163,106115557081140),(164,405366852517289988),(168,1008921228986294428),(169,563009331411722291),(170,563003285574426689),(171,1842040971433844782),(172,626467483646488383736411332769),(174,7674768878700193783944),(177,123709421002838),(178,140202094542912),(179,14362787863),(180,69827377872919),(181,14905541237433833062432),(182,51682885427219),(183,563003286044188704),(187,4612172442925298786324),(188,35736074240020),(193,1139537164662710374),(194,69827377872951),(196,8523276338),(199,77077064753744478157242569),(205,7933059331129169125523),(210,1139528367697264668),(211,139103657705573),(212,9334876752947507666996),(213,9335020892328060756020),(214,1148544913740587177),(216,38387748452092991066390565),(217,1148544913002586295),(221,10773348923201055662084),(222,95119098552372),(224,92919806599220),(225,1013427027637207176),(226,19647073895251010994216966),(228,92370050777141),(229,94569074032693),(235,74357719596930154506879142),(236,1787958191271862276),(238,1764730585858829741031511661101060),(243,77078356151918331220648109),(244,604182144755661911752630124677),(245,1148557006959206557),(246,1148539963723669556),(247,35737685041181),(251,292188910518474554870438731817),(254,522446697188892677),(256,4686004449718382747689),(257,562999987039543368),(258,18438074320190232779202568),(259,9002997515050206601364),(261,562985691106353184),(262,8523359642333554999349),(263,101553347930352102320373776),(272,572025875709927444),(273,76472675617392213225611412),(274,1008923972798693431),(275,77078097897519442973646900),(276,2515258979633616757054436358225948),(278,5172623587369781923486450288853084),(279,139102986395700),(280,12483674284),(284,47833654992913),(287,8523409190181431484552),(288,990910679572701236),(289,12819341489),(291,1139531664957300788),(292,2535588431865418743148354831089696),(294,532378297082370994415547637801),(295,16913375373),(297,9408839394920943370390),(298,29140346839060),(300,1139534415145738325),(301,628950012817067025296627671233),(305,9408970011955728621740),(306,57733181584613656612864136),(307,1035932929870848134),(308,1139532216055480416),(309,10773362433999937773572),(310,7896075727001489162325),(311,9408979023553902657756),(312,869299194305118383),(313,127008023109798),(316,227808171195762626724364877856),(318,139103255052384),(323,626471412470835603105121566865),(325,864791192536801344),(329,7121289991448763277457),(335,572025878663094304),(339,382841705675980841),(340,1148536116775346377),(341,1148557009039974620),(342,563013731471810620),(343,12282388532),(344,12550823988),(345,12013690932),(348,2140043014223769698320),(349,140203706245335),(350,7822090597270244720668),(351,32988905898004),(355,139104060145843),(356,531458844581601287),(357,35062243352584312406147092),(358,140203236270263),(360,1004367593928802326),(361,846777896022474804),(362,9335065929974407209105),(363,9002857885867223187508),(364,9002839868169239298100),(365,9002857882567748780084),(366,9076811512392852299977),(368,34088551759894),(369,1139534415213011132),(372,6715317457704702353462),(373,74355690162291986120744989),(374,4899397649),(375,100065692663941),(376,77078356178969067452440733),(378,855785096552431766),(380,126456722923584),(382,46732801212438),(384,562985691509088288),(385,101717107875892),(387,106115288604724),(388,105565532897333),(389,101717040758837),(391,38386973832958183658029077),(392,4990007617582904262690735348285575),(393,8302016732800453058632),(394,67707889638215354966122592),(395,571995401465826033167269027893),(397,15436611648),(398,247607655226182268162763169796),(399,138001394286764),(401,35737819324454),(402,139102986444973),(406,14905261979620708974621),(417,1013428127953821748),(419,126454307004444),(421,37478951172067865758367772),(423,106115557081245),(424,7896071240446439505981),(425,103915527053364),(426,1013427578130890780),(427,38387158331941711673212932),(428,106115557072948),(429,869298642468118583),(430,1139528367697559616),(432,74357129229057803178737672),(434,1139534415078727881),(435,139100905906228),(436,139100905775156),(437,1008911878170869847),(438,1013428127551529143),(439,77078282130749906077515828),(440,117112150016204),(444,53332018651189),(449,563003285440143392),(452,15436316700),(455,4990044759106894469259077324824638),(458,3691421725),(459,140200686117036),(465,105565935550637),(466,64685353331873199203819573),(467,112713432170669),(468,981902929958609095),(469,16040058967),(472,4612235521357964099629),(478,1139534415682797773),(479,9298199450779093770397),(480,1013428127954108480),(483,1148536666665394383),(485,9408979023553500119229),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(495,391859900516728852),(496,1148544913673625793),(497,68726255427661),(498,8302030245798761463872),(501,19608181959033434067323578772849999876),(503,562985691240636436),(504,563017027187785773),(505,309520675346894228149095481385),(506,64080743203954847623741572),(511,531481387388821580),(522,74357719596934553090506952),(523,1035941177416278150),(524,328798510952816644),(525,1035945575865442438),(527,139102583947364),(528,4612235521360111845453),(529,1783478785128742988),(532,436900845800652809),(537,9003024536647970824339),(539,3726656680787848798228),(540,4612208489316315996228),(547,140203236532443),(548,224306412503116),(550,112709740839044),(551,1008923972798693441),(552,140203236368577),(553,113809252466820),(555,1884360),(556,120406322233476),(560,53332622811168),(563,1639370194458026028),(565,9298167940976811319452),(566,114912388489348),(571,1013428677710028960),(574,4686036009553343733807),(579,8264843985735029006344),(580,69827377619015),(581,69827377635407),(584,13960208573),(585,8523595831),(586,139101979672721),(587,9002857885867223064628),(588,9408965512754483560623),(589,2140029502324369170438),(590,106115556941876),(591,218257957208073),(592,7896165809441477500961),(596,569519521387309359252769267859),(598,436896997912944672),(599,77078097834465200302645448),(602,9335065932723589333078),(604,9408852906269715611783),(608,631424986976067802779225595926),(616,563003286044237856),(617,53332018651165),(618,1148544912532709545),(621,1008911878036652087),(625,14965989446),(627,1148548762098712766),(628,139101174472756),(631,50583239688212),(632,105011279749173),(633,1013428127551529120),(636,68725986992183),(640,990910679573102740),(644,74356059173768746019110964),(646,1013427578131185728),(648,51682885550102),(650,869298094524833937),(651,139104060407996),(655,999917878962077846),(664,562985690569449504),(665,9408965512754617573548),(670,68010268698600647618175121),(671,9408852910117939150934),(673,864776896871841812),(674,9076653869361651695668),(675,139103456428220),(678,16980549684),(682,9408978992213727191092),(683,16443416628),(692,9002857885867558862900),(693,2515306021959461808328657206476820),(694,9334881264244320411700),(707,869295894763405364),(711,140204176105638),(712,9002839868169843277876),(714,5111771392894879038907413972549684),(716,139100905914420),(722,9298118361792853803060),(725,68725986730013),(726,7919591511),(728,9076626847213594787892),(739,463924093772029993),(741,134698496589876),(743,8523620444),(744,53332153114644),(746,9076667383459068690484),(751,1139516820878950452),(752,14832099425),(754,8523620432),(758,1148557008100057140),(762,9003002018649833971859),(763,1884387),(764,140204712501300),(767,73751559392985784054349876),(769,9002880406064718839860),(771,563003285440168001),(773,7969952822025367101492),(774,1148557007965921332),(775,454899300049502253),(778,572025879535558743),(780,140203236311079),(783,7859141735599918260276),(791,959348643239198748),(792,2140070035821533782020),(793,105007722922001),(796,9408979023550479794228),(798,123315045737117300424278060),(802,2751643665),(803,833220910269235240),(805,572024229798355023),(815,13423345728),(816,1148524020200898612),(818,1148557006153965620),(819,3320765255823653077000),(822,130855843766437),(826,68726725247036),(828,7121298993149788815517),(829,4949452702198146650781497674596416),(830,6510272582),(831,69825297104947),(832,1135034111502966956),(835,8117535783463565893684),(841,1139548159443738676),(842,968391031362986036),(845,139102986281012),(859,9298059801251319046185),(861,37782658542155949372768262),(862,66498779337646440899985460),(865,139102919041076),(866,139102516387892),(884,8302016736099391078601),(889,64877494984723),(890,959376132037197876),(896,1135012667737473111),(898,46731995824133),(902,1148544913740849359),(903,255033179546539802133392449540),(904,3691225096),(906,9408979012006949871668),(910,9002857885316863524916),(911,563003285440045109),(912,46733271162933),(917,69826371108926),(918,1148553159809441964),(924,140203706269886),(926,1139534415213011140),(927,213856219611140),(928,8523276326),(929,216055242866692),(930,218254266122244),(931,4612100396326712680468),(932,213858904293420),(933,222652312633348),(934,224851335888900),(935,1013430327111753888),(936,21762140573662811898560516),(937,119860794826885),(938,14227767337),(939,572025876515348512),(940,9408695262688422813719),(941,8302016735550037934284),(942,1008926177124515936),(944,3219749),(945,3252517),(947,9298113844446847803421),(949,571993588077164205908774281352),(950,216057927548972),(951,139103657705574),(952,217707194990636),(953,3320778767723590647824),(954,222105241501740),(955,224854020571180),(958,121332028120386467543837097988),(959,17047535742),(963,1139534415213011077),(964,19275834390316237638534209163440996356),(965,30226466255621554296102916),(966,3318085),(968,3252551),(969,76473819184913245789143092),(971,222657145061452),(972,1013430876934217873),(973,217709342736460),(975,3318097),(976,13355458647),(977,1139548159778988084),(978,9335065901383682261044),(981,628947897897719350260078379060),(982,80273342496868),(983,900800198816596040),(984,954843394345042004),(985,864771401797632064),(988,9408979010356273111092),(989,4686036000755103023164),(991,1134987379439861884),(992,85767611654165),(994,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(997,1040432130579152948),(999,252558810625198520023753236484),(1002,657604719426961424),(1023,4362584112),(1027,32989040254996),(1028,4362461201),(1030,1035908187637710950),(1031,140204645818575),(1033,9408879915221015519407),(1034,382843355748802580),(1035,139102986404013),(1036,138552828133500),(1038,68725181653069),(1039,55011622525754514354896924),(1040,73752444949314405024374917),(1043,1008886589873487968),(1050,9335065903582705516596),(1053,563003285574426677),(1054,1139511871331786804),(1055,631415919036265033522105000068),(1056,6510010388),(1057,1148538315999994006),(1058,7084410015748688412725),(1059,5704704029),(1061,9261373541367915528231),(1062,11879309377),(1076,69825498677313),(1089,139651399532585),(1090,47833118335029),(1092,1638441),(1093,287220224957064504800886964228),(1094,51682885509175),(1112,14362935382),(1121,77076142290419659933319322),(1127,851250152923914272),(1128,47833655091229),(1130,35737819324445),(1131,463924093772251215),(1133,8117540287063797563444),(1134,572025880072405054),(1135,69827377741879),(1136,77078245471472032650027060),(1137,68725986992181),(1138,1010278759292085874705953980433),(1140,959370087072161844),(1141,69827377766455),(1142,9408979012556504358964),(1143,609140250887782074881311670324),(1144,47832447057940),(1145,140203706269907),(1146,869299194304897169),(1148,140204712845519),(1149,51682885394454),(1151,47832917008437),(1152,22542136090629),(1153,106115288719412),(1157,47834259308599),(1160,68723168157725),(1161,76473265944738765915865238),(1162,1148557009576755388),(1164,4095636601008770613294),(1165,30240126844950),(1167,559606929959856526646206447656),(1169,8523368657784919367830),(1171,46732935602212),(1174,106115154313268),(1175,131404458352765),(1176,1148557009576886460),(1178,15033229408),(1179,69827377872958),(1180,117658147283078),(1181,12885426217),(1184,30240126828564),(1185,30240126795781),(1186,1148541614467506348),(1187,8523220012053610373207),(1188,105015239254048),(1189,15436775508),(1191,1148557008704037033),(1192,3320765255823988736044),(1193,9408965499556988379308),(1198,968384434159108228),(1201,29139809861637),(1205,562979093835259945),(1206,6308945990),(1207,110621398517237324282839118),(1208,15436791894),(1209,6375858196),(1210,9335025395928627650708),(1211,7969948313477736104068),(1212,122602056712224),(1216,7969952819276588228755),(1217,138554371711148),(1220,1071983718196240553),(1223,140200551833772),(1225,63777626210742464689619076),(1230,112713432309933),(1233,6715272442052011352117),(1237,8154433774661326676166),(1238,563017030409134125),(1239,869295894495019144),(1240,9076838529589616230472),(1242,74357940935342691024519315),(1243,7969952819276588228756),(1244,972891882211803145),(1248,9002984002601856041053),(1249,69823350833184),(1251,8523538497),(1252,14905261979071758606377),(1254,522450545815232548),(1255,47834460635158),(1257,531458844581601318),(1258,571992890495377446),(1259,139100905914525),(1260,4686035998008270356532),(1265,76473634987712128990503090),(1266,127007486189734),(1267,1013416031379972253),(1268,8302007727800288780421),(1269,8523620407),(1270,15973613741),(1272,140204578291884),(1273,562985691106377760),(1274,53332153049120),(1275,1035913683048079393),(1280,414377898519330836),(1281,138554438451372),(1282,53330005270545),(1284,2576168112700423027951818965876768),(1285,10133700628),(1287,1013430327178821792),(1288,1148539965200146604),(1290,968375087236694163),(1292,563000536660975669),(1295,3579091728801565245449),(1296,563003285440069692),(1297,1013428127551528980),(1299,382843355278901268),(1300,900805693085909013),(1302,46732801359908),(1307,30829305680793252013326340),(1310,69826371108911),(1312,522450546083667988),(1315,30239321489415),(1317,9999482902),(1318,1148557009711120574),(1320,4353823453049633685526),(1321,29139205685253),(1322,68725181423645),(1324,9076653869361651695667),(1325,75566940623001156706558099),(1326,8523260544995784310824),(1327,531460493849042982),(1329,35738154770449),(1330,9298023790044271583285),(1332,9002984003701568995476),(1333,68723839205405),(1334,69827377684545),(1335,15973589168),(1336,69825901289545),(1338,954848893044170884),(1339,30829932870091758138081284),(1340,29319956358351318570876972),(1341,571983915489803958286568579094),(1343,14362534021),(1345,1040455223679312073),(1347,972895730301067411),(1349,109960826789897),(1351,8301904129064263073949),(1352,38387490413869084560539692),(1356,8302007727800557576352),(1358,1013428677844263072),(1359,224853684822022),(1360,1144052858179518559),(1366,76472860098353096193310920),(1367,7121289990349184565393),(1368,69827377741886),(1369,69827377684542),(1370,9408708773487305965734),(1374,15436677161),(1375,819750800968704151),(1382,130856984846512),(1385,8523224525002509566087),(1394,968382234062151812),(1395,8523358268),(1396,8301827554674377588872),(1399,119688268350334854356123680),(1402,1013428676904665224),(1403,1139534415213011092),(1405,1148553160883159219),(1406,8523409190730717003911),(1409,522450545815232532),(1410,9408668240540568223894),(1411,69823350931488),(1412,4095636594410358423596),(1414,140203572125872),(1415,77078356160941473930887350),(1416,47831507533831),(1419,1144031958868172860),(1420,17047289982),(1421,13423263798),(1422,14228717652),(1424,2064501),(1425,1013431976714764495),(1426,1148541614803321039),(1427,900819985864597567),(1428,1148557008301646014),(1430,16913072252),(1432,68723839262749),(1439,74356907868128918664118280),(1440,103908211294240),(1442,1148555359436914878),(1443,1139548709937668268),(1444,1884201),(1445,218256749289476),(1446,69827377504285),(1447,64875347238962),(1448,3691249684),(1450,968374535534575763),(1451,74357129233564148096352388),(1452,53332488708128),(1456,64875347238931),(1457,5704515603),(1458,53332421550112),(1459,53330676514871),(1461,572010485097603104),(1462,1148557008100319422),(1464,47833453936695),(1465,30527775292244086690578438),(1466,3691249672),(1467,292758717542432797),(1469,1004372544080232510),(1470,1139528367697477686),(1472,9408979025752925774012),(1476,222653050953734),(1477,981897982156210240),(1478,454893802491289620),(1481,117657878831238),(1482,69826908004411),(1484,218258762702880),(1485,40134926139414),(1486,7932996253789706584092),(1487,9371914363979785339006),(1488,563003285440167968),(1489,53331616145440),(1491,139103254085719),(1492,571992890025566240),(1494,562985691106394148),(1495,563013731270271035),(1496,572024230804594735),(1497,572022030170726447),(1499,9999482888),(1500,1040453574143418569),(1502,9076798001594171465878),(1504,9298127387684947132540),(1505,563013731270139949),(1507,4686035998008270028829),(1508,572017629976780822),(1511,140203236393136),(1515,9335043411426850447508),(1517,14362001449),(1518,69825297129531),(1520,140203236507838),(1522,1071983720075550921),(1523,1148544913740849353),(1524,905332389907144840),(1525,628938526951513701686440427536),(1527,4686022498754461556768),(1528,981902380337037398),(1529,108312969494662),(1530,40134926139412),(1531,68723839295520),(1532,19647332239752681201336342),(1536,1040449725718405270),(1537,292763115857379348),(1538,69827377766462),(1546,91812912341014),(1548,9408979023552426246357),(1549,65289927250907729248911383),(1550,436899745617936407),(1552,572022031244599355),(1553,64874877435942),(1555,5111771402567281864138860839272596),(1556,1148557009711014095),(1561,1139534415682314385),(1562,32988906012692),(1563,7969961829224622252167),(1572,9408879931164470018088),(1577,12885499968),(1578,4612235521360380264517),(1580,463906499438460975),(1582,8523364153085176357047),(1584,74357129233564152391712914),(1588,8523287566048020906046),(1589,522468140014272531),(1590,563003284902903825),(1591,12953534641),(1592,53332622778385),(1594,8154415732221310812292),(1596,9297978721614351212598),(1598,216057591799814),(1605,7969948317326429987014),(1606,71939609667245170526445737),(1608,10469826588),(1610,382846104863416337),(1612,1148555360443285679),(1613,140204712829133),(1614,1013427027636887697),(1616,64877025083411),(1620,292764215503224854),(1622,1148557009576845505),(1623,12885745728),(1624,64875548565554),(1625,130305551278212),(1629,12684615745),(1631,35738154803217),(1633,1148538315999994054),(1637,6510313559),(1643,10134659137),(1644,9335061429123893952540),(1645,140203236270257),(1647,69827377766429),(1650,53332153114679),(1651,51682885673015),(1652,47832446959624),(1657,53332488675408),(1661,9076770979996407218326),(1662,222656809050118),(1666,1148557007496159389),(1668,963856087936049173),(1669,292182262348916477983153790980),(1677,129757473218736),(1682,1013431976446206112),(1683,1013431976379097248),(1684,34088551882774),(1688,29139205857302),(1689,53329870954518),(1690,53330676203540),(1691,140202632265903),(1693,68725987008541),(1694,1013431976714756297),(1695,30240126795805),(1696,8117540287063193264261),(1697,292768613348335620),(1698,1013431976714305681),(1699,1108012517094449353),(1700,140204511650014),(1701,140202833731774),(1702,382841706145816605),(1704,1139548158973976733),(1705,76472860093848946206097584),(1706,9335178535360133603501),(1710,1139529467276009619),(1711,9335065929974743187604),(1713,64875347238965),(1714,9002984002601856114836),(1715,130855642439849),(1717,8523276341),(1719,9076798002144061571207),(1720,436884902143975441),(1721,138553901154377),(1724,26642407428),(1726,1139528917520589001),(1730,68723839320093),(1731,5838708756),(1732,5704491030),(1733,1148541614467653792),(1734,4362584124),(1736,563000534983155732),(1738,9408852908468806017232),(1741,68725651185693),(1742,571992890830938160),(1744,140201759989950),(1746,1071983719337238694),(1747,571992890495377430),(1748,213859374194732),(1752,69825498619933),(1753,140201625723056),(1754,4990042282019735149658621567631494),(1756,53330676531260),(1757,9076622340864584368191),(1759,1013428676904648840),(1760,4899127313),(1762,1013430876934512785),(1766,53330676514864),(1768,1144052856703123543),(1770,563003284097843253),(1771,8744729585020032327878),(1772,1040455773166428295),(1773,3210111805282712813596),(1775,8523251547150365376678),(1776,1013431976714739913),(1779,140203236311206),(1780,8781690611767021191318),(1781,309514329740787404001386004512),(1782,563003284903239712),(1783,423386197889835030),(1785,1135024762365378625),(1786,3557007382),(1787,8523364137141049639047),(1789,127007486189744),(1791,563000534513369133),(1794,1013427027637182621),(1795,77078097640791172657283238),(1796,252555787978608090124245843972),(1799,562985691240636452),(1800,74356059178275094559817878),(1801,17047027838),(1802,34088551882790),(1803,9039904516195933970589),(1806,140204712976574),(1809,604181237950603220591673122964),(1814,139103322087600),(1815,1148557009710751933),(1817,139101979811997),(1818,30240126828573),(1819,572010485164728385),(1820,1013430876733251744),(1822,1148538315932745878),(1824,47832447107091),(1826,51682885427238),(1828,139652338819167),(1829,14362787959),(1830,85771571437601),(1832,1008885487811174433),(1835,8523726935),(1838,1022438075987951764),(1840,5839003656),(1841,15436529718),(1842,40134791921671),(1843,995412629462950021),(1845,33551454981403057256972292),(1846,1148557005885464733),(1848,544759510679549845812714553484),(1849,66498963705999737574629509),(1850,454892702778335252),(1851,139104194502857),(1852,127004733988935),(1854,4686036000755103023157),(1855,999917878961954963),(1861,116558701961237),(1864,5839003668),(1865,139650796011693),(1866,972894631259349128),(1870,16912449639),(1871,9408965508355497320620),(1875,8523538514),(1876,255033179546553315131432206357),(1880,423386197420032007),(1882,1342316552),(1883,4899110929),(1886,56629010030633),(1888,16913318012),(1889,46732801130504),(1890,14647106630235101306898),(1891,122601385541654),(1894,47832715681845),(1896,8523538487),(1898,531481384569946153),(1901,950363987329343654),(1902,27203708975707365268570116),(1903,8523358256),(1905,563013729055580196),(1907,69827377504309),(1908,4021840609816753848364),(1910,180754056774254434498985984009),(1911,3136207726600731828256),(1914,1148544913673625776),(1919,4161200181),(1922,1135007170179334231),(1923,47832446869511),(1925,30829748429675369062522886),(1930,1139540463197888669),(1933,53332152950839),(1934,240187571441019951737509085201),(1935,127007553093807),(1936,77078356093374280413667381),(1938,1148548760823390391),(1940,436896996301971476),(1945,8302030241949530955840),(1952,1148524020536574109),(1953,3763527634444456624148),(1954,436900846203625504),(1955,6510272597),(1958,1013428676904665284),(1960,74356059178275094828253334),(1962,292763115857453076),(1964,9334903781686459678748),(1966,9408663734191759081622),(1967,1139532208471277596),(1968,10804707348),(1969,217707664891948),(1971,382836208453361669),(1972,14610114074992253001772),(1974,77078356151936474907369655),(1976,9408979010350098153526),(1977,140204511649982),(1978,1148555358832697527),(1979,2662693),(1981,807160482324201356930176049158),(1983,563013732343971891),(1984,563009332753956893),(1985,981897982156128310),(1986,1135026966690889852),(1988,13960085615),(1994,140202632208556),(2003,1819489987679658030),(2009,9999933505),(2011,35735470219272),(2017,5838905373),(2018,27203708975713965157335084),(2020,1148557005482746028),(2023,807167736801559840529993433094),(2025,9335047910077265846336),(2028,106115691372716),(2034,571992889958408224),(2035,59848580340443732211957862),(2045,4686022498752313917487),(2047,35736879530001),(2050,5922750836580503042455890636734468),(2054,1008892084881104917),(2058,46733606707253),(2061,19647295310230786880356356),(2063,58337681405931764137042065),(2064,3320796782122099712006),(2072,40136536670225),(2076,140204511649887),(2088,68010047301640217305858224),(2091,37479061875055253954797596),(2093,9335178535359059706013),(2095,1148557009710866622),(2097,1139534415614607388),(2098,53329065574417),(2101,140204712976577),(2103,1148557009107083447),(2104,69827377872990),(2108,10469318684),(2109,15033172009),(2110,15033761888),(2115,17046683689),(2124,981897982156275784),(2126,8486204891529061244949),(2127,702616523155873813),(2128,1035913683047981077),(2133,1884328),(2134,126458870366249),(2135,1148557008704037036),(2139,1376329),(2144,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e51481310fe5 0xfa07bc00b216d 0x3dc2c287f31452 0xfe00580d30142) (w 0x47e0cf81a10105 0x1f5c41a80c91d69 0x20e0018a8b0106 0xa1c2f7837316f5)) (q (w 0x153408f80830626 0x1a4c37c86eb09d2 0xfc07b860d1136 0x2f4050800b0d9e) (w 0x2e069825901a6 0x48201fc627027d 0xbda041c9630e96 0x2e8c53c40a184ca))) (q (q (w 0x132433640bd9bd6 0x3de63c885881a7 0x47e06387671001 0x2262090c20b03b9) (w 0xba442c4131825e 0x22a404988b48267 0x2164058885a8297 0x18a420f414d90ba)) (q (w 0x2c012885a82bf 0x14fc6f0889082e3 0x6e62be8c9b007e 0x7760b888cf10dd) (w 0x2fc430e8d470edd 0x151c38d86970df2 0x38e41b2817303ba 0x15f4456803f1122)))) (q (q (q (w 0x216c0dc88b50d82 0x5c4426886e807f 0x19c4329876e8373 0x12dc45681b90c3a) (w 0x55c5d88ba88373 0xa7c3cb844902d6 0x1bb4364819918da 0x5ae3a9843c82af)) (q (w 0x1eb20ccc21d0005 0x127416941dd8c4e 0x153427482d6843b 0x183423c8930848b) (w 0xf4212cc54d09d2 0xac419342658512 0xa2621c8042850f 0xa3e34786a305ad))) (q (q (w 0x215a14fc5b30a25 0x86400142b198e2 0xb3e4d780028433 0x3522174c46f0cdd) (w 0xc4e2e2870d0d3e 0x2c3426a84710eba 0xce632882bb19b6 0x1a7c2938abf0c35)) (q (w 0x3524479839d0736 0x19442e2840f17c2 0x11443ae43458dba 0x194415d8339068a) (w 0x352442582e08673 0x37bc5b8859707ee 0xb861b986dd0ca2 0x217419c88ab022e))))) (q (q (q (q (w 0x36843ae43458736 0x1bf466d8a6f179e 0x194436e83450e6a 0xd2644688aa868b) (w 0x19a21a6c34509b5 0x18fc155836388de 0x17143ae834d117a 0x19442cb83490b86)) (q (w 0x18c2155c34510e2 0x22f21a4c37b06ea 0x1944062834d807a 0x2174155834510e2) (w 0xfdc0e68a50818b 0xd9608786110c26 0x139a1ccc3f70c31 0x1944087836505c2))) (q (q (w 0x1b3c15582e18dba 0x31642e80c51156 0x32343ae8d67131d 0x6cc32880890b86) (w 0x6f438e4089818a 0xdcc6c68329066e 0x2240d9ce9f09ce 0x6b4348869f0ca2)) (q (w 0x21c4062894f117a 0x19440d94089868a 0x21c44a788bd0d3e 0x3140d68691068a) (w 0xfdc04488ab09c6 0x22632880c51312 0x31639a894914dd 0x3692044c08920f9)))) (q (q (q (w 0x18fc3ae41ad8caa 0x94614a82508367 0x2c22155c6411aa9 0x95c44543b9891a) (w 0xedc01d83b303de 0xcd4359812d024e 0x11e45f843c581aa 0x3db411843dd8a82)) (q (w 0x18fc32c85f706e2 0x2821fec6c11c3a 0x125c013859903b6 0xc0c157854d0352) (w 0x14bc4f440278382 0x6a629784328143 0x264a208c1871ca1 0x1e4c2fb86ab017e))) (q (q (w 0xabc16b84970f96 0xc0c2a68569037a 0x5fc16b80c91416 0xabc18186e70a9a) (w 0x15545838b9e817f 0xca4373817f004e 0x1b9c05f85990b62 0x1840a540278606)) (q (w 0x107e58b80bf938e 0x109e01383290aaa 0x49c07e87cb034d 0x153416b80c902fe) (w 0x109c09f82af0606 0x18fc01b4027804e 0x17b4498905f0a82 0x1b842fc898f122a)))))) (q (q (q (q (q (w 0x2fe2a68061017e 0x17b4498905f07b9 0x1534370898f122a 0x22d40dc84b4834f) (w 0x6e45f843dd84fa 0x9f41ee871b0df2 0xc2a6863f012e 0x21a41ee41b9916a)) (q (w 0x22d40dc85170a9e 0x6e42fc81a68373 0x3f2420f40bf817e 0x2fc19483670b32) (w 0x9c5738e12817f 0x3f242cc41a78652 0x6ca0d3c367034e 0x24c459485c3012e))) (q (q (w 0x17e447c898f16da 0x193a0d9c50b0a9a 0x1ef43b88c210c3a 0x4b409380631af2) (w 0x1b2476f827704f6 0x278c2b885468373 0x1ac514888e87bb 0x149c07e81270256)) (q (w 0x1e8c2de82dd081e 0xc34f86a501be 0x16f4329804e81bf 0x19040e3800d096e) (w 0x11fc0dc404f8c7e 0x2fd444d88952132 0x34207804e8373 0x1b9c1ee85ff038e)))) (q (q (q (w 0x18fc32082af0a9a 0x103e6a386e8809f 0x37c02780c90372 0x6cc0bf83ad0c7e) (w 0x69c1ee82e30006 0x153401380bf0dce 0x103c444404f855e 0x145c38c85810d3e)) (q (w 0x69c1ee8003009e 0x153401380bf0dce 0x9c855404f855e 0x1bdc5c04027809e) (w 0x216c0308b7c809f 0x16342bc8f82817f 0x9400587c881bf 0x6ce15684d0834f))) (q (q (w 0x168c2d680191a15 0x36ea0dcc1810212 0x187440643dd8dce 0x88e2c58222881f) (w 0xff41138d3f0f91 0x326452689310462 0x1843e386df1c5e 0xaac00a8397031a)) (q (w 0xf5c1ec86f71a0a 0x69c41386c108a6 0x178428342ab8f7e 0xff61eb83d301ea) (w 0x177c12384f516ad 0x17244f587c90dce 0x1b0422c845307fa 0xaac3e281a7104e))))) (q (q (q (q (w 0xff63df80610f8e 0x3240c08a0b0a4d 0x354411185c90d2e 0xf4c03087c707fa) (w 0x116422983d707aa 0xaac3df81a7104e 0x13fc2c580f48447 0xff603087be8557)) (q (w 0x3242a78c1b0a85 0x1b041ea8a6911b6 0x1cf441383d7032e 0xf4c0d582230f66) (w 0x6ae1fe87c70f7e 0x14ac111c1dd0f5d 0x6ae1fe87c70356 0x426429582ab14d1))) (q (q (w 0xff43e381ab03ba 0xf5c3df83d30d82 0x6ae226845908a6 0xa155c61d0f59) (w 0xf541558fe70c52 0x103a155c9a30f5a 0x1eb415587c517ce 0x116401b83d92132)) (q (w 0x6ac229844d0f7e 0x1ecc01382ab83ba 0xaf2013c7bf034e 0x16fc29f41a78c5e) (w 0x80636a8200857b 0x4d21fec83b0085 0x1ae4771413581de 0x107e2978a98881f)))) (q (q (q (w 0x12ba01cc5570071 0x130c0ae44278dbe 0x10ce2bf853c82bb 0x3262138c39d04e1) (w 0xabc284439d873a 0x112e27084a88873 0xb2222dc6d308f9 0x1b8429942c98d9e)) (q (w 0x118e0168d5288bf 0x38a101c2030085 0xcdc0bb40e38d7e 0x11a62d58bc682ef) (w 0x27d2238c6ed1ff5 0x36c00e44738302 0x36e36b83fe803b 0x1a3c2c8831f051d))) (q (q (w 0xa34001431f8d46 0xa461488002851b 0xa0dfc1bf0005 0xa0c00141bd837a) (w 0xa6614c80028507 0xa14dc29b0005 0xc1c0014305860a 0xa7614e8002860f)) (q (w 0xa142c2850005 0x1d4001407b80f6 0x1ce039800280eb 0xa0e0c1c10005) (w 0x76c00143038606 0x77e0ef800283b7 0xa0f2c1e50005 0x1e400141e383c6))))))) (q (q (q (q (q (q (w 0x826104800280f3 0xa108c2110005 0x85400141e183c2 0x84e1098002842b) (w 0xa10dc21b0005 0x7d40f84003842e 0x71e0fa81c683e3 0xc320e4c1f50391)) (q (w 0x7d4185421783ea 0xe7465887b283eb 0x89c35581410542 0x27ac3e286df0dee) (w 0xf5c155854d07b2 0x6ac2298459006e 0x50636787bf089a 0x5fc76f8bf915cd))) (q (q (w 0xeca113c37f020e 0x1f12185c3b517f2 0x2c02487b3044e 0xdc1558141104e) (w 0x1efc226845308b2 0x9c41340378356 0xf6447687c5022a 0xdc3e487bf07ae)) (q (w 0x31d412340278556 0x9c3d985df125a 0x6ac3df80370f92 0x258c20c40278556) (w 0x1262a98b58806f 0x185a0a0c52d1e99 0x2edc53441ab83c6 0x89c3468b3e844f)))) (q (q (q (w 0xf541e98ba10f62 0xd82113c02707ae 0x1aea123c3d507ae 0x1f240858b6b2042) (w 0x1b7c373812b0f8a 0x12ac0b78597048e 0x14ac3ea87b1094e 0x10fc21d805900f6)) (q (w 0x9c3d685db0946 0x114c22c81410eba 0xf4c1ea87af089a 0xaae03d8be8848f) (w 0x10ec02c84a3044d 0x156c3d8852b0882 0xaac3ea8195048e 0xf4c3d781410eba))) (q (q (w 0x116422683d5004e 0x54c5d6419588a6 0x1b8457d82f682a7 0x91e31487ac844f) (w 0x6520d5c6e50355 0x1842155c7ad0c4e 0x1f141ec865107aa 0xd8612382aa861b)) (q (w 0x1ebc3ea80c91d6d 0x15fc7028dc50a02 0x361c3e343ff87a6 0xffc00a80d506c2) (w 0x153c19b8d9087ff 0x3d400a850101aa 0xffc3d983d3004e 0x15fc7d98500802b))))) (q (q (q (q (w 0xf4c1ff87b3002a 0xf3a00ac3610f8e 0x14bc11140f5860a 0x332c3e34015802a) (w 0x88e00a882706c2 0xbc0dc81811745 0xffe2af81b98d9a 0xd843e380270446)) (q (w 0x239200ac015104e 0x1dec57782810abe 0x33463e87450e9a 0xcdc0d98b7301b2) (w 0x375412b86b9032e 0xc3636e830c8447 0x1f1c05883fd104d 0x5600a87b106c2))) (q (q (w 0xdcc1c285d50f65 0x1f1436486ed0e52 0x9c00a85970b7e 0xf5c29344198dce) (w 0x2dd43e486e70832 0xf5e09580fd07aa 0xaaa15ccbb10571 0x1112155c3d700d6)) (q (w 0xaac3d784c50a5a 0xaae1eb805907a6 0x1f242cb88df0f89 0x1ebc0598d271b16) (w 0x5cc00a802703ba 0x5fc3d940278556 0x922013c2ab004e 0x7762ed8483055a)))) (q (q (q (w 0x1f1a124c30d0f89 0x6aa155c3611da2 0x92415587c907aa 0xf64123861d101a) (w 0x67457442478f5a 0x216042829d033b 0x1141fd813d146d 0x4a400d82c48557)) (q (w 0x78c001401b81b2 0x45443c42ad853a 0x37dc2968305117a 0x1cc004881912ee) (w 0x78c37286170d4e 0x395c459430d881a 0x3e4324804d1802 0x1362068de711a6))) (q (q (w 0x15a1e9c11d1be5 0xc1443c83d3009a 0x10346f388d300e6 0xf4c43c404d83c6) (w 0x78c10d8ad30536 0x15c026830c80af 0x379c03986a711a6 0x1b940f1840d0c2e)) (q (w 0x2cb44628ec10c52 0x84450a8360809b 0xc1416740578052 0xc3634487888423) (w 0xf4e276846507cd 0x377c4c789c711a5 0xadc059830310f2 0x20021eac2470396)))))) (q (q (q (q (q (w 0x251c17588bd0142 0x397430943d78dca 0x234c40086511cce 0x1b940cb83d7078a) (w 0x21e41f6801713ca 0x5c0e188bc802f 0x7041f680310422 0x27042ed40178052)) (q (w 0x1284251842b0862 0x3bd4069866d117a 0xa63288de70b1e 0x1ec07e84a10255) (w 0x84417d88bd00b2 0xa46e883050066 0xadc45986e5083a 0x91c1ea829109ba))) (q (q (w 0x3b04596841d002e 0x22cc46286291642 0x10bc5db8504802f 0x64c6f3858f086a) (w 0x1f8c43c8dd109ba 0x1e403d8305048e 0x2cb4001821500b2 0x22cc76088c50c52)) (q (w 0x2d041934029802e 0x263c4f882ff0182 0x22cc37281931ba2 0x1f8c14d887904ea) (w 0xa1411882b5053a 0x29fc17f40318522 0x8c415a86e5131e 0x34c1eb88d281a7)))) (q (q (q (w 0x1efc03c82190606 0xa1414888790062 0x22cc00b80290536 0x18a45908ec1165a) (w 0x1e45e04017918a 0x31742958c010882 0x3b0459680170812 0x8fa00bc8c50c52)) (q (w 0x45445e4029898a 0x234c10888790052 0xa640c8da50ca2 0x21e406e84110259) (w 0x2a1c18283030a5a 0x1e403d8361142a 0x2064204802900b2 0x3b043148017114e))) (q (q (w 0x3f6200bcb2d118a 0xc1410c8ddf037e 0xcd405d83c48053 0x13400b403181aa) (w 0xc2026c1e3002f 0x31ac3a540bb8316 0x10b429040d399fa 0xc1c1e441c38a4e)) (q (w 0xa44142823085ff 0x78c1828ab4864f 0xf1618282f686c3 0x8721eac29b0ce5) (w 0x23c3b7421d81e2 0x1a9c1c743d78a16 0x3f417a82fb06e6 0xe3e37281e314f6))))) (q (q (q (q (w 0x103c161801f0375 0x1d843b68331054a 0x3bc074824687b3 0xfee1c28e7c81df) (w 0x209c2a080b90a01 0x12cc03980790eba 0x2e621d8441097a 0x3d2207ccc30eb9)) (q (w 0x29441340f58736 0x13f45aa44198d2a 0xea42a4854b0d56 0x209c67d85f7056e) (w 0xfa45728c5d0386 0x136461b86e707da 0x10ae7338d408387 0x3c44db82070eb9))) (q (q (w 0x15dc41f42078aae 0x10b6154842b1986 0x3e221ac34510e1 0x662206c40d03ca) (w 0x10243b54441853a 0x236c235843c889b 0x330c3ae8d7d07d2 0x26d221ec2a909b2)) (q (w 0xacc61384090bee 0x1af44ae86f504d2 0x155c305843d0816 0x9a615484d90dbe) (w 0x33ec28e83150171 0xaa426c86df1986 0xfa4217840e862b 0x11c67d440f8552)))) (q (q (q (w 0x9a420784190816 0x70c20c42698dbe 0x8c415a80288387 0x86414682830396) (w 0x1042014c1e30436 0x44480d428d853a 0x136461b81c28223 0x102e5d388bc8387)) (q (w 0xad417a81db0461 0x662118cb05131e 0xfec43842b58522 0x86e0f1821a85eb) (w 0x37a2198c3311481 0x381a207c65103c6 0x90c10a44118dc2 0x1d4220441985ee))) (q (q (w 0x21c419c88b880eb 0x146421f4339917e 0x1b7c717442f888a 0x384402881f0887b) (w 0xa6c63782950822 0x1461cd83c904e2 0xd640a381db0871 0x166423784988823)) (q (w 0x1bdc31f804f0e2e 0x385c137404f8a9a 0x1b7c2e18579161e 0x109e29b842684df) (w 0xaec5c5863f06c5 0x23e465788750ca2 0x18fc1e585168873 0x1b7c32882bb1716)))))))) (q (q (q (q (q (q (q (w 0x10e417c843f91f2 0x157450042f990e6 0xd1a21cc1b501c2 0x72412883971c3a) (w 0x96471983d50ff6 0x18fc28b847b08de 0x11061828050868f 0x10e40bd8b5110bd)) (q (w 0x7c47ae834701c2 0x230c06083971c3a 0x11ec12c81c904a2 0xe7431f82c70a2e) (w 0x2162070c2470dee 0x7c47ae80e1049a 0xe5c4618e1d0182 0x11ec1ea81c904a2))) (q (q (w 0x96428b82c708de 0x10f41238c9b0c7e 0xbe436f86f7073a 0x210c2188e3c8183) (w 0x250469887ec81c3 0x38d442c41c98f82 0x38407e81c90fea 0x2347268251035e)) (q (w 0x15d421386730992 0xc9414a86410af2 0x35245088f750cca 0x30400985c316da) (w 0x1bdc12382f9087a 0x1e4217408d91f2 0x6047458b508183 0xf52070c8751c66)))) (q (q (q (w 0x18fc21e851708de 0x7c61bc886c8393 0x3840f88ed50391 0x3464d82a30d9e) (w 0xa070c8f90b86 0x1e4508829b037e 0x14dc28f40038636 0x39d20dfc41704a6)) (q (w 0x74c45188c101ba 0x6fc5de80031c2a 0x3845b6837304ce 0xe15188f90dbe) (w 0x10e452e832703ad 0xb7c1cf81eb0fde 0x21b40278e1d0ca2 0xd8c28b40e19936))) (q (q (w 0x10fa0dfc63f108a 0x3841d181bf0b1a 0xaec70e88f910e6 0x38636f804f0ca2) (w 0x10f466d82e90a2d 0xaec008863f01c2 0x21620dfc8f90ca2 0x27dc5a841c99dfe)) (q (w 0x6fc731861d213a 0x2db433286f71eea 0x170c50883250af2 0x1fec0bd8b50837f) (w 0x7240df8f71213e 0x19941b986f71eea 0xc942ba857916da 0xe5a0bdc5c31422))))) (q (q (q (q (w 0x11c1fa41bf837a 0x244ae80111c7a 0x842004c663001e 0x1032007c07303c2) (w 0x1adc43241c98ca2 0x114415d8f8483a7 0x18a446241d78ca2 0x36cc29b83c683e3)) (q (w 0x2f3c15d8a6f1f0a 0x93640c829b0ca2 0x94632b83c70ce1 0x3842129c1bd0429) (w 0x3044328bc1060a 0x19cc23a818116a2 0xa6c1d384bd1422 0xde443240c18dbe))) (q (q (w 0x20642e186fd1eea 0x1964060425989ca 0x37412c8f8514de 0xa6c6d984e51032) (w 0x3f452c8c348183 0x89a12ccd3301aa 0x2002113c65903b6 0x6fc169425984b2)) (q (w 0x9a133c30705fe 0x15c400680110026 0x16f459140278b02 0x2c0128856852b) (w 0x2c0128858858f 0x205c7ca42e990da 0x16fc25c8db485f3 0x27b413143258dbe)))) (q (q (q (w 0xd1e3288bcf04c7 0x3400980110029 0x16fc6a587370dfa 0x67c33c40158dbe) (w 0x225c6e087e086c7 0x440068246873b 0x29bc25b800d8026 0x1944223829b179e)) (q (w 0x12fc321866e8023 0xe8e23b800c8027 0x132c5578491079d 0x4943f183a78342) (w 0xa6c18289e71002 0x2a743a783a2878f 0x1a040a343a38a52 0xc1c14d858707a2))) (q (q (w 0xf562978d2487a3 0xf542e085bb0019 0x11e400643d5883e 0x14b42798a0f0be6) (w 0x7cc1dd8214881b 0x26741258009002a 0x346c1f085bf1422 0xa6c33886591b66)) (q (w 0x6f42b44009898a 0xeee0e082d88497 0xc0c0f0811d0225 0xc0c1b3824a823b) (w 0xcdc5b3424b8a9a 0xdf4083830a86cf 0x105e027800c8617 0x200220fcc030e1d)))))) (q (q (q (q (q (w 0x5fc18544278176 0x10be2c1800c8617 0x11020d3c1a705a5 0xbc400644318822) (w 0x1b7c37b88f904de 0xa8c6ff802284df 0x1d4440487748047 0x300c082801d0e96)) (q (w 0x26417e8b63025a 0x1d44404877085e3 0x10e65b181051af2 0x1acc178c0dd05e1) (w 0x107421fc17f087b 0x170c2bc82f8888b 0x23e40f58e6d001a 0xc6c0cb843c83d7))) (q (q (w 0xbe421f887085f3 0x84a17cc457083a 0x156c011443d839a 0xf9c7bb81ba8047) (w 0x20542b2823d0bfa 0x28640bb80c3057e 0x9a11ec0dd066e 0x111422b43e791f2)) (q (w 0x13ac26682dc887f 0x26a16ec54f1e66 0x153c1f382dd14ca 0x115c21f80dd1a7a) (w 0xbe42df86df0d66 0x229c13787f48137 0x9be4368337066a 0x5de1988ee902ed)))) (q (q (q (w 0x3ba43b181bb02a5 0x3641058bf71ec6 0x1dec1408c6d02ee 0x37341d9825707b2) (w 0xcdc0cb820b0d66 0x1fd40f588a702a7 0x227c42c81970062 0xecc11a831c8063)) (q (w 0xb0c00f81971b9a 0xa8c43686b30582 0x187401882df04de 0x228c4368457113e) (w 0x160c00a40318136 0x366c1d987f506e6 0xf9c45383370a9e 0x13146ca8d8b02e6))) (q (q (w 0x26c43680310a5a 0x8f445e401588ae 0x2074679403184fa 0x174446b80210f16) (w 0x1acc20e82030512 0x187440c855b099e 0x14341ae886f10e2 0x5422b843f10ea)) (q (w 0x863bc8280802b 0x278a00ac0151295 0x17dc00685c30f72 0x1b7c2a688f9009e) (w 0x6ee0de82b48137 0x26a0f5cb6504f1 0x63c006423d802a 0x34f429685830ae6))))) (q (q (q (q (w 0x1d40ca418f8b7e 0xc0c73f81a3037a 0x1d62df811d128a 0x9be1aa83511f01) (w 0x181c0b7848303d5 0x4304760855b0706 0x5420e809b02fe 0x398a04dc31b08ae)) (q (w 0x362c03a8ec1007a 0x14b400a841d031e 0xc6c04d823d08ae 0x26e30e88ac80eb) (w 0x33a049c0930ede 0x398c4b880cf8406 0x24e20f5c41d2182 0x254c17b828703c2))) (q (q (w 0xb4c0de898f0462 0xca416580c9051e 0x2e842cb81dd0906 0x5fc860855b02de) (w 0x7ac37082af0606 0x5422b80931032 0x214a00ac0750d62 0x5418d4093819e)) (q (w 0x2c404d8102802b 0x84a00ac075002a 0x227203ac2f30486 0x544a5409b9e36) (w 0x33e3e08840802b 0x33e06783950ff1 0x1fa0eec299203d 0x1b3c43041eb8162)))) (q (q (q (w 0x1d6409342038d96 0x36a118c6b30586 0x7ca06dc18108c2 0x9c40cc821500e6) (w 0xbbc00141f38536 0x38cc006817b011a 0x302001c3ad0e46 0x36cc20e80030046)) (q (w 0x33c86080dd0536 0xe00a84571cc6 0x5941fe83df0299 0x541d680dd0006) (w 0x5cc06e82308007 0xc1422083cf0652 0xa6c00186e10736 0x246c54003802a))) (q (q (w 0x107400181eb0066 0xe4a5801508ae 0xa6c17f81bf03e5 0x2620e80b3060e) (w 0x19643388acd02a1 0x23624e8661028e 0xc14d83070012 0x49a001c457002a)) (q (w 0x312004c12d0872 0xaec0068a6f051a 0x217200ac6f711f2 0x30619b871f0e42) (w 0x33e42b812f10b9 0x1b7483783cb1261 0x22409881518ca2 0x33c0f186130d22))))))) (q (q (q (q (q (q (w 0x4c680a86510dba 0xc098871f0111 0x38415d8b8a8263 0x386328887911f2) (w 0x21920bdc1310cbd 0x73436e8323002a 0x19440bd8da503c6 0x36940f180c10006)) (q (w 0x306001817b0ca2 0x297406e802301c1 0x10746d280c110e2 0x8e001865102f6) (w 0x3060f1858f02a1 0x15e448a83291b71 0x101c0d2858f001a 0x274c7908d4d039a))) (q (q (w 0xdcc0608e4b10b6 0x20644558e1d1cee 0x30600186510086 0x1074060871f0061) (w 0x21ba018c0230262 0x8c018887107fa 0x1c3425f800c8047 0x16fc6a4869f068e)) (q (w 0xa440094031888e 0x1a7c399845f057a 0x194436e81e30c26 0xc405888b08027) (w 0x1cd431987da8183 0x3bd41a38275053a 0x194436e80c1098a 0xc01180310162)))) (q (q (q (w 0xc01180310a1a 0x3060b08c1c8047 0x3b6c35381e70139 0x78c1b088130122) (w 0x32048c39b060a 0x27632882bb0626 0x1c1c2e986eb2071 0x18dc04e88190ab6)) (q (w 0x19ac537906b0946 0xa6c3288345179e 0x38601186b10006 0x382098ceb70fa1) (w 0x8e00180230022 0x23e402782bb0019 0x3860268864809f 0x1a440e084190ad1))) (q (q (w 0x285408e86130492 0x5ee157830303c6 0x69616b8497103d 0x82416d80ed103d) (w 0x36143f68353034a 0x5bc2cb8b4506e6 0x77c34f86910d4e 0x65c0e48da517ce)) (q (w 0x5ec429885d1636 0x1c8c328804f01c2 0x69601180030dba 0x9220dfc30b10f1) (w 0x6fa0efc07300f2 0x13e436e8651009e 0x79e00181a50046 0x8c328804f0699))))) (q (q (q (q (w 0x79c43880030dba 0x263c6ef41a5834a 0xabc18181e30496 0x79c18580be83cf) (w 0xc021881910de 0x2e4a0f3c1a50046 0x106410c82d300e6 0xbec6ef898f037a)) (q (w 0x1b74157830303c6 0x7ce185885c83d7 0x14c3488b930b21 0x377c6f38613131e) (w 0xabc18181e3081e 0x194401186dd1636 0x55442d40538006 0x8c001805303d6))) (q (q (w 0x79c27c81e7034a 0x5560f5865e80a7 0x55432f841d0125 0x8c001805310de) (w 0x165c1704053834a 0x224c0f5885d19ce 0x22ac36688b70c4e 0x8c00181a500a6)) (q (w 0x1944537809c80a7 0x128c5d040938536 0x18e45e78173049a 0xc1c14d83450cc2) (w 0x8c00186dd00a6 0x276614841680a7 0x3140b9815b04dd 0x19a431b80b10a1a)))) (q (q (q (w 0x93c1908319097e 0x19a419389831ee6 0x12fc53789ed068e 0x27440c880f001a) (w 0x1b7432884470062 0x4402980230006 0x28da011c00300a6 0x39141c6811902da)) (q (w 0x1f3a029c8ff0b46 0x308c00c812b019a 0x6044208d63020e 0x3f1208cc2a30d9e) (w 0x37545fb8ba30366 0x229c19b820b1bda 0x223c348819702a2 0x1b740f18da50c26))) (q (q (w 0x21b4328889f0d66 0x55601180030126 0x1dc410a8b4b1829 0x82c1bd837504ea) (w 0xc240cb8dd51b9a 0x383c1f781af003e 0x216400a88a7066e 0x1b74049886d02aa)) (q (w 0xc3288023113e 0x139c0868ec6802b 0xecc10583730446 0x65c45389f3066e) (w 0x184c04788a107ee 0xb340f1886d1bce 0xc328889f0dba 0x7e0118015113a)))))) (q (q (q (q (q (w 0x33448d8eb114ed 0x43c47f859701b2 0x216415182e11e86 0x5444e86cd003e) (w 0x5600180230c02 0x33448d825d0285 0x23fc7a1810f01b2 0x5fc062875a803f)) (q (w 0x184c1eb880f0d3e 0x1804442885903c6 0x227422386510dba 0x54008886d0062) (w 0x21b200ac0230006 0x1c8c0bd8859007a 0x194402788a70126 0x8c00186dd002a))) (q (q (w 0x263c1938252809f 0xc0c0f18ddf073e 0x13c04d410d855e 0xc00a810d10b2) (w 0x23ea04dc023113e 0x12fc17283472072 0x203c3ad811706fa 0x1b7404d8447013a)) (q (w 0x2164027889d0d9a 0x8c0018015021a 0x227c4bc82e08137 0x2f3c00881730946) (w 0x21b4183829b0cc2 0x13c44e86cd0136 0xc00a810d10b2 0x27241d940038046)))) (q (q (q (w 0x4440fb4015876a 0x297c1be81cf1a52 0x8e36782a3014e 0x1d2c6018f630029) (w 0x3fc08280630e8a 0x560c08127025a 0x1d12027c33b054d 0x37b405e405d80ba)) (q (w 0x26e23981b880c7 0x18a45a48e1d1189 0x29e1b9809d8006 0xc0bf804f076d) (w 0xb34439404f814e 0xe0c02484228223 0xc0c08b9902de 0xd1485640a7814e))) (q (q (w 0xc02780a710e2 0x28842338674809f 0x33940b240a78ab6 0x55683d8002822f) (w 0x19447b982631de9 0xc45a4415b898a 0x22420b7c00302db 0x18b40b7810302b6)) (q (w 0x2c40adc0030c4a 0x1ffc027c373009e 0x21941cd887882df 0x2f9c348815082f7) (w 0xc3148889118a 0x2cc471809c834b 0x217c08888750736 0x18b431287230672))))) (q (q (q (q (w 0x2ca0d9c0030c52 0x22e4430887507fa 0x594001862d0c4a 0x44442f41b38366) (w 0x4460d980030c52 0x2d2400141b382de 0x27c65688188373 0x222443984090d22)) (q (w 0x379c30989cd1282 0x13c4e981cd03f6 0x1b3c35880030c52 0x194436e816f0366) (w 0x142c04b404f8372 0x45c0f3c003013f 0x5540b7804f022f 0x1314792404f8366))) (q (q (w 0x1944018885f1122 0xc314862d0372 0x55602780b102b6 0x362c0b990a116a1) (w 0x18940818abd031e 0x40e0aa804f0006 0x2c408180311159 0x13e0018629009e)) (q (w 0x176c10784a50c79 0x1ed405383af0706 0x1dd43a487770f3e 0x29e358855b175e) (w 0x246a081cbf71ddd 0x9dc05340c18182 0x1ac42ad8bc304fe 0x28e0518770814f)))) (q (q (q (w 0xc31481a510bd 0x5560018629115a 0x2741b989d303cd 0x10c0aa86cf115a) (w 0x13c0ff86290372 0x18a4053409d8006 0x44404e8003009e 0x1b3c06089d28223)) (q (w 0x156c08880a7022e 0x13c0ff8629013a 0x276001907b0006 0x2062053c00302da) (w 0x29e00180a702be 0x9dc053817f0205 0x13e001804f04f6 0x2c4027803102c9))) (q (q (w 0x13e0018b49013a 0xedc105825700c5 0xcdc0c38db906ee 0x3d8c02e812a80c7) (w 0x1764b180cd1a86 0xdec1ba833707e5 0x29e1bb80bc813b 0xa05ec33703ed)) (q (w 0x522001c04f0eaa 0x1245cd8ba31bda 0x6040358a530302 0x316420f8d34809f) (w 0x3bb2060c1970546 0x3e9c445410380d2 0x41407f80650e96 0x1acc6018127025a))))))))) (q (q (q (q (q (q (q (q (w 0x44631788ee81ff 0x23e460c85750019 0x29a08bc6df1936 0xecc59382571bda) (w 0x29e19b89f30416 0x2192072c33d01c9 0xcac0604149837e 0x3060cb8943100e)) (q (w 0x55642b803d1131 0x56e42e85ab0fd9 0x21c20afcd331001 0x644072416d83e6) (w 0x9d402c821281cb 0x25744c083a882df 0xaa4295842b085a 0x215c0318852830f))) (q (q (w 0x63e5a5891a80c7 0x1af415989b5184d 0x17dc4ae86f5030e 0x14ac34a8d6f0a3a) (w 0x155c08b84d90dbe 0xc6c1b38e628323 0xc86081171d82 0xea437e84c0834b)) (q (w 0x267428e8e6301fa 0x1cb422b852b177a 0x80c26c86df034a 0x64422b41a58006) (w 0xe220c8c003034a 0x14ac28e81870b56 0x45c76084d90dbe 0xf432f41a58006)))) (q (q (q (w 0x2cb458d81b38126 0xc08b81911772 0x350c081812a8323 0x3fc10580d9019a) (w 0xcdc4f983b304ae 0x40e43880ff82fe 0x115a0afc15f1179 0x2220d2d0c1034a)) (q (w 0x197c27383731baa 0x2ee40f18613002e 0x1b7c0d286510126 0x2260018191022e) (w 0x23bc16c81c11781 0xc0c15785570b4a 0x3241dd41a5823a 0x3f408d8127048e))) (q (q (w 0x6e608e8303055e 0x136447786f50a4d 0x3cc1dd41e78aae 0x4740f3811b048e) (w 0x7b42ab82af0606 0x1b7c00181910112 0x1bfc19382508113 0xc419286570e66)) (q (w 0x1b7c044802d0a52 0x2f2044c00309b2 0x18b4044409d813a 0x45c0e98088817b) (w 0x13c04441918006 0x21ac367809c83a7 0x1acc04481d310ae 0xa4c50287d6813b))))) (q (q (q (q (w 0x74c42b87f306be 0x7d404e872d0456 0x22436f81910b56 0x2745dc8b48813b) (w 0x226204ec0030112 0xc08b80890c5a 0x74e044804f0323 0x36e400a827b00b9)) (q (w 0x21ac19b81971b9a 0x560c8808903a6 0x23d47388a8b176d 0x1fcc1af85890116) (w 0x112c02785ab0302 0x1ce437e8657001a 0xe6c7ba822b17c2 0x1b7c0c880150e5a))) (q (q (w 0x5604e80030112 0x57c027c5ab20f1 0x2ef428e80fd030e 0x136436f80150a56) (w 0x5600181170112 0x430201bc17f006d 0x17605e88931772 0x22200ac003002a)) (q (w 0xa00ac015013e 0x2af200ac01500ba 0x5401680890062 0x326c43240158006) (w 0x17142e1800d0006 0x326c0df4031802a 0xc42e285c3001a 0x57202ec003002a)))) (q (q (q (w 0x37d4095880100b2 0x60463881070fc6 0xc402e8c9b117a 0x342df85970006) (w 0xc600a85c50b86 0x170c0068c9b0005 0x92202ec0150b8a 0x104c34881350bea)) (q (w 0x19446f386130a32 0x109c2c48d7303c6 0x170c00686df0006 0xc402e87230b8a) (w 0xd3c12c4089802a 0x24c11380510652 0x22443c817b060a 0xc416f805d117a))) (q (q (w 0xc600a85bf0dbe 0x1740a480931ae5 0x694049843080a3 0xc018805100ba) (w 0x18c42e40318dbe 0x5fc05381f280a3 0x399476e405d883a 0x250c0248ba3024e)) (q (w 0x21c40c081071846 0x14436782a300ba 0x170c006845d0b7e 0xc420e80150b8a) (w 0x12402c866680a3 0x56c0c0815d1746 0x165c42e82b10fa2 0x170c006845d0b7e)))))) (q (q (q (q (q (w 0xc420e80150b8a 0x16fc860405d80a2 0x10a40954063802a 0x18c044c1070302) (w 0x165c028809300ba 0x4140914051802a 0x604096812b019a 0x1940ec849e80bb)) (q (w 0x2e8c024879b00ba 0x165c006845d0302 0xc400a85c50b86 0xc400a85bf0206) (w 0x1e6c24f805c80cb 0x13441188ba3019a 0xf2403181730652 0xe6c14d809301ea))) (q (q (w 0x165c0288065060a 0x17142e1800d08ba 0x115a028c031002a 0xc420e8b1b0366) (w 0xc7c07982468063 0x1cbc2a282270236 0x47408685f711c2 0x136436f80310606)) (q (w 0xc0288557002a 0x36a401040318c5a 0x3c741db83b30702 0x12419b8bf70416) (w 0x146204843a8043 0x542e281d71d81 0x8464d889880c7 0x3422e85970bb2)))) (q (q (q (w 0x5400185c50b86 0x78c6f340218062 0xc4010886a80cb 0x3244dc812c8043) (w 0x17642a784a30a02 0xfa429585970bae 0x17142e1800d0117 0x860108003002a)) (q (w 0x61c027842710f1 0x32409380fd0a46 0x1b7c2eb854f0a02 0x35f4295859709b2) (w 0x34010888907d2 0xc00a85c50b86 0x8404984568043 0x61c6488b9c809f))) (q (q (w 0x18c25e85ab0876 0x13c2958d7d07d2 0x17142e1800d0006 0x22240108031002a) (w 0x17142e1800d0116 0x442010c003002a 0xc0c08e81b901ca 0x155c36f886b02aa)) (q (w 0x6040108b211132 0x170c0068c9b0062 0x13e00180150b8a 0x3243f9849d04cd) (w 0x215c2eb88410ac6 0x2264027829b0166 0x170c00685971936 0xc0c080210b8a))))) (q (q (q (q (w 0x142c04b80150062 0x91a027c1810042 0x3c4235895d0622 0xfa46b288db014a) (w 0x13c29586951afa 0x1b7c0c080210aae 0x342df800309b2 0x8600a85c50b86)) (q (w 0x61c02c807b090d 0x224c29583151d2a 0x342df80310042 0xc00a85c50b86) (w 0x542df907a809f 0x9a2027c04f0042 0x224c295804f040e 0x16fc2e280310042))) (q (q (w 0x19fa00ac003002a 0x2542010c2a107ba 0x406a018ca91147a 0x1acc1bf81f70592) (w 0xb12027c2010d9e 0x22e2031c2c320ae 0x53c1d1408b8306 0x32049caf705c6)) (q (w 0x2761de806d052a 0x21b4438855b10f1 0x112454f8126813f 0xc144f340a5820e) (w 0x16242bb800c814f 0x1154202816a817b 0x3d6215807907da 0x1e40cc8bf31b7d)))) (q (q (q (w 0xea42314103848e 0x1b6296806d1c5a 0x1f2056c0ad1355 0x15ec006407d8812) (w 0xc140ef8028821b 0x1c8c1b082b70223 0x48e78f8362822f 0x4d618281e30429)) (q (w 0x37820a4ce6d1229 0x388c72e414f8afe 0x379c2c786130d4a 0x556370865103c6) (w 0x91a0adc2290bad 0x22aa0aec07900e6 0x12c20d415f874a 0xc3c7a1404b8876))) (q (q (w 0x1dc4785818e82d7 0x3d0c06c805282f7 0x60e3b788ca80a7 0x61e40080610fed) (w 0x63e4598d0510dd 0x13a0c8c17110dd 0x28a027cda70202 0x229a051c6b30662)) (q (w 0x76c17b41a585d2 0x6460c888b28367 0x32406e8af71151 0x2c01288668373) (w 0x1fb409287d0837f 0x1ff409287e083a7 0x1acc7bf82c2824b 0x7660b288b483af))))))) (q (q (q (q (q (q (w 0x76e42d801510cd 0x15c6ec86a71bed 0xa6c1828211042a 0x54457405783c6) (w 0x107422b41df919a 0x10746b58b1a83cf 0x7b66b5886483d7 0x15c6298115116d)) (q (w 0x22b40f3862703d6 0x1bec19341eb8c4e 0x32cc23687170ce6 0x1b0439e857d0f0e) (w 0x3820f9c41d0276 0x320f9c1f31ad6 0xa7461984950b72 0xbac64a87fb0fbe))) (q (q (w 0x78c02b82730cbe 0x1b8c58e8d6b1636 0x1acc313841d0276 0x79c0f581f3165a) (w 0x54456413b883a 0x189c20e8b1903d7 0x234c00a88b283e7 0x4ee09d81f283eb)) (q (w 0x5ac43281e3128d 0xf320b5c50b0306 0xf1c38041f3877e 0xf5c0b588bd1e0a) (w 0x1a7c7b9416b8276 0x1b3447f836506e6 0x142c0c186510dba 0x21943d0806483ef)))) (q (q (q (w 0x142c0c188d303ee 0x5fc34f80c480cb 0x4420a800d10f2 0x19445e8447101e) (w 0x5ac46986dd0ca2 0x4ec28583d70306 0x35ac4304065883a 0x1963168064818b)) (q (w 0x246209dc13d06ad 0x23742a9848b04c2 0x173c2f2842120e2 0x1acc37686c90b52) (w 0x1946b5885d02d7 0x22ac02b82f483ef 0x1940fb816b1172 0x58c43741f78c5a))) (q (q (w 0x67c0d081d282c7 0x19c4497812283a7 0x48c26581308247 0x216406e8a550fda) (w 0x4c614d81d30746 0x218409883fb10a5 0x7dc0328d6b10b6 0x15c1d381248263)) (q (w 0x49614d80a7060a 0x67415680870395 0x1a43e9829d010a 0x584068408580b2) (w 0x2147618087825a 0x21b406e8a550fde 0x58c09288750782 0x4c40fb86c900ca))))) (q (q (q (q (w 0x21631680651dce 0x21408485b50275 0x21ec00a886e810b 0xb3402b88b481a3) (w 0x37b473280a4824b 0x2240c0859d0b4e 0x76c36782a31846 0xf32044c0d1024a)) (q (w 0xe8c454835b09e2 0x200c04488bf033e 0x4940ed86cf1222 0x76400a80d10536) (w 0x10740ec80151106 0x22604281df00ca 0x2964558015117d 0x22419b803701fd))) (q (q (w 0x409a403780ca 0x233402983fd10ce 0xdcc0f983ce80a7 0x29c0cf886711fe) (w 0x200c14d8053117e 0x14e38188cd10f6 0x4aa044c09b1171 0x19f42d18181143e)) (q (w 0x10d4044409b8212 0x14441c682aa81ff 0xa8c47f8c230de6 0x15fc6a288610b2e) (w 0x1ff41ce80a7033e 0xc084841d10ea 0x3f0c029809b01fe 0x19401b86cd010a)))) (q (q (q (w 0xfe422e8d0a814f 0x165c2e08511001a 0x29c22380111892 0x4f4029809b01fe) (w 0x1947e185ad0212 0x14e01b86cd010a 0x82c06683810ef9 0x40c402f83b3076e)) (q (w 0x39840bf8e91027a 0x19402983370212 0xde311862d006e 0x14e294857d0139) (w 0x24da02fc2a31d51 0x30d2032c64d0726 0x2b9a042c32b054a 0x3164387409d8666))) (q (q (w 0x540dc40a78546 0x2fe05f886481ff 0xd61a0803503ad 0x496403823b1281) (w 0xccc35980951b39 0x46c15b8f50812b 0x9446241318dce 0x22c3fe4025916e)) (q (w 0x16a451e408b9196 0x4160828126826b 0x227a09dc1911155 0x2854088413d834a) (w 0x78c45a889b0223 0x2f5a048c3050122 0x226c45481618b16 0x22fa0b1c8b51006)))))) (q (q (q (q (q (w 0x7d409d8015037e 0x110c270815c8323 0x14b4262806f0a3a 0x231a0cec4090dc6) (w 0xac06241b983d6 0x215a062c8cb10ea 0x216a0e5c86b00ae 0x21820e9c86f0056)) (q (w 0x75e46588750056 0x7ae438805710b9 0x175c064854f17ad 0x3f42cb81f3824e) (w 0x275a0fbcc011772 0x4e609c8e770caa 0x7fe1bd8d710ea1 0x312101ccbb05c5))) (q (q (w 0x22a062c037002a 0x31606280bb022a 0x3f42cb818103e5 0x5720f9cc011772) (w 0x72a014c029142a 0xac42c42079ad6 0x1a14031420990da 0x1924392872b026a)) (q (w 0x37c2a38be50b52 0xa6c3f68f591bf6 0x1b2400a86b30056 0x1a447e9905a81bf) (w 0x247c13981ad0d3e 0x37406f87ef14ba 0x7cc6b582091b62 0x15c0f641ad802a)))) (q (q (q (w 0xdc10381ad10f2 0x2202bc115018a 0x2606e809901c6 0x223c44a80e382fe) (w 0x21ac05d87f30126 0x6b644c8893058e 0x7ac231829b0339 0x7ae0d684091ad6)) (q (w 0x133476180fd1245 0xf6c11f84ed00b2 0x4f40a084c501ba 0x7ac45e852d005a) (w 0x5060d684090d66 0xc5c0e6859718d1 0x2e20f5c37f13aa 0x2ee4295885d18ba))) (q (q (w 0x2e62048c01005a 0x2a0c1b681390019 0x227c3fa88590273 0x217c09c87fa83db) (w 0xdc0f680e3116e 0x2ec0f580e10172 0x15c0d684090282 0x68a02bc037018a)) (q (w 0x24c1d18e2d053a 0x226a049c4d9155a 0x2e601b801503e6 0x7d405c83791151) (w 0x4e602b81df002a 0x21ec09c809103b5 0x77c01b801503ea 0x7fc096413980ae))))) (q (q (q (q (w 0x264085810102f6 0x22a417e894301ba 0x540ef80370172 0x7a45cf4099832e) (w 0x10246008bb90a56 0x22a40cb80088173 0x6e434886a50172 0x4e404c81db0356)) (q (w 0x5444d840903ea 0x2602b81df006e 0x16403d8fb70fc9 0x3fc06884c5047e) (w 0x226c00488bf037e 0x5402b81df03ea 0x27ac0e94009806e 0x1c8c00488b3006e))) (q (q (w 0x57457e4057822a 0x1b0405081a9048e 0x38c456407b8a5e 0x2ec3fb807b113a) (w 0x22ac01b8891115e 0x2445980570276 0x1ee18581d880af 0x22d400186c102a1)) (q (w 0x26403d81da8133 0x2445788b300ae 0xc14550838e8013 0x1b3443c8ed1017e) (w 0x271c28581830e46 0x7e00f800880af 0x21e400f8117017d 0x60c106805711a6)))) (q (q (q (w 0x241eb80370a16 0x1f8c219840a803f 0x14440c981970b2e 0x28dc78380450256) (w 0x364066891b06f6 0x61c7a1810f11fe 0x11628588190176 0x72405e80ef02a9)) (q (w 0x2fc03dc1e313ca 0x7c05d8187008a 0x83440c805711a6 0x2428583d70306) (w 0x5843fe4009806e 0x32406e80d51146 0x11600a81d6803f 0xccc0f78dcd0115))) (q (q (w 0x7c0928255008a 0x226a022c8971196 0x15e01b80151ad6 0x5444d809d0395) (w 0xdc004804500ae 0x3546b5816280af 0xdc09280c901ba 0x22e00480150a16)) (q (w 0x164226818110b9 0x14ac01681270252 0x1fb204ccc0101fa 0x354534897518ba) (w 0x14ac36080990192 0x94439409989b2 0x6dc4508db110be 0xf1205cc33f057e)))))))) (q (q (q (q (q (q (w 0x37c42940bd9fb2 0x1924031872a81bf 0x37c0f180f90042 0x6042d4812701fa) (w 0x102405c821f0d66 0x13142064021808a 0x214c3f68f15033e 0x674438406390ba)) (q (w 0x78c0d586a7017a 0x8cc05c802100c6 0x8602284090dc6 0x5401080dd0411) (w 0x11402b8099013a 0x8604580370012 0x14ac2268079173d 0x37460140639802))) (q (q (w 0x3440bf80631152 0x22c01081db0122 0x11400a850b00ae 0x7d2010c0370012) (w 0x84070850b1ad6 0x860048037008a 0x22d40c7860f1159 0x374684889d1ad6)) (q (w 0x60c0478009024a 0x74a022c2a30042 0x23c01b8723013a 0x15c85788b480af) (w 0x8cc047804510b6 0x11601081830012 0x36406681431235 0x87c7a1810f11fe)))) (q (q (q (w 0x13405f40579166 0x840c1804500ae 0x7ec0d840098012 0x225c0ef801f1282) (w 0x224a00fc6cf0a16 0x226c435800b13d6 0x13a010c037002a 0x8415186b303fa)) (q (w 0xdc00480151136 0x3745c681b88043 0x21ec0c881f31152 0x35ac185850b002a) (w 0x2401b801f0042 0x7c0158856803f 0x224a010c037002a 0x812022c0370406))) (q (q (w 0x45402240418082 0x2d8c0828082808b 0x223c026c0dd02fe 0xdc010886b008a) (w 0x336427f40218012 0x37421b885e809f 0x121409a877080af 0x17945cc80798ee6)) (q (w 0x15642a88181172a 0x216406e906500ae 0xaa045c6c9006e 0x1e2048c015006e) (w 0x16a45b28b9908c2 0x41940c08b950bca 0x22c048886d01ba 0x17ca03cc6c9006e))))) (q (q (q (q (w 0x288c262825b02b2 0x217402b852d0a9e 0x15e06e801510a6 0x322a045c0150055) (w 0x1bc29684c5077a 0x4f402b808b10e2 0x102401b809900f2 0x1be0cb81f680af)) (q (w 0x217405d8c5d009d 0xb429586c100de 0x45402b404f89b2 0x7c06280210012) (w 0x14b4831879880df 0x1e63fa889f0fb2 0x22e0bf8fe51ddd 0x2ec7ff808500f2))) (q (q (w 0x1040414085809e 0x64c13f8a630256 0x374066807900ce 0x13c05d806f010a) (w 0x24062802100ae 0xac43d4021803e 0x10628581db002a 0x1b0462e8cd70a09)) (q (w 0x15e26c8c010a56 0xf6c0dc81b5144d 0x65c096805917d6 0x15c45480dd1ffe) (w 0x540ef889b03b6 0x1c457a406f8a16 0x1bc45f852d150e 0x22a406e8fff0fca)))) (q (q (q (w 0x76c204804100ae 0xdc01081df1136 0x7c28580150012 0x11406e888e8043) (w 0x215c015886b1eaa 0x21ca020c015006e 0x18a4022c85f0056 0x37403c406f802a)) (q (w 0x7bc0278cbf1b9a 0x1bc199827b1eaa 0x2401b80c50082 0x3d52020c021003e) (w 0x34402b88a901ba 0x77c44d81db0056 0x5428580370082 0x7e0048021003e))) (q (q (w 0x7c010c1f10011 0xae5c688ac803f 0xdc020c72303a5 0x35ac00f8183011e) (w 0x1f6c26382d4809f 0x2ec3fb852f1ffe 0x1a946a3837080af 0x15c0648d5f00aa)) (q (w 0x227202bc6e50a5e 0x4544558057009a 0x246b5885b009e 0x60c0478037041a) (w 0x364011404d803e 0x22d40b286b30056 0x54442d4023811e 0x22d400186c10046)))))) (q (q (q (q (q (w 0x60c004804d011e 0x1dfa004c021003e 0x7e00a86011ad6 0x54010c61d0089) (w 0x7e01b8009003e 0xdc02089eb03b1 0x7e00f81d9003e 0xc0a58ed10411)) (q (w 0x7c285804300c2 0xcac053401f806e 0xdfc6d380950766 0x32406e81628047) (w 0x23544a180230182 0x8e00a850b032e 0x652015c115003d 0x14ac4108c371aba))) (q (q (w 0x22a2020c6c109b2 0x2ec401804105e2 0x8c015889b03b6 0xdc359850b002a) (w 0x8e00f81970012 0x3164199832b00bd 0xdd402f40418546 0xedc1d989cd046a)) (q (w 0x65c35980c10082 0x522020c2a318b2 0x1b040c388b50b16 0x2ec02080bf00c2) (w 0x116001814a8083 0x24011802b0082 0x7e0048625003e 0x8e43582c71125)))) (q (q (q (w 0x1acc18690051459 0x2dc1e9402b81ba 0x1d9439f878d01a6 0x374359802b0ebe) (w 0x1c8c6b580208057 0x2c403081a48043 0x342020c27d0276 0x10428580210322)) (q (w 0x14a401680928043 0x180486088a1009b 0xdc00f8021075a 0xaa027c0090c3a) (w 0x49c096801d0076 0x13c0bf80dd0d66 0x187401b801f0042 0x2430e813f0012))) (q (q (w 0x22a200fc0090c4a 0x5444d88bf005a 0x7c74e80088043 0x7e2d180da8013) (w 0x226a015c16b0011 0x1fda01dc891002a 0x442027c803002a 0x22d202bc30503c6)) (q (w 0x4640ed8057022e 0xdc01d81df01a2 0xd2409540578056 0x66402c8dd51286) (w 0x37340d78275046a 0xeb416f8e0f0612 0x1be0cb8009066e 0x18e00a80631151))))) (q (w 0x18c0af807b1169 0x15c38f806f03b6 0xdc0ef803b009e 0xac00485ab0b9a) (w 0x57 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139649050722388),(1,2089172),(2,1135024766794563636),(3,25389360799403214108672004),(4,1015861),(5,139103321989175),(6,14631420108),(7,905329640255578152),(8,1148544913673560104),(9,9408879932813133660200),(10,2089175),(11,138550747381884),(12,2147663877),(13,522446697188737029),(14,522464289576001541),(15,6913007703),(16,968343195560345672),(17,1139520663330553920),(18,869295341718765664),(19,1139534415615680718),(20,4685768993416072289060537477013544),(21,459420494077534248),(22,123709488275657),(23,68725987008584),(24,314467903286734919235539517484),(25,123708011634760),(26,68723033874452),(27,598069),(28,8117540287063797243956),(29,109959619199048),(30,8389140535),(31,9335065928875231330390),(32,1139528361791193152),(33,8322211925),(34,139102583947390),(36,68725987041312),(37,69521204585165703364550852),(38,9335065929424987226152),(39,85770363387932),(40,8523368657784785150148),(41,1139534415682789589),(42,1013427027905683604),(46,3579091738147884015624),(47,31131979925116371207553045),(48,16980287575),(50,69827377815599),(54,1139534415212912816),(57,110510113611816),(58,472950223541218124266982146088),(59,531478088451285014),(61,77077544355571897531080744),(62,8523409190731657060485),(63,1013427578131193942),(64,46731190476808),(67,4686036009548377128968),(68,1035951067986968663),(69,4685855836428573179945),(70,77076437460848885408071732),(75,53332085735465),(77,6510272585),(79,9298167936027263213632),(80,1013427027636887685),(81,309501634506926831462602833924),(82,123153758814294),(84,959372835784204340),(85,3210017225841173512199),(86,626465670110189518300896690377),(87,40134926114836),(88,15100207189),(89,106115153592372),(90,1013427576855248936),(95,117659959001142),(97,46733271146501),(99,954848891298914397),(103,1008916279908278326),(104,105561572687936),(114,563013731605815325),(115,86321663205428),(117,117107988783156),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,65289927318518902627016744),(123,9298113876332685008950),(125,972894630923362356),(129,557138307089100190409538191400),(134,1013431426824708302),(137,7932928714642998607924),(138,8523620417),(139,77077544301524303955271720),(142,968374534258720808),(143,1135023664799686749),(144,20770952164725169343903549225187819524),(145,571996307901913836053288968317),(151,6510256201),(152,7932969247590541787283),(153,7822239228153448603702),(155,8080498149338322731155),(157,963838496421363776),(158,954831297166606400),(159,16980295780),(163,106115557081140),(166,963886880704430134),(167,1013431976244879517),(169,4612136431720801411112),(171,4686035998007196393489),(173,307038449662293218941051600924),(174,110510717607976),(179,14362787863),(180,69827377872919),(182,123158188703840),(183,6789149506826500636681),(184,1139534415145738326),(187,2535588432771522699445232151658516),(188,35736074240020),(193,126458199507046),(194,69827377872951),(196,8523276338),(202,7932757550916841308200),(204,828759099466383400),(205,7933059331129169125523),(206,69823768085962437826183208),(210,1013426472713093184),(211,56826302662370708131577884),(216,38387748452092991066390565),(217,74355948497810652570968104),(220,8456536150),(221,828757448319205416),(222,95118829191208),(224,90718635196456),(225,554662427527168882059179196468),(226,19647073895251010994216966),(227,94569074032681),(229,69823399083456042134585384),(236,117656200593472),(237,100064014549046),(238,58337681405931762861875240),(240,100616522227752),(241,127005875298344),(242,127004801294376),(243,1884233),(248,16912449577),(250,138546921832534),(256,571987392802971689),(267,105565532897321),(269,8523224525002375233576),(270,7859182271294428389428),(272,572025875709927444),(274,1008923972798693431),(278,5172623587369781923486450288853084),(279,139102986395700),(284,47833654992913),(288,990910679572701236),(290,9334921797192131969076),(291,9798992004),(293,1139511322648936488),(306,869298094524981408),(309,10773362433999937773572),(310,7896075727001489162325),(321,106114751782952),(322,11879702568),(325,864791192536801344),(333,12953460776),(334,11879456808),(335,531472590289100822),(343,12282388532),(348,314473646569677673129035759632),(350,1148541615004549206),(351,32988905898004),(359,869295894293446696),(360,1004367593928802326),(361,846777896022474804),(363,9002857885867223187508),(364,9002839868169239298100),(368,9408879931159504150583),(374,4899397649),(383,7121298999746991915048),(384,562985691509088288),(385,101717106917416),(386,106115288719400),(387,106115287646248),(389,532535),(397,15436611648),(403,12483698728),(406,14905261979620708974621),(408,563013729055580180),(417,1013428127953821748),(421,37478951172067865758367772),(428,106115557072948),(429,869298642468118583),(433,8301904132362797957277),(436,139100905775156),(437,1008911878170869847),(439,77078282130749906077515828),(440,117112150016204),(455,571983915489628312953298804776),(459,140200686117036),(460,140203235270695),(468,981902929958609095),(469,16040058967),(472,4612235521357964099629),(476,4095636603756207259692),(480,1013428127954108480),(488,9298199450777146523688),(490,1148541614333436064),(496,1148544913673625793),(497,68726255427661),(498,8302030245798761463872),(501,19608181959033434067323578772849999876),(504,563017027187785773),(506,64080743203954847623741572),(511,68725987057751),(518,8744770119065946103968),(520,9076667382909312073768),(528,4612235521360111845453),(535,1013431426824650909),(542,6789194542828612812839),(547,140203236532443),(548,224306412503116),(551,1008923972798693441),(555,1884360),(557,572025878663061551),(564,572025878663118877),(568,4686036009551196028975),(580,69827377619015),(581,69827377635407),(584,13960208573),(585,8523595831),(587,9002857885867223064628),(589,2140029502324369170438),(590,106115556941876),(598,436896997912944672),(602,9335065932723589333078),(617,53332018651165),(628,139101174472756),(631,50583239688212),(636,68725986992183),(648,51682885550102),(650,869298094524833937),(664,562985690569449504),(678,16980549684),(683,16443416628),(692,9002857885867558862900),(693,2515306021959461808328657206476820),(694,9334881264244320411700),(712,9002839868169843277876),(714,5111771392894879038907413972549684),(725,68725986730013),(739,463924093772029993),(741,134698496589876),(743,8523620444),(751,1139516820878950452),(752,14832099425),(754,8523620432),(763,1884387),(769,9002880406064718839860),(778,572025879535558743),(783,7859141735599918260276),(802,2751643665),(803,833220910269235240),(805,572024229798355023),(829,4949452702198146650781497674596416),(830,6510272582),(835,8117535783463565893684),(841,1139548159443738676),(845,139102986281012),(865,139102919041076),(866,139102516387892),(889,64877494984723),(896,1135012667737473111),(898,46731995824133),(904,3691225096),(906,9408979012006949871668),(928,8523276326),(929,216055242866692),(930,218254266122244),(931,4612100396326712680468),(933,222652312633348),(934,224851335888900),(936,21762140573662811898560516),(939,572025876515348512),(945,3252517),(952,217707194990636),(953,3320778767723590647824),(954,222105241501740),(955,224854020571180),(959,17047535742),(968,3252551),(978,9335065901383682261044),(981,628947897897719350260078379060),(989,4686036000755103023164),(1031,140204645818575),(1036,138552828133500),(1054,1139511871331786804),(1059,5704704029),(1062,11879309377),(1092,1638441),(1112,14362935382),(1128,47833655091229),(1134,572025880072405054),(1137,68725986992181),(1140,959370087072161844),(1141,69827377766455),(1143,609140250887782074881311670324),(1144,47832447057940),(1149,51682885394454),(1151,47832917008437),(1152,22542136090629),(1153,106115288719412),(1157,47834259308599),(1161,76473265944738765915865238),(1164,4095636601008770613294),(1171,46732935602212),(1174,106115154313268),(1178,15033229408),(1179,69827377872958),(1181,12885426217),(1192,3320765255823988736044),(1205,562979093835259945),(1206,6308945990),(1207,110621398517237324282839118),(1209,6375858196),(1216,7969952819276588228755),(1223,140200551833772),(1237,8154433774661326676166),(1238,563017030409134125),(1240,9076838529589616230472),(1249,69823350833184),(1251,8523538497),(1254,522450545815232548),(1255,47834460635158),(1260,4686035998008270356532),(1267,1013416031379972253),(1269,8523620407),(1281,138554438451372),(1284,2576168112700423027951818965876768),(1285,10133700628),(1287,1013430327178821792),(1297,1013428127551528980),(1299,382843355278901268),(1300,900805693085909013),(1307,30829305680793252013326340),(1315,30239321489415),(1317,9999482902),(1322,68725181423645),(1325,75566940623001156706558099),(1333,68723839205405),(1334,69827377684545),(1336,69825901289545),(1338,954848893044170884),(1341,571983915489803958286568579094),(1347,972895730301067411),(1351,8301904129064263073949),(1359,224853684822022),(1368,69827377741886),(1369,69827377684542),(1394,968382234062151812),(1395,8523358268),(1403,1139534415213011092),(1406,8523409190730717003911),(1409,522450545815232532),(1416,47831507533831),(1421,13423263798),(1422,14228717652),(1424,2064501),(1426,1148541614803321039),(1432,68723839262749),(1443,1139548709937668268),(1446,69827377504285),(1447,64875347238962),(1448,3691249684),(1456,64875347238931),(1467,292758717542432797),(1476,222653050953734),(1482,69826908004411),(1487,9371914363979785339006),(1496,572024230804594735),(1497,572022030170726447),(1500,1040453574143418569),(1508,572017629976780822),(1517,14362001449),(1518,69825297129531),(1527,4686022498754461556768),(1530,40134926139412),(1531,68723839295520),(1538,69827377766462),(1553,64874877435942),(1577,12885499968),(1578,4612235521360380264517),(1584,74357129233564152391712914),(1592,53332622778385),(1608,10469826588),(1614,1013427027636887697),(1616,64877025083411),(1620,292764215503224854),(1647,69827377766429),(1652,47832446959624),(1691,140202632265903),(1693,68725987008541),(1694,1013431976714756297),(1697,292768613348335620),(1717,8523276341),(1731,5838708756),(1732,5704491030),(1752,69825498619933),(1759,1013428676904648840),(1760,4899127313),(1771,8744729585020032327878),(1773,3210111805282712813596),(1775,8523251547150365376678),(1776,1013431976714739913),(1794,1013427027637182621),(1796,252555787978608090124245843972),(1817,139101979811997),(1819,572010485164728385),(1824,47832447107091),(1826,51682885427238),(1828,139652338819167),(1829,14362787959),(1845,33551454981403057256972292),(1849,66498963705999737574629509),(1852,127004733988935),(1855,999917878961954963),(1864,5839003668),(1865,139650796011693),(1866,972894631259349128),(1875,8523538514),(1886,56629010030633),(1888,16913318012),(1890,14647106630235101306898),(1894,47832715681845),(1896,8523538487),(1903,8523358256),(1907,69827377504309),(1914,1148544913673625776),(1923,47832446869511),(1940,436896996301971476),(1952,1148524020536574109),(1953,3763527634444456624148),(1954,436900846203625504),(1955,6510272597),(1960,74356059178275094828253334),(1967,1139532208471277596),(1968,10804707348),(1969,217707664891948),(1971,382836208453361669),(1972,14610114074992253001772),(1981,807160482324201356930176049158),(1988,13960085615),(1994,140202632208556),(2017,5838905373),(2023,807167736801559840529993433094),(2028,106115691372716),(2054,1008892084881104917),(2072,40136536670225),(2088,68010047301640217305858224),(2104,69827377872990),(2108,10469318684),(2109,15033172009),(2115,17046683689),(2144,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xba02bc0031151 0xae0158009006e 0xd044e681b70371 0xe1c09381d500be) (w 0x6040838c23169e 0x23ac15186cb0d66 0x88402d8a9e80c7 0xc402e84490ee6)) (q (w 0x17945ca80490abe 0x192c0c085cf0b52 0xea2018c6ed0d96 0xc40154049826e) (w 0x2a1a018c0370012 0x2e7c0cd80e90092 0x14ac00780f5032a 0x238c02b81d9002a))) (q (q (w 0xec02780d103b6 0x16ac01b80630062 0x54a007c02b0012 0xac004800f0c3a) (w 0x1acc47d801a801f 0x24017800e8057 0x72c44b400f806e 0x2d443740319122)) (q (w 0x45c42e40499156 0x22e44498871117e 0x21ac019885680b7 0x21b4019814c80c7) (w 0x1c6031889280df 0x21740f183050051 0x22e444988711156 0x1e614d86708053)))) (q (q (q (w 0x20e43a819d10dd 0x21642d802d10b1 0x21452a81230fd9 0x20c019829b10c2) (w 0x35ac0188029098a 0xa60078009006e 0x18a018c0870251 0xb443640879ad6)) (q (w 0x23e042803310de 0x1fb4339819f0819 0x24626280330536 0x36fc1ed826b144d) (w 0x3743598059003a 0xcc43b887630062 0xd402480650a5a 0x21c6b5808f01ba))) (q (q (w 0x1acc3648029126a 0x760078009006e 0x1032014c40920a1 0x19cc06e81071ec2) (w 0xa6c262802103b6 0x34405281d90066 0x3c01b801d0076 0x1d2c200896e803b)) (q (w 0x1ddc3ba84890f86 0x25b401583f10063 0x1a2426b838b0726 0x1bb47538ab30b6a) (w 0xf52032c6cd0212 0x24e43387ed033e 0x3d0a04ac1090155 0x1bcc3a840999c12))))) (q (q (q (q (w 0x23c4674897302fa 0xcc049409d8d9a 0x214c03d87ee8127 0x1bc049887510f6) (w 0x1c4285805b0162 0x16ec1f4800c80b7 0x1fbc407814f0096 0x1314297809310f6)) (q (w 0x1c428580b100de 0xc147a083c880df 0x1fe442e829b0736 0x18040378871117e) (w 0x381418d405b80b6 0x34da037c6011922 0xfc41b1868305a2 0x226c3f9805f0536))) (q (q (w 0xdcc151806f10d6 0x37402b86cd11fe 0x26404e86012182 0x308c00d838d012a) (w 0x16c15188ff1d9a 0x1b340848fc300ca 0x1c0c01b86b3003a 0x48200dc00f0012)) (q (w 0x36419b817f17ee 0x3a44004801b019a 0x3b9c004401d8036 0xaf46f0405b8036) (w 0x15c2bf88b500aa 0x3b9c01d804f0042 0x6c0078009006e 0x35406e80c9003a)))) (q (q (q (w 0x8477380a48043 0x7400d800f0012 0x203c2b7810c8043 0xfa415e404f9bc2) (w 0x203c02780130096 0x76c297802d098a 0x1acc01688b51606 0xeca009c3370e06)) (q (w 0x49c01a80c31a86 0xc454817f066e 0x16c01d80a50026 0x3c00d801d0042) (w 0x2f6a007c009006e 0x21a009c00f005a 0xdc00480131dce 0x11c40da81768027))) (q (q (w 0x1d1c2b28035057e 0xcdc36486b301ba 0x29546b5808e8037 0x1fc437401d9dce) (w 0x28c0fc81b08043 0x3b9c047403b8d92 0x283c217404b9ad6 0x1fb4511819f0be6)) (q (w 0x14b4262893b0066 0x840258d6b01ba 0x3c01b8ee7003a 0x249a00ec0130012) (w 0xd47b382010076 0x223c00d807101ba 0xdc2e68013003a 0x172009c009001e)))))) (q (q (q (q (q (w 0x154c2d4877300ce 0x179424585cf0abe 0x4c007803720f6 0x25ac01840138012) (w 0x135c1c5839312da 0x2acc2da802b11f6 0x1bb436481091d4e 0x4e009800f0012)) (q (w 0x4c00786290371 0x1fec64e87de8037 0x15c0848fc30c8a 0x3a00ec6290162) (w 0xdc00e88950c52 0x4e009801b001e 0x41ea00ec1a107a9 0x4c0048037005e))) (q (q (w 0x91a004c00f0036 0x5746df8afd07da 0x26040d1400f8a5e 0x203c00683d5053a) (w 0xf8477a852f001e 0x97c48c400f888e 0xd0c054885c8027 0xc1c10e401b8012)) (q (w 0xdf46ed40218012 0xf04437402b82fe 0xa0c21e8c228063 0xb4c16c81470542) (w 0x1c445a880590192 0x2418386cf02ea 0xae272802a806b 0x3904650829f1ef5)))) (q (q (q (w 0x43c3c8874509ae 0x22e400e87e0806f 0x7644b88cd10ea 0x116c2a986231231) (w 0x185421085d7095a 0xee37686ad0b42 0x5fc535816f0259 0x70a025c0090606)) (q (w 0x16e004852b005a 0x9dc7488bf70935 0x15fc01c405d94d6 0x12740d340398012) (w 0x17e00480c70ac6 0xb5a032c00905b1 0x24481406f8012 0x1ee004835880e3))) (q (q (w 0x3c2043c00905a5 0x2407540938012 0x26600480f2812b 0x155a04ec0090a99) (w 0x2415740a38012 0x29e00484e8814b 0x15a2055c00906d1 0x242b640b58012)) (q (w 0x2e60048146816f 0x165205dc0090b21 0x241b740bd8012 0x30e00485ca8183) (w 0x180a062c0090bbd 0x2407d40c78012 0x346004834a819b 0x25a003c009000d))))) (q (q (q (q (w 0x2430f40978012 0x356004864681a7 0x1a1a06cc009092d 0x2434940db8012) (w 0x37e004869a81bb 0x1b12070c0090d85 0x243d240e38012 0x3ae00487aa81d3)) (q (w 0x20f2077c0091259 0x2438a40f18012 0x3d6004822e81e7 0x90207cc0090685) (w 0x2447440fb8012 0x40600488ee81ff 0x44a082c00913b1 0x24002410b8012))) (q (q (w 0x2ce00480b2800b 0x39a054c0090151 0x2424e40e78012 0x3b600480ec821b) (w 0x912088c009060d 0x240e041138012 0x4660048302822f 0xbfa090c0090379)) (q (w 0x2404641238012 0x496004824a811b 0xf42094c0090375 0x2408e41358012) (w 0x260048410823b 0x24dc197833b0771 0x91a09bc7bb1562 0x4c3a040ed81da)))) (q (q (q (w 0x1bb43948937091a 0x73c2db8e6a8027 0x1c145e48b6103a2 0x41c1c887410926) (w 0xec45fb808a8273 0x1bb4358838502fe 0x1be086806e8117 0x2272011c0231131)) (q (w 0x11440c4141938e 0x50e4f58864808b 0x21620a3c9eb10a5 0x4540a3414993d6) (w 0x364123414782da 0x91a0a5c0a301fe 0x1920a6c0950132 0x53e0518099022e))) (q (q (w 0x91c04a811b0201 0x29408c811d029e 0x224a04ac6e70146 0x227c455805b0c4e) (w 0x4060a38115116e 0x21c443780970129 0x4060a3810110da 0x34208dc44f10dd)) (q (w 0x1b245ee88dd1766 0x2dc12340d1846e 0x2ec44a840b781e2 0x22f4376832f07c6) (w 0x3442db85af016e 0xe1476f8ae7046e 0x46445b86c9028a 0x78c86040d1823a))))))) (q (q (q (q (q (q (w 0x403409380fd0216 0x41ec0bf811901a2 0x3460808147022a 0x139405b809f0b9d) (w 0x27e08e811910e2 0x25c04f8db10fdd 0x51c08080d110e2 0x444167409f8236)) (q (w 0x29c14d812281a3 0x46e08b80868203 0x1b9c08e80090295 0x372004c111014a) (w 0xdcc2a787290dd6 0x50c2d481010b9e 0x46a06ec0090d92 0x27a04cc2470132))) (q (q (w 0x2dc53a40dd81ba 0x31409280d91ea2 0x44405286e7023a 0x229c0a480a7814e) (w 0x30e04f80c301ba 0x1f42062c5e101b5 0x30141b981dd18e2 0x16a408680c510ae)) (q (w 0x2408889eb0fda 0x4c412340c599be 0x4740888121022e 0x36402f85ce81b3) (w 0x4444f58859023a 0x17e04f80c3018a 0x1ba061c0c90225 0xb3a037c0a30126)))) (q (q (q (w 0x1bc3fc871100b2 0x6243a082a1039a 0x3fc04c406f8222 0x24037885c8133) (w 0x2604f805f113e 0x18ac449405f812e 0x3af42cb88b91772 0x22dc44f83910926)) (q (w 0x3aa037c00900be 0x2bc09580c901fa 0x1fe4449817500d6 0x6c373807100b6) (w 0x227c051806f10ba 0x27c391800900be 0x1cc0f280d08013 0x17e62a84ee8037))) (q (q (w 0x173a035c0f70b9d 0x39c076406f823e 0x1ac08e80d9010e 0x13940378111021a) (w 0x45c25983f480d7 0x3840cc83a9001a 0x3c40ae829b1c66 0x4cc2eb406f8222)) (q (w 0x6042d480cf00de 0x1394035809d014e 0x1ae04f800913d6 0x16bc1f1861d0025) (w 0x4e36483910926 0x4c45e80c30ad5 0xa8434485b70b5e 0xe445a784931b12))))) (q (q (q (q (w 0x1b2445b86b1020e 0x27c03581110012 0x21e31380b28013 0x1ac45b800910ba) (w 0x25c83d4009813e 0x1ae11280098012 0x29e3918e4908d1 0x30e0928fd90201)) (q (w 0x2a43fb80a71166 0x9b42e740a7812e 0x216c053889d1032 0x2404f88ab00d6) (w 0x25c035885b0186 0x2604f80091156 0x184380406b9da2 0x27c0a0886c813f))) (q (q (w 0x27e00480430a16 0x65c30e89ad1411 0x1684369885310be 0x154c3b940a78dda) (w 0x38dc2ec803b02ae 0x1b4c0cb842117de 0x1ab437680090b42 0x2ec1428a028077)) (q (w 0x1fbc324809301a6 0x1c0c2d0846920e2 0x240518119014a 0x30c7a3886c8187) (w 0x2403580a70076 0x1840f8403b813e 0x29e0308878813f 0xee01d809f0011)))) (q (q (q (w 0x10c01d811510d9 0xffc082403b8012 0xec004809f8b42 0x30e05d81c68077) (w 0xec28580610009 0x27e004809f0012 0x10740598f4710b1 0x189c7a388a0818b)) (q (w 0x3b440628b1b0166 0xee01d8009013e 0xdaa04fc13f1189 0xda062c0090076) (w 0xde0878a470032 0x4245388a7b1171 0x53c12381e10b6a 0x1c4052803b0012))) (q (q (w 0x107429a80cd11a2 0x217405480b30ff2 0xec004850b00d6 0x39e449b40c5818a) (w 0xbec1b980fd139e 0x4640f186e51bbe 0x227c021907b2182 0x21740528009018a)) (q (w 0x34f2004c03b00d6 0x14c29684c5015a 0x2c18588728077 0x9c07a40438012) (w 0x1b401d83270b7a 0x1fec06480ae804f 0x2540718af7112a 0xee42f85cd00b6)))))) (q (q (q (q (q (w 0x22b4004884d00d9 0x217c012887308ae 0x231400485cd0086 0x39cc0e340538c02) (w 0x2b94489405b81d2 0x14403e8dd71356 0x14629684c50812 0x2dc07e8d890ff5)) (q (w 0x3540f1811d0216 0x16a035c85f118a 0x37c07a80ab01c2 0x32406b8f5f0ff6) (w 0x14444a806b17ea 0xec45080531182 0x1734012887302fe 0x22b4021885f0012))) (q (q (w 0x142c04f4025918a 0xb422b4025804a 0x9201dc6010012 0x3e245e44043807a) (w 0x189408383910536 0x24262804310e6 0x1fec1ad851480a3 0x41c1768d890fbe)) (q (w 0x10c43986250222 0xec4508051112a 0x165c249403b915a 0x14a401680cd18c2) (w 0x14600482df09b2 0x362409a819f0ff5 0x9438181070272 0x228400488c10daa)))) (q (q (q (w 0x1b8c021887300a2 0xee456803b1182 0x9d42cb8e7f0205 0x1b241c289c311ba) (w 0x474004852d02fe 0x10e456885f01aa 0x2401688a10116 0x9401d8457115a)) (q (w 0x28c07540518c02 0x20407e80c91142 0x1f7c0348dc1025a 0x279c0b981a10ff6) (w 0x21cc038803301de 0x1b9c391805100a7 0x24456803b10be 0x3e45a687fa80a3))) (q (q (w 0xec415c405b8012 0x3f41b99031076a 0x10c0858ddf112a 0x29437680d503c6) (w 0x1d5c02888c10d92 0x5fc01286ad115a 0x2284045803b10be 0x14c01288ad00b6)) (q (w 0xec42f86e70e46 0x9201dc009115a 0xea012c03b14da 0x8e43ef40439da2) (w 0x3bc05481a10ff6 0x21cc021885f0066 0x2405888a1004a 0x187409b40258076))))) (q (q (q (q (w 0x1b241c289c31762 0x48a01dc0250dda 0x3b02021c07b1d26 0x5e432801703c6) (w 0x2dc0858a291415 0x5fc08c811d03c6 0x13458d8457163a 0x189c3148017004e)) (q (w 0xc2c1d680250012 0xee0bf803a802f 0xc44364017802e 0x8c016813c8063) (w 0x280c32481850b9a 0xc4005829b0086 0x2e16f80090e46 0x20c760829b0051))) (q (q (w 0x8c29684c5004e 0x139400980238b9a 0x187431386290016 0x2e00b80250012) (w 0x67c0868265151d 0x17a009c29b0222 0x8c06b85670dda 0xb404780830122)) (q (w 0x1874313862900c6 0x1abc00480170016 0xc2c437400b804a 0x2e404c40178016) (w 0x22bc08886550036 0x131430e862900f2 0x2400b807f004a 0x5e00588b10016)))) (q (q (q (w 0x26c424884b50e35 0x1b940f18b471bbe 0x18a40c181250232 0x29420e84c50c3a) (w 0x24459809d10b6 0x9400580171162 0x6e005886f0076 0xed402c82750435)) (q (w 0xbec07e817f0256 0x1b940f182f706e6 0x280a011c0a50232 0x31c05d86490786) (w 0x2fd46e080c902d2 0x5cc0d080490fb6 0x1c4077813b0146 0xeb40b8807f0066))) (q (q (w 0x5c42d80a50036 0x2e00485cd0016 0x5e00589c70515 0x2a00dc1190222) (w 0x140534027938e 0x17340d280410053 0x280a018c0b10a16 0x5c14d80430756)) (q (w 0x5e381800b0e46 0xcc2da838f10e9 0x2400b861d0c4e 0x9c012800b0da6) (w 0x2400d80270062 0x18a401240098016 0x30c03240098012 0x5401e809e8017)))))))) (q (q (q (q (q (q (w 0x5e004885f118e 0x6e004830b03b5 0x5a012c30b10cd 0x30452d40178c3a) (w 0x187404f4027848e 0xc600b83ad012a 0x46405283a10365 0x534013403b8dc2)) (q (w 0x200c0f0804a804f 0x1940648093029a 0x139408c80a50002 0x9a01ec0090146) (w 0x2f2013c6e10146 0xbec17b80fd1496 0xec069802703c2 0xc4381803d0dc2))) (q (q (w 0x17dc1d680a3029e 0x5fc08c80a50c02 0xc3bf4017802e 0x5e0048601002e) (w 0x263c09080750169 0x78417d82f7008e 0x28c0a780d3004e 0xec3708119014a)) (q (w 0x960048024804f 0x165c72283990a21 0xa018c10f05c2 0xfac485402b8056) (w 0x3c1c51b82e70d12 0x4ac65480190196 0x43c015818b02f2 0xbc42e403b883a)))) (q (q (q (w 0x10740018061001e 0x5c01d8861017e 0x9400d80151c96 0x6c0158024801f) (w 0xa7c21284028057 0x1e3c17386891216 0x32c7838743146e 0x5e40958ca90032)) (q (w 0x5c087802b0316 0x9400d80151c96 0xa007c00f1636 0x242fb88cd004e) (w 0x3c1d680170046 0x200c0518034801f 0x219c02b80010042 0x6004800f10f6))) (q (q (w 0x21ec022806f11a5 0x13e400484e5001e 0x5e00484d31006 0x219c00b812f1135) (w 0x200a00bc0010012 0x3c43d8013108e 0x5c45f80010012 0x231a000c00910ce)) (q (w 0x4007887b010e 0xbc05340018012 0x2402b800f0027 0x1cc0948396802f) (w 0x44404680990246 0xbc002401b8536 0x540ec8061002e 0x2400780570002))))) (q (q (q (q (w 0x3c04d81d8800b 0x140048001002a 0x3ec0ae8e94800b 0x17042dd85dd001a) (w 0x21ac297804f07aa 0x115a006c00f10e2 0x3400d88930022 0x540ec8061000a)) (q (w 0x2402b800f0002 0x3e0078c52801b 0x79a00bc627116d 0x3c00080170022) (w 0xa002c005001a 0x6000800509ca 0x28410b86a90015 0x28c70280930072))) (q (q (w 0x2002c0010a5e 0x56a005c009210e 0x6042d1867d1e8a 0xc42e38088801b) (w 0x25c0878077001a 0x40a280151c96 0x3401780be801b 0x360008015012e)) (q (w 0x19f2007c93b0001 0x2c442d1801f1f9e 0x32c3a687950002 0x24047948b110023) (w 0x404b8801031a 0x5e83c8000802b 0x25c03080151a76 0x36000800b001a)))) (q (q (q (w 0x4006862910bd 0x1a006c00120f6 0x168c74880190de6 0x40cb8b110212) (w 0x51404b86cd000f 0x18a400040158002 0x408480968033 0x6c00881268037)) (q (w 0x65c58888011202 0x400a809700c2 0x2c8407280068023 0x404b86cd00c2) (w 0x3405980130022 0x483d8001012e 0x1fdc59881f4800f 0x240168085007e))) (q (q (w 0x20040e288f0801b 0x3da2008c00110ca 0x1fb46ed8301006e 0x44298805d0002) (w 0xb472580611622 0x141ea8173001a 0x16003800b0002 0x68400e86210fbd)) (q (w 0xf542e6800f07c2 0x4ac03380090002 0xb41ea817302ce 0x1c00580050002) (w 0x1545928370800b 0x14bc049857f0072 0x3e00c88ac801b 0x2e247628f630659)))))) (q (q (q (w 0x20045bb8e910196 0x46000817f1622 0x14c4588805d002d 0xb400780110002) (w 0x1400680f302fe 0x19ea007c00b000e 0x4629780a307ca 0x3e542a782970459)) (q (w 0x442e08657164a 0x1fbc0d18d870192 0xcc590802907aa 0x76426280f3001a) (w 0x14bc00286e1001e 0x24003800b005a 0x2402b80011112 0x1420e8888800b))) (q (w 0x2a000c4e50002 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h52 h53 h60 h64 h76 h81 h114 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3959,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u52 Z1005 52),Z1785,Z2594⟩,⟨⟨(R Z192 u76 76),Z4084,(R Z192 u76 76),(R Z192 u76 76)⟩,(R Z1205 u56 56),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨(R u12 Z515 12),Z1421,Z2165,(R u121 Z3150 121)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u15 Z1561 15),Z2369,Z3598⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),Z1822,(R u52 Z2651 52)⟩,⟨⟨(R Z375 u136 136),(R Z4116 u114 114),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1235,Z2009,(R u121 Z2940 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1487 85),Z2219,(R Z3210 u128 128)⟩,⟨Z823,Z1597,Z2388,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R Z1868 u116 116),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z443 65),(R Z4141 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u154 154),Z2052,(R u121 Z2978 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1518,(R u101 Z2304 101),Z3318⟩,⟨Z923,Z1644,Z2416,Z3824⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4058,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1144 21),(R u37 Z1907 37),Z2858⟩,⟨Z478,(R (R Z1362 u28 28) u155 155),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨(R u15 Z730 15),Z1541,Z2344,Z3489⟩,⟨Z970,Z1727,Z2472,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,Z1799,Z2613⟩,⟨⟨Z288,Z4094,Z288,Z288⟩,(R u120 Z1217 120),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1443 u76 76) u124 124),Z2169,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u12 Z788 12),Z1566,Z2373,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u52 Z1837 52),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,(R u57 Z1248 57),Z2022,(R u121 Z2944 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1500,Z2250,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1604 u79 79),(R u15 Z2392 15),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4042 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,Z1317,(R u120 Z2056 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z698,Z1524,(R u101 Z2316 101),Z3323⟩,⟨(R (R Z933 u81 81) u114 114),(R Z1654 u128 128),(R Z2432 u79 79),Z3868⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4066,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1167 85),(R u37 Z1913 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z492,(R (R Z1366 u28 28) u155 155),(R (R Z2138 u44 44) u170 170),(R Z3050 u124 124)⟩,⟨(R u15 Z743 15),Z1545,Z2351,Z3501⟩,⟨Z980,Z1749,(R Z2482 u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1029,Z1809,(R Z2641 u116 116)⟩,⟨⟨(R Z297 u69 69),Z4104,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u121 Z2932 121)⟩,⟨(R u15 Z524 15),(R u21 Z1449 21),(R (R Z2192 u44 44) u171 171),(R (R Z3184 u64 64) u190 190)⟩,⟨Z793,(R u15 Z1572 15),Z2377,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4026 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1849,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),Z2042,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u15 Z621 15),Z1507,(R (R Z2272 u76 76) u124 124),Z3257⟩,⟨Z894,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2399,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 Z1892 101),(R u120 Z2837 120)⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,Z1334,(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨Z710,Z1530,Z2330,Z3351⟩,⟨Z944,(R Z1658 u128 128),Z2439,Z3902⟩⟩,⟨⟨⟨Z174,Z4070,Z174,Z174⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨Z504,Z1379,Z2148,(R u57 Z3112 57)⟩,⟨(R (R u15 Z749 15) u143 143),Z1551,Z2358,Z3521⟩,⟨(R Z985 u81 81),(R Z1759 u114 114),(R Z2486 u128 128),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u116 116),Z1815,(R Z2645 u116 116)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4112,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1225,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨Z532,(R u85 Z1475 85),Z2201,(R Z3206 u128 128)⟩,⟨Z797,Z1584,Z2383,Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4033,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1080 21),Z1859,Z2770⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),Z2046,(R u57 Z2953 57)⟩,⟨Z654,Z1514,(R u37 Z2278 37),(R Z3261 u128 128)⟩,⟨Z903,Z1635,Z2409,Z3817⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u21 Z1132 21),(R u101 Z1898 101),(R u120 Z2841 120)⟩,⟨(R u12 Z473 12),Z1338,(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨Z720,Z1537,Z2340,Z3417⟩,⟨Z959,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩⟩,⟨⟨⟨Z183,Z4077,Z183,Z183⟩,Z1190,(R u101 Z1939 101),(R u57 Z2918 57)⟩,⟨(R Z508 u76 76),Z1390,Z2160,(R u121 Z3137 121)⟩,⟨(R u15 Z780 15),Z1557,Z2365,Z3545⟩,⟨Z992,Z1770,(R u52 Z2553 52),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 Z1008 52),(R Z1788 u33 33),(R u52 Z2600 52)⟩,⟨⟨(R Z193 u76 76),Z4086,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1213,(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨(R u12 Z516 12),Z1422,Z2166,Z3158⟩,⟨(R u15 Z785 15),Z1562,Z2370,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),Z1825,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨(R Z377 u136 136),Z4117,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1239 57),Z2011,(R u121 Z2941 121)⟩,⟨(R u12 Z566 12),(R u85 Z1488 85),Z2220,Z3211⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1600 u79 79),(R u15 Z2389 15),Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R Z1869 u116 116),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z447 65),(R Z4143 u114 114),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1311 u28 28) u154 154),(R u120 Z2053 120),(R u121 Z2979 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1519,(R u101 Z2310 101),Z3319⟩,⟨(R Z930 u81 81),Z1646,Z2420,Z3825⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4060,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1156 85),(R u37 Z1908 37),(R u120 Z2888 120)⟩,⟨Z479,(R (R Z1363 u28 28) u155 155),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R u15 Z731 15),Z1542,Z2345,Z3491⟩,⟨Z971,Z1729,Z2474,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,Z1800,Z2632⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,(R u120 Z1218 120),(R u37 Z1970 37),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u12 Z520 12),(R (R Z1444 u76 76) u124 124),Z2170,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u12 Z789 12),(R u15 Z1569 15),Z2374,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z1845,(R u52 Z2663 52)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,(R u57 Z1251 57),Z2026,(R u121 Z2945 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1501,Z2251,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1605 u79 79),Z2394,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u101 Z1889 101),Z2823⟩,⟨⟨(R u12 Z460 12),Z4152,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1325,(R u120 Z2057 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z700,Z1525,(R u101 Z2317 101),Z3325⟩,⟨(R (R Z934 u81 81) u114 114),(R Z1655 u128 128),(R Z2434 u79 79),Z3896⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4067,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1168 85),(R u37 Z1915 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z495,Z1369,(R (R Z2140 u44 44) u170 170),Z3105⟩,⟨(R (R u15 Z745 15) u143 143),Z1546,Z2353,Z3505⟩,⟨Z981,Z1751,Z2483,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,Z1811,(R Z2642 u116 116)⟩,⟨⟨(R Z298 u69 69),Z4105,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,(R u101 Z1987 101),(R u121 Z2933 121)⟩,⟨Z528,(R u21 Z1452 21),(R (R Z2193 u44 44) u171 171),Z3192⟩,⟨(R u12 Z794 12),(R u15 Z1573 15),Z2379,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z1851,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z415 1),Z4131,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),(R u120 Z2043 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u15 Z622 15),Z1511,(R (R Z2273 u76 76) u124 124),(R Z3258 u128 128)⟩,⟨Z897,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨(R u12 Z470 12),Z4167,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1335,(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨Z712,Z1532,Z2332,Z3352⟩,⟨Z945,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨Z177,(R Z4071 u114 114),Z177,Z177⟩,Z1180,(R u101 Z1936 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z505,Z1384,Z2150,(R u57 Z3117 57)⟩,⟨Z777,Z1553,Z2359,Z3522⟩,⟨(R Z988 u81 81),(R Z1761 u114 114),(R Z2487 u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1040 u116 116),Z1817,Z2646⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4113,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨Z554,(R u85 Z1478 85),Z2214,(R Z3207 u128 128)⟩,⟨Z817,Z1586,Z2385,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R Z1865 u116 116),Z2771⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2048,(R u57 Z2954 57)⟩,⟨Z663,Z1515,(R u37 Z2281 37),(R Z3262 u128 128)⟩,⟨Z906,Z1638,Z2411,Z3820⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4055,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1133 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨(R u12 Z474 12),Z1339,(R u121 Z2096 121),(R u57 Z3015 57)⟩,⟨Z721,Z1538,Z2341,Z3418⟩,⟨Z967,Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,Z1193,(R u101 Z1940 101),(R u57 Z2919 57)⟩,⟨(R Z511 u76 76),Z1391,Z2161,(R u121 Z3138 121)⟩,⟨(R u15 Z781 15),Z1558,Z2366,Z3546⟩,⟨(R u52 Z993 52),Z1773,(R u52 Z2557 52),(R Z3953 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3981,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1010 u28 28) u148 148),Z1796,(R u52 Z2601 52)⟩,⟨⟨Z284,(R Z4088 u114 114),Z284,Z284⟩,(R u120 Z1215 120),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1425,Z2167,Z3178⟩,⟨(R u15 Z786 15),(R u15 Z1563 15),Z2371,Z3603⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1053 21),(R u52 Z1828 52),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z400,Z4119,Z400,Z400⟩,(R u57 Z1242 57),Z2016,(R u121 Z2942 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u85 Z1490 85),Z2221,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1602 u79 79),Z2390,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R Z1870 u116 116),Z2799⟩,⟨⟨(R u65 Z449 65),(R Z4146 u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1312 u28 28) u154 154),(R u120 Z2054 120),(R u121 Z2982 121)⟩,⟨Z671,Z1520,(R u101 Z2311 101),Z3321⟩,⟨(R (R Z931 u81 81) u114 114),Z1649,Z2425,Z3854⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4063,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1157 85),(R u37 Z1910 37),(R u120 Z2889 120)⟩,⟨Z484,(R (R Z1364 u28 28) u155 155),Z2117,(R u121 Z3040 121)⟩,⟨(R u15 Z734 15),Z1543,Z2346,Z3495⟩,⟨Z972,Z1732,Z2476,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,Z1801,Z2639⟩,⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1219,(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨(R u12 Z521 12),(R (R Z1445 u76 76) u124 124),Z2188,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u12 Z790 12),(R u15 Z1570 15),Z2375,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),Z1846,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z406,(R Z4125 u114 114),Z406,Z406⟩,Z1256,Z2029,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1503,Z2254,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,(R u15 Z2395 15),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u101 Z1890 101),Z2824⟩,⟨⟨(R u12 Z462 12),Z4153,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1326,Z2064,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z701,Z1527,Z2325,Z3327⟩,⟨Z936,(R Z1656 u128 128),Z2435,Z3900⟩⟩,⟨⟨⟨Z164,Z4068,Z164,Z164⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z502,Z1373,(R (R Z2141 u44 44) u170 170),(R u57 Z3106 57)⟩,⟨(R (R u15 Z747 15) u143 143),Z1547,Z2354,Z3517⟩,⟨Z982,Z1753,(R Z2484 u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3999,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1037 u116 116),Z1813,(R Z2643 u116 116)⟩,⟨⟨Z300,(R Z4106 u114 114),Z300,Z300⟩,(R u120 Z1223 120),(R u101 Z1988 101),(R u121 Z2934 121)⟩,⟨(R u15 Z530 15),(R u21 Z1455 21),(R (R Z2194 u44 44) u171 171),Z3204⟩,⟨(R u12 Z795 12),Z1580,Z2380,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),Z1853,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),Z2044,(R u57 Z2951 57)⟩,⟨(R Z643 u5 5),Z1512,(R (R Z2274 u76 76) u124 124),(R Z3259 u128 128)⟩,⟨Z898,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨(R u12 Z471 12),Z1336,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨Z718,Z1533,Z2333,Z3359⟩,⟨Z954,(R u101 (R u65 Z1698 65) 101),(R (R Z2457 u44 44) u176 176),Z3905⟩⟩,⟨⟨⟨Z179,Z4072,Z179,Z179⟩,Z1182,(R u101 Z1937 101),(R u57 Z2915 57)⟩,⟨(R Z506 u76 76),Z1388,Z2156,(R u57 Z3118 57)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1554,Z2361,Z3524⟩,⟨Z989,(R Z1763 u114 114),(R (R Z2511 u33 33) u53 53),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u116 116),Z1818,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z359,Z4114,Z359,Z359⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨Z558,(R u85 Z1481 85),Z2217,(R Z3208 u128 128)⟩,⟨Z818,Z1588,(R u15 Z2386 15),Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),Z1866,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1305,(R u120 Z2049 120),(R u57 Z2955 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1516,(R u37 Z2284 37),Z3263⟩,⟨Z920,Z1640,Z2413,Z3821⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4056,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1140 21),Z1905,Z2849⟩,⟨(R u12 Z475 12),Z1340,(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z722,Z1539,Z2342,Z3445⟩,⟨Z968,Z1723,Z2465,Z3909⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4080,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1196,(R u101 Z1941 101),(R u57 Z2921 57)⟩,⟨Z512,Z1392,Z2163,(R u121 Z3143 121)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u15 Z1559 15),Z2367,Z3547⟩,⟨Z995,Z1774,Z2560,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3983,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1016,Z1797,(R u52 Z2604 52)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,Z1216,(R u37 Z1962 37),(R u57 Z2927 57)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1431,Z2168,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z787 15),(R u15 Z1565 15),Z2372,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u52 Z1834 52),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,(R u57 Z1245 57),Z2020,(R u121 Z2943 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1496,Z2222,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1603 u79 79),(R u15 Z2391 15),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u37 Z1875 37),(R Z2804 u114 114)⟩,⟨⟨Z455,(R Z4147 u114 114),Z455,Z455⟩,(R (R Z1314 u28 28) u154 154),Z2055,Z2999⟩,⟨Z677,Z1521,(R u101 Z2313 101),Z3322⟩,⟨(R (R Z932 u81 81) u114 114),Z1653,(R Z2430 u79 79),Z3866⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4064,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1166 85),(R u37 Z1911 37),(R u120 Z2901 120)⟩,⟨Z491,(R (R Z1365 u28 28) u155 155),Z2124,(R u121 Z3041 121)⟩,⟨(R u15 Z742 15),Z1544,Z2348,Z3500⟩,⟨Z979,(R Z1735 u33 33),Z2479,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1026,Z1808,Z2640⟩,⟨⟨(R Z296 u69 69),Z4103,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u101 Z1985 101),(R u121 Z2931 121)⟩,⟨(R u12 Z522 12),(R (R Z1446 u76 76) u124 124),(R (R Z2191 u44 44) u171 171),(R Z3183 u190 190)⟩,⟨Z792,Z1571,Z2376,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),Z1848,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R Z2034 u56 56),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z618,Z1504,Z2260,Z3253⟩,⟨Z883,Z1620,(R u15 Z2398 15),Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u101 Z1891 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u12 Z463 12),Z4159,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1331,(R u57 Z2067 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z709,Z1529,Z2329,Z3328⟩,⟨Z941,(R Z1657 u128 128),Z2437,Z3901⟩⟩,⟨⟨⟨Z173,Z4069,Z173,Z173⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z503,Z1375,(R (R Z2143 u44 44) u170 170),(R u57 Z3111 57)⟩,⟨(R (R u15 Z748 15) u143 143),Z1550,Z2356,Z3519⟩,⟨(R Z983 u81 81),Z1756,(R Z2485 u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4001 u114 114),Z35,Z35⟩,(R Z1038 u116 116),Z1814,(R Z2644 u116 116)⟩,⟨⟨(R Z323 u5 5),Z4107,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨(R u15 Z531 15),(R u21 Z1458 21),(R (R Z2195 u44 44) u171 171),(R Z3205 u128 128)⟩,⟨(R u12 Z796 12),Z1583,Z2382,Z3661⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,(R u21 Z1078 21),Z1855,Z2753⟩,⟨⟨(R u1 Z421 1),(R Z4133 u114 114),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),(R u120 Z2045 120),(R u57 Z2952 57)⟩,⟨Z651,Z1513,(R (R Z2275 u76 76) u124 124),(R Z3260 u128 128)⟩,⟨Z901,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3816⟩⟩,⟨⟨⟨Z139,Z4053,Z139,Z139⟩,(R u21 Z1131 21),(R u101 Z1896 101),(R u120 Z2840 120)⟩,⟨(R u12 Z472 12),Z1337,(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨Z719,Z1536,Z2335,Z3384⟩,⟨Z956,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨Z180,Z4074,Z180,Z180⟩,Z1187,(R u101 Z1938 101),(R u57 Z2917 57)⟩,⟨(R Z507 u76 76),Z1389,Z2158,(R u121 Z3132 121)⟩,⟨(R u15 Z779 15),(R u15 Z1556 15),Z2362,Z3525⟩,⟨Z990,Z1765,(R (R Z2537 u81 81) u114 114),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u52 Z1821 52),(R u52 Z2650 52)⟩,⟨⟨Z360,Z4115,Z360,Z360⟩,(R u120 Z1228 120),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨(R (R Z559 u76 76) u79 79),(R u85 Z1482 85),Z2218,Z3209⟩,⟨Z819,Z1592,Z2387,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R Z1867 u116 116),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1309 u28 28) u154 154),(R u120 Z2051 120),(R u57 Z2956 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1517,(R u37 Z2287 37),Z3317⟩,⟨Z921,Z1643,Z2414,Z3823⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4057 u114 114),(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1142 21),(R u37 Z1906 37),Z2850⟩,⟨Z477,Z1341,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z723,Z1540,Z2343,Z3488⟩,⟨Z969,Z1726,Z2468,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4082,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1199,Z1958,(R u57 Z2922 57)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1393,Z2164,(R u121 Z3144 121)⟩,⟨(R u15 (R u12 Z783 12) 15),Z1560,Z2368,Z3560⟩,⟨(R u52 Z996 52),Z1782,(R Z2566 u178 178),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
