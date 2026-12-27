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
private def s2611882 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 4228259887) (lf 14832738501) (lf 2023651)) (node (lf 97317584773257) (lf 9002857885867424645268) (lf 121510599237781) (lf 9408965512754617893054)) (node (lf 2147663880) (lf 139100905971885) (lf 139103053717661) (lf 98966515908636)) (node (lf 810742502202318980) (lf 14295867589) (lf 7449927719) (lf 16913006656))) (node (node (lf 10000343173) (lf 1450033) (lf 14966972615) (lf 2007253)) (node (lf 3556941843) (lf 9076653869361651925142) (lf 135804250415255) (lf 3162407)) (node (lf 6375858209) (lf 4228341815) (lf 8523620447) (lf 1597475)) (node (lf 127005875298439) (lf 118210990497927) (lf 1958123) (lf 139651399532616))) (node (node (lf 10134560903) (lf 11879653521) (lf 15101206735) (lf 16577781975)) (node (lf 99516339626117) (lf 12819341499) (lf 6376104027) (lf 3195211)) (node (lf 4362346525) (lf 1581121) (lf 1144036915530088654) (lf 126455112319016)) (node (lf 101716705222821) (lf 4899512329) (lf 17114718439) (lf 15772467302))) (node (node (lf 4899282953) (lf 33538661720085) (lf 6107619411) (lf 1139548161054572732)) (node (lf 3691175943) (lf 33538661785629) (lf 12839366271999406604316) (lf 85771570872336)) (node (lf 303139) (lf 869299194036617376) (lf 1013431976714764448) (lf 13087719478)) (node (lf 128655344124076) (lf 1679555) (lf 130857723101360) (lf 128655344124076)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 15906480269) (lf 2056403)) (node (lf 1543675923) (lf 531458844581576726) (lf 9003002018649834406036) (lf 3227907)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 109961632350236)) (node (lf 56628540153895) (lf 7822338331541218279556) (lf 1108016365720846534) (lf 14362894422))) (node (node (lf 13221601413) (lf 35737416572945) (lf 16040714383) (lf 1040503)) (node (lf 3557007381) (lf 106115288719541) (lf 9076798002144061571222) (lf 3195179)) (node (lf 1318945) (lf 69823216672815) (lf 69825364418639) (lf 15435874339)) (node (lf 1384489) (lf 127007486173319) (lf 1941709) (lf 15772319828))) (node (node (lf 13355835527) (lf 3691421747) (lf 14027432137) (lf 8523833435)) (node (lf 810733704834072708) (lf 12819325107) (lf 14832853147) (lf 3342667)) (node (lf 53330676293661) (lf 35738154827808) (lf 53332622934096) (lf 100067638165556)) (node (lf 828759099802173604) (lf 119311039013063) (lf 17114718383) (lf 17047576702))) (node (node (lf 110512261111943) (lf 522446697188851732) (lf 14295916691) (lf 2089087)) (node (lf 47832446984211) (lf 106115557187741) (lf 123709890977949) (lf 105562780467216)) (node (lf 29140078370853) (lf 1728707) (lf 1892579) (lf 123157516910646)) (node (lf 4094009381) (lf 1794255) (lf 1007735) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 6376005711) (lf 1728691)) (node (lf 14161191059) (lf 105015777091735) (lf 1761367) (lf 3326211)) (node (lf 51129505521685) (lf 1564735) (lf 53332690034775) (lf 126454307012636)) (node (lf 100617059377319) (lf 47833655336967) (lf 1108016365720617126) (lf 2064579))) (node (node (lf 1105927) (lf 12953460911) (lf 53331750412305) (lf 8523800663)) (node (lf 5704687637) (lf 105565532897460) (lf 123709622509781) (lf 3326251)) (node (lf 6509830173) (lf 140200686117051) (lf 140202833862875) (lf 98967321215016)) (node (lf 3288670247) (lf 8486466154191170060422) (lf 15906480301) (lf 126458199326806))) (node (node (lf 1122313) (lf 3691405331) (lf 15101206729) (lf 16980598971)) (node (lf 954862087519248516) (lf 16845856923) (lf 9224371956933029675162) (lf 3342697)) (node (lf 53330676293649) (lf 106115691389089) (lf 53332488618016) (lf 116560312827956)) (node (lf 828759099802157192) (lf 972891882211819716) (lf 131407143362735) (lf 828759099802157192))) (node (node (lf 110512261177481) (lf 101716973625493) (lf 8043744303020015894674) (lf 572024230268092478)) (node (lf 118209782145159) (lf 139100906021021) (lf 123709890928845) (lf 117657408552976)) (node (lf 99517413531813) (lf 46734143692805) (lf 134156258132164) (lf 139650191573046)) (node (lf 12684992677) (lf 1053962173398220994) (lf 1007667) (lf 12684992677)))) (node (node (node (lf 2483200005) (lf 12819226767) (lf 7449731143) (lf 7852433461)) (node (lf 14161240211) (lf 105015642742935) (lf 531472590289027094) (lf 3277077)) (node (lf 8117288054694580748428) (lf 4362592311) (lf 69825498701911) (lf 11274616867)) (node (lf 127004935774343) (lf 118211393167559) (lf 6912811049) (lf 123158724870216))) (node (node (lf 4764803079) (lf 106114751766673) (lf 12396576851988690042896) (lf 7986667575)) (node (lf 83418980840616371454885892) (lf 1531963) (lf 123159866687700) (lf 3227973)) (node (lf 4362346513) (lf 140200551866551) (lf 140202699612375) (lf 109962437656616)) (node (lf 97318121824421) (lf 5436416071) (lf 1957999) (lf 126458870415456))) (node (node (lf 2751537157) (lf 12550856883) (lf 1728595) (lf 139105067180253)) (node (lf 5838659603) (lf 35738222026781) (lf 53332555767885) (lf 3342703)) (node (lf 123708011454609) (lf 106115288670369) (lf 123709890961569) (lf 15772057652)) (node (lf 1532077) (lf 972891882211819656) (lf 15906513073) (lf 1532077))) (node (node (lf 112710479126669) (lf 9002857885867424759972) (lf 522464291522641940) (lf 1148555360443678910)) (node (lf 17593662603272) (lf 106115557073053) (lf 123709890863261) (lf 16912613392)) (node (lf 12148088997) (lf 112713432342661) (lf 1099008066618687652) (lf 117660629778496)) (node (lf 15906218125) (lf 6241755205) (lf 2007267) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 3288719375) (lf 15906480325) (lf 2023635)) (node (lf 7674638256168252850316) (lf 1499191) (lf 121510330671253) (lf 3162371)) (node (lf 2147647496) (lf 139100905971869) (lf 139103053652125) (lf 100066027552796)) (node (lf 1368103) (lf 117111747289221) (lf 61029808136231) (lf 139650862661696))) (node (node (lf 11074084997) (lf 35737416622121) (lf 16040714439) (lf 2007221)) (node (lf 5704425491) (lf 9076626847213796245654) (lf 122609976533143) (lf 3211559)) (node (lf 423372451980984342) (lf 69823216705591) (lf 69825364451415) (lf 13422362659)) (node (lf 819750800968704134) (lf 127007083520135) (lf 1925347) (lf 117661971955796))) (node (node (lf 11208302727) (lf 12953460881) (lf 123709085573265) (lf 16577781943)) (node (lf 117108525670533) (lf 12685107379) (lf 6376087635) (lf 3244363)) (node (lf 6509830173) (lf 35738289143856) (lf 1843297) (lf 15771959336)) (node (lf 97318121808009) (lf 5436416009) (lf 16040911055) (lf 16913317990))) (node (node (lf 79791760605864921497911300) (lf 270245118056103956) (lf 5839151123) (lf 1139548160517701820)) (node (lf 5838659591) (lf 11658630518499585654812) (lf 12839352759550854397980) (lf 92368640737296)) (node (lf 319523) (lf 869298094524989600) (lf 1013431976714698912) (lf 109963377180726)) (node (lf 1417261) (lf 1794253) (lf 15973613744) (lf 1417261)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 8707854109071898083468) (lf 2056371)) (node (lf 5570224147) (lf 531454995955236886) (lf 9002984002601856041108) (lf 3252619)) (node (lf 119857237680274) (lf 9298023808194401697948) (lf 9298154428528259072156) (lf 116558702215196)) (node (lf 56628540203047) (lf 1630279) (lf 1108016365720846502) (lf 15033983072))) (node (node (lf 11074183301) (lf 106114751783081) (lf 8781650092566125265038) (lf 974951)) (node (lf 5704491029) (lf 101717107974313) (lf 9076770979996205891734) (lf 3244331)) (node (lf 270365) (lf 8523341879) (lf 8523604055) (lf 1925155)) (node (lf 26940786663461) (lf 127008023044231) (lf 1941677) (lf 16913170516))) (node (node (lf 11208417415) (lf 3959857203) (lf 15101206733) (lf 8523833403)) (node (lf 954848892909928580) (lf 12819325083) (lf 16846151899) (lf 3211601)) (node (lf 4362346513) (lf 106115691421873) (lf 436900847076114464) (lf 105565196386356)) (node (lf 792726454291169416) (lf 119310502125705) (lf 16040714415) (lf 17047715966))) (node (node (lf 92918464454789) (lf 522450545680875540) (lf 14698602707) (lf 572024230805094494)) (node (lf 5838921751) (lf 139101174472891) (lf 139103053766869) (lf 13087408144)) (node (lf 29139809902597) (lf 1859779) (lf 15906660517) (lf 126456051843126)) (node (lf 11879686309) (lf 1925327) (lf 974931) (lf 11879686309)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 7449747535) (lf 9224480056518695862450)) (node (lf 10403111059) (lf 101717107859607) (lf 531476438915366982) (lf 3350935)) (node (lf 51131384602653) (lf 35738356244535) (lf 69825498701915) (lf 15771861020)) (node (lf 127005338443943) (lf 56630687948871) (lf 9076870067985174806694) (lf 17047249022))) (node (node (lf 1006706695) (lf 11879702673) (lf 53331750395977) (lf 8523800631)) (node (lf 46731190509573) (lf 101717040857256) (lf 119311441764553) (lf 3244349)) (node (lf 270353) (lf 106115691372719) (lf 123710025162959) (lf 100066832859176)) (node (lf 3288670245) (lf 8486466157489704943750) (lf 16980484301) (lf 15772336214))) (node (node (lf 2751537159) (lf 12282405043) (lf 123709085524113) (lf 17114816731)) (node (lf 1237015) (lf 9224227824150620029082) (lf 1810525) (lf 3211631)) (node (lf 106113677893777) (lf 106115691323553) (lf 123710025212065) (lf 117659824472116)) (node (lf 483373) (lf 7969930299079227113608) (lf 9372022478413690945710) (lf 483373))) (node (node (lf 756683911430455428) (lf 103915996881045) (lf 1744981) (lf 572022031244836926)) (node (lf 100065692762246) (lf 106115557138605) (lf 139103322218709) (lf 123154966773776)) (node (lf 95119098552453) (lf 1459208065542299652) (lf 134156258132132) (lf 13087801408)) (node (lf 11611185293) (lf 1679437) (lf 679987) (lf 11611185293)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 14027448519) (lf 2072821)) (node (lf 7748434236364146507923) (lf 135801968320663) (lf 531476438915268630) (lf 3244315)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 6510338135) (lf 12080021539)) (node (lf 100617059360903) (lf 127007486189767) (lf 598057) (lf 126457259802696))) (node (node (lf 2617434119) (lf 12953460909) (lf 123709085573321) (lf 17114783975)) (node (lf 99516339626131) (lf 4228358203) (lf 119311374647496) (lf 3293509)) (node (lf 6509830161) (lf 140200551833775) (lf 140202699579599) (lf 116559507521576)) (node (lf 101716168335525) (lf 44535120453641) (lf 69826438291535) (lf 15772418144))) (node (node (lf 4899020805) (lf 12282388627) (lf 5839167571) (lf 139104127525053)) (node (lf 188423) (lf 35738221977645) (lf 53332555767837) (lf 3252619)) (node (lf 105563922071696) (lf 869299194305118384) (lf 123709890896033) (lf 16912908340)) (node (lf 1925293) (lf 972891882211803272) (lf 15973843152) (lf 1925293))) (node (node (lf 918828891648401540) (lf 9002857885867424759956) (lf 522468140014665748) (lf 1148555360443547838)) (node (lf 17593662603272) (lf 139101174472877) (lf 139103322218653) (lf 139647641436176)) (node (lf 11342749829) (lf 14295834821) (lf 134156257886372) (lf 123158187999296)) (node (lf 8707709976289488437388) (lf 14027432133) (lf 2007251) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 13758931085) (lf 2023603)) (node (lf 7674638256168252850312) (lf 279253416822489110) (lf 9003002018649834406084) (lf 3187075)) (node (lf 10404369013426366930962) (lf 139100905906333) (lf 8265136760400524181660) (lf 105563585773596)) (node (lf 30239724216359) (lf 13758931077) (lf 131407143297191) (lf 13423370312))) (node (node (lf 13221568645) (lf 35737416605737) (lf 13893165199) (lf 16443416757)) (node (lf 46732801122323) (lf 9076653869361651826838) (lf 9076798002144061571270) (lf 3309863)) (node (lf 423372451980984334) (lf 8523341883) (lf 6376087639) (lf 14227767331)) (node (lf 1035923583082487942) (lf 127008023109831) (lf 2056427) (lf 123159530176596))) (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 14027448465) (lf 16577650871)) (node (lf 117110136348821) (lf 12685107355) (lf 14967087323) (lf 3260747)) (node (lf 35736342732817) (lf 35738289143840) (lf 53332690051153) (lf 16912810024)) (node (lf 101716168319113) (lf 114912455614661) (lf 16040911023) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 522450545680990244) (lf 14430150867) (lf 9335178535360133824700)) (node (lf 5838921751) (lf 11658617006051033448476) (lf 123709890978005) (lf 98965710602256)) (node (lf 417827) (lf 1614019) (lf 1013431976446263456) (lf 116560447045686)) (node (lf 3288703013) (lf 1925325) (lf 15839396016) (lf 3288703013)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 1695823) (lf 1859795)) (node (lf 10134659219) (lf 531458844581478422) (lf 9003002017000365523092) (lf 3260675)) (node (lf 119859250954395) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 117658213859356)) (node (lf 56628540137479) (lf 47834058006599) (lf 1071983720075411622) (lf 15436636262))) (node (node (lf 13221666949) (lf 11879702697) (lf 1712209) (lf 974935)) (node (lf 3556941829) (lf 106115288719529) (lf 9076798002144061472918) (lf 3260715)) (node (lf 2214830097) (lf 8523341871) (lf 8523604047) (lf 2064419)) (node (lf 22542605918217) (lf 7896134315035445444742) (lf 16980484301) (lf 139652204838996))) (node (node (lf 13355901063) (lf 3557187603) (lf 123709085556881) (lf 17114833147)) (node (lf 954862087519248530) (lf 16845889723) (lf 14967070875) (lf 3277149)) (node (lf 6509830161) (lf 106115691421857) (lf 53332622934048) (lf 13087703092)) (node (lf 828755251310133384) (lf 119311039013061) (lf 140203773452495) (lf 828755251310133384))) (node (node (lf 110510650499205) (lf 103916265447589) (lf 14430134419) (lf 572024230805094462)) (node (lf 47832446984199) (lf 103916399665309) (lf 121510733455517) (lf 109960827043856)) (node (lf 29140078338053) (lf 1613893) (lf 15235326117) (lf 15772074038)) (node (lf 12685025453) (lf 1794243) (lf 974899) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 5436465167) (lf 958549)) (node (lf 12013723795) (lf 135802102669479) (lf 423386199232135190) (lf 3178761)) (node (lf 51131384569877) (lf 69823350956091) (lf 6510338139) (lf 16912711708)) (node (lf 100616656707719) (lf 56630687883271) (lf 843849) (lf 116561655005256))) (node (node (lf 1543577607) (lf 106114751766697) (lf 53331750395921) (lf 7986798679)) (node (lf 46732801187861) (lf 105565532897448) (lf 123709622509769) (lf 3277117)) (node (lf 532513) (lf 140200686117047) (lf 140202833862871) (lf 105564391079976)) (node (lf 2751766537) (lf 1646665) (lf 16980484269) (lf 16913186902))) (node (node (lf 4899020807) (lf 12550840499) (lf 14027399313) (lf 17114816699)) (node (lf 188435) (lf 1548349) (lf 53332555817045) (lf 3244399)) (node (lf 123705863938193) (lf 106115557171361) (lf 123710025179297) (lf 123157382692916)) (node (lf 1342104577880981538) (lf 936859236700815496) (lf 16040960209) (lf 1342104577880981538))) (node (node (lf 900799099506311300) (lf 134702322458773) (lf 522468140014780484) (lf 140203773386943)) (node (lf 117657878806662) (lf 106115557138589) (lf 123709890928797) (lf 126453501706256)) (node (lf 11611218085) (lf 117111747322053) (lf 129757540286628) (lf 109964048269376)) (node (lf 15906218149) (lf 5436448837) (lf 2023669) (lf 15906218149)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 14966989007) (lf 16980549845)) (node (lf 1220629) (lf 7010591510958326464662) (lf 122610110881991) (lf 3178789)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 69825498701903) (lf 12214255651)) (node (lf 127005875364007) (lf 113812943986823) (lf 197918938693672) (lf 15772221512))) (node (node (lf 4764917767) (lf 11879686289) (lf 14027448521) (lf 17114783959)) (node (lf 117108525670547) (lf 4094124083) (lf 123159866687688) (lf 3227975)) (node (lf 6510092321) (lf 864796144299327662) (lf 1008928926708973774) (lf 117659019165736)) (node (lf 101716705222823) (lf 4899528713) (lf 69826438291503) (lf 16913268832))) (node (node (lf 2751602697) (lf 12550824083) (lf 6107603027) (lf 1139548161054703836)) (node (lf 450583) (lf 35738221977629) (lf 53332555702301) (lf 3187075)) (node (lf 123156108116112) (lf 869299194305118368) (lf 1013431976714764496) (lf 139650057355316)) (node (lf 1532079) (lf 181425459019852) (lf 15973843120) (lf 1532079))) (node (node (lf 95667176464518) (lf 9002839869819446395028) (lf 119311307530389) (lf 1148555359906676926)) (node (lf 2147663892) (lf 139101174472861) (lf 139103053717709) (lf 10469269532)) (node (lf 12148121765) (lf 117111478853765) (lf 1892455) (lf 126456722931776)) (node (lf 1433647) (lf 14832771277) (lf 2007219) (lf 1433647))))) (node (node (node (node (lf 1597573) (lf 4228243495) (lf 15906611405) (lf 2056419)) (node (lf 7674638256168252833928) (lf 531458844581576742) (lf 8117540287063797563540) (lf 3195139)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 9298167940976811344028) (lf 13087506460)) (node (lf 30239321546759) (lf 14295801989) (lf 135805189808295) (lf 14228676692))) (node (node (lf 11074117765) (lf 35737416605713) (lf 16040845519) (lf 2023543)) (node (lf 1946329093) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 3162411)) (node (lf 423372451980951566) (lf 4228309039) (lf 8523604059) (lf 14362001443)) (node (lf 1035927981531652230) (lf 118211393151111) (lf 2072813) (lf 126458065109076))) (node (node (lf 11208351879) (lf 1466419) (lf 123709085556937) (lf 2056315)) (node (lf 117110136283269) (lf 16845873339) (lf 16846135515) (lf 3293515)) (node (lf 53328528777233) (lf 35738289045536) (lf 53332690051105) (lf 139649252048936)) (node (lf 6789194545579406164104) (lf 119310502125765) (lf 17114718415) (lf 2064619))) (node (node (lf 110510650499207) (lf 522450545680990228) (lf 14698586323) (lf 1139544861982818492)) (node (lf 3691175955) (lf 106115557187765) (lf 139103322218715) (lf 100065222246416)) (node (lf 1351717) (lf 1630403) (lf 1013430876934635680) (lf 117659958689846)) (node (lf 4094042157) (lf 1695939) (lf 958515) (lf 4094042157)))) (node (node (node (lf 106662426886276) (lf 12819243183) (lf 5436465223) (lf 1859763)) (node (lf 12013707411) (lf 105015777091751) (lf 9003002018649834291348) (lf 3293443)) (node (lf 119859250946194) (lf 9298023808193998979228) (lf 1826911) (lf 123155772080156)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 1108012517094375590) (lf 1925315))) (node (node (lf 13221798021) (lf 106114751783057) (lf 53331750412361) (lf 974903)) (node (lf 5704425477) (lf 106115288703145) (lf 9076798001593970114710) (lf 3309867)) (node (lf 4362346525) (lf 106115691405495) (lf 123710025195735) (lf 17046683683)) (node (lf 2751782949) (lf 8486430125394151096454) (lf 16980484269) (lf 123159664394326))) (node (node (lf 13356032135) (lf 3959873587) (lf 14027432081) (lf 16980599003)) (node (lf 954862087049461892) (lf 12550824091) (lf 14698569883) (lf 3318163)) (node (lf 6510092321) (lf 106115691389105) (lf 53332622835744) (lf 109963242962996)) (node (lf 828759099802173576) (lf 114912455598217) (lf 140203773452463) (lf 828759099802173576))) (node (node (lf 110512261111941) (lf 103916265447573) (lf 14698569875) (lf 572024230804963390)) (node (lf 118209782145171) (lf 139100906021045) (lf 139103053766813) (lf 116557896908816)) (node (lf 10773096719422698307588) (lf 46734412161093) (lf 15906414757) (lf 16912924726)) (node (lf 15906250925) (lf 1925339) (lf 1007699) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 6375989319) (lf 958517)) (node (lf 14161207443) (lf 105015642841239) (lf 531476438915366934) (lf 3211529)) (node (lf 103914654638229) (lf 35738356211759) (lf 53332690001999) (lf 139648446742556)) (node (lf 127005875314855) (lf 12027736546106405347334) (lf 843817) (lf 117661166649416))) (node (node (lf 2617319431) (lf 11879686313) (lf 53331750363153) (lf 7986798647)) (node (lf 46732801122309) (lf 105565532881064) (lf 123709622493385) (lf 3178821)) (node (lf 794657) (lf 140200686117039) (lf 140202833862863) (lf 13087604776)) (node (lf 216195324652584968) (lf 40136939708425) (lf 139104127393965) (lf 139652339056726))) (node (node (lf 1140924421) (lf 12148170899) (lf 15101206673) (lf 16846119099)) (node (lf 3691175955) (lf 35738222026805) (lf 53332555816989) (lf 3285391)) (node (lf 123708011454621) (lf 106115557105825) (lf 123709890961617) (lf 126455917625396)) (node (lf 1433773) (lf 972888033719779464) (lf 16040960177) (lf 1433773))) (node (node (lf 86321394720901) (lf 6936804533563976614036) (lf 522468140014780436) (lf 1148555360443678942)) (node (lf 2214780949) (lf 139101174472885) (lf 139103322218701) (lf 15771762704)) (node (lf 99517145063557) (lf 13758963909) (lf 134155586797732) (lf 116561118134336)) (node (lf 15906349229) (lf 6241787981) (lf 2056437) (lf 15906349229)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 16040730831) (lf 16980549813)) (node (lf 1946329107) (lf 9076653869361651925158) (lf 119311441649815) (lf 3309861)) (node (lf 6375612439) (lf 8523358271) (lf 6510338127) (lf 12885426211)) (node (lf 127005338427527) (lf 127008023060679) (lf 1941739) (lf 16913072200))) (node (node (lf 4765048839) (lf 12953460905) (lf 114912858284177) (lf 17114783927)) (node (lf 117110136283283) (lf 4094124059) (lf 123159866671304) (lf 3342663)) (node (lf 2214830097) (lf 1144019871287689390) (lf 1144037465621479630) (lf 123156577386536)) (node (lf 101716168335497) (lf 44535120437257) (lf 1648378493358686254) (lf 139653010145376))) (node (node (lf 4899086345) (lf 1482805) (lf 5704933395) (lf 1139548161054703804)) (node (lf 712727) (lf 35738221912093) (lf 51132995575837) (lf 3219847)) (node (lf 123158188531856) (lf 869299194305052832) (lf 8302034753247350751392) (lf 105565330604086)) (node (lf 1925295) (lf 1695949) (lf 130857723101360) (lf 1925295))) (node (node (lf 113261375774854) (lf 9002857884217955877012) (lf 121510599237829) (lf 1148553160883421374)) (node (lf 1476558856) (lf 103915996946589) (lf 121510330736797) (lf 92369446043676)) (node (lf 12148056197) (lf 13490495621) (lf 7449927751) (lf 15772155968)) (node (lf 3288719399) (lf 15906513101) (lf 2056439) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3609783190689 0x1f3e1c985170925 0xa7614e86050549 0xa02152c0b101f9) (w 0xa8213bc2770bfa 0x116c24b428184a6 0xcc419b81e08fa3 0x17ac2f7866e8663)) (q (w 0x126c2f584948fa7 0x126e202807a892b 0x17ae33385f70cc5 0x99a331c51b0929) (w 0x199e12486190162 0x1f5631e853b0949 0x15ea3ebc38f0929 0x162a2bac5750bf2))) (q (q (w 0x3f22bdc6050c1e 0x182433b47d981ca 0x169c32e47db8c06 0x1f7e30e864f0fbb) (w 0x46408e82c5021d 0x1f862f88288821f 0x17cc24b47e38cde 0x17ec24347e58bda)) (q (w 0x18242444487891e 0x1f9e1248288891f 0x193432e47e981d6 0x116c23b47eb8c3a) (w 0x1fbe31e84a88fdb 0x1fc631c80eb0931 0x180c25647f388b6 0x14cc1cc84a7894e)))) (q (q (q (w 0x1fd61be848a895b 0x37c33147f7818e 0x84c14781a68cc7 0x1fee2d3875a8ff3) (w 0x19723fec5a70f55 0x193433047ff8bfe 0x200e2d387ea9003 0x20163bb87810f06)) (q (w 0x1cec3a388030e89 0x201e36f86c09007 0x202617b861f1001 0x202e32683010cc1) (w 0xdec406c5a70ae1 0x19040cb858e901f 0x1dd43be875f073e 0x12aa408c7790e6a))) (q (q (w 0x9241344813873e 0x205e2f7866a902b 0x136c23dc61508f5 0x206e1ba84849033) (w 0x129a40ec64d0cbd 0xc6c337481f8742 0x207e29a881e9043 0x782411c60504f5)) (q (w 0x185c40a4825846a 0x20a600a8013104f 0xd8a415c375090d 0xc441a3482d847e) (w 0x9ac2f38262905f 0x9ae2d385ea84c7 0x179e30f861d0ea1 0x1b1a418c6290cdd))))) (q (q (q (q (w 0x7541ee86af0d9e 0x20d62e481e09067 0x65415148378b42 0x20ee12b827a9073) (w 0x8fc1ad483d817e 0x21062e485dc907f 0x1982421c61d0cc1 0x1ac2422c61f05ee)) (q (w 0x12aa358c1d50d26 0x119424448478bf6 0x212e31f82a09093 0x11e2426c7d30925) (w 0x187c330484f88b6 0x19440f048518606 0x140430e848890a7 0x215e287854e90ab))) (q (q (w 0x17aa42cc1eb03c1 0x2176281885b8b5a 0x3a42fc31b068d 0xc0c13d486184b6) (w 0x21960c8829c90c7 0x213a433c33903c1 0x1924337484f8c2a 0x21ae2d385da90d3)) (q (w 0x21b630186110545 0x1772437c4f70ab9 0x17cc23c48718b4e 0x1abe35781d490e7) (w 0x21d630e84f31001 0xa8a43bc4230ba5 0x65c32183a310c2 0x21e62fe865c90c3)))) (q (q (q (w 0x21ee237810709a1 0xa8a43ec7d3092d 0x187c431487f8c8a 0x8fc0e7486384a6) (w 0x220e27f882a9103 0x10b4442c05107b5 0x22261bd8576910f 0x99a445c6570c25)) (q (w 0x201c369488d8be6 0xd1a369c5bf07ba 0x223e09e8807863e 0x1a22448c64d0ced) (w 0x435588938db6 0xbbc18081e0912b 0x444986c2912f 0x924132489387ba))) (q (q (w 0x226e36d86c29133 0x227631885190925 0xa1a44fc5b30ae1 0x228e31988a18492) (w 0x2296178830503c1 0x26a348c6930d21 0x964309469384ae 0x11d41b68570914f)) (q (w 0x20ee05d883a9153 0x124a455c25903c1 0x228a456c45b0c62 0x193c30948a38636) (w 0x22c605a8476915f 0xd72459c61909b6 0x16c41f848b5865e 0xd9c2f185dd0836)))))) (q (q (q (q (q (w 0x178c0f785da916f 0x1fa631c87e89173 0x125245dc65503c1 0x2ac38048bd81ca) (w 0x23062168550917f 0x1a2634586890001 0x1a2e109820d06b5 0x230e13485f308ed)) (q (w 0x2316109820d06bd 0x222a463c05d0201 0x1ac436c48c988d6 0x1b6606980fc8d63) (w 0x232e0ce88ab0541 0x9e2466c09d08f5 0xb3430948cf84a6 0x6740f088cb04b2))) (q (q (w 0x234e0c981e091a3 0x75240ac0b11029 0x9743094895912a 0x1aac0ea48d58caa) (w 0x235e09481028d57 0x782361c6c307b9 0xbb40f048d985ce 0x14408142ed85fe)) (q (w 0x236e439826885ff 0x9ea46ec0ab0e11 0x2c413448df83e2 0x37415248e18c32) (w 0x22fe05888be91c7 0xa32472c5b50ae5 0x1c12473c63301ba 0x19ba474c14f0286)))) (q (q (q (w 0x1a0c00048eb8be2 0xcac47346838d0a 0x239e26d84768d0b 0x1532476c4db0a99) (w 0xcd433c48ef8286 0x22b628c88ac91e3 0x22ea479c0d30929 0x59447048bb8b4a)) (q (w 0xdb423a48f582c2 0x23e612c82d291ef 0x19e247dc09d01f9 0x17b414248fd8c9a) (w 0x136c3814285851a 0x16fc18a86b0851b 0x1ac6335866f0416 0xa2a47fc2490515))) (q (q (w 0x15da480c4990be6 0x2b40814903870e 0x241e12382a0920b 0x184a484c387090d) (w 0x1cd2485c46904b6 0x1fb2486c75f032e 0x243e05a861909b6 0x2282410c6331041)) (q (w 0x119425449118632 0xb4416786129227 0xb161628308859f 0x2362168c2290691) (w 0x764187430985e6 0x1194245430b8616 0x236618f866e861f 0xffc2ee49158a56))))) (q (q (q (q (w 0x85403f49178bc6 0xd7411783089233 0x2ac381491b86c2 0xd8c11c8330923b) (w 0x7ac13c491f86ba 0x24860f7865f0c16 0xcfa491c1330dcd 0x3d2492c1d703b2)) (q (w 0x1292493c0050006 0x14bc25249298a66 0x11b4255492b88d6 0x24be32280ef125b) (w 0x191419a85350cf5 0x12bc2aa84aa9263 0x18402e86ec8aab 0xba417c81e08ddb))) (q (q (w 0x13402782a285d3 0x16ec2de883285f3 0x24ce2b4858a8b7b 0xba249ac23106c1) (w 0x24de1b083630666 0x8c40f082e91169 0x159a45ac9370476 0x159249cc4f7088e)) (q (w 0x158249dc4410a66 0x164a49ec52f09d2 0x25062dc893f8716 0x250e3da852b0f95) (w 0x7824a2c60b04f5 0xd8c19783330476 0x67414f494786ba 0x252e2dc866a9293)))) (q (q (q (w 0xa7a4a6c32f03c1 0x12a24a7c63f066a 0x12c448949518ab2 0x8401182769227) (w 0x25562dc858892a7 0x1e6a4abc07307b1 0x68a4acc59b0b2e 0x256e10982990096)) (q (w 0x9da4aec5a70cbd 0x83c42c495f813a 0x2586022858e90b3 0x14ac4b1c62d0fa1) (w 0x17e4307827892cb 0x17e4307827c92cf 0x25ae22885e292d3 0x163a348c6910001))) (q (q (w 0xc224b6c5690c82 0x17d4478496f8462 0x68415148f18bee 0xd84199830892e3) (w 0x18c448a497386c6 0x25d6160833e922b 0x9f2433c33b10cd 0xa7a4bbc62302fe)) (q (w 0x84c1514979842e 0x25224bdc2530502 0x190c14049498c86 0x25fe1c5849292fb) (w 0x25d6140897b12e9 0x1fba46fc8df04f9 0xb1c30947ef8a6a 0x260e22b80869303))))))) (q (q (q (q (q (q (w 0x25d6129897504f5 0xa024c2c1f50bd5 0x19e24c3c3350c7e 0xdec24549899176) (w 0x263622883d89317 0x263e00480030195 0x15c24c8c4f30911 0x7824c9c5a906ee)) (q (w 0x25524cac2fb05d6 0x77418649558716 0x182c33c41dd83ae 0x26662b48588932f) (w 0x19fc33d85c91175 0xf7444d86b89337 0x25bc4a3489b86e6 0x8ec1b1496f92e6))) (q (q (w 0x181c2bc497385e6 0x19fa4cfc65d133b 0x126a33ec67d0bfe 0x11c48c449b8052) (w 0x174e2d085d28cff 0xeba1d9c3670765 0xd9c1d643af86ce 0x11c61b48470875b)) (q (w 0x12b21c4c3650711 0xd9c1d844ad896a 0x21de2d088768763 0x63a48cc2a9130d) (w 0x5840b7418f82c6 0x202e30f880a82df 0x205240fc4b5103d 0x188444448158c32)))) (q (q (q (w 0x239630d88e49113 0x1f3a481c6211205 0x186c4cf47cf8c6a 0x24861808920930f) (w 0x22da465c6431195 0xd9c43048b783b6 0x267e319866e90c3 0x2468c64311a1)) (q (w 0x1a1c000468f8d1e 0x634680008d0f 0x752346c6a703a9 0x1ab40ea46a78d52) (w 0x1aa636083dc83ab 0xf72356c6c507b9 0x1b241ee46c18d8e 0x1a8636e86a087bb))) (q (q (w 0x1a1a346c6dd0d19 0x1b7c35346878dbe 0x1aa636f86a88d4f 0x1af235cc6db0d71) (w 0x1b5c00046bd8db6 0x75636b81d48003 0x1aea356c6d70d59 0x1b3c34746bb8d9e)) (q (w 0x1b0636786c08d1f 0x3a362c78f001d 0xda400743e787ce 0xd961b2800e86d3) (w 0x3a363c721001d 0xdac007436786ce 0xf861f0800e86d7 0x3a1f6c3ed001d))))) (q (q (q (q (w 0x1e1400746c98e6e 0x1b5e3c3800e8d9f 0x3a36dc773001d 0x1e4c00746dd8f22) (w 0x1c863c4800e8dbf 0x3a39bc761001d 0x1e2c00747618f1a 0x1d363a6800e8ee7)) (q (w 0x3a375c6eb001d 0x341f8400f8e0e 0x1e00383f0801b 0x2482005c00b07e1) (w 0x232c14e43f18c3e 0x1e1618c87e88e0f 0x121c234837d06d1 0x1e1e30e84f30912))) (q (q (w 0x22523c4c2dd0e29 0x5ac3c5c24d0496 0xf6a3c6c26304ce 0xf6a3c7c45106f6) (w 0xa223c8c45106fe 0x163a3c9c31901d6 0x232e0cb88958c86 0x17943288237060d)) (q (w 0x186c2d385eb0cba 0x16a422585da860f 0x26860fb86609243 0x99a4d1c32b0fd1) (w 0x95c13e49a58492 0x219c42549a782f2 0x26ae18f83449353 0x17042ee49ad85ba)))) (q (q (q (w 0x19ec10d833c935f 0x1a2219ec64d1122 0x125c24a84630722 0x26ce0bb827c9363) (w 0x21b6436819506d1 0x1f324dac4410ab9 0x65c2c549b785ba 0x18fc2b485c11373)) (q (w 0x26f628085ea9377 0xd7411782391299 0xccc1b0494d86c6 0x25344ca822f137f) (w 0x270e01582789383 0x224e22f845d1125 0x99a4e2c0ab0205 0x7bc429487390e6))) (q (q (w 0x19ea429c5eb0cc2 0x35c34449c78c9a 0x272e290854c9393 0x3f24e6c0dd0511) (w 0x144c43449cf81ba 0x274630484aa90d3 0x1f8a28ac5150a99 0x2ac07e49d381ba)) (q (w 0x94414449d581ba 0x35407e425181ae 0x135428a49d78146 0x276e09486d893b3) (w 0x15324eec4d508e9 0x278626a89df8a26 0x233a4f1c63d138d 0x17cc14449e58552)))))) (q (q (q (q (q (w 0x27a6328866093cf 0xb9617281d50d69 0x277a000c0010d31 0x374080469989ae) (w 0x27ae16f834893bf 0x27b619585210ce5 0x206a4f7c4070cc1 0x3436d49f189fa)) (q (w 0x1b7a4f9c0070016 0x27d63e480070016 0xa824fbc4d308ed 0xc9433749f98552) (w 0x27ee3258521064b 0x27f602980db0201 0x4024e4c0e11391 0x147c2a749ff80c2))) (q (q (w 0x280e25984889403 0x19ca3fbc6250fed 0x1782102c201040a 0x40a502c66d0b72) (w 0x1aa43654a07813a 0x9fc12982b48d53 0x1aa421c46cb84ee 0x19041cf84a48873)) (q (w 0x94c154827a8d53 0x119425984a89413 0x168410b88969417 0xd6c179899a941b) (w 0x1b72507c2a9066a 0xa12508c0f101de 0x2e2509c20103fe 0x4dc2a640018002)))) (q (q (q (w 0x16405781028173 0xbdc17a8714942b 0x187c17b8a08942f 0x28662e085e29413) (w 0x233a50dc1050249 0x2876154861f05ee 0x138a50fc33506b5 0x1a2436680a3013e)) (q (w 0x280a510c6c30d5a 0x182c3304a0388ca 0x20c2512c27f1447 0x2892418c3150c96) (w 0x170433e4a258c3e 0x28a61cf8588944f 0x11942464a2b8b82 0x28be16a8344945b))) (q (q (w 0x14742a784130cd5 0x27e612989f89463 0xd9220ac4150a9d 0x1840814a33805e) (w 0x80e1018a1a946b 0x286e23284b31025 0x27e20d6c1ad0515 0x31c36e4a378c8a)) (q (w 0x18f42e085909473 0x28f604e89ce9477 0x129a51fc3110cdd 0x27ca520c0d30a1e) (w 0x14843d649f38efe 0x291636a85be9487 0xa2a523c64b0cd9 0x171c4484a4981ba))))) (q (q (q (q (w 0xc042d7881c9497 0x341b34a4d8c3e 0x29462e0858a949f 0x294e11182250d5d) (w 0x162a52ac31d068d 0x266a52bc5c5033a 0x18fc19a8a0f0476 0x1c0058720941f)) (q (w 0xd6a52cc7b3001a 0x162252dc2a90666 0xe7c2e084af0c1a 0x297e303868094bb) (w 0x28ec52e858912b6 0x256e1cf86410b82 0x28ee31280bf1315 0x19141d080f10955))) (q (q (w 0x19cc2f4867094bb 0x19c632886648bd3 0x19ce14485f11041 0x2622530c3311335) (w 0x262611d82310662 0x2624531c5c1122d 0x11943544a658b82 0x175c32f46a98966)) (q (w 0x29a61cf83d894cf 0x1f2a535c6510cbd 0x28543444a6d8a42 0x28ca4fec9fd13ae) (w 0x144c3604a158016 0x144c3614a6f8a3a 0x11744ee45138a3a 0x1f2400689f493bb)))) (q (q (q (w 0x29c6319866c93eb 0x1532539c5b90bd1 0x8c40f04a7589a6 0x10dc2a74a778476) (w 0x29e65268330886f 0x29ee257860d0b1d 0x293e1cc83a1149d 0xd9a339c6330ce5)) (q (w 0xc6c3394a7d817e 0x162410b81a28ce7 0x941e84a7f8b1e 0x2fc2454a8187b2) (w 0x270e4e1827a9507 0x2a161d080f1094d 0x19e2543c46d06d1 0x13f43f54a898b92))) (q (q (w 0x120c13f4a8b8b5a 0x284e5098346951b 0x3740b181650515 0x2a3e1dd810082c7) (w 0x2a4606e83190511 0x72a500c42f1401 0x69c0e54a9380a2 0xc5c0c58286952b)) (q (w 0x6341454a978c6e 0x1abc355868f1392 0x89e11383489533 0x129254dc191053d) (w 0x18f45154a9d8a72 0x18de31b8a989457 0x13421084a30759 0x2a7e28d854c9533)))))))) (q (q (q (q (q (q (q (w 0x141e28683e30a0d 0x23b221bc14d086d 0x34c14e450d8292 0x2a8e21d85649543) (w 0x23f2552c4210765 0x154c3304aa78c7e 0x2aae27984869553 0xbac4ca8a77137d)) (q (w 0x190c4b84947928e 0x18ec2e0898892e3 0x258602189609313 0x2072556c5a90bc9) (w 0x17244ca835b0bae 0x16140d24aaf91fa 0xd72558c04f042e 0x258a559c9730662))) (q (q (w 0x3ac4b14ab58a36 0x2ae62ca8740956f 0x14844764abb8e72 0x1a0c35b8372957b) (w 0x2afe233848c8d6f 0x2b062d5817d0ae5 0x2b0e09e851b0a9d 0x125a562c5690ae5)) (q (w 0x86c4bc4ac788b2 0x2b2623284aa92f3 0x2b2e06380bf0d91 0x1782557ca79155d) (w 0x12c0d24acd885a 0xbf42808800959f 0x23402586c895a3 0x17aa569c2a1053e)))) (q (q (q (w 0x17c07d4a7594ea 0x2b5e232848495ab 0x2b6625b837b0909 0x2162424c4b11091) (w 0x37c4b24859865e 0x2b7610681a495b7 0x21644674adf853a 0x2b8627985ea90b3)) (q (w 0x2702571c4510bc9 0x3044bb49c182b2 0x2b260788ac895cb 0x14cc573c43b0ab9) (w 0x12d4228856495d3 0x1304261847695d7 0x130e157882c8983 0x20b6124862f0511))) (q (q (w 0x1222576c5690c25 0x2712577c485005a 0x50c2a849c58286 0x2bce05480fc95e3) (w 0x53c07e4af58286 0x2066055881895ef 0x157257cc5190a19 0x158a57dc451096a)) (q (w 0xe6c2c44afd88ae 0x2c0631d85cd15ff 0x2c0e31d85c10ced 0x19f2582c6411451) (w 0x99a583c5c70a6e 0x924584c0b505ba 0x188c4d34b0b8c2a 0x2c3632084aa934f))))) (q (q (q (q (w 0x17aa587c1f50301 0x19044094b1185fa 0x5e415782769027 0x2c562b7848c9627) (w 0x2c5e30e85010cc9 0x186c32682fb0cbd 0x37418882889633 0x2c662da8b189637)) (q (w 0x2a4258ec1530109 0x15a44444a918492 0x2c8630e8990963f 0x1532591c4430ac9) (w 0x9244e64b25829e 0x2ca61148346964f 0x2cae319832b164d 0x2cb6252804d0951))) (q (q (w 0xc64597c13d068d 0x2cce2d385729663 0x15ca59ac3890aed 0x17c0804b3784da) (w 0x2cee1bd85709673 0x262a59ec0e50201 0x18744f8498b8c42 0x2cfe23284b313e3)) (q (w 0xa123f0c62f0fc1 0x10f41ed4b418306 0x2d1630d87dc9687 0x2d1e2ff86091659) (w 0x3f25a4c1410689 0x2d360558b4b8256 0x14d45754b4f81a6 0x2d4e11f85e496a3)))) (q (q (q (w 0x176a3c9c62f0f25 0x1740814b558422 0x15725acc0ab16af 0x11a42444b5b8a6a) (w 0x29ae2d38a6a96bb 0x262a5afc20f0bc1 0x15a42bb4b6188d2 0x257630d895c96c7)) (q (w 0x2b425b2c31b0685 0x18bc5484ad18c3a 0x14c432984d096cf 0x107420f867c96d3) (w 0x2db6596836696d7 0x19725b7c39b07a1 0xffc2428b718c12 0x16425b9c61d07f6))) (q (q (w 0xa225bac641073e 0x2cb25bbc2490636 0x1e40434b7988d6 0x9aa5bdc44f010f) (w 0xc0c4ae4b7d8606 0x50c4e54b7f8c9a 0x2e0621e85e29397 0x15425c1c41f0bb9)) (q (w 0xf42443c103110e 0xe6421e8b8586f6 0x2e260b38574970f 0x178a5c5c5cb0bb9) (w 0x2dac2f04b8d8b8e 0x2e3e09e834496d7 0x12a256bc37b15ad 0x18342b84b9188d6)))))) (q (q (q (q (q (w 0x15dc58785709727 0xf6a587c5fb0c1a 0x20bc3404b9588a2 0x203630d880c972f) (w 0x1f725ccc645054d 0x12123eec61b0c9a 0x1faa5cdc4f30c3a 0x65c1514b9d89e6)) (q (w 0x2e861238266973f 0x19924d6c12f1359 0x188c13e4ba389a6 0x14dc5254ba584a6) (w 0x2e9e09e83489497 0x9ea0f9c1f30301 0x5e45d24ba98556 0x1b41e94bab8556))) (q (q (w 0x2ebe3f2828a975b 0x2c003800d0dad 0xeac5434bb18f52 0x2a1e32084a70952) (w 0x2ece0bc825504f1 0x1772412c22b1049 0x17ac45285c5045a 0x2ede321829e976b)) (q (w 0xeca5dcc45b0931 0xf441ed8423008a 0x2ef631d85889777 0x229a50dc6411435) (w 0x18ec2c848a78c86 0xbc0c04bbf8b82 0x2f0e18187049783 0x19c25e2c5691195)))) (q (q (q (w 0x1a42338c1e1114a 0x2a5e3c0a5016e 0x2a9a5e4c43b088e 0x1f941444aa790ce) (w 0x2f360728bcb8c72 0x19740fb82c103c1 0x4ac5794bcf8cc2 0x9c00f81c697a3)) (q (w 0x1e2e3c58266803f 0x2a7256bc62115ad 0x125a54ec63d08d6 0x116c3168bd381be) (w 0x206e278881a97ab 0x3b4145803f0931 0x2f66207839697af 0x14ac314831f10f9))) (q (q (w 0x2f761998a9a97b7 0x26ce31280c71365 0x3f241cc0f11071 0x4bc4d54bdf825e) (w 0x187c3964be185aa 0xaac12982c104f2 0x7440a082fe97c7 0x9e418481ed0e3e)) (q (w 0x5e45f181e10c46 0x27439580bb0dfa 0xaac129828112f6 0x7b431189c28177) (w 0x840e88be303c2 0x65405d86c702ee 0x1cac151897b0502 0x73205dc2ab04a6))))) (q (q (q (q (w 0x1cba140c1770042 0x2164433871f17b6 0x73c13a827302e2 0x3c40208727039a) (w 0x1cac14c82810d8e 0x9d604680d30556 0x7445ef823f0e3d 0x5dc06080210dfa)) (q (w 0x9d414f804b0d8e 0x94c05d80d3011a 0x73205dc09d0556 0xa04363804102f2) (w 0x2ec155808d0536 0xc2419988648183 0x94c395817904f2 0x30405d85f50556))) (q (q (w 0x9d602881d08183 0x3fa140c20f0391 0x37c5ed429b81be 0x1c9c060871f10b3) (w 0x2ec31f86450e5e 0x65404980f48177 0x2eaa049c29f05a6 0x67449940bb8176)) (q (w 0x1c7e09a89aa8183 0x4d407e472f85aa 0x2ec2cb87189267 0x190c2e280c097b7) (w 0x25b25edcbdb0e52 0x166c3918be3873e 0x1cb4407872497cb 0x22bc0064be78c2a)))) (q (q (q (w 0x15c4519837708da 0x170c39685a70ae6 0x2f941cf81a10b12 0x1ca42b486430e56) (w 0x22be2cd87230b2e 0x116c5f2cba308e9 0xdec0f087250ca2 0x15cc2b8817d06da)) (q (w 0x1c9c39688970b4e 0x2f6c129872b115e 0x1ca42b4862317ce 0x1c642cd87230b2e) (w 0x18543f640bb8176 0x1c8e26d88ee8e33 0x3f2393c4db1395 0x205c24b4729826e))) (q (q (w 0x205e2b48a2a8fdb 0x1b1a3e6c2d50f99 0x1b1e003800b001a 0x2ec38e862f02c5) (w 0x58e09489ce8177 0x267a38ec17d11c9 0x374290832b0fc2 0x1194259898a915f)) (q (w 0x272e31d88fc933f 0x15a45144bdb8b82 0x2f9e20183889453 0x2eca51dc4691475) (w 0x2ece157862305ce 0x24d25f4c13f0205 0x2acc4b983090662 0x162c21183ac926b))))))) (q (q (q (q (q (q (w 0xdec310848c92e7 0x25ce4b988ca9567 0x2a7a5f5c137153d 0x171c5c04a9f89a6) (w 0x2fb604e82689703 0x23da5f7c259053d 0x182424648f789a6 0x2fce2e4899497e3)) (q (w 0x138a5fac41d0acd 0x14645924bf787ee 0x114425b856697f3 0x2ff609b854e97f7) (w 0x28c420785ef1139 0x30632180c09463 0xa2a363c72b0d8d 0xbc1c44bff8c5e))) (q (q (w 0x140447a87249803 0x1b1a392c0bb0e36 0x17742f285cb07f6 0x15c40178181045a) (w 0x193c18288a50ae6 0x169c5a2826b0c0e 0x1c9430d80bb0e56 0x1c962d785ea8d8f)) (q (w 0x1cae2d6844b0bc9 0x1b1c37e80a904d1 0x1c6c30b816102ca 0x12c44c840bb8176) (w 0x21720b0c4650c3a 0x2ec396416585fa 0x1b1e2598ad68177 0x2b6237ec4b70f1d)))) (q (q (q (w 0xff45b9471b8c42 0x1e3e30d8a6a8e5b 0x20e247ac6451591 0x12cc5c348398c8a) (w 0x1f7e27587de9323 0x1e1a4f6c63313d9 0x12d45744787896e 0x25be154896e94d7)) (q (w 0x2992439c61910e5 0x18b45dc4a658c76 0x2b5e31c8bd69593 0x1fb256cc639175d) (w 0x1406847ed8c62 0x18042c840cd819a 0x185c4d240d18b1a 0x16461f28a648b1b))) (q (q (w 0x24b24d2c61f155d 0x5c450e492d811a 0x135426c83dc94cb 0x2dce27d8b7c955f) (w 0x17ac51286091629 0xc0c2808a258cc2 0x3450a4b7d818a 0x2aee4ac8aba942b)) (q (w 0x1ada5c3c61704cd 0x13bc42846b78176 0x100c2f548518c9e 0x2ee62298566975f) (w 0x12625ebc4011801 0x12ea601c46301b2 0x30162b0856308a2 0x301e15d82bd050d))))) (q (q (q (q (w 0x17aa604c0e501fd 0x1572605c5af0602 0x125a606c451096e 0x55c2b34c0f81b2) (w 0x304622884b709ea 0x29f2609c4d30aa1 0xf1c2444a7d818e 0x18f423584ae982b)) (q (w 0x305e0728ad8895f 0x1eda0a3c1470aa1 0x1dc260cc5210a36 0x1d9a60dc6290c5e) (w 0x21f260ec62d0c5e 0x21f6075852b0656 0x307e098813b0dc1 0x2ea25facbf50ac1))) (q (q (w 0x52c1134ba984a6 0x269e05f89a6844f 0x30860208045094d 0x24ae320839f1255) (w 0x19aa5d6c37d1759 0x1fb2611c6490a46 0x125a612c0df0a56 0x19b2292c0df0a4a)) (q (w 0x1afc1cb4c278fc2 0x17e4306848c9853 0x37c09a81009857 0x153c1fb854c985b) (w 0x1ac605d86b0985f 0x1e322dec0bb0b79 0x2ec341478d8176 0x1a1e05d86868d07)))) (q (q (q (w 0x1a42449c0bb1125 0x2ec34446918176 0x1a3e05d868e8d13 0x1aaa357c0bb0d5d) (w 0x2ec34646ab8176 0x1a9e05d86a68d1b 0x26c20eac0bb03a9 0x2ec41949b18176)) (q (w 0x294e05d8a529067 0x27f2172c0bb05c9 0x2ec51049fd8176 0x605d80009443) (w 0x18da4e4c0bb1391 0x2ec3c546378176 0x2ee05d8bc68f17 0x63a2f6c5ed11d5))) (q (q (w 0x1b32352c68f0d4a 0x2f1e5fb88eb8d5a 0x1b525fbc68f0d5d 0xa8a2dfc5bf0d12) (w 0x15a44dc46d58af6 0x7d40f585de9863 0x18c34186949867 0x5bc347869e8d2b)) (q (w 0x1abc34d8202986b 0x1dca101c68f0d12 0x1eec00680070016 0x16b422485da986f) (w 0x30ee34883dc9873 0x12a261ec15306bd 0x30fe236864501de 0x1144620c5a70bc9)))))) (q (q (q (q (q (w 0x2ebe2008bae9887 0x21e25f9cbf311f9 0x18ac3e248798c16 0x2a43854c458c52) (w 0x472624c0b1188f 0x129a0fcc1f903ee 0x30d2625ca87075e 0x313613282670032)) (q (w 0x7be0fb81ef06bd 0x4d4627c0df01f9 0x314e15588ce98a3 0x19040cc83ab0b1d) (w 0x145c28886c298ab 0x26a40c888aa98af 0x219c34048ab853a 0x2c2630c8b0898b3))) (q (q (w 0x2e7a62dc36f1875 0x841e94b9f8c86 0x26ca62ec37d090e 0x60c49f49b38556) (w 0x2f4e2958bd2927f 0x1d0a62fc1970b25 0x1c643d94c61847e 0x168422885da8e33)) (q (w 0x166c3a14c638b3e 0x164a632c79d047e 0x190c6184c678306 0x134c2f587c69863) (w 0x2c1438c4c698b3e 0x168463280b118d2 0x2cea38cc34b0b46 0x2cee2d1859f0c42)))) (q (q (q (w 0x167c2d2861d0cbd 0x31ae02283ac98d3 0x1c643d48c690f8d 0x8fc5e047198696) (w 0x76c31085730ae2 0x26e2634c5a30b3e 0xe2c06849b98c86 0x17cc0c187f118db)) (q (w 0x16840728289050a 0x162c027858898df 0x3022638c5a30b42 0x31bc3d94c7380c2) (w 0x184c04886c498df 0x168c2d289c304f6 0xd2c1a78c710c46 0xe5a362c7190eb2))) (q (q (w 0x1db21cbc6c30d7a 0x189c321864118de 0x2c6a35ec3110d8a 0x94c3b682470c5e) (w 0x1af638c87590d7a 0xa1a362c50f156d 0x154238cc2490312 0x165c63049c38276)) (q (w 0x62406e828498c3 0x1af463087c098df 0x31d609981008d7b 0x152263bc0b101fd) (w 0xa7c3b64c798a42 0x31f60c48c1698f7 0x2b3e14f8acf0541 0x21f263fc1590acd))))) (q (q (q (q (w 0x18ec33c4c818c5a 0x1ea44fc8c689907 0xe2c24a88ad01a6 0x1f2428c86430b12) (w 0x1ecc2d286bd1906 0x1f042d085a3160a 0x60c63648ad98c2 0x1db40728ad9092a)) (q (w 0x318c61b8519115a 0xfbc2d18b050f66 0x320c3e483e507d6 0x168435e8c610f82) (w 0x30a21f2cc650b4a 0xe2c47943ef8d22 0x190c2c986bd854e 0x1f1c58b8712915b))) (q (q (w 0x23ce01683888e27 0xe2c3b680e51201 0x162c2c48183032e 0x168c58287b30c5a) (w 0x2f042b84c298b42 0xc7c1a14c618ae6 0x167c22b85da98c7 0x76c1f282450b42)) (q (w 0x166c3ce41db83be 0x1eca0efc7b3073e 0x3ac339424590fa 0x1db43d986738a32) (w 0x2ef432186410f92 0x1eec2d185a10b12 0x1e761f2877f03b6 0x76c3dd8221111d)))) (q (q (q (w 0x21f63e483e50efe 0x124c22d8b3b0f51 0x1244316851b075a 0x18ec638838b07d6) (w 0x1eec3ce887d03be 0x201a0edc74303b6 0x18461641df826a 0x21f62088c3a8f3b)) (q (w 0x168c2cf81790ae5 0x168c2d089b8911f 0xa1e2f682869373 0x168431d88910f8d) (w 0xd1c08f82848bdb 0x17b43e4831b050e 0x1dfc31782210306 0x279c3f8411f87ca))) (q (q (w 0x9143e445ed81ca 0x47c2c5863b0c82 0x47e31785a30b42 0x13cc30e846515dd) (w 0x1fc609a8346848b 0xf943bf822103bd 0x1f2409a8b9693cf 0x8842d085a513ce)) (q (w 0x1db41f2877f0c86 0xc6c426411f823e 0x189c426c63b0f92 0x1ecc4dc858b0eda) (w 0x168c2d0804f0756 0x143c0ed83e50efe 0x1eea4f3c38b023e 0x47c11085351662))))))))) (q (q (q (q (q (q (q (q (w 0xa1a3ddc3e50efe 0x1eec598c7c90636 0x143c1f2877f0c5e 0x168c2c58183023e) (w 0x1db23ddc6410b42 0x279c1d687bb1372 0x317a1f5c1db07d6 0x1eee2d185a10c86)) (q (w 0x2cc24f3c5a101a1 0x60c2c48bbd0c4e 0x16843dd876d13ce 0x76c1f2877f0b46) (w 0x30a2313c11f0a1e 0x76c31383eb0b0e 0x161c426858a8b0f 0x26e43d9876d0c72))) (q (q (w 0x189c1c583eb073e 0x16840ed811f0a1e 0x47e1f2877f0b46 0xd1a0edc2410ded) (w 0xf943bf82210296 0xf943bf831f03b6 0xfae2fa888e83b7 0x169416a82dd0e25)) (q (w 0x1e143bf45878b3e 0x134c23a462787ca 0xfac31387588def 0x18f431f87b30eda) (w 0x19920edc1db0f92 0x92463d43eb91ee 0x59c0e08265048e 0x1c4e05888728c4f)))) (q (q (q (w 0x15d4310836d0f52 0xd0c18886270ae6 0x1dfc11085a30b3e 0x2c423d462787ca) (w 0x15c4332836d09a6 0x161c3e387a90c36 0x167c2d2862705aa 0x1dfc30b81db0b46)) (q (w 0x188c44741db87ca 0x161e18887f087cb 0x76e0ed83e50eb1 0xa7a1f2c20b1065) (w 0x165c3e045a58bfa 0x76e0ed8743023e 0xa9a313c6910d7d 0x1f5a3acc31101a6))) (q (q (w 0x181413c476d81d6 0xc4455042798bea 0x167c0dc85728eff 0xeba0edc1db0b46) (w 0x186c3e345a3809e 0x1f042cb874303b6 0x59c132411f823e 0x1d0e18d85e883b7)) (q (w 0x1fa23d4c16704c5 0x28431b47b38622 0x16842ee47bb815a 0x1aaa08fc11f0b3e) (w 0x146445e459f9392 0xdc444984768b43 0x187450147c186de 0x1f2618a8a468f8f))))) (q (q (q (q (w 0x157a3ebc9fd0d55 0x38c348484d88a6 0x1341d6488f81b2 0x23de26c8550917b) (w 0x39401c80371201 0x1a9e35386a29373 0x63a4f3c09d189d 0xc5435746a78d4e)) (q (w 0x13ec588431d863a 0x242606189089407 0x1e4a419c4131065 0x1e4e28d80eb0fca) (w 0x992523c0eb1569 0x9241a188a10356 0x2a8621683d28357 0x22ca55ac1511651))) (q (q (w 0x2282459cb090be6 0x1a22584c3110306 0x38c07f4b31816e 0x189c5ec4b3b80a6) (w 0x2e5e0f486ae8c4f 0x223c34883950931 0x1ab436684e09853 0x1ab65ec849289c3)) (q (w 0x32a366c2f71785 0x2f0e5048a1d0056 0x145c07e888f155d 0x116c30a84770a8e) (w 0x55c27d8c0497b3 0x317e28d873e980b 0x19aa611c62d1845 0x1542632c6650c8e)))) (q (q (q (w 0x31a6557847507ea 0x2d14181864d0e2d 0xedc35b4c7184d6 0xedc44d4c7b802e) (w 0x126407f8417002e 0x226e00b8102876f 0x11e423b8bd90a8e 0xeda2a3c61508b6)) (q (w 0x11e41fc87d10982 0xf721dbc45b08ee 0xb7413144c198d2 0xb8c0ea86b497b3) (w 0x1ad6628874a83ab 0x17fc42988c5054d 0x47c30d866106be 0x31a66288734918b))) (q (q (w 0xf422a3c54717a9 0x29cc0684c8588a2 0x1d6c3ee875c94e7 0xdc41c68c3a990f) (w 0x322620c8c64871b 0xa82645c1a10b1d 0x32362ff8647147e 0xa84197833303c1)) (q (w 0xb6c1314c8f823e 0x192c1924c9182d2 0x324e2e28592864b 0x2316462861b1445) (w 0x288e2e085691779 0x1d7a64ac63f054d 0x2a9a64bc70305fa 0x47c4334aa7823e)))))) (q (q (q (q (q (w 0x32662d3857490cf 0x1ada4f5c22513d5 0x326e23b847907f2 0x327605b816b104d) (w 0x9ac16a87a9130d 0xe441c64c9f8b4e 0xb0441a438d86de 0x7c4300899b1122)) (q (w 0x169c30d8c990ae2 0xe4608f864d12ba 0x7ca41ac64f13e9 0xcd44e341f3804e) (w 0xb841314ca18c7e 0x170464142e182d2 0x18ec2b48a509947 0x18fc19a867a994b))) (q (q (w 0x32a63038570994f 0xe3600d838d07dd 0xd12655c5b50301 0x15c2088c1150222) (w 0x47c1984cad8ad2 0x78608f81e08663 0x2342383c11f0e0d 0x47c45248d1823e)) (q (w 0xbb608f82ec914b 0xba2184c11f0611 0x47c49b42e9823e 0x25be08f896e926f) (w 0x225a4cac11f1329 0x47c48d4897823e 0x26a608f89a89237 0x2532003c11f000d)))) (q (q (q (w 0x47c48f494d823e 0x214e08f8852923f 0x32005c11f0015 0x47c530400d823e) (w 0x269608f89a494c3 0x24d253bc11f14ed 0x47c53c4935823e 0x262608f898894f3)) (q (w 0x22d24a3c11f128d 0x47c52748b5823e 0x270608f89c0949f 0x20925e7c11f179d) (w 0x47c5da4825823e 0x2f2608f8bc8976b 0x2852338c11f0ce1 0x47c62c4a15823e))) (q (q (w 0x234e08f88d298b3 0x22aa5f9c11f17e5 0x1c3a6411f823e 0x1c00687369157) (w 0x32c600686dc995f 0x32ce223843b13e9 0x1c006800b0ec1 0x2b5e1248ad6996b)) (q (w 0xbcc1984cb78176 0x32ee198835c9973 0x22aa65ec1910611 0x15ca455c00d0016) (w 0x33060ba8cbf8b56 0x330e0ba85ab0ae9 0x18fc662c8671335 0x1d5460288be998f))))) (q (q (q (q (w 0x29e441f4cc988e6 0x1c00686c8907f 0x20fe17b883e94f3 0x2092261c2f70985) (w 0x332e1b1835d065e 0xbac4ca8825137d 0x175444849bf9996 0x193433085eb0bea)) (q (w 0x17d44114ccd8ac6 0x78412c80929047 0x32da049c63f023e 0x2c6584cb788b6) (w 0x7941a14cb1800e 0x1aba1a1c265189a 0x28ba667c2d705b6 0x9040e74cd1825e))) (q (q (w 0x188c0bc8b6299a7 0x335e04e8c5099ab 0x78266cc129189d 0x72c66dc22d046e) (w 0x185407283b699bb 0x37c5e843b78c5a 0x338634e816e99bf 0x1cd2671c0df1695)) (q (w 0x33963a287331942 0x314e311817918a5 0x24a673cbc50f89 0xcd41ad822b046a) (w 0x153c0288aa08127 0x109c29e4aa18206 0x47a674c9c711fa 0x13bc4f9411f90ce)))) (q (q (q (w 0x1794108889699d7 0x16b42248c390cbe 0x2c0074ced8c3e 0x2f6a007c007001a) (w 0x20ba584cbbf1612 0x7464d482f8442 0x170411b85dc99df 0x29e60058a7899e3)) (q (w 0x782657c00b195d 0x136c38b4cf3865e 0x33de1298b9e99eb 0x33e65cf860f1195) (w 0x63a67dc0d312c9 0x103c1ee418f840e 0x153c4f08c2f111e 0x33f628c80f7015e))) (q (q (w 0x33fe11f8bbb12d5 0x21124b2c0eb12c9 0x251630f82f7128a 0x1772679c33319e5) (w 0xdc462d4d018ff6 0x28c057869086e3 0x1f0c431871098b7 0x340e0f2834890c7)) (q (w 0x341644b820f038d 0x32a2683c4410ac5 0x34265a285a70c36 0x5ba430c86119f1) (w 0x34361338d0b83d2 0x332c49b822b05d1 0x332e0558716926f 0x1a3a687c0ab0e1d))))))) (q (q (q (q (q (q (w 0x33f42494d1181c6 0x33f6318845b0fa2 0xde6223837907a5 0x94c46f8c8f12e9) (w 0x13861fc84e09a27 0x73a682c2731a09 0x5d44724c6b98d6 0x334e0388cd291cb)) (q (w 0x2c9268ac5c50b15 0x115c2b34b258a36 0x34662e585e09a2f 0x346e44b865b045a) (w 0x78268ec5190fa1 0x10041c44d1f8b6a 0x348e5f385729a43 0x15dc2b9802d17cd))) (q (q (w 0x1804302827d17cf 0x9540b881e09a4b 0xe22693c27b04ee 0x52c59c4d2982f6) (w 0x24de0ab89369a57 0x25aa68dc4411a35 0x15d2696c5c9045a 0x2cca697c5a906ee)) (q (w 0x259c5f34d318ad2 0x5e413c4b139626 0x336c2e48d0084f3 0x22aa680c2f1114a) (w 0x31aa699c4e709ee 0x9642bd842319b6 0x31ae0cb8b9f19f2 0xf5a67cc05501fd)))) (q (q (q (w 0x16e4068497f92fe 0x5ec1bf85749a6b 0x17d430085769a6f 0xbe617c83669a73) (w 0x152269dc1830515 0x112c2b346ad8d5a 0x34fe16a86669a7b 0x24da6a0c4490bc9)) (q (w 0xe4c61d4937855a 0xe2c69a4c3b872a 0x9a416d816e9a6b 0x138423b416f84ce) (w 0x229440044e188f2 0x181c5994d4389f6 0x28526a2c61b168a 0x342432784410896))) (q (q (w 0xc1e5a28d45060e 0x18644398cef04c5 0x351e00a826299df 0xaec6a4c1e903a9) (w 0x16bc679835a9a97 0x24a6a6c2ad047e 0x1982049c2ad0c9a 0x2d438b4d4f914a)) (q (w 0x33ae2818cea9aa3 0xcc26a9c20f10a5 0xbf44004b199632 0x19e421389c69aab) (w 0x5344634d578c9a 0x1ca606f8728918f 0x29e26acc14d16ad 0xb541314d5b89ce))))) (q (q (q (q (w 0xa7c3458ace9abb 0xb86170878c8d17 0xcc23c6c5c301a1 0x16bc4334d5f8b5e) (w 0x4a43ec4d6197b6 0xb54188835d1ac7 0x186412482670fd2 0x357c40e4d658162)) (q (w 0x170c2f14d6797b6 0x35ae2e185da9ad3 0x2f041c482fb175d 0x169c2b88573005e) (w 0x3425e0c5690c36 0x32ac2bb4d6d841a 0x1772655c61b0ae2 0x26242e08bdb1abe))) (q (q (w 0xdfc0bf85769abf 0x35c6025858e9adf 0x5fc6b9cbaf0711 0x1ab405d86be9aeb) (w 0x1854316845b08ee 0x285421e85e48177 0x15c43278a7706ee 0x171443846ad8ae6)) (q (w 0x186c59946bf932a 0x1e3c30386ac90e3 0x1ab62d3861b12ba 0x162a4e5c5cf1395) (w 0x29dc4204d778b9e 0x169c4ae82eb132a 0x10641c648418c9a 0x188c0bc8d30871b)))) (q (q (q (w 0x35e635687a09a63 0x21043e24d7b9abe 0x35f652387709083 0x15cc2b882f71ae9) (w 0x186c2b485a71782 0x35cc2b84d759576 0x15a459985a702f6 0xf43134b338c36)) (q (w 0x258c2a480890166 0x185422d8477113a 0x27b2059c4db0a32 0x1ab439c46278b72) (w 0x134c30388a892c7 0x186c2d3826b12ba 0xbec19889ca9153 0x1745f449cb932a))) (q (q (w 0x35fe5328cf29ae7 0x1d8a64dc24d1935 0x1ab43cc4d818d5a 0x2b6c6bd88409b07) (w 0x29dc35f48418b2e 0x1afe17e82eb0e22 0xbf417b88bf19c5 0x1afe2cb88410d7e)) (q (w 0x34003800b0d9d 0x35ee09480fc9083 0x226e427889b0d6d 0x116c44d84df08ed) (w 0x33644df44df8c2a 0x342c333489b855a 0x2c46644d0b902a 0x38c06c84de9993)))))) (q (q (q (q (q (w 0xacc6b244df81fa 0x1d1c3988ce51942 0x2b6c5ea850f0d7e 0x146c66483b699cb) (w 0x2f565ea850f0922 0x2f546c080931af1 0x24e6728adb0922 0x258c157883f1af1)) (q (w 0x24e35f8adb0126 0x213c1b689f71a11 0x22fc35fc61508b6 0x2a9a4b1c2f705fa) (w 0x258c0494bd58b92 0xb860fe82e08127 0x258e2ee85c51329 0x1d5c3fd823f1666))) (q (q (w 0x1afe05886be9667 0x11cc2ca8d751666 0x29da599c093076a 0x5e45894cc98f1e) (w 0xed42398d75055e 0x24c59982f70c3e 0x193c2e189f28127 0x7ac5d7895d0bba)) (q (w 0x15cc630857103e2 0x1df430d85a70ad2 0x1e32589c1a90b2e 0x1afc3a5478d8736) (w 0x16bc6784b338126 0x7844698d7699cb 0xddc44f4cf18c76 0x359621e8d68913f)))) (q (q (q (w 0x27cc2e2843d0bb5 0x25743c7864f03c2 0xf146b64d698b4e 0x225c2e285db0bba) (w 0x1c742b883771ad2 0x165c3ba877d0ad2 0x35a62d3861f0b36 0x179450683cf19b9)) (q (w 0x165411687750bba 0x25743be889705de 0x32642b986070ad2 0x169c6b4873502f2) (w 0x24e599861f0126 0xf3e2e085c313e9 0x194452b8d1f0bd5 0x1b52506c6610c0e))) (q (q (w 0x42426846d58c86 0x2bfa268c5fb0bee 0x8342ee4aff8b86 0x22941828bd49667) (w 0x2f562e585da860b 0x1792599c2171665 0x5043874cdd83d6 0x31840f585729adb)) (q (w 0x193c27786649aeb 0x34d60c18d349aef 0x7826adc9391ab5 0x181c3288d7994ae) (w 0x32bc20e85da9b03 0x140c277833d0b92 0x1dc438188a505e2 0x173c55342f18b4e))))) (q (q (q (q (w 0x33be06c8cee9b0b 0x1746c3c14b0205 0x362e3478cce9b13 0x19726c6c6511a3d) (w 0x31826c7c5b30a06 0x17aa6c8c65d0c0e 0x22946c6c6611b1a 0x3026cac4fb1b27)) (q (w 0x133c23845cf8b9e 0x96445382d30132 0x133e25a892a8133 0x26ca257c539095d) (w 0x1904514492b84a6 0x91625882449367 0x2df2514c2ab19ed 0xabc41f4b7d8c46))) (q (q (w 0x2dde3198b76907f 0x295a67bc6231add 0x186c6c74a578c86 0x149623085249adf) (w 0x29ea62cc63f18b1 0x55c45a4a7b8c82 0x26fe15689be916b 0x36526c7c61b1b25)) (q (w 0x18644614d958c36 0x17b631c85ec9187 0x3492143c633050d 0x182c6464d258bea) (w 0x26e631c89b8991b 0x3332137c26f1a09 0x35a45894ccd89f6 0x309e3148c269627)))) (q (q (q (w 0x31ea614c6351851 0x2ac6714c7b8072 0x34163188d1c99c7 0x2572680c3031a01) (w 0x178a59bc5a7166e 0x40a68ec43d0b96 0x181c3324d6980be 0x22f26ccc4d31b2f)) (q (w 0x30c45e28c6b0846 0xdb46548664917b 0x181c38e4c3189a6 0x225c3c7895d03c2) (w 0x225a635c5db0422 0x112c5d785db0b8a 0x2b142b8817f0712 0x32a62d3861f0ad2))) (q (q (w 0x2e5a4f7c9ef1039 0x361444b4b978d1e 0x9a2405c8011016 0x31ac6214d9b82d6) (w 0x25564aa85e898d7 0x3292682c0e51a09 0x131433e4d9d8426 0x33b42ee8505041e)) (q (w 0x17245bf8b450b4e 0x1416326895d112e 0x1d725bfc0ab0dfd 0x6440e74ced9aa2) (w 0x2ea4177889719b6 0x16dc0034ba98c3e 0x11e46bb8cca8b6f 0x227c136836d142a)))))))) (q (q (q (q (q (q (q (w 0x15a4562857115fe 0x165c3e286430b4e 0x185422d87470f42 0xd0415b861f056a) (w 0x21640494d518126 0x213c61884769b3f 0x1ee2618c61508b6 0x33f26d0c73f0b2e)) (q (w 0x36041f54cfd8a32 0x2b1438e857104da 0x169c30f86430ad2 0x2f6c2828aba87d7) (w 0x35426d1ca4d10ce 0xadc15a8da31b3e 0x354623980930682 0x35441da83eb1575))) (q (q (w 0xad415b861508b6 0x2f6a1f5c0930682 0x2cda526ca4d10ce 0x190c2b4871d1b02) (w 0x165c3e24b378c3e 0x31aa6cfc7471aa3 0x169c59b8abb08a2 0x24c1a082b5056e)) (q (w 0x13541cb43eb87d6 0x125c01e80bb09b2 0x17a205dc62d08b6 0x146444e82871a6a) (w 0x35dc676884e966f 0x1e8457f889f13ea 0x15c41b687470b36 0x2b142b48c6103e2)))) (q (q (q (w 0x1ac2635c61b0b4e 0x146444e8c650832 0x191c049862d08b6 0x227c61b46b18cca) (w 0x227e2b4861b15fe 0x27d2632c6471229 0x368e2ff864f15fe 0x169c30d861517c9)) (q (w 0xf141fd838897cb 0x369618f85e8878b 0x114444b85c90bb5 0x169c326850512ba) (w 0x2f941c68c308a0b 0xc0c43485e90c8e 0x1c4418d882101d2 0x2be42d3861b0ed6))) (q (q (w 0x146424b889d007a 0x3a6316845b0126 0x31aa1c6c31b166d 0x169c30d8d75135e) (w 0x36045f248218ad2 0x15c41b6871d112e 0x295c32185a70c36 0x17fc5f24b378ad2)) (q (w 0x116c630882103e2 0x15a42b8836d158a 0x3452410c5a70c36 0x2ccc5a28c6b8bfe) (w 0x22a423a889709a6 0x186c2b4857106da 0x166c3cc4da78b4e 0x116c6d388209b53))))) (q (q (q (q (w 0xfd435b4dab8c2a 0x124c2a48089007a 0xdb41c8850f092e 0x134c23b84750036) (w 0x36846cf83b50fba 0x18b422d8dab1576 0x227c6d440898c2a 0x1ac42ff864f0e7e)) (q (w 0x15f40f181f117ca 0xdb423a84d3158a 0x169c30d85690ae2 0x1ac630a808908b6) (w 0x1c0c1cb83031911 0x277426c8497007a 0x146444e838d0166 0x116c23a84d30afa))) (q (q (w 0x2ce30a862d0126 0xc0c6bb8823113d 0x1da418d81110e1e 0x11d41f583b50166) (w 0xdb4427809d0c2a 0x318459b80890ae2 0x169c30d85690d62 0x1cca088c45b0126)) (q (w 0xdb41c680b30b36 0x169c30d85690ae2 0x2ce22d8093166e 0x4440598da90e7d) (w 0x186c2b486b118c2 0x1d5a059c0890b4e 0x2ee20c857f0176 0x446300860f0541)))) (q (q (q (w 0x31841b681f117c9 0x323408885710ae6 0x1cca1c6c5a70c36 0xe3418d876b0b2e) (w 0xfac05d85e90622 0x34c44e8abb076a 0x2cc6d08519092e 0x18b422d80930112)) (q (w 0x2741398c30871b 0x32642b886011a26 0x19a42d3861b07d6 0x368428c849701a6) (w 0x18b422d80890166 0x165c37f4397871a 0x2f9404e830310c6 0x32341cb836d109e))) (q (q (w 0x125c0698af907d6 0x2240598da10a32 0xe34316845b0126 0x15fc3a18732872f) (w 0xe341cb80e90b2e 0x2cc6d08519113a 0x226049845b0112 0x171c65a859714f1)) (q (w 0x1f742ed84e709ee 0x169c55d8d9f08a2 0x197427383ce8167 0x11442828da30bb6) (w 0x20842b88ca906ee 0x186c23980b30ad2 0x3182059c0890b4e 0x3a62b48ac503e2)))))) (q (q (q (q (q (w 0x2aec621822118c5 0xb542d3861b01d2 0x11445aa8c4283e3 0x7c46d388971576) (w 0x169c04480b31152 0x226049861508b6 0xc7c29589550925 0x2f6c67288668167)) (q (w 0xa9c18885e883e3 0x163c068860f0b72 0x227424b838b01a6 0x1c5a1c6c5190c86) (w 0x1efc5f2890f114a 0x190c4dd8a571b02 0xdb404488e508b6 0x186c2d385690ae2))) (q (q (w 0x134c3ee8d7c872f 0x1ac630a845b08ea 0x2b1465281b9135d 0x1efa3a1c5a70c36) (w 0xdb43ae83970d62 0x186c2d385690ae2 0x24c42c80890e86 0x169c27d8bb4872f)) (q (w 0x28542288d6a8e87 0xc1c27384f70712 0x15c40bd83970e86 0xd042398569158a) (w 0x169c30d80890126 0xd41e08cee860f 0x30c408180fd05aa 0x116c058814f109e)))) (q (q (q (w 0x2aba1cbc0930c36 0x1f143b887cf196e 0x213c23a84d30fba 0x1f3e30a830708b6) (w 0x99405280b71b15 0x9244138ad7152e 0x185422d87c50ee2 0xb5444c82f09043)) (q (w 0x180441087dd103a 0xdb464c857102ce 0xd0430a890f0f9e 0x24c18385a70c36) (w 0x76e0ed887085e3 0x1f743e7c4d31649 0xe5e2d383969043 0xc1426988b10e1d))) (q (q (w 0xe5c3df87dd103a 0x169c30d861508b6 0xcf416089c6872f 0xb540ed850f0c02) (w 0x1da440e8249156e 0x18541cb82f10f7e 0x169c30d80930682 0x1c0445f84de83b7)) (q (w 0x88446085e485e3 0x1c040a483978692 0x207468084d305aa 0x76c3ae8c870eaa) (w 0x2242d3861b0126 0x17a41dc80ba83b7 0x146444e831f1586 0x124a05dc09308b6))))) (q (q (q (q (w 0x14ac2f484df8afe 0x116c05d87b9063e 0x76c18380930c5a 0x1c040a282f08177) (w 0x90411686e51b2a 0x1d5c2ca874f1886 0x24c18380bb0d7e 0x31ec44e40938112)) (q (w 0x153406c84d90206 0x116c0a7884f01fa 0x2344bd40bb8a32 0xc0c44b802d0196) (w 0x32e1558c531756 0xc0c42786b11a1d 0x11cc30080cb17ca 0x21c43038c9906da))) (q (q (w 0x224049845b02f2 0x24746828d0e828b 0x2f941818145109e 0x1804303836d0196) (w 0x11cc0bc88711932 0x32e049808908b6 0x187c44b89e903c1 0x34003836a828b)) (q (w 0x257468d81db8016 0x21c427384f70c0e 0x24c06581791a8a 0x17e433040898112) (w 0xb5c62640938c0e 0x37c56440cb83a6 0xa7a0e9cbc50716 0x196c0a281910502)))) (q (q (q (w 0x94c0bc85751a72 0xa0662983010556 0x3f2178c0d901f9 0xac555430781c6) (w 0xdec44484b71956 0x3a413546b18ad2 0x13f453c46bf8b4e 0x11a442a482389d6)) (q (w 0xcd46ab4863817a 0x22a62808b10913f 0x178a458c9cb1001 0xac24348c18b8a) (w 0x2302487c3871206 0x2fec506899506ae 0x2556279864308a2 0x8be1af822f10a5))) (q (q (w 0x190c50648538666 0x19344d087ea935f 0x118444e47eb8c3a 0x325c17089949343) (w 0x10641f749bb85aa 0xaec00a8b9693bb 0x1f4c20c83e493d3 0x125c24a87ed08c2)) (q (w 0x18b428c8831185e 0x88e1118a5487cb 0x224506cc510eed 0x2aae25b8bb894ab) (w 0x2abe3bd86b10ee9 0x1f9424c841707dd 0x2aba20bc5f3049a 0x1843948a5518a2))))))) (q (q (q (q (q (q (w 0x295663480df01fe 0x2abe27384f71761 0x16420b81b504d1 0x2cec06f80ff00c2) (w 0x18b43a8873b0c2e 0x2c7a0dac0890afa 0x1e641348ad782ce 0x3fc0308059082e)) (q (w 0x185c06f8b3b0afa 0x6d4316873f0eaa 0x18741174af98e52 0x1ac43764b3789e6) (w 0x2cdc2da8cf28d63 0x99c16a8ae10d62 0x3fc0308059082e 0x18b42be861701be))) (q (q (w 0x2aac37244179676 0x3fc030805d0e9e 0x105e279841701be 0xbf43e98311045d) (w 0x14ac37186ff092e 0x37c07e81330256 0x18b420b88b10e8e 0x2be466c84f30c3a)) (q (w 0x26ea0daca55036a 0x354c1b144178682 0x105c66c86b186ba 0x2cec30b861d09e6) (w 0x1d243b282b30ed2 0x22452a81b50e66 0x83c0f041b58e52 0x105e2dc87ec841f)))) (q (q (q (w 0x1bb60cb864312e5 0x25ce11f8d4d0bc9 0x26ee15689551179 0x295627584fd001d) (w 0x2fe438b4af98a02 0x2cde26985010e1e 0x5045ef87590689 0x40c1108a928eb3)) (q (w 0x134c5f54a938692 0x1ea63d48a929677 0x1d6616e8ba10eb1 0x2a4e2b4817b1205) (w 0x16e4068857b0d79 0x17bc3e9866b0622 0xe363218519071a 0x1af662887290ef5))) (q (q (w 0x1ca627984fb0e15 0x232e1b583671195 0x364c12084571181 0x350c3f58d849183) (w 0x31b424a4b5589e6 0x1e0c612852b0b72 0x37c66f870516aa 0x22462887770e96)) (q (w 0x1af635e81b5032e 0x22435e861d1419 0xb6416f86ae8d7b 0x6d444d86bc85bf) (w 0x16b45b889f08d7b 0x1af4628875e9137 0x13cc555892293e3 0x105c2f149238252))))) (q (q (q (q (w 0x8fc57e84570a1e 0x248c3b1805f0dce 0x1dc407e80ff0252 0x1d9430e84f31162) (w 0x27a220bc0df0112 0xe413382690416 0x1f943f684630fa6 0x1dc428c8497092a)) (q (w 0x3fc0a1870315a2 0x37c044876501fa 0x185c4f884170ed2 0x6d431686bd0e92) (w 0x105e12c82a6836b 0xc442c9860f176d 0x1fb43e9838b0b72 0x1af63218497092a))) (q (q (w 0x31b42f649238a56 0x2d040728c270b72 0x1440e649e981ca 0x59c1458c090306) (w 0x39431c8249104e 0x6d414182b10d6a 0x1ad623186a48563 0x1a9a4f8cc810369)) (q (w 0x81c4dc81e90576 0x1fa41458c090b1a 0x39431c8249104e 0x2b6469a87ec83d3) (w 0x50c6274a0d8b42 0x22c438084f30eaa 0x179c4f8875d15a2 0x6a415881e90ea2)))) (q (q (q (w 0xac60da857d0112 0x92441381ad03d1 0x247a0d6c0e50c72 0x1d2c640875d1396) (w 0x1cc402e86e518a2 0x302407e8129035a 0xa0c2be82b10566 0x1ad20d6c1b501ca)) (q (w 0x2f3456c84970652 0x98a0dac0e50c72 0x2832158c2db1a06 0x125235ac51901ca) (w 0x3b414589f1807e 0x14046a740ed8c72 0x252c45646398c3a 0x18c4303860b0c8e))) (q (q (w 0x252e42c8704915b 0x191c3188a3f1159 0x21542338540915b 0x13cc25b8c0d0f1a) (w 0x2a43a1894a941b 0x21643bd4a3f835a 0x2bf251fca3f1683 0x341b24b5582aa)) (q (w 0x2e5e1c383810016 0x1af45dcc19d1b25 0x18c406f88590ebe 0x252c279861d17cb) (w 0x6b405482b70a56 0x1dda4a5ca3f1682 0x2244a58a3f90b2 0x18c40cb838c9297)))))) (q (q (q (q (q (w 0x14042d38bb49683 0x6b40548b410e06 0x34441f24bb59296 0xb541a4822514a6) (w 0x23a459b8831135e 0x19a438186ff0e0a 0xf9628c861d0a86 0x14641f2850117c9)) (q (w 0x2a45da82b70c3a 0x252c0d680a1015a 0x29121f2c089147e 0x12543f689b10832) (w 0xe41f744198c62 0xab406f892287df 0x1ac2491c631032e 0xacc28086b182ae))) (q (q (w 0x252e3818769192e 0x248c38187430ed1 0x1c3c39486be9247 0x22b235fc61d0112) (w 0x14045dc86610a56 0x248c30e86bf05fa 0x252c0d680a907ca 0xd040d680a91246)) (q (w 0x162235fc61d07ca 0x19ac25e85b9078e 0x1824323848d10aa 0x140404986610bfe) (w 0xe340ce8994878f 0x2cec30e8631135e 0xbf41e349238e06 0x1afc2a185191246)))) (q (q (q (w 0x2a404e84910c3a 0xf1e31883e5035a 0x2ec421084270b11 0x46c08e84cd0812) (w 0x55c5018c050126 0x46e38582fd0e52 0x2c42204c0890ff9 0x46c3d284091676)) (q (w 0xf1c3b2870b0c86 0x2a404e80890922 0x8ba08dc3e5035a 0x4740fc849b19e6) (w 0x14c4ee41f985fa 0x40424a87ed00c2 0x46c42c874a80a7 0x19840fc8bf0878f))) (q (q (w 0x140417e81571406 0x26ec5a0875483f3 0x2242f387510922 0x125c10587d287cb) (w 0x37c31884190fda 0x1c043a780a70a56 0x1d4404e81f912aa 0x1026044857d0bce)) (q (w 0x29c0a180df00a5 0x146c1f28731013e 0x2ee445640538afa 0x1c0417e85010cc2) (w 0x10243aa851b00a6 0x1d442f38749078e 0x14e0d680890236 0x6d2053c2fd0d61))))) (q (q (q (q (w 0x46e0728ad913e2 0x294a029cc8100a5 0x6d61a48345062a 0x18e2053c2b3014d) (w 0x193428087eb1b0a 0xf1e43d800c862b 0x292c2d68531001d 0x193431d8b9d1606)) (q (w 0x1bea1f2c7170e1e 0x18402f87471182 0x102461687828813 0x29a204c61d0a02) (w 0x27420481f90e86 0x2a41f285010c3a 0x14043ee8053035a 0x14c0d680a907ca))) (q (q (w 0x1da4548877a814f 0x1efc316831515a2 0x364c0cf8a0c862b 0x140430e87a10f0e) (w 0x140418a80a70fba 0x2a404e849107ca 0x2172053c053035a 0x2ec43b28315860a)) (q (w 0xc442878531179a 0x18ec5ed8b031496 0x1eb438587a50c9a 0x2a40298089014e) (w 0x26e435240a7835a 0xf96080828b062e 0x125c24c851707dd 0x102610386a487df)))) (q (q (q (w 0x288220cc2491a75 0x153c6178039081e 0x198c2928beb0202 0x124460c80df026e) (w 0xcec59d8bce8933 0x2b424c864d17b6 0x18b430e80a7035a 0x1984517875e8677)) (q (w 0x1c0c2808ad1026e 0x19345ed83110fd2 0x2a4316833b0932 0x187405381ad015a) (w 0xafc01982028677 0x1ddc1a283470202 0x48c093852503c6 0x219c19a80df026e))) (q (q (w 0xc442878bcd0eca 0x18b43268bdb1606 0x224053833b0f5a 0x28405680a900a6) (w 0x13cc3ee4033835a 0x14c3ae80890ea2 0x28bc3a540a78066 0x2242f388b10cc2)) (q (w 0x29c3aa81370c9a 0xcc3ae8bdb0622 0x29c3aa8b3b00a6 0x181c2c440538066) (w 0xca40c288a0814f 0x17a44a084928247 0x33cc38341278fa6 0x80e30d8ac4835b)))))))))) (q (q (q (q (q (q (w 0x262a15fc63f113d 0x18742d3837b1726 0x13ac23384848677 0x2a43ec44998c3a) (w 0x13364e58d668937 0x1772295c0df15e9 0x1f742d38a550b8e 0x179e11f8ad10a56)) (q (w 0x1bfa31cccdf0e21 0x179e568852b0bce 0x92431681891491 0x179e56885e70c72) (w 0x1c1404e8ac710a9 0x4dc3168cdf01fa 0x179c075851b0c73 0x18fc05487028d63))) (q (q (w 0x1afe16a8bf304ce 0x1f923a1ccdf0e05 0xbec19886bf01be 0x33a431f87428d7f) (w 0x207427585af0662 0x187424886bf1002 0x150c28d8ad10c2e 0x196c5b5853c8d7f)) (q (w 0x1afa29ec67d09d6 0x37c31c46b18d62 0xeb231cc6b10a36 0x1ecc5ed46b18842) (w 0x169c07447438c72 0x1e1e06f8af281d3 0x1ece3018611053d 0x1f6617e852b0e2d)))) (q (q (q (w 0x4dc07e809d10a9 0x1404330860901be 0x18743ec8cdf0e2e 0x111622285e08fb3) (w 0x179c35f47eb8df6 0x214a266c61d099a 0x140417e8d9302a6 0x337c46387170df6)) (q (w 0x1d1c63e877101be 0x124460c87c50c3a 0x198468e88348bcf 0x140417e81651b26) (w 0x1e1c38b46bf8c3a 0x8fc25e81370d7e 0x179e2a184910bce 0x116404e85011565))) (q (q (w 0x1e1c24b80fd0e0a 0x124425e80df026e 0x1afe28d862d0a86 0xcc42e4853d0fb9) (w 0xbec1758a7703c2 0x20d6326895c8ffb 0x1ff624885430ffa 0x227e11f82af06b5)) (q (w 0x24c0a285ff1925 0x22b617b88451816 0x1d1c44f83111799 0x1e82458c2f718fa) (w 0x152c4fa878d151e 0x22b426984eb09fa 0x2b6424a81830716 0x3ac45887c50eba))))) (q (q (q (q (w 0x1d745be87170262 0xf3447d848c8a97 0x23ec24443cd8eea 0x1db430185e3079a) (w 0x187424888fd0a7a 0x1cd411685c901d6 0x2f2a1e6c89718fa 0x150c1e6853d8622)) (q (w 0x2df438281310a36 0x2f6a1e6c74b01d6 0x146c1e6877d0a7a 0x231a1e6c83501d6) (w 0x2a342bc453d81ca 0xbec1988bf28af3 0x16bc0f685e08edb 0x32424648ad883a))) (q (q (w 0x34003800b06d2 0x22c630e85b3172e 0x2572460c5f31139 0x193c5cb49238c0e) (w 0x2d124a0cb451a12 0x1824242494b8c9e 0x22a466f870e92ab 0x327a4d7c7550b4e)) (q (w 0x26c630e848d013a 0x110468384270bc1 0x265453b8d189377 0x22b444842eb85d6) (w 0x22b62e3863f154e 0x279a4e5c5311605 0x360a4eeca090256 0x36324f8c2f70b36)))) (q (q (q (w 0x13f461b4a0d932a 0x28fe4a08a2f89d6 0x239466d8b8b03c1 0x29162d386070ca2) (w 0x292611f8b8b1329 0x250209fc13f1671 0xabc13c4a45948a 0xea42c9427985ee)) (q (w 0x2b9a0cfc5d1033e 0x23406443a9896e 0x12dc223855c8b27 0x2a360c8899494a7) (w 0x1782547c5010e1d 0x2dc45cd4a918ba6 0x13cc30e8b971162 0x35bc00583689163))) (q (q (w 0x2e6c43189090c12 0x22c62798b971162 0x51250fc2ad143d 0x32a45e04aa79816) (w 0x2b662be8aba958f 0x152a4d1c9a30f89 0x4022a5c4911832 0x13742a84ae78256)) (q (w 0x1a42588c43309bb 0x15e1ee843900ae 0x2a408182f1060e 0x14642a78c2f0d32) (w 0x97c3fe83cc85e3 0xf363168a30860f 0x1a4639a87fd0e8d 0x9ac17d82f71b21)))))) (q (q (q (q (w 0x2ce62d3861d1463 0x146459c84d311dd 0x1cd445486ff0d22 0x3a46cf46918b4e) (w 0x20143ee826b05ee 0x2a7c402c61d0112 0x133626686be91df 0x187440e80e90c72)) (q (w 0x4c438b46398b4e 0x23bc40285010c72 0x1d2c3fe875c8263 0x22b43af41318262) (w 0x1ff4183881d13e6 0x5f40f043078c3a 0x1e3c6648a1d14b6 0x1e0c2a582f70ee2))) (q (q (w 0x4c42d3825f060e 0x4c640284eb09fa 0x1404175814314a9 0x16e466485e085d7) (w 0xbac4ae86470cd6 0x18b447485190b4e 0x15342a4842d0a02 0xc1e2d38a3085d7)) (q (w 0xc1c269851905d5 0x187434881311626 0x26c41bd8aba8263 0x182430e825f01d2) (w 0x1232175c26b168a 0x123630e898704e6 0xd2411082290fd5 0x5242468b970b96)))) (q (q (q (w 0x200c3ae8aa718e2 0x193c30487dd0b4e 0x123613582d5168a 0xbac2468c651689) (w 0x4c609887cf0112 0x4c439f89f1135d 0x22b43e6876885d7 0x20742808a2f0e1e)) (q (w 0x1dec2d3861d0fba 0x782246c13105d6 0x24543bd42338466 0x4c424687bf05d6) (w 0x1dea2a4cb450c8e 0x1524280870f17c2 0x4c424687bf05d6 0x1524632895c8a93))) (w 0xbac3bd848d0f7e 0x2eb8262 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(15,6789194545579405975685),(25,1139537711398051893),(41,139103724535895),(43,222853690697250034376627003398),(67,62871706577752443885592712),(68,16979255381),(73,139103456428220),(76,41543324348218522390642658449754120375),(83,1130538762374013126),(89,609136323132990183431626965057),(92,6510329948),(93,4685909891720541642772),(96,130857387352239),(101,287221736335731480469138718726),(102,116560313417877),(104,130857387475110),(116,9335151506612389576872),(118,423386197420032007),(135,66498963579883003948712076),(136,1022421581367271574),(141,38387158331941710465400836),(143,9408668240540165546134),(145,4686004449718382747689),(147,4990044759106894469259077324824638),(152,1139527814988177495),(159,40134120751121),(162,1139531664151920812),(163,436899746758762513),(176,1139534415213011092),(177,10804977684),(178,139101979811997),(183,722992044189746352640122585092),(199,10847144917140509089798),(207,9076838540037728886919),(213,292188910518474554870438731817),(214,8523265057949247438998),(218,14905541204448148529184),(233,1040432130578636885),(234,2361457992901016780828),(237,124809201172684),(238,1135011022027219100),(239,8523358256),(240,12483674284),(244,3763527634444456624148),(247,1067459227310989472),(248,1148557008704037033),(249,98967322140813),(252,626471412655393117483696365716),(257,139104060498084),(258,572022030170726447),(263,105015844151468),(273,571992889958408224),(275,35738154803217),(279,626471412470835603105121566865),(281,102266461061265),(290,1139534415213011077),(296,64875347238931),(305,32988905898004),(309,16980345020),(311,626455393059973521956687487112),(314,828759099802157065),(315,846777897163456660),(316,1139546508364259497),(320,1139518470146662569),(322,34088551759894),(323,572008833883758630),(326,6715317457704702353462),(333,5838635016),(334,855785096552431766),(338,46732801212438),(344,292763115857379348),(351,1148557007093506231),(354,9298023808193998979227),(359,9076897086833086128283),(360,292766963879641105),(367,1819489987679600669),(368,433314074812499922628091478022),(370,2250764014361342476316),(372,106115557081245),(373,1139533865322610775),(374,103915996954781),(376,314466089639697033764236689437),(380,74356280539203979342659716),(383,9194176532),(386,1148557005885464733),(387,1139544860908855464),(388,106115557138606),(389,1135012671898681500),(391,9002984003701568995476),(394,1148557006959206557),(398,1819524072808636460),(402,69826907979835),(408,140200686117036),(413,1139529467276370068),(414,77078356160941473930887350),(417,2352920464969264920647486115299334),(434,108311694327940),(435,109411205955716),(436,116008275722372),(437,124804368744580),(440,27203967239142594794635270),(444,68010047270111171421732997),(452,954875284611965060),(454,69822218338743177586679895),(456,140204712902852),(459,8707300102536660746272),(468,8302034753247149416649),(470,963883583378350214),(471,1035941177416278150),(472,1035945575462789254),(473,1035945575865442438),(475,47834460512276),(482,954878033323925636),(483,75566055071188231870718099),(486,4685909891720273322016),(487,1076487319165960318),(494,224306412503116),(496,112709740839044),(498,1315882816375683475025967436164728580319887364),(499,113809252466820),(501,1139512421825306709),(502,120406322233476),(503,19608181983793746379245087631119294468),(504,1139511872942645421),(516,30829932870091758138081284),(522,436900846203305999),(523,9076653871010919268502),(524,752166012648333334),(539,53332622778385),(540,3320778767723590647824),(546,1071986467579232401),(568,981902380739747986),(573,50583239688212),(579,990910679573102740),(583,9261364524272049627284),(586,51682885550102),(588,1139531116745236676),(589,391843407708028957),(595,999917878962077846),(598,1013428127551529110),(599,1148538315932745878),(608,1010194134484712849564615950368),(609,1139516820744904864),(614,631425892600480813536581779509),(615,1040455223679312073),(616,9039904516195933970589),(622,436893149487693853),(623,4353931557585250082898),(624,287231106654675759198047010836),(642,1148557007429116085),(643,1135030266232471708),(646,436900846606229533),(649,1783495277937418316),(650,53332488708128),(658,7919591511),(661,53332152852509),(670,436896996302069777),(675,53332153114644),(682,74357239909522245437104278),(698,15839297700),(700,4949492319302013511410096564224164),(701,130857387319462),(707,12818325552),(710,32989040254996),(712,140203236368577),(713,810733704968315012),(719,2140070035821533782020),(720,572010484829044791),(721,1035941177416278183),(722,9076901570639759335590),(731,9335119974269313196165),(734,38387490413869084560539692),(735,33551454981403057256972292),(743,140203236188335),(745,1144045712428351662),(755,42208120885318812993484392308895572021),(756,69826371108926),(757,139104060407996),(758,47833453936695),(787,131400163139639),(795,255033179546539802133392408580),(817,6510272582),(819,46733271162933),(824,76473561164703735578198173),(825,572010484829003831),(830,140203706269886),(831,13825794191),(833,213856219611140),(834,8523276326),(835,216055242866692),(836,218254266122244),(837,4990042273254063605149242020479144),(838,213858904293420),(839,222652312633348),(841,7748447747163028619411),(842,21762140573662811898560516),(844,572010485097168925),(848,3186983),(850,30829305680793252013326340),(851,30829748429675369062522886),(852,1040453574143418569),(853,217707194990636),(854,139101711376572),(855,222105241501740),(856,1004420378071195782),(858,1040401339421220919),(859,2804229396311381688324),(860,3252549),(861,3318085),(862,4685692235692474026296764409765910),(864,222657145061452),(865,217709342736460),(866,122601385664567),(867,120960709206217),(868,756685010740740136),(869,73751559392992931148497044),(870,1139514621720789020),(871,900800198816596040),(873,4095636601008770613294),(874,8781690611767021191318),(875,954843394345042004),(876,10133700628),(877,864771401797632064),(878,138548264091780),(879,1143994578694602878),(885,657604719426961424),(886,69823804974946435258982534),(891,995359295028215876),(894,123709353959560),(899,8523251547150365327510),(905,46733808074805),(908,4353895506245625225257),(909,1013430876733325513),(910,139103388999853),(911,8523358268),(912,963850593599782998),(913,53332622876701),(914,139102986404013),(915,69825498619933),(916,1139534415614607388),(917,139103322087600),(918,1139529467276435661),(919,12684615745),(923,819735405523927094),(929,5172640911880907369588020644077621),(934,810728206269186100),(940,609121813809495950301142949908),(944,1035908187637710950),(950,1148557009710751933),(953,1008886589873487968),(959,828762947890700311),(962,47833118335029),(963,47832312840221),(964,1134992872366907445),(965,287220224957064504800886964228),(966,127007486189734),(967,16980082875),(968,1013428676904157317),(969,53332152950839),(974,47833655287849),(980,51083240490517518887419924),(985,950363987329343654),(989,255033179546553315131432206357),(992,287229897544357173685978824710),(995,9335043411426850447508),(996,572022031244599355),(1000,531476438915391510),(1001,69825297276990),(1002,9408812373322977894598),(1003,3136207726600731828256),(1004,5152358502277256131531080311955509),(1005,140203706269907),(1006,17114833116),(1007,16980336853),(1008,67624126308374),(1009,4686004471159463534614),(1010,51682885394454),(1011,531458844581601302),(1012,47832917008437),(1014,572017632124526614),(1015,9408852906269715611798),(1016,4362584112),(1017,47834460635191),(1018,73752444949314405024301189),(1019,7969952822025367494789),(1020,1035932930072174726),(1021,15906275380),(1022,9408979005408537223255),(1023,1139546511787262172),(1024,1148557009576755388),(1027,69823350833184),(1028,1148557007965921461),(1029,77078356151939224357494965),(1030,16980394180),(1031,1139544861311672521),(1032,559606929959856526646206447656),(1033,8523368657784919367830),(1034,46732935602212),(1035,140203236450505),(1036,53332018757661),(1037,73752777004220180550230217),(1038,1148557009576886460),(1039,9408852905719019782279),(1040,1148556999710662721),(1041,9335047913926496157736),(1042,106115355779241),(1043,30240126828564),(1044,30240126607365),(1045,8117540287063462060180),(1046,34088551882774),(1047,105015239254048),(1048,69825297129531),(1049,33551012273072582468943916),(1050,17114833084),(1051,140203773083820),(1052,7932928714643804070023),(1053,9002857885867424587923),(1054,9002970478057333629075),(1055,1148557006153883817),(1056,981897982156275784),(1057,1139548159443902652),(1058,1139548159443738805),(1059,9076901584935490994326),(1060,9003024538847128756372),(1061,9408695262688423854230),(1062,68010268698602296885641361),(1063,47834460618772),(1064,139102919237789),(1065,5132053810961085251627208848703633),(1066,9335025395928627650708),(1067,122602056712224),(1068,8523538497),(1069,139102986543292),(1070,139101979771037),(1071,571992890495336480),(1072,69822882502625414171771012),(1073,1139529467276009619),(1074,7010591510958125162646),(1075,140200551833772),(1076,572022030372397118),(1077,16980492496),(1078,63777626210742464689619076),(1079,9335065933273479381197),(1080,16980394148),(1081,382843355748802580),(1082,1148557008301629628),(1083,1144045712428294318),(1084,139104060407987),(1085,9224371956933029240979),(1086,28715308994614063085436932),(1087,7932928714643804045462),(1088,869295894495019144),(1089,7969952819276588228756),(1090,972891882211803145),(1091,65289410733066466126725140),(1092,124259109773476),(1093,74357940935341590908985522),(1094,522463190534496276),(1095,224855966539780),(1096,1148557009711120606),(1097,3136320334185749331972),(1098,1040455772025577638),(1099,139100905971886),(1100,522450545815232548),(1101,76473561092643945134530761),(1102,572010484829143110),(1103,869299194305093801),(1104,531458844581601318),(1105,571992890495377446),(1106,139100905914525),(1107,75566866777478066511241399),(1108,1139540462392582301),(1109,981897982156111924),(1110,1148557007093473463),(1111,8523620407),(1112,76472860107361944916836532),(1113,436895897461628957),(1114,1013416031379972253),(1115,1071976571437711533),(1116,15973613741),(1117,140204578291884),(1118,8523359642337582440617),(1119,98966516178965),(1120,572010484829044787),(1121,414377898519330836),(1122,626464157919780223451028258966),(1123,53329065590801),(1124,74357940935341591244529842),(1125,8523220013704153186436),(1126,81919790981188),(1127,9002857885867559002276),(1128,4949479939901214698630587385962646),(1129,1040433780048076967),(1130,77078097897519442973646995),(1131,10804690952),(1132,572024230804963393),(1133,4280027468455894876180),(1134,900805693085909013),(1135,9002839869819446468756),(1136,46732801359908),(1137,46732935602208),(1138,139103388934313),(1139,4280081520999218257940),(1141,191870819483724),(1142,436900846605959197),(1144,1148552611127369911),(1145,954875284611965077),(1146,7969961830873688367239),(1147,436895898468458528),(1148,9224227824150620070042),(1149,9999482902),(1150,1148557009711120574),(1151,531454996156563478),(1152,4353823453049633685526),(1153,124259109470341),(1154,29139205685253),(1155,9076653869361651695667),(1156,990910679572783237),(1157,75566940623001156706558099),(1158,8523260544995784310824),(1159,1017934476562047109),(1160,531460493849042982),(1161,9076811516241478590614),(1163,15973589168),(1164,1148524020133961878),(1165,7121298997548305088657),(1166,819740899793092629),(1167,9408708775686396182673),(1168,15973753037),(1169,16980402364),(1170,139650863194285),(1171,14362534021),(1172,74357239914028594649227462),(1173,959367338091946117),(1174,9076770979995400183955),(1175,972895730301067411),(1176,9408965501208202059959),(1177,4362256404),(1178,1148524020201070752),(1179,1013416031312748701),(1180,9335065929974206242976),(1181,1013428677844263072),(1182,8302021240249377882269),(1183,9076870067985173766183),(1184,139102986608846),(1185,139654889914463),(1186,9335043399330276221076),(1187,1139516820946346144),(1188,8523251547150365376687),(1189,16980345051),(1190,7121289990349184565393),(1191,9408708773487305965734),(1192,609134509597110200597730304150),(1193,846777897163235461),(1194,9261364524272049627332),(1195,534852968530387162199607001220),(1196,15436677161),(1197,9408879931166014644392),(1198,16980590780),(1199,846777897163456533),(1200,1108012517093875847),(1201,9335115477815639122096),(1202,69824827531319),(1203,1022420481855627428),(1204,1022418282630906004),(1205,130856984846512),(1206,127008023036070),(1207,106115154485408),(1208,8523224525002509566087),(1209,9334989356135016226985),(1210,5152341179578412069757485218709652),(1211,828761849185075333),(1212,9076874545743393079471),(1213,9076626847213997645974),(1214,8523251547150365401238),(1215,534850852725456145193412255826),(1216,74357940935336641697374386),(1217,8301827554674377588872),(1218,1139531664621674661),(1219,1139540462862368932),(1220,140203236270257),(1221,972894631594893460),(1222,1013428676904665224),(1223,116558702747783),(1224,118211795869897),(1225,134155586871497),(1226,139101174472878),(1227,1148553160883159219),(1228,135255904018630),(1229,1148553159809417388),(1230,1130537662727880868),(1231,118211795820692),(1232,572010485097619526),(1233,9371981873439679373365),(1234,9408979023550479794357),(1235,959367887847760019),(1236,9408668240540568223894),(1237,69823350931488),(1238,69823350874141),(1241,130857387614409),(1242,1013431976714764495),(1243,35737819324445),(1244,47832446869511),(1245,8707876633667238756512),(1246,1139540462392541341),(1247,1139516820879122592),(1248,9335065917328413089937),(1249,53332488618001),(1250,53332018438152),(1251,1148557009710989502),(1252,218256749289476),(1253,1148555359436939483),(1254,64875347238962),(1255,3691249684),(1256,9261373529272213880982),(1257,572022030170832951),(1258,46732935430173),(1259,5704515603),(1260,53332421550112),(1261,10805764116),(1262,9334921796642576982045),(1263,3691249672),(1264,572010485097603104),(1265,1148557008100319422),(1266,9002880406064719110308),(1267,9999933472),(1268,1040401338749927479),(1269,292758717542432797),(1270,69826371133495),(1271,9408979025752925774012),(1273,981897982156210240),(1274,1144034165945630846),(1275,995359295028215828),(1276,9076667383459068944534),(1277,69826908004411),(1278,218258762702880),(1279,40134926139414),(1280,53331616145440),(1281,1139540463197888669),(1282,71334297995501146074955838),(1283,9999482888),(1284,1139516820879220884),(1285,9076798001594171465878),(1286,1139544860908855470),(1287,1148539963723669685),(1288,1135025315879510148),(1289,2398355982998862823446),(1290,981897982156251301),(1291,106115557138460),(1292,140203236393136),(1293,1040449725718405270),(1294,1139516820879220900),(1295,9408708775686329204905),(1296,28110846071295949817298948),(1297,17114652870),(1298,76473561092642294189170836),(1299,140203236507838),(1300,1040432131384615062),(1301,1148544913740849353),(1302,9003002018100078477460),(1305,108312969494662),(1306,40134926139412),(1307,7932969250889076744342),(1308,9298118379386046660742),(1309,972894630990749843),(1310,9999671328),(1311,1139533865322922080),(1312,972895730300346391),(1313,1144030860094988372),(1314,1139548709199716521),(1315,53332153114679),(1316,9335115464621499588777),(1317,1148557009711014095),(1318,1148557008704037045),(1319,8043748802220925706372),(1320,1148553160413692070),(1321,8302034753247149400265),(1323,127008761110703),(1324,981902380337037398),(1326,7969961829224622252167),(1327,9408947493957323702462),(1328,1148553159809441964),(1329,140203236368560),(1330,9334921796642577686697),(1331,9335178535360334889137),(1332,8523368657784785150088),(1333,1013430876867518665),(1334,139654888955999),(1335,1824027674583752780),(1336,572024230267830327),(1337,8523287566048020906046),(1338,9335115454169695895584),(1339,12953534641),(1340,981897982156013608),(1341,8523395679381877997718),(1342,959376134184804486),(1343,74357461319984127709347974),(1344,972891882211819653),(1345,73752444949314404689027219),(1346,8191327264457543311495),(1347,8523395679932774531204),(1348,1148555360443285679),(1349,140204712829133),(1350,9334921799941246754983),(1351,9335061429123893952540),(1352,76775497444674020832575662),(1353,127007888580741),(1354,569507430690105025281710424198),(1355,463906499438460975),(1356,122608969900183),(1357,74355948497810652570968233),(1358,1148538315999994054),(1360,534850852799513325921020149780),(1361,8302034751047723458720),(1362,1035950524204638342),(1363,139102986346670),(1364,76473782561664169179316385),(1365,8302025742198798286993),(1366,13960323248),(1367,9335065932723455115348),(1368,131404995559591),(1369,990909030104375444),(1370,436884902143926289),(1371,51682885673015),(1372,126455112081448),(1373,15436677288),(1374,572010484694515741),(1375,9003002020299101733012),(1376,134155586674861),(1377,53332153073729),(1378,134156258173092),(1379,76473081499813826927272104),(1380,47834460635158),(1381,7859128219301800099880),(1382,130857722839121),(1383,609136019573626447386241253544),(1384,1148557007496159389),(1385,4989943235330579381132507864924200),(1386,328780366460649489),(1387,127007888842789),(1388,13423149159),(1389,8523538517),(1390,1035925232349929606),(1391,569509848836932696514374058118),(1392,1139540463198052540),(1393,129757473218736),(1394,828761849185149061),(1395,1946337288),(1396,8302025743849005637833),(1397,1013431976379097248),(1398,9224480056519031406770),(1399,9003002018649834406021),(1400,53332488618013),(1401,29139205857302),(1402,53329870954518),(1403,53330676203540),(1404,1139532216055480348),(1405,1013431976714756297),(1406,1013431976714305681),(1407,1108012517094449353),(1408,1148544913740783817),(1409,140204511650014),(1410,1071983720075550921),(1411,140202833731774),(1412,77078356093374280413667381),(1413,382841706145816605),(1414,8523368657784919343254),(1415,950367285595668612),(1416,436891499951816733),(1418,73753219744092348088623252),(1419,9335178530960543547549),(1420,140204712665279),(1421,105011279749170),(1422,62871263855893024783581320),(1423,127007888842916),(1424,9335065929974743187604),(1425,8302034751047723122833),(1426,53332488675393),(1427,64875347238965),(1428,292768063391268881),(1429,8523276341),(1430,9076798002144061571207),(1431,53330676531248),(1432,14647097629632178044934),(1433,15839125671),(1434,73752813879688980986101892),(1435,628950012780200562587410636828),(1437,14831853655),(1438,47832447057928),(1439,1139528917520589001),(1440,8523220013702877814871),(1441,972891332455989384),(1442,16980590812),(1443,1130525566757953671),(1444,35738289143837),(1445,1946337300),(1446,5704491030),(1447,10134134813),(1448,1148541614467653792),(1449,129756332302505),(1450,1013431976714281105),(1451,22542136016913),(1452,382828510462582801),(1453,9408852908468806017232),(1454,9003002018649833898131),(1455,1071986467646464175),(1456,972894630990479507),(1457,134155922342052),(1458,571992890830938160),(1459,4362526773),(1460,9408852908469007302810),(1462,609133602681357536394053042308),(1463,8523368653936427344068),(1465,139103321890973),(1466,1071983719337238694),(1467,571992890495377430),(1468,9076798003793396162695),(1469,7563957791726800871560),(1471,756690505009790997),(1472,140201625723056),(1473,129756399526064),(1474,972894631460675782),(1475,32988906012692),(1476,15839297573),(1478,140201692881072),(1479,53330676531260),(1480,9076798003793396162710),(1482,1013428676904648840),(1483,119861063303365),(1484,7932955736241568268438),(1487,8523224525002509721750),(1488,806208109000695828),(1489,9335178535360133562461),(1490,828762948898160788),(1491,53330676514864),(1492,76471347316702669368885384),(1493,100617462030484),(1494,65289853509024612403519621),(1495,139101979844796),(1496,981901280825409620),(1497,106115422920873),(1499,8523251547150365376678),(1501,72241804197143180798927044),(1502,1148548762367180998),(1503,140203236311206),(1505,76472380379407893694480530),(1506,127006882062505),(1507,28110846098320300186370076),(1508,1013429776953188487),(1509,423386197889835030),(1511,9335178535359059845294),(1512,3557007382),(1513,69826907922514),(1514,129756332417199),(1515,995412079304810661),(1516,292763115253374996),(1517,140204712976574),(1518,74356059178275094828277929),(1519,35736074240020),(1521,127008023060646),(1523,9003029038047702581397),(1524,15944260919304),(1525,6510313559),(1526,671100119709794340),(1527,9076653871010986516646),(1530,1013430876934627488),(1531,2140029502323630850052),(1532,572010485164728385),(1534,6510329936),(1535,30239925518358),(1536,954875284611965093),(1537,64877025083411),(1539,531458295094239270),(1542,1013431976714739913),(1543,531476438915366931),(1544,1013427027637182621),(1545,121502545084448),(1546,604181237950603220591673122964),(1547,51682885427238),(1548,139652338819167),(1549,17047142519),(1550,14362787959),(1551,85771571437601),(1552,999917878961578119),(1553,69826371084375),(1554,8523726935),(1555,572017629976780822),(1556,15089900570890291265540),(1557,1022438075987951764),(1559,53332622811168),(1561,130855843766437),(1562,1623493642813708484612),(1563,1008926177124515936),(1564,139104194502857),(1565,31133160660864922755940356),(1566,7121298999746992775313),(1567,999917878961954963),(1568,16980246704),(1569,139103322054832),(1570,17047535735),(1571,954848888547090453),(1572,116558701961237),(1573,549710667369995835210221011076),(1577,103366375415977),(1578,1040455773166313607),(1579,1783478785128718412),(1580,9408965508355497320620),(1581,224855832305670),(1582,66498890031625530464845957),(1583,1008898681883779112),(1584,9003074081739215569064),(1587,9076870067985174806567),(1589,1130530515231039654),(1591,56629010030633),(1593,391853303446970388),(1594,1476534280),(1595,46732801130504),(1596,69825498677328),(1599,8302025743848535761041),(1600,8523538487),(1601,1148555359906750654),(1602,1013428676904665284),(1605,9076838540037124972679),(1607,74356059178275094828253334),(1608,292763115857453076),(1610,9408695262138332397718),(1611,9334903781686459678748),(1612,16980148388),(1613,2352969988615908155789945396576260),(1614,382836208453361669),(1615,1139531665157562388),(1616,1148557008100139191),(1617,140204511649982),(1618,17114652838),(1619,1148555358832697527),(1622,134156258173124),(1623,981897982156128310),(1624,138553096519884),(1625,9371959419221405409406),(1626,1035947774888738918),(1628,1148524020670898357),(1629,9408708775686396280992),(1630,7121294493398921978023),(1631,134155586609316),(1632,134155586609321),(1633,13154754729),(1634,1148553159809360044),(1635,140202632208556),(1636,139101174464689),(1637,1144000075715485717),(1638,77078356066365881487458461),(1639,1819489987679658030),(1640,103908211408925),(1641,905324691513983121),(1642,127006747828393),(1643,9999933505),(1645,12483698857),(1646,129756332138661),(1647,5838905373),(1648,1747420847360221188),(1649,5839167517),(1651,9371837802787327950950),(1653,9335047910077265846336),(1654,9371756723147742289941),(1656,9408879933363091505321),(1657,106115691372716),(1658,9371648620262064889941),(1659,124258304303237),(1660,40133650972679),(1661,83021651435605),(1662,572010484829167637),(1663,4665511347147453021144332090482857),(1666,572010484829167671),(1669,10773281375254831497220),(1670,722992043747010978574451769348),(1674,1108012517094187174),(1675,1013430876934242449),(1676,1062963875161702575),(1678,113812943798447),(1679,139104127238318),(1680,995412079304810628),(1681,73752813879686781761519748),(1682,9113646445497033334948),(1683,73751411801025943365296276),(1684,7822338331541218074789),(1685,40136536670225),(1686,1148541613527916713),(1687,13758963876),(1688,139103724544169),(1689,9335065932723052249140),(1691,129755862343813),(1692,16577495204),(1694,1013430876934611104),(1695,103909553528885),(1696,129756131041456),(1698,16980344996),(1699,270245116042616837),(1700,2361457992901016723484),(1701,2361467001749538906140),(1703,9335178535359059706013),(1704,139653412798505),(1706,9408979022452780179613),(1707,1148557009710866622),(1708,53329065574417),(1709,5132006769542672493382499042590760),(1710,103907405889556),(1711,140204712976577),(1712,1148557009107083447),(1713,88516524957716),(1714,127007486189744),(1716,40134322061329),(1718,1008892084880941089),(1719,139104999809181),(1720,9076838540037124710535),(1721,22541934690321),(1722,9003074081739215610024),(1723,9335151509363181977757),(1724,9076838540036319666348),(1725,10804707348),(1727,9334921801040758481065),(1728,9335183040058936975532),(1731,35735470219272),(1732,35736879530001),(1733,19647295310230786880356356),(1735,139102986289309),(1737,1139544860908699805),(1738,139103321833629),(1739,9335151509363719110844),(1740,9335151509363718848605),(1741,4279883343371408932869),(1742,140203236253871),(1743,139653413142654),(1744,126458870956128),(1746,69826371108929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611882,get4 s2611882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123630e89550cc1 0x30bc34c83cd0d81 0xd14112831d0a9e 0x28922a4c5190692) (w 0x67c53c454b8c3a 0x5142ff864f1596 0x15a430e86610a96 0x91c069884a8b97)) (q (w 0x138e47584e28c73 0x153a348c0591209 0x1afe28c83cd879a 0x1dc23e6c32d0bd1) (w 0xb541cb47cf99ce 0x19343ee895d09a6 0x1fae3ae83978b4e 0x1252266c4cd0e85))) (q (q (w 0x2c4462b854f0776 0x103c26b8a208777 0x153c2a68c2f092a 0x315c21a84dc89af) (w 0x1a5c1dd806309ae 0x4c04f86890d0e 0xeee1bd83d480c7 0xe403184630001)) (q (w 0x3f424b84950026 0x227a000c0df0202 0x1f6201cc2f71afe 0x22aa031c75d0bce) (w 0x2924224894109d6 0x1fec3a786ad16a6 0x16e461144358b2a 0xbc421684e30bc6)))) (q (q (q (w 0xf342a7854d185e 0x8fc03184350a32 0x165402981310112 0x268c3ab40638ffa) (w 0x14c3fe80630ed6 0x1fa4195878280c7 0x18c3a5875f099a 0x153426987dc80c7)) (q (w 0xfec2b844358a36 0x30ac2b8449787fe 0x2bdc59b837b013a 0x19cc072849b0f42) (w 0x227224dc5430c3a 0x138c2308c230afe 0x1afc5fc8c2f05e2 0x169c24d87710a32))) (q (q (w 0x10d42ca80630112 0x1d24339875c8937 0x10d603184350936 0x20b405680a107c9) (w 0x1d5c072824903d2 0x14c21a862d0ed6 0x18e09881a900c6 0x18b4044851b0001)) (q (w 0x18c12f81310352 0x16543ba4001826e 0xdac2b840638efa 0x345cb80070016) (w 0x17743ef872d083e 0x169c30e823f16a6 0x1ab21f2c4bd00c6 0xab4679829f151a))))) (q (q (q (q (w 0x126e59d87dc886b 0x118623084df1845 0x153461782f109c5 0x118409b8519079a) (w 0x1d2c24d87830a32 0x180430784350efa 0xdec66182810ae2 0x12442d383e5076a)) (q (w 0x150c316861d0112 0x1e0a140c0010262 0x7c402980391682 0xa0609880010502) (w 0x1d62178c00706d1 0x16543d043cd8152 0x2f1a21ac7c507cb 0x153c61783b91342))) (q (q (w 0xee628c86bf0a9a 0x126e3ab85950e9d 0x14044568149001d 0x20741cb8a8b0fbe) (w 0xe5e2d3861d0fba 0xee45e384610f35 0x1afc2a6854f185e 0x26b40a7862d0a32)) (q (w 0x22424d8397086a 0xdaa1cbc2810002 0x13ac456800d0016 0x18743ee881d1516) (w 0x2a45ec43b98b4e 0x6ec15344cd8eba 0x135e30786010222 0x13360b388590999)))) (q (q (q (w 0x64416a809d0f51 0x14043388b171856 0x18743ae8717029e 0x2746ae44dd8c0e) (w 0x181c30e8c2b0cca 0x133442c84dc89bf 0x330c64c85710772 0x18741cb837b1a6e)) (q (w 0x4c42d382810002 0x336c0c881c8872f 0x5e462982ef112e 0x409883970556) (w 0x299a1dcc053072f 0x73c5d4826f1b02 0x134020892501a2 0x28a40f886431196))) (q (q (w 0x65c1558253176e 0x24ac155861d134e 0xe5c14083410772 0x2bca000c1310002) (w 0x38c61a413181a6 0x3f41588263049a 0x185c16e80a904ce 0x9be6a3810283e3)) (q (w 0x7c616e80a903e2 0x3682140c16709bd 0x1c6c55d43978002 0xe5c279865d0c12) (w 0x226a1cbc61d0b4e 0xee625b84f30c3a 0x2aaa013c0270301 0x1141e844cd82b2)))))) (q (q (q (q (q (w 0xd3454d44dd87b6 0x138e3088603132a 0x1a2bfc2dd1691 0x12522f3c43d0892) (w 0x303a1cac0e3072a 0x554426446388c6 0x7c60a081f08d2f 0x1cb62798a451689)) (q (w 0x8fc5a98b83147d 0x137a3a1c77b0b4e 0x1d540f8870f0a02 0x15c464c816702f2) (w 0x1e642d3874306f6 0x6a4000861d0b2a 0x32e12580ca8e87 0x1d0e1cb872d0e85))) (q (q (w 0xe5c3a1872d0f71 0x37c57340018002 0x23e23a1c061072f 0x14c0004759865e) (w 0x1f6618d89e88f53 0x5123efc1411469 0x202c3a347fb930a 0x225c3fd47fd8e66)) (q (w 0x184458a86648ff7 0x4ac51a48038c16 0xbac69887a8900b 0x1d0c39a42eb8002) (w 0x1ea4279854b05ee 0x200c13d474385d6 0x1b342a546cb8d96 0xbac3d484f30e86)))) (q (q (q (w 0x1d0e63987348d9b 0x16cc2da8c730b95 0x2743a182f70bd6 0xbac3d484f30d9a) (w 0xccc3fd45cb8002 0x94c50e82a915a6 0x1d0e39a87330c86 0x2743a180610535)) (q (w 0x1ea427986cd018e 0xa6e2e5800105d6 0x1b3c420819f0289 0x2fc06385b30b6a) (w 0x152c2f585ff0c9e 0xa6c3ba82f7108a 0x13cc00085690f52 0x2ccc635419f85d6))) (q (q (w 0x225c2b48b450b4e 0x1ea427980010537 0xa0c15a86cb05d6 0xd043d484f30c3a) (w 0x1ff22a5c2eb033e 0x13cc000861d10b2 0x67c3d4854b0f3a 0x152e0cf8cd705d6)) (q (w 0xa6c40088590f41 0x18740cf87a90a96 0x67e17584f30002 0x25842bd82110395) (w 0x9541b288d303c2 0x67a14dc60504ae 0x203a0cfc2eb0e5a 0x40cf85690c3a))))) (q (q (q (q (w 0x162445b81e08003 0x181c329865514ae 0xcd42e089891906 0xbae0638976833f) (w 0x12922a5c1371469 0x26622e5c4650962 0x223423b46cb8b86 0x1eac37e879e8d9b)) (q (w 0x13c0d147438f7a 0x35a23cec58b0b12 0x273c3b347a98156 0x1ff605881028ff7) (w 0x1de2401c4e71295 0x2192405c7770002 0x4cc374480f855a 0x13c153484b826a))) (q (q (w 0x16bc17d85ea909b 0x1d440448752911b 0x16962fa85a49137 0x329a45bc0d301f1) (w 0x17c3ca48e98a62 0x43a848eb8dde 0x5f4679835c91df 0xd7650e82a905ee)) (q (w 0x1e9c4df85970e75 0xd761ae80530002 0x1c2a48ac82506b5 0x41ae815713ba) (w 0x249457988ee924b 0x37c0ab870b0252 0xd6a1aec00106ba 0xbdc0be8cf31992)))) (q (q (q (w 0x1292477c2a9143a 0x7e438649258732 0x7e630e809d0152 0x564377805d01f1) (w 0x12b42b280d30252 0x2abc05485330876 0x17aa07cc4b50e52 0x2ec449c85b306aa)) (q (w 0x12d440180f914d6 0x261c17d802681f3 0xddc2d9840b0bd6 0x2ba45d84027888e) (w 0x12b2013c4b5004e 0x2abc054812b116e 0x1bbc02e80270e52 0x1cec40180f91382))) (q (q (w 0x166c3ca40278ea2 0x1e8c39d802701f3 0x2db2013c35d11de 0x22c429985cb187e) (w 0x191423284b1048a 0xbf44298d9486ab 0x4ac099870d0de2 0x13cc46b861b0206)) (q (w 0x200c1aa875303f2 0x1bc4266879683f3 0x1cf40fc805d00c2 0x9c279880306aa) (w 0x2192013c35d11de 0xab41a689950262 0x26fc09489370e1a 0x2452098c0390ea6))))))) (q (q (q (q (q (q (w 0x19842da865119e6 0xe41aa813115c2 0x9c156835d1006 0xf9a01cc61d09e6) (w 0xe641e98a8500de 0x4c62998c3f0876 0x7e65d88aaf10b5 0x1b5a1aac8eb0205)) (q (w 0x4c41bf8a85187e 0x7e42998355096a 0x26fc09489c11006 0x1c2c3a880a9055a) (w 0x2e8414f4131926e 0xb541a689950322 0x1d4430b80a90262 0x26fc49b870b0c8a))) (q (q (w 0x3bc6474131855a 0x7e61298a651786 0x1e8c32289370262 0xd7401382ad0072) (w 0x191415681f8804f 0x26c197810c8073 0x96c23680ef0542 0x16dc2f5410d8c8a)) (q (w 0x12a4255855306ce 0x9d2098c4b5095a 0x15642f5810303ea 0x15542d185330952) (w 0xab432288030262 0x24dc45f89bf0252 0x5cc17f81d08263 0xd341a9813110da)))) (q (q (q (w 0x2e7c1508c8f0546 0x26fc09486451072 0xab449b810d117e 0x21944ca41319006) (w 0x19820fcc2ad069a 0x18440fc8aa912a2 0x1914098860b0bfa 0xa5c48a4131937e)) (q (w 0x209213ac2ad04b2 0x3ea14bc35b05a6 0x7d40e382d380a2 0x33cc1a9829905ff) (w 0x4a4156865f052e 0x200c49b810b137e 0x7ea1aac27501a6 0x12941b38173003e))) (q (q (w 0x154c2ac8659003f 0x2bcc45541738c12 0xbfc2f5435d801e 0xd6c679829902e6) (w 0x19141aa8651104a 0x22fc4df8129055a 0x5ce07880d3126e 0x26fc09482ad05fd)) (q (w 0x7a17fc937117e 0xbfc2f585530ab2 0xa5c67983530532 0x9d40b985f70bf6) (w 0x43408589bf0c8a 0x34c4018937055a 0x87a00fc13101e2 0xd9c00384250846))))) (q (q (q (q (w 0x13dc2a98559094a 0x106c1ff80068217 0x1b920b9c4a50aba 0x2e1c3a74275970e) (w 0x3ee07d827500be 0x5cc29985ad000d 0xf9c1f0835c82e7 0x5ce085812902e6)) (q (w 0x21e40b984b501f5 0x64414f82470216 0xd341ab899509c6 0x34c078801f05aa) (w 0x33445f810d0262 0x26fc4e081290072 0x9c2398803126e 0x178200fc2ad0c8a))) (q (q (w 0x4a43d440398846 0xab44e086f1137e 0x9c04489370e1a 0x11444b940cd803e) (w 0x9c06680890f2e 0x1b640fc40cd803e 0x1c3409480ab019a 0x22400f8937137e)) (q (w 0x28243a9401f804e 0x336044809d0162 0x1eda07dc2431881 0x114c07d410b8c52) (w 0x17403086f10f2e 0x33400f873d0206 0x1c3207dc0270112 0x224501810d8256)))) (q (q (q (w 0x3ea098c0fb004e 0x4360138089021a 0x1bc4069805d01fd 0x13ec17e822f118a) (w 0x186c2da8cf3021a 0x4c407d81290e7a 0x9c00f8089019a 0x14cc25a8924819b)) (q (w 0x4361ab85ea81f7 0x2a1461f8a8106d1 0x12d421d839901f6 0x2aea098c5330c8a) (w 0x9c00f8473158e 0x12d42998aa2803f 0x5ce02e8c74804f 0x1c1b28a4f1909))) (q (q (w 0x8be25a800b001a 0x24e42d6810d0e55 0x4c425a822f09ee 0x7e066801f1006) (w 0xeba066c63d1121 0x2ffa086c41b0016 0x14cc59142758492 0xa662fa87fe852f)) (q (w 0xbfe00f8b2b0e6d 0xd5625a80f31025 0x17fc53c8aa90985 0x3cc19584ab18de) (w 0x187c00f87371006 0x3cc253435d85ee 0x12d417f874d06ba 0xf9c00f83550ec2)))))) (q (q (q (q (q (w 0xbfe4018a4f0dbe 0xd5630a86170ea1 0xf621aec8bf01f9 0x2f2400585331842) (w 0x200c52782ff07ff 0x1c4c3d642ff896a 0xffc1b444258eba 0x12d44018a4f05fe)) (q (w 0x55c094835c85ff 0x1d44595876487ff 0xb5417b842507fe 0x1041e9836d175e) (w 0x111c59f801f01a6 0xffe1d084b51272 0x1972212c5ff13a1 0x16cc2128299108e))) (q (q (w 0x12d427b83a107fe 0x1c14cc2ff07c2 0x276c25642ff801a 0xc07943ff804e) (w 0x282c2628a4e899b 0xe945de44e3925a 0x3bc1b245538b9a 0x1ac433e455581e2)) (q (w 0x4c07e45a39446 0x14d44e340138202 0x940e545b78c7a 0x32922e6c17b0aee) (w 0x12122fdca23009e 0x210432fcb9709e2 0x25a448146d98c42 0x5c449473782fe)))) (q (q (q (w 0x40c23d8477006a 0x314424476181fa 0x3bc04d47a98c4a 0x2fda3ffc46d04b6) (w 0x4c080824f006e 0x9445098289050a 0xda425248478c5e 0xc645c7484986ce)) (q (w 0x1d9c044876490a7 0x1c1c10d86d490db 0x29da36ac1d7033a 0x2b3c1b0870784b2) (w 0x22c604680f490f3 0x1e92168c14b05a1 0x349a45bc0890002 0x22aa462c2af0612))) (q (q (w 0x256c46bc53b0a72 0x1d4c000889a91df 0x80e2d382029137 0x2cc2473c61511cd) (w 0x117c23b4915814a 0x24ae09b89fe924b 0x40a496c1370aa1 0x14d44894951826e)) (q (w 0x14bc272856092ab 0x24ce069893292b7 0x121a3d4c4f50f51 0x2bc34748fb91f6) (w 0x189424249618146 0x25ce59d8ab292d3 0x2cb24c2c5331659 0x189455f49878a5e))))) (q (q (q (q (w 0x268622b8c7e9333 0x253a4d1c0dd118d 0x94c15489190096 0x1b2e1d286ca935b) (w 0x15c24d7c37b161d 0x26bc4c549b18b52 0x323c12c81e0935f 0x191402080f29383)) (q (w 0x12b407d83d3011a 0x139452789f51966 0x271e25984651036 0x166c2b48c550e8d) (w 0x1b7a4e8c7a1086a 0x166c4e8874702f6 0xb345cc49d18f42 0x96c485819703c2))) (q (q (w 0x276e32080ef14ae 0x50c5508a4101f9 0x138c27e87ca93bb 0x191452e86df011a) (w 0x12cc23288270ee2 0xe844ee44e3813a 0x31405f87170dbe 0x271c3df84e30eba)) (q (w 0xdec259862102ce 0x267c015809d0d8e 0x20143d044e38f5a 0x3143a3871709c6) (w 0x271e04e87ad02f2 0x3244978421187d 0x13f4275850113ea 0x27d24eec7cb0902)))) (q (q (q (w 0xe041d386130996 0x121459688f50ada 0xe9e322862108ca 0x152e04e854b0e8d) (w 0x1dc42a582ad1071 0x1d7404e8167104e 0x7f42d386708a97 0x16c0ba86890d56)) (q (w 0xac451a81030e8e 0x1efc2a58783029e 0x32401883a70962 0x92c12686210dbe) (w 0x209c3b889dd0f96 0x185c13482470056 0x9360b3809d0eba 0x1d1c0ba82ad191d))) (q (q (w 0x7c3df8143146a 0x2f438b82dd0f06 0x91c3e5824d011a 0x1dc4322826904c6) (w 0x271c3ae8617104e 0x138c3d081670f5a 0x10845cb4247813a 0x119454384ab098a)) (q (w 0x1b2c5cb424d8c82 0x93404a8613098e 0x119421a89d10c82 0xe9e2b6802f0c42) (w 0x129a2a5c42f0aa1 0x122247ac423084e 0x1884232848b074e 0xe9e27182470f5a)))))))) (q (q (q (q (q (q (q (w 0x234c1e7825d1191 0x234e320896d0b12 0x21ec083860b0135 0x234c24e83a5142a) (w 0x1dc441380a90e2e 0x5e40ba875d13b6 0x10d44e8859b0e8e 0x59c2b6838108fe)) (q (w 0x138c3d0862108ca 0x26e3d683a7048e 0x27d405484ed0e2d 0x1d743b883a5104e) (w 0x16a40bc89db11a6 0x15a4656874703ea 0x59c21a89d10b36 0x188451687a10c42))) (q (q (w 0x1eb4271809b048e 0x41e27183e48137 0x1d742c7862f0831 0x128406981790f9e) (w 0x15a41d3809b093e 0x29fa083c1070f8a 0x24ac3a342479ae2 0x1efc04d80d3020e)) (q (w 0x138c3d083a70962 0x13b4003409b8f5a 0xe94494410789fe 0x28d43d043a78c82) (w 0x1066156833e87cb 0x34f221ac6251505 0x15a444a447f89e2 0x10d623484348943)))) (q (q (q (w 0xfc08081210929 0xf52090c6a51372 0x138e22a83a300ce 0x1f2a2b6c4b71909) (w 0x1eb404d87b70002 0xe4e1c984928137 0x46608c82c50239 0x186c1018d291959)) (q (w 0x1c4c1b68c9e823b 0x2e42162c26b05aa 0xe7c64247138a5e 0x21ee27684888f9f) (w 0x189423480bf0911 0xac047836691a7 0x24ae09c8b289253 0x14224e3c5b11a81))) (q (q (w 0x1a4e8c3df07d2 0x22aa4eeca4f0732 0x1076262841d07fa 0x1fa4f4c4e51155) (w 0x1844e2421d843a 0x27c610d81e0938b 0x22aa501c0030191 0x200c49d8d331a7a)) (q (w 0x110422588aa9413 0x3c4077874c9417 0x28560aa85669427 0x17942f181f713e1) (w 0x226c3ad49f18582 0x1a12514c491144b 0x1c1c1ad41898312 0x28b617487008e0f))))) (q (q (q (q (w 0x23ba517c0890eb5 0x1d5a477c98914c6 0x5943ad4a318b2e 0x235c3aa89c50e02) (w 0x28c4477874f0a6a 0x6a451787530eba 0x4ac516836291af 0xacc06e81010252)) (q (w 0x19f40eb83350e92 0x1d3c03088d714c2 0x28c44c485c111de 0x1d4c0d4875d0c7a) (w 0x112455648d7945e 0x1914197841691df 0x8c44ca8cc8882f 0x264440d89e8938b))) (q (q (w 0x12c423286210d8e 0x188432f88aa93d3 0x1c4c04684888cbf 0x2a4c3a6865f09ca) (w 0xe9c310873118aa 0x126c2cd86410ad2 0x119425889e90e9e 0x12a426586128cbf)) (q (w 0x184a047c08d011e 0x122c263824d012a 0x1884232808f0912 0x1b2a047c5690c82) (w 0x16a465640958c82 0x22ac254cb97049b 0x2a4c3a6808f012a 0x166c2b4873118aa)))) (q (q (q (w 0x23e310874f0936 0x1aa41cf841d07a1 0x13b40a387008997 0x115422486e51156) (w 0x1b1c4c884d3085a 0x1b2e0a68102828f 0xf6c02880710dca 0xdec4cf809d028e)) (q (w 0x132c3ab85970e62 0x23e047837b0d8e 0x16243a486270eb9 0x190424f80ef1446) (w 0x76420c41478ad2 0x96c4ed8b9f054e 0x277c3a4819714ae 0x2a4c3a686690c82))) (q (q (w 0x7662b4862118aa 0x51c0ec83c30a9d 0x1cc462a8a930e9a 0x126c2b4874f0b36) (w 0x148409b808f0966 0x76646a8cf0828f 0x33040ec81470eb9 0x1cc462a8a930e9a)) (q (w 0x166c32085690c42 0x23c259874f0936 0x197c3aa408f88ca 0x2de41d7408f811e) (w 0x10a410e4147953a 0x16c02a868883b3 0xf0e0bd8888843b 0x1d54372813b1825)))))) (q (q (q (q (q (w 0x4ee216843b087e 0x1b94069812d15a9 0x129c3a88701117e 0x155c27984fb0886) (w 0x106c09d841d0e9e 0x10b463c412d9136 0x4b6096875509a6 0x107c09680cd0eb9)) (q (w 0x2bc2096c41d1136 0x13bc38084d3085a 0x34cc3aa83fd1156 0x474398412d825a) (w 0x1d3c24d859b0b4e 0x288c2fd83ac8277 0x4b6096875a8833 0x11ea20ec63f14c1))) (q (q (w 0x1f6c3ea442986de 0x127e20f841b087f 0x32b2265c31b14e1 0x18a44e946278b56) (w 0x5043b0465f8656 0x1ab246ac701117e 0x252c45549d3932a 0x179468e812d1297)) (q (w 0x169c4e289d311de 0x4b421e894a93b7 0x252e2d388ef0bca 0x1d5a4f4c5211b49) (w 0x1cc46ba85970ad2 0x36540ad8a08945b 0x9044ed8755096a 0x186c2d38a2d045a)))) (q (q (q (w 0x1faa504c94b1136 0x1b945048151100e 0x252c1108a2d0482 0x186c2d389db0e96) (w 0x18f458c8d5682a3 0x2e629080b88fd7 0x14845fe494b89a6 0x2826070828a93b7)) (q (w 0x347a516c3190e91 0x13bc6c985eb09a2 0x28c6452885d1156 0x33251fc2431879) (w 0x3152066c5c70a76 0x4b42b04a418ad2 0x18f4530412d8aca 0x29161d58b0c8ac3))) (q (q (w 0x191412d80ef0545 0x1a41ce83ba9493 0x29560a8875a949f 0x22aa501c0091405) (w 0xd6a455c52f0a66 0x79c1a341f983f2 0x211e0f3884694b7 0x298e0a78b8f165e)) (q (w 0x19ec5e7821b1121 0xc645314a658c9a 0x157e0aa855e94c7 0x36c3448a010d85) (w 0x187453240d581aa 0x20de41b8c5894cf 0x83a531c0dd14c5 0x155450d4a718596))))) (q (q (q (q (w 0x15a44724a8386fa 0xa4202838891cb 0x19dc32a8cda8053 0x7b410744058bc6) (w 0x17d452841ed8582 0x20a4482420f8bf2 0x34454c82a69053 0x15ee32181970af6)) (q (w 0x1c32085c62d0215 0xe8c64549058152 0x15a45604a518c86 0x11bc4454a858c46) (w 0x295c65881e11117 0x1a4a543c64315fe 0xa4e129827b0526 0x188c12985a9150d))) (q (q (w 0x15a45288cf70dba 0x86c1534693950a 0x86e321819d0182 0x2a1e00689930759) (w 0x188c2b488950846 0x2a36237846d0012 0x94c160828f04f5 0x2a6657f800c851f)) (q (w 0x15dc2b984030712 0x190c04c897d04da 0x182400286230ad2 0x11bc04b846d08d2) (w 0xa3c546858a8133 0x15a432180910132 0x3bc54340918c46 0x22542c582a70846)))) (q (q (q (w 0x184c16686570012 0x190c2b482530122 0x100c54c40998c46 0x9c45f385770ae6) (w 0xa4c05f808d12fa 0xb1c32b82cd0132 0x190c0488613059e 0x24631182530ad2)) (q (w 0x15a40ce8ac103c1 0x32fa04cc0910c46 0x86c15181e104e2 0x2443118253011a) (w 0x9b632185690132 0x5f42b981f704fd 0x34540f0428f8c46 0x24404c826d051e))) (q (q (w 0x24612985690c86 0x5fc67b8be712ed 0x11c44c040998c46 0x16ac1f4827f03c2) (w 0x33dc2b983ad17ce 0x9b6311800302fe 0x36043308d210ae1 0x13410d88970b4e)) (q (w 0x190c52881a1112a 0x15a438e862304a6 0x1b5c1f587208527 0xb3e15580910526) (w 0x2f9c10d889704fd 0xb3c0bf8cf7124e 0x86e31182530ad2 0xa4c2d383650ae1))))))) (q (q (q (q (q (q (w 0x94c2b4821b0132 0x1e0210dc0910c46 0x1ed43e5829390b2 0x33ec468421b8436) (w 0x1c841b486df02fa 0xc240d089e50dae 0x190c17c8a570b1e 0xaa404c80910c46)) (q (w 0x26610d856904a6 0x3040d0826d06cd 0x15a4321858b0b12 0x3062e0809104a6) (w 0xb45f38a5106c9 0x15a40be828f0aee 0xb6048862304a6 0x2b0204cc0c10131))) (q (q (w 0x26c400540c18c46 0xb343098467172e 0x16141d6804d054e 0x3040f0862304a6) (w 0x190c04c856914ae 0x166c364421b8b86 0x684136c17f0d9e 0x15dc4818364851f)) (q (w 0xb3c5e2828e859f 0x24410d858f0342 0x190c04c85690c46 0xd9c0bf82ce8437) (w 0x15a42c585890342 0x190c04c80910c46 0x15c42d38692851f 0x264147821b06f6)))) (q (q (q (w 0x14fa04cc6230ad2 0xfb41f38a23190a 0xe7c1bd84b30d52 0x2442b48a5119ee) (w 0x5e4136421b8132 0x188c2b48091059e 0xeac645421b8436 0x170c003426d8c86)) (q (w 0x1b72147c365070a 0x15dc2b8817f0b4e 0xb40f088c9051e 0x190c2c78589033a) (w 0x86c048862304a6 0x6762b4809904da 0xe1400388c91af1 0xb41b3817f0aee))) (q (q (w 0x24431182530c86 0xe942b4826d0436 0x2792016c099033a 0x188c679830902fa) (w 0x67607889708133 0x94c46f89a912e9 0xa3e04e89328437 0xb3e39d80890e79)) (q (w 0x185c13287890f01 0xe1609c86f285f3 0xfae3108b970ae1 0x280a0f9c1f30815) (w 0x119c245848509da 0x13942788a788817 0x18841bd862688df 0xa5e0ac829688e3))))) (q (q (q (q (w 0x80a29fc0a917d1 0x16162d38cad17ae 0x2bb22c7c09d1695 0x18f44aa46278c42) (w 0xa240c7828a8d27 0x1b261568bdc831f 0x190c02382150345 0x8562c480d10856)) (q (w 0x203a367c6251079 0x13c452946d78666 0x1e2627d8b548e43 0x206a063c0c70e6d) (w 0x194c4744737896e 0x11ae2358986901f 0x127a3e7c4b50f9d 0xccc04c449f8a76))) (q (q (w 0x3a630d80e88133 0x27c20cfc63f033d 0x14ec21f481b83da 0x20f62ff8d80887f) (w 0x15e208ec5a70239 0x17ec2d145798c46 0xe36318838c8b47 0x31d2230c63508c1)) (q (w 0x18c435e489580be 0x2ce31880b28d7b 0x1e7c318c5950f85 0x23a62288a1891a3) (w 0x240e3b185950ed5 0xede04483b70edd 0x1f2a499c0b10eb5 0x288c3c0876f0fb2)))) (q (q (q (w 0x1f660448ac90716 0x1c543e58d2d05d9 0x223c15787d892ab 0x1b4404e80af04fa) (w 0x15f41da81a90b3a 0x33dc060829b005a 0x188c0bc8cd50ad2 0xa6e66a836d109e)) (q (w 0x7a42cec0890edd 0x6a414d8a2f0162 0x34ba14dc1d30afa 0x31da0f9c5a903e6) (w 0x22437c805d01be 0x1d6c22885e50486 0x2cc3c046d18112 0x15a4321845b0da2))) (q (q (w 0x224016829b0e8a 0x1b4604482928167 0x195c17481090eb1 0x1d6667187148213) (w 0x16a465886d10212 0x7843218aff0112 0x15a452b80b30b56 0x4264b2876e8167)) (q (w 0x422126c3770499 0x288a059c0b30112 0x34005800706ce 0x1b143b8410993ea) (w 0x4241cd8b01042a 0xa6c2b48451079e 0x8343ce42158166 0x1f2a1e7c5df0b16)))))) (q (q (q (q (q (w 0x9342fa83cf0b82 0x114404482150b52 0x856059829b0ad2 0x176a2efcced08ed) (w 0x134c27c85df0b82 0x4241bb85a903e6 0x854016864315fe 0x15a4228845b0c2a)) (q (w 0x272a0f9c0b30536 0x7cc3e582158ca6 0x1f2a059c0890166 0x165c3e141f38112) (w 0x7ce56d81f28537 0x183c12a80c103c1 0x2554311817904fe 0x30604e80ab1266))) (q (q (w 0x11dc2698d630ac5 0x165c3a28d2d0182 0x116c30a80890f86 0x14c433480b308a2) (w 0x158a0f9c59d03e6 0x16761a381290dee 0x16743be85970e69 0x8dc0f5857506da)) (q (w 0x219c2d58ae30442 0x1e0449b875883d7 0x5c35b459d8112 0x40c06c80e307f2) (w 0x5045ef847708f2 0x16722efc45b0156 0x1f0c2cb874510b2 0x7cc05980890f96)))) (q (q (q (w 0x19ec18881ea8d6f 0x18fc40786530a62 0x116c30a81f30d6e 0x33120f5c0b308a2) (w 0x171c65883771986 0x2fba0f9c63f080a 0x7040dc86b790ce 0x34bc4778cc319b6)) (q (w 0x7cc29b8cb106ee 0x11820f9c4510c7e 0x2eac49944618a46 0x14a41c94523813a) (w 0x177c230852309c2 0x150c0f987cb0b3a 0xed422d86150c5a 0x1f0c2cb874503d6))) (q (q (w 0x1dba0f5c0890166 0x2240f581f39902 0x34b406083b68727 0x1d140f583930f96) (w 0x2cc04487c30b2e 0x16ac11b8ae28167 0x7ae4c48a188183 0x8fc4b585b91849)) (q (w 0x22ec106858a8727 0x422106c63b0c0e 0x85445c84410896 0x19ea084c6690b82) (w 0x7440d387f9052a 0x9432985310396 0x112c1c48003000e 0x330c0ba85e50882))))) (q (q (q (q (w 0x42455d82370b56 0x17042d1410983ae 0x224248886711a2 0xa5623980b30212) (w 0x10640598ab71205 0x2cc248850f0a6e 0x367445d43b7852a 0x11862e08b030cfa)) (q (w 0x2cd2270c4410855 0x176c2f185a90372 0x4b445f88268a47 0x156c274816702f2) (w 0xe245b485770aae 0x1384291844b0016 0xb2c33b85f50c02 0x22ec001804f008e))) (q (q (w 0x11cc10981a703c2 0xbe2023c67d0fb6 0x4b6124808909d2 0x59c0bc88150935) (w 0x194c33b8d3909c3 0x1104225800b0712 0xa5423089031576 0x11cc0598109076e)) (q (w 0x13842bb45238006 0x16a42fa86010712 0xc29185db080a 0xa5423089031576) (w 0x11cc0598109076e 0x32d42ca8840880b 0x864120807c89c3 0x1f6220842b0bc6)))) (q (q (q (w 0xbe6124808905f1 0xfb417c812d078d 0x59c0bc817b0936 0x2cc27089031576) (w 0x29c437b8b68825b 0x15dc1b683890b9a 0x19dc2fa8601025a 0x248403e84e10ca6)) (q (w 0xcc402384050762 0x1854248867d0fb6 0x11844818abb08b6 0xa542398109076e) (w 0x165438840478166 0x1e143c0407d8e12 0x27dc5b4412d8112 0x9fc04e8be70c1a))) (q (q (w 0x1854096849b0c46 0x138414a890308b6 0xcc41db84610b8e 0x78416482c10596) (w 0x11cc08480470b92 0x4b424d42c18166 0x2aec19882c102f2 0xedc23082951206)) (q (w 0x4b605984730212 0x1324160c4bb0ab9 0xb2605984730922 0x13a441380b500f9) (w 0x15c42ea82c916d2 0x5e40bd849b0712 0xa544818abb02ce 0x118402385c709c2))))))))) (q (q (q (q (q (q (q (q (w 0x266c30186010bea 0xedc2398109025a 0xc54a42c98166 0x15cc1c480250bae) (w 0x17d430082c91a72 0x2aec14a812d1336 0x11cc08483b708c2 0x9602385c90166)) (q (w 0x9422584910581 0x11e0598473076e 0x5e424d80b5104d 0x100403e857502ce) (w 0x942d4804709f2 0xedc2308abb1206 0x2cc2398109052a 0x33540bc8d22804b))) (q (q (w 0x1dba023c5690c46 0x7a2096c08903a6 0x3ac0c741d38352 0x2dc05286870d46) (w 0x18b4096824903a6 0x1d6c0d480310afa 0x2cc0448473008e 0x166c3ba40318006)) (q (w 0x166c3a240478e6a 0xb43a740a58f3e 0xc405240b78ec6 0x1f2a018c0890166) (w 0x1bb43b7802512ca 0x15a40598491014a 0x2cc46880890062 0xddc11740258112)))) (q (q (q (w 0xc63e78095099e 0xa7a096c43311ed 0x15da0e9c2a919e6 0xaec144429586fe) (w 0x26744ae42bd857a 0x2d72160c61b0b4e 0xf141e742c9817a 0x19042c4817f02f2)) (q (w 0x188c6568ac50ad2 0x16405780fe85f3 0x22400087a680b3 0xec60aa8d1686ef) (w 0x1c7c3e243b789f6 0x1e2442e853505aa 0x1df21e3c0890f62 0x1e220b2c3c702ca))) (q (q (w 0x1ec40b28cb50a66 0x14bc3c441658112 0x59604487b102ca 0x5943d384b1076d) (w 0xedc00087b0876f 0x1ec20b2c1650f4e 0x111c1d7437786ee 0xf7c2ae8b47094a)) (q (w 0x26aa1d7c6090bfe 0xb5417e877d0272 0x1bd429a87c510ba 0x15721dbc37702ca) (w 0xede27d83b70896 0x129c3be80d31a55 0x15743cd810d02ae 0x32d42998a6b17ea))))) (q (q (q (q (w 0x1bd427d8803076e 0xb120b2c37702ca 0x13ec5b987570162 0xddc0b284b10f4e) (w 0xb1666081e082cb 0x2e621dbc11110ca 0x96416243c781e2 0x9641db42c58c1e)) (q (w 0x13ac27043b78542 0x177420f894109fa 0x2aec11f85a716a6 0x1d14000873a880b) (w 0x10ae3038c66883f 0x1c6a219c05d0df1 0x722230c46709ca 0xabc0bc8bb3104a))) (q (q (w 0x13860a686f88977 0x25fa291c5830fd9 0x1364344879f18ae 0x38c02883c1002e) (w 0x3f4081847701b2 0x12e422d884f06da 0x18b430a849108e6 0x288206cc0250f7a)) (q (w 0x153401e840f09aa 0x124c617854f0fa2 0x2bc01287bd08b6 0x2b241de83ee807b) (w 0x116c4478c290202 0x145c28884c10c5a 0x36405780a3007a 0x185401287bd08b6)))) (q (q (q (w 0x943de81370c5a 0x28e0bd81d0807b 0x36622a84330205 0x1ef451186b50f95) (w 0x12dc1e5876f0f6a 0x2fc5b0802d133e 0x2c7c03686dd0302 0x2941bd84e308e2)) (q (w 0x38e3a285970f86 0x189c31d85a10f95 0x1dbc36e84c704ae 0xb467b8a7d1332) (w 0x119c1c5837b0ad2 0x13b42958714877b 0x1d6c0c0802b1566 0x1ed46588467077a))) (q (q (w 0x1d0c1ea84b30736 0x93427180e307b6 0x188458f837b08e2 0x165c3e1859b08e6) (w 0x38e3a280a508aa 0x27a43c082431639 0xdb440c87150cfe 0x2f8c1cf845507aa)) (q (w 0x15a451587cb012a 0xc43de89b30b72 0x2444998950877b 0x19c0368a7f0dba) (w 0xc43de83bd00a2 0xf43da839f0c82 0x15a405280e30f56 0x2463a285970f86)))))) (q (q (q (q (q (w 0x13b438a80a901b1 0xac0bf8ab30eb6 0x10f46588467163e 0xf43d58621049a) (w 0xb429e876e81b3 0x1ef40a680d90302 0x1be42388b1f08a2 0x1f0c01e87ab0122)) (q (w 0x36605287450b2e 0x96432b84670c4d 0x295c57f81e11962 0x93423885690c86) (w 0x14f437c40e38c42 0x1eac071876f0122 0x1d142cb87c3007a 0x2dbc65843bd814a))) (q (q (w 0xef43de8461096e 0x18841bd824d01b2 0x1f0c052803d0f56 0x91a06cc7450b2e) (w 0xe7c2b48a1b01c6 0x27b43b740e38c82 0x28ac3e589b30b72 0x1ed401887bd0ad2)) (q (w 0x1d142cb87c301b2 0x24cc6ac4247814a 0x38c3d58247005a 0x3643da80310f7a) (w 0x165c3e180910df2 0x11ea048c745014a 0x94c43f40a58f82 0x38e19587e281b3)))) (q (q (q (w 0x121a123c38f0cc5 0x25e456743838706 0x8ce11e8232871f 0x222211ec9610d5d) (w 0xef63068b0f0046 0x1d6a1e0c42f0a9d 0x188456243cb80a6 0x184c30d875a87df)) (q (w 0x3bc12d82a7059a 0x5d43a681e108da 0x17f4162440f82f6 0x103c101875a858b) (w 0x65c2b48a411a2a 0x103e1e587530c86 0x186c074858504d5 0x1d4c047875b02a2))) (q (q (w 0x229a1e5c40f0796 0x1d3a207c1e11176 0x10ce398859b14aa 0x1d4422dc08f1449) (w 0x17ac668870088e3 0x16bc5188d330622 0x75c3ad80cd0b6e 0x124e01481fa83af)) (q (w 0x23520ebc1d7198d 0x13ec20688bf0852 0x1d3c30a84d31a66 0xb543ad826b02a2) (w 0x75e0eb875d0e3e 0x17a40f386490b79 0x201c38f866f064a 0xfcc18f862b026a))))) (q (q (q (q (w 0x143c29a88ab0eba 0x75e1e5875703ae 0x40c08080db18b5 0x275c1ee86c3043a) (w 0xf76500812d13b2 0x1d5452a874f027a 0x226c01e41d783ae 0x75e23881d70ea6)) (q (w 0x37c23180131875 0x4e28d81370cc6 0xeee22a80710775 0x1d3c1eec13707b9) (w 0x1d443ad842982a2 0x11c65148753011e 0x12e636b82c50541 0x262a051c06f0145))) (q (q (w 0x9404b8751096e 0x164c025875301ea 0x28c25c829f1426 0x33cc1ad81dd058a) (w 0x8fc156849b0182 0x75c3a5801f126e 0xf2c3ab85970e62 0x25c3228a24812f)) (q (w 0x1a3204bc4710eaa 0x10a43a841d7862e 0x1d545148753011e 0x32043a943cb8eb6) (w 0x3a6074826a8853 0x69a238c0971459 0x5d40e481d10086 0x52c37244b9846e)))) (q (q (q (w 0x1d24110824110be 0x10ce3a58433012e 0x4ea260ca550935 0x226c04784330e56) (w 0x4ee3ad83cb02a2 0x11c42f182210fe1 0x1d7410a85c11416 0xf2c3a584c10276)) (q (w 0x158406081088277 0x943a985350276 0x235c39883cb0ea2 0x4ec3ae845b0ea2) (w 0x54604784288183 0x10a2219c44b1559 0x1cc411f84331156 0x4ec52a874f0b36))) (q (q (w 0x30404b87490796 0x23c08e875a8853 0x1cc411f8433144a 0x4ec3a7849b0b36) (w 0x2bec3a9408f8796 0xf2c214808f1452 0xdc40c686d2811f 0x14b4293847506de)) (q (w 0x19bc33682090be6 0x1f843428251139a 0x1d2406e832b0c5e 0x23c26980c1012e) (w 0xd543a88a550e9e 0x4ee0708cf8811f 0x5440474355814a 0x23e04b87490182))))))) (q (q (q (q (q (q (w 0x11e204bc4f50abd 0x79c41940c19126 0x21a41928c2f0a9e 0xd1c4d589e9040a) (w 0x310a0a8c31f027a 0x7b42f041e7938a 0x14dc2e384410cfa 0x257427384f714b2)) (q (w 0x8163268b450b4e 0x1ac2192cc6f0f61 0x288c2fd8a2712d6 0x1e721b7c5c11312) (w 0xdc631d85c10ad2 0xc921e5c309011d 0xc963b3873d06e2 0xbf4214c9050b19))) (q (q (w 0x10ce00f876705aa 0x161418887190f61 0x79c1358ae106be 0x1d9c30d85a7138a) (w 0x116e39e8433003e 0x7aa238cbdb0f61 0x2ecc04741eb88a2 0x126e2288cfe88eb)) (q (w 0x130627384f714b1 0x10cc271c2f7011d 0x14c429b8a588867 0x10c4d386dc8a23) (w 0x209406384bb03a2 0xabc00081791766 0x23143678a388a2f 0x14a615786250612)))) (q (q (q (w 0x277a05fc0bf1471 0x18da295c061026e 0x4ac4ef453d81ae 0x11ac4c2800a8aaf) (w 0x157e258895a8ab7 0x8e6179823906bd 0x242a2c1c4db0f55 0x202c52088cb107a)) (q (w 0x18842b4864311ca 0x16763c087771526 0x168e31084a913e5 0xf5a2cec4730b39) (w 0x2bbc36d45b79506 0x1eaa2dec62511a6 0x1fd22e6c7b5007a 0x9840db45d58186))) (q (q (w 0x98610981a6836f 0x35222ebc8291391 0xa2c14482bd040e 0x18f429c8b908513) (w 0x177e278882a857b 0x23ea2fac12b13a9 0xf422fec4f106ea 0x38443e462b873a)) (q (w 0x117c22e801707ea 0x23b407e85510206 0x136c05588e71032 0x32f425d445d8286) (w 0xaa404744bb98a6 0x13c02183d28c6f 0x195e1cf8a808c93 0x28e156823f0145))))) (q (q (q (q (w 0x2b3a331c535198d 0xb0e0ee830d0586 0x2b8a186c7070d15 0x174c2f1467f86ae) (w 0x142a343c4510262 0x172e2998a6b0b96 0x174c43b83df07d2 0xccc1a581f70bc2)) (q (w 0x1914228801f19e6 0x8c41ab88788697 0xd5c33f836086af 0xd2e45a86450696) (w 0x24c433e860b071d 0xd5e32283350a6a 0x5fc3c880211749 0xc341a581f70586))) (q (q (w 0xd5c45a8645003e 0x12d405184510cae 0xccc53b868682ff 0x28c1ab817f065e) (w 0x5fe22884b50cae 0x174c00384070bc1 0xd4425687130ace 0x19141488333069e)) (q (w 0x7de22884b50cae 0x114425a86570d0d 0x159c27c80068523 0xb0e0ab893d1276) (w 0x1c2a186c40715c5 0x34c0478af306ba 0x1c38984e50697 0x12d41618645061a)))) (q (q (q (w 0x14fa186c12908a2 0x23bc003434f80ba 0xd7c1868afb0a5e 0x114425a82c303ba) (w 0x7dc154801f0522 0xe642e541dd82fe 0x1eaa0fbc3df07d2 0xde4278805118ee)) (q (w 0x14bc06984a3000e 0x2b742b28567082e 0xc0ee835914ee 0xaa404786570146) (w 0x12d416181f702fe 0x77600f864508a2 0xa4604788bf188d 0x1fba186c05d0ddd))) (q (q (w 0x182409487210696 0x203c4988aeb000e 0xb0c0fb81dd0a6a 0x12d4322817f0552) (w 0x271a0bfc451003e 0x5fc2e641dd8476 0x5cc37742c3803e 0xd2e01280df0e76)) (q (w 0x1cf43868b590de1 0xd5e0ac834b0f46 0x31742a085910765 0xb0c25b872109e2) (w 0xc22883df07c6 0x2c1c00342c382fe 0x2e521aec335101e 0x1c27284870042)))))) (q (q (q (q (q (w 0x32121bcc37d096e 0xd6456f438f8736 0x159449385e306a6 0xc2288aa50846) (w 0xdf41bc838f0146 0x114425b8a81096e 0x4a40ab835686f3 0xdf605888c286af)) (q (w 0x1b404281d912d5 0xc22881590486 0x1edc01287ac810b 0xe4e1c9834a871f) (w 0x174203c7fd011d 0x1e8c1ab873d12de 0x2141c986f10266 0xd741bc80a3071e))) (q (q (w 0x2e22042c17f0586 0x9438540a386da 0x7c2e6417f8e1a 0x29640128bb08587) (w 0xf4c028839686af 0x34007836506ce 0x12dc60884510016 0x10841bd856c86bb)) (q (w 0xde625b84510aca 0x1b8406f81730dfd 0x10c020829c8727 0x237c1f38cf30dfa) (w 0xaa412986251476 0x1e1c0474397896e 0x4a41c989e7072e 0x2eea1c9cc1102b2)))) (q (q (q (w 0x8fc4b58d6506f6 0x12dc2288393072f 0xb0c1ae837906ba 0xe5a1aec2c308c2) (w 0x1ec21bcc4b708a2 0x1cf45c285970736 0x296425b845106f2 0x214161835d08c2)) (q (w 0x15541b383d086bb 0xf421bcc0f101de 0x2774005800d06ca 0x12d409883790e26) (w 0x1c4c4ee43798c8a 0x191425a80ef125e 0xd7422883788727 0xd642f0435d810a))) (q (q (w 0x174c20084030ace 0x2e64150819b0c92 0x207c32283df08a2 0x12d452e861101e2) (w 0x29dc2d88a908337 0xcbe1978cf30666 0x1144078881f0336 0xf7c197419b87be)) (q (w 0x2b745588916865f 0x1fbc1978b99125e 0x3bc228846d096a 0x15f40cd83e104b6) (w 0x1fbc19782a1055a 0xf8412d80ef08da 0x12d4228857d0336 0x7c3e1419b8c8a))))) (q (q (q (q (w 0xd940218b98865f 0x1f3c534892f0c22 0x33cc197839f1026 0xcbe25a845103ba) (w 0xcbc07880ef07c1 0x12dc2ef419b8336 0x1ec401287a6865f 0x15044d680f4872f)) (q (w 0x1c84197808d0b26 0x3d61f183df1822 0x1bc21e9ca0f011d 0x5ce1a5873d02e6) (w 0x5ce0b9824311dd 0x11440b9823f1559 0x174a07ac0f501a6 0x1b5c4b581dd023e))) (q (q (w 0xf7c156823f10c2 0x69410b88f0823f 0x47c2c88c950e6e 0x324501825b08d2) (w 0xcbc2a083351232 0x3d41618c110e42 0xd741ef83e30336 0x7c3cf4085810a)) (q (w 0x2af43d040f5810a 0x16bc17d8a74823f 0x1e8409b85210f3e 0x1e620b9ccf3066a) (w 0x1db441a419b8172 0x66e0cd87a10c7e 0xbf44ca82e10e11 0x185c39c826b05aa)))) (q (q (q (w 0x8fc0fc89be8587 0x34c01a82c3055a 0x5cc09b80fd0206 0x7e617b826a82e7) (w 0x1c24161c5a71151 0x5cc05880a90f2a 0x66c26981f9011e 0x5ce07a879f0f32)) (q (w 0x1ed42e685170121 0x14a447687aa8337 0x191412988390d92 0x50c04882a90336) (w 0x2b945088a3685c3 0x1c5412982a90132 0x23c0cd8a6d05c2 0xb8607a87bd0cd2))) (q (q (w 0xd6c44f898915b9 0x57422a85e28697 0x29dc17a82a9126a 0x367c184821705ce) (w 0xc2467989490322 0xb9e17982530552 0xaa4173894f0f95 0x12ec6cf42e784a6)) (q (w 0xd2c4a74309805a 0xb9c1848335135a 0xaa40b980f505c2 0x1ab2154c08f04a6) (w 0x5cc04782a905ee 0xb8622a815c8553 0xb9e0b9833313a5 0x1c2a17bc8b70f5d)))))))) (q (q (q (q (q (q (q (w 0x5ca184c6ef0a7e 0xc3416743338d5a 0xc2600080890612 0x1cf4378834f0e19) (w 0xa4413143098612 0x3264275816704be 0x3bc1b5837f000e 0x11541538309078e)) (q (w 0x2ccc2f286010c1e 0x23bc68e830718c2 0x97c0b9861b0b4e 0xbec16a82e70552) (w 0xccc4ca823105fa 0x644669815c81df 0x265407782ad137e 0x5cc07a833305fa))) (q (q (w 0x88c66781b481df 0x5ce445800c82bb 0x159a0dac5cf081d 0x2243864291889a) (w 0x14c3cb42e78e16 0xe9406840538f3e 0x64c68a42fb8b86 0xc2627d8a14860f)) (q (w 0x1b7a186c0dd1129 0xe0a036c06d00ce 0x29ea083c007020e 0x2ddc45180d30306) (w 0x247c65c891a8667 0xd3e233887a8697 0xa421aec5010e19 0x2243bc429182aa)))) (q (q (q (w 0x2c178437f8eee 0x119c327862685e3 0xf8e09b88e28707 0x228a201c8eb0201) (w 0x9740b944178d4e 0x75e18981d682e7 0x1cd212ec52f14f1 0x4dc09a873f003e)) (q (w 0x145e41188428977 0x29e217ac2f5011d 0x2e5c24245298a72 0x1f5421188908a83) (w 0x145a2b6c63d0a76 0x18f4232856d0eda 0x15b632680010e7a 0x1cea2e5c7470e8a))) (q (q (w 0x273a2e5c5cb08ba 0x107c39e45df96fe 0x145232bc45d0c93 0x87440486c309a6) (w 0x2f44080809f011e 0x1d1406e8a0101fa 0x12cc39c81431622 0x172c22e873b0cae)) (q (w 0x33453c409f8e8e 0x2024428821d8a06 0x2c9a28acad1059e 0x29e46ab85cb8622) (w 0xb3c31e850309de 0x2b443178515011e 0x16b42948a608a2b 0x14542f580cd0b5e))))) (q (q (q (q (w 0x2b44167863d05fa 0x195e2d585608a2b 0x21e0a98243010d 0x27c37f85150e89) (w 0x67c55d409f8e8e 0x16b429482ce8487 0x19343b685eb0a2e 0x134c31f82bf1942)) (q (w 0x153215fc7330e8a 0x1d14650850f0976 0x3f215fc2bf0e66 0x27c15f44bb96fe) (w 0x14dc237409f8e8e 0x14562b28567057f 0x145e39e80df1129 0x32941b8821306dd))) (q (q (w 0x1cfc2588abb0486 0x1592121c747013e 0x115c0ac89a1057e 0xafe3a3809f0e7e) (w 0x90c15f85170dc5 0x34c44a436f8e72 0xafc371836f0d26 0x1d1c04f873f0486)) (q (w 0x283c20342438e72 0x17c099830d0e66 0x9439e85350e72 0x1cfc12187470e76) (w 0x7bc2f242bf813e 0x115c2b0823b066a 0x1cec012873d0a6a 0x27c39f81590486)))) (q (q (q (w 0xacc1b041ef8e8e 0x63411e42398472 0x32943a0418b8316 0x93c23b818b0306) (w 0xc444e682850be6 0x1ccc31780dd0472 0x56457e84d303de 0x78c30a82bf0dc6)) (q (w 0x1cf429a85610476 0x90c3a3873b004a 0x14520c5c09f0e7e 0x2d4439e418d896e) (w 0x11440c6873b004a 0x3d42ef8732831b 0x6340ab8129076a 0x27c39f87470316))) (q (q (w 0x2bec0fb846e83c7 0x23a0f7c5350c7a 0x1fa44e781f512be 0xd4c1a683510bc2) (w 0x2c1c2e383110662 0x29e20fbc12908a2 0x11bc60685310bfa 0x15b40f7873d03ee)) (q (w 0x3740f1873b096e 0x1ccc0c6812902ae 0x1cfc0c583b501ea 0x107a04fc747013e) (w 0x1d12059c73d0166 0x114425a85671ab6 0xee43a2418b8166 0x1ccc06e84bb0e76)))))) (q (q (q (q (q (w 0x62c0948157010a 0x63412e8c0c831b 0x37425d873b08de 0x1ccc0c5812902ae) (w 0x1cea042c0b3010a 0x34c09484bb1322 0x21449d8157095a 0x1b1a042c0b3096a)) (q (w 0x1cfa059c73b09a6 0x2cc04f80850172 0xb3c3a240b38c92 0x2dd43a0418b88e6) (w 0xa1c0c185b90b02 0x3bc399832b13da 0x1484059818b0e8a 0x27c042873f076a))) (q (q (w 0x2ce04a8aba810b 0x546314852102a1 0x3345338a8b0a51 0x1ea4047418b8c7a) (w 0x316062808e831b 0x19e20f1c44b10dd 0x51a0f7c5c916be 0x23a0a3c3e90a72)) (q (w 0x188425441f784ae 0x8f600a81028473 0x90e0a080a90561 0x93e0e58271039d) (w 0x23a0b8c171011d 0x9ec047425784fa 0x9c6179808e84bb 0x23a13dc27f011d)))) (q (q (q (w 0x97c064427784ee 0x33e12f80ce8193 0x23a13ec61f011d 0x188c047427f8c4a) (w 0xabe157808e850f 0x23a0bbc177011d 0x94c04742ab8556 0x95612a808e84a7)) (q (w 0x23a159c2ef011d 0x5f4047417982f2 0xade12f82b682fb 0xc2a0c0c25f0301) (w 0x9cc04742bf84be 0xbbe181808e84e7 0x23a179c301011d 0xbb40474301919e))) (q (q (w 0xc0e4a9808e85db 0x23a185c3f1011d 0x25ec047430d912e 0xd4e4b3808e869b) (w 0x23a1b7c9f9011d 0x279404743b9943a 0xfc63fb808e87d3 0x23a203c809011d)) (q (w 0x26940474477942e 0x12ee49a808e8953 0x2c3a28ac845011d 0x2eac047451784be) (w 0x159e5d2808e8a53 0x23a2b6cb73011d 0x130c047458198a6 0x177e4a2808e8987))))) (q (q (q (q (w 0x23a2fec83f011d 0x20ec047461f9a4a 0x189638e808e8c47 0x23a324ccf7011d) (w 0x2934047427984f2 0xce12f80328cff 0x23a282c505011d 0x51404745798af2)) (q (w 0x1a1e553808e828b 0x23a063c0c7011d 0x97c2c9468b918a 0x46612f81188b27) (w 0x23a346c969011d 0x26640474435886a 0x26604c808e8d27 0x102a10dc21b011d))) (q (q (w 0x97c501440b84be 0xbae175808e8d47 0x23a016c02d011d 0x97c07441d383a6) (w 0xbe617c808e81d3 0xef206cc0d9011d 0x16f404743bd84be 0x66e0cd808e8b7b)) (q (w 0x23a05fc0bf011d 0x97c4d741f983f2 0x14e12f80528d63 0x23a12fca85011d) (w 0x93c047434b8696 0x5c00a88da811f 0x4ac05587fa802b 0x93e1b887b0802f)))) (q (q (q (w 0x5fc00f80170f45 0x2ac1aa437189f6 0x15a414a40ab8c2a 0x7c595886c852b) (w 0x8fc198835e86ab 0xe3c219845b111a 0xdc400f8c1d06aa 0x5fa0fcc37103f2)) (q (w 0x7c0fc8157002e 0x1d9a00bc5cd0f46 0x165c3d841f981ba 0x14fa1b8c98906ab) (w 0xab445e405f80be 0x16542cd87b10e7a 0x1a2a35ac0f5076a 0x9fc4b58881042e))) (q (q (w 0x2f443cb8051013a 0x8fc09f810101fa 0x55c378870d01ba 0x1d9c00b812902b2) (w 0x10cc3da413f8d6a 0x8fc09f83630867 0x4fc2e582ae827f 0x1a2e35a8c1d0ece)) (q (w 0x8fc345843306bd 0x24143fd44338e7a 0x10cc345c12902ae 0x1ad439e813f055e) (w 0x1a2c22d87b4827f 0x4fc0d486b5183a 0xa2c091859e8867 0xfec2ba428b8492))))))) (q (q (q (w 0x366a1fdc5a90bca 0xc8c145445b815a 0x5ae0b581691142 0xb5417e890504cd) (w 0x195412a86128517 0x167e25a8a688647 0x12c423286210a81 0x45608a8d888a83)) (q (w 0x3ca2a4c1490a91 0x27742554613811a 0x12d42ad80f30e26 0x12b4046899e8957) (w 0x1b1c27884e5001a 0x3cc02083d88d17 0xe6425684510d16 0x119407d8645096a))) (q (w 0x1b1c27284f1045e 0x1a2e64087a2845f 0x19da35ac4e30d59 0x19de31e86530a72) (w 0x100430588f304f5 0x9ac4ae86ad0582 0x160c28709c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980287575),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(9,4353895525489427800140),(10,4280027460207342854149),(11,1013427578131193942),(15,139103321989303),(18,15100207189),(19,1013428127551529120),(20,116561655931021),(22,15503646772),(24,127008694264009),(25,139103723774005),(28,1062963875161890992),(30,16912146517),(35,109964049055808),(41,1040449175089119285),(43,222853690697250034376627003398),(44,46731995824133),(47,40135731421201),(49,126457260539968),(54,9371851293243634425982),(62,126457260245020),(66,110513871978536),(67,7674768878700193783944),(68,16979255381),(71,6494015113552253222964),(72,2064552),(73,139103456428220),(74,15503909071),(75,68010268680586249578455185),(76,106115691372596),(77,139649050722388),(79,106114147401768),(81,15838257189),(82,35062243352582662803062790),(83,1130538762374013126),(85,3394583758416736870429),(89,118211393159336),(91,1040441469917642804),(92,8523620444),(93,4685909891720541642772),(95,1135024214086041652),(96,287227781665909421101667106820),(98,117108525670452),(99,117110337478708),(100,702643465285042229),(101,35061247111295346065686534),(102,140204712845519),(103,954845044417790005),(104,130857387475110),(106,29319771881901731208159236),(108,7932928714642998607924),(113,572022030170775574),(116,1139537714083070005),(118,423386197420032007),(119,139101174423624),(122,123708011634760),(124,116561655005225),(125,9076811512392852299977),(131,65894427121817113412665477),(132,1148541614266319021),(133,17047404663),(134,8486484173537817460935),(135,66498963579883003948712076),(136,1022421581367271574),(138,3431387165223612030993),(140,5111711971772292256281481385705525),(141,38387158331941710465400836),(142,9335092949372880093353),(143,76774168680054334345707549),(144,16949421671890264452108659426204991492),(145,4686004449718382747689),(147,4990044759106894469259077324824638),(150,436895898267099168),(152,1013428127551529143),(157,40135865565191),(159,1013427576855248936),(162,1139531663682142260),(163,77078097834465200302645448),(168,8523620417),(174,14905541204447678767136),(176,1139534415213011092),(177,10804977684),(178,1139537164662710374),(181,38387748452092991066390565),(183,722992044189746352640122585092),(184,95119098552372),(185,74357940935334443680751763),(187,92919806599220),(188,11342749748),(190,11611185204),(191,1013427578130890780),(192,774711505958502453),(196,69825901027369),(197,77078356043844036737695784),(198,1013428127953821748),(199,727944410174865749708068012038),(205,138552827977780),(206,8523364137141049639047),(207,140203236270263),(213,292188910518474554870438731817),(214,8523265057949247438998),(218,77078024051996352979591340),(219,18438074320190232779202568),(233,74356059173768746019110964),(234,2361457992901016780828),(235,1751935993403334700),(236,16040190086),(237,124809201172684),(238,112713432309933),(239,8523358256),(240,12483674284),(241,1139534415682797773),(243,139103322054849),(244,3763527634444456624148),(245,1148544913673625793),(246,12819341489),(247,9408965512754483560623),(248,391848905266233373),(249,138550679953495),(251,12013690932),(252,117659958689815),(257,16980435108),(258,1148557008301637718),(262,9408970011955728621740),(263,140204176105638),(266,140203236532443),(269,609140250887782074881311670324),(270,631425892748077349001017663528),(273,571992889958408224),(275,35738154803217),(279,123709488275657),(281,12483698833),(284,1040451374985887949),(286,20343112761349),(289,35737685041181),(290,1139534415213011077),(291,56631359103049),(294,134155922415817),(295,77076917026646958543781974),(296,64875347238931),(297,12282388532),(298,12550823988),(299,9002839868169239298100),(302,9002857885867223187508),(303,15503564852),(304,1035932929870848134),(305,32988905898004),(309,16980345020),(310,1040455773166428295),(311,270245116848013317),(312,106115557072948),(313,103914923008052),(314,30240126844950),(315,846777896022474804),(316,1139546508364161076),(317,9002857882567748780084),(318,16980549684),(319,16443416628),(320,626468994877572400713565511733),(322,34088551759894),(323,2007092),(324,292173194335214081405333241878),(325,626462344531046258318709792818),(326,6715317457704702353462),(327,10134659137),(328,8302025743848334139537),(329,138551351042135),(330,1099005316161634437),(331,8302007728900203356305),(332,628950012817067022547109953668),(333,16913317929),(334,855785096552431766),(338,46732801212438),(340,106115153592372),(341,101717107875892),(343,106115288604724),(344,292763115857379348),(345,139100906020916),(347,105565532782645),(350,1148538315999994006),(351,1135012671898484789),(352,1139527266910634036),(353,139102516682909),(354,100617327853737),(356,9003002018649833971859),(359,1139528367697362984),(360,35738154770449),(361,75318694166548),(367,1819489987679600669),(368,1008921228986294428),(370,2250764014361342476316),(371,1139528367697264668),(372,106115557081245),(373,959367887646138420),(374,103915527053364),(375,139100905775156),(376,981900731069595794),(377,139100905906228),(378,106115556941876),(379,139103255052384),(380,71939794170722952454520884),(381,127008023109798),(383,5152358504997523792227912499404993),(384,9002857885867558862900),(385,846777894210412596),(386,1148557005885464733),(387,1108012517094187177),(388,9335065929974407209105),(389,1139511872674177076),(390,139100905914420),(391,9002984003701568995476),(394,1148557006959206557),(398,1819524072808636460),(401,77078097897519442973646900),(402,77076917026646958543650878),(407,1013427027905683604),(408,140200686117036),(409,571995401465826033167269027893),(413,1139529467276370068),(414,77078356160941473930887350),(417,2352920464969264920647486115299334),(421,9408708773485762191412),(422,9076626847213594787892),(423,9002997515050206601364),(425,1022420481855488052),(426,126458199195689),(427,8302016735550037934284),(430,9335047914476721061916),(434,108311694327940),(435,109411205955716),(436,116008275722372),(437,124804368744580),(439,9076667383459068690484),(440,9408803354026879664169),(443,139103657705574),(444,68010010390135472353894532),(446,50583239565348),(447,1139528367697559616),(449,9335160513813657854130),(450,1008885487811174433),(452,954875284611965060),(454,8523220012053610373207),(455,1144038014773264510),(456,140204712902852),(457,8302003219252859297939),(458,56631157776391),(459,1035951623716372582),(467,8523409190731657134287),(468,8302034753247149416649),(470,963883583378350214),(471,621515421257923492424256774349),(472,1013430876934217873),(473,1035945575865442438),(475,74357940773192761058074774),(476,1139516820879081524),(477,959377234837446801),(478,64383085325809397500289077),(480,436900846203641888),(481,1017930627264356485),(482,954878033323925636),(483,7932955736241568268423),(485,106115557081140),(486,74355690162291986120744989),(487,609138439122577824249869156520),(489,1148539963723669556),(494,6510256201),(496,112709740839044),(497,53332018651189),(498,9371846778641910595604),(499,113809252466820),(500,9002880406064718970932),(501,1062973771504853198),(502,120406322233476),(503,129757875970212),(504,7969952822025367101492),(509,13758759076),(511,1013428127551528980),(513,7822320286348798590998),(514,1139537163857756353),(515,1148557007965921332),(516,30829932870091758138081284),(517,73752555643291295095513141),(519,631423173033954123608812273836),(522,436900846203305999),(523,21103563399814848513595591741522903046),(524,1148544912935469256),(526,1148539963723669676),(527,92364815892520),(530,1130522268155822230),(532,7895909072372584865845),(533,9261373541367915528231),(537,1013427576855248949),(538,972894630654926900),(539,53332622778385),(540,3320778767723590647824),(543,9408911453064871403718),(546,1071986467579232401),(557,522446697188892677),(558,53332018651165),(560,123709756711113),(561,64877494984723),(565,9076811514592278274183),(567,8302030245798761267240),(568,9408979005958091751510),(570,106115422822452),(571,106115556081692),(573,50583239688212),(575,1013428677710028960),(579,990910679573102740),(582,9335043411976606220476),(583,9261364524272049627284),(585,584371778990724007074964283556),(586,51682885550102),(587,134155586904269),(588,1139531116745236676),(589,569520428118585570021531459753),(591,1148536666665394383),(592,127006882062502),(595,999917878962077846),(596,9408979023550479794228),(597,609134509338806237921977745554),(598,1013428127551529110),(599,1148538315932745878),(604,8486331036305066401961),(605,1148524020200898612),(608,9335065932723589333078),(609,1139516819939524660),(613,572024230267854903),(614,100065692762245),(615,1040455223679312073),(616,9039904516195933970589),(619,8375677594009993519254),(622,972891882211803271),(623,626468994877572400713564594212),(624,138548129570849),(625,139101174472756),(642,1148557007429115956),(643,1135030266232471708),(646,436900846606229533),(648,9408852910117939150934),(649,1783495277937418316),(650,1139548159443738676),(651,950367284790067253),(657,38387195225429858958237718),(658,7919591511),(660,100616656551988),(661,53331213344809),(670,255033179546539802133392449540),(671,29139004432392),(672,8302025744948517314766),(675,53332153114644),(676,38386973832963681685938205),(677,436899746692014112),(681,1148544913740849359),(682,968382234062151812),(683,3691225096),(685,74357239914028594649202823),(687,1013430327111753888),(688,1148539965200146604),(691,828762947757178932),(694,139103321694260),(698,15839297700),(700,584376011005927966967048994868),(701,71939609667245170526445737),(703,35738289086493),(704,103366375317556),(705,1135023660840230941),(706,9335151506614537322696),(707,12818325552),(710,32989040254996),(711,9999458326),(712,140203236368577),(713,702644564997996597),(718,8523355134339841335360),(719,8523409190181431484552),(720,572010484829044791),(721,8523377663884393971776),(722,1103486374659940518),(731,571993588077164205908774281352),(734,544758907139085347815174963252),(735,33551454981403057256972292),(741,105011279749173),(742,16913187028),(743,140203236188335),(745,1144045712428351662),(746,73752444949314405024374917),(747,1787959292192882711),(751,9335043399330275950644),(755,119860794826885),(756,69826371108926),(757,139104060407996),(758,47833453936695),(762,5704704029),(765,17114652807),(766,1148557006153785396),(777,100065692786822),(783,9113646445497033195572),(785,9002857885865813893172),(786,139103388934196),(787,9224480049370997866674),(789,7969930302377963323527),(792,16913317961),(795,106115288719412),(796,9408695262688422813719),(804,124258303909940),(811,1148548212007297217),(815,8523595831),(817,1148541614467506348),(819,46733271162933),(824,76473561164703735578198173),(825,572010484829003831),(827,140203706245335),(830,140203706269886),(831,1148557008704036916),(833,213856219611140),(834,8523276326),(835,139102986289204),(836,218254266122244),(837,963886877013344311),(838,8117540287063797563444),(839,222652312633348),(840,29139809861637),(841,8117553797861739757620),(842,21762140573662811898560516),(843,68010268698602296885616785),(844,572010485097168925),(848,3186983),(849,85771907293237),(850,30829305680793252013326340),(851,30829748429675369062522886),(852,1040453574143418569),(853,217707194990636),(854,139101711376572),(855,222105241501740),(856,65289853477481269714518069),(858,139101711376436),(859,77078097640791172657283238),(860,3252549),(861,3318085),(862,571983915489803958286568579094),(863,572010484829118496),(864,222657145061452),(865,217709342736460),(868,9076667379610442653865),(869,53327656263688),(870,4280059002999605207060),(874,1040432681274695830),(876,557138912105542943020330582088),(878,138548264091780),(879,1143994578694602878),(885,657604719426961424),(894,123709353959560),(905,9076811514592278274198),(911,8523358268),(913,53332622876701),(914,139102986404013),(915,69825498619933),(916,1139534415614607388),(917,139103322087600),(918,139103322153129),(919,12684615745),(944,35062243352582663004487700),(950,1148557009710751933),(953,1008886589873487968),(959,828762947890700311),(962,47833118335029),(965,287220224957064504800886964228),(966,127007486189734),(967,16980082875),(969,53332152950839),(985,950363987329343654),(989,255033179546553315131432206357),(995,9335043411426850447508),(996,572022031244599355),(998,69826371108911),(1001,69825297276990),(1003,3136207726600731828256),(1006,17114833116),(1007,328798509677649940),(1010,51682885394454),(1011,531458844581601302),(1012,47832917008437),(1013,1148557007630491841),(1016,4362584112),(1017,47834460635191),(1023,968374535534575763),(1024,1148557009576755388),(1025,16980386011),(1026,40134926114836),(1027,69823350833184),(1029,1139528366354497600),(1030,16980394180),(1032,559606929959856526646206447656),(1033,8523368657784919367830),(1034,46732935602212),(1035,140203236450505),(1037,13960208573),(1038,1148557009576886460),(1040,1148556999710662721),(1041,9335047913926496157736),(1043,30240126828564),(1044,30240126795781),(1046,34088551882774),(1047,105015239254048),(1048,69825297129531),(1050,17114833084),(1051,9408965499556988379308),(1054,1139548709937668268),(1059,19647332239752681201336342),(1060,74357129233564148096352388),(1061,12886081569),(1062,74356280566225577106915463),(1065,53330676514871),(1066,9335025395928627650708),(1067,122602056712224),(1068,8523538497),(1069,139102986543292),(1070,139101979771037),(1071,571992890495336480),(1073,1139529467276009619),(1075,140200551833772),(1077,16980492496),(1078,1139528367697477686),(1079,9335065933273479381197),(1080,16980394148),(1081,382843355748802580),(1082,1148557008301629628),(1088,869295894495019144),(1089,7969952819276588228756),(1090,972891882211803145),(1091,65289410733066466126725140),(1092,124259109773476),(1096,1148557009711120606),(1097,3136320334185749331972),(1098,4899127313),(1100,522450545815232548),(1102,572010484829143110),(1104,531458844581601318),(1105,571992890495377446),(1106,139100905914525),(1107,75566866777478066511241399),(1110,1148557007093473463),(1111,8523620407),(1112,117657878831238),(1113,436895897461628957),(1114,1013416031379972253),(1115,139103254085719),(1116,15973613741),(1120,572010484829044787),(1123,53329065590801),(1124,74357940935341591244529842),(1126,81919790981188),(1128,16913318088),(1132,572024230804963393),(1133,4280027468455894876180),(1134,900805693085909013),(1136,46732801359908),(1137,46732935602208),(1140,1148544913673625776),(1143,13758963888),(1146,1076479072627450006),(1148,9224227824150620070042),(1150,1148557009711120574),(1151,531454996156563478),(1152,4353823453049633685526),(1153,126457260458038),(1154,963856087936049173),(1155,9076653869361651695667),(1156,990910679572783237),(1158,8523260544995784310824),(1159,1017934476562047109),(1160,531460493849042982),(1161,9076811516241478590614),(1162,1787975784867209222),(1163,15973589168),(1166,819740899793092629),(1168,15973753037),(1169,16980402364),(1170,522468140014272531),(1171,14362534021),(1172,896314743211597958),(1173,35738288988177),(1174,6510313552),(1175,972895730301067411),(1180,9335065929974206242976),(1181,1013428677844263072),(1183,9076870067985173766183),(1185,139654889914463),(1187,1139516820946346144),(1189,14832099425),(1190,7121289990349184565393),(1195,534852968530387162199607001220),(1196,15436677161),(1198,16980590780),(1200,222656809050118),(1201,9335115477815639122096),(1205,130856984846512),(1206,127008023036070),(1209,7859258841832868290647),(1217,8301827554674377588872),(1220,140203236270257),(1221,972894631594893460),(1222,1013428676904665224),(1223,116558702747783),(1224,118211795869897),(1225,134155586871497),(1226,139101174472878),(1227,1148553160883159219),(1229,1148553159809417388),(1231,118211795820692),(1232,1013430876934512785),(1233,53330005270545),(1237,69823350931488),(1241,130857387614409),(1242,1013431976714764495),(1243,35737819324445),(1244,47832446869511),(1245,8707876633667238756512),(1246,1139540462392541341),(1248,74356059178275094559817878),(1249,53332488618001),(1250,16980123825),(1252,218256749289476),(1255,3691249684),(1256,1135030266232430748),(1259,5704515603),(1260,53332421550112),(1261,8523620432),(1262,981902929958609095),(1264,572010485097603104),(1265,1148557008100319422),(1269,292758717542432797),(1271,9408979025752925774012),(1273,981897982156210240),(1274,1144034165945630846),(1277,69826908004411),(1278,218258762702880),(1279,40134926139414),(1282,71334297995501146074955838),(1283,9999482888),(1284,531454995955236871),(1286,1139544860908855470),(1288,1135025315879510148),(1292,140203236393136),(1293,1040449725718405270),(1295,9408708775686329204905),(1297,17114652870),(1299,140203236507838),(1301,1148544913740849353),(1305,108312969494662),(1306,40134926139412),(1310,9999671328),(1311,869299194304897169),(1313,1144030860094988372),(1314,8523368657784918950023),(1315,53332153114679),(1316,968375087236694163),(1317,1148557009711014095),(1319,7859249837935705792647),(1323,127008761110703),(1324,981902380337037398),(1325,292768064733552672),(1326,7969961829224622252167),(1327,9408947493957323702462),(1329,6510092343),(1330,9408979023553902657756),(1331,9408979023552426246357),(1334,139654888955999),(1335,1824027674583752780),(1337,8523287566048020906046),(1339,12953534641),(1340,981897982156013608),(1345,8523364153085176357047),(1348,1148555360443285679),(1349,140204712829133),(1351,9335061429123893952540),(1355,463906499438460975),(1362,1035950524204638342),(1369,990909030104375444),(1370,436884902143926289),(1372,126455112081448),(1373,15436677288),(1377,53332153073729),(1382,130857722839121),(1384,1148557007496159389),(1387,127007888842789),(1388,13423149159),(1392,1139540463198052540),(1393,129757473218736),(1399,9003002018649834406021),(1402,53329870954518),(1403,53330676203540),(1404,1139532216055480348),(1405,1013431976714756297),(1407,1108012517094449353),(1408,1148544913740783817),(1409,140204511650014),(1410,1071983720075550921),(1411,140202833731774),(1412,77078356093374280413667381),(1413,382841706145816605),(1416,436891499951816733),(1419,9335178530960543547549),(1421,105011279749170),(1423,127007888842916),(1424,9335065929974743187604),(1426,53332488675393),(1429,8523276341),(1430,9076798002144061571207),(1438,47832447057928),(1439,1139528917520589001),(1441,972891332455989384),(1442,16980590812),(1443,1130525566757953671),(1445,1946337300),(1446,5704491030),(1447,10134134813),(1448,1148541614467653792),(1449,129756332302505),(1451,22542136016913),(1453,9408852908468806017232),(1456,972894630990479507),(1457,134155922342052),(1458,571992890830938160),(1459,4362526773),(1466,1071983719337238694),(1467,571992890495377430),(1469,7563957791726800871560),(1471,756690505009790997),(1472,140201625723056),(1475,32988906012692),(1478,140201692881072),(1479,53330676531260),(1483,119861063303365),(1489,9335178535360133562461),(1491,53330676514864),(1494,65289853509024612403519621),(1499,8523251547150365376678),(1501,72241804197143180798927044),(1503,140203236311206),(1509,423386197889835030),(1512,3557007382),(1513,69826907922514),(1514,129756332417199),(1516,292763115253374996),(1517,140204712976574),(1521,127008023060646),(1523,9003029038047702581397),(1525,6510313559),(1526,671100119709794340),(1530,1013430876934627488),(1534,6510329936),(1536,954875284611965093),(1537,64877025083411),(1539,531458295094239270),(1544,1013427027637182621),(1546,604181237950603220591673122964),(1547,51682885427238),(1548,139652338819167),(1549,17047142519),(1550,14362787959),(1551,85771571437601),(1555,572017629976780822),(1557,1022438075987951764),(1559,53332622811168),(1561,130855843766437),(1563,1008926177124515936),(1564,139104194502857),(1567,999917878961954963),(1568,16980246704),(1569,139103322054832),(1570,17047535735),(1572,116558701961237),(1573,549710667369995835210221011076),(1580,9408965508355497320620),(1583,1008898681883779112),(1594,1476534280),(1595,46732801130504),(1600,8523538487),(1601,1148555359906750654),(1602,1013428676904665284),(1608,292763115857453076),(1611,9334903781686459678748),(1612,16980148388),(1613,2352969988615908155789945396576260),(1614,382836208453361669),(1617,140204511649982),(1618,17114652838),(1622,134156258173124),(1623,981897982156128310),(1624,138553096519884),(1626,1035947774888738918),(1629,9408708775686396280992),(1635,140202632208556),(1637,1144000075715485717),(1638,77078356066365881487458461),(1646,129756332138661),(1647,5838905373),(1648,1747420847360221188),(1653,9335047910077265846336),(1657,106115691372716),(1658,9371648620262064889941),(1662,572010484829167637),(1666,572010484829167671),(1669,10773281375254831497220),(1670,722992043747010978574451769348),(1674,1108012517094187174),(1676,1062963875161702575),(1687,13758963876),(1692,16577495204),(1695,103909553528885),(1698,16980344996),(1701,2361467001749538906140),(1703,9335178535359059706013),(1704,139653412798505),(1706,9408979022452780179613),(1708,53329065574417),(1711,140204712976577),(1712,1148557009107083447),(1714,127007486189744),(1716,40134322061329),(1718,1008892084880941089),(1719,139104999809181),(1721,22541934690321),(1723,9335151509363181977757),(1725,10804707348),(1731,35735470219272),(1732,35736879530001),(1733,19647295310230786880356356),(1735,139102986289309),(1738,139103321833629),(1739,9335151509363719110844),(1740,9335151509363718848605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181430881f70955 0x18162d38ae08957 0x18463448c2f0d85 0x1c1201ec0890079) (w 0x1e6095884b00f2 0x2f443828457012d 0x8bc3ba88950dd2 0x190448980d30962)) (q (w 0x1c1414886e8812f 0x27cc3ba8bd1112a 0x167411780468523 0xa422cec0dd0ebe) (w 0x14bc4f984f1045e 0x167423284b1074e 0x1c14069858e8523 0x9fc0c68a450912))) (q (q (w 0x27cc27882910b7a 0x119425883a70a5e 0x13c427289f28523 0x139404b85bc89cb) (w 0x12c41d38291165a 0x1e0204bc64108ca 0xa9c19f82cd168a 0x25b418384a3058a)) (q (w 0x1d7c29a86410ad2 0x1d7a148c1a9121a 0x1fc10c8b2b0af6 0x20c032807103b2) (w 0x4ac120870516f6 0x112c094884b00f2 0x194471829080cb 0x1e0c299852f13e6)))) (q (q (q (w 0x19604b87770a6a 0x19403cc4f70f01 0x196299852f13e6 0x14cc297807913e5) (w 0x1cac116868680f3 0x27cc03280790f02 0x11a032c5330a5e 0x1b32023c0650062)) (q (w 0x61c50440658c32 0x1fe11f8a1e80f3 0x32c1a182db0d4d 0x25e0fa81808107) (w 0x32e16e835d0f69 0xd6a0ecc1790ae9 0x179c1ed42198462 0x75e0eb8ce08463))) (q (q (w 0xa4647e81ed0bb9 0x93e39e8597049d 0x18bc104820b1141 0x82e0a887ae8413) (w 0x1bc2162c12f0e19 0xb5444c41398272 0x92414587b4859b 0xa2c41a87b48517)) (q (w 0x782145c7670c2e 0xa2c15784750972 0xa2e3bc85c10b92 0x2ff2183c5fd0f69) (w 0x143c2f1833f885a 0x143c19f43438cfa 0x92458d8342867f 0xa2c09f87af060e))))) (q (q (q (q (w 0x30743bc81a9047e 0x112c288413f8ece 0xa2e33e833f0f5e 0xa2c18883370649) (w 0xc1e1b8873c8517 0xa2e183828b0bc5 0x4fc14585c9049d 0x26543da413f8ef2)) (q (w 0xa2e2cb873c849f 0x1de4145819f0f61 0x265c364428b827e 0xa2c03f824f0b92) (w 0x1de409f83350c7e 0x10cc45787ae80ff 0x32c3bc413f8ece 0x93e60f85508197))) (q (q (w 0x14240ed85a707d5 0xc1e4e186e08517 0x1bca192c53f0df1 0xc9219fc70f0a7e) (w 0x13ac19f830700a2 0x114422a843d0516 0xf44028842d07fa 0xc1e269837b07ae)) (q (w 0x190c192c8270edd 0x262c04e89290c4e 0x59c2848467098e 0x27441d98b1f049a) (w 0xc1c31084910002 0x2be438a433f8a86 0x126414543439322 0xd764c8837b167e)))) (q (q (q (w 0xd0c1b8c143110d 0x134c1bd899f013a 0x24141b8870c8687 0x134c1bd833f0686) (w 0x1ef427982f6867f 0x212c0814343867e 0x70c21185e286e3 0x7d40648181001a)) (q (w 0x34e42b8898b0046 0xdec31086010c06 0x1bf4278846108a2 0x262c01080728387) (w 0x126c2b283bd02b2 0x1bf4228837b154a 0x8c006836687b7 0xfae2b48b1f15fe))) (q (q (w 0xdc6028807106e1 0x1cc2b280810bc5 0xd9c5b0809d06e2 0xdec2288bbb154a) (w 0x13c40e183eb07b6 0xc1c1a186fd08c2 0x841de898a80e7 0x1cc040c37b00de)) (q (w 0x1ef2039c3430dfa 0xcfc039822f06ba 0xf7c12683b280e7 0x264c37e85088387) (w 0xcec358860d00d2 0xc351840b1316 0x1ce1bd862100e6 0x1834234890f0191)))))) (q (q (q (q (q (w 0x18840398485090e 0x2d0c005407386f6 0x145c1b4899300d2 0x2424164860d08ce) (w 0x1cc1bd8621090a 0xda421e8a4e8193 0xdec23482f10a2e 0x2c21e862a860f)) (q (w 0x1bac0a688868677 0xd9c3b983d108aa 0xc1c4c5809d017a 0x13b419d84f509a6) (w 0xdec03980c909fe 0xcfc0408230867f 0xdec03980c909da 0xcec32483e680e7))) (q (q (w 0x262c1a7860d05e2 0x10d431080c51106 0xa2a040c37b00e6 0xda41e8868d08a2) (w 0x10d41b383e107ce 0x316040837b00e6 0x32619d844909b9 0x8c6324860d07e1)) (q (w 0x8c41bd80c90189 0x35cc39f40c580e6 0x10b4127870f0de6 0x262c04e84610102) (w 0xfb426e845509a6 0x1cc34684350462 0x326062846706f6 0x23a06fc0df03f1)))) (q (q (q (w 0x13c06481d90bb2 0x8c41f684dd008a 0x314233898b086a 0x1bca027c37b00e6) (w 0x2040818133183e 0x137422a809d08c2 0xf5c02884671316 0x8c406283ed009e)) (q (w 0x13e1bd8073086a 0x27437c8b570e89 0x134c2338ab300e7 0x10b422a892d026e) (w 0x222404b85708103 0x188404085e703b6 0x20621e844906f6 0x23e21e84491961))) (q (q (w 0x20404780730d25 0xdec49684d3026e 0x2aca039c455085a 0x174275814d140e) (w 0x1cf452c86f10c1a 0x1cc2d380010ae2 0x13c259837b0c42 0x1ce21e844908aa)) (q (w 0x20628084eb0515 0x1384000814d0de1 0x7641408570811f 0xdec31085a71932) (w 0x25c28d87b4812f 0x10b42a8854f09a6 0x12cc22a808f00e6 0x119c1784073809e))))) (q (q (q (q (w 0xbdc3de408f88d2 0x12dc2598073012f 0x12cc04b4073809e 0x10c02082a6812f) (w 0x134426404187aa 0x16ac0be8574809b 0x13c25b8096818b 0x46a064c8af012f)) (q (w 0x39460b85a10a46 0x2d4c065411b8a32 0x46e056811a8197 0x202048c0010121) (w 0xe443ee85db084e 0x12dc1bd85a71516 0x180452f4081809e 0x1edc04087b48267))) (q (q (w 0x13c259809103b3 0x762048c0c900e6 0x324039804f0966 0x2742698c2a83b3) (w 0x3ac09b854d01fa 0x25c0ec851b06f6 0x76e233830681d7 0x25c413809d12e5)) (q (w 0x22240bc81db02ce 0x3ac4c980910786 0x23e2048c1d90c42 0x132420e8837057e) (w 0x219c32984ed098a 0x32c482826281d7 0x3264000850102ce 0x13c259837b0b4e)))) (q (q (q (w 0x2fac3da40cb80e6 0x25c06584d303b3 0x762065c04f0966 0xdec64c84d30966) (w 0x26a0ecc04f012e 0x25c23981d91296 0x182c49382a083f3 0x108420e8681056e)) (q (w 0x18fc07580070846 0xf540e181f910ce 0x18840c080030046 0x13c03984b306f6) (w 0x3372065c0cb03b2 0x76403980cb0b56 0x1c344828bd88197 0x428080ef1016))) (q (q (w 0x12cc23983b50196 0x32e0ec8167009e 0x3ae3b380010edd 0x13c04884b30196) (w 0x24425980ea8197 0xd5439e40eb809e 0x14a4592802d0387 0x25c26980cb0902)) (q (w 0xaa43c0804f0966 0x32c0fc80730102 0x2043b740cb876a 0x7e404880cb00e6) (w 0x2a942e381328103 0x16ac66e85748123 0x102065c07306f6 0x1241ea4041809a))))))) (q (q (q (q (q (q (w 0x8b40c88069043e 0x22240f081810b92 0xdec020860f04b2 0x32c433863f00e6) (w 0x24a4153404981d6 0xedc0e281bb07aa 0x1cc1bd86210302 0x3ac06588670c7e)) (q (w 0x13c25980491162 0x24604883b28377 0xf540df8a890349 0x183c08882a70122) (w 0x22c40dd88890c0e 0x13c259837b0092 0x32c433863f00e6 0x2441ea404981d6))) (q (q (w 0xc01580211112 0x13c259837b0092 0x3ac065886700e6 0x1242b481b48093) (w 0x11f407586210196 0x1b2c3754049809e 0x185c46082688123 0x40a065c7b50716)) (q (w 0xf541dd8051183e 0x27403980bd0196 0x169c0b3804f0966 0x25c23980490136) (w 0xdec2b885ab0302 0x44631088890056 0xf541dd80510121 0x274039811106ce)))) (q (q (q (w 0x15c42d58181012e 0x2224015862106f6 0x1a406583d48123 0x169c2d581810122) (w 0x15c40b3802b0136 0xdec31084731112 0x12404e809700e6 0x1ed2048c04f0966)) (q (w 0x59c02784b309be 0x2442b5808106f6 0x30cc26b81808197 0x1f942dc831101a6) (w 0x32c28c866b0cde 0x3ac03982690be2 0x12cc085809d0c2e 0xac0b38091009e))) (q (q (w 0x25c23980490136 0x1a641ca86108057 0x1f0c38a85190286 0xecc601840d0f96) (w 0x30c1ea87b50716 0x42c00180110042 0x30bc02b854e8023 0x50c34c81030d7e)) (q (w 0x2f4a02bc51908c6 0xdac02083110fa6 0xe5402b8715017a 0x1ed43e587c30a32) (w 0x183c300809d076a 0xac64c80110216 0xdec02480910ad2 0x25c039804f0966))))) (q (q (q (q (w 0x22740e1401181d6 0x2a942118c590136 0xc01183d50716 0x76c0bd85ab15fe) (w 0x180c3048459011e 0x2acc44485711326 0x188423980111856 0x1cc02784b306f6)) (q (w 0x460758081012e 0x1be438a81150a91 0x15343da87450f02 0x1ec0af810f183e) (w 0xf5404d8c1900ce 0xda4020839d10ce 0x180c234808f0b4e 0x22242b889930c92))) (q (q (w 0x30ac55986930a52 0x1cc25b862108e6 0xdec0628081012e 0x4412983b50552) (w 0xae02784b301d6 0x1f2c31f88670081 0x1ed405f878110b2 0x314039804f0966)) (q (w 0x94c1da82a906f6 0x10601580eb0022 0x32642b882731b2d 0x2041bd86210b4e) (w 0x46020802b0022 0x4a015cbd50619 0x12dc34b40138a4a 0x12601e841e8083)))) (q (q (q (w 0x2aec059823914f1 0x12240468848809f 0x1c4c235852f15de 0x13c320862108de) (w 0x11941178abb0166 0x12439e404f8962 0x1d1a027c04f00af 0x824336406782a2)) (q (w 0x1d14280818a80e7 0x1cfc03380490e7a 0xbf41354081809e 0x1d1428080810e6a) (w 0x10b468c81e08103 0x15e4411855102fa 0x9ac303860b09a6 0x169c4e2895d0f1e))) (q (q (w 0x1d14271804f0e7e 0x2c4434c80d48123 0x40c07e809780b6 0x1ce404f80910152) (w 0x1cfc04086ff0286 0x3344114081809e 0x1d14024873d0316 0x20439a80670123)) (q (w 0x1cfa033c04f0e7e 0x21439a804f02a2 0x13e048874700ce 0x14543308d3f0e65) (w 0x19e027873b003e 0x2063a2872f04d5 0x20439a808515b1 0x1d1c3ee87448103)))))) (q (q (q (q (q (w 0x29e2040c0810123 0x14d453240b38b66 0x13c167861b0c7a 0x32e1ee873e818b) (w 0x21ac07482110d0d 0x186c2b484970e56 0x32b401783890196 0x1ce430d85a70406)) (q (w 0x2043a0804f0e76 0x79444c40d58e8a 0x14346c786fe81d7 0x1cd4027873b0e7e) (w 0x15c5f189b3042e 0x2043a080d5010a 0x35402b80310e8a 0x1d1a02bc0810e82))) (q (q (w 0x15c3a285210fba 0x2162d387448103 0xf3c01680b111b5 0xdb40b3802f078a) (w 0x185404285710ae6 0x15a42c4804f0e76 0x186c3a2402f8c82 0x236a017c02f010b)) (q (w 0x15c42b9836d02ce 0x3a43a240d58162 0x132c3238b4481d3 0x31639980c50e8e) (w 0x17ac32785d10165 0x1cd42718067028a 0x1cfc2b48625018a 0x21401785b90102)))) (q (q (q (w 0xbe3a280e9005a 0x192033ca5b0689 0xebc0864081816a 0x21630484a50aba) (w 0x1cfa017c02f1571 0x15c287852115f6 0xbe048802f0e72 0x1cf402b802518bd)) (q (w 0xbe027873b005e 0x3f408180350149 0x7c055873280af 0x15a048c04f0e76) (w 0x1cec5bf81410c2a 0x10340488735009e 0x1d1427b84e714f2 0x1bfc01784d30e72))) (q (q (w 0x228401d87e680af 0x15c27d87448123 0xb740324057805e 0x1cec02b80ca8157) (w 0x1d8202bc739009e 0x1bfa059c47b07ea 0x13c39d8b7f0156 0x1d1c02b84d30a0a)) (q (w 0x150c017850702a2 0x13bc10e40ab809e 0x1d1c055802f0e8a 0x233413d40ab82a2) (w 0x2ac592873c818b 0xba055c02f09a6 0x2ac39a809f1296 0x29e45a784ac813f))))) (q (q (q (q (w 0x13ec27b84e70dfe 0xbc027873b0e8a 0x27c39f80490e7a 0x7bc452402f80ae) (w 0x12622485ad10ba 0x13e4ee85c7087d 0x32bc37384f71341 0x2d3408180dd00ba)) (q (w 0x7c01783ff0256 0x1d8a02bc4b51006 0x15c09589cf146a 0x216a02bc01f005e) (w 0x4ac144409f89ee 0x37441389cf170e 0x24e44fa40ab8492 0x32e25a8803004e))) (q (q (w 0x4a40ab8ccb01f9 0x8bc3d680dd0196 0x2c00388488197 0x14d4066886f001a) (w 0x200c22880cb0c7a 0x43d640cb896a 0x3a606587b70112 0x4362398089002d)) (q (w 0x2b4420382d50851 0x43e00b84f310ea 0x355416a8c490b19 0x2d2a088c801080e) (w 0x13ec39486b51892 0x43c086800101ca 0x44208ac0cb01d2 0x43c00081150c36)))) (q (q (q (w 0x197c065c0cb01d2 0x12d427b855d0a1e 0x200c17f40e9888e 0x1600284cc821f) (w 0x9e462482d307b1 0x2423680fb12ae 0x4a40ab80050532 0x12b4013829701a6)) (q (w 0x3a408783990876 0x8bc06586690506 0x320400b4027896a 0x38a074c0270196) (w 0x29641d4850f01be 0x32c31982830002 0xdd428a864f004e 0x12dc27984e3091a))) (q (q (w 0x409f40e381d2 0x3a401380cb0506 0x37c6bd402781c6 0x37c07e40cb8506) (w 0x2fd409482830a66 0x164c25340e389e6 0x157420d80cb048a 0x13cc5fa815701c6)) (q (w 0x448240cb813a 0x119406f8d7b01c7 0x2fd40ab80cb0912 0x32e279861d0506) (w 0xa0c60e83410155 0x38a074c0cb0962 0x32c25880e90586 0xbf429b8ccc8197)))))))) (q (q (q (q (q (q (q (w 0x2cac62487ad02ae 0x32c31783410156 0x32c05880aa8197 0xcc2055c62f0682) (w 0x1e8429a89e30212 0x2243cb84731656 0x200c36c40cb804e 0x43cb84650962)) (q (w 0x38c065879481c7 0x472065c0ab004e 0xbc11f872b004e 0x32d2071c0cb0b36) (w 0x8fc39580e31006 0x166c01785950156 0x166c017872d0196 0x1ca413540ab8196))) (q (q (w 0x18408084e30256 0x100a065c795005e 0x32c261812902b2 0x32e06e80270156) (w 0x32c05584e30c09 0x14cc1d380848197 0x1092042c6090bfe 0x1c006836701e6)) (q (w 0x182404285ad0ab6 0xa0c28a85eb0bfe 0x200c05584e3004e 0x14cc2fa800e810b) (w 0x13dc27d88030196 0x3cc625400f810a 0x38e0058007001a 0x17fc32c80390949)))) (q (q (q (w 0x138c12e835912ba 0x28f40fb846d04fa 0x24ec09484410156 0x21427b800f01c6) (w 0xe614180271006 0xe41f38b4712b9 0x3c07180ab09c6 0x9c401808509ee)) (q (w 0x27142f140398506 0x110401c800511ea 0x9c141800f01c6 0x1604284f71006) (w 0x4a42ac8a3d0bbd 0x1405584c3055e 0x142cd802e800b 0x1c2446e8056801f))) (q (q (w 0x32c013800f09f6 0x2ac271826b000a 0x1ca002c0cb021a 0x572007c3290c66) (w 0xba013c6910d1e 0x38434140398b02 0xdc0c7405781ae 0x1a8402b88ff18ee)) (q (w 0xde3178d0b0d3a 0x1d9202bc5830e29 0x2243db4073851a 0x92401b40858f5a) (w 0x1400f8766806f 0x2d1432388d88197 0x1de4102810b0f6e 0x13ec16240e38196))))) (q (q (q (q (w 0x32c3bc80e301d3 0x88440340e38a1e 0x32c4d5877881e7 0x3ee16a82050f6e) (w 0x3ec22580e30ac5 0x26ec119813881c7 0x193c32880e314b2 0x169c0658779168a)) (q (w 0x1de407d80e901f6 0x4a407d40e38196 0x3cc50240e381c6 0x1c34220812f063e) (w 0x257427d84c10c8e 0x1edc08580e304d6 0x32c3bc82050b4e 0x3a60e8802e81c7))) (q (q (w 0x95a079c179005d 0x47c38440fb83ee 0x42e28d87a48213 0x1da43d280c90f31) (w 0x73401740c98f7e 0x43e440802e821b 0x10644c4841b0bc5 0x2c0a088ca230b82)) (q (w 0x45629d85530c0e 0xe2c581842b0509 0x17045e585ed0a1e 0x240208ec3110c76) (w 0x16242c5838b0306 0x474099411f81ca 0x18ec2e080e5023e 0x19e44178916823b)))) (q (q (q (w 0x4be2e28b748257 0x40c06b80e10d29 0x8ec0fd40e181fa 0x90c100878a8267) (w 0x3f41a48035068a 0x2a416e86170206 0x4fe09e8d6c8273 0x21aa09ec13d0709)) (q (w 0x19344f7414588a2 0x1d9c000886c82bb 0x140c2778cae82f3 0x6060a8875e82fb) (w 0x1b741b2836b1019 0x48e31981228317 0x8e2083c0c3020d 0x18f40a3418f87be))) (q (q (w 0x21e2278086828f 0x862020c4f50081 0x4428241b5866e 0x6fe30d85848377) (w 0x2420e1c25303a5 0x186c5b140918c5e 0xae32d802a839b 0x4a00ac0af0029)) (q (w 0x8d401740138c6a 0x74611b802e815f 0xba0b8c171005d 0x8fc01741d38456) (w 0x76e156802e83b3 0xba0fbc2af005d 0x6e401741f98482 0x7ee116802e8373)))))) (q (q (q (q (q (w 0xba0dec1bd005d 0x1ac017407180e2 0x1a6034802e80d7 0xba0bbc177005d) (w 0x64401742018556 0x64e0c9802e8323 0xba0ccc199005d 0x5d40174197832e)) (q (w 0x5ee0bd802e82eb 0xba037c06f005d 0x71401741c18382 0x6560ca802e838b) (w 0xba0e4c1c9005d 0x73c01741c7838e 0xbe0e5802e839f 0x6920d1c1a90345))) (q (q (w 0x6a415a41a58352 0x6a60d482b68397 0x1c7a102c6291409 0x37409a81df108e) (w 0x211c1a242098636 0x2641b74217868e 0x87625a8c848433 0x87e14380f30aed)) (q (w 0x8ae31f8997053d 0x16220d1c2130345 0x1b7c1b585c106ce 0x2492109c6df0c76) (w 0x5544c1422d8c2a 0xba03bc07703f2 0x23420aac1f9032e 0x46402b42318942)))) (q (q (q (w 0x11443de855109a6 0x15bc2f24057885a 0x57c02b411987aa 0x1144224807b027a) (w 0x33c3c0811908aa 0x73c0ba80f303b6 0xf1a02bc011005e 0x1e040f082590b0e)) (q (w 0x8840ec81fb03a2 0x17342cb806900ae 0x2425080110f86 0x68414d40038006) (w 0xe842e64009832a 0xe00480110006 0x15e0e88175005d 0x9640268cf30525))) (q (q (w 0x34543da805703c2 0x15a41d580450f96 0x8c42cd8643194a 0x24001879f11a2) (w 0x17c45f687fe8007 0x59c0bd866d0316 0x4d41a38221005e 0x76c18882cb0f02)) (q (w 0xb430b82a3054e 0x16e465287cb0c52 0x15c0f082590b16 0x2632185691a2a) (w 0x76442588070f01 0x5ec01781550442 0x32943e580091422 0x1ac63a86f88013))))) (q (q (q (q (w 0xbe02880d31422 0x7640d681750391 0x29240c5404583b6 0x244a011c023038a) (w 0x2c43d585e90a1e 0x4d40a881030f7a 0xbc0228781063e 0x108c1d6800900a2)) (q (w 0x15a43e5858b0b72 0x166c321802d194a 0x263cf88d10462 0x1ef405884e10205) (w 0x34bc52483930402 0x1bc03880230316 0x442e687ab00a2 0x2dec03b8378805f))) (q (q (w 0x1c543de81f908aa 0x52c1e6814f0df2 0x43a022c1290c8a 0x17cc64d404d83b6) (w 0x11e41fc837280af 0x1aec22f822d00ef 0x5bc34e869f0d06 0x3f400a803500ae)) (q (w 0xed4022807b8206 0x2c402687810c2a 0x804079810c808b 0x1f0c2cb802f008a) (w 0x443d585cd17c6 0x5443de40098012 0x11613f827a805f 0x2a416e826f0271)))) (q (q (q (w 0xe0018008819f 0x5040674009832e 0x2c0c2e080a6821b 0x2584492868e814f) (w 0x4660fb835a821f 0x4e60e881fb03c1 0x112c2d481d90bc9 0x556012868a8283)) (q (w 0x57e248803306ed 0xa8c188860f024d 0x65c35e80d3053a 0x43ca41278c86) (w 0x30c05e818a82df 0x30e069882c817b 0x1dcc262808d090d 0x10f4034806f186e))) (q (q (w 0x2361e883d70892 0x3461d1819901a1 0x16da0bdc1f901d1 0x7e409e4199873e) (w 0x39e0738d8a827b 0x159a0d0c8b70f79 0x74c0f041ad81e6 0x7400d8826838b)) (q (w 0x760cb858a8037 0x12820e7c63f0d6d 0x7b40e441d3832e 0x1ac0bd41ed853e) (w 0x1654008879880d7 0x18f43b6417b8f72 0x270402581a48463 0x76453b823b039e))))))) (q (q (q (q (q (q (w 0x12e19a835b036a 0x9c41e581910385 0xc341fe81ee834b 0x19342d6815d0cba) (w 0x1344532415d84fa 0x18f429c84ef067a 0x27cc2e486768387 0x33431e815d061a)) (q (w 0x2043bb41ef8462 0xb5426984eb0103 0x3343ee8ceb0e0a 0x8d641a81ef0462) (w 0x8d44f98a8b0101 0x33ac38282d509a6 0x7bc11880cd0fba 0x76c0254081906a))) (q (q (w 0xaf41e484ae83df 0x8de0b88330846b 0x8e600585390cad 0x127a068c5c101a1) (w 0x245c6588b81097e 0x7642e08a190cee 0x5c40e4423b8b9a 0x34c4838b86847f)) (q (w 0x8aa120caf50152 0x1c52115c5c90322 0x4446842418482 0x46411b8276848b) (w 0x1ab40df424f83ee 0x27142d3896304d6 0x9760c98d1484b3 0x1c005800d0315)))) (q (q (q (w 0x2e27b84e7000f 0x15c4438872b1801 0x2d1416386070272 0x3630d85a704d6) (w 0x1daa131c5331369 0x1d8a137c77d003e 0x1d92139c005003e 0x9e63bb8005003e)) (q (w 0x21c2140c725198d 0x7442f242859246 0x3cc2ba428b8b56 0x83645c820c851b) (w 0x1d214bc5c11432 0x5641a540218042 0x21cc16a813280eb 0x16ac2ba836d0052))) (q (q (w 0xa63b280b102ea 0x2c1c33d8653000d 0x1a099c63d0a6a 0x76450c89170882) (w 0x29a14cc5c1042a 0x1782053c5350c76 0xe94003844b0b62 0x11fc00340a7814e)) (q (w 0x253440d83608537 0x17c37c815908ae 0x7640ed88b50e2a 0x24ec2af829a80bf) (w 0x5c467941598962 0x7640d2811907d2 0xb5426980648537 0x5d42d583ee80cb))))) (q (q (q (q (w 0xa7e66583e4853b 0x4cc0d383510391 0x15840ee81f50472 0x2e0457181eb0a6a) (w 0x11440ec85e30b92 0x16d40ba857283bb 0x5c418041f58c36 0x65407880d88473)) (q (w 0xbcc11c40d98402 0x752078c27d0402 0x85a0cac321064e 0x1a10bc31901ba) (w 0x18f4066814702ba 0x9f6158853c8473 0x206c286850f1335 0x35bc1fe807d0516))) (q (q (w 0x1f7441a80cd000e 0x1f60a3863d0c9a 0x1f43d885950f2d 0x1f625f88d1007a) (w 0x1e9a0a3c7930ec9 0x1f4150c7950b2a 0x16543cc406380c6 0x18e031807d8f72)) (q (w 0x1c42151c10d0e29 0xaae3e182a782ca 0x2a10bc135042d 0x18c468800d1496) (w 0x38c2e642ad8c7a 0x18c01282ad055f 0x1c2208b8c80c7 0x1e52156c0f307f6)))) (q (q (q (w 0x18c15042b18b2a 0xad60578cba80c7 0xade28787230e21 0x4dc0f789cf0ec5) (w 0x1e7c11882390162 0x18c25f863d07ba 0xad41b1423180fa 0x55e0fb815705ea)) (q (w 0xd7c32a80af0389 0xb540b185cb0cf6 0x4ca057c6670162 0x158401483350282) (w 0xa603182310a6a 0x18f4014862f015d 0xa603182310a6a 0x263c1308021038d))) (q (q (w 0x5c403a835b049e 0x7dc1e9815704e2 0x1584014806303b2 0xa8403182310a6a) (w 0xa60d281ee8043 0x1fc058854700f9 0x1d601080630682 0x1e9c3d182470f49)) (q (w 0x1d601080750f2a 0x5c1cb80250561 0x1d6010806300ea 0x4a40288b3d1205) (w 0x12ec074861f0536 0x76403f80f3050e 0x1d40fb80210682 0x124003402180c6)))))) (q (q (q (q (q (w 0x12632680cd0386 0x1f740be88b30e05 0x1d7c3b4876f019a 0x12631e804880c7) (w 0x185c03ac0b100f5 0xed403ec13500f7 0x14e42778280815f 0x33418a8305000e)) (q (w 0x1ee0a7807a8267 0x1ee03d80810f01 0xed403d807d0ef5 0x175c07e407b8042) (w 0x55e066800a8283 0x1e02057c0af0041 0x840578afb02ae 0x1c2a03dc07b0a6a))) (q (q (w 0x1ddc16e87ab0092 0x1c2c09987aa8093 0x1e943b2814f019e 0xd140f281d6819f) (w 0x99c00c814f174e 0x9243bb861704ca 0x1e9406782830092 0x6603d87770042)) (q (w 0x11445ad81570f55 0x8403d8019096a 0x2bc1bf85cc8033 0x1e143b240498032) (w 0x2c941fb801280f7 0x85c3b240af9586 0x1eac41087a4819f 0x73a0abc7770f46)))) (q (q (q (w 0x34bc09c81c10372 0x2c1c298835711de 0x11441458867198e 0x1ddc3d1815700f6) (w 0x6601080190092 0x15cc1b6860f0189 0x82024c2870aea 0x1a03dc0190376)) (q (w 0x12d427c84e9009e 0x62a027c53515f6 0x30fc0ad817100d6 0x14d406c86630402) (w 0x7b40c882ec80d7 0x80412980f30072 0x55e20880b2818b 0x3143de8a630edd))) (q (q (w 0x8400c863d0376 0x1dbc22e8714818b 0x144074415b8f7a 0x58e1a481030442) (w 0xe40d682d5013a 0x56c0b8c20101e6 0x640dd80c5027e 0x840dd87810042)) (q (w 0x184c13d40c58032 0x142c40d846b057a 0xa2c697899b0956 0x12d431e80f3050e) (w 0x14d457d804f08a2 0x640278b5100d6 0x31403d8021096a 0x1ae09a8170809f))))) (q (q (q (q (w 0x6401081bb0b99 0x1e4c3d1404f809e 0x1ac067877680f7 0x6600c804f0eee) (w 0x1fac30d817d1aa9 0x14e4003404f8ede 0x316012801680d7 0x185c133863901f9)) (q (w 0x4dc6178012819f 0x4e3d187a50216 0xa2c18880c30469 0x14e432985610cf6) (w 0x7645c088ef000e 0x55c2a640c38c7a 0x1c0c03981430aa2 0x2c430b8769009e))) (q (q (w 0x72403481a6809f 0x1ce0ec81b501d2 0x6401080c3009d 0x50e01e807e809f) (w 0x13e00c8341009e 0xb5409480b1019d 0xcd40ed81ef06c2 0x640ec804f0c7e)) (q (w 0x3d40ee8b50809f 0x841da804f018a 0x30c010404f8032 0x4c02787650032) (w 0x1eaa009c04f0f4e 0xd0400980c384f2 0x1eaa009c04f0032 0x4c31f81ef0eda)))) (q (q (q (w 0x1ca009c019009e 0x7dc0ec8119046e 0xb82027c3b50552 0xf2c2e485e312d6) (w 0x7dc02782f50976 0x8400c801303b2 0xdc0a7823c8027 0x2c43b787bd064a)) (q (w 0x860df87dc8033 0x1c48b813d0255 0x13e32680cd0cee 0x329401081970031) (w 0x207200cc0130afa 0x170431d8d610522 0x4c010878080e7 0x31600988170032))) (q (q (w 0x33e0cb820f00e5 0x13bc40082d5171d 0xe6c173820f000e 0x22845848b0b0306) (w 0xc440678c1d0ece 0x17343d78bdb1872 0x6400985c1007a 0xf43bc4019818a)) (q (w 0x1a00cc0c50032 0x181c14b85530896 0x31610a85351606 0x640628025055d) (w 0x301c17140198026 0x1a067c6b30306 0x4562e08677022a 0x170448b8d5f0b9a))))))))) (q (q (q (q (q (q (q (q (w 0x6600c801303b2 0x3340ae8677000d 0x26004876e8233 0x2f9c0f0825504ad) (w 0x97c079828704ba 0x464004412b8ad2 0x64009863b0b82 0x55e10b8780827b)) (q (w 0x6431d85c10232 0x2eda09ec013027a 0x8040cb80f110ce 0x85c0bc40f184a6) (w 0xf42e6877901e2 0x3c609e80190026 0x2c040f081730425 0xa1c126829504ba))) (q (q (w 0x19a42b4825f01e6 0x45209ec0d10c76 0x5c60ec85c1122e 0x3c40fb84a90475) (w 0x3c600c80130c76 0xab409e81bd0255 0x4ae10a863b194a 0x6607880190026)) (q (w 0x162c2fc80730f55 0x4c2e0863b032e 0x13c3d540f18032 0x6431d81710eee) (w 0x3292027c0130b82 0x3b4204413d832e 0x143c05680a104ea 0x4740f480e50fd2)))) (q (q (q (w 0x18b407887650492 0x642be804f0f46 0x81c090404f8026 0x39405680a104ea) (w 0x1d92076c7e903d2 0x3143d18785027a 0x4c02782990eee 0x4643d5404f8032)) (q (w 0x4c31d804f0b82 0x4e411f40f18032 0x65c5db833910ce 0x1ea090c2530402) (w 0x13c090876501e2 0x4ac00c87a50026 0x47203dc013009e 0x4a421687a510ae))) (q (q (w 0x76425d8a190532 0x18b403d877703ee 0x4843b280f10f46 0x4e00c8013009e) (w 0x6613480a308f5 0xaaa027c5970025 0x24543c5407b9616 0x20b407381aa8147)) (q (w 0x1e44888319030a 0x782073c62f0492 0x247440240f18646 0x95446441218e06) (w 0x1ef45ed87b88253 0x4e623885cc8257 0x166c4ac8bdb0f3d 0xadc4f141738026))))) (q (q (q (q (w 0x205c03187c30266 0x165c0b9812b0272 0x18e0098341007a 0x4e40dd88170f85) (w 0x4c031859702e6 0x1f0a031c03d0622 0x165c0b988170102 0xf403f80818026)) (q (w 0x1daa031c31100c6 0x1a095c763102e 0x205c3ba41a79326 0x57403541b5833e) (w 0x1ae31e89e3019a 0x1aaa0aec31900c5 0xc9c19080790146 0x327431786150492))) (q (q (w 0x8b434740a38026 0x65435780b509b6 0x3274317832700f2 0x4c05182bb0492) (w 0x205203cc06302ba 0x18c009807902d2 0x28fc4d186f880f3 0x1e0422e815b08ee)) (q (w 0xf403f807900d6 0x18c00982830622 0x291c03f406b82ba 0xe2c3f987ae80f3) (w 0x1ee43cc8a23102e 0x28e00985970b36 0x23a2031c06300d6 0x11442e08ca3041a)))) (q (q (q (w 0x181c32981a680d7 0x31433d89590bee 0x2c1c009863d0a6a 0xe5c0358796816b) (w 0x4c2cb859b016a 0xc44031802500d7 0x1e0205ac7f100c7 0x68a062c76f066a)) (q (w 0x5ca0adcca50bf6 0x843cf415d902e 0x86009859b102e 0x6d43be83350101) (w 0x4c2cd85970256 0x4ae05a80818286 0x226416a86ad0f85 0x18bc30a88a1035e))) (q (q (w 0x1f0a0a1c59712b2 0x25643be81430376 0x4ac009859700c6 0x60c6524143816a) (w 0x4ac31780631142 0x16a408a40638286 0x1e408ac5c105f2 0x28c05a814300c6)) (q (w 0x50a031c12b0506 0x1ac095828302b6 0x18e0098063004a 0x1ae28f84150249) (w 0x1bd422a8c410f85 0x165c4ac80810452 0x1e603182210026 0x20d408c85c90619)))))) (q (q (q (q (q (w 0x1ec441a82cd0c7a 0x18540d9803d0f86 0x1e400980630b2e 0x20630d807280f3) (w 0x8601087670b9a 0x28e2be815b0271 0x57418888a10229 0x84141862f0146)) (q (w 0x18c0d88079007a 0x85405340218026 0x18e29a85610b82 0x1bbc56182331599) (w 0x19d44338ab50b5e 0x1c2a03cc3110672 0x1e43d1857f0266 0x19fc5ed88910622))) (q (q (w 0x1e9c3d585c10c76 0x51c01080130b2e 0x166c3ca88170f46 0x8400985970f4e) (w 0x854490800680f3 0x1e43d240a38b82 0x1e54511839b0146 0x4c2cb859b0f4e)) (q (w 0x13c3d340798042 0x1644003404f8042 0x28e2e086770a76 0x181c515852b0f29) (w 0x4c05187651606 0x1e43bb804f0f4a 0x1e43bb819f0042 0x2f2a009c04f0042)))) (q (q (q (w 0x1e8c07283110216 0x28e01087650026 0x181c60b893f0929 0x28c5138c830a1e) (w 0x170431d876501ca 0x8400987a3009e 0x1e43bb804f033e 0x18c08840138042)) (q (w 0x4c02781eb1312 0x4e01080790eee 0x92454b827d15ed 0x13ac0034021829e) (w 0x2a2c0668a67009f 0x55c3b740638c7a 0x163416b802080f3 0x35a2010c14f1052))) (q (q (w 0x18c12240a3829a 0x2d9c3c040a78026 0x4c0b880630ede 0x64c07840b5814e) (w 0x9fc652856904be 0x119431e80a7016a 0x4f405340b58026 0x5dc50840a7816a)) (q (w 0x9fc05f821b04ae 0x2d606c820104a6 0x18c053859b0f3d 0x18e00980110026) (w 0x1c0098a8b0edd 0x29e031853b0a72 0x14e40038a8b02ad 0x4c03180a70a76))))) (q (q (q (q (w 0x1c540288086819b 0x37437c8bd10202 0x2a2c3de8137086e 0x143c00980a7019a) (w 0x14ec29c80070a6a 0x2a2c009408780c6 0x18c29d8539000e 0x41c1648212814f)) (q (w 0x162c24e83ab0bf2 0x18c40cb85c1177e 0x18f400982a309fe 0x19a429d8539000e) (w 0x3360318087014e 0x12c16a82e90481 0x3140ed81710456 0x29c3de80cd0f02))) (q (q (w 0x14d431e80870506 0x5c4318404b80c6 0xa203cc0a700f2 0x1e405380b502e2) (w 0xa631e80130096 0x2a2c3cf404b8b36 0x4c29d8539000e 0x40a025c04b00c6)) (q (w 0x10b4243809d110a 0x143c2a6854f09a6 0x14e400383750966 0x12c00980630a76) (w 0x63c0bd404b826e 0x14e400385350026 0x12e02580630a76 0x302031ccf50f59)))) (q (q (q (w 0x1e62a7842f077e 0x1e2043c1090f29 0xf7452140798a42 0x5443d640a78096) (w 0x251c3d540b58096 0x54c595876503b6 0x10dc37780b50eee 0x12c1ee87ad014e)) (q (w 0x1ae41b98478814f 0x154426c85131126 0x1e8428e80b10c2e 0x2d42a280b2816b) (w 0x2c43d086170a3a 0x12c0a887a08167 0x38421886c2816b 0x1dd407787630282))) (q (q (w 0x30bc2a7879f016a 0x40c00a80350166 0x1e844f080b1054a 0x185c02580a70f2a) (w 0x18c2a580a4814f 0x16c02a812d00f2 0x185c0258c490206 0x25c0814055814e)) (q (w 0x1eb43858c4915ea 0x21c053804b00aa 0x15609b804b014e 0x362a02dc1f50ce1) (w 0x185c18d81ab0122 0x9a2031c1230c5e 0x16a03cc2671a96 0x15d202dc5a70ad2))))))) (q (q (q (q (q (q (w 0x7442d581750926 0x18642d380d4810f 0x35dc00340978ad2 0x1ee2052c5a7049a) (w 0x113400340a782ca 0x45c0ac40b38886 0x1a05ac1610c0a 0x3060f1880304c6)) (q (w 0x33629785330a81 0x36627f84ed000d 0x12c427980cd0181 0x13ec05a800c8183) (w 0x3362fb848e816b 0x103a00ec5690039 0xc1440040e182ea 0x183460a8c2a81e3))) (q (q (w 0x65c5df820f0b16 0x62a083c63f0b82 0x1e82037c06f00d2 0x46c0f441098022) (w 0x4461bb87c28217 0x45638a80010e19 0x18a065c0cb0ef1 0x1ed2031cb7701ae)) (q (w 0x5843d640cb8196 0x1dc206bc09d0162 0x1ec200fc005003e 0x1e8a08bc7b900aa) (w 0x283208cc7a500aa 0x10b426985e30b8a 0x7e430e89db0172 0x15405186e70302)))) (q (q (q (w 0x1ec3be40a3876a 0x1ee3e187a70156 0x1dc2055c07f0f6d 0x1df205cc7670096) (w 0x183c0ce411b82a2 0x1340e4802304da 0x8e0cb81d903b6 0x1363e2804b0f61)) (q (w 0x94404881ff0105 0x92418d88a310be 0x46a048c6290c2e 0xed43dc8117080a) (w 0x1ec086826e822f 0x1ec408b80c1054e 0x1da203dc3b511a2 0x45e59580a38146))) (q (q (w 0x325c38185a71379 0x1ec08b80a91656 0x7f4280805a822f 0x4ec1288083027e) (w 0x92418d88a30122 0x28c30e86170c52 0x2ddc07b80908107 0x140412e805a8123)) (q (w 0x20c04887030ad2 0x190430e8117021a 0x2cac3b7408380f6 0x32b2041c0830123) (w 0x80c12d826d1466 0x168c1c185690b4e 0x16a051c61d0c82 0x544387856914ae))))) (q (q (q (q (w 0x187405183cd15f2 0x65c011800305f6 0x1ec30b86410106 0x78404788a68007) (w 0x7452b883d0b86 0xe0459587670c86 0x15a42d3829d195a 0x1ec00187b50c3a)) (q (w 0x16e30d80968007 0x16c3da40838f7a 0xc08c808300aa 0x38a001c07b076a) (w 0x2cac00440838182 0x6fc00640978106 0x752051c3b5001b 0x78400782b9082e))) (q (q (w 0x11ec04385ef0226 0x6c0b682d508f2 0x199c40a813b1052 0x2c430b83b5006e) (w 0x19042b4825d0012 0x25c05187b50f56 0x80a001c07b0006 0x1084511400f8136)) (q (w 0x12c3268b030832 0xa43da400f801e 0x1543df401b8f96 0x3c2398013010a) (w 0x1ed2007c3b50036 0x3200dc7cb0096 0x134007801b0106 0xe32001c003076a)))) (q (q (q (w 0x444085876f032e 0x17c149400d8922 0x57c00687bd03e6 0x47c3b7400d8006) (w 0x18ec2e08569003a 0x57c088800d0f96 0xe00184910c5a 0xa006cb2b0ed5)) (q (w 0x12c3bc40038b36 0x12c3df400f8f06 0x1654001401d8f5e 0xa612487ba8007) (w 0xde16b824b170d 0x17e1248a970a79 0x1dba03dc04b01ad 0xf04360408382f2))) (q (q (w 0x524588869914de 0x185c0758b64810f 0x13f4027409785b6 0x1f0c0538710809f) (w 0x28e29087cc8137 0x1eba053c0db01f9 0x30c3d240cb8196 0x36e28087c681af)) (q (w 0x1edc38b87a10f5a 0x12c00f87be81d7 0x1ba07bc01b0196 0x11c25283d908da) (w 0xe7c32084b508a2 0x1df4077800c808f 0x8c3b1400d8f86 0x3bc3b3406f8eea)))))) (q (q (q (q (q (w 0x8c3b4410b8ef2 0x134c3e341138ef6 0x45e07e854d013a 0x286c35480d30a1e) (w 0x30e42e288a48233 0x1cbc302409f813e 0x36001800c8237 0x3408681510135)) (q (w 0x143c09b8116801b 0x26e50d86a901a6 0x1d92037cb2b00dd 0x1e208bc77701de) (w 0x19ac2f480a30be2 0x24c58285210b72 0x1c0c64b8d6502fa 0x18a430b80ef03b2))) (q (q (w 0x17e46758d4e80f3 0x204417d812f0c0e 0x2c403c8705121a 0x26c59581170e4e) (w 0x1e04011809080f3 0x34001806f00f2 0x2d4384402382a2 0x1e641398775021a)) (q (w 0x764023406f8f3e 0x1bc59581131886 0x31dc0698812808f 0x167c23c805108b2) (w 0x87422880b106da 0x1ef425a822f01ae 0x1bc1cf8617008e 0x60c2878a72808f)))) (q (q (q (w 0x1e618d88a30666 0x12cc3b48a830119 0xe7c50d822f0d52 0x4c404f8006811b) (w 0x1e943858765099e 0x1e4004808d00b6 0x1bc1cf8047021a 0x26001800d0046)) (q (w 0xc025809b0f41 0x11e1f187ac8047 0x134025801b0046 0x74c05c40238012) (w 0x12c3d0839f0046 0x8e004804d0006 0x1440388d870df5 0x1ec00784510b3e))) (q (q (w 0x1e8401187bf003e 0x12c004804d0036 0x22bc08540098006 0x54400487b50006) (w 0x8e07187ae803f 0x7e00487b5003e 0x1eda037c2170155 0x1bc05c40718102)) (q (w 0x1ec43da801f00e2 0x250c09340098012 0x1e04640808303b6 0x124408886690c5a) (w 0x3b4004401f90b2 0x173c0708b1e80df 0x76c3d985a50ad2 0x1bc04180c5032e))))) (q (q (q (q (w 0x7c3e585cd0f02 0xc248811100a6 0x682037c00902be 0x53c28786f90082) (w 0xfc08084950296 0x9d418b86a51372 0x3943f480ad0142 0x1734086811503d2)) (q (w 0x2f4083403f8922 0x65c3c680d101b2 0x43408a803f0106 0x173400f87cb00de) (w 0x12440af811100a6 0x1c42004c0030012 0x2c405487a701b6 0x4dc3b4401f813a))) (q (q (w 0x3f407f80510332 0x286c06984b3045e 0x21545418702807f 0xfc04e80a9061e) (w 0xfe23284b30c3a 0x6a020c36d0399 0x5aa037c4911656 0x13400f8827035e)) (q (w 0x7e31784910f36 0x1dd400288af0f31 0x1c6001804b0f42 0x92430b845b00c5) (w 0x2402587a100e2 0x33c5f140638006 0x205422e82891392 0x3dc04d87ad0cce)))) (q (q (q (w 0x12c22d862f0f06 0x85c12486170922 0xc00f80631656 0x2a4075401f8012) (w 0x2cac413809d0162 0x24001801f02d2 0x1d8a00fc04b0922 0x18e001801f01de)) (q (w 0x1c6001811b0f31 0x1c201dc03b036d 0x29c013407182a2 0x2c403cc13513ae) (w 0x1dd4038879500f7 0x18e004800300c6 0x102040ca8f0909 0x2c41be847b02ce))) (q (q (w 0x104c05186aa8083 0x276c4fe808d8872 0x136426a813713f6 0x1d940588d590082) (w 0x3ba020c6290006 0x30bc04640918006 0x276c29089d913fa 0x2c46ac813713f6)) (q (w 0xc02080910eee 0x16c06b40418c52 0x462020c03f0082 0x2a0c040408d829e) (w 0x18740468769021a 0x206232822f0966 0x23630d80950149 0x18c00481510081)))))))) (q (q (q (q (q (q (w 0xec2048c01f001a 0x1e9437784b50e52 0x88c3eb40938e16 0xdc049809b826a) (w 0xde040810d1b12 0xb44080803b004d 0x24c02e814b0452 0x24401b80b10142)) (q (w 0x18c0208081021a 0x9e00f8009001a 0x2e402580ef0f05 0xa3c24540378922) (w 0x286c259861d1506 0x2294046403b88ca 0x34c08687170daa 0x1eb4058814f01fa))) (q (q (w 0x1343d080b90076 0x2632020c4910096 0x1efc25a892f00da 0x2c46c486fb0082) (w 0xd040d4803b0f5a 0x1e8405c839f006e 0x240018027009a 0x9e00f84910096)) (q (w 0x324403880b10f29 0xc3b180ef0eea 0xfc02d8116806f 0x2e9c0588092807f) (w 0x32441218081044e 0xdc01f82db044a 0x7c0048003001a 0x2c4648400d804e)))) (q (q (q (w 0x3bc007803b0f5a 0x3402687a10172 0x7c02584910006 0x2eb2006c009004e) (w 0x231c4ed86f9085a 0x12cc0698a110f7a 0x6c1cf8a1b045e 0x7e037876f0922)) (q (w 0x1b0c082832d00d5 0x2764617869b0d56 0x4dc4eb89fd13f6 0x18a4025872714da) (w 0x124400f87ab0036 0x1ef2013c0030f3e 0x1bc3b7802701ea 0x1e0400480030f86))) (q (q (w 0x29b43354027801a 0x17c43de89b30b72 0x9c0b4826901ea 0x6c314804b0f02) (w 0x2c4037876f0c2e 0x1f0c248801f0f56 0x3400480030f3e 0x7c3d580b100f2)) (q (w 0x343cf87c30036 0x3600480030922 0x42a00fcad7104d 0x3408880330006) (w 0x114c18440279656 0x1c3425b8d890de2 0x2bfc0474037821a 0x274590832f0c1a))))) (q (q (q (q (w 0xde32184b7006e 0x1ebc01b807b0f45 0x2cac3b3802702a2 0xcc00180530012) (w 0x39a013c00d0222 0x4c30b801f015a 0x7e01987b700fe 0x187400f80730ecd)) (q (w 0x9c01987b70026 0x3408880530012 0x4402940098006 0x342e680030222) (w 0x101402a40098012 0x442be87970eea 0x11a006c0030012 0x7e006804b1656))) (q (q (w 0x6406a82d51b31 0x15c30d85a704ce 0xa940818015006a 0x185c08b80b1026e) (w 0x3600f800d0006 0xc08588af0155 0x320408b400d801a 0xf40008013010a)) (q (w 0x165c001800d0922 0xb5c02f400d8012 0xc6c5bb8097068a 0x27405880ea8033) (w 0x26dc41480190042 0x660258491029e 0x62a00fc1510019 0x12cc2ea8a5d10c6)))) (q (q (q (w 0x1eb2013c61d08ca 0x43438b802700ea 0x6400f87a10172 0xc30b84910096) (w 0x66006814f0012 0x9e3cb803d0f29 0x2a5c16d82d70051 0xc4c01440338492)) (q (w 0xd241a2889903ca 0x53c30b80210066 0x3c2010c249152e 0x187408a87b70a02) (w 0x43401080830002 0x8400980848043 0x340048019003e 0x1e62006c0090b2e))) (q (q (w 0x5ea00cc77504e6 0x6600c857d045e 0x185c02b8d0d11c1 0x1945a2401f8162) (w 0x169c06a860712ba 0x8605886170c36 0x1aec087808b00ed 0x7c34e869f0d06)) (q (w 0x35a00fc0b10c2e 0x30a00cc0190042 0xbdc06580250002 0x3dc00740198032) (w 0x3408680188043 0x1e92012c0090006 0x7ec6ca402982f6 0x1e5438580339886)))))) (q (q (q (q (q (w 0x15f401480250182 0x960048003001a 0x40c00a8035003d 0x56058861701fa) (w 0x3400c807d0049 0x5fa00fc0090006 0x40f880270066 0x6400f82f701c6)) (q (w 0x360018009001a 0x3200cc16f0f2d 0x1e7a006c0090b2e 0x343d580030022) (w 0xc09b8014803f 0x560048597003e 0x1e7c1178cdf0f69 0x304438a401f8f7a))) (q (q (w 0x1ef43cf8781003e 0x1e7c11787b510b2 0x5400187ab0f7a 0x3d43b7401f801a) (w 0x1f43de87811656 0x2400a801f0b2e 0x4a001c00d0006 0xc2be87cb048a)) (q (w 0x1e82001c009001a 0x1de2004c7970096 0x8442e9400d802e 0xbbc58b40158262) (w 0xc09440178006 0x87c5cb81e1003f 0x15a412f809504ba 0x9600182870c82)))) (q (q (q (w 0x912013c1510035 0x19cc014c083005a 0xce00180270922 0x106451184210239) (w 0x18b424885950222 0x1e7c01987cb004e 0x2bc08840338022 0x12440198083005a)) (q (w 0x92013c003004e 0x8bc3cf82450b36 0x9601387bd0f6a 0x9424882170051) (w 0x3ec0c540258006 0x7240748043017e 0x3cc14381d9018e 0x943c0800303ee))) (q (q (w 0x6342ab8714804f 0x1e7c03088af0f7a 0x9c00d87b50022 0xbac50840278006) (w 0x191412982190c6e 0x1e043da80270ede 0x66a013c003004a 0x9c01287810922)) (q (w 0x120c02240258006 0xd12013c0030cca 0x1dea014c31b027e 0x5c0608029115e) (w 0x183c01384e305aa 0x169c14688710c0e 0xa6001828701e6 0xa400788530039))))) (q (q (w 0x183c01382d509c6 0x169c438828d0c0e 0x3cc00082870182 0xd32007c0250006) (w 0x7600182010aaa 0x7405c81810ed1 0xe1c01384e3061a 0xa3430086070c1e)) (q (w 0xa1c06085a710e2 0x3c00180f30002 0x7dc1a9400f804a 0x222410b880b09c6) (w 0x3c07984730032 0xec003004a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,53),(2,139103321989175),(3,14631420108),(4,109959619199048),(5,139103322218702),(6,1013427578130317376),(7,14430150696),(8,1745097),(9,2089172),(10,628945781761210855775486271665),(11,1139548160517644445),(12,1139528366891368520),(13,16912466006),(14,117102820646952),(15,9076897086833690337467),(16,69275675705408),(17,139102582997078),(18,2064597),(21,9335047911177784369204),(22,15503646772),(23,138553498525761),(24,127008694264009),(28,103366374359080),(30,712789),(36,8707709969686982205492),(37,2089175),(38,126452293746774),(39,139103053717710),(44,46731995824133),(51,35738289020960),(52,110510113611816),(65,14362787894),(67,14942434710188626288669),(68,16979255381),(74,15503909071),(76,106115691372596),(77,4685855836428573179945),(85,117656200593472),(89,123709689569425),(91,1040441469917642804),(92,100064014549046),(93,4685909891720541642772),(96,139103322169557),(100,9371954895822984478792),(102,1130524467246309524),(111,14362787863),(113,139103322161238),(116,828759099466383400),(121,11073388584),(124,116561655005225),(132,139652271947848),(136,15436791910),(144,6715317451106290155561),(162,139104194666697),(168,8523620417),(170,8301998720046311596087),(177,55616638527096082581946388),(196,69825901027369),(197,9798992004),(200,100617059360808),(210,9076667382909312073768),(214,828762946682650664),(228,828759099600830504),(229,105565532897321),(236,12953460776),(239,8523358256),(240,12483674284),(243,139103322054849),(246,609123627862609962203474067496),(251,106115287646248),(256,101717106917416),(257,16980435108),(258,8707800048278948495422),(260,8523358263),(261,1008923972798693441),(267,532535),(273,571992889958408224),(296,64875347238931),(297,12282388532),(300,139103724798145),(303,15503564852),(309,16980345020),(313,1139534414206214216),(315,846777896022474804),(322,16980082852),(323,2007092),(335,76774168945789253221425184),(340,106115153592372),(345,139100906020916),(352,1139527266910634036),(367,1819489987679600669),(370,2250764014361342476316),(375,139100905775156),(378,106115556941876),(380,71939794170722952454520884),(385,846777894210412596),(389,1139511872674177076),(390,139100905914420),(398,1819524072808636460),(425,1022420481855488052),(455,1144038014773264510),(476,1139516820879081524),(485,106115557081140),(494,6510256201),(546,1071986467579232401),(558,53332018651165),(625,139101174472756),(646,436900846606229533),(683,3691225096),(694,139103321694260),(735,33551454981403057256972292),(742,16913187028),(785,9002857885865813893172),(795,106115288719412),(815,8523595831),(825,572010484829003831),(834,8523276326),(853,217707194990636),(854,139101711376572),(858,139101711376436),(865,217709342736460),(959,828762947890700311),(967,16980082875),(996,572022031244599355),(1006,17114833116),(1007,328798509677649940),(1027,69823350833184),(1029,1139528366354497600),(1048,69825297129531),(1050,17114833084),(1068,8523538497),(1080,16980394148),(1110,1148557007093473463),(1111,8523620407),(1166,819740899793092629),(1173,35738288988177),(1196,15436677161),(1237,69823350931488),(1250,16980123825),(1269,292758717542432797),(1277,69826908004411),(1278,218258762702880),(1279,40134926139414),(1306,40134926139412),(1479,53330676531260),(1489,9335178535360133562461),(1523,9003029038047702581397),(1549,17047142519),(1555,572017629976780822),(1563,1008926177124515936),(1569,139103322054832),(1570,17047535735),(1622,134156258173124),(1662,572010484829167637),(1666,572010484829167671),(1698,16980344996),(1704,139653412798505),(1723,9335151509363181977757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3cc10185950221 0xc00e8025001e 0xd143bf80fc803b 0xc3404e81350322) (w 0xe40d6880b05aa 0x7404183b90402 0x9423980f3001e 0x22bc064400f8006)) (q (w 0x12c23980c10212 0x256200ec0250506 0x3c00e8011016e 0xc745c7401d8006) (w 0x88c04389eb05be 0x166c00e4027829e 0x2641ad401d801e 0xa64e284e30c6e))) (q (q (w 0x27428080cd002d 0x53c0138a350e1a 0xa440540178002 0x3c4578083002e) (w 0x9423980190b4e 0x150c00e8011097a 0x22b406f40178006 0x20d40a7804f13fe)) (q (w 0x5c3db80ab0fba 0x3c23980110032 0x8c0128001003a 0x600e80250002) (w 0x3e00180f31a89 0x4600182b30f1d 0x12200bc0510aad 0x6600182871746)))) (q (q (q (w 0x6200ec1510171 0x169c43882ef0c0e 0x1eb200cc00301e6 0x1f2a011c0130ce6) (w 0x4c01180891a0a 0x1dc467e80ba8047 0x8e00980230eca 0x400988af0f59)) (q (w 0x8c10b801c804b 0x4c3e5401d8002 0x166402640238002 0x6435682590012) (w 0x1c5c17a80230112 0x94457878308ba 0xc00e80010026 0x188c181818a8033))) (q (q (w 0x1dba011c00305ea 0xf743b140258032 0x1d7c01284e30d5a 0x7400080190eca) (w 0x1a45f340198006 0x9dc1a980e90046 0xa1c17a81d903ee 0x7600180f30002)) (q (w 0xa1a011c0030d69 0xc12940258006 0xa600182b2804f 0xc2a019c0030795) (w 0xc18640358006 0xee00183b8806f 0x15b201fc00305c9 0xc01640418006))))) (q (q (q (q (w 0x10e00182f8805b 0x97a022c0030551 0xc16040478006 0xae001802a8093) (w 0x7da025c00301e5 0xc100404f8006 0xe6001803880a3 0x692029c0030359)) (q (w 0x17140f040038006 0x10e00080470086 0x6400982090f7d 0x16643cc40478002) (w 0x1dec02480230096 0x1ef40008019008e 0x100400340238032 0xa4328801f0cca))) (q (q (w 0x2543208cad0086 0xf43de87af0b4e 0x400c87a5004a 0x6401187b90ad2) (w 0x2c220802a800f 0x2e025800f050a 0x310c01a821103c1 0x1c52007c011028a)) (q (w 0x76400e80e9002e 0x85c0258781009e 0x3a008c0070016 0x1f0a00bc7810396) (w 0x8400b80050312 0x1601884910032 0x1a00bc5970099 0x160088217000a)))) (q (q (q (w 0x61c0c2852d0b7d 0x197c02c8c2704a2 0x7606e832b0d0a 0x4200fc1890021) (w 0x74000800501f2 0x40098c1b003e 0x166c004401d8022 0x442488005003a)) (q (w 0xe3c0aa800c800b 0x85c00280010026 0x2c3b74005800e 0x1e00280190ed2) (w 0x1c0c48e87df0ec5 0x43b28041001e 0x1dbc00c80050ed2 0x141a080070396))) (q (q (w 0x79c09082728013 0x43b2876f0082 0x6400287690ebe 0x7b2002c009000e) (w 0x58a003c0370322 0x27401c82d50096 0x1409a805100a6 0xcc0c881c88013)) (q (w 0x12c000877703b2 0x24002803900a2 0xc00387808017 0xe4028804b004e) (w 0x1de2001c009000a 0xc32285cd0076 0x12c0028001007a 0x165c001c00b0012)))))) (q (q (q (q (w 0x1401687a7000f 0x143401f40098002 0x30da005c52113f6 0x1b0a006c3f3088a) (w 0x35dc00687b90b76 0x20c438785b90a4e 0x26c2d382d90f92 0xbc00586f313fa)) (q (w 0x24ac16a8221044a 0x9418f89ab03be 0x19a40168c450446 0xc00281350012) (w 0xb424880168017 0x2e00580050006 0x1401680070f85 0x51400a8c42800f))) (q (q (w 0x1b82006c005005a 0xb6427382050166 0xb54355826b0c96 0x27f4033892b0442) (w 0x2418f88071356 0x4d411185a70082 0x1e00580070006 0x6c020800d053d)) (q (w 0x124409a80010026 0x1c001800b0012 0x140168d50800f 0x82a004c0130006) (w 0x42e6885901c6 0x60008009000e 0x165c2cd80450ef9 0x40018005005a)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h52 h53 h60 h62 h64 h76 h81 h114 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have good : Claims4 f s2611882 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1131 21),(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨Z396,Z1340,Z2156,Z3263⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1544,Z2374,Z3944⟩,⟨(R Z930 u81 81),(R u114 Z1755 114),(R u52 Z2601 52),(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),Z1182,(R u101 Z1995 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u12 Z462 12),Z1390,Z2206,Z3498⟩,⟨(R u15 Z734 15),(R u15 Z1565 15),(R u15 Z2392 15),Z3990⟩,⟨Z982,Z1800,(R u101 (R u85 Z2742 85) 101),Z4113⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1227 120),(R u120 Z2045 120),(R u121 Z3039 121)⟩,⟨Z502,(R u85 Z1475 85),(R u37 Z2278 37),Z3663⟩,⟨(R u12 Z789 12),Z1606,(R Z2434 u79 79),Z4027⟩,⟨Z1026,(R u52 Z1834 52),(R u120 Z2837 120),Z4149⟩⟩,⟨⟨(R u12 Z161 12),Z1305,(R u57 Z2076 57),(R Z3207 u128 128)⟩,⟨(R u12 Z520 12),Z1517,(R Z2353 u62 62),Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u128 128),(R Z2484 u128 128),Z4052⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1890 101),(R (R u120 Z2909 120) u128 128),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),(R (R Z1364 u28 28) u155 155),Z2166,Z3321⟩,⟨Z654,Z1548,Z2379,Z3949⟩,⟨Z945,Z1760,(R Z2641 u116 116),Z4084⟩⟩,⟨⟨(R u65 Z68 65),Z1199,(R u101 Z2000 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u12 Z471 12),Z1421,Z2219,Z3519⟩,⟨Z777,Z1571,Z2399,Z4003⟩,⟨Z989,Z1810,(R u120 (R u114 Z2791 114) 120),Z4119⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),(R u120 Z2049 120),(R u57 Z3117 57)⟩,⟨(R Z506 u76 76),(R u85 Z1484 85),(R u101 Z2311 101),Z3670⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4034⟩,⟨(R Z1037 u116 116),Z1849,(R u120 Z2841 120),Z4161⟩⟩,⟨⟨Z177,(R (R Z1312 u28 28) u154 154),(R u121 Z2100 121),Z3211⟩,⟨Z528,Z1529,Z2359,Z3903⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u121 (R u114 Z2516 114) 121),Z4056⟩,⟨(R u21 Z1081 21),(R u101 Z1895 101),(R u57 Z2919 57),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),Z1373,Z2170,Z3327⟩,⟨Z684,Z1553,Z2383,Z3954⟩,⟨Z967,Z1774,(R Z2645 u116 116),(R Z4100 u62 62)⟩⟩,⟨⟨Z88,(R u120 Z1217 120),Z2020,(R u57 Z3011 57)⟩,⟨(R u12 Z475 12),(R (R Z1443 u76 76) u124 124),Z2250,Z3525⟩,⟨(R u15 Z781 15),Z1583,Z2411,Z4017⟩,⟨(R u52 Z996 52),Z1815,(R u120 Z2795 120),Z4126⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨(R Z511 u76 76),(R u85 Z1493 85),Z2325,Z3800⟩,⟨Z797,Z1638,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4039⟩,⟨(R Z1041 u116 116),(R Z1865 u116 116),Z2851,(R Z1041 u116 116)⟩⟩,⟨⟨Z186,Z1328,Z2112,(R (R Z3235 u64 64) u191 191)⟩,⟨Z558,Z1536,Z2366,Z3908⟩,⟨Z920,Z1727,(R (R u114 Z2588 114) u116 116),Z4064⟩,⟨(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u37 Z1970 37),(R u57 Z2956 57)⟩,⟨(R u65 Z450 65),Z1384,(R (R Z2194 u44 44) u171 171),Z3417⟩,⟨Z719,(R u15 Z1559 15),Z2388,Z3981⟩,⟨Z972,Z1796,(R u52 Z2657 52),Z4105⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R Z2034 u56 56),(R u57 Z3015 57)⟩,⟨Z484,Z1447,(R (R Z2272 u76 76) u124 124),Z3635⟩,⟨(R u15 Z785 15),Z1592,Z2420,Z4022⟩,⟨Z1016,(R u52 Z1824 52),Z2806,Z4134⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1274 121),Z2064,Z3192⟩,⟨(R u12 Z516 12),Z1503,Z2340,Z3825⟩,⟨Z823,Z1649,Z2474,Z4045⟩,⟨(R u85 Z1062 85),(R Z1869 u116 116),(R u120 Z2901 120),(R u85 Z1062 85)⟩⟩,⟨⟨Z288,Z1336,(R (R Z2141 u44 44) u170 170),(R Z3259 u128 128)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1540,Z2370,(R Z3916 u62 62)⟩,⟨(R u114 Z924 114),Z1751,(R u114 Z2592 114),Z4069⟩,⟨(R u85 Z1112 85),(R u37 Z1910 37),(R u121 Z2932 121),(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1132 21),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨Z403,Z1341,Z2161,Z3317⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1545,Z2375,Z3945⟩,⟨Z936,Z1756,Z2613,Z4078⟩⟩,⟨⟨(R u65 Z64 65),Z1187,(R u101 Z1996 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u12 Z463 12),Z1391,Z2214,Z3500⟩,⟨(R (R u15 Z747 15) u143 143),Z1566,Z2394,Z3993⟩,⟨(R Z983 u81 81),Z1801,(R u101 (R u85 Z2745 85) 101),Z4114⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1228 120),Z2046,(R u121 Z3040 121)⟩,⟨Z503,(R u85 Z1478 85),(R u37 Z2287 37),Z3665⟩,⟨(R u12 Z790 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z4029⟩,⟨Z1027,(R u52 Z1837 52),(R u120 Z2838 120),(R Z4152 u62 62)⟩⟩,⟨⟨Z164,(R (R Z1309 u28 28) u154 154),(R u57 Z2080 57),(R Z3208 u128 128)⟩,⟨(R u12 Z521 12),(R Z1524 u62 62),(R Z2354 u62 62),Z3900⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u128 128),(R Z2485 u128 128),Z4053⟩,⟨Z1076,(R u101 Z1891 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),Z1957,(R u121 Z2941 121)⟩,⟨(R u1 Z421 1),(R (R Z1365 u28 28) u155 155),Z2167,Z3322⟩,⟨(R (R Z666 u69 69) u79 79),Z1549,Z2380,Z3950⟩,⟨Z954,Z1765,(R Z2642 u116 116),Z4086⟩⟩,⟨⟨(R u65 Z69 65),Z1213,Z2009,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u12 Z472 12),Z1422,Z2220,Z3521⟩,⟨(R u15 (R u12 Z778 12) 15),(R u15 Z1572 15),(R u15 Z2401 15),Z4006⟩,⟨Z990,Z1811,(R u120 (R u114 Z2792 114) 120),(R Z4122 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),(R u120 Z2051 120),(R u57 Z3118 57)⟩,⟨(R Z507 u76 76),(R u85 Z1487 85),(R u101 Z2316 101),Z3690⟩,⟨(R u12 Z794 12),Z1634,(R (R Z2457 u44 44) u176 176),Z4035⟩,⟨(R Z1038 u116 116),Z1853,(R u120 Z2842 120),(R Z4167 u62 62)⟩⟩,⟨⟨Z179,(R (R Z1314 u28 28) u154 154),(R u121 Z2102 121),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u15 Z531 15),Z1530,Z2361,Z3905⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R u114 Z2574 114),Z4058⟩,⟨(R u85 Z1103 85),(R u101 Z1896 101),(R u57 Z2921 57),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z2945 121)⟩,⟨(R u65 Z443 65),Z1375,(R (R Z2191 u44 44) u171 171),Z3328⟩,⟨Z687,Z1554,Z2385,Z3956⟩,⟨Z969,Z1782,Z2646,Z4102⟩⟩,⟨⟨(R u1 Z89 1),(R u120 Z1218 120),Z2022,(R u57 Z3012 57)⟩,⟨Z477,(R (R Z1444 u76 76) u124 124),Z2251,Z3601⟩,⟨(R u15 (R u12 Z782 12) 15),Z1584,Z2413,Z4018⟩,⟨(R u52 Z1002 52),Z1817,(R u114 Z2796 114),Z4128⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1265 121),Z2055,(R u121 Z3143 121)⟩,⟨Z512,Z1496,Z2329,Z3820⟩,⟨Z817,Z1640,Z2465,Z4040⟩,⟨(R u21 Z1046 21),Z1866,Z2858,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1331,Z2117,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z559 u76 76) u79 79),Z1537,Z2367,Z3909⟩,⟨Z921,(R (R Z1735 u33 33) u50 50),(R (R u114 Z2589 114) u116 116),Z4066⟩,⟨(R u85 Z1108 85),Z1905,(R u57 Z2928 57),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u101 Z1985 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z455,Z1387,(R (R Z2195 u44 44) u171 171),Z3445⟩,⟨Z720,Z1560,(R u15 Z2389 15),Z3983⟩,⟨Z979,Z1797,(R u60 (R u52 Z2667 52) 60),Z4107⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1223 120),Z2042,(R u121 Z3036 121)⟩,⟨Z491,(R u21 Z1449 21),(R (R Z2273 u76 76) u124 124),Z3639⟩,⟨(R u15 Z786 15),Z1597,Z2425,Z4023⟩,⟨Z1017,Z1825,Z2823,Z4136⟩⟩,⟨⟨(R u12 Z156 12),(R u121 Z1277 121),(R u57 Z2067 57),Z3204⟩,⟨(R u15 (R u12 Z517 12) 15),Z1511,Z2342,Z3854⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1654 u128 128),Z2476,(R Z4048 u62 62)⟩,⟨(R u85 Z1064 85),(R Z1870 u116 116),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u85 Z1064 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1337,(R (R Z2143 u44 44) u170 170),(R Z3260 u128 128)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1541,Z2371,Z3917⟩,⟨(R u114 Z925 114),(R u114 Z1752 114),(R (R u114 Z2593 114) u116 116),Z4070⟩,⟨Z1128,(R u101 Z1932 101),(R u121 Z2933 121),Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨Z404,(R (R Z1362 u28 28) u155 155),Z2164,Z3318⟩,⟨(R Z643 u5 5),Z1546,Z2377,Z3946⟩,⟨Z941,(R u114 Z1757 114),Z2639,Z4080⟩⟩,⟨⟨(R u65 Z65 65),Z1193,(R u101 Z1997 101),(R u121 Z2982 121)⟩,⟨Z469,Z1392,Z2217,Z3505⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1569 15),(R u15 Z2395 15),Z3995⟩,⟨(R Z985 u81 81),Z1808,(R u101 (R u85 Z2746 85) 101),Z4115⟩⟩,⟨⟨(R u65 Z118 65),Z1229,(R u120 Z2047 120),(R u121 Z3041 121)⟩,⟨Z504,(R u85 Z1481 85),(R u101 Z2304 101),Z3666⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,(R Z4032 u62 62)⟩,⟨Z1029,Z1845,(R u120 Z2839 120),Z4153⟩⟩,⟨⟨Z173,(R (R Z1310 u28 28) u154 154),(R u121 Z2093 121),Z3209⟩,⟨(R u12 Z522 12),(R Z1525 u62 62),Z2356,Z3901⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2486 u128 128),Z4054⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),Z1958,(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u155 155),Z2168,Z3323⟩,⟨(R (R Z668 u69 69) u79 79),Z1551,Z2381,Z3951⟩,⟨Z956,Z1770,(R Z2643 u116 116),Z4090⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1215 120),Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u12 Z473 12),Z1425,Z2221,Z3522⟩,⟨(R u15 Z779 15),(R u15 Z1573 15),(R u15 Z2402 15),(R Z4013 u62 62)⟩,⟨Z992,Z1813,(R u120 Z2793 120),Z4123⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2052,(R u121 Z3132 121)⟩,⟨(R Z508 u76 76),(R u85 Z1488 85),(R u101 Z2317 101),Z3746⟩,⟨(R u12 Z795 12),Z1635,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4037⟩,⟨(R Z1039 u116 116),Z1855,Z2849,(R Z1039 u116 116)⟩⟩,⟨⟨Z180,Z1325,(R u121 Z2106 121),(R (R Z3233 u64 64) u191 191)⟩,⟨Z532,Z1532,Z2362,Z3906⟩,⟨Z900,Z1712,(R u114 Z2577 114),Z4060⟩,⟨(R u85 Z1104 85),(R u101 Z1898 101),(R u57 Z2922 57),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R u37 Z1962 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u65 Z446 65),Z1376,(R (R Z2192 u44 44) u171 171),Z3351⟩,⟨Z690,Z1557,(R u15 Z2386 15),(R Z3959 u62 62)⟩,⟨Z970,Z1785,(R u60 (R u52 Z2655 52) 60),Z4103⟩⟩,⟨⟨(R u1 Z90 1),Z1219,Z2026,(R u57 Z3013 57)⟩,⟨Z478,(R (R Z1445 u76 76) u124 124),Z2254,Z3602⟩,⟨(R u15 (R u12 Z783 12) 15),Z1586,Z2414,Z4019⟩,⟨(R u52 Z1005 52),Z1818,(R u114 Z2797 114),(R Z4131 u62 62)⟩⟩,⟨⟨(R u12 Z150 12),(R u121 Z1268 121),(R u120 Z2056 120),(R u121 Z3144 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1500,Z2330,Z3821⟩,⟨Z818,Z1644,Z2468,Z4041⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R Z1867 u116 116),(R u120 Z2888 120),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R Z189 u76 76),Z1334,(R (R Z2138 u44 44) u170 170),Z3257⟩,⟨(R (R Z560 u76 76) u79 79),Z1538,Z2368,Z3911⟩,⟨(R u114 Z922 114),Z1749,(R (R u114 Z2590 114) u116 116),Z4067⟩,⟨(R u85 Z1109 85),(R u37 Z1906 37),(R u121 Z2930 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u101 Z1986 101),(R u121 Z2978 121)⟩,⟨Z459,Z1388,Z2201,Z3488⟩,⟨Z723,Z1562,Z2390,Z3985⟩,⟨Z980,Z1798,(R (R u52 (R Z2670 u50 50) 52) u56 56),Z4109⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1224 120),(R u120 Z2043 120),(R u121 Z3037 121)⟩,⟨Z492,(R u21 Z1452 21),(R (R Z2274 u76 76) u124 124),Z3645⟩,⟨(R u15 Z787 15),(R Z1600 u79 79),(R Z2430 u79 79),Z4024⟩,⟨Z1020,(R u52 Z1828 52),Z2824,(R Z4139 u62 62)⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1280 121),(R u57 Z2070 57),(R Z3205 u128 128)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1512,Z2344,Z3866⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1655 u128 128),(R Z2482 u128 128),Z4049⟩,⟨(R u85 Z1066 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1338,Z2147,(R Z3261 u128 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1542,Z2372,Z3941⟩,⟨(R u114 Z927 114),Z1753,Z2594,Z4072⟩,⟨Z1129,(R u101 Z1933 101),(R u121 Z2934 121),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨Z405,(R (R Z1363 u28 28) u155 155),Z2165,Z3319⟩,⟨Z651,Z1547,Z2378,Z3948⟩,⟨Z944,(R u114 Z1758 114),Z2640,Z4082⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R u101 Z1998 101),Z2999⟩,⟨(R u12 Z470 12),Z1393,Z2218,Z3517⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1570 15),(R u15 Z2398 15),Z3997⟩,⟨(R Z988 u81 81),Z1809,(R u120 (R u114 Z2790 114) 120),Z4117⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2048,Z3105⟩,⟨Z505,(R u85 Z1482 85),(R u101 Z2310 101),Z3668⟩,⟨Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2439,Z4033⟩,⟨Z1036,Z1846,(R u120 Z2840 120),(R Z4159 u62 62)⟩⟩,⟨⟨Z174,(R (R Z1311 u28 28) u154 154),(R u121 Z2096 121),(R Z3210 u128 128)⟩,⟨(R u15 Z524 15),Z1527,Z2358,Z3902⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R Z2487 u128 128),Z4055⟩,⟨(R u21 Z1078 21),(R u101 Z1894 101),(R u57 Z2918 57),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1157 85),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),Z1372,Z2169,Z3325⟩,⟨(R (R Z670 u69 69) u79 79),Z1552,Z2382,Z3952⟩,⟨Z959,Z1773,(R Z2644 u116 116),Z4094⟩⟩,⟨⟨(R u65 Z71 65),Z1216,Z2016,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u12 Z474 12),Z1431,Z2222,Z3524⟩,⟨(R u15 Z780 15),Z1580,Z2409,Z4015⟩,⟨(R u52 Z993 52),Z1814,(R u120 Z2794 120),Z4124⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨(R Z509 u76 76),(R u85 Z1490 85),(R u101 Z2320 101),Z3756⟩,⟨(R u12 Z796 12),Z1637,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4038⟩,⟨(R Z1040 u116 116),Z1857,Z2850,(R Z1040 u116 116)⟩⟩,⟨⟨Z183,Z1326,(R u121 Z2109 121),(R (R Z3234 u64 64) u191 191)⟩,⟨Z554,Z1533,Z2365,Z3907⟩,⟨(R Z906 u50 50),Z1723,(R u114 Z2586 114),(R Z4063 u62 62)⟩,⟨(R u85 Z1106 85),(R u101 Z1901 101),(R u57 Z2924 57),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R u37 Z1969 37),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u65 Z447 65),Z1379,(R (R Z2193 u44 44) u171 171),Z3352⟩,⟨Z709,Z1558,Z2387,Z3960⟩,⟨Z971,(R Z1788 u33 33),(R u60 (R u52 Z2656 52) 60),Z4104⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1221 120),Z2029,(R u57 Z3014 57)⟩,⟨Z479,(R (R Z1446 u76 76) u124 124),Z2260,Z3632⟩,⟨(R u15 (R u12 Z784 12) 15),Z1588,Z2416,Z4021⟩,⟨(R (R Z1010 u28 28) u148 148),Z1822,Z2799,Z4132⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1271 121),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨(R u12 Z515 12),Z1501,Z2333,Z3823⟩,⟨Z819,Z1646,Z2472,Z4043⟩,⟨(R u85 Z1060 85),(R Z1868 u116 116),(R u120 Z2889 120),(R u85 Z1060 85)⟩⟩,⟨⟨Z284,Z1335,(R (R Z2140 u44 44) u170 170),(R Z3258 u128 128)⟩,⟨(R u12 Z566 12),Z1539,Z2369,Z3913⟩,⟨Z923,(R u114 Z1750 114),(R (R u114 Z2591 114) u116 116),Z4068⟩,⟨(R u85 Z1111 85),(R u37 Z1907 37),(R u121 Z2931 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,(R u101 Z1987 101),(R u121 Z2979 121)⟩,⟨(R u12 Z460 12),Z1389,Z2205,Z3495⟩,⟨(R u15 Z731 15),(R u15 Z1563 15),(R u15 Z2391 15),Z3987⟩,⟨Z981,Z1799,(R u101 (R u85 Z2736 85) 101),(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1226 120),Z2044,(R u121 Z3038 121)⟩,⟨Z495,(R u21 Z1455 21),(R (R Z2275 u76 76) u124 124),Z3651⟩,⟨(R u12 Z788 12),(R Z1603 u79 79),(R Z2432 u79 79),Z4025⟩,⟨Z1023,Z1831,(R (R Z2829 u53 53) u56 56),Z4140⟩⟩,⟨⟨(R u12 Z159 12),Z1288,(R u57 Z2074 57),(R Z3206 u128 128)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1514,Z2347,Z3868⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1656 u128 128),Z2483,Z4050⟩,⟨(R u85 Z1068 85),(R u101 Z1889 101),(R u120 (R Z2908 u116 116) 120),(R u85 Z1068 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1339,Z2154,(R Z3262 u128 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1543,Z2373,Z3943⟩,⟨(R u114 Z929 114),(R u114 Z1754 114),(R u52 Z2600 52),Z4074⟩,⟨(R u21 Z1130 21),(R u101 Z1934 101),(R u121 Z2935 121),(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
