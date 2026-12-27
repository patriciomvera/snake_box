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
private def s2611882 : Store4 := (node (node (node (node (node (lf 155653) (lf 1532077) (lf 1695949) (lf 974931)) (node (lf 95118293082253) (lf 3959873587) (lf 5839167571) (lf 140204578824383)) (node (lf 5838659603) (lf 16845856923) (lf 14698569883) (lf 3285391)) (node (lf 303139) (lf 106115288670369) (lf 1013431976714698912) (lf 139650057355316))) (node (node (lf 4630814725) (lf 15906250925) (lf 7315628109) (lf 2056419)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 46734747664404) (lf 3178761)) (node (lf 120409073885339) (lf 106115557187741) (lf 123709890977949) (lf 126453501706256)) (node (lf 12148056197) (lf 13758963909) (lf 6912794663) (lf 15772155968))) (node (node (lf 4764917767) (lf 12819226791) (lf 7449731143) (lf 8523800663)) (node (lf 5704425491) (lf 105015777091735) (lf 423386199232135190) (lf 3178801)) (node (lf 4228128791) (lf 4362592303) (lf 6510338127) (lf 11274616867)) (node (lf 100617059360903) (lf 12027736546106405347334) (lf 1925347) (lf 123159530176596))) (node (node (lf 1140924421) (lf 106114751783057) (lf 12396576851988690042896) (lf 8523833403)) (node (lf 117108525670533) (lf 106115288703145) (lf 123709622509769) (lf 3293515)) (node (lf 6509830161) (lf 140200551833775) (lf 1144037465621479638) (lf 109962437656616)) (node (lf 101716705222823) (lf 40136939708425) (lf 17114718383) (lf 101716705222823)))) (node (node (node (lf 1204357) (lf 1925307) (lf 1695939) (lf 811059)) (node (lf 1171471) (lf 12148170899) (lf 5839151123) (lf 1148555359906676926)) (node (lf 118209782145171) (lf 4362575931) (lf 6510321755) (lf 3187075)) (node (lf 1351717) (lf 869299194305052832) (lf 1892579) (lf 116560447045686))) (node (node (lf 10000375941) (lf 15906349229) (lf 15906513101) (lf 1859763)) (node (lf 3422740499) (lf 9002857885867424759972) (lf 119311307530389) (lf 3195173)) (node (lf 33537051025429) (lf 106115557073053) (lf 123709890863261) (lf 92369446043676)) (node (lf 30239321546759) (lf 13490495621) (lf 1108016365720846534) (lf 14362894422))) (node (node (lf 11208302727) (lf 16040583343) (lf 16040730831) (lf 7986667575)) (node (lf 5704491029) (lf 105015642742935) (lf 122610110881991) (lf 3277117)) (node (lf 6375858199) (lf 69823216705591) (lf 8523604059) (lf 1597475)) (node (lf 819750800968704134) (lf 127008023060679) (lf 1941709) (lf 123159664394326))) (node (node (lf 4899086345) (lf 106114751766673) (lf 14027448465) (lf 7315628093)) (node (lf 954848892909928580) (lf 105565532881064) (lf 123159866687688) (lf 3318163)) (node (lf 6509830173) (lf 35738221944865) (lf 1843297) (lf 126455112319016)) (node (lf 97318121808009) (lf 114912455614661) (lf 131407143362735) (lf 97318121808009)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 1925339) (lf 2056437)) (node (lf 113261375774854) (lf 837769598330101906) (lf 14698602707) (lf 3187075)) (node (lf 2214780949) (lf 4362575925) (lf 6510321749) (lf 98965710602256)) (node (lf 99517413531813) (lf 1630403) (lf 134156258132164) (lf 15772074038))) (node (node (lf 13221666949) (lf 3288719399) (lf 15906611405) (lf 2007221)) (node (lf 10403111059) (lf 9002857885867424645268) (lf 8117540287063797563540) (lf 3227943)) (node (lf 3394471143134332141588) (lf 864795044384964764) (lf 1826911) (lf 13087506460)) (node (lf 56628540137479) (lf 7822338331541218279556) (lf 1108016365720617126) (lf 17047249022))) (node (node (lf 13355835527) (lf 35737416622121) (lf 16040714383) (lf 16577781975)) (node (lf 46731190509573) (lf 9076653869361651925158) (lf 9076798002144061571270) (lf 3227973)) (node (lf 1318945) (lf 8523341879) (lf 8523604047) (lf 15033172003)) (node (lf 26940786663461) (lf 118211393151111) (lf 1957999) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 12953460905) (lf 123709085556881) (lf 67077457805372)) (node (lf 3691175955) (lf 4228341787) (lf 6376087635) (lf 3228009)) (node (lf 6509830161) (lf 35738154827808) (lf 53332622934048) (lf 105565196386356)) (node (lf 792726454291169416) (lf 972891882211819716) (lf 15906513073) (lf 792726454291169416)))) (node (node (node (lf 2483101701) (lf 7315234853) (lf 6241787981) (lf 2056439)) (node (lf 97317584773257) (lf 29140413874196) (lf 1744981) (lf 3260675)) (node (lf 2147663880) (lf 4094074909) (lf 6510321693) (lf 109960827043856)) (node (lf 11342749829) (lf 46734412161093) (lf 1099008066618687652) (lf 116561118134336))) (node (node (lf 1543577607) (lf 7449468967) (lf 6376005711) (lf 974951)) (node (lf 7748434236364146507923) (lf 531458844581576726) (lf 9003002018649834291348) (lf 3244331)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 53332690001999) (lf 123155772080156)) (node (lf 127005338443943) (lf 47833655336967) (lf 598057) (lf 126457259802696))) (node (node (lf 1122313) (lf 35737416572945) (lf 53331750412305) (lf 1040507)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 3293511)) (node (lf 270353) (lf 106115691372719) (lf 140202833862871) (lf 98967321215016)) (node (lf 3288670247) (lf 8486466154191170060422) (lf 17114718439) (lf 139653412798566))) (node (node (lf 110512261111941) (lf 1466419) (lf 14027399313) (lf 572024230805094462)) (node (lf 712727) (lf 12819325107) (lf 14832853147) (lf 3309933)) (node (lf 123708011454621) (lf 106115691389089) (lf 123709890896033) (lf 117659824472116)) (node (lf 483373) (lf 972891882211819656) (lf 130857723101360) (lf 483373))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 1679555) (lf 974899)) (node (lf 112710479126669) (lf 3691405331) (lf 6107603027) (lf 1148555360443678942)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3309935)) (node (lf 319523) (lf 7121298999747529801888) (lf 1013431976446263456) (lf 105565330604086))) (node (node (lf 10000343173) (lf 12684992677) (lf 7315496973) (lf 2056403)) (node (lf 7674638256168252833928) (lf 103915996881045) (lf 50583239688212) (lf 3277077)) (node (lf 119857237680274) (lf 103916399665309) (lf 121510733455517) (lf 15771762704)) (node (lf 810742502202318980) (lf 112713432342661) (lf 61029808136231) (lf 139650862661696))) (node (node (lf 4765048839) (lf 11745419407) (lf 7449862223) (lf 8523800631)) (node (lf 46732801122323) (lf 101717107859607) (lf 531476438915366934) (lf 3211569)) (node (lf 6375612439) (lf 69823350956079) (lf 8523620447) (lf 12080021539)) (node (lf 127005875364007) (lf 118211393167559) (lf 2056427) (lf 126458065109076))) (node (node (lf 2751537157) (lf 12953460911) (lf 123709085573321) (lf 17114816731)) (node (lf 117110136348821) (lf 105565532897460) (lf 123709622493385) (lf 3342667)) (node (lf 6510092321) (lf 1144019871287689390) (lf 1144037465621479630) (lf 116559507521576)) (node (lf 97318121824393) (lf 44535120453641) (lf 16040714415) (lf 97318121824393)))) (node (node (node (lf 1597573) (lf 128655344124076) (lf 1794255) (lf 679987)) (node (lf 96216999387271) (lf 12550856883) (lf 14430150867) (lf 1148553160883421374)) (node (lf 118209782145159) (lf 4094124085) (lf 53332555816989) (lf 3219847)) (node (lf 29140078370853) (lf 869299194036617376) (lf 15906660517) (lf 117659958689846))) (node (node (lf 11074117765) (lf 15906218125) (lf 14832738501) (lf 1728691)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 121510599237829) (lf 3227941)) (node (lf 33537319477269) (lf 103915996946589) (lf 121510330736797) (lf 98966515908636)) (node (lf 56628540153895) (lf 14295867589) (lf 1108016365720846502) (lf 15033983072))) (node (node (lf 13355786375) (lf 16040452239) (lf 14027448463) (lf 17114783975)) (node (lf 3556941829) (lf 135802505322647) (lf 119311441649815) (lf 3309885)) (node (lf 279240770828025870) (lf 8523341883) (lf 69825364418639) (lf 13422362659)) (node (lf 1035923583082487942) (lf 118210990497927) (lf 1941677) (lf 126458199326806))) (node (node (lf 4899282953) (lf 12953460909) (lf 123709085556937) (lf 8188166236)) (node (lf 954862087049461892) (lf 1531963) (lf 123159866671304) (lf 3309923)) (node (lf 53328528777233) (lf 35738289143856) (lf 53332690051153) (lf 15771959336)) (node (lf 101716168319113) (lf 119311039013063) (lf 9372022478413690945710) (lf 101716168319113)))) (node (node (node (lf 106662426886276) (lf 3288702989) (lf 1053962173398220994) (lf 2007267)) (node (lf 44531361898505) (lf 1482805) (lf 14430134419) (lf 3195139)) (node (lf 17593662603272) (lf 4362575917) (lf 53332555767837) (lf 100065222246416)) (node (lf 11611218085) (lf 1728707) (lf 134156258132132) (lf 139650191573046))) (node (node (lf 13221798021) (lf 4228259887) (lf 8707854109071898083468) (lf 16443416757)) (node (lf 12013723795) (lf 1499191) (lf 9003002018649834406036) (lf 3309863)) (node (lf 3394471143134332092428) (lf 1564735) (lf 53332690034775) (lf 109961632350236)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 9076870067985174806694) (lf 116561655005256))) (node (node (lf 11208417415) (lf 35737416622097) (lf 8781650092566125265038) (lf 16577781943)) (node (lf 46732801187861) (lf 9076653869361651925142) (lf 8191327264458147414166) (lf 3293509)) (node (lf 270365) (lf 8523341871) (lf 123710025195735) (lf 15435874339)) (node (lf 22542605918217) (lf 127008023044231) (lf 69826438291535) (lf 15772418144))) (node (node (lf 110512261111943) (lf 11879653521) (lf 14027432081) (lf 7248511036)) (node (lf 5838659603) (lf 12819341499) (lf 14967087323) (lf 3342697)) (node (lf 6510092321) (lf 106115691421873) (lf 53332622835744) (lf 13087703092)) (node (lf 828755251310133384) (lf 7969930299079227113608) (lf 15973843152) (lf 828755251310133384)))) (node (node (node (lf 4630585349) (lf 7315365933) (lf 7315529805) (lf 2023651)) (node (lf 6493974569610265067656) (lf 32988905898004) (lf 51132995624981) (lf 3293443)) (node (lf 2147647496) (lf 4094009373) (lf 6241820749) (lf 116557896908816)) (node (lf 99517413499013) (lf 46734143692805) (lf 134156257886372) (lf 117660629778496))) (node (node (lf 2617319431) (lf 7449600047) (lf 7449747535) (lf 974935)) (node (lf 1220629) (lf 531454995955236886) (lf 1761367) (lf 3260715)) (node (lf 8117414157133615939724) (lf 35738356211759) (lf 69825498701911) (lf 126454307012636)) (node (lf 100616656707719) (lf 56630687948871) (lf 197918938693672) (lf 15772221512))) (node (node (lf 1140924423) (lf 11215841098488869093392) (lf 53331750395977) (lf 1007707)) (node (lf 117108525670547) (lf 106115288719541) (lf 9076798001593970114710) (lf 3342663)) (node (lf 532513) (lf 140200686117047) (lf 140202833862863) (lf 100066832859176)) (node (lf 3288670245) (lf 8486466157489704943750) (lf 16040911055) (lf 17047576702))) (node (node (lf 110512261177481) (lf 3691421747) (lf 15101206673) (lf 572024230804963390)) (node (lf 3691175943) (lf 12819325083) (lf 14967070931) (lf 3342701)) (node (lf 123708011454609) (lf 106115691323553) (lf 1013431976714764496) (lf 123157382692916)) (node (lf 483375) (lf 972891882211803272) (lf 15973613744) (lf 483375))))) (node (node (node (node (lf 1161947396767268868) (lf 1532079) (lf 1794253) (lf 1007699)) (node (lf 112711552966797) (lf 12282405043) (lf 5704933395) (lf 1148555360443678910)) (node (lf 5838921751) (lf 1548349) (lf 1810525) (lf 3342703)) (node (lf 417827) (lf 869299194305118384) (lf 1013430876934635680) (lf 13087719478))) (node (node (lf 11074084997) (lf 11611185293) (lf 14027432133) (lf 2056371)) (node (lf 1204243) (lf 134702322458773) (lf 121510599237843) (lf 3293467)) (node (lf 119859250946194) (lf 106115557138605) (lf 123709890928845) (lf 139647641436176)) (node (lf 1368103) (lf 14295834821) (lf 131407143297191) (lf 13423370312))) (node (node (lf 9597689991) (lf 16040452263) (lf 14027448519) (lf 7986798679)) (node (lf 1946329093) (lf 135802102669479) (lf 531472590289027094) (lf 3244337)) (node (lf 6375858209) (lf 8523358271) (lf 69825364451415) (lf 12214255651)) (node (lf 127005338427527) (lf 127007486189767) (lf 1941613) (lf 15772319828))) (node (node (lf 4899020805) (lf 106114751766697) (lf 14027448521) (lf 17114816699)) (node (lf 117110136283269) (lf 101717040857256) (lf 123159866687700) (lf 3211601)) (node (lf 2214830097) (lf 1144019321196298414) (lf 1144037465621446862) (lf 117659019165736)) (node (lf 101716168335497) (lf 5436416069) (lf 140203773452495) (lf 101716168335497)))) (node (node (node (lf 1204359) (lf 1417261) (lf 1925327) (lf 549504032302579762)) (node (lf 113809185431687) (lf 12282388627) (lf 14698586323) (lf 9408965512754617893054)) (node (lf 100065692762246) (lf 35738221977645) (lf 6241869909) (lf 85771570872336)) (node (lf 29139809902597) (lf 869298094524989600) (lf 15235326117) (lf 123157516910646))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 15906480325) (lf 9224480056518695862450)) (node (lf 12013707411) (lf 9002839869819446395028) (lf 121510599237781) (lf 3309861)) (node (lf 51129505521685) (lf 864795044787683484) (lf 1008927827197264028) (lf 100066027552796)) (node (lf 30239724199943) (lf 13758931077) (lf 1071983720075411622) (lf 15436636262))) (node (node (lf 10134610055) (lf 8781505959783715618958) (lf 14966972615) (lf 17114783959)) (node (lf 5704425477) (lf 135801968320663) (lf 135804250415255) (lf 3178821)) (node (lf 423372451980984334) (lf 4228309039) (lf 6376054863) (lf 14227767331)) (node (lf 1035927981531652230) (lf 127007083520135) (lf 15906480301) (lf 15772336214))) (node (node (lf 79791760605864921497911300) (lf 11879686289) (lf 14027432137) (lf 8188166204)) (node (lf 1237015) (lf 4228358203) (lf 1794139) (lf 3342691)) (node (lf 53330676293661) (lf 35738289143840) (lf 53332690051105) (lf 139649252048936)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 16040960209) (lf 6789194545579406164104)))) (node (node (node (lf 1089541) (lf 7315267629) (lf 1679437) (lf 2007251)) (node (lf 2951623176328392572936) (lf 32988906012708) (lf 14698569875) (lf 3227907)) (node (lf 2147663892) (lf 4362575901) (lf 6510321741) (lf 105562780467216)) (node (lf 99517145063557) (lf 1859779) (lf 129757540286628) (lf 13087801408))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 1695823) (lf 2023543)) (node (lf 14161207443) (lf 279253416822489110) (lf 9002984002601856041108) (lf 3162411)) (node (lf 88521223397525) (lf 35738356244535) (lf 69825498701915) (lf 116558702215196)) (node (lf 100617059377319) (lf 47834058006599) (lf 843849) (lf 117661166649416))) (node (node (lf 13355901063) (lf 35737416605737) (lf 1712209) (lf 16577650871)) (node (lf 46732801122309) (lf 9076626847213796245654) (lf 9076798002144061571222) (lf 3342661)) (node (lf 4362346525) (lf 106115691405495) (lf 140202833862875) (lf 1925155)) (node (lf 2751782949) (lf 7896134315035445444742) (lf 69826438291503) (lf 139653010145376))) (node (node (lf 92918464454789) (lf 12953460881) (lf 15101206729) (lf 2089087)) (node (lf 188423) (lf 12685107379) (lf 14832853203) (lf 3178861)) (node (lf 106113677893777) (lf 106115691421857) (lf 53332488618016) (lf 109963242962996)) (node (lf 828759099802173576) (lf 936859236700815496) (lf 15973843120) (lf 828759099802173576)))) (node (node (node (lf 2483200005) (lf 11879686309) (lf 6241755205) (lf 2023635)) (node (lf 7674638247921714299016) (lf 99517816152213) (lf 50583239802948) (lf 3326211)) (node (lf 10404369013426366930962) (lf 95507501207548606221221916) (lf 6241820701) (lf 117657408552976)) (node (lf 12148121765) (lf 1459208065542299652) (lf 1892455) (lf 123158187999296))) (node (node (lf 4764803079) (lf 11879702695) (lf 5436465167) (lf 974903)) (node (lf 1946329107) (lf 531458844581478422) (lf 52232641372183) (lf 3309867)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 6510338135) (lf 15771861020)) (node (lf 127005875314855) (lf 47834057990151) (lf 1941739) (lf 139651399532616))) (node (node (lf 2751537159) (lf 106114751783081) (lf 53331750395921) (lf 1007675)) (node (lf 117110136283283) (lf 101717107974313) (lf 123709622509781) (lf 3195211)) (node (lf 794657) (lf 140200686117039) (lf 140202699612375) (lf 105564391079976)) (node (lf 97318121824421) (lf 1646665) (lf 16040911023) (lf 97318121824421))) (node (node (lf 756683911430455428) (lf 3959857203) (lf 8265082710607389065360) (lf 572024230268092478)) (node (lf 5838659591) (lf 16845889723) (lf 16846151899) (lf 3211631)) (node (lf 105563922071696) (lf 106115557171377) (lf 8302034753247350751392) (lf 126455917625396)) (node (lf 1342104577880981538) (lf 745549) (lf 15839396016) (lf 1342104577880981538))))) (node (node (node (node (lf 1106053) (lf 1925295) (lf 1925325) (lf 1007667)) (node (lf 918828891648401540) (lf 12550840499) (lf 6107619411) (lf 1148555360443547838)) (node (lf 47832446984199) (lf 35738222026805) (lf 53332555817045) (lf 3252619)) (node (lf 811043) (lf 869299194305118368) (lf 194620404031522) (lf 109963377180726))) (node (node (lf 13221568645) (lf 15906218149) (lf 14832771277) (lf 1859795)) (node (lf 5570207763) (lf 6936804533563976614036) (lf 119311307530437) (lf 3178789)) (node (lf 1286173) (lf 106115557138589) (lf 123709890928797) (lf 10469269532)) (node (lf 30239724216359) (lf 117111478853765) (lf 135805189808295) (lf 14228676692))) (node (node (lf 10134560903) (lf 12819226767) (lf 14966989007) (lf 7986798647)) (node (lf 3557007381) (lf 105015642841239) (lf 531476438915268630) (lf 3178813)) (node (lf 6375530511) (lf 4228341815) (lf 6376087639) (lf 12885426211)) (node (lf 127005875298439) (lf 113812943986823) (lf 200118431744044) (lf 139652204838996))) (node (node (lf 2751602697) (lf 11879686313) (lf 15101206735) (lf 16846119099)) (node (lf 810733704834072708) (lf 105565532897448) (lf 119311374647496) (lf 3293521)) (node (lf 4362346525) (lf 1581121) (lf 1144036915530088654) (lf 123156577386536)) (node (lf 101716705222821) (lf 5436416009) (lf 140203773452463) (lf 101716705222821)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 1794243) (lf 2023669)) (node (lf 95667176464518) (lf 12550824083) (lf 14295916691) (lf 3162371)) (node (lf 117657878806662) (lf 35738221977629) (lf 53332555767885) (lf 92368640737296)) (node (lf 10773096719422698307588) (lf 1614019) (lf 15906414757) (lf 126456051843126))) (node (node (lf 11074183301) (lf 1433647) (lf 13758931085) (lf 2007253)) (node (lf 14161191059) (lf 9002857884217955877012) (lf 9003002018649834406084) (lf 3211559)) (node (lf 51131384602653) (lf 851282596235411612) (lf 995415378645057692) (lf 105563585773596)) (node (lf 56628540203047) (lf 14295801989) (lf 1108012517094375590) (lf 1925315))) (node (node (lf 11208351879) (lf 1450033) (lf 16040714439) (lf 17114783927)) (node (lf 5704687637) (lf 7010591510958326464662) (lf 122609976533143) (lf 3195205)) (node (lf 423372451980951566) (lf 69823216672815) (lf 8523604055) (lf 14362001443)) (node (lf 1384489) (lf 127008023109831) (lf 15906480301) (lf 139652339056726))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 15101206733) (lf 8188035132)) (node (lf 188435) (lf 4094124083) (lf 6376104027) (lf 3211625)) (node (lf 4362346513) (lf 35738289045536) (lf 53332622934096) (lf 100067638165556)) (node (lf 828759099802173604) (lf 119311039013001) (lf 16040960177) (lf 828759099802173604)))) (node (node (node (lf 1409359877) (lf 4094009381) (lf 5436448837) (lf 2007219)) (node (lf 2951695242168969052172) (lf 32988906012692) (lf 8043744303020015894674) (lf 3252619)) (node (lf 1476558856) (lf 4094074925) (lf 53332555702301) (lf 13087408144)) (node (lf 12148088997) (lf 1613893) (lf 134155586797732) (lf 109964048269376))) (node (node (lf 1105927) (lf 4228243495) (lf 5436465223) (lf 1040503)) (node (lf 14161240211) (lf 531458844581576742) (lf 9003002017000365523092) (lf 3195179)) (node (lf 86322065875085) (lf 4362592315) (lf 6510338139) (lf 117658213859356)) (node (lf 96218610196615) (lf 56630687899719) (lf 843817) (lf 123158724870216))) (node (node (lf 13356032135) (lf 35737416605713) (lf 53331750412361) (lf 2056315)) (node (lf 83418980840616371454885892) (lf 9076653869361651826838) (lf 9076770979996205891734) (lf 3227975)) (node (lf 6509830173) (lf 140200686117051) (lf 123710025162959) (lf 17046683683)) (node (lf 26940786663433) (lf 8486430125394151096454) (lf 1648378493358686254) (lf 15772467302))) (node (node (lf 110510650499205) (lf 7084346957107568115856) (lf 123709085524113) (lf 572024230805094494)) (node (lf 450583) (lf 16845873339) (lf 16846135515) (lf 3244397)) (node (lf 123705863938193) (lf 106115691389105) (lf 123709890961617) (lf 116560312827956)) (node (lf 828759099802157192) (lf 972888033719779464) (lf 130857723101360) (lf 828759099802157192)))) (node (node (node (lf 4630683653) (lf 12685025453) (lf 7315497029) (lf 2023603)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 50583239802900) (lf 3350935)) (node (lf 120407060603027) (lf 106115557187765) (lf 123709890978005) (lf 123154966773776)) (node (lf 11611185285) (lf 117111747322053) (lf 7449927751) (lf 126456722931776))) (node (node (lf 2617434119) (lf 12819243183) (lf 6375989319) (lf 8523800679)) (node (lf 3556941843) (lf 105015777091751) (lf 531476438915366982) (lf 3326251)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 69825498701903) (lf 139648446742556)) (node (lf 127004935774343) (lf 56630687883271) (lf 1958123) (lf 117661971955796))) (node (node (lf 4899020807) (lf 11879702697) (lf 53331750363153) (lf 8523833435)) (node (lf 99516339626117) (lf 106115288719529) (lf 119311441764553) (lf 3244363)) (node (lf 4362346513) (lf 140200551866551) (lf 140202699579599) (lf 13087604776)) (node (lf 101716168335525) (lf 4899528773) (lf 17114718415) (lf 101716168335525))) (node (node (lf 900799099506311300) (lf 3557187603) (lf 1728595) (lf 572022031244836926)) (node (lf 5838921751) (lf 12550824091) (lf 14967070875) (lf 3244399)) (node (lf 123156108116112) (lf 106115557105825) (lf 1013431976714764448) (lf 15772057652)) (node (lf 1433773) (lf 181425459019852) (lf 1007735) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f760aa833d06d9 0x1f7e1dd8539097d 0xb3e167861f05ad 0xac216bc0cf0229) (w 0xcac153c2a70c2e 0xb4a158c0df0336 0x196433d47e1850a 0x190c3f2c3510fc7)) (q (w 0x1fa624084c28fcf 0x1fae11182250271 0x1fb633586050939 0xd5e1ab835d0415) (w 0x1fbe30086050cf5 0x130626386010981 0x1302263c42f010d 0x33c14b46018a7a))) (q (q (w 0x157c26847f184f6 0xedc26047f38c9a 0x1fde2a187e68feb 0x16562ca86130b35) (w 0x166e30f86290b55 0x1a0a3fcc0ff0229 0xae23fdc61d0c46 0x182c26147fd8c0e)) (q (w 0x185425847ff8c06 0x9ec15c44b18972 0x127a400c1050973 0x193426a48038902) (w 0x201e32c866e900b 0x202632481050989 0x187426c480b8902 0x155c1e184d389a6)))) (q (q (q (w 0x3941d384b489b3 0x203e0638296901b 0x732300c0f90c01 0x1b72408c241057e) (w 0xf2426b48138e16 0x205e32c8676902b 0x19da40cc27b0531 0x144c251481b8c0a)) (q (w 0x207e1cf84ae903b 0x134a410c6590cf1 0xcfc33d48238796 0x208e2ac8822904b) (w 0x82a413c6370cf1 0x5c40c482984ca 0xe7c258482b8032 0x20be138838c905b))) (q (q (w 0x19ea418c33306dd 0x1ba437048338c6e 0x20d60fe83ff0d7a 0x20de2df85e10415) (w 0xaaa41cc1bb05a9 0x20f606e883b8512 0x4a41fc2710709 0xccc16948418796)) (q (w 0x7f434f86be9087 0x211624584b28d7f 0x12fa423c64f05a5 0x120425048498fde) (w 0x213629885729097 0xdba427c21d0415 0xa340094851867e 0x21560da82ce90a7))))) (q (q (q (q (w 0x210242bc35f0415 0x197c33d48418722 0x187431582d490b3 0x217630584a090b7) (w 0x17aa35ec6bd03f9 0x214c16a485f889e 0x214e0de8653079a 0x218624a811f0a05)) (q (w 0x130a431c2710715 0x146409948658fde 0x219e32a82d48267 0x20b2434c27103e9) (w 0x1641fd486b8a56 0xada437c45510db 0x165a438c643067e 0x199c3164873874a))) (q (q (w 0x21de305829690eb 0x175c1ff88130df9 0x21e61a2836e9027 0x1c1c34a487b82c6) (w 0x21fe00286b910fb 0xffc002887d0dbd 0x220613d829490fb 0x19b2441c7070dbd)) (q (w 0x14ec25f4885860a 0x9ec15b48878c82 0x1a7634f869c9113 0x18b234fc2890171) (w 0x1244333888b8516 0x20ee06c883a911b 0x12fa447c28b0415 0x19aa448c4810c82)))) (q (q (q (w 0xd541c348938cb2 0x11142e68412912b 0x225e1c885fb0bea 0x22662fd82210be5) (w 0x82a400c6491001 0xc441b8489b8cca 0x227e07f84c0913b 0x15d2450c0c90e55)) (q (w 0x171433548a388aa 0x127a453c593114b 0x1a5400248a98c0a 0x8f41c246958d2e) (w 0x182c24f46978482 0x19c08c48ab8532 0x22be2488874915b 0x452458c3110cdd))) (q (q (w 0x107c33548b381da 0x70c44782d2916b 0x22e605d84a2916f 0x18b245dc2850551) (w 0x82c45b828b05fa 0x6e410548b78386 0x22fe0678818917b 0x7f2460c26f0705)) (q (w 0x181c14b487f90fe 0x22c418880cf1187 0x231e3ae8759118b 0x22c645883111185) (w 0x230e332828f0c59 0x19aa35cc6b903f9 0xffa464c49f0c0a 0xc7c10546df8dbe)))))) (q (q (q (q (q (w 0xcac191820a9197 0x2336302866e8657 0x16408d48cf893a 0x234e42e829891a3) (w 0xaaa46ac0c90e65 0x33c14c48d78446 0xb5e07b82d691b3 0x8b2450c0cf1141)) (q (w 0x1a438748db8102 0xe5c25048dd80d6 0x190c07b82bc91bf 0x5cc0b4872e91c3) (w 0x2396303867a91c7 0x12473c50f0939 0x2382347c6910d1e 0x144c24f469186a2))) (q (q (w 0x23a6289857091c3 0x1a12475c1690ae1 0x14ec44848ed86b6 0x226e2e1889a9123) (w 0x23660c0818511b1 0x462477c5310ae1 0xa2c18148f181f6 0x23d605d811491e7)) (q (w 0x23de324833d0579 0xad615e86030569 0xaea15ec0650235 0x165a47cc4c50c16) (w 0x32c08d48fb875e 0x23fe303866e91fb 0x2fc08a4901852e 0x24161d784b09207)))) (q (q (q (w 0x241e3b2853b0ed9 0x2426247828d0c59 0x242e3c181bd0eb9 0x1312412c6431049) (w 0x122c26a490d8c92 0xc0417f862c921f 0xc0612c837085ff 0x232a488c3190e5d)) (q (w 0x80419848cb864a 0x59c1b8432d865a 0xd1433d4331862a 0x10a42fa49138a9e) (w 0x90c04849158bf6 0xedc2a784c0922f 0xe1c13088ca9233 0x324396491b8716))) (q (q (w 0xe341348356923b 0x147424f491f870e 0x24003810e9243 0x24962ab84d09247) (w 0x249e248855309a1 0x1954084849309ad 0xd6c2ac86869253 0x19c38c492b8caa)) (q (w 0xca4105492d80d6 0x1c2c36743218642 0x196428e866e8d9f 0x24c60bc838c925f) (w 0x24ce02a805705a9 0x24d62e985d51069 0x72a49bc5890b55 0x18ac42d82d30482))))) (q (q (q (q (w 0x24ee2a787e69273 0xc8249ec2630715 0x24fe1c5838d06b2 0x98c10583211129) (w 0x160a44ac93f04d6 0x15fa4a0c4670aae 0x16ca4a1c5530a42 0x141425849458766)) (q (w 0xd64135820a928f 0x25261c3838d06aa 0x201a4a5c1c305a1 0xd54105494d8a0a) (w 0x254631b87e2929f 0xd6c16849538a9e 0x137448749558c9e 0x8c01282a6921f))) (q (q (w 0x25662e885a892af 0x1ee24adc51d1005 0x7224aec5b90b6e 0x904164895f80a6) (w 0x258e1db84c492c3 0x213a4b2c0bb054d 0x12c2d7484f847e 0x25a631d87e892cf)) (q (w 0x25a24b5c53112a1 0x18a4154496d8a9e 0x18a4156496f8c26 0x11d42fd49718c26) (w 0x1a7634e800492e7 0x25d62c486510b5d 0x25de1828333070d 0x23b24bcc2631195)))) (q (q (q (w 0x254a476c6110c1e 0x71c16a497b8666 0xe2c1ac88ca92fb 0x1904489497f871a) (w 0x260e17983629303 0xab21b0c36110ad 0xb4242bc6310342 0x90416a4985848a)) (q (w 0x252a4c3c2850fc2 0x194c3f0494b8ca6 0x1f844c389829313 0x235e46b82ac9307) (w 0x18b24c5c5591009 0xc54497498d85ee 0x190432c8912931f 0xa144c182aa9227))) (q (q (w 0x26462a787e29307 0x264e1ad864f0fc1 0x12d24cac89b0d09 0x11d41fc4997874a) (w 0x3400380e89333 0x17241d0859081d3 0x25661d989589337 0xcba4cec0d31241)) (q (w 0x1a12102c1ff040a 0x16242d4499f8c4a 0x268e11085929343 0x226a4d2c3150e59) (w 0x269e34586870bc2 0x1a1a4d4c3150e65 0x220c36849ab8666 0x2522368c39d07fe))))))) (q (q (q (q (q (q (w 0xe32441c97f12f2 0x1a2a4a4c32504d6 0x131a344c6890c32 0x13c48b44c7805a) (w 0x17ae2df85ea8d17 0xf5a1edc39107b5 0xe441ea43d78722 0x125e1c9849687ab)) (q (w 0x13621d8c38f0761 0xe441ec44d989c2 0x217e2df885e87b3 0x6ca48bc2db1325) (w 0x6040c741b38306 0x208e2708822831f 0x23ea439c62f10e5 0x19143ef48fb8c5e))) (q (q (w 0x246607c89188fbf 0x225a47bc10511ed 0x187449c48978406 0x214e1c888529273) (w 0x22da4bcc51911d5 0x19144b148b78ca6 0x1a6e34d800492c7 0x12349c6930009)) (q (w 0x1ad40fe40058d32 0x1ad635b81fc8d33 0xffa0fec6bb03f9 0x1b841ff46b78dba) (w 0xffe37183fe8d77 0x161a36ec6ed0b0d 0x1c2434c45878dd6 0x1aa638586a88d33)))) (q (q (q (w 0x1ad2349c70b0d25 0x1c2c35b46b58e16 0x1aae38386aa8d6f 0x1b5a358c7070d61) (w 0x1c1c37846d78e0e 0x1638080048dc3 0x1a920fec70103f9 0x1ba436946a58dd2)) (q (w 0x1b6637486d88da7 0x1a6a371c6e90dcd 0x1ba435d469b8dd2 0x1b9e3d780128d77) (w 0x4a204c4090025 0xe3c00943938726 0x1ba63a48012871f 0x4a1c8c3910025))) (q (q (w 0x100c0094395872a 0x103e20780128807 0x4a375c75f0025 0x1e9c00946ed8f4a) (w 0x1c063ca80128de3 0x4a383c7b10025 0x1e1400947098f52 0x1d263d680128e17)) (q (w 0x4a3afc7ab0025 0x1c5c00947738ee6 0x4e39880128e2f 0x104a008c0110825) (w 0x3c209400b8016 0x104e0c386dc801f 0x20022c3c1870b0d 0x9f443f46dd867a))))) (q (q (q (q (w 0xa5c0c6873184fe 0xe941fd47858536 0xea41fd479588ea 0x41415c47a588ea) (w 0x194c2d747a7867a 0x17ca3d5c1bd0f53 0x3a3d6c5c908de 0xa5a3d7c5550ab6)) (q (w 0xd8442347b184f6 0x25fe1a2836c90ff 0x1a524c9c5d90be9 0x130c26084890772) (w 0x15342a386ba935b 0xd1419e87928a9b 0x26c60ca82ac935f 0x26ce18883150e55))) (q (q (w 0x26d62ad84670af5 0x1f724dbc33d0f0d 0x6f42d547dd862a 0x16244ddc5d91373) (w 0x9a44a749bd8c9e 0x253e1c6838704c2 0xaa24dfc2790571 0x120c43e49c1805e)) (q (w 0x32408d487d890a 0x217642e82969387 0x82a4dfc0f7137d 0x1a52130c26904c2) (w 0x3dc15c49c581e2 0x272607b8114938f 0x15c242cc53510b1 0x107c25149cb8a6e)))) (q (q (q (w 0x273e14182b8939b 0x3bc08a40f181e2 0x141c4e549d18182 0x274e0a888b28a0f) (w 0x22ea4eac5350ae1 0x182c15c49d785b6 0x1600286a293b3 0x462285c50b13a9)) (q (w 0x150c33f46a381ee 0xf0c3f949d586a2 0x277605e869a93b7 0x2c00780110e01) (w 0x278630382b693bf 0x1f6c005800f0e0d 0x2796282849e93c7 0x19ea4f3c2db05a5))) (q (q (w 0x19842a189e98696 0x27b607a811893d7 0x3ec4e249ef80ba 0x27c60358118938b) (w 0x27ce39983c90e75 0x15d24fac10b0e0d 0x1b1c18e49f78a22 0x27e62a085728d8f)) (q (w 0x27ee07184df0965 0x19ba4fec34106dd 0x18cc40649ff8cba 0x8cc11a8678901b) (w 0x8cc11a867e9403 0x281605d811a9407 0xb9a372c6b70dc9 0x281e15382af050a)))))) (q (q (q (q (q (w 0x2802372c6e508c1 0x2786119823113c2 0x282632883c909a1 0x282e14282db0555) (w 0x283624584df09a9 0xd6c1c28325134d 0x8c415a4a0f85b6 0x8443394a118466)) (q (w 0x27fe18489fe9427 0x15c2002c00501ad 0x33408d40d782ba 0x1a543624a1580c6) (w 0x285e2ec85fa8d8b 0x1a2250cc35b0709 0xf242d44a1b8bb2 0x12da50fc5d9143b))) (q (q (w 0x10ec33b4a218916 0x27ea511c53f0ae6 0x279a4fdc6330916 0xcc1c749e7850a) (w 0x289e035811a944b 0x28a6184833706d9 0x284a24dc49b0c19 0x17643464a13842a)) (q (w 0x122c26f88149457 0x28be2a18950945b 0x16c2518c65513cd 0x12da519c64d0bb2) (w 0x45251ac48b01c6 0x14c42694a378292 0x5242b84a3981da 0x277e3d089de9477)))) (q (q (q (w 0x175a51ec6570d19 0x9d43924a3f8dfe 0x290e07b82ba9483 0x14b2522c53707fd) (w 0xe42523c4b50856 0x106c3f64a498022 0x1be42e34a4b882e 0x293e20d8a4d8d76)) (q (w 0x15c2528c7050bad 0x196c3374a538a22 0x295e2ec85aa94ab 0x296612882550d79) (w 0x16aa52dc34306dd 0x269a52ec5dd0386 0x193c1ad8a0f04d6 0x2c0078708941f))) (q (q (w 0x175a52fc7cd0022 0x298633d867d0c7e 0x176426d86270b51 0x18843464a638792) (w 0x298c2d4896114cb 0xf2432885d91466 0x18cc06e899692c3 0xf2c08584d69467)) (q (w 0x19845304a638caa 0x1adc41a86fd0672 0x1bf6241849c8673 0x17fe33f85ff0cf9) (w 0x265233ec357134d 0x19fe135826306ae 0x18cc19380e31415 0x29862ec8914932b))))) (q (q (q (q (w 0x2822533c5d90cfe 0xe12504c4df0916 0xf241fc4a698666 0x274450a869494d7) (w 0x3c51249ef93de 0x289628c8570942b 0x29b629f85350d75 0x278e3ed801113c5)) (q (w 0x82a537c45d0ae9 0x15ca538c26b04c6 0x3940094a7388be 0xf2c5244a7581c6) (w 0x3741c84a498786 0x29e6245880c94ef 0x134a53dc31306e1 0x29d253ec0ed0792))) (q (q (w 0x9140e44a7581ba 0xfc253fc5af0b52 0x12d2540c3f9004e 0x27041554a8381ba) (w 0x2a1602383f29383 0x2a1e1e5810b09a5 0x1a12544c4930725 0x10d452f4a8b8bc2)) (q (w 0x2a3e02f8118951b 0x24824fec25313f9 0x28441b74a918192 0xaea549c33d1423) (w 0x3dc54ac183030a 0x3dc19e82b8952f 0x27e622b89f89533 0x171c1ce86d30df1)))) (q (q (q (w 0x127c10d801f1537 0x2a7e0e681f0953b 0x1a6c4e281b10575 0xdc2550c6bd0d72) (w 0x6d41684aa384ae 0x2a9e0ca81f6954b 0xad250fc64d143d 0x2a82554c0f7067a)) (q (w 0xc443364aa18c8e 0x2ab622783d69557 0x15422684cf07a9 0x2ac60588124955f) (w 0x29ca559c53d0ae1 0x118c2c14a7382e2 0x2ade0268090956b 0x12fa55cc44d07b5))) (q (q (w 0x194c4be4abb8a62 0x192c2ec867e92fb 0x2afe2e28594957b 0x17f24b3c04912cd) (w 0x150c4bc4ac18b92 0x9142d281ca9587 0xd5c1c34ac580ae 0x5444774ac79292)) (q (w 0x2b2e29e89689593 0x1da2566c10512d1 0x2b463b08acf8b6a 0x130a569c9710b2d) (w 0x1b341ce4ad58c76 0x123425b46cd8d1e 0x2b6629e856e95af 0x2b6e2e5819d0b25)))))))) (q (q (q (q (q (q (q (w 0x2b760b1853d0ae5 0x1f8a56fc5890b25 0x9244c24ae18c82 0x2b8e24584d6930b) (w 0x1baa572c0d90dd5 0x72a573c0e501ba 0x3f434e4ae980a6 0x1b7c1ff89ad01e6)) (q (w 0x5d4130838c95d7 0x2bb635586de84c3 0x1db2577c48b095d 0xe942574af18a86) (w 0x13744224af389c6 0x213e1aa884e908b 0x72a57ac0f912d9 0x2be61678af7847a))) (q (q (w 0x17f2427c84f1175 0x37c42b4afb88ea 0x2bfe0858ae295fb 0x15c2572c0df15c9) (w 0xdc2580c5090a66 0x209a509c3131426 0x118c2bd48278cb2 0x160a582c5571607)) (q (w 0x127a583c4e108ea 0x2082278c4ef09e2 0x20ba584c5d10666 0x18f415c482f85c2) (w 0x16243164b0b84f6 0x12bc01884b2961b 0x270e0b489c2961f 0x452588c1690ae9)))) (q (q (q (w 0x32440e4b13818e 0x2c562f08688903b 0x146458bc53d11d5 0x11d4270857a9633) (w 0x3841d384b09637 0x2c7e23d8580963b 0x1794590c3c50b51 0x17643414b238c96)) (q (w 0x194450e4b258c96 0x2ca62ad8688964f 0x194426b4b2b8bbe 0x2cbe11381a2965b) (w 0x7ba40ac6511029 0xae2598c27105c2 0xa5a599c0f70666 0x21ca59ac0c70632))) (q (q (w 0x5cc2b84b378b12 0x2cee13d89c69673 0x2cf6259842b0969 0x462523ca470965) (w 0x9641b740938126 0x209632c8824967f 0x2d0632183511675 0x13525a1c1790b01)) (q (w 0xdba5a2c4d100aa 0x1fc25a3c33d02c6 0xec42cb4b498622 0x2d36298857a9697) (w 0x16425a7c0690231 0x9cc2fd4b51874a 0x2d5607f811896a7 0x265a5abc53b1049))))) (q (q (q (q (w 0x18f43fe49978c5e 0x2d660d282b48ffb 0xfea091c4ff0245 0x188c5a244ff88ca) (w 0x59c1b646198c32 0x2d760a9811496b7 0x11ac2be4b5f8192 0x2d8e2ac8b0696c3)) (q (w 0x2d9619e815b06d9 0x1e9a5b3c2710bf9 0x19c08d47a78c7a 0x12c25b5c0c916d3) (w 0x15642bd4b6d874a 0x2dc624784b296df 0x165a5b9c48f132d 0x198c2814b758b12))) (q (q (w 0x11243444b778aaa 0xf242d84b79888e 0xc4414a4b7b8ca2 0x2dfe04180a296fb) (w 0x11942fd4b8188e6 0x203e13d880e9707 0x21be08d886f0ae9 0x11945c2c3a507e1)) (q (w 0x6242ca4b878786 0x2e2e2ef85fa9713 0x12725c6c3d709a1 0x58c1b64b8f8a22) (w 0x2bbe1d28aee9723 0x16425c9c49109a9 0x18543138597165e 0x2e5e23a83fa972b)))) (q (q (q (w 0x1a325ccc53d097d 0x195416c4b9b9062 0x2e7e0de82d4973b 0x2e8614286310559) (w 0x68a5d1c16306e1 0x47c05c4ba5844a 0xaaa5d4c495174f 0x65c5d04bab85ba)) (q (w 0xc441b64bad85ba 0x2ec63ff82ba975f 0x3c00580110de1 0xf4c5444bb38f8a) (w 0x2a2632884d309aa 0x2ed60cb82870551 0xb42414c25d1051 0x12042624bb78ca6))) (q (q (w 0x113c02583da9773 0x16a25ddc3f107f6 0x19441ea4bbd8c96 0xffa5dfc5ab0b5a) (w 0x28b25e0c42109de 0x194c4454a2d8ca2 0x176432585b09117 0x2f1601981a29787)) (q (w 0x1a725e3c5890f55 0x233a5e4c0c301aa 0x11ac0074bcb8a22 0x1ffc15c4bcd88c6) (w 0x2f4607f8bcf8c92 0xa5a5e9c1531625 0x18bc57747318e62 0x2f5618b866e95df)))))) (q (q (q (q (q (w 0x130a5ebc1610ae5 0x120431d8bd981f2 0x207e292881e97b7 0xc5c14a82190ce5) (w 0x6040c28b7c97bb 0xd144324bdf8e86 0x2a925f0c54f0c6e 0x253425b4aa586b2)) (q (w 0x18cc07289b0929b 0x20e608588389363 0x29e25f1c1550229 0x5b45124a7989be) (w 0x1d5c4c7874697cb 0x23425f3c35f06aa 0x1d1c0fb88d182ce 0x18c415488cb043e))) (q (q (w 0x1c9c0cb8be70416 0x1d5406e80d90e9a 0xa143f089870176 0x18c44e04be985ba) (w 0x7dc5f3820b043e 0x37c011874d0e4e 0x2fa437489b1032a 0xb544c387e10376)) (q (w 0x261e16e82850eaa 0x2f9e0ca802303e5 0xd843a38be10ead 0xa941518191109e) (w 0x11c3a781f303ea 0xb245f386e90216 0x2ac07682dd0eaa 0x2f8c13887468547)))) (q (q (q (w 0x37c011872703ee 0xb4402986e9032a 0x261c07680ab0546 0xa8e05d82dd050a) (w 0x1ba4023819703e5 0xb7405582cd17ce 0xd6442a42a58546 0x1d540cb82a91196)) (q (w 0xa8c30782dd050a 0x244c3a342a5854a 0x19543ab874f054a 0x256a151c2a30c9e) (w 0xa8c5d642a58192 0xb2629884c28547 0x25fa427c1c3126d 0x16dc3a0493782b6))) (q (q (w 0x1774427495b8546 0x256e4ad87530ca6 0x1d3a4c3c3c912e9 0x18dc31d8757143e) (w 0x13842a1875097c3 0x19dc23f853109a2 0x1d5c2e886590c1a 0x6141e48a1f0b52)) (q (w 0x16245f08653030e 0x16e43a585b70ea6 0x164428288a497c7 0x1d441d28af317cf) (w 0x11fc240853b0e9a 0x1d5c32c860d0cee 0x61c0c285d10bb2 0x199c0084be98b12))))) (q (q (q (q (w 0x6742e486e90416 0xe9443985910342 0x195c30684810e9a 0x256c0c38755030a) (w 0x16ac0e38be10c62 0x194c2c485a9078a 0x16dc3a985b90e96 0x1d5a4adc2a30e82)) (q (w 0x12fc32c85310ff6 0x256c316847f0c1a 0x6145f485a90766 0x16245f08653030e) (w 0x16e43a585b70ea6 0x1d043188be30e9e 0x452151c2850546 0x206c261495b82ba))) (q (q (w 0x2f862c48a1e9037 0x1ba25f1c1050575 0x1ba6005800f0022 0xa8c3a2863d152d) (w 0x2a5e0a889c88547 0x265a54ac0ff1529 0x2fae2458be989be 0xec250ec5891439)) (q (w 0x14ec33b4bed885a 0x14444014bef8cb2 0x28ce2478a3297e3 0x2efe2d68445177d) (w 0xb84318831f1769 0x2fce0b2811a976b 0x252446583571279 0xd6c431493d958e)))) (q (q (q (w 0x16ac22783d490c7 0x2b1e1518bde9293 0x1d5429585230dd1 0xe9431784b68dd3) (w 0x16dc5b3874097bf 0xe942c885890ea6 0x119433585c50c5e 0x11fc5ef85050dd2)) (q (w 0x2b1c3a381870c1a 0xa6406387270176 0xa8c3a18181030a 0xf52374c74d0e96) (w 0x16ac0fa85db12ce 0x16240de8bc704e2 0x16d42dc87530e82 0x25243d5496787ba))) (q (q (w 0x12ec4b386e89293 0x2f9a374cac70e8e 0x16d43a58bdf074a 0x183c30d86530ea6) (w 0x60414c80bb0dd2 0x1d0c306847f0e9a 0x1ba60c281870546 0xe945ef858917cd)) (q (w 0x16dc3a587530c5e 0x1d0405d89678b72 0x60437482df0532 0x1d0c306847f0e9a) (w 0x1d1c0c281870546 0x2f8c3a246e9958e 0x1ba60c281830dd2 0x2e0a559c15d1565))))))) (q (q (q (q (q (q (w 0x14c43434b838bbe 0x3e41ad864f0986 0x181432b8a950e8a 0x2b1c3a386590eae) (w 0xa2c16846e98dd2 0x1d0c46c86e8952b 0x61414c46e98546 0x2f8e15187430302)) (q (w 0x16125f3c3050709 0x138c2c24bf5888e 0x5742b94bf788ea 0x213e329884e97f3) (w 0xaea374c63b0dd1 0x11bc2fe4bfb8c7a 0x2ffe31784b297fb 0x23643a6852709ba))) (q (q (w 0xc6439386e90e9e 0x1d0c0c28181052a 0x11fc4b347278546 0x196431b81870c1a) (w 0x1d0c46c874d030a 0xb7c53448d98546 0x1a442a187450fc6 0x60c46c874104e2)) (q (w 0xa541828ac70e8e 0x11fc39387510302 0x61c15187430c1a 0x2ec31b81850cb2) (w 0x2fa43a5418797c6 0x33c3a6848b0b6a 0x17643a98be30176 0x61c3ab864d0d0a)))) (q (q (q (w 0xa8c3a186e90e9e 0x1d1431e8a428e4f 0x1d460c2818306b6 0xe1416f89670e81) (w 0x1d143a68295060a 0x2f8c52180bb019e 0x1d0c0c081850306 0x16e43a041818546)) (q (w 0x1d4c50f89bb0e96 0x193431e86390e8a 0x29c40c086e90e9e 0x188431186570cca) (w 0x61c3ab87510e4e 0x60656387470eaa 0x2bba0c1c5c50be5 0x138c3ca418589be))) (q (q (w 0xa8e3198a34830f 0x2bfa374c62f15e5 0x195441c47278caa 0x1d0e26f8b868e83) (w 0x27f23a2c64313a9 0x1384582474782be 0x1d3616d88828e97 0x27823a7c64b14cd)) (q (w 0x18ec5dc47518c86 0x1d563248bb08ea7 0x28aa3abc6411035 0x102c2b247958c96) (w 0x186c2d845618ac2 0x19045f745658b5a 0x16c6203874e8b5b 0x27723a7c51b1495))))) (q (q (q (q (w 0x2852062c181018a 0x2574568481b8022 0x354068831c9073 0x1b360c086cc81a3) (w 0x1be2441c1ab0575 0x11d427348d98dc6 0x96a4b3c57f0b02 0x45a362c1810d8a)) (q (w 0x138c2bd49bb81fe 0x3cc26149d588ea 0x149c0bc858493bb 0x29da4f0c47509c6) (w 0x124426d49fd81ca 0x143424e4a158c9a 0x60434e86cd07fe 0x40c14182ba9457))) (q (q (w 0x146c45a849c946b 0x299e07f87549497 0x1f3a0b5c16b0ae9 0x1e4a534c5430a7a) (w 0x1e2a53bc6370c7a 0x1c32563c63b0c7a 0x29a42b84ad18a32 0x153c1a8886495df)) (q (w 0x289439b4865820a 0x55c0b0870c944b 0x2c008871695e7 0x15fa57fc723001e) (w 0x14a42c04b0597ea 0xa145d54b8788de 0x2ec6189866e9757 0x249a551c16f1545)))) (q (q (q (w 0x19da493c6510792 0x1d5a5dcc65f0a8a 0x130a5f1c0f90a9e 0x19e22a3c0f90a8e) (w 0x1b6c1e04be98ffa 0x184c31384b68db7 0x3e40ad811897df 0x15cc20c857097eb)) (q (w 0x24d60c089348833 0x1a3a3c2c1810f09 0x604349468f8302 0x21f60c0887c8d27) (w 0x1a5234ec1810d39 0x60434d46958302 0x1af60c086bc8d37 0x1ae235fc1810d7d))) (q (q (w 0x60434c46b98302 0x1ad60c086b48d33 0x26b20fec18103f9 0x60419c49ad8302) (w 0x20d60c088348673 0x27ba52cc18114b1 0x60400249ef8302 0x27160c089c4800b)) (q (w 0x2baa550c1811541 0x6043984aeb8302 0x6060c08bc88e63 0x1baa5e4c4571069) (w 0x180c4724c0181b6 0x1a6c35981b28c07 0x300e1a28b9091cb 0x1bfa602c69b0d79)))))) (q (q (q (q (q (w 0x20d237fc5d70d2a 0x26e2603c6e504ae 0x49409e4c098b12 0x89c10e85f69817) (w 0x1b434786a0981b 0x63c34d86ac80db 0x2c007875e8d43 0xffa607c7d30022)) (q (w 0xc844984c118d3a 0x304e0ba83889263 0x124c32a810909a9 0x7d401281ee982b) (w 0x30660638734982f 0x306e11482210711 0x18dc2a583b5097d 0x307e07c8114983b))) (q (q (w 0x3d434a4c2182b6 0x309616e88ba9847 0x19440df83d30b5d 0x14e429986de984f) (w 0x30ae11a85d69853 0xb3c43f81b5111d 0x14740698900911f 0x30be1b0868c985b)) (q (w 0x2e7a618c3991821 0x144459c4b9f8ca6 0x12c401183f29867 0xb744d84c35874e) (w 0x18cc07284b69363 0x25160d28944986f 0x190461cc54f17b1 0x30f60de85b29877)))) (q (q (q (w 0x1f3261fc2710ed5 0x11d42f948039006 0x1daa620c5bd0b7e 0x1eec621c2710b72) (w 0x16ca623cc41188b 0x194c6044c49834a 0x312e288849e9813 0x33c2888b271005)) (q (w 0x16fc6238c0f188a 0x1704208840d080e 0x16f43178b509007 0x29a45704b518b82) (w 0x12ec199835b0fb6 0x31364008790988f 0x1c8a623c333188e 0x14c42b7845f04ea))) (q (q (w 0x3b451684d50f76 0x194413d863d0572 0x28bc3ed4a2d8916 0x1034607833306b6) (w 0x1b9a627c411080e 0xf4c5ff80e101b6 0x1cf444481a50b66 0x18f451685050a32)) (q (w 0x19442458c4f0f22 0x17042df8c4714be 0x303c40187c50666 0x28b62088407081a) (w 0x3b41b2c98b06c9 0x1e4413d863d0572 0x18541998209040e 0x3b45e9873c97ff))))) (q (q (q (q (w 0x183c2bf84d50a4e 0x14c43f14c478c2a 0xd6c3ed8637188e 0x1f6a5ffc33317fe) (w 0x1f34199835b12a6 0x313e02583d4988f 0x1f34623cc471899 0x311a5ffc33317fe)) (q (w 0xd92623c3330976 0x82410382910166 0x1f6c4b584d48413 0x18b4104835b058e) (w 0x311c52f86510916 0x103420385c317fe 0xa4c19985c10822 0x200c3e2837b145a))) (q (q (w 0x16441388bc48413 0x16f4101862f0b26 0x183c2d442918b82 0x17cc1f683eb0b22) (w 0x16f42df8c430f76 0x194c4dc42c78b82 0x826163820886cb 0x2024163c3b30ac9)) (q (w 0xae415a860b034a 0x16a21f6c5bf01fe 0x16fc401c5ab00ae 0xfb43e649b98b82) (w 0x18b405786e687db 0x17042e189c10556 0xdcc1bb89b90c62 0xf02516c2090efe)))) (q (q (q (w 0x1e4236bc6df0dae 0x18d4329865107da 0x2cca1f6c333145a 0xa143c882790c7a) (w 0x826104877f07da 0xfb6307861f1381 0x15d2516c5311599 0x16dc61f416182c2)) (q (w 0x30fe0ac811a97ff 0x24b461f4c4380d2 0x313607b82b4988f 0x5644e44c518356) (w 0x8245ff87d698a7 0x31562a489348413 0x45a62bc1590231 0xb443c84c59819e))) (q (q (w 0x31760d58a6698b7 0x2ba61688ae905a5 0x1eea62fc3471001 0x5ec2c24c6196a2) (w 0x3196325868498c7 0x3b43e289e70521 0x16a41d984c11122 0x31943ed853b0ca6)) (q (w 0x2c9c3e685c30412 0x2ffc3eb85bf0b82 0x13040d282c68523 0xa443c880ff0eaa) (w 0x1f346208c0f0a76 0x103420885c1164e 0x1f5c63287db080e 0x170c2df820917fe))))))))) (q (q (q (q (q (q (q (q (w 0x6943484209988a 0x101e34e86da8523 0xecc3c880ff11f1 0x16ac2d481a5037a) (w 0x170459387cd0c76 0x2f142c844118b7e 0x40c26146db8b26 0x16f423d85f297ff)) (q (w 0x80c10482770b7e 0x16e43dd4203840e 0x1f3213bc7cd0792 0x2d5c3e6486590ca) (w 0x194c32887db0f22 0x17042df85a9177a 0x8243d082030fa6 0x1f4c127887a9883))) (q (q (w 0x1f6c10487a10406 0x12045a887c490f7 0x18ec29e83d5097e 0x26e41d9840d0976) (w 0x310443d82770c96 0x80e3b582030fa6 0x304213bc15b10f1 0x65c2c9487b8872)) (q (w 0xd924dcc5c10b7a 0xada1b2c5c10b7e 0x36437346038c06 0xc54153873d01be) (w 0x1a34199836b060a 0x93c2df85c30c96 0x7840df82090f42 0xad206fc20303ba)))) (q (q (q (w 0xcfc301836f0286 0x93c0d280df0fb6 0x37e10487a10c7a 0x1cf607f89d91011) (w 0x192c32888650fb5 0x17042df80df0b56 0xc441b540df8c7a 0x219610487a1049e)) (q (w 0xcfc3ed864b0d19 0x2d462df85c30666 0x2d4406f88650efd 0xdba06fc2090f42) (w 0x93c13b486582b6 0x2e6a13bc2090f42 0x170c13b87db02b6 0x1e84329824f0b7e))) (q (q (w 0x37e06f87910412 0x192c3ed833f1091 0x16ac3c8863504ef 0x15c1e987cd06ca) (w 0x8243d085c10b7e 0xecc06f85310406 0x15645a387d28b87 0x8243d080df049e)) (q (w 0x1f6c19f86029093 0x1e8431e88490c07 0x69406f85310412 0x19442df85c10b56) (w 0x21241b287909093 0x80c20685c307aa 0x16fc3298c3c8b87 0x16fc2b248498b82))))) (q (q (q (q (w 0x2ef431a8602968f 0x1e445a381a50b52 0x1e842e085bf1092 0x37c29882030412) (w 0x170c2d384108c07 0x16aa208c2030c06 0x1e44324841104ee 0x170c1e483650f9a)) (q (w 0x37c29886030766 0x1e842e085bf0406 0x9cc39140df8412 0x9de0b7836e8407) (w 0x80c10487a1049e 0x80e10487a1068a 0x1e821b2c60f1371 0x1272208c2090dba))) (q (q (w 0x10443bf45c38a0a 0x193c3e6879106ca 0x80e10187db0c9a 0xa5413c827b18b5) (w 0x21721b2c18903ce 0xe5c3e28411819e 0xd942c985950c5e 0x17042de836b0666)) (q (w 0xc4410487a1049e 0x80e10487a10406 0x26e21b2c28505a1 0x80c3bf86038c62) (w 0x18d62da8c608407 0x1f5a391c61705a1 0x209a3c8c0df0b6e 0xd144a847db868a)))) (q (q (q (w 0x1e443b548498a62 0x18c43bf42038406 0x1f144258593019e 0x1e461cb85c10b7a) (w 0x19aa4dcc6ab0d71 0x2f6a5a3c65b0a1a 0x78c0e54b518a62 0x7742c941e38092)) (q (w 0x170610185c10b7a 0x1c125cdc3450fc5 0x18d43eb4bdb8d7e 0x7742ca463581be) (w 0x424421836a987b 0x7341ed86e70622 0x1e94307861700ae 0x7842e0877f1332))) (q (q (w 0x16d43b586030f76 0x78c127840d0b6e 0x37c3eb82070406 0x1f320f1c2090f42) (w 0x77461e84e10f22 0x16dc2da876b0f76 0x80c06f87d70b7a 0x78e3e981e30c6a)) (q (w 0x1dfc1cb83111795 0x16dc3b58603187a 0x37c3eb82030b7a 0x1e840f186350f8a) (w 0x144446240df8412 0x80e32c866c83c7 0x15ba103c5091269 0x2fc55042098a76)))))) (q (q (q (q (q (w 0x16fc2fa440d8196 0x28ba06fc0df0b7a 0x271435c45bd8666 0x170605f8c108b7f) (w 0xe641cd887d093d 0x18d613e82948c07 0x1b9e29f85d30ced 0x1bd23b5c311126d)) (q (w 0x1a4c361477f8d32 0x1e4612d806500be 0x1b7a3d0c9ef0d71 0x11dc2be47bb93de) (w 0x1f3606686d08f8b 0x1a523e9c49d093e 0x294a3ebc6b90352 0x3f434e484382ba))) (q (q (w 0xc2c33648c581e6 0x5c00249998cba 0x310602a83d4945f 0x15d25d7c173175d) (w 0xec47c450f8a1e 0x316e07f8c45807a 0x307a630c6b50d5d 0x31840d94c678176)) (q (w 0x31a62408a4a98c3 0x17e2482c0e11209 0x10ec41a4c6b88f6 0x4143ff87a698db) (w 0x14545374c6f8a7a 0x2b2e0828aca94df 0xdac44481d10529 0x116441a41d184f6)))) (q (q (q (w 0x11541f94c718e8e 0x31d60c4881898e7 0x231434e83bf0989 0x12fc220881698ef) (w 0x143452a4c798a96 0x31ee489876c94ab 0x31f6290852913bd 0x2ee263fc53d0ecd)) (q (w 0x19743364bb98c76 0x6c1f086cc9903 0x6c1f086d09907 0x13c42628117087e) (w 0x127c250841d0fd2 0x168c15a43e18902 0x3216334829a8b47 0x3202643c47507e1))) (q (q (w 0x71c2d743098612 0xd541ac820a9903 0xa6a644c0df05a6 0x27a2645c18b061a) (w 0xbb433d49e98cc2 0x16245de46618cc2 0x1aec2c34c8d8bb2 0x324632782d8991f)) (q (w 0x1b7a1b0c0df06c1 0x3242649c51b0a1a 0xc2c31a4c9586c2 0xcdc1a086b88c6b) (w 0x128420e86cc992f 0x63440c46cd893e 0x181c3354c9981aa 0xae0158ba49937))))) (q (q (q (q (w 0x295a5d2c5d918c9 0x1a1a52bc64b0b12 0x273a64ec64f06b6 0x16242c849cf8206) (w 0xd5e06f8356993f 0x22da105c0df0415 0x37c19548b781be 0x232e06f88ca8657)) (q (w 0x24fa190c0df0641 0x37c3a6493f81be 0x246e06f891a8e9b 0x2a43fc0df10fd) (w 0x37c4a7400b81be 0x247e06f891e929f 0x42007c0df001d 0x37c3d7401181be))) (q (q (w 0x19fe06f867e8f5f 0x29c233ec0df0cf9 0x37c49e4a7181be 0x2af606f8abc927b) (w 0x292244ac0df1129 0x37c1304a4981be 0x20a606f882884c3 0x206a5e6c0df1799)) (q (w 0x37c498481b81be 0x30be06f8c2e9263 0x223a45ec0df1179 0xc9c50540df81be) (w 0x1dca447c78d0e72 0x1a643634ca18016 0x328e303866c8d8f 0x329600580110e15)))) (q (q (q (w 0x329e235846313c5 0x2c008800f0e91 0x32ae2f088ca9953 0x20be1938179105d) (w 0xd5a655ccab0709 0xe2c1c68cad864a 0x32c61ab8386995f 0x32bc12e82651196)) (q (w 0x65c3188ad2995f 0x32ce0da88ca95a7 0x328265ac5cb06ad 0x32e60088cb7801e) (w 0x64c65dc5cb0b25 0x64c2e58594997b 0x193c1b089a6997f 0x2c00886ea9983))) (q (q (w 0xe1c1aa88289987 0x33c3b74387871a 0x331e1888672998b 0x1af2664c6070529) (w 0x1ca2665c307061a 0x33243374ccd862a 0x18c40cb8b74999f 0x334e05d8c2099a3)) (q (w 0x1a7466ac05b0231 0x82a66bc0cd0182 0xf8266cc25f04ce 0x2f4a66dc63b01fe) (w 0xd0441a4cdd81f2 0x338607c8b5c99bf 0x338e31881971849 0x31ca672cbc70fb1))))))) (q (q (q (q (q (q (w 0x31ce08d857300b2 0x4a06fc36101bd 0x339e0058011001e 0x1272674cbad0ef5) (w 0x3c6614ceb9926 0x32960078ca49987 0x1cfa676c3550415 0x18a43d54cef854a)) (q (w 0x3b44b64cf1973e 0x33d611b81b299e7 0x2eda67bca35139e 0x2eec4b94cf9837a) (w 0x4144b64cfb84e2 0x2ed441481f692db 0xd646764cfd832e 0xe6e1cd8c3099db))) (q (q (w 0x30c606080cd0d39 0x1e3267fc20f06e1 0x86414a4ce999d2 0x340e23385809a03) (w 0x33c2682ca0106d5 0x1ac436f485390a6 0x342618282969a0f 0xe1c49f825d0641)) (q (w 0x3436064873e9a17 0xfca687c0c90e71 0x260a688c46b0746 0x344e14288d71912) (w 0x8ec68ac21b0d8d 0x346655288ca9a2f 0x21524bdc97b05a1 0xa1468c4d1b99da)))) (q (q (q (w 0x313e62781f49a33 0x16aa68ec3db07e9 0x14f459c4d1f8bba 0x9c465586889673) (w 0x34865f685929957 0x16aa691c6951851 0x10c2034d258ba2 0x164c0188bec9a4f)) (q (w 0x187c1568bed8b2e 0x6441054d298c36 0x34ae15582a7050e 0x34b629085290021) (w 0x2d3a697c03b11c9 0x5e46854d3182de 0x178412f89729a67 0x17241d085949a6b))) (q (q (w 0x34e62988b249a6f 0x34ee1c582411a3d 0x32de2908d2d196d 0x34b608c80690e21) (w 0x166c2278cd9189d 0x6f45cf8cf10516 0xd0e1a18d04989f 0xf6a682c05f022d)) (q (w 0x34f61fb83fb088a 0x7c269fc5d10ac9 0x21724d1c1931346 0x186c2cb4d418042) (w 0x10fc6934d438c1e 0x120426287e90576 0x24ce49983908fd3 0x7dc0f9823d0399))))) (q (q (q (q (w 0x35160d282ba9a4f 0x351e28d850d1069 0x325a3bfc77f0b8d 0x11bc2c24d498d2a) (w 0x353623685fc9a97 0x17f2699c2df1a65 0x1ac46144d4f8b96 0xefc1dd8c109aa3)) (q (w 0x34fe1d98d3e9823 0xa5c14c830d031d 0x26e64dc818e9aa7 0x1cfa6aac0190535) (w 0xecc4864d5781a6 0x5c4456490d8b52 0x35660b88b68915b 0x356e168869715d1))) (q (q (w 0x165a6aec5db0bf5 0x2eda6afc3a90342 0x20a40fa4d618516 0x35962f385aa9ac7) (w 0x237a3a2c5d10e89 0x19c5f948df8176 0x1b3613f86cc9acf 0x35a660b804700fd)) (q (w 0x44005800f0dd9 0x35b60a881149ad7 0x192c10588bd1ac9 0x35762328d5c9acb) (w 0x35be2ec85db13c5 0x185430881210a05 0x2c862ed8b209ae3 0x1ce26b9c21d0bf9)))) (q (q (q (w 0x35cc2c94d7582ce 0x297410546db8db6 0x35e622c85729aef 0x213a6bdc05d0231) (w 0x62c14a4d7d8bce 0x2dc28084969aff 0x2de145888b0606 0x2852280c4e1124d)) (q (w 0xa144d849278aba 0x28563288a1c9363 0x205a50ec6491469 0x19244e74a358c6e) (w 0x357e3188d5e939f 0x151a52ec65314b9 0x193c6174547890e 0x1b9e31f86e6985f))) (q (q (w 0x33f268cc2e11a31 0xb7c1c34cfd85c2 0x32be1708cae870f 0x342a44ac1791129) (w 0x192439e4d0b85be 0x32ae1708caa8e7b 0x316a694c60f1a51 0xc67b4c5b8c92)) (q (w 0x2fa631b8be88007 0x28aa63bc64518ed 0xf46414a2b90fa 0x218e16f88629907) (w 0xa616c3191859 0x19243f440038c92 0x33de2f185fa8fd3 0x31026c0c3c707e9)))))) (q (q (q (q (q (w 0x30245e38c4f089e 0x360e01b86d69883 0xa626c2c39b0941 0x5bc08c4d87831a) (w 0x1641fa4d8980ce 0x30a42b84d8b8232 0x90452b4c298d2a 0x363e06487289b1b)) (q (w 0x32826abcd570f01 0x1ebe2aa87af0022 0x1f42650c0c90e75 0x364e3b38d918b6e) (w 0x36563b685b70fb1 0xfa61f484250761 0x1eda6cbc3450bfd 0x18a41694d998b72))) (q (q (w 0x225c6b24d9b8c36 0x167c25f4d9d99b2 0x4400583949b3f 0xa2c6b24da1801e) (w 0xecc5cc4da38c52 0xecc07c87529733 0x10dc3724da5978e 0xf8e1f185729b4f)) (q (w 0x4526d4c27f0531 0x5d449f4dab81e6 0x36b62ee85fa927f 0xebc47d802f0961) (w 0xc1e1838a589b5f 0x296a6d8c27905b1 0x8fc1054a5b84a2 0x6f432989489b67)))) (q (q (q (w 0x16240cc88fa9293 0xe541c887aa9b6b 0x36de14582d88f57 0x1cf26dcc27d052d) (w 0x3fc5f485d1058e 0x3182163c0ff16b2 0x8dc62d821705da 0x200415d89bb0f62)) (q (w 0x3fc324827b1032 0xc3467f829a96b3 0xaec02184c098c3 0x2db267fc649020e) (w 0x5dc58f4b6d89c6 0x3c008838e9b77 0x12da6dec3af0756 0x110451f4dbf8726))) (q (q (w 0x19042608757135a 0x28fe2dc8786935b 0x2a3a6bdc0fd1af5 0x244c3b84a8f81fa) (w 0x370e0ae877a9b83 0x1d5c261823b0fdd 0x423abc641135a 0x10646d347ef90c2)) (q (w 0x369e11b88e4935b 0x16a26a2c27b1a89 0x121c2614dc58c42 0x2ffe2448bfe9b8f) (w 0x37261a781a71111 0x29426e5c93b0edd 0x31c3fc4a518d7e 0x18ec0d58a429b9b))))) (q (q (q (q (w 0x11341ea4dcf84f6 0x374e2f1824c9ba3 0xb426eac0f91625 0x1fe26ebc61d0c56) (w 0xedc3b04dd982d2 0x376e08284c118ba 0xe126eec2710bf5 0xaa26efc27105c2)) (q (w 0x221a154c2e10322 0x15545924de18c16 0x37960a888f49bc7 0x2d3a6f3c5b90f79) (w 0x1a45fa4de982ca 0x2c0e2718b029bd7 0x15ea6f6c0ab01cd 0x17e26f7c4e308d6))) (q (q (w 0xb7c50c4df18bd6 0x1e9c30589629433 0x22641b047a7820a 0x37d62ce88389be7) (w 0x15d26fbc1530231 0x23aa28bc45b0a2e 0xd6c17248eb8a62 0x37ee58b872e9bf3)) (q (w 0x211e13c80ed108d 0x23f26fec0631189 0x8ec2eb4dff80c6 0x10436b45d78cee) (w 0x1062020c4bf0986 0x12f46c546d78a7a 0xa745ef44bd8766 0xd4c2ff429d8c5a)))) (q (q (q (w 0x339667287929b17 0x380606580bf0d39 0xfd236cc6d90d65 0x10942c84e03874a) (w 0x16d43cb4e058852 0xe4a704c79f1c0f 0x16d43de4e0b8016 0x1dd2707c7d91c1b)) (q (w 0xb62708c77d0b6a 0x18a430d8d9b03be 0x9fc07e86a09c27 0xa5c08a8c610536) (w 0x46a350c30f018e 0x31c3508d559aaa 0xd546b046a1861e 0x56c1b84d619ac6))) (q (q (w 0xfec02583f09ac7 0x27664ec89629c2b 0x385e232846d0015 0x1f124eec48913b9) (w 0x59c35047c582ee 0x3fc19e89d88d43 0x37de07c8df693b3 0x1a6a70cc35511e5)) (q (w 0xd9215ec0c5057a 0xd960de82dd0ca6 0x289a70dc2bd0d79 0xcfc3ad4e1d82a6) (w 0x225c1054e1f8eda 0x198c3328a5d0b52 0x176455e8c650c42 0xc841c24e2186b6)))))))) (q (q (q (q (q (q (q (w 0x389607288569c47 0x289a713c5110cdd 0x13742684e2982ba 0x176c4d04e2b8916) (w 0x28de0a28a369343 0x7741c24e2d819e 0x21de43b849e9c5f 0x388e0da82711c45)) (q (w 0x2aaa3ebc1a70fad 0x107c2e34e318b8a 0x1f5c4e282ba9c67 0x38d613d80bf0196) (w 0x16ac2d480570391 0x38e64e4878a9c6f 0x1a7271dc0cf0235 0x38f61ff80ef01ea))) (q (q (w 0x215271fc11911fa 0x56438a4e4185be 0x15c16c4e4382b6 0x1c8e30787229c8b) (w 0x1342723c5551939 0x16e43d94e498786 0x393631b87ce9c97 0x39262ab84e11c91)) (q (w 0x2a1c60a8a810725 0x138423183c31c92 0x46a727c5570caa 0x155c55a4e51925a) (w 0x19c62b4ab589c2 0xe3c5248c869ca7 0x138400780110016 0x395e31384d09cab)))) (q (q (q (w 0x220e13d86471105 0x22225fdc27b17f5 0x2d043854e5986a2 0x397645081149cb7) (w 0x274e55a89d309b1 0x397e2f283cf1779 0x39860858109071d 0x1a22407c319101d)) (q (w 0x12fa731cc8d1ba2 0x45269fc8171a7e 0x1ae200bc119002e 0x7c2732ca1313fe) (w 0x399e0cc8597004e 0x295a734c17b0141 0x12ba735cc8d00ae 0x35ac736cdbd0a4a))) (q (q (w 0xc5c6bf4e6f8c5e 0x6844b888fa9aff 0x39ce2e286729ce3 0x151c30089ad15b9) (w 0x21f24d6c63b0a7a 0x128c24f80390036 0x1b9243ec1150236 0x38c4224e7584a6)) (q (w 0xec60248458c66 0xad400b81190502 0x18f40788a110572 0xe441c984d08077) (w 0x1bc415180129423 0x39de28285110a32 0x376605d8dd914e9 0x29c2601c3111805))))) (q (q (q (q (w 0x2ba41c58e798516 0x39f6055810e9cf7 0x1652180c16f0601 0xa5c0c486071c62) (w 0x34aa718c3110536 0x32e2695c2e11196 0x39fe4b0855f0aba 0x2d82740c5050ce5)) (q (w 0x121424f4b618a52 0x3a161eb84da9d07 0x27c2743c8cd093d 0x5742ba4e8982ba) (w 0x15d421c887c9d17 0x3a3e28888c89d1b 0x1352748c559121d 0x3247434e93821a))) (q (q (w 0x3a5628e83051d0f 0x3a5e2a9851f0afd 0x248274cc5c51125 0x211274dc51d119a) (w 0x337400948458a4e 0x113c1ad86889d3b 0x156432683d71d26 0x3a4e1828ce287af)) (q (w 0x19ba74fc8f50961 0x33434d4ea18a0a 0x38bc6124ea38182 0xb841428d1905a2) (w 0x38be31984ae984b 0x12da752cd1919c5 0x18cc282851914ea 0xc6406389009d4f)))) (q (q (q (w 0xed468381b29d53 0x341e2ab8b448367 0x2ef2755c5531689 0x188433186651b3a) (w 0x2b5a5decb250bb2 0x11ec6314ad78c66 0x367607b88ac98c7 0xb6c48b805312a9)) (q (w 0x20040024ead850a 0x35445ff4eaf939e 0x14542ba4d518006 0xf3c4d04eb188b6) (w 0xfec23c87249343 0x2e52759c05900ce 0x112c04d4eb5874a 0x1642225c1750146))) (q (q (w 0x3ad44cb4eb78b92 0x3ae629189e29d6b 0x2df275dc0bf11c9 0xa2c1054ebd84f6) (w 0x11c0864c899912 0x39241f980ab0caa 0x29244f18ca709b2 0x137c245881f0a3e)) (q (w 0x1624613876c994f 0x3afe3de8e0f0b72 0x3afc3b681990e0d 0x2e7275fc7bd0b72) (w 0x24240de820b05fa 0x19440848a5d051a 0x31cc51c81149d83 0xc6439f4a3982d2)))))) (q (q (q (q (q (w 0x1e4c531870701b6 0x137c245829b1032 0xf2c51c4c738176 0x38c06e873f0e0e) (w 0x329c3ea8c730f02 0xe9426f862f0312 0x2fac01780bb030a 0x38743de4a398f8e)) (q (w 0x38c3b6873f1472 0x31ce05d87c7032e 0x1c1c4f183d10e4d 0x1cfc06d852b0a46) (w 0x329e3c084ad0632 0xf4431684fd13c5 0x2d14393858d0756 0x1954317848b095e))) (q (q (w 0x2ec714876c87a3 0x1c9c16f87408e4f 0x1c1c1e884dd0faa 0xc643d1873f01b6) (w 0x20643c9802f0622 0x329c3c080bb0312 0x1e4c14c829b04f2 0x1f1c63987811032)) (q (w 0x2ec51c87bd0312 0x11346de43d1805e 0x122c54484d709e6 0x26846de47278ca2) (w 0x1c9c059862d09ee 0x122c7078ebf0ca2 0x12cc2c680330c5e 0x1f1c317848b096a)))) (q (q (q (w 0x22ba3a0ca3907a2 0x16a445e8d6f051e 0x2e2544c65112ea 0x206c430811f0c4a) (w 0x1cfc54484c9079e 0x3b043c98819018e 0x1db40cb81930f02 0x12ac7078ebf0b72)) (q (w 0x122c0c4858d0756 0xf4451c87bd0c5e 0x1cfa05cc7c70e82 0x20644f180c70a46) (w 0x2a243c08793079e 0x89c2e481971d82 0x16e42c48c9f0eda 0x18bc0c48e0f1d7e))) (q (q (w 0x17c4f6411f8f7a 0xfc08c44ab8d2a 0x47c510403f80be 0x28e405c83d10c5e) (w 0x4244fa40b98f8e 0xf4651c8e0c823f 0x16bc264c63d1a89 0x3b40cb8ce50f02)) (q (w 0x1d0405c84cb099a 0xf461e887d90b12 0x3b41e88e890ed9 0x1d0426e87d50172) (w 0x2e63e38a390f7a 0xf4629585230015 0x133632883cf1249 0x2a0a1b1c2df06c5))))) (q (q (q (q (w 0x14946a5458d8c66 0x86c10a83708e83 0x218602f88f09037 0x1c1a478c3330971) (w 0x1f52492c83d0376 0x2f7c271850515de 0x27d62478b7313db 0xb4430e89ed132d)) (q (w 0x1ef44fa870700a6 0x33846fb80bb00d6 0x6740d08ced02a6 0x265439f82db050a) (w 0x2e43e781970eda 0x2acc3ea49ed8f8e 0x28e6271850513eb 0x2a0e2478b7317be))) (q (q (w 0x15467c80b30e0d 0x64c16f8bc719da 0x2ac05881389513 0x11c026809a8163) (w 0x1c940ba80b10e0e 0x68c729821d044a 0x337439f8a890eda 0xa6a09cc78101da)) (q (w 0x2ada577c0c70632 0x874112809b0896 0xb7c460409b83fe 0x1c9404d8ced0346) (w 0x54402c892302b2 0x1cfc0768115022e 0x26e0c4878115de 0xb7c67682710705)))) (q (q (q (w 0x29bc60886008897 0x5e40ba87d50e4a 0x4e43ec844b02a2 0x624577873f0346) (w 0x4e631d87810a8e 0x1a542b984370dbd 0x16c5348a6f0c02 0x5d408c87d50e4a)) (q (w 0x18ec2a3815102f2 0x13e4092444b8f9e 0x112c3f580b1027e 0x3b409c8201044a) (w 0x6243e78aef0e7e 0x26c06580bf0176 0x19b204dc9230f02 0x1f62058cccf1782))) (q (q (w 0x2c452e827f18ee 0x2fbc19084c5087e 0x1cfc303860b0ffe 0x333c57782950a0a) (w 0x62400a8033005e 0x1e0407687cf0c76 0x2e44f6809b060a 0x10fc05840158f8e)) (q (w 0x1ffc06584c518ee 0xa6c303860b04fe 0x2a243ec863b052a 0xc1411180150346) (w 0x3b44f687810136 0x5605c87cf0312 0x3e42b98093029d 0x54453483330e4a))))))) (q (q (q (q (q (q (w 0x1f3c6858385127e 0xb7c44a87d504e2 0x6243c08aef0e7e 0x88c68d83208127) (w 0x2bbc39f82df0126 0x1642049c1890f02 0x18bc5f7866d0b8a 0x2f1428286070176)) (q (w 0x88c66782950536 0x26e0c48781060a 0x1c94058c0f91ca5 0x149c4fa412582ea) (w 0xbc09cc13f0a0a 0x4e2112c02b0346 0x624577873f024a 0x1db40338c3e8273))) (q (q (w 0x28c23b87bc8897 0x29a402c806b0faa 0x1c9407c87ff022e 0x4e405d82990896) (w 0x26c0928225043a 0x1cfc049876d0056 0x1f3c0c4878115de 0x12d451c84b68127)) (q (w 0x2ec689861d074a 0x54c03581150f7a 0xb6c31980f91bee 0x1f3c3b689950e7e) (w 0x232c492409b8126 0x6546768855059e 0x18cc16d809b0322 0x2e43e380150126)))) (q (q (q (w 0x24e247858c802b 0x130204dcbbf0bf5 0x316c0218119028a 0xc2c55088e50147) (w 0x8dc05f80cb062e 0x200415d88191102 0x73c0cb878104f6 0x1f3c07f863b0312)) (q (w 0x543c981258172 0x32c18587d68273 0x20644408d7f017e 0x6243c0827b0576) (w 0x8963b680ff0c76 0x26ec095812d0ce5 0x138c39f8eb30232 0xfd2095c0ff13c2))) (q (q (w 0x2a0a038c3cd00e2 0x11e403887071bb2 0x4ac3ea88ad0e4a 0x16241d285910b8a) (w 0x36542dc87bd0342 0x894319876d01fe 0x1c623c80708257 0x1f54096c4e3190d)) (q (w 0xf340388725115a 0x1e4c09c812a80e3 0x2e43e787c7002a 0x2f7c1828e80802b) (w 0x123c06e883d0257 0x327c03885c50e0e 0x3fc6ca81a1074a 0x18cc159801505ce))))) (q (q (q (q (w 0x2e43e781cf044a 0x1db2038cde70f8e 0x228a038c071024a 0x335412d412582ba) (w 0x1ad434d86c301fa 0xdc41b682330d7a 0x1ef41d28c9e8273 0x73c3178d950b72)) (q (w 0x8de2e287c7044b 0x1a6c07e854d0ffd 0xdc41b682330d7a 0x32c210815b1036) (w 0x9fc13e829b199e 0x1db40cb87810622 0x2e43e78189046e 0x278a11bc0150f46))) (q (q (w 0x112e59085c915ae 0x16243de8225074a 0x1db46ca85b90ca6 0x1cfc31980e31756) (w 0x141418283150f02 0x8dc64d866d1556 0x543d187c70c0e 0x112a11bc0710f26)) (q (w 0x194c2c487bd0b1e 0x1db46ca85b9044a 0x2c842e48eb88897 0x112c32985890f7a) (w 0x1db46ca85b9044a 0xc5439f80e31756 0x18cc0388793060a 0x62411b8b7d0f02)))) (q (q (q (w 0x358c3e380150f46 0x1182038c0150f46 0x8962ba85710872 0x149c0bb84e30af9) (w 0x277423c87d50a62 0x18c00287bd135a 0x56c610805d00d6 0x1db412c872517ea)) (q (w 0x1f1c0c4823716fa 0x1f3c31d80150f46 0x65c09380710172 0x62411b8b7d0f02) (w 0x2962225c0150f46 0x65c3b6805d018a 0x59c5fa8a291842 0x1e04038844b0e7e))) (q (q (w 0x543d1823716fa 0x5605c87cf0312 0x2e4a038c3150601 0xe5c71840b98aa6) (w 0x33c11bc84b018b 0x15361e48c868897 0x12ca2c6c5230965 0x163e319848f01ba)) (q (w 0x1fae01780ad0721 0x294a456c15f167d 0x171a460c1730a62 0x1b7c32d866b1762) (w 0x1bdc288845b08ae 0x249664b836e8def 0x27bc28886f70ae9 0x1d3c2ba46f782e6)))))) (q (q (q (q (q (w 0x17346a6493f8a22 0x1004205852c935b 0x29241e1800a93db 0x111c2138cb893eb) (w 0x147c65c444789e6 0x92e12580909473 0x82a4e1c06b1385 0x1c0734a498492)) (q (w 0x119c2378cb89507 0x42c08487729513 0x2e1c65b857e956f 0x2c43884b3f9282) (w 0x16dc3ac40b182f6 0x8a45244bab8efa 0x292617985fd0bf6 0x25cc5d8c5d11469))) (q (q (w 0x3e43fa877504e2 0x2eae3be8bab0a9e 0x25425dfc1ab0d21 0x98c2f54bc58286) (w 0x34ec4984c5b8be6 0xc841c44c7382f2 0x329e14087d698ef 0x32e42f089ad1135)) (q (w 0x198c5388b830bf6 0x39e41c24cb78cca 0xd241a786c699ab 0x316e62d85fc869f) (w 0x205a672c3210e55 0x14445594d1b8ba2 0x2482639cc730ef6 0x1204639872b1142)))) (q (q (q (w 0x29fc6348d8298e7 0x2b341d9843f0a8a 0x2af43c086590ea6 0x3fc3be858918e6) (w 0x1e0253fc2b305ca 0x73c53f864b1276 0x29fe2db877d0b72 0x18ec51a8959097d)) (q (w 0x1e04639c54f12b3 0x29fc3b786531c42 0x16dc3be85890902 0x2af45308e7e94ff) (w 0x34ee2db877c94c3 0x14c42ac88430ef5 0x351653f87790f02 0x5440a98ce50719))) (q (q (w 0x1dbc17280f70232 0x19f434481ff06b6 0x29843ba806b1a8a 0x193469d8abd0bb2) (w 0x29fc3bc81cf0f02 0x29fe2368ac094c3 0x339632a83551b6d 0x6143a1881f1471)) (q (w 0x28e626e848b0c5e 0x34ee3178e6d1971 0x147c05c80ab0965 0x309c6da87731a76) (w 0x1624266862f0eb2 0x1dd470885b90ca2 0x28e624584dd1472 0x2b426a84fd0c59))))) (q (q (q (q (w 0x2cc31640ad8156 0x12cc25a84f70e4e 0x1944317848b015a 0x19444d040ad8b12) (w 0x13f62e48c9e8167 0x2cc65c87279b7a 0x309c6da8773015a 0x38442dc85890eb2)) (q (w 0xfc2056c62f0eea 0x268650483c9088e 0x32e4291816b0e55 0x115423c846d0e22) (w 0x34ee0c287430a0a 0x1c446a2c1710235 0x34ec1fd805900f6 0x1d641d28beb0176))) (q (q (w 0x6144d0877d0b6e 0x1e02056c0ad074a 0x32342d4876f0e8a 0x162432884cb0212) (w 0xb6410083628997 0x29741468ec1173e 0x1944351876f037a 0x309c6da87730cea)) (q (w 0x15ca1b1c5890c5e 0x132c1b183e787ce 0x1d646138db50ee6 0x38442c487750b72) (w 0x150c0ae80ad09be 0x132e4618d6486c7 0x32f426583630f01 0x1d646138db50ee6)))) (q (q (q (w 0x16e432885890c5e 0x2b426f87751c22 0x28e43bd40ad8916 0xbc25b40ad815a) (w 0x172c44981a30a0a 0x18bc64f85970b8a 0x114412543638b12 0x19402f86948497)) (q (w 0x132e23a8e1088a3 0x1c423a2c19910e5 0x228a0b5c47902d6 0x1dec0ae877b0a0a) (w 0x323473583d49147 0x44a4d0ce111187 0x22840b2806901f2 0x1dd454485210e56))) (q (q (w 0x1de4451847b0e22 0xa9439541138eee 0x44c2318cb90a42 0x228c3bb84270ef2) (w 0x118c2808cb88227 0x1cac0768de89473 0x1dd45448b3f1726 0x1c4408986511472)) (q (w 0x15dc2bc84cb08f6 0x44e21384471146 0x111e089851f1511 0x32343b787f70f01) (w 0x32e422484451812 0x1d64223877b084e 0x228e70887750b72 0x102c4d082090f01)))))))))) (q (q (q (q (q (q (w 0x1dec28284551146 0x44c0568779088e 0x141422a816a8413 0x1cac10484470ef6) (w 0x19f2089c1130a46 0x119465c416b8c9e 0x44e21382090226 0x1fca092c5050249)) (q (w 0xcfc1a742098ff6 0x11242228208869f 0x11262e58c9e888f 0x365a3f9c9ef0eb1) (w 0x1fdc3b748a38a86 0x2cfe2a180d69473 0x150c5fc4b9f8a0a 0x352e19e876e9a77))) (q (q (w 0x2d4a3f9c15d0fe5 0x9d46094b5388f2 0x239e1cc88e69827 0x15ba2ebc5d70cf5) (w 0x28d229fc53f08ae 0x201c176866b1a2e 0x309a68bc65912a2 0x44c2bf4c278b12)) (q (w 0x193433e4d4d8b06 0x2cb61e98b2c9ac7 0x1954146810905a9 0x1cc1e38e029acb) (w 0x31ae13a8c6a9b07 0x20d26cbc7e70edd 0x149465c4db78a6e 0x5cc0b48d169bb3)))) (q (q (q (w 0x345414d178ae2 0x154c2ab8cb89507 0x2d3e0b88b4e9c1b 0x10ca517ca2f0231) (w 0x15f2714cdbd0b92 0x20dc617457d82ee 0x2f422886de906f 0x376628f8dd8817b)) (q (w 0xec2736c2fb1b65 0x3362217c02d085e 0x39e62fd86830cca 0x87e179821f1b65) (w 0xb62415c82b11f9 0x6f42cd8565155e 0x6946924aaf8ca6 0x36ce46e87609a4b))) (q (q (w 0x1cda726c63b1c99 0x3a063bc8e7f818e 0x175c330823b17b5 0x19642a28bb915c2) (w 0x3d46a446418c82 0x46412a866181de 0x2ee60ad836d06e2 0x1a62611c0ef1845)) (q (w 0x32026a4c341066e 0x2b6a744c653079a 0x21d2759c6310b12 0xb0c34f4875892a) (w 0xb62161c2850556 0x194c0e1884f0492 0x444cd83d48493 0x16243d4844f0d3f))))) (q (q (q (q (w 0x1254249800d0c62 0xbcc15f82aa9d73 0x2c840084ebf850a 0x164c21683b11d83) (w 0x2dc4c4829f0b2e 0x2431885890ca6 0x2d4249848f0c46 0x3ae42d540b7892a)) (q (w 0x194c05780b71d7e 0x1a7a057c6310b12 0x16ac16c844f0212 0xbf4333800d0f52) (w 0x162414280af0c5a 0x3b0205bc6310ca6 0x2fb42cb8593085a 0x37405589890542))) (q (q (w 0x199c17e80b70586 0x2bc31682ff05ee 0x18c414285890ca6 0x70c56d820a815f) (w 0x2de05786310b12 0xb5410582a11975 0x18c414280ab0492 0x194c2c480b7015e)) (q (w 0x164c11482ae853f 0x1f3a161c631033a 0xb565348a350982 0x1f543ce89130f91) (w 0x347c10542d585aa 0x2bc05b829f0586 0x2be14285890ca6 0x6846af8bed10ad)))) (q (q (q (w 0x22443af40b78c62 0xa7e37887090e0e 0xabc10584971319 0xf545f685cb0816) (w 0x1c0d08d5f0b26 0x14c4be42ff8c62 0x2dc499829f0b5e 0x2bc14285890ca6)) (q (w 0x1a7e6f3876c892b 0x1e6c3da86f70f91 0x3a2407c87650f7e 0x263c39946f785ba) (w 0x1db242bc7970f7a 0x16e43ae8729131e 0x270c3e4485790ae 0x1cdc3b287bf0f6a))) (q (q (w 0x2fb4157832b01f2 0x1bdc14f81a11abe 0xb5416e80ed0492 0x18c41428589092a) (w 0x1f6c3e7429f815e 0x1f6c38342d58f36 0x215c3e344958e02 0x1e747218a528def)) (q (w 0x1bdc489854f0f32 0xcac2f785ed013a 0x9c01682af05aa 0x357c2cb859317da) (w 0x71c12584950342 0x16bc5e385a90386 0x1624329829f0766 0xb60578631050a)))))) (q (q (q (q (q (w 0x1c1c0ce8cf3116d 0x275c37887090726 0x29742d788cb038e 0x2bc31886531266) (w 0x162414282db016e 0x16b43af402d805a 0x71c17f8390813b 0x194c2d585a9109e)) (q (w 0x2de05782850b12 0x3a241c7429f8bb2 0xb0c2cb803117da 0x18c41428589033a) (w 0x17b42bd4031815e 0x13d420283b10b22 0xbf4316849709f6 0x15416c84e7005a))) (q (q (w 0x194c74481c70f52 0x2bc31882850b12 0x1c1a161c0b70ba2 0x2bc161870917c6) (w 0xa7c10580b70ba2 0x13d42bd42c38062 0x17b4316800b09f6 0xb427382f70bb6)) (q (w 0x164c5f683ad055e 0xb0c0d08d5f0b2e 0x1624329820b053e 0x2dc2e88631050a) (w 0x357c1ea402d8062 0x9243d480550722 0x162401681c30bd2 0xb605b80af050a)))) (q (q (q (w 0x3a05bc63115b5 0x18b42468dbd1d6e 0xf5402a82d905fa 0x82c31882850b4a) (w 0xb42c48a5d016e 0x1baa124c5db0ca6 0x684376829f8b72 0xe3a16ac1c70587)) (q (w 0xb5217bc59711f6 0x16bc0e382f7178e 0x162431880af0492 0xbda124c653005a) (w 0x16a40e383910342 0x2bc31885890b56 0x2720e3c653005a 0x16442f683f109c6))) (q (q (w 0x2cdc00a83910e12 0x17647448d5f074a 0x12640e385d10492 0x2bc3188589005a) (w 0x32346438562805b 0x137c504840f0812 0x3a246af83c9074a 0x27601680af0b12)) (q (w 0x2bc17b81970585 0x27604e86310b12 0x71e32983d31901 0xe3c1d685db0015) (w 0x1d7c73b88928493 0x35bc14f86ed1caa 0x6842e284030812 0x22bc12485970b22))))) (w 0x16a40e180310416 0xa1432985af178e 0x71c04e80af0c62 0xe1c589005a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,25389360799403214108672004),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,139649050722388),(11,2147663877),(21,98967322140813),(22,127007955804341),(24,1040448074437533869),(29,2398355982998661496854),(31,40134791921671),(32,2393576901411988894337161191063624),(54,21762140573662811898560516),(56,35736879603729),(73,972894630655205523),(77,71939609680755968468893830),(78,1040448624193347718),(81,3210017225841173512199),(86,118211795648564),(87,127005875413139),(88,68009198607271792415768617),(89,15503909071),(91,15168086189),(92,9076811514592278274198),(94,27203708975718360921841673),(98,37937513668628),(104,782403796863485137507091390469),(107,6510329948),(111,9408668240540165546134),(116,116558702747783),(120,64875347238931),(137,121510062096436),(143,9371914363979785339006),(145,122606016749714),(146,14832771169),(149,7859258841835620171884),(150,1013427027637223620),(153,3578938583871427608588),(156,1764730585858829741031511661101060),(176,53332488618001),(181,1148539963723669676),(192,1842018980395655174),(193,15973613677),(194,120960709206217),(195,123709353959560),(199,1315075283132653572),(217,16949482578546545149634956684547121158),(225,127006882062517),(227,1040455773166428295),(232,35665710034617308832768041),(241,53332018733109),(254,220455974060076),(257,8523710524),(258,103915929854108),(259,314470321470447075264389660716),(260,77077802650529574596239558),(261,12483674284),(271,12819341489),(274,101553347930352102320373776),(283,391859901187923988),(293,16040190086),(304,7121289991448763277457),(315,35738289045521),(328,11208220727),(334,41543364945224170936768836971764555941),(337,8117535783463230546077),(338,5839167517),(339,846777897163456660),(340,73751596286481079238762665),(344,828761848849604741),(346,34088551759894),(350,14942191480071667204102),(355,1040401338749927479),(356,1004367593928802326),(359,855785096552431766),(363,46732935602208),(384,35738154770449),(387,14905261979071758606377),(388,7248289851),(400,106115557081245),(405,103915996954781),(406,105565801316508),(408,4362469405),(412,314465183056012789434441646124),(417,4686022498752313917487),(423,38385719337267581029810204),(427,140200686117036),(432,140200551833772),(433,69823325341583921076568191),(434,1040435979809628329),(451,869298094457823392),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(461,27203967239142594794635270),(472,954875284611965060),(488,995412629462950021),(491,347126234128313064970096551326890583015558),(492,1035945575462789254),(493,1035945575865442438),(496,531472590489960468),(497,3579091728801565245449),(499,436900845800652809),(500,954878033323925636),(502,1112492474403037317),(511,224306412503116),(513,112709740839044),(515,30830486416546749686530052),(516,113809252466820),(518,255033179546553315131432206357),(519,120406322233476),(520,46733808074805),(521,27381252195),(524,53332622811168),(535,116561655931021),(547,9408839395470833492175),(548,134155922342061),(549,47834460594229),(552,218257957208073),(589,36876591371251481760382997),(597,1787969186388131844),(600,990910679573102740),(604,531458844581601302),(606,62871559093836107930460192),(608,51682885550102),(611,108313439240333),(612,91812912341014),(613,1035951623380566068),(614,8523409190731657134287),(617,999917878962077846),(620,1013428127551529110),(632,52232909922324),(638,134155922415812),(639,972891332455989384),(640,1040455223679312073),(643,53332421550112),(645,572010485097168925),(647,436895898468458528),(651,436891499951816733),(671,572010485164662857),(675,7919591511),(678,8523409190731657060548),(688,139653010940118),(690,130857387475110),(702,68010268698602297355378833),(707,27112816739),(710,73752555643291296035217556),(711,990910679572979859),(714,15839297700),(717,130857387319462),(721,4095641094161963606038),(726,69826371133527),(728,140203236368577),(734,12818833505),(735,2140070035821533782020),(736,27203708975707365268570116),(737,121501739794500),(747,110621398517237324282839118),(757,1144045712428351662),(767,69826371108926),(768,6510272582),(769,27808430148949909382004742),(780,1130525566757953671),(794,3959857188),(800,38387158318430913126965292),(816,292768613348335620),(830,1148553159809441964),(831,1148553160883183793),(836,140203706269886),(837,13825794191),(839,213856219611140),(840,8523276326),(841,216055242866692),(842,218254266122244),(843,869298094524981415),(844,213858904293420),(845,222652312633348),(846,224851335888900),(847,139651399876734),(848,391848905266233373),(849,3691249672),(850,3318043),(852,3219749),(853,3252517),(856,3252519),(858,216057927548972),(859,216060075294796),(860,217707194990636),(861,222657145061452),(862,222105241501740),(863,224854020571180),(866,121332028120386467543837097988),(867,19345063877848428137775132),(870,210474592314386612064247398404),(871,3219781),(872,3320765255824928448516),(873,3318085),(875,53332153049120),(876,2679079),(877,9003074081741094682792),(878,47833118335029),(879,217709342736460),(880,3252585),(881,3318097),(882,3320778767723590647824),(883,572024229798355023),(884,1013430876733325513),(885,756685010740740136),(886,900800198816596040),(888,954843394345042004),(894,50583642480708),(895,33551454981403057256972292),(896,864771401797632064),(899,1143994578694602878),(900,963850593599782998),(901,819735405523927094),(907,657604719426961424),(913,1103486374659940518),(915,9003051559345247076557),(920,18135842856281024290144260),(926,47833453936695),(928,1013428677710028960),(929,118211795869897),(930,1017930627264356485),(931,4362461201),(932,1035908187637710950),(933,1013430876867518665),(934,106115154485408),(935,5704917069),(936,69822679752751),(937,47834460635158),(938,423386197419933718),(939,38387158331941711673212932),(943,1008886589873487968),(949,8523358261),(953,810728206269186100),(959,490934144717930540),(962,18135842856281025699545094),(968,180754056774254434498985984009),(970,1148555359436914878),(976,3136207726600731828256),(978,1013428676904157317),(979,463918595274448951),(981,8523220013704153186436),(982,15973753037),(983,77077323039681759478710324),(984,32989040254996),(989,3320796782122099875872),(994,68010268698602296885616785),(998,27203967239144244263821333),(1001,27808614647920792275877960),(1003,17531453724441157293981700),(1005,8523726913),(1006,4362526749),(1007,463924093772251215),(1008,9076653869361651949718),(1009,69826907979838),(1010,69826907979831),(1011,8523595831),(1012,2069021206831636285093404989341700),(1013,896314743211597958),(1014,59379802611780),(1015,75566055071188231870718099),(1016,46733271162933),(1017,14647525534823797661748),(1018,463922444504735766),(1019,8523620407),(1020,47832447057940),(1021,140203706269907),(1022,67624126308374),(1023,51682885394454),(1024,47832917008437),(1025,1108016365720846471),(1026,9408839395470833500310),(1027,8523579452),(1028,47834259308599),(1029,47834460635191),(1030,7969952822025367494789),(1031,3691421725),(1032,1035932930072174726),(1033,4095636601008770613294),(1034,8523368657784919367830),(1035,69826908110942),(1036,30240126828564),(1037,59927746158624),(1038,53332018757661),(1039,73752777004220180550230217),(1040,69826908110910),(1041,9408852905719019782279),(1042,69825297129527),(1043,8523726910),(1044,106115355779241),(1045,30240126795781),(1046,8117540287063462060180),(1047,1013416031178530973),(1048,105007722922016),(1049,69827176415294),(1050,3320765255823988736044),(1051,9408965499556988379308),(1052,15436677288),(1053,9002857885867424587923),(1054,9002970478057333629075),(1055,869299194305118377),(1056,968384434159108228),(1057,6510329941),(1058,1013428127954018461),(1059,9408695262688422813719),(1060,14966317121),(1061,47834460618772),(1062,122602056712224),(1063,130857387352239),(1064,571992890495336480),(1065,69822882502625414171771012),(1066,7010591510958125162646),(1068,572022030372397118),(1069,950360688727212182),(1070,382843355748802580),(1071,1144045712428294318),(1072,40135865663495),(1073,1148524020133863584),(1074,4362584112),(1075,7932928714643804045462),(1076,869295894495019144),(1077,7969952819276588228756),(1078,972891882211803145),(1079,65289410733066466126725140),(1080,571992890495352870),(1081,124259109773476),(1082,74357940935341589365407891),(1083,414377898989232148),(1084,69823350833184),(1085,28715308994614063085436932),(1086,3394583758416938008596),(1087,9408668240540568223894),(1088,32989040255012),(1089,463901001746030614),(1090,12684574828),(1091,572010484829143110),(1092,531458844581601318),(1093,75566866777478066511241399),(1094,74357940935341591244529847),(1095,604182446138422438739300499484),(1097,8523710556),(1098,1013416031379972253),(1099,1071976571437711533),(1100,15973613741),(1101,140204578291884),(1102,35737685065760),(1103,51682885550135),(1104,98966516178965),(1105,69826371133505),(1106,15905800284),(1107,1099002564899192924),(1108,67626139820052),(1109,414377898519330836),(1110,35738288988177),(1111,74357940935341591244529842),(1112,50581897388052),(1113,10133700628),(1114,67076383940677),(1116,81919790981188),(1117,9002857885867559002276),(1118,1040433780048076967),(1119,46732935602212),(1120,122602056753217),(1121,1148544912935469256),(1122,224855966539780),(1123,7084360464602545954856),(1124,59379802611732),(1125,106115557138606),(1126,6174695484),(1127,50583239688252),(1128,75320908816404),(1129,382843355278901268),(1130,900805693085909013),(1131,9002839869819446468756),(1132,2990417),(1133,71333560125763489279221905),(1134,92368641007625),(1135,108311895253074),(1136,436895898602283028),(1137,105563586043937),(1138,30829305680793252013326340),(1139,436895898602676297),(1140,436900846605959197),(1141,122602056810525),(1142,1148552611127369911),(1143,122602056810528),(1144,860252403705225238),(1145,9224227824150620070042),(1146,9999482902),(1147,47833118335014),(1148,4353823453049633685526),(1149,124259109470341),(1150,29139205685253),(1151,6174507059),(1152,50581561843732),(1153,29139205799955),(1154,990910679572783237),(1155,9371909852130196578344),(1156,75566940623001156706558099),(1157,8523260544995784310824),(1158,609138438938087789090121900054),(1159,9076811516241478590614),(1160,864776894657568821),(1161,8523538497),(1162,15973589168),(1163,1148524020133961878),(1164,69825901289545),(1165,7121298997548305088657),(1166,819740899793092629),(1167,9408708775686396182673),(1168,46734747344916),(1169,14362534021),(1170,1783461189788205088),(1171,1148538315932745878),(1172,972895730301067411),(1173,9408965501208202059959),(1174,109960826789897),(1175,69824693108765),(1176,8301904129064263073949),(1178,38387490413869084560539692),(1179,8523358268),(1180,69521019982603231002017926),(1181,8523538487),(1182,1148524020201070752),(1183,53332018831392),(1184,1013428677844263072),(1185,8302021240249377882269),(1186,9076870067985173766183),(1187,972894630654935133),(1188,69823804974946435258982534),(1189,8523251547150365376687),(1190,73752334255331463746543676),(1191,7121289990349184565393),(1192,8523595838),(1193,8523538494),(1194,9408708773487305965734),(1195,846777897163235461),(1196,74357461319945089140318290),(1197,6509740052),(1198,15436677161),(1199,819750800968704151),(1200,9408879931166014644392),(1201,463918595878494230),(1202,846777897163456533),(1203,8302034753247216566432),(1204,51682885672982),(1205,14966317118),(1206,69824827531319),(1207,1022420481855627428),(1208,1022418282630906004),(1209,130856984846512),(1210,127008023036070),(1211,869295893890195517),(1212,6510329885),(1213,74355727132375418844209239),(1214,8523224525002509566087),(1215,69823350931488),(1216,69827176357953),(1217,5152341179578412069757485218709652),(1218,9076874545743393079471),(1219,127008023060646),(1221,9408852906269715611798),(1224,69826907922494),(1225,140203572125872),(1226,959372835784401053),(1227,972894631594893460),(1228,7248240693),(1229,134155586871497),(1230,46734747541533),(1231,1148553160883159219),(1232,9408803361175249518644),(1233,9003029016605145481352),(1234,819740898450972726),(1235,1148553159809417388),(1236,900805692213436477),(1237,1148555360443547711),(1238,112713432170669),(1239,139650191073343),(1240,959367338091946117),(1241,98966516015165),(1242,1148541614803321039),(1243,900819985864597567),(1244,2140029502325107499012),(1245,47832446959624),(1246,140203236188329),(1247,98414210039863),(1248,9002857885867424759941),(1250,218256749289476),(1251,64875347238962),(1252,3691249684),(1253,53332488708128),(1254,490942942623146004),(1255,47832917008403),(1256,5704515603),(1257,1013428127551528980),(1258,1013431976714739913),(1259,9002880406064719110308),(1260,4353895519990728630327),(1261,9408812373322977894601),(1262,64877494984723),(1263,981897982156210240),(1264,1013427027637182621),(1265,1144034165945630846),(1266,121501739794452),(1267,9076667383459068944534),(1268,69826907979835),(1269,69826908004411),(1270,123160135065756),(1271,218258762702880),(1272,40134926139414),(1273,7932996253789706584092),(1274,981902929958609095),(1275,53332018855968),(1276,53331616145440),(1277,8117535783463566090397),(1278,959376134184804486),(1279,6174548027),(1280,572024230804594735),(1281,572022030170726447),(1282,9999482888),(1283,73751559392992931148497044),(1284,1040453574143418569),(1285,9002880406064719110292),(1286,9076798001594171465878),(1287,1148539963723669685),(1288,74357129233564148096352388),(1289,50581897322528),(1290,130857387614409),(1291,140203236393136),(1292,9408708775686329204905),(1293,140203236507838),(1294,47832447107091),(1295,1148544913740849353),(1296,9003002018100078477460),(1297,4686022498754461556768),(1298,7895909078422180773920),(1299,40134926139412),(1300,4362559520),(1301,25692551701199523959324676),(1302,122601385664567),(1303,207989643816316609965339066374),(1304,7932969250889076744342),(1305,972894630990749843),(1306,8523726942),(1307,6375858196),(1308,819754096751550516),(1309,436899745617936407),(1310,9408947493956987895931),(1311,109963377033257),(1312,1144020420103487504),(1313,64874877435942),(1314,1837521980657090636),(1315,604182447060917304153515196564),(1316,114362028630192),(1317,67075914219597),(1318,490941842641748012),(1319,490941842843090988),(1320,4095636594410358423596),(1321,53332622876704),(1322,6107603004),(1323,17114652838),(1324,1819489987478298665),(1325,571992889958408224),(1326,127008761110703),(1327,981902380337037398),(1328,7121253929659750842409),(1329,7969961829224622252167),(1330,9408947493957323702462),(1331,51682885427238),(1332,139652338819167),(1333,8523368657784785150088),(1334,1824027674583752780),(1335,53331481591825),(1336,12953534641),(1337,53332622778385),(1338,959366236432547868),(1339,17047142519),(1340,968391031363379333),(1341,35737349496864),(1342,8523395679932774948887),(1343,13758963888),(1344,972891882211819653),(1345,98966516703367),(1346,65289669010057028514799751),(1347,8191327264457543311495),(1348,1013429776953016372),(1349,1148555360443285679),(1350,981902380201853007),(1351,47833655017479),(1352,5704925213),(1353,292764215503224854),(1354,9076653871010986516646),(1355,10804977684),(1356,64875548565554),(1357,4021732521227411881988),(1358,269898736994379865885369737277),(1359,569507430690105025281710424198),(1360,255033179546539802133392408580),(1361,35738154803217),(1362,74356059178275094828277929),(1363,6789217067426034811013),(1364,4362526758),(1365,67077457584181),(1366,1076486768202145926),(1367,71939609667245170526445737),(1368,119859250946199),(1369,6510313559),(1370,1013428127551529120),(1371,7932924209393097015348),(1372,1035950524204638342),(1373,1004367593928802374),(1374,140203236270257),(1375,13154680941),(1376,13960323248),(1377,8523620381),(1378,131404995559591),(1379,14362787959),(1380,122606351818844),(1381,53332153114679),(1382,51682885673015),(1383,126455112081448),(1384,702640713217318928),(1385,882806694182461588),(1386,51682885648406),(1387,8117553797861740028052),(1388,53332488675408),(1390,53332153073729),(1391,134156258173092),(1392,69825297309758),(1393,9076770979996407218326),(1394,6678478045741919027240),(1395,7859128219301800099880),(1396,609136019573626447386241253544),(1397,292182262348916477983153790980),(1398,161084493905996),(1399,3557064733),(1400,1144006670839177256),(1401,85771571437601),(1402,8523538517),(1403,1035925232349929606),(1404,569509848836932696514374058118),(1405,129757473218736),(1406,828761849185149061),(1407,981897982155816976),(1408,53332421566496),(1409,8302034753247149416649),(1410,1013430876934627488),(1411,1013431976379097248),(1412,131404458352758),(1413,34088551882774),(1414,9224480056519031406770),(1415,9003002018649834406021),(1416,53332488618013),(1417,29139205857302),(1418,140202632265903),(1419,53332488675357),(1420,6510272541),(1421,1013431976714756297),(1422,8117540287063193264261),(1423,1013431976714305681),(1424,1108012517094449353),(1425,1148544913740783817),(1426,140204511650014),(1427,1071983720075550921),(1428,1148548761964372158),(1429,140202833731774),(1430,8523368657784918950023),(1431,1067452079008948356),(1432,869294245227577508),(1433,105011279749170),(1434,3557179421),(1435,127007888842916),(1436,53332488675393),(1437,64875347238965),(1438,9002984002601856114836),(1439,8523620444),(1440,8523276341),(1441,8302034753246813757597),(1442,9076798002144061571207),(1443,7248502869),(1444,46733606707253),(1445,73752813879688980986101892),(1446,1013430876934635615),(1447,53331213074449),(1448,14965989461),(1449,130855373971601),(1450,47832447057928),(1451,572010484829003831),(1452,3763527634444456624148),(1453,35738289143837),(1454,1946337300),(1455,5704491030),(1456,68010268680581851062206621),(1457,1148541614467653792),(1458,4362567735),(1459,129756332302505),(1460,22542136016913),(1461,382828510462582801),(1462,1013430876733251732),(1463,9408852908468806017232),(1464,9003002018649833898131),(1465,972894630990479507),(1466,134155922342052),(1467,9408852908469007302810),(1468,140201759989950),(1469,1071983719337238694),(1470,35737685082148),(1471,62871706577752443885592712),(1472,7563957791726800871560),(1473,140201625723056),(1474,972894631460675782),(1475,1013431975707672733),(1476,15839297573),(1477,140201692881072),(1478,4990042282019735149658621567631494),(1479,53332018872388),(1480,53330676531260),(1481,9076798003793396162710),(1482,950367285595668612),(1483,1013428676904648840),(1484,896281203543040082),(1485,69826907979841),(1486,7932955736241568268438),(1487,14832099425),(1488,828762948898160788),(1489,53330676514864),(1490,140204511649982),(1491,66196437058138960729112723),(1492,8080475631340185878675),(1493,69521536531968039496376372),(1494,100617462030484),(1495,53330676531253),(1496,16040058974),(1497,981901280825409620),(1498,106115422920873),(1499,8523251547150365376678),(1500,292766963879444484),(1501,72241804197143180798927044),(1502,140203236507817),(1503,69825901027369),(1504,1837528577726980174),(1505,140203236311206),(1506,69823149383703),(1507,127006882062505),(1508,240187571441019956135555612716),(1509,53332018757692),(1510,1013429776953188487),(1511,423386197889835030),(1512,51682885484599),(1513,3557007382),(1514,67076383744045),(1515,53332622835729),(1516,64877494984786),(1517,201764276387884),(1518,50581092057133),(1519,990909030104375444),(1520,140203236450505),(1521,8523726935),(1522,53332622712861),(1523,869299194036617277),(1524,572017629976780822),(1525,118211795820692),(1526,9003029038047702581397),(1527,1022438075987951764),(1528,53332153114644),(1529,15944260919304),(1530,5839003656),(1531,1013430876733251744),(1532,6510329936),(1533,30240126844950),(1534,129757473251504),(1535,531476438915145747),(1536,64381498707634834069553192),(1537,69825498456117),(1538,2140029502323630850052),(1539,1825617434191872281639170223775790),(1540,130857387352233),(1541,544759510679549845812714553484),(1542,130855843766437),(1543,1008926177124515936),(1544,31133160660864922755940356),(1545,869299194304897169),(1546,999917878961954963),(1547,828759099802173573),(1548,954848888547090453),(1549,1067459227310989472),(1550,572004986935435337),(1551,5838733332),(1552,5839003668),(1553,26642407428),(1554,74357940786706858475167913),(1555,127008022798471),(1556,240188176125290669791984533508),(1557,1648378493358686257),(1558,5704687645),(1559,9408965508355497320620),(1560,224855832305670),(1561,53332622876737),(1562,66498890031625530464845957),(1563,8117526774614708363397),(1564,69826907922514),(1565,8523538514),(1566,1062957276078612647),(1567,1342316552),(1568,8523359642337582440617),(1569,4899110929),(1570,4353823444801081647111),(1571,900799093062926353),(1572,9076870067985174806567),(1573,53332018872340),(1574,4161200166),(1575,69823362190029475353534614),(1576,56629010030633),(1577,3691151377),(1578,38387490413871833339609132),(1579,1476534280),(1580,46732801130504),(1581,9372008965414309183681),(1582,463922444504588329),(1583,47832715681845),(1584,292763115857379348),(1585,1013430876934512785),(1586,1148555359906750654),(1587,9999933472),(1588,67076048461901),(1589,1071986468787331217),(1590,33551012273072582468943916),(1591,53332152950839),(1592,240187571441019951737509085201),(1593,9076838540032359456850),(1594,90713400713236),(1595,7121298993149788815517),(1596,572022029701234767),(1597,1144006670167842856),(1598,8302030241949530955840),(1599,1008898681883779112),(1601,342312608973602825),(1602,490943490231140372),(1603,1013428676904665284),(1604,74356059178275094559817878),(1605,292763115857453076),(1606,17114652870),(1607,459421593857802316),(1608,9408695262138332397718),(1609,217709544120398),(1610,9408663734191759081622),(1611,217707664891948),(1612,382836208453361669),(1613,7248511027),(1614,1148555358832697527),(1615,134156258173124),(1616,1035913683047981077),(1617,7248248883),(1618,981897982156128310),(1619,16624611785777595736539140),(1620,1035947774888738918),(1621,9408839382824771821737),(1622,1148524020670898357),(1623,1148524019999645856),(1624,9408708775686396280992),(1625,7121294493398921978023),(1626,140203638923455),(1627,77078282202816848447569972),(1628,981897982156111924),(1630,134155586609321),(1631,13154754729),(1632,140202632208556),(1633,981897982156013608),(1634,819754093932625941),(1635,59379802447925),(1636,67623992074276),(1637,1819489987679658030),(1638,756690503667785768),(1639,50581561843748),(1640,127006747828393),(1641,9999933505),(1642,7121298999747529859251),(1643,15089819475856402325521),(1644,12483698857),(1645,47834460512276),(1646,5838905373),(1647,27203708975713965157335084),(1648,5838708756),(1649,103366375415977),(1650,7932969249239809179798),(1651,981897982155915292),(1652,8264902534729208086580),(1653,1783472187186462788),(1654,106115691372716),(1655,1144000075715502165),(1656,8523287575947384266902),(1658,10847144917140509089798),(1659,114363102265519),(1660,8523251547150365376681),(1661,4665511347147453021144332090482857),(1662,106115020169352),(1663,423386197420032007),(1664,490925348289396781),(1665,1013431976714690720),(1666,40133650972679),(1667,74357239914028594649227399),(1668,103907406004244),(1669,869295344739156125),(1670,1144000075715485717),(1671,1008892084881104917),(1672,68010047270111171421732997),(1673,628947897897719350262158770324),(1674,32945590042491546430193692),(1675,572010485298987060),(1676,9076667382909313130665),(1677,131400163311710),(1678,569517103277397695814928760966),(1679,1108012517094187174),(1680,73752813879686781761519748),(1681,29319956398883712532529156),(1682,1108012517093662759),(1683,69520023849408354581545094),(1684,9113646445497033334948),(1685,9002880402215824334996),(1686,6641476425017444270102),(1687,30829305680793252013350916),(1688,40136536670225),(1689,1013416031312748701),(1690,1148541613527916713),(1691,13758963876),(1692,140204511649887),(1693,8523620432),(1694,69521204585161854402232454),(1695,69821590973799336581455954),(1696,3136216737647807332357),(1697,16577495204),(1698,53327656263688),(1699,3431477246563149266988),(1700,213859374194732),(1701,819754092590522420),(1702,8302034751045911183412),(1703,13960085677),(1704,292184680458810123172515741715),(1705,88253983147315782721110020),(1706,270245116848013317),(1707,9371756723147742289941),(1708,53329065574417),(1709,4990042273254063605149242020479144),(1710,127007486189744),(1711,124258304303237),(1712,69822587354720234819076232),(1713,1148539965200146604),(1714,968375087236694163),(1715,22541934690321),(1716,495231632795869496454073680009),(1717,981897982156275784),(1718,10804707348),(1719,1076487319165960318),(1720,9039904516195933970589),(1721,129756332138661),(1722,1008892084880941089),(1723,9076838540036319666348),(1724,436900846203306001),(1725,47831507533831),(1726,140203236188335),(1727,29140413947945),(1728,7674777890300112208007),(1729,7859249837935705792647),(1730,222854899770652609344622968838),(1731,238718270792957957),(1732,35736879546385),(1733,69826371108911),(1734,140203236253871),(1735,756690505009790997),(1736,126458870366249),(1737,126458870956128),(1738,139653413142654),(1739,819754096751525940),(1740,123158724870185),(1741,1022421581367271574),(1742,53330005270545),(1743,4353931557585250082898),(1744,124809201172684),(1745,9408879909723121746089),(1746,1040432130578636885),(1747,30829932870091758138081284),(1748,29139474219027),(1749,47830903455763),(1750,127007553093807),(1751,1017934476562047109),(1752,9076653868810755031091),(1753,900812294114836489),(1754,127007888580741),(1755,29319956358351318570876972),(1756,32989308690452),(1757,1013431976714281105),(1758,119861063303365),(1759,604181237950540141056274514052),(1760,864790093025173556),(1761,123157382332449),(1762,1130538762374013126),(1763,531476439183843350),(1764,4686004449718382747689),(1765,819754096751468596),(1766,391843407708028957),(1767,463918594066391081),(1768,1004420378071195782),(1769,7637807827213723418766),(1770,47832312840221),(1771,950363987329343654),(1772,8302030245798761365556),(1773,7379454290852376666167),(1774,130855843930281),(1775,869299194305093801),(1776,572010484829044787),(1777,1148555359436939483),(1778,10805747734),(1780,40134120751121),(1781,47833655287825),(1782,810733704968315012),(1783,8302034753247149400265),(1784,76775497444674020832575662),(1785,1148548760823390391),(1786,13423149159),(1787,5838708744),(1788,9408708777335730897064),(1789,7084252339178826293312),(1790,1842020079101992969),(1791,29139809861637),(1792,224853684822022),(1793,959381083329708168),(1794,134155586904269),(1795,109964048523328),(1796,126457260539968),(1797,8043730788922128744582),(1798,8302039254097393516596),(1799,139653413404798),(1800,126457260441652),(1801,8375677594009993519254),(1802,972891882211803271),(1803,119860794826885),(1804,9224241334949502181530),(1805,180756776857348563017320775686),(1806,40134926114836),(1807,9371765736939972976680),(1808,1148553160413421751),(1809,58337681387916815402066077),(1810,959367887847833733),(1811,67076719550524),(1812,66498963818601825638654092),(1813,9076811516241478590662),(1814,52232507088949),(1815,8117540287063797563573),(1816,107756502032404),(1817,200118431686700),(1818,982960056644340609500383092757),(1819,74357719596934550942761128),(1820,963870381587038228),(1821,46732801212424),(1822,405366852517289988),(1823,3320765255823653077000),(1824,7121298996998146695318),(1825,12886081569),(1826,74356280566225577106915463),(1827,9408965501208470495415),(1828,9076811512392852299977),(1829,116561655005225),(1830,17047404663),(1831,1013428127551529143),(1832,900799093063024660),(1833,2751643665),(1834,8302016736099391078601),(1835,9076820523440800456902),(1836,572022027553513510),(1837,6715272442052011352117),(1838,810733700538171414),(1839,1148544913740849359),(1840,968382234062151812),(1841,77077802691060870724173958),(1842,1783476034336047136),(1843,9003029018254412923013),(1844,68009752068149049088393352),(1845,17114652807),(1846,105015240130715),(1847,557138912105542943020330582088),(1848,959367887847587973),(1849,15905554492),(1850,222853690697250034379781447727),(1852,9408947493956988043433),(1853,4990042273254063587134293151121568),(1854,117657878831238),(1855,963856087936049173),(1856,963869286773473301),(1857,50583239294995),(1858,4990042282019698233650276585357446),(1859,50583239622685),(1861,6510313552),(1862,29319956421406662364233748),(1863,59380138156052),(1864,9408947486809692741782),(1865,100617462030397),(1866,12684271645),(1867,8302021240249378316448),(1868,15905841244),(1869,46733270949908),(1870,5756041750219114340405),(1871,8117540287062856695830),(1872,14832058428),(1873,222656809050118),(1874,1107991623487627433),(1875,64383048409795003325096029),(1876,6174449693),(1877,74357239927539943622721671),(1878,1148524020133961863),(1879,215426956565512053559178346500),(1880,53331481927712),(1881,15503630509),(1882,65289853477487868126593156),(1885,252555787978608090124245843972),(1886,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611882,get4 s2611882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb400588af1aed 0xc41c881a10b2e 0x2bc31882850ca6 0xf3c2c481c7013a) (w 0x275a016c02d0386 0x18c467688cb033a 0x276085897c8063 0xa1446b887f1305)) (q (w 0x70e31b8b08815f 0x1cbc124c51d1d0d 0xa541888910853f 0x18bc6de85908587) (w 0xae015843285ab 0x12d425785231505 0x13bc40942f7891a 0x20cc33c82350886))) (q (q (w 0x2aac210863706d6 0x8d618888070cb2 0xbf628f85251985 0xbfe31783a50891) (w 0x20d21d6c46d07f5 0xdb433982330836 0xf5650989ff06e2 0x3112219c2ed1a29)) (q (w 0x1b6467a44498c92 0x31c5f943c18782 0x125e5de875c892b 0x3aba25ac0bb16b9) (w 0x1fe415a80170086 0x226a27ac0ff0e7a 0x13ee50b8b25047e 0x3fc39e85a10569)))) (q (q (q (w 0x17a63178b0c8ac7 0x2f2236cc64d1d21 0x10642b885730a12 0xae467a82ba8def) (w 0x20ce16f8aa48f53 0x215e0ad89ef1249 0x1d46615875117b5 0x19b243fc9130ef1)) (q (w 0xdae189836b042a 0x2246570823b102d 0x194c02782430391 0x90e2d4856508a6) (w 0x390241ec6331079 0xc9415448b786b2 0x24962928dee8553 0x39c2324c64917fd))) (q (q (w 0x138c40f493381ca 0x25f63318e46903f 0x15324c1c4911d55 0x157c223454d89c2) (w 0xc61ac8030888f 0x29224c4c64f1c41 0x157c104498d843e 0xf0602183c08413)) (q (w 0x398a4c7c0bf1b51 0xb7c71149c39cd6 0xa76318829c9493 0x301a552c06918ad) (w 0xf5c1ec4adb9cea 0x2c260358bb887af 0x2bea586c0db1059 0x2ee628e8b5d9d32))))) (q (q (q (q (w 0x32e25e4c475142d 0x132c1388b831582 0x16d43c744cb9c22 0x320c3a94bdb8f0e) (w 0x120424f841d022e 0x2ffe07c8bf39096 0x25a4000843f0da1 0x2d62000c75317e6)) (q (w 0x9ec15d881903aa 0x75607f863b019e 0x12043a983bd19d5 0x1bcc0668c31118a) (w 0xf740e785bb0dc2 0xef666883970b3a 0x65c5da88bd1661 0x212a379c589016e))) (q (q (w 0xef66688397077a 0x2ef245ec54b0d6d 0x77452b48c58aaa 0x7543c94b31942e) (w 0x33c5ff4bf38f02 0x31a42a288bc97ff 0x22f63b78659159a 0x3cc13f82bb0e15)) (q (w 0x2fcc45e8bff014a 0x18ec0d281bf037a 0xf740e785bb0dde 0x2cc40cc83bd0b3a) (w 0x152c69f40a588ea 0x22f406788ab1926 0x33e2079c4810c76 0x3ca5ffcced05be)))) (q (q (q (w 0x16ec37086ef1b4a 0x301e2ce83dd039e 0x1e8c105828b17fd 0x1e045f9844b14ba) (w 0x64c59880a5180e 0x16242ce84750312 0xb7c0f740a5877a 0x112c3d18b3184e2)) (q (w 0x2ffe4de81bd0f02 0xecc298889f1949 0x32345de8b23118a 0x16242ce8bff17e6) (w 0x227e0528d37077a 0x12fa462c0ff1219 0x13b463486b70a96 0x16944628ca50cb2))) (q (q (w 0x18ec1d983c50b4e 0x7941fa454b8902 0x1cb41cb82711262 0x112c616884b0f06) (w 0x152c0dc80cf08ea 0x34dc44f83bd117a 0x73c2dd86ef014a 0x2d642c4859d07ba)) (q (w 0xef444f88bd019e 0xf740e785bb0dde 0x841ce40a58b3a 0x3cc32c884b18d2) (w 0x1b8445e80cf014a 0x73c2dd86ef0d9e 0x227c1de859d07ba 0x3b46d8860c814b)))))) (q (q (q (q (q (w 0x196441387530666 0x292079c4810c76 0xac69b40a59b4a 0x9ac6a7402b8b92) (w 0xc840908e18877b 0x2cbc64f41218cce 0x13f22a5c60f1a86 0x153c02044fd8742)) (q (w 0x31a42ce83dd0b4b 0x18ec2408c790cb2 0x2d1c10d86408b4f 0x18ec63c85a714aa) (w 0x1bf22d3c59d0902 0x143452a8b47153a 0x32321fec48107fa 0x44007800b0722))) (q (q (w 0x28b43c9464193c6 0x19041e28b230486 0x2942c484751ade 0x8f471b42438b4e) (w 0x1cfa35bc5f70b56 0x1764367c781133a 0x18c401585290d6e 0xe842e484fd0c1e)) (q (w 0x162423a84810486 0x127a121c5a7014a 0x17642f946ef9aae 0xac28285290dde) (w 0x2c8432083a10b92 0x1204121802d0ca6 0x169c052858908ea 0x1bbe3318de28487)))) (q (q (q (w 0x1e8a37ec28d1751 0x29c46a7489f8896 0x112c3d181210416 0x1e042c48a5d08ea) (w 0xb42d382430dde 0x484616873e8243 0x90c377802d0f02 0x1bbc67741218b4e)) (q (w 0xea45ec5a70486 0x24360ad88c58626 0x1e8c0bb8d890e49 0x3fc5168b430b02) (w 0x4843c988bd0a42 0x169c12186ef0eda 0x158a052c475014a 0x28b45a14121935e))) (q (q (w 0x2482121c4750a42 0x1e8c121873f1a1a 0x1f643c984810242 0x30c2090c0a515ea) (w 0x1e7c1ff8cdb077e 0x169e3038a4a8487 0x1e7c2d082430576 0x3fc3a9843f0902)) (q (w 0x158a121c63b159a 0xcf446248bd867a 0x14842c0815116ca 0x29423a88bd0e76) (w 0xa9407f81210aaa 0x24c62908b42918b 0x1ca41998cab1141 0x1cec2db856319b6))))) (q (q (q (q (w 0xa9446282431262 0x155427680a508ea 0x1a5467545638242 0xfd44e88397118b) (w 0x390c08c805900c2 0x14845a18dbb0e26 0x11d424082a50e5a 0xefc2aa87530766)) (q (w 0x1e3c09087530776 0x18607c8563014a 0xdbc0a885c30b01 0x1e7c2db875c8243) (w 0x16541cb81210777 0x2bec1278267043a 0x1692090c3610b96 0x158e32c8c6918f2))) (q (q (w 0xf74240863b0fb2 0x16522d2c4ed014a 0x237e0cb8bad11be 0x26be18285c50405) (w 0x205a46fcce311be 0x29762a78a2d9b3e 0x16962d284810c76 0x127c250851b0001)) (q (w 0x112c3c08bad0176 0x25a42988b430f46 0xa9439f852101f2 0x13b423a83dd0902) (w 0x16940528d9500c2 0x1a1c19981208003 0x193c4be86630aaa 0x11d424080610002)))) (q (q (q (w 0xd8454a4001814a 0x1dbc11b878280c3 0xfd41d9880b198a 0x65c1d0827103d2) (w 0x20bc3c041219a6e 0x336c45e80cf0f46 0x2943c987d90e7e 0x33c2654237854a)) (q (w 0x82c66d8701176a 0x44005800f117a 0x34d45c18ca9194a 0x29fc00080a5046e) (w 0x132e23a85fd0b96 0x3992121c2430f05 0x5bc3708a931926 0x22f421f87210b76))) (q (q (w 0x120407f8acd1012 0x5bc41886888b4b 0x329438985df0ab6 0x29411b82430b4a) (w 0x4841ee83fd0002 0x132c127827104e6 0x169c608412188ea 0x168406680c10576)) (q (w 0x18ec1fe875319b6 0x1a2211bc0ff0902 0x132e5c185df06ee 0x8de3ad82370ed1) (w 0x48605283dd0242 0x25ca2d2c3131545 0x9c42a785a79a36 0x16ec48982428b77))))))) (q (q (q (q (q (q (w 0xf741fe80a5046e 0x32a2090c1210c76 0x5e449e8b870996 0x19ac0d38d46846f) (w 0x1ff41b582b505d6 0xccc11f85c50416 0x8fe34485f31132 0xe845c381510979)) (q (w 0x8fa121c53108ea 0x90c6548b830bbe 0x25b46ca82370776 0x14c421f82a50e76) (w 0x423a8acd0ea6 0x3fc0ea877d039e 0x29409085b70f1e 0x33041de879e8243))) (q (q (w 0x177c69b8ca883ab 0x1df46608899033a 0x1f645a881d50896 0x48400080a508ea) (w 0x87469b8cc2814b 0x226457d85df04ce 0x16dc66084750b96 0xdc4749878083ab)) (q (w 0x1c943d1816f0896 0x25cc5a9824f04e2 0x338c1958cee843b 0x1b3a11bc44b0f02) (w 0x8dc3d18bb51a66 0x278a11bc4810416 0x8fe12f85e314fe 0x90e2e5826715f5)))) (q (q (q (w 0x90c11b823f0439 0x16dc09080010eda 0x2d440ea421d814a 0x2940908001043a) (w 0x153c51680408003 0x19641fe8c6918f2 0xf74240863b0002 0x10655e8a168003)) (q (w 0x25cc052c5d117c5 0x16aa0eac2710243 0x192c310889b047a 0x119c2378640843b) (w 0x19d42ec86ef1132 0x20441628686846f 0x15540f881f7039a 0x1c00580270cc6))) (q (q (w 0x17f4233846f0762 0x99c2e58cbf0326 0x8de0ff82371072 0xc141888ce31c21) (w 0x1e7c390815f06e2 0x2b04127827104e6 0x8f641c8ca908de 0x1dd211fc5d91385)) (q (w 0xdc4182831119c6 0x9cc3cb871902be 0x11bc560824f04e2 0x20e411e85b51ad6) (w 0xd842ad8555047e 0x411b84bb1982 0x2b345ed415f8932 0x14c42ad88c30002))))) (q (q (q (q (w 0x8f60af80010976 0x2c943448d8d1135 0x119c229423f8bb2 0x17240ee8b4a854b) (w 0x2062162c5f30bf6 0x6240cb8d4d1142 0x165c2bb85790a42 0x11bc00783b116ee)) (q (w 0x183c30d82a5058a 0x15c02782fb0d06 0x734105889b000e 0x1a243fd84990482) (w 0x9ec29082c2809f 0x65c45f8e10858b 0x1a0c6a183bb8312 0x11bc00783b10cc6))) (q (q (w 0x8fc5ed883908ce 0x411b823d02be 0x165a225c0070932 0x183c30d83b10776) (w 0x112c2f98e790b92 0x8fc5ed8839000e 0x411b823d02be 0x16d46b543bb8932)) (q (w 0x9cc047444b9952 0x119c22985fb048e 0xb0e13d82c2811f 0x103c16182c50fdd) (w 0x6240cb81991c22 0x42258bdb1072 0x39b42e18b768587 0x165c1cb83b11cce)))) (q (q (q (w 0x1a0c307861b0586 0x1eb4047844b0cc6 0xd5c02783bb07b2 0x120425d86890ff6) (w 0x8f411f8bdb1072 0x40af8499046e 0x1ccc2da873a809f 0xeee240899d011f)) (q (w 0x2fb42cb842f0279 0x14846b88b770c4e 0x2dda1ecc2f305f6 0x2ec5f6862713ca) (w 0xeec7088631055e 0x177c225848107b2 0xbcc17d823d047e 0x13c2f0820b05f2))) (q (q (w 0xbe60008499046e 0x36ec04380eb0279 0x384400683bb058a 0x6240cb81990586) (w 0xd5c17d82f305f2 0x82c0af8bdb1072 0x177c22585e11136 0x8dc11e823f009e)) (q (w 0x15ea043c0010932 0x12ec27c80eb89ce 0x23a161c0010932 0x2ddc290881901a6) (w 0xec42c885ed0586 0x6240cb81991c22 0x112c0af8bdb1072 0x183c11f804f0bbe)))))) (q (q (q (q (q (w 0x21c4d3861d0c36 0x411e8499046e 0x17bc0038a9e8587 0x350c2c983b1004e) (w 0x269c307861b0586 0x8fc41c815f010e 0x424c8237047a 0x3aa027c04f0bc2)) (q (w 0x8f4027846f0976 0x2062043c0010932 0x6240cb8e1101a6 0x14a4215808f0b2a) (w 0x2f6c02785c9010e 0x57c11e823f1072 0x13e0008499046e 0x1832043c3b31015))) (q (q (w 0x65c69040d3991e 0x3ae2c4863119a2 0x3ca0afc54f1a7d 0x302432983b30ba2) (w 0x60442540f3978e 0x3cc3c383ff0736 0x34fc6348c790a8a 0x9fc30486070902)) (q (w 0x3ce0df80370c76 0x1e4c62082df113d 0x151435d423d8976 0x18342c38c1d1a7e) (w 0x36943c3865918d2 0x120431d823d01e6 0x2d62079c1bf0b3a 0x4143d4423d839e)))) (q (q (q (w 0x35406186930d5e 0x18ec079827b047a 0xdc2ce8001009e 0x57c3c040f3839e) (w 0x18ec0df80eb01e6 0x402784810932 0x16e43cb40eb800e 0xb43ba40f38eba)) (q (w 0xb43ac415f8f0e 0x57e0af85b90eb6 0x212c1cb854b18e5 0xa4c2408589000e) (w 0x15141ff423d82be 0x60411fc7050bae 0x31e449d815f047a 0x120431d865918d2))) (q (q (w 0x407580370b3a 0x13c00080eb0d3e 0x34c054839a81d7 0x127c1ef850d0ea6) (w 0x31a4240863b1096 0x34e11f8c310153 0x8f61dc80fd0ea5 0x8fe3de83fd0ac5)) (q (w 0x13c240863b047a 0x8fa11ec59d0002 0x42ce804f0902 0x1964054423f8c76) (w 0x2a631d848118f2 0x120463c859d01a5 0x8f431d865918d2 0x30446240d3847e))))) (q (q (q (q (w 0x336c1da83df019a 0x1db44a487931012 0x12ec11f85b901a6 0x3ac02780010902) (w 0x383a069c23d0b12 0x402780d31276 0xf8407e80a881d7 0x2f6c46f8e11019e)) (q (w 0x120431d85b501d6 0x40698e0f1072 0x29743dc40a9809e 0x13c0698e0f0152) (w 0x631d84810002 0xc5c10182191101 0x14041d08e54809f 0x19ba054c54d0166))) (q (q (w 0x143a069c65b09de 0x42474240eb88b6 0xb42006c655001a 0x1e6a07ec2db19da) (w 0x165a11ec7990002 0xbb415c423f8752 0x15645a242c385de 0x14946b542c58c9a)) (q (w 0x36c5b842f38a3e 0x65c1f486b685f3 0x162432885a90342 0xbee3188c9f15be) (w 0x45a1cdc5a10fd1 0x28d21d8c063019a 0x28d21ddc43f0882 0x82a1ecc43b0872)))) (q (q (q (w 0x366c42a83df997a 0x18a414583de87c3 0xb4c14583e087bf 0x10ee29d8a5287c3) (w 0x5c08a86490009 0x14f40ae81190892 0xa5a002c5110a32 0x10fe13d82b912ee)) (q (w 0x2c72220c6211891 0x2d844fa44498a4e 0x123428f86e88897 0x2ed441481ee897b) (w 0x3542265c2e1032e 0x1d4c2d083c111ce 0x12040818a1d139e 0x6640fb41038c76))) (q (q (w 0x13be10286968783 0x932280cb991919 0x143e0e2856500a2 0x128a2a2c52317bd) (w 0xa14433454b8c06 0x15de2a086de8ac7 0x1dda2bcc1bd1ac1 0x105c4fb4587815a)) (q (w 0x1de42408173093a 0x35ec61445a18eee 0x33406085a102e6 0x1de43bb8481093e) (w 0x4546fe811a8183 0x16ee12a8a7a8b43 0x1a722e1c53b1121 0x218408c828300ca)))))))) (q (q (q (q (q (q (q (w 0x1dbc31e80f7138e 0x17f22f1c33306b6 0x198c2ef8cb90b9a 0xffc2f186870d12) (w 0x178e33e82750a6e 0x13ea2f7c3b70c01 0x1bbc3448a891132 0x144406044fb8bb2)) (q (w 0x5cc4fb40c18932 0x18264f78c968c07 0x18361c48df9123d 0x27ba320c60517b1) (w 0x3e4260469382b2 0x1a7e4c28ae88d2f 0x20d2357cea30d79 0x9443946cf8a82))) (q (q (w 0x15ca370c627172a 0x171c5a347a988ae 0x175a3f4c6fb07fe 0x14ec51186bb0e06) (w 0x142432c86370b3a 0x1c0e29d8d170a2a 0x196444984330cdd 0x1fbe3178ade8867)) (q (w 0x1c0e3c0815d0e05 0x20260de80a50b35 0x20246e082df12f5 0x1dd2404c653037a) (w 0x1ddc0588bf70b72 0x37043bd87590002 0x162436d40b19012 0x1ddc44985c50c5e)))) (q (q (q (w 0x37642ed8c090002 0x1ddc05885050226 0x1e04381877b0002 0x42c1e98cf08163) (w 0x9c46b28c170ee6 0x209a36dc1bd05be 0xf7a381c2d90666 0x17443ed43df8c2e)) (q (w 0x1de436d87711812 0x10ca30bc7810162 0xd4c4f780c91926 0xd142a88145146e) (w 0x1d640568777146a 0x2c43bc85d1104e 0x57a219c6170f02 0x1de41598433142a))) (q (q (w 0x2cfa058c6170162 0xbfc0af44338a22 0x185e02d869485ff 0x1a3236dc9bd0161) (w 0x1f6e311847f1576 0x2c2404c5191621 0x1eb465c48119312 0x222a418c5d90dde)) (q (w 0x18bc425c20b1136 0x1dec060877705fe 0x2c8c1d987db1062 0x57c6468d7d0bb2) (w 0x1d6405886530566 0x18ec40887710b12 0xb52060c6db0ef2 0x23043b842ff8b9e))))) (q (q (q (q (w 0x25842ac89890ef6 0x1dd43bb86db0162 0x1d6406080ad0b72 0x19d453040c18db6) (w 0x9b445687108b9f 0x156c65c85cd17fa 0x472136c6ef09f6 0x10f40a7814d0202)) (q (w 0x1bdc28486a50dca 0x2b745f284190d7a 0x9641288a290ae2 0x1dec0b1853d06de) (w 0x1ddc056877904da 0x30ca080c759041a 0x141c514893f0d9e 0xdbc128811d82c6))) (q (q (w 0x4043ac8163041a 0xccc1b0835b0ee2 0x53605886db0182 0x43bc855909f5) (w 0xd841ad87710202 0x2c436d80c10666 0x32f2058c14d0ef6 0x1a1c3ac86110c42)) (q (w 0x330410683330c12 0x10bc11640c182b6 0x172c65f819315f6 0x53612886b88203) (w 0xc14080875913de 0x3041b7836d049e 0x83424c815b1452 0x17d2060c6551982)))) (q (q (q (w 0x174c6a388930b8a 0x209c5148a010ba2 0x93c49b82110cb2 0x1e041a2815b10f2) (w 0x2c43be86390182 0x84432f89348183 0x24dc33d89e90bfe 0xd1431c815b10f2)) (q (w 0x15647068781082a 0x2c43be80c10a62 0x15043a386e48183 0x141c619811d0c06) (w 0x1444080ca13127e 0x3043bd816307ba 0x46407a8c30823b 0xffc36f84510236))) (q (q (w 0x27e4075850713a2 0x4743ba816301d7 0x2ce2060c0c10ef6 0x1de4000877b0a22) (w 0x2b443f40c18182 0x53e0608777023b 0xefc4ee8be5145d 0x180429e80f91842)) (q (w 0x161c3bc426d82e6 0x9b63be863904da 0xc541eac3d50ae9 0x2c4136443d8a32) (w 0x1df2136c77b0182 0xdb22ffc0b10b6a 0x19bc0aa86571356 0x1414293872b1366)))))) (q (q (q (q (q (w 0x14c42ff877513aa 0x53c3c0864f04da 0x161a0a7c0c10eee 0x3e43fa41558182) (w 0x1caa2c3c0b10efa 0x149c1f980bb11a2 0x1ba41d289970226 0x1dd434b83b309c6)) (q (w 0x9b406087770b0e 0x53e0aa8779029e 0xfe20aac0171821 0xecc271848d1512) (w 0x258c3ba8639098a 0x11fc245877901da 0x3043bb877d029e 0x112439545878162))) (q (q (w 0x11c08c877302ce 0x1dd4271858700b2 0x123c23f80ed12c6 0x122c058877d0ef2) (w 0x11260608777029e 0x1c03c82e91271 0x124174885a8b0f 0x2c42c3877300e6)) (q (w 0x1ddc0a7848f06ce 0x380a224c4490182 0x2f3407c84c50766 0x1234247847f0ee6) (w 0x2c43be86390ef2 0x3043bb814f0916 0xe9c69e44c58892 0x138c22484c5000e)))) (q (q (q (w 0x1ddc0a7848b0162 0x3e44b144498182 0x1de423f84490eea 0x53c24580b10efa) (w 0x30613680c10eee 0x14542b7841b0cd5 0x3e44ee8154829f 0x55629e815d0c02)) (q (w 0x18e455985150a12 0x380a136c0b10efa 0x1e02224c47900f6 0x3043b8854310c6) (w 0x57449f86de898b 0x150429b84c50fe6 0x9b43bc80ad0eee 0x2b44218776898b))) (q (q (w 0x131413687790b0f 0x3ae0ae80ea898b 0x5442ba874f0dc9 0x1c440ba872b0a26) (w 0x1de40568777098a 0x1504060877104da 0x116c2f145ff8a6e 0x1e042ff857508aa)) (q (w 0x195429885410a86 0x5d4395851302a2 0x2b43bb84c50e22 0x3043b8826d0ef2) (w 0x5d439585130ae2 0x1de405687770e22 0x544060877104da 0x32dc64e445b898a))))) (q (q (q (q (w 0x14c42a187750f02 0x15d42b8845508be 0x13140a8845b0a22 0x9b43bc80ad0eee) (w 0xb4a136c0c10ee2 0xf0222dc8b707be 0x138c4cb43c180f2 0x43c00080b50eee)) (q (w 0x2adc6f680530ef2 0xf7c1e0845b05a2 0x90c6768385040a 0x34cc13882df1c22) (w 0x16dc3ac80c10ee2 0x1e0222dc0b10efa 0x195432787791756 0x3043b880b108b6))) (q (q (w 0x1eea058c26d0ef6 0x3062a481450aa2 0x1994337882917cd 0x9b61ad8c9d0cae) (w 0x1e0422dc0b11471 0x1dec3ac87770b9e 0x1e040438c8c898b 0x1de42db8b570efa)) (q (w 0x2c43ac876f0eee 0x1df45f08774810f 0x1e043ac85b70b72 0x131422d8771010e) (w 0x6945e140878ef6 0x31743aa83b30efa 0x1dbc082853d0982 0x2b43bc87810162)))) (q (q (q (w 0x116e043877b0eb2 0x14ec30e847f12b1 0x16243bc845b06c6 0x2b43be8775074a) (w 0x1d6404385b70b72 0x142b740878ef6 0x14e407f84c1086e 0x163bd80b10ede)) (q (w 0x1aec359815519e9 0x10c3028487029e 0x1d545e884c10986 0x1404381cf0c7a) (w 0x2c43b7877b01fe 0x10f2002c77b0a7a 0x161c3bd408782da 0x1b920b6c0050ef2))) (q (q (w 0x3ac07b83ff19ae 0x27dc21c887d0a6e 0x1ddc2888dc3127e 0x1dec058876f015a) (w 0x160b680050ef2 0x1de20b6c271142d 0x4743b843639276 0x10f62dc8758823b)) (q (w 0x19441e48e57164d 0x21242e885b70efa 0x10f43ba84e1104e 0x4743bb80010ef2) (w 0x1dc4002876f067e 0x1de208ec7590162 0x1dbc298855917a2 0x1427d80050162))))))) (q (q (q (q (q (q (w 0x352a08ec11d0f02 0x1dc408e843d8162 0x1dbc0d58aa8823b 0x1d6408e877d0162) (w 0x3dc486411d8ee2 0x269c199845b96ca 0x142ac80b10ede 0x732243c7710c9a)) (q (w 0x7bc0fb84c58092 0x121c27dc2670326 0x178408e80b105c6 0x1df44ec8774890f) (w 0x2c43bc876f0c7a 0x27541cf87ae8b0f 0x161c23a84e31776 0x1de400087771bb2))) (q (q (w 0x143b885df090e 0x93c13b8710890f 0x4742c3897316a6 0x1dc42438005087a) (w 0x336454485fa84ef 0x193434186650cc6 0x1424382770ab2 0xc246a34277823a)) (q (w 0xdac2ea85d31126 0x121e32c88270b8a 0x9cc428816f0e21 0x474058876f049e) (w 0x121c2fb411d8ee2 0x1ddc08e8e1108ea 0xcfc3be8005015a 0x9dc3c080b10ede)))) (q (q (q (w 0x168c39e411d8ee2 0x1dbc3bc80ff104e 0x1744413416f8162 0xcfc0b7811d090f) (w 0x1dbc3be82770f02 0x361208ec0b10ee2 0x44430580fb09e2 0x8e44288871056a)) (q (w 0xcfc0788a510ea2 0x204a0b7c4430c7a 0x7ec4ff851b0a1a 0xad42708a7c83f7) (w 0x29440b782390eea 0x21243f1844303f6 0x2b43bb882706d6 0xcfc32c82c70ef2))) (q (q (w 0x1dc4002876f0c7a 0x5be08e859d0162 0x10f42fd824f10c9 0x1e0437785d91512) (w 0x143b8811d02de 0x224094814a823b 0x1cf41d982a50ce2 0xccc2e2815319c2)) (q (w 0x1a0c34485f90cae 0x177c2ad872b0cfe 0x14140898dd90a4e 0x1dbc07f8005023a) (w 0x5ec69640898162 0x2c0c2c0877502a2 0x1408e84670ab6 0xe7c5dd87ac8253))))) (q (q (q (q (w 0x27542aa8cb90b62 0x4a44d0847509c6 0x1de407f80050112 0x1e0405680b10ede) (w 0x26d43d74089823a 0x384427189d5103e 0x25cc70840ad800a 0x156c344835704d6)) (q (w 0x192c0568dd90bbe 0x474044860f0c3a 0x8da044c781000a 0x156408e8d630486) (w 0x143bb80010ef2 0x2243bb8a610eb2 0x372a044c11d0f02 0x365a056c0890162))) (q (q (w 0x47629880890162 0x1dba094c46f1581 0x52e04480b106c6 0xd443488d25104d) (w 0x38442c4814b0ca2 0x52e04480b10ede 0x52c0568b1b0ef1 0x224a002c005023a)) (q (w 0xd4441385d10306 0x141404480b10ede 0x3412002c0050226 0x15f2044c54b01f6) (w 0x138422540ad8a4e 0x44e53487e28163 0x10642b9821118d9 0x228c501885913d2)))) (q (q (q (w 0xd140b1836f12fe 0x52e0ac871c823b 0x1f2a0b7c55b1a05 0x25cc6e8418398a2) (w 0x2af46468e6b1436 0x162471b41fb8bb2 0x12108c64b0bb2 0x8440c142439196)) (q (w 0x1020c1c78b0eca 0x2a943da404188ea 0x2ed4002427781ee 0xd8e23a8cfa854b) (w 0x1ec221ec41d1169 0x232c19080051d02 0x156c52f444b860a 0x57435144f18aaa))) (q (q (w 0x54c351457d80d6 0x260c683800e8b0f 0x173e26e8e968b47 0x9a619282690711) (w 0x1eac146810905b1 0x1e6a2f1c653184e 0x19e419985e30a9e 0x174432c86370cee)) (q (w 0x178e60487991b6a 0x1544d18da31929 0x2dd22ffc5890096 0x212c33181931b7a) (w 0x17fc3d5848f1212 0x113c2c486531afa 0x17fe6da862f1812 0x17fc3d184990bc5)))))) (q (q (q (q (q (w 0x17fe1a68d2e8bc7 0x1c0232fc283194d 0x163e319858f161e 0x17f2338c0cf17e1) (w 0x9d423c8389196a 0x1a8e12081cc8cff 0x1a961ad89891ab5 0x2a6a359c0f712b5)) (q (w 0x8454d441f883e 0x1aee40c88c90946 0x1b3e326855d1725 0x3a7a36dc5251059) (w 0xfc2388c525073e 0x3ec43d472b878e 0x1214241801b082e 0x23a408a85750236))) (q (q (w 0x144c06488e1103a 0x226c181451382d2 0x4d609a820b06ae 0x1d1e6718cb30995) (w 0x2cd418c851911fd 0xf40aa84068ea3 0x18042b98419086e 0x46431d853d1602)) (q (w 0x3a32203c15d002e 0x33c2888a53127e 0x1241f9443782ba 0xf24540475980ae) (w 0x1dc616f85788edf 0x1dce16f82710781 0x32223bac5591981 0x195451882cf09de)))) (q (q (q (w 0xbd457444ef99da 0x356a17ac205065e 0xdfc57d432f99aa 0x393c2f585fa8eef) (w 0x38ac297477988ea 0x102c3a5c5570e96 0x17e42f5885f0802 0x33b41ac83730452)) (q (w 0x39ea1b9c65508ea 0xe2a3bdc26306fe 0x19541b9877b0eee 0x189434f4373912a) (w 0xd6c2ac892b0d12 0x8c5d0469f8caa 0x8a417a81a10f4a 0x225432a832f06e6))) (q (q (w 0x1dcc23a876f0d3e 0x29c43bc422989c2 0x1a7c114835506b2 0x11d4270876f0ee6) (w 0x2c21885f88453 0x136405c85850bd6 0xb041ac837706f2 0x11d4270876f0caa)) (q (w 0xbd618c82028583 0x11d4270876f0ef1 0x1614294800a865f 0xdce0bc89431282) (w 0x1cd21bbc43115f5 0x3b40028b131cba 0x2c05c851f0d3f 0x13841b9865506ee))))) (q (q (q (q (w 0x2a1bbc15108ea 0xddc58d855314fe 0x13841b982050712 0xb0416d832f08ea) (w 0xf0c3a542058452 0x1f1a197c4010816 0x1a4c39a437798b2 0xc6435c870d0e52)) (q (w 0x28d44038bd50476 0x195c02c837712a2 0x2c1818d110a4a 0x48c28280ed099e) (w 0xa2c67285310aa6 0x2bdc2c1858505d6 0x9d41c0837d14e2 0x1c00482c1040a))) (q (q (w 0xb6c002876f0ee6 0x13841b9832f0452 0x3062004c65508ea 0x262a091c0051142) (w 0x188c0a889250d3e 0x25f44958b070016 0xdcc19780090ab2 0x138432a822905b6)) (q (w 0x2bbc39a400988ea 0x81614981231156 0x8a631d86390f95 0x812160c26b1359) (w 0xa4c23a802b0a0a 0x81669b83a30312 0xb7c10285290055 0xbae14983a308ea)))) (q (q (q (w 0x1c03c87711a39 0x812181c3a30802 0x11d418182eb112a 0x394c38d42058012) (w 0xbae00080f90ec6 0x1d9439b8b6b0e39 0x5ec17583738f7e 0x1d3444a815106ef)) (q (w 0xc0c102800505b6 0xf6a102c00908ea 0x149461a85670b62 0x101410284e3124a) (w 0x2400384750802 0x25f4595800a840b 0x8c5cb430386b6 0x138c005851f0962))) (q (q (w 0xf14643437d874e 0xdec1c08af88747 0x113c2c189230bf6 0x1dcc00384751572) (w 0x138c1d3837d0746 0xdf623a84e31502 0xe8e2c184f30b09 0xdde0a8817906ed)) (q (w 0x25ca34fc0cf1155 0x9d403b80a10496 0x1d2e003847502f6 0x1dbe3e780010f8d) (w 0x120eac1d505d5 0x1d3403387719c76 0x5643df83770eca 0x1d2c0ea871d0eef))))))))) (q (q (q (q (q (q (q (q (w 0xc0c1be87730ede 0x2e22004c009040a 0x1cd2102c5c5072e 0x1efa181c7370002) (w 0x140918c2d19c2 0xdf628e8e988247 0x7541388bb90f7d 0x48c3a6817b06ee)) (q (w 0x169a091c76f0606 0x2d7428285810a62 0x11d43bb871d04ea 0x5e4699876f1c9a) (w 0x9d409041d58246 0x48c69981d505d6 0x45d941218ede 0x25f459581d594be))) (q (q (w 0x37da090c12106b6 0xe3c1c883f300b2 0x11d4007801119ce 0x122d3c4e313c2) (w 0xe94096474b8e9a 0x138c23a8583089a 0x3e47298728825b 0x11c16747738e1a)) (q (w 0x33b40c382cf8092 0x18cc51988d70812 0x1dde27182db050a 0x319c3bb8dd50009) (w 0x27840bd81510ee6 0x35741d28bba8ee7 0x1dcc3bbc27112e6 0x4b42d384e308ea)))) (q (q (q (w 0x48425e81210b4e 0x138c23a8776825b 0x16dc1e287ca8b4f 0x11d42d38765170a) (w 0xd6c59545a789c6 0x12f42d38a5e8ee7 0x4860048121025a 0x424730839107e1)) (q (w 0xe3c1f8412d8216 0x2e44fa800f0022 0x19542708e4f025a 0x24a405c89f4825b) (w 0x169e32a84e10212 0x42c4c184d9001d 0x4b23bbc65509c2 0x486004812108ea))) (q (q (w 0x10b42c283810bf1 0x7043ac85eb0856 0x100423a8b9d05a6 0x18ac08588230caa) (w 0x37c21c0c4e114c6 0x33b41ac8a710b9a 0x208c1c0835586aa 0xd6620084750216)) (q (w 0x24521aac40106a9 0x2e744948af7158a 0x124c270898b06aa 0x100c146810908ea) (w 0xb4c16f859d06b2 0x424249898b06aa 0x16741ac8403051a 0xd5632a84e108ea))))) (q (q (q (q (w 0xe0644a82c109dd 0xbd42c2817913e5 0x100c2e284311252 0x11d41ac87d918b6) (w 0x1dd400284e10802 0xd661c082db0582 0x18ac1c780491739 0x20542a68a6b1252)) (q (w 0xb0467683590792 0x100a1acc4e108ea 0xd541ac810b0212 0xd6627186da86ab) (w 0xe063e580010f85 0x48e1bb8b870245 0x37b42b38ead021d 0x278449283590156))) (q (q (w 0x121bbc4050802 0x394c38e442b941e 0x39a2175c2eb0eca 0xb7c434442d84ea) (w 0xbac13a8a7e89df 0x1b6e1388ac08a9b 0xddc07684750a9a 0xb0406f85ea86ef)) (q (w 0x9c442988b712e6 0x48a06fc40105be 0x48e20284010ace 0x29fc13581a31a6d) (w 0xddc06f8123122e 0x72c12288ec8247 0x37c2d88c91103e 0x39c541828d091e)))) (q (q (q (w 0xd642b3835b122e 0xddc09189e1124a 0x484200840506aa 0x24b408c40098012) (w 0x3e436d80df8ec2 0x486237815102f6 0x9d430680cb1a11 0x277426087191822)) (q (w 0x1d8472985470ffe 0x14c42b3886301f2 0x4843a68581000a 0x10043da863b0f72) (w 0x14942378405082a 0x160446185668243 0x149423784050802 0x15e40de8d688247))) (q (q (w 0x37c16f8271189e 0x48c0a8817b01f2 0x48600487b50242 0xaa44658ced1bbd) (w 0x337400282850c66 0xb342654123916e 0x18cc1548ced184a 0x2c4c00242a9850a)) (q (w 0x3e406f81230552 0x5440bc817b0e66 0x88c67640df8f6a 0xe1c0de838b1662) (w 0x1ef2091c2df04e2 0x18ec199835b1322 0x35fc1dd8a508447 0x2f8c44887ff0982)))))) (q (q (q (q (q (w 0x18ec07c854f13d2 0x48c3b0859d0f7a 0x37c3da874d000a 0x2cac6b540df8012) (w 0x167c260412392fa 0x1ee407c854f17c6 0x88c09187bd01be 0x37e00481210f6a)) (q (w 0x25043a085cf1ad5 0x18bc587412189ba 0x35ac2a98c150dda 0x137432a85a305e6) (w 0x171417a42238916 0x26c42fc80050553 0x113c3de883904e2 0x305471586ed07ae))) (q (q (w 0x88c2338557099a 0x122c26e86550b46 0x48609081790e66 0x48420084051cdd) (w 0x2406f84dd0916 0x486616800481bf 0x128c21e84831499 0x2324337821b093e)) (q (w 0x1dcc3de42238cb2 0x155c2c085050446 0x43da843508ce 0xd5600480df0f66) (w 0xd6c2ac8b870245 0x311c38c412382f2 0x35ac498847b06ef 0x1d840bc8387970e)))) (q (q (q (w 0x31ac4d7838887af 0x17441bb8275080b 0x5e41eb8531146a 0x14c41c343d78ec2) (w 0x18dc1eb83330fc6 0x33c1aa81230f7a 0x34cc3a68761000a 0x1ecc00087b502f2)) (q (w 0x1eca091c00901be 0x5ec1bb4355985a 0x1d841aa80050e9a 0x1ed432a8ea486ab) (w 0x23541aa81210002 0x37c3d981230e66 0x150c3f141218012 0xd564ca80048247))) (q (q (w 0xe1e1ad85bd0f79 0x35e21ebc2df107d 0x46461186df0a82 0x5d438c892d087b) (w 0x1ccc284851502a2 0x28822a6c7610a32 0x131c25884e90c5e 0xe2409f827504d6)) (q (w 0x141405d80cb0a9a 0x146439985110f66 0x131e3db838707ae 0x1c621bbc3770ec1) (w 0x1d842638c131ab2 0x1464399838707ae 0x22cc45b43d78f6e 0x1ccc1908e510ec2))))) (q (q (q (q (w 0x1edc38c81710a32 0x9c01981ec898f 0x12cc25b84e91cc2 0x292445b87231bae) (w 0x10f2013c26305be 0x1c64284851502e2 0x9c3b0892d0196 0x14141c384c70176)) (q (w 0xf5c19085110f66 0x9e3db85190e66 0x36f40e0808d1ba5 0x12cc17c848d0726) (w 0x33da046c3af0c5e 0x22c126443d88d2 0xa345d3408b8382 0x80c3738a4c851b))) (q (q (w 0x1ee43de8d7f0cb2 0x2e742ee85e104f2 0xa341c781c10116 0x129c730843d1b7a) (w 0xe1c1d7808d09d2 0x1ecc28485150a0a 0xc8413183050a22 0x5d4685876107ae)) (q (w 0x1edc28c8733004e 0x2884274408b8242 0x18bc282808b0962 0x4843db85110f66) (w 0x62c01b8c048117 0x1bb413f827d031a 0x36c07082970536 0x342c3b0808b0176)))) (q (q (q (w 0xc84117802702ea 0x14443d983d7060a 0x4843db85190e66 0x22e10c829a804f) (w 0x5aa046c3170406 0x2cfc2b887bd0a62 0x15c210cc15d03fe 0x1a7422c845d148a)) (q (w 0x2fc08c80f50aea 0x304c38c8377125a 0x9fe0ae8761070e 0x8641bb83211825) (w 0x32c13f428d870e 0x1edc10c828d0642 0x9b210cc0270242 0x9b616f88631592))) (q (q (w 0x8641368b3f0f79 0x1edc01387510e66 0xc9c6ef40278242 0x1ef432786a48433) (w 0xc9c3d982190866 0xb6c3db8387132a 0x23bc5074219850a 0x9b456187bc84db)) (q (w 0x86439981690a32 0x4843db8027000a 0x118446c85c6804f 0x23d450542198836) (w 0x29c56a427f8c62 0x3e40ae8407022a 0x28c2146c543014f 0x1efc018827f01da))))))) (q (q (q (q (q (q (w 0x2654193815d051a 0x298c53a84b284ff 0xa36319848b09be 0x1874247810f1a25) (w 0xe94753410f8c66 0xa3416d8a75021e 0x2f7a087c5050a32 0x33b446581c11bae)) (q (w 0xa1416d88d70556 0x36ac20341c18c66 0x70405d80f902ba 0x1cd41468737021e) (w 0x1414288851904fe 0x19d40028027167e 0xe9c0728946821f 0x1ce449787c10cde))) (q (q (w 0x270432c8305064e 0x706318828505b6 0xc144978a330f81 0x1d7c055888f0556) (w 0xa1416d82b30382 0x3a845ef41c18c62 0x2d4055883d060a 0x3f402982db0ebe)) (q (w 0x7042728e25050a 0x14c32c82db0976 0x3a6a05ac28501fa 0xc1419387391a1e) (w 0x5d468781148383 0x1c7c13a838302a2 0x2a9a13fc7671ca6 0x7044ab827f04e2)))) (q (q (q (w 0x4243af8a790f82 0x3f402980b50f92 0x3b414282db19da 0x2ac31882aa816b) (w 0x1f220e0c28505b6 0x1d7c085805312f6 0x8b213fc28505b6 0x18cc01487c106fa)) (q (w 0x66c4e08739054e 0xc940e0827f0562 0xa1416d80b504d6 0x11c4348d928053) (w 0xb6c1f681c10ebe 0x93205ac2cd0ca6 0x2f7a026c04d1762 0x2ac403819b8a0a))) (q (q (w 0x29c42a7804d0ebe 0x24bc3e088cb063e 0xc1400283270e72 0xe9c072894c809b) (w 0x1ce449787c1009a 0x1f2405a8305064e 0x187432a82cb059a 0xa600280290c1e)) (q (w 0x13632987471b25 0xa4026803113cd 0x140138121021e 0x377c55e8af68053) (w 0x11e42fd4031870a 0xdfc2f0804d82fe 0x255401883271196 0x1f541ad893d1d5a))))) (q (q (q (q (w 0x24f205ac28505b6 0x29c419382db009a 0x36544658245063e 0x232c676894b036a) (w 0x136192828505b6 0x146432a8b170f9d 0x1344aa873f01fa 0xa1416d8327064a)) (q (w 0x1d1c6ca404d816a 0xc44aa40b5805a 0x13405a835b1d5a 0xb6c01381210052) (w 0x5fa013c005050a 0x29a406b402988f2 0x13628a82068063 0x212a05ac8750021))) (q (q (w 0xbfc4ef40d79afa 0x2aaa087c89b0cc6 0x11c42c2417f8c0e 0x81e0bf82968383) (w 0x9fe29485210015 0xa362ed83cf0ac9 0x2a92155c1b91a3d 0x37415742b181ee)) (q (w 0x14cc6e342cb8512 0x41c1dc84c0859b 0xae432f82b4820f 0xbfe2f28b2885b7) (w 0xc7e48f8cad1235 0x382a1bbc48d0b19 0xdf62358463179a 0x1cda1bfcccd0eb9)))) (q (q (q (w 0x7021c1c79b062a 0x3c70541c182ee 0x2d614780b4870f 0x19b21d7c3110f61) (w 0x1ae21ebc3171a02 0x35fc3d883ed9c6a 0x123c1be441b84f6 0xe9425e86e907f6)) (q (w 0x11762408b8e887b 0x702230c15b0eb9 0x154c66144638a52 0x11ae193800488d3) (w 0x12238c51911d5 0x1844319868711e2 0x67416544a78c7a 0x1a1c1ab8325021a))) (q (q (w 0x2b9c52384b309ee 0x15a42538751000a 0x3b45a281270566 0x11c4245864d09aa) (w 0x2c643b244718eda 0x1d8a238c471094f 0x2722238c4710a26 0x2f408c44b79b1e)) (q (w 0x10e407b8537022a 0x145c28c89790aea 0x129c26f876102d2 0x2f623885130ec6) (w 0x358a238c3331675 0x26fc15744a78b96 0x18c40ce822d026e 0x1413583290c7a)))))) (q (q (q (q (q (w 0xccc24885031ac6 0x129c32686630d0e 0x1a1c1998b3b0e52 0x4de326863d0cc6) (w 0x150437286170dbd 0x27dc075850713a2 0x36ca263c15d14a6 0x1d8c5588175141a)) (q (w 0x2ec263813d027e 0x57408c8115002e 0x1054100864d01ee 0x4fe6b18329010a) (w 0x13966b1826b1705 0x2ac409e8de50275 0x2d3c387413b81da 0x136c076813b0102))) (q (q (w 0x1fec2728761112e 0x4dc09f8cc30bbe 0x1ca419482010c9a 0x2292040cd6304d6) (w 0x4de34185f90cae 0x49409b85d91071 0x330a09dc5050c9a 0x4f613585df14fe)) (q (w 0x14143268125026d 0x358c135813b027a 0x24fc00b84c6824b 0x4de0ae80f70232) (w 0x20409285230ec6 0x9d45bf40818e52 0x137c435412582ea 0x115409288dd0ec2)))) (q (q (q (w 0x16408a85730176 0x3dc09b81190ec6 0x157c2ae8cc302ba 0x20639480810a62) (w 0x4ee29584df1619 0xc1419387f10009 0x4fe7538004827b 0x2063b680bd0101)) (q (w 0x2f63b08ddb0365 0x53c05e83dd080d 0x1d5415c8605069a 0x33fc26182cd0982) (w 0x14f408286490ffe 0x31a43e940bd8c7a 0xe6c15d41b38902 0x1d4c00f81b30c0e))) (q (q (w 0x144422e8bf10206 0x2f43b241038c7a 0x308c48140818102 0xc9e4c48838817b) (w 0x3e4203439b8eb6 0xf74053440793ba 0x27d2261c53d0736 0x424494813b0d9e)) (q (w 0x137c5318b1d0dd6 0x130c3b284c78916 0x146428887290ec6 0xe6e3ad85050736) (w 0x1d8c261c437004d 0x131e1ee875b098e 0x14ac29189db1985 0x1d8c272c48b09be))))) (q (q (q (q (w 0x1d6c1ee84c70986 0x1c3c1948c12898f 0x15c422f85311982 0xe6c1ad815d0aea) (w 0x117e26387610eb6 0x9b2263cd8f0229 0x1ca43a8800502ae 0x55e1cd875b08be)) (q (w 0xe6c0ab8ab30ec9 0x45a040c76d0102 0xbf20abc0650196 0x160c2c2826d8ab6) (w 0x1d9407c8aa48737 0x84412081fa88bf 0x7ee41c832714ae 0x7ea193c5310d2d))) (q (q (w 0x1db4040876709ba 0x318c136858283f7 0x2043b3847b02f6 0x15542bf426d8eda) (w 0xe6c23382fd1986 0x117c38744e98e82 0x117e3b081fb04da 0x117c36c80ed1549)) (q (w 0x1d9c0fd826d0e1e 0x7ee3b0876d0102 0xac43ad8a0f0ee1 0x15643b0806902b2) (w 0x1db43b180010eca 0x9b6040876703f6 0x9ac1ad8c1b0bf9 0x1d942ac847b1ac6)))) (q (q (q (w 0x5ec0fd87630002 0xac63b680810ece 0x9a613482e50715 0x117e0d781b10d5d) (w 0x117c0d28a570ed1 0xad43058281093e 0x3dc1348333138e 0x1414158875b0c7a)) (q (w 0x9b4387817b163e 0x15646b1826b041a 0x1db43b180010eca 0x7ee040876703f6) (w 0xe6a134c0010ec5 0x2d8c3b2426d89c6 0x11d413687630002 0x48425b875a84db))) (q (q (w 0x9b40bc815107ba 0x2043b3876d03f6 0x2c6c19782fc8503 0x12158c5590c9a) (w 0x20044e4822712ca 0xdec1ba83790bf2 0x2cac2ef833306ae 0x330a197c15108ea)) (q (w 0xbf44ea85550e22 0x138c1588765065e 0x5e407b82810ec6 0x4843ad826d02a2) (w 0x2043b381fb07ba 0x24ec3b240818eda 0xf74004875b0102 0xd444b5858283f7)))))))) (q (q (q (q (q (q (w 0x2040fd847509c2 0x9b61ee80090eb6 0x2041a8896b1249 0x1d6c07b84c70ec6) (w 0x5440bc83dd0012 0x11a44ea428184da 0x131c3b182fd0502 0x9b40a8817901ee)) (q (w 0x7ec1ee80090eb6 0x131c3a187628013 0x5e426c80ed02a2 0x7ec27080091282) (w 0x7ee3fb875a8013 0x1d8c136c5050309 0x2459f87668503 0x1d92140c2810102))) (q (q (w 0x150c1ee8281014e 0x10cc04080090ece 0x2604080090ece 0x20e2140c5430101) (w 0x115469d42b18166 0x18dc2a1811c865f 0xdd60708c00823b 0x180a053c53d014d)) (q (w 0x2fac3b1893f15b6 0x1d942a085370ec2 0xdee0ad8a29014e 0x116a1cdc8450009) (w 0x38c002445b867a 0x1d741bf831101c7 0x11a6000876488bf 0x1ea225bc20d134d)))) (q (q (q (w 0xa2400244c78a72 0x140e28485708513 0x1d92283c62f0e4d 0x15ec3ae85591842) (w 0x1d92289c6750102 0x56408c855301f2 0x15fc38788dd1986 0x318228bcc630e82)) (q (w 0x3322299c167018e 0x206c1b88aab041e 0xa840fa420f861a 0x238c08a41f583e2) (w 0x6460c88004861b 0x12156c2ad0009 0xc94002454d8fc2 0xabe1578004864b))) (q (q (w 0x39a153c2a70009 0x36400240e78526 0x37606e800481b3 0x12072c0e50009) (w 0x18cc00242a18542 0x15e631880048acf 0x12170c2e10009 0xb740024195832a)) (q (w 0xa16142800485bb 0x12143c2870009 0x65c00243238646 0x6760ce8004832f) (w 0xba20d0c1a10009 0xa4c17242e98526 0xb8e14982e285cb 0xcb20d1c2930345))))) (q (q (q (q (w 0x22ec002432d8526 0x163614988c68aff 0x12195c32b0009 0x25bc002459f92ae) (w 0x176e4b880048b7b 0x12151c2a30009 0x281c00245e593ae 0x183650580048bd7)) (q (w 0x12307c80d0009 0x27ec0024617927a 0x18ce57280048c63 0x2e5232fcafd0009) (w 0x29e400246a58526 0x1b665d680048d5f 0x1236dcba10009 0x30dc002471193fa))) (q (q (w 0x1c9e68c80048e47 0x123a1ccfd0009 0x338c002474795a6 0x1d4e65780048e9b) (w 0x123aac82f0009 0x20ec00247599a52 0x1dce6af80048ee3 0x123bccddf0009)) (q (w 0xa74002436586ca 0x1dee4998004853b 0x37b23becd2b0009 0x38bc00247818526) (w 0x24e04980048f53 0xaa3d5cad70009 0x1bcc002402b8526 0x2be05780048de7)))) (q (q (q (w 0xbda05bc0b70009 0xa4c54142f78526 0x1eee71280048f5f 0x12016c02d0009) (w 0xbec00240fd81fa 0x158e2b1800485f7 0x1b82265c4cb0009 0x163c00246e18526)) (q (w 0xb2e16580048b1f 0x12149c2931d69 0xc7c00247d39d66 0x160fa8004863f) (w 0x6e00d801911a5 0x5d60ba8a990f35 0x7d60a980c91c71 0xdca108c2110f95))) (q (q (w 0x8fa1b9c71d02ca 0xd5c1c4423f8b12 0xc0c74a87be8fb7 0x1d341b947e182f2) (w 0x1efc61681f502f6 0x7d63f081790606 0xe241378c530e39 0x1fc406783051666)) (q (w 0x2b1c3c581f504f6 0x1d54181426f8f7e 0x1e2c15c860b1522 0xd4413787bf158e) (w 0x9bc3a9876f0f16 0x9be3c580f703ea 0x259a1b9c3510f15 0x14141b987e30a62)))))) (q (q (q (q (w 0x1b7a1b9cac703ea 0x110c13787650d26 0x19e42e88c6b0e3a 0xdcc44985c50cb2) (w 0x2b1c3df87e30a92 0x25c0eb80948a93 0xae415b81470286 0x1d3c52584230c16)) (q (w 0x9bc3b2878b0a92 0x1744635871d0fc6 0x224c2e286590cf2 0xd443df8ac706e6) (w 0x271408b40958f16 0x51e07b878a812f 0x2b1c3c580f70585 0x182c068892083af))) (q (q (w 0x12e415c82db0d8e 0x69c0fe86c9028e 0x1efc563878b06ce 0x86c0eb826f0eca) (w 0x3a8c365831c81a3 0x182c24f80c901f6 0x34444482b7056a 0x2b1c3c583670436)) (q (w 0x1ff2064c1d70f7e 0x1e2c064866b01ee 0xd5c55e83888193 0x12e416186c7041a) (w 0x6ac0d387cb028e 0x2b1c3c581f506ce 0x2543b7826f0eca 0x1efc064851d060a)))) (q (q (q (w 0x230a064c78b189a 0x1a741ff84350082 0x143428d87cb0762 0x19bc14181a90356) (w 0x51c3fe82b9056a 0x1efc563878b0192 0x2543b7826f0eca 0x6ac55e87ca8193)) (q (w 0x51e60982ea81a3 0x1efc28e830308d6 0x75e064833304de 0xaec0d58ba50f95) (w 0x75c33786070cae 0x9bc3b28ac70f16 0x32419980950ede 0x19bc209849a83af))) (q (q (w 0x6a40d5865d0302 0x30c6bf82bb0fae 0x75c13d87b101aa 0x1d943df8ac70f16) (w 0x3443c540c384de 0xc141c4826f0eca 0x7d406483330186 0xc0a04ac0950ede)) (q (w 0xaec3058a91028e 0x1e2c0618305012a 0xccc13787bf158e 0x2563c580f70192) (w 0x2af4061c5b70f95 0x3546a0829a8193 0x3560a187e281a3 0xa1c1411789))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,10847144930335655264275),(2,6494015113552253222964),(4,110513871978536),(5,119860593524869),(6,569519521387309359252769267859),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,139649050722388),(11,2147663877),(13,382835106726879237),(19,106115153592372),(20,1008921228986294428),(21,66498594847687705466568757),(22,15503646772),(24,139652338819164),(29,2398355982998661496854),(31,40134791921671),(32,1148544913673625793),(38,38387490413872933992087596),(39,69822679785517),(48,77078097640791172657283238),(54,21762140573662811898560516),(56,35736879603729),(64,106114147401768),(67,436898647113211933),(68,3394583758416736870420),(69,490925348289355796),(70,69822545502228),(71,126457260245020),(73,972894630654926900),(74,8301998720050741559382),(75,1787959289978093572),(77,71939609680755968468893830),(78,8523364137141049639047),(81,3210017225841173512199),(82,16040058967),(83,6510272584),(84,127008694264009),(86,68010268680586249578455185),(87,609140250887782074881311670324),(88,557140121105158536195325821085),(89,15503909071),(90,74357940935334443680751763),(91,15168020532),(92,9076811514592278274198),(94,1787958191271862276),(96,4685900883421171277865),(97,126458199195689),(98,37937513668628),(100,9408803354026879664169),(104,46733271146501),(105,6376087612),(106,572022028023111703),(107,77078024051996352979591340),(108,86321663205428),(110,117107988783156),(111,1013427027100229704),(113,117108525670452),(114,117107988668468),(115,702643465285042229),(116,116558702747783),(117,6510256201),(120,64875347238931),(121,109964049055808),(126,74356059173768746019110964),(128,3579082728199447650336),(129,1967616587058556274003437435551766),(131,423386198628032519),(135,631425288469612459479197401152),(137,9371909829591617511486),(142,8523620417),(143,9371914363979785339006),(144,123708011634760),(145,69826908004414),(146,7674768878700193783944),(148,15101173936),(149,7859258841835620171884),(150,68010010390135472353894532),(153,3578938583871427608588),(154,5172492350612421461391375919718549),(155,6510256183),(156,1764730585858829741031511661101060),(157,7933059331129169125523),(158,869298642468118583),(159,64383048409769162318782516),(161,8523096087),(165,117657408552993),(166,14610114072242869862441),(167,67076719624269),(170,4353895525489427800140),(171,40135731363845),(175,1040441476360093748),(176,53332488618001),(181,1148539963723669676),(182,1148544912532709545),(183,1148541614803247264),(186,529887001871312972448832872498),(191,59377990410291),(193,77076917026646958543650878),(194,120960709206217),(195,123709353959560),(199,1315075283132653572),(200,95119098552372),(202,92919806599220),(203,11342749748),(205,959382182840926301),(206,11611185204),(208,11074052148),(209,774711505958502453),(217,36875632104527553310081096),(224,8302025743848334139537),(225,16040583295),(227,1040455773166428295),(232,35665710034617308832768041),(234,8302016735550037934284),(241,53332018733109),(250,8301998720050741387350),(253,819747499681783848),(257,8523710524),(258,7315431461),(259,486424497910882324),(260,9408911453064871403718),(261,12483674284),(263,35737685041184),(264,77076917026646958543781974),(268,4021755042524284944400),(270,9408970011955728621740),(271,12819341489),(273,572007735915823124),(274,101553347930352102320373776),(276,15436791927),(282,572013232131653685),(283,1148541614266319021),(286,1013427578131185728),(287,1099005316161634437),(289,106115557081140),(292,5704744989),(293,16040190086),(304,7121289991448763277457),(308,1013426475665907752),(310,118211795820637),(315,963880277191876625),(319,1013431426018943109),(320,869287093569577000),(322,12282388532),(323,12550823988),(324,12013690932),(326,127008023109798),(328,11208220727),(329,65289853477481269714518069),(334,5071211535724672348083226605297716),(335,864776896066879548),(336,101715899752500),(337,8117535783463230349364),(338,106115422822452),(339,846777896022474804),(340,130300651151389),(341,1108012517094187177),(342,9002839868169239298100),(343,9002857882567748780084),(344,118211393159336),(346,34088551759894),(350,14942191480071667204102),(352,112713432309933),(353,531458295094239254),(354,9408852906269715611783),(355,1040401338749927479),(356,1004367593928802326),(357,9002970478055991173172),(358,531478088451285014),(359,855785096552194183),(362,1062973771504853198),(363,46732935602208),(365,35665599322618872151064580),(366,101717107875892),(368,106115288604724),(369,105565532897333),(370,101717040758837),(372,105565532782645),(377,8302030245798761529416),(378,69826236555293),(379,73752555643291295095513141),(380,9003002018649833971859),(381,71939794170722952454520884),(382,8302030245798761267240),(383,1148544913673674942),(384,35738154770449),(385,1013427578130890780),(387,14905261979071758606377),(388,7248289851),(390,864776896871841812),(399,9408708773485762191412),(400,106115557081245),(401,103916399468596),(402,106115557072948),(403,14965989446),(405,103915527053364),(406,105565801119797),(407,14026793057),(408,4362469405),(412,314465183056012789434441646124),(417,4686022498752313917487),(423,38385719337267581029810204),(426,959372835784204340),(427,140200686117036),(428,1013427027905683604),(432,140200551833772),(433,569520428118585570021531459753),(434,1040435979809529908),(437,67074571878445),(442,7859069666459330330664),(443,9002997515050206601364),(445,415992587034309745496604155944),(446,8302016733900569125010),(447,864783497901350952),(448,1035951623716372582),(449,963875883843239997),(451,981900731069595794),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(461,1013428127953821748),(465,1013430327178821792),(470,972890232944361608),(471,35737819324436),(472,46731995824133),(477,8523472967),(478,13960224941),(480,905324691983769733),(488,995412629462950021),(490,29319845731931171823517728),(491,67073766473773),(492,8523489359),(493,1035945575865442438),(495,100617327853737),(496,74357940773192761058074774),(497,3579091728801565245449),(499,436900845800652809),(500,954878033323925636),(502,292171380725114721179248435221),(510,50033618231368),(511,224306412503116),(513,112709740839044),(514,589327467898493326891909521535),(515,531478088652611656),(516,113809252466820),(518,255033179546553315131432206357),(519,120406322233476),(520,46733808074805),(524,53332622811168),(525,35665525549159424314425385),(527,490931946432856068),(533,1148539963723669556),(534,8301971688004395319432),(535,116561655931021),(537,8523620437),(539,6510256181),(541,572010484829167648),(542,8302025743848871370888),(543,477900471655348617636311384084),(544,9261373541367915528231),(547,1148536666665394383),(548,959377234837446801),(549,7896075762191297069111),(552,218257957208073),(557,532535),(558,53332153114692),(559,7859177758897700577320),(560,105564390883361),(561,1013428677172764817),(564,1013427575177519144),(565,106115556941876),(568,105011279749173),(579,16040058942),(586,29139004432392),(587,9408879931164470018088),(595,1148548212007297217),(597,1787969186388131844),(600,990910679573102740),(602,9999458326),(603,1148553159809417261),(606,123709756711113),(608,51682885550102),(609,869295339906703432),(610,1035927981531652233),(611,436896997912944672),(612,91812912341014),(613,106114214838324),(614,8523409190731657134287),(617,999917878962077846),(620,1013428127551529110),(626,631416221120136977388387147816),(628,77077323008160407961731112),(631,869295344739205256),(632,9408852910117939150934),(634,3210111805282712813596),(637,8486331036305066401961),(638,134155922415817),(639,972891332455989384),(640,9408879873983490220114),(641,53332622925856),(643,1040451374985887949),(645,572010485097168925),(647,8781690615065086386311),(649,631417430230437547401829220372),(651,37389000046418042165019445191774904360),(665,35737685041181),(671,572010485164662857),(674,8080633286467624607892),(675,7919591511),(677,3394583758416736583686),(678,9076653869361651695668),(688,139653010940118),(689,7932928714642998607924),(690,130857387475110),(691,16443416628),(699,1783478785128742988),(700,2007092),(702,53331213344809),(703,9002857885867558862900),(707,3691225096),(710,7084306379625105629224),(711,544758907139085347815174963252),(714,15839297700),(717,130857387319462),(719,846777894210412596),(720,1842020079102066708),(721,74357239914028594649202823),(722,4362444817),(723,8302003219252859297939),(726,69826371133527),(728,140203236368577),(733,35737148137504),(734,1022420481855488052),(735,2140070035821533782020),(736,27203708975707365268570116),(737,572022030372364335),(743,1013430327111753888),(747,110621398517237324282839118),(749,1022418281489924148),(753,571992680792409099088461873216),(754,9002880406064718970932),(756,9224480049370997866674),(757,73751559392985784054349876),(759,56631359103049),(767,252558810625198520023753236484),(768,6510272582),(769,53332018856001),(772,3136239261143972257824),(774,9002880406064718839860),(775,7969952822025367101492),(779,1148524020200898612),(780,1130525566757953671),(792,8117535783463565893684),(793,6198813155830515793960),(794,3959857188),(800,67627884724311),(804,51682885427219),(815,828760198508224564),(816,292768613348335620),(824,53332153114677),(830,1148553159809441964),(831,9408744807232462651537),(836,140203706269886),(837,13825794191),(839,213856219611140),(840,8523276326),(842,218254266122244),(843,6308945990),(844,213858904293420),(845,222652312633348),(846,224851335888900),(847,50583239565348),(848,391848905266233373),(849,1035932929870848134),(850,950367284790067253),(852,3219749),(853,3252517),(855,968391031362986036),(856,3252519),(857,6510010388),(858,216057927548972),(859,609138439122577824249869156520),(860,217707194990636),(861,227806659706406170068550778900),(862,222105241501740),(863,224854020571180),(866,121332028120386467543837097988),(867,19345063877848428137775132),(870,210474592314386612064247398404),(871,1148538315999994006),(872,3320765255824928448516),(873,3318085),(875,53332153049120),(876,100616656551988),(877,828762947757178932),(878,47833118335029),(879,217709342736460),(880,64383085325809397500289077),(881,3318097),(882,3320778767723590647824),(883,572024229798355023),(884,1013430876733325513),(885,756685010740740136),(886,900800198816596040),(887,140203236532443),(888,954843394345042004),(889,127006546403380),(891,29319919442335276604948512),(894,8080498149338322731155),(895,33551454981403057256972292),(896,864771401797632064),(897,74355690216362675144745070),(899,1143994578694602878),(900,963850593599782998),(901,819735405523927094),(904,959376132037197876),(907,657604719426961424),(913,8117526774614707970100),(915,9076667382909313032244),(917,7969930302377963323527),(920,18135842856281024290144260),(926,47833453936695),(928,1013428677710028960),(929,106114214592564),(930,1017930627264356485),(931,882806693376983092),(932,1035908187637710950),(933,106115154313268),(934,103366375317556),(935,5704917069),(936,6509994013),(937,1148524019194265652),(939,38387158331941711673212932),(940,9113646445497033195572),(943,1008886589873487968),(949,8523358261),(951,1144038014773264510),(952,9002857885865813893172),(953,124258303909940),(954,1148541614467506348),(955,8302003219252859297927),(956,869299194304995380),(957,117110337478708),(958,9002880398367197921332),(959,490934144717930540),(960,702644564997996597),(962,18135842856281025699545094),(968,180754056774254434498985984009),(970,1148555359436914878),(976,3136207726600731828256),(978,1013428676904157317),(979,463918595274448951),(980,8117540287063797563444),(981,8117553797861739757620),(982,15973753037),(983,85771907293237),(984,32989040254996),(989,959367887646138420),(994,68010268698602296885616785),(998,27203967239144244263821333),(1001,15503564852),(1005,9408708775685859410080),(1006,4362526749),(1007,463924093772251215),(1009,69826907979838),(1010,69826907979831),(1011,8523595831),(1012,1837515382446456876),(1013,896314743211597958),(1014,59379802611780),(1015,129757875970212),(1016,46733271162933),(1019,8523620407),(1020,47832447057940),(1021,140203706269907),(1023,51682885394454),(1024,47832917008437),(1025,1108016365720846471),(1026,9408839395470833500310),(1027,8523579452),(1028,6510215197),(1029,47834460635191),(1031,3691421725),(1033,4095636601008770613294),(1035,69826908110942),(1036,30240126828564),(1040,69826908110910),(1042,69825297129527),(1043,8523726910),(1045,30240126795781),(1049,9076667379610442653865),(1050,3320765255823988736044),(1051,9408965499556988379308),(1052,15436677288),(1056,968384434159108228),(1059,9408695262688422813719),(1062,122602056712224),(1063,130857387352239),(1067,382841705675980841),(1068,572022030372397118),(1070,382843355748802580),(1071,1144045712428294318),(1076,869295894495019144),(1077,7969952819276588228756),(1078,972891882211803145),(1079,65289410733066466126725140),(1081,124259109773476),(1083,414377898989232148),(1086,3394583758416938008596),(1088,32989040255012),(1089,463901001746030614),(1090,12684574828),(1091,572010484829143110),(1092,531458844581601318),(1094,74357940935341591244529847),(1097,8523710556),(1098,1013416031379972253),(1100,15973613741),(1102,35737685065760),(1106,15905800284),(1107,1099002564899192924),(1108,67626139820052),(1111,74357940935341591244529842),(1112,50581897388052),(1116,81919790981188),(1119,46732935602212),(1121,1148544912935469256),(1124,59379802611732),(1126,6174695484),(1127,50583239688252),(1129,382843355278901268),(1133,71333560125763489279221905),(1134,92368641007625),(1137,105563586043937),(1138,30829305680793252013326340),(1145,9224227824150620070042),(1147,47833118335014),(1148,4353823453049633685526),(1149,124259109470341),(1150,29139205685253),(1152,50581561843732),(1154,990910679572783237),(1155,9371909852130196578344),(1156,75566940623001156706558099),(1157,8523260544995784310824),(1159,9076811516241478590614),(1160,864776894657568821),(1161,8523538497),(1162,15973589168),(1164,69825901289545),(1166,819740899793092629),(1169,14362534021),(1171,1148538315932745878),(1172,972895730301067411),(1174,109960826789897),(1178,38387490413869084560539692),(1181,8523538487),(1183,53332018831392),(1184,1013428677844263072),(1186,9076870067985173766183),(1191,7121289990349184565393),(1192,8523595838),(1193,8523538494),(1198,15436677161),(1199,819750800968704151),(1204,51682885672982),(1205,14966317118),(1206,69824827531319),(1209,130856984846512),(1210,127008023036070),(1212,6510329885),(1214,1148541614736023735),(1216,69827176357953),(1217,9076811514592278274183),(1219,127008023060646),(1220,140203236270263),(1222,13960208573),(1223,3557064723),(1225,140203572125872),(1227,972894631594893460),(1228,7248240693),(1229,134155586871497),(1231,1148553160883159219),(1234,819740898450972726),(1235,1148553159809417388),(1236,900805692213436477),(1239,15906349183),(1242,1148541614803321039),(1243,900819985864597567),(1244,2140029502325107499012),(1245,47832446959624),(1250,218256749289476),(1251,64875347238962),(1252,3691249684),(1253,53332488708128),(1254,490942942623146004),(1256,5704515603),(1257,1013428127551528980),(1258,1013431976714739913),(1260,4353895519990728630327),(1262,64877494984723),(1263,981897982156210240),(1264,1013427027637182621),(1269,69826908004411),(1270,123160135065756),(1271,218258762702880),(1272,40134926139414),(1274,981902929958609095),(1275,53332018855968),(1276,53331616145440),(1279,6174548027),(1282,9999482888),(1284,1040453574143418569),(1286,9076798001594171465878),(1288,74357129233564148096352388),(1289,50581897322528),(1290,130857387614409),(1291,140203236393136),(1292,9408708775686329204905),(1293,140203236507838),(1295,1148544913740849353),(1297,4686022498754461556768),(1298,7895909078422180773920),(1299,40134926139412),(1300,4362559520),(1301,25692551701199523959324676),(1306,8523726942),(1307,6375858196),(1309,436899745617936407),(1310,9408947493956987895931),(1311,109963377033257),(1312,1144020420103487504),(1313,64874877435942),(1317,67075914219597),(1318,490941842641748012),(1319,490941842843090988),(1321,53332622876704),(1322,6107603004),(1323,17114652838),(1324,1819489987478298665),(1325,571992889958408224),(1327,981902380337037398),(1330,9408947493957323702462),(1331,51682885427238),(1332,139652338819167),(1334,1824027674583752780),(1335,53331481591825),(1336,12953534641),(1337,53332622778385),(1339,17047142519),(1343,13758963888),(1346,65289669010057028514799751),(1347,8191327264457543311495),(1349,1148555360443285679),(1350,981902380201853007),(1351,47833655017479),(1353,292764215503224854),(1355,10804977684),(1360,255033179546539802133392408580),(1362,4899127313),(1365,67077457584181),(1366,1076486768202145926),(1367,71939609667245170526445737),(1369,6510313559),(1370,1013428127551529120),(1372,1035950524204638342),(1374,140203236270257),(1375,13154680941),(1376,13960323248),(1379,14362787959),(1381,53332153114679),(1383,126455112081448),(1384,702640713217318928),(1388,53332488675408),(1389,222853690697250034379781521457),(1390,53332153073729),(1392,69825297309758),(1393,9076770979996407218326),(1397,292182262348916477983153790980),(1398,161084493905996),(1399,3557064733),(1400,1144006670839177256),(1401,85771571437601),(1405,129757473218736),(1407,981897982155816976),(1410,1013430876934627488),(1411,1013431976379097248),(1412,328798510952816644),(1413,34088551882774),(1415,9003002018649834406021),(1418,140202632265903),(1421,1013431976714756297),(1422,8117540287063193264261),(1423,1013431976714305681),(1424,1108012517094449353),(1425,1148544913740783817),(1426,140204511650014),(1429,140202833731774),(1430,8523368657784918950023),(1433,105011279749170),(1434,3557179421),(1435,127007888842916),(1437,64875347238965),(1438,9002984002601856114836),(1439,8523620444),(1440,8523276341),(1442,9076798002144061571207),(1443,7248502869),(1444,46733606707253),(1446,1013430876934635615),(1449,130855373971601),(1450,47832447057928),(1452,3763527634444456624148),(1453,35738289143837),(1455,5704491030),(1457,1148541614467653792),(1459,129756332302505),(1460,22542136016913),(1462,1013430876733251732),(1463,9408852908468806017232),(1465,972894630990479507),(1468,140201759989950),(1469,1071983719337238694),(1470,35737685082148),(1472,7563957791726800871560),(1473,140201625723056),(1477,140201692881072),(1478,4990042282019735149658621567631494),(1480,53330676531260),(1483,1013428676904648840),(1485,69826907979841),(1487,14832099425),(1489,53330676514864),(1490,140204511649982),(1495,53330676531253),(1496,16040058974),(1499,8523251547150365376678),(1501,72241804197143180798927044),(1503,69825901027369),(1504,1837528577726980174),(1508,1148544913673625776),(1509,53332018757692),(1511,423386197889835030),(1513,3557007382),(1515,53332622835729),(1517,126457260458038),(1518,50581092057133),(1519,990909030104375444),(1520,140203236450505),(1521,8523726935),(1522,53332622712861),(1524,572017629976780822),(1525,118211795820692),(1526,9003029038047702581397),(1527,1022438075987951764),(1528,53332153114644),(1530,5839003656),(1532,6510329936),(1533,30240126844950),(1537,69825498456117),(1538,2140029502323630850052),(1540,130857387352233),(1541,544759510679549845812714553484),(1542,130855843766437),(1543,1008926177124515936),(1545,869299194304897169),(1546,999917878961954963),(1551,5838733332),(1552,5839003668),(1553,26642407428),(1558,5704687645),(1559,9408965508355497320620),(1560,224855832305670),(1561,53332622876737),(1564,69826907922514),(1565,8523538514),(1566,1062957276078612647),(1567,1342316552),(1568,8523359642337582440617),(1569,4899110929),(1573,53332018872340),(1576,56629010030633),(1578,38387490413871833339609132),(1580,46732801130504),(1581,9372008965414309183681),(1582,463922444504588329),(1583,47832715681845),(1584,292763115857379348),(1585,1013430876934512785),(1586,1148555359906750654),(1591,53332152950839),(1592,240187571441019951737509085201),(1594,90713400713236),(1595,7121298993149788815517),(1597,1144006670167842856),(1598,8302030241949530955840),(1599,1008898681883779112),(1602,490943490231140372),(1603,1013428676904665284),(1604,74356059178275094559817878),(1605,292763115857453076),(1606,17114652870),(1611,217707664891948),(1612,382836208453361669),(1613,7248511027),(1614,1148555358832697527),(1615,134156258173124),(1616,1035913683047981077),(1617,7248248883),(1624,9408708775686396280992),(1631,13154754729),(1632,140202632208556),(1633,981897982156013608),(1635,59379802447925),(1637,1819489987679658030),(1638,756690503667785768),(1639,50581561843748),(1641,9999933505),(1645,47834460512276),(1646,5838905373),(1647,27203708975713965157335084),(1648,5838708756),(1652,8264902534729208086580),(1654,106115691372716),(1663,423386197420032007),(1669,869295344739156125),(1671,1008892084881104917),(1679,1108012517094187174),(1681,29319956398883712532529156),(1683,69520023849408354581545094),(1688,40136536670225),(1691,13758963876),(1692,140204511649887),(1693,8523620432),(1697,16577495204),(1698,53327656263688),(1700,213859374194732),(1705,88253983147315782721110020),(1706,270245116848013317),(1708,53329065574417),(1713,1148539965200146604),(1714,968375087236694163),(1715,22541934690321),(1718,10804707348),(1720,9039904516195933970589),(1721,129756332138661),(1722,1008892084880941089),(1725,47831507533831),(1727,29140413947945),(1728,7674777890300112208007),(1729,7859249837935705792647),(1731,238718270792957957),(1733,69826371108911),(1735,756690505009790997),(1736,126458870366249),(1737,126458870956128),(1740,123158724870185),(1741,1022421581367271574),(1742,53330005270545),(1744,124809201172684),(1747,30829932870091758138081284),(1750,127007553093807),(1751,1017934476562047109),(1755,29319956358351318570876972),(1756,32989308690452),(1757,1013431976714281105),(1758,119861063303365),(1759,604181237950540141056274514052),(1762,1130538762374013126),(1764,4686004449718382747689),(1766,391843407708028957),(1767,463918594066391081),(1774,130855843930281),(1776,572010484829044787),(1780,40134120751121),(1781,47833655287825),(1785,1148548760823390391),(1786,13423149159),(1787,5838708744),(1789,7084252339178826293312),(1791,29139809861637),(1792,224853684822022),(1794,134155586904269),(1795,109964048523328),(1796,126457260539968),(1801,8375677594009993519254),(1802,972891882211803271),(1803,119860794826885),(1805,180756776857348563017320775686),(1806,40134926114836),(1807,9371765736939972976680),(1811,67076719550524),(1812,66498963818601825638654092),(1814,52232507088949),(1816,107756502032404),(1817,200118431686700),(1818,982960056644340609500383092757),(1819,74357719596934550942761128),(1820,963870381587038228),(1821,46732801212424),(1822,405366852517289988),(1823,3320765255823653077000),(1825,12886081569),(1826,74356280566225577106915463),(1828,9076811512392852299977),(1829,116561655005225),(1830,17047404663),(1831,1013428127551529143),(1833,2751643665),(1834,8302016736099391078601),(1836,572022027553513510),(1837,6715272442052011352117),(1839,1148544913740849359),(1842,1783476034336047136),(1845,17114652807),(1849,15905554492),(1854,117657878831238),(1855,963856087936049173),(1857,50583239294995),(1859,50583239622685),(1861,6510313552),(1863,59380138156052),(1866,12684271645),(1870,5756041750219114340405),(1873,222656809050118),(1876,6174449693),(1880,53331481927712),(1885,252555787978608090124245843972),(1886,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88a0a3cc630295 0x14142948521151a 0x139c3b28a27028e 0x7d409083dd1a16) (w 0x33c6168303012a 0x14a452f414b8f7e 0x51c1ad897d1656 0x33c0a5811b0ede)) (q (w 0x342c273876500d6 0x1d2c1ee8c2d0606 0x1efc0fa80950242 0x51e0348494812b) (w 0x1f2c3b282df1881 0x37c1ee85b50b72 0x9143be40df812a 0x2ec2b3897310d2))) (q (q (w 0x4545e987b500b2 0x3dc1388de90232 0x5ec0bc871d0e6e 0x37c3c5809502a2) (w 0x1f3c5a084ca8297 0xe34225835d0482 0x37c3c5814b0716 0x11c4170414b84e2)) (q (w 0x37c563878b0296 0x52c59d82e08303 0x1d9406f878b158e 0x2c5409484f08357) (w 0x1fbc3e5412984e2 0x80c1a485c51542 0x6ac09487cf009e 0x7405f844b045e)))) (q (q (q (w 0xc1444087b10312 0x9c404a81810712 0x1d940a582e104f6 0x38e2027c0df0f16) (w 0x4a60a881791cfe 0x1d940a582e1009e 0xd341f6404f81be 0x3dc4e38347087e)) (q (w 0x9ec17281291afe 0x73c06f878b158e 0x37242df4129809e 0x16520a5c27b0576) (w 0x6062e485fd084a 0x52a0d5c0cb1b0d 0x6340c588890692 0x1994143862c8297))) (q (q (w 0x63618282ae8317 0x75e1438323055d 0xa640d780191371 0x6be323827b0576) (w 0x7d62aa85211b75 0xfc43d780230721 0x10f45b6848f06fa 0x7f625e86e9074a)) (q (w 0x432106ca8515c5 0x27d426b42238156 0x13842d1810d0172 0x13640558bea84df) (w 0x614292851f0022 0x43402383f88507 0xf0c26c84750506 0x122c724865509c2))))) (q (q (q (q (w 0x61428f85251caa 0xa0e49d87be821b 0x1934331855d0d05 0x254462a88268537) (w 0x18ac144826e8573 0x106436f426f8c3e 0x44606581110d2a 0x54c72180830e5d)) (q (w 0x1cbc23d80ac85d7 0x1e5c552871517a6 0x243c07684dd021a 0x70438a40ad8ca2) (w 0x1e5c5e98aa50e5e 0x43407941c193be 0xc8c0de85e28647 0x3b407b84d70f06))) (q (q (w 0xc8e24584dd0ca2 0x277c292810d0381 0x122c26e84cd0aa6 0x3b425a41c18646) (w 0xe6c59684b30e5e 0x14940e0858f0ace 0x1374266855313be 0x147c4ef41c18916)) (q (w 0x2b42c743238a4a 0x13340e08b450646 0x2b6328848b09ba 0x133c2e883df0e05) (w 0x16244ba8c090556 0x1e0c2ac87a30ca2 0x1e0a0e0c1cf1216 0x2441238b41155e)))) (q (q (q (w 0x27c037807b0496 0x54c139872f1702 0x11bc0a88e4305d6 0x1bc16b81c080df) (w 0x1e8c2ab855313be 0x1be05687990ab2 0x1e0a048cbb10be5 0x25ac199835106ca)) (q (w 0x1be2ac87a300de 0x1be03780a901e5 0x27e46489cd0d75 0x68a079c2711431) (w 0x10842e341c1844e 0xaae0cb8594848f 0xfea131c2630709 0x9e415642d79c2e))) (q (q (w 0x1d942db821085d7 0x7e412389988423 0x148c2468bde83f3 0x1efc53f80bb14be) (w 0x1f2409b8277022a 0x5d40bc871d01ee 0xe240a88b350e6e 0x9ec5638b330896)) (q (w 0x13ec10541758f16 0x17840ba82e1054a 0x1e6c13885df0bb2 0x14c42358a2482eb) (w 0x5441ab86890ef2 0x2ec71c42478ea6 0x91c0c88325054e 0xb840e7804f0f92)))))) (q (q (q (q (q (w 0x2f5a123c75302a2 0x2d4c2fd871d08aa 0xa9622a8bf884ef 0xc8e34485310bf6) (w 0xc8a152c5310549 0x1f24123827b1666 0x73c1388175009e 0x5d63c58ac70f36)) (q (w 0xa943e4846f09e1 0xd740c142478d12 0x1d920c1c2470666 0x60c2fd40c98192) (w 0x178410840c98192 0x3263cd81750192 0xc840bac7510e6d 0x8462db87648307))) (q (q (w 0x1e6c10889890f95 0x267c41942118192 0x3cc39381830bc2 0xd6c32787c90422) (w 0x3263cd80c901be 0x67c2cc822b0069 0x37e213852c806b 0x3ce18c85191201)) (q (w 0x1c320c1caf30ae9 0x125438f416182c2 0x1d440b0419f8e72 0x115423a8479033e) (w 0xe941fb83f100b2 0x3cc39641618a0a 0x1fac2f486531032 0x123427b89970176)))) (q (q (q (w 0x2cdc27e81890a5a 0x18bc25d89ed07b6 0x1c32079c56902c2 0x21bc0a881710cfe) (w 0x1cbc1828b9f0e7e 0x14141d28e311202 0x21ba0cfcbeb0176 0x2ec0cf821182d2)) (q (w 0x67e28283a517d6 0x67c73f82110e6d 0x3ce28283a501e6 0x2cdc0cfc18915dd) (w 0x58439c89ed07b6 0x390c08d421181e6 0x7a422785fa8457 0x89c07381a30022))) (q (q (w 0x350c2c88997004a 0xe94317861b0c3a 0x61c29284bd08ea 0x265c011807c848f) (w 0xd8c2c186e102f6 0x61c23a83a51572 0x940088390854b 0xc8e2c48b371642)) (q (w 0x8ae02c807b0455 0x1f42c180990bf5 0xe445b980bb0456 0xe9423a8bbb1572) (w 0x14941238323054a 0x5841088187097a 0x8c370899680fb 0x1f404cc3a500f2))))) (q (q (q (q (w 0x164203ec211030e 0x201430d87d50552 0x122c1d2862f141a 0x67c69b4161821a) (w 0x1e040b084f30a5a 0x43439c8beb0132 0x5820cfc0f300fa 0x1f520b0cbeb0156)) (q (w 0x17142f6829b05ea 0x584207802f0b2a 0x67c1fd80df09e6 0x1f45f5810d0e72) (w 0xf6a03ec3a501e6 0x14b2079c40109fa 0x189c039899b030e 0x1ebc17b89970526))) (q (q (w 0xe94317807d000e 0x123c6d780e680fb 0x1f425784b10c4e 0x3a03ec3a50c5e) (w 0xe4c4cd807309fe 0xbe4313848d0d4a 0xe9431784af120a 0x11946c1416180fa)) (q (w 0x123c1c386a50726 0x11943954187874a 0x5c4437419f801e 0x1d7c1f884790e2e) (w 0x265c05d80db0722 0x67c2938505030e 0x1f40b0852b0a46 0x26416b4211874a)))) (q (q (q (w 0x1f40b085230422 0x1dcc204407d874a 0xddc3138387033e 0x18bc071886b132e) (w 0x2661d2807d0126 0xfc43d484750a59 0x24c1c884030726 0x58604c83a500fa)) (q (w 0x67e0cf846d1c29 0x8463b986270c1d 0x8441d2819f02c1 0x359c3b3416180fa) (w 0x11540c187390e3e 0x265c05d84bd0132 0x103c70a84790a0a 0x1f43d480930422))) (q (q (w 0x60e0b0848d074a 0x60c15585f10009 0x103c70a804b00ae 0x12344cb80930422) (w 0x12e1d2807d02c2 0x46c0ac8af30e3d 0x11e405d84bd0132 0x16424689971c2a)) (q (w 0x584207804b07ee 0xe9403e80930422 0x1f607185448097 0x1c3457f80e30f55) (w 0x2661d2816902e2 0x1c920b0cc1f0191 0x241c6ac871d0a76 0x2ec718857302c2))))))) (q (q (q (q (q (q (w 0x14141d2848d17be 0x115423c8e8b02ba 0x16420b0c04b09be 0x385c6d088730382) (w 0x11b41d2862f02c2 0xe4c09f416188ca 0x11b470b800f0022 0x2da4394413f88ca)) (q (w 0x2ec0718ad10a32 0x5740b0813f0f56 0x11541d28e8b0a0a 0x29c064413f88f2) (w 0x333c05d819a82c3 0x5840c1c3111c62 0x12c26f83a507ba 0x5409f81970312))) (q (q (w 0x60a0b0c499065e 0x2642b94183874a 0xd5c29884f305c6 0x266342868306c2) (w 0x224c2ba81710e49 0x299c0b887128337 0x390a0b8c56d04ee 0x29a42b9817105be)) (q (w 0x7dc0d280990336 0x17142f885ed03e2 0x21cc2ca86211b42 0x11e422a81611a86) (w 0x32fc1f7846508da 0x12c26f83a5027e 0x123c24683868133 0x20640dd878c827f)))) (q (q (q (w 0x7dc1e081890ebe 0x38c43ce827110d2 0x2f7c291873882c3 0x6ba0b8c0bb018e) (w 0x20644dd82170616 0x1e3407f8b590f62 0x38c40b0879d05be 0x303c1f783a502e2)) (q (w 0x4fc04c87c9039e 0x138c26f846d08ca 0x23dc3c6419b8096 0x7dc0f882dd034a) (w 0x1d0c155879d0be2 0xfbc1d2819b032e 0x4fc04c84df0f92 0x12c271846d08ca))) (q (q (w 0x67e013878c8337 0x1c408c879d01fe 0x1ce2038c06702ca 0xf74038807d80fa) (w 0x11e438f8c0f0f92 0x4fc04c876709be 0x12c271846d08ca 0x1c40b88c3e80e3)) (q (w 0x1c7c607876700ce 0x119409f809908f2 0x1c602584e308da 0x6be29180db17bd) (w 0x6243c682df03ed 0x1e741388aef1b9a 0x1f241d281711c62 0x70602584e309be))))) (q (q (q (q (w 0x37416585c50255 0x18bc0e081970556 0x1ce40b283ef074a 0x303c038819b035e) (w 0x119409f80990e3e 0x12c271847908da 0x7c463a878c80e3 0xfd40b0805705be)) (q (w 0x2f7c070875f00e6 0x9c40388523035e 0xe940b88e310f3a 0x19b204cc04b09c6) (w 0x2bbc3038189157e 0x26439c8319166a 0x26602584e3074a 0x1e74002824f0661))) (q (q (w 0x1cc1fa874300ae 0x2f7c39180dd0ebe 0x1602584e3074a 0x1414256818d0ce5) (w 0x12c038862f000a 0x18a41d282ab0b8a 0x1f404c819710e6 0x1602584e30132)) (q (w 0xb8402bc45b0f39 0x138c071874719d2 0x360203ec3a50096 0x4ae204809980e6) (w 0x27b45ef872301ba 0x65c69b8c0f00fa 0x12c2718071074a 0x80c3ea407d800a)))) (q (q (q (w 0x1a843ce82711706 0x137c3e487390632 0x5860e7804b09c6 0x19f461782e31a4d) (w 0x38406d840882cb 0xe94038809902c2 0xfd4226816482c3 0x1e720b2c5df0132)) (q (w 0x177c66381719bba 0x2f7c28288930faa 0x165460785c502c2 0x1403883a51a6e) (w 0x58602584e300fa 0x1c42ef818302e1 0x62402584e300fa 0x2942fb417182c2))) (q (q (w 0x2f7c28288930b8a 0x1e7439c827101b6 0x1f243ea818315de 0x12c271807d09be) (w 0x1c404c84090312 0x5c40b08199074a 0x60c5b3879c8133 0x62404c8c0f0b92)) (q (w 0x1c4002807d02c2 0x65a002c04b09c6 0x21cc4cd8745030e 0x18bc0028627091a) (w 0x12fc2a787d4800b 0x1f446e7878d185e 0x2c841d9844d089e 0x266c1c3803507ea)))))) (q (q (q (q (q (w 0x123425486a50dc2 0x188c23f8627091e 0x1c41d2862f0c3a 0x1d9c26f87c90c76) (w 0xd602584e3000a 0x1f546e78cc10f19 0x11341e288930fa2 0x945ef83f50a0a)) (q (w 0x17142e581a3005e 0x143b38071074a 0x138c26f87c9006a 0x327c6c9407d8096) (w 0x141d2862f00fa 0x1ce203ec04b09c6 0xe94015852b15de 0x12c271800500e2))) (q (q (w 0x3841de81a28057 0x2bbc39c852317be 0x140c1879d00e2 0x6240158c0f006a) (w 0xae03e804b09c6 0x140158b371b25 0xb62015c04b09c6 0xd61fa8049008e)) (q (w 0x1884331899b181d 0x15602a8e44808f 0x138c002802d1b25 0x364203ec02b0096) (w 0x51462e4099878a 0x1643e8811918a2 0xe9404c83f5191a 0x3fc002876700e2)))) (q (q (q (w 0x137c3e4807d0f1a 0x18b203ec04b09c6 0x1dcc09f83910512 0x162427e8e6b191a) (w 0x18bc03e80471b26 0xac002804b09c6 0x172c0ce8594808f 0x11c3258d9280fb)) (q (w 0x11e02584e3000a 0x4bc3ce87f9033d 0x2ec0718739062a 0x224c336850517be) (w 0x186c30e85910b8a 0x1f241d2862f07ba 0x11c3ea86590056 0x26602584e309be))) (q (q (w 0x82c3af81c51a3d 0xa745ef866701ba 0x303c09f88930a0a 0x327c59087730b8a) (w 0x364c2c48b3709fa 0x1f402387d50132 0xe9431780050056 0x1fdc002c04b09c6)) (q (w 0x11e1ee80a68057 0x186c5324099800a 0x1f3c22d80c8814b 0xac02584df0132) (w 0x26624681868057 0x5ac41b832d11e5 0x198c29184f309f2 0x39cc2ca414586c2))))) (q (q (q (q (w 0x2cfc05387ce82c3 0x1402584df07ba 0x61e55980c882e3 0x1402584df02e2) (w 0xfd20b8c3670a0a 0x17cc0f4825f10be 0x60c3c1418d8bfa 0x30f40f382d08337)) (q (w 0x1b9402d8d22833f 0x46400b85710872 0x238c166898f0aea 0x368420a852b02ea) (w 0x384c2fb80ed0bbe 0x66c1b08145033e 0x18a41148189031a 0x164464f85950c36))) (q (q (w 0x1c426f862f07ba 0x32fc25285050056 0x12c0b88005074a 0x141432b866a831b) (w 0x6be0c189de833f 0x6bc29183110e5d 0xa5414c80c70256 0x18bc484862d04f2)) (q (w 0x6240cd819f0b16 0x17240cc802b094a 0x1c40b8818d0b8a 0x52095c3a50096) (w 0x66c095864f1126 0x1294282802b0932 0x6342e281710096 0x390c2b8412b8312)))) (q (q (q (w 0x177c03d8c2f0a62 0x14140a28da102ca 0x141426f80310c42 0xc466387828063) (w 0x4ac6a18b3710e6 0x5c40c685c50b92 0x1c402583a5197e 0xc6282802b000a)) (q (w 0x1f3a095c505030d 0x224c663812b1566 0x16542e284df0a0a 0x4ae0258005074a) (w 0x12640958b9f0029 0x248c1694165800a 0x5ac34682e90c4a 0x514005844f089a))) (q (q (w 0x3cc0b283610c9e 0x68c003802507ea 0x1c426f83a50c5e 0xc6018812b0096) (w 0x1c401885cb1ae5 0x29c3c540318256 0x137c1ee803101e7 0xc6025802b000a)) (q (w 0xb4061c0c30ec9 0xc425686d9014e 0xf7402584df000a 0xc426f80f28063) (w 0xf7402580050056 0x137c023878a8063 0xae002802b0096 0x11e55c85df0149)))))))) (q (q (q (q (q (q (q (w 0xe942e58d730b29 0x15401a40f380e2 0x93402883f4806b 0x178412f81b500e6) (w 0xa2c439820b0346 0x1c41d280350c52 0xac07983610c9e 0xfd43f582d880a3)) (q (w 0x68c1f081eb03be 0x193c03883a50c5e 0x39f401580f306c2 0x15602584df00a2) (w 0x72a023c04707b5 0x11c1fa81e51516 0x18843148d9b05b2 0x14473e805510e6))) (q (q (w 0x1c402584df074a 0xac07983610c9e 0x21cc02383f480a3 0x144003802f0046) (w 0x1c402584df074a 0x11e01580f306c2 0x3cc023858901ad 0x12c254802b0c5e)) (q (w 0x1466a28716808f 0xecc02acde10531 0x2bcc08d40d782ea 0x35c1fa844900b2) (w 0x137c05d807101b6 0x11c00a81890096 0x172c0d180050932 0x21cc01783a50b22)))) (q (q (q (w 0x16402840d78c5e 0x35c1c883f50892 0x68c00280bb00e2 0x18bc1d285910b96) (w 0x1e6a028c873005e 0xecc02a818309de 0x1440dd807307ea 0xbc00a85cb0346)) (q (w 0x126443985910312 0x1403883a50c5e 0x11c25480bb0056 0x44a028c04b09be) (w 0x36c38480350666 0x186c015807102ea 0x126400a802f0c52 0x137c0238e4d000a))) (q (q (w 0x15602883a50096 0x3b46068e130345 0x19ec3ff85d10666 0x181c02a853b0cee) (w 0x2ec01580710532 0x14402584df1c9a 0x11c00a802f0312 0x16b2017c0050932)) (q (w 0x1cec449808d009a 0x5d43a889990e7e 0x15605d80e1009b 0xccc67681130f45) (w 0xe5406d804c81af 0x15471880d7006a 0xbc2ca85c50b96 0x14430d86290b12))))) (q (q (q (q (w 0xe9405d80471c9a 0x14038804b09be 0x221c061402f8056 0x2ae42278c2f002a) (w 0x1c01283f50766 0x2640cc85cb1642 0x1874311847f027e 0x2f7c43985911336)) (q (w 0x18bc24c802f17de 0x1c402584df074a 0x1e0158031000a 0x1584022848708a5) (w 0xccc1b083f5002a 0x4fc1c98035078e 0x266c3b9861d091e 0x12645f78bdf10e6))) (q (q (w 0xc403884e30c5e 0x1c14283a500fa 0xbe02584df0056 0xccc1b081130029) (w 0x1b9c18983388063 0x1cec39785c30a76 0x142428c85150706 0x171432c88930406)) (q (w 0x186c3278591002a 0x3b418640458452 0xa8401880450a9a 0xe9403e862f0932) (w 0x2ec26f802d0452 0x9c002802f01c6 0x12c01583dd000e 0x1f8c5f2873e8063)))) (q (q (q (w 0xccc1b08a6901ae 0x350c4398395006a 0x38c06e80e50062 0xb41428229005e) (w 0x14015800700fa 0x12c26f83a500e2 0x1e1b08684800b 0xae2d08d7b1c01)) (q (w 0x20e2017c54702a9 0x19043364031800a 0x28a435e4035842a 0x2a3c11982bd006a) (w 0x59c198831506da 0x37da01ac63b13ba 0x5ec202404591ba 0x1744199804504ea))) (q (q (w 0x1d74040881715c2 0x18ec4bc8767006a 0x330a01ac7290ec2 0x11641c82b10a0e) (w 0x2c3c25980ab1421 0xbf405c89830aa6 0xac402286510c5e 0x1374245810d1072)) (q (w 0x11e489875c808b 0x1d9402389b50ed9 0x2c12025c527008a 0x12e293804b02f2) (w 0x1d940048b4d0069 0x26d43b68047008a 0x12c022876508ce 0x195c592876c809b)))))) (q (q (q (q (q (w 0x1461bf866f100e 0x14c4028854f0101 0x14140188005006a 0x1143b2804b009a) (w 0xd40bc85168097 0x2404087610a9e 0x12c17e80450eca 0x1344c0875c809b)) (q (w 0x14602287650cb2 0x11bc66186ef0061 0x156028876d0096 0xd40bb8deb0e1d) (w 0x1d8402a857b0a62 0x12c17e80450eca 0x1db4274804d0eba 0x2ec289404d80a2))) (q (q (w 0x27542aa8cc306b2 0x1443b6804d08ea 0xc2025c04b05fa 0x244c3b686890bb2) (w 0xdb419980350a62 0x138c394837f02ce 0x1d7402287650096 0x5dc5c08cc28063)) (q (w 0x2fd402c88dd03ea 0x1d841278c7b1656 0x1143b2804b09c6 0xd619980310eba) (w 0x1d7401a846106e1 0xd4230836c806b 0x23745fa40358eba 0xc9c660404d82ee)))) (q (q (q (w 0x1da41db89d90eb6 0x1340ce816f1186 0xc429387610c76 0xc1402585eb09c6) (w 0xd4188856708be 0x31ec02287650eba 0xc602287650eba 0xd618d81531c35)) (q (w 0xd5418b81571809 0x1a5c1dc80350e52 0x1d6c1a9834b0912 0x254c07c8c390a9e) (w 0x12c27187611276 0x20402287650c76 0xed440940358062 0x2f8c2a783530d2e))) (q (q (w 0x18ec4a985471232 0xd4101866f0842 0x1d8401880810cb2 0x1143b2804b09c6) (w 0xedc2a388128063 0x170c2d680090ec2 0x14ec32c814f0c76 0x11c01887670776)) (q (w 0xd601887670c02 0x18ec29c84c7080d 0xd4040875d02e6 0x1a72022c0310ece) (w 0x130400b8119007a 0x106428483ff01f2 0x5cc31d89dd0ae2 0x1d9c01a80810eba))))) (q (q (q (q (w 0x1d9c29e80450062 0x1d443b340358062 0x27e45e0403d8062 0x1bdc1888aab0cde) (w 0x11611986bf02e6 0x11e14b80cb031d 0x1aac022860716fa 0xc441b882330d72)) (q (w 0x1d9c0b9820f175e 0x1d72022c0810eba 0xdd44cb404b9452 0x1d9426f848b168a) (w 0x116412d404d806a 0x140c2b9841915b6 0x1b043b0804d0a62 0x83c0258699008a))) (q (q (w 0x5cc5d783710466 0x1d74188803d0e52 0x1d9c3b680810c9a 0xf601a87650062) (w 0x1afc022c3530245 0x1964511851507fe 0x12aa025c5090c6e 0x12c04680cb017e)) (q (w 0x19bc28a85090dbe 0x300c3ae80090ec2 0xc43b386591446 0x112025c03d0c6e) (w 0x196451188350c6e 0xc5c31b80310ece 0x13629a8502808b 0x12c0268eb10089)))) (q (q (q (w 0x300c3ae80090ec2 0x1160188767007a 0x29b442c823b1469 0x1bd437c8a4d0d32) (w 0x18dc33485c70a7e 0x1d9c0ae80448097 0x18dc4f540458062 0x1140188767007a)) (q (w 0x19d45788978807b 0xd540fd40458102 0x1d9c04080450e52 0x20e2022c03d0062) (w 0x116c3ad803d005a 0x18c2026c0450eba 0x4743b6804d09ca 0x1d9c01e80350eca))) (q (q (w 0xd6022875d0062 0x15d4043843917c9 0xdfc28c866f0cb6 0x1d740b980350e52) (w 0xc60188767008a 0x37d201ac63f1735 0xd601a875d0012 0x53c176821b0095)) (q (w 0x1f8c71385111126 0x30cc3ae403d8cb2 0xc43b180350102 0x167458d8838808b) (w 0x1143b3804b8ab2 0x1d6a01ac0350eda 0x314208404d88b6 0x11a2028c311019e))))))) (q (q (q (q (q (q (w 0x1d8c0228767006a 0x3ac3b340358062 0xc46198762808b 0x20431b803c80ab) (w 0xc43b180550eba 0x17242378090807b 0x154c2ac8cc30eda 0xc43b180010eca)) (q (w 0x56471d815e80e3 0x11ec38788dd0fca 0x1c404086370b02 0x1d9c00087650166) (w 0xc43b18761007a 0x387a038c0350ed2 0x18dc02887e3005a 0x1f601887630cea))) (q (q (w 0x176437787ad1985 0x1d8c00087650166 0x363c08d40878062 0x5440bd817911ba) (w 0x1db403e875d00e2 0x1d8401e8767010e 0xc43b180350ed2 0x402a8766807b)) (q (w 0x1d7401887630eca 0x1d9c02a875c80e3 0xf400480710152 0x209a01ac0350ed2) (w 0x17442ec876d1c3e 0x1560f1802c807b 0xf60188763007a 0x1d7401880550ec5)))) (q (q (q (w 0x19ac51e876c80ab 0x171417d40719126 0x38dc12081e300e2 0x1d7401e85ab00aa) (w 0x19442c480350a62 0xa0401887630a22 0x17643b6403d806a 0x213c446820a80ab)) (q (w 0x209a038c6510b12 0x8bc2a883511026 0x146c038875b0392 0x1db4661889309da) (w 0x171404385cb0b92 0xc43b1859d006a 0xf3c401803d0ece 0x19442c485ab0b52))) (q (q (w 0xb406788d280e3 0x62401983e90d6e 0x1c42c88593072e 0x16242d480310ec6) (w 0x321434f40338ca2 0x35c45384071819e 0x1eb415f8cc30712 0x1d740bc8321112a)) (q (w 0xd4298884f00a2 0xf3c2d5803d0ece 0x1ca432885890b52 0x1d8c0198579185a) (w 0x39643b6403d8062 0x72431e82410d1a 0x18442bc803d0eb6 0x200c2d581a50066))))) (q (q (q (q (w 0x19442c480350a62 0x209c1a8875a8067 0x209a01ec0330ba2 0x154019407d9c5a) (w 0xc43b1803500fa 0xf203ec0330ba2 0xcc02a807d005a 0x1d9a01ecacf0067)) (q (w 0xd429885431636 0x27d202ac03d0ec2 0x941fb83fb1c0a 0x124431386150b2e) (w 0x95c036407d8752 0xdbc01d8119002e 0x3b419e846113a2 0xf2c54384d30eb6))) (q (q (w 0x124c03e8393006e 0xd429880310ec6 0xf7402a80810eba 0x1d7460a804c8077) (w 0x12c1bd876680fb 0x6842f5830506e2 0x45405d80cf0af2 0x1d743b6803508c2)) (q (w 0xc43b180550102 0x3b41ee80330ed2 0x204402807d0dd6 0xd4298803b168a) (w 0xce02a876d0c9a 0x1d7401886030ec5 0x13843b380550102 0x16c372403b8066)))) (q (q (q (w 0x3346188c230232 0x12e1ff86df10fa 0x14dc01d856b0e9e 0x1d9c0b983dd006a) (w 0x154040875d09c2 0xee01980310ec6 0xcc27085410ecd 0x1d82019c03b006a)) (q (w 0x31fa019c033007a 0xcc3b280350002 0x20e2019c0310ec6 0x128c1cb85c5193e) (w 0x15e401985051192 0xc43b18729185a 0xd601887631b1e 0x13201dc03104d1))) (q (q (w 0xd9c282858d005a 0xf601980310ec6 0x2ec31980370a95 0x20e201bc0310ec6) (w 0xdc306403d807a 0xde01985050af2 0x63c241839915d9 0x1a7c24f84a30042)) (q (w 0x6b43634021819e 0x13607d82c3056a 0x1b2c18e82ef138d 0xd3c044804d1d46) (w 0x49c01080370eb6 0x1964337821b060a 0x18dc01985051126 0x1d7401887630102)))))) (q (q (q (q (q (w 0x14846618435007a 0x1d8401980350a52 0x1d840188763008a 0x127c20b87cc8043) (w 0x14dc0254035893a 0x841ee80330a0a 0xde21c80310ec6 0xda01ec8b9055d)) (q (w 0x58c2b88575127e 0xc43b180330a0a 0x2045cf8032806f 0x1d9a01bc0370eba) (w 0x4b201dc0370076 0x393c1bf827f0a52 0x2423a82e7100e 0x1d9c01080330a0a))) (q (q (w 0x11601d8765006e 0x9fc2e28d8f1191 0xea40d08e4f0b2a 0xb9c5438c150dd6) (w 0x1143b680810ab2 0xcc28280310ec6 0x8401d876509c2 0x3a1a022c0370ece)) (q (w 0xc43b18729199a 0x1baa025c0330a0a 0x14a432f87770b4e 0xdc3b380210066) (w 0xde142803b0eca 0x12c01dc0090eb9 0xde0108045006e 0xea004c0090041)))) (q (q (q (w 0x8401b875b08b6 0x1d8c004858c8043 0x8401985050062 0x27d42ef82088013) (w 0x25a429c81028043 0x1d34004403181fe 0x1bdc4fc8db68067 0xee2888788806f)) (q (w 0x1e2a022c20f0271 0x12e3c687890002 0x22026ce1707e5 0x1bcc004405583ee) (w 0x1f62da85b90e92 0x22040c46b054d 0x14f43e04087832e 0x1f603e86ec8113))) (q (q (w 0x22048ca730f0d 0x21a4004409983e6 0x2af422285fa8157 0x2e664685d91186) (w 0x157c72f86211649 0x5b42148c0f0187 0x176414d8abd1326 0x136c4af85b2818b)) (q (w 0x1fec1ae835b0c42 0x157c1e78a1b164a 0x303a06bc64b0bb2 0xa6c06280d70b62) (w 0x110415a40c58bb2 0x1cf429883b3164a 0xccc32585d9179e 0x3143e4810501af))))) (q (q (q (q (w 0x303a070c35b0f1a 0x2af448a8a1716f2 0x192c07086850cc6 0x69447c40e18bb2) (w 0x3fc2d485ab0766 0x3ac06b80a481d7 0x29632585d901fe 0x1cc206bc26b0459)) (q (w 0xe41b685330466 0xc3c08d811506e2 0x58c6ba40f3818e 0x1c74000871a81f7) (w 0x41608e87828207 0x2baa089c0d30a05 0x3e429e8547002e 0xc1401e411d82ba))) (q (q (w 0xb2a091c5111796 0x1564278412b8ace 0x4e63218dc8825b 0x141a09fc47b0859) (w 0x11cc09241458802 0x5561ae8262824b 0x3207ec28501f9 0x1774287400d8926)) (q (w 0x1e327800682bf 0xd0a0b2c311040d 0x57436b416b8cb2 0x6e066801a82db) (w 0x7f2017c645005d 0x99400440cd89c6 0x5d6133800882e3 0x220c1c1910011)))) (q (q (q (w 0x9c4004418784ba 0x64616f8008831b 0x220cbc2e10011 0x774004419b84e6) (w 0x67e12f8008833b 0x220d0c1e10011 0x1d4004407b80f6 0x1ce039800880eb)) (q (w 0x220cac1950011 0x6d400441a385ba 0x6be0db8008835b 0x220dac1b90011) (w 0x6f400441b7837e 0x64e0c980088373 0x220ccc1990011 0x79c004407980f2))) (q (q (w 0x6fe0f58008837b 0x220ddc1bb0011 0x7b400441c183de 0x7160e781c88013) (w 0xb920e4c1cf0395 0xd3437b41cb839e 0x5260a083470292 0x2c220e7c8930e0d)) (q (w 0x14244e541dd9bfe 0x7862708c8683bf 0x7962bc80870b2d 0x16bc38381b91cb5) (w 0x7943a48c8d0ca2 0xe3c1ca85b90b6a 0x16dc0f241e78722 0x1c1c6468749086e))))))))) (q (q (q (q (q (q (q (q (w 0x7843788c0f0866 0xe540f386ed000a 0x103c2018391071e 0x6e42d741e18812) (w 0x5fe0bf8b7c83cf 0x7a6327899f05a1 0x7ae2dc80050dd9 0x73a0e2c2410389)) (q (w 0x194c0f341cf991a 0x17641c885a883cf 0x1bc20f6c707072a 0x2ec62141eb83d6) (w 0x318c25886ed0e2e 0x7be1c7852713c2 0x31c0f08ce10e11 0x22c20f7c1ef0026))) (q (q (w 0x4c25880c70a0a 0x7bc380838f01ce 0x149c66984b08027 0xe3c0f787010026) (w 0x1c22009c1e10e12 0xe2a073c1e11842 0x92c2fd41ef8322 0x1c5c0c6847b027e)) (q (w 0x45c0ac805900d6 0x39c38080f9022a 0x138c37681e10e12 0x18bc6df40138026) (w 0x4e00980bb071e 0x1c2400985271d39 0x2acc384401383c2 0x39e009875f03c2)))) (q (q (q (w 0x29c08e815d13f1 0x39c28a811d8c76 0x4c3af81e10e12 0x29640fc8e648027) (w 0x1e1405f869b0d2a 0xac6bd8dff0df6 0x192c0f6402b8622 0x4338875e81cf)) (q (w 0x4c37881e10e12 0x10e406983d48027 0xe440e740d38aea 0x16442db85c50e92) (w 0xe541c7857903ca 0x43af85110026 0x1c1a09fc1e10e12 0x24ec38440e781ce))) (q (q (w 0xe440f341cf83c2 0x39c1ca81cf0e16 0x79409f81ea839f 0x79e1c783950026) (w 0x10c1db815711c9 0x45c00c82988087 0x35940f040198196 0x2aa012c025037e)) (q (w 0x182c36640ab8322 0x128420e839c837f 0x1a3c36984851d06 0x6fc6a986a70d5a) (w 0x46c08a801b0072 0x6fe2b382ae8073 0x31c1878d5501e5 0x17646e240f382ce))))) (q (q (q (q (w 0x65c1c24167964a 0x5d40cf820a83d7 0x17241d58594833f 0x17240c685fc83db) (w 0x38c04041f188de 0x7ce00082828103 0xc2c13e80470c69 0x8d2023c6a90d6a)) (q (w 0x3b458541f7868a 0x7ee056879e83f3 0x2c720f7c35b03dd 0x3843ce41fd87a2) (w 0xf340db8564840f 0x8460cd80548413 0x6662c4819911f5 0x1b6a10ac3a10759))) (q (q (w 0x7dc3ce4217810e 0x61e0c3820a8457 0x182116c30b1b71 0x87c0e040618c9e) (w 0x1d4108423585a2 0x1e7406287d080eb 0x143db40c58faa 0x722108c7d10b6a)) (q (w 0x9ac0308c8900a6 0xe140aa818d14e2 0x6b407e405386b6 0x14a07ec3250486) (w 0xfac49340538322 0x60c1ab41c98d9e 0x3c2ae84a68483 0x1cc0dd80aa848f)))) (q (q (q (w 0x8262ec8208849b 0x95e2ef84470bf5 0x7a212ec1830381 0xa9a0f4c5e1035a) (w 0x97e0cb81eb0482 0x17f2131c1b51a3d 0x1652132c5cb02ea 0xb145c64267810e)) (q (w 0x99a134c64d0ab2 0x872133cdbd0b92 0x176450b821d9132 0x9c6011807e84d7) (w 0x702139c17b063d 0x3c00941b7836e 0x35a009c00b0022 0xe5c217885d060a))) (q (q (w 0x33c0c985cb0b2a 0x198c00940d78f12 0x19342ac8b2b0d0e 0x9d60bc8c768027) (w 0x9de3dc8aa50e41 0x79a0d7c1af00fd 0x2e008800f0016 0x63450b891508ce)) (q (w 0x59a007c5d90dde 0x17e2008c5590c96 0x2c0b3c46f0b9a 0x2a008c011079e) (w 0x26341c5427d8e82 0x9fe0bd847b129e 0x13744a085cf04f9 0x17940c18cec84fb)))))) (q (q (q (q (q (w 0xa060c680fd03d6 0x17740da815f0135 0x172c3f7409b8b12 0x26c13a42838326) (w 0x10c4005409b831a 0x138455a83a30b0a 0x7341bc81c08517 0xb0411382470026)) (q (w 0x2bec02085591ac6 0x6342fd85e11706 0x654156422788ea 0x6ec0858562848f) (w 0x2ab4268410b8346 0x1a1c34486230c32 0xbc43bf42938c9a 0x4c410984230466))) (q (q (w 0x23c099836d06e2 0x6b405d832b1d1e 0xcc11a8217060a 0x21c0d1815b050a) (w 0x2fb415741318a22 0x3b426a862b0c4e 0x1fa418286bf1526 0x15d4298843901a6)) (q (w 0x15e42b8893f1426 0x2f6c0ad851113fe 0x78c043864d0262 0x193c09840d389d6) (w 0x48c1f282188263 0x8c415b82791936 0x1afc19d836f04a6 0x284c2ba84390fd2)))) (q (q (q (w 0x14444ff8571127e 0x4c45ed812382e6 0x21c2bc80d30452 0x31bc3c440d383c6) (w 0x1ecc2da87c28263 0x34e70480d30267 0x1a7c74782050945 0x84e09b8782840b)) (q (w 0x8663e885b50f6d 0x3d475140d381a6 0x2744228811b0232 0x56c1a08c970d7a) (w 0x94e294800a8463 0x12dc118c3370461 0x9e60ad836d0666 0x60400584671715))) (q (q (w 0x1dd45ed4181810e 0x8de22d80d3046e 0x8c423185a50205 0x413c836d025a) (w 0x40e2b4804b0c9e 0xc0a118c3050065 0x56c11882490206 0x139c22d85690096)) (q (w 0x402882370f6a 0x16d43d9405181a6 0x3824028813281a7 0x40e0b88cb080a3) (w 0x1154149826506ad 0x57452989f70a62 0x8c610c805109d6 0x5e423581030719))))) (q (q (q (q (w 0x5c40c34103832e 0x11c434383890cca 0x1fc40678305152e 0xd6c0f8801282e3) (w 0x8c42ac8d6301ae 0x18f40b840d780a2 0x8c42ac864d01ae 0x9c400440d780a2)) (q (w 0xe1412f80e90d46 0x40c192818304e6 0x1440c681970856 0x8c42ac8d6301ae) (w 0x1cd2004c13300a2 0x86206bc3210ea2 0xd9c06480cf17e2 0x1f02074c00900a2))) (q (q (w 0x1ecc3e187bf0bde 0x34a074c00901d2 0x3a404a83810002 0x2f6a069c00900a2) (w 0xa040a8805916aa 0x15e430b80550eb2 0xd9c0c680c9010e 0x14406981970012)) (q (w 0x9ec5ee809e8013 0x56c067803880a3 0x1e7204fc3dd0073 0x241ee84370072) (w 0x27e04f80088073 0x31f424f847f1c91 0x244443b40d38a0a 0x33c58d850501a6)))) (q (q (q (w 0x15643268009013e 0x1dfc0b240398072 0x63c0bf40d3845a 0x28a464b877f0d56) (w 0x29bc06980cb041e 0x8cc02386c304b6 0x5cc1078ba306da 0x1e643e080478622)) (q (w 0x14a400940e98072 0x3aa41b687350666 0x2d8c0a883110a0a 0x3a4270847516de) (w 0x4e00480390f32 0x7c368874f15b1 0xff422e8bf10fbe 0x1e74288848107ba))) (q (q (w 0x27c3cf823d0f36 0x1e2200fc0130012 0x116c3c440398dba 0x3a6360825a813f) (w 0x2b6c6a4823308b2 0x83c44e8a2906da 0x58c56e84190a06 0xf7418887c10112)) (q (w 0x182081c7990f7e 0x34dc0cf81bd033a 0x2cac2aa81d514fe 0x11d413283611982) (w 0x1efc081803900c3 0x24009801f0f32 0xfe429080b08027 0x11dc03d87c502ee))))))) (q (q (q (q (q (q (w 0x18a401e401f89c2 0x15e42ca8593072e 0x2a01ec5c50073 0x138429485210042) (w 0x782010c5591636 0x30540be818300ea 0x156408587750346 0x8d40d6832a80eb)) (q (w 0x68c14280870066 0xec0b981008163 0x116c00483dd0f1a 0x4c32680b10203) (w 0x93c02c80548207 0x2ec099c3710236 0x21c0198217060a 0x3ec08081638346))) (q (q (w 0x312a07dc0130206 0xc1405d8511119a 0x84c0d18033042e 0x3ee00980fb0f3a) (w 0x260c3678223055d 0x269c137852f131a 0x21c2bc82651a6e 0x8423a84e10c9a)) (q (w 0x2d8c03a85591636 0x2427080130042 0x193c058407581f6 0x233c1cb81608163) (w 0xc61fe803081f7 0xff452984390069 0x14440b986030902 0x116c01ac78d0f16)))) (q (q (q (w 0x4c00480b107ba 0x343c66d410180ea 0x15e401a81230f92 0xd611483dd010e) (w 0xd4081c15b02c5 0x1d400980090202 0x2c40188782806b 0x1e742888dfb07ba)) (q (w 0x4c00480350f36 0x116c025403180ea 0xc42b4823d00c2 0x1efa018c00900ea) (w 0x27c3cc403598de 0xc43cc810300c3 0xec10240138026 0x404a4031819e))) (q (q (w 0xf6182803c80eb 0x27e14b88470229 0x2240ae8419005d 0x722017c7bf0f82) (w 0x1a1c132833303f2 0x2c2ae86631ac6 0x19340c68b8314fe 0xc6018878c8163)) (q (w 0x1540e080730399 0xc2080c18d02aa 0xc600980090162 0x3243388cdb0095) (w 0x4c1b380cf0062 0x544067809e8063 0x644029838b060a 0x634018864f06b6))))) (q (q (q (q (w 0x89c5b140318026 0xc403a81210207 0xc6009800907ba 0x1e2400980b10011) (w 0xc43e1802f0062 0xccc13a8734805f 0x1efc2f08801101e 0xbc23a81030bf6)) (q (w 0x4c0c680090f12 0x35c3e0402f8062 0x644090805303d2 0xc4017864f06b6) (w 0xbe009800907ba 0x6340f582410201 0xc61ee8027032e 0x17842fd89730051))) (q (q (w 0xc423586170486 0x4c017818d032e 0xf4c12540098012 0x4e34585ab0b5e) (w 0xc440f187f10f19 0xa60048a570372 0x2f745fd8149056d 0x242c31e827b0a22)) (q (w 0x1e5c0048a57034a 0x245f080290f3a 0x1e74338879a805f 0x2a014c02f0052) (w 0x18841358e5f08de 0xbe3778559164a 0x1c096817502cd 0x6e42d586210d06)))) (q (q (q (w 0x1e2a003c5d90c96 0xbc00080071692 0xbc11e80090052 0x28ea003c0090052) (w 0x30c00540298282 0x34e2018c5d90536 0x1444335856f0cae 0x285c2fa84550b8a)) (q (w 0x240c685d901c2 0x310c3894053800e 0x1c007805280eb 0xe5c3f640078012) (w 0x15e42c985970b8a 0xab2029c589010e 0x98c5f6820b050e 0x16243e980870af2))) (q (q (w 0x1e3401d80528163 0x65411a857e8077 0x42c2d580e70c26 0xa140d181b91aca) (w 0x19d42ec803b0187 0xee00380090c96 0xee01d8057026e 0x14a06bc45b0f19)) (q (w 0x14e2888009000e 0x2c8c10580b501cd 0x15e427e823f04c6 0x19d42c487d3010e) (w 0x1e3205ac2090c96 0x18ec2c4802d01d6 0xec2ec80530f92 0xee00380090c96)))))) (q (q (q (q (q (w 0x6342ec89150061 0x54422a89f680a7 0x6340708617142e 0x1c004803b032e) (w 0x2d40d080b08077 0x1bbc3258a570302 0xec00380090163 0x41c32488e4800f)) (q (w 0x200429e8a67069a 0x1ac400186948077 0x46405f85fe8007 0x2cec07b8a43002e) (w 0x9ec31e815d0d66 0x27e40898cde816b 0x83c7588baf1452 0x1ecc073c1730622))) (q (q (w 0x17643e081b916f6 0x1c00480530f32 0x7044e284c881d7 0xcec19a824f0d72) (w 0x5cc5d78ba3041e 0xebc0c4801d05c6 0x3ac3c483111d7a 0x1c3e080530f32)) (q (w 0x6e452b401d8012 0x369a080c00901d7 0x32c05f8bfb19fe 0x2d6407f88010a62) (w 0x4043c4827b014a 0x167400e87bf0c76 0x1e2200ec009000e 0xbc3df86dd01d6)))) (q (q (q (w 0x2400e800f0f32 0x30c030401d800e 0x742ec80530cea 0x18600380090c96) (w 0xd7c1b0819f04b9 0xa140d181b9176e 0x1e2403080348187 0x1f04004801d0186)) (q (w 0x2400e80b1000e 0x1f0442680a4806b 0x285c007815108aa 0x1e640cb818d0c2e) (w 0x1843df863b006a 0x2400e80c30f12 0xc1c1b64007800e 0x16dc003400986de))) (q (q (w 0x318464b8008803b 0x3d403186950d36 0x57408a811b01de 0x2174513841e8013) (w 0x594645815b01a2 0x62c10540358622 0x18e189885680c3 0xb6c1a3834d0d71)) (q (w 0x2c62de8bec814b 0x1a52061c287115d 0xd1c71a405d80ba 0x3dc59d80a5022e) (w 0x4060b6811c814b 0x40e3c38be10f1d 0xdc2083c99b0015 0x1f42031c15b00c6))))) (q (q (q (q (w 0x1a089c5b7005a 0x2f843cb406380c6 0x77c2bb411d9312 0x5744f78a53127e) (w 0x3846c84123800e 0x1c03181230f3a 0x2f2c719867280c7 0x2b2c06441498a22)) (q (w 0xecc40587c882ab 0x1f443db8c8d17c2 0x58600385b70b72 0x8745e441238246) (w 0x58e23a85d9174a 0x18443108663020d 0x1564017868712ba 0x41e59580070c9a))) (q (q (w 0x41c1c081630f69 0x41e00385b70b72 0x58e52b8e6b0389 0x19aa0b2c27b1afd) (w 0x2a0b3c66f0436 0x130c3cf416d8cc6 0x19d40628103023a 0x40e00385b90b6e)) (q (w 0x1e3c3cf8671004d 0x1c2dc85b70fa2 0x5b208ec1030192 0x16c46468ba5089a) (w 0x6ca0b6c7831436 0x14c429c87950cae 0x144464683b3097e 0x12040b689890f3a)))) (q (q (q (w 0x2624280879c82db 0x16e41fe816d02c6 0x324240863b000e 0xc2081c11d0206) (w 0x5542ec82fb0b92 0x5f403b87a48063 0x4845438c15027e 0x156401084e116c6)) (q (w 0x16dc1c0895d0f1e 0x1de03180070b72 0x58c3da84751be5 0x16e403b85d9005e) (w 0x18c0008107000e 0x54465089c880ef 0xe044ae802116c6 0x1dc03180070b6e))) (q (q (w 0x41c03b82b302c6 0x8600380630002 0x15d411284570fd1 0x1bd40a48369127e) (w 0x1af434c86bf0dc6 0x1e82031c51113fe 0x95403140779452 0x1f44031c25904a2)) (q (w 0x8400385b7023a 0xa60148bfa820f 0x1ae2083c123020d 0x18c0104097812e) (w 0x2222081c103000e 0x18c018863d0052 0x41c28881030566 0xa6003802103b2)))))))) (q (q (q (q (q (q (w 0x1e74089807102fd 0xa40b080e10f1a 0x84003810703b6 0x176437780108053) (w 0xc62e58afa8023 0x954128815b00ed 0x358a031c0070042 0x322008c5590022)) (q (w 0xa40008063005e 0x1e7c0188d6280e3 0x156403885b712ba 0xa400080630192) (w 0x860038021049e 0x198464b805d0231 0x106a014cdff017e 0xc619d83350622))) (q (q (w 0x2e8c2dd82510055 0xcdc01b402b82e6 0x17618881d0806f 0x1efc01683110055) (w 0x1f0c2dc87b317c2 0x4c401080070b6e 0x16e43d98be10f7e 0x8400385b70f86)) (q (w 0x1bbc3d6800a8057 0xac3e040638bb2 0x1ecc64683c500c6 0x1c2db85b90f86) (w 0x3ac471e402b8042 0x5740ef89f113f2 0x8400e87c280e3 0x157c2d8800a803b)))) (q (q (q (w 0x1eca03bc5d90536 0x2c943108a1f0afa 0x1f0400380770f12 0x840158799003a) (w 0x1ac47e8070800f 0x2624003407182ba 0x74010802b0f32 0xccc0448bce800f)) (q (w 0x1e2400387bf01fe 0x251426040778042 0x3194298862114ce 0x1e2407f80771436) (w 0x1efc00e85d90c96 0x744c48021000e 0x1e010802b0f32 0x10455e80110171))) (q (q (w 0xac3cc8007003a 0x1a43c840078042 0x1a6c66587308023 0x46c07a80ef00ca) (w 0xda00ecc61022a 0xdb44db82331d62 0x5cc188889d041e 0x116c5ed402181ae)) (q (w 0x1e5c22d87868057 0x1e343a8872c806f 0x164c11081c08083 0x17a4147820b0326) (w 0x179c34082e3039e 0x69426d85ab07a6 0x1934585888901da 0x18bc0cc863d0916))))) (q (q (q (q (w 0x1de1998589000e 0x2263c380e70f05 0x3163c6845b0189 0x1c00280211c11) (w 0x23c19088da81af 0x7b42ef847d0ea2 0x172c0c982650bea 0x7fc0c680070422)) (q (w 0x14047c64d0cfa 0x2da06bc00701ae 0x19f40cb83250b7a 0x14043802b1c12) (w 0xae003864d01ae 0x1e5205bc005000d 0x2cc03b81b5021e 0x11c3c18a570b12))) (q (q (w 0x314003802b00a6 0x1de015859d0cea 0x16243e981b500c1 0x1dc2b3806194ae) (w 0x1c245864d0056 0x198400881188057 0x7410780cb017e 0xc4444e836d0466)) (q (w 0x763ce801182b6 0x2dc04780471c11 0xac07580070422 0x2bc38884da80ef) (w 0x91a047c5670916 0x23c08481e701ca 0x159c14281a30216 0x1c01580770856)))) (q (q (q (w 0x67c12b402b8c9a 0x9a42ef86830cca 0xac08684dd005e 0xae003848b0c9a) (w 0x1de0b281ab0149 0xaa018c03100b9 0x1c4015405d8b72 0x1e5c31e8030811f)) (q (w 0xc6015808f0f0e 0xca41308d9d0e31 0x80404787870e66 0x1d440e580310cfa) (w 0x1c002802b0c9a 0x2412a80288063 0xc440b98ba31722 0x26015808f0f2e))) (q (q (w 0x304c605892d1409 0x1ccc194852b010a 0x34038875102ba 0x1a2433185df0016) (w 0xd6c64e82011436 0xac32680090cfa 0x1c0028031000e 0x360ad81dc8013)) (q (w 0x1743db8a090421 0xda004c0070012 0x1f4c4ae402980ba 0xac32680290cfa) (w 0xb44ae40298012 0x1c00280290056 0xbc4ae40098012 0x1c004810d0056)))))) (q (w 0xa6044878c8013 0x1702010c3dd0041 0x77c4fc8115007e 0x57407b8a431056) (w 0x18f413d80210f3a 0x2c20a85590052 0xf74004855f0aba 0x43)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,119989651124386389173518340),(2,1745097),(3,2089172),(4,17114579159),(5,14631420108),(6,328798510952914985),(7,1148544913673560104),(8,40136536924200),(9,9076838540038266011791),(10,139649050722388),(11,2147663877),(12,29140413759493),(13,46732801024005),(14,8265006088931791773736),(15,68010268676076049458667560),(16,9408807857077086658613),(18,64986515060305552884154408),(19,106115153592372),(22,15503646772),(25,103366374359080),(26,382841706011500564),(27,109964049170504),(28,8707709969686982205492),(29,252569087675405492675294855172),(30,6051022999119355945012),(31,40134791921671),(32,1008906382558543925),(33,1764750396223819852622602906550290),(34,1764730585858829781563908307435524),(35,53330676457512),(37,963886880704430134),(38,65894427067769522454855813),(39,1013427576855248936),(40,3394583755116994011156),(41,1148544913002471464),(42,828759099466383400),(43,123158187999287),(48,77078097897522191751610408),(49,140203236532430),(54,21762140573662811898560516),(55,8523409194579947683904),(56,53331213328425),(57,110510113611816),(58,819734301918019604),(59,4353679328515373473800),(60,110510113595432),(61,110510650499112),(62,7379566904485245648948),(64,7859182271294428389428),(67,11073388584),(69,490925348289355796),(70,69822545502228),(72,7379517337948624699409),(73,972894630654926900),(74,1013427578131193942),(75,17531453733450004541014020),(76,828753601908244520),(77,69823768018404045235658792),(78,8523364137141049639047),(79,631406850801201645930181558292),(81,3210017225841173512199),(83,6510272584),(84,127008694264009),(85,869295344537632808),(86,8523409190181766955072),(88,604178819619249556876875178036),(89,15503909071),(90,459420491997159464),(91,2089161),(92,1148544912935420097),(94,1787958191271862276),(96,4685900883421171277865),(97,74357940935341591244529716),(100,140202094542912),(102,8302025742198798254133),(104,46733271146501),(105,2804197862319776432148),(106,572022028023111703),(108,86321663205428),(110,117107988783156),(111,1008927827197304988),(113,117108525670452),(116,14314894102872073764880),(120,64875347238931),(121,4362510365),(125,90166128189500),(126,9076667382909312073768),(128,794711),(130,864791192536883254),(133,968374534258720808),(134,123709488275657),(136,1967626491485306554722645574828038),(143,9371914363979785339006),(144,123708011634760),(146,923344037020311688),(148,1013427576855248949),(149,959370085729984564),(150,1148541615004549206),(153,55616638527096082581946388),(154,5172492350612421461391375919718549),(155,6510256183),(156,571987392802971689),(157,7933059331129169125523),(158,869298642468118583),(161,8523096087),(162,127008224485581),(163,40135731421201),(165,38387748452092991066390565),(166,14610114072242869862441),(167,67076719624269),(171,40135731363845),(175,1040435979339817095),(177,1148544911391768617),(179,8188035117),(181,572022028224659503),(183,1148541614803247264),(194,120960709206217),(198,12953460776),(199,1315075283132653572),(200,106115288719400),(201,11611185192),(203,106115287646248),(204,127007888285736),(205,11879456808),(207,12483698728),(209,101717106917416),(213,29140413915141),(214,100617059360808),(215,60452748093337568881442856),(218,127005338427432),(219,8523224521153279221800),(220,127005875298344),(221,100616522227752),(223,7859159749997756579892),(224,828759099600830504),(225,16040583295),(227,1040455773166428295),(235,9002853371271070253108),(239,6510305312),(240,118207298977924),(242,124257967702056),(243,9798992004),(246,14295867556),(247,9408708772937080242216),(249,8301998720046311596087),(250,1148541614735728785),(251,69825834000437),(253,8302003224200056979520),(254,7969952819826344042629),(257,8523710524),(259,1148544913605656640),(261,12483674284),(262,4990007617582904262690735348285575),(263,35737685041184),(264,126458871324768),(266,118761014763656),(267,828762946682650664),(271,12819341489),(277,8265006105976168513589),(278,3959857172),(286,1013427578131185728),(289,106115557081140),(294,905329640255578152),(297,1013431426824650909),(305,1108012517094187048),(307,8043739796121449824296),(309,140204578758864),(310,118211795820637),(314,8301904132362797957277),(315,1035937875122503702),(318,123709488275616),(319,8301904129064732852369),(321,127007888613416),(322,12282388532),(323,12550823988),(324,12013690932),(325,8744770119065946103968),(326,127008023109798),(328,11208220727),(335,864776896066879548),(337,8117535783463230349364),(339,846777896022474804),(342,9002839868169239298100),(343,9002857882567748780084),(348,4685936907269448351788),(355,1040401338749927479),(356,1004367593928802326),(358,531478088451285014),(359,855785096552194183),(362,1062973771504853198),(373,9002839860471583375411),(377,8302030245798761529416),(381,71939794170722952454520884),(383,1148544913673674942),(384,35738154770449),(388,7248289851),(400,106115557081245),(428,1013427027905683604),(437,67074571878445),(456,109411205955716),(461,1013428127953821748),(465,1013430327178821792),(472,46731995824133),(477,8523472967),(491,67073766473773),(492,8523489359),(497,3579091728801565245449),(499,436900845800652809),(511,224306412503116),(518,255033179546553315131432206357),(527,490931946432856068),(537,8523620437),(539,6510256181),(541,572010484829167648),(552,218257957208073),(557,532535),(565,106115556941876),(568,105011279749173),(587,9408879931164470018088),(600,990910679573102740),(608,51682885550102),(610,1035927981531652233),(611,436896997912944672),(634,3210111805282712813596),(638,134155922415817),(641,53332622925856),(645,572010485097168925),(675,7919591511),(691,16443416628),(700,2007092),(707,3691225096),(717,130857387319462),(719,846777894210412596),(722,4362444817),(733,35737148137504),(734,1022420481855488052),(747,110621398517237324282839118),(749,1022418281489924148),(768,6510272582),(772,3136239261143972257824),(815,828760198508224564),(816,292768613348335620),(824,53332153114677),(840,8523276326),(843,6308945990),(845,222652312633348),(847,50583239565348),(853,3252517),(855,968391031362986036),(860,217707194990636),(862,222105241501740),(863,224854020571180),(866,121332028120386467543837097988),(879,217709342736460),(882,3320778767723590647824),(883,572024229798355023),(887,140203236532443),(894,8080498149338322731155),(895,33551454981403057256972292),(936,6509994013),(939,38387158331941711673212932),(949,8523358261),(951,1144038014773264510),(952,9002857885865813893172),(957,117110337478708),(976,3136207726600731828256),(979,463918595274448951),(980,8117540287063797563444),(989,959367887646138420),(1001,15503564852),(1005,9408708775685859410080),(1006,4362526749),(1009,69826907979838),(1011,8523595831),(1015,129757875970212),(1019,8523620407),(1020,47832447057940),(1023,51682885394454),(1024,47832917008437),(1028,6510215197),(1031,3691421725),(1033,4095636601008770613294),(1040,69826908110910),(1042,69825297129527),(1043,8523726910),(1050,3320765255823988736044),(1056,968384434159108228),(1078,972891882211803145),(1089,463901001746030614),(1090,12684574828),(1097,8523710556),(1098,1013416031379972253),(1106,15905800284),(1107,1099002564899192924),(1108,67626139820052),(1112,50581897388052),(1119,46732935602212),(1121,1148544912935469256),(1129,382843355278901268),(1137,105563586043937),(1157,8523260544995784310824),(1162,15973589168),(1166,819740899793092629),(1172,972895730301067411),(1178,38387490413869084560539692),(1181,8523538487),(1193,8523538494),(1198,15436677161),(1206,69824827531319),(1212,6510329885),(1219,127008023060646),(1220,140203236270263),(1234,819740898450972726),(1236,900805692213436477),(1239,15906349183),(1245,47832446959624),(1251,64875347238962),(1257,1013428127551528980),(1258,1013431976714739913),(1262,64877494984723),(1264,1013427027637182621),(1269,69826908004411),(1271,218258762702880),(1274,981902929958609095),(1276,53331616145440),(1290,130857387614409),(1297,4686022498754461556768),(1299,40134926139412),(1300,4362559520),(1301,25692551701199523959324676),(1306,8523726942),(1307,6375858196),(1311,109963377033257),(1312,1144020420103487504),(1313,64874877435942),(1317,67075914219597),(1319,490941842843090988),(1322,6107603004),(1325,571992889958408224),(1339,17047142519),(1370,1013428127551529120),(1376,13960323248),(1397,292182262348916477983153790980),(1411,1013431976379097248),(1418,140202632265903),(1423,1013431976714305681),(1426,140204511650014),(1429,140202833731774),(1438,9002984002601856114836),(1439,8523620444),(1440,8523276341),(1443,7248502869),(1452,3763527634444456624148),(1453,35738289143837),(1455,5704491030),(1483,1013428676904648840),(1487,14832099425),(1503,69825901027369),(1517,126457260458038),(1524,572017629976780822),(1526,9003029038047702581397),(1527,1022438075987951764),(1530,5839003656),(1552,5839003668),(1558,5704687645),(1565,8523538514),(1580,46732801130504),(1581,9372008965414309183681),(1583,47832715681845),(1585,1013430876934512785),(1592,240187571441019951737509085201),(1606,17114652870),(1612,382836208453361669),(1617,7248248883),(1646,5838905373),(1654,106115691372716),(1688,40136536670225),(1693,8523620432),(1700,213859374194732),(1718,10804707348),(1733,69826371108911),(1740,123158724870185),(1750,127007553093807),(1758,119861063303365),(1767,463918594066391081),(1785,1148548760823390391),(1792,224853684822022),(1795,109964048523328),(1796,126457260539968),(1806,40134926114836),(1812,66498963818601825638654092),(1823,3320765255823653077000),(1825,12886081569),(1829,116561655005225),(1833,2751643665),(1845,17114652807),(1866,12684271645),(1876,6174449693),(1880,53331481927712),(1885,252555787978608090124245843972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x27e40ef80591c7d 0x1c4c020815d024a 0x1564298878d0122 0x157c2ae800b082a) (w 0xa601083dd0012 0x242ac8211000d 0x5741f381188057 0xa4015802f81ee)) (q (w 0x24298802100a6 0x2fc07a81108043 0xa60ae811b0232 0xa403280bd08a1) (w 0x5744fc81df0dbe 0x1574298800b082a 0x156400e80090abe 0x1144014401d8012))) (q (q (w 0x27c4fc80bf0dbe 0xac0a883050a06 0x63402981ef070a 0x8400e819106b6) (w 0x157400584150a62 0x2a00ec0090abe 0x242af855d04ce 0x762dc8007003a)) (q (w 0xdb41a08d4901d1 0x28a41078c7106e2 0x2572010c1df0622 0x842b9402b828a) (w 0x157400584150a62 0x743cb80090abe 0x2ec436811a8043 0x15cc28284550962)))) (q (q (q (w 0xe7c26f85310ae2 0x157c2ae800b0063 0x8601080070012 0x157c2ae802b0015) (w 0x15c2015c0070012 0x84015853104da 0x2fba010c0070012 0x109c3ed8629026a)) (q (w 0x1ccc19082d50326 0x36f42e481ed1582 0x63448a87510bc2 0x157c2ae800b000e) (w 0x14010801d0012 0x2c018802b000e 0x1c004855f0aba 0xa8c4bc87328043))) (q (q (w 0x36f429885710a0a 0x157400e815d0042 0x76004855f000e 0x37c420820d03cd) (w 0x2cf43d4809301c6 0x7426f86af073e 0x19340ae80210ace 0x2c2ac80070916)) (q (w 0x76004855f0aba 0x156400381450421 0x242af855d0016 0x362c41a4009803a) (w 0x14443e3401d926a 0xffc70081148043 0x64444a402b81ee 0x102c1e1804c8063))))) (q (q (q (q (w 0x1060fe8079074e 0x19ac30581ab083d 0x22a4067849f0946 0x131402a404d819e) (w 0x36b413a40538382 0x17f42e58cec80bb 0x6e40e0406580ba 0x1cc0f340858322)) (q (w 0x19c43ea407980f2 0x143de40898f8e 0x246714800a811f 0x24e59585df1be5) (w 0xea04fc0c71c39 0x25a01dcb590196 0x18f403b4097845a 0x51c389407784f6))) (q (q (w 0x51c39040a58e5a 0x1fbc3c740af8e76 0x3166518296817b 0x35e08d8143022d) (w 0x1e4a064c0c90f9d 0x27206fc78b0012 0x70401281c70c52 0x6e40c681910156)) (q (w 0x1f6400487ca804b 0x2ae2a9800a813b 0x204a070c1570ead 0x1f8c28483d90476) (w 0x2cfc69d814f146a 0x39632c86370a86 0x8aa073cb410f1a 0x3943e887c9004a)))) (q (q (q (w 0x1e6a073c5b901ce 0x5ec05240e98252 0x70c02e40a582f2 0x11ec03a405d8bf6) (w 0x33c616872d00ba 0x634052827d0f12 0x1d40fb878280eb 0x39c5a0878b0f1e)) (q (w 0x9413f80ae80eb 0x2960c680310322 0x5dc05085890025 0x1a438a847b0336) (w 0x242c146865500b2 0x50406a40138566 0x4c62c80698236 0x1e640678c2d0e5e))) (q (q (w 0x3a4052879f03f6 0x1dac03a80e70c6e 0x153c07040138b72 0x1e6a009c01301f2) (w 0x1f3a03ac7a30012 0xaa050c989004a 0x14dc2a08eb1007e 0x9ec521802f02ba)) (q (w 0x1d405080df0c7a 0x4f423883888057 0x1f540bc827d0f8e 0x18f4407873f0056) (w 0x1d40c680a101be 0x1c4015c0c90012 0x290423d8064805f 0x33c51381590e4a)))))) (q (q (q (q (q (w 0x1cfc0bc827d0f8e 0x1f5403b80df013e 0x24015806b005e 0x4c04e80750192) (w 0x1f2400487d48057 0xc440068010805f 0x54042400d8056 0x1f6401d86710f26)) (q (w 0x2004199809a8023 0x443ea80310f26 0x1f643d1873f031a 0x4043e8401187ba) (w 0x5741f18118802b 0xae07c86010a7a 0x10a00ac2070029 0x290c4ee84c1069a))) (q (q (w 0x1e3c298827b1002 0xc40bc8527163e 0xf743cf873b04ee 0xac00a800701f2) (w 0x18ec0098cdd0022 0x10545754031801a 0x156c260800b076a 0x1bbc00784970a62)) (q (w 0x4401580150062 0x33742a380f902ae 0x3e006863b0026 0x83c05f83410d89) (w 0x34c402f836d06e2 0x2fd40ad8c2102ae 0x34007831101f2 0x1032006c5b50b72)))) (q (q (q (w 0xd4c413400f84f6 0x22c06240118baa 0x24c0b14013862e 0x56461846705fe) (w 0x13441fc849300f1 0x1944270847500de 0x943c340318792 0x296c3d040258f2e)) (q (w 0x8443e0403b82b6 0x1f5408687c6807f 0x1ef2021c0090f7a 0x1cda032c7b50012) (w 0x261a035c73f0012 0x2dc3e7406f8372 0x27405a80df00de 0x1c6072800d00ca))) (q (q (w 0x29a03bc0070f8d 0x192038c071001a 0x2163fb8079800a 0x1f1c01080cf00a1) (w 0x863fb8085000e 0x1b94046805b1c01 0x145400e802907fe 0x150c69d89eb03be)) (q (w 0x18e4373815d167e 0x1bf44fa401d8cb2 0x3400e807080a3 0x36c0288928803b) (w 0x1040f0811f0276 0x32400484df049a 0x1d406f843700ee 0x8400e806500d6))))) (q (q (q (q (w 0x260238751001a 0x2200ec7ff0031 0x1ee2004c00d014e 0x1e6a010c7b5004a) (w 0x1f52012c7c9009e 0x4843c34041816e 0x48402540478f2e 0x11c3db40518f32)) (q (w 0x1f24037878c80b7 0x17ea037c7d10f6e 0xc43cd4071831a 0x4343c440318f3e) (w 0x17439640858f16 0x6343c78085185a 0x1bc23a80310242 0x240068b410042))) (q (q (w 0xc62ce803e8043 0x1a7c469851b0739 0x16400d80550312 0x1a408b405d819e) (w 0x1afc36a805d00d3 0xc40678013045a 0x6345a0878d0322 0xc631b879d0022)) (q (w 0x1e6202ecb41008d 0x214090879b021a 0xe5c0c788d280df 0x33c02c801b172e) (w 0x8b435c86ab00d2 0x4c012801109c2 0x1745a0806f019e 0x3431b80210062)))) (q (q (q (w 0x35b414540118012 0x37c2fe80cf01ee 0x4840c684750086 0x19403a802f0192) (w 0x46004800d0022 0x1c1434d83bf0bad 0xf5c35f86bd0776 0xd2c1a98697003a)) (q (w 0x254c2a7860b0912 0x18ec07c86591876 0x7607c80a28037 0x1b2010cebb16b1) (w 0x26ec51b815913ba 0x142018c63b0ff2 0x16c25d8001000a 0x2c52020c05b0082))) (q (q (w 0xf5c13a86050592 0x1ef4399800f031a 0xccc13d80050f2e 0x33c03b863b1002) (w 0xc42ce80cf007e 0x641a6801d0042 0x9ec4008c5f1486 0x3e466e801b0082)) (q (w 0x2400680110c76 0x56c5148044801f 0x3c05f80cb0622 0x3a008c00f1842) (w 0x4b44ea40198ed6 0x1dc29387cf06b2 0x1dac032806b0086 0x440078009001a))))))) (q (q (q (q (q (q (w 0x7606380cf0176 0x2400e876b005d 0xdb2004c011001e 0x45400980d10cc2) (w 0x1c3e3815b0622 0x2400c8065000a 0x26006800f0022 0x49c75485050199)) (q (w 0x3c4f08736801f 0x3e086876b0f36 0x34007876b00b9 0x4c0b580d2801f) (w 0x18dc06788b10a36 0x2d0403740118622 0x1e6a00cc76b185a 0x74c0a5401d812a))) (q (q (w 0x1ba010c637012e 0x1e7a018cb410ed6 0x94a01fc5b70152 0x274c0bc85850746) (w 0x11d401f81210e5a 0xc45a080cf09c2 0x343b58019003a 0x22fa00cc00f0012)) (q (w 0x4c64c81390042 0x1ecc008805b019e 0x342b4800f0032 0x19c014400f8012) (w 0x145428485430dca 0x4669d83d9167e 0x174449a8a150fa1 0x209c0608a348033)))) (q (q (q (w 0x134286851b0032 0x1f040678013045a 0x3400880050f92 0x1eda009c00f0012) (w 0x3400780130022 0x1f1a007c01b0012 0x460028007006a 0x3dc44180a90139)) (q (w 0x1d4064812101be 0x1da008c0650022 0x440678013800a 0x3400780650012) (w 0x1c21b87c68023 0x34008802f00f2 0x40094011801e 0x2c04180908027))) (q (q (w 0x5dc0fa852702de 0x3cc38c873308f6 0x373c02383110602 0x4c3de80150f72) (w 0x1dc25d8009001a 0x600780110002 0x1eda004c0070111 0x240068005014e)) (q (w 0x600780110002 0x7c10a85570155 0x2c92004c4e100f6 0x18c233855b04d6) (w 0x3e11c8812801b 0x82c008c0010185 0x98c0f28dbd0027 0x19442c487d30166))))) (q (q (q (q (w 0xe4200ac0010af2 0x15e40cc8061091e 0x47358c8d0c96 0x1540bd81ae8033) (w 0x9f43bd81c100a6 0x140438015031a 0x1eda00dc001032e 0x7e00280650fee)) (q (w 0x8614480dd0559 0x65c0c682910381 0x404387f700ae 0xbe0cb80808053) (w 0x1f3a018c0590b0d 0x16d404e80150032 0xba00ac01f0052 0x29c00a401f8002))) (q (q (w 0x17c00186de8053 0x3ac42638119002e 0x18f416685b502e6 0x64704400381fe) (w 0x24ec00183dd0f46 0xaec05d82ea8007 0x70402c81a51376 0x21c2bc818d00aa)) (q (w 0x40cb80ff0c7a 0x540148003005f 0x643d387d08007 0x1401787b70f3a) (w 0x5449d80030faa 0x1ccc4d48b5a8007 0x1ed4032839b067e 0x1e5a00ac001000a)))) (q (q (q (w 0x1400a87b50036 0x2b470440158566 0xf742b4845b004a 0x13a00ac003002a) (w 0xc15980150036 0x140178036802b 0xcf427a40198566 0x6e24c87dd02b6)) (q (w 0x960cf815f0415 0x38c3fc812f0e5d 0x9414381bf0176 0x80c182812b03ce) (w 0xb1c2e283331126 0x1e7c3f781990506 0x9600080870b6a 0x943d1800d1c11))) (q (q (w 0x641ee802f0036 0x82001c003002a 0xe6c3da40158002 0x6600087330f6e) (w 0x142c4498167149d 0x1ee200dc5191012 0x62010c005177e 0x6a00cc0650fee)) (q (w 0x1c6200dc6591446 0xbcc07b8e5318c6 0x6400d87b709ba 0x1e5c31e80210166) (w 0x8600287b500ca 0x1401081530031 0x6622d80030b72 0x2e44ae40219276)))))) (q (q (q (q (q (w 0x12ec002808f0f2e 0x6422d80030b72 0x7c08240038042 0xc06f80870f1a) (w 0x5a400d40198002 0x37c31b80190e5a 0x1e1a00cc0030f1a 0x1e3400c80050056)) (q (w 0x2e7c0c240198006 0x6451f878b01be 0x1e3408080030f1a 0x166c0df40198006) (w 0x80c0da85dd060a 0x2f414185c50416 0x38c2bc81d70f1e 0x6da00dc001010e))) (q (q (w 0x1e0c03e8197031a 0x6c18289a50256 0x342e287930406 0x16d45ed80bd0332) (w 0xc04380050f0e 0x1e1a006c0010032 0xc00685b9000a 0x26410f82ce8007)) (q (w 0x40dd81a30382 0x543dd81e7001b 0x15e404381a30066 0x257200ac001050a) (w 0xc0168015000a 0xf444940038002 0x1f1a002c00101f6 0x5600180070fee)))) (q (q (q (w 0x13f42ee80130015 0x4dc00a4013942a 0x1dc42cf81e6802b 0x1e4a00cc00108d6) (w 0x543c480070866 0x229401c40158006 0x16f4453401b8002 0x640398bec803f)) (q (w 0x65c15385bd00aa 0xc2bc846b031a 0x7a00cc001010e 0xa9a00fc0010af2) (w 0xc1400f40218162 0xc2bc8020803f 0x415740218002 0xa60008578804b))) (q (q (w 0x90a015c0010509 0x42ed402f8002 0xde000865e806b 0xbea016c0010059) (w 0x401340398002 0xf600087d2804f 0x75a01fc00101b1 0x404340418002)) (q (w 0x11600081968087 0xca026c0010345 0x410b40338002 0x146000810a809f) (w 0x82a000c00101f9 0x146c41a8011045e 0x224c5a383090016 0x20942e285c90886))))) (q (q (q (q (w 0x209c2e8803906d6 0x16240018029067e 0x19440598659007a 0x147400f866e8017) (w 0x10c02280190e72 0x2efc008c0030f82 0x1f5432c845b0f3a 0x7e00a8003000e)) (q (w 0xf42c480290025 0x446cc86510166 0x19643e0800b0f3a 0x1c3ea801f0fa2) (w 0x1f22005c0150006 0x1c3ea800b12da 0x2e00a80030f82 0x4628d85a50571))) (q (q (w 0x2fb42e288850049 0xa430d861f0b26 0x9140e040138006 0x1140c6807100a6) (w 0x28ac7218016803f 0x182c3978a4b0012 0xf7407b89c716be 0xc3cc80f10cb2)) (q (w 0x1a4200bc4bb00ea 0x209c2e980170362 0x1e7c1a884bb00ea 0x2a423a801f00ea) (w 0x1c53b80430976 0xc439a40178006 0x1140c6801900aa 0x9602180030f32)))) (q (q (q (w 0x63401089af0be9 0x209c2e88e07008a 0x6a018c3510086 0x6e2868a55060a) (w 0x2c22d80170061 0x110c00786908063 0xd4432c867b104e 0x6c002851b0062)) (q (w 0x29dc01280430cb2 0x3e22d8003000e 0x640108e9500d5 0x940078075008a) (w 0x10c25d845b002e 0x14c4583400f8016 0x2d7c39d87e702f2 0x16dc3e1879f01ee))) (q (q (w 0x27200bc0a90006 0x2c05480170b6e 0x5e00784bb08b6 0x6a40d385510dfd) (w 0x1f9c1d88be901e2 0x8607b83510d22 0x3a012cbbf001d 0x8400180171c96)) (q (w 0xc0038a77004a 0x16e40324021801e 0x3c25d80170042 0x1dbc0f9801c801f) (w 0x116c0078003000e 0x28a4008400b8016 0x1e3c7218713068a 0x147439680a90012)))))))) (q (q (q (q (w 0x1e340218367000a 0x2c0018789002a 0x208451489348013 0x19641a2815b06d6) (w 0x196400d867514ee 0x1e2402180050a36 0x82a007c00b0006 0xf41318bed0082)) (q (w 0x4c007878f0b12 0x1428e872d0012 0x1e2401480430cb2 0xea002c00b0006) (w 0xd140ad836b1452 0x2c3c480050cb2 0x11ec03f40058006 0xd400f802308ea))) (q (q (w 0x12428e88a70b12 0x1540e0872d0cb2 0x10c022818d0032 0x1e3400287830052) (w 0xc0058789002a 0x2ad41458c5a8013 0x19c06b400f88ea 0x5e40bd891d0e26)) (q (w 0x1e243c180a9001e 0x19d400280090006 0x3e00580150f1a 0x2400785b9008d) (w 0x54005878d000a 0x5400580030096 0x140038792800b 0x4ca002c0030016)))) (q (q (q (w 0x2ec01983050086 0x140ad804d009e 0xdc01f81e68013 0x14026804f0056) (w 0xbc0d681c08017 0xc3cc800f831a 0x14019804d0086 0x2c14f40118012)) (q (w 0xc1432a80510002 0x4400480050066 0x3e026800e8003 0x238c003843b0f45) (w 0x3400580110006 0x3c3ce80010f36 0x2400280430066 0xc007823c800f))) (q (q (w 0x2400280330086 0x16dc000c0070002 0xc002802d0f86 0x28a40a6836e8007) (w 0x42dd860913de 0x1e7a001c00302b6 0xb42db85b9004e 0x18001000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h52 h53 h60 h62 h64 h76 h81 h114 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611882 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1062 85),(R u101 Z1889 101),(R u57 Z2921 57)⟩,⟨Z287,(R u57 Z1248 57),(R u57 Z2067 57),Z3252⟩,⟨(R u15 Z525 15),(R u85 Z1493 85),(R u101 Z2320 101),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1649,(R Z2485 u128 128),Z4049⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1106 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨Z404,Z1328,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3351⟩,⟨Z654,Z1529,Z2359,Z3911⟩,⟨(R u114 Z929 114),(R u114 Z1750 114),(R u52 Z2604 52),Z4074⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R u37 Z1970 37),(R u57 Z3011 57)⟩,⟨(R u12 Z463 12),Z1373,(R (R Z2192 u44 44) u171 171),Z3545⟩,⟨(R u15 Z730 15),(R u15 Z1561 15),(R u15 Z2391 15),Z3981⟩,⟨Z979,(R Z1788 u33 33),(R u101 (R u85 Z2745 85) 101),Z4115⟩⟩,⟨⟨(R u12 Z152 12),Z1216,(R Z2034 u56 56),(R u57 Z3118 57)⟩,⟨Z503,Z1431,Z2254,Z3668⟩,⟨(R u15 Z786 15),Z1597,(R Z2431 u79 79),Z4022⟩,⟨Z1020,Z1822,(R u120 Z2841 120),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1073 85),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨Z300,(R u121 Z1271 121),(R u57 Z2080 57),(R Z3261 u128 128)⟩,⟨Z554,(R u62 Z1504 62),(R u62 Z2332 62),Z3866⟩,⟨Z883,(R Z1656 u128 128),(R u121 (R u114 Z2516 114) 121),Z4054⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1111 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),Z1336,Z2147,Z3489⟩,⟨Z677,Z1540,Z2370,Z3943⟩,⟨Z944,(R u114 Z1754 114),(R Z2641 u116 116),Z4084⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1170 85),(R u101 Z1987 101),(R u57 Z3015 57)⟩,⟨(R u12 Z472 12),Z1384,Z2201,Z3602⟩,⟨(R u15 Z743 15),Z1566,(R u15 Z2398 15),Z3990⟩,⟨(R Z983 u81 81),Z1799,(R u120 (R u114 Z2791 114) 120),Z4124⟩⟩,⟨⟨(R u12 Z159 12),Z1222,(R u120 Z2047 120),(R u62 Z3178 62)⟩,⟨(R Z507 u76 76),(R (R Z1446 u76 76) u124 124),(R (R Z2274 u76 76) u124 124),Z3756⟩,⟨(R u12 Z790 12),Z1620,Z2435,Z4027⟩,⟨Z1027,Z1845,Z2851,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1282 u81 81),(R u121 Z2102 121),Z3318⟩,⟨(R u12 Z566 12),(R u62 Z1513 62),(R u62 Z2341 62),Z3901⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2588 114) u116 116),Z4060⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1130 21),(R u101 Z1939 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u65 Z443 65),Z1340,Z2165,Z3501⟩,⟨(R Z694 u142 142),(R Z1552 u126 126),Z2382,Z3948⟩,⟨Z956,Z1760,(R Z2645 u116 116),Z4102⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨Z477,Z1389,Z2217,Z3635⟩,⟨Z777,(R u15 Z1572 15),(R u15 Z2402 15),Z3999⟩,⟨Z990,Z1809,Z2806,Z4134⟩⟩,⟨⟨Z174,(R u120 Z1226 120),Z2052,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u12 Z515 12),(R u21 Z1461 21),(R u37 Z2287 37),Z3795⟩,⟨(R u12 Z795 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4035⟩,⟨(R Z1038 u116 116),(R Z1865 u116 116),(R u120 Z2901 120),(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1083 21),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨Z396,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,Z3323⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u62 Z1519 62),(R u62 Z2345 62),Z3906⟩,⟨(R u114 Z925 114),Z1723,(R u114 Z2592 114),Z4068⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R u37 Z1960 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z455,(R (R Z1364 u28 28) u155 155),Z2169,Z3521⟩,⟨Z718,Z1557,Z2387,Z3952⟩,⟨Z969,Z1774,(R u60 (R u52 Z2667 52) 60),Z4107⟩⟩,⟨⟨Z141,Z1199,Z2020,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z491,Z1393,Z2221,Z3649⟩,⟨(R u15 (R u12 Z782 12) 15),Z1584,Z2414,Z4017⟩,⟨(R u52 Z996 52),Z1815,(R u120 Z2837 120),Z4153⟩⟩,⟨⟨Z183,Z1235,(R u120 Z2056 120),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u15 (R u12 Z519 12) 15),(R u85 Z1484 85),(R u101 Z2311 101),Z3816⟩,⟨Z819,Z1638,Z2476,Z4040⟩,⟨(R u21 Z1046 21),(R Z1869 u116 116),(R (R u120 Z2909 120) u128 128),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u101 Z1890 101),(R u57 Z2922 57)⟩,⟨Z288,(R u57 Z1251 57),(R u57 Z2070 57),(R Z3258 u128 128)⟩,⟨Z528,Z1496,Z2325,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,(R Z2486 u128 128),Z4050⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R u37 Z1915 37),(R u121 Z2940 121)⟩,⟨Z405,Z1331,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3417⟩,⟨(R (R Z666 u69 69) u79 79),Z1532,Z2362,Z3913⟩,⟨(R Z930 u81 81),Z1751,Z2613,Z4078⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R u37 Z1972 37),(R u57 Z3012 57)⟩,⟨Z469,Z1375,(R (R Z2193 u44 44) u171 171),Z3546⟩,⟨(R u15 Z731 15),Z1562,(R u15 Z2392 15),Z3983⟩,⟨Z980,Z1796,(R u101 (R u85 Z2746 85) 101),Z4117⟩⟩,⟨⟨(R u12 Z155 12),(R u120 Z1217 120),Z2042,(R u121 Z3143 121)⟩,⟨Z504,(R (R Z1443 u76 76) u124 124),Z2260,Z3670⟩,⟨(R u15 Z787 15),(R Z1603 u79 79),(R Z2432 u79 79),Z4023⟩,⟨Z1021,Z1825,(R u120 Z2842 120),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨Z332,(R u121 Z1274 121),(R u121 Z2093 121),(R Z3262 u128 128)⟩,⟨Z558,(R u62 Z1507 62),Z2333,Z3868⟩,⟨Z894,(R Z1657 u128 128),(R u114 Z2574 114),Z4055⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨(R u65 Z434 65),Z1337,Z2154,Z3491⟩,⟨Z683,Z1543,Z2373,Z3944⟩,⟨Z945,(R u114 Z1755 114),(R Z2642 u116 116),Z4086⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1171 85),(R u101 Z1988 101),(R u121 Z3036 121)⟩,⟨(R u12 Z473 12),Z1386,Z2205,Z3603⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1569 15),Z2399,Z3993⟩,⟨(R Z985 u81 81),Z1800,(R u120 (R u114 Z2792 114) 120),Z4126⟩⟩,⟨⟨(R u12 Z161 12),(R u120 Z1223 120),Z2048,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z509 u76 76),Z1447,(R (R Z2275 u76 76) u124 124),Z3773⟩,⟨Z792,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437,Z4029⟩,⟨Z1029,Z1849,Z2858,Z1029⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1079 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨Z360,Z1288,(R u121 Z2106 121),Z3319⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u62 Z1515 62),Z2342,Z3902⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2589 114) u116 116),Z4064⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1131 21),Z1957,(R u121 Z2982 121)⟩,⟨(R u65 Z446 65),Z1341,Z2166,Z3505⟩,⟨(R Z697 u142 142),Z1553,Z2383,Z3949⟩,⟨Z959,Z1765,Z2646,Z4103⟩⟩,⟨⟨(R u65 Z128 65),Z1190,Z2009,(R u121 Z3040 121)⟩,⟨Z478,Z1390,Z2218,Z3639⟩,⟨(R u15 (R u12 Z778 12) 15),(R u15 Z1573 15),Z2409,Z4003⟩,⟨Z992,Z1811,Z2823,Z4136⟩⟩,⟨⟨Z177,(R u120 Z1227 120),(R u120 Z2053 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u12 Z516 12),(R u85 Z1475 85),(R u101 Z2304 101),Z3800⟩,⟨(R u12 Z796 12),Z1634,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4037⟩,⟨(R Z1039 u116 116),Z1866,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1085 21),(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨Z400,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2124,Z3325⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u62 Z1520 62),(R u62 Z2346 62),Z3907⟩,⟨Z926,Z1727,(R (R u114 Z2593 114) u116 116),Z4069⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),(R u37 Z1961 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z459,(R (R Z1365 u28 28) u155 155),Z2170,Z3522⟩,⟨Z721,Z1558,Z2388,Z3954⟩,⟨Z970,Z1782,(R (R u52 (R Z2670 u50 50) 52) u56 56),Z4109⟩⟩,⟨⟨(R u12 Z146 12),(R Z1205 u56 56),Z2022,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z492,Z1421,Z2222,Z3651⟩,⟨(R u15 (R u12 Z783 12) 15),Z1586,Z2416,Z4018⟩,⟨(R u52 Z1002 52),Z1817,(R u120 Z2838 120),Z4161⟩⟩,⟨⟨Z186,(R u57 Z1239 57),(R u120 Z2057 120),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u12 Z520 12),(R u85 Z1487 85),(R u101 Z2313 101),Z3817⟩,⟨Z823,Z1640,(R Z2482 u128 128),Z4041⟩,⟨(R u21 Z1050 21),(R Z1870 u116 116),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1066 85),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨Z293,(R u121 Z1265 121),(R u57 Z2074 57),(R Z3259 u128 128)⟩,⟨(R u15 Z531 15),Z1500,Z2329,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u128 128),(R Z2487 u128 128),Z4052⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨Z406,Z1334,Z2144,Z3447⟩,⟨(R (R Z670 u69 69) u79 79),Z1537,Z2366,Z3917⟩,⟨Z936,(R u114 Z1752 114),Z2639,Z4080⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1168 85),(R u101 Z1985 101),(R u57 Z3013 57)⟩,⟨(R u12 Z470 12),Z1376,(R (R Z2194 u44 44) u171 171),Z3547⟩,⟨(R u15 Z734 15),(R u15 Z1563 15),Z2394,Z3985⟩,⟨Z981,Z1797,Z2753,Z4119⟩⟩,⟨⟨(R u12 Z156 12),Z1219,(R u120 Z2043 120),(R u121 Z3144 121)⟩,⟨Z505,(R (R Z1444 u76 76) u124 124),(R (R Z2272 u76 76) u124 124),Z3690⟩,⟨(R u12 Z788 12),(R Z1605 u79 79),(R Z2433 u79 79),Z4024⟩,⟨Z1023,(R u52 Z1830 52),Z2849,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z333,(R u121 Z1277 121),(R u121 Z2096 121),Z3263⟩,⟨(R (R Z559 u76 76) u79 79),Z1511,(R u62 Z2335 62),Z3896⟩,⟨Z897,(R Z1658 u128 128),(R u114 Z2577 114),Z4056⟩⟩,⟨⟨(R u65 Z68 65),Z1128,(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨(R u65 Z440 65),Z1338,Z2156,Z3495⟩,⟨Z684,(R Z1549 u126 126),(R Z2379 u126 126),Z3945⟩,⟨Z953,(R u114 Z1757 114),(R Z2643 u116 116),Z4090⟩⟩,⟨⟨(R u65 Z125 65),Z1180,(R u101 Z1995 101),(R u121 Z3037 121)⟩,⟨(R u12 Z474 12),Z1387,Z2206,Z3632⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1570 15),(R u15 Z2400 15),Z3995⟩,⟨(R Z988 u81 81),Z1801,(R u120 Z2795 120),Z4128⟩⟩,⟨⟨Z164,(R u120 Z1224 120),(R u120 Z2049 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z512,(R u21 Z1449 21),Z2276,Z3774⟩,⟨Z793,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2439,Z4033⟩,⟨Z1036,Z1855,(R u120 Z2888 120),Z1036⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1080 21),Z1905,(R u121 Z2933 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3321⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u62 Z1516 62),(R u62 Z2343 62),Z3903⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2590 114) u116 116),Z4066⟩⟩,⟨⟨Z87,(R u21 Z1133 21),Z1958,Z2999⟩,⟨(R u65 Z447 65),(R (R Z1362 u28 28) u155 155),Z2167,Z3517⟩,⟨Z698,Z1554,Z2385,Z3950⟩,⟨Z967,Z1770,(R u60 (R u52 Z2655 52) 60),Z4104⟩⟩,⟨⟨(R u65 Z129 65),Z1193,Z2011,(R u121 Z3041 121)⟩,⟨Z479,Z1391,Z2219,Z3641⟩,⟨(R u15 Z780 15),Z1580,Z2411,Z4006⟩,⟨(R u52 Z993 52),Z1813,Z2824,Z4140⟩⟩,⟨⟨Z179,(R u120 Z1228 120),(R u120 Z2054 120),Z3211⟩,⟨(R u15 (R u12 Z517 12) 15),(R u85 Z1478 85),(R u101 Z2307 101),Z3810⟩,⟨Z817,Z1635,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4038⟩,⟨(R Z1040 u116 116),(R Z1867 u116 116),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1103 85),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨Z402,Z1322,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327⟩,⟨(R Z643 u5 5),Z1521,(R u62 Z2348 62),Z3908⟩,⟨(R u114 Z927 114),(R (R Z1735 u33 33) u50 50),Z2594,Z4070⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R u37 Z1962 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u12 Z460 12),(R (R Z1366 u28 28) u155 155),Z2188,Z3524⟩,⟨Z722,(R u15 Z1559 15),(R u15 Z2389 15),Z3956⟩,⟨Z971,Z1783,(R u101 (R u85 Z2736 85) 101),Z4113⟩⟩,⟨⟨(R u12 Z149 12),Z1213,Z2026,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z495,Z1422,Z2250,Z3663⟩,⟨(R u15 (R u12 Z784 12) 15),Z1588,Z2420,Z4019⟩,⟨Z1016,Z1818,(R u120 Z2839 120),Z1016⟩⟩,⟨⟨(R Z188 u76 76),(R u57 Z1242 57),Z2059,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u12 Z521 12),(R u85 Z1488 85),(R u101 Z2316 101),Z3820⟩,⟨(R (R Z824 u76 76) u79 79),Z1643,Z2483,Z4043⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u37 Z1875 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨(R Z296 u69 69),(R u121 Z1268 121),(R u57 Z2076 57),(R Z3260 u128 128)⟩,⟨Z532,Z1501,Z2330,Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u128 128),(R (R (R Z2511 u33 33) u50 50) u53 53),Z4053⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨(R u1 Z415 1),Z1335,Z2145,Z3488⟩,⟨Z671,Z1538,Z2368,Z3941⟩,⟨Z941,Z1753,Z2640,Z4082⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1169 85),(R u101 Z1986 101),(R u57 Z3014 57)⟩,⟨(R u12 Z471 12),Z1379,(R (R Z2195 u44 44) u171 171),Z3598⟩,⟨(R u15 Z742 15),(R u15 Z1565 15),(R u15 Z2395 15),Z3987⟩,⟨Z982,Z1798,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4123⟩⟩,⟨⟨(R u12 Z158 12),(R u120 Z1221 120),(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨(R Z506 u76 76),(R (R Z1445 u76 76) u124 124),(R (R Z2273 u76 76) u124 124),Z3694⟩,⟨(R u12 Z789 12),Z1606,(R Z2434 u79 79),Z4025⟩,⟨Z1026,(R u52 Z1837 52),Z2850,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),(R u101 Z1898 101),(R u121 Z2930 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1280 121),(R u121 Z2100 121),Z3317⟩,⟨(R (R Z560 u76 76) u79 79),Z1512,Z2340,Z3900⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1692 65) 101),(R u114 Z2586 114),Z4058⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R u101 Z1938 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z441 65),Z1339,Z2164,Z3500⟩,⟨Z687,(R Z1551 u126 126),(R Z2380 u126 126),Z3946⟩,⟨Z954,(R u114 Z1758 114),(R Z2644 u116 116),Z4094⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u101 Z1996 101),(R u121 Z3038 121)⟩,⟨(R u12 Z475 12),Z1388,Z2214,Z3633⟩,⟨(R (R u15 Z749 15) u143 143),Z1571,(R u15 Z2401 15),Z3997⟩,⟨Z989,Z1808,(R u114 Z2798 114),Z4132⟩⟩,⟨⟨Z173,Z1225,(R u120 Z2051 120),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u21 Z1452 21),(R u37 Z2278 37),Z3794⟩,⟨(R u12 Z794 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4034⟩,⟨(R Z1037 u116 116),Z1862,(R u120 Z2889 120),(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1081 21),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2112,Z3322⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u62 Z1518 62),Z2344,Z3905⟩,⟨(R u114 Z924 114),Z1712,(R (R u114 Z2591 114) u116 116),Z4067⟩⟩,⟨⟨Z88,(R u21 Z1140 21),(R u37 Z1959 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z450 65),(R (R Z1363 u28 28) u155 155),Z2168,Z3519⟩,⟨Z702,(R u15 Z1556 15),(R u15 Z2386 15),Z3951⟩,⟨Z968,Z1773,(R u60 (R u52 Z2656 52) 60),Z4105⟩⟩,⟨⟨(R u65 Z130 65),Z1196,Z2016,Z3105⟩,⟨Z484,Z1392,Z2220,Z3645⟩,⟨(R u15 Z781 15),Z1583,Z2413,Z4015⟩,⟨Z995,Z1814,(R (R Z2829 u53 53) u56 56),Z4149⟩⟩,⟨⟨Z180,Z1229,Z2055,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u85 Z1482 85),(R u101 Z2310 101),Z3813⟩,⟨Z818,Z1637,Z2472,Z4039⟩,⟨(R Z1041 u116 116),(R Z1868 u116 116),(R u120 (R Z2908 u116 116) 120),(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1104 85),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨Z403,Z1325,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3328⟩,⟨Z651,Z1527,Z2356,Z3909⟩,⟨(R u114 Z928 114),Z1749,(R u52 Z2600 52),Z4072⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R u37 Z1969 37),(R u57 Z3010 57)⟩,⟨(R u12 Z462 12),Z1372,(R (R Z2191 u44 44) u171 171),Z3525⟩,⟨Z723,Z1560,Z2390,Z3960⟩,⟨Z972,Z1785,(R u101 (R u85 Z2742 85) 101),Z4114⟩⟩,⟨⟨(R u12 Z150 12),(R u120 Z1215 120),Z2029,(R u57 Z3117 57)⟩,⟨Z502,Z1425,Z2251,Z3665⟩,⟨(R u15 Z785 15),Z1592,Z2425,Z4021⟩,⟨Z1017,(R u52 Z1821 52),(R u120 Z2840 120),Z1017⟩⟩,⟨⟨(R Z189 u76 76),(R u57 Z1245 57),Z2064,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u12 Z522 12),(R u85 Z1490 85),(R u101 Z2317 101),Z3821⟩,⟨(R (R Z825 u76 76) u79 79),Z1646,(R Z2484 u128 128),Z4045⟩,⟨(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2919 57),(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
