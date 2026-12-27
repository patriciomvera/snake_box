import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16980091067) (lf 16175177933) (lf 141838207991812)) (node (lf 3556941829) (lf 7449731143) (lf 1859763) (lf 3556941829)) (node (lf 126455515504774) (lf 9076798002144061472918) (lf 3187075) (lf 126455515504774)) (node (lf 11879702673) (lf 17114587343) (lf 139650057355316) (lf 11879702673))) (node (node (lf 13221666949) (lf 17114325167) (lf 69826438291503) (lf 13221666949)) (node (lf 14429642887) (lf 62128917192721) (lf 17114783975) (lf 14429642887)) (node (lf 8560118009301034107016) (lf 16846119067) (lf 3309867) (lf 8560118009301034107016)) (node (lf 417811) (lf 1892579) (lf 123159664394326) (lf 417811))) (node (node (lf 2751602697) (lf 1468229558850871302) (lf 62129856946225) (lf 2751602697)) (node (lf 999903581216882830) (lf 14295916691) (lf 17114833147) (lf 999903581216882830)) (node (lf 11879686285) (lf 139103322218715) (lf 3293515) (lf 11879686285)) (node (lf 9002857885867424759972) (lf 468430992672604198) (lf 139654889193596) (lf 9002857885867424759972))) (node (node (lf 12013756563) (lf 7315529805) (lf 811091) (lf 12013756563)) (node (lf 12148088997) (lf 9003002017000365523092) (lf 1139548160517701820) (lf 12148088997)) (node (lf 11879702695) (lf 12913288357382577635406) (lf 1179664) (lf 11879702695)) (node (lf 4228358203) (lf 66528037642281) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 9798992004) (lf 16980091053) (lf 132507057627309) (lf 9798992004)) (node (lf 117110136283269) (lf 16040730831) (lf 2040053) (lf 117110136283269)) (node (lf 216195324652584968) (lf 136904298930391) (lf 3293443) (lf 216195324652584968)) (node (lf 132503030833321) (lf 53332622835744) (lf 1884262) (lf 132503030833321))) (node (node (lf 4764803079) (lf 104466222612656) (lf 132507192058063) (lf 4764803079)) (node (lf 2147663892) (lf 132506252353741) (lf 1121531563521933528) (lf 2147663892)) (node (lf 1433773) (lf 6510321755) (lf 3277119) (lf 1433773)) (node (lf 1482805) (lf 1099008067021586628) (lf 138552827412566) (lf 1482805))) (node (node (lf 9731956871) (lf 127008023044231) (lf 508966138500743216) (lf 9731956871)) (node (lf 6509830161) (lf 1744981) (lf 17114816699) (lf 6509830161)) (node (lf 15906349229) (lf 139103322218701) (lf 3293535) (lf 15906349229)) (node (lf 9002857885867424645268) (lf 127008828350631) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 172051) (lf 14832771277) (lf 2023669) (lf 172051)) (node (lf 810742502202318980) (lf 52232641372183) (lf 69827243532351) (lf 810742502202318980)) (node (lf 12819226791) (lf 123710025162959) (lf 131951059927056) (lf 12819226791)) (node (lf 12819325107) (lf 136905372803303) (lf 12819325107) (lf 12819325107)))) (node (node (node (lf 2483200005) (lf 8523341871) (lf 139104127393965) (lf 2483200005)) (node (lf 188435) (lf 16040845519) (lf 16980549845) (lf 188435)) (node (lf 468400752277356552) (lf 136354476007638) (lf 3178789) (lf 468400752277356552)) (node (lf 16174686377) (lf 123709890961617) (lf 2080894) (lf 16174686377))) (node (node (lf 13355835527) (lf 103366442483872) (lf 132507191861423) (lf 13355835527)) (node (lf 119859250946194) (lf 1728595) (lf 1121531562716496056) (lf 119859250946194)) (node (lf 1417261) (lf 6510321749) (lf 3195205) (lf 1417261)) (node (lf 32988905898004) (lf 1099008066618687652) (lf 136354475212896) (lf 32988905898004))) (node (node (lf 13892968591) (lf 181425459019852) (lf 1085498367919587504) (lf 13892968591)) (node (lf 15100813457) (lf 50583239688212) (lf 68727664902236) (lf 15100813457)) (node (lf 4228259887) (lf 53332690034775) (lf 3309933) (lf 4228259887)) (node (lf 4161159190) (lf 8781695141208057757862) (lf 4161159190) (lf 4161159190))) (node (node (lf 5704425491) (lf 13758931085) (lf 2007219) (lf 5704425491)) (node (lf 6912548903) (lf 119311441748167) (lf 69827176415294) (lf 6912548903)) (node (lf 16040452239) (lf 15101321423) (lf 126455112319016) (lf 16040452239)) (node (lf 4094124085) (lf 16175145129) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 10000343173) (lf 1564847) (lf 62129856897071) (lf 10000343173)) (node (lf 712727) (lf 1712209) (lf 16443416757) (lf 712727)) (node (lf 128105521160329) (lf 6376087635) (lf 3162411) (lf 128105521160329)) (node (lf 434227) (lf 1013431976714764448) (lf 131955623329876) (lf 434227))) (node (node (lf 1122313) (lf 14295801989) (lf 140203773255855) (lf 1122313)) (node (lf 855771900466610318) (lf 6107619411) (lf 8389615707) (lf 855771900466610318)) (node (lf 4094009381) (lf 68725718556749) (lf 3342663) (lf 4094009381)) (node (lf 103916265447589) (lf 56631493189671) (lf 136354877866086) (lf 103916265447589))) (node (node (lf 7674638256168252850312) (lf 14631420108) (lf 1085497268139327664) (lf 7674638256168252850312)) (node (lf 1315075283132653572) (lf 9003002018649834406084) (lf 139105067180253) (lf 1315075283132653572)) (node (lf 7449468967) (lf 69825498701903) (lf 3252619) (lf 7449468967)) (node (lf 16711622837) (lf 1908841) (lf 16711622837) (lf 16711622837))) (node (node (lf 696341) (lf 5436465223) (lf 2023603) (lf 696341)) (node (lf 96218610196615) (lf 9076798002144061571270) (lf 1148555359906676926) (lf 96218610196615)) (node (lf 62125695639569) (lf 17114587355) (lf 116560312827956) (lf 62125695639569)) (node (lf 68723570810925) (lf 68727060930637) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 1106053) (lf 139100906021045) (lf 16175177901) (lf 1106053)) (node (lf 5704425477) (lf 7449862223) (lf 1728691) (lf 5704425477)) (node (lf 1384489) (lf 9076798001593970114710) (lf 3195139) (lf 1384489)) (node (lf 16174686383) (lf 1843297) (lf 1736788) (lf 16174686383))) (node (node (lf 13221798021) (lf 12819308705) (lf 13503521126143398363182) (lf 13221798021)) (node (lf 117657878806662) (lf 12396716465226540220432) (lf 17114783959) (lf 117657878806662)) (node (lf 385069) (lf 9224371956933029675162) (lf 3326251) (lf 385069)) (node (lf 12550840499) (lf 15906660517) (lf 126458199326806) (lf 12550840499))) (node (node (lf 9740061023700435124228) (lf 127008023109831) (lf 508967238281003088) (lf 9740061023700435124228)) (node (lf 1318945) (lf 14698602707) (lf 16980599003) (lf 1318945)) (node (lf 15906250925) (lf 139103053766869) (lf 3342667) (lf 15906250925)) (node (lf 9002857885867424759956) (lf 495453140528185382) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 14161240211) (lf 6241755205) (lf 811059) (lf 14161240211)) (node (lf 11342749829) (lf 9003002018649834291348) (lf 9335178535360133824700) (lf 11342749829)) (node (lf 12819243183) (lf 123710025195735) (lf 116557896908816) (lf 12819243183)) (node (lf 12819341499) (lf 16175145191) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 139100905971885) (lf 16980484301) (lf 1409359877)) (node (lf 98966046916740) (lf 14966972615) (lf 16712114389) (lf 98966046916740)) (node (lf 468400752277372964) (lf 136904298930389) (lf 3326211) (lf 468400752277372964)) (node (lf 11879686289) (lf 53332488618016) (lf 1966192) (lf 11879686289))) (node (node (lf 10134560903) (lf 104466222612640) (lf 132507192058031) (lf 10134560903)) (node (lf 1476558856) (lf 132506252353681) (lf 1121531563521933496) (lf 1476558856)) (node (lf 1532077) (lf 68725718605909) (lf 3309887) (lf 1532077)) (node (lf 32988906012708) (lf 1099008067021586596) (lf 139652339056726) (lf 32988906012708))) (node (node (lf 11745239183) (lf 117661570228358) (lf 132507192107185) (lf 11745239183)) (node (lf 1319057) (lf 50583239802948) (lf 16846119099) (lf 1319057)) (node (lf 15906218125) (lf 139103053717709) (lf 3318163) (lf 15906218125)) (node (lf 4228276263) (lf 131407143297191) (lf 4228276263) (lf 4228276263))) (node (node (lf 3556941843) (lf 15906513101) (lf 2056437) (lf 3556941843)) (node (lf 1368103) (lf 51682885648406) (lf 69826438225983) (lf 1368103)) (node (lf 11745419407) (lf 140202833862871) (lf 139647641436176) (lf 11745419407)) (node (lf 12550824091) (lf 132506789404841) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 4630683653) (lf 1432213954964701230) (lf 1135039063399170220) (lf 4630683653)) (node (lf 5838659603) (lf 14966972559) (lf 16980549813) (lf 5838659603)) (node (lf 101716168335525) (lf 136354476007636) (lf 3309861) (lf 101716168335525)) (node (lf 16174686353) (lf 123709890961569) (lf 117661971955796) (lf 16174686353))) (node (node (lf 11208417415) (lf 1613893) (lf 140203773452495) (lf 11208417415)) (node (lf 4093911061) (lf 5839167571) (lf 1121530463204868280) (lf 4093911061)) (node (lf 3288703013) (lf 68725987057741) (lf 3293509) (lf 3288703013)) (node (lf 101716973740197) (lf 1099008067021340836) (lf 138553498501216) (lf 101716973740197))) (node (node (lf 1771031555610981269512) (lf 1695949) (lf 8892402629997261095088) (lf 1771031555610981269512)) (node (lf 1351717) (lf 119311307530437) (lf 68727664902204) (lf 1351717)) (node (lf 7449485359) (lf 69825498701915) (lf 3342701) (lf 7449485359)) (node (lf 3355754518) (lf 9076843046387410583718) (lf 3355754518) (lf 3355754518))) (node (node (lf 46732801122323) (lf 15906611405) (lf 2056439) (lf 46732801122323)) (node (lf 3154436103) (lf 122610110881991) (lf 1148555360443678942) (lf 3154436103)) (node (lf 8781505959783715618958) (lf 17114603743) (lf 131952670539816) (lf 8781505959783715618958)) (node (lf 68723570860085) (lf 16712016041) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 10000375941) (lf 17114325167) (lf 69826572574799) (lf 10000375941)) (node (lf 5838659603) (lf 62128917192783) (lf 17114800375) (lf 5838659603)) (node (lf 6789194545579406164104) (lf 14967087323) (lf 3195179) (lf 6789194545579406164104)) (node (lf 3959857203) (lf 1013431976714698912) (lf 136353669906516) (lf 3959857203))) (node (node (lf 22541129293831) (lf 116561924366468) (lf 1080995317645164718) (lf 22541129293831)) (node (lf 999903581619568790) (lf 5839151123) (lf 8389615675) (lf 999903581619568790)) (node (lf 7315234853) (lf 8389369941) (lf 3162443) (lf 7315234853)) (node (lf 103916265447573) (lf 61029808136231) (lf 138553901154406) (lf 103916265447573))) (node (node (lf 10134659219) (lf 1679437) (lf 1007715) (lf 10134659219)) (node (lf 1315079681447600132) (lf 8117540287063797563540) (lf 1139548161054703836) (lf 1315079681447600132)) (node (lf 4228243471) (lf 69825364451415) (lf 3187075) (lf 4228243471)) (node (lf 136901614280873) (lf 66528037642343) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 3556941829) (lf 6376005711) (lf 2056419) (lf 3556941829)) (node (lf 127005338443943) (lf 8191327264458147414166) (lf 1148553160883421374) (lf 127005338443943)) (node (lf 11879702697) (lf 140202699579599) (lf 117659824472116) (lf 11879702697)) (node (lf 8389107765) (lf 68727060930605) (lf 8389107765) (lf 8389107765))))) (node (node (node (node (lf 1204357) (lf 12685058221) (lf 139104396091597) (lf 1204357)) (node (lf 46732801122309) (lf 14027448519) (lf 9224480056518695862450) (lf 46732801122309)) (node (lf 22542605918217) (lf 123709622509781) (lf 3227907) (lf 22542605918217)) (node (lf 132503030849681) (lf 53332622934096) (lf 1753174) (lf 132503030849681))) (node (node (lf 1543577607) (lf 12685090977) (lf 13503584177088541343790) (lf 1543577607)) (node (lf 1543675913) (lf 132506252353743) (lf 16577781975) (lf 1543675913)) (node (lf 483373) (lf 1810525) (lf 3162431) (lf 483373)) (node (lf 12148170899) (lf 15906709701) (lf 131955757547606) (lf 12148170899))) (node (node (lf 79174032212100) (lf 118211393151111) (lf 508967238281003056) (lf 79174032212100)) (node (lf 270353) (lf 14430134419) (lf 16980598971) (lf 270353)) (node (lf 12684992677) (lf 123709890928845) (lf 3293521) (lf 12684992677)) (node (lf 9002839869819446395028) (lf 131407277777095) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 7748434236364146507923) (lf 7315497029) (lf 679987) (lf 7748434236364146507923)) (node (lf 12148121765) (lf 1761367) (lf 1139544861982818492) (lf 12148121765)) (node (lf 11879702671) (lf 140202833862875) (lf 123154966773776) (lf 11879702671)) (node (lf 12685107379) (lf 16712016103) (lf 12685107379) (lf 12685107379)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 16980484269) (lf 2483101701)) (node (lf 116558232961156) (lf 16040714439) (lf 16712114357) (lf 116558232961156)) (node (lf 468396903785332744) (lf 123159866687700) (lf 3350935) (lf 468396903785332744)) (node (lf 16174686381) (lf 123710025212121) (lf 2031736) (lf 16174686381))) (node (node (lf 11208302727) (lf 104466222547104) (lf 140203907735759) (lf 11208302727)) (node (lf 2147663880) (lf 1080987069898670284) (lf 1121531563521802424) (lf 2147663880)) (node (lf 1532079) (lf 53332555767885) (lf 3350935) (lf 1532079)) (node (lf 32988906012692) (lf 1062977070576468132) (lf 126458870415456) (lf 32988906012692))) (node (node (lf 13892722831) (lf 126457663250566) (lf 132507191877809) (lf 13892722831)) (node (lf 15100813457) (lf 50583239802900) (lf 1144052860663316666) (lf 15100813457)) (node (lf 8707709976289488437388) (lf 1008927827197329612) (lf 3178861) (lf 8707709976289488437388)) (node (lf 4228177943) (lf 9076870068535266394310) (lf 4228177943) (lf 4228177943))) (node (node (lf 5704425491) (lf 14832738501) (lf 2007267) (lf 5704425491)) (node (lf 3154452519) (lf 47834259308566) (lf 69827176546398) (lf 3154452519)) (node (lf 16040452263) (lf 15101321431) (lf 1376296) (lf 16040452263)) (node (lf 16845856923) (lf 136904835915945) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 4630814725) (lf 1564859) (lf 1957999) (lf 4630814725)) (node (lf 188423) (lf 16040714383) (lf 2007253) (lf 188423)) (node (lf 101716168319113) (lf 1794139) (lf 3326245) (lf 101716168319113)) (node (lf 8855234388183685070992) (lf 1013431976714764496) (lf 123159530176596) (lf 8855234388183685070992))) (node (node (lf 13355901063) (lf 178125984538628) (lf 140203773452463) (lf 13355901063)) (node (lf 6241394709) (lf 6107603027) (lf 2056315) (lf 6241394709)) (node (lf 4094042157) (lf 6510321741) (lf 3211591) (lf 4094042157)) (node (lf 103915996995749) (lf 1892455) (lf 139653010145376) (lf 103915996995749))) (node (node (lf 7674566190327676371080) (lf 1794253) (lf 1085498367919390896) (lf 7674566190327676371080)) (node (lf 29140078370853) (lf 121510599237829) (lf 68727664771132) (lf 29140078370853)) (node (lf 4228243495) (lf 53332690001999) (lf 3211631) (lf 4228243495)) (node (lf 4161060886) (lf 9076870068535266164902) (lf 4161060886) (lf 4161060886))) (node (node (lf 172037) (lf 14832738445) (lf 2023651) (lf 172037)) (node (lf 6912598055) (lf 119311441649815) (lf 1148555360443678910) (lf 6912598055)) (node (lf 1450033) (lf 140202699612375) (lf 139649252048936) (lf 1450033)) (node (lf 8389107771) (lf 136905372803241) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 13221601413) (lf 2089151) (lf 69826572574767) (lf 13221601413)) (node (lf 5838659591) (lf 62128917192781) (lf 16712130791) (lf 5838659591)) (node (lf 8560118009301034123428) (lf 14967070931) (lf 3244331) (lf 8560118009301034123428)) (node (lf 3557187603) (lf 1013431976446263456) (lf 138552693194836) (lf 3557187603))) (node (node (lf 2751537159) (lf 1630279) (lf 1144046262788145326) (lf 2751537159)) (node (lf 999903581619568782) (lf 14430150867) (lf 8523833435) (lf 999903581619568782)) (node (lf 7315365933) (lf 8389369933) (lf 3195211) (lf 7315365933)) (node (lf 101716973625493) (lf 495453140528414790) (lf 138554572243056) (lf 101716973625493))) (node (node (lf 10403094675) (lf 5436448837) (lf 1007699) (lf 10403094675)) (node (lf 99517413531813) (lf 9003002018649834406036) (lf 1139548161054703804) (lf 99517413531813)) (node (lf 7449600047) (lf 69825364418639) (lf 3219847) (lf 7449600047)) (node (lf 16711622825) (lf 62129454243881) (lf 16711622825) (lf 16711622825))) (node (node (lf 5704425477) (lf 7449747535) (lf 2056403) (lf 5704425477)) (node (lf 127005338427527) (lf 9076798002144061571222) (lf 9408965512754617893054) (lf 127005338427527)) (node (lf 97318524493969) (lf 14967038159) (lf 126455917625396) (lf 97318524493969)) (node (lf 8389107757) (lf 1639371844329504812) (lf 8389107757) (lf 8389107757))))) (node (node (node (node (lf 1204359) (lf 16980091061) (lf 139104396091565) (lf 1204359)) (node (lf 117110136283283) (lf 14966989007) (lf 16980582645) (lf 117110136283283)) (node (lf 57727112224777) (lf 136903762043093) (lf 3252619) (lf 57727112224777)) (node (lf 11879686313) (lf 53332622934048) (lf 1835104) (lf 11879686313))) (node (node (lf 2617319431) (lf 855787295642878112) (lf 140203907735783) (lf 2617319431)) (node (lf 2214780937) (lf 123709085573265) (lf 2039929) (lf 2214780937)) (node (lf 163831125229612) (lf 68725987057755) (lf 3211583) (lf 163831125229612)) (node (lf 102266662445202) (lf 15906414757) (lf 136353804124246) (lf 102266662445202))) (node (node (lf 112161729912964) (lf 127007486173319) (lf 508967238012370992) (lf 112161729912964)) (node (lf 794657) (lf 981902380739747986) (lf 17114816731) (lf 794657)) (node (lf 12684992653) (lf 139103322218709) (lf 3211615) (lf 12684992653)) (node (lf 9002857884217955877012) (lf 128108608413863) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 1220629) (lf 14027432133) (lf 67076786634802) (lf 1220629)) (node (lf 12148056197) (lf 52232641470535) (lf 2089087) (lf 12148056197)) (node (lf 16040468655) (lf 15101321435) (lf 126453501706256) (lf 16040468655)) (node (lf 16845873339) (lf 15638257833) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 4630585349) (lf 8523341883) (lf 15906480301) (lf 4630585349)) (node (lf 1237015) (lf 13893165199) (lf 2072821) (lf 1237015)) (node (lf 468400752277372936) (lf 136354006221012) (lf 3211529) (lf 468400752277372936)) (node (lf 11879653521) (lf 123710025179297) (lf 2064508) (lf 11879653521))) (node (node (lf 13355786375) (lf 104465954111648) (lf 140203907735727) (lf 13355786375)) (node (lf 2147647496) (lf 1080978823360118928) (lf 9187586568371679461560) (lf 2147647496)) (node (lf 12483674284) (lf 68725987057749) (lf 3178821) (lf 12483674284)) (node (lf 29140413874196) (lf 1099005867595432100) (lf 131956428636256) (lf 29140413874196))) (node (node (lf 113811198713999) (lf 647245) (lf 1085498367919587536) (lf 113811198713999)) (node (lf 1843361) (lf 46734747664404) (lf 2072701) (lf 1843361)) (node (lf 1433647) (lf 1826911) (lf 3244397) (lf 1433647)) (node (lf 4161159206) (lf 9076870068535266394278) (lf 4161159206) (lf 4161159206))) (node (node (lf 3556941843) (lf 15906480325) (lf 2007251) (lf 3556941843)) (node (lf 2751782919) (lf 51682885550102) (lf 69827176546366) (lf 2751782919)) (node (lf 16040583343) (lf 140202833862863) (lf 117659019165736) (lf 16040583343)) (node (lf 1548349) (lf 16712081641) (lf 1548349) (lf 1548349)))) (node (node (node (lf 9463472261) (lf 17114325179) (lf 69826572574823) (lf 9463472261)) (node (lf 5838659591) (lf 8781650092566125265038) (lf 2007221) (lf 5838659591)) (node (lf 128105521225897) (lf 6376104027) (lf 3211559) (lf 128105521225897)) (node (lf 1466419) (lf 8302034753247350751392) (lf 126458065109076) (lf 1466419))) (node (node (lf 13356032135) (lf 14295867589) (lf 131407143362735) (lf 13356032135)) (node (lf 4093812749) (lf 5704933395) (lf 8523849851) (lf 4093812749)) (node (lf 7315267629) (lf 8389402717) (lf 3227975) (lf 7315267629)) (node (lf 99517816152213) (lf 57731273252903) (lf 131956831289446) (lf 99517816152213))) (node (node (lf 7674638256168252850316) (lf 1794255) (lf 1085498367650955440) (lf 7674638256168252850316)) (node (lf 29139809902597) (lf 119311307415701) (lf 68726725247036) (lf 29139809902597)) (node (lf 3154436111) (lf 69825498701911) (lf 3285391) (lf 3154436111)) (node (lf 12416622761) (lf 9076870067985174806694) (lf 12416622761) (lf 12416622761))) (node (node (lf 434197) (lf 15906480269) (lf 2023635) (lf 434197)) (node (lf 10847144907794660253702) (lf 135804250415255) (lf 1148555360443547838) (lf 10847144907794660253702)) (node (lf 62125695688745) (lf 14967070935) (lf 1474612) (lf 62125695688745)) (node (lf 4094074925) (lf 1941613) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 11074183301) (lf 17114325179) (lf 69826438291535) (lf 11074183301)) (node (lf 14429642899) (lf 53331750395921) (lf 16712130775) (lf 14429642899)) (node (lf 8560081976655523119240) (lf 14698569883) (lf 3260715) (lf 8560081976655523119240)) (node (lf 483379) (lf 1013430876934635680) (lf 139652204838996) (lf 483379))) (node (node (lf 2751537157) (lf 1468220762757849094) (lf 1974385) (lf 2751537157)) (node (lf 999903581619536014) (lf 14698586323) (lf 8523833403) (lf 999903581619536014)) (node (lf 12685025453) (lf 123709890978005) (lf 3244363) (lf 12685025453)) (node (lf 6936804533563976614036) (lf 495453140528414758) (lf 138555109113976) (lf 6936804533563976614036))) (node (node (lf 10403111059) (lf 6241787981) (lf 1007667) (lf 10403111059)) (node (lf 11611218085) (lf 9002984002601856041108) (lf 1139548161054572732) (lf 11611218085)) (node (lf 4058562945784431820814) (lf 12913153249393756520526) (lf 92368640737296) (lf 4058562945784431820814)) (node (lf 136351858458792) (lf 66527500754985) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 5704687637) (lf 6375989319) (lf 2056371) (lf 5704687637)) (node (lf 95668787273862) (lf 9076770979996205891734) (lf 3162371) (lf 95668787273862)) (node (lf 132503030849705) (lf 17114587351) (lf 131953475846196) (lf 132503030849705)) (node (lf 12685107381) (lf 16980517101) (lf 12685107381) (lf 12685107381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6fe0df84710391 0xbaa0e4c4b709e1 0x117416544718566 0x86c09745c389a2) (w 0x11ac2704217842e 0x1fc0d644e189ca 0xbe22e2c19909cb 0x74a2e3c4a306f6)) (q (w 0xeca2e4c3c108c6 0x73a1d6c3ad08da 0x364093821101da 0x140428385110a3a) (w 0x36600084ff0a0a 0x13ca1d9c0990151 0x7422e5c47708fa 0x119417545cd88be))) (q (q (w 0xb8c23782da8b9f 0x136c23e82dc85b7 0x6640e842e38922 0x174626084da88df) (w 0x11dc18045d38922 0x121c2e842fb85f6 0x174623984da8603 0x85610a8219025d)) (q (w 0x16c22eac4c109bd 0x11a425845b1819e 0x157429e44b18966 0x81c24985d48967) (w 0x175e24584a88a7b 0x12b22ecc21d09ed 0x117427645db890e 0x177e26084dc8bbb)))) (q (q (q (w 0x73a2f0c187025d 0x6ba0abc15b02ae 0x127c2d545e38332 0xffc27045e58936) (w 0x121c248859a8bcf 0x14842a585408bd3 0x4ba2f5c12704a2 0x17b61008209085e)) (q (w 0x70a2f7c49f0959 0x137a2f8c087034a 0x17d624985f3840e 0x148e093850d0a45) (w 0x12aa2fbc4c5025d 0x130c19145f98936 0x17ee23282ce8647 0x12b2290c521024d))) (q (q (w 0x4b40d345fd8936 0x17fe0ee81d901fe 0x180619b81fb09a9 0x1352301c3f70755) (w 0x10042294605896e 0x122425746078532 0x18260cc81aa895f 0x1352265c4cb0909)) (q (w 0x30c05f460b88be 0x94425985548c1b 0x6640e744238846 0x184626084f28c1f) (w 0x1474309c5590a09 0x82c09746158002 0x184c29f42038406 0x73a105c2510002))))) (q (q (q (q (w 0x2c40604613841a 0x142e286850a8c2f 0x8d2286c60309a1 0x14ec301c5010a5e) (w 0x12dc268461984a2 0x187626184848c37 0x122430fc1dd0955 0x12a2310c3c7093a)) (q (w 0x50c22746238912 0x1224255444f88ae 0x11ac17984f28c4b 0x12a2313c4ab0962) (w 0x13ec27a82f308d6 0x122c18384a88c53 0x5a40ee80fe8c57 0x189e01b86270c52))) (q (q (w 0x92c145821d09f5 0x752313c0370c4e 0xf2c313462981d6 0x4ba1e5c49d078e) (w 0x26417746278992 0x6640e9462d86ae 0x18c62bb80990c5f 0x134a319c0eb03b2)) (q (w 0x18cc2c2463587f6 0x76430085788c67 0x18cc315859f096e 0x18ce1e583c7093a) (w 0x18cc1e3849d0c49 0x141c28280008c67 0x34c244850c8a0b 0x143624483a88a0f)))) (q (q (q (w 0x1fc0cc8507035d 0x141c22e82cc8a0f 0x1fc19783c9078e 0x58411645078c66) (w 0xc84032463782d2 0x39c2428009099a 0x19609681b3037a 0x121426683210181)) (q (w 0x19407480050bfe 0x4a4096816b02d2 0x122425584cf01fe 0x12dc26883f70756) (w 0xfdc11985c28367 0x3fc03283ab075e 0xcbc26781b30b02 0xc3417882f305ea))) (q (q (w 0xf241c1849d0952 0x18cc31085070592 0x122401b83c70796 0x1961e3849d0c4a) (w 0xacc0d9c09905d9 0xc8616184ca85e3 0xff21e4c26509a1 0x94429d85010a9a)) (q (w 0x133607d812e8997 0x1104113820d09dd 0x1fc2f1444182ea 0x14ee30a81268a0f) (w 0x49a2ffc1990359 0x118c0e7451d8a3a 0xb3422e84d08c2b 0x14fe29f82508c43)))))) (q (q (q (q (q (w 0x1352319c1ff025d 0x18e6165845d88ba 0x6ba31dc40f0755 0x1e4168463d8bf6) (w 0x5140e1463f8662 0x187e243861e8c83 0x1582030c061034d 0x127430f46438542)) (q (w 0x104057461f878e 0x2fc06585610c8b 0x1fc0b581690c1a 0xbd40ec857701fe) (w 0xdc25484ab05e6 0xeaa0b5c56d090e 0xf1c0b542f3881a 0x12aa0b5c61f093a))) (q (q (w 0x13fc00042f5893a 0x5ac2c745018a02 0xcc4166416b80ca 0xacc11e81b28c1b) (w 0x13fa30fc16b0b52 0x89a27fc0010c06 0xcc41c3460383de 0x192606383868c8f)) (q (w 0x2b230fc0650c3d 0x130427a464b812a 0x121c18684a88c9b 0x5ac1e3849d0c3e) (w 0x2ba0b5c3830592 0x18c42c2461f80f6 0x160c24384a9060e 0x3ac24e84ab03b2)))) (q (q (q (w 0x18c6243816b078e 0x193e176846503a5 0x193a328c239075d 0xd5c1c346538132) (w 0x5ac032859c8cab 0x23c0e9416b8c62 0x1dc0fd81ac8caf 0x180232dc1990cb3)) (q (w 0x87c27e465d896e 0x16a40758652843f 0x18c411e824300ca 0x194315824a80cb) (w 0x127401b83c702d6 0x5ae0fd84e480cb 0x1212272c2bd05f9 0x151a0f6c1ed03d6))) (q (q (w 0xd84259c2510966 0x87e264821e8a8f 0x18ca318c2a10715 0x1042b24633840a) (w 0xbc6178859e8acb 0x16aa311c49d0c45 0x188c184830b05e2 0x1941e585b5047a)) (q (w 0x9bc1d542f1878e 0xe5e1428396878f 0x11421e5c2bd05bd 0xc32135c45704d6) (w 0x11841de46238486 0x604319465385da 0x85a32fc22f0456 0x198611582310316))))) (q (q (q (q (w 0xb322f7c3090bdd 0x105c27646638676 0x122c18584ac8ccb 0xf941d083d28ccf) (w 0x12342f74669893a 0x19ae1b482f88bdf 0x19b6161836305f1 0x12aa337c0410ac1)) (q (w 0x1574298467187ca 0x198e03c86628a63 0x10f2338c49d0ce1 0x3c41e14673851a) (w 0x19de0c1822e8ceb 0x85233cc4b709d9 0x19ee1158231031a 0xe7233ec36d0739))) (q (q (w 0x8ba33fc2a506d2 0x814319821502c2 0x8c40c582148d03 0x12c0b946838456) (w 0x18cc34082150302 0x19c2340c683040a 0xc1427246718912 0x1a161ef858889cb)) (q (w 0xf4a343c3ff09b9 0x105c33c4689805e 0x11b424081c08d17 0x11b424081c48d1b) (w 0x9de13b804688db 0x12c2240c50b0001 0x19040e2450b87de 0x1a3e20b84448c83)))) (q (q (q (w 0x159a348c62709e9 0x15822b3c5b702f2 0x8ba349c58b02f2 0x12aa34ac0cf042a) (w 0xd1c16e469787de 0x1a6e0b386268d33 0x1a761048201025d 0x13ba34fc3a10799)) (q (w 0x10bc31346a1896e 0x162a217c4fb09ee 0x63411846a387c2 0x11ec1d846a5840a) (w 0x13e423984fa8d4f 0x13ee24f862a89f3 0xbca030c1eb00c1 0x125432842f3891e))) (q (q (w 0x194606586828c57 0x2340c0cb0d01 0x140c00045098a12 0x140e28c81268003) (w 0x49a28cc51b024d 0x150412841278a3e 0x9462a182508a37 0x140a28fc55b0a49)) (q (w 0x157400045038ab6 0x14662ae85188003 0x49a292c5590a6d 0x152c29941278aae) (w 0x14de2a585448a67 0x14222a0c54b0a91 0x152c28d45098a96 0x145629685148a37))))))) (q (q (q (q (q (q (w 0x35c0ce819b0a75 0x4420cec1b1035a 0x4fc34d452d8082 0x8ac27b84f9027f) (w 0x128c1bf821d045e 0x14b60bc852c8a77 0x150e15b82b50415 0x17da2a2c5fb0359)) (q (w 0x50e27084df0286 0x127c24583070959 0x152e26084f68a93 0x62e0c58181025d) (w 0x9422abc0910a09 0x2ba2acc29b053a 0x994168455b80ea 0x17de1a983868abb))) (q (q (w 0x17ee251837f0a95 0x962341c4a30a95 0x11940e8469b86ea 0x1aae26284de8d53) (w 0xdfc356c21d0d05 0x17de19485f68d5f 0x137a358c0f10781 0x1a4284427384e6)) (q (w 0x1ad607781d28d67 0xe2a35bc21d0459 0x2542ab46b9853a 0x84c09385288aaf) (w 0x1352294c1e1024f 0x13f20fac1f50976 0x28400446bb8946 0x54c27746bd813e)))) (q (q (q (w 0x118c1e046bf82a2 0x1b0e09a84d68d83 0x16ea362c0cb0d6d 0x1f405746c7884e) (w 0xdfc2e046c9807e 0x1b3621384568d97 0x1b3e29f80690a09 0x137a368c1cd0219)) (q (w 0x1b4e24981c708fe 0xb8236ac42709f1 0x9f427646d7857a 0x192a13ec3590712) (w 0x44086464b807a 0x4de09b86c28db3 0x1762082c10503a5 0x13ba2e0c5c10d96))) (q (q (w 0x9842e144bf897e 0x11ec27e45d984ba 0x1b6e15e83028d87 0x1a4236ec217085d) (w 0x1a460c68183042e 0x137236fc21d09f1 0xd4c28d46e1898a 0xd4c29f451b86b2)) (q (w 0xdfc2cf46e386b2 0xaf418382dc8dcb 0x1ba61bf85908dcf 0x1a0432f816f0c65) (w 0x4ba340c0cb0ca2 0x712375c18d0306 0x8f418146ed88fe 0x1582378c08f0ddf))))) (q (q (q (q (w 0x21c00446818d02 0xf340b680fe8de7 0xd3c1c446f587a6 0x1be60b7843a8def) (w 0x177a37dc6830c22 0xb14004427384e6 0x10141a585d2858b 0x1bf624d84a8880b)) (q (w 0xff411a85330aa1 0x16400b80568a67 0xf3417883ce8aa3 0x932178c49b09ce) (w 0xf161e286ff851a 0x15c02c8017008d 0x6c13a8046802f 0x6e02a80590282))) (q (q (w 0x1a42023c34705b5 0x1a220a0c4a1084e 0xa2c1264275805a 0x85c11542db85fa) (w 0x3941d546898d4a 0xe9c17047018806 0xf3403283ce8e07 0x1c161d083aa80cb)) (q (w 0x1c1e1f283a10a19 0x1bca384c2bd05fd 0x5d422246f38112 0xf941d080648e17) (w 0x174434b4065893a 0x152a2e8c48907fe 0x121c34b470d8936 0x32c0c582268e1f)))) (q (q (q (w 0x1c4e1a384e08e23 0xc6618b83190599 0x122438ac3a10909 0xb6401082dc8e2f) (w 0x74a38dc48b0e33 0x31c1c5471d81e2 0x1c8603b80a88e3f 0x123c26f4723818e)) (q (w 0xe62393c1ef0e4b 0x109c2794729819e 0xda41cb472b8942 0xffc24784da872f) (w 0x1cbe1b784f88e5b 0xe0427c4731885a 0x137239ac42d0e67 0x103424784c10412))) (q (q (w 0x1ce624886988e6f 0xbfa39dc2a70739 0xbf217fc2fd0516 0x138239ec49f060e) (w 0x1d061a4873f8816 0x1a623a1c0c70765 0xb7a34cc4870616 0x1a5a16fc2dd04da)) (q (w 0xfa425446978912 0xf9425443e9893a 0xbe401a82fc8e8b 0x28412282fa8e8f) (w 0xaf418387468e93 0x284181474b893e 0x127c18484a88e9b 0x127424487448e9f)))))) (q (q (q (q (q (w 0x6e60dc83aa8e8b 0x1d4600180070115 0x11c23b83a50951 0x13da023c69905c6) (w 0x742171c4f30df2 0x91418144a98132 0x11cc23e8746848b 0x1be620b86a08d33)) (q (w 0x1b823a9c19108b1 0x123c34346e187fe 0x1d5623e84da8d0f 0x104a3abc19902d5) (w 0x127438b47598292 0x1d6e26086868e2f 0x11423aec28908a1 0x93417c44318862))) (q (q (w 0xb0c1bb82fc8ebf 0x1d8e16182fc8ec3 0xb623b2c4870955 0xeba3b3c3470922) (w 0x173c0e9476985ae 0xbf412482c48b9f 0x702162c4a505f6 0x17823b5c0e10346)) (q (w 0x12841e645e182f6 0x109c25083d48edb 0x83c10885ea8edf 0x175e18585d68ee3) (w 0x5143b9c02301d1 0x136c23d83ab0a1a 0x1ada3bac3ff0bce 0x33c29d4777819e)))) (q (q (q (w 0x18e619786388ef3 0x136c0a481e3025d 0x103c1d8414989be 0x103e09d84d683c7) (w 0x5c60b882950875 0x103e0fc840f0355 0x193221dc5dd05d5 0xd3c27c45dd8942)) (q (w 0x9bc11d477b882a 0x1dfe23e83028efb 0xd5c276478189fa 0x128427b4783896e) (w 0x125c0ff876a8f0b 0x85c33b476b83ae 0x19de34486a50c66 0x1a261e7828d0495))) (q (q (w 0x1ae23c3c0990b9d 0xa1c1cf432d865a 0x8e011823a850f 0x1b9a1cfc4b509ed) (w 0xaf439e46e78916 0x1b160c986c48e7b 0x1b823c4c49b09ed 0x12342f946e1891e)) (q (w 0x9ce26082728be7 0x1dd237dc4a30df5 0x11d41ea47758912 0x126c34b43d187a2) (w 0x1dd61f7877487ab 0x1aca2ecc3390bb1 0x11f438146b380ea 0x1b4e26f84e10da6))))) (q (q (q (q (w 0x1d92381c6850ad9 0x9bc270476587ea 0x1e3607885ce8f17 0xeac3c7c26d0045) (w 0x1e461ff85d10752 0x24e15d809305d9 0xefa187c30f0731 0x54c0a886158c2a)) (q (w 0x1e4e04c80aa82a7 0x74a3c2c4c10f09 0xb2a3cac09b0342 0x36a19cc3390792) (w 0x10d427e41338266 0x1e5e150858a8793 0xc0a143c2870731 0xbea3ccc4a306d6))) (q (q (w 0xbea3cdc033006e 0x13b2015c02b005e 0x13ba017c4bd06b6 0x97c1c344bd8b9a) (w 0xc242ed45cd8712 0x74c23183be8bb7 0x1e2a3cfc0f10f3b 0x17b4326478b84da)) (q (w 0xb1412682fa8c9b 0x13b413d84428f43 0xd4429f47a38836 0x664254435586aa) (w 0x1e9601183aa8953 0xf3a3d3c32f0599 0xdc1e647a987c6 0x9243a647ab879e)))) (q (q (q (w 0x66407881ce8493 0x18c606486308e9b 0x18ba3d6c3fb0bd5 0x1ec604c87af81e2) (w 0xf423d9c4eb03a9 0x10408743d1847a 0xeac3b983a88083 0x26e04d82ea8ee7)) (q (w 0x82a30bc0310c2d 0x1aa40d9420b84f6 0xc2412546a98132 0x124415e87188f6b) (w 0xcac26847b7868e 0x1b040e7432b8972 0x11e40e046c181e2 0x12dc26947b988d2))) (q (q (w 0x1ef615882cc8f77 0x14723dfc0310499 0x7c07447c18aae 0x1f0e0f781ac803f) (w 0x15323e2c09101b1 0x155c05447c78a06 0x77e0d481de8f93 0x147628e80ef0a09)) (q (w 0x134225fc20f097d 0x17aa3e5c4b9062e 0x34c2834135826a 0x1f3e19b86488f9b) (w 0x26401480270c9d 0xa628c8516804f 0xfe4268825f0885 0xa601480f684bf)))))))) (q (q (q (q (q (q (q (w 0x105c332845b077d 0x116e19784d481ef 0x145e141827b088d 0x19e2332c0150221) (w 0xf405547d18502 0x1e1610e87848fa7 0x4360868133021d 0x2ac13f800f0c31)) (q (w 0x98c238831905da 0x26415982cd059e 0x81c118413380f2 0xb3e007866484c7) (w 0x442238c00b0db1 0x362088c00b0022 0xec230cc19901aa 0xe843b64665881a))) (q (q (w 0x178a36cc3e3084e 0x21604287d581ae 0x6c23ebc45f09a1 0x1ea23ecc0d503ee) (w 0x1ea625083a1084e 0xea23edc47b0751 0x103407447dd87c6 0x90607882408fbf)) (q (w 0x1054231861309f1 0x1f8607886750782 0x15f23eec3a10fb9 0x119a3c2c5810f0a) (w 0x81410b41cb8396 0x98c3b585e088cf 0x128411083c884c7 0x5fc0c4812e8793)))) (q (q (q (w 0x5160a284e08fc7 0x179a3f2c05b0011 0x1f424047e7864a 0x107427747e980da) (w 0x1fae152839a883b 0xfc41ff848f0fb5 0x1a241e947db8e5a 0xfb417a468987da)) (q (w 0xfb606f82f285eb 0x1faa3f6c42b079d 0xfd425847eb86e2 0xeac010877c8fdf) (w 0x11cc2554021875e 0x1eb2246c48d0be6 0x9d434445f387f2 0x46408b80588efb))) (q (q (w 0x10cc2508610822f 0x4bc26687ec8233 0x9623d6c47b098a 0x13f23f8c3410692) (w 0x12ba0b8c0bf02e2 0x55429444af87e6 0x1f1e3e383fc89fb 0x18923f9c1ef0b89)) (q (w 0x1274344462587e6 0x1fd63f984de8d13 0x50a30cc0d70c31 0xa141cd416382c6) (w 0x1cdc10b428b8516 0x13d4148854a8fef 0x32432247f98982 0x191610a822c8193))))) (q (q (q (q (w 0x9620cec7d90339 0x121c3c8431b8636 0xea43ef83ae8f23 0x1b8437547df891e) (w 0x1fee351856c8dc3 0x1fdc34e84350bb9 0x1ff607880f68bbb 0x1a7204bc0970339)) (q (w 0x3020cec4510856 0x101c09747ff811e 0x200600180e8880f 0x14341d5878b0045) (w 0xffc243868708f6 0xf8c382402387de 0x1e2e30c81aa8e0b 0xc3efc23b0fbd))) (q (q (w 0x10340a282f29007 0x6ae06a81aa828b 0x18e031831f058d 0x176a18fc48704e5) (w 0xc143db45db893e 0x12360ec848c8f6f 0x98a347c3db0d1d 0xfbc3c8426383ae)) (q (w 0x54e07a81528f23 0x11dc16c83a50961 0x11cc1a384db0616 0x1e4223bc4870cce) (w 0x101a333c70f08ea 0x101e26f84e1098a 0xbc20d7c0d7035d 0xbc61d083e50866)))) (q (q (q (w 0x1c3e1ed83df0ae5 0x4ba133c2670475 0x80e24982030d56 0x1aae2c583db0b11) (w 0x1e461a1834b04b1 0x1e161a783570f09 0x50a402c5dd0ba9 0x1c4a0a1c22d0302)) (q (w 0x13405f4181881a 0xec2404c371100f 0x202e248840b046e 0x30c0658565015d) (w 0xd1c24881428acb 0x8ac0b18230901b 0xbd60ee82f482c7 0x203e1d080e30c55))) (q (q (w 0x7de0f881f70a41 0x12f420a83d10d51 0xf4604c86290132 0x9c09c81e10051) (w 0x74c3c985ff02aa 0x2640cc85e30952 0x6642f181050053 0xed43c985770132)) (q (w 0x55611b8258820b 0x1cb2082c0770209 0x4142bb46298986 0xd6c15c82ea9023) (w 0x26e15d809a86b7 0x204e10880ed0c1d 0x1ad2024c04900a9 0x2042844055813a)))))) (q (q (q (q (q (w 0x1c1204ec1f700de 0xfbc37e41f7891e 0x20563fb87f88d6b 0x31c40bc0770765) (w 0x17542f684f89033 0x124412c879106f2 0x17b610e8735080a 0x1dc0548077012d)) (q (w 0x1a740a780c7012f 0x2643ce481b83de 0x15cc387881d81e2 0x16dc39b812f0ed6) (w 0x13e425084150872 0xd2c12c83810ff2 0x17b42bf853d0686 0x17b62c885b7843a))) (q (q (w 0x193610482170c99 0x1d6a39bc2bf0909 0x102c12c464d8c9a 0x143616a850c8eb7) (w 0x1cb43ed84c302a9 0xb5431481548ed7 0xffc03287070852 0xb82314c49107d2)) (q (w 0x1caa00fc3b1003e 0x1a7420342e186ca 0x1cd610e8734880f 0x4ba3edc7910ed5) (w 0x13141f687e30862 0x10c61f883ff08f6 0x1daa3f1c21b0e5d 0x1dae1a3872d0862)))) (q (q (q (w 0x17fa399c4150e65 0x175440fc1ef00ee 0x14f42bb8491068e 0x10e43f14821868e) (w 0x2f402f80b08fc7 0x91c1eb405f817e 0x702058c43701fa 0x75c2fa80e108fe)) (q (w 0x16c04540fd840e 0x1dd423d81b88117 0xffc39685d10bce 0x11f43b341b987de) (w 0x174623985d6848f 0xc2c1a38491008d 0x137c1d28246808f 0x91e1a384910e26))) (q (q (w 0x5543ad87550ecd 0x17421d2c3470922 0xd1c24884df048e 0xf742c442478616) (w 0x4622e8c56d0b16 0x8343bd411986de 0x17b621f85ec8baf 0x6160948185002d)) (q (w 0x16da19ac3350715 0xc943244755887e 0x20643aa85808ecf 0x1d540d485ec8eab) (w 0x26c107878a8bdb 0x179c0f7819900aa 0xd5c39684b509e2 0x81c2bb409b8bda))))) (q (q (q (q (w 0x26e04d85e709e3 0x51e02b8147002d 0x17b41ab87670135 0x82410387728137) (w 0xffc39685e708f6 0x19261ab86488bdb 0x26e2c3809b0ad9 0x192c05480750d9d)) (q (w 0x10e427c47558132 0x85e104869d042e 0xb7221cc0c30d6d 0x15fa188c4910622) (w 0x15fe04d82071032 0x25e34e814f012d 0x1d520a3c0cb028d 0xa6c2e683870652))) (q (q (w 0x264175414f8712 0x206c2c042b98572 0x105436f4581840e 0x1562221c3e10886) (w 0x154040806f0902 0x51a02ac1990bfe 0x154221406f8316 0x1561a7835103de)) (q (w 0x105433a82e90f39 0x1e143fb80f109f2 0x81c1a783e100aa 0x53c2c085d307ee) (w 0x96202ac56d0afe 0x2061c3834f042e 0x15ac100804d00dd 0xa64150808104b2)))) (q (q (q (w 0xc941a1834b0716 0x156063857f00aa 0x8b2037c34304b1 0x13e406584150e16) (w 0xe1c150834f0abe 0x1ccc22240818716 0x1c3c040843902ea 0x1e443fc84a10ae2)) (q (w 0x177c2ea83f7064a 0x12442b985750fee 0x3c4047879c8103 0x53e40c85b6828f) (w 0x8b4065881d0acd 0x128420a844502ea 0xd3c10e854b09f2 0xc942ef83f7070e))) (q (q (w 0xf8424884c109be 0x26c02a8081029e 0x25a02ac591018e 0x81c2b6857703de) (w 0x19c1d94081818e 0xc9426f847d0622 0x129c24882e5070e 0x31c040805506ae)) (q (w 0x20624886d280ab 0x1e7a02ac0550b0d 0xa7419a4097882e 0x53e01f855a8137) (w 0x1520c2c04b0309 0xca42ac42178706 0x1b3a150c389070e 0x173417782790652))))))) (q (q (q (q (q (q (w 0xcd213cc389070e 0x10c13c8355053e 0x1a428280010a1e 0x2a405680270016) (w 0x85c06380990206 0x118417383bc8087 0xa603b8028842f 0x9e62e783b705dd)) (q (w 0x33c00f87eb02a9 0x130c23d87130412 0x12441ff84db08fa 0x1c4c1038055068e) (w 0x15da00fc05507fe 0xa7e2b685890f62 0x1a4c10680d11019 0x164420b868f09de))) (q (q (w 0x12d429e858b0ada 0x17d4103871307ee 0x7c02a829f068e 0x3341cd401f8b12) (w 0x12f427481ca80ab 0x194c0e683c28397 0x1d4c3ae87da839b 0xb9e0218586853f)) (q (w 0x162a174c8210b21 0x85c0e543118ed6 0x105c0e6843b0772 0x66425481d30622) (w 0x72e17382e90132 0x1aa432984eb05dd 0x3f42bb41cd8132 0xb9c1a384910396)))) (q (q (q (w 0xb9c3b586ab003e 0x40c01441cb803e 0xd1c24880fd0afa 0x7c02181cb0b5a) (w 0xec2014c811003f 0x2c410140438472 0x102c206800904b2 0x11cc26180870112)) (q (w 0x81c2fa808109c2 0xd1c00f83a10052 0x39c021401f85ce 0x10e0b3811e8053) (w 0x20615e830505f1 0xf32058c4290d3d 0x934181411f87ca 0x72e0aa82d882cf))) (q (q (w 0xff2101c0ed0a39 0xdc07f421784ca 0x1baa173c3cf079a 0x19ec34a82e983fe) (w 0x1cb415742ef8d4a 0xe54261825504ae 0xabe1a08399019a 0x17fa188c4c30e49)) (q (w 0x124403b84df03de 0xd0426185930af6 0xd04253830e8653 0x17d40678329003e) (w 0x17fa187c3410986 0x1dc2fa85790e4e 0xc3c18285f50af2 0xc3e15783410986))))) (q (q (q (q (w 0x17a2104c20909c1 0xc3a194c5a70266 0xa3422a430f86ce 0x2bc337856c866b) (w 0xe26142825886a3 0xaba1dbc3690e75 0x7f429442af86c6 0x10cc121876c8773)) (q (w 0x2b400580a8877b 0x128c1b5854a8853 0x16606880588873 0x47e24e83a1023d) (w 0x110e095812d0329 0x12a636c80370f51 0x9640aa834505b1 0x7e40d544bd892a))) (q (q (w 0x7e61f587ac8357 0x11b6073846d0c55 0xb34012800f0a85 0x136e05480af05a2) (w 0x120e23c848305f1 0x1652274c3e5075d 0x7da275c133003e 0x12cc1af41f787fe)) (q (w 0xa3c14a878086bf 0xb32259c0bf0946 0x1ce039850f856e 0x13e423e842d02cd) (w 0xb320b3c4a309ee 0xdac272451d88ba 0x156e067867c8a97 0x14722afc2690731)))) (q (q (q (w 0xcfc1cc456780f2 0xa2e145824a8ad7 0x15c624f830905f1 0x15ce036807d0a11) (w 0xf4c1e6816d0879 0x15d61ee87fc87a7 0x8aa2bcc36b0ae1 0x4fe27c822f027e)) (q (w 0x1cda2bec3630e8d 0x106c33c457f898e 0x7f426945178a2e 0x2c22c0c5230be6) (w 0xd141c440b18486 0x16de1cc839d067e 0x19aa1b0c3610709 0x11ba2e6c4a50486))) (q (q (w 0xfec26b446f841a 0x9ec15145d383fa 0x1d8a151c38b070e 0xe8427445d586c6) (w 0xddc0aa44e98912 0xb0404382dc86ef 0x81c3ac42c18932 0xcbc2ec838a8bd3)) (q (w 0x9a613482588ca7 0x19ae11182890739 0x2233dc3570f19 0x1af4162468f813e) (w 0x1a561548258858b 0xe741cc828504d1 0x131c2b884ad0446 0x13e427985cb08d6)))))) (q (q (q (q (q (w 0xf142bc422386d6 0xdac184847d0d32 0xb8c33584f684d3 0x122437e85fd04d2) (w 0x1ad41b58309093e 0x127c11184890e8a 0x9a614787be8447 0x102147c19f0405)) (q (w 0xdf41bb404182f2 0xf3c01b828a82f3 0x12741f283a1023e 0x60c34e86e0806f) (w 0x2c625280b0823f 0x60e0aa84010fb9 0x15f416e87190fc9 0x173425e833f0baa))) (q (q (w 0xa2e2528495057a 0xdde36c84a90495 0x119415b820303a5 0xa142e585c6873b) (w 0xaf417c43c58512 0x2052256c49f060e 0x128c30845798946 0x2c22e3c42d06f6)) (q (w 0x150c16540b187c6 0x128c36e454380fa 0x1d2c3f2873c8bab 0xd161a282588bfb) (w 0xb8a335c4950dad 0x5bc30842e3898e 0x52626084f70292 0xc1c38d85fd0dcd)))) (q (q (q (w 0x12440a445fd857a 0x91605082448d3b 0x10f234fc33f0689 0xf9c1f6416f82de) (w 0x9c411d43ed8742 0x342f1401d803a 0x15ea138c61f00f6 0x125c380457b80ee)) (q (w 0x1876161861c8c3f 0x78e24b80e503c5 0x15fe219857f04b1 0x19922b3c33b0acd) (w 0xea2332c49701ca 0x5ac2c743a982aa 0x1fec2c6416b8b06 0xea624a83a88d6b))) (q (q (w 0x169e2cd81330b4d 0x17a1dbc0d1076d 0x17e221819502ca 0x7da0b2c4110411) (w 0x6561ff87dd0f1e 0x152a104c4950e29 0x150c16844118946 0x7240ae86788887)) (q (w 0xca624383288a87 0x203a17ac48705e9 0x7642f7454b87ce 0x17c624c85f08bdf) (w 0xa2066c0cd1011 0x2242364029892e 0xb0e161857c88db 0x3f21e2c37b0789))))) (q (q (q (q (w 0x12240dc40fd8926 0xe061c084b28373 0x25a0fcc47303f1 0x584173409787ba) (w 0xb82229c453079e 0xfdc3dd42e1898e 0x5841e744b383de 0x586250847b0c4e)) (q (w 0x94612884b70b01 0xc5e25c831709a9 0x12e6251836b0e8d 0x39c070826708a5) (w 0x1f7438283a1094a 0x1d3a133c49707c6 0x19a42c4445387de 0x6cc07580f1047a))) (q (q (w 0x2640cc82b303a6 0xfc03e80aa8367 0xdb42af867c80fb 0x4cc00f85968567) (w 0xc6618c835e8abf 0x11cc12986990ebd 0x9fc3e8435f88fa 0x2cc05a86048afb)) (q (w 0xf641ff829e816b 0xa7e35587030322 0x189a2b5c3670ad5 0x7643384581886a) (w 0x172607885c88c0b 0xeec21d462787be 0x73604c81cd06ae 0x19ea125c24b0de9)))) (q (q (q (w 0xde427b43bb8132 0x2742f14379898e 0xd54150409d8c12 0x1bb21aac5050902) (w 0xcc42ce443b88d6 0x150e1ab85428903 0x1212229c48908a5 0x1c12031c06300c2)) (q (w 0xcdc38f4609892a 0x19f600e814c8cf7 0xccc1c2826109a1 0x74c37883c08d6f) (w 0xf0623282b108c2 0x173a1bbc73506ed 0x17ca0e6c279039a 0x52c13b427986a6))) (q (q (w 0x40601681008297 0x1e1a13bc25705c5 0x8ba171c0990f66 0x15da115c22b05d2) (w 0x1d342d142e98c66 0x1c4c1168195041a 0x123c1ff811f0bce 0x179a1a9c56f103e)) (q (w 0x10c43434461903e 0x11841a0834904b2 0x17fa1a9c353103e 0x7bc31985770af6) (w 0xd941b782588863 0xe841f1861e86df 0x128426384f688c3 0x1a343b481be8af7))))))))) (q (q (q (q (q (q (q (q (w 0x79c09745cf8932 0x17ac20e84ca83cf 0xa0e0e484ef0506 0x1a5a147c1a1051d) (w 0x4cc2ce441d893e 0x85411545eb8b52 0x15dc2c581d90d4a 0x9de1ba82768457)) (q (w 0x8aa10bc21705a1 0x20642c245f38cb6 0x187e0ee8765093e 0x114422c828904b1) (w 0x47c1ff83430696 0x6cc2c183ef0bda 0x1fcc01141b38ada 0x6cc2c284fb0b06))) (q (q (w 0x6ce2ab86e28047 0x163c30f83ef0045 0x162c11584890be6 0x114609985848513) (w 0x160a22cc1dd0fdd 0xc2c18484fb88a2 0xfa438e85888aaf 0x26409985830916)) (q (w 0x155c22c856d0332 0x8ac2c582890b0e 0x8ac22985848457 0x8ae14485870b16) (w 0x1cb433383ff0a19 0x11d40cc86590b1e 0xfd4258862508e6 0x33c186428983ba)))) (q (q (q (w 0xfbc243802287d3 0x8e32d858f0512 0x81e10387e70ca9 0x30c10387cf0b1d) (w 0x81e185858706ae 0xfa2144c1d90a15 0x81e1728289040e 0x8ac10383d50b21)) (q (w 0x81e011857703b2 0x81c0ec841d0b09 0x57a011c0230aee 0x55c21080f502a6) (w 0x99429940f58422 0xb4400a853282a7 0x82a0abc5e30c42 0xad4007825d012a))) (q (q (w 0x2a41c580af056e 0x1e4306863f0c8e 0xa8a0afc0c70662 0xcdc30542078ca6) (w 0x2e20fdc65903f6 0x167a05cc0bb0526 0x16205dc5ab0266 0x7ec2c741938326)) (q (w 0x8ae2af85a28417 0x1ed212ec4eb0b41 0x69c30e4289800e 0x7e40ca872c8527) (w 0x6540dc41f987da 0xd942bd41b98912 0xade4088584856b 0x1f7c12c80050525))))) (q (q (q (q (w 0x1bd412988028527 0xd961d08673087a 0x71a1eac5ef0aed 0xb621f4c1a5010e) (w 0xb6624582bd060e 0x1c32162c37f0589 0x121c1ba861d03d2 0x4bc02183ce87db)) (q (w 0xa3c0ea4043899a 0x10f4173428f83a2 0xfd6219872e87df 0x107633084670cbd) (w 0x1274178843706c9 0xf1c27442f187ca 0x8240da84e286cb 0x6d62618343057e))) (q (q (w 0xd961f283a106c9 0xf1e219837b0c21 0x15a2210c6050aed 0xfec3eb44338f2e) (w 0x1f220e8c1d1051e 0xa3e32586c90fd2 0x137a221c4ff0885 0x1304243831f0636)) (q (w 0x74c10687fe8637 0xdba18fc1990c1e 0x121c18081490816 0x79414481a686df) (w 0x1cb426f871707a6 0xa4412c84c3063a 0xe84243838f006e 0x6a4186836f07ca)))) (q (q (q (w 0x302144c49d0842 0xd43d5803102de 0x1cb403183d30f6a 0xe8424382590986) (w 0x6a4186836f07ca 0xc6144849d0842 0x4142c984870fe9 0xda01ac4210352)) (q (w 0x13140978437019e 0xe840a28031006a 0x1512018c30d07ca 0x1c1c270823303de) (w 0x164c03f80310816 0xc621081a9020a 0xf941d087a50e0d 0x4143e68592806b))) (q (q (w 0x2e201bc4210352 0x28c38b81a703d2 0x8ec0028003058e 0x1364031803709d2) (w 0xd241c987f1006a 0x127418680310682 0xe8421081a9090e 0x44c40080fe800b)) (q (w 0x10dc33880318cd2 0x13a412c840d051a 0xb541a1834b0e0e 0x1418585a100ca) (w 0xd621081a9020a 0x6a414684370061 0x152c12540318842 0x15fa001c3a10006)))))) (q (q (q (q (q (w 0x52418d840b03ca 0x1274097843d0602 0xf941d08145090e 0xafc2618208806f) (w 0x18c3ad83a880c7 0x1c01b812d034e 0xc07481130d12 0x127433881450062)) (q (w 0xf941d084210352 0xc2c2d0862900ca 0x10840d48105000a 0x7b418f4003806a) (w 0x10dc334812f01d6 0x1274148828d052a 0xc2c2d08065090e 0xbcc21081a9020a))) (q (q (w 0x13a416983a107ca 0x137a018c0050006 0x92c00381a70402 0x10840d48487093a) (w 0x10f201bc3e50742 0x28e09681e50636 0x28c266877d0085 0x18c0308323006e)) (q (w 0xb4c01882590986 0xc1b284e905e6 0x16840328629006a 0xe841f280050616) (w 0x6a40828487093a 0x7e40dc40038842 0x160018307090e 0x9b4094830107dd)))) (q (q (q (w 0xa4c20587070ee6 0x10840d4849d05ea 0xe840018307090e 0x962018c00507ca) (w 0xb9c205843d07da 0x10840d4849d0ee6 0x4ac1f283a1090e 0x1401882f5025a)) (q (w 0xbd417840318006 0x12741848623079a 0xc18383e50742 0x1401884210352) (w 0x163c888048007 0x164a001c0030e89 0x196c21040318b8a 0xd4001858e806b))) (q (q (w 0xd6075876e8007 0x161a01bc06b0151 0x76c2bb4043818e 0x11dc2ed84fa80c3) (w 0x19624f866c80c7 0x15da011c43f0045 0x16dc256406b83b2 0x5e42fe40a38612)) (q (w 0x30611c83ca8173 0x97c1ae821104a1 0xbc33c86a1097e 0x1fc26d402f896e) (w 0x44e1bf86dc81d3 0xe1a095c1a50aed 0x11ac353412d864e 0x5be24a8182828b))))) (q (q (q (q (w 0x15da0c1c73f04b1 0x7042bb40dd81ba 0x69e0e28576834b 0x15da0dcc1c30aed) (w 0x8142bb41c183fe 0x7160e385768387 0x15da0dfc1bf0aed 0x21c2bb41c7892e)) (q (w 0x6ee0dd8576810f 0x15da044c0890aed 0x124c2bb41bd837a 0x76e24c857683b3) (w 0x15da0ebc1d70aed 0x68c2bb41b7836e 0x38607085768347 0x15da072c0e50aed))) (q (q (w 0x19042bb40e781ce 0x7a6346857683cb 0x15da0fcc53d0aed 0x19dc2bb41ff8d02) (w 0x8162fa85768403 0x15da11dc6f30aed 0x98c2bb424b8f72 0x98e246857684a3)) (q (w 0x41207ec0fd0aed 0xa42bb41058352 0xa2623685768053 0x22a148c2ef0aed) (w 0xb042bb408b8352 0xa562f485768527 0x15da15fc5f10aed 0x6a43a841e383c6)))) (q (q (q (w 0xb1e33285768583 0x15da133c2670aed 0x173c2bb42d38876 0xb9e1f4857685ab) (w 0x15da0d4c1a9056d 0x10742bb42b788c2 0x6d60da857685df 0x36007800d0c79)) (q (w 0xbc62cd80030b2d 0x1dda179c10303bd 0x63409482f305d2 0xbd61b584a30dba) (w 0x1b42186c0950fa5 0x1f603e803f002a 0x8bc11882190861 0x8662d28191019e))) (q (q (w 0xd4c117c6590b51 0x8640eb81990b4a 0x2b210cc0cf0ade 0x1e4401840b5816a) (w 0x177c3fc830103de 0x74c40987c08063 0xc6c27b42318332 0x179426087f70ff2)) (q (w 0x1f5403543018b56 0x8c218dc1dd0ade 0xc2d180f103e2 0x15bc03583010fb2) (w 0xc2180c31b03ba 0x1fe41bc82590816 0x129c194806b043a 0x1f0a018c5ab0bca))))))) (q (q (q (q (q (q (w 0x7bc180431b80ee 0x83c30c80770362 0x25404880310c1e 0x3c4035819903a6) (w 0xc2d181dd0ade 0xc60358199045e 0x8c203dc07b035d 0x35c06a860f041e)) (q (w 0x78435f813481ab 0x1eec3d184450f96 0x12dc12f86790d42 0x13240d1848481af) (w 0xaf424a81ca826b 0x128c36d41af860a 0x16c3a380088363 0x128c15e87b70e72))) (q (q (w 0x16e182841106d6 0x8be07882e30f39 0x1752118c33d0c35 0xb8e2cf85990dca) (w 0x128c263837509e5 0x11a423c81a68603 0x18842ae8156863b 0x65e0cb81a682af)) (q (w 0x111c0ac815d0c1d 0xec20acc3e102ee 0x33c148431f81ca 0x2641ef822e8523) (w 0xc8e23a86c2845f 0x6a193c3a30389 0x108a00cc04d0032 0x126c0a4401b8572)))) (q (q (q (w 0x15615580548573 0xc2403282c30499 0xd7c1c44065893e 0x93623e82f9072a) (w 0x196001825700c9 0x183a12bc0e70389 0x1372079c21101e6 0x76420680e5028a)) (q (w 0x15820a2c4f1042a 0xa1a194c351018a 0x1632143c347019e 0x161219ec2870616) (w 0xc1419e834b803e 0x4cc2c14287850e 0xa1c2d380630062 0xc943de85708063))) (q (q (w 0x33c2ad8399050a 0x18e03f830906d2 0x43a06ac0d50a0d 0x15b433780f10d26) (w 0x114c0ee83b70ba2 0xeb219ec3b50612 0x154400e81150296 0x63c02b8059022e)) (q (w 0x163202bc2a7009a 0x176c2c64059867a 0x168a018c03100b2 0x1634099800300c6) (w 0xc6143803105e2 0x33c328805703bd 0x7bc25380c50ac2 0x160c03f8199035a))))) (q (q (q (q (w 0x1f12018c031050e 0x2bc3908025001a 0x1abc2c881f10062 0x6640d685e30272) (w 0xa1c2c1807f08a2 0x17840b28644801b 0xc3c26281df04b2 0x33c18d84df02c6)) (q (w 0xb240068199094e 0xe92018c491068e 0xc4006858d0616 0xc42c6405784aa) (w 0xc2c112856a8063 0x130c26f803108ee 0xd1c006805704b2 0xd0418840318922))) (q (q (w 0x9c406c405784b2 0x7bc006805680b3 0x17140f787410b8a 0x602006c0310b06) (w 0x1d6a018c00d09e2 0x8b40a1805f06e2 0x1c4c0ec8031042a 0xd1c10284c309e2)) (q (w 0x179c00680cf04a2 0x160c1a3800d09e2 0xda42e6824c8063 0x60a02bc47d08e6) (w 0x81402b800d09e2 0x96202bc2af001a 0x19c12b405f8cfe 0x27c004866f0156)))) (q (q (q (w 0x15b424182fb011e 0x156c3a48251050a 0x340ec84f1019e 0xabc12c83b706d2) (w 0x3f202bc0570692 0x15c00682510726 0x5c027812e80c7 0x19f4163401784a6)) (q (w 0x13140c5801701ca 0x76427884dd08f6 0x17400c808c802f 0x13e03c83288033) (w 0x7ac00c832703d9 0x8b405e82f70316 0x5140268017019a 0xb3411982b1009e))) (q (q (w 0xe341c9832505a2 0x76416480790722 0x15c018800d09e2 0xd241a0825900c6) (w 0xa9c3498448802f 0x33c1b4839b0532 0x102c12c86b50b16 0x138426183f707fe)) (q (w 0x18c2b68017040a 0x3600684f107aa 0x3600684510061 0x140200bc32f0c41) (w 0x120200cc091012a 0x3842b64031866e 0x15e090856c809f 0x42202ec6430865)))))) (q (q (q (q (q (w 0x11fc0dc40118022 0x12bc2b6406388d6 0x2ae09f8788811b 0x96205ec3f30ad9) (w 0x33605883e304d6 0xdec1de847b0e55 0x109c18080cc81c3 0x3f61bb80cd8282)) (q (w 0xf3c11e80eb0c9d 0xd208ac099079a 0x83435481d5047a 0x109c04c81150646) (w 0x6340a640358942 0x45e18b812c822b 0x1932090c1d70ad9 0x76c173412d8946))) (q (q (w 0x50e2518276827f 0x5ba0a2c2ab0325 0x12841e3414d84a6 0x59624382b882c7) (w 0x44a0b7c48f0329 0x7640da41138946 0x7940f380628303 0x15b2031c47f08d6)) (q (w 0x6242b64183830e 0x37606e856c830f 0x15b20bdc17b0ad9 0x6442b64189831e) (w 0x63e1f8856c8317 0x15b20c8c3e70ad9 0x7742b6419387d6 0x5fe0bf856c832b)))) (q (q (q (w 0x15b20bec17d0ad9 0x3ec2b640f981f2 0x37e06f856c81f7 0x15b2071c0e30ad9) (w 0x4742b6406180c2 0x46e08d856c823b 0xda07fc10301fd 0x13c1d740378122)) (q (w 0x5a407f4103838e 0x6d60c7810282d3 0x59a0dcc4950761 0x7520b3c21d0daa) (w 0xa0400d41d78bae 0x150c3c1862d0d6e 0x71200dc4b706ae 0x3fc0c941c583b6))) (q (q (w 0x109c23d83cd07ae 0x143c28441dd8e56 0x48411441df8ae6 0x61c0bf812e83cb) (w 0x100411b83ac82ff 0x13e42c084f6830f 0x7ae00f858283cf 0x1aea0f6c33f04b1)) (q (w 0x1ac420a84630c26 0x1c22102c0f10cea 0x38c315422585b6 0x22a071c1910742) (w 0x9fc11f424d8e32 0x9a405f4251812a 0xaf4112425385f6 0x95605e84aa844b))))) (q (q (q (q (w 0x95e176827f05d5 0x16bc2da80cd0b59 0x1ab4139869a819b 0x9742ee8163091e) (w 0x976357825c84ef 0x44a13fc2850669 0x44e2d9865b0386 0x62c0f2c21d03c9)) (q (w 0x10a43258000850b 0x109411685550186 0x5740d0820d0d22 0x74c0ea84150502) (w 0x3c421f86270f3e 0x1f8423e86ee8003 0x23c1bf821d09ee 0x16b432d82850002))) (q (q (w 0x16cc08984a301fa 0x5763cf85968227 0xb409780dd00ad 0x185c0d8402d81f2) (w 0x8741bc80a10992 0x128c00385c10d96 0x23c3658166800f 0x10b41e2845681bb)) (q (w 0x6740b785e682cf 0x5be08f83e307fe 0x6760c980fb0fd9 0x6860ec84f109b9) (w 0x1624881630009 0x1d7a0b1c0f10c29 0x6c6251836b0972 0x109c366844f02c1)))) (q (q (q (w 0x9b6136839a82c3 0x18ea068c0d105dd 0x96421a812f01be 0x15ec27c846b0992) (w 0x13ca140c3a109ee 0xa3411d87e300c6 0xc1404081b10972 0x18e1b584a3057a)) (q (w 0x8ec16e82df03d9 0xfd415a825883db 0x23c2e58798850b 0x58c0ea823d082a) (w 0xa1e1b580f10fc2 0x962016c02d0239 0x62c366826b054a 0xa3621382e10326))) (q (q (w 0x7741eb80330f31 0x11ec21385cb0942 0x1152019c36b0e56 0x90c12c82a90812) (w 0x15ac02f40338066 0x17e18280cf0566 0x37e06f84030c11 0x11f434c86ff05f1)) (q (w 0x77625184f709f2 0x2fc23e82690f31 0x5c6251836b02e2 0x16ca0a4c7f10291) (w 0x1abc2c742a58d5e 0x8741bf81dc854f 0xabe25383130557 0x7bc26a821d073d)))))))) (q (q (q (q (q (q (q (w 0xace09087788563 0xacc006819902d5 0x70c0f242b3855e 0xad632d859c83cb) (w 0xace2c182b308a1 0xae6099815f0b41 0x55e0cc840f02ad 0x1e9a166c15f0b65)) (q (w 0x96216dc32f08ba 0x15e4247814304e6 0xb7e3ab85b28287 0x26a0a1c4f10285) (w 0x7ec2ce42e7818e 0x5841de869485d7 0xb841b5872b08f6 0xbb60c882b282c3))) (q (q (w 0x201413983750699 0x9ce2ee848f0d5a 0x133c0b542ef8566 0xb7a0b5c199054e) (w 0x5ac15c427784ee 0xc040708258854f 0x1fc00b40e1884e 0xef410e82808573)) (q (w 0x1144250836b0742 0xa0617682b3054e 0x12840ce847b0791 0x9bc14a81be854f) (w 0x71c1d583af0042 0x4841d08191009e 0xa0615982810043 0x109c0c9826b01c1)))) (q (q (q (w 0x3f414040e18316 0x4640a440fd8566 0x4661b584a103b2 0x3f42ca82ef05d5) (w 0x52408285928293 0xad400680fd0566 0x5f40b9410581fa 0x10d407d82210096)) (q (w 0x41401082b281f7 0x5ce13787588293 0x38615980e10291 0xa642ca86f70069) (w 0x804366828d0186 0x164c0c981210316 0xacc082814901c2 0x1dfc27b403581fa))) (q (q (w 0x1f84106808f047a 0x386251874d0f5e 0x3f609986af0b09 0x812082c7570b75) (w 0xbf417d847d047a 0x129c37483130946 0x23c01a83e109ce 0x3f408280350f5e)) (q (w 0xb441fc84fe820b 0x1fc15c807b012a 0x168c19787af00e6 0x4cc0cc81050bd6) (w 0x16f203dc0fd006a 0x1ee07e807b0eae 0x1ee03d825d05bd 0x3f625382f30ef1))))) (q (q (q (q (w 0x1ee228807b006a 0x13f429481770215 0x7cc25d845a820b 0x5f635782cc8293) (w 0xa6c14e80a701d1 0x49c0bb8159021e 0x1cc101860f0c5e 0x5f419781490356)) (q (w 0x2140cc83e109ce 0x162c03d8277006a 0x4cc2c2803501fa 0x29e09a812e80f7) (w 0x9cc166807b0285 0x1b422140e9859a 0xa7426d86c90c96 0xd41c3838b04f6))) (q (q (w 0x1b606380e9065e 0x16b407883c10cc5 0x3a401a83e10946 0xc4c162406d80da) (w 0xe840e383b101ce 0x188416883f70466 0x129c03680790676 0x1b61bf80e900f6)) (q (w 0x5c2074c21d03cd 0x83427c8415028e 0xf842c4836b050e 0xc8207ec03500da) (w 0x71c18f41358346 0xb441fb82330742 0x163c03c833b0c42 0x4641b584a301d2)))) (q (q (q (w 0x1ee03d806d01fa 0x162c03d80cf00d9 0xccc35c406d88a2 0x294288810c80f7) (w 0x160a00cc4710032 0x67c093406d80da 0x163a07ec1d503a6 0x1b40998585025a)) (q (w 0x46613287c6821b 0x4cc2c285fb0599 0x1fc0ab412d841a 0x4440a9407f865e) (w 0xcbc28e863909ae 0xcbc10b8016828f 0x194c01d82a282af 0x55c03880b30a02))) (q (q (w 0x144c28a85370aa6 0x42c08780db0a22 0xee0a3832f09fa 0x1c6167811105a1) (w 0xcbc038807f0075 0x84c0ef852a8077 0x135c09d810b01de 0x48c092832f00e2)) (q (w 0x93c2ec836081df 0x7f4077410b846a 0x4c0a9403b8076 0xcbc16d863909ae) (w 0x2cc029820681df 0x14dc2a98157016e 0x41c06d85130a2a 0x54c1684053865e)))))) (q (q (q (q (q (w 0x1f5a059c32f002e 0xe740e982cb02a6 0x14c08480b3014a 0xcbc27e812702b6) (w 0xec07781e100fe 0x153404181568077 0x3c08440538a06 0x2c008400f802a)) (q (w 0x14c076800f05a2 0xcbc07781e10076 0x14bc28f82128017 0x18e426b8265046a) (w 0x42a007c32f09ce 0x149c29585310a82 0x4f419585c30426 0xb9419784e7001e))) (q (q (w 0x18e2007c123024a 0x170a008c2db0026 0x4409e80170026 0x10fc273800b001e) (w 0x4b4197803500da 0x139c089400b88a2 0x2e0058586801f 0xa3a008c01d0229)) (q (w 0xe6c2a9854f0186 0x1354269832507fa 0x4e154825b087e 0x10240f180e50021) (w 0x63411482f30023 0xd4253801303de 0x131c12c84b508f6 0x128c217873109ee)))) (q (q (q (w 0x1b4099858506d6 0x161421c858f0027 0x56106800b0266 0xd400bc1610d09) (w 0x762c283d900da 0xee251836b085d 0x2c00a813108a2 0x1e02005c06d041a)) (q (w 0x75420a823d011e 0x128c07881630d82 0x5436384f8802b 0x1b41bf80538d06) (w 0x1cc101407f806a 0x1ce197860f0292 0x11ec263801104b1 0xac427c84f7085a))) (q (q (w 0x1cc251806d0baa 0x54066832f00e2 0xd4036843f09ce 0x461bf800b00fe) (w 0x563d484a902d1 0x4cc2c2821d0021 0x135409e84d08023 0x1b42ea858480e3)) (q (w 0x4c42c2837f00ff 0x4a008c1330022 0xdac01d80530262 0x1b401a81330b0a) (w 0x2e008800b043a 0x72008c15f0b0d 0x2e008800b0266 0x4609982af0b09))))) (q (q (q (q (w 0x5240398151024d 0x761978137010a 0xdd41c2860704b1 0x2c415b807f069e) (w 0x44213817507c6 0x139c00e8585065e 0x1b401a800b021a 0xca005c5870266)) (q (w 0x46094842705c2 0x1754098821d0025 0x1b42c2836b021a 0x1752005c00b0266) (w 0x382008c36b0022 0x158a009c4e70dca 0x400c80c90d8a 0x128c17180130386))) (q (q (w 0xf7c036843f09ce 0x7601a80f10016 0x1e1c3cf821d0ef5 0x742c980990067) (w 0xd42cb83df01e2 0x13e200ec00b0b2a 0x1b42138035002a 0x7200ac01d06fe)) (q (w 0x5600a806d06ee 0x70c106818d0451 0x4c14382e305ea 0x1b421f84e7094e) (w 0xd4005859707be 0x1e1c0eb815c8027 0x3c400985930132 0x5401a859707be)))) (q (q (q (w 0x441bb400b8016 0x54036800b0282 0xbf4047846e8017 0x2c15e84a303ba) (w 0x171c037869c8023 0x161a009c4a3080a 0x7637d80158416 0x5600e85790029)) (q (w 0x2c00a83050021 0x32c30181168023 0x158414d85470312 0xcdc04d86310716) (w 0x163c10e80c70f9e 0x18c0a1858b0b0e 0x139c17280110242 0x142c740118016))) (q (q (w 0x7ec00880158016 0x7432d85b2803b 0x760058011000a 0xc1400580e30589) (w 0x76005801d0022 0x89a01ac0390235 0x62406580fb05d2 0x163a01dc21d0242)) (q (w 0x2c00286430cf6 0x161c008801d0076 0x17340f640058b16 0x76c15e83050972) (w 0x2c008801d000a 0x1c06e8722800b 0x1804003c00b09ce 0x4c10e84f7096a))))))) (q (q (q (q (q (q (w 0x3c00284a30016 0x3e00580050026 0x128c0c581e50db9 0x82a007c00f000a) (w 0x1400585870026 0xaac0e182d48023 0x4402786dd0242 0xf6400284a30016)) (q (w 0x37c097400f801e 0x109c25182a7043e 0x3e005800f000a 0x13240bf818f02cd) (w 0xaf40d8842d09e6 0x582008c4a3060a 0x1400780110326 0x15e437d40058016))) (q (q (w 0x302007c65b0b1e 0x540074011892a 0x4c003400f8cb6 0x161c0fd800b001e) (w 0x3e356858e800f 0x9641d081e3014d 0xe04134804b02aa 0xaf42518303017e)) (q (w 0x144c06d401383b6 0x2a40e886b3020a 0xc5408b8013011e 0xa6c02e85470196) (w 0x19ec3e7814f0ba6 0x1ec325821d066e 0x162c351800b09ce 0x1c063800505ca)))) (q (q (q (w 0x1bc43f0400f801e 0xadc34285890002 0x139c00786dd0386 0x1400582bd0946) (w 0x1a8a000c587000e 0x400283d9002e 0x17342e48588800f 0x76c11d82dd0d3e)) (q (w 0x12e4002858f0cb6 0x10440478305057a 0x16c2518081047a 0xdfc003800b0002) (w 0x16198859e8003 0x592003c15f0b05 0xb04112400f86fe 0xc1c373871b0116))) (q (q (w 0x6441d54013857a 0xc9405c82d8802b 0x95200ec031002f 0xc009403b8912) (w 0x93416e4013893e 0x14e0ca84b08097 0x163a018c0310b29 0x160a018c0310676)) (q (w 0x95202dc0170662 0x3c406a405d832a 0xc2d6859500c7 0x121c00b805b00ba) (w 0x654046405b893e 0x16c00b803080bb 0xc940078004802f 0x5c00e83250026))))) (q (q (q (q (w 0x760ca803a800b 0x163c009833b0b29 0x5c00285b5001e 0x922002c58d064a) (w 0x16c41cb400f894a 0x12c16082fb0f42 0xe0c192871905ba 0xcec2cd8305057a)) (q (w 0x1254002800d0b7e 0x342df833b0b36 0xda40d74013800a 0x166c192801786c6) (w 0x4c00685bf0676 0x127c00e4013800a 0xc941848728803b 0x141b680050026))) (q (q (w 0x1b8c1478558800b 0xcb42fb83870716 0x1e440e54013818e 0xc615e82ff0ec2) (w 0x163201dc16d0235 0x19742c7401d803a 0xc1c00985828097 0xc242c340138b16)) (q (w 0x1400e85910026 0xc1c0b540058b1a 0x66432c82a48027 0x1634009800480b7) (w 0x163424f805c800b 0x23c0184013800a 0x127c0cc80f103a6 0x1b600182aa80bb)))) (q (q (q (w 0x121c009800500b9 0x1762c680030b12 0x162402e80630b05 0x1762c680030026) (w 0x17602e86af0b21 0x174036804b0b21 0x5a025c0050b1a 0x28a00bc369068a)) (q (w 0x161c0328017019e 0xc0318588802f 0x12c2c880170b06 0x16c009c58d0026) (w 0x1400982230096 0x25411f40058b1a 0x47408080568027 0x16340118004802f))) (q (q (w 0x106c1ae8678800b 0xe8424a80148097 0x16e0c18412802b 0x161202ec0570756) (w 0x161c0638005102e 0x18e006858e800b 0x732002c65b000a 0xd64276406586ae)) (q (w 0x8ac2dd406d8836 0x1ce007800880df 0x178a03fc14d04b1 0x101a040c5ff0272) (w 0xffc0ce83a90686 0x12940c980b10742 0x6b2041c16f0922 0xa82042c19b03e2)))))) (q (q (q (q (q (w 0x21429185210a36 0x22e03b80c705ce 0x1dc3908025015d 0x2360008590804b) (w 0x9c401b80f301b1 0x31c04580850bc6 0x163a01bc19900ee 0x162401b858b0106)) (q (w 0x20e0068586806f 0x42c880370b1e 0x1ba01bc585000a 0xdc172806f8352) (w 0x1dc0404037800a 0x162a01bc037011f 0x178c06981f70116 0x1dc409800d0b0e))) (q (q (w 0x162400280010b22 0x201a006c08f006e 0x342c7403786fa 0x162006c00500de) (w 0x21404e80810122 0x1dc39180c7004a 0xed414f819901ea 0x1c0008591000a)) (q (w 0x600680050b0a 0x14000813303d5 0x1612000c58f0106 0x2c2cf4005811a) (w 0x632d8000800f 0x4d2005c05f0b05 0x554097800d8002 0xadc058819d036a)))) (q (q (q (w 0x40e384a50742 0xafc13a8008804b 0x40c137875900ba 0xe840c8801501c6) (w 0x48402781c7094a 0x3e401a40598002 0xb1c09780af02f6 0x24050803105ae)) (q (w 0x68c0338089018e 0x7a40d2824b037e 0x20c2788121027e 0x4027858f038e) (w 0xc0a018c58f0696 0x9fc1be82450d1e 0x11cc23d87910052 0x47c27881a10bce))) (q (q (w 0xa600082bd07fe 0xd604b81b30ae9 0xaf411c817900e5 0x10dc14c829680bb) (w 0xe2c121837d00a2 0x1b5c1928791025e 0x14600081c50346 0x32c024837d0559)) (q (w 0x52c2b08039001e 0x22406480af0012 0x6e4163805100ce 0x16241d0880b00ba) (w 0x31c173814f006a 0xe0c15e81c7027e 0x400f800509e2 0x27c01b82588093))))) (q (q (q (q (w 0x8dc1d3805d0302 0x1a3a028c001094a 0x3e1be8037001e 0x6f410484c50e21) (w 0x3c3c8866b036e 0xd42c484a500a2 0x32c06382e7029e 0x39c29682150ac2)) (q (w 0x13c402480d301ca 0xaf400f858b000a 0x20c00080290d46 0x163a007c0310b1e) (w 0x42007c00f0696 0x3c2c640118112 0x3c0358548801f 0x6ec123401f8002))) (q (q (w 0xa6000804708ee 0x161c324832504c5 0x7c2c280bd0002 0xc62c7800f0052) (w 0x161c00183bb0b11 0x7c2c280310052 0x1e4200fc58f001e 0x126c0fc821d0ff2)) (q (w 0x163c00f80010b22 0x4148400f801e 0xdc41b3807e803f 0xbe20b802e8053) (w 0x64400a8173075d 0x13c00784cf038e 0x5ec17440318002 0xac3cd824b0236)))) (q (q (q (w 0x612015c0010e8e 0x19ec02282990196 0x47400b805701f2 0x3c090818b0512) (w 0x4027818f030e 0x16142c38025002f 0x1b413c40258b16 0x84425b858701ae)) (q (w 0x1be420b868b041e 0x1642c44035801e 0xd42c2800f099e 0x17201ac025087e) (w 0xe840188103027e 0xf641ed85850b12 0x9421f804f006a 0x69a012c0050002))) (q (q (w 0x6a01ac12b010e 0x3c2c3809900ca 0x16441bb8016806f 0x9401b82e50b16) (w 0x74c0338196802f 0x47401c80eb0f26 0x71c0c7818b00ae 0x40908099009e)) (q (w 0x5e00b8586806f 0x2b4034802706a9 0x31c173874300ea 0x5c01280278132) (w 0x8ec18e40178b0e 0x42012c00109ca 0x27c00480118002 0xc141b6802b004a)))))))))) (q (q (q (q (w 0x13c0908219057a 0x162a012c001002e 0x1a3a012c025006e 0x33c1b682530056) (w 0x1642c486f9041a 0xaf418280110242 0x13c2678585000a 0xae000843f001e)) (q (w 0x89a017c3db005d 0x40c137820d00b6 0x64400a83d10062 0x33c01785890742) (w 0x10fc02784cf0242 0x56000802b001e 0x86c27a817b0075 0x6fc169831d05d2))) (q (q (w 0xecc05680670072 0x4840688561018a 0x5400080990b22 0x13c00b80250056) (w 0xd200ac58d0002 0x95c12040178002 0x141415d87950126 0x132a012c0990a4a)) (q (w 0x17dc30d807104c2 0x12dc13e83370cf6 0xac00585868057 0x162c2c280050592) (w 0x2c021402b801e 0x162c2c2802b0592 0xae182828a8017 0x1c40fa87710505)))) (q (q (q (w 0x1ec19b85f70c36 0x2c00784b704fa 0x94c2318656805f 0x33c018c20d077e) (w 0x3c437c841706da 0xbc2c383050b12 0xd6007800b07c2 0x14640e985350025)) (q (w 0xefc1fd857d08c6 0x83c10880d70786 0x168c07886f9082e 0xdb4018401387c2) (w 0x162407886f9082e 0x30c0638587060a 0x2c1f08013006a 0x22005c005001e))) (w 0x1a7c25e82930586 0x161c18285cd0022 0x2c15e84a5005e 0x118002))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,2040039),(2,8456708182),(3,116556689252436),(5,1035945020404449321),(6,9076897086833690337467),(7,1745020),(8,64987621689285397310677024),(10,16644743208),(11,1098995419416133779),(12,3837156977054748696597),(13,4686036006255144476759),(14,14429388840),(15,16175079608),(16,1080990918389432360),(17,2040049),(18,1787976883573407748),(19,7584096343),(20,1085494518890619093),(21,127008694264021),(22,574460400068223070638363279400),(25,77072858387118534600998934),(32,508963935249285137),(37,572025879736803407),(39,11073388584),(41,136904768684072),(42,1085491220154384529),(48,136901613223976),(49,1843324),(53,16711622708),(56,68727664771117),(62,3837305611237292580869),(85,9408960995957629452448),(88,132506655056079),(90,572025873629356040),(93,139652339761278),(94,16712015912),(107,4686036006805437251688),(116,1148553160413659308),(123,4685981958661636603942),(126,567478844769222678),(127,95668719894569),(140,4132561602807366795308),(144,12415565864),(153,712789),(162,1085491214986363016),(175,794709),(189,11879702568),(202,16711622696),(224,12685107252),(227,2007092),(228,69827377741886),(241,1017926228882333748),(255,12348456976),(266,1564844),(279,572023680042459177),(280,69827377856589),(296,1468225711097045015),(303,4612235519711716900941),(307,72846562344937013605204020),(310,8302034746649542697120),(322,1148544913673650366),(324,1044952223887433780),(347,132506654711860),(362,70125704383946569150660660),(372,12685000756),(390,2751627271),(396,29017724939481407440912404),(412,563017029335531597),(429,69825095983126),(443,140203907670230),(476,567522276753776686),(490,136904298913844),(544,465521071262535384121633251377),(553,136905372737751),(601,130304812507261),(637,1753300),(639,342311506039324676),(647,50583239294995),(651,4686036006805034360880),(657,224854020571180),(669,140202162454688),(671,217709342736460),(690,1008894833659813908),(691,8389304380),(745,68727060791341),(764,1148554810553598136),(781,69827377856604),(794,563017031214399533),(795,103365838430368),(823,9664012297),(828,69827377872990),(834,126451958226985),(847,123709890928846),(848,69827377872958),(853,131956831363177),(969,5838635016),(974,495453140527923222),(975,495453140527947798),(981,9076870068535266394247),(1006,1099010816069132484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x44063802b0b0d 0x1400a800b0b0a 0x4605a87928017 0x13434f40138132) (w 0xe4337814500aa 0x6c2c380290022 0x3c04c858b0b12 0xfe41184011845e)) (q (w 0xfc012853f0037 0x2641ad8013007a 0x5400780110096 0x3c401940118016) (w 0x16441bb86850b12 0x5404c82e50b16 0x2a009c0110016 0x3f2012c013004e))) (q (q (w 0x106422f83b90c6a 0x3c43cf81d503a6 0x78a013c3e10132 0xdcc14280e9046e) (w 0x161c2c884a1043a 0x9401385890742 0x4c008800f0016 0x2e2c68001002a)) (q (w 0x704174817b0059 0xa24004805305aa 0x13c03080bd002e 0x26000800b038e) (w 0x7fa007c0230015 0x162c1ee806b0082 0x24007800b01e2 0x2c00185890002)))) (q (q (q (w 0x57c005c5830013 0x46000806a801f 0xba2009c001038d 0x41ea40158002) (w 0x8e0008266802f 0x482012c001056d 0x401040278002 0x600080188043)) (q (w 0xf3c3d5863701fd 0xa600785868033 0x7a015c3390631 0x46200fc029004e) (w 0xa2016c2d100e2 0x1194015402f80c6 0x7540e7841f0002 0xf7c25b86a10392))) (q (q (w 0xb430d400181e2 0x83c10880790676 0xb94007800b0002 0x601784b7003e) (w 0x2401184b30031 0x6625283e30742 0x113412c826d0fb9 0x4bc116800d0896)) (q (w 0x85400c842b002a 0x2c4252836d019e 0x42c483a1004a 0x7c01780290026) (w 0x114c2c682e5000a 0x2427d40018052 0x62c58001001b 0xc640f784410a2d))))) (q (q (q (q (w 0x9c06780790ace 0x12dc12f867901ae 0x3c017800b082e 0x10fc35582e50052) (w 0x8400e85890002 0x2e000843f0012 0xc62001c0030b19 0x5635081c90836)) (q (w 0x143c168807d09fd 0xcec00d830d002a 0x3c004858300f2 0x2c1f0802f05ca) (w 0x5c2cd40158002 0x6e00b85b88033 0x3dc3ce82510785 0x174c2918539082e))) (q (q (w 0x13bc108820f05ca 0x105c19d84b701e2 0xbc000800b07ba 0x2401480150032) (w 0x4001801a8003 0x600680150052 0x12001c0070b35 0xc099858d0002)) (q (w 0x1642001c0090002 0xc05e81950bf2 0x1592002c0010026 0x16d4008853b00f2) (w 0x400780090b2a 0xc00b8003000a 0x400480ba800b 0x33c0554001800a)))) (q (w 0x41b98011043a 0x30052 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u14 := (R (R (R Z3949 u36 36) u78 78) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1530 96),(R u114 Z2791 114),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z476 14),(R u37 Z1970 37),(R u121 Z2943 121),(R u14 Z476 14)⟩,⟨(R (R Z988 u81 81) u91 91),Z2221,Z3318,(R (R Z988 u81 81) u91 91)⟩,⟨(R u96 Z1216 96),(R u79 Z2428 79),Z4049,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u79 Z1599 79),Z2824,(R u65 Z70 65)⟩,⟨(R u79 Z556 79),Z2031,(R u121 Z3036 121),(R u79 Z556 79)⟩,⟨Z1041,(R u101 Z2322 101),Z3524,Z1041⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u121 (R u114 Z2516 114) 121),Z4124,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1788 u33 33) u36 36),Z2863,(R u12 Z158 12)⟩,⟨(R u79 Z776 79),(R u121 Z2100 121),(R u121 Z3132 121),(R u79 Z776 79)⟩,⟨(R u85 Z1105 85),Z2358,Z3668,(R u85 Z1105 85)⟩,⟨Z1336,(R (R Z2618 u59 59) u179 179),Z4167,Z1336⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1908 37),(R u57 Z2926 57),(R u65 Z449 65)⟩,⟨(R u114 Z924 114),Z2168,(R Z3208 u128 128),(R u114 Z924 114)⟩,⟨(R u85 Z1156 85),(R Z2408 u15 15),(R (R Z3906 u36 36) u100 100),(R u85 Z1156 85)⟩,⟨(R u21 Z1449 21),Z2665,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1541 96),Z2795,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z505,(R u101 Z1987 101),(R u121 (R u114 Z2974 114) 121),Z505⟩,⟨(R (R Z1010 u28 28) u148 148),Z2255,Z3325,(R (R Z1010 u28 28) u148 148)⟩,⟨Z1221,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4107 u36 36) u100 100),Z1221⟩⟩,⟨⟨(R u1 Z92 1),(R (R u96 Z1654 96) u128 128),Z2838,(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2051,(R Z3099 u128 128),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R u14 Z2333 14),Z3610,(R u85 Z1060 85)⟩,⟨Z1288,(R u114 Z2588 114),Z4131,Z1288⟩⟩,⟨⟨(R u79 Z331 79),Z1811,(R (R Z2885 u64 64) u184 184),(R u79 Z331 79)⟩,⟨(R u12 Z795 12),Z2117,(R u121 Z3144 121),(R u12 Z795 12)⟩,⟨(R u85 Z1111 85),Z2369,Z3755,(R u85 Z1111 85)⟩,⟨Z1340,Z2636,Z1340,Z1340⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u101 Z1933 101),(R u121 Z2930 121),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z930 u81 81),Z2188,Z3227,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2413,Z3914,(R u85 Z1166 85)⟩,⟨(R u85 Z1484 85),Z2678,(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u27 Z1571 27),Z2799,(R u1 Z43 1)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 Z1998 101),(R u121 Z2978 121),(R u27 (R u12 Z515 12) 27)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2274 u76 76) u100 100),Z3488,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u96 Z1226 96),Z2472,(R (R Z4113 u36 36) u100 100),(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u96 Z1658 96) u128 128),Z2842,(R u65 Z127 65)⟩,⟨(R (R Z669 u69 69) u78 78),Z2064,(R Z3103 u128 128),(R (R Z669 u69 69) u78 78)⟩,⟨Z1076,(R u14 Z2342 14),Z3633,Z1076⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u114 Z2592 114),Z4138,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2907 u128 128),(R u79 Z346 79)⟩,⟨(R u96 Z823 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u96 Z823 96)⟩,⟨(R u21 Z1131 21),Z2383,Z3816,(R u21 Z1131 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2643,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u14 Z466 14),(R u101 Z1938 101),(R u121 Z2934 121),(R u14 Z466 14)⟩,⟨(R u27 Z945 27),Z2198,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u27 Z945 27)⟩,⟨(R u85 Z1171 85),(R u79 Z2417 79),Z4027,(R u85 Z1171 85)⟩,⟨(R u14 Z1506 14),(R u114 Z2686 114),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u79 Z1587 79) 96),Z2813,(R u65 Z63 65)⟩,⟨(R u27 (R u12 Z522 12) 27),Z2011,(R u121 Z2982 121),(R u27 (R u12 Z522 12) 27)⟩,⟨Z1035,(R u37 Z2287 37),Z3517,Z1035⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2484 u128 128),Z4120,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z141,(R u114 Z1758 114),Z2852,Z141⟩,⟨(R u79 Z771 79),(R u57 Z2076 57),(R u57 Z3111 57),(R u79 Z771 79)⟩,⟨(R u21 Z1081 21),Z2346,Z3651,(R u21 Z1081 21)⟩,⟨Z1325,Z2610,Z4151,Z1325⟩⟩,⟨⟨Z404,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2911 u128 128),Z404⟩,⟨(R (R Z906 u17 17) u50 50),Z2164,Z3192,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1142 21),Z2390,Z3854,(R u21 Z1142 21)⟩,⟨(R u96 Z1433 96),Z2647,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u37 Z1959 37),(R u121 Z2938 121),(R u14 (R u12 Z472 12) 14)⟩,⟨Z968,Z2217,(R Z3261 u128 128),Z968⟩,⟨Z1201,(R u79 Z2424 79),Z4039,Z1201⟩,⟨Z1518,Z2767,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1533,(R u114 Z2792 114),(R u65 Z19 65)⟩,⟨(R u14 Z477 14),(R u37 Z1972 37),(R u121 Z2944 121),(R u14 Z477 14)⟩,⟨Z989,Z2222,Z3319,Z989⟩,⟨(R u96 Z1217 96),Z2435,(R (R Z4103 u36 36) u100 100),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1638 96),(R Z2829 u53 53),(R u65 Z71 65)⟩,⟨(R (R Z562 u76 76) u91 91),(R Z2034 u36 36),(R u121 Z3037 121),(R (R Z562 u76 76) u91 91)⟩,⟨(R u21 Z1044 21),Z2325,Z3525,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),(R u114 Z2574 114),Z4126,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z164 u36 36),Z1808,(R (R Z2880 u64 64) u184 184),(R Z164 u36 36)⟩,⟨Z777,(R u121 Z2102 121),(R u121 Z3137 121),Z777⟩,⟨(R u85 Z1106 85),Z2361,Z3670,(R u85 Z1106 85)⟩,⟨Z1337,(R (R Z2619 u59 59) u179 179),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1910 37),(R u57 Z2927 57),(R u65 Z450 65)⟩,⟨(R u114 Z925 114),Z2169,Z3209,(R u114 Z925 114)⟩,⟨(R u85 Z1157 85),Z2409,Z3907,(R u85 Z1157 85)⟩,⟨(R u85 Z1475 85),(R u114 Z2674 114),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1544,(R u114 Z2796 114),(R u1 Z37 1)⟩,⟨(R (R Z506 u76 76) u78 78),(R u101 Z1995 101),(R u121 Z2975 121),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2261,Z3327,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u96 Z1222 96),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4110 u36 36) u100 100),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u96 Z1655 96) u128 128),Z2839,(R u65 Z116 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2057,(R Z3100 u128 128),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),Z2335,Z3611,(R u85 Z1062 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u114 Z2589 114),Z4132,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1813 u97 97) u100 100),Z2889,(R u79 Z334 79)⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u96 (R u79 Z811 79) 96)⟩,⟨(R u85 Z1112 85),Z2372,Z3756,(R u85 Z1112 85)⟩,⟨(R u27 Z1352 27),Z2639,(R u27 Z1352 27),(R u27 Z1352 27)⟩⟩,⟨⟨(R u12 Z462 12),(R u101 Z1934 101),(R u121 Z2931 121),(R u12 Z462 12)⟩,⟨Z936,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231,Z936⟩,⟨(R u85 Z1167 85),Z2414,Z3917,(R u85 Z1167 85)⟩,⟨(R u85 Z1490 85),Z2680,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1577 u15 15) u32 32),(R Z2803 u117 117),(R u1 Z44 1)⟩,⟨(R u12 Z516 12),(R u101 Z1999 101),(R u121 Z2979 121),(R u12 Z516 12)⟩,⟨Z1017,(R (R Z2275 u76 76) u100 100),Z3495,Z1017⟩,⟨(R u96 Z1228 96),Z2474,Z4114,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1712,Z2849,(R u65 Z128 65)⟩,⟨(R u14 Z683 14),(R u57 Z2067 57),(R Z3104 u128 128),(R u14 Z683 14)⟩,⟨(R u21 Z1077 21),Z2343,Z3639,(R u21 Z1077 21)⟩,⟨Z1316,(R u114 Z2593 114),Z4139,Z1316⟩⟩,⟨⟨(R Z374 u136 136),(R u101 Z1889 101),Z2908,(R Z374 u136 136)⟩,⟨Z883,Z2145,(R (R (R Z3180 u58 58) u64 64) u190 190),Z883⟩,⟨(R u21 Z1133 21),Z2385,Z3817,(R u21 Z1133 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2644,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z469,(R u101 Z1939 101),(R u121 Z2935 121),Z469⟩,⟨(R u27 Z953 27),Z2201,(R Z3258 u128 128),(R u27 Z953 27)⟩,⟨Z1180,(R u79 Z2418 79),Z4030,Z1180⟩,⟨Z1507,(R u114 Z2688 114),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1588 96),Z2814,(R u65 Z66 65)⟩,⟨(R u27 Z528 27),Z2019,(R u121 Z3026 121),(R u27 Z528 27)⟩,⟨Z1036,(R u101 Z2304 101),Z3519,Z1036⟩,⟨(R u57 Z1242 57),(R Z2485 u128 128),Z4121,(R u57 Z1242 57)⟩⟩,⟨⟨Z147,(R (R Z1760 u97 97) u100 100),(R Z2855 u117 117),Z147⟩,⟨(R u79 Z773 79),(R u57 Z2080 57),(R u57 Z3112 57),(R u79 Z773 79)⟩,⟨(R u21 Z1083 21),(R u14 Z2348 14),Z3661,(R u21 Z1083 21)⟩,⟨Z1326,Z2613,Z4152,Z1326⟩⟩,⟨⟨(R u65 Z434 65),Z1905,(R u57 Z2923 57),(R u65 Z434 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z2165,(R Z3205 u128 128),(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1143 21),Z2394,Z3866,(R u21 Z1143 21)⟩,⟨Z1435,Z2652,Z1435,Z1435⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1960 37),(R u121 Z2939 121),(R u12 Z473 12)⟩,⟨Z969,Z2218,(R Z3262 u128 128),Z969⟩,⟨(R u96 Z1213 96),Z2425,Z4040,(R u96 Z1213 96)⟩,⟨(R u14 Z1519 14),Z2768,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1537 96),Z2793,(R u65 Z21 65)⟩,⟨Z479,(R u101 Z1985 101),(R u121 Z2945 121),Z479⟩,⟨Z992,Z2250,Z3321,Z992⟩,⟨Z1218,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4104 u36 36) u100 100),Z1218⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1644 96),(R Z2830 u53 53),(R u1 Z90 1)⟩,⟨(R u12 Z567 12),Z2045,(R u121 Z3039 121),(R u12 Z567 12)⟩,⟨(R u21 Z1046 21),Z2329,Z3606,(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R u114 Z2579 114),Z4129,(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1809,(R (R Z2881 u64 64) u184 184),(R (R Z189 u76 76) u100 100)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u121 Z2106 121),(R u121 Z3138 121),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1107 85),Z2366,Z3694,(R u85 Z1107 85)⟩,⟨Z1338,Z2626,Z1338,Z1338⟩⟩,⟨⟨Z455,(R u37 Z1911 37),(R u57 Z2928 57),Z455⟩,⟨(R u114 Z927 114),Z2170,(R Z3210 u128 128),(R u114 Z927 114)⟩,⟨(R u85 Z1158 85),Z2411,Z3909,(R u85 Z1158 85)⟩,⟨(R u85 Z1478 85),(R u114 Z2675 114),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,(R u114 Z2797 114),(R u1 Z38 1)⟩,⟨(R (R Z507 u76 76) u78 78),(R u101 Z1996 101),(R u121 Z2976 121),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2271 u76 76) u100 100),Z3328,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u96 Z1223 96),Z2462,(R (R Z4111 u36 36) u100 100),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u96 Z1656 96) u128 128),Z2840,(R u65 Z117 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z2058 u100 100),(R Z3101 u128 128),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2340,Z3613,(R u85 Z1066 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u114 Z2590 114),Z4134,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1814 u97 97) u100 100),Z2895,(R u79 Z335 79)⟩,⟨(R u79 Z812 79),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3155 u117 117),(R u79 Z812 79)⟩,⟨Z1128,(R Z2377 u78 78),Z3810,Z1128⟩,⟨(R u27 Z1358 27),Z2641,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z1936 101),(R u121 Z2932 121),(R u12 Z463 12)⟩,⟨(R u27 Z941 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u27 Z941 27)⟩,⟨(R u85 Z1168 85),(R u79 Z2415 79),(R (R Z4022 u36 36) u100 100),(R u85 Z1168 85)⟩,⟨(R u85 Z1493 85),Z2682,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u79 Z1582 79) 96),Z2806,(R u1 Z45 1)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z2000 101),(R u121 (R u114 Z2980 114) 121),(R u27 (R u12 Z520 12) 27)⟩,⟨Z1029,Z2276,Z3496,Z1029⟩,⟨Z1231,(R Z2482 u128 128),Z4115,Z1231⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2850,(R u65 Z129 65)⟩,⟨(R u14 Z684 14),(R u57 Z2070 57),Z3105,(R u14 Z684 14)⟩,⟨(R u21 Z1078 21),(R u14 Z2344 14),Z3644,(R u21 Z1078 21)⟩,⟨Z1319,Z2594,Z4140,Z1319⟩⟩,⟨⟨Z401,(R u101 Z1891 101),(R Z2909 u128 128),Z401⟩,⟨Z894,Z2154,(R (R (R Z3181 u58 58) u64 64) u190 190),Z894⟩,⟨(R u21 Z1140 21),Z2387,Z3820,(R u21 Z1140 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2645,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1940 101),(R u121 Z2936 121),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u27 Z954 27),Z2205,(R Z3259 u128 128),(R u27 Z954 27)⟩,⟨Z1182,Z2420,Z4033,Z1182⟩,⟨(R u14 Z1510 14),Z2691,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 (R u79 Z1589 79) 96),Z2815,(R u65 Z68 65)⟩,⟨(R u27 Z532 27),Z2025,(R u121 Z3027 121),(R u27 Z532 27)⟩,⟨Z1037,(R u101 Z2313 101),Z3521,Z1037⟩,⟨(R u57 Z1245 57),(R Z2486 u128 128),Z4122,(R u57 Z1245 57)⟩⟩,⟨⟨(R u12 Z149 12),Z1765,(R Z2856 u117 117),(R u12 Z149 12)⟩,⟨(R u79 Z774 79),(R u121 Z2093 121),(R u57 Z3117 57),(R u79 Z774 79)⟩,⟨(R u21 Z1085 21),(R u14 Z2349 14),Z3663,(R u21 Z1085 21)⟩,⟨Z1328,(R (R Z2615 u59 59) u179 179),Z4163,Z1328⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1906 37),(R u57 Z2924 57),(R u65 Z437 65)⟩,⟨Z920,Z2166,(R Z3206 u128 128),Z920⟩,⟨(R u21 Z1144 21),Z2399,Z3868,(R u21 Z1144 21)⟩,⟨(R u96 Z1438 96),Z2654,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z1961 37),(R u121 Z2940 121),(R u12 Z474 12)⟩,⟨Z981,Z2219,Z3263,Z981⟩,⟨Z1214,(R u79 Z2426 79),Z4043,Z1214⟩,⟨(R u14 Z1520 14),(R (R Z2776 u50 50) u53 53),(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1539 96),Z2794,(R u65 Z25 65)⟩,⟨Z495,(R u101 Z1986 101),(R u121 Z2973 121),Z495⟩,⟨Z1005,Z2252,Z3322,Z1005⟩,⟨(R u96 Z1219 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4105 u36 36) u100 100),(R u96 Z1219 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1653 96),Z2837,(R u1 Z91 1)⟩,⟨(R u12 Z570 12),Z2046,Z3052,(R u12 Z570 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2332,Z3608,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u114 Z2586 114),Z4130,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1810,(R (R Z2884 u64 64) u184 184),(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 (R u12 Z790 12) 14),(R Z2112 u97 97),(R u121 Z3143 121),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1110 85),Z2367,Z3752,(R u85 Z1110 85)⟩,⟨Z1339,Z2630,Z1339,Z1339⟩⟩,⟨⟨Z459,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z459⟩,⟨(R u114 Z929 114),Z2181,Z3211,(R u114 Z929 114)⟩,⟨(R u85 Z1159 85),(R u79 Z2412 79),Z3911,(R u85 Z1159 85)⟩,⟨(R u85 Z1482 85),(R u114 Z2677 114),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1566 27),(R u114 Z2798 114),(R u1 Z39 1)⟩,⟨Z512,(R u101 Z1997 101),(R u121 (R u114 Z2977 114) 121),Z512⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2273 u76 76) u100 100),Z3352,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u96 Z1225 96),Z2468,(R (R Z4112 u36 36) u100 100),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u96 Z1657 96) u128 128),Z2841,(R u65 Z118 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z2060 u100 100),Z3102,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2341,Z3632,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2591 114),Z4137,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z336,(R u37 Z1873 37),(R Z2906 u128 128),Z336⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158,(R u96 (R u79 Z813 79) 96)⟩,⟨Z1129,Z2382,Z3813,Z1129⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2642,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1937 101),(R u121 Z2933 121),(R u14 Z465 14)⟩,⟨(R u27 Z944 27),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u27 Z944 27)⟩,⟨(R u85 Z1170 85),Z2416,Z4024,(R u85 Z1170 85)⟩,⟨Z1500,(R u114 Z2684 114),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1583 96),Z2811,(R u65 Z62 65)⟩,⟨(R u12 Z521 12),Z2009,(R u121 (R u114 Z2981 114) 121),(R u12 Z521 12)⟩,⟨Z1033,(R u37 Z2278 37),Z3500,Z1033⟩,⟨Z1235,Z2483,Z4117,Z1235⟩⟩,⟨⟨(R u65 Z130 65),(R u114 Z1755 114),Z2851,(R u65 Z130 65)⟩,⟨(R u14 Z688 14),(R u57 Z2074 57),(R u57 Z3106 57),(R u14 Z688 14)⟩,⟨(R u21 Z1080 21),(R u14 Z2345 14),Z3645,(R u21 Z1080 21)⟩,⟨Z1322,Z2604,Z4150,Z1322⟩⟩,⟨⟨Z403,(R u101 Z1895 101),(R Z2910 u128 128),Z403⟩,⟨Z897,Z2158,(R (R (R Z3184 u58 58) u64 64) u190 190),Z897⟩,⟨(R u21 Z1141 21),Z2388,Z3823,(R u21 Z1141 21)⟩,⟨(R u96 Z1431 96),Z2646,(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1941 101),(R u121 Z2937 121),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z959 u17 17),Z2206,(R Z3260 u128 128),(R Z959 u17 17)⟩,⟨Z1189,(R u79 Z2421 79),(R (R Z4038 u36 36) u100 100),Z1189⟩,⟨(R u14 Z1517 14),Z2753,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u79 Z1595 79),Z2823,(R u65 Z69 65)⟩,⟨(R u79 Z551 79),Z2026,(R u121 Z3028 121),(R u79 Z551 79)⟩,⟨Z1038,(R u101 Z2320 101),Z3522,Z1038⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2487 u128 128),Z4123,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1787 u33 33) u36 36),Z2859,(R u12 Z155 12)⟩,⟨(R u79 Z775 79),(R u121 Z2096 121),(R u57 Z3118 57),(R u79 Z775 79)⟩,⟨(R u85 Z1104 85),Z2356,Z3665,(R u85 Z1104 85)⟩,⟨Z1335,(R (R Z2616 u59 59) u179 179),Z4165,Z1335⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1907 37),(R u57 Z2925 57),(R u65 Z443 65)⟩,⟨(R u114 Z922 114),Z2167,(R Z3207 u128 128),(R u114 Z922 114)⟩,⟨(R Z1154 u151 151),(R Z2404 u15 15),Z3900,(R Z1154 u151 151)⟩,⟨(R (R Z1444 u76 76) u91 91),Z2656,(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1969 37),(R u121 Z2941 121),(R u12 Z475 12)⟩,⟨(R (R Z983 u81 81) u91 91),Z2220,Z3317,(R (R Z983 u81 81) u91 91)⟩,⟨Z1215,(R u79 Z2427 79),Z4046,Z1215⟩,⟨(R u96 Z1527 96),(R u114 Z2790 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
