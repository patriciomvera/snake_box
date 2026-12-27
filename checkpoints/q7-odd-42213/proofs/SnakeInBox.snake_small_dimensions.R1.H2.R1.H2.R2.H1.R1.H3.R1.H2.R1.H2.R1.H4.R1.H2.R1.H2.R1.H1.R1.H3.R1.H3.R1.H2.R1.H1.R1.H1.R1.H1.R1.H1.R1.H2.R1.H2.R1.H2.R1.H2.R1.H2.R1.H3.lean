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
private def s2516781 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6510223377) (lf 9664102416) (lf 9518817198302440767492)) (node (lf 1270046982634954770) (lf 69825498701911) (lf 15772418144) (lf 1270046982634954770)) (node (lf 12819226791) (lf 68727060930637) (lf 12819226791) (lf 12819226791)) (node (lf 1614019) (lf 140203706269886) (lf 1614019) (lf 1614019))) (node (node (lf 1543577607) (lf 50583239802948) (lf 983068) (lf 1543577607)) (node (lf 319523) (lf 53332690051153) (lf 17046683772) (lf 319523)) (node (lf 483379) (lf 140203907735783) (lf 483379) (lf 483379)) (node (lf 4765294601) (lf 3227941) (lf 4765294601) (lf 4765294601))) (node (node (lf 335881) (lf 1835225) (lf 688180) (lf 335881)) (node (lf 88859811084653856798556166) (lf 56631493189671) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228341811) (lf 1085498367919587536) (lf 4228341811) (lf 4228341811)) (node (lf 1053962173398220994) (lf 3277117) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 188435) (lf 53332555767837) (lf 1597564) (lf 188435)) (node (lf 3288703013) (lf 8121098345) (lf 3288703013) (lf 3288703013)) (node (lf 1564859) (lf 8523833403) (lf 1564859) (lf 1564859)) (node (lf 5302181903) (lf 3293533) (lf 5302181903) (lf 5302181903)))) (node (node (node (lf 1597575) (lf 132506252353741) (lf 1335324) (lf 1597575)) (node (lf 33537051025429) (lf 12913153249393756520526) (lf 15772467302) (lf 33537051025429)) (node (lf 26941055115281) (lf 16175177933) (lf 26941055115281) (lf 26941055115281)) (node (lf 5704818693) (lf 3227907) (lf 5704818693) (lf 5704818693))) (node (node (lf 4765048839) (lf 1761367) (lf 1335348) (lf 4765048839)) (node (lf 1351717) (lf 53332622934048) (lf 1351717) (lf 1351717)) (node (lf 32988906012708) (lf 140203773452463) (lf 32988906012708) (lf 32988906012708)) (node (lf 57179302821896) (lf 3309863) (lf 57179302821896) (lf 57179302821896))) (node (node (lf 3556941843) (lf 8255152219) (lf 876596) (lf 3556941843)) (node (lf 26940786663433) (lf 468430992672604198) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723570860085) (lf 1085497268139327664) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315529805) (lf 3227973) (lf 7315529805) (lf 7315529805))) (node (node (lf 712727) (lf 68725718556749) (lf 876628) (lf 712727)) (node (lf 7315234853) (lf 16175145191) (lf 7315234853) (lf 7315234853)) (node (lf 2089151) (lf 68727664771132) (lf 2089151) (lf 2089151)) (node (lf 14027448519) (lf 3318163) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1089541) (lf 1080978823360118928) (lf 1597468) (lf 1089541)) (node (lf 1318945) (lf 15101321431) (lf 1925240) (lf 1318945)) (node (lf 11216124826914795126800) (lf 62129856897103) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839118407) (lf 3350935) (lf 5839118407) (lf 5839118407))) (node (node (lf 73735) (lf 51682885648406) (lf 1925283) (lf 73735)) (node (lf 10773132750418740527108) (lf 123709890896033) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228177943) (lf 62129856946257) (lf 4228177943) (lf 4228177943)) (node (lf 876623) (lf 3260715) (lf 876623) (lf 876623))) (node (node (lf 3557007381) (lf 4501428942933745877018) (lf 1015860) (lf 3557007381)) (node (lf 128104984289447) (lf 1071984270166769830) (lf 128104984289447) (lf 128104984289447)) (node (lf 68723570810909) (lf 811091) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832771277) (lf 3195211) (lf 14832771277) (lf 14832771277))) (node (node (lf 14429642887) (lf 105181121517887267174711324) (lf 17046683732) (lf 14429642887)) (node (lf 4228259887) (lf 1925227) (lf 4228259887) (lf 4228259887)) (node (lf 104466222612656) (lf 69827176546398) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510223439) (lf 3342701) (lf 6510223439) (lf 6510223439)))) (node (node (node (lf 2483200005) (lf 6107619411) (lf 15435874332) (lf 2483200005)) (node (lf 1319057) (lf 140202699579599) (lf 17047576702) (lf 1319057)) (node (lf 16174686353) (lf 69826438291535) (lf 16174686353) (lf 16174686353)) (node (lf 6912794631) (lf 3244321) (lf 6912794631) (lf 6912794631))) (node (node (lf 73733) (lf 122060287959238) (lf 15771959336) (lf 73733)) (node (lf 2751782919) (lf 13060772241828601151522) (lf 2751782919) (lf 2751782919)) (node (lf 4161060886) (lf 508967238281003088) (lf 4161060886) (lf 4161060886)) (node (lf 1925325) (lf 3211569) (lf 1925325) (lf 1925325))) (node (node (lf 5704687637) (lf 53332555816989) (lf 14362894422) (lf 5704687637)) (node (lf 10994736881380318609442) (lf 66528037642343) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1564735) (lf 8523849851) (lf 1564735) (lf 1564735)) (node (lf 6376005711) (lf 3342667) (lf 6376005711) (lf 6376005711))) (node (node (lf 2147663892) (lf 1826911) (lf 131955757547606) (lf 2147663892)) (node (lf 7449468967) (lf 1007723) (lf 7449468967) (lf 7449468967)) (node (lf 565315) (lf 17114710238) (lf 565315) (lf 565315)) (node (lf 7583965261) (lf 3252619) (lf 7583965261) (lf 7583965261))))) (node (node (node (node (lf 1335429) (lf 7583965201) (lf 13087408144) (lf 1335429)) (node (lf 1270064574820999186) (lf 69825498701903) (lf 131956428636256) (lf 1270064574820999186)) (node (lf 16040452263) (lf 68727060930605) (lf 16040452263) (lf 16040452263)) (node (lf 1630403) (lf 3162371) (lf 1630403) (lf 1630403))) (node (node (lf 2617319431) (lf 50583239802900) (lf 1015836) (lf 2617319431)) (node (lf 417827) (lf 53332690051105) (lf 417827) (lf 417827)) (node (lf 417811) (lf 132507192058063) (lf 417811) (lf 417811)) (node (lf 5436383241) (lf 3309861) (lf 5436383241) (lf 5436383241))) (node (node (lf 1187857) (lf 1794139) (lf 14362001460) (lf 1187857)) (node (lf 783718705347707014) (lf 61029808136231) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4501284810151336230938) (lf 1085498367919587504) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 1679437) (lf 3277119) (lf 1679437) (lf 1679437))) (node (node (lf 5838659603) (lf 68725987057741) (lf 14362001492) (lf 5838659603)) (node (lf 4094042157) (lf 66528037642281) (lf 4094042157) (lf 4094042157)) (node (lf 17114325179) (lf 68726792364093) (lf 17114325179) (lf 17114325179)) (node (lf 7449862223) (lf 3342685) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 1335443) (lf 132506252353681) (lf 11274616860) (lf 1335443)) (node (lf 33537319477269) (lf 12913288357932669026382) (lf 15436054630) (lf 33537319477269)) (node (lf 62125695672361) (lf 16175177901) (lf 62125695672361) (lf 62125695672361)) (node (lf 11953868503918561476612) (lf 3252619) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 13356032135) (lf 52232641470535) (lf 1335380) (lf 13356032135)) (node (lf 29140078370853) (lf 53332622835744) (lf 29140078370853) (lf 29140078370853)) (node (lf 32988906012692) (lf 9372026984762365821102) (lf 32988906012692) (lf 32988906012692)) (node (lf 57179973926920) (lf 3162411) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 5704425491) (lf 6241869851) (lf 1925172) (lf 5704425491)) (node (lf 468396903785332744) (lf 495453140528185382) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 68723570860061) (lf 1007715) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241755205) (lf 3293509) (lf 6241755205) (lf 6241755205))) (node (node (lf 5838659603) (lf 68725718556701) (lf 1925204) (lf 5838659603)) (node (lf 7315365933) (lf 15638257833) (lf 7315365933) (lf 7315365933)) (node (lf 12819308721) (lf 68726725247036) (lf 12819308721) (lf 12819308721)) (node (lf 14966989007) (lf 3228003) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1409359877) (lf 5839167571) (lf 688156) (lf 1409359877)) (node (lf 2214830097) (lf 15101321423) (lf 1015915) (lf 2214830097)) (node (lf 16174686381) (lf 62129856897071) (lf 16174686381) (lf 16174686381)) (node (lf 6912860231) (lf 3195163) (lf 6912860231) (lf 6912860231))) (node (node (lf 2751537159) (lf 47834259308566) (lf 1335420) (lf 2751537159)) (node (lf 11611218085) (lf 1013431976714698912) (lf 11611218085) (lf 11611218085)) (node (lf 4161159206) (lf 62129856946225) (lf 4161159206) (lf 4161159206)) (node (lf 876635) (lf 3309867) (lf 876635) (lf 876635))) (node (node (lf 5704491029) (lf 14967087323) (lf 17046683700) (lf 5704491029)) (node (lf 483373) (lf 127558852591782) (lf 483373) (lf 483373)) (node (lf 68723570745373) (lf 811059) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906513101) (lf 3244363) (lf 15906513101) (lf 15906513101))) (node (node (lf 2214780949) (lf 15034196186) (lf 123159664394326) (lf 2214780949)) (node (lf 7449485359) (lf 893035) (lf 7449485359) (lf 7449485359)) (node (lf 104466222612640) (lf 69827176546366) (lf 104466222612640) (lf 104466222612640)) (node (lf 7583965263) (lf 3211631) (lf 7583965263) (lf 7583965263)))) (node (node (node (lf 4630683653) (lf 5839151123) (lf 876572) (lf 4630683653)) (node (lf 1843361) (lf 17114587351) (lf 16107143280) (lf 1843361)) (node (lf 434227) (lf 69826438291503) (lf 434227) (lf 434227)) (node (lf 127008023109831) (lf 3293473) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 2751602697) (lf 999917878962077846) (lf 11275305000) (lf 2751602697)) (node (lf 6912548903) (lf 129757942939812) (lf 6912548903) (lf 6912548903)) (node (lf 1515688) (lf 508967238281003056) (lf 1515688) (lf 1515688)) (node (lf 1794255) (lf 3260721) (lf 1794255) (lf 1794255))) (node (node (lf 46732801187861) (lf 68725718605909) (lf 15033983072) (lf 46732801187861)) (node (lf 1925293) (lf 7584161895) (lf 1925293) (lf 1925293)) (node (lf 8523341883) (lf 8389615707) (lf 8523341883) (lf 8523341883)) (node (lf 7449747535) (lf 3342675) (lf 7449747535) (lf 7449747535))) (node (node (lf 1476558856) (lf 53332690034775) (lf 14362312790) (lf 1476558856)) (node (lf 4228243471) (lf 1941739) (lf 4228243471) (lf 4228243471)) (node (lf 581699) (lf 17114710206) (lf 581699) (lf 581699)) (node (lf 5436448785) (lf 3187075) (lf 5436448785) (lf 5436448785))))) (node (node (node (node (lf 1597573) (lf 62128917192721) (lf 15771762704) (lf 1597573)) (node (lf 1270064576834273307) (lf 69825364451415) (lf 15033401440) (lf 1270064576834273307)) (node (lf 1450033) (lf 13429734148749316948012) (lf 1450033) (lf 1450033)) (node (lf 1613893) (lf 3187075) (lf 1613893) (lf 1613893))) (node (node (lf 2617434119) (lf 46734747664404) (lf 17046683676) (lf 2617434119)) (node (lf 811043) (lf 53332555735073) (lf 811043) (lf 811043)) (node (lf 29140480991253) (lf 140203907735759) (lf 29140480991253) (lf 29140480991253)) (node (lf 57179973926980) (lf 3162407) (lf 57179973926980) (lf 57179973926980))) (node (node (lf 26940249612297) (lf 6376104027) (lf 15033172020) (lf 26940249612297)) (node (lf 1384489) (lf 495453140528414790) (lf 1384489) (lf 1384489)) (node (lf 1548349) (lf 1085498367919390896) (lf 1548349) (lf 1548349)) (node (lf 5436448837) (lf 3350935) (lf 5436448837) (lf 5436448837))) (node (node (lf 188423) (lf 53332555702301) (lf 15033172052) (lf 188423)) (node (lf 7315267629) (lf 7584161833) (lf 7315267629) (lf 7315267629)) (node (lf 1564847) (lf 68727664902236) (lf 1564847) (lf 1564847)) (node (lf 7449731087) (lf 3211615) (lf 7449731087) (lf 7449731087)))) (node (node (node (lf 1597587) (lf 1080987069898670284) (lf 426012) (lf 1597587)) (node (lf 51129505521685) (lf 15101321435) (lf 16107044971) (lf 51129505521685)) (node (lf 62125695639569) (lf 1957999) (lf 62125695639569) (lf 62125695639569)) (node (lf 112163408068740) (lf 3293443) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 1140924423) (lf 52232641470487) (lf 14362632278) (lf 1140924423)) (node (lf 29139809902597) (lf 53332488618016) (lf 29139809902597) (lf 29139809902597)) (node (lf 29140413874196) (lf 9372022478413690945710) (lf 29140413874196) (lf 29140413874196)) (node (lf 57179973910536) (lf 3195179) (lf 57179973910536) (lf 57179973910536))) (node (node (lf 46732801122323) (lf 6376087635) (lf 16107044916) (lf 46732801122323)) (node (lf 468400752277372936) (lf 130857454854342) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 33538661785629) (lf 1007699) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315497029) (lf 3342661) (lf 7315497029) (lf 7315497029))) (node (node (lf 5838659591) (lf 105180088500219139439820828) (lf 16107044948) (lf 5838659591)) (node (lf 8707709976289488437388) (lf 132506789404841) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12819243169) (lf 2089087) (lf 12819243169) (lf 12819243169)) (node (lf 16040730831) (lf 3309923) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 2483101701) (lf 6107603027) (lf 14362001436) (lf 2483101701)) (node (lf 6509830173) (lf 17114603743) (lf 1925244) (lf 6509830173)) (node (lf 11879653521) (lf 69826572574799) (lf 11879653521) (lf 11879653521)) (node (lf 6912925767) (lf 3244315) (lf 6912925767) (lf 6912925767))) (node (node (lf 1140924421) (lf 51682885550102) (lf 11274715176) (lf 1140924421)) (node (lf 1368103) (lf 1013431976446263456) (lf 1368103) (lf 1368103)) (node (lf 4161159190) (lf 62129856716849) (lf 4161159190) (lf 4161159190)) (node (lf 12175328519692063703106) (lf 3326251) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 3556941829) (lf 1810525) (lf 688195) (lf 3556941829)) (node (lf 876589) (lf 130857387475110) (lf 876589) (lf 876589)) (node (lf 11658617006051033448476) (lf 679987) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 13758931085) (lf 3260747) (lf 13758931085) (lf 13758931085))) (node (node (lf 1543675913) (lf 123160135155916) (lf 14362173526) (lf 1543675913)) (node (lf 4228243495) (lf 909419) (lf 4228243495) (lf 4228243495)) (node (lf 104466222547104) (lf 69827176415294) (lf 104466222547104) (lf 104466222547104)) (node (lf 62128917192783) (lf 3244399) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 4630814725) (lf 102157552558725185994768402) (lf 1925148) (lf 4630814725)) (node (lf 15100813457) (lf 17114587343) (lf 139654083887216) (lf 15100813457)) (node (lf 3959857203) (lf 110620845065368920025317422) (lf 3959857203) (lf 3959857203)) (node (lf 963883583311200390) (lf 3326241) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 139273) (lf 122060287959190) (lf 548916) (lf 139273)) (node (lf 6912598055) (lf 1892455) (lf 6912598055) (lf 6912598055)) (node (lf 4228358203) (lf 508967238012370992) (lf 4228358203) (lf 4228358203)) (node (lf 1925327) (lf 3178813) (lf 1925327) (lf 1925327))) (node (node (lf 46732801122309) (lf 53332555767885) (lf 1925187) (lf 46732801122309)) (node (lf 1925307) (lf 8121032807) (lf 1925307) (lf 1925307)) (node (lf 8523341871) (lf 8389615675) (lf 8523341871) (lf 8523341871)) (node (lf 6375989319) (lf 3178845) (lf 6375989319) (lf 6375989319))) (node (node (lf 2147663880) (lf 69825498701915) (lf 139652339056726) (lf 2147663880)) (node (lf 7449600047) (lf 1958123) (lf 7449600047) (lf 7449600047)) (node (lf 680003) (lf 17114579134) (lf 680003) (lf 680003)) (node (lf 62128917192781) (lf 3219847) (lf 62128917192781) (lf 62128917192781))))) (node (node (node (node (lf 1335431) (lf 132506252353743) (lf 286748) (lf 1335431)) (node (lf 33537319477275) (lf 69825364418639) (lf 139653010145376) (lf 33537319477275)) (node (lf 62125695688745) (lf 13429788191944845393964) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704884293) (lf 3195139) (lf 5704884293) (lf 5704884293))) (node (node (lf 4764917767) (lf 50583239688212) (lf 426019) (lf 4764917767)) (node (lf 1368227) (lf 53332622934096) (lf 1368227) (lf 1368227)) (node (lf 33538661720085) (lf 140203773452495) (lf 33538661720085) (lf 33538661720085)) (node (lf 43985163288584) (lf 3211559) (lf 43985163288584) (lf 43985163288584))) (node (node (lf 3025491222364862709779) (lf 6241869907) (lf 15435874356) (lf 3025491222364862709779)) (node (lf 22542605918217) (lf 495453140528414758) (lf 22542605918217) (lf 22542605918217)) (node (lf 33539064504349) (lf 1085498367650955440) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241787981) (lf 3178821) (lf 6241787981) (lf 6241787981))) (node (node (lf 5838659591) (lf 68725987057693) (lf 15435874388) (lf 5838659591)) (node (lf 4094009381) (lf 8121032745) (lf 4094009381) (lf 4094009381)) (node (lf 17114325167) (lf 68727664902204) (lf 17114325167) (lf 17114325167)) (node (lf 4058707078566841466894) (lf 3277151) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 873787397950718084) (lf 1008921229322190992) (lf 548892) (lf 873787397950718084)) (node (lf 51131384602653) (lf 140202833862871) (lf 16108052592) (lf 51131384602653)) (node (lf 11215841098488869093392) (lf 69826572574823) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1630279) (lf 3326211) (lf 1630279) (lf 1630279))) (node (node (lf 2751537159) (lf 51682885648454) (lf 15033720928) (lf 2751537159)) (node (lf 10773096719422698307588) (lf 123709890961617) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 32988905898004) (lf 1974385) (lf 32988905898004) (lf 32988905898004)) (node (lf 876621) (lf 3244331) (lf 876621) (lf 876621))) (node (node (lf 1946329093) (lf 6376087579) (lf 983092) (lf 1946329093)) (node (lf 468400752277356552) (lf 130857454854310) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 68723570810925) (lf 1007667) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315628109) (lf 3162443) (lf 7315628109) (lf 7315628109))) (node (node (lf 14429642899) (lf 105181121531399715726917660) (lf 1015892) (lf 14429642899)) (node (lf 3288719399) (lf 16175145129) (lf 3288719399) (lf 3288719399)) (node (lf 855787295642878112) (lf 69826438225983) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1712209) (lf 3178861) (lf 1712209) (lf 1712209)))) (node (node (node (lf 4630585349) (lf 5704933395) (lf 15033171996) (lf 4630585349)) (node (lf 1297089471455658000) (lf 140202699612375) (lf 17046683755) (lf 1297089471455658000)) (node (lf 16174686377) (lf 69826572574767) (lf 16174686377) (lf 16174686377)) (node (lf 5839052807) (lf 3293467) (lf 5839052807) (lf 5839052807))) (node (node (lf 2751537157) (lf 122610110881991) (lf 11274977320) (lf 2751537157)) (node (lf 3154452519) (lf 1013430876934635680) (lf 3154452519) (lf 3154452519)) (node (lf 3355754518) (lf 62129722499121) (lf 3355754518) (lf 3355754518)) (node (lf 1794253) (lf 3178801) (lf 1794253) (lf 1794253))) (node (node (lf 5704425477) (lf 68725987057755) (lf 1597524) (lf 5704425477)) (node (lf 876591) (lf 1908841) (lf 876591) (lf 876591)) (node (lf 11658900734477227884572) (lf 67076786634802) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1695823) (lf 3293515) (lf 1695823) (lf 1695823))) (node (node (lf 2214780937) (lf 15034196172) (lf 15772336214) (lf 2214780937)) (node (lf 3154436111) (lf 876643) (lf 3154436111) (lf 3154436111)) (node (lf 103366442483872) (lf 69826371108926) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510223437) (lf 3285391) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 13221601413) (lf 51132995510293) (lf 16107044892) (lf 13221601413)) (node (lf 303139) (lf 1843297) (lf 1015928) (lf 303139)) (node (lf 3557187603) (lf 110621361578709332567638062) (lf 3557187603) (lf 3557187603)) (node (lf 1035941177349128326) (lf 3178789) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 2751602697) (lf 122060220711062) (lf 1597492) (lf 2751602697)) (node (lf 6912532487) (lf 61029808365639) (lf 6912532487) (lf 6912532487)) (node (lf 4094124083) (lf 508966138500743216) (lf 4094124083) (lf 4094124083)) (node (lf 1925339) (lf 3244349) (lf 1925339) (lf 1925339))) (node (node (lf 1237015) (lf 68725987057749) (lf 16107044931) (lf 1237015)) (node (lf 1053944579064430754) (lf 66527500754985) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1432213954964701230) (lf 8523833435) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 7449731143) (lf 3277149) (lf 7449731143) (lf 7449731143))) (node (node (lf 2147647496) (lf 53332690001999) (lf 15033262176) (lf 2147647496)) (node (lf 4058562945784431820814) (lf 1941613) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 811075) (lf 140203706269886) (lf 811075) (lf 811075)) (node (lf 7584096337) (lf 10939924496) (lf 7584096337) (lf 7584096337))))))
set_option maxRecDepth 65536 in
private def p2516781 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2251c195045d 0xd641ba44a580b2 0xd941a68220894f 0x58c0b380de8443) (w 0x59e1a6837482c7 0x46c254c0590255 0xa6614c82388957 0x4ca256c1950469)) (q (w 0x2bc06c815d016e 0xe141c5839f075e 0x12be00083830712 0xa36149828d0381) (w 0x4d2149c3550461 0x84c11144b18236 0x12d604d84848967 0x5860b0816501bd))) (q (q (w 0xf4225bc213045d 0xb6419e44b987fa 0x12f61a683708977 0xff41c9422f845e) (w 0x3ec07b81328727 0x3ee08d812c81ef 0x6d41d983e907ad 0x79411744bf81b2)) (q (w 0xe441da41e183c2 0xd5411241e581b2 0xece1d980d8845f 0xed6133815106d1) (w 0x4a2260c35906d1 0xd3c1b444c38236 0x131e0ff82aa898b 0xc740da84b907e5)))) (q (q (q (w 0x132e08d81328993 0x62a266c3f90711 0x6d41e78385078e 0x426683d2878f) (w 0xe441c744cd836a 0xe461ac8364871f 0x88a267c1ff054d 0x4ca268c26100b6)) (q (w 0x564265434f869e 0x13560a2817489a7 0x104a26bc1ff0559 0x9e411a44d984ce) (w 0xb940ff81aa89b7 0x1a411a44dd8082 0x46c09b44df8502 0x138e17280cc89c3))) (q (q (w 0x1032272c0510849 0xe2400044e780a6 0x1a411943898716 0x13a60e683648717) (w 0x1032275c05901f5 0x1040d544ed812a 0x13c608d812a89df 0x362279c25f0559)) (q (w 0xd4c09943af875e 0x88c1a6836486a7 0xf4e1e981b489eb 0x4b227bc0950849) (w 0x14c113422f845e 0x16409644f984c2 0x139e02c84e689f7 0xe0e1c283830001))))) (q (q (q (q (w 0x88a1c2c2610845 0x98415444fd84c2 0x140612f82a889ff 0x1092281c06500f9) (w 0x672268c21309a2 0x14420f419d8306 0x141e02a807e8a0b 0x142602881510255)) (q (w 0x1436212850b8236 0x10721dac3590769 0x16c095450f84ce 0x9541b2451182a2) (w 0xc0c0a783668a27 0x6d425c83e48a2b 0x138e02084e28973 0xcfa272c4e50255))) (q (q (w 0x10406645178406 0x54413583688a33 0x147613584b28a37 0x74e1a381d30685) (w 0x147e11983510589 0xdc228ec0530a39 0xca406f4521861e 0xa5614a837c81bf)) (q (w 0xdc2194c0bb0595 0x112c146452386b2 0x44c0b0428d887e 0xb52292c17302ee) (w 0x80c0d64527831e 0x14ae17483428a53 0x2296c30f0a45 0x654119438f871e)))) (q (q (q (w 0x80c187833c8a5f 0x14ce187833a8a63 0xcb229ac35906e5 0x60c0cf432d85fa) (w 0x6060c0818c833f 0xcaa053c0a70185 0xbcc18340c385fa 0xc161798304831b)) (q (w 0x872050c0a10181 0x5e40c540c182fa 0x87617a831e8317 0xae2183c2f50639) (w 0x27c05742b985ee 0x2c604f80b0815f 0x14c20f0c28703c1 0x27c257431d85b6))) (q (q (w 0xcae1c68000863f 0x362000c3870001 0xeb406c43878756 0x3661d880d8871b) (w 0x6d21d5c3cf0369 0xf540da43ad87a2 0xf3e1eb81b48763 0x3020dac3d90369)) (q (w 0xfac15c40c187b6 0xae61f682b887a3 0xe1a1d2c3fb0749 0xfec1d5438787f6) (w 0x61fe80008757 0xeb21c6c3fd0719 0xfe41d043ad87fa 0xf261fc83c88743)))))) (q (q (q (q (q (w 0xeea1e8c3f907a1 0xfdc06c43bb87ee 0xec61fb83b081b3 0xe6a1cbc3e9072d) (w 0xfa41e5439b87d2 0xf561f483e08797 0xf3a195c3e90655 0xf141ce43cf87d2)) (q (w 0x60e0c1800e873b 0x3a1e2c457001d 0x116400743d788c2 0xf6e22d800e87b3) (w 0x3a1f0c43f001d 0x104400743e98806 0x3600681c0801f 0x702002c0050381))) (q (q (w 0x29415c40098012 0x29605283d08383 0xf5a15cc42b0789 0x10b41ec43c58866) (w 0xf5e21783da87a3 0xfa21ecc42907c1 0x102400743db87fe 0x86c0cb8388801f)) (q (w 0x111a1f0c231046a 0x145a1f4c44d061e 0x5a41be43eb85c2 0x13321f6c29b06fb) (w 0x6b21fbc217042a 0x1841c443f983fe 0x7d40fe81b487f7 0xbcc17a833a83eb)))) (q (q (q (w 0x184091813483fb 0xffe13e82a887fb 0xffa201c3550269 0x2e409b425984b2) (w 0x104618782c487ff 0x10ae17982f50671 0x1f21fdc06507f5 0xd9c249442d8082)) (q (w 0x55221fc2f305f2 0x3641e14457877a 0x5d222cc13d02be 0xbe41b2445b82b2) (w 0x12be1ae836888c3 0x3cc1b944cd8296 0x3bc1a7851781e2 0xe1c1db434f81e2))) (q (q (w 0xbcc23045318222 0x9401382c888c3 0x14de1908346804f 0xdc229cc1f107a5) (w 0xdd229dc2f905ea 0x76c1b8453d86c2 0x1fa29fc2830556 0xfd418345418082)) (q (w 0x15161b083728a87 0x151e0e281c90441 0x34002800907a1 0x58c1bd43d188ee) (w 0x63c11d41638226 0x6ee0dd82748a93 0x9d6141827d07a5 0x12622a5c29b08e1))))) (q (q (q (q (w 0x8fa2a6c2fd06f2 0x4da2a7c05f031e 0xebc19583fb017e 0xa5c11c45518766) (w 0x9dc0db82728aa7 0x58e1908162836f 0x9ce18881930589 0xdc213bc30f06ed)) (q (w 0x7840f34377862a 0x14a20c8c3150322 0x93411141e1807a 0x5ec1c541e7848a) (w 0x56429a424d82fa 0x8922abc30d0aab 0x15660bc817d00b2 0x5f41128053081d))) (q (q (w 0x14403c440f82f2 0x46c1ab455b812a 0xde22aec17f02fa 0x5ec119455f8642) (w 0xb9c0d4456182fa 0x158e020817902f6 0xa76192829d06fd 0x1152192c3a1015d)) (q (w 0xf403e440f881e 0x159e03481348acb 0x6a22b4c30f0a69 0x14422b5c17902f6) (w 0x2d4066456d8236 0x5fc0bd84108adf 0x1046147837882f7 0xaca2b8c2dd0589)))) (q (q (q (w 0xa4c09b45738136 0x56c0ae84be8aeb 0xd940e581a48aef 0x9ca2bcc30103f2) (w 0xa4c09a427385b6 0x61415d429380d2 0xb6e25e8230830b 0xdc20e6c1cd0349)) (q (w 0xb1a25ec3590502 0x24c03f457b85be 0x4b402884068afb 0x15fe0348574880f) (w 0x109c04f80a3080d 0xd240f6832c813f 0x5140b940a38686 0x7060bf81c082e7))) (q (q (w 0x642052c17f0149 0x9a42a3417f850e 0x5fe0f9817e8323 0x7b6034804100f5) (w 0x65410d80630465 0x3c41a982c6865b 0x1a403d40f181e6 0xd4e1a8822281e7)) (q (w 0xa2e1d683e50515 0x101e0358123026d 0x37a058c0e10161 0xf6a06fc2d505fa) (w 0x10140048005001a 0x3bc07c833c87b7 0xdde1a6837681df 0x12a214ac1690529))))))) (q (q (q (q (q (q (w 0x71c1544427823a 0x27c1c144a98556 0x604f80008707 0xe3a1fbc09f07ed) (w 0x27c1c4438f813e 0xcae04f832a8713 0x7921d9c09f0765 0x27c1d741e5813e)) (q (w 0xe1e04f8386875f 0x3621c6c09f0719 0x27c1f040d9813e 0x12fe04f84be87c3) (w 0x1162298c09f0a61 0x27c1fd4459813e 0x151e04f855087f7 0x28204fc09f0aed))) (q (q (w 0xf7a1d4c32b0752 0xcac1d945518762 0x2bc19583a28aef 0x16060ff833c8747) (w 0x34002800907ad 0xe3c0da43d78902 0x161617783428b07 0x161e02c80510825)) (q (w 0x16261d583dd04d9 0x641d1424b8496 0x132a2c5c1290256 0x27c25f853501f2) (w 0x53c0a4826904b6 0xdc40ec83388b1b 0x61c2c1458f862a 0x149e05a85268b23)))) (q (q (q (w 0x10e22b3c11b0acd 0x10722c9c48f022e 0xf42259c4b300b6 0x129c24c84b3051e) (w 0xadc15a825504f2 0x6f40dc8211056b 0x15bc1674211837e 0xb9c15bc03f05fa)) (q (w 0x84417481170872 0x6f40dc810507b6 0x12440b68159037e 0x149c2714211892a) (w 0x7bc21c82fd09de 0x123c17382b5020a 0x84408a81190872 0x6fc0de81b9092a))) (q (q (w 0x846248816d02b2 0x130413e8149097d 0x78c22e82f1062e 0xc0c15382790a9a) (w 0xcfc24a825f0602 0x41424781ff0b02 0x83c1748340856b 0xbec17e82b50232)) (q (w 0x6fc0dc81bd07ae 0xb9c1708592856b 0xad624882b507a3 0x46424742118422) (w 0x8040ff84b3880a 0x846108846a8403 0xbac16780b50995 0xf6a293c15905fa))))) (q (q (q (q (w 0x41408c82e9056e 0xade0df81bd0372 0x9e411b84b708ed 0xaca11bc18f0a9a) (w 0x14d413c83310a26 0x7bc11b8359094e 0xbf416a818f0356 0x10406680b502b2)) (q (w 0x41415a82b7091e 0x10e410883d102da 0x5b624a84910a4e 0x11aa108c2e9059d) (w 0xf4a0b6c44b02da 0x2ec0994237814a 0xad605d80cc8267 0x164a099c11b0265))) (q (q (w 0x12ca15bc2d905be 0x14d4066830f0076 0x4140b484990176 0x10e40b6848902b2) (w 0x12642b4848f022e 0x5b4244815902d2 0x5b424482b7092a 0x5b605d84e28077)) (q (w 0xad201dc03b0921 0xf6c21c8105007e 0x6e40df81bd0232 0x1ea01fc491056e) (w 0xc0c25f411980b2 0xb3e05d84e0856f 0x123c21c810502d9 0xdbc09c403f807e)))) (q (q (q (w 0x4ac028841c82db 0xdee17e837a8967 0x41418e44b78076 0x6fc0de811507b6) (w 0x123c25b84990372 0x101201fc03f022e 0x6ac21c803d022a 0x6fe24883d109de)) (q (w 0x61218ec5190871 0x10406781a90152 0x80c20281150872 0x6fc0f78341091e) (w 0x63c17e82fb020a 0x1224166849107a2 0xc72054c2fd007e 0x41416a80b501a2))) (q (q (w 0xb5c17e803f0912 0xba424440d18152 0x5cc255403f807e 0x274225813b08d6) (w 0x123c1018405022a 0x6fc1008481007e 0x2a401d80d1031e 0xfe28d841c8077)) (q (w 0xe2a054c1d90b05 0x45603480d18806 0x5ce17e828f0701 0x10720c2c2fd0821) (w 0x96c1b241bf84d6 0x104067420186b6 0xc4e18984be863b 0x13ba1a0c35906cd)))))) (q (q (q (q (q (w 0x25403f4381832a 0xf6e04a841c87a3 0x12fa01fc03f0895 0xbf42954403827a) (w 0x12ce0a284b28823 0xec17d82fd0b09 0xdee0b4837a896f 0xec17d8411091d)) (q (w 0x15402485468823 0x56c1fe80008a27 0x44400e85310772 0x6b40cc80e101e2) (w 0x10427780cd0196 0x10c25b84390176 0xbc40de81b9041e 0x12241a281ef08ba))) (q (q (w 0xbf401d834305ae 0x123c1bd849905f6 0x2b41fd83ae8223 0x4dc078810902b6) (w 0x2ec15a81330196 0x112c08d82ef0872 0xdec24c845d05e2 0xf4244834305ae)) (q (w 0xbf41a2820b080a 0x1044088803b05f6 0x18403c4109891e 0x6e61c383ee8223) (w 0x7dc0d681cb0559 0x12fc09e8534837b 0xd640df8368841f 0x12c029808085af)))) (q (q (q (w 0xe5c10a822304a2 0x4f41b183b3097e 0x39c18e408185ae 0x1174178825b097e) (w 0xe6c04b42fb838e 0x12fc0a484268687 0x11ac225805903ce 0xc0c1808317062a)) (q (w 0x1174178833f067a 0xdee248810905c6 0x100a1cbc2d70929 0xd941b3825b04d2) (w 0x129c1b883150666 0xfbe1ac845d05e2 0xd92201c1dd09dd 0x202208c30104d2))) (q (q (w 0x129c22e82f10606 0xd641b88315062e 0xbea040c109092a 0xd941b3833f027a) (w 0xbee248810905c6 0xc5417d83010101 0xd642538371062e 0x552040c109092a)) (q (w 0xe1c0f383bd00b2 0xbee22e82f1097e 0x133402981e7097d 0xc5c1cb8363083a) (w 0xbc419f833d0606 0x424171849508ba 0x79a1dec0810922 0xbc425f82fb00a6))))) (q (q (q (q (w 0x4f40ae82fb88ba 0xc0c1988535072e 0xd921cbc109092a 0xef41cb81bf837e) (w 0xe5e040849506b2 0xef60ec83150679 0x2041de8411072d 0x1244171849506b2)) (q (w 0x20621c846b0212 0x100c16b813d05f5 0xccc19b83010a6a 0x1254085810707de) (w 0x6fc084849105c6 0x13ba0dfc49506b2 0xe040e083570456 0x12fc1f281410512))) (q (q (w 0x130412283cf075a 0x42c083845d05e2 0xdc429a8301066e 0x12541ac80810666) (w 0x1244084843905c6 0x8ae09d816e8283 0x27401d8141028a 0x14d40ac810d080a)) (q (w 0x120424a80810666 0xdc420184390212 0x12541ac8333066e 0x204084849105c6) (w 0x1040d641418872 0x129c0ac822a85af 0x434202809d0076 0x12541ac8367028a)))) (q (q (q (w 0x162204ec4390212 0x117417884bf0296 0x72c0e382d6821b 0xd9c04e8245021a) (w 0x6fc0a0858f06ca 0xd6404081070216 0x42421c82e3092a 0x422040c4810922)) (q (w 0x3d4066409d899e 0xebc05c8388821b 0x52e0ad85448283 0x101429a809908b5) (w 0xec1bd82050662 0x97c04e84c1028a 0xccc10740998212 0x9f41418099020e))) (q (q (w 0xbc412f84c1013a 0x424180830308ba 0x143c1b2409988d6 0x20424a83590132) (w 0x9141b240818872 0x95c0fa409986b6 0x5c204ec2a90556 0x4ec08d84b302d2)) (q (w 0x20424c803b0896 0x18c033838e8077 0xd740a4836680c7 0x5c607184be8103) (w 0x148424482eb05a1 0x2d401d810905fa 0x12b4244403b869a 0x63c01d849901be)))))))) (q (q (q (q (q (q (q (w 0x15d411a8231016a 0x37421880db00d2 0x96c181809e8077 0xbc4260836704d2) (w 0x6d206dc35908ba 0xd940f282150602 0x1642c6814f0446 0x117417880db0896)) (q (w 0x56c0ae83590212 0xd641b8831508d6 0x5cc24c84950212 0xec23b848102b2) (w 0x3760c2849881b7 0x11dc24a8481094e 0x131a01dc0db0076 0xee084803b07b6))) (q (q (w 0xab206dc1970711 0xe341d340df84ba 0xd940e3833882e7 0x145404f41858602) (w 0xa1c142836f030a 0xec22e82f106b2 0x6fe2b38109092a 0x5640df837f0931)) (q (w 0xbf423b844b0ace 0x28201dc03b04f2 0xd6401f417382e6 0xec06e846b092a) (w 0x143c26b403b8902 0x42424a803b07b6 0xee248810905c2 0xeba01fc34b058d)))) (q (q (q (w 0x3ac19f40dd864a 0x78c0ec833c8213 0x8161248356837f 0x9ba107c1df0a45) (w 0x1232115c3b107be 0x2c406642498672 0x68403d40b18196 0x1a410982250466)) (q (w 0x55c06c83c08343 0x68627381a082af 0x84e17c82f706ad 0x14f2067c0e5019d) (w 0x2ac18f425782b6 0x16c20b425d8236 0xba419082cc84df 0x42c08383ae8507))) (q (q (w 0x16e02d84228553 0xb8e055814d025d 0x842023c06b008d 0xec0b0406b8642) (w 0x84601d852482c3 0x22002c03b0009 0xec00640098076 0xee01d8162801b)) (q (w 0x14d20b1c00507b1 0x115a178c0f901ea 0x27c14542fb870e 0xbf604d84168517) (w 0x58e006800902c5 0x8ca016c02d0355 0x139c1114197832e 0xcce186837e864b))))) (q (q (q (q (w 0x10920cbc06d032d 0xd6c128433784c2 0xd7607a80a084a3 0x16421bdc51d0819) (w 0x15c1c743818312 0xc5c1b943978096 0x2be07380ae8763 0x84a0e3c1c70349)) (q (w 0x3ac17d43bd8236 0xada1e0c0fd05f7 0x3e41b942b78602 0xf7e07783a887b7) (w 0x12fa1f7c03100f5 0xc12134c26904b6 0xbac16641b98372 0x101605f85768807))) (q (q (w 0x4f40abc0e702ad 0x8ae0fc822a8823 0x121a12ec0ad04b9 0x5e41c0441d89a2) (w 0xe06020811882f3 0x109e27580af0955 0x1602017c02f00f9 0xc44189443185ca)) (q (w 0xc4e05581288623 0x14ca1fbc17d07ed 0xb7c15a443985b2 0x11e0918046856b) (w 0xc42091c2f3056d 0x2f407842b785ea 0x11e10d804681e3 0x4b2075c0eb0675)))) (q (q (q (w 0xb6422340ad815a 0xb8422642d9889a 0x47e08f812c8623 0xeca225c0670461) (w 0x2120a6c147029a 0x4aa042c24f0726 0x21c0424393823a 0x86c02383a70462)) (q (w 0xe409e83a90142 0x1e427880f50062 0x46c2b3813701e6 0xea2023c069081e) (w 0x15d4118815d0436 0x216034840f0526 0x1582043c0290469 0x77c2a140a180ea))) (q (q (w 0x3ce11a82db07c2 0xba0efc1c50351 0x3f40b3402f80ce 0x19e07982db0462) (w 0x1a42ba80870109 0xb6101802c810b 0x21e14282190461 0x12a415582590a71)) (q (w 0x57405b84ca81e7 0x1b603683fe8437 0x15920b4c1690539 0x56419940938126) (w 0x136c03481150a3e 0x56c1d9425980d2 0x7dc13282ac8527 0xa7604a841e84cb)))))) (q (q (q (q (q (w 0x9c2199c10508b5 0x14ec24b42718aa2 0xdc407e830687c3 0x23c04684f086e3) (w 0xbcc17a824887ff 0x69400b818a8493 0x65412c41a58356 0x154024838e88af)) (q (w 0x106616e841888bb 0x117a21cc0e10871 0xdbc28f417b82f6 0x4560348115095a) (w 0x92222fc387076d 0x15ea124c48d03fe 0xb32235c2f705ea 0xbd42b843238646))) (q (q (w 0x1541c4447785ee 0x50605b81408903 0x1540a083fb026d 0x6aa244c11b0092) (w 0x15f2246c07d0a9e 0x240cf448f89ce 0x51c18f419f83d2 0xc9c0cd82cc828f)) (q (w 0x1f40098078863f 0xa0c015806a8027 0xc4e0a783128057 0x88c010801707ed) (w 0x8603c807f044e 0x6320c1c1830471 0x128a0c6c1e507e2 0x71a193c219050a)))) (q (q (q (w 0x12e414441c78396 0x2fc0cc82ca8923 0x126610b8222892b 0x117c087404d809a) (w 0x61c180822088bf 0xc0628584088443 0xcac10c82850895 0x164028804904da)) (q (w 0xf62204c3d500aa 0x1c00580030602 0x1e03284b08007 0x43a001c0030865) (w 0x15c195400b807a 0x40c06143018096 0x8ca061c2d3059a 0x54c1b34103869a))) (q (q (w 0x20f2c1e50246 0x98c15642338092 0xc8a166c1f704c7 0x1441e8419b8336) (w 0x9403e42d38082 0x12424040258062 0xd36020848c8647 0x5021b3c0310a05)) (q (w 0xc0c1b541418292 0xb9c18e415382a6 0xf460e2818a86d7 0x4ba115c1f30455) (w 0xab2070c0e301c2 0xd22097c25f0322 0x646104830905de 0x94c0f581d102c5))))) (q (q (q (q (w 0x1c4037818283d7 0x8240b14183847a 0x2542804207840e 0x42c19f4209881a) (w 0x13b4156425385ca 0x1be03783d88613 0xcfe01c80310711 0x11121a4c20b0621)) (q (w 0x7bc18443d989da 0xac0ce430984aa 0xdec221419d8506 0x24a1bdc44108a2) (w 0xdec11e840d00be 0x6dc15783490802 0x6ec10641b783d6 0xd72106c1d10377))) (q (q (w 0xd2609b8135074e 0xc41aa82170002 0x139c03d822309de 0x8f40c7805f0882) (w 0xaf412a843d0472 0xabc21481830022 0x6dc0f581ef041a 0xf40d5400186f6)) (q (w 0x110c11c818f041b 0x82c20084410342 0x6dc0f581ef055e 0xc2422240018002) (w 0x64c0bc40018002 0x89c0d582170332 0x1104273803d0446 0x82c10384010486)))) (q (q (q (w 0x7bc2248309088a 0x422381b704aa 0xb1427383528333 0x51422d41eb831e) (w 0x154c22984c10ad2 0xadc19e810503d6 0x103411084cd02a6 0x7bc21e82430882)) (q (w 0x66422681b704aa 0xac42288001088e 0x514199833c82a7 0x114c26083e90ad2) (w 0x54c0b1819f0532 0x74412a81ef0562 0x111c0cc844d036e 0x7440dd84510002))) (q (q (w 0xabc0dd40018332 0xdec0e881990002 0x9541924001889e 0x58e174819a82a7) (w 0x148a0ccc37106e9 0x130409e83650782 0x1ba0cdc359094e 0xf240c5406f80e2)) (q (w 0x3ce13a80f280e3 0x67e0d583d10351 0x7e00f81d50301 0x3ea0c0c0550465) (w 0x141c0dbc055002a 0x33405a82d48377 0xb5c0d48335031e 0x104a0e8c04105ca))))))) (q (q (q (q (q (q (w 0x144420a41d5812a 0x7ae231844308f6 0x88610a825b04a1 0x15f2119c13d05f5) (w 0xd540cb423980a2 0x4d41ae8136832f 0xe440e481cc847b 0x3f429141c7838e)) (q (w 0xbcc0c641c9894e 0x7361798232831b 0x47a119c2df0651 0xb74245411f8092) (w 0xa66170849a84a3 0x84e109823706ad 0x53c1a080e90985 0x7941368390846f))) (q (q (w 0xf740da83590246 0x9141b441e58756 0x1941cb42af86b6 0x37a158c07f00fa) (w 0xe5c08840df83ee 0xac401c8031071e 0x4fc09e81348223 0xdc02b807a827f)) (q (w 0x83e0ee820e806f 0x22e045808d0981 0x2360ed81d90a45 0xb6a0edc0510845) (w 0x85c0bc42b18586 0x5e61138223042a 0x8215bc38508dd 0x98a010c09500a6)))) (q (q (q (w 0x9fc13d81b503ea 0x77c0d5409d813a 0xfcc1fa83ad067e 0x7341b441df843a) (w 0x66a0e6c3590722 0xcc05841f5843e 0x10f41d083890172 0x56c09081428067)) (q (w 0xc0c12940b186c2 0x5a60b4819c843b 0x1142129c20f0991 0x82622284410412) (w 0x13cc0ec80210819 0x114412f83d9025e 0x82422284490882 0x4be01c81ac8043))) (q (q (w 0x76622982950041 0x8414885730041 0x70c10c82528413 0x8d429184ad0392) (w 0xacc13c828d0462 0x110c03484510136 0xcbc21e84490412 0x7d20e1c1d90042)) (q (w 0xf94049807b0512 0x6241e983ad07f6 0x10f422481a1030e 0x110401e8021053e) (w 0x6b40d58451041e 0x81c2008243007a 0x840e181ef0416 0x644146409383b2))))) (q (q (q (q (w 0x841738435022e 0x1032049c093089e 0x82c200803d091e 0x1104049809b0566) (w 0x1941f740938042 0xd142ab81748323 0xe4409d82ff022e 0xd641b481450422)) (q (w 0x84214809b08a2 0x24c000825503b2 0xefc09f81548003 0x14c10f803306d2) (w 0x87416b807b0096 0x42268041006e 0x24e072845e806f 0x8fa072c339067a))) (q (q (w 0x87c1c8415580be 0x74401b807b0662 0x113418683590082 0x70e0ec84410002) (w 0x5540e184030869 0x113a0aac30d08a2 0x5520e1c0010622 0x55601081c30522)) (q (w 0x7b403e808b0819 0xb4417584350082 0x1a422881d9061a 0x15fa0e4c1550886) (w 0x1a40e480b502da 0x2d60ec81550886 0x25c02580330731 0x1f403d82030116)))) (q (q (q (w 0x4411f805f006e 0xdec0208359053e 0x4226852304f2 0x114405a81c30042) (w 0x1bc11f403383b2 0xdec29182790066 0xce22881d9016a 0x96c0f380530399)) (q (w 0x30c0eb8491006f 0x684019843505d6 0xdb414f843d0892 0x14d40ae8359030a) (w 0x11340e185230042 0x2d422881d90002 0x57401b40338882 0x11403c403783b2))) (q (q (w 0xee4180810f00f6 0x4c405f838d0766 0x6fc11982cb0606 0xdc248820f0b1e) (w 0x57429184410342 0xb6429a818502b6 0x1124019844707d2 0x1134010829f087a)) (q (w 0x11441ac844f0002 0x484109403383b2 0x71c06881e5045a 0x112422181a1050a) (w 0x63c010829f087a 0xc5c1ac82bd0066 0x129c000844d062a 0x4fc1d7404583b2)))))) (q (q (q (q (q (w 0x6ac1fe833f00ea 0x79c15783030662 0x10f422484910402 0xc5418b8021053e) (w 0x8a42538001089a 0x63c0ec8441038e 0x88a022c0450066 0x884260819b0112)) (q (w 0xc0c0918269042a 0xc5418b843d0892 0x12e000844d03b2 0x38c1f580970221) (w 0x6d425f826b073a 0x12c1a082010722 0xc5c14f843d0892 0x84000844d062a))) (q (q (w 0x63c0ec844f038e 0xdbc0ad84410066 0x113c18881d9008a 0xdc29140458002) (w 0x1140ec85350882 0xee4020800a806f 0x6fc0d58303071a 0xdc248808d0b1e)) (q (w 0x57429184410342 0x11429a818502b6 0xa7c21e844906b2 0x422681d90042) (w 0x11440e18033031e 0xde1fb82248017 0x12ec19c80ef0125 0x10c11982cb0296)))) (q (q (q (w 0x111c0c7844d0892 0x2c16c81d907d2 0xcc0f7844f0002 0x10040f7820c8087) (w 0xb64019818f0086 0x10e22780010016 0x26c22081530565 0xd2c1a8852104f2)) (q (w 0xfa416c8043058a 0xcc0c7800b088e 0x84000844d03b2 0x72c2744001889e) (w 0x860de80f28017 0x10b2019c19700d9 0x842a0804f07f6 0x27a010c041012a))) (q (q (w 0x11ba021c16706ee 0x12e23d80458342 0x5840b2830b0145 0x1d4065404f82d6) (w 0x184032825d01f6 0x2ec26582cf02b6 0x46c284841e80db 0x3c407f406f8936)) (q (w 0x57407b831b017a 0x22e0dd83fa8113 0x12ba046c34f01fd 0x3d40ab40938292) (w 0x26e09b8135027e 0x12c409b80f50809 0x19405440a38236 0x85c10a8017038a))))) (q (q (q (q (w 0x13fc03c82ad00fe 0x98402984fd09f2 0x99c2624053812a 0x107a054c50902a2) (w 0x5441a040b58ada 0x2fe12f84d8817b 0x30e09580490b15 0x50204ec38f0139)) (q (w 0x4a4068c40f029e 0x3fe1af849081eb 0x3d608d80f5026d 0x103c1d7848903d9) (w 0x46c0348137016e 0x4462848416816f 0x2de08d8313016d 0xc4c2788489075d))) (q (q (w 0xcf2091c11b081e 0x15b420541298a2e 0xe402a807a827f 0x4a618b81288283) (w 0x14540a4811d0185 0xb7408a40c386b2 0x7e40d64115832a 0x5411741518016)) (q (w 0x31409d4017802e 0x54e08d81ea8277 0xdcc25381e30921 0x54c000415586b2) (w 0x5961fd807a82a7 0x97201ec03d0471 0x154056416782b6 0x4f428b8170815b)))) (q (q (q (w 0xd042c7833b0132 0xd640c285230a6a 0x27e04f8534827b 0x33a0b5c29706f1) (w 0x73c18240cf8156 0x3e407e84ca82db 0x3641e1815e81fb 0x34c0b6808081b3)) (q (w 0x86173802082bf 0x15fc26f82b10109 0x154042c28100d2 0x4e009809c82db) (w 0x10dc000813f0875 0x4a4077803e813b 0x7fc115403f861e 0x5741ed84ca8253))) (q (q (w 0x5c612f84f4827f 0x65e03080650705 0x138408c80230479 0x109c1cf83a5032e) (w 0x57411b82928047 0x2fe05f82b68233 0x3ca011c11b0045 0x1e4132803907f6)) (q (w 0x7a41a340f380fe 0xa0c190819d0076 0x74c1eb419b85d2 0xc840b5816305d2) (w 0x66a01dc42f0076 0x3b201dc03b085e 0x5741d840ed8226 0xcfc013807a8227))))))))) (q (q (q (q (q (q (q (w 0x85c0c383d302f2 0x88c11381e704e6 0x6e2013c2e106a6 0x15c00b416385e6) (w 0x10e0be8042802f 0x27202bc1170139 0xbb404e411785de 0x276059809c82fb)) (q (w 0x77a053c0c5014d 0x15b400740b385ea 0x3e00082b9078a 0x3160a780cf0681) (w 0xea2053c101014d 0x33e01481950282 0x1e404d808f0931 0x23e0c881970706))) (q (q (w 0x692080c3cd033d 0xe3c1e983cd03e6 0x61e01c8031067e 0x1a41c582c109c1) (w 0x46c088419786a2 0x6360fc818c8223 0x6e00e801b01f5 0xa2a0cdc1490725)) (q (w 0x6241d1419d8af2 0x24002800e834b 0x38c0844005801a 0x85409481ac8013) (w 0x3ec1138225002a 0x36207805d0036 0x3e213808f073d 0x89a00ac2470409)))) (q (q (q (w 0x103c007405d8036 0x3e27584ab0236 0x14a2047c3ff044d 0x6dc1fc4035806a) (w 0x142c20941098036 0x6840a9412988de 0x9620dbc3ed036b 0x119c231819505ba)) (q (w 0x1e20dcc3ed036e 0x8a045c40f0116 0x6fe12f805900ba 0x70e20b856d0909) (w 0x3ec0cd814f01b9 0x7fc1ef40dd89e2 0x3a0e2c40f0212 0xb84084824900b6))) (q (q (w 0x42401141c98936 0x103c0dc82bd05c2 0x2d60e181c9016a 0x120dfc40f037d) (w 0x16190816b063e 0x157a0b5c05902e1 0x12c12f82a704f2 0x14dc0e981ef000a)) (q (w 0x15c190817d0076 0x6ea002c1b9016a 0x3c00e800d011e 0x3ec24d84930532) (w 0xa3c1be400d80b6 0x4a40008005036a 0x63419d40058002 0x138c03080d08077))))) (q (q (q (q (w 0xfec154404b8702 0x12e20783810096 0x1194120854909b9 0x23e0ea807c80b7) (w 0x152c02d804100be 0x6dc002846d08ca 0x104a02dc29506da 0x6dc23740b5836e)) (q (w 0x4c063840681a3 0x4e034802f00fa 0x1400980950169 0x118c236845508d2) (w 0x6dc068805b08ca 0x362009c00506d6 0xbe09c81370242 0x42c01780c9011d))) (q (q (w 0x11940348013020e 0x14236846906da 0xa540db805b08c6 0x1ac01580a68027) (w 0xbe0b283ae8057 0xc84002802b06fd 0x160dc829b0026 0x1400981690371)) (q (w 0x132c00381c4800b 0xfec270402b87fa 0x1ae282854080b7 0x47a03ec33708e1) (w 0x9d41d0833f015e 0x68c01b4017802e 0x13c201bc2ab03e2 0x8a047c0fb02ae)))) (q (q (q (w 0x13c40c7801708ee 0x37c2ac82790476 0x1fc01c84a500be 0xf8401b401780b2) (w 0x7c41564017802e 0x5c24b807d02f2 0x1fc01c803101be 0xa7c00285870482)) (q (w 0x104c2c380f2802f 0x5c238846908aa 0x6240074017800a 0x97c04d8077035a) (w 0x12ac08d8059054a 0x694113400f89d6 0xaa01bc559009a 0xe60a5815b061e))) (q (q (w 0x3c0c880e7006d 0x161c25584fb0836 0x75400b811b012a 0x7c15d400f802e) (w 0x5e185809d01da 0x7e20c856d04a1 0x161c01180bf00b9 0x3c207801f057a)) (q (w 0x104c1da846e801f 0x3e002800f08e2 0x7e18b81070861 0x13609584110259) (w 0x4b200ec01d0315 0x760c5801d00aa 0x23202ec189025d 0x17e0ae80f701de)))))) (q (q (q (q (q (w 0x46c2108509093d 0x5240a783ae80fb 0x23601481aa80ff 0x84204dc00302c1) (w 0xc0c1409d8006 0xe001804e814f 0x402027c41d08e1 0x3e4164406380c6)) (q (w 0xe240468136815f 0x5741d783fb067e 0x46c01c81ff0056 0x2540794039881e) (w 0x7fc0048038811b 0x11a01cc04900aa 0xa40cf409582da 0xebc0b9805a816b))) (q (q (w 0x3f402f405b881e 0x64042405f8236 0x130c095846308e2 0x132042c11b0956) (w 0xe40df805300be 0x118c17081ff0056 0x46c04a847908ea 0xae03e800f081e)) (q (w 0x214015804f08f9 0x10a015c07d001e 0x8940fc8279042a 0x4400d805d014e) (w 0x13ec23980e70046 0x11fc17081a10956 0x120c232848704de 0x904207811b0056)))) (q (q (q (w 0xfec1ca401180fa 0x50c13e84b10106 0x103c1b0825702b6 0x12402884c30032) (w 0x232011c11b0256 0x54a015c40f00a2 0xe603e8115001e 0x1602021c11b09c9)) (q (w 0x1f416e80fd01e2 0xcac0a68424809b 0x2422c800707fa 0x7fc084804d0086) (w 0x9242078039093a 0x10e2003c07d05ba 0x64024854701d2 0x1f408d84c30256))) (q (q (w 0x43c01d4009881e 0xedc047803d01ca 0x46c16e8089070e 0x6603e830f0296) (w 0xd8c0f080270039 0x14b409e8097030a 0x22c00c850b06b2 0xebc1e48009081e)) (q (w 0xc3c0a583b30736 0x1f408d82dd0112 0x22420783af0646 0x52c16e84950236) (w 0x3aa00cc07d061e 0x2400c801d81c6 0x11fc18780890296 0x46c0038483090e))))) (q (q (q (q (w 0x1e03e801105ba 0x108a008c0a90849 0xb9c12485630042 0x48a010c07d000e) (w 0x12c03840278046 0x544013814900fe 0x924084802106b2 0x7c02082e707f2)) (q (w 0x9c200fc07d000e 0x164028824503ba 0x150426384d7037a 0x1374020856305ce) (w 0x7c00884f700fa 0x1f400382e70492 0x4414e806a8023 0x158c0364011800e))) (q (q (w 0x1940568146803f 0x46c27880fb00c2 0x14403d805105c6 0x1f42b180410043) (w 0x158c0108416804f 0x1c03e847f0082 0x32a003c011090e 0x49c1e5832b016a)) (q (w 0xb9c04983690766 0xec2008c07d0ac6 0x1a010c107021a 0x1f2003c07d0026) (w 0x6041a440398026 0x46c023806906ce 0x86428a819c8077 0xe2c256810304e6)))) (q (q (q (w 0xb840348567032e 0x11ba01ec19500fa 0x108a006c07d001a 0x124c00684a1004e) (w 0x4fc061805a801b 0xd6428a83670376 0x9e207850b084a 0xe6c00d8035012d)) (q (w 0x66c0c883b300b6 0x4fc11b850b05c2 0xd0a01ac07d06b2 0xea408c8029005a) (w 0x12403984e1026a 0xd6409f803500aa 0x1f4285811b05c2 0xa7c2858425005b))) (q (q (w 0x1c006840f004e 0xd62c38540804f 0x59a017c19b005d 0x138409a80f50172) (w 0x2b4017804900e6 0x8428a80438236 0xd4020856306b2 0x1f4170800d004e)) (q (w 0x52013c00d0a1a 0xa413680cb024a 0x2941c483d5033e 0xb841d783b30792) (w 0x124020807d0ac6 0x1040a885150022 0xa6024807d05c2 0x5bc1dd813b021d))))))) (q (q (q (q (q (q (w 0xa240ac82fd07ce 0x14d41018145020a 0x10fc0fe80bd0a46 0x6cc17a84970856) (w 0xbcc0d880d501ae 0x1c14f800d004e 0x62006c07d05c2 0x740044027853e)) (q (w 0x1f4170802701a6 0x3fc13b4009861e 0x57408981f303f2 0xa7c00482e1007e) (w 0xb840bd800700fa 0x26250800d00fa 0x14341ac85150031 0x340038009053e))) (q (q (w 0x1f4170801e8013 0x2400684a10033 0x7400c850c803b 0x106a004c00d0012) (w 0xbcc24b8493017a 0x11c004c0390012 0x1282006c00903da 0x240068019822a)) (q (w 0x2f4136400d80fa 0x6bc0d9849708c2 0x7b4023401d85e6 0x1a42b0803c803f) (w 0x7c03e819508ee 0x24003800d053e 0xea00fc1db001b 0x36c0d44027805a)))) (q (q (q (w 0x6840a883c707a6 0x52016c07d05c2 0xa4204811d0382 0x1540d08011005a) (w 0x14540bf804900a2 0xd6402081510042 0x46013807d05c2 0x44010c0a10ad5)) (q (w 0x14420d807d05c2 0x144003829f084a 0x1e004800d003e 0xc9c0e381870059) (w 0xb840d0835902fe 0x109403e819508ee 0x12400f8021000e 0x24006805500a2))) (q (q (w 0x1f4009807d05c2 0x2603a8062800f 0x1ba006c21b0085 0x7ec0d34007800e) (w 0xe6c005c00b012e 0x24c1f8815e8023 0x7b401980b708ba 0x119400784628027)) (q (w 0x3c23d401f80fa 0x26a010c48500fa 0x12ac0a28175002e 0xa7c02b846f096a) (w 0x84003848b02fa 0x8600284a0802f 0x108a00bc045002d 0x9e00b848505a6))))) (q (q (q (q (w 0x2740a284ab08dd 0x1c14f813b096a 0x19a00bc017004e 0x9f404f40278282) (w 0xb3429f8199060e 0x604045402986b2 0xa41b383f307ea 0xa61ac813f046e)) (q (w 0x13ac12f8191006d 0x105c11b801f00b2 0xa200fc0170a16 0x1040628563001a) (w 0xd32006c07d05ce 0x14ec13c82a30542 0xb9c006847508c2 0x5c003832f00fa))) (q (q (w 0x3600b8111003e 0xd6428b82f10199 0x5d40b984d2803f 0xbf40cd8191028a) (w 0x104c2c384ab00ae 0x8dc285829f000e 0x3400b8359027e 0x3600b850b0836)) (q (w 0x142c20d8587005d 0x7c062811b015a 0x1f42b182e7002e 0x2a006c00d0082) (w 0xa1c145839b0062 0x4641958025019e 0x12404384e1004e 0x159c09f847f00aa)))) (q (q (q (w 0x142c023823700d2 0x1c1978359012a 0x2e207800d002e 0xd6408c80110515) (w 0x15c26a4011846e 0x940488011087e 0xea406782870062 0x21c270802702b2)) (q (w 0x159c09f80550092 0xd64285804700d2 0x103c005829f065e 0x2e0068017000e) (w 0x4c17a84bd08fd 0x4603e8563065e 0x7b422e83e30039 0x6842b180330026))) (q (q (w 0x2c008829f00fa 0xcbc006836d002e 0x14286400b800e 0x2c00b800d80fa) (w 0x1054007807c8017 0x106a007c4850056 0xdcc16381310ab6 0xbe417a82f708fe)) (q (w 0x1f400582dd001e 0x5d40018176801f 0x11bc2558145022e 0xa7c1b682bd096a) (w 0x3c005800700ae 0x8a001c07d0042 0x46c289400f8292 0x440a080dc8023)))))) (q (q (q (q (w 0x22411b83590aba 0x4e03e811b05ba 0x7dc15281630721 0xfec03b801b035a) (w 0xebc008808b0026 0x8dc08d82dd0112 0x1f400783590aba 0x11740b580c0801f)) (q (w 0xa8c09880790092 0xef429a8495058e 0xbd417b84610a76 0xb7400782f30366) (w 0x3e03e83590aba 0xe4429182bf0029 0x7ec1e781630132 0x6c0d481ad0326))) (q (q (w 0x22c1fd8077012e 0xecc1d780130736 0x46c16e80890336 0xd642ae850b046e) (w 0xc64125401380fa 0x24c0a580b1039e 0x16400881490102 0x1574007847f0026)) (q (w 0x46c04482370a16 0xcbc1ac807d05ba 0x3e00380030016 0x51417a855502e9) (w 0x142c17e84f10026 0x73c12781548023 0x24c0ad80b104ae 0x11a42a381490102)))) (q (q (q (w 0x4402c80550092 0x46c04482370aba 0xd6403e82dd065e 0x1c007829f00ae) (w 0xc00680030016 0x3600284248007 0x1f2002c005092d 0x115c00c400f822a)) (q (w 0x28a008c07d05ba 0x3ec278814101ce 0x65423b832d00d2 0x46008807d0336) (w 0x8640f180af0165 0x12b4297851f06a2 0x1f4196819505ba 0x3c00880550012))) (q (q (w 0xb740d08195065e 0x1c001824d00fa 0x11ac03640038016 0xc72003c07d0176) (w 0x1a004c0ab01c2 0x1e03e82dd0ac6 0x4cc15a80f101b1 0x104010819b00fa)) (w 0x1c00282dd0012 0x16001800b00fa 0x1f400380510019 0x4001800b000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2516781 : (runProg 5 (evenMask 217) (s2516781,get4 s2516781 0) p2516781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516781 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u36 Z2029 36),(R Z3901 u90 90),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z639 u5 5) u15 15),Z2388,Z4136,(R (R Z639 u5 5) u15 15)⟩,⟨(R u85 Z1166 85),Z2767,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3263 u123 123) u125 125),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3958 u78 78) u124 124),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2437,(R Z4167 u126 126),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2837,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z1822 36),Z3491,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),(R (R Z4039 u90 90) u106 106),(R u36 (R u12 Z161 12) 36)⟩,⟨Z959,Z2610,Z959,Z959⟩,⟨(R u21 Z1458 21),(R Z2906 u128 128),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3602,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z2342,(R Z4100 u126 126),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u21 Z1077 21),(R u36 Z2664 36),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R u57 Z3118 57),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u37 Z1971 37),Z3747,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2051,(R Z3942 u78 78),(R u65 Z27 65)⟩,⟨Z677,(R Z2404 u15 15),Z4149,Z677⟩,⟨Z1194,(R u114 Z2791 114),Z1194,Z1194⟩,⟨(R u36 Z1727 36),Z3321,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u1 Z104 1),Z2170,(R Z3984 u90 90),(R u1 Z104 1)⟩,⟨Z883,(R (R (R Z2458 u44 44) u64 64) u176 176),Z883,Z883⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2850,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z3505,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z2284 37),(R Z4044 u90 90),(R u12 Z462 12)⟩,⟨Z995,(R (R Z2618 u59 59) u179 179),Z995,Z995⟩,⟨Z1507,(R Z2911 u128 128),Z1507,Z1507⟩,⟨(R u37 Z1908 37),Z3635,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z2346,(R Z4118 u106 106),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u21 Z1083 21),(R u114 Z2674 114),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u101 Z1985 101),Z3756,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨Z35,(R Z2060 u100 100),(R Z3948 u78 78),Z35⟩,⟨Z777,(R u79 Z2415 79),(R Z4157 u124 124),Z777⟩,⟨(R Z1206 u32 32),Z2812,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u36 Z1770 36),Z3328,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4008,(R u36 (R u12 Z150 12) 36)⟩,⟨(R Z908 u50 50),Z2476,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u27 Z1358 27),Z2862,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u37 Z1880 37),Z3522,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R u12 Z471 12),(R Z2299 u173 173),(R (R Z4048 u90 90) u126 126),(R u12 Z471 12)⟩,⟨Z1022,(R Z2643 u113 113),Z1022,Z1022⟩,⟨Z1519,(R u57 Z2926 57),Z1519,Z1519⟩,⟨(R u101 Z1933 101),Z3663,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u79 Z556 79),Z2354,(R Z4123 u106 106),(R u79 Z556 79)⟩,⟨(R u21 Z1131 21),Z2700,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u36 Z2016 36),Z3817,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z2076 57),(R Z3954 u78 78),(R u1 Z43 1)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2425,Z4161,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u96 Z1228 96),Z2823,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z1775 36),Z3471,(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z2217 u105 105) u123 123),Z4029,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u27 Z944 27),(R Z2511 u50 50),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2880 u64 64) u184 184),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1892 101),Z3546,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u12 Z475 12),Z2333,Z4084,(R u12 Z475 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2652,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1553,(R u57 Z3106 57),Z1553,Z1553⟩,⟨(R u37 Z1960 37),Z3670,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2382,Z4129,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1142 21),(R u37 (R u21 Z2720 21) 37),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2023 36),Z3854,(R u36 Z2023 36),(R u36 Z2023 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z2030 36),Z3905,(R u65 Z22 65)⟩,⟨(R (R Z640 u5 5) u15 15),Z2390,Z4137,(R (R Z640 u5 5) u15 15)⟩,⟨(R u85 Z1168 85),Z2768,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3317,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3959 u78 78) u126 126),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2439,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2838,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u36 Z1831 36),Z3495,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z353,Z2276,(R Z4040 u90 90),Z353⟩,⟨(R Z983 u91 91),Z2613,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1470 u157 157),(R Z2907 u128 128),(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨Z1905,Z3610,Z1905,Z1905⟩⟩,⟨⟨(R u12 Z516 12),Z2343,(R Z4114 u106 106),(R u12 Z516 12)⟩,⟨(R u21 Z1078 21),Z2665,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u96 Z1583 96),Z3178,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u37 Z1972 37),Z3749,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2057,(R Z3943 u78 78),(R u65 Z31 65)⟩,⟨Z683,(R Z2406 u15 15),(R Z4152 u126 126),Z683⟩,⟨Z1195,(R u114 Z2792 114),Z1195,Z1195⟩,⟨(R Z1737 u50 50),Z3322,(R Z1737 u50 50),(R Z1737 u50 50)⟩⟩,⟨⟨(R u65 Z130 65),Z2181,(R Z3996 u106 106),(R u65 Z130 65)⟩,⟨Z894,(R (R (R Z2460 u44 44) u64 64) u176 176),Z894,Z894⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2856,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3517,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨(R u12 Z463 12),(R u37 Z2285 37),(R Z4045 u90 90),(R u12 Z463 12)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2619 u59 59) u179 179),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1510,(R u57 Z2923 57),Z1510,Z1510⟩,⟨(R u37 Z1910 37),Z3639,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u27 Z528 27),Z2348,(R Z4119 u106 106),(R u27 Z528 27)⟩,⟨(R u21 Z1085 21),(R u114 Z2677 114),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u96 Z1637 96),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u101 Z1986 101),Z3769,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z2067 57),(R (R Z3950 u78 78) u106 106),(R u1 Z37 1)⟩,⟨(R u12 Z788 12),(R u79 Z2417 79),(R Z4158 u126 126),(R u12 Z788 12)⟩,⟨(R u96 Z1223 96),Z2813,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u36 Z1771 36),Z3443,(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4014 u126 126),(R u36 Z151 36)⟩,⟨(R u114 Z922 114),(R Z2485 u128 128),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2863,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1885 37),Z3524,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R u12 Z472 12),(R u101 Z2304 101),(R Z4049 u90 90),(R u12 Z472 12)⟩,⟨(R u21 Z1046 21),(R (R Z2644 u113 113) u123 123),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1520,(R u57 Z2927 57),Z1520,Z1520⟩,⟨(R u101 Z1934 101),Z3665,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u12 Z566 12),(R (R (R Z2378 u78 78) u106 106) u126 126),Z4124,(R u12 Z566 12)⟩,⟨(R u21 Z1133 21),(R u37 (R u21 Z2710 21) 37),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u36 Z2017 36),Z3820,(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z2080 57),(R Z3955 u78 78),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u79 Z2427 79),(R Z4163 u126 126),(R u96 (R u79 Z813 79) 96)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2824,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1808,Z3473,Z1808,Z1808⟩⟩,⟨⟨(R u12 Z158 12),(R Z2218 u105 105),(R Z4032 u126 126),(R u12 Z158 12)⟩,⟨(R u27 Z945 27),(R u114 (R Z2590 u113 113) 114),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124),(R (R Z2881 u64 64) u184 184),(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124),(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124)⟩,⟨(R u101 Z1895 101),Z3548,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z478,Z2335,Z4086,Z478⟩,⟨(R u85 Z1064 85),(R u36 Z2653 36),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u27 Z1566 27),(R u57 Z3111 57),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z1961 37),Z3706,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2383,(R Z4131 u126 126),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1143 21),(R u101 (R u85 Z2736 85) 101),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2024 36),Z3866,(R u36 Z2024 36),(R u36 Z2024 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2031,Z3913,(R u65 Z23 65)⟩,⟨(R (R Z642 u5 5) u15 15),Z2394,(R Z4139 u126 126),(R (R Z642 u5 5) u15 15)⟩,⟨Z1182,(R Z2776 u50 50),Z1182,Z1182⟩,⟨Z1712,Z3318,Z1712,Z1712⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3960 u78 78),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2450,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1296,Z2840,Z1296,Z1296⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3498,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩⟩,⟨⟨Z370,(R u37 Z2278 37),(R Z4041 u90 90),Z370⟩,⟨Z989,(R (R Z2615 u59 59) u179 179),Z989,Z989⟩,⟨Z1500,(R Z2909 u128 128),Z1500,Z1500⟩,⟨(R u37 Z1906 37),Z3613,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z2344,(R Z4115 u106 106),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u21 Z1080 21),(R u36 Z2666 36),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u37 Z1974 37),Z3752,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2058 u100 100),(R (R Z3944 u78 78) u90 90),(R u65 Z32 65)⟩,⟨Z684,(R u79 Z2412 79),Z4154,Z684⟩,⟨Z1201,Z2806,Z1201,Z1201⟩,⟨(R (R Z1760 u100 100) u106 106),Z3325,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨(R u36 Z148 36),Z2183,Z3998,(R u36 Z148 36)⟩,⟨Z897,(R (R (R Z2461 u44 44) u64 64) u176 176),Z897,Z897⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2858,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),Z3519,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩⟩,⟨⟨Z469,(R u37 Z2287 37),(R Z4046 u90 90),Z469⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2641 u113 113) u123 123),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1517,(R u57 Z2924 57),Z1517,Z1517⟩,⟨(R u37 Z1911 37),Z3641,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u27 Z532 27),Z2351,(R Z4120 u106 106),(R u27 Z532 27)⟩,⟨Z1128,Z2680,Z1128,Z1128⟩,⟨(R u96 Z1640 96),Z3211,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u101 Z1987 101),Z3773,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z2070 57),(R Z3951 u78 78),(R u1 Z38 1)⟩,⟨(R u12 Z790 12),(R u79 Z2418 79),(R Z4159 u126 126),(R u12 Z790 12)⟩,⟨(R u96 Z1225 96),Z2814,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u36 Z1773 36),Z3445,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4017 u90 90),(R u36 Z154 36)⟩,⟨Z936,(R Z2486 u128 128),Z936,Z936⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2869,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3525,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u12 Z473 12),Z2329,(R Z4081 u106 106),(R u12 Z473 12)⟩,⟨(R u21 Z1048 21),(R (R Z2646 u113 113) u123 123),(R u21 Z1048 21),(R u21 Z1048 21)⟩,⟨(R Z1521 u32 32),(R u57 Z2928 57),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u101 Z1938 101),Z3666,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z2379 u78 78) u126 126),Z4127,(R u12 Z567 12)⟩,⟨(R u21 Z1140 21),(R u37 (R u21 Z2716 21) 37),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2019,Z3821,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2086,(R Z3956 u78 78),(R u1 Z45 1)⟩,⟨(R u96 Z823 96),(R u79 Z2428 79),Z4164,(R u96 Z823 96)⟩,⟨(R u57 Z1242 57),Z2829,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1813 u100 100),Z3475,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z2219 u105 105) u123 123),(R Z4036 u90 90),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u27 Z954 27),Z2594,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u21 Z1449 21),(R (R Z2884 u64 64) u184 184),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1896 101),Z3598,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z479,Z2340,Z4092,Z479⟩,⟨(R u85 Z1073 85),(R u36 Z2655 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u27 Z1571 27),(R u57 Z3112 57),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z1969 37),Z3742,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2385,Z4132,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1144 21),(R u101 (R u85 Z2742 85) 101),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2025,Z3868,Z2025,Z2025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2045,(R Z3941 u78 78),(R u65 Z26 65)⟩,⟨Z674,Z2399,Z4140,Z674⟩,⟨Z1189,(R Z2778 u50 50),Z1189,Z1189⟩,⟨(R u36 Z1723 36),Z3319,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3983 u90 90),(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1305,Z2849,Z1305,Z1305⟩,⟨(R (R (R u36 Z1840 36) u44 44) u164 164),Z3500,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R u36 Z1840 36) u44 44) u164 164)⟩⟩,⟨⟨(R Z429 u137 137),(R u37 Z2281 37),(R Z4043 u90 90),(R Z429 u137 137)⟩,⟨Z992,(R (R Z2616 u59 59) u179 179),Z992,Z992⟩,⟨Z1506,(R Z2910 u128 128),Z1506,Z1506⟩,⟨(R u37 Z1907 37),Z3632,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u12 Z521 12),Z2345,(R Z4117 u106 106),(R u12 Z521 12)⟩,⟨(R u21 Z1081 21),(R u36 Z2667 36),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 Z1588 96),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z1983 u167 167),Z3754,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2059 u100 100),(R Z3947 u78 78),(R (R u65 Z34 65) u69 69)⟩,⟨Z687,Z2414,Z4155,Z687⟩,⟨(R Z1203 u32 32),Z2811,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1765,Z3327,Z1765,Z1765⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4000,(R u12 Z149 12)⟩,⟨(R Z906 u50 50),Z2472,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2859,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1876 37),Z3521,(R u37 Z1876 37),(R u37 Z1876 37)⟩⟩,⟨⟨(R u12 Z470 12),(R u37 Z2291 37),(R (R Z4047 u90 90) u124 124),(R u12 Z470 12)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2642 u113 113) u123 123),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1518,(R u57 Z2925 57),Z1518,Z1518⟩,⟨(R u37 Z1913 37),Z3661,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u79 Z551 79),Z2353,(R (R Z4122 u106 106) u126 126),(R u79 Z551 79)⟩,⟨(R u21 Z1130 21),(R u114 Z2686 114),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u96 Z1653 96),Z3231,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2011,Z3810,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2074 57),(R Z3952 u78 78),(R u1 Z39 1)⟩,⟨(R (R Z801 u15 15) u32 32),Z2420,Z4160,(R (R Z801 u15 15) u32 32)⟩,⟨(R u96 Z1226 96),Z2815,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z1774 36),Z3447,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨(R u12 Z155 12),Z2201,(R Z4023 u106 106),(R u12 Z155 12)⟩,⟨(R u27 Z941 27),(R Z2487 u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2875,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1891 101),Z3545,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u12 Z474 12),Z2332,(R Z4082 u106 106),(R u12 Z474 12)⟩,⟨(R u21 Z1052 21),Z2647,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z1524 u32 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨Z1958,Z3668,Z1958,Z1958⟩⟩,⟨⟨(R u12 Z570 12),(R (R (R Z2381 u78 78) u106 106) u126 126),Z4128,(R u12 Z570 12)⟩,⟨(R u21 Z1141 21),(R u37 (R u21 Z2719 21) 37),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u36 Z2022 36),Z3823,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2135,(R Z3957 u78 78),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2435,(R (R Z4165 u124 124) u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1245 57),Z2830,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1814 u100 100),Z3488,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z2222 u105 105) u123 123),(R Z4037 u90 90),(R u36 Z160 36)⟩,⟨(R u27 Z956 27),Z2606,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u21 Z1452 21),(R (R Z2885 u64 64) u184 184),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u101 Z1901 101),Z3601,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z512,Z2341,Z4095,Z512⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2656,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u57 Z3117 57),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u37 Z1970 37),Z3746,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2387,Z4135,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R Z1154 u151 151),Z2753,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z3261 u125 125) u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2028 36),Z3899,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2516781 ok2516781)
