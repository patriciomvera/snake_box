import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2074425 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030849681) (lf 60480052543558) (lf 57349)) (node (lf 11745239183) (lf 12685107381) (lf 2056419) (lf 11745239183)) (node (lf 1794203) (lf 1794255) (lf 3244331) (lf 1794203)) (node (lf 97318121824393) (lf 1108004270019068102) (lf 1474612) (lf 97318121824393))) (node (node (lf 13221568645) (lf 12550840499) (lf 1639371844329504812) (lf 13221568645)) (node (lf 3025491222364862709779) (lf 35738356260913) (lf 17248936127) (lf 3025491222364862709779)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 3293515) (lf 35736342700049)) (node (lf 3020201997) (lf 1126020867820241050) (lf 131956697071716) (lf 3020201997))) (node (node (lf 11208417415) (lf 3422871575) (lf 16175194319) (lf 11208417415)) (node (lf 1237015) (lf 6778626117) (lf 3260675) (lf 1237015)) (node (lf 10773348923201055662084) (lf 6510223439) (lf 3342701) (lf 10773348923201055662084)) (node (lf 4228243495) (lf 53332555735073) (lf 4228243495) (lf 4228243495))) (node (node (lf 92918464454791) (lf 8254890043) (lf 9445818464107209818288) (lf 92918464454791)) (node (lf 1253401) (lf 118211393151111) (lf 3326235) (lf 1253401)) (node (lf 6912598055) (lf 712787) (lf 105563317338136) (lf 6912598055)) (node (lf 1450033) (lf 15504023779) (lf 1450033) (lf 1450033)))) (node (node (node (lf 1106053) (lf 106114751766673) (lf 9076870068535266394310) (lf 1106053)) (node (lf 13892968591) (lf 12685058221) (lf 1859763) (lf 13892968591)) (node (lf 120956615032972) (lf 6241787981) (lf 3178813) (lf 120956615032972)) (node (lf 8560081976655523119240) (lf 1108003719927611542) (lf 126456722931776) (lf 8560081976655523119240))) (node (node (lf 1105927) (lf 32988906012708) (lf 132507057627309) (lf 1105927)) (node (lf 3556941843) (lf 35738289143856) (lf 140754267521214) (lf 3556941843)) (node (lf 1297071879269580816) (lf 7449747535) (lf 3277149) (lf 1297071879269580816)) (node (lf 11879686285) (lf 1567305453124927564) (lf 1966192) (lf 11879686285))) (node (node (lf 1122313) (lf 3355754518) (lf 16040714415) (lf 1122313)) (node (lf 47830433718279) (lf 6778560517) (lf 3350935) (lf 47830433718279)) (node (lf 99517145063557) (lf 7584096337) (lf 3342703) (lf 99517145063557)) (node (lf 7449600047) (lf 53332488618016) (lf 7449600047) (lf 7449600047))) (node (node (lf 92919001325701) (lf 12819341499) (lf 811091) (lf 92919001325701)) (node (lf 17593863946248) (lf 4765294601) (lf 3195173) (lf 17593863946248)) (node (lf 127004935774343) (lf 14430134419) (lf 126454038577176) (lf 127004935774343)) (node (lf 35737416605737) (lf 59380406698020) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 2483101701) (lf 132503030800529) (lf 132506789404901) (lf 2483101701)) (node (lf 792713258540826760) (lf 4362592303) (lf 2023655) (lf 792713258540826760)) (node (lf 10403111055) (lf 14027432133) (lf 3326269) (lf 10403111055)) (node (lf 163831125229612) (lf 15034163352) (lf 125358687682646) (lf 163831125229612))) (node (node (lf 2617434119) (lf 103916265447589) (lf 1957999) (lf 2617434119)) (node (lf 3556941829) (lf 141300197728433) (lf 17248952513) (lf 3556941829)) (node (lf 29140078370853) (lf 7449862223) (lf 3293535) (lf 29140078370853)) (node (lf 15906218149) (lf 53332690034775) (lf 15906218149) (lf 15906218149))) (node (node (lf 22541666164741) (lf 101716973658265) (lf 62129789829200) (lf 22541666164741)) (node (lf 10256777027746147745798) (lf 1630279) (lf 3195157) (lf 10256777027746147745798)) (node (lf 125905692565637) (lf 123709085573265) (lf 3309947) (lf 125905692565637)) (node (lf 11879702671) (lf 1153045214430691536) (lf 11879702671) (lf 11879702671))) (node (node (lf 95117487743109) (lf 1548349) (lf 2023669) (lf 95117487743109)) (node (lf 972861642219094152) (lf 4698177544) (lf 3162407) (lf 972861642219094152)) (node (lf 22542605918217) (lf 6174687252) (lf 105564391079976) (lf 22542605918217)) (node (lf 62126769446953) (lf 9003074085041039229092) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 131957033582760) (lf 4630814725)) (node (lf 936845489248239752) (lf 1581247) (lf 8255135803) (lf 936845489248239752)) (node (lf 10335993998) (lf 14832738501) (lf 3162443) (lf 10335993998)) (node (lf 3288703013) (lf 6241869851) (lf 125359358771296) (lf 3288703013))) (node (node (lf 10134560903) (lf 9002857885867424759956) (lf 1648378493358686254) (lf 10134560903)) (node (lf 10268876933) (lf 1153027620231119024) (lf 3187075) (lf 10268876933)) (node (lf 55528088969221) (lf 16040714439) (lf 3309923) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 1843297) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 2751602697) (lf 105565532782744) (lf 141303419363537) (lf 2751602697)) (node (lf 14429659287) (lf 5839052807) (lf 3277079) (lf 14429659287)) (node (lf 3154452519) (lf 132505178579089) (lf 126453501706256) (lf 3154452519)) (node (lf 12819226767) (lf 140752589619408) (lf 12819226767) (lf 12819226767))) (node (node (lf 13758472325) (lf 1423171021246464044) (lf 2007219) (lf 13758472325)) (node (lf 155037179535378) (lf 745549) (lf 3309863) (lf 155037179535378)) (node (lf 22542538801160) (lf 52232641372183) (lf 1376296) (lf 22542538801160)) (node (lf 97318524493969) (lf 9003074085041038983332) (lf 97318524493969) (lf 97318524493969))))) (node (node (node (node (lf 155653) (lf 106114751766697) (lf 60480052543526) (lf 155653)) (node (lf 13892722831) (lf 106115557138605) (lf 2056403) (lf 13892722831)) (node (lf 12550627475) (lf 14631420108) (lf 3260715) (lf 12550627475)) (node (lf 101716168335497) (lf 972895731106496662) (lf 117660629778496) (lf 101716168335497))) (node (node (lf 11074117765) (lf 12148170899) (lf 1639370194458083372) (lf 11074117765)) (node (lf 7748434236364146507923) (lf 35738356260897) (lf 140754267586798) (lf 7748434236364146507923)) (node (lf 53328528744465) (lf 1695823) (lf 3342667) (lf 53328528744465)) (node (lf 7315234853) (lf 1810525) (lf 1867876) (lf 7315234853))) (node (node (lf 13355901063) (lf 4228177943) (lf 16175194287) (lf 13355901063)) (node (lf 1677910035) (lf 827461) (lf 3293443) (lf 1677910035)) (node (lf 10773348927599370608644) (lf 7583965263) (lf 3260783) (lf 10773348927599370608644)) (node (lf 3154436111) (lf 53332622934096) (lf 3154436111) (lf 3154436111))) (node (node (lf 92919001325703) (lf 4228341787) (lf 9445818464106941382832) (lf 92919001325703)) (node (lf 18143619768341) (lf 127008023044231) (lf 3211553) (lf 18143619768341)) (node (lf 6912532487) (lf 745555) (lf 117657945423896) (lf 6912532487)) (node (lf 35737416622121) (lf 1876069) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 132504104607917) (lf 9076870068535266394278) (lf 9798992004)) (node (lf 927837190414786694) (lf 864795044787683500) (lf 1728691) (lf 927837190414786694)) (node (lf 120958896783508) (lf 7315529805) (lf 3195197) (lf 120958896783508)) (node (lf 8560118009301034123400) (lf 123709622509721) (lf 131954281152576) (lf 8560118009301034123400))) (node (node (lf 1543577607) (lf 32988906012692) (lf 130307497500845) (lf 1543577607)) (node (lf 29138736029701) (lf 35738289143840) (lf 140753999085758) (lf 29138736029701)) (node (lf 1297089471455625232) (lf 6375989319) (lf 3342685) (lf 1297089471455625232)) (node (lf 15906250925) (lf 15101305051) (lf 15906250925) (lf 15906250925))) (node (node (lf 22541666164743) (lf 4161060886) (lf 1080995317645164718) (lf 22541666164743)) (node (lf 5838675991) (lf 125907840311429) (lf 3211529) (lf 5838675991)) (node (lf 125906229469349) (lf 6510223377) (lf 3252619) (lf 125906229469349)) (node (lf 4058562945784431820814) (lf 123709890961617) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 92919001391241) (lf 12685107355) (lf 811059) (lf 92919001391241)) (node (lf 17593863929864) (lf 5436399625) (lf 3227941) (lf 17593863929864)) (node (lf 95668787273862) (lf 14698569875) (lf 131951596797976) (lf 95668787273862)) (node (lf 26941055115281) (lf 55531914428452) (lf 26941055115281) (lf 26941055115281)))) (node (node (node (lf 4630585349) (lf 132504104607889) (lf 128108608659625) (lf 4630585349)) (node (lf 936828446616682632) (lf 1432179870104240174) (lf 2023639) (lf 936828446616682632)) (node (lf 12819062935) (lf 14832771277) (lf 3277119) (lf 12819062935)) (node (lf 1433773) (lf 1794139) (lf 126458199326806) (lf 1433773))) (node (node (lf 4764917767) (lf 101716973625493) (lf 62129856897103) (lf 4764917767)) (node (lf 10182836929063844724740) (lf 869299194305118384) (lf 17248821441) (lf 10182836929063844724740)) (node (lf 55528357437477) (lf 14027448519) (lf 3318163) (lf 55528357437477)) (node (lf 12684992653) (lf 53332690001999) (lf 12684992653) (lf 12684992653))) (node (node (lf 1677795333) (lf 106115288604825) (lf 62129789599792) (lf 1677795333)) (node (lf 10268893331) (lf 5839118407) (lf 3227925) (lf 10268893331)) (node (lf 125906229436549) (lf 132505178595473) (lf 3342715) (lf 125906229436549)) (node (lf 16040468655) (lf 123709823844560) (lf 16040468655) (lf 16040468655))) (node (node (lf 11611021453) (lf 35738222026805) (lf 2056437) (lf 11611021453)) (node (lf 972878684850667668) (lf 5369282568) (lf 3211559) (lf 972878684850667668)) (node (lf 26940786663433) (lf 5503483924) (lf 117659019165736) (lf 26940786663433)) (node (lf 62125695639569) (lf 8707908163813707907236) (lf 62125695639569) (lf 62125695639569)))) (node (node (node (lf 9463472261) (lf 3557187603) (lf 1941613) (lf 9463472261)) (node (lf 1543675923) (lf 1564859) (lf 207815952777274) (lf 1543675923)) (node (lf 12751945878) (lf 15906480325) (lf 3195211) (lf 12751945878)) (node (lf 4094042157) (lf 6376087635) (lf 126458870415456) (lf 4094042157))) (node (node (lf 13355786375) (lf 9002839869819446395028) (lf 16175194343) (lf 13355786375)) (node (lf 12147957909) (lf 1153027620096901296) (lf 3195139) (lf 12147957909)) (node (lf 55528894341157) (lf 13893165199) (lf 3342691) (lf 55528894341157)) (node (lf 3288719399) (lf 53332690051153) (lf 3288719399) (lf 3288719399))) (node (node (lf 2751668233) (lf 1531963) (lf 9445818464107210014928) (lf 2751668233)) (node (lf 118207768879239) (lf 6912794631) (lf 3293463) (lf 118207768879239)) (node (lf 2751782919) (lf 132506252353681) (lf 1179664) (lf 2751782919)) (node (lf 16040583343) (lf 1859683) (lf 16040583343) (lf 16040583343))) (node (node (lf 13758734477) (lf 1423172670715232300) (lf 2056439) (lf 13758734477)) (node (lf 155037179789339) (lf 745551) (lf 3326247) (lf 155037179789339)) (node (lf 26391030841352) (lf 51682885648454) (lf 105565196386356) (lf 26391030841352)) (node (lf 132503030849705) (lf 1892455) (lf 132503030849705) (lf 132503030849705))))) (node (node (node (node (lf 155655) (lf 97318390276241) (lf 56631426072614) (lf 155655)) (node (lf 11745222791) (lf 12953559221) (lf 2056371) (lf 11745222791)) (node (lf 12684845197) (lf 1679437) (lf 3309867) (lf 12684845197)) (node (lf 128104447402121) (lf 1108004270019068054) (lf 123158187999296) (lf 128104447402121))) (node (node (lf 13221666949) (lf 1482805) (lf 132507057823949) (lf 13221666949)) (node (lf 1220629) (lf 35738356162593) (lf 1153058960071049406) (lf 1220629)) (node (lf 53330676293657) (lf 5436465223) (lf 3178845) (lf 53330676293657)) (node (lf 7315365933) (lf 6510321755) (lf 131956831289446) (lf 7315365933))) (node (node (lf 13356032135) (lf 4161159206) (lf 16040911055) (lf 13356032135)) (node (lf 47830433718291) (lf 565253) (lf 3318163) (lf 47830433718291)) (node (lf 99517413531813) (lf 6510223437) (lf 3285391) (lf 99517413531813)) (node (lf 7449468967) (lf 53332622934048) (lf 7449468967) (lf 7449468967))) (node (node (lf 84122371432581) (lf 8254906427) (lf 9445818463007429755056) (lf 84122371432581)) (node (lf 17593863946260) (lf 126457663250566) (lf 3244321) (lf 17593863946260)) (node (lf 10847144907794660253702) (lf 679955) (lf 123155503644696) (lf 10847144907794660253702)) (node (lf 62125695688745) (lf 55531981545509) (lf 62125695688745) (lf 62125695688745)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 9076870068535266164902) (lf 1089541)) (node (lf 2951695233922430500872) (lf 1564735) (lf 9224480056518695862450) (lf 2951695233922430500872)) (node (lf 120958896783500) (lf 6241755205) (lf 3244349) (lf 120958896783500)) (node (lf 8560118009301034107016) (lf 15034163414) (lf 1572928) (lf 8560118009301034107016))) (node (node (lf 2617319431) (lf 29140413874196) (lf 131957301805228) (lf 2617319431)) (node (lf 1677893637) (lf 35738289045536) (lf 137455464202430) (lf 1677893637)) (node (lf 1297089473536073744) (lf 7449731143) (lf 3211615) (lf 1297089473536073744)) (node (lf 12684992677) (lf 15101305037) (lf 12684992677) (lf 12684992677))) (node (node (lf 1677795335) (lf 106115288703145) (lf 1974385) (lf 1677795335)) (node (lf 5838659603) (lf 13691822212) (lf 3211535) (lf 5838659603)) (node (lf 99517413499013) (lf 7583965201) (lf 3187075) (lf 99517413499013)) (node (lf 11879702695) (lf 141302345474265) (lf 11879702695) (lf 11879702695))) (node (node (lf 756683911430455428) (lf 12819325083) (lf 679987) (lf 756683911430455428)) (node (lf 119309428007061) (lf 5436383241) (lf 3309861) (lf 119309428007061)) (node (lf 1384489) (lf 6241689621) (lf 1245208) (lf 1384489)) (node (lf 62126769446957) (lf 59380406452260) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 132506789404841) (lf 2483200005)) (node (lf 936845489248256140) (lf 12953575611) (lf 16577781975) (lf 936845489248256140)) (node (lf 12819062927) (lf 15906513101) (lf 3326271) (lf 12819062927)) (node (lf 12483674284) (lf 6376104027) (lf 131955757547606) (lf 12483674284))) (node (node (lf 4765048839) (lf 6936804533563976614036) (lf 1648379043718676558) (lf 4765048839)) (node (lf 99516071190675) (lf 1153027620231151800) (lf 141303352131776) (lf 99516071190675)) (node (lf 29139809902597) (lf 16040730831) (lf 3342687) (lf 29139809902597)) (node (lf 15906349229) (lf 1576312652513886286) (lf 15906349229) (lf 15906349229))) (node (node (lf 22541666230281) (lf 105565532881064) (lf 62129655382064) (lf 22541666230281)) (node (lf 118207768879251) (lf 6912860231) (lf 3326229) (lf 118207768879251)) (node (lf 1026915284316102788) (lf 132506252353741) (lf 105562780467216) (lf 1026915284316102788)) (node (lf 12819226791) (lf 140752589652184) (lf 12819226791) (lf 12819226791))) (node (node (lf 13758505101) (lf 35738221977645) (lf 2007267) (lf 13758505101)) (node (lf 972878684850667656) (lf 5369266184) (lf 3227943) (lf 972878684850667656)) (node (lf 26940786647049) (lf 6174572564) (lf 123156577386536) (lf 26940786647049)) (node (lf 62126769446929) (lf 9003056068993060733092) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 10000343173) (lf 483379) (lf 62129722662989) (lf 10000343173)) (node (lf 3422724115) (lf 1564847) (lf 2056411) (lf 3422724115)) (node (lf 12751945870) (lf 15906611405) (lf 3244363) (lf 12751945870)) (node (lf 7315267629) (lf 8255168603) (lf 131956428636256) (lf 7315267629))) (node (node (lf 11208351879) (lf 9002857884217955877012) (lf 132507192058063) (lf 11208351879)) (node (lf 99516071190661) (lf 1613893) (lf 3227907) (lf 99516071190661)) (node (lf 55528894275589) (lf 16040714383) (lf 3178861) (lf 55528894275589)) (node (lf 4228259887) (lf 53332690051105) (lf 4228259887) (lf 4228259887))) (node (node (lf 79790579942186610048679940) (lf 4228358203) (lf 9445818464107210014896) (lf 79790579942186610048679940)) (node (lf 14429642899) (lf 56630687883271) (lf 3162395) (lf 14429642899)) (node (lf 6912548903) (lf 1080987069898670284) (lf 92369177608216) (lf 6912548903)) (node (lf 16040452239) (lf 6913040483) (lf 16040452239) (lf 16040452239))) (node (node (lf 1216014783430647814) (lf 106115557187765) (lf 2023651) (lf 1216014783430647814)) (node (lf 1269907) (lf 181425459019852) (lf 3162411) (lf 1269907)) (node (lf 26391030824968) (lf 51682885648406) (lf 123157382692916) (lf 26391030824968)) (node (lf 106114751783057) (lf 56631493189671) (lf 106114751783057) (lf 106114751783057))))) (node (node (node (node (lf 141838207991812) (lf 132503030833321) (lf 60480052314150) (lf 141838207991812)) (node (lf 13892706439) (lf 12953559213) (lf 1859795) (lf 13892706439)) (node (lf 103364428988556) (lf 5436448837) (lf 3326251) (lf 103364428988556)) (node (lf 6789194545579406164104) (lf 1108004270018969750) (lf 125357211287616) (lf 6789194545579406164104))) (node (node (lf 7231862348606289805445) (lf 33538661720085) (lf 132507057823917) (lf 7231862348606289805445)) (node (lf 1677893651) (lf 35738221944865) (lf 140754267586750) (lf 1677893651)) (node (lf 53330676293649) (lf 6376005711) (lf 3244381) (lf 53330676293649)) (node (lf 12685025453) (lf 6510321741) (lf 1884262) (lf 12685025453))) (node (node (lf 7305658333200028598407) (lf 4161159190) (lf 16040911023) (lf 7305658333200028598407)) (node (lf 1677910023) (lf 6778626117) (lf 3326211) (lf 1677910023)) (node (lf 125905692598437) (lf 7583965261) (lf 3309935) (lf 125905692598437)) (node (lf 4228243471) (lf 53332622835744) (lf 4228243471) (lf 4228243471))) (node (node (lf 92918464454789) (lf 4501284810151336230938) (lf 1007715) (lf 92918464454789)) (node (lf 13745371906056) (lf 5436399685) (lf 3178789) (lf 13745371906056)) (node (lf 127005338443943) (lf 14698602707) (lf 125354526933016) (lf 127005338443943)) (node (lf 62126769446959) (lf 59380406698052) (lf 62126769446959) (lf 62126769446959)))) (node (node (node (lf 1409359877) (lf 132504104607913) (lf 9076870067985174806694) (lf 1409359877)) (node (lf 2951695242168969052168) (lf 4362592315) (lf 16443547829) (lf 2951695242168969052168)) (node (lf 120958896734348) (lf 7315628109) (lf 3277117) (lf 120958896734348)) (node (lf 483375) (lf 14564376728) (lf 123159664394326) (lf 483375))) (node (node (lf 4764803079) (lf 32988905898004) (lf 130307430383788) (lf 4764803079)) (node (lf 3556974613) (lf 35738154827808) (lf 17248952545) (lf 3556974613)) (node (lf 1351717) (lf 5302181903) (lf 3277151) (lf 1351717)) (node (lf 11611185293) (lf 123160135155916) (lf 11611185293) (lf 11611185293))) (node (node (lf 2751537159) (lf 106115288703129) (lf 62129722499121) (lf 2751537159)) (node (lf 5838659591) (lf 15302434948) (lf 3178773) (lf 5838659591)) (node (lf 125906229502117) (lf 132506252353743) (lf 3219847) (lf 125906229502117)) (node (lf 12819243183) (lf 141302345441489) (lf 12819243183) (lf 12819243183))) (node (node (lf 9731940485) (lf 9224227824150620029082) (lf 67076786634802) (lf 9731940485)) (node (lf 828746454143238280) (lf 5369282628) (lf 3326245) (lf 828746454143238280)) (node (lf 26940786663461) (lf 6174687300) (lf 98967321215016) (lf 26940786663461)) (node (lf 35737416572945) (lf 9003074085041039229124) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 4630683653) (lf 434227) (lf 132506789388457) (lf 4630683653)) (node (lf 936845489248256136) (lf 12953575599) (lf 2056315) (lf 936845489248256136)) (node (lf 104463940632718) (lf 14027432077) (lf 3350935) (lf 104463940632718)) (node (lf 1417261) (lf 8255152219) (lf 1753174) (lf 1417261))) (node (node (lf 9597689991) (lf 9002857885867424759972) (lf 1648379043718479918) (lf 9597689991)) (node (lf 12147925139) (lf 1153027620231151792) (lf 3162371) (lf 12147925139)) (node (lf 55528894308389) (lf 14027448463) (lf 3228003) (lf 55528894308389)) (node (lf 15906218125) (lf 1576312102422495310) (lf 15906218125) (lf 15906218125))) (node (node (lf 1677860873) (lf 101716906541208) (lf 141303419363561) (lf 1677860873)) (node (lf 10268893319) (lf 6912925767) (lf 3211543) (lf 10268893319)) (node (lf 1368103) (lf 123709085556881) (lf 117657408552976) (lf 1368103)) (node (lf 11745419407) (lf 140752589652176) (lf 11745419407) (lf 11745419407))) (node (node (lf 11610988677) (lf 1423172670715281452) (lf 2007251) (lf 11610988677)) (node (lf 972878684850651272) (lf 647245) (lf 3260711) (lf 972878684850651272)) (node (lf 26391030841380) (lf 1761367) (lf 131952670539816) (lf 26391030841380)) (node (lf 106114751783081) (lf 9003074083391570215076) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 11074084997) (lf 417811) (lf 62129722662957) (lf 11074084997)) (node (lf 1812127763) (lf 1581121) (lf 2056379) (lf 1812127763)) (node (lf 12751913102) (lf 15906480269) (lf 3260747) (lf 12751913102)) (node (lf 4094009381) (lf 14832853147) (lf 1835104) (lf 4094009381))) (node (node (lf 13355835527) (lf 9002857885867424645268) (lf 132507192058031) (lf 13355835527)) (node (lf 12147925125) (lf 630853) (lf 3252619) (lf 12147925125)) (node (lf 10773132750418941878276) (lf 1712209) (lf 3309933) (lf 10773132750418941878276)) (node (lf 7449485359) (lf 53332689952801) (lf 7449485359) (lf 7449485359))) (node (node (lf 84122371432583) (lf 4094124083) (lf 8892402629997261095088) (lf 84122371432583)) (node (lf 14429642887) (lf 127008023109831) (lf 3195163) (lf 14429642887)) (node (lf 56627600613383) (lf 1728595) (lf 98966247473176) (lf 56627600613383)) (node (lf 8781505959783715618958) (lf 194620404039779) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 12953559227) (lf 2023635) (lf 9731956871)) (node (lf 1532059) (lf 1695949) (lf 3195179) (lf 1532059)) (node (lf 101716705222823) (lf 47834259308566) (lf 131953475846196) (lf 101716705222823)) (node (lf 132504104607919) (lf 61029808136231) (lf 132504104607919) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d611a8479047d 0xdf211fc0bf0292 0xa5c0ca437d86c2 0x2bc1154295852a) (w 0x8e22d5c21708f3 0xe022d6c285049e 0x11ac12445af8926 0x2bc07245b1880a)) (q (w 0xfcc23a83f88b67 0x11fc24184a287e7 0x16d610b824687f3 0xe122dbc36106e1) (w 0x16ee06c85b98926 0x16f607e80b7020d 0x16fe06980d70015 0xe0e1c1847f070d))) (q (q (w 0x15c21c3c54509ed 0x146a23fc251049e 0x12cc1ea44f78a9e 0x170e14c84a68b83) (w 0x137a2e2c46907d5 0x135c06844df8a9e 0x171e101819489af 0x70e0e381c30489)) (q (w 0x136a0e3c2170459 0x94c2b744c5898a 0x148223fc47f0af6 0x64417e85050a66) (w 0x15ee14c82b889b7 0x141e0c884c90a0d 0xfaa2e4c299023d 0xd841b945cb88d6)))) (q (q (q (w 0x173e23683728b9b 0x12b2282c5050321 0x7d415745d18906 0x17562a584bc8ba7) (w 0x14722ebc0070a02 0x175617e80070baa 0xf222ecc2170451 0x85c12245db824e)) (q (w 0x131e26484c68bbb 0xf9a264c2230145 0xfba2efc36f08d2 0x5da2f0c36f057a) (w 0x4dc1f545e3826e 0x179e16185868bcb 0xf222f4c36106f5 0x6ac22d45eb8692))) (q (q (w 0x116c21785ed88c6 0x7340bf816a8bdf 0x17ce24f81948be3 0x1a2fac2c306dd) (w 0x46a25ec4bf097a 0x16c17844bf81fe 0x17e60b381948bef 0x16c2fdc34905e5)) (q (w 0x17fe05781c68bfb 0x6422ebc5d70321 0x11ac12245018a02 0x147628e82fc8c03) (w 0x65213ec27d0329 0xbba301c2890502 0x4041d046058586 0x10ac1f84607893a))))) (q (q (q (q (w 0x182e057822c8c13 0x1a306c0730371 0x46a25bc4b9096e 0x9c415944b981fa) (w 0x1846065837e8c1f 0x155a309c49d0959 0x31c074461580aa 0x186610b82488c2f)) (q (w 0x26230dc0ab01d5 0x25230ec073040a 0x153426e461f80e6 0x188602482f289bb) (w 0xedc17e84f70a59 0x9ae135828a876f 0xaba0ebc1d70115 0xa0c13e428b83de))) (q (q (w 0x118c18a845c84fb 0x188e02d817a89ef 0x472312c34d05e5 0x20404b40898112) (w 0x18a6039810e8c4f 0xe02315c4470329 0xa1c0ca462d86ce 0x11a4202462f84fe)) (q (w 0x18ce0ff82b88c63 0xf62175c2eb08a5 0xb442074635869e 0x3ca31cc4310c6f) (w 0xbd207ac0f5003a 0x18c41bf463b869a 0x9be07f826e8c63 0x7600e801f0469)))) (q (q (q (w 0x106231ec2d706fd 0x122411b463f881e 0x122411d464188ea 0x131c003464388ea) (w 0x191602c82f4898f 0x100a323c34d08a9 0xf74202464987ba 0x19362f984a48c97)) (q (w 0x1022327c1d30be5 0x7cc2c5465187c2 0x129c22185f28ca7 0x82c15d46558956) (w 0x12041fb46578506 0x65414d84a68cb3 0x11ec255465b8be6 0xb0c2d144a98952))) (q (q (w 0x8c0d781548957 0x6be01e81d682ab 0x1a0ebc0bb0b59 0x12ec00344c38986) (w 0x1e26080068977 0x642260c4fd0321 0x140c0c844fd89fe 0x13fe28c82fc8323)) (q (w 0xbf2281c51b05f9 0x148417e45198a3e 0xbf629182fc8a37 0xf7a28fc53707bd) (w 0x14e41ef45218a76 0x148e2a9849a87bf 0x13c224dc5510935 0x153426044f18a9a)))))) (q (q (q (q (q (w 0x13fe2a684fe8983 0x13a2268c54f09a1 0x153c28544e98a9e 0x12ee2a784ba8a17) (w 0x140a27ec54f09f9 0x152c26945038a9e 0x13ae2a584ea89a7 0x147a27ac54b09e9)) (q (w 0x15142a1451f8a96 0x1e2a280068a6f 0x14620c8c5450321 0x14cc29845198a8a) (w 0x130e29984c28a63 0x145228dc5330a35 0x145c27745158a2e 0x138628b84e089df))) (q (q (w 0x135227dc51709f5 0x145c28844d58a2e 0x145e09b83ec8a23 0x14ce09b85cb0451) (w 0x14e610d82190bad 0x14ee212835508b5 0xab22a1c2170455 0xd3c1e8454583ea)) (q (w 0x12a40d3864e8a97 0xa6415c82b5094e 0x4dc114454d8926 0x154609285ea8a9f) (w 0x154e0e781d90121 0x55611a8155021d 0x16b61b283630ba9 0x16c2e5c34905e9)))) (q (q (q (w 0x173c11545eb8956 0x19760ab81768c9f 0x1426260850904f1 0x7f610481fd0329) (w 0x3e2104c0c30979 0x574324409f813e 0x9be110826e81f3 0xada324c24302f5)) (q (w 0x374051465f8532 0x2dc07e822306d2 0x146c29f84228cc3 0x19962d6836e8cc7) (w 0x2b405380c7098d 0x91a333c0eb01d2 0xe941b74669843e 0x19b614684a88cd7))) (q (q (w 0xe12337c15d0809 0xb0c17a46718182 0x56c124467380b6 0x19de06382088ceb) (w 0x144a33cc05b01d1 0x144e12e82930322 0x13b233dc34908a5 0x19fe0a1867d8986)) (q (w 0x8d2340c4930959 0xc40bc468384b2 0x197a342c04b01d2 0x19d42d646878962) (w 0xdbc05680e308da 0x19cc1a2834106ea 0x14f421040e38956 0x674185868989fe))))) (q (q (q (q (w 0x1a2c1b185f48d17 0x1a2e1e483c5064e 0x1a2c346c2c30bbd 0x1a22071c5eb01c6) (w 0x5c1f6468b833a 0x1a460ce84208d1f 0xe22349c46b0809 0x4bc34146958926)) (q (w 0x1a5e01984048d07 0x1a6602880ad01d5 0x1a6e19583310801 0x1a5a34ec05b01d5) (w 0xc2c34846978062 0x1a8614682448d3f 0x118a149c2650525 0xf741f346a38876))) (q (q (w 0x1a3e09c868e8d4b 0x1a9e186830f07d9 0x1aa628e80a70979 0x1aae34885070a81) (w 0x1632356c27b04cd 0xf9a357c5a90962 0xe9c17e46b1861e 0x31c26386b3874a)) (q (w 0x12a235ac0e90186 0x1ae62d386b78876 0x10c407c46bb8b52 0x1aee14c86bb0952) (w 0x1af62f586af0b1a 0x140235fc3dd0d2d 0x8d413882ab051e 0x30c06380a5097a)))) (q (q (q (w 0x5d409c80e901d6 0x5d60f481e3025e 0x9140b9836d01d5 0xfa42358505051e) (w 0x130c2a0869107da 0x1a9c0f481e3098e 0x1a1433c80c30d32 0x5b4070825902ea)) (q (w 0x49414f80e30bd6 0x16c17940e38d7a 0x19e6025861682eb 0x5e2071c0e30b45) (w 0x10ec25a4685802a 0x1a0a35ec4a7095a 0x384075817d014a 0xc2c2ef468382da))) (q (q (w 0xb441c1430b860e 0xe4407482f10182 0xee4070805b0586 0x1b0e12e82468d83) (w 0x163218cc319004d 0x1aea362c6c1024a 0x1b0409285eb0d5e 0x16c34146bb8d8a)) (q (w 0x38c09282af04e2 0xada071c6bb0b0e 0x12c414c86550416 0x168424982850d07) (w 0x38e2f586bb01c6 0xcc2d686b506dd 0xb0c1a0834505e2 0x16c07486990ce6))))))) (q (q (q (q (q (q (w 0x14122c8c0e30b22 0x1a1a2d0c1e303d2 0x155c14286b58426 0x164409281230b06) (w 0x38e2f580e30b2a 0xdba2c8c4810959 0xa5432a45eb86c6 0xa5432646bb8962)) (q (w 0x7fe258820b03fe 0x1012105c2990951 0x5741ee80f9065a 0x19361b4838881f3) (w 0x180c360c29d0ca9 0xd8c33546c58512 0x1b1e242823a8cd7 0x1b2606082d10711))) (q (q (w 0x112a329c1ef0ca5 0xda400541db83b6 0x17be22085ee8d97 0xf1a366c07f0121) (w 0xd061a082ef0656 0x91234dc69b078d 0x922367c29102c2 0xc9420046d182c6)) (q (w 0x100634d83298652 0x1a6e04b801b0129 0x1b4e16480ad06e9 0xf1a36ac33905c9) (w 0x10ec0ff46d78696 0xb0c17841ff8922 0x1b661a483c685e3 0x195c36dc2950569)))) (q (q (q (w 0x3cc01c80f68dbb 0x1b8603980988dbf 0x1b8e213814f07e1 0x1b9605c806501dd) (w 0x18ba373c1a30d11 0xa6415a84a903a6 0x7f415946e98af6 0x1bb602b863a8dd7)) (q (w 0xdd2377c1f508a5 0xe6c1b846f18586 0x494072439b872a 0x12a40ee811e8de7) (w 0x1bde1ad83d68deb 0x1be6248843b0945 0x8d237dc4b307ad 0x3ba37ec14b049a))) (q (q (w 0x7bc15646ff80d6 0xe0402183848e03 0xb8617083828e07 0x129a382c05701d1) (w 0x8aa0edc4a303b6 0x120c3814707814a 0xa1437e447b88f6 0x15602a80ea8dfb)) (q (w 0x2d411183690145 0x36c17040a381aa 0x1c261f083f485c3 0x114a385c3670e05) (w 0x1d404c470d83e2 0x1104231470f86b2 0x1c461b3838488c7 0x1152389c1270a89))))) (q (q (q (q (w 0xda42dc47158836 0x52c05a823a8e2f 0xd3c2f74719891e 0x9ba17fc4af05fe) (w 0x17cc301826f8536 0x83410085ef832a 0xe1417186ca841b 0x175a365c4950706)) (q (w 0x1b3c124828f0136 0x7dc2e3471b848a 0x1c761b0837e8b8f 0x103238fc4910811) (w 0x1532206c43b0922 0x2c426347218966 0x9a40ca47238152 0x8c00d81868e4b))) (q (q (w 0x8e29c822a8037 0x3ca29cc4930c59 0xb9c1e1462d871a 0xfda393c37b0787) (w 0x19d40a047298856 0x140426184eb019e 0xcf422546758a0a 0xd41bf444b83ba)) (q (w 0x8ea395c0cf0492 0xd6c1ec472d8916 0x1cc618d82cc8e5f 0x12b4399c4830711) (w 0x9f414a86328e6b 0xaba319c6dd0cae 0x113c34f4657824a 0x152e257854a8d3f)))) (q (q (q (w 0x18ca36ec2510e31 0x124435e46338962 0x88e11186dc8d7b 0x71a185c3090615) (w 0xf742f246dd826e 0x11c422284a28bcb 0x4f4116471988e6 0x1bde25786f68e6f)) (q (w 0x9121c7c38f07a9 0x100a39cc25d04be 0x32c07346018c02 0x1cbe1c5872e8e77) (w 0xed239ec46b0459 0xf9a281c5030a5a 0xb0623482c1083a 0x124c39fc3670711))) (q (q (w 0x33410f82488e83 0x1d160e284388e87 0x133e25b84cf0165 0xbca316c2510c59) (w 0x17a616985e9064e 0x19fa0a1c1990285 0x66405680af014e 0x16c0bd817901ce)) (q (w 0x1d1e22384ac8cff 0x18ae248862b081d 0xfac1f381a30841 0x33c26743e788d2) (w 0xf5a3a4c0cb019a 0x198a3a5c355075a 0x198e2288453033a 0x1c92044c29d0111)))))) (q (q (q (q (q (w 0x42408581d90366 0x342085c11b0232 0x6ce12382450062 0xe601c803b0705) (w 0xc0a0ecc21908f1 0x156a1abc35706a2 0x19f40a0434b8696 0xabc14785a088f3)) (q (w 0x11ac201467d8556 0x4dc11644038492 0x6dc0da810e8e4b 0x36c01c80f08e9b) (w 0x8ac00a84788073 0x1c8c290474f8452 0x133a3a8c2d705b2 0xec428e47538136))) (q (q (w 0xc541e947558766 0xafc2ea43d3863a 0x18de0ab86368eaf 0x5ea3acc4110815) (w 0x574122475b82ba 0x1643ad475d842e 0xebc087475f83c2 0x1d8e05780e68ec3)) (q (w 0x1842252c4910949 0x47a236c24908da 0xbba021c043007e 0xfa216ac2d50652) (w 0x3ba194c19f034a 0xb0c2f243e981b2 0x135e25d84d68bcb 0x18c616e80cf0c61)))) (q (q (q (w 0x14023b2c1250559 0x16c3ad476789d6 0x57434982448ed3 0x1dae06c83828d27) (w 0x17f23b6c05b02f9 0x1b2a2fec38105a2 0xb9207ac0d901ea 0x14c33b403f807e)) (q (w 0x1dc609783f68edf 0x3923b9c6770a01 0x87412247758186 0x2bc161864e8eef) (w 0x1dee276813e8ef3 0x1df609c82c907d5 0x57e0af82dd0c95 0x12f2325c05b05e9))) (q (q (w 0xaa23bfc50102b6 0x32c1be478183e2 0x31406484c68f07 0x1e160f682a8818b) (w 0xea23c3c19d08a1 0xc3428cc5190a52 0x1e261d383c88a53 0x32c017802d08d9)) (q (w 0x3ee13180fa88db 0x1152131c4fd09e5 0x12cc254478b8612 0x98e13181648f1b) (w 0x1e3e12784b30af5 0x14ca3c8c0bb0c59 0x16417947938586 0xaa40b785dc8f2b))))) (q (q (q (q (w 0x1e6625a84a88f2f 0x1e0d9800709b1 0x17120d9c1a508a9 0x1c0226cc5f50586) (w 0x89c1f545c5824e 0x1c062fa86f108d2 0x5ea3cdc0b10979 0xc9c229479d806a)) (q (w 0x4842a2479f8662 0xdec01987528a8b 0x5f23a9c36106fa 0xdfa3d0c00f0272) (w 0xb7606284c705ba 0x1e8e16386b106dd 0xea23d2c39708dd 0xb0c1b947a785f6))) (q (q (w 0xe3a3d5c3610f53 0x12c3ce438f895e 0x1e7606284c706fe 0xb6418583950d51) (w 0x2b41b086730bea 0xb1c1b746738656 0x5743a185d48f5b 0x184433987aa8f5f)) (q (w 0x15e4065837d06c2 0x1ec61d683028ce7 0xecc07280c50d65 0x1ece1b08371077a) (w 0x12c1bf803502f1 0x16c07340358192 0xbdc1da404b8196 0x50c01a40c985f2)))) (q (q (q (w 0xd6277879d098e 0x29c01a85350769 0xcac1128673015a 0xe541b080cb06fe) (w 0x192a3cec04b0f06 0x12c1b6879d0776 0x126c237479d8f06 0x8e422386028f6b)) (q (w 0x11bc0ab8215081e 0x148433f83e10922 0xe7416b82d90b12 0x161c2478259076a) (w 0xcac16880a501c2 0xd429a878306fe 0x12c05680a70196 0x161e1b082250ce6))) (q (q (w 0x4bc11d848f0955 0x85410e85a102fa 0xb6429084c308de 0xed41ce805b05ae) (w 0x294070858704b2 0x14d43c1837f0656 0x2b405380cb006a 0xdbc11286730096)) (q (w 0xbf22c3c3610f3a 0xdfc19587b7857e 0x2b405380cb006a 0xdbc11286730096) (w 0x1e0c1d883610f3a 0xe541da45878b0e 0xd429a837f0656 0xd8411280ad014e)))))))) (q (q (q (q (q (q (q (w 0x5f40d0808c8f3b 0x11bc10e850503d6 0x56403e83b5073a 0x19fc26684e3025a) (w 0x3a429084bb0986 0x16c16b82e705b2 0xdfc195879d06de 0x2b405380350a6a)) (q (w 0x1f614f8361044a 0x2360bc814302f5 0xec435987b706dd 0xcac01a858700fa) (w 0x2b405380cb06fe 0x8941b087830096 0xba407340358ce6 0x4c075404b86fe))) (q (q (w 0xdcc1b887b3077a 0x32c025407d86c2 0xdca096c36106e6 0x15e2025c3610096) (w 0x6442874035806a 0xc9c17e414384ee 0x12c1bc80c502ea 0xdc41b9830d0736)) (q (w 0x1952025c78306c2 0x16020bac683050e 0x12c01a81a1815e 0x2b4028873a8097) (w 0x4941e4404b8096 0x9d409d822e80a3 0x15bc057812c83d7 0x55201ac0350096)))) (q (q (q (w 0x4b612780bb050a 0xe5c23782410119 0x130c17e852109da 0xba416b80cd098e) (w 0xcc186836105a6 0xd841bd837d058a 0xb1416985d4899b 0xdc426683728a1f)) (q (w 0x167a266c7ab06c2 0x984237456f8f1e 0x4b6096856c8b0f 0x5f22eac00f0d09) (w 0xbd232ac00f002a 0x19ce2c283d7067e 0x155403f805f008d 0x2c33984af0ca6))) (q (q (w 0x42c0bc80fd02ae 0x3400780150caa 0x2942c285610ea6 0xb44060836d0746) (w 0x15561be836106f6 0x167c2ad86f70b51 0x19540f781f10ca7 0xd42aa83a30ea6)) (q (w 0xcb42284673899a 0x9d4117467f864a 0x69413b46858262 0x11a39dc3ed0a66) (w 0xf8438f404780fe 0x13fa3c7c4110876 0xc341d4852505a6 0xb5c28d83de89ff))))) (q (q (q (q (w 0x146c3da479d85a6 0x1e9a3d5c2d30f3a 0xf7c3d247a785ee 0xdcc09b830d0a1e) (w 0xd8410b81c706e2 0x5c417a47a585ae 0xa3c18487b38bba 0x11bc1cb85230752)) (q (w 0x85c1b081370ea2 0x14023dbc36d0a56 0x72a3dcc17702b2 0x168414881590386) (w 0xafc28784990cea 0x1edc3a8836f08de 0xb4c16b84350f4a 0x131c2a484c306c2))) (q (q (w 0x70e0988137042e 0x148a0e5c15d0e35 0x1eee1cb843584c2 0x1ef60588135038d) (w 0x1e963de84c30f49 0xdbc15482e90c91 0x70c11387b703e2 0x1e943de84c706c2)) (q (w 0x1ee20e1c0cd019e 0x8a413a82730b42 0x12f40e18649842e 0x33406787bd0986) (w 0x1ede0b885dc8387 0x148c18482650f65 0x14ac1b683970752 0x17740de817a872f)))) (q (q (q (w 0xbf424c867502b2 0xe5c1b782e9057e 0xb4c10b83610262 0x66c174817c837b) (w 0x9843dd827706de 0x85c1b081bd0452 0xd8410b875108de 0xbac0be41bd8a1a)) (q (w 0x5cc34f82f484ef 0x63c39c843904ee 0x1a9c0d2873b0842 0xb0c2fa87930a2e) (w 0xb5c0e181bd026e 0x15242a0836105a6 0x1ef425e850d098e 0x5ce06680cf0f4a))) (q (q (w 0x5cc26680350ea5 0x63e1be836106f6 0x5c1b7829f0ce5 0xdec0b984cd031e) (w 0x167a0dec36106fa 0xd40de85550df6 0x63c00b836f0746 0xdf41bd8173099a)) (q (w 0x5c17a833f06c2 0x5cc266818f001e 0x5ce1b0837d06f6 0x8aa0c7c3c306dd) (w 0x143c10d87ab0b0e 0xdcc0dec3610f3a 0xe941d386b30e46 0x63c0e1c2d306c2)))))) (q (q (q (q (q (w 0xd841be837b0066 0x98433e418f82e6 0x1e7428d83c108de 0x90416982f50f56) (w 0x3c00a817906f6 0xd41b0837d0ea6 0xdb40b983a7074a 0xaea10dc18f099a)) (q (w 0x1634142856d049e 0x5f40f086af0b02 0x172c3a9800f002a 0xdb401a8753001e) (w 0x5cc10d818f099a 0xdbc00b87528437 0x63c266803506c2 0x12f4324418f8436))) (q (q (w 0xd841bd80330986 0x7cc094421b86fa 0x69421083c708a6 0x145c2998325065a) (w 0x15041d3836d0d66 0x86c25e84e50e46 0xcc3d480b10152 0x4dc1b0837b06fa)) (q (w 0xd40b9818f0bea 0xa9c1e3421b86c2 0x90c04f826704f6 0x14f42a084dd0a22) (w 0x1a2c34886ab064a 0x1ab2130c19d0376 0x137c28584fd013e 0xf1c121812909c6)))) (q (q (q (w 0x9840f881f3089e 0x6ec0ce846b08ce 0x1e843be868f02f2 0xe9c3a9800f002a) (w 0x63c0b98035074a 0xdec1be821b099a 0xb243a9401586c2 0x63c01a801506de)) (q (w 0x561b0821b099a 0xf5c2ad833f0f29 0x6f204fc4af0dee 0xb64287412985b2) (w 0xc3c3c54173857e 0x63e3cf83950a32 0x14941bf80cd096d 0x67618683a909fe))) (q (q (w 0xdfa0ddc0cd0141 0x1d5425e8129019a 0xdcc1cd830d033a 0x85c39587bd06e2) (w 0x1edc179412986c2 0x148c1958327051e 0x11bc1ce8535076a 0x192409881cb0a42)) (q (w 0x2a425e84c30e46 0xd8410b872b0252 0x994291419d8f7a 0x1774203852108de) (w 0x10d423741bd842e 0x5740b885210452 0xc9c19882f3037a 0x14d410b83b50656))))) (q (q (q (q (w 0x16343c6859e8397 0x1d74203828d0862 0x11bc3a883df02ba 0x130c39181cb073a) (w 0x6741b082170152 0x1cac3de80150252 0x12920cec361042e 0xafc1b741cb8876)) (q (w 0x6741d987550d66 0x4a40548723097a 0x85c39587bd002a 0xe541d4412986c2) (w 0x4dc1b085f50d4e 0x1eb20cec7230a56 0x6741d987550d66 0x71c0548723097a))) (q (q (w 0x1ef43958129026e 0x4a600a8361042e 0xc9c1bf802b05e5 0x10ec3ac41378656) (w 0x101a0cec49107c2 0xc9c177421b82ba 0x7c40c742618656 0x234018837e84cb)) (q (w 0x13b4133c2d9009e 0x600081370a36 0x5e213bc0cd0cd1 0x1d0c26380190026) (w 0xad40e8827c82f3 0x15bc12782990b92 0x16a4386858d0966 0xcc41bf809f0182)))) (q (q (q (w 0x167c281832b064e 0xc342c0856d013f 0xdc41b9839b0746 0x1954267427b86c2) (w 0x6742d442eb83e2 0x13a413384ba864b 0xe5e0f8845484cf 0x11540be841b0ee1)) (q (w 0x1a84254439b83e2 0x86c202843108d6 0x55c0ce43a982ba 0xe6c27385a9011a) (w 0xb6417382e9096e 0xf8415e8581091e 0xb9c38642d98b46 0x67420785a90862))) (q (q (w 0xf8416c874302ae 0xb6616885a30922 0xde416c863d0b4d 0x10441fa42d986c2) (w 0xbac0bb85a9025e 0x11bc10e82410b42 0x123c2d3852107c2 0x87604d85810b46)) (q (w 0x10640f8871507dd 0x12bc1ed82ed0b52 0x5741d48405011a 0xed41ce821d07f6) (w 0x12dc261852d09ce 0x26c0678267098e 0x167c1b082d906fe 0xaf42c085a3091e))))))) (q (q (q (q (q (q (w 0x54094827b002e 0x125c251408d806a 0x1244257843b043a 0x169c2d484c70986) (w 0xdfc10d870d0136 0xcac1938331026e 0xd8415e8017011a 0x54094859f04f6)) (q (w 0x1914329408d806a 0xe5404f830904ca 0x15b4046836f0746 0x5409483610b02) (w 0x3c17a408d806a 0x87600b84ce826f 0x11ba120c17306fd 0x175405942658526))) (q (q (w 0x175426742678e86 0x27413282768527 0x5c0bc84c702b2 0x1d5428f80010a2a) (w 0xafc1d883b305fa 0x5b4094801506c2 0x16a43a2866284cb 0x1354341854704ce)) (q (w 0xe9c35982850a36 0x169c248836f0776 0xec413285810b1a 0x12c09483610766) (w 0x9f2132c16d002a 0xa6425482b5088e 0x169c2cf824f0966 0x4a42c0856d0b1a)))) (q (q (q (w 0x996132816d0096 0x135431e809b0165 0xa4a13ec01705fa 0x18c40b681290096) (w 0x996132815d0e86 0x1ba2149c62101dd 0x198c35742d98966 0xad42a3815d0e8a)) (q (w 0xa14000851b02f2 0xdcc1dd83a70d66 0xecc1d8829906e2 0x16042b6827b049e) (w 0x12c094801506c2 0x9962c6826502da 0x9dc125815b0439 0x876148850482b7))) (q (q (w 0xdfc0b9809d0f55 0x5c3a4815b051e 0xec41b0837106de 0x12c094808d002a) (w 0xdbc15f826502da 0x198c192415b86c2 0x55c0ae87450b4e 0x5ce28d85470b46)) (q (w 0x99c1b9800102f1 0xe9c35984d502e6 0xecc1d8815b0776 0x541b08265011a) (w 0x60b6804b0252 0x4046c3610be9 0x5e614282b482b7 0x1632132c2c30001))))) (q (q (q (q (w 0x12c0948581025a 0x5b40ad83a307c6 0x1df43d7412d8002 0xf7407c815f0f46) (w 0x1a3a07cc00106c2 0x9e20afc7a10d22 0x5c414783ed034a 0x57c05982f504ee)) (q (w 0xdcc13387450e1a 0x14fc2a3867d04ca 0x1acc28d84d50a22 0x56c1dd83bd074e) (w 0xd841d983b101f2 0x40258129002a 0x14ba07cc16d025a 0xed4148828f0322))) (q (q (w 0xdcc2358749048e 0xb1c3d181390266 0x4a41b085190d4e 0xe5407c812d0002) (w 0x27a000c16d002a 0xe8c1ca800105ee 0xd842c0856d02b6 0x5b40258129002a)) (q (w 0xd42ae400181f2 0xa640bc40158002 0xd62cf824d0966 0x85c395404b8b1a) (w 0x168a07cc723013f 0xdc400a80a50dfa 0x15b2094c08d06c2 0x80c14a412d8342)))) (q (q (q (w 0x4b2099c2b50576 0x109c1f841298252 0xdc209cc417028e 0x15e2094c3610252) (w 0x1a4005415b8002 0x3cc07b86df01a6 0xddc1dc80a5071a 0x3de094815b04a6)) (q (w 0x57e1bf80c10525 0x3dc12982d90b3d 0x16342db812902b6 0x4a62e382b281ef) (w 0x56e14a85c70571 0x12f207cc36101f1 0x29c33b80e908da 0x1d5417e80f90abe))) (q (q (w 0xec41d98307077e 0x1442b64179802e 0xdbc2db817900a3 0x9f40b2417986c2) (w 0x1413b87430522 0x1d5426984f50166 0x64600b83b10766 0xbf42db80f90b01)) (q (w 0xdbc1d883b3060e 0x3e40c841a186c2 0x9961d883b305fa 0x992133c2510af1) (w 0xd841b785b701c2 0xdfa132c00101ee 0x31407484c7005e 0x6441b08125014e)))))) (q (q (q (q (q (w 0x5c1d883b305fa 0x142062c36106de 0x4028c0c5060e 0x3dc2db836106de) (w 0x40c840c5844a 0x3dc2db836106de 0xafc06280e1044a 0x902062c36106de)) (q (w 0x2a42ad86ff0182 0x6841e481270b02 0x15e405283b102f2 0xd841b785b7018a) (w 0x142062c00101ee 0xdbc000822504ce 0x14607b85b706c2 0x3dc028826502f1))) (q (q (w 0x3141b0836f057e 0x3bc02485e880a3 0x169c3a4863c818b 0x123c32183f50826) (w 0x42bc84ab0296 0x5c15e80a5044a 0x5e62db836106de 0x169c0c8c4130e11)) (q (w 0x168c0a5848f05ae 0x18441b782bd011a 0x42bc82510ada 0xaa2046c36102f2) (w 0x5e6114874f0332 0x1404237816107bd 0x5e413982750936 0x12ac1f181bd0486)))) (q (q (q (w 0x140c195833106fe 0x130c25e800106c2 0x32629a82170192 0x92414883fd02c9) (w 0x10da0d0c379048e 0xabc203812b0c8e 0x5e40cc81a30486 0x4ae10b82290e9e)) (q (w 0x5e613982750a09 0xf8c1ef86cf0256 0x11bc0d0837f0956 0x13e406482fb073a) (w 0x152425e84c309ca 0x2a407c809f042e 0x1440008581015e 0x2341b8836f002e))) (q (q (w 0x15f2028c36101ee 0x1ed2064c565015e 0x9dc1bf81a1051e 0x2cc3a48005013a) (w 0x2761ee83ea800b 0x15fa059c29d0de9 0x1d1a07bc56b015e 0x652095c491053a)) (q (w 0x1720d0c29d0536 0x43cf85e903ea 0x90621884a8837b 0x99622881e70871) (w 0x2b4074846d0d51 0xef41ca856d0196 0x32e02883b3074e 0x8fc14280050b19))))) (q (q (q (q (w 0x34c06b800b001a 0xddc2bc82510c5a 0xd8406580e1014a 0xe5428d83b90002) (w 0x1acc26a84fb074e 0x15b2065c3b300a2 0x6bc00d407d80fa 0xa74044811d03a2)) (q (w 0x9c301810500de 0x2c0348149047e 0x2ec31680d301ae 0xaf403e857904a2) (w 0xd841bb80cb06e6 0x184200dc3b90002 0x9940c7407d86c2 0xe3c29b82dd0b52))) (q (q (w 0xed42c6852f0a6a 0x15b41d18377006a 0x1464184830f0b3e 0xdcc05680a7072a) (w 0x1f41958519061a 0x1441ca83610ada 0x15e200ac01b002a 0x4dc00240358096)) (q (w 0x13441c3803506e6 0xc34296852f0a62 0xd8428183b50612 0x38402883950002) (w 0x57a002c0150036 0x423f83610176 0x12e3168574806b 0xc0a03ec36d05dd)))) (q (q (q (w 0x15dc25780898e96 0xb1425d84cb037a 0x42c080807d0b9a 0xc8c07083a30002) (w 0x33406780c1064e 0x31203ec32b0e3a 0x2ec025807d04a2 0x1c74060800106ee)) (q (w 0x141958327006a 0x1600a801b00a2 0x4cc13f828702b5 0x142c040158966) (w 0x9dc07d81ba800b 0x8b41b98019097a 0xd8404f821701f2 0x1d54359801b89c2))) (q (q (w 0x1441ca83b3074e 0x1c8c1b94035800a 0x140c1da830d0a6a 0x6c293404b872a) (w 0xe5402587a70a56 0x14401a8361013e 0x139c0a04005800a 0x5612980148037)) (q (w 0x70a01ac0ff0251 0x1e0c2b6404b8586 0xb4c3594051800a 0x12c2e6407d81f2) (w 0xce4251404b80fa 0xd84393836e80fb 0xf943dd846e818b 0x8b41158737098e))))))))) (q (q (q (q (q (q (q (q (w 0x1e442c040cb86e6 0x406083770af2 0x14028837d0772 0xdec01980c50096) (w 0x12e002836106fa 0x42a062c0fd0015 0x1a4060800b01fa 0x33e06080ef00c6)) (q (w 0x160207cc4af0b51 0x944067408d811a 0x2ec00083a30af2 0x234002805106fa) (w 0x4ec114408d8b02 0xd3437740cf84ea 0x12e025859e81f7 0x6540d487b1021d))) (q (q (w 0x18bc07f8101056e 0x2cc08d84a9067a 0x15c425982990b92 0x4a400a858c8253) (w 0x4052837d0182 0x56028804b000a 0x640cf80cb08f1 0x71c115837106e6)) (q (w 0x85c04f837d019a 0x140008361002a 0x12043154015811a 0x27e0ca85f90256) (w 0x10e43a282910bb9 0x3fc30e809e8253 0x3c41e783cd0216 0x3e407d855b00d6)))) (q (q (q (w 0x10ec103845c813f 0xd5c2ad4133882a 0x40409985a901f6 0x196c1eb810b0e9a) (w 0x64207dc4910166 0xaf42558719028e 0xeac1d6836f0606 0x2cc32d80fb0746)) (q (w 0x169c0948491013e 0xb441b082d705a6 0xcc39185490182 0xdec05280010af2) (w 0x541be804b06c2 0x12e028808d000a 0x32c00c827508f1 0x85c06681c70456))) (q (q (w 0xcc025837106e6 0x23400a837d06f6 0x6002800106c2 0x1614881e70559) (w 0x1d5a00ac1c102c9 0x2b4263404b858a 0x18bc01a4051814e 0x2360d18454806b)) (q (w 0x47204fc19f0281 0x1dc08340b38896 0x33621f840a8197 0x3ee0ca85f304dd) (w 0x42e03480630015 0x4a605d86030469 0xfd41f880250e61 0x180c31480fa804b))))) (q (q (q (q (w 0x4ce360865a81f7 0x39a09bc3ab0605 0x112c256413b809a 0xf941b9415b823e) (w 0x59614d84be82bf 0x175a0c7c1210ba5 0x9d40a0419182c6 0x6520d4c22b045a)) (q (w 0x7e40ca41af8102 0x14a41b841bb840a 0xa442eb41bd86e6 0xa3c10e41c3851e) (w 0x50e0cf814283a3 0x15210ec3470a31 0x27c2d540558246 0x804313409f8bfe))) (q (q (w 0x8060e6845e8247 0x170a11fc4af0e5d 0xa640ba42658966 0x3d61c580f482eb) (w 0x3aa0bac4b102e9 0x46a133c12100ae 0x4d4116426f8202 0x9de03280f0826b)) (q (w 0x7ac117813d0045 0x4441ab809283d7 0x20c08f41118202 0x73e0e7819484f3) (w 0x7aa088c06f0221 0x66415741eb82f2 0x1c12117c275045e 0x574124427b8242)))) (q (q (q (w 0x96c26d427d842e 0xaac0f681d084b7 0x17c077427f855e 0xfcc1f08418850f) (w 0xaf420d812f07ee 0x164322845502fa 0x5e413f429383e6 0xc441f7427f8a36)) (q (w 0xca4284429b862a 0xf2c1cf83ae855b 0x26408781070626 0xb1e21e8650856b) (w 0xe22169c4770701 0x5643bf42d786be 0xb7638182e485b3 0x3a607486c905e5))) (q (q (w 0x1a92132c49304c9 0x10c431f42e78586 0xe2c1ec42eb85a2 0xb4e23882d285f7) (w 0xc1e22282df0e3d 0xc263c780450339 0x16b2186c19f02ed 0xdd41b8802b0026)) (q (w 0x160a009c0e501d6 0xd3414943238002 0x141c2a08422864b 0x2a405880068653) (w 0xcf439a4007842e 0xcf608f84930676 0xdc21b0c0a90f35 0xb941c4436f86ca)))))) (q (q (q (q (q (w 0x129c25484830882 0xccc17243798926 0xbee25982fa86f7 0x3ae072876f01d5) (w 0x130a1bec38b0ed5 0x1d8a053c0a7015a 0x1cc083437f80b6 0x8ac0588140870f)) (q (w 0x86613982190452 0x2d605a80bd0015 0x2a114c0bb01dd 0xe3e032805f80be) (w 0xb1a145c1270515 0xcdc04842c785be 0xce41c143378132 0xe6e02686168673))) (q (q (w 0x426084826b021d 0x1a8a10ec3430439 0x2e4078426b895e 0x36c06a800a873b) (w 0x37c06e800a873f 0xd2438643ad8d96 0xec61aa8302875f 0x18d43a5813707a9)) (q (w 0x11dc24385e0826f 0x1142f843b38712 0x129a022c4090816 0x124c0ba43b58906) (w 0xeee168874082eb 0xb92163c495058d 0x12f21dec5390e16 0x12b21dfc053009a)))) (q (q (q (w 0xfe42d740b38166 0x1b421e0c3350666 0x104416343c38d2e 0xf2e0568664858f) (w 0x76a1e6c4930d75 0x12c435b43cf893a 0x9a40d381ce87ab 0x2ac00881c6834f)) (q (w 0x6d411e41cf8c36 0x6d6247814f07e2 0xfda1ebc48f0dc5 0xf6624781530596) (w 0xf7e247814f0e51 0xf9605b80bf0015 0x16a42bc83af0b3d 0x35e06b8286875f))) (q (q (w 0x5612380150491 0x12dc05383650f51 0x13402984e709da 0xf2e1e58374850f) (w 0x1be2192c16d0649 0x102a1f5c4af093a 0x124424085f3039a 0xfbe1a28788839b)) (q (w 0x13433b86a90de5 0x147417e866700a6 0xff61d383a5024a 0x13426380510ee9) (w 0x9a026c66700a6 0xc44084810f035a 0x97c36140518626 0x6b6194845080a7))))) (q (q (q (q (w 0x10c00083830b2d 0x3f407880b90016 0x12d41da425f8236 0x81c249837d0712) (w 0x40ca81870b2e 0x4bc0218085007a 0x2e4076822d0016 0xc8201ec10b014a)) (q (w 0x10a422c83a3059e 0x56c25683c90272 0xd2c09384a70d7a 0x167c2418477090e) (w 0x1634249837d0712 0x165a09cc55b04a6 0x1ec09c82cf8002 0x21c0428303032a))) (q (q (w 0x47c004807f0086 0x2608d826f01fe 0x156c1a583a30bb5 0x16340c980810212) (w 0x22c0dd80988087 0x167c03c80510086 0x165c19e838b0606 0x47c004800b0002)) (q (w 0x46c07f825f01fa 0x3bc128825304de 0x2608d80fd0216 0x97c07680350079) (w 0x3fc08f80850216 0x3f405c800b042e 0x2405d85810236 0xd616e82d28013)))) (q (q (q (w 0xbd201ec0af0f51 0x111c2f940438956 0x4041d583a080a3 0x1ee06c82ce80f3) (w 0xa2a042c0bd01de 0x19400e855b04e2 0x132200ec579010a 0x2c07f836b01a6)) (q (w 0x20c03f81950606 0x1d403980bb0102 0x41414e8116810b 0x154c08f40878102) (w 0x16fc3018081010e 0x21c1188026810f 0x9e1898311021e 0x21e08f81a70ec1))) (q (q (w 0x40408381a7022d 0x3bc12a8027010e 0x24c04883b9053e 0x21e1fc8694804f) (w 0xd4c1998335096a 0x46408083028117 0xa440ac85dc817b 0xd642d483970652)) (q (w 0x165c04580bd060a 0x413982750dba 0x29405d85810a86 0xcfc14f83b90af2) (w 0xc62013c0270126 0x4040ca8303029a 0x41c087800b01fe 0x22045c6030b7a))))))) (q (q (q (q (q (q (w 0x400340bd822a 0xa342da85dd0062 0x41c13885430012 0x22c2c08255017a) (w 0x20c04080e101de 0x46a004c29f00fe 0x16042ec8797051a 0x3f408382710c06)) (q (w 0x194035800b0af2 0x2603f80810012 0x19610782530571 0x6a4045c2750ecd) (w 0x34e1d18154817b 0x2ce24e81010165 0x1a8a076c49d094d 0x2401340ff8962))) (q (q (w 0x88c08580ee8013 0x9e000859701b2 0xf1c3358341076d 0x9c09384ab07de) (w 0x2ec37f855b0696 0x9e000859701b2 0x19f41e2827101a5 0x19ac1a0851b076e)) (q (w 0xfbc2bc80010956 0xe94197817281a7 0xf240bd808f05e6 0x156c1a581ef00b2) (w 0xf8c330800b01ae 0x742bc83ef01a6 0x42cb858d004e 0x9e330838e803b)))) (q (q (q (w 0x7409380ef0ab6 0x1634000859701b2 0x11cc363401d8176 0x42dd8596811f) (w 0x34c23b872c81a7 0xa1400e40d384a2 0x88c02140d784a2 0x124035810b0696)) (q (w 0xe2c06b859e8087 0x42cb823501a6 0x10c07740d384a2 0x42cb839f04a2) (w 0x16e2021c0d30292 0xda4021859f0716 0x34c0a4839f0016 0x3ba021c0010b2e))) (q (q (w 0x94402180db00c6 0x10e05d80010b2e 0xdc41b183650095 0x19341c7404b86ea) (w 0x12ac24782930ab6 0x1242fd85cb05a2 0x165c24980430af2 0x8a42d483490002)) (q (w 0x47a00ec01d0c66 0x1bc03980850342 0x156c004c0430012 0x93c2c680bb0b8a) (w 0x9c0218579003a 0x93c2c685c50ab6 0x15e40008597003a 0x42cb80d90086))))) (q (q (q (q (w 0xc0c1dd82ee803b 0x165c1828345057e 0xebc2c640278002 0x5ac077819d049e) (w 0x156c03f8081016a 0x86c02480590b4e 0xcc419384ab05e6 0x10c2bc82610656)) (q (w 0x42cb80d9023e 0x2162cf801d051a 0x156c12780090b19 0x15e4024805901de) (w 0x42cb80d90086 0xf7c0ee85ee8013 0xe242418487095a 0x2417980d385a2))) (q (q (w 0x165c06c811f0926 0x35e00e828d0002 0xecc1c484570ba1 0x67421282e506f2) (w 0x1fc04085a902d6 0x12ac06b834b0692 0x19ac18180bb057a 0xedc1c98363074a)) (q (w 0xcf408f8027010a 0x42cb849301b2 0x167c00e828d0086 0x1d6c15286ae804f) (w 0x168c0ce85a706f2 0x15e41e285f50012 0x5ac05a83490b52 0x47c1a5808100fe)))) (q (q (q (w 0x165c00e828d01b2 0x3ea042c0430002 0x6742d140d78746 0xe2416882e505e2) (w 0x35c042800906be 0x2042d480b502d6 0x124c1a5834900fe 0x36408f833d0086)) (q (w 0x42cb801d051a 0xaf406984aa80ff 0x2418182f505e6 0x47c03f80bb04de) (w 0x165c24980d9067a 0x9c00e828d0002 0x35438b40098b3e 0x7c43ad401d8716))) (q (q (w 0x169c07880f90092 0xce416f80b50946 0xe0c021857905c2 0x122c0eb858d0906) (w 0xe2c03d85b908ee 0x42cb80090926 0xbc41ec85a2804f 0xe4024838f00da)) (q (w 0x121c00e804301e2 0xf4c1c182d10b72 0x1ec38880270606 0x42cb838b0926) (w 0x8cc1fb40438012 0xec2d182bd0452 0x29405a87a906e6 0xd7c23b83830086)))))) (q (q (q (q (q (w 0xc0c1e985b9090e 0x124c03d8711004e 0x2400085970716 0x5740ce85a68013) (w 0xc3c2d6402782ae 0x10e16183750f52 0x1b60db831f085d 0xd203dc4730945)) (q (w 0x29c282403588ee 0x21605c827680ff 0xab205ac1270dad 0xa4426040b987ba) (w 0x356212845e81a7 0xb5a032c4b100c9 0x35e30287a905a2 0x4fa06dc0c70275))) (q (q (w 0x1a41ce40f9850e 0x3d406c83ad04aa 0x40618083ce81f7 0x18ca01fc33b007d) (w 0x1d6a082c581049e 0x4260f082130c2a 0x42e1f0841107ad 0x952076c49101d9)) (q (w 0x3ce07880f300d6 0x50a087c1cf0ced 0x92412380530382 0x9240e0819080a7) (w 0x10ba08ac2170b6a 0x242b64117863a 0x4e6000858e8233 0xd7209dc27303b1)))) (q (q (q (w 0x160209fc317066a 0x20c30f40e381c6 0x50e06080148107 0x17e078808500bd) (w 0x91c1228031000d 0xa7408e4085842e 0x180c1c3411d8102 0x2dc07e811d0bde)) (q (w 0x41c03985ee816f 0xff42a840fd823a 0x9cc13141078682 0xb4c03e803482ab) (w 0xa3c069403588e6 0x34e142858080fb 0x37614c80dd0971 0x9c414285ab0b01))) (q (q (w 0x5840b1807e82b3 0x11a40af860a80ff 0xdea0afc0af08d6 0x1cc30f80910076) (w 0x2ec2c0403b807e 0x58618083bc8177 0xf020b9c4730cb1 0x16020c8c2fb0966)) (q (w 0x5342c041a78512 0x5160a28580829b 0x16020d4c2370b01 0x8e42c041b78476) (w 0x70614185808377 0x16020ebc23d0b01 0x2fc2c041d9846a 0x7762478580817f))))) (q (q (q (q (w 0x1602109c24d0b01 0x5242c0422384a2 0x88611085808293 0x1602114c2810b01) (w 0x53c2c0414b8296 0x54e0a98580829f 0x952118c22504ad 0x180c2c04233844a)) (q (w 0x8de3208580846b 0x160211cc6430b01 0x1b142c0423b8cc2 0x28e0518580847b) (w 0x322106c20d0b01 0x17bc2c040c9844a 0x3de11280f6849b 0x4b2094c1290b01))) (q (q (w 0x6d42c0412d844a 0x93e1f28580836b 0x1602004c0090b01 0x4642c0408f811e) (w 0x3ee11280fa8233 0x1602079c22501e5 0x2dc2c0410b8216 0x3f607e8580816f)) (q (w 0x89616485cf0e6d 0x5f20b0c38b02c1 0x4242c9425183e6 0xbac1f9410983fe) (w 0x114c179847502ae 0x5ec15e812f0836 0x944323834d064a 0x11340f980590c76)))) (q (q (q (w 0x18dc179405982da 0xc441f941f382f6 0x4d2128c42508ca 0x8a40eb40ab8156) (w 0x8e41fa41358442 0x3f408e82348453 0x39e05280e681fb 0x170207dc38b01f5)) (q (w 0xe2208ec2fb0626 0x1f400d423981b2 0x6e05880850bb2 0x1f60e281c90bb9) (w 0xf520e2c1e508a6 0xcc1d441c98532 0x150c2ea809b09ae 0x186407084b104e2))) (q (q (w 0x4140e4859302ba 0xce14c80650ae6 0x1ad4343875f0aad 0x15cc0e485930066) (w 0x16542c1829900ca 0xf62d6803c8067 0x12c414c862f056d 0x160c2ca820f00cb)) (q (w 0x165204dc5950886 0x82a032c44300ca 0x16542c184b10136 0xa6425884a88137) (w 0x4260848572820b 0x26c08480650209 0xcc2b185950b06 0x109c0a783f28067)))))))) (q (q (q (q (q (q (q (w 0x26e23e859080cb 0x4160d3814d03ad 0x1e624e836700f1 0x212084c34308a1) (w 0x1e1c3cf4085815e 0x54c0eb414d864e 0x177401885b4829f 0x54e1a4821c8063)) (q (w 0x132c13080b500b9 0x2a41b084bb0a3a 0xd04153845280bb 0xbbc021864f065a) (w 0x2bc02e40b58692 0xbc20e866b016a 0x89202ec34905de 0x29c3bd40b58162))) (q (q (w 0x9ec13386bf015a 0x82e129857883cb 0x4f438086b10079 0x17fc16a82c302be) (w 0xf741e182c30ef2 0xa443b9403d842e 0x6d410a82450492 0x31c25b413d832e)) (q (w 0xb400a40c78186 0x13c406386190ec6 0x5610b809f09ce 0x15e2016c0010aad) (w 0x12240dd415f831a 0x4bc0d4418d88ea 0x52e0a58578836b 0x87623b848b0351)))) (q (q (q (w 0x48c10686e10499 0x8360ae84028247 0x642031c0630af1 0x2fc0a741918716) (w 0x79c16181ac829f 0x9cc3cf83410662 0xf1c1178543076e 0x2bc0008349024a)) (q (w 0x1c8c0f58218835b 0x1acc28d84db09de 0x172c177802f0cfe 0x11440df83a5074e) (w 0x6fe1a4845503da 0x1acc26d84ef0431 0xf420f3c3a5074e 0x10c17341eb895e))) (q (q (w 0xaac11383728087 0x14fc0e883ed07ce 0xfbc1a0851b0d12 0x85c06782c30cd6) (w 0x866249823883db 0x472080c4930201 0x124c0b0411d8716 0x4ce249813282c3)) (q (w 0xd2112c1dd0451 0x2bc003403588e2 0x80e1018578800f 0x15e2102c2050af1) (w 0x5142bc4207840e 0x7de0fb8578828b 0x15e2107c20f0af1 0x104c2bc4227882e))))) (q (q (q (q (w 0x94e20a85788453 0x15e2109c2130af1 0x7ec2bc42118422 0x7e60fc857883f7) (w 0x15e20bfc17f0af1 0x1ac2bc41818302 0x1a6034857880d7 0x15e2033c0670af1)) (q (w 0x5242bc406180c2 0x6160c285788293 0x15e20b3c1670af1 0x51c2bc416982d2) (w 0x60e0c18578828f 0x15e2111c2230af1 0x62c2bc4187830e 0x6260c485788317))) (q (q (w 0x9620b5c16d02d5 0x5b4118425582da 0x5b60b682328463 0x8ce0ee814b07e9) (w 0xc0a0eac1d502d5 0x14a12bc3510e7e 0x19c04c40c7818e 0x94a038c071040a)) (q (w 0x1204204840f02d6 0x4120b5c6f90876 0x4162428473017e 0x96614e84470f31) (w 0x68408981a70195 0x7ec0ca40bf817e 0xc0a040cb840e 0x131426080d109ce)))) (q (q (q (w 0x8b40bc827304ea 0x21412381630456 0x8e2001c217048a 0x56c08f8483007e) (w 0x44e06c849301a3 0x252084c4330211 0x129a01bc099006e 0x1e12028c4a900a2)) (q (w 0x1a84340409584ea 0x86c337843108d6 0xfc08f416382ba 0x8ae103815e82f3) (w 0x5e00c8017038d 0x7a42d081d10eed 0x8b603086cc8033 0xb9c04e82d50dcd))) (q (q (w 0x38c08c423987ba 0x98e17385a284bf 0x33612981670199 0xec213bc15d0c01) (w 0xe2c0b081eb0a96 0x109c103846483d7 0x484074427b844e 0xc0c2ad836700ae)) (q (w 0xd3c19f835506b6 0x192c07c82f480af 0x17ac0d182390616 0x12ac26c85df0da6) (w 0x11c403d40e98b46 0xb1c29d830280f7 0x18d404440f98822 0x226167812d0716)))))) (q (q (q (q (q (w 0x17b40e641218dba 0xc0a0d1c43b04d6 0x168a080c101023a 0x7362d3856d007a) (w 0x111c0ca81470c11 0x12a4239849f0606 0x9ae1f084a701da 0x474181829901d9)) (q (w 0xb2c0b940ed8322 0x4020a8c42b02a2 0x58418141018322 0x21a08ec11d0322) (w 0x92c16884310182 0x21e0ae83a904ee 0x3fc27b834f0605 0x10ec1f58253041e))) (q (q (w 0x103c020869481ff 0x10ec1fc849102d6 0x1182020c6f90902 0xb7c18183550852) (w 0x4fc04840418082 0x112c22981e1012e 0x1a400540918862 0x9cc2a1406380c6)) (q (w 0x5341ee836d0652 0x10041a084330212 0x1b641e4839504fe 0x85c36783ef0692) (w 0xc1ff860480d3 0xa9c151867b0bba 0x25e10b86cf0692 0x7b4089828d0005)))) (q (q (q (w 0x85c07086cf00d2 0x554155413f86ee 0xa3404a85dd0062 0x4fc2d280050226) (w 0x2d416a8042812b 0x1b3c00183dd0586 0x6ca021c085042e 0xa3404240b58336)) (q (w 0x169c04b81130a86 0x2541bb80e10b52 0x54c17a40958b1a 0xdd41b9801106c6) (w 0x2c60588017038e 0x10e14680310085 0x44e1bb80e10226 0x25604a85850b36))) (q (q (w 0xa3c152808d0229 0x3cc04280a90182 0x1c1c01685d90a86 0x2c41a48127012e) (w 0x42c9859500d2 0x4e4191821701c2 0xb60048095071a 0xf242b483950359)) (q (w 0xfbc1a480690db2 0x8bc104850080d3 0xe6c0e785b30d9e 0x169407b808d8276) (w 0x1a610b80690ad6 0x1a404ac1250ad9 0x27c06384e680d3 0x182c01e80b1012f))))) (q (q (q (q (w 0x16242c585610b56 0x1a610b802d00d2 0x4ec01e80b10179 0x159406486cf0b56) (w 0x1a42cd85850b3a 0x128a034c02d042e 0x12d40a5809102e6 0x168c2ad80490836)) (q (w 0xb0c0fa82f308a2 0x1e7c1958331057a 0x1a424983b70682 0x1b641ca83ef0002) (w 0x24616783490792 0x2c10a814903ad 0x30406f8247049e 0x25404840bd8476))) (q (q (w 0x2f2048c5a9005a 0x76c2248339046a 0x1632063c4930946 0x1b541c040918122) (w 0x129c254848308f6 0x11ec00540c98926 0xa340d080c7020a 0x8ec25a80350192)) (q (w 0x1a404880010b1e 0x8e2016c02d0722 0x1c3c18140358cd6 0x6a034c21100d6) (w 0x17642a182af0332 0x50439e401b8002 0xd0420082c506da 0xcf4034409183ce)))) (q (q (q (w 0xd2c14680d904de 0x13ac04883c90006 0x6c13a82730a02 0xb3c2d381ed0d9e) (w 0x4070844d042e 0xc0a001c02d0012 0x10c00dc33d04de 0x84403580d90e1e)) (q (w 0x407085a70ab6 0xc093802d059e 0x4b404640038012 0x10e10b856d0b4e) (w 0x8ca034c003012a 0xd0420082bd07b6 0x2040c181de811b 0x65409181a10886))) (q (q (w 0x89409a821100ca 0x29419f834b057a 0x1acc00983c90796 0x89c0a581dd011a) (w 0x4e1f7839b009a 0x4c2d184ab0069 0x15b42d3812507de 0xc0168069089a)) (q (w 0xb3a001c59f0b1a 0x4e2d3858d0226 0x4ec2d5808b013d 0xf8c2d4856d0162) (w 0x169c10b86cf039a 0x282009c58d0026 0xb1425e8677043e 0x12c1b1839906e6))))))) (q (q (q (q (q (q (w 0x140419481090a36 0xbd41b283be805b 0xbe415f8347037a 0x140406d802d05ee) (w 0x19dc16d85b0805b 0xb405680a700fe 0xa4414781d10a02 0x1a6c06f800a805b)) (q (w 0xd604081f9023e 0x81403880370015 0xd5c01a824d00e6 0xd6249823b0166) (w 0x20c1814037851a 0x10ac05e874104ae 0x106c17385a303ba 0x69c039803b0372))) (q (q (w 0x78401a81a1028a 0x63c2ad80370552 0x12e2d484930ada 0x69401b86470ab5) (w 0xb61dc82a1005a 0x1a54127848b03ad 0x1cc102803b045a 0xde01a80bd0342)) (q (w 0xa3c14880b90059 0x77420d8262805b 0x1cc10280370372 0x156c01a81a1028a) (w 0x15b4138802d0a8a 0x169c2d480090096 0x4e0098003059e 0x47c241803f0d29)))) (q (q (q (w 0x442016c49302b6 0xb201ac0fd00ce 0x29c075403781be 0xa8c1cd81d10a02) (w 0xbb41b9403b8522 0x4e009858c807f 0x15b425781610111 0xc00985ab0a86)) (q (w 0x18d43d8404b859e 0x12bc1c5816103d6 0x156c103860c80cb 0x99c0998427028e) (w 0x4b42b684af039a 0x4c025827100ca 0x156a025c2cf0006 0xe8c04e86f703ca))) (q (q (w 0x9ec07485a30956 0x464249844d00ae 0x169c2578133032e 0xe02580130006) (w 0x944181834f08c5 0x4e25782270296 0xe2c68003059d 0x342025c2030db5)) (q (w 0xc249829901b2 0xe0c14c817880af 0x17fc14f80530182 0x932032c2170b56) (w 0xa64159820303ee 0x194034c21301a6 0x15c1c880030ada 0x83c105857a80af))))) (q (q (q (q (w 0x19600180570962 0x1941c882990191 0x15e00180570962 0xaea032c2030529) (w 0x84c25980d30096 0x16ac10b80968097 0x20e058807f8bfe 0x153201ec56d007a)) (q (w 0x16a42d3803d0426 0x15c2598101053e 0x4742b6403d8006 0x16ac13886868113) (w 0x15c01e820f0112 0x12c001403d8006 0x1a02001c057007a 0x19ec2f9803d8862))) (q (q (w 0xacc0f0820303ee 0x4400781c680af 0xb3a007c0170b96 0x3040ad40038006) (w 0x5e08780e48023 0x22613782790605 0x183a045c1450455 0x4bc0a385d9052a)) (q (w 0xa5400d408d82be 0x1a3200dc07300ea 0xd7202ec05d037e 0x26419b81b9062a) (w 0x70c042407380e6 0x35c2e5802f0152 0xddc00782c30c0a 0x86203ac0cf005f)))) (q (q (q (w 0xd240174091890e 0x65c2c685a90b46 0x124406c82590cb6 0xbe25a859f0452) (w 0xd24161805d05e9 0x15ac2b28567001e 0x8a4017805d8ac2 0xdd41b18152805f)) (q (w 0x1ca04ac0d70f52 0x156c2a1806b04e2 0xa340a38713010a 0x124425a826b0cb6) (w 0x94077407384b2 0x11403d81470302 0x12d4218865b0816 0x9641f084910cf6))) (q (q (w 0x163403981e10006 0xf84183837701b2 0x16a42b68003005e 0xd2410b8074805f) (w 0x36424885a3008b 0x16a42c6800300ba 0xb7c048402f805e 0xbc2cf405d860e)) (q (w 0x1ce00683ac805f 0xec1af86710b69 0x67c248813b0f52 0x5405781c70b56) (w 0xfec070839100e6 0x35a048c00300eb 0x16141a480530182 0x1cc00a80910b16)))))) (q (q (q (w 0xe440e382170b56 0xfec01780e1015e 0xbe16780030922 0xbc00180fb0ad9) (w 0x3041618094805f 0xec05885b5002a 0x71c2d5819f0276 0x16a424883fb015e)) (q (w 0xb3c2c68003005e 0x5e00b8500802b 0xc0c08d81510189 0xa3435e826f0be6) (w 0xbe30c85dd0182 0xf8406682c70612 0x540ce81570922 0x214378403b8006))) (q (w 0xd9c303828d0746 0x84438783030112 0x156c06c805d00d6 0x168c2cf81ed024e) (w 0xddc0018253089a 0x1d400a803b0ada 0xee167858d0006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,87),(1,1884200),(2,62126769430560),(3,387343656371265542),(4,1253428),(7,62128916963333),(8,9224480054319940878359),(9,72846230253996941488062504),(10,131954280669224),(11,17531379946473710508253204),(12,1819489986874253350),(13,968380032824254605),(14,123709487784083),(17,18135842856281024290144260),(18,9003056068993060470933),(19,132506519412775),(22,1080990368836075670),(23,4685803662688975393862115924549670),(24,4161183751),(25,117655261069376),(26,68007648936645619731562536),(27,1080990368836075655),(28,972895727280881799),(29,123158187647016),(30,137453383434351),(31,45085412720649),(32,42540184515161070453434489000730935469),(33,1035911481541435424),(34,609131484625743565971115221045),(35,7305658333200229924999),(37,123708010561576),(38,27447787545),(40,1153056760040767660),(41,288263914612105238),(42,436871705521192977),(43,532372554574119449966532108328),(44,1108011409998159889),(47,7969682573058819375249),(48,79723788034088),(49,84122438541352),(50,106115691323432),(51,79723788017704),(52,12952436776),(54,15906668685),(56,936843839980740648),(60,15101288663),(61,17181876462),(62,7449518127),(63,3689637074257804730372),(65,4169414555809024901145),(66,47283161178133),(67,1153039709019553833),(69,72846340749789057327202344),(70,574473396352861356622919147560),(71,1130504672546816052),(77,15973769406),(81,968358592548855860),(83,222652782518278),(85,238718270792998917),(90,62127776178221),(91,9866190900),(93,10268876852),(95,105013494980660),(98,10402971780),(101,132503634845736),(102,9076883578784056729640),(103,454899300049502253),(105,12953559092),(106,72846562326921515114274992),(107,9076766440655134785556),(109,1677885447),(110,14429986963),(113,8412152194057900466201),(115,81915294171144),(118,9445773420962701123737),(122,1040455223410622617),(124,633898146676437118664979464407),(127,9445818460258180800552),(130,138000320208948),(131,4169401047209971286041),(133,1085494519158644788),(139,130307430523052),(140,426008),(144,77380144799409564889292841),(148,828757999954894900),(149,16779108527),(150,10200981525),(153,140753663353004),(155,140753663434968),(157,35738087759897),(158,315820090238263179722397428269205258706948),(161,10847365614963398082566),(162,95118829191208),(164,90718635196456),(165,125905154768936),(167,9003042535650968510516),(172,12953559065),(177,1126018111255396393),(178,1532054),(179,127005338427432),(180,127004801294376),(182,105565531840553),(186,16174997697),(191,101716705206312),(194,128104312938536),(195,6789194543930004275240),(196,8560081975006121230376),(197,8560118009300832550952),(198,1022420481855356980),(206,132506655170726),(209,77380513806356338425209040),(212,9002857885867223318580),(215,102266125295759),(218,9002857885867222401061),(219,9002839868169239298100),(221,9002857885867223187508),(224,106115557072948),(226,508950741915131945),(227,3557064724),(228,16175128769),(229,1153058959735447742),(234,105014568730665),(235,9002857882567748780084),(236,846777896022474804),(238,16443547700),(249,609138438938087785239549386760),(251,106114751782952),(253,132503030849576),(254,106115355779217),(255,132506654875825),(256,72846562344937562890952871),(257,106114751766568),(259,132503030833192),(261,106115288473640),(262,60480052076566),(269,60480052314153),(270,950362887817560116),(272,12550823988),(273,101715093651496),(276,128108608659496),(280,101715026550825),(281,8560320698773867495464),(282,12685000756),(283,1022420481855488052),(285,14429610036),(286,1153056760711847988),(287,1085491219684073617),(288,17181425775),(294,11678351412),(295,10000318516),(297,132506789404712),(298,105565532651561),(300,1080990919195885743),(301,6899487650419889782828),(303,1026874047126208553),(304,6375989316),(306,137454054727873),(315,60480052248617),(318,56628405936150),(330,12953575596),(333,9003056068993060839629),(346,65591162482580255528812680),(352,62129185644621),(355,1085494519158989007),(359,214),(364,2140020493476518051844),(376,6778568712),(382,224306412503116),(383,1085495068847775951),(387,1044962122311327951),(388,132506655170695),(390,274745968568901670),(416,53331616104480),(427,123709689569425),(432,218256615055366),(439,6174179347),(447,29139809804310),(449,118761685827734),(455,84122438606985),(468,140744401141801),(470,127008090284164),(472,1085491219885859022),(475,427891448395448396),(486,132505581133996),(500,968375085223280776),(501,132506655138011),(503,6510190624),(518,1085495069048881318),(596,17181819070),(597,1867845),(605,216055242866692),(609,222652312633348),(619,3172948079714691497988),(635,9445818464106941358256),(640,217707194990636),(643,224854020571180),(644,274751466596843564),(649,288265014862004268),(673,4026966036),(678,140751918342328),(679,454896551270432809),(680,508960090381361177),(725,4026966041),(726,373841655125557252),(729,29139205824534),(732,118761685926038),(741,62128917086216),(748,4026966052),(750,4161183782),(753,454892702644117542),(754,56631627259945),(755,125357211033664),(758,9445818464106941382829),(761,16845750444),(763,38487470710809),(765,62128917102600),(766,609131789255712054971575115801),(767,3557064729),(775,869299194036617277),(777,135255903920318),(785,26391030841369),(786,62127104729096),(791,12953559214),(795,9076870067985173766183),(796,9076838540034976899143),(811,436884902009765913),(814,91812442480676),(815,140750441906352),(821,6510305348),(822,17181818943),(827,218254736023556),(828,22542136057863),(829,62129789739056),(832,137454927143102),(834,292763115857453076),(841,56629546958889),(842,118211594469526),(844,22542136057861),(846,22542136057876),(855,17247895616),(857,224306882388046),(860,140753663148134),(862,1126026915469590718),(876,62128917299232),(878,55528894308372),(882,828746454143213701),(885,7121298999747664085137),(886,62126970576913),(889,436884899660742676),(892,140754267545831),(902,508967236401635369),(904,1108005919353659542),(909,255035294982229660999998291972),(911,1071984270166999238),(912,123709488111800),(914,454892702778335252),(921,1130538760830238870),(922,9076870059187202670742),(923,454892702778163205),(941,56628070391816),(942,56629010014249),(946,436884902143983641),(948,56628070391833),(950,26391030824985),(960,508942496182009897),(969,55529364168745),(972,1080994767486582974),(990,3557105669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2074425,get4 s2074425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2074425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x12040d183070761 0x1761f584af0df2 0x54129803b059e 0x183c2ec40158006) (w 0xee1058187025e 0xcb420e841f04b5 0x19ec22a819500fa 0xec0f0820303ee)) (q (w 0xbbc33585cb0092 0x541a485a30956 0xfa405280d68077 0x168c035c2490182) (w 0x124401d8157030a 0x82c0018229042e 0x16a414c8349002a 0xd7c1c04073802a))) (q (q (w 0x4b4177837305a2 0x124403ac3490956 0x1cc1c885a90452 0x37403140738006) (w 0x18e10582b1011a 0x1534031829900ad 0x15e00a820b00e6 0x18e1a4821700d5)) (q (w 0x55c01d80650315 0x12ac2e5804900c6 0xc24880570b46 0x16a400a820b00e6) (w 0x1d41f1807e8077 0xc248800f0ada 0xec1c88015053e 0x724167859f0b52)))) (q (q (q (w 0x3b2007c0150006 0x50c06b403b8966 0x16b425d834309e6 0xdcc39b83650582) (w 0x15e10b84ab0b46 0x36c02b83e30105 0x3fc2b6812d0b52 0xfec248829f0966)) (q (w 0x5400782cf0076 0x8840db400f8006 0x7740668025032a 0x94c1f0810b0296) (w 0x12ac0928106802b 0x4642c6859f0b52 0xf8411940578452 0xedc13082bd0956))) (q (q (w 0x154436c83a5074e 0x16342cf85a9024a 0x3c00180570232 0x334126405786ee) (w 0x1244031c3e10216 0x19ac1a082fc80cb 0x19402683ef0956 0x13608c858d024a)) (q (w 0x124406684810255 0x15c007804c80cb 0x3c031404d8006 0x632031c0030922) (w 0x103438f8167046a 0x62a035c2530876 0x1ce12981fb02ce 0x52400581030145))))) (q (q (q (q (w 0x22c0398129032a 0xb4417182f10092 0x94c11180bb00d6 0x1c4416f830280d7) (w 0x1af421480bf0706 0x81c03b81050372 0x9341d68235028a 0x1664035839100ca)) (q (w 0x1244007805700c6 0x1a4167804d0006 0xa3c09e404d801e 0x6ac0c48157048a) (w 0x8542c68119085a 0x8424e8367091a 0xc6c1668303001a 0xfc41fa8025060e))) (q (q (w 0xf84114814b03ba 0x36001800f0922 0x5a403080df008d 0x1c40d7402185c6) (w 0x1bc03381650126 0x84127800b006a 0x156c03c80b706ae 0x16a425581190dda)) (q (w 0xc007804d001a 0x5fc00a400d859e 0xfac248819d0026 0x9b4134810c8027) (w 0x32c08b81cb00da 0x13dc2f681a308b6 0x4c17f830306aa 0x10ec12983eb095e)))) (q (q (q (w 0x1340078003001a 0xe007804d0096 0x19dc34280050a01 0x4ec09285b30d32) (w 0x1ccc253400d815e 0xea414680c105a2 0x3e249875d04fa 0xe0c24182d102c5)) (q (w 0xdba009c493070a 0x30401640158152 0xc3ae827d051a 0x8a010c2cf0b4e) (w 0x5c40e3402386c2 0xa3402785dd000e 0x10c41f0879903e6 0x1141a4867b0b46))) (q (q (w 0xddc010849101b2 0x167c00181f1053e 0x3c431782b4804b 0x6c1c781fd0102) (w 0x2942d180590ab6 0x85c00185430a9e 0x18e200dc0dd01b2 0x168c33d85fb07c2)) (q (w 0x71c36e816f02e2 0x1774018800702ae 0xb605a8512800f 0x1c01681650035) (w 0x36408f8349038a 0x84248858d0532 0x167c012800306ee 0xa640b286ea800f)))))) (q (q (q (q (q (w 0x1634138855b0182 0x342d5805500a6 0x85c2b6812d038e 0x1e00180070462) (w 0x188c1bf80c305b1 0x167a006c1f10276 0x3d2003c5a9000e 0x1c010803b02da)) (q (w 0x342c6401b8006 0x17fc05587210262 0x8c410b80070ada 0xb3c2d480030036) (w 0xf2006c009000f 0x574125820d051a 0xa34120867a8037 0x167c2b684b50eca))) (q (q (w 0x34001829f03e2 0x124c008801a8043 0x167c1c885fc8023 0xa6400884830037) (w 0xc006856d0926 0x46010858d0b4e 0x142435e81970be5 0x14146825d04b2)) (q (w 0x7c409287650cae 0x167c0038011053e 0x16001800d0ada 0x6c1d6848b029d) (w 0x7742b684930722 0x38c002858d02b2 0x34008859f0ada 0x160018377000e)))) (q (q (q (w 0x156416880490c49 0x4c1c1805f01e2 0x1c05d800301b2 0x36002801d0716) (w 0x7c0eb812b0469 0x3c424184770916 0x2ec01c800b0b72 0x3406c801d0716)) (q (w 0x142006c005000e 0x342b64011852a 0x6e3b485a68027 0x1634009800303e2) (w 0x2c082824c803b 0x197c01b84a903a6 0x34c11d82650532 0x14003801d0966))) (q (q (w 0x1c3401f817c803b 0x6ec218812f014a 0x122c1af86810352 0x103a00fc1f10906) (w 0x6a4250812f0cba 0x7c4249848b003e 0xb8c060869508ee 0x8dc0ec824f01ce)) (q (w 0x7c43b6812f00b6 0x1a04073808e803f 0x1e04223828d0486 0x4bc00f8271046a) (w 0x1c02d86230eda 0x7e00181f1003a 0xb8c060821d0d29 0x860ec824f01ce))))) (q (q (q (q (w 0x8d43c084470cd9 0x7c097802104e2 0x1c0f8805b0eda 0xc0068255003a) (w 0x1a52006c58d0026 0x41400582e301be 0x4411d82650906 0x74249800d0966)) (q (w 0x162d48007000a 0x1e33c80a70d39 0x352002c005059d 0xcc410d400b8536) (w 0x1acc17682e9078e 0xd9400a82a306e6 0x141c38d84d70046 0xac0bb81310a02))) (q (q (w 0xa3c3ad827d02ba 0x3610b87bd0522 0xa6c01784250401 0x674208830308e6) (w 0x26c01382c70612 0x10ec2d186130d7a 0x14001800d0b4e 0x124c1bb829f051a)) (q (w 0x33c05482d8801b 0x85c3de86dd0bc6 0x49434280168023 0xc008800d015e) (w 0x1422006c291051e 0x38c32b8027061a 0xc002800d0232 0xb3c1bb8291051e)))) (q (q (q (w 0xcc0ba858c801b 0x4e002844d0002 0x4a00ac0270b45 0x462006c59f001a) (w 0x10ec2d3800f0036 0xc00284af0952 0x36006828d059e 0x177404287250029)) (q (w 0x40028119042e 0x342cf87650006 0xb440608734802b 0x9dc349824b0862) (w 0x5e35c849302ba 0xc002844d0d5e 0x7600680150037 0x7e0ce830903a9))) (q (q (w 0x1622010c2990b19 0x8400e40258532 0x9cc0084015802a 0x5600a82ce8023) (w 0x113401980210035 0x6d200dc001000a 0x464004876d04aa 0x1ec2d184850022)) (q (w 0x10ec1f580f90df2 0x12bc043829f0b4e 0x3400182a904e2 0x261678015000a) (w 0x422680170065 0x4600284af0006 0x14257838b026d 0x17dc31b817a802f))))))) (q (q (q (q (w 0x179c00b856100b6 0x120421d801f0926 0x21c00880250df2 0x24019800d0006) (w 0x542578001089a 0xa5c0204017800a 0xfac00b829503fe 0x21c00880250876)) (q (w 0x5425780090066 0x1422680030002 0xa40624009801a 0x10c011811b0dca) (w 0xa8406085010ab6 0x9f4146828f054a 0x7a40f181ef0eba 0xa7c0b687bd0012))) (q (q (w 0x1bca006c5a70006 0x4626180a70186 0x1a6400880270031 0x3408c81250cf2) (w 0x360018009000a 0xc2d385e50b45 0x4001800d04be 0x2a006c0130b3e)) (q (w 0x184c35e830308e6 0x10441f0801f058e 0x124400481e10006 0xa7c002800d0876) (w 0x1b7415080848017 0x2c2d1825f0f26 0xb3c00180010012 0x1abc336801a8017)))) (q (q (q (w 0x3421d844d0016 0x169a005c59f000a 0x1c08c400d8bca 0x21c0078019054a) (w 0x242d385a3004e 0xc0058005095e 0x6415280068023 0x169c08c815d010e)) (q (w 0x242578011001a 0x1e001800b000a 0x4cc11e81b10351 0x8fc1ad825508c2) (w 0x12142ad85a30242 0xfac37c807b0822 0x784003843b00ba 0x7bc249829f095e))) (q (q (w 0x1400580090006 0x70415b4007859e 0x784043800f051a 0x16341e684af0012) (w 0x1422680070066 0xe001800b0002 0x12bc21d83eb0081 0xc2d3400d8326)) (q (w 0xcc2c683cd001a 0x784002844d000e 0x580010012 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h33 h36 h44 h52 h58 h59 h60 h62 h64 h79 h80 h81 h91 h106 h111 h126 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3959 u14 14) u62 62) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2074425 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1218,(R (R (R Z2615 u52 52) u59 59) u179 179),(R u1 Z3 1)⟩,⟨(R u79 Z334 79),(R u78 Z1532 78),(R u121 Z2939 121),(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1895 101),Z3521,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1021,(R Z2217 u111 111),(R (R Z4048 u62 62) u126 126),Z1021⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R (R Z2777 u53 53) u62 62),(R u65 Z65 65)⟩,⟨(R Z429 u137 137),Z1608,(R u127 Z3246 127),(R Z429 u137 137)⟩,⟨Z794,Z1957,Z3668,Z794⟩,⟨(R u21 Z1082 21),(R Z2325 u111 111),Z4144,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1355 27),(R u127 Z2840 127),(R u65 Z128 65)⟩,⟨Z512,(R u36 Z1724 36),Z3323,Z512⟩,⟨(R Z906 u17 17),(R u36 Z2016 36),Z3817,(R Z906 u17 17)⟩,⟨(R u21 Z1140 21),Z2450,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z173,(R u21 Z1456 21),Z2909,Z173⟩,⟨Z565,Z1809,Z3449,Z565⟩,⟨(R u27 Z954 27),(R u57 (R u42 Z2067 42) 57),Z3925,(R u27 Z954 27)⟩,⟨Z1182,(R u121 Z2516 121),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1222,Z2641,(R u65 Z19 65)⟩,⟨(R u79 Z346 79),(R u78 Z1543 78),(R u121 Z2943 121),(R u79 Z346 79)⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1907 37),Z3598,(R (R u78 Z719 78) u80 80)⟩,⟨Z1038,(R Z2222 u111 111),Z4072,Z1038⟩⟩,⟨⟨Z88,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2795,Z88⟩,⟨(R u42 Z469 42),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 (R Z3261 u111 111) 127),(R u42 Z469 42)⟩,⟨(R (R Z798 u14 14) u15 15),(R u37 Z1961 37),Z3746,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1105 85),(R (R Z2353 u14 14) u62 62),(R (R Z4163 u62 62) u126 126),(R u85 Z1105 85)⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u127 Z2852 127),Z141⟩,⟨Z521,(R u42 Z1732 42),Z3328,Z521⟩,⟨Z923,(R u36 Z2028 36),Z3825,Z923⟩,⟨(R u21 Z1144 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z181,(R u85 Z1475 85),(R u57 Z2926 57),Z181⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1822 36),Z3489,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z972,(R u121 Z2106 121),Z3933,Z972⟩,⟨Z1193,(R (R (R Z2563 u52 52) u58 58) u178 178),Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1227,Z2674,(R u1 Z38 1)⟩,⟨(R Z400 u80 80),(R u27 Z1558 27),(R u127 (R u121 Z3036 121) 127),(R Z400 u80 80)⟩,⟨(R u79 Z761 79),(R u101 Z1932 101),Z3604,(R u79 Z761 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2275 u100 100) u106 106) u124 124),Z4125,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z102 1),Z1325,Z2806,(R u1 Z102 1)⟩,⟨(R u42 Z479 42),Z1647,(R u127 Z3299 127),(R u42 Z479 42)⟩,⟨Z894,(R u37 Z1972 37),Z3755,Z894⟩,⟨(R u85 Z1109 85),Z2383,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z155,Z1434,(R (R (R Z2880 u52 52) u64 64) u184 184),Z155⟩,⟨(R Z534 u15 15),Z1765,Z3413,(R Z534 u15 15)⟩,⟨Z928,Z2046,Z3871,Z928⟩,⟨(R u85 Z1158 85),(R Z2482 u111 111),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z285,Z1500,(R u121 Z2930 121),Z285⟩,⟨(R Z613 u80 80),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3498,(R Z613 u80 80)⟩,⟨Z992,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4019,Z992⟩,⟨Z1200,Z2589,Z1200,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),(R (R Z2698 u100 100) u124 124),(R u1 Z45 1)⟩,⟨(R Z405 u80 80),(R u127 (R u79 Z1589 79) 127),(R u57 Z3124 57),(R Z405 u80 80)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u101 Z1936 101),Z3661,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u21 Z1077 21),(R u37 Z2285 37),Z4133,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1337,(R (R Z2832 u53 53) u63 63),(R u65 Z116 65)⟩,⟨(R u78 Z496 78),(R Z1657 u80 80),Z3318,(R u78 Z496 78)⟩,⟨Z899,(R u101 Z1996 101),Z3773,Z899⟩,⟨Z1128,Z2435,Z1128,Z1128⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1445 u91 91) u124 124),Z2893,(R u36 Z160 36)⟩,⟨(R u79 Z545 79),(R u36 Z1774 36),Z3427,(R u79 Z545 79)⟩,⟨(R u27 Z941 27),Z2053,Z3911,(R u27 Z941 27)⟩,⟨(R u85 Z1169 85),(R (R Z2486 u80 80) u111 111),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z1525 u14 14) u62 62),(R u121 Z2934 121),(R u78 Z291 78)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1875 37),Z3505,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2188,(R (R Z4032 u62 62) u126 126),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1214,Z2593,Z1214,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1219,(R (R (R Z2616 u52 52) u59 59) u179 179),(R u1 Z5 1)⟩,⟨(R u79 Z335 79),Z1537,(R u121 Z2940 121),(R u79 Z335 79)⟩,⟨(R u78 Z650 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3522,(R u78 Z650 78)⟩,⟨Z1023,(R Z2218 u111 111),Z4069,Z1023⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R (R Z2778 u53 53) u62 62),(R u65 Z67 65)⟩,⟨Z455,Z1609,(R u127 (R Z3258 u111 111) 127),Z455⟩,⟨Z795,Z1958,Z3670,Z795⟩,⟨(R u21 Z1083 21),Z2329,(R (R Z4146 u62 62) u126 126),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1358 27),(R u127 Z2841 127),(R u65 Z129 65)⟩,⟨(R u27 Z515 27),(R u42 (R u36 Z1726 36) 42),Z3325,(R u27 Z515 27)⟩,⟨(R Z908 u17 17),(R u36 Z2017 36),Z3822,(R Z908 u17 17)⟩,⟨(R u21 Z1141 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z175,(R u21 Z1461 21),Z2910,Z175⟩,⟨Z566,Z1811,Z3470,Z566⟩,⟨(R u27 Z956 27),(R u57 (R u42 Z2070 42) 57),Z3930,(R u27 Z956 27)⟩,⟨Z1187,Z2541,Z1187,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1223,Z2642,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z349 u69 69),(R Z1548 u126 126),(R u121 Z2944 121),(R Z349 u69 69)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1908 37),Z3599,(R (R u78 Z720 78) u80 80)⟩,⟨Z1040,Z2256,Z4075,Z1040⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2798,(R u1 Z90 1)⟩,⟨Z473,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u127 (R Z3262 u111 111) 127),Z473⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1969 37),Z3749,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1106 85),(R u78 Z2359 78),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z149,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2855 u117 117),Z149⟩,⟨(R u27 Z522 27),Z1757,Z3352,(R u27 Z522 27)⟩,⟨Z924,(R u36 Z2029 36),Z3854,Z924⟩,⟨(R Z1154 u151 151),Z2472,(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z184,(R u85 Z1481 85),(R u57 Z2927 57),Z184⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1825 36),Z3491,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2109 121),Z3936,(R (R Z983 u81 81) u91 91)⟩,⟨Z1194,(R (R (R Z2565 u52 52) u58 58) u178 178),Z1194,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1228,Z2677,(R u1 Z39 1)⟩,⟨(R Z401 u80 80),(R (R Z1577 u15 15) u63 63),(R u127 (R u121 Z3037 121) 127),(R Z401 u80 80)⟩,⟨(R u79 Z762 79),(R u101 Z1933 101),Z3610,(R u79 Z762 79)⟩,⟨(R u85 Z1060 85),Z2276,Z4126,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1328,Z2812,(R u1 Z103 1)⟩,⟨(R Z480 u14 14),(R Z1653 u80 80),(R u127 Z3300 127),(R Z480 u14 14)⟩,⟨Z896,(R u101 Z1985 101),Z3756,Z896⟩,⟨(R u85 Z1110 85),Z2387,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1437,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u36 Z156 36)⟩,⟨(R u79 Z539 79),(R u36 Z1770 36),Z3415,(R u79 Z539 79)⟩,⟨Z929,Z2047,Z3872,Z929⟩,⟨(R u85 Z1159 85),(R (R Z2483 u80 80) u111 111),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1501,(R u121 Z2931 121),(R u78 Z287 78)⟩,⟨(R Z614 u80 80),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3500,(R Z614 u80 80)⟩,⟨Z995,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4024,Z995⟩,⟨Z1201,Z2590,Z1201,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1245 57),Z2753,(R u65 Z62 65)⟩,⟨(R u1 Z408 1),(R u127 (R u79 Z1595 79) 127),(R (R (R Z3129 u53 53) u62 62) u63 63),(R u1 Z408 1)⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R u101 Z1937 101),Z3663,(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R u21 Z1078 21),(R u37 Z2287 37),Z4134,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1338,(R u127 Z2837 127),(R u65 Z118 65)⟩,⟨(R u78 Z497 78),(R Z1658 u80 80),Z3319,(R u78 Z497 78)⟩,⟨Z901,(R u101 Z1997 101),Z3774,Z901⟩,⟨(R u21 Z1130 21),Z2437,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1447,Z2906,(R u36 Z161 36)⟩,⟨Z547,(R u36 Z1775 36),Z3428,Z547⟩,⟨(R u27 Z944 27),Z2057,(R (R Z3916 u62 62) u126 126),(R u27 Z944 27)⟩,⟨(R u85 Z1170 85),Z2488,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1526 u14 14) u62 62),(R u121 Z2935 121),(R u78 Z293 78)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1879 37),Z3506,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4035,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1215,Z2594,Z1215,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1220,(R (R (R Z2618 u52 52) u59 59) u179 179),(R u1 Z9 1)⟩,⟨(R u79 Z343 79),(R u78 Z1538 78),(R u121 Z2941 121),(R u79 Z343 79)⟩,⟨(R u78 Z705 78),Z1905,Z3524,(R u78 Z705 78)⟩,⟨Z1025,(R Z2219 u111 111),Z4070,Z1025⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2791,(R u65 Z70 65)⟩,⟨Z459,Z1614,(R u127 Z3259 127),Z459⟩,⟨Z796,(R u37 Z1959 37),Z3742,Z796⟩,⟨(R u21 Z1085 21),(R u42 Z2330 42),Z4150,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u127 Z2849 127),(R u65 Z130 65)⟩,⟨Z516,(R u42 (R u36 Z1727 36) 42),Z3326,Z516⟩,⟨Z920,(R u36 Z2022 36),Z3823,Z920⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z178,(R u21 Z1462 21),Z2911,Z178⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1814 u97 97) u100 100),Z3471,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z959 u17 17),(R u57 (R u42 Z2074 42) 57),Z3931,(R Z959 u17 17)⟩,⟨Z1189,Z2551,Z1189,Z1189⟩⟩⟩,⟨⟨⟨Z35,Z1224,Z2645,Z35⟩,⟨(R Z376 u136 136),Z1553,(R u121 Z2945 121),(R Z376 u136 136)⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1910 37),Z3601,(R (R u78 Z721 78) u80 80)⟩,⟨Z1041,(R (R (R Z2270 u100 100) u106 106) u124 124),(R (R Z4077 u62 62) u126 126),Z1041⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2803 u117 117) u126 126),(R u1 Z91 1)⟩,⟨(R u42 Z474 42),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u127 (R Z3263 u111 111) 127),(R u42 Z474 42)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1970 37),Z3752,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1107 85),(R u78 Z2370 78),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1431,Z2859,(R u36 Z150 36)⟩,⟨(R u27 Z528 27),(R (R (R Z1760 u97 97) u100 100) u106 106),Z3384,(R u27 Z528 27)⟩,⟨Z926,(R u36 Z2030 36),Z3866,Z926⟩,⟨(R u85 Z1156 85),Z2473,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1487 85),(R u57 Z2928 57),(R Z190 u100 100)⟩,⟨Z607,(R u36 Z1831 36),Z3495,Z607⟩,⟨Z989,(R u42 Z2135 42),(R (R Z3938 u62 62) u126 126),Z989⟩,⟨Z1197,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,Z2680,(R u1 Z43 1)⟩,⟨(R Z403 u80 80),(R u127 Z1583 127),(R u121 Z3039 121),(R Z403 u80 80)⟩,⟨(R u79 Z764 79),(R u101 Z1934 101),Z3612,(R u79 Z764 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2278 37),Z4129,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),Z1335,(R (R Z2827 u53 53) u63 63),(R u1 Z104 1)⟩,⟨Z488,(R Z1655 u80 80),(R (R Z3316 u124 124) u126 126),Z488⟩,⟨Z897,(R u101 Z1987 101),Z3757,Z897⟩,⟨(R u85 Z1111 85),(R (R Z2406 u15 15) u63 63),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z158,(R (R Z1442 u91 91) u124 124),(R (R (R Z2885 u52 52) u64 64) u184 184),Z158⟩,⟨Z542,(R u36 Z1771 36),Z3420,Z542⟩,⟨(R Z932 u81 81),Z2051,Z3903,(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),(R (R Z2484 u80 80) u111 111),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1511,(R u121 Z2932 121),(R u78 Z288 78)⟩,⟨(R Z616 u80 80),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3501,(R Z616 u80 80)⟩,⟨Z1001,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4025,Z1001⟩,⟨Z1202,Z2591,Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1248 27) 57),Z2765,(R u65 Z63 65)⟩,⟨(R u1 Z414 1),(R u127 (R u79 Z1599 79) 127),(R u127 (R u121 Z3143 121) 127),(R u1 Z414 1)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u101 Z1939 101),Z3665,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u21 Z1080 21),(R u37 Z2290 37),Z4137,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1339,Z2838,(R u65 Z126 65)⟩,⟨Z499,Z1712,Z3321,Z499⟩,⟨Z903,(R u101 Z2000 101),Z3810,Z903⟩,⟨(R u21 Z1131 21),Z2439,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z162,(R u21 Z1449 21),Z2907,Z162⟩,⟨(R u79 Z551 79),Z1785,Z3441,(R u79 Z551 79)⟩,⟨(R u27 Z945 27),(R Z2058 u100 100),Z3922,(R u27 Z945 27)⟩,⟨(R u85 Z1171 85),(R u57 Z2490 57),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1527,(R u121 Z2936 121),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3517,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4041,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1216,Z2610,Z1216,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1221,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z344 79),(R u78 Z1540 78),(R u121 Z2942 121),(R u79 Z344 79)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1906 37),Z3525,(R (R u78 Z718 78) u80 80)⟩,⟨Z1036,(R Z2221 u111 111),Z4071,Z1036⟩⟩,⟨⟨Z87,Z1305,Z2792,Z87⟩,⟨(R u42 Z463 42),Z1620,(R u127 (R Z3260 u111 111) 127),(R u42 Z463 42)⟩,⟨Z797,(R u37 Z1960 37),Z3745,Z797⟩,⟨(R u85 Z1104 85),(R u42 Z2340 42),(R (R Z4152 u62 62) u126 126),(R u85 Z1104 85)⟩⟩,⟨⟨Z139,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u127 Z2850 127),Z139⟩,⟨(R u27 Z520 27),(R u42 Z1729 42),Z3327,(R u27 Z520 27)⟩,⟨Z922,(R u36 Z2023 36),Z3824,Z922⟩,⟨(R u21 Z1143 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨Z179,(R Z1470 u157 157),(R u57 Z2923 57),Z179⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1819 36),Z3488,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z969,(R u121 Z2102 121),Z3932,Z969⟩,⟨Z1191,(R (R (R Z2562 u52 52) u58 58) u178 178),Z1191,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1226,Z2646,(R u1 Z37 1)⟩,⟨(R Z378 u136 136),(R u27 Z1554 27),(R u121 Z2981 121),(R Z378 u136 136)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1913 37),Z3602,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1050 21),(R (R (R Z2273 u100 100) u106 106) u124 124),Z4124,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2804 u117 117) u126 126),(R u1 Z92 1)⟩,⟨(R u42 Z475 42),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u127 Z3298 127),(R u42 Z475 42)⟩,⟨Z883,(R u37 Z1971 37),Z3754,Z883⟩,⟨(R u85 Z1108 85),(R (R Z2376 u106 106) u126 126),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1432,Z2875,(R u36 Z151 36)⟩,⟨(R u27 Z532 27),(R (R (R Z1762 u97 97) u100 100) u106 106),Z3412,(R u27 Z532 27)⟩,⟨Z927,Z2045,Z3868,Z927⟩,⟨(R u85 Z1157 85),Z2478,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1496,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z284 78)⟩,⟨(R Z612 u80 80),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3496,(R Z612 u80 80)⟩,⟨Z990,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4017,Z990⟩,⟨Z1199,Z2588,Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u27 Z1239 27) 57),Z2686,(R u1 Z44 1)⟩,⟨(R Z404 u80 80),(R u127 Z1588 127),Z3105,(R Z404 u80 80)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1935 101),Z3613,(R (R u79 Z771 79) u80 80)⟩,⟨Z1076,(R u37 Z2284 37),(R (R Z4131 u62 62) u126 126),Z1076⟩⟩,⟨⟨(R u65 Z115 65),Z1336,(R (R Z2830 u53 53) u63 63),(R u65 Z115 65)⟩,⟨(R u78 Z491 78),(R Z1656 u80 80),Z3317,(R u78 Z491 78)⟩,⟨Z898,(R u101 Z1988 101),Z3769,Z898⟩,⟨(R u85 Z1112 85),(R (R Z2408 u15 15) u63 63),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1444 u91 91) u124 124),Z2890,(R u36 Z159 36)⟩,⟨(R u79 Z543 79),(R u36 Z1773 36),Z3424,(R u79 Z543 79)⟩,⟨Z936,Z2052,Z3908,Z936⟩,⟨(R u85 Z1167 85),(R (R Z2485 u80 80) u111 111),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1524 u14 14) u62 62),(R u121 Z2933 121),(R u78 Z290 78)⟩,⟨(R Z617 u80 80),(R u37 Z1873 37),Z3503,(R Z617 u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2170,Z4030,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1213,Z2592,Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1251 27) 57),Z2766,(R u65 Z64 65)⟩,⟨(R u1 Z417 1),Z1606,(R u127 (R u121 Z3144 121) 127),(R u1 Z417 1)⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u101 Z1941 101),Z3666,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R u21 Z1081 21),(R u101 Z2311 101),(R (R Z4139 u62 62) u126 126),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1340,Z2839,(R u65 Z127 65)⟩,⟨(R u78 Z502 78),(R u42 (R u36 Z1723 36) 42),Z3322,(R u78 Z502 78)⟩,⟨(R Z904 u17 17),Z2011,Z3816,(R Z904 u17 17)⟩,⟨(R u21 Z1133 21),Z2444,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z172,(R u21 Z1452 21),Z2908,Z172⟩,⟨(R u79 Z556 79),Z1808,Z3443,(R u79 Z556 79)⟩,⟨Z946,Z2064,Z3923,Z946⟩,⟨Z1180,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1180,Z1180⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1529 78),(R u121 Z2937 121),(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1889 101),Z3519,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1020,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4046,Z1020⟩,⟨Z1217,Z2613,Z1217,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
